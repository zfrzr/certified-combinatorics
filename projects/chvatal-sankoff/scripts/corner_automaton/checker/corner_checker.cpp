// Completely independent C++17 exact-integer verifier for `.ecert` certificates of `corner-mem`.
//
// Zero shared code with `corner-mem`, zero floating-point types or operations.
// Reads a `.ecert` file via read-only `certlib::MmapFile` (zero extra RAM!), independently implements:
//   - Scalar LCS DP row step (no Myers bit-parallel tricks!)
//   - Klein-4 symmetry + two-sided Lead1s canonicalization
//   - Deterministic forced-chain macro-moves (DOWN and RIGHT)
//   - Elias-Fano lookup & iteration (`certlib::EliasFanoView`)
//   - Exact 128-bit integer verification that:
//       (1) Every canonical start state (x, y, 0, 0) is present in the certificate.
//       (2) Every stored state is valid (popcount(dv) == popcount(dh)) and strictly canonical.
//       (3) Every stored state has at least one macro-move (DOWN or RIGHT) whose 2^L0 + 2^L1
//           leaves ALL lie in the certificate AND satisfy:
//               2^(w+1) * U[s] + (2 + L0 + L1) * 2^w * R
//                 <= 2^(w+1) * rew * S + 2^(w - L0) * sum_{leaves0} U + 2^(w - L1) * sum_{leaves1} U
//
// Build (from repo root):
//   g++ -O3 -fopenmp -std=c++17 -Wall -Wextra -Werror -Iscripts/cpp
//       -o projects/chvatal-sankoff/scripts/corner_automaton/checker/corner_checker
//       projects/chvatal-sankoff/scripts/corner_automaton/checker/corner_checker.cpp
// Usage: ./corner_checker CERT_FILE

#include "certlib/checked_int.hpp"
#include "certlib/elias_fano.hpp"
#include "certlib/format.hpp"
#include "certlib/require.hpp"

#include <algorithm>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

namespace {

using certlib::EliasFanoView;
using certlib::i128;
using certlib::MmapFile;
using certlib::read_le;
using certlib::require;
using certlib::u128;

constexpr uint64_t CERT_MAGIC = 0x434f524e43525431ULL; // "CORNCRT1"

long long elapsed_ms(std::chrono::steady_clock::time_point t0) {
    auto dt = std::chrono::steady_clock::now() - t0;
    return static_cast<long long>(std::chrono::duration_cast<std::chrono::milliseconds>(dt).count());
}

struct IndepGeo {
    uint32_t w, mask, m_arms;
    std::vector<uint16_t> rk;
    std::vector<uint8_t> pop;
    std::vector<uint32_t> base, ck;
    std::vector<std::vector<uint16_t>> unrk;

    explicit IndepGeo(uint32_t w_)
        : w(w_), mask((1u << w_) - 1u), rk(1u << w_), pop(1u << w_), unrk(w_ + 1) {
        for (uint32_t d = 0; d < (1u << w); ++d) {
            int k = __builtin_popcount(d);
            pop[d] = static_cast<uint8_t>(k);
            rk[d] = static_cast<uint16_t>(unrk[static_cast<size_t>(k)].size());
            unrk[static_cast<size_t>(k)].push_back(static_cast<uint16_t>(d));
        }
        uint32_t acc = 0;
        for (uint32_t k = 0; k <= w; ++k) {
            uint32_t c = static_cast<uint32_t>(unrk[k].size());
            base.push_back(acc);
            ck.push_back(c);
            acc += c * c;
        }
        m_arms = acc;
    }

    inline uint32_t arm_rank(uint32_t dv, uint32_t dh) const {
        uint32_t k = pop[dv];
        return base[k] + static_cast<uint32_t>(rk[dv]) * ck[k] + static_cast<uint32_t>(rk[dh]);
    }

    inline std::tuple<uint32_t, uint32_t, uint32_t> unrank(uint32_t ar) const {
        uint32_t k = 0;
        while (k + 1 <= w && base[k + 1] <= ar) ++k;
        uint32_t rem = ar - base[k];
        uint32_t rv = rem / ck[k], rh = rem % ck[k];
        return {unrk[k][rv], unrk[k][rh], k};
    }

    // Independent SCALAR LCS DP row recurrence (no bit-parallel formula!)
    inline std::pair<uint32_t, uint32_t> row_step_scalar(uint32_t letter, uint32_t t, uint32_t d) const {
        int Tp = 0, Rp = 0;
        uint32_t nd = 0;
        for (uint32_t i = 0; i < w; ++i) {
            int tk = static_cast<int>((t >> i) & 1u);
            int dk = static_cast<int>((d >> i) & 1u);
            int Tc = Tp + dk;
            int Rc = Rp;
            if (Tc > Rc) Rc = Tc;
            int diag = Tp + (static_cast<int>(letter) == tk ? 1 : 0);
            if (diag > Rc) Rc = diag;
            if (Rc > Rp) nd |= (1u << i);
            Tp = Tc;
            Rp = Rc;
        }
        return {nd, static_cast<uint32_t>(Rp - Tp)};
    }

    inline uint32_t zero_lead1s(uint32_t t, uint32_t d) const {
        for (uint32_t i = 0; i < w; ++i) {
            if ((d >> i) & 1u) t &= ~(1u << i);
            else break;
        }
        return t;
    }

    inline std::pair<uint32_t, uint32_t> canon(uint32_t x, uint32_t y, uint32_t dv, uint32_t dh) const {
        auto pack = [&](uint32_t a, uint32_t b, uint32_t c, uint32_t d) -> uint64_t {
            a = zero_lead1s(a, c);
            b = zero_lead1s(b, d);
            return (static_cast<uint64_t>(a) << (3 * w)) |
                   (static_cast<uint64_t>(b) << (2 * w)) |
                   (static_cast<uint64_t>(c) << w) | d;
        };
        uint64_t best = pack(x, y, dv, dh);
        best = std::min(best, pack(x ^ mask, y ^ mask, dv, dh));
        best = std::min(best, pack(y, x, dh, dv));
        best = std::min(best, pack(y ^ mask, x ^ mask, dh, dv));
        uint32_t bk = static_cast<uint32_t>(best >> (2 * w));
        uint32_t bdv = static_cast<uint32_t>((best >> w) & mask);
        uint32_t bdh = static_cast<uint32_t>(best & mask);
        return {bk, arm_rank(bdv, bdh)};
    }
};

struct MmapCert {
    MmapFile mf;
    uint32_t w = 0, vbits = 0, log_s = 0, m_arms = 0, n_nonempty = 0, ef_l = 0;
    uint64_t n = 0, hi_len = 0, sel_len = 0, lo_len = 0, vals_len = 0;
    int64_t R_hdr = 0, umin_hdr = 0, pot_m = 0;
    const uint8_t* pot_off_bytes = nullptr;
    const uint8_t* bk_map_bytes = nullptr;
    const uint8_t* dense_bk_bytes = nullptr;
    const uint8_t* dense_off_bytes = nullptr;
    const uint8_t* vals = nullptr;
    EliasFanoView ef{};

    inline int64_t pot_off_at(size_t k) const { return read_le<int64_t>(pot_off_bytes + k * 8); }
    inline uint32_t bk_map_at(size_t bk) const { return read_le<uint32_t>(bk_map_bytes + bk * 4); }
    inline uint32_t dense_bk_at(size_t dbk) const { return read_le<uint32_t>(dense_bk_bytes + dbk * 4); }
    inline uint64_t dense_off_at(size_t dbk) const { return read_le<uint64_t>(dense_off_bytes + dbk * 8); }

    void open(const char* path) {
        mf.open(path);
        require(mf.size() >= 15 * 8, "certificate file too small");
        const uint8_t* base_ptr = mf.data();

        require(read_le<uint64_t>(base_ptr + 0 * 8) == CERT_MAGIC, "bad .ecert magic");
        uint64_t w_raw = read_le<uint64_t>(base_ptr + 1 * 8);
        uint64_t vbits_raw = read_le<uint64_t>(base_ptr + 2 * 8);
        uint64_t log_s_raw = read_le<uint64_t>(base_ptr + 3 * 8);
        n = read_le<uint64_t>(base_ptr + 4 * 8);
        R_hdr = read_le<int64_t>(base_ptr + 5 * 8);
        umin_hdr = read_le<int64_t>(base_ptr + 6 * 8);
        pot_m = read_le<int64_t>(base_ptr + 7 * 8);
        uint64_t m_arms_raw = read_le<uint64_t>(base_ptr + 8 * 8);
        uint64_t n_nonempty_raw = read_le<uint64_t>(base_ptr + 9 * 8);
        uint64_t ef_l_raw = read_le<uint64_t>(base_ptr + 10 * 8);
        hi_len = read_le<uint64_t>(base_ptr + 11 * 8);
        sel_len = read_le<uint64_t>(base_ptr + 12 * 8);
        lo_len = read_le<uint64_t>(base_ptr + 13 * 8);
        vals_len = read_le<uint64_t>(base_ptr + 14 * 8);

        require(w_raw >= 1 && w_raw <= 15 &&
                (vbits_raw == 24 || vbits_raw == 32) &&
                log_s_raw <= 60 &&
                n > 0 &&
                R_hdr >= 0 &&
                m_arms_raw > 0 && m_arms_raw <= UINT32_MAX &&
                n_nonempty_raw > 0 && n_nonempty_raw <= (1ULL << (2 * w_raw)) &&
                ef_l_raw <= 32 &&
                hi_len > 0,
                "invalid header parameters");

        w = static_cast<uint32_t>(w_raw);
        vbits = static_cast<uint32_t>(vbits_raw);
        log_s = static_cast<uint32_t>(log_s_raw);
        m_arms = static_cast<uint32_t>(m_arms_raw);
        n_nonempty = static_cast<uint32_t>(n_nonempty_raw);
        ef_l = static_cast<uint32_t>(ef_l_raw);

        size_t off = 15 * 8;
        auto take = [&](uint64_t count, size_t elem_sz) -> const uint8_t* {
            require(count <= SIZE_MAX, "section count overflows size_t");
            const uint8_t* p = mf.slice_bytes(off, static_cast<size_t>(count), elem_sz);
            off += static_cast<size_t>(count) * elem_sz;
            return p;
        };

        pot_off_bytes = take(static_cast<uint64_t>(w) + 1, 8);
        bk_map_bytes = take(1ULL << (2 * w), 4);
        dense_bk_bytes = take(n_nonempty, 4);
        dense_off_bytes = take(static_cast<uint64_t>(n_nonempty) + 1, 8);
        const uint8_t* hi_bytes = take(hi_len, 8);
        const uint8_t* sel0_bytes = take(sel_len, 8);
        const uint8_t* lo_bytes = take(lo_len, 8);
        vals = take(vals_len, 1);
        require(off == mf.size(), "file size mismatch (trailing bytes in .ecert)");

        uint64_t bytes_per_val = vbits / 8;
        require(n <= vals_len / bytes_per_val, "vals_len too small for n at vbits");
        if (ef_l > 0) {
            require(static_cast<u128>(n) * ef_l <= static_cast<u128>(lo_len) * 64u,
                    "lo_len too small for n * ef_l");
        }

        ef = EliasFanoView{
            hi_bytes, static_cast<size_t>(hi_len),
            sel0_bytes, static_cast<size_t>(sel_len),
            lo_bytes, static_cast<size_t>(lo_len),
            ef_l
        };
    }

    void validate_index() const {
        const uint64_t nbk = 1ULL << (2 * w);
        const uint64_t universe = static_cast<uint64_t>(n_nonempty) * static_cast<uint64_t>(m_arms);
        require(n <= universe, "state count n exceeds dense universe");
        require(dense_off_at(0) == 0 && dense_off_at(n_nonempty) == n, "bad dense_off endpoints");

        uint64_t bad_bk = 0;
        #pragma omp parallel for schedule(static, 4096) reduction(+:bad_bk)
        for (uint32_t dbk = 0; dbk < n_nonempty; ++dbk) {
            uint64_t a = dense_off_at(dbk);
            uint64_t b = dense_off_at(dbk + 1);
            uint32_t bk = dense_bk_at(dbk);
            if (a >= b || b > n || bk >= nbk) { ++bad_bk; continue; }
            if (dbk > 0 && dense_bk_at(dbk - 1) >= bk) { ++bad_bk; continue; }
            if (bk_map_at(bk) != dbk) { ++bad_bk; continue; }
        }
        #pragma omp parallel for schedule(static, 4096) reduction(+:bad_bk)
        for (uint64_t bk = 0; bk < nbk; ++bk) {
            uint32_t dbk = bk_map_at(static_cast<size_t>(bk));
            if (dbk != UINT32_MAX && (dbk >= n_nonempty || dense_bk_at(dbk) != static_cast<uint32_t>(bk))) {
                ++bad_bk;
            }
        }
        require(bad_bk == 0, "corrupt bk_map / dense_bk / dense_off directory");

        const size_t BLK = 4096;
        const size_t nblk = static_cast<size_t>((hi_len + BLK - 1) / BLK);
        std::vector<uint64_t> ones_blk(nblk, 0), zeros_blk(nblk, 0);
        #pragma omp parallel for schedule(static)
        for (size_t bi = 0; bi < nblk; ++bi) {
            size_t wi0 = bi * BLK;
            size_t wi1 = std::min(wi0 + BLK, static_cast<size_t>(hi_len));
            uint64_t o = 0, z = 0;
            for (size_t wi = wi0; wi < wi1; ++wi) {
                uint32_t c1 = static_cast<uint32_t>(__builtin_popcountll(ef.hi_word(wi)));
                o += c1;
                z += 64u - c1;
            }
            ones_blk[bi] = o;
            zeros_blk[bi] = z;
        }
        std::vector<uint64_t> z_pref(nblk, 0);
        uint64_t total_ones = 0, total_zeros = 0;
        for (size_t bi = 0; bi < nblk; ++bi) {
            z_pref[bi] = total_zeros;
            total_ones += ones_blk[bi];
            total_zeros += zeros_blk[bi];
        }
        uint64_t max_hi = (universe - 1) >> ef_l;
        uint64_t expected_sel_len = (total_zeros + 63) / 64;
        require(total_ones == n && total_zeros >= max_hi + 1 && sel_len == expected_sel_len,
                "bad Elias-Fano hi_bits / sel0 counts");

        uint64_t bad_sel = 0;
        #pragma omp parallel for schedule(static) reduction(+:bad_sel)
        for (size_t bi = 0; bi < nblk; ++bi) {
            size_t wi0 = bi * BLK;
            size_t wi1 = std::min(wi0 + BLK, static_cast<size_t>(hi_len));
            uint64_t z_seen = z_pref[bi];
            for (size_t wi = wi0; wi < wi1; ++wi) {
                uint64_t zword = ~ef.hi_word(wi);
                uint32_t zc = static_cast<uint32_t>(__builtin_popcountll(zword));
                if (zc > 0 && (z_seen >> 6) < ((z_seen + zc + 63) >> 6)) {
                    while (zword != 0) {
                        if ((z_seen & 63) == 0) {
                            uint64_t got = static_cast<uint64_t>(wi) * 64ULL +
                                           static_cast<uint64_t>(__builtin_ctzll(zword));
                            if (ef.sel0_word(static_cast<size_t>(z_seen >> 6)) != got) ++bad_sel;
                        }
                        zword &= (zword - 1);
                        ++z_seen;
                    }
                } else {
                    z_seen += zc;
                }
            }
        }
        require(bad_sel == 0, "sel0 directory disagrees with hi_bits");
    }

    inline uint64_t get_val(uint64_t i) const {
        if (vbits == 24) {
            const uint8_t* p = vals + i * 3;
            return static_cast<uint64_t>(p[0]) |
                   (static_cast<uint64_t>(p[1]) << 8) |
                   (static_cast<uint64_t>(p[2]) << 16);
        }
        return static_cast<uint64_t>(read_le<uint32_t>(vals + i * 4));
    }

    inline int64_t lookup(uint32_t bk, uint32_t ar) const {
        if (bk >= (1u << (2 * w)) || ar >= m_arms) return -1;
        uint32_t dbk = bk_map_at(bk);
        if (dbk == UINT32_MAX) return -1;
        return ef.lookup_code(static_cast<uint64_t>(dbk) * m_arms + ar);
    }
};

template <typename Fn>
void forced_right_scalar(const IndepGeo& g, uint32_t x, uint32_t y, uint32_t dv, uint32_t dh, uint32_t rem, Fn&& emit) {
    if (rem == 0) {
        auto [bk, ar] = g.canon(x, y, dv, dh);
        emit(bk, ar);
        return;
    }
    uint32_t w1 = g.w - 1;
    for (uint32_t nb = 0; nb < 2; ++nb) {
        auto [ndv, dc] = g.row_step_scalar(nb, x, dv);
        uint32_t ndh = (dh >> 1) | (dc << w1);
        uint32_t yn = (y >> 1) | (nb << w1);
        forced_right_scalar(g, x, yn, ndv, ndh, rem - 1, emit);
    }
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "usage: %s CERT_FILE\n", argv[0]);
        return 1;
    }
    const auto t0 = std::chrono::steady_clock::now();

    MmapCert cert;
    cert.open(argv[1]);
    IndepGeo g(cert.w);
    require(g.m_arms == cert.m_arms, "m_arms mismatch between header and geometry");
    cert.validate_index();

    const i128 S = static_cast<i128>(1) << cert.log_s;
    const i128 pow_w1 = static_cast<i128>(1) << (g.w + 1);
    const i128 pow_w = static_cast<i128>(1) << g.w;

    // 1. Verify all start states are present!
    uint64_t missing_starts = 0;
    for (uint32_t x = 0; x < (1u << g.w); ++x) {
        for (uint32_t y = 0; y < (1u << g.w); ++y) {
            auto [bk, ar] = g.canon(x, y, 0, 0);
            if (cert.lookup(bk, ar) < 0) ++missing_starts;
        }
    }
    require(missing_starts == 0, "canonical start states missing from certificate");

    // 2. Verify EVERY state in parallel using exact 128-bit integer arithmetic!
    int64_t min_R = INT64_MAX;
    uint64_t bad_states = 0;
    uint64_t checked_states = 0;

    #pragma omp parallel for schedule(dynamic, 64) reduction(min:min_R) reduction(+:bad_states, checked_states)
    for (uint32_t dbk = 0; dbk < cert.n_nonempty; ++dbk) {
        uint64_t lo_idx = cert.dense_off_at(dbk);
        uint64_t hi_idx = cert.dense_off_at(dbk + 1);
        if (lo_idx == hi_idx) continue;
        uint32_t bk = cert.dense_bk_at(dbk);
        uint32_t x = bk >> g.w;
        uint32_t y = bk & g.mask;
        uint64_t base_code = static_cast<uint64_t>(dbk) * g.m_arms;
        uint64_t min_hi = base_code >> cert.ef_l;
        uint64_t start_bp = (min_hi == 0) ? 0 : (cert.ef.select0(min_hi - 1) + 1);
        uint64_t cur_hi = min_hi;
        uint64_t cur_idx = start_bp - min_hi;
        if (cur_idx > lo_idx) { ++bad_states; continue; }
        size_t wi = static_cast<size_t>(start_bp >> 6);
        uint32_t sh = static_cast<uint32_t>(start_bp & 63);
        uint64_t word = cert.ef.hi_word(wi) >> sh;
        uint32_t rem = 64 - sh;
        uint64_t prev_code = 0;
        bool have_prev = false;

        while (cur_idx < hi_idx) {
            if (word == 0) {
                cur_hi += rem;
                ++wi;
                word = cert.ef.hi_word(wi);
                rem = 64;
                continue;
            }
            uint32_t z = static_cast<uint32_t>(__builtin_ctzll(word));
            if (z > 0) {
                uint32_t take = std::min(z, rem);
                cur_hi += take;
                if (take == rem) {
                    ++wi;
                    word = cert.ef.hi_word(wi);
                    rem = 64;
                } else {
                    word >>= take;
                    rem -= take;
                }
                continue;
            }
            uint32_t ones = (word == ~0ULL)
                                ? rem
                                : std::min(static_cast<uint32_t>(__builtin_ctzll(~word)), rem);
            for (uint32_t oi = 0; oi < ones && cur_idx < hi_idx; ++oi, ++cur_idx) {
                if (cur_idx < lo_idx) continue;
                uint64_t code = (cur_hi << cert.ef_l) | cert.ef.get_lo(cur_idx);
                if (code < base_code || code - base_code >= g.m_arms) { ++bad_states; continue; }
                if (have_prev && code <= prev_code) { ++bad_states; continue; }
                prev_code = code;
                have_prev = true;

                uint32_t ar = static_cast<uint32_t>(code - base_code);
                auto [dv, dh, k] = g.unrank(ar);
                auto [cbk, car] = g.canon(x, y, dv, dh);
                if (cbk != bk || car != ar) { ++bad_states; continue; }

                i128 U_s = static_cast<i128>(cert.pot_off_at(k)) +
                           static_cast<i128>(cert.pot_m) * static_cast<i128>(cert.get_val(cur_idx));
                int64_t best_r_state = INT64_MIN;
                bool hdr_ok = false;

                for (int mv = 0; mv < 2; ++mv) {
                    uint32_t mx = x, my = y, mdv = dv, mdh = dh;
                    if (mv == 1) { std::swap(mx, my); std::swap(mdv, mdh); }
                    uint32_t dv0 = mdv & 1u;
                    uint32_t Ls[2];
                    i128 sumU[2] = {0, 0};
                    bool ok = true;
                    for (uint32_t b = 0; b < 2; ++b) {
                        auto [ndh, dc] = g.row_step_scalar(b, my, mdh);
                        uint32_t ndv = (mdv >> 1) | (dc << (g.w - 1));
                        uint32_t xn = (mx >> 1) | (b << (g.w - 1));
                        if (dv0 && ndh == 0) { ok = false; break; }
                        uint32_t L = dv0 ? (static_cast<uint32_t>(__builtin_ctz(ndh)) + 1u) : 0u;
                        if (L > g.w) { ok = false; break; }
                        Ls[b] = L;
                        forced_right_scalar(g, xn, my, ndv, ndh, L, [&](uint32_t nbk, uint32_t nar) {
                            if (!ok) return;
                            int64_t slot = cert.lookup(nbk, nar);
                            if (slot < 0) { ok = false; return; }
                            uint32_t nk = 0;
                            while (nk + 1 <= g.w && g.base[nk + 1] <= nar) ++nk;
                            sumU[b] += static_cast<i128>(cert.pot_off_at(nk)) +
                                       static_cast<i128>(cert.pot_m) *
                                           static_cast<i128>(cert.get_val(static_cast<uint64_t>(slot)));
                        });
                    }
                    if (!ok) continue;
                    i128 rhs = static_cast<i128>(dv0) * S * pow_w1 +
                               sumU[0] * (static_cast<i128>(1) << (g.w - Ls[0])) +
                               sumU[1] * (static_cast<i128>(1) << (g.w - Ls[1]));
                    i128 num = rhs - U_s * pow_w1;
                    i128 den = static_cast<i128>(2 + Ls[0] + Ls[1]) * pow_w;
                    if (U_s * pow_w1 + den * static_cast<i128>(cert.R_hdr) <= rhs) hdr_ok = true;
                    i128 rv = certlib::floor_div_i128(num, den);
                    int64_t rv64 = (rv < static_cast<i128>(INT64_MIN + 1)) ? (INT64_MIN + 1)
                                 : (rv > static_cast<i128>(INT64_MAX))     ? INT64_MAX
                                 : static_cast<int64_t>(rv);
                    if (rv64 > best_r_state) best_r_state = rv64;
                }
                if (best_r_state == INT64_MIN || !hdr_ok) {
                    ++bad_states;
                } else if (best_r_state < min_R) {
                    min_R = best_r_state;
                }
                ++checked_states;
            }
            if (cur_idx < hi_idx) {
                if (ones == rem) {
                    ++wi;
                    word = cert.ef.hi_word(wi);
                    rem = 64;
                } else {
                    word >>= ones;
                    rem -= ones;
                }
            }
        }
    }

    require(bad_states == 0 && checked_states == cert.n, "Bellman inequality or canonicality check failed");
    require(min_R >= cert.R_hdr && min_R >= 0, "verified min_R < header R");

    std::string rate_str = certlib::format_floor_dec_u128(
        static_cast<u128>(2) * static_cast<u128>(min_R), static_cast<u128>(S), 9);
    std::printf("PASS: W=%u (w=%u) states=%llu verified_R=%lld (header=%lld) S=2^%u EXACT 2R/S = %s (%lld ms)\n",
                2 * g.w, g.w,
                static_cast<unsigned long long>(checked_states),
                static_cast<long long>(min_R),
                static_cast<long long>(cert.R_hdr),
                cert.log_s, rate_str.c_str(), elapsed_ms(t0));
    return 0;
}
