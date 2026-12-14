// Completely independent C++17 exact-integer verifier for `.kcert` certificates of `corner-kary`
// (`k in {2, 3, 4}`, 1-step Balanced-Band Corner Automaton with `sh - sv in {0, 1}`).
//
// Zero shared code with `corner-kary`, zero floating-point types or operations.
// Reads a `.kcert` file via read-only `certlib::MmapFile` (zero extra RAM!), independently implements:
//   - Scalar LCS DP row step (no Myers bit-parallel tricks!)
//   - S_k x Z_2 + two-sided Lead1s canonicalization
//   - Direct binary search lookup in per-bucket sorted `str_ranks` (no Elias-Fano!)
//   - Exact 128-bit integer verification that:
//       (1) `str_ranks` are strictly increasing inside every arm bucket (no duplicates).
//       (2) Every canonical start state (x, y, 0, 0) is present in the certificate.
//       (3) Every stored state has `0 <= U(s) <= K_bound`.
//       (4) Every stored state has at least one move (DOWN or RIGHT) whose `k` canonicalized
//           successors ALL exist in the certificate AND satisfy:
//               k * (U(s) + R) <= k * S * rew + sum_{b=0}^{k-1} U(succ(s, b))
//
// Build (from repo root):
//   g++ -O3 -march=native -fopenmp -std=c++17 -Wall -Wextra -Werror -Iscripts/cpp
//       -o projects/chvatal-sankoff/scripts/corner_automaton/checker/corner_kary_checker
//       projects/chvatal-sankoff/scripts/corner_automaton/checker/corner_kary_checker.cpp
// Usage: ./corner_kary_checker CERT_FILE

#include "certlib/checked_int.hpp"
#include "certlib/format.hpp"
#include "certlib/require.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <functional>
#include <string>
#include <utility>
#include <vector>

#include <sys/mman.h>

#ifdef _OPENMP
#include <omp.h>
#endif

namespace {

using certlib::i128;
using certlib::MmapFile;
using certlib::read_le;
using certlib::require;
using certlib::u128;

constexpr uint64_t CERT_MAGIC = 0x4b43524e43525431ULL; // "KCRNCRT1"

long long elapsed_ms(std::chrono::steady_clock::time_point t0) {
    auto dt = std::chrono::steady_clock::now() - t0;
    return static_cast<long long>(std::chrono::duration_cast<std::chrono::milliseconds>(dt).count());
}

struct ArmInfo {
    uint16_t dv, dh;
    uint8_t sv, diff, lx, ly, off_idx;
};

struct IndepGeo {
    uint32_t k, w, mask, m_arms;
    std::vector<ArmInfo> arms;
    std::vector<uint32_t> arm_rank_tbl;
    std::vector<uint8_t> pop, lead1s;

    IndepGeo(uint32_t k_, uint32_t w_)
        : k(k_), w(w_), mask((1u << w_) - 1u), pop(1u << w_), lead1s(1u << w_) {
        uint32_t n = 1u << w;
        std::vector<std::vector<uint16_t>> by_pop(w + 1);
        for (uint32_t d = 0; d < n; ++d) {
            uint32_t p = static_cast<uint32_t>(__builtin_popcount(d));
            pop[d] = static_cast<uint8_t>(p);
            uint32_t l = 0;
            while (l < w && ((d >> l) & 1u)) ++l;
            lead1s[d] = static_cast<uint8_t>(l);
            by_pop[p].push_back(static_cast<uint16_t>(d));
        }
        arm_rank_tbl.assign(static_cast<size_t>(n) * n, UINT32_MAX);
        for (uint32_t sv = 0; sv <= w; ++sv) {
            for (uint16_t dv : by_pop[sv]) {
                for (uint16_t dh : by_pop[sv]) {
                    uint32_t ar = static_cast<uint32_t>(arms.size());
                    arm_rank_tbl[(static_cast<size_t>(dv) << w) | dh] = ar;
                    arms.push_back({dv, dh, static_cast<uint8_t>(sv), 0,
                                    lead1s[dv], lead1s[dh], static_cast<uint8_t>(2 * sv)});
                }
            }
            if (sv < w) {
                for (uint16_t dv : by_pop[sv]) {
                    for (uint16_t dh : by_pop[sv + 1]) {
                        uint32_t ar = static_cast<uint32_t>(arms.size());
                        arm_rank_tbl[(static_cast<size_t>(dv) << w) | dh] = ar;
                        arms.push_back({dv, dh, static_cast<uint8_t>(sv), 1,
                                        lead1s[dv], lead1s[dh], static_cast<uint8_t>(2 * sv + 1)});
                    }
                }
            }
        }
        m_arms = static_cast<uint32_t>(arms.size());
    }

    // Independent scalar LCS DP row step (no bit-parallel formula!)
    inline std::pair<uint32_t, uint32_t> row_step_scalar(uint32_t letter, const uint8_t* t, uint32_t d) const {
        int Tp = 0, Rp = 0;
        uint32_t nd = 0;
        for (uint32_t j = 0; j < w; ++j) {
            int dj = static_cast<int>((d >> j) & 1u);
            int Tc = Tp + dj;
            int Rc = Rp;
            if (Tc > Rc) Rc = Tc;
            int diag = Tp + (static_cast<uint32_t>(t[j]) == letter ? 1 : 0);
            if (diag > Rc) Rc = diag;
            if (Rc > Rp) nd |= (1u << j);
            Tp = Tc;
            Rp = Rc;
        }
        return {nd, static_cast<uint32_t>(Rp - Tp)};
    }

    inline uint32_t canon_str_rank(const uint8_t* x, const uint8_t* y, uint32_t lx, uint32_t ly) const {
        int mp[4] = {-1, -1, -1, -1};
        int nxt = 0;
        uint32_t val = 0;
        bool first = true;
        for (uint32_t i = lx; i < w; ++i) {
            int m = mp[x[i]];
            if (m < 0) m = mp[x[i]] = nxt++;
            if (first) first = false;
            else val = val * k + static_cast<uint32_t>(m);
        }
        for (uint32_t j = ly; j < w; ++j) {
            int m = mp[y[j]];
            if (m < 0) m = mp[y[j]] = nxt++;
            if (first) first = false;
            else val = val * k + static_cast<uint32_t>(m);
        }
        return val;
    }

    inline std::pair<uint32_t, uint32_t> pack_canon(const uint8_t* x, const uint8_t* y, uint32_t dv, uint32_t dh) const {
        uint8_t sv = pop[dv], sh = pop[dh];
        if (sv < sh) {
            uint32_t ar = arm_rank_tbl[(static_cast<size_t>(dv) << w) | dh];
            return {ar, canon_str_rank(x, y, lead1s[dv], lead1s[dh])};
        }
        if (sv > sh) {
            uint32_t ar = arm_rank_tbl[(static_cast<size_t>(dh) << w) | dv];
            return {ar, canon_str_rank(y, x, lead1s[dh], lead1s[dv])};
        }
        uint32_t arA = arm_rank_tbl[(static_cast<size_t>(dv) << w) | dh];
        uint32_t srA = canon_str_rank(x, y, lead1s[dv], lead1s[dh]);
        uint64_t kA = (static_cast<uint64_t>(arA) << 32) | srA;

        uint32_t arB = arm_rank_tbl[(static_cast<size_t>(dh) << w) | dv];
        uint32_t srB = canon_str_rank(y, x, lead1s[dh], lead1s[dv]);
        uint64_t kB = (static_cast<uint64_t>(arB) << 32) | srB;

        return (kA <= kB) ? std::make_pair(arA, srA) : std::make_pair(arB, srB);
    }

    inline void unpack_str(uint32_t sr, uint32_t lx, uint32_t ly, uint8_t* x, uint8_t* y) const {
        for (uint32_t i = 0; i < w; ++i) { x[i] = 0; y[i] = 0; }
        uint32_t m = (w - lx) + (w - ly);
        if (m <= 1) return;
        uint32_t rem = sr;
        uint32_t left = m - 1;
        for (int j = static_cast<int>(w) - 1; j >= static_cast<int>(ly) && left > 0; --j) {
            y[j] = static_cast<uint8_t>(rem % k);
            rem /= k;
            --left;
        }
        for (int i = static_cast<int>(w) - 1; i >= static_cast<int>(lx) && left > 0; --i) {
            x[i] = static_cast<uint8_t>(rem % k);
            rem /= k;
            --left;
        }
    }
};

inline uint64_t get_packed_val(const uint8_t* vals, size_t val_bytes, uint32_t vbits, uint64_t mask, uint64_t idx) {
    if (vbits == 24) {
        const uint8_t* p = vals + idx * 3;
        return static_cast<uint64_t>(p[0]) |
               (static_cast<uint64_t>(p[1]) << 8) |
               (static_cast<uint64_t>(p[2]) << 16);
    }
    uint64_t bit = idx * vbits;
    size_t byte_off = static_cast<size_t>(bit >> 3);
    uint64_t word = 0;
    if (byte_off + 8 <= val_bytes) {
        std::memcpy(&word, vals + byte_off, 8);
    } else if (byte_off < val_bytes) {
        std::memcpy(&word, vals + byte_off, val_bytes - byte_off);
    }
    return (word >> (bit & 7)) & mask;
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "Usage: %s CERT_FILE\n", argv[0]);
        return 1;
    }
    const auto t0 = std::chrono::steady_clock::now();

    MmapFile mf(argv[1]);
    require(mf.size() >= 64, "certificate file too small");
    const uint8_t* base = mf.data();
    ::madvise(const_cast<uint8_t*>(base), mf.size(), MADV_RANDOM);

    size_t pos = 0;
    auto take = [&](size_t count, size_t elem_sz) -> const uint8_t* {
        const uint8_t* p = mf.slice_bytes(pos, count, elem_sz);
        pos += count * elem_sz;
        return p;
    };

    const uint8_t* hdr = take(64, 1);
    uint64_t magic = read_le<uint64_t>(hdr + 0);
    require(magic == CERT_MAGIC, "bad .kcert magic");
    uint32_t k = read_le<uint32_t>(hdr + 8);
    uint32_t w = read_le<uint32_t>(hdr + 12);
    uint32_t vbits = read_le<uint32_t>(hdr + 16);
    uint32_t m_arms = read_le<uint32_t>(hdr + 20);
    uint64_t n_states = read_le<uint64_t>(hdr + 24);
    int64_t S = read_le<int64_t>(hdr + 32);
    int64_t R = read_le<int64_t>(hdr + 40);
    int64_t K_bound = read_le<int64_t>(hdr + 48);
    int64_t pot_m = read_le<int64_t>(hdr + 56);

    bool w_ok = (w >= 1) && ((k == 2 && w <= 12) || (k == 3 && w <= 10) || (k == 4 && w <= 8));
    require(k >= 2 && k <= 4 && w_ok && vbits >= 16 && vbits <= 32 &&
            n_states > 0 && S > 0 && R >= 0 && K_bound >= 0,
            "invalid header parameters");

    IndepGeo g(k, w);
    require(m_arms == g.m_arms, "m_arms mismatch between header and geometry");

    uint32_t noff = 2 * w + 1;
    const uint8_t* pot_off_bytes = take(noff, 8);
    std::vector<int64_t> pot_off(noff);
    for (uint32_t i = 0; i < noff; ++i) {
        pot_off[i] = read_le<int64_t>(pot_off_bytes + i * 8);
    }

    const uint8_t* bucket_off_bytes = take(static_cast<size_t>(m_arms) + 1, 8);
    auto bucket_off_at = [&](size_t idx) -> uint64_t {
        return read_le<uint64_t>(bucket_off_bytes + idx * 8);
    };
    require(bucket_off_at(0) == 0 && bucket_off_at(m_arms) == n_states, "bad bucket_off endpoints");

    require(n_states <= SIZE_MAX / 4, "n_states overflows size_t");
    const uint8_t* str_ranks_bytes = take(static_cast<size_t>(n_states), 4);
    auto str_rank_at = [&](uint64_t idx) -> uint32_t {
        return read_le<uint32_t>(str_ranks_bytes + static_cast<size_t>(idx) * 4);
    };

    u128 val_bytes_128 = (static_cast<u128>(n_states) * vbits + 7u) / 8u;
    require(val_bytes_128 <= SIZE_MAX, "val_bytes overflows size_t");
    size_t val_bytes = static_cast<size_t>(val_bytes_128);
    const uint8_t* vals_packed = take(val_bytes, 1);
    require(pos == mf.size(), "trailing bytes in certificate");

    uint64_t vmask = (vbits == 32) ? 0xFFFFFFFFULL : ((1ULL << vbits) - 1ULL);

    auto find_state = [&](uint32_t ar, uint32_t sr) -> int64_t {
        if (ar >= m_arms) return -1;
        uint64_t lo = bucket_off_at(ar), hi = bucket_off_at(ar + 1);
        while (lo < hi) {
            uint64_t mid = lo + ((hi - lo) >> 1);
            uint32_t v = str_rank_at(mid);
            if (v == sr) return static_cast<int64_t>(mid);
            if (v < sr) lo = mid + 1;
            else hi = mid;
        }
        return -1;
    };

    // (1) Check strict monotonicity of bucket_off and str_ranks
    std::atomic<uint64_t> bad_order{0};
    #pragma omp parallel for schedule(dynamic, 64)
    for (uint32_t ar = 0; ar < m_arms; ++ar) {
        uint64_t a = bucket_off_at(ar), b = bucket_off_at(ar + 1);
        if (a > b || b > n_states) { ++bad_order; continue; }
        for (uint64_t i = a + 1; i < b; ++i) {
            if (str_rank_at(i - 1) >= str_rank_at(i)) { ++bad_order; break; }
        }
    }
    require(bad_order.load() == 0, "str_ranks not strictly sorted");

    // (2) Check all start states (x, y, 0, 0) for all x, y in {0..k-1}^w
    std::vector<std::array<uint8_t, 12>> x_list;
    {
        std::array<uint8_t, 12> cur{};
        std::function<void(uint32_t, uint32_t)> dfs = [&](uint32_t idx, uint32_t used) {
            if (idx == w) { x_list.push_back(cur); return; }
            uint32_t lim = std::min(used + 1, k);
            for (uint32_t c = 0; c < lim; ++c) {
                cur[idx] = static_cast<uint8_t>(c);
                dfs(idx + 1, std::max(used, c + 1));
            }
        };
        dfs(0, 0);
    }
    uint64_t y_tot = 1;
    for (uint32_t j = 0; j < w; ++j) y_tot *= k;
    std::atomic<uint64_t> missing_starts{0};
    #pragma omp parallel for schedule(dynamic, 16)
    for (size_t xi = 0; xi < x_list.size(); ++xi) {
        uint8_t y[12];
        for (uint64_t yi = 0; yi < y_tot; ++yi) {
            uint64_t tmp = yi;
            for (uint32_t j = 0; j < w; ++j) {
                y[j] = static_cast<uint8_t>(tmp % k);
                tmp /= k;
            }
            auto [ar, sr] = g.pack_canon(x_list[xi].data(), y, 0, 0);
            if (find_state(ar, sr) < 0) ++missing_starts;
        }
    }
    require(missing_starts.load() == 0, "missing start states in certificate");

    // (3) & (4) Verify 0 <= U(s) <= K_bound and exact 128-bit step inequality for every state
    std::atomic<uint64_t> bad_bound{0}, bad_canon{0}, bad_step{0};
    const i128 k128 = static_cast<i128>(k);
    const i128 S128 = static_cast<i128>(S);
    const i128 R128 = static_cast<i128>(R);

    #pragma omp parallel for schedule(dynamic, 16)
    for (uint32_t ar = 0; ar < m_arms; ++ar) {
        uint64_t a = bucket_off_at(ar), b = bucket_off_at(ar + 1);
        if (a == b) continue;
        const ArmInfo& info = g.arms[ar];
        uint32_t dv = info.dv, dh = info.dh;
        int64_t off = pot_off[info.off_idx];
        uint8_t x[12], y[12], nx[12], ny[12];

        for (uint64_t slot = a; slot < b; ++slot) {
            uint32_t sr = str_rank_at(slot);
            g.unpack_str(sr, info.lx, info.ly, x, y);
            auto [car, csr] = g.pack_canon(x, y, dv, dh);
            if (car != ar || csr != sr) { ++bad_canon; continue; }

            uint64_t raw = get_packed_val(vals_packed, val_bytes, vbits, vmask, slot);
            i128 U = static_cast<i128>(off) + static_cast<i128>(pot_m) * static_cast<i128>(raw);
            if (U < 0 || U > static_cast<i128>(K_bound)) { ++bad_bound; continue; }

            i128 lhs = k128 * (U + R128);
            bool ok = false;

            // Try RIGHT (always valid)
            {
                uint32_t rew = dh & 1u;
                i128 rhs = k128 * S128 * static_cast<i128>(rew);
                bool all_ok = true;
                for (uint32_t j = 0; j + 1 < w; ++j) ny[j] = y[j + 1];
                for (uint32_t c = 0; c < k; ++c) {
                    ny[w - 1] = static_cast<uint8_t>(c);
                    auto [ndv, dc] = g.row_step_scalar(c, x, dv);
                    uint32_t ndh = (dh >> 1) | (dc << (w - 1));
                    auto [nar, nsr] = g.pack_canon(x, ny, ndv, ndh);
                    int64_t nslot = find_state(nar, nsr);
                    if (nslot < 0) { all_ok = false; break; }
                    uint64_t nraw = get_packed_val(vals_packed, val_bytes, vbits, vmask, static_cast<uint64_t>(nslot));
                    i128 nU = static_cast<i128>(pot_off[g.arms[nar].off_idx]) +
                              static_cast<i128>(pot_m) * static_cast<i128>(nraw);
                    rhs += nU;
                }
                if (all_ok && lhs <= rhs) ok = true;
            }
            // Try DOWN (valid when sv == sh, i.e., info.diff == 0)
            if (!ok && info.diff == 0) {
                uint32_t rew = dv & 1u;
                i128 rhs = k128 * S128 * static_cast<i128>(rew);
                bool all_ok = true;
                for (uint32_t i = 0; i + 1 < w; ++i) nx[i] = x[i + 1];
                for (uint32_t c = 0; c < k; ++c) {
                    nx[w - 1] = static_cast<uint8_t>(c);
                    auto [ndh, dc] = g.row_step_scalar(c, y, dh);
                    uint32_t ndv = (dv >> 1) | (dc << (w - 1));
                    auto [nar, nsr] = g.pack_canon(nx, y, ndv, ndh);
                    int64_t nslot = find_state(nar, nsr);
                    if (nslot < 0) { all_ok = false; break; }
                    uint64_t nraw = get_packed_val(vals_packed, val_bytes, vbits, vmask, static_cast<uint64_t>(nslot));
                    i128 nU = static_cast<i128>(pot_off[g.arms[nar].off_idx]) +
                              static_cast<i128>(pot_m) * static_cast<i128>(nraw);
                    rhs += nU;
                }
                if (all_ok && lhs <= rhs) ok = true;
            }
            if (!ok) ++bad_step;
        }
    }

    require(bad_bound.load() == 0 && bad_canon.load() == 0 && bad_step.load() == 0,
            "Bellman step, potential bound, or canonicality check failed");

    std::string rate_str = certlib::format_floor_dec_u128(
        static_cast<u128>(R), static_cast<u128>(S), 9);
    std::printf("PASS k=%u w=%u (W=%u) states=%llu S=%lld R=%lld K=%lld gamma_%u >= %s (%lld ms)\n",
                k, w, 2 * w,
                static_cast<unsigned long long>(n_states),
                static_cast<long long>(S),
                static_cast<long long>(R),
                static_cast<long long>(K_bound),
                k, rate_str.c_str(), elapsed_ms(t0));
    return 0;
}
