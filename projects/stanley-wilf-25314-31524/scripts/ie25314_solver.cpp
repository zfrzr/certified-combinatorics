// ie25314_solver.cpp
// Dominance-Canonicalized Insertion Encoding IE_K(25314) Spectral Lower-Bound Solver.
//
// Builds the reachable open-slot automaton IE_K(25314) in either RAW or CANON mode,
// verifies exact enumeration of Av_n(25314) for n = 1..10 against OEIS A256195,
// computes the Perron-Frobenius eigenvector via power iteration, quantizes to
// positive integers v_u in [1, 10^12], certifies p = min_u floor(q * (Av)_u / v_u)
// in exact unsigned __int128 arithmetic, and exports .cert files (and optional Lean JSON).

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

using u128 = unsigned __int128;

constexpr int MAX_K = 14;
constexpr uint8_t INF_PACK = 15;
constexpr int INF_CERT = 99;

struct State {
    int m = 1;
    std::array<uint8_t, MAX_K + 1> r1{};
    std::array<uint8_t, MAX_K + 1> md2{};
    std::array<uint8_t, MAX_K> md1{};
};

State make_initial_state() {
    State s{};
    s.m = 1;
    s.r1.fill(0);
    s.md2.fill(INF_PACK);
    s.md1.fill(INF_PACK);
    return s;
}

// Bit-pack State (for 1 <= m <= 14) losslessly into u128:
//   bits   0..3   : m (4 bits)
//   bits   4..19  : r1[0..14] bitmask (16 bits)
//   bits  20..71  : md2[1..13] (13 * 4 = 52 bits; md2[0]=md2[m]=INF always)
//   bits  72..123 : md1[0..12] (13 * 4 = 52 bits; md1[m-1]=INF always)
inline u128 pack_state(const State& s) {
    u128 code = static_cast<u128>(s.m & 0xF);
    uint32_t rmask = 0;
    for (int d = 1; d < s.m; ++d) {
        if (s.r1[d]) rmask |= (1u << d);
    }
    code |= (static_cast<u128>(rmask) << 4);
    int shift = 20;
    for (int d = 1; d < s.m; ++d) {
        code |= (static_cast<u128>(s.md2[d] & 0xF) << shift);
        shift += 4;
    }
    for (int d = s.m; d <= 13; ++d) {
        shift += 4;
    }
    // shift is now 20 + 13*4 = 72
    for (int a = 0; a < s.m - 1; ++a) {
        code |= (static_cast<u128>(s.md1[a] & 0xF) << shift);
        shift += 4;
    }
    return code;
}

inline State unpack_state(u128 code) {
    State s{};
    s.m = static_cast<int>(code & 0xF);
    s.r1.fill(0);
    s.md2.fill(INF_PACK);
    s.md1.fill(INF_PACK);
    uint32_t rmask = static_cast<uint32_t>((code >> 4) & 0xFFFFu);
    for (int d = 1; d < s.m; ++d) {
        s.r1[d] = static_cast<uint8_t>((rmask >> d) & 1u);
    }
    int shift = 20;
    for (int d = 1; d < s.m; ++d) {
        s.md2[d] = static_cast<uint8_t>((code >> shift) & 0xF);
        shift += 4;
    }
    shift = 72;
    for (int a = 0; a < s.m - 1; ++a) {
        s.md1[a] = static_cast<uint8_t>((code >> shift) & 0xF);
        shift += 4;
    }
    return s;
}

inline void canonicalize_in_place(State& st) {
    const int m = st.m;
    bool changed = true;
    while (changed) {
        changed = false;
        for (int a = 0; a < m; ++a) {
            for (int b = a + 1; b < m; ++b) {
                uint8_t d = st.md1[b];
                if (d < INF_PACK && st.md2[d] <= a && d < st.md1[a]) {
                    st.md1[a] = d;
                    changed = true;
                }
            }
        }
    }
    for (int d = 1; d < m; ++d) {
        uint8_t c = st.md2[d];
        if (c < INF_PACK) {
            while (c < d && st.md1[c] <= d) {
                ++c;
            }
            st.md2[d] = (c < d) ? c : INF_PACK;
        }
    }
}

enum class StepKind : uint8_t { REJECT = 0, DONE = 1, NEXT = 2 };

// op_idx: 0 = 'F', 1 = 'L', 2 = 'R', 3 = 'M'
inline StepKind step_25314(const State& cur, int s, int op_idx, int K, bool canon, State& out) {
    const int m = cur.m;
    if (m < 1 || m > MAX_K || s < 0 || s >= m) {
        return StepKind::REJECT;
    }
    for (int a = 0; a < s; ++a) {
        if (cur.md1[a] <= s) {
            return StepKind::REJECT;
        }
    }
    if (op_idx == 3 && m + 1 > K) {
        return StepKind::REJECT;
    }
    if (op_idx == 0 && m == 1) {
        return StepKind::DONE;
    }

    int m_new = m;
    int dv = s;
    std::array<int, MAX_K + 2> div_map{};
    std::array<int, MAX_K + 1> slot_src{};

    if (op_idx == 0) { // 'F'
        m_new = m - 1;
        dv = s;
        for (int d = 0; d <= m; ++d) div_map[d] = (d <= s) ? d : (d - 1);
        int idx = 0;
        for (int a = 0; a < m; ++a) {
            if (a != s) slot_src[idx++] = a;
        }
    } else if (op_idx == 1) { // 'L'
        m_new = m;
        dv = s;
        for (int d = 0; d <= m; ++d) div_map[d] = d;
        for (int a = 0; a < m; ++a) slot_src[a] = a;
    } else if (op_idx == 2) { // 'R'
        m_new = m;
        dv = s + 1;
        for (int d = 0; d <= m; ++d) div_map[d] = d;
        for (int a = 0; a < m; ++a) slot_src[a] = a;
    } else { // 'M'
        m_new = m + 1;
        dv = s + 1;
        for (int d = 0; d <= m; ++d) div_map[d] = (d <= s) ? d : (d + 1);
        for (int a = 0; a <= s; ++a) slot_src[a] = a;
        slot_src[s + 1] = s;
        for (int a = s + 1; a < m; ++a) slot_src[a + 1] = a;
    }

    if (m_new < 1 || m_new > MAX_K) {
        return StepKind::REJECT;
    }
    out.m = m_new;
    for (int d = 0; d <= m_new; ++d) {
        out.r1[d] = 0;
        out.md2[d] = INF_PACK;
    }
    for (int a = 0; a < m_new; ++a) {
        out.md1[a] = INF_PACK;
    }

    for (int d = 0; d <= m; ++d) {
        int nd = div_map[d];
        if (cur.r1[d]) out.r1[nd] = 1;
        if (cur.md2[d] < INF_PACK) {
            int nd2 = div_map[cur.md2[d]];
            if (nd2 < nd && nd2 < out.md2[nd]) {
                out.md2[nd] = static_cast<uint8_t>(nd2);
            }
        }
    }

    for (int na = 0; na < m_new; ++na) {
        int oa = slot_src[na];
        if (cur.md1[oa] < INF_PACK) {
            int nd1 = div_map[cur.md1[oa]];
            if (nd1 > na && nd1 < out.md1[na]) {
                out.md1[na] = static_cast<uint8_t>(nd1);
            }
        }
    }

    for (int od1 = s + 1; od1 <= m; ++od1) {
        if (cur.md2[od1] < INF_PACK) {
            int nd2 = div_map[cur.md2[od1]];
            int nd1 = div_map[od1];
            for (int na = nd2; na < dv; ++na) {
                if (nd1 < out.md1[na]) {
                    out.md1[na] = static_cast<uint8_t>(nd1);
                }
            }
        }
        if (cur.r1[od1]) {
            int nd1 = div_map[od1];
            if (dv < nd1 && dv < out.md2[nd1]) {
                out.md2[nd1] = static_cast<uint8_t>(dv);
            }
        }
    }

    if (1 <= dv && dv <= m_new - 1) {
        out.r1[dv] = 1;
    }

    // Boundary cleanup (both RAW and CANON modes)
    out.r1[0] = 0;
    out.r1[m_new] = 0;
    out.md2[0] = INF_PACK;
    out.md2[m_new] = INF_PACK;
    for (int d = 0; d <= m_new; ++d) {
        if (out.md2[d] >= d) out.md2[d] = INF_PACK;
    }
    for (int a = 0; a < m_new; ++a) {
        if (out.md1[a] >= m_new || out.md1[a] <= a) out.md1[a] = INF_PACK;
    }

    if (canon) {
        canonicalize_in_place(out);
    }

    return StepKind::NEXT;
}

// Fast open-addressing flat hash map u128 -> uint32_t
class FlatHashMap128 {
public:
    explicit FlatHashMap128(size_t initial_cap = 1024) {
        size_t cap = 1;
        while (cap < initial_cap) cap <<= 1;
        keys_.assign(cap, EMPTY_KEY);
        vals_.assign(cap, 0);
        mask_ = cap - 1;
    }

    uint32_t get_or_insert(u128 key, uint32_t next_val, bool& inserted) {
        if ((size_ + 1) * 10 >= keys_.size() * 7) {
            rehash(keys_.size() * 2);
        }
        size_t idx = hash128(key) & mask_;
        while (true) {
            u128 k = keys_[idx];
            if (k == key) {
                inserted = false;
                return vals_[idx];
            }
            if (k == EMPTY_KEY) {
                keys_[idx] = key;
                vals_[idx] = next_val;
                ++size_;
                inserted = true;
                return next_val;
            }
            idx = (idx + 1) & mask_;
        }
    }

    bool find(u128 key, uint32_t& out_val) const {
        size_t idx = hash128(key) & mask_;
        while (true) {
            u128 k = keys_[idx];
            if (k == key) {
                out_val = vals_[idx];
                return true;
            }
            if (k == EMPTY_KEY) return false;
            idx = (idx + 1) & mask_;
        }
    }

private:
    static constexpr u128 EMPTY_KEY = ~static_cast<u128>(0);

    static inline size_t hash128(u128 x) {
        uint64_t lo = static_cast<uint64_t>(x);
        uint64_t hi = static_cast<uint64_t>(x >> 64);
        lo ^= hi + 0x9e3779b97f4a7c15ULL + (lo << 6) + (lo >> 2);
        lo ^= lo >> 33;
        lo *= 0xff51afd7ed558ccdULL;
        lo ^= lo >> 33;
        lo *= 0xc4ceb9fe1a85ec53ULL;
        lo ^= lo >> 33;
        return static_cast<size_t>(lo);
    }

    void rehash(size_t new_cap) {
        std::vector<u128> old_keys = std::move(keys_);
        std::vector<uint32_t> old_vals = std::move(vals_);
        keys_.assign(new_cap, EMPTY_KEY);
        vals_.assign(new_cap, 0);
        mask_ = new_cap - 1;
        for (size_t i = 0; i < old_keys.size(); ++i) {
            if (old_keys[i] != EMPTY_KEY) {
                size_t idx = hash128(old_keys[i]) & mask_;
                while (keys_[idx] != EMPTY_KEY) idx = (idx + 1) & mask_;
                keys_[idx] = old_keys[i];
                vals_[idx] = old_vals[i];
            }
        }
    }

    std::vector<u128> keys_;
    std::vector<uint32_t> vals_;
    size_t mask_ = 0;
    size_t size_ = 0;
};

struct Graph {
    int K = 0;
    bool canon = true;
    std::vector<u128> packed_states;
    std::vector<uint64_t> row_ptr;
    std::vector<uint32_t> col_idx;
    std::vector<uint8_t> done_cnt;
    FlatHashMap128 index_map;
};

Graph build_graph(int K, bool canon) {
    Graph g;
    g.K = K;
    g.canon = canon;
    State s0 = make_initial_state();
    if (canon) canonicalize_in_place(s0);
    u128 p0 = pack_state(s0);

    bool ins = false;
    g.index_map.get_or_insert(p0, 0, ins);
    g.packed_states.push_back(p0);
    g.row_ptr.push_back(0);

    State nxt{};
    for (size_t u = 0; u < g.packed_states.size(); ++u) {
        State cur = unpack_state(g.packed_states[u]);
        uint8_t dcnt = 0;
        for (int s = 0; s < cur.m; ++s) {
            for (int op = 0; op < 4; ++op) {
                StepKind kind = step_25314(cur, s, op, K, canon, nxt);
                if (kind == StepKind::DONE) {
                    ++dcnt;
                } else if (kind == StepKind::NEXT) {
                    u128 pn = pack_state(nxt);
                    bool inserted = false;
                    uint32_t v = g.index_map.get_or_insert(
                        pn, static_cast<uint32_t>(g.packed_states.size()), inserted);
                    if (inserted) {
                        g.packed_states.push_back(pn);
                    }
                    g.col_idx.push_back(v);
                }
            }
        }
        g.done_cnt.push_back(dcnt);
        g.row_ptr.push_back(g.col_idx.size());
    }
    return g;
}

void verify_startup_enumeration() {
    constexpr uint64_t EXPECTED[10] = {
        1ULL, 2ULL, 6ULL, 24ULL, 119ULL, 694ULL, 4578ULL, 33184ULL, 258757ULL, 2136978ULL
    };
    // K = 6 suffices to be 100% exact up to N = 12 (max open slots <= floor((10+1)/2) = 5 <= 6).
    for (bool canon : {false, true}) {
        Graph g = build_graph(6, canon);
        const size_t M = g.packed_states.size();
        std::vector<u128> dp(M, 0), ndp(M, 0);
        dp[0] = 1;
        for (int n = 1; n <= 10; ++n) {
            u128 total_done = 0;
            std::fill(ndp.begin(), ndp.end(), 0);
            for (size_t u = 0; u < M; ++u) {
                if (dp[u] == 0) continue;
                total_done += dp[u] * g.done_cnt[u];
                for (uint64_t e = g.row_ptr[u]; e < g.row_ptr[u + 1]; ++e) {
                    ndp[g.col_idx[e]] += dp[u];
                }
            }
            if (total_done != EXPECTED[n - 1]) {
                std::ostringstream oss;
                oss << "Self-test FAILED at n=" << n << " (canon=" << canon
                    << "): got " << static_cast<uint64_t>(total_done)
                    << ", expected " << EXPECTED[n - 1];
                throw std::runtime_error(oss.str());
            }
            dp.swap(ndp);
        }
    }
}

struct CertResult {
    uint64_t q = 0;
    uint64_t p = 0;
    std::vector<uint32_t> active_nodes; // indices into g.packed_states
    std::vector<uint64_t> v;            // size == active_nodes.size(), entries in [1, q]
    double spectral_est = 0.0;
};

std::vector<double> power_iteration_subset(
    const Graph& g, const std::vector<uint8_t>& in_sub, double& out_lambda,
    const std::vector<double>* warm_start = nullptr, int max_iters = 800, double tol = 1e-13) {
    const size_t M = g.packed_states.size();
    std::vector<double> x(M, 0.0), y(M, 0.0);
    double init_max = 0.0;
    for (size_t u = 0; u < M; ++u) {
        if (in_sub[u]) {
            x[u] = (warm_start && (*warm_start)[u] > 0.0) ? (*warm_start)[u] : 1.0;
            if (x[u] > init_max) init_max = x[u];
        }
    }
    if (init_max > 0.0) {
        const double inv0 = 1.0 / init_max;
        for (size_t u = 0; u < M; ++u) {
            if (in_sub[u]) x[u] *= inv0;
        }
    }

    double lambda = 1.0;
    for (int it = 0; it < max_iters; ++it) {
        double max_y = 0.0;
        double min_ratio = 1e100;
        double max_ratio = 0.0;
#ifdef _OPENMP
#pragma omp parallel for schedule(static) reduction(max : max_y, max_ratio) reduction(min : min_ratio)
#endif
        for (size_t u = 0; u < M; ++u) {
            if (!in_sub[u]) continue;
            double sum = 0.0;
            const uint64_t beg = g.row_ptr[u];
            const uint64_t end = g.row_ptr[u + 1];
            for (uint64_t e = beg; e < end; ++e) {
                uint32_t w = g.col_idx[e];
                if (in_sub[w]) sum += x[w];
            }
            y[u] = sum;
            if (sum > max_y) max_y = sum;
            if (x[u] > 0.0) {
                double r = sum / x[u];
                if (r < min_ratio) min_ratio = r;
                if (r > max_ratio) max_ratio = r;
            }
        }
        if (max_y <= 0.0) break;
        lambda = max_y;
        const double inv = 1.0 / max_y;
        double renorm = 0.0;
#ifdef _OPENMP
#pragma omp parallel for schedule(static) reduction(max : renorm)
#endif
        for (size_t u = 0; u < M; ++u) {
            if (!in_sub[u]) continue;
            x[u] = 0.96875 * (y[u] * inv) + 0.03125 * x[u];
            if (x[u] > renorm) renorm = x[u];
        }
        const double inv2 = 1.0 / renorm;
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (size_t u = 0; u < M; ++u) {
            if (in_sub[u]) x[u] *= inv2;
        }
        if (it > 10 && (max_ratio - min_ratio) / max_ratio < tol) {
            break;
        }
    }
    out_lambda = lambda;
    return x;
}

CertResult eval_candidate_subset(
    const Graph& g, const std::vector<uint8_t>& in_sub, const std::vector<double>& x,
    uint64_t scale_q, double lambda) {
    const size_t M = g.packed_states.size();
    CertResult res;
    res.q = scale_q;
    res.spectral_est = lambda;
    std::vector<uint64_t> full_v(M, 0);
    for (size_t u = 0; u < M; ++u) {
        if (!in_sub[u]) continue;
        double scaled = std::round(x[u] * static_cast<double>(scale_q));
        if (scaled < 1.0) scaled = 1.0;
        if (scaled > static_cast<double>(scale_q)) scaled = static_cast<double>(scale_q);
        uint64_t vu = static_cast<uint64_t>(scaled);
        full_v[u] = vu;
        res.active_nodes.push_back(static_cast<uint32_t>(u));
        res.v.push_back(vu);
    }
    if (res.active_nodes.empty() || full_v[0] == 0) {
        res.p = 0;
        return res;
    }
    u128 min_p = ~static_cast<u128>(0);
    for (uint32_t u : res.active_nodes) {
        u128 av_u = 0;
        for (uint64_t e = g.row_ptr[u]; e < g.row_ptr[u + 1]; ++e) {
            av_u += full_v[g.col_idx[e]];
        }
        u128 ratio = (static_cast<u128>(scale_q) * av_u) / full_v[u];
        if (ratio < min_p) min_p = ratio;
    }
    res.p = static_cast<uint64_t>(min_p);
    return res;
}

CertResult solve_eigenvector(const Graph& g, uint64_t scale_q, bool require_full_support = false) {
    const size_t M = g.packed_states.size();
    std::vector<uint8_t> all_in(M, 1);
    double full_lambda = 0.0;
    std::vector<double> x_full = power_iteration_subset(g, all_in, full_lambda);
    CertResult best = eval_candidate_subset(g, all_in, x_full, scale_q, full_lambda);

    if (require_full_support) {
        return best;
    }

    double min_x = 1.0;
    for (double val : x_full) {
        if (val < min_x) min_x = val;
    }
    // When min_x * scale_q < 10^6, tiny corner states suffer integer quantization loss;
    // pruning the microscopic tail (x_u < eta, keeping lookup_v = 0 outside active_nodes)
    // eliminates clamping/rounding loss while preserving >99.99999% of spectral radius.
    if (min_x * static_cast<double>(scale_q) < 1e7) {
        for (double eta : {1e-9, 1e-8, 1e-7, 1e-6, 5e-6}) {
            std::vector<uint8_t> sub = all_in;
            std::vector<double> x_cur = x_full;
            double lam_cur = full_lambda;
            bool valid = true;
            for (int round = 0; round < 8; ++round) {
                size_t dropped = 0;
                size_t kept = 0;
                for (size_t u = 0; u < M; ++u) {
                    if (sub[u]) {
                        if (x_cur[u] < eta) {
                            sub[u] = 0;
                            ++dropped;
                        } else {
                            ++kept;
                        }
                    }
                }
                if (!sub[0] || kept == 0) {
                    valid = false;
                    break;
                }
                if (dropped == 0 && round > 0) break;
                x_cur = power_iteration_subset(g, sub, lam_cur, &x_cur, 30, 1e-12);
            }
            if (!valid) continue;
            x_cur = power_iteration_subset(g, sub, lam_cur, &x_cur, 400, 1e-13);
            CertResult cand = eval_candidate_subset(g, sub, x_cur, scale_q, lam_cur);
            cand.spectral_est = full_lambda;
            if (cand.p > best.p) {
                best = std::move(cand);
            }
        }
    }
    return best;
}

std::string format_lb9(uint64_t p, uint64_t q) {
    u128 trunc9 = (static_cast<u128>(p) * 1000000000ULL) / q;
    uint64_t whole = static_cast<uint64_t>(trunc9 / 1000000000ULL);
    uint64_t frac = static_cast<uint64_t>(trunc9 % 1000000000ULL);
    std::ostringstream oss;
    oss << whole << "." << std::setw(9) << std::setfill('0') << frac;
    return oss.str();
}

void write_cert(const std::string& path, const Graph& g, const CertResult& cert) {
    std::ofstream out(path);
    if (!out) {
        throw std::runtime_error("Cannot open output cert file: " + path);
    }
    std::string buf;
    buf.reserve(1 << 20);

    auto flush_if_needed = [&]() {
        if (buf.size() >= (1 << 20)) {
            out.write(buf.data(), static_cast<std::streamsize>(buf.size()));
            buf.clear();
        }
    };
    auto append_int = [&](uint64_t val) {
        buf += std::to_string(val);
    };

    buf += "IE25314_CERT_V1\n";
    buf += (g.canon ? "CANON " : "RAW ");
    append_int(static_cast<uint64_t>(g.K));
    buf += ' ';
    append_int(cert.active_nodes.size());
    buf += ' ';
    append_int(cert.p);
    buf += ' ';
    append_int(cert.q);
    buf += '\n';

    for (size_t idx = 0; idx < cert.active_nodes.size(); ++idx) {
        State st = unpack_state(g.packed_states[cert.active_nodes[idx]]);
        append_int(static_cast<uint64_t>(st.m));
        for (int d = 0; d <= st.m; ++d) {
            buf += ' ';
            buf += (st.r1[d] ? '1' : '0');
        }
        for (int d = 0; d <= st.m; ++d) {
            buf += ' ';
            int val = (st.md2[d] >= INF_PACK) ? INF_CERT : static_cast<int>(st.md2[d]);
            append_int(static_cast<uint64_t>(val));
        }
        for (int a = 0; a < st.m; ++a) {
            buf += ' ';
            int val = (st.md1[a] >= INF_PACK) ? INF_CERT : static_cast<int>(st.md1[a]);
            append_int(static_cast<uint64_t>(val));
        }
        buf += ' ';
        append_int(cert.v[idx]);
        buf += '\n';
        flush_if_needed();
    }
    if (!buf.empty()) {
        out.write(buf.data(), static_cast<std::streamsize>(buf.size()));
    }
    if (!out) {
        throw std::runtime_error("Error writing cert file: " + path);
    }
}

void write_state_json(std::ostream& out, const State& st) {
    out << "{\"m\":" << st.m << ",\"r1\":[";
    for (int d = 0; d <= st.m; ++d) {
        if (d) out << ",";
        out << static_cast<int>(st.r1[d]);
    }
    out << "],\"md2\":[";
    for (int d = 0; d <= st.m; ++d) {
        if (d) out << ",";
        out << ((st.md2[d] >= INF_PACK) ? INF_CERT : static_cast<int>(st.md2[d]));
    }
    out << "],\"md1\":[";
    for (int a = 0; a < st.m; ++a) {
        if (a) out << ",";
        out << ((st.md1[a] >= INF_PACK) ? INF_CERT : static_cast<int>(st.md1[a]));
    }
    out << "]}";
}

void export_lean_json(const std::string& path, int K) {
    Graph g_can = build_graph(K, true);
    Graph g_raw = build_graph(K, false);
    CertResult cert12 = solve_eigenvector(g_can, 1000000000000ULL, true);
    CertResult cert8 = solve_eigenvector(g_can, 100000000ULL, true); // UInt64-safe without u128!

    std::vector<uint32_t> raw_to_canon(g_raw.packed_states.size());
    for (size_t i = 0; i < g_raw.packed_states.size(); ++i) {
        State st = unpack_state(g_raw.packed_states[i]);
        canonicalize_in_place(st);
        uint32_t cidx = 0;
        if (!g_can.index_map.find(pack_state(st), cidx)) {
            throw std::runtime_error("Canonicalized raw state missing from canon graph!");
        }
        raw_to_canon[i] = cidx;
    }

    // Cross-check that pullback vector v_raw[i] = cert12.v[raw_to_canon[i]] achieves exact same p on g_raw!
    for (size_t i = 0; i < g_raw.packed_states.size(); ++i) {
        u128 av = 0;
        for (uint64_t e = g_raw.row_ptr[i]; e < g_raw.row_ptr[i + 1]; ++e) {
            av += cert12.v[raw_to_canon[g_raw.col_idx[e]]];
        }
        if (static_cast<u128>(cert12.q) * av <
            static_cast<u128>(cert12.p) * cert12.v[raw_to_canon[i]]) {
            throw std::runtime_error("Pullback CW check failed on raw graph!");
        }
    }

    uint64_t g12 = std::gcd(cert12.p, cert12.q);
    uint64_t g8 = std::gcd(cert8.p, cert8.q);

    std::ofstream out(path);
    if (!out) throw std::runtime_error("Cannot open Lean JSON path: " + path);

    out << "{\n"
        << "  \"pattern\": \"25314\",\n"
        << "  \"K\": " << K << ",\n"
        << "  \"num_canon\": " << g_can.packed_states.size() << ",\n"
        << "  \"num_raw\": " << g_raw.packed_states.size() << ",\n"
        << "  \"s0_canon_idx\": 0,\n"
        << "  \"s0_raw_idx\": 0,\n"
        << "  \"p\": " << cert12.p << ",\n"
        << "  \"q\": " << cert12.q << ",\n"
        << "  \"num\": " << (cert12.p / g12) << ",\n"
        << "  \"den\": " << (cert12.q / g12) << ",\n"
        << "  \"lb_9\": \"" << format_lb9(cert12.p, cert12.q) << "\",\n"
        << "  \"p_1e8\": " << cert8.p << ",\n"
        << "  \"q_1e8\": " << cert8.q << ",\n"
        << "  \"num_1e8\": " << (cert8.p / g8) << ",\n"
        << "  \"den_1e8\": " << (cert8.q / g8) << ",\n"
        << "  \"lb_9_1e8\": \"" << format_lb9(cert8.p, cert8.q) << "\",\n"
        << "  \"canon_v\": [";
    for (size_t i = 0; i < cert12.v.size(); ++i) {
        if (i) out << ",";
        out << cert12.v[i];
    }
    out << "],\n  \"canon_v_1e8\": [";
    for (size_t i = 0; i < cert8.v.size(); ++i) {
        if (i) out << ",";
        out << cert8.v[i];
    }
    out << "],\n  \"raw_to_canon\": [";
    for (size_t i = 0; i < raw_to_canon.size(); ++i) {
        if (i) out << ",";
        out << raw_to_canon[i];
    }
    out << "],\n  \"canon_states\": [\n";
    for (size_t i = 0; i < g_can.packed_states.size(); ++i) {
        out << "    ";
        write_state_json(out, unpack_state(g_can.packed_states[i]));
        if (i + 1 < g_can.packed_states.size()) out << ",";
        out << "\n";
    }
    out << "  ],\n  \"raw_states\": [\n";
    for (size_t i = 0; i < g_raw.packed_states.size(); ++i) {
        out << "    ";
        write_state_json(out, unpack_state(g_raw.packed_states[i]));
        if (i + 1 < g_raw.packed_states.size()) out << ",";
        out << "\n";
    }
    out << "  ]\n}\n";
}

} // namespace

int main(int argc, char** argv) {
    try {
        verify_startup_enumeration();

        if (argc == 2 && std::string(argv[1]) == "--check-enum") {
            std::cout << "ENUM_CHECK_PASS Av_1..10(25314) matched [1,2,6,24,119,694,4578,33184,258757,2136978] in RAW and CANON modes\n";
            return 0;
        }

        if (argc == 4 && std::string(argv[1]) == "--export-lean") {
            int K = std::stoi(argv[2]);
            std::string json_path = argv[3];
            export_lean_json(json_path, K);
            std::cout << "LEAN_JSON_EXPORTED K=" << K << " path=" << json_path << "\n";
            return 0;
        }

        if (argc != 4) {
            std::cerr << "Usage:\n"
                      << "  " << argv[0] << " --check-enum\n"
                      << "  " << argv[0] << " <raw|canon> <K> <cert_out_path>\n"
                      << "  " << argv[0] << " --export-lean <K> <json_out_path>\n";
            return 1;
        }

        std::string mode_str = argv[1];
        bool canon = false;
        if (mode_str == "canon" || mode_str == "CANON") {
            canon = true;
        } else if (mode_str == "raw" || mode_str == "RAW") {
            canon = false;
        } else {
            std::cerr << "Invalid mode '" << mode_str << "' (expected raw or canon)\n";
            return 1;
        }

        int K = std::stoi(argv[2]);
        if (K < 1 || K > MAX_K) {
            std::cerr << "K must be in 1.." << MAX_K << "\n";
            return 1;
        }
        std::string out_path = argv[3];

        auto t0 = std::chrono::steady_clock::now();
        Graph g = build_graph(K, canon);
        auto t1 = std::chrono::steady_clock::now();
        CertResult cert = solve_eigenvector(g, 1000000000000ULL);
        auto t2 = std::chrono::steady_clock::now();
        write_cert(out_path, g, cert);
        auto t3 = std::chrono::steady_clock::now();

        uint64_t gcd_pq = std::gcd(cert.p, cert.q);
        double build_s = std::chrono::duration<double>(t1 - t0).count();
        double solve_s = std::chrono::duration<double>(t2 - t1).count();
        double write_s = std::chrono::duration<double>(t3 - t2).count();

        std::cout << "SOLVED mode=" << (canon ? "CANON" : "RAW")
                  << " K=" << K
                  << " M_total=" << g.packed_states.size()
                  << " M_cert=" << cert.active_nodes.size()
                  << " edges=" << g.col_idx.size()
                  << " lb_9=" << format_lb9(cert.p, cert.q)
                  << " eig_est=" << std::fixed << std::setprecision(9) << cert.spectral_est
                  << " p=" << cert.p << " q=" << cert.q
                  << " num=" << (cert.p / gcd_pq) << " den=" << (cert.q / gcd_pq)
                  << " build_s=" << std::setprecision(3) << build_s
                  << " solve_s=" << solve_s
                  << " write_s=" << write_s << "\n";
        return 0;
    } catch (const std::exception& ex) {
        std::cerr << "ERROR: " << ex.what() << "\n";
        return 1;
    }
}
