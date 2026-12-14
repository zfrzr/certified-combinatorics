// ie31524_solver.cpp
// Dominance-Canonicalized Insertion Encoding IE_K(35142) Spectral Lower-Bound Solver
// for Av(31524) = Av(35142)^C (OEIS A256196).
//
// Mathematical link: value-complementation pi^C(i) = n + 1 - pi(i) is a length-preserving
// bijection Av_n(31524) <-> Av_n(35142), so s_n(31524) = s_n(35142) for all n >= 1 and
// L(31524) = L(35142). In value-insertion order 1..n, 35142 = (pos(3)<pos(5)<pos(1)<pos(4)<pos(2))
// admits an exact finite-state open-slot automaton IE_K(35142) whose online 3-rule dominance
// canonicalization collapses the state space from ~6.21^K to the exact labeled bisimulation
// quotient (~4.26^K: 16, 66, 277, 1174, 5006 for K=3..7).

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

constexpr int MAX_K = 12;

struct State {
    int m = 1;
    std::array<uint8_t, 16> r1{};
    std::array<uint8_t, 16> mx2{};
    std::array<uint16_t, 16> mask54{};
};

State make_initial_state() {
    State s{};
    s.m = 1;
    s.r1.fill(0);
    s.mx2.fill(0);
    s.mask54.fill(0);
    return s;
}

// Lossless u128 bit-packing for 1 <= m <= 12:
//   bits   0..3   : m (4 bits)
//   bits   4..15  : r1[1..11] (12 bits; r1[0]=r1[m]=0)
//   bits  16..59  : mx2[1..11] (11 * 4 = 44 bits; mx2[0]=mx2[m]=0)
//   bits  60..125 : mask54[b] bit a for 1 <= b < m, 0 <= a < b (66 bits)
inline u128 pack_state(const State& s) {
    u128 code = static_cast<u128>(s.m & 0xF);
    for (int d = 1; d < s.m; ++d) {
        if (s.r1[d]) code |= (static_cast<u128>(1) << (3 + d));
        code |= (static_cast<u128>(s.mx2[d] & 0xF) << (16 + 4 * (d - 1)));
    }
    for (int b = 1; b < s.m; ++b) {
        uint16_t msk = s.mask54[b];
        if (!msk) continue;
        int base = 60 + (b * (b - 1)) / 2;
        for (int a = 0; a < b; ++a) {
            if ((msk >> a) & 1u) {
                code |= (static_cast<u128>(1) << (base + a));
            }
        }
    }
    return code;
}

inline State unpack_state(u128 code) {
    State s{};
    s.m = static_cast<int>(code & 0xF);
    if (s.m < 1) s.m = 1;
    if (s.m > MAX_K) s.m = MAX_K;
    s.r1.fill(0);
    s.mx2.fill(0);
    s.mask54.fill(0);
    for (int d = 1; d < s.m; ++d) {
        s.r1[d] = static_cast<uint8_t>((code >> (3 + d)) & 1);
        s.mx2[d] = static_cast<uint8_t>((code >> (16 + 4 * (d - 1))) & 0xF);
    }
    for (int b = 1; b < s.m; ++b) {
        int base = 60 + (b * (b - 1)) / 2;
        uint16_t msk = 0;
        for (int a = 0; a < b; ++a) {
            if ((code >> (base + a)) & 1) {
                msk = static_cast<uint16_t>(msk | (1u << a));
            }
        }
        s.mask54[b] = msk;
    }
    return s;
}

inline void canonicalize_in_place(State& st) {
    const int m = st.m;
    bool changed = true;
    while (changed) {
        changed = false;
        // Rule 1: Interval-union transitivity of mx2
        for (int d = 1; d < m; ++d) {
            if (st.mx2[d] > d) {
                int lim = std::min<int>(st.mx2[d], m - 1);
                for (int e = d + 1; e <= lim; ++e) {
                    if (st.mx2[e] > st.mx2[d]) {
                        st.mx2[d] = st.mx2[e];
                        changed = true;
                    }
                }
            }
        }
        // Rule 2: Transitive slot-blocking closure on mask54
        for (int b = 1; b < m; ++b) {
            uint16_t mb = st.mask54[b];
            for (int a = 0; a < b; ++a) {
                if ((mb >> a) & 1u) {
                    uint16_t merged = static_cast<uint16_t>(mb | st.mask54[a]);
                    if (merged != mb) {
                        mb = merged;
                        st.mask54[b] = mb;
                        changed = true;
                    }
                }
            }
        }
        // Rule 3: Deferred-'3' closure across mx2[d]
        for (int d = 1; d < m; ++d) {
            if (st.mx2[d] > d) {
                for (int a = 1; a < d; ++a) {
                    uint16_t ma = st.mask54[a];
                    if (!ma) continue;
                    for (int c = 0; c < a; ++c) {
                        if ((ma >> c) & 1u) {
                            for (int b = d; b < st.mx2[d]; ++b) {
                                if (((st.mask54[b] >> c) & 1u) && !((st.mask54[b] >> a) & 1u)) {
                                    st.mask54[b] = static_cast<uint16_t>(st.mask54[b] | (1u << a));
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

enum class StepKind : uint8_t { REJECT = 0, DONE = 1, NEXT = 2 };

// op_idx: 0 = 'F', 1 = 'L', 2 = 'R', 3 = 'M'
inline StepKind step_35142(const State& cur, int s, int op_idx, int K, bool canon, State& out) {
    const int m = cur.m;
    if (m < 1 || m > MAX_K || s < 0 || s >= m) {
        return StepKind::REJECT;
    }
    if (cur.mask54[s] != 0) {
        return StepKind::REJECT;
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
        out.mx2[d] = 0;
    }
    for (int b = 0; b < m_new; ++b) {
        out.mask54[b] = 0;
    }

    for (int d = 0; d <= m; ++d) {
        int nd = div_map[d];
        if (cur.r1[d]) out.r1[nd] = 1;
        if (cur.mx2[d] > 0) {
            int nd2 = div_map[cur.mx2[d]];
            if (nd2 > nd && nd2 > out.mx2[nd]) {
                out.mx2[nd] = static_cast<uint8_t>(nd2);
            }
        }
    }

    for (int nb = 0; nb < m_new; ++nb) {
        int ob = slot_src[nb];
        uint16_t old_m = cur.mask54[ob];
        if (old_m) {
            uint16_t nm = 0;
            for (int na = 0; na < nb; ++na) {
                int oa = slot_src[na];
                if ((old_m >> oa) & 1u) {
                    nm = static_cast<uint16_t>(nm | (1u << na));
                }
            }
            out.mask54[nb] = nm;
        }
    }

    // Newly placed element at dv acting as '3' (left of existing '1' at od1 >= s+1)
    for (int od1 = s + 1; od1 <= m; ++od1) {
        if (cur.mx2[od1] > 0) {
            int nd1 = div_map[od1];
            int nd2 = div_map[cur.mx2[od1]];
            if (dv < nd1 && nd1 < nd2) {
                uint16_t a_bits = 0;
                for (int na = dv; na < nd1; ++na) {
                    a_bits = static_cast<uint16_t>(a_bits | (1u << na));
                }
                if (a_bits) {
                    for (int nb = nd1; nb < nd2; ++nb) {
                        out.mask54[nb] = static_cast<uint16_t>(out.mask54[nb] | a_bits);
                    }
                }
            }
        }
    }

    // Newly placed element at dv acting as '2' (right of existing '1' at od1 <= s)
    for (int od1 = 0; od1 <= s; ++od1) {
        if (cur.r1[od1]) {
            int nd1 = div_map[od1];
            if (dv > nd1 && dv > out.mx2[nd1]) {
                out.mx2[nd1] = static_cast<uint8_t>(dv);
            }
        }
    }

    if (1 <= dv && dv <= m_new - 1) {
        out.r1[dv] = 1;
    }

    // Boundary cleanup
    out.r1[0] = 0;
    out.r1[m_new] = 0;
    out.mx2[0] = 0;
    out.mx2[m_new] = 0;
    for (int d = 0; d <= m_new; ++d) {
        if (out.mx2[d] <= d || out.mx2[d] > m_new) out.mx2[d] = 0;
    }
    out.mask54[0] = 0;
    for (int b = 1; b < m_new; ++b) {
        out.mask54[b] = static_cast<uint16_t>(out.mask54[b] & ((1u << b) - 1u));
    }

    if (canon) {
        canonicalize_in_place(out);
    }

    return StepKind::NEXT;
}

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
};

Graph build_graph(int K, bool canon) {
    Graph g;
    g.K = K;
    g.canon = canon;
    FlatHashMap128 index_map;

    State s0 = make_initial_state();
    if (canon) canonicalize_in_place(s0);
    u128 p0 = pack_state(s0);

    bool ins = false;
    index_map.get_or_insert(p0, 0, ins);
    g.packed_states.push_back(p0);
    g.row_ptr.push_back(0);

    State nxt{};
    for (size_t u = 0; u < g.packed_states.size(); ++u) {
        State cur = unpack_state(g.packed_states[u]);
        uint8_t dcnt = 0;
        for (int s = 0; s < cur.m; ++s) {
            for (int op = 0; op < 4; ++op) {
                StepKind kind = step_35142(cur, s, op, K, canon, nxt);
                if (kind == StepKind::DONE) {
                    ++dcnt;
                } else if (kind == StepKind::NEXT) {
                    u128 pn = pack_state(nxt);
                    bool inserted = false;
                    uint32_t v = index_map.get_or_insert(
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

bool brute_avoids_31524(const std::vector<int>& p) {
    const int n = static_cast<int>(p.size());
    for (int i1 = 0; i1 < n; ++i1) {
        for (int i2 = i1 + 1; i2 < n; ++i2) {
            if (!(p[i2] < p[i1])) continue;
            for (int i3 = i2 + 1; i3 < n; ++i3) {
                if (!(p[i1] < p[i3])) continue;
                for (int i4 = i3 + 1; i4 < n; ++i4) {
                    if (!(p[i2] < p[i4] && p[i4] < p[i1])) continue;
                    for (int i5 = i4 + 1; i5 < n; ++i5) {
                        if (p[i1] < p[i5] && p[i5] < p[i3]) return false;
                    }
                }
            }
        }
    }
    return true;
}

void verify_startup_enumeration() {
    // 1) Independent brute-force check for n = 1..8 against OEIS A256196
    constexpr uint64_t EXPECTED_12[12] = {
        1ULL, 2ULL, 6ULL, 24ULL, 119ULL, 694ULL,
        4579ULL, 33216ULL, 259401ULL, 2147525ULL, 18632512ULL, 167969934ULL
    };
    for (int n = 1; n <= 8; ++n) {
        std::vector<int> perm(n);
        std::iota(perm.begin(), perm.end(), 1);
        uint64_t cnt = 0;
        do {
            if (brute_avoids_31524(perm)) ++cnt;
        } while (std::next_permutation(perm.begin(), perm.end()));
        if (cnt != EXPECTED_12[n - 1]) {
            throw std::runtime_error("Brute-force Av_n(31524) mismatch at n=" + std::to_string(n));
        }
    }

    // 2) Exact IE_6(35142) DP check for n = 1..12 in both RAW and CANON modes
    for (bool canon : {false, true}) {
        Graph g = build_graph(6, canon);
        const size_t M = g.packed_states.size();
        std::vector<u128> dp(M, 0), ndp(M, 0);
        dp[0] = 1;
        for (int n = 1; n <= 12; ++n) {
            u128 total_done = 0;
            std::fill(ndp.begin(), ndp.end(), 0);
            for (size_t u = 0; u < M; ++u) {
                if (dp[u] == 0) continue;
                total_done += dp[u] * g.done_cnt[u];
                for (uint64_t e = g.row_ptr[u]; e < g.row_ptr[u + 1]; ++e) {
                    ndp[g.col_idx[e]] += dp[u];
                }
            }
            if (total_done != EXPECTED_12[n - 1]) {
                throw std::runtime_error("IE_6(35142) DP mismatch at n=" + std::to_string(n));
            }
            dp.swap(ndp);
        }
    }
}

struct CertResult {
    uint64_t q = 0;
    uint64_t p = 0;
    std::vector<uint32_t> active_nodes;
    std::vector<uint64_t> v;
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

CertResult solve_eigenvector(const Graph& g, uint64_t scale_q) {
    const size_t M = g.packed_states.size();
    std::vector<uint8_t> all_in(M, 1);
    double full_lambda = 0.0;
    std::vector<double> x_full = power_iteration_subset(g, all_in, full_lambda);
    CertResult best = eval_candidate_subset(g, all_in, x_full, scale_q, full_lambda);

    double min_x = 1.0;
    for (double val : x_full) {
        if (val < min_x) min_x = val;
    }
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
    if (!out) throw std::runtime_error("Cannot open output cert file: " + path);
    std::string buf;
    buf.reserve(1 << 20);

    auto flush_if_needed = [&]() {
        if (buf.size() >= (1 << 20)) {
            out.write(buf.data(), static_cast<std::streamsize>(buf.size()));
            buf.clear();
        }
    };

    buf += "IE31524_CERT_V1\n";
    buf += (g.canon ? "CANON " : "RAW ");
    buf += std::to_string(g.K) + " " + std::to_string(cert.active_nodes.size()) + " " +
           std::to_string(cert.p) + " " + std::to_string(cert.q) + "\n";

    for (size_t idx = 0; idx < cert.active_nodes.size(); ++idx) {
        State st = unpack_state(g.packed_states[cert.active_nodes[idx]]);
        buf += std::to_string(st.m);
        for (int d = 0; d <= st.m; ++d) {
            buf += ' ';
            buf += (st.r1[d] ? '1' : '0');
        }
        for (int d = 0; d <= st.m; ++d) {
            buf += ' ';
            buf += std::to_string(st.mx2[d]);
        }
        for (int b = 0; b < st.m; ++b) {
            buf += ' ';
            buf += std::to_string(st.mask54[b]);
        }
        buf += ' ';
        buf += std::to_string(cert.v[idx]);
        buf += '\n';
        flush_if_needed();
    }
    if (!buf.empty()) {
        out.write(buf.data(), static_cast<std::streamsize>(buf.size()));
    }
    if (!out) throw std::runtime_error("Error writing cert file: " + path);
}

} // namespace

int main(int argc, char** argv) {
    try {
        verify_startup_enumeration();

        if (argc == 2 && std::string(argv[1]) == "--check-enum") {
            std::cout << "ENUM_CHECK_PASS Av_1..8(31524) brute-force & IE_6(35142) n=1..12 matched [1,2,6,24,119,694,4579,33216,259401,2147525,18632512,167969934]\n";
            return 0;
        }

        if (argc != 4) {
            std::cerr << "Usage:\n"
                      << "  " << argv[0] << " --check-enum\n"
                      << "  " << argv[0] << " <raw|canon> <K> <cert_out_path>\n";
            return 1;
        }

        std::string mode_str = argv[1];
        bool canon = false;
        if (mode_str == "canon" || mode_str == "CANON") {
            canon = true;
        } else if (mode_str == "raw" || mode_str == "RAW") {
            canon = false;
        } else {
            std::cerr << "Invalid mode '" << mode_str << "'\n";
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
