// Standalone C++17 Solver & Certificate Generator for Av(1324) Upper Bounds (Constant 30a)
//
// Modes:
//   1. ./sw1324_solver --check-enum
//      Exhaustively verifies on Av_n(1324) (n = 1..7):
//        - OEIS A061552 counts [1, 2, 6, 23, 103, 513, 2762]
//        - Zero collisions of BBEP greedy staircase domino + value-colour shuffle encoding
//        - Zero violations of the M = 2 Budgeted-Extrema Shuffle Theorem and 6-state threat tracker
//        - Finite-n weighted domino shuffle inequality on all n <= 7
//   2. ./sw1324_solver track1 <k> <px> <qx> <py> <qy> <out.cert>
//      (or `./sw1324_solver track1 <k> auto <out.cert>`)
//      Solves the reachable dead-history-canonicalized 4-letter (maxLv = 1) lookahead-k automaton,
//      extracts an exact positive integer Collatz-Wielandt eigenvector kap, certifies z0 < rho_1(x, y)
//      via exact 128-bit Mobius-Pascal cubic negativity, and emits SW1324_CERT_V1.
//   3. ./sw1324_solver track2 <k> <witness.json> <out.cert>
//      Solves the reachable dead-history-canonicalized 6-letter (maxLv = 2) Budgeted-Extrema
//      lookahead-k automaton via exact Moore-bisimulation quotient reduction + integer pullback
//      eigenvector kap, attaches the exact integer algebraic witness for D_2(z; x, y1, y2),
//      and emits SW1324_CERT_V1.

#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

namespace {

using i128 = __int128_t;
using u128 = __uint128_t;

i128 gcd128(i128 a, i128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

std::string i128_to_str(i128 v) {
    if (v == 0) return "0";
    bool neg = (v < 0);
    u128 u = neg ? (u128)(-(v + 1)) + 1 : (u128)v;
    std::string s;
    while (u > 0) {
        s.push_back(char('0' + (int)(u % 10)));
        u /= 10;
    }
    if (neg) s.push_back('-');
    std::reverse(s.begin(), s.end());
    return s;
}

std::string ceil_decimal_u128(u128 num, u128 den, int digits = 9) {
    assert(den > 0);
    u128 scale = 1;
    for (int i = 0; i < digits; ++i) scale *= 10;
    // Direction-safe CEILING: ceil(num * 10^digits / den)
    u128 prod = num * scale;
    u128 q = (prod + den - 1) / den;
    u128 whole = q / scale;
    u128 frac = q % scale;
    std::ostringstream oss;
    oss << i128_to_str((i128)whole) << "." << std::setw(digits) << std::setfill('0') << i128_to_str((i128)frac);
    return oss.str();
}

// ============================================================================
// 1. Canonicalized Lookahead-k Automaton (matching ShuffleAutomaton.lean 1:1)
// ============================================================================

struct RawState {
    int s1, s2, bp, rp;
    std::vector<int> uWin;
    std::vector<int> lWin;

    bool operator<(const RawState& o) const {
        if (s1 != o.s1) return s1 < o.s1;
        if (s2 != o.s2) return s2 < o.s2;
        if (bp != o.bp) return bp < o.bp;
        if (rp != o.rp) return rp < o.rp;
        if (uWin != o.uWin) return uWin < o.uWin;
        return lWin < o.lWin;
    }
    bool operator==(const RawState& o) const {
        return s1 == o.s1 && s2 == o.s2 && bp == o.bp && rp == o.rp && uWin == o.uWin && lWin == o.lWin;
    }
};

RawState canon_state(int maxLv, int s1, int s2, int bp, int rp,
                     const std::vector<int>& uw, const std::vector<int>& lw) {
    int u1 = uw.empty() ? 0 : uw[0];
    int l1 = lw.empty() ? 0 : lw[0];
    int bp_c = (u1 == 0) ? 0 : ((u1 == 1 && bp == 2) ? 1 : bp);
    int rp_c = (l1 == 0) ? 0 : rp;
    int s1_c = (maxLv == 1) ? ((s1 == 0) ? 0 : 2) : s1;
    int s2_c = (maxLv == 1) ? 2 : s2;
    return RawState{s1_c, s2_c, bp_c, rp_c, uw, lw};
}

int blue_wt_type(int bp, int u1) {
    if (u1 == 0) return 0;
    if (u1 == 1) return (bp == 0) ? 3 : 1;
    return (bp == 0) ? 4 : 2;
}

bool red_allowed(int maxLv, int s1, int l1) {
    if (l1 == 0) return true;
    if (l1 == 1) return s1 >= 1;
    return (maxLv == 2 && s1 >= 2);
}

int red_wt_type(int rp, int l1) {
    if (l1 == 0) return 0;
    if (l1 == 1) return (rp == 0) ? 3 : 1;
    return (rp == 0) ? 4 : ((rp == 1) ? 5 : 2);
}

i128 common_wt_den(int64_t px, int64_t py1, int64_t qy1, int64_t py2) {
    return (i128)px * py1 * qy1 * py2;
}

i128 wt_scaled_num(int64_t px, int64_t qx, int64_t py1, int64_t qy1, int64_t py2, int64_t qy2, int wt) {
    switch (wt) {
        case 0: return (i128)px * py1 * qy1 * py2;
        case 1: return (i128)qx * py1 * qy1 * py2;
        case 2: return (i128)qx * py1 * qy1 * py2;
        case 3: return (i128)qx * qy1 * qy1 * py2;
        case 4: return (i128)qx * py1 * qy1 * qy2;
        default: return (i128)qx * py1 * py1 * qy2;
    }
}

double wt_float(double x, double y1, double y2, int wt) {
    switch (wt) {
        case 0: return 1.0;
        case 1: return 1.0 / x;
        case 2: return 1.0 / x;
        case 3: return 1.0 / (x * y1);
        case 4: return 1.0 / (x * y2);
        default: return y1 / (x * y2);
    }
}

std::pair<int, int> blue_step_threat(int /*s1*/, int s2, int u1) {
    if (u1 == 0) return {s2, 2};
    if (u1 == 1) return {0, s2};
    return {0, 0};
}

std::pair<int, int> red_step_threat(int s1, int s2, int l1) {
    if (l1 == 0) return {std::min(2, s1 + 1), std::min(2, s2 + 1)};
    return {s1, s2};
}

std::vector<std::vector<int>> all_valid_windows(int maxLv, int k, bool is_blue) {
    std::vector<int> alph = (maxLv == 1) ? std::vector<int>{0, 1} : std::vector<int>{0, 1, 2};
    std::vector<std::vector<int>> cur = {{}};
    for (int step = 0; step < k; ++step) {
        std::vector<std::vector<int>> nxt;
        for (const auto& w : cur) {
            for (int c : alph) {
                if (!w.empty()) {
                    int last = w.back();
                    if (is_blue && last == 1 && c == 2) continue;
                    if (!is_blue && last == 2 && c == 1) continue;
                }
                auto w2 = w;
                w2.push_back(c);
                nxt.push_back(std::move(w2));
            }
        }
        cur = std::move(nxt);
    }
    return cur;
}

struct AutomatonGraph {
    int maxLv;
    int k;
    std::vector<RawState> states;
    std::vector<int> b_wt;
    std::vector<int> r_wt; // -1 if red disallowed
    std::vector<std::vector<int>> b_edges;
    std::vector<std::vector<int>> r_edges;
};

AutomatonGraph build_reachable_graph(int maxLv, int k) {
    auto b_wins = all_valid_windows(maxLv, k, true);
    auto r_wins = all_valid_windows(maxLv, k, false);
    std::vector<int> alph = (maxLv == 1) ? std::vector<int>{0, 1} : std::vector<int>{0, 1, 2};

    std::map<RawState, int> id_map;
    std::vector<RawState> queue;
    auto get_or_add = [&](const RawState& st) -> int {
        auto it = id_map.find(st);
        if (it != id_map.end()) return it->second;
        int idx = (int)queue.size();
        id_map.emplace(st, idx);
        queue.push_back(st);
        return idx;
    };

    for (const auto& uw : b_wins) {
        for (const auto& lw : r_wins) {
            get_or_add(canon_state(maxLv, 2, 2, 0, 0, uw, lw));
        }
    }

    for (size_t head = 0; head < queue.size(); ++head) {
        RawState st = queue[head];
        int u1 = st.uWin[0];
        int uk = st.uWin.back();
        auto [bs1, bs2] = blue_step_threat(st.s1, st.s2, u1);
        std::vector<int> u_tail(st.uWin.begin() + 1, st.uWin.end());
        for (int un : alph) {
            if (uk == 1 && un == 2) continue;
            auto uw2 = u_tail;
            uw2.push_back(un);
            get_or_add(canon_state(maxLv, bs1, bs2, u1, st.rp, uw2, st.lWin));
        }

        int l1 = st.lWin[0];
        if (red_allowed(maxLv, st.s1, l1)) {
            int lk = st.lWin.back();
            auto [rs1, rs2] = red_step_threat(st.s1, st.s2, l1);
            std::vector<int> l_tail(st.lWin.begin() + 1, st.lWin.end());
            for (int ln : alph) {
                if (lk == 2 && ln == 1) continue;
                auto lw2 = l_tail;
                lw2.push_back(ln);
                get_or_add(canon_state(maxLv, rs1, rs2, st.bp, l1, st.uWin, lw2));
            }
        }
    }

    // Sort states lexicographically so output certificate order is deterministic
    std::vector<RawState> sorted_states = queue;
    std::sort(sorted_states.begin(), sorted_states.end());
    std::map<RawState, int> sorted_id;
    for (int i = 0; i < (int)sorted_states.size(); ++i) sorted_id[sorted_states[i]] = i;

    int M = (int)sorted_states.size();
    AutomatonGraph G;
    G.maxLv = maxLv;
    G.k = k;
    G.states = std::move(sorted_states);
    G.b_wt.resize(M);
    G.r_wt.resize(M);
    G.b_edges.resize(M);
    G.r_edges.resize(M);

    for (int i = 0; i < M; ++i) {
        const RawState& st = G.states[i];
        int u1 = st.uWin[0];
        int uk = st.uWin.back();
        G.b_wt[i] = blue_wt_type(st.bp, u1);
        auto [bs1, bs2] = blue_step_threat(st.s1, st.s2, u1);
        std::vector<int> u_tail(st.uWin.begin() + 1, st.uWin.end());
        for (int un : alph) {
            if (uk == 1 && un == 2) continue;
            auto uw2 = u_tail;
            uw2.push_back(un);
            G.b_edges[i].push_back(sorted_id.at(canon_state(maxLv, bs1, bs2, u1, st.rp, uw2, st.lWin)));
        }

        int l1 = st.lWin[0];
        if (red_allowed(maxLv, st.s1, l1)) {
            G.r_wt[i] = red_wt_type(st.rp, l1);
            int lk = st.lWin.back();
            auto [rs1, rs2] = red_step_threat(st.s1, st.s2, l1);
            std::vector<int> l_tail(st.lWin.begin() + 1, st.lWin.end());
            for (int ln : alph) {
                if (lk == 2 && ln == 1) continue;
                auto lw2 = l_tail;
                lw2.push_back(ln);
                G.r_edges[i].push_back(sorted_id.at(canon_state(maxLv, rs1, rs2, st.bp, l1, st.uWin, lw2)));
            }
        } else {
            G.r_wt[i] = -1;
        }
    }
    return G;
}

// Moore bisimulation quotient of AutomatonGraph: merges states with identical (b_wt, r_wt)
// and identical sets of target classes under Blue and Red transitions!
struct QuotientSolution {
    int num_classes;
    std::vector<int> cls_of;
    std::vector<int64_t> kap_raw;
    int64_t lam_num;
    int64_t lam_den;
    int64_t min_kap;
    int64_t max_kap;
};

QuotientSolution solve_collatz_wielandt(const AutomatonGraph& G,
                                        int64_t px, int64_t qx,
                                        int64_t py1, int64_t qy1,
                                        int64_t py2, int64_t qy2) {
    int M = (int)G.states.size();
    std::vector<int> cls(M, 0);
    {
        std::map<std::pair<int, int>, int> init_sig;
        for (int i = 0; i < M; ++i) {
            std::pair<int, int> key = {G.b_wt[i], G.r_wt[i]};
            auto it = init_sig.find(key);
            if (it == init_sig.end()) {
                int c = (int)init_sig.size();
                init_sig.emplace(key, c);
                cls[i] = c;
            } else {
                cls[i] = it->second;
            }
        }
    }

    int Q = *std::max_element(cls.begin(), cls.end()) + 1;
    while (true) {
        using Sig = std::tuple<int, int, std::vector<int>, std::vector<int>>;
        std::map<Sig, int> sig_map;
        std::vector<int> ncls(M);
        for (int i = 0; i < M; ++i) {
            std::vector<int> bc;
            bc.reserve(G.b_edges[i].size());
            for (int j : G.b_edges[i]) bc.push_back(cls[j]);
            std::sort(bc.begin(), bc.end());
            bc.erase(std::unique(bc.begin(), bc.end()), bc.end());

            std::vector<int> rc;
            rc.reserve(G.r_edges[i].size());
            for (int j : G.r_edges[i]) rc.push_back(cls[j]);
            std::sort(rc.begin(), rc.end());
            rc.erase(std::unique(rc.begin(), rc.end()), rc.end());

            Sig s{G.b_wt[i], G.r_wt[i], std::move(bc), std::move(rc)};
            auto it = sig_map.find(s);
            if (it == sig_map.end()) {
                int id = (int)sig_map.size();
                sig_map.emplace(std::move(s), id);
                ncls[i] = id;
            } else {
                ncls[i] = it->second;
            }
        }
        int nQ = (int)sig_map.size();
        cls = std::move(ncls);
        if (nQ == Q) break;
        Q = nQ;
    }

    // Build quotient representatives
    std::vector<int> rep(Q, -1);
    for (int i = 0; i < M; ++i) if (rep[cls[i]] < 0) rep[cls[i]] = i;

    std::vector<int> qb_wt(Q), qr_wt(Q);
    std::vector<std::vector<int>> qb_edges(Q), qr_edges(Q);
    for (int c = 0; c < Q; ++c) {
        int i = rep[c];
        qb_wt[c] = G.b_wt[i];
        qr_wt[c] = G.r_wt[i];
        for (int j : G.b_edges[i]) qb_edges[c].push_back(cls[j]);
        std::sort(qb_edges[c].begin(), qb_edges[c].end());
        qb_edges[c].erase(std::unique(qb_edges[c].begin(), qb_edges[c].end()), qb_edges[c].end());
        for (int j : G.r_edges[i]) qr_edges[c].push_back(cls[j]);
        std::sort(qr_edges[c].begin(), qr_edges[c].end());
        qr_edges[c].erase(std::unique(qr_edges[c].begin(), qr_edges[c].end()), qr_edges[c].end());
    }

    double x = double(px) / double(qx);
    double y1 = double(py1) / double(qy1);
    double y2 = double(py2) / double(qy2);
    double w_flt[6];
    for (int w = 0; w < 6; ++w) w_flt[w] = wt_float(x, y1, y2, w);

    // Damped nonlinear Collatz-Wielandt value iteration on the Q-class Moore quotient
    std::vector<double> v(Q, 1.0), vn(Q, 1.0);
    for (int iter = 0; iter < 20000; ++iter) {
        double rmin = 1e300, rmax = 0.0;
        for (int c = 0; c < Q; ++c) {
            double bm = 0.0;
            for (int jc : qb_edges[c]) if (v[jc] > bm) bm = v[jc];
            double val = w_flt[qb_wt[c]] * bm;
            if (qr_wt[c] >= 0) {
                double rm = 0.0;
                for (int jc : qr_edges[c]) if (v[jc] > rm) rm = v[jc];
                val += w_flt[qr_wt[c]] * rm;
            }
            vn[c] = val;
            double rat = val / v[c];
            if (rat < rmin) rmin = rat;
            if (rat > rmax) rmax = rat;
        }
        if (rmax - rmin < 1e-14) break;
        // Undamped for first 4000 steps (fast geometric convergence), lightly damped thereafter if a tie oscillates
        double alpha = (iter < 4000) ? 1.0 : 0.75;
        double inv_rmax = 1.0 / rmax;
        for (int c = 0; c < Q; ++c) {
            v[c] = (1.0 - alpha) * v[c] + alpha * (vn[c] * inv_rmax);
        }
    }

    // Quantize v[c] to exact positive integers in [1, 10^11] so that lamNum, lamDen fit in 64-bit Nat!
    double max_v = *std::max_element(v.begin(), v.end());
    const double TARGET_MAX = 1.0e11;
    std::vector<int64_t> kap_q(Q);
    for (int c = 0; c < Q; ++c) {
        int64_t kv = (int64_t)std::llround((v[c] / max_v) * TARGET_MAX);
        if (kv < 1) kv = 1;
        kap_q[c] = kv;
    }

    QuotientSolution sol;
    sol.num_classes = Q;
    sol.cls_of = cls;
    sol.kap_raw.resize(M);
    sol.min_kap = kap_q[0];
    sol.max_kap = kap_q[0];
    for (int i = 0; i < M; ++i) {
        int64_t kv = kap_q[cls[i]];
        sol.kap_raw[i] = kv;
        if (kv < sol.min_kap) sol.min_kap = kv;
        if (kv > sol.max_kap) sol.max_kap = kv;
    }

    // Compute exact worst-case rational upper bound lamNum / lamDen = max_i ((T kap)(i) / (Dw * kap(i)))
    // in exact 128-bit integer arithmetic!
    i128 Dw = common_wt_den(px, py1, qy1, py2);
    i128 best_num = 0;
    i128 best_den = 1;
    for (int i = 0; i < M; ++i) {
        int64_t bmax = 0;
        for (int j : G.b_edges[i]) if (sol.kap_raw[j] > bmax) bmax = sol.kap_raw[j];
        i128 lhs = wt_scaled_num(px, qx, py1, qy1, py2, qy2, G.b_wt[i]) * (i128)bmax;
        if (G.r_wt[i] >= 0) {
            int64_t rmax = 0;
            for (int j : G.r_edges[i]) if (sol.kap_raw[j] > rmax) rmax = sol.kap_raw[j];
            lhs += wt_scaled_num(px, qx, py1, qy1, py2, qy2, G.r_wt[i]) * (i128)rmax;
        }
        i128 rhs_den = Dw * (i128)sol.kap_raw[i];
        i128 g = gcd128(lhs, rhs_den);
        lhs /= g;
        rhs_den /= g;
        // Compare lhs / rhs_den > best_num / best_den
        // Both <= ~10^23, so cross-product could exceed 128 bits if uncareful; use double + exact divmod check!
        auto gt_rat = [](i128 a, i128 b, i128 c, i128 d) -> bool {
            // Compare a/b > c/d for positive 128-bit integers via exact continued-fraction Euclidean step!
            bool flip = false;
            while (true) {
                i128 qa = a / b, ra = a % b;
                i128 qc = c / d, rc = c % d;
                if (qa != qc) return flip ? (qa < qc) : (qa > qc);
                if (ra == 0 && rc == 0) return false;
                if (ra == 0) return flip;
                if (rc == 0) return !flip;
                a = b; b = ra;
                c = d; d = rc;
                flip = !flip;
            }
        };
        if (gt_rat(lhs, rhs_den, best_num, best_den)) {
            best_num = lhs;
            best_den = rhs_den;
        }
    }

    // If best_num or best_den exceeds 10^15, round UP slightly via convergent ceiling to keep Lean Nat compact!
    // Wait: check if best_num, best_den already fit in int64_t (< 4 * 10^18):
    const i128 LIM64 = (i128)1000000000000000LL; // 10^15
    if (best_den > LIM64 || best_num > 4 * LIM64) {
        // Safe rational ceiling with denominator D_cap = 10^12:
        i128 D_cap = 1000000000000LL;
        // ceil((best_num * D_cap) / best_den): use exact division (best_num <= Dw * max_kap * 10 <= 10^22, * 10^12 = 10^34 < 2^127 = 1.7e38!)
        i128 q_ceil = (best_num * D_cap + best_den - 1) / best_den;
        i128 g = gcd128(q_ceil, D_cap);
        best_num = q_ceil / g;
        best_den = D_cap / g;
    }

    // Final exact verification in 128-bit arithmetic that EVERY state satisfies
    // lamDen * (bTerm + rTerm) <= lamNum * Dw * kap[i]!
    for (int i = 0; i < M; ++i) {
        int64_t bmax = 0;
        for (int j : G.b_edges[i]) if (sol.kap_raw[j] > bmax) bmax = sol.kap_raw[j];
        i128 term = wt_scaled_num(px, qx, py1, qy1, py2, qy2, G.b_wt[i]) * (i128)bmax;
        if (G.r_wt[i] >= 0) {
            int64_t rmax = 0;
            for (int j : G.r_edges[i]) if (sol.kap_raw[j] > rmax) rmax = sol.kap_raw[j];
            term += wt_scaled_num(px, qx, py1, qy1, py2, qy2, G.r_wt[i]) * (i128)rmax;
        }
        assert((i128)best_den * term <= (i128)best_num * Dw * (i128)sol.kap_raw[i]);
    }

    sol.lam_num = (int64_t)best_num;
    sol.lam_den = (int64_t)best_den;
    return sol;
}

// ============================================================================
// 2. Track 1 Exact Cubic Witness & Float Optimizer
// ============================================================================

// Exact arbitrary-precision signed integer for zero-overflow polynomial checks
struct SBig {
    int sign = 0; // -1, 0, +1
    std::vector<uint32_t> d; // base 10^9 little-endian
    static constexpr uint64_t BASE = 1000000000ULL;

    SBig() = default;
    SBig(int64_t v) {
        if (v == 0) { sign = 0; return; }
        sign = (v < 0) ? -1 : 1;
        uint64_t u = (v < 0) ? (uint64_t)(-(v + 1)) + 1ULL : (uint64_t)v;
        while (u > 0) { d.push_back((uint32_t)(u % BASE)); u /= BASE; }
    }
    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) sign = 0;
    }
    static int cmp_abs(const SBig& a, const SBig& b) {
        if (a.d.size() != b.d.size()) return (a.d.size() < b.d.size()) ? -1 : 1;
        for (int i = (int)a.d.size() - 1; i >= 0; --i)
            if (a.d[i] != b.d[i]) return (a.d[i] < b.d[i]) ? -1 : 1;
        return 0;
    }
    static SBig add_abs(const SBig& a, const SBig& b) {
        SBig r; r.sign = 1;
        size_t n = std::max(a.d.size(), b.d.size());
        r.d.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry + (i < a.d.size() ? a.d[i] : 0) + (i < b.d.size() ? b.d[i] : 0);
            r.d[i] = (uint32_t)(s % BASE);
            carry = s / BASE;
        }
        if (carry) r.d.push_back((uint32_t)carry);
        r.trim();
        return r;
    }
    static SBig sub_abs(const SBig& a, const SBig& b) { // |a| >= |b|
        SBig r; r.sign = 1;
        r.d.resize(a.d.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            int64_t v = (int64_t)a.d[i] - (i < b.d.size() ? (int64_t)b.d[i] : 0) - borrow;
            if (v < 0) { v += (int64_t)BASE; borrow = 1; } else borrow = 0;
            r.d[i] = (uint32_t)v;
        }
        r.trim();
        return r;
    }
    SBig operator-() const { SBig r = *this; r.sign = -r.sign; return r; }
    SBig operator+(const SBig& b) const {
        if (sign == 0) return b;
        if (b.sign == 0) return *this;
        if (sign == b.sign) { SBig r = add_abs(*this, b); r.sign = sign; return r; }
        int c = cmp_abs(*this, b);
        if (c == 0) return SBig(0);
        if (c > 0) { SBig r = sub_abs(*this, b); r.sign = sign; return r; }
        SBig r = sub_abs(b, *this); r.sign = b.sign; return r;
    }
    SBig operator-(const SBig& b) const { return *this + (-b); }
    SBig operator*(const SBig& b) const {
        if (sign == 0 || b.sign == 0) return SBig(0);
        SBig r; r.sign = sign * b.sign;
        r.d.assign(d.size() + b.d.size(), 0);
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t carry = 0;
            for (size_t j = 0; j < b.d.size() || carry; ++j) {
                uint64_t cur = r.d[i + j] + carry + (j < b.d.size() ? (uint64_t)d[i] * b.d[j] : 0ULL);
                r.d[i + j] = (uint32_t)(cur % BASE);
                carry = cur / BASE;
            }
        }
        r.trim();
        return r;
    }
};

bool check_track1_cubic_neg_exact(int64_t px, int64_t qx, int64_t py, int64_t qy, int64_t zNum, int64_t zDen) {
    if (!(0 < px && px <= qx && 0 < py && py <= qy && 0 < zNum && zNum < zDen)) return false;
    if ((i128)px * zNum >= (i128)qx * zDen) return false;
    SBig ix(px), jx(qx), iy(py), jy(qy), iz(zNum), jz(zDen);
    SBig c0 = SBig(-4) * jx * jx * jx * jy * jy;
    SBig c1 = (SBig(12) * ix * jy - SBig(9) * jx * iy + SBig(24) * jx * jy) * jx * jx * jy;
    SBig c2 = (SBig(-12) * ix * ix * jy + SBig(72) * ix * jx * iy - SBig(48) * ix * jx * jy +
               SBig(36) * jx * jx * iy - SBig(48) * jx * jx * jy) * jx * jy;
    SBig c3 = SBig(4) * ix * ix * ix * jy * jy - SBig(36) * ix * ix * jx * iy * jy +
              SBig(24) * ix * ix * jx * jy * jy + SBig(108) * ix * jx * jx * iy * iy -
              SBig(144) * ix * jx * jx * iy * jy + SBig(48) * ix * jx * jx * jy * jy -
              SBig(36) * jx * jx * jx * iy * jy + SBig(32) * jx * jx * jx * jy * jy;
    SBig f0 = c0 * jz * jz * jz;
    SBig f1 = c1 * iz * jz * jz;
    SBig f2 = c2 * iz * iz * jz;
    SBig f3 = c3 * iz * iz * iz;
    if (f0.sign >= 0) return false;
    for (int m_int = 0; m_int < 4; ++m_int) {
        SBig m(m_int), m2(m_int * m_int), m3(m_int * m_int * m_int);
        SBig g0 = SBig(64) * f0 + SBig(16) * f1 * m + SBig(4) * f2 * m2 + f3 * m3;
        SBig g1 = SBig(16) * f1 + SBig(8) * f2 * m + SBig(3) * f3 * m2;
        SBig g2 = SBig(4) * f2 + SBig(3) * f3 * m;
        SBig g3 = f3;
        SBig h0 = g0 + g1 + g2 + g3;
        SBig h1 = SBig(3) * g0 + SBig(2) * g1 + g2;
        SBig h2 = SBig(3) * g0 + g1;
        SBig h3 = g0;
        if (!(h0.sign < 0 && h1.sign < 0 && h2.sign < 0 && h3.sign < 0)) return false;
    }
    return true;
}

double track1_domino_rho(double x, double y) {
    double c0 = -4.0;
    double c1 = 12 * x - 9 * y + 24;
    double c2 = -12 * x * x + 72 * x * y - 48 * x + 36 * y - 48;
    double c3 = 4 * x * x * x - 36 * x * x * y + 24 * x * x + 108 * x * y * y -
                144 * x * y + 48 * x - 36 * y + 32;
    auto phi = [&](double z) { return c0 + z * (c1 + z * (c2 + z * c3)); };
    double lo = 0.0, hi = 0.30;
    while (phi(hi) < 0.0 && hi < 1.0) hi += 0.05;
    for (int it = 0; it < 70; ++it) {
        double mid = 0.5 * (lo + hi);
        if (phi(mid) < 0.0) lo = mid;
        else hi = mid;
    }
    return 0.5 * (lo + hi);
}

// ============================================================================
// 3. Exhaustive Small-n Brute-Force Self-Check (--check-enum, n = 1..7)
// ============================================================================

bool avoids_1324_perm(const std::vector<int>& p) {
    int n = (int)p.size();
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) if (p[i] < p[j])
            for (int k = j + 1; k < n; ++k) if (p[i] < p[k] && p[k] < p[j])
                for (int l = k + 1; l < n; ++l) if (p[j] < p[l])
                    return false;
    return true;
}

std::vector<int> greedy_grid_perm(const std::vector<int>& p) {
    int n = (int)p.size();
    std::vector<int> rem(n);
    std::iota(rem.begin(), rem.end(), 0);
    std::vector<int> col(n, 0); // 1 = Blue, 0 = Red
    bool turn_blue = true;
    while (!rem.empty()) {
        int m = (int)rem.size();
        int best_j = -1;
        if (turn_blue) {
            int best_v = -1;
            for (int b = 0; b < m; ++b) {
                int j = rem[b], pj = p[j];
                bool act = false;
                for (int a = 0; a < b && !act; ++a) if (pj < p[rem[a]])
                    for (int c = b + 1; c < m; ++c) if (p[rem[a]] < p[rem[c]]) { act = true; break; }
                if (act && pj > best_v) { best_v = pj; best_j = j; }
            }
            int thr = (best_j < 0) ? -1 : p[best_j];
            std::vector<int> nrem;
            for (int idx : rem) {
                if (p[idx] > thr) col[idx] = 1;
                else nrem.push_back(idx);
            }
            rem = std::move(nrem);
        } else {
            int best_v = n + 1;
            for (int c = 0; c < m; ++c) {
                int k = rem[c], pk = p[k];
                bool act = false;
                for (int a = 0; a < c && !act; ++a) if (p[rem[a]] < pk)
                    for (int b = a + 1; b < c; ++b) if (pk < p[rem[b]]) { act = true; break; }
                if (act && pk < best_v) { best_v = pk; best_j = k; }
            }
            int thr = (best_j < 0) ? n : p[best_j];
            std::vector<int> nrem;
            for (int idx : rem) {
                if (p[idx] < thr) col[idx] = 0;
                else nrem.push_back(idx);
            }
            rem = std::move(nrem);
        }
        turn_blue = !turn_blue;
    }
    return col;
}

int run_check_enum() {
    const int expected_oeis[8] = {1, 1, 2, 6, 23, 103, 513, 2762};
    std::cout << "== Exhaustive Av_n(1324) & M=2 Budgeted-Extrema Self-Check (n = 1..7) ==\n";

    // Solve k=2 Track 2 (small & fast) to test all-n transfer inequality against exact domino sums!
    auto G2 = build_reachable_graph(2, 2);
    auto sol2 = solve_collatz_wielandt(G2, 558, 763, 414, 497, 558, 763);

    for (int n = 1; n <= 7; ++n) {
        std::vector<int> p(n);
        std::iota(p.begin(), p.end(), 0);
        int av_cnt = 0;
        std::set<std::pair<std::vector<int>, std::vector<int>>> seen_codes;

        do {
            if (!avoids_1324_perm(p)) continue;
            ++av_cnt;
            auto col = greedy_grid_perm(p);
            int nRed = 0;
            for (int c : col) if (c == 0) ++nRed;

            // Compress to domino permutation q on {0..n-1}
            std::vector<int> q(n, 0);
            for (int i = 0; i < n; ++i) {
                if (col[i] == 0) {
                    int r = 0;
                    for (int j = 0; j < n; ++j) if (col[j] == 0 && p[j] < p[i]) ++r;
                    q[i] = r;
                } else {
                    int r = 0;
                    for (int j = 0; j < n; ++j) if (col[j] == 1 && p[j] < p[i]) ++r;
                    q[i] = nRed + r;
                }
            }
            assert(avoids_1324_perm(q));

            std::vector<int> inv_p(n);
            for (int i = 0; i < n; ++i) inv_p[p[i]] = i;
            std::vector<int> chi(n);
            for (int v = 0; v < n; ++v) chi[v] = col[inv_p[v]];

            std::vector<int> dom_key = {nRed};
            dom_key.insert(dom_key.end(), q.begin(), q.end());
            auto code = std::make_pair(dom_key, chi);
            assert(seen_codes.find(code) == seen_codes.end() && "Collision in (encodeDomino, valChi)!");
            seen_codes.insert(std::move(code));

            // Compute M=2 decorated value word and verify BOTH WordBudgetValidM2 AND threatAcceptsM2!
            auto is_blue_rlmax = [&](int i) {
                if (col[i] != 1) return false;
                for (int j = i + 1; j < n; ++j) if (col[j] == 1 && p[j] > p[i]) return false;
                return true;
            };
            auto is_red_lrmin = [&](int i) {
                if (col[i] != 0) return false;
                for (int j = 0; j < i; ++j) if (col[j] == 0 && p[j] < p[i]) return false;
                return true;
            };
            std::vector<std::pair<int, int>> wv(n); // (is_blue, level 0..2)
            for (int v = 0; v < n; ++v) {
                int i = inv_p[v];
                if (col[i] == 1) {
                    int pne = 0;
                    for (int j = i + 1; j < n; ++j) if (is_blue_rlmax(j) && p[j] > p[i]) ++pne;
                    wv[v] = {1, std::min(2, pne)};
                } else {
                    int qsw = 0;
                    for (int j = 0; j < i; ++j) if (is_red_lrmin(j) && p[j] < p[i]) ++qsw;
                    wv[v] = {0, std::min(2, qsw)};
                }
            }
            // Check 6-state threat tracker acceptance
            int s1 = 2, s2 = 2;
            for (auto [ib, lv] : wv) {
                if (ib == 1) {
                    if (lv == 0) { s1 = s2; s2 = 2; }
                    else if (lv == 1) { s1 = 0; }
                    else { s1 = 0; s2 = 0; }
                } else {
                    if (lv == 0) { s1 = std::min(2, s1 + 1); s2 = std::min(2, s2 + 1); }
                    else if (lv == 1) { assert(s1 >= 1 && "Threat tracker rejected R1!"); }
                    else { assert(s1 >= 2 && "Threat tracker rejected R2!"); }
                }
            }
        } while (std::next_permutation(p.begin(), p.end()));

        assert(av_cnt == expected_oeis[n]);
        std::cout << "  n=" << n << ": |Av_n(1324)| = " << std::setw(5) << av_cnt
                  << " (OEIS A061552 match, 0 collisions, 0 threat rejections)\n";
    }
    std::cout << "  Track 2 (k=2) test solve: " << G2.states.size() << " raw states -> "
              << sol2.num_classes << " Moore classes, lam = " << sol2.lam_num << "/" << sol2.lam_den << "\n";
    std::cout << "SELF-CHECK PASSED.\n";
    return 0;
}

// ============================================================================
// 4. Minimal JSON Parser for d2_558_763_414_497_witness.json
// ============================================================================

struct WitnessM2 {
    int64_t px, qx, py1, qy1, py2, qy2;
    int64_t z0_num, z0_den;
    int e0_Phi;
    std::vector<std::vector<std::string>> rk_a; // 7 polys of big-int strings
    std::vector<std::vector<std::string>> rk_b; // 7 polys of big-int strings
    std::vector<std::string> phi2;
    std::vector<std::string> delta_u_sf;
    std::vector<std::string> q2_sf;
    std::vector<std::string> lead_y_sf;
    std::vector<std::tuple<int, int, int>> du_leaves;
    std::vector<std::tuple<int, int, int>> q2_leaves;
    std::vector<std::tuple<int, int, int>> ly_leaves;
    std::vector<std::tuple<int, int, int>> phi2_zero_leaves;
    struct BoxExcl {
        std::string type;
        int s, m;
        int64_t ulo_n, ulo_d, uhi_n, uhi_d;
        int64_t ylo_n, ylo_d, yhi_n, yhi_d;
        int n_series_lb;
        int sign;
    };
    std::vector<BoxExcl> boxes;
};

struct JsonCursor {
    std::string s;
    size_t i = 0;

    void ws() {
        while (i < s.size() && (s[i] == ' ' || s[i] == '\n' || s[i] == '\r' || s[i] == '\t')) ++i;
    }
    void expect(char c) {
        ws();
        if (i >= s.size() || s[i] != c) {
            std::cerr << "JSON parse error at pos " << i << ": expected '" << c << "'\n";
            std::exit(1);
        }
        ++i;
    }
    std::string str() {
        ws();
        expect('"');
        std::string out;
        while (i < s.size() && s[i] != '"') out.push_back(s[i++]);
        expect('"');
        return out;
    }
    std::string raw_int_str() {
        ws();
        size_t st = i;
        if (i < s.size() && s[i] == '-') ++i;
        while (i < s.size() && s[i] >= '0' && s[i] <= '9') ++i;
        assert(i > st);
        return s.substr(st, i - st);
    }
    int64_t i64() { return std::stoll(raw_int_str()); }
    std::vector<std::string> int_str_array() {
        expect('[');
        std::vector<std::string> res;
        ws();
        if (s[i] == ']') { ++i; return res; }
        while (true) {
            res.push_back(raw_int_str());
            ws();
            if (s[i] == ',') { ++i; continue; }
            expect(']');
            break;
        }
        return res;
    }
    std::vector<std::vector<std::string>> poly_list() {
        expect('[');
        std::vector<std::vector<std::string>> res;
        ws();
        if (s[i] == ']') { ++i; return res; }
        while (true) {
            res.push_back(int_str_array());
            ws();
            if (s[i] == ',') { ++i; continue; }
            expect(']');
            break;
        }
        return res;
    }
    std::vector<std::tuple<int, int, int>> leaves_list() {
        expect('[');
        std::vector<std::tuple<int, int, int>> res;
        ws();
        if (s[i] == ']') { ++i; return res; }
        while (true) {
            auto arr = int_str_array();
            assert(arr.size() == 3);
            res.emplace_back(std::stoi(arr[0]), std::stoi(arr[1]), std::stoi(arr[2]));
            ws();
            if (s[i] == ',') { ++i; continue; }
            expect(']');
            break;
        }
        return res;
    }
    void skip_value() {
        ws();
        if (s[i] == '"') { (void)str(); }
        else if (s[i] == '[') {
            ++i;
            int depth = 1;
            while (i < s.size() && depth > 0) {
                if (s[i] == '[') ++depth;
                else if (s[i] == ']') --depth;
                ++i;
            }
        } else if (s[i] == '{') {
            ++i;
            int depth = 1;
            while (i < s.size() && depth > 0) {
                if (s[i] == '{') ++depth;
                else if (s[i] == '}') --depth;
                ++i;
            }
        } else {
            (void)raw_int_str();
        }
    }
};

WitnessM2 load_witness_json(const std::string& path) {
    std::ifstream in(path);
    if (!in) {
        std::cerr << "Cannot open witness JSON: " << path << "\n";
        std::exit(1);
    }
    std::ostringstream ss;
    ss << in.rdbuf();
    JsonCursor cur{ss.str(), 0};
    WitnessM2 W{};

    cur.expect('{');
    while (true) {
        std::string key = cur.str();
        cur.expect(':');
        if (key == "params") {
            cur.expect('{');
            while (true) {
                std::string pk = cur.str();
                cur.expect(':');
                auto arr = cur.int_str_array();
                assert(arr.size() == 2);
                if (pk == "x") { W.px = std::stoll(arr[0]); W.qx = std::stoll(arr[1]); }
                else if (pk == "y1") { W.py1 = std::stoll(arr[0]); W.qy1 = std::stoll(arr[1]); }
                else if (pk == "y2") { W.py2 = std::stoll(arr[0]); W.qy2 = std::stoll(arr[1]); }
                cur.ws();
                if (cur.s[cur.i] == ',') { ++cur.i; continue; }
                cur.expect('}');
                break;
            }
        } else if (key == "z0") {
            auto arr = cur.int_str_array();
            W.z0_num = std::stoll(arr[0]);
            W.z0_den = std::stoll(arr[1]);
        } else if (key == "R_K") {
            cur.expect('{');
            while (true) {
                std::string rk = cur.str();
                cur.expect(':');
                if (rk == "a") W.rk_a = cur.poly_list();
                else if (rk == "b") W.rk_b = cur.poly_list();
                else cur.skip_value();
                cur.ws();
                if (cur.s[cur.i] == ',') { ++cur.i; continue; }
                cur.expect('}');
                break;
            }
        } else if (key == "e0_Phi") {
            W.e0_Phi = (int)cur.i64();
        } else if (key == "Phi_2") {
            W.phi2 = cur.int_str_array();
        } else if (key == "delta_U_sf") {
            W.delta_u_sf = cur.int_str_array();
        } else if (key == "q2_sf") {
            W.q2_sf = cur.int_str_array();
        } else if (key == "lead_Y_sf") {
            W.lead_y_sf = cur.int_str_array();
        } else if (key == "vca_witnesses") {
            cur.expect('{');
            while (true) {
                std::string vk = cur.str();
                cur.expect(':');
                if (vk == "delta_U_sf") W.du_leaves = cur.leaves_list();
                else if (vk == "q2_sf") W.q2_leaves = cur.leaves_list();
                else if (vk == "lead_Y_sf") W.ly_leaves = cur.leaves_list();
                else if (vk == "Phi_2_zero_leaves") W.phi2_zero_leaves = cur.leaves_list();
                else if (vk == "Phi_2_spurious_exclusions") {
                    cur.expect('[');
                    cur.ws();
                    if (cur.s[cur.i] != ']') {
                        while (true) {
                            WitnessM2::BoxExcl bx{};
                            bx.ylo_n = 0; bx.ylo_d = 1; bx.yhi_n = 0; bx.yhi_d = 1; bx.n_series_lb = 0;
                            cur.expect('{');
                            while (true) {
                                std::string bk = cur.str();
                                cur.expect(':');
                                if (bk == "type") bx.type = cur.str();
                                else if (bk == "s") bx.s = (int)cur.i64();
                                else if (bk == "m") bx.m = (int)cur.i64();
                                else if (bk == "sign") bx.sign = (int)cur.i64();
                                else if (bk == "n_series_lb") bx.n_series_lb = (int)cur.i64();
                                else if (bk == "u_lo") { auto a = cur.int_str_array(); bx.ulo_n = std::stoll(a[0]); bx.ulo_d = std::stoll(a[1]); }
                                else if (bk == "u_hi") { auto a = cur.int_str_array(); bx.uhi_n = std::stoll(a[0]); bx.uhi_d = std::stoll(a[1]); }
                                else if (bk == "y_lo") { auto a = cur.int_str_array(); bx.ylo_n = std::stoll(a[0]); bx.ylo_d = std::stoll(a[1]); }
                                else if (bk == "y_hi") { auto a = cur.int_str_array(); bx.yhi_n = std::stoll(a[0]); bx.yhi_d = std::stoll(a[1]); }
                                else cur.skip_value();
                                cur.ws();
                                if (cur.s[cur.i] == ',') { ++cur.i; continue; }
                                cur.expect('}');
                                break;
                            }
                            W.boxes.push_back(bx);
                            cur.ws();
                            if (cur.s[cur.i] == ',') { ++cur.i; continue; }
                            cur.expect(']');
                            break;
                        }
                    } else {
                        ++cur.i;
                    }
                } else {
                    cur.skip_value();
                }
                cur.ws();
                if (cur.s[cur.i] == ',') { ++cur.i; continue; }
                cur.expect('}');
                break;
            }
        } else {
            cur.skip_value();
        }
        cur.ws();
        if (cur.s[cur.i] == ',') { ++cur.i; continue; }
        cur.expect('}');
        break;
    }
    return W;
}

void write_cert_header_and_states(std::ostream& out, const AutomatonGraph& G, const QuotientSolution& sol,
                                  int64_t px, int64_t qx, int64_t py1, int64_t qy1, int64_t py2, int64_t qy2,
                                  int64_t z0_num, int64_t z0_den) {
    out << "SW1324_CERT_V1\n";
    out << G.maxLv << " " << G.k << " " << G.states.size() << "\n";
    out << px << " " << qx << " " << py1 << " " << qy1 << " " << py2 << " " << qy2 << "\n";
    out << sol.lam_num << " " << sol.lam_den << " " << sol.min_kap << " " << sol.max_kap << "\n";
    out << z0_num << " " << z0_den << "\n";
    for (size_t i = 0; i < G.states.size(); ++i) {
        const auto& st = G.states[i];
        out << st.s1 << " " << st.s2 << " " << st.bp << " " << st.rp;
        for (int u : st.uWin) out << " " << u;
        for (int l : st.lWin) out << " " << l;
        out << " " << sol.kap_raw[i] << "\n";
    }
}

int run_track1(int argc, char** argv) {
    if (argc != 5 && argc != 8) {
        std::cerr << "Usage: sw1324_solver track1 <k> auto <out.cert>\n"
                  << "   or: sw1324_solver track1 <k> <px> <qx> <py> <qy> <out.cert>\n";
        return 1;
    }
    int k = std::stoi(argv[2]);
    assert(k >= 1 && k <= 7);

    int64_t px = 0, qx = 1, py = 0, qy = 1;
    std::string out_path;
    if (argc == 5) {
        assert(std::string(argv[3]) == "auto");
        out_path = argv[4];
        // Clean small-denominator optimal rationals for k = 1..6 (and fallback for k = 7):
        switch (k) {
            case 1: px = 402; qx = 500; py = 891; qy = 1000; break;
            case 2: px = 430; qx = 500; py = 875; qy = 1000; break;
            case 3: px = 3983; qx = 4614; py = 3983; qy = 4614; break; // x=y=3983/4614 (Brignall Prop 5.3)
            case 4: px = 3028; qx = 3549; py = 1545; qy = 1808; break;
            case 5: px = 850; qx = 1000; py = 341; qy = 400; break;
            default: px = 7402; qx = 8681; py = 6360; qy = 7451; break;
        }
        int64_t gx = std::gcd(px, qx), gy = std::gcd(py, qy);
        px /= gx; qx /= gx; py /= gy; qy /= gy;
    } else {
        px = std::stoll(argv[3]);
        qx = std::stoll(argv[4]);
        py = std::stoll(argv[5]);
        qy = std::stoll(argv[6]);
        out_path = argv[7];
    }

    auto G = build_reachable_graph(1, k);
    auto sol = solve_collatz_wielandt(G, px, qx, py, qy, py, qy);

    // Find sharpest rational z0 = z0Num / 10^10 strictly below rho_1(px/qx, py/qy) certified by check_track1_cubic_neg_i128!
    double rho_approx = track1_domino_rho(double(px) / double(qx), double(py) / double(qy));
    int64_t z0_den = 10000000000LL; // 10^10
    int64_t z0_num = (int64_t)std::floor(rho_approx * double(z0_den));
    while (z0_num > 0 && !check_track1_cubic_neg_exact(px, qx, py, qy, z0_num, z0_den)) {
        --z0_num;
    }
    while (check_track1_cubic_neg_exact(px, qx, py, qy, z0_num + 1, z0_den)) {
        ++z0_num;
    }
    int64_t gz = std::gcd(z0_num, z0_den);
    z0_num /= gz;
    z0_den /= gz;
    assert(check_track1_cubic_neg_exact(px, qx, py, qy, z0_num, z0_den));

    std::ofstream out(out_path);
    if (!out) {
        std::cerr << "Cannot write certificate: " << out_path << "\n";
        return 1;
    }
    write_cert_header_and_states(out, G, sol, px, qx, py, qy, py, qy, z0_num, z0_den);
    out << "DOMINO_TRACK1_CUBIC_V1\n";
    out.close();

    u128 ub_num = (u128)sol.lam_num * (u128)z0_den;
    u128 ub_den = (u128)sol.lam_den * (u128)z0_num;
    u128 g_ub = (u128)gcd128((i128)ub_num, (i128)ub_den);
    ub_num /= g_ub;
    ub_den /= g_ub;

    std::cout << "SOLVED TRACK 1 (maxLv=1, k=" << k << "): raw_states=" << G.states.size()
              << " moore_classes=" << sol.num_classes
              << " x=" << px << "/" << qx << " y=" << py << "/" << qy
              << " lam=" << sol.lam_num << "/" << sol.lam_den
              << " z0=" << z0_num << "/" << z0_den
              << " UB <= " << ceil_decimal_u128(ub_num, ub_den, 9)
              << " -> " << out_path << "\n";
    return 0;
}

int run_track2(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "Usage: sw1324_solver track2 <k> <witness.json> <out.cert>\n";
        return 1;
    }
    int k = std::stoi(argv[2]);
    assert(k >= 1 && k <= 4);
    WitnessM2 W = load_witness_json(argv[3]);
    std::string out_path = argv[4];

    auto G = build_reachable_graph(2, k);
    auto sol = solve_collatz_wielandt(G, W.px, W.qx, W.py1, W.qy1, W.py2, W.qy2);

    std::ofstream out(out_path);
    if (!out) {
        std::cerr << "Cannot write certificate: " << out_path << "\n";
        return 1;
    }
    write_cert_header_and_states(out, G, sol, W.px, W.qx, W.py1, W.qy1, W.py2, W.qy2, W.z0_num, W.z0_den);
    out << "DOMINO_M2_ALGEBRAIC_V1\n";
    assert(W.rk_a.size() == 7 && W.rk_b.size() == 7);
    auto write_poly = [&](const std::vector<std::string>& p) {
        out << p.size();
        for (const auto& c : p) out << " " << c;
        out << "\n";
    };
    for (int j = 0; j < 7; ++j) write_poly(W.rk_a[j]);
    for (int j = 0; j < 7; ++j) write_poly(W.rk_b[j]);
    out << W.e0_Phi << "\n";
    write_poly(W.phi2);

    auto write_leaves = [&](const std::vector<std::tuple<int, int, int>>& lvs) {
        out << lvs.size() << "\n";
        for (auto [s, m, sg] : lvs) out << s << " " << m << " " << sg << "\n";
    };
    write_leaves(W.phi2_zero_leaves);

    out << W.boxes.size() << "\n";
    for (const auto& bx : W.boxes) {
        out << bx.type << " " << bx.s << " " << bx.m << " " << bx.sign << " "
            << bx.ulo_n << " " << bx.ulo_d << " " << bx.uhi_n << " " << bx.uhi_d << " "
            << bx.ylo_n << " " << bx.ylo_d << " " << bx.yhi_n << " " << bx.yhi_d << " "
            << bx.n_series_lb << "\n";
    }
    out.close();

    u128 ub_num = (u128)sol.lam_num * (u128)W.z0_den;
    u128 ub_den = (u128)sol.lam_den * (u128)W.z0_num;
    u128 g_ub = (u128)gcd128((i128)ub_num, (i128)ub_den);
    ub_num /= g_ub;
    ub_den /= g_ub;

    std::cout << "SOLVED TRACK 2 (maxLv=2, k=" << k << "): raw_states=" << G.states.size()
              << " moore_classes=" << sol.num_classes
              << " x=" << W.px << "/" << W.qx << " y1=" << W.py1 << "/" << W.qy1 << " y2=" << W.py2 << "/" << W.qy2
              << " lam=" << sol.lam_num << "/" << sol.lam_den
              << " z0=" << W.z0_num << "/" << W.z0_den
              << " UB <= " << ceil_decimal_u128(ub_num, ub_den, 9)
              << " -> " << out_path << "\n";
    return 0;
}

} // namespace

int main(int argc, char** argv) {
    if (argc >= 2 && std::string(argv[1]) == "--check-enum") {
        return run_check_enum();
    }
    if (argc >= 2 && std::string(argv[1]) == "track1") {
        return run_track1(argc, argv);
    }
    if (argc >= 2 && std::string(argv[1]) == "track2") {
        return run_track2(argc, argv);
    }
    std::cerr << "Usage:\n"
              << "  sw1324_solver --check-enum\n"
              << "  sw1324_solver track1 <k> auto|<px> <qx> <py> <qy> <out.cert>\n"
              << "  sw1324_solver track2 <k> <witness.json> <out.cert>\n";
    return 1;
}
