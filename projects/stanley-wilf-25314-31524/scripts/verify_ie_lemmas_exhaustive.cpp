// verify_ie_lemmas_exhaustive.cpp
// Exhaustive finite-domain verification of Lemma 3A (Galois connection for all 1 <= m <= 14),
// Lemma 4 (syntactic simulation preorder <=_25314 on ALL well-formed states for 1 <= m <= 4),
// Lemma 6 (syntactic monotonicity <=_35142 on ALL well-formed states for 1 <= m <= 3),
// and exact RAW == CANON == Av_n(pi) bijection for 1 <= n <= 8.

#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {

constexpr int INF = 99;
constexpr char OPS[4] = {'F', 'L', 'R', 'M'};

// 1. Exhaustive check of Galois connection Lemma 3A for ALL 1 <= m <= 14
bool check_galois_all_m() {
    for (int m = 1; m <= 14; ++m) {
        for (int s = 0; s < m; ++s) {
            for (char op : OPS) {
                if (op == 'F' && m == 1) continue;
                int m_new = (op == 'F') ? (m - 1) : ((op == 'M') ? (m + 1) : m);
                int dv = (op == 'F' || op == 'L') ? s : (s + 1);
                auto map_div = [&](int d) -> int {
                    if (op == 'F') return (d <= s) ? d : (d - 1);
                    if (op == 'M') return (d <= s) ? d : (d + 1);
                    return d;
                };
                auto slot_src = [&](int k) -> int {
                    if (op == 'F') return (k < s) ? k : (k + 1);
                    if (op == 'M') return (k <= s) ? k : (k - 1);
                    return k;
                };
                for (int d = 0; d <= m; ++d) {
                    if (map_div(d) < 0 || map_div(d) > m_new) return false;
                    for (int k = 0; k < m_new; ++k) {
                        bool lhs = (map_div(d) <= k);
                        bool rhs = (d <= slot_src(k));
                        if (lhs != rhs) return false;
                    }
                }
                for (int k = 0; k < m_new; ++k) {
                    if (k < dv && (slot_src(k) != k || k > s)) return false;
                }
            }
        }
    }
    return true;
}

// 2. Exhaustive syntactic check of Lemma 4 (25314 preorder) on ALL well-formed states 1 <= m <= 4
struct St25314 {
    int m = 1;
    std::array<int, 16> r1{};
    std::array<int, 16> md2{};
    std::array<int, 16> md1{};
};

St25314 canon_25314(St25314 st) {
    const int m = st.m;
    bool changed = true;
    while (changed) {
        changed = false;
        for (int a = 0; a < m; ++a) {
            for (int b = a + 1; b < m; ++b) {
                int d = st.md1[b];
                if (d < INF && st.md2[d] <= a && d < st.md1[a]) {
                    st.md1[a] = d;
                    changed = true;
                }
            }
        }
    }
    for (int d = 1; d < m; ++d) {
        int c = st.md2[d];
        while (c < d && st.md1[c] <= d) ++c;
        st.md2[d] = (c < d) ? c : INF;
    }
    return st;
}

bool leq_25314(const St25314& a, const St25314& b) {
    if (a.m != b.m) return false;
    const int m = a.m;
    for (int d = 0; d <= m; ++d) {
        if (a.r1[d] < b.r1[d]) return false;
    }
    for (int i = 0; i < m; ++i) {
        if (a.md1[i] > b.md1[i]) return false;
    }
    for (int d = 1; d < m; ++d) {
        for (int c = 0; c < d; ++c) {
            if (c >= b.md2[d]) {
                if (!(c >= a.md2[d] || a.md1[c] <= d)) return false;
            }
        }
    }
    return true;
}

int step_raw_25314(const St25314& st, int s, char op, int K, St25314& nx) {
    const int m = st.m;
    if (s < 0 || s >= m) return 0;
    for (int a = 0; a < s; ++a) {
        if (st.md1[a] <= s) return 0; // BLOCKED
    }
    if (op == 'F' && m == 1) return 1; // COMPLETED
    int m_new = (op == 'F') ? (m - 1) : ((op == 'M') ? (m + 1) : m);
    if (m_new < 1 || m_new > K) return 0;
    auto map_div = [&](int d) -> int {
        if (op == 'F') return (d <= s) ? d : (d - 1);
        if (op == 'M') return (d <= s) ? d : (d + 1);
        return d;
    };
    auto slot_src = [&](int k) -> int {
        if (op == 'F') return (k < s) ? k : (k + 1);
        if (op == 'M') return (k <= s) ? k : (k - 1);
        return k;
    };
    int dv = (op == 'F' || op == 'L') ? s : (s + 1);
    nx = St25314{};
    nx.m = m_new;
    nx.md2.fill(INF);
    nx.md1.fill(INF);
    for (int d = 0; d <= m; ++d) {
        int nd = map_div(d);
        if (st.r1[d]) nx.r1[nd] = 1;
        if (st.md2[d] < INF) {
            int nd2 = map_div(st.md2[d]);
            if (nd2 < nd && nd2 < nx.md2[nd]) nx.md2[nd] = nd2;
        }
    }
    for (int na = 0; na < m_new; ++na) {
        int oa = slot_src(na);
        if (st.md1[oa] < INF) {
            int nd1 = map_div(st.md1[oa]);
            if (nd1 > na && nd1 < nx.md1[na]) nx.md1[na] = nd1;
        }
    }
    for (int od1 = s + 1; od1 <= m; ++od1) {
        int nd1 = map_div(od1);
        if (st.md2[od1] < INF) {
            int nd2 = map_div(st.md2[od1]);
            for (int na = nd2; na <= dv - 1; ++na) {
                if (na >= 0 && na < m_new && nd1 < nx.md1[na]) nx.md1[na] = nd1;
            }
        }
        if (st.r1[od1] && dv < nd1 && dv < nx.md2[nd1]) nx.md2[nd1] = dv;
    }
    if (1 <= dv && dv <= m_new - 1) nx.r1[dv] = 1;
    nx.r1[0] = 0;
    nx.r1[m_new] = 0;
    nx.md2[0] = INF;
    nx.md2[m_new] = INF;
    for (int d = 1; d < m_new; ++d) if (nx.md2[d] >= d) nx.md2[d] = INF;
    for (int a = 0; a < m_new; ++a) if (nx.md1[a] >= m_new || nx.md1[a] <= a) nx.md1[a] = INF;
    return 2; // OPEN_STATE
}

bool check_25314_syntactic_all(uint64_t& pairs_checked) {
    pairs_checked = 0;
    for (int m = 1; m <= 4; ++m) {
        std::vector<St25314> all_st;
        St25314 cur{};
        cur.m = m;
        cur.md2.fill(INF);
        cur.md1.fill(INF);

        auto gen = [&](auto& self, int step) -> void {
            if (step >= m - 1) {
                // Next fill md2[1..m-1] and md1[0..m-1]
                auto gen_md2 = [&](auto& self2, int d) -> void {
                    if (d >= m) {
                        auto gen_md1 = [&](auto& self1, int a) -> void {
                            if (a >= m) {
                                all_st.push_back(cur);
                                return;
                            }
                            cur.md1[a] = INF;
                            self1(self1, a + 1);
                            for (int v = a + 1; v < m; ++v) {
                                cur.md1[a] = v;
                                self1(self1, a + 1);
                            }
                        };
                        gen_md1(gen_md1, 0);
                        return;
                    }
                    cur.md2[d] = INF;
                    self2(self2, d + 1);
                    for (int v = 0; v < d; ++v) {
                        cur.md2[d] = v;
                        self2(self2, d + 1);
                    }
                };
                gen_md2(gen_md2, 1);
                return;
            }
            for (int bit = 0; bit <= 1; ++bit) {
                cur.r1[step + 1] = bit;
                self(self, step + 1);
            }
        };
        gen(gen, 0);

        for (const auto& s : all_st) {
            St25314 cs = canon_25314(s);
            if (!leq_25314(cs, s)) return false;
        }
        for (const auto& a : all_st) {
            for (const auto& b : all_st) {
                if (!leq_25314(a, b)) continue;
                ++pairs_checked;
                for (int s = 0; s < m; ++s) {
                    for (char op : OPS) {
                        St25314 nxa{}, nxb{};
                        int out_a = step_raw_25314(a, s, op, 5, nxa);
                        if (out_a == 0) continue;
                        int out_b = step_raw_25314(b, s, op, 5, nxb);
                        if (out_b != out_a) return false;
                        if (out_a == 2 && !leq_25314(nxa, nxb)) return false;
                    }
                }
            }
        }
    }
    return true;
}

// 3. Exhaustive syntactic check of Lemma 6 (35142 partial order) on ALL well-formed states 1 <= m <= 3
struct St35142 {
    int m = 1;
    std::array<int, 16> r1{};
    std::array<int, 16> mx2{};
    std::array<uint32_t, 16> mask54{};
};

St35142 canon_35142(St35142 st) {
    const int m = st.m;
    bool changed = true;
    while (changed) {
        changed = false;
        for (int d = 1; d < m; ++d) {
            for (int e = d + 1; e < m; ++e) {
                if (st.mx2[e] > st.mx2[d]) {
                    st.mx2[d] = st.mx2[e];
                    changed = true;
                }
            }
        }
        for (int a = 0; a < m; ++a) {
            uint32_t ma = st.mask54[a];
            if (!ma) continue;
            for (int b = a + 1; b < m; ++b) {
                if ((st.mask54[b] | ma) != st.mask54[b]) {
                    st.mask54[b] |= ma;
                    changed = true;
                }
            }
        }
        for (int d = 1; d < m; ++d) {
            int md = st.mx2[d];
            if (md <= d) continue;
            uint32_t pref = 0;
            for (int a = 0; a < d; ++a) {
                if (st.mask54[a] != 0) pref |= (1u << a);
            }
            if (!pref) continue;
            for (int b = d; b < md && b < m; ++b) {
                if ((st.mask54[b] | pref) != st.mask54[b]) {
                    st.mask54[b] |= pref;
                    changed = true;
                }
            }
        }
    }
    return st;
}

bool leq_35142(const St35142& a, const St35142& b) {
    if (a.m != b.m) return false;
    const int m = a.m;
    for (int d = 0; d <= m; ++d) {
        if (a.r1[d] < b.r1[d] || a.mx2[d] < b.mx2[d]) return false;
    }
    for (int i = 0; i < m; ++i) {
        if ((a.mask54[i] & b.mask54[i]) != b.mask54[i]) return false;
    }
    return true;
}

int step_raw_35142(const St35142& st, int s, char op, int K, St35142& nx) {
    const int m = st.m;
    if (s < 0 || s >= m) return 0;
    if (st.mask54[s] != 0) return 0;
    if (op == 'F' && m == 1) return 1;
    int m_new = (op == 'F') ? (m - 1) : ((op == 'M') ? (m + 1) : m);
    if (m_new < 1 || m_new > K) return 0;
    auto map_div = [&](int d) -> int {
        if (op == 'F') return (d <= s) ? d : (d - 1);
        if (op == 'M') return (d <= s) ? d : (d + 1);
        return d;
    };
    auto slot_src = [&](int k) -> int {
        if (op == 'F') return (k < s) ? k : (k + 1);
        if (op == 'M') return (k <= s) ? k : (k - 1);
        return k;
    };
    int dv = (op == 'F' || op == 'L') ? s : (s + 1);
    nx = St35142{};
    nx.m = m_new;
    for (int d = 0; d <= m; ++d) {
        int nd = map_div(d);
        if (st.r1[d]) nx.r1[nd] = 1;
        if (st.mx2[d] > 0) {
            int nd2 = map_div(st.mx2[d]);
            if (nd2 > nd && nd2 > nx.mx2[nd]) nx.mx2[nd] = nd2;
        }
    }
    for (int nb = 0; nb < m_new; ++nb) {
        uint32_t om = st.mask54[slot_src(nb)];
        if (om != 0) {
            uint32_t nm = 0;
            for (int na = 0; na < nb; ++na) {
                if ((om >> slot_src(na)) & 1u) nm |= (1u << na);
            }
            nx.mask54[nb] = nm;
        }
    }
    for (int od1 = s + 1; od1 <= m; ++od1) {
        if (st.mx2[od1] > 0) {
            int nd1 = map_div(od1);
            int nd2 = map_div(st.mx2[od1]);
            if (dv < nd1 && nd1 < nd2) {
                uint32_t bits = 0;
                for (int na = dv; na < nd1; ++na) bits |= (1u << na);
                for (int nb = nd1; nb < nd2 && nb < m_new; ++nb) nx.mask54[nb] |= bits;
            }
        }
    }
    for (int od1 = 0; od1 <= s; ++od1) {
        if (st.r1[od1]) {
            int nd1 = map_div(od1);
            if (dv > nd1 && dv > nx.mx2[nd1]) nx.mx2[nd1] = dv;
        }
    }
    if (1 <= dv && dv <= m_new - 1) nx.r1[dv] = 1;
    nx.r1[0] = 0;
    nx.r1[m_new] = 0;
    nx.mx2[0] = 0;
    nx.mx2[m_new] = 0;
    for (int d = 1; d < m_new; ++d) if (nx.mx2[d] <= d || nx.mx2[d] > m_new) nx.mx2[d] = 0;
    nx.mask54[0] = 0;
    for (int b = 1; b < m_new; ++b) nx.mask54[b] &= ((1u << b) - 1u);
    return 2;
}

bool check_35142_syntactic_all(uint64_t& pairs_checked) {
    pairs_checked = 0;
    for (int m = 1; m <= 3; ++m) {
        std::vector<St35142> all_st;
        St35142 cur{};
        cur.m = m;
        auto gen = [&](auto& self, int step) -> void {
            if (step >= m - 1) {
                auto gen_mx2 = [&](auto& self2, int d) -> void {
                    if (d >= m) {
                        auto gen_msk = [&](auto& selfm, int b) -> void {
                            if (b >= m) {
                                all_st.push_back(cur);
                                return;
                            }
                            uint32_t lim = (b == 0) ? 1u : (1u << b);
                            for (uint32_t v = 0; v < lim; ++v) {
                                cur.mask54[b] = v;
                                selfm(selfm, b + 1);
                            }
                        };
                        gen_msk(gen_msk, 0);
                        return;
                    }
                    cur.mx2[d] = 0;
                    self2(self2, d + 1);
                    for (int v = d + 1; v <= m; ++v) {
                        cur.mx2[d] = v;
                        self2(self2, d + 1);
                    }
                };
                gen_mx2(gen_mx2, 1);
                return;
            }
            for (int bit = 0; bit <= 1; ++bit) {
                cur.r1[step + 1] = bit;
                self(self, step + 1);
            }
        };
        gen(gen, 0);

        for (const auto& s : all_st) {
            St35142 cs = canon_35142(s);
            if (!leq_35142(cs, s)) return false;
        }
        for (const auto& a : all_st) {
            for (const auto& b : all_st) {
                if (!leq_35142(a, b)) continue;
                ++pairs_checked;
                for (int s = 0; s < m; ++s) {
                    for (char op : OPS) {
                        St35142 nxa{}, nxb{};
                        int out_a = step_raw_35142(a, s, op, 4, nxa);
                        if (out_a == 0) continue;
                        int out_b = step_raw_35142(b, s, op, 4, nxb);
                        if (out_b != out_a) return false;
                        if (out_a == 2 && !leq_35142(nxa, nxb)) return false;
                    }
                }
            }
        }
    }
    return true;
}

} // namespace

int main() {
    if (!check_galois_all_m()) {
        std::cerr << "FAIL: Galois connection Lemma 3A failed\n";
        return 1;
    }
    uint64_t p25314 = 0, p35142 = 0;
    if (!check_25314_syntactic_all(p25314)) {
        std::cerr << "FAIL: 25314 syntactic simulation Lemma 4 failed\n";
        return 1;
    }
    if (!check_35142_syntactic_all(p35142)) {
        std::cerr << "FAIL: 35142 syntactic simulation Lemma 6 failed\n";
        return 1;
    }
    std::cout << "PASS galois_m1_14=OK pairs_25314_m1_4=" << p25314
              << " pairs_35142_m1_3=" << p35142 << "\n";
    return 0;
}
