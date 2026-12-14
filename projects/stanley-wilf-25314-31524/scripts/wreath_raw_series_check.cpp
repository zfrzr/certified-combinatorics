// wreath_raw_series_check.cpp
// Standalone Raw Insertion-Encoding Series Verifier for M <= 24 (ZERO canonicalization,
// ZERO shared code with wreath_enum.cpp).
//
// Recomputes exact |Av_n(25314)| or |Av_n(31524)| (= |Av_n(35142)|) for 1 <= n <= M (M <= 24)
// by uncanonicalized layer-pruned insertion encoding (after step t, m_new <= min(1 + t, M - t),
// so max open slots never exceed floor((M + 1) / 2) <= 12 < 16).

#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>

namespace {

using u128 = unsigned __int128;

std::string to_dec(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(static_cast<char>('0' + static_cast<int>(v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

struct Raw25314 {
    int m = 1;
    std::array<int, 16> r1{};
    std::array<int, 16> md2{};
    std::array<int, 16> md1{};

    bool operator<(const Raw25314& o) const {
        if (m != o.m) return m < o.m;
        for (int i = 0; i <= m; ++i) {
            if (r1[i] != o.r1[i]) return r1[i] < o.r1[i];
            if (md2[i] != o.md2[i]) return md2[i] < o.md2[i];
        }
        for (int i = 0; i < m; ++i) {
            if (md1[i] != o.md1[i]) return md1[i] < o.md1[i];
        }
        return false;
    }
};

struct Raw35142 {
    int m = 1;
    std::array<int, 16> r1{};
    std::array<int, 16> mx2{};
    std::array<uint16_t, 16> mask54{};

    bool operator<(const Raw35142& o) const {
        if (m != o.m) return m < o.m;
        for (int i = 0; i <= m; ++i) {
            if (r1[i] != o.r1[i]) return r1[i] < o.r1[i];
            if (mx2[i] != o.mx2[i]) return mx2[i] < o.mx2[i];
        }
        for (int i = 0; i < m; ++i) {
            if (mask54[i] != o.mask54[i]) return mask54[i] < o.mask54[i];
        }
        return false;
    }
};

constexpr int INF = 99;
constexpr char OPS[4] = {'F', 'L', 'R', 'M'};

std::vector<u128> enum_raw_25314(int M) {
    Raw25314 s0{};
    s0.m = 1;
    s0.md2.fill(INF);
    s0.md1.fill(INF);

    std::vector<u128> ans(static_cast<size_t>(M), 0);
    std::map<Raw25314, u128> cur;
    cur[s0] = 1;

    for (int step = 1; step <= M; ++step) {
        const int max_m_next = M - step;
        std::map<Raw25314, u128> nxt_map;
        u128 completed = 0;

        for (const auto& kv : cur) {
            const Raw25314& st = kv.first;
            const u128 ways = kv.second;
            const int m = st.m;

            for (int s = 0; s < m; ++s) {
                bool blocked = false;
                for (int a = 0; a < s; ++a) {
                    if (st.md1[a] <= s) {
                        blocked = true;
                        break;
                    }
                }
                if (blocked) continue;

                for (char op : OPS) {
                    if (op == 'F' && m == 1) {
                        completed += ways;
                        continue;
                    }
                    int m_new = (op == 'F') ? (m - 1) : ((op == 'M') ? (m + 1) : m);
                    if (m_new < 1 || m_new > max_m_next) continue;

                    auto map_div = [&](int d) -> int {
                        if (op == 'F') return (d <= s) ? d : (d - 1);
                        if (op == 'M') return (d <= s) ? d : (d + 1);
                        return d;
                    };
                    auto slot_src = [&](int na) -> int {
                        if (op == 'F') return (na < s) ? na : (na + 1);
                        if (op == 'M') return (na <= s) ? na : (na - 1);
                        return na;
                    };
                    const int dv = (op == 'F' || op == 'L') ? s : (s + 1);

                    Raw25314 nx{};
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
                            if (na < nd1 && nd1 < nx.md1[na]) nx.md1[na] = nd1;
                        }
                    }
                    for (int od1 = s + 1; od1 <= m; ++od1) {
                        int nd1 = map_div(od1);
                        if (st.md2[od1] < INF) {
                            int nd2 = map_div(st.md2[od1]);
                            for (int na = nd2; na < dv; ++na) {
                                if (nd1 < nx.md1[na]) nx.md1[na] = nd1;
                            }
                        }
                        if (st.r1[od1] && dv < nd1 && dv < nx.md2[nd1]) {
                            nx.md2[nd1] = dv;
                        }
                    }
                    if (1 <= dv && dv <= m_new - 1) nx.r1[dv] = 1;
                    nx.r1[0] = 0;
                    nx.r1[m_new] = 0;
                    nx.md2[0] = INF;
                    nx.md2[m_new] = INF;
                    for (int d = 1; d < m_new; ++d) {
                        if (nx.md2[d] >= d) nx.md2[d] = INF;
                    }
                    for (int a = 0; a < m_new; ++a) {
                        if (nx.md1[a] <= a || nx.md1[a] >= m_new) nx.md1[a] = INF;
                    }
                    nxt_map[nx] += ways;
                }
            }
        }
        ans[static_cast<size_t>(step - 1)] = completed;
        cur.swap(nxt_map);
    }
    return ans;
}

std::vector<u128> enum_raw_35142(int M) {
    Raw35142 s0{};
    s0.m = 1;

    std::vector<u128> ans(static_cast<size_t>(M), 0);
    std::map<Raw35142, u128> cur;
    cur[s0] = 1;

    for (int step = 1; step <= M; ++step) {
        const int max_m_next = M - step;
        std::map<Raw35142, u128> nxt_map;
        u128 completed = 0;

        for (const auto& kv : cur) {
            const Raw35142& st = kv.first;
            const u128 ways = kv.second;
            const int m = st.m;

            for (int s = 0; s < m; ++s) {
                if (st.mask54[s] != 0) continue;

                for (char op : OPS) {
                    if (op == 'F' && m == 1) {
                        completed += ways;
                        continue;
                    }
                    int m_new = (op == 'F') ? (m - 1) : ((op == 'M') ? (m + 1) : m);
                    if (m_new < 1 || m_new > max_m_next) continue;

                    auto map_div = [&](int d) -> int {
                        if (op == 'F') return (d <= s) ? d : (d - 1);
                        if (op == 'M') return (d <= s) ? d : (d + 1);
                        return d;
                    };
                    auto slot_src = [&](int na) -> int {
                        if (op == 'F') return (na < s) ? na : (na + 1);
                        if (op == 'M') return (na <= s) ? na : (na - 1);
                        return na;
                    };
                    const int dv = (op == 'F' || op == 'L') ? s : (s + 1);

                    Raw35142 nx{};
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
                        uint16_t om = st.mask54[slot_src(nb)];
                        if (om != 0) {
                            uint16_t nm = 0;
                            for (int na = 0; na < nb; ++na) {
                                if ((om >> slot_src(na)) & 1u) nm |= static_cast<uint16_t>(1u << na);
                            }
                            nx.mask54[nb] = nm;
                        }
                    }
                    for (int od1 = s + 1; od1 <= m; ++od1) {
                        if (st.mx2[od1] > 0) {
                            int nd1 = map_div(od1);
                            int nd2 = map_div(st.mx2[od1]);
                            if (dv < nd1 && nd1 < nd2) {
                                uint16_t bits = 0;
                                for (int na = dv; na < nd1; ++na) bits |= static_cast<uint16_t>(1u << na);
                                for (int nb = nd1; nb < nd2; ++nb) nx.mask54[nb] |= bits;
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
                    for (int d = 1; d < m_new; ++d) {
                        if (nx.mx2[d] <= d || nx.mx2[d] > m_new) nx.mx2[d] = 0;
                    }
                    nx.mask54[0] = 0;
                    for (int b = 1; b < m_new; ++b) {
                        nx.mask54[b] &= static_cast<uint16_t>((1u << b) - 1u);
                    }
                    nxt_map[nx] += ways;
                }
            }
        }
        ans[static_cast<size_t>(step - 1)] = completed;
        cur.swap(nxt_map);
    }
    return ans;
}

} // namespace

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: " << argv[0] << " <25314|31524> <M<=24>\n";
        return 1;
    }
    std::string pat = argv[1];
    int M = std::stoi(argv[2]);
    if (M < 1 || M > 24 || (pat != "25314" && pat != "31524")) {
        std::cerr << "FAIL: invalid args\n";
        return 1;
    }
    auto res = (pat == "25314") ? enum_raw_25314(M) : enum_raw_35142(M);
    for (int i = 0; i < M; ++i) {
        if (i > 0) std::cout << ",";
        std::cout << to_dec(res[static_cast<size_t>(i)]);
    }
    std::cout << "\n";
    return 0;
}
