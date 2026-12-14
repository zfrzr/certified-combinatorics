// wreath_enum.cpp
// Independent From-Scratch Exact Series Enumerator for Av_n(25314) [OEIS A256195]
// and Av_n(31524) [OEIS A256196] in exact unsigned __int128 arithmetic.
//
// Cross-validation built in:
//   1. Completely independent permutation-prefix backtracking enumerator (zero IE code)
//      verifies s_1..s_10(25314) and s_1..s_10(31524) directly from pattern definitions.
//   2. Layer-pruned canonical Insertion Encoding DP (pruning m_new > N - t at step t,
//      so max open slots never exceed floor((N+1)/2)) computes exact s_1..s_N in u128
//      up to N = 22 (or N = 24 via CLI) and checks exact agreement with backtracking
//      and published OEIS terms.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {

using u128 = unsigned __int128;

std::string u128_to_string(u128 x) {
    if (x == 0) return "0";
    std::string s;
    while (x > 0) {
        s.push_back(static_cast<char>('0' + static_cast<int>(x % 10)));
        x /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

// ============================================================================
// Ground-Truth Prefix Backtracking Enumerator (n = 1..10, zero IE logic)
// ============================================================================

bool append_creates_25314(const int* perm, int len, int v5) {
    // Check if perm[0..len-1] followed by v5 creates pattern 25314:
    // i1 < i2 < i3 < i4 < len with v4 < v1 < v3 < v5 < v2
    for (int i2 = 1; i2 < len - 2; ++i2) {
        int v2 = perm[i2];
        if (v2 <= v5) continue; // need v5 < v2
        for (int i3 = i2 + 1; i3 < len - 1; ++i3) {
            int v3 = perm[i3];
            if (v3 >= v5) continue; // need v3 < v5
            // Need i1 < i2 with v1 < v3, and i4 > i3 with v4 < v1.
            // Equivalently, max_{i1 < i2, perm[i1] < v3} perm[i1] > min_{i4 > i3} perm[i4]!
            int min_v4 = 999;
            for (int i4 = i3 + 1; i4 < len; ++i4) {
                if (perm[i4] < min_v4) min_v4 = perm[i4];
            }
            for (int i1 = 0; i1 < i2; ++i1) {
                int v1 = perm[i1];
                if (min_v4 < v1 && v1 < v3) return true;
            }
        }
    }
    return false;
}

bool append_creates_31524(const int* perm, int len, int v5) {
    // Check if perm[0..len-1] followed by v5 creates pattern 31524:
    // i1 < i2 < i3 < i4 < len with v2 < v4 < v1 < v5 < v3
    for (int i3 = 2; i3 < len - 1; ++i3) {
        int v3 = perm[i3];
        if (v3 <= v5) continue; // need v5 < v3
        for (int i1 = 0; i1 < i3 - 1; ++i1) {
            int v1 = perm[i1];
            if (v1 >= v5) continue; // need v1 < v5
            // Need i2 in (i1, i3) and i4 in (i3, len) with v2 < v4 < v1:
            // Equivalently, min_{i1 < i2 < i3} perm[i2] < max_{i3 < i4 < len, perm[i4] < v1} perm[i4]!
            int max_v4 = -1;
            for (int i4 = i3 + 1; i4 < len; ++i4) {
                if (perm[i4] < v1 && perm[i4] > max_v4) max_v4 = perm[i4];
            }
            if (max_v4 < 0) continue;
            for (int i2 = i1 + 1; i2 < i3; ++i2) {
                if (perm[i2] < max_v4) return true;
            }
        }
    }
    return false;
}

uint64_t backtrack_count(int n, bool is_31524) {
    int perm[16]{};
    uint64_t count = 0;
    auto dfs = [&](auto& self, int depth, uint32_t used_mask) -> void {
        if (depth == n) {
            ++count;
            return;
        }
        for (int val = 1; val <= n; ++val) {
            if ((used_mask >> val) & 1u) continue;
            if (depth >= 4) {
                bool bad = is_31524 ? append_creates_31524(perm, depth, val)
                                    : append_creates_25314(perm, depth, val);
                if (bad) continue;
            }
            perm[depth] = val;
            self(self, depth + 1, used_mask | (1u << val));
        }
    };
    dfs(dfs, 0, 0u);
    return count;
}

// ============================================================================
// Fast Layer-Hash Table for Exact u128 DP
// ============================================================================

class LayerAccumulator {
public:
    void reset(size_t expected_entries) {
        size_t cap = 1024;
        while (cap < expected_entries * 2) cap <<= 1;
        if (keys_.size() != cap) {
            keys_.assign(cap, EMPTY_KEY);
            idx_.assign(cap, 0);
        } else {
            std::fill(keys_.begin(), keys_.end(), EMPTY_KEY);
        }
        mask_ = cap - 1;
        active_keys_.clear();
        active_vals_.clear();
    }

    inline void add(u128 key, u128 delta) {
        if ((active_keys_.size() + 1) * 10 >= keys_.size() * 7) {
            grow();
        }
        size_t slot = mix128(key) & mask_;
        while (true) {
            u128 k = keys_[slot];
            if (k == key) {
                active_vals_[idx_[slot]] += delta;
                return;
            }
            if (k == EMPTY_KEY) {
                uint32_t id = static_cast<uint32_t>(active_keys_.size());
                keys_[slot] = key;
                idx_[slot] = id;
                active_keys_.push_back(key);
                active_vals_.push_back(delta);
                return;
            }
            slot = (slot + 1) & mask_;
        }
    }

    const std::vector<u128>& keys() const { return active_keys_; }
    const std::vector<u128>& vals() const { return active_vals_; }
    size_t size() const { return active_keys_.size(); }

private:
    static constexpr u128 EMPTY_KEY = ~static_cast<u128>(0);

    static inline size_t mix128(u128 x) {
        uint64_t a = static_cast<uint64_t>(x);
        uint64_t b = static_cast<uint64_t>(x >> 64);
        a ^= b + 0x9e3779b97f4a7c15ULL + (a << 6) + (a >> 2);
        a ^= a >> 30;
        a *= 0xbf58476d1ce4e5b9ULL;
        a ^= a >> 27;
        a *= 0x94d049bb133111ebULL;
        a ^= a >> 31;
        return static_cast<size_t>(a);
    }

    void grow() {
        size_t new_cap = keys_.size() * 2;
        keys_.assign(new_cap, EMPTY_KEY);
        idx_.assign(new_cap, 0);
        mask_ = new_cap - 1;
        for (uint32_t id = 0; id < active_keys_.size(); ++id) {
            size_t slot = mix128(active_keys_[id]) & mask_;
            while (keys_[slot] != EMPTY_KEY) slot = (slot + 1) & mask_;
            keys_[slot] = active_keys_[id];
            idx_[slot] = id;
        }
    }

    std::vector<u128> keys_;
    std::vector<uint32_t> idx_;
    size_t mask_ = 0;
    std::vector<u128> active_keys_;
    std::vector<u128> active_vals_;
};

// ============================================================================
// Part A: Independent Exact Pruned IE(25314) Enumerator
// ============================================================================

struct S25314 {
    int m = 1;
    std::array<uint8_t, 16> r1{};
    std::array<uint8_t, 16> md2{};
    std::array<uint8_t, 16> md1{};
};

constexpr uint8_t INF4 = 15;

inline u128 encode_25314(const S25314& s) {
    u128 c = static_cast<u128>(s.m & 0xF);
    for (int d = 1; d < s.m; ++d) {
        if (s.r1[d]) c |= (static_cast<u128>(1) << (3 + d));
        c |= (static_cast<u128>(s.md2[d] & 0xF) << (16 + 4 * (d - 1)));
    }
    for (int a = 0; a < s.m - 1; ++a) {
        c |= (static_cast<u128>(s.md1[a] & 0xF) << (72 + 4 * a));
    }
    return c;
}

inline S25314 decode_25314(u128 c) {
    S25314 s{};
    s.m = static_cast<int>(c & 0xF);
    if (s.m < 1) s.m = 1;
    if (s.m > 14) s.m = 14;
    s.r1.fill(0);
    s.md2.fill(INF4);
    s.md1.fill(INF4);
    for (int d = 1; d < s.m; ++d) {
        s.r1[d] = static_cast<uint8_t>((c >> (3 + d)) & 1);
        s.md2[d] = static_cast<uint8_t>((c >> (16 + 4 * (d - 1))) & 0xF);
    }
    for (int a = 0; a < s.m - 1; ++a) {
        s.md1[a] = static_cast<uint8_t>((c >> (72 + 4 * a)) & 0xF);
    }
    return s;
}

std::vector<u128> enumerate_25314(int N, size_t& peak_states) {
    if (N < 1 || N > 26) throw std::runtime_error("N out of range [1, 26]");
    std::vector<u128> series(N, 0);
    peak_states = 1;

    S25314 init{};
    init.m = 1;
    init.r1.fill(0);
    init.md2.fill(INF4);
    init.md1.fill(INF4);

    LayerAccumulator cur_layer, nxt_layer;
    cur_layer.reset(16);
    cur_layer.add(encode_25314(init), 1);

    std::array<int, 16> map_d{};
    std::array<int, 16> src_a{};

    for (int t = 1; t <= N; ++t) {
        // After step t, only N - t steps remain, so any state with m_new > N - t cannot close!
        const int max_m_after = N - t;
        nxt_layer.reset(std::max<size_t>(64, cur_layer.size() * 2));
        u128 completed_at_t = 0;

        const auto& keys = cur_layer.keys();
        const auto& vals = cur_layer.vals();
        if (keys.size() > peak_states) peak_states = keys.size();

        for (size_t idx = 0; idx < keys.size(); ++idx) {
            const u128 ways = vals[idx];
            const S25314 st = decode_25314(keys[idx]);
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

                for (int op = 0; op < 4; ++op) {
                    if (op == 0 && m == 1) {
                        completed_at_t += ways;
                        continue;
                    }
                    int m_new = (op == 0) ? (m - 1) : ((op == 3) ? (m + 1) : m);
                    if (m_new < 1 || m_new > max_m_after) continue;

                    int dv = (op == 0 || op == 1) ? s : (s + 1);
                    if (op == 0) {
                        for (int d = 0; d <= m; ++d) map_d[d] = (d <= s) ? d : (d - 1);
                        int p = 0;
                        for (int a = 0; a < m; ++a) if (a != s) src_a[p++] = a;
                    } else if (op == 1 || op == 2) {
                        for (int d = 0; d <= m; ++d) map_d[d] = d;
                        for (int a = 0; a < m; ++a) src_a[a] = a;
                    } else {
                        for (int d = 0; d <= m; ++d) map_d[d] = (d <= s) ? d : (d + 1);
                        for (int a = 0; a <= s; ++a) src_a[a] = a;
                        src_a[s + 1] = s;
                        for (int a = s + 1; a < m; ++a) src_a[a + 1] = a;
                    }

                    S25314 nw{};
                    nw.m = m_new;
                    for (int d = 0; d <= m_new; ++d) {
                        nw.r1[d] = 0;
                        nw.md2[d] = INF4;
                    }
                    for (int a = 0; a < m_new; ++a) nw.md1[a] = INF4;

                    for (int d = 0; d <= m; ++d) {
                        int nd = map_d[d];
                        if (st.r1[d]) nw.r1[nd] = 1;
                        if (st.md2[d] < INF4) {
                            int nd2 = map_d[st.md2[d]];
                            if (nd2 < nd && nd2 < nw.md2[nd]) nw.md2[nd] = static_cast<uint8_t>(nd2);
                        }
                    }
                    for (int na = 0; na < m_new; ++na) {
                        int oa = src_a[na];
                        if (st.md1[oa] < INF4) {
                            int nd1 = map_d[st.md1[oa]];
                            if (nd1 > na && nd1 < nw.md1[na]) nw.md1[na] = static_cast<uint8_t>(nd1);
                        }
                    }
                    for (int od1 = s + 1; od1 <= m; ++od1) {
                        if (st.md2[od1] < INF4) {
                            int nd2 = map_d[st.md2[od1]];
                            int nd1 = map_d[od1];
                            for (int na = nd2; na < dv; ++na) {
                                if (nd1 < nw.md1[na]) nw.md1[na] = static_cast<uint8_t>(nd1);
                            }
                        }
                        if (st.r1[od1]) {
                            int nd1 = map_d[od1];
                            if (dv < nd1 && dv < nw.md2[nd1]) nw.md2[nd1] = static_cast<uint8_t>(dv);
                        }
                    }
                    if (1 <= dv && dv <= m_new - 1) nw.r1[dv] = 1;

                    nw.r1[0] = 0;
                    nw.r1[m_new] = 0;
                    nw.md2[0] = INF4;
                    nw.md2[m_new] = INF4;
                    for (int d = 0; d <= m_new; ++d) {
                        if (nw.md2[d] >= d) nw.md2[d] = INF4;
                    }
                    for (int a = 0; a < m_new; ++a) {
                        if (nw.md1[a] >= m_new || nw.md1[a] <= a) nw.md1[a] = INF4;
                    }

                    // Exact online bisimulation canonicalization
                    bool changed = true;
                    while (changed) {
                        changed = false;
                        for (int a = 0; a < m_new; ++a) {
                            for (int b = a + 1; b < m_new; ++b) {
                                uint8_t d = nw.md1[b];
                                if (d < INF4 && nw.md2[d] <= a && d < nw.md1[a]) {
                                    nw.md1[a] = d;
                                    changed = true;
                                }
                            }
                        }
                    }
                    for (int d = 1; d < m_new; ++d) {
                        uint8_t c = nw.md2[d];
                        if (c < INF4) {
                            while (c < d && nw.md1[c] <= d) ++c;
                            nw.md2[d] = (c < d) ? c : INF4;
                        }
                    }

                    nxt_layer.add(encode_25314(nw), ways);
                }
            }
        }

        series[t - 1] = completed_at_t;
        std::swap(cur_layer, nxt_layer);
    }
    return series;
}

// ============================================================================
// Part B: Independent Exact Pruned IE(35142) Enumerator for Av_n(31524)
// ============================================================================

struct S35142 {
    int m = 1;
    std::array<uint8_t, 16> r1{};
    std::array<uint8_t, 16> mx2{};
    std::array<uint16_t, 16> mask54{};
};

inline u128 encode_35142(const S35142& s) {
    u128 c = static_cast<u128>(s.m & 0xF);
    for (int d = 1; d < s.m; ++d) {
        if (s.r1[d]) c |= (static_cast<u128>(1) << (3 + d));
        c |= (static_cast<u128>(s.mx2[d] & 0xF) << (16 + 4 * (d - 1)));
    }
    for (int b = 1; b < s.m; ++b) {
        uint16_t msk = s.mask54[b];
        if (!msk) continue;
        int base = 60 + (b * (b - 1)) / 2;
        for (int a = 0; a < b; ++a) {
            if ((msk >> a) & 1u) c |= (static_cast<u128>(1) << (base + a));
        }
    }
    return c;
}

inline S35142 decode_35142(u128 c) {
    S35142 s{};
    s.m = static_cast<int>(c & 0xF);
    if (s.m < 1) s.m = 1;
    if (s.m > 12) s.m = 12;
    s.r1.fill(0);
    s.mx2.fill(0);
    s.mask54.fill(0);
    for (int d = 1; d < s.m; ++d) {
        s.r1[d] = static_cast<uint8_t>((c >> (3 + d)) & 1);
        s.mx2[d] = static_cast<uint8_t>((c >> (16 + 4 * (d - 1))) & 0xF);
    }
    for (int b = 1; b < s.m; ++b) {
        int base = 60 + (b * (b - 1)) / 2;
        uint16_t msk = 0;
        for (int a = 0; a < b; ++a) {
            if ((c >> (base + a)) & 1) msk = static_cast<uint16_t>(msk | (1u << a));
        }
        s.mask54[b] = msk;
    }
    return s;
}

std::vector<u128> enumerate_31524(int N, size_t& peak_states) {
    if (N < 1 || N > 24) throw std::runtime_error("N out of range [1, 24]");
    std::vector<u128> series(N, 0);
    peak_states = 1;

    S35142 init{};
    init.m = 1;

    LayerAccumulator cur_layer, nxt_layer;
    cur_layer.reset(16);
    cur_layer.add(encode_35142(init), 1);

    std::array<int, 16> map_d{};
    std::array<int, 16> src_a{};

    for (int t = 1; t <= N; ++t) {
        const int max_m_after = N - t;
        nxt_layer.reset(std::max<size_t>(64, cur_layer.size() * 2));
        u128 completed_at_t = 0;

        const auto& keys = cur_layer.keys();
        const auto& vals = cur_layer.vals();
        if (keys.size() > peak_states) peak_states = keys.size();

        for (size_t idx = 0; idx < keys.size(); ++idx) {
            const u128 ways = vals[idx];
            const S35142 st = decode_35142(keys[idx]);
            const int m = st.m;

            for (int s = 0; s < m; ++s) {
                if (st.mask54[s] != 0) continue;

                for (int op = 0; op < 4; ++op) {
                    if (op == 0 && m == 1) {
                        completed_at_t += ways;
                        continue;
                    }
                    int m_new = (op == 0) ? (m - 1) : ((op == 3) ? (m + 1) : m);
                    if (m_new < 1 || m_new > max_m_after) continue;

                    int dv = (op == 0 || op == 1) ? s : (s + 1);
                    if (op == 0) {
                        for (int d = 0; d <= m; ++d) map_d[d] = (d <= s) ? d : (d - 1);
                        int p = 0;
                        for (int a = 0; a < m; ++a) if (a != s) src_a[p++] = a;
                    } else if (op == 1 || op == 2) {
                        for (int d = 0; d <= m; ++d) map_d[d] = d;
                        for (int a = 0; a < m; ++a) src_a[a] = a;
                    } else {
                        for (int d = 0; d <= m; ++d) map_d[d] = (d <= s) ? d : (d + 1);
                        for (int a = 0; a <= s; ++a) src_a[a] = a;
                        src_a[s + 1] = s;
                        for (int a = s + 1; a < m; ++a) src_a[a + 1] = a;
                    }

                    S35142 nw{};
                    nw.m = m_new;

                    for (int d = 0; d <= m; ++d) {
                        int nd = map_d[d];
                        if (st.r1[d]) nw.r1[nd] = 1;
                        if (st.mx2[d] > 0) {
                            int nd2 = map_d[st.mx2[d]];
                            if (nd2 > nd && nd2 > nw.mx2[nd]) nw.mx2[nd] = static_cast<uint8_t>(nd2);
                        }
                    }
                    for (int nb = 0; nb < m_new; ++nb) {
                        int ob = src_a[nb];
                        uint16_t old_m = st.mask54[ob];
                        if (old_m) {
                            uint16_t nm = 0;
                            for (int na = 0; na < nb; ++na) {
                                int oa = src_a[na];
                                if ((old_m >> oa) & 1u) nm = static_cast<uint16_t>(nm | (1u << na));
                            }
                            nw.mask54[nb] = nm;
                        }
                    }
                    for (int od1 = s + 1; od1 <= m; ++od1) {
                        if (st.mx2[od1] > 0) {
                            int nd1 = map_d[od1];
                            int nd2 = map_d[st.mx2[od1]];
                            if (dv < nd1 && nd1 < nd2) {
                                uint16_t a_bits = 0;
                                for (int na = dv; na < nd1; ++na) {
                                    a_bits = static_cast<uint16_t>(a_bits | (1u << na));
                                }
                                if (a_bits) {
                                    for (int nb = nd1; nb < nd2; ++nb) {
                                        nw.mask54[nb] = static_cast<uint16_t>(nw.mask54[nb] | a_bits);
                                    }
                                }
                            }
                        }
                    }
                    for (int od1 = 0; od1 <= s; ++od1) {
                        if (st.r1[od1]) {
                            int nd1 = map_d[od1];
                            if (dv > nd1 && dv > nw.mx2[nd1]) nw.mx2[nd1] = static_cast<uint8_t>(dv);
                        }
                    }
                    if (1 <= dv && dv <= m_new - 1) nw.r1[dv] = 1;

                    nw.r1[0] = 0;
                    nw.r1[m_new] = 0;
                    nw.mx2[0] = 0;
                    nw.mx2[m_new] = 0;
                    for (int d = 0; d <= m_new; ++d) {
                        if (nw.mx2[d] <= d || nw.mx2[d] > m_new) nw.mx2[d] = 0;
                    }
                    nw.mask54[0] = 0;
                    for (int b = 1; b < m_new; ++b) {
                        nw.mask54[b] = static_cast<uint16_t>(nw.mask54[b] & ((1u << b) - 1u));
                    }

                    // Exact online bisimulation canonicalization
                    bool changed = true;
                    while (changed) {
                        changed = false;
                        for (int d = 1; d < m_new; ++d) {
                            if (nw.mx2[d] > d) {
                                for (int e = d + 1; e <= nw.mx2[d] && e < m_new; ++e) {
                                    if (nw.mx2[e] > nw.mx2[d]) {
                                        nw.mx2[d] = nw.mx2[e];
                                        changed = true;
                                    }
                                }
                            }
                        }
                        for (int b = 1; b < m_new; ++b) {
                            for (int a = 0; a < b; ++a) {
                                if ((nw.mask54[b] >> a) & 1u) {
                                    uint16_t u = static_cast<uint16_t>(nw.mask54[b] | nw.mask54[a]);
                                    if (u != nw.mask54[b]) {
                                        nw.mask54[b] = u;
                                        changed = true;
                                    }
                                }
                            }
                        }
                        for (int d = 1; d < m_new; ++d) {
                            if (nw.mx2[d] > d) {
                                for (int a = 1; a < d; ++a) {
                                    if (!nw.mask54[a]) continue;
                                    for (int c = 0; c < a; ++c) {
                                        if ((nw.mask54[a] >> c) & 1u) {
                                            for (int b = d; b < nw.mx2[d]; ++b) {
                                                if (((nw.mask54[b] >> c) & 1u) &&
                                                    !((nw.mask54[b] >> a) & 1u)) {
                                                    nw.mask54[b] = static_cast<uint16_t>(
                                                        nw.mask54[b] | (1u << a));
                                                    changed = true;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }

                    nxt_layer.add(encode_35142(nw), ways);
                }
            }
        }

        series[t - 1] = completed_at_t;
        std::swap(cur_layer, nxt_layer);
    }
    return series;
}

} // namespace

int main(int argc, char** argv) {
    try {
        int N = 22;
        std::string json_out = "projects/stanley-wilf-25314-31524/scripts/work/exact_series.json";
        if (argc >= 2) N = std::stoi(argv[1]);
        if (argc >= 3) json_out = argv[2];

        auto t_bt0 = std::chrono::steady_clock::now();
        std::vector<uint64_t> bt_25314(10), bt_31524(10);
        for (int n = 1; n <= 10; ++n) {
            bt_25314[n - 1] = backtrack_count(n, false);
            bt_31524[n - 1] = backtrack_count(n, true);
        }
        auto t_bt1 = std::chrono::steady_clock::now();

        size_t peak_25314 = 0, peak_31524 = 0;
        auto t_a0 = std::chrono::steady_clock::now();
        std::vector<u128> s_25314 = enumerate_25314(N, peak_25314);
        auto t_a1 = std::chrono::steady_clock::now();
        std::vector<u128> s_31524 = enumerate_31524(N, peak_31524);
        auto t_a2 = std::chrono::steady_clock::now();

        for (int n = 1; n <= std::min(N, 10); ++n) {
            if (s_25314[n - 1] != bt_25314[n - 1]) {
                throw std::runtime_error("Backtracking vs IE(25314) mismatch at n=" + std::to_string(n));
            }
            if (s_31524[n - 1] != bt_31524[n - 1]) {
                throw std::runtime_error("Backtracking vs IE(31524) mismatch at n=" + std::to_string(n));
            }
        }

        // Verify reference OEIS landmarks when N >= 20
        if (N >= 20) {
            if (u128_to_string(s_25314[19]) != "15499968503875136") {
                throw std::runtime_error("OEIS A256195 mismatch at n=20!");
            }
            if (u128_to_string(s_31524[19]) != "16681492660789425") {
                throw std::runtime_error("OEIS A256196 mismatch at n=20!");
            }
        }
        if (N >= 14) {
            if (u128_to_string(s_31524[13]) != "14937175825") {
                throw std::runtime_error("OEIS A256196 mismatch at n=14!");
            }
        }

        double bt_s = std::chrono::duration<double>(t_bt1 - t_bt0).count();
        double s25_s = std::chrono::duration<double>(t_a1 - t_a0).count();
        double s31_s = std::chrono::duration<double>(t_a2 - t_a1).count();

        std::cout << "BACKTRACK_VERIFY_PASS n=1..10 time_s=" << std::fixed << std::setprecision(3) << bt_s << "\n";
        std::cout << "ENUM_25314 N=" << N << " peak_states=" << peak_25314 << " time_s=" << s25_s << "\n";
        for (int n = 1; n <= N; ++n) {
            std::cout << "  s_" << n << "(25314) = " << u128_to_string(s_25314[n - 1]) << "\n";
        }
        std::cout << "ENUM_31524 N=" << N << " peak_states=" << peak_31524 << " time_s=" << s31_s << "\n";
        for (int n = 1; n <= N; ++n) {
            std::cout << "  s_" << n << "(31524) = " << u128_to_string(s_31524[n - 1]) << "\n";
        }

        std::ofstream out(json_out);
        if (!out) throw std::runtime_error("Cannot open JSON output: " + json_out);
        out << "{\n"
            << "  \"N\": " << N << ",\n"
            << "  \"peak_states_25314\": " << peak_25314 << ",\n"
            << "  \"peak_states_31524\": " << peak_31524 << ",\n"
            << "  \"time_s_25314\": " << s25_s << ",\n"
            << "  \"time_s_31524\": " << s31_s << ",\n"
            << "  \"25314\": [";
        for (int i = 0; i < N; ++i) {
            if (i) out << ", ";
            out << u128_to_string(s_25314[i]);
        }
        out << "],\n  \"31524\": [";
        for (int i = 0; i < N; ++i) {
            if (i) out << ", ";
            out << u128_to_string(s_31524[i]);
        }
        out << "]\n}\n";
        std::cout << "WROTE_JSON " << json_out << "\n";
        return 0;
    } catch (const std::exception& ex) {
        std::cerr << "ERROR: " << ex.what() << "\n";
        return 1;
    }
}
