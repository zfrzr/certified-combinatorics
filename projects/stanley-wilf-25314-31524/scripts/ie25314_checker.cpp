// ie25314_checker.cpp
// Standalone Hardened Certificate Verifier for IE_K(25314) (shares ZERO code with solver).
//
// Independently parses IE25314_CERT_V1 via certlib::StrictTokenReader, enforces strict
// overflow/range bounds before any arithmetic, validates state invariants and canonicalization
// fixed-point property (if CANON), checks uniqueness and presence of initial state s0, verifies
// <= K-step completion to DONE from every state via repeated (slot 0, 'F'), and verifies
// q * (Av)_u >= p * v_u in checked u128 arithmetic.

#include "certlib/checked_int.hpp"
#include "certlib/format.hpp"
#include "certlib/io_strict.hpp"
#include "certlib/require.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

namespace {

using certlib::add_u128;
using certlib::fail;
using certlib::mul_u128;
using certlib::require;
using certlib::u128;

constexpr int MAX_K_LIMIT = 14;
constexpr int SENTINEL_INF = 99;

struct ExplicitState {
    int m = 0;
    std::array<int, MAX_K_LIMIT + 1> r1{};
    std::array<int, MAX_K_LIMIT + 1> md2{};
    std::array<int, MAX_K_LIMIT> md1{};

    bool operator==(const ExplicitState& o) const {
        if (m != o.m) return false;
        for (int d = 0; d <= m; ++d) {
            if (r1[d] != o.r1[d] || md2[d] != o.md2[d]) return false;
        }
        for (int a = 0; a < m; ++a) {
            if (md1[a] != o.md1[a]) return false;
        }
        return true;
    }

    bool operator!=(const ExplicitState& o) const { return !(*this == o); }

    bool operator<(const ExplicitState& o) const {
        if (m != o.m) return m < o.m;
        for (int d = 0; d <= m; ++d) {
            if (r1[d] != o.r1[d]) return r1[d] < o.r1[d];
        }
        for (int d = 0; d <= m; ++d) {
            if (md2[d] != o.md2[d]) return md2[d] < o.md2[d];
        }
        for (int a = 0; a < m; ++a) {
            if (md1[a] != o.md1[a]) return md1[a] < o.md1[a];
        }
        return false;
    }
};

ExplicitState initial_state() {
    ExplicitState s{};
    s.m = 1;
    s.r1[0] = 0;
    s.r1[1] = 0;
    s.md2[0] = SENTINEL_INF;
    s.md2[1] = SENTINEL_INF;
    s.md1[0] = SENTINEL_INF;
    return s;
}

ExplicitState apply_dominance_canon(ExplicitState st) {
    const int m = st.m;
    // Rule 1: Leftward slot-closure of md1
    bool changed = true;
    while (changed) {
        changed = false;
        for (int a = 0; a < m; ++a) {
            for (int b = a + 1; b < m; ++b) {
                int d = st.md1[b];
                if (d < SENTINEL_INF && st.md2[d] <= a && d < st.md1[a]) {
                    st.md1[a] = d;
                    changed = true;
                }
            }
        }
    }
    // Rule 2: Blocked-prefix advancement of md2
    for (int d = 1; d < m; ++d) {
        int c = st.md2[d];
        while (c < d && st.md1[c] <= d) {
            ++c;
        }
        st.md2[d] = (c < d) ? c : SENTINEL_INF;
    }
    return st;
}

enum class Outcome { BLOCKED, COMPLETED, OPEN_STATE };

Outcome transition_25314(
    const ExplicitState& st, int s, char op, int K, bool is_canon, ExplicitState& nxt) {
    const int m = st.m;
    if (m < 1 || m > MAX_K_LIMIT || s < 0 || s >= m) {
        return Outcome::BLOCKED;
    }
    // Value-4 guard for 25314
    for (int a = 0; a < s; ++a) {
        if (st.md1[a] <= s) {
            return Outcome::BLOCKED;
        }
    }
    if (op == 'M' && m + 1 > K) {
        return Outcome::BLOCKED;
    }
    if (op == 'F' && m == 1) {
        return Outcome::COMPLETED;
    }

    int m_new = 0;
    int dv = 0;
    auto map_div = [&](int d) -> int {
        if (op == 'F') return (d <= s) ? d : (d - 1);
        if (op == 'M') return (d <= s) ? d : (d + 1);
        return d;
    };

    std::array<int, MAX_K_LIMIT> slot_src{};
    if (op == 'F') {
        m_new = m - 1;
        dv = s;
        int p = 0;
        for (int i = 0; i < s; ++i) slot_src[p++] = i;
        for (int i = s + 1; i < m; ++i) slot_src[p++] = i;
    } else if (op == 'L') {
        m_new = m;
        dv = s;
        for (int i = 0; i < m; ++i) slot_src[i] = i;
    } else if (op == 'R') {
        m_new = m;
        dv = s + 1;
        for (int i = 0; i < m; ++i) slot_src[i] = i;
    } else { // 'M'
        m_new = m + 1;
        dv = s + 1;
        int p = 0;
        for (int i = 0; i <= s; ++i) slot_src[p++] = i;
        slot_src[p++] = s;
        for (int i = s + 1; i < m; ++i) slot_src[p++] = i;
    }

    if (m_new < 1 || m_new > MAX_K_LIMIT) {
        return Outcome::BLOCKED;
    }
    nxt = ExplicitState{};
    nxt.m = m_new;
    for (int d = 0; d <= m_new; ++d) {
        nxt.r1[d] = 0;
        nxt.md2[d] = SENTINEL_INF;
    }
    for (int a = 0; a < m_new; ++a) {
        nxt.md1[a] = SENTINEL_INF;
    }

    for (int d = 0; d <= m; ++d) {
        int nd = map_div(d);
        if (st.r1[d]) nxt.r1[nd] = 1;
        if (st.md2[d] < SENTINEL_INF) {
            int nd2 = map_div(st.md2[d]);
            if (nd2 < nd && nd2 < nxt.md2[nd]) {
                nxt.md2[nd] = nd2;
            }
        }
    }

    for (int na = 0; na < m_new; ++na) {
        int oa = slot_src[na];
        if (st.md1[oa] < SENTINEL_INF) {
            int nd1 = map_div(st.md1[oa]);
            if (nd1 > na && nd1 < nxt.md1[na]) {
                nxt.md1[na] = nd1;
            }
        }
    }

    for (int od1 = s + 1; od1 <= m; ++od1) {
        if (st.md2[od1] < SENTINEL_INF) {
            int nd2 = map_div(st.md2[od1]);
            int nd1 = map_div(od1);
            for (int na = nd2; na <= dv - 1; ++na) {
                if (nd1 < nxt.md1[na]) {
                    nxt.md1[na] = nd1;
                }
            }
        }
        if (st.r1[od1]) {
            int nd1 = map_div(od1);
            if (dv < nd1 && dv < nxt.md2[nd1]) {
                nxt.md2[nd1] = dv;
            }
        }
    }

    if (1 <= dv && dv <= m_new - 1) {
        nxt.r1[dv] = 1;
    }

    // Boundary cleanup
    nxt.r1[0] = 0;
    nxt.r1[m_new] = 0;
    nxt.md2[0] = SENTINEL_INF;
    nxt.md2[m_new] = SENTINEL_INF;
    for (int d = 0; d <= m_new; ++d) {
        if (nxt.md2[d] >= d) nxt.md2[d] = SENTINEL_INF;
    }
    for (int a = 0; a < m_new; ++a) {
        if (nxt.md1[a] >= m_new || nxt.md1[a] <= a) nxt.md1[a] = SENTINEL_INF;
    }

    if (is_canon) {
        nxt = apply_dominance_canon(nxt);
    }

    return Outcome::OPEN_STATE;
}

} // namespace

int main(int argc, char** argv) {
    if (argc != 2) {
        fail(std::string("usage: ") + argv[0] + " <cert_path>");
    }

    certlib::StrictTokenReader reader(argv[1]);

    const std::string magic = reader.require_token(32);
    require(magic == "IE25314_CERT_V1", "invalid header magic (expected IE25314_CERT_V1)");

    const std::string mode = reader.require_token(16);
    require(mode == "RAW" || mode == "CANON", "invalid mode (expected RAW or CANON)");
    const bool is_canon = (mode == "CANON");

    const uint64_t K_u64 = reader.next_u64(1, MAX_K_LIMIT);
    const uint64_t M_u64 = reader.next_u64(1, 10000000ULL);
    const uint64_t p = reader.next_u64(1, 1000000000000000ULL);
    const uint64_t q = reader.next_u64(1, 1000000000000000ULL);
    require(p <= 4ULL * MAX_K_LIMIT * q, "p/q exceeds maximum possible out-degree bound");

    const int K = static_cast<int>(K_u64);
    const size_t M = static_cast<size_t>(M_u64);

    struct Row {
        ExplicitState st;
        uint64_t v = 0;
    };

    std::vector<Row> rows;
    rows.reserve(M);

    const ExplicitState s0 = initial_state();
    bool found_s0 = false;

    for (size_t i = 0; i < M; ++i) {
        ExplicitState st{};
        st.m = static_cast<int>(reader.next_u64(1, K_u64));

        for (int d = 0; d <= st.m; ++d) {
            st.r1[d] = static_cast<int>(reader.next_u64(0, 1ULL));
        }
        require(st.r1[0] == 0 && st.r1[st.m] == 0,
                "boundary invariant r1[0]=r1[m]=0 violated at row " + std::to_string(i));

        for (int d = 0; d <= st.m; ++d) {
            int iv = static_cast<int>(reader.next_u64(0, SENTINEL_INF));
            if (d == 0 || d == st.m) {
                require(iv == SENTINEL_INF,
                        "boundary invariant md2[0]=md2[m]=99 violated at row " + std::to_string(i));
            } else {
                require(iv == SENTINEL_INF || iv < d,
                        "md2[d] not in [0, d-1] U {99} at row " + std::to_string(i));
            }
            st.md2[d] = iv;
        }

        for (int a = 0; a < st.m; ++a) {
            int iv = static_cast<int>(reader.next_u64(0, SENTINEL_INF));
            require(iv == SENTINEL_INF || (iv > a && iv < st.m),
                    "md1[a] not in [a+1, m-1] U {99} at row " + std::to_string(i));
            st.md1[a] = iv;
        }

        if (is_canon) {
            require(apply_dominance_canon(st) == st,
                    "state at row " + std::to_string(i) + " is not fixed under canonicalization");
        }

        const uint64_t v_i = reader.next_u64(1, 1000000000000ULL);
        if (st == s0) {
            found_s0 = true;
        }
        rows.push_back({st, v_i});
    }

    reader.require_eof();
    require(found_s0, "initial state s0 not present in certificate");

    // Sort copy for uniqueness verification and O(log M) binary-search lookup
    std::vector<Row> sorted_rows = rows;
    std::sort(sorted_rows.begin(), sorted_rows.end(),
              [](const Row& lhs, const Row& rhs) { return lhs.st < rhs.st; });
    for (size_t i = 1; i < sorted_rows.size(); ++i) {
        require(sorted_rows[i].st != sorted_rows[i - 1].st,
                "duplicate state tuple found in certificate");
    }

    auto lookup_v = [&](const ExplicitState& key) -> uint64_t {
        auto it = std::lower_bound(
            sorted_rows.begin(), sorted_rows.end(), key,
            [](const Row& r, const ExplicitState& k) { return r.st < k; });
        if (it == sorted_rows.end() || it->st != key) {
            return 0ULL;
        }
        return it->v;
    };

    constexpr char OPS[4] = {'F', 'L', 'R', 'M'};
    ExplicitState nxt{};

    // Verify for EVERY state in certificate:
    //   1) Repeating (slot 0, 'F') exactly m <= K times reaches COMPLETED with zero rejections.
    //   2) Collatz-Wielandt inequality q * (Av)_u >= p * v_u holds in exact checked u128.
    for (size_t u = 0; u < M; ++u) {
        const ExplicitState& cur = rows[u].st;

        ExplicitState walk = cur;
        for (int step = 1; step <= cur.m; ++step) {
            ExplicitState walk_nxt{};
            Outcome out = transition_25314(walk, 0, 'F', K, is_canon, walk_nxt);
            if (step < cur.m) {
                require(out == Outcome::OPEN_STATE,
                        "state " + std::to_string(u) + " failed intermediate (0,'F') step");
                walk = walk_nxt;
            } else {
                require(out == Outcome::COMPLETED,
                        "state " + std::to_string(u) + " did not reach DONE after m (0,'F') steps");
            }
        }

        u128 av_u = 0;
        for (int s = 0; s < cur.m; ++s) {
            for (char op : OPS) {
                Outcome out = transition_25314(cur, s, op, K, is_canon, nxt);
                if (out == Outcome::OPEN_STATE) {
                    av_u = add_u128(av_u, lookup_v(nxt));
                }
            }
        }

        const u128 lhs = mul_u128(static_cast<u128>(q), av_u);
        const u128 rhs = mul_u128(static_cast<u128>(p), static_cast<u128>(rows[u].v));
        require(lhs >= rhs,
                "Collatz-Wielandt inequality q*(Av)_u >= p*v_u failed at row " + std::to_string(u));
    }

    const std::string lb_9 = certlib::format_floor_dec_u128(p, q, 9);
    std::cout << "PASS mode=" << mode
              << " K=" << K
              << " M=" << M
              << " lb_9=" << lb_9
              << " p=" << p
              << " q=" << q << "\n";
    return 0;
}
