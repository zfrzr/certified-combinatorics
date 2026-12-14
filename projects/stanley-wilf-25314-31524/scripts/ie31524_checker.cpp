// ie31524_checker.cpp
// Standalone Hardened Certificate Verifier for IE_K(35142) [Av(31524) = Av(35142)^C]
// (shares ZERO code with ie31524_solver.cpp).
//
// Independently parses IE31524_CERT_V1 via certlib::StrictTokenReader, validates overflow/range
// bounds prior to arithmetic, checks state structural invariants and 3-rule dominance
// canonicalization fixed point (if CANON), checks uniqueness and presence of s0, verifies
// <= K-step completion via repeated (slot 0, 'F') from every state in the certificate, and
// verifies q * (Av)_u >= p * v_u in exact checked u128 arithmetic.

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

constexpr int MAX_K_LIMIT = 12;

struct CertState {
    int m = 0;
    std::array<int, 16> r1{};
    std::array<int, 16> mx2{};
    std::array<uint32_t, 16> mask54{};

    bool operator==(const CertState& o) const {
        if (m != o.m) return false;
        for (int d = 0; d <= m; ++d) {
            if (r1[d] != o.r1[d] || mx2[d] != o.mx2[d]) return false;
        }
        for (int b = 0; b < m; ++b) {
            if (mask54[b] != o.mask54[b]) return false;
        }
        return true;
    }

    bool operator!=(const CertState& o) const { return !(*this == o); }

    bool operator<(const CertState& o) const {
        if (m != o.m) return m < o.m;
        for (int d = 0; d <= m; ++d) {
            if (r1[d] != o.r1[d]) return r1[d] < o.r1[d];
        }
        for (int d = 0; d <= m; ++d) {
            if (mx2[d] != o.mx2[d]) return mx2[d] < o.mx2[d];
        }
        for (int b = 0; b < m; ++b) {
            if (mask54[b] != o.mask54[b]) return mask54[b] < o.mask54[b];
        }
        return false;
    }
};

CertState make_s0() {
    CertState s{};
    s.m = 1;
    return s;
}

CertState canonicalize_35142(CertState st) {
    const int m = st.m;
    bool changed = true;
    while (changed) {
        changed = false;
        for (int d = 1; d < m; ++d) {
            if (st.mx2[d] > d) {
                for (int e = d + 1; e <= st.mx2[d] && e < m; ++e) {
                    if (st.mx2[e] > st.mx2[d]) {
                        st.mx2[d] = st.mx2[e];
                        changed = true;
                    }
                }
            }
        }
        for (int b = 1; b < m; ++b) {
            for (int a = 0; a < b; ++a) {
                if ((st.mask54[b] >> a) & 1u) {
                    uint32_t u = st.mask54[b] | st.mask54[a];
                    if (u != st.mask54[b]) {
                        st.mask54[b] = u;
                        changed = true;
                    }
                }
            }
        }
        for (int d = 1; d < m; ++d) {
            if (st.mx2[d] > d) {
                for (int a = 1; a < d; ++a) {
                    for (int c = 0; c < a; ++c) {
                        if ((st.mask54[a] >> c) & 1u) {
                            for (int b = d; b < st.mx2[d]; ++b) {
                                if (((st.mask54[b] >> c) & 1u) && !((st.mask54[b] >> a) & 1u)) {
                                    st.mask54[b] |= (1u << a);
                                    changed = true;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    return st;
}

enum class TransTag { BLOCKED, DONE, OPEN };

TransTag step_35142_independent(
    const CertState& st, int s, char op, int K, bool is_canon, CertState& nxt) {
    const int m = st.m;
    if (m < 1 || m > MAX_K_LIMIT || s < 0 || s >= m) {
        return TransTag::BLOCKED;
    }
    if (st.mask54[s] != 0) {
        return TransTag::BLOCKED;
    }
    if (op == 'M' && m + 1 > K) {
        return TransTag::BLOCKED;
    }
    if (op == 'F' && m == 1) {
        return TransTag::DONE;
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
    } else {
        m_new = m + 1;
        dv = s + 1;
        int p = 0;
        for (int i = 0; i <= s; ++i) slot_src[p++] = i;
        slot_src[p++] = s;
        for (int i = s + 1; i < m; ++i) slot_src[p++] = i;
    }

    if (m_new < 1 || m_new > MAX_K_LIMIT) {
        return TransTag::BLOCKED;
    }

    nxt = CertState{};
    nxt.m = m_new;

    for (int d = 0; d <= m; ++d) {
        int nd = map_div(d);
        if (st.r1[d]) nxt.r1[nd] = 1;
        if (st.mx2[d] > 0) {
            int nd2 = map_div(st.mx2[d]);
            if (nd2 > nd && nd2 > nxt.mx2[nd]) {
                nxt.mx2[nd] = nd2;
            }
        }
    }

    for (int nb = 0; nb < m_new; ++nb) {
        int ob = slot_src[nb];
        uint32_t old_mask = st.mask54[ob];
        if (old_mask != 0) {
            uint32_t nm = 0;
            for (int na = 0; na < nb; ++na) {
                int oa = slot_src[na];
                if ((old_mask >> oa) & 1u) {
                    nm |= (1u << na);
                }
            }
            nxt.mask54[nb] = nm;
        }
    }

    for (int od1 = s + 1; od1 <= m; ++od1) {
        if (st.mx2[od1] > 0) {
            int nd1 = map_div(od1);
            int nd2 = map_div(st.mx2[od1]);
            if (dv < nd1 && nd1 < nd2) {
                uint32_t a_bits = 0;
                for (int na = dv; na < nd1; ++na) {
                    a_bits |= (1u << na);
                }
                if (a_bits != 0) {
                    for (int nb = nd1; nb < nd2; ++nb) {
                        nxt.mask54[nb] |= a_bits;
                    }
                }
            }
        }
    }

    for (int od1 = 0; od1 <= s; ++od1) {
        if (st.r1[od1]) {
            int nd1 = map_div(od1);
            if (dv > nd1 && dv > nxt.mx2[nd1]) {
                nxt.mx2[nd1] = dv;
            }
        }
    }

    if (1 <= dv && dv <= m_new - 1) {
        nxt.r1[dv] = 1;
    }

    nxt.r1[0] = 0;
    nxt.r1[m_new] = 0;
    nxt.mx2[0] = 0;
    nxt.mx2[m_new] = 0;
    for (int d = 0; d <= m_new; ++d) {
        if (nxt.mx2[d] <= d || nxt.mx2[d] > m_new) nxt.mx2[d] = 0;
    }
    nxt.mask54[0] = 0;
    for (int b = 1; b < m_new; ++b) {
        nxt.mask54[b] &= ((1u << b) - 1u);
    }

    if (is_canon) {
        nxt = canonicalize_35142(nxt);
    }

    return TransTag::OPEN;
}

} // namespace

int main(int argc, char** argv) {
    if (argc != 2) {
        fail(std::string("usage: ") + argv[0] + " <cert_path>");
    }

    certlib::StrictTokenReader reader(argv[1]);

    const std::string magic = reader.require_token(32);
    require(magic == "IE31524_CERT_V1", "invalid header magic (expected IE31524_CERT_V1)");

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

    struct Entry {
        CertState st;
        uint64_t v = 0;
    };

    std::vector<Entry> rows;
    rows.reserve(M);
    const CertState s0 = make_s0();
    bool found_s0 = false;

    for (size_t i = 0; i < M; ++i) {
        CertState st{};
        st.m = static_cast<int>(reader.next_u64(1, K_u64));

        for (int d = 0; d <= st.m; ++d) {
            st.r1[d] = static_cast<int>(reader.next_u64(0, 1ULL));
        }
        require(st.r1[0] == 0 && st.r1[st.m] == 0,
                "boundary invariant r1[0]=r1[m]=0 violated at row " + std::to_string(i));

        for (int d = 0; d <= st.m; ++d) {
            int iv = static_cast<int>(reader.next_u64(0, static_cast<uint64_t>(st.m)));
            if (d == 0 || d == st.m) {
                require(iv == 0,
                        "boundary invariant mx2[0]=mx2[m]=0 violated at row " + std::to_string(i));
            } else {
                require(iv == 0 || (iv > d && iv <= st.m),
                        "mx2[d] not in {0} U [d+1, m] at row " + std::to_string(i));
            }
            st.mx2[d] = iv;
        }

        for (int b = 0; b < st.m; ++b) {
            const uint64_t max_mask = (b == 0) ? 0ULL : ((1ULL << b) - 1ULL);
            st.mask54[b] = static_cast<uint32_t>(reader.next_u64(0, max_mask));
        }

        if (is_canon) {
            require(canonicalize_35142(st) == st,
                    "state at row " + std::to_string(i) + " is not fixed under canonicalization");
        }

        const uint64_t v_i = reader.next_u64(1, 1000000000000ULL);
        if (st == s0) found_s0 = true;
        rows.push_back({st, v_i});
    }

    reader.require_eof();
    require(found_s0, "initial state s0 not present in certificate");

    std::vector<Entry> sorted_rows = rows;
    std::sort(sorted_rows.begin(), sorted_rows.end(),
              [](const Entry& a, const Entry& b) { return a.st < b.st; });
    for (size_t i = 1; i < sorted_rows.size(); ++i) {
        require(sorted_rows[i].st != sorted_rows[i - 1].st,
                "duplicate state tuple found in certificate");
    }

    auto lookup_v = [&](const CertState& key) -> uint64_t {
        auto it = std::lower_bound(
            sorted_rows.begin(), sorted_rows.end(), key,
            [](const Entry& e, const CertState& k) { return e.st < k; });
        if (it == sorted_rows.end() || it->st != key) return 0ULL;
        return it->v;
    };

    constexpr char OPS[4] = {'F', 'L', 'R', 'M'};
    CertState nxt{};

    for (size_t u = 0; u < M; ++u) {
        const CertState& cur = rows[u].st;

        // Verify <= K-step completion via (slot 0, 'F') repeated m times
        CertState walk = cur;
        for (int step = 1; step <= cur.m; ++step) {
            CertState wnxt{};
            TransTag tag = step_35142_independent(walk, 0, 'F', K, is_canon, wnxt);
            if (step < cur.m) {
                require(tag == TransTag::OPEN,
                        "state " + std::to_string(u) + " failed intermediate (0,'F') step");
                walk = wnxt;
            } else {
                require(tag == TransTag::DONE,
                        "state " + std::to_string(u) + " failed final (0,'F') completion");
            }
        }

        u128 av_u = 0;
        for (int s = 0; s < cur.m; ++s) {
            for (char op : OPS) {
                TransTag tag = step_35142_independent(cur, s, op, K, is_canon, nxt);
                if (tag == TransTag::OPEN) {
                    av_u = add_u128(av_u, lookup_v(nxt));
                }
            }
        }

        const u128 lhs = mul_u128(static_cast<u128>(q), av_u);
        const u128 rhs = mul_u128(static_cast<u128>(p), static_cast<u128>(rows[u].v));
        require(lhs >= rhs,
                "Collatz-Wielandt inequality failed at row " + std::to_string(u));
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
