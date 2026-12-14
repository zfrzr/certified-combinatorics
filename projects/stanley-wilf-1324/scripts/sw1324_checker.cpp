// Hardened Standalone Independent Exact-Integer C++17 Certificate Verifier
// for Av(1324) Upper Bounds (Constant 30a) and Dependent Av(12435) Bounds
//
// Zero shared code with sw1324_solver.cpp. Zero floating-point types or arithmetic anywhere.
// Built on the verifier-only exact-arithmetic header library scripts/cpp/certlib/ (base 2^64 BigInt)
// to verify:
//   1. Strict ASCII integer token syntax via certlib::StrictTokenReader (rejects floats,
//      scientific notation, leading zeros, embedded NULs, and trailing garbage).
//   2. Parameter, window, and dead-history canonicalization invariants on every automaton state.
//   3. 100% initial window coverage (12-free Blue x 21-free Red lookahead-k windows).
//   4. 100% transition closure and exact BigInt Collatz-Wielandt inequality:
//        lamDen * (bTerm + rTerm) <= lamNum * Dw * kap(st)
//      and minKap <= kap(st) <= maxKap on every state.
//   5. Domino generating-function analyticity on [0, z0]:
//      - DOMINO_TRACK1_CUBIC_V1 (maxLv = 1): exact 4-quarter Mobius-Pascal negativity of
//        Brignall's cubic Phi(z; x, y) < 0 on [0, z0] with 0 < z0 < min(1, 1/x).
//      - DOMINO_M2_ALGEBRAIC_V1 (maxLv = 2):
//        (a) Exact BigRat arch-grammar series d_0..d_22 > 0 cross-checked for n = 0..8
//            against exhaustive brute-force combinatorial domino enumeration (61,417 total dominoes;
//            49,335 at n = 8), Q_U(U_+(z), z) == 0 mod z^23, R_K(D_2(z), U_+(z), z) == 0 mod z^23,
//            Hensel simple-order check ord_{z=0} d_Y R_K == 2, and exact characteristic-0 BigInt
//            subresultant-parameterization elimination proving R_K(D_2(z), U_+(z), z) == 0 in Q[[z]].
//        (b) Independent multi-prime Sylvester resultant + explicit BigInt Hadamard bound
//            (prod p_i > 2 * B_Hadamard) via certlib::CrtReconstructor reconstructing exact
//            A_res(z), B_res(z) in Z[z], exact BigInt polynomial division
//            tilde_G = (Phi_raw / z^e0) / Phi_2, and characteristic-0 multiplicity-drop division
//            tilde_G | (Phi_raw / z^e0)'(z).
//        (c) Depth-0 BigInt Mobius-Pascal root-freeness of delta_U(z), q2(z)/z, Lead_Y(z),
//            Q_U(1,z)/z < 0 < Q_U(2,z), and Norm(R_K(2,U,z)) != 0 on (0, z0].
//        (d) Exact disjoint dyadic coverage of (0, 1] by root-free VCA leaves + excluded boxes,
//            verifying conjugate-sheet exclusion (Box #1) and 22-term positive series lower bound
//            + 2D Mobius-Bernstein d_Y R_K negativity (Box #2).
//   6. Direction-safe CEILING decimal output for L(1324) <= lam / z0 and L(12435) <= (1 + sqrt(UB))^2.

#include "certlib/bernstein.hpp"
#include "certlib/bigint.hpp"
#include "certlib/bigrat.hpp"
#include "certlib/checked_int.hpp"
#include "certlib/io_strict.hpp"
#include "certlib/poly.hpp"
#include "certlib/require.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace {

using certlib::BigInt;
using certlib::BigRat;
using certlib::BigUint;
using certlib::CrtReconstructor;
using certlib::DyadicInterval;
using certlib::PolyZ;
using certlib::StrictTokenReader;
using certlib::fail;
using certlib::is_prime_u64;
using certlib::mod_inv_u64;
using certlib::mod_pow_u64;
using certlib::pascal_shift_plus1_inplace;
using certlib::require;
using certlib::u128;
using certlib::verify_dyadic_cover_0_1;
using certlib::verify_no_roots_0_z0;
using certlib::verify_strict_sign_on_interval;

// Dependent length-5 bound L(12435) = (1 + sqrt(L(1324)))^2 direction-safe ceiling!
std::string ceil_dependent_12435(const BigUint& ub_num, const BigUint& ub_den, int digits = 9) {
    // Let S = 10^(digits + 4). Compute A = ceil(sqrt(ub_num * ub_den * S^2)) >= S * sqrt(ub_num * ub_den).
    // Then (ub_den * S + A)^2 / (ub_den^2 * S^2) >= (1 + sqrt(ub_num / ub_den))^2!
    BigUint S = BigUint(10ULL).pow_u32(static_cast<uint32_t>(digits + 4));
    BigUint rad = ub_num * ub_den * S * S;
    BigUint A = rad.isqrt_ceil();
    BigUint sum = ub_den * S + A;
    BigInt num5(sum * sum);
    BigUint den5 = ub_den * ub_den * S * S;
    return certlib::format_ceil_dec(num5, den5, digits);
}

// ============================================================================
// 1. Automaton Reconstruction & Collatz-Wielandt Verification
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
        return s1 == o.s1 && s2 == o.s2 && bp == o.bp && rp == o.rp &&
               uWin == o.uWin && lWin == o.lWin;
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

bool is_valid_window(int maxLv, int k, const std::vector<int>& w, bool is_blue) {
    if (static_cast<int>(w.size()) != k) return false;
    for (int i = 0; i < k; ++i) {
        if (w[i] < 0 || w[i] > maxLv) return false;
        if (i + 1 < k) {
            if (is_blue && w[i] == 1 && w[i + 1] == 2) return false;
            if (!is_blue && w[i] == 2 && w[i + 1] == 1) return false;
        }
    }
    return true;
}

std::vector<std::vector<int>> enum_valid_windows(int maxLv, int k, bool is_blue) {
    std::vector<std::vector<int>> cur = {{}};
    for (int step = 0; step < k; ++step) {
        std::vector<std::vector<int>> nxt;
        for (const auto& w : cur) {
            for (int c = 0; c <= maxLv; ++c) {
                if (!w.empty()) {
                    if (is_blue && w.back() == 1 && c == 2) continue;
                    if (!is_blue && w.back() == 2 && c == 1) continue;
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

BigInt wt_scaled_num_big(const BigInt& px, const BigInt& qx,
                         const BigInt& py1, const BigInt& qy1,
                         const BigInt& py2, const BigInt& qy2, int wt) {
    switch (wt) {
        case 0: return px * py1 * qy1 * py2;
        case 1: return qx * py1 * qy1 * py2;
        case 2: return qx * py1 * qy1 * py2;
        case 3: return qx * qy1 * qy1 * py2;
        case 4: return qx * py1 * qy1 * qy2;
        default: return qx * py1 * py1 * qy2;
    }
}

// ============================================================================
// 2. Track 2 Algebraic Resultant, Causal Domino DP & Characteristic-0 Checks
// ============================================================================

// Compute q2(z)^10 * res_Y(R_K, d_Y R_K) = A_res(z) + U B_res(z) mod p via evaluation + Newton interpolation!
void compute_resultant_mod_prime(uint64_t MOD,
                                 const PolyZ& q0, const PolyZ& q1, const PolyZ& q2,
                                 const std::vector<PolyZ>& a_rk, const std::vector<PolyZ>& b_rk,
                                 int deg_bound,
                                 std::vector<uint64_t>& out_A, std::vector<uint64_t>& out_B) {
    const int N_PTS = deg_bound + 1;
    std::vector<uint64_t> xs, vals_A, vals_B;
    xs.reserve(static_cast<size_t>(N_PTS));
    vals_A.reserve(static_cast<size_t>(N_PTS));
    vals_B.reserve(static_cast<size_t>(N_PTS));

    for (uint64_t zm = 1; static_cast<int>(xs.size()) < N_PTS; ++zm) {
        require(zm < MOD - 1, "ran out of evaluation points mod prime");
        uint64_t vq2 = q2.eval_mod_u64(zm, MOD);
        if (vq2 == 0) continue;
        uint64_t vq1 = q1.eval_mod_u64(zm, MOD);
        uint64_t vq0 = q0.eval_mod_u64(zm, MOD);
        // Ensure K = F_p[U]/(q2 U^2 + q1 U + q0) is a field (Legendre symbol(disc) == -1):
        // U^2 = r1 U + r0
        uint64_t iq2 = mod_inv_u64(vq2, MOD);
        uint64_t r1 = (MOD - static_cast<u128>(vq1) * iq2 % MOD) % MOD;
        uint64_t r0 = (MOD - static_cast<u128>(vq0) * iq2 % MOD) % MOD;
        uint64_t disc = (static_cast<u128>(vq1) * vq1 + MOD - 4ULL * vq2 % MOD * vq0 % MOD) % MOD;
        if (disc == 0 || mod_pow_u64(disc, (MOD - 1) / 2, MOD) == 1) continue;

        using KEl = std::pair<uint64_t, uint64_t>;
        auto ksub = [&](KEl A, KEl B) -> KEl {
            return {(A.first + MOD - B.first) % MOD, (A.second + MOD - B.second) % MOD};
        };
        auto kmul = [&](KEl A, KEl B) -> KEl {
            uint64_t c2 = static_cast<u128>(A.second) * B.second % MOD;
            uint64_t x0 = (static_cast<u128>(A.first) * B.first + static_cast<u128>(c2) * r0) % MOD;
            uint64_t x1 = (static_cast<u128>(A.first) * B.second +
                           static_cast<u128>(A.second) * B.first +
                           static_cast<u128>(c2) * r1) % MOD;
            return {x0, x1};
        };
        auto kinv = [&](KEl A) -> KEl {
            uint64_t a = A.first, b = A.second;
            uint64_t n0 = (a + static_cast<u128>(b) * r1) % MOD;
            uint64_t n1 = (MOD - b) % MOD;
            uint64_t t1 = (static_cast<u128>(a) * a + static_cast<u128>(a) * b % MOD * r1) % MOD;
            uint64_t t2 = static_cast<u128>(b) * b % MOD * r0 % MOD;
            uint64_t den = (t1 + MOD - t2) % MOD;
            uint64_t iden = mod_inv_u64(den, MOD);
            return {static_cast<uint64_t>(static_cast<u128>(n0) * iden % MOD),
                    static_cast<uint64_t>(static_cast<u128>(n1) * iden % MOD)};
        };

        KEl f[7], df[6];
        for (int j = 0; j <= 6; ++j) {
            f[j] = {a_rk[j].eval_mod_u64(zm, MOD), b_rk[j].eval_mod_u64(zm, MOD)};
        }
        for (int j = 1; j <= 6; ++j) {
            df[j - 1] = {static_cast<uint64_t>(static_cast<u128>(j) * f[j].first % MOD),
                         static_cast<uint64_t>(static_cast<u128>(j) * f[j].second % MOD)};
        }

        // 11 x 11 Sylvester matrix of (f, df)
        KEl M[11][11];
        for (int r = 0; r < 11; ++r)
            for (int c = 0; c < 11; ++c) M[r][c] = {0, 0};
        for (int r = 0; r < 5; ++r)
            for (int j = 0; j <= 6; ++j) M[r][r + j] = f[6 - j];
        for (int r = 0; r < 6; ++r)
            for (int j = 0; j <= 5; ++j) M[5 + r][r + j] = df[5 - j];

        KEl det = {1, 0};
        for (int i = 0; i < 11; ++i) {
            int piv = -1;
            for (int r = i; r < 11; ++r) {
                if (M[r][i].first != 0 || M[r][i].second != 0) { piv = r; break; }
            }
            if (piv < 0) { det = {0, 0}; break; }
            if (piv != i) {
                for (int c = i; c < 11; ++c) std::swap(M[i][c], M[piv][c]);
                det = ksub({0, 0}, det);
            }
            det = kmul(det, M[i][i]);
            KEl ip = kinv(M[i][i]);
            for (int r = i + 1; r < 11; ++r) {
                if (M[r][i].first != 0 || M[r][i].second != 0) {
                    KEl fac = kmul(M[r][i], ip);
                    for (int c = i; c < 11; ++c) M[r][c] = ksub(M[r][c], kmul(fac, M[i][c]));
                }
            }
        }
        uint64_t q2_10 = mod_pow_u64(vq2, 10, MOD);
        xs.push_back(zm);
        vals_A.push_back(static_cast<uint64_t>(static_cast<u128>(det.first) * q2_10 % MOD));
        vals_B.push_back(static_cast<uint64_t>(static_cast<u128>(det.second) * q2_10 % MOD));
    }

    auto interp = [&](std::vector<uint64_t> dd) -> std::vector<uint64_t> {
        std::vector<uint64_t> newton(static_cast<size_t>(N_PTS));
        newton[0] = dd[0];
        for (int step = 1; step < N_PTS; ++step) {
            for (int i = 0; i < N_PTS - step; ++i) {
                uint64_t num = (dd[i + 1] + MOD - dd[i]) % MOD;
                uint64_t den = (xs[i + step] + MOD - xs[i]) % MOD;
                dd[i] = static_cast<uint64_t>(static_cast<u128>(num) * mod_inv_u64(den, MOD) % MOD);
            }
            newton[step] = dd[0];
        }
        std::vector<uint64_t> poly(static_cast<size_t>(N_PTS), 0), basis = {1};
        basis.reserve(static_cast<size_t>(N_PTS + 1));
        for (int k = 0; k < N_PTS; ++k) {
            uint64_t nk = newton[k];
            if (nk != 0) {
                for (size_t j = 0; j < basis.size(); ++j)
                    poly[j] = static_cast<uint64_t>((poly[j] + static_cast<u128>(nk) * basis[j]) % MOD);
            }
            if (k + 1 < N_PTS) {
                uint64_t neg_xk = (MOD - xs[k]) % MOD;
                basis.push_back(0);
                for (int j = static_cast<int>(basis.size()) - 1; j >= 1; --j) {
                    basis[j] = static_cast<uint64_t>((basis[j - 1] + static_cast<u128>(neg_xk) * basis[j]) % MOD);
                }
                basis[0] = static_cast<uint64_t>(static_cast<u128>(neg_xk) * basis[0] % MOD);
            }
        }
        return poly;
    };

    out_A = interp(std::move(vals_A));
    out_B = interp(std::move(vals_B));
}

std::pair<std::vector<BigRat>, std::vector<BigRat>>
compute_exact_domino_series_m2(int64_t px, int64_t qx, int64_t py1, int64_t qy1, int N,
                               std::vector<std::vector<BigRat>>* out_At = nullptr) {
    BigRat x{BigInt(px), BigInt(qx)};
    BigRat y1{BigInt(py1), BigInt(qy1)};
    BigRat y2 = x;
    BigRat ymd = y1 - y2;
    BigRat r_y12 = y1; // (y1 / y2) * x == y1 since y2 == x!

    auto mat = [&]() {
        return std::vector<std::vector<BigRat>>(static_cast<size_t>(N + 1),
                                                std::vector<BigRat>(static_cast<size_t>(N + 2), BigRat(0)));
    };
    auto L_ok = mat(), L_c = mat(), L_t = mat(), GL_t = mat(), GL_c = mat();
    L_ok[0][0] = BigRat(1); L_t[0][0] = BigRat(1);
    for (int n = 1; n <= N; ++n) {
        for (int m = 0; m <= N - n; ++m) {
            BigRat vok = L_t[n - 1][m];
            BigRat vc = (m >= 1) ? (y2 * L_t[n - 1][m - 1]) : BigRat(0);
            if (m + 1 <= N - (n - 1)) vok = vok + x * L_ok[n - 1][m + 1] + r_y12 * L_c[n - 1][m + 1];
            if (m >= 1) {
                vok = vok + x * L_ok[n - 1][m];
                vc = vc + x * L_c[n - 1][m];
            }
            L_ok[n][m] = vok; L_c[n][m] = vc; L_t[n][m] = vok + vc;
        }
    }
    std::vector<BigRat> U(static_cast<size_t>(N + 1));
    for (int n = 0; n <= N; ++n) U[n] = L_ok[n][0];

    for (int n = 1; n <= N; ++n) {
        for (int m = 0; m <= N - n; ++m) {
            BigRat vt = x * L_t[n - 1][m], vc = x * L_c[n - 1][m];
            for (int n1 = 1; n1 < n; ++n1) {
                int n2m1 = n - n1 - 1;
                for (int m1 = 0; m1 <= m; ++m1) if (!GL_t[n1][m1].is_zero()) {
                    int m2 = m - m1;
                    if (m2 <= N - 1 - n2m1) {
                        BigRat gtx = GL_t[n1][m1] * x;
                        vt = vt + gtx * L_t[n2m1][m2];
                        vc = vc + gtx * L_c[n2m1][m2];
                    }
                }
            }
            vc = vc + GL_c[n - 1][m] * x;
            GL_t[n][m] = vt; GL_c[n][m] = vc;
        }
    }

    auto A_ok = mat(), A_c = mat(), A_t = mat(), GA_t = mat(), GA_c = mat();
    A_ok[0][0] = BigRat(1); A_t[0][0] = BigRat(1);
    std::vector<BigRat> xpow(static_cast<size_t>(N + 1), BigRat(1));
    for (int i = 1; i <= N; ++i) xpow[i] = xpow[i - 1] * x;

    for (int n = 1; n <= N; ++n) {
        for (int m = 0; m <= N - n; ++m) {
            BigRat vt = x * A_t[n - 1][m], vc = x * A_c[n - 1][m];
            for (int n1 = 1; n1 < n; ++n1) {
                int n2m1 = n - n1 - 1;
                for (int m1 = 0; m1 <= m; ++m1) if (!GA_t[n1][m1].is_zero()) {
                    int m2 = m - m1;
                    if (m2 <= N - 1 - n2m1) {
                        BigRat gtx = GA_t[n1][m1] * x;
                        vt = vt + gtx * A_t[n2m1][m2];
                        vc = vc + gtx * A_c[n2m1][m2];
                    }
                }
                if (!GA_c[n1][m].is_zero()) vc = vc + GA_c[n1][m] * x * U[n2m1];
            }
            GA_t[n][m] = vt; GA_c[n][m] = vc;
        }
        for (int m = 0; m <= N - n; ++m) {
            BigRat aga_t = (GA_t[n][m] - x * A_t[n - 1][m]) / x;
            BigRat aga_c = (GA_c[n][m] - x * A_c[n - 1][m]) / x;
            BigRat agl_t(0), agl_c(0);
            for (int n1 = 0; n1 < n - 1; ++n1) {
                int n2 = (n - 1) - n1;
                for (int m1 = 0; m1 <= m; ++m1) if (!A_t[n1][m1].is_zero()) {
                    int m2 = m - m1;
                    if (m2 <= N - n2) {
                        agl_t = agl_t + A_t[n1][m1] * GL_t[n2][m2];
                        agl_c = agl_c + A_t[n1][m1] * GL_c[n2][m2];
                    }
                }
                if (!A_c[n1][m].is_zero()) agl_c = agl_c + A_c[n1][m] * xpow[n2];
            }
            BigRat bt = y2 * aga_t + ymd * agl_t;
            BigRat bc = y2 * aga_c + ymd * agl_c;
            BigRat vok = A_t[n - 1][m] + A_ok[n - 1][m] + (bt - bc);
            BigRat vc = A_c[n - 1][m] + bc;
            if (m >= 1) vc = vc + y2 * A_t[n - 1][m - 1];
            if (m + 1 <= N - (n - 1)) vok = vok + x * A_ok[n - 1][m + 1] + r_y12 * A_c[n - 1][m + 1];
            if (m >= 1) {
                vok = vok + x * A_ok[n - 1][m];
                vc = vc + x * A_c[n - 1][m];
            }
            A_ok[n][m] = vok; A_c[n][m] = vc; A_t[n][m] = vok + vc;
        }
    }
    std::vector<BigRat> D(static_cast<size_t>(N + 1));
    for (int n = 0; n <= N; ++n) D[n] = A_ok[n][0];
    if (out_At != nullptr) *out_At = std::move(A_t);
    return {D, U};
}

// Exhaustive combinatorial ground-truth check of d_n^{(2)}(x, y_1, x) for n = 0..8 (61,417 total dominoes;
// 49,335 at n = 8) directly from Lean's `allDominoes n` and `dominoStatsM2`, with zero reliance on the arch bijection.
void verify_bruteforce_domino_series_m2(int64_t px, int64_t qx, int64_t py1, int64_t qy1,
                                        const std::vector<BigRat>& d_ser, int max_n = 8) {
    require(static_cast<int>(d_ser.size()) > max_n, "d_ser too short for brute-force domino check");
    BigRat x{BigInt(px), BigInt(qx)};
    BigRat y1{BigInt(py1), BigInt(qy1)};
    std::vector<BigRat> x_pow(static_cast<size_t>(2 * max_n + 2), BigRat(1));
    std::vector<BigRat> y1_pow(static_cast<size_t>(max_n + 2), BigRat(1));
    for (size_t k = 1; k < x_pow.size(); ++k) x_pow[k] = x_pow[k - 1] * x;
    for (size_t k = 1; k < y1_pow.size(); ++k) y1_pow[k] = y1_pow[k - 1] * y1;

    auto tape_stats = [](const std::vector<int>& lvs, int& out_i, int& out_r1, int& out_r2) {
        int st = 0;
        for (int lv : lvs) {
            if (lv == 0) {
                if (st == 1) ++out_r1;
                else if (st == 2) ++out_r2;
                st = 0;
            } else if (lv == 1) {
                ++out_i;
                if (st != 2) st = 1;
            } else {
                ++out_i;
                st = 2;
            }
        }
        if (st == 1) ++out_r1;
        else if (st == 2) ++out_r2;
    };

    require(d_ser[0] == BigRat(1), "d_0 != 1");
    uint64_t total_dominoes = 1; // unique empty domino at n = 0
    uint64_t n8_dominoes = 0;
    for (int n = 1; n <= max_n; ++n) {
        uint64_t doms_n = 0;
        std::vector<std::vector<uint64_t>> bucket(static_cast<size_t>(2 * n + 1),
                                                  std::vector<uint64_t>(static_cast<size_t>(n + 1), 0));
        std::vector<int> q(static_cast<size_t>(n)), inv_q(static_cast<size_t>(n));
        for (int i = 0; i < n; ++i) q[i] = i;
        do {
            // Check Avoids1324(q): no i1 < i2 < i3 < i4 with q[i1] < q[i3] < q[i2] < q[i4]
            bool ok1324 = true;
            for (int i2 = 1; i2 < n - 2 && ok1324; ++i2) {
                int min_left = q[0];
                for (int i1 = 1; i1 < i2; ++i1) if (q[i1] < min_left) min_left = q[i1];
                if (min_left >= q[i2] - 1) continue;
                int max_right = q[n - 1];
                for (int i3 = i2 + 1; i3 < n - 1; ++i3) {
                    if (min_left < q[i3] && q[i3] < q[i2]) {
                        int mr = max_right;
                        if (i3 + 1 < n - 1) {
                            mr = q[n - 1];
                            for (int i4 = i3 + 1; i4 < n; ++i4) if (q[i4] > mr) mr = q[i4];
                        }
                        if (mr > q[i2]) { ok1324 = false; break; }
                    }
                }
            }
            if (!ok1324) continue;
            for (int i = 0; i < n; ++i) inv_q[q[i]] = i;

            for (int nRed = 0; nRed <= n; ++nRed) {
                // Blue (q[i] >= nRed) avoids 213: no b1 < b2 < b3 with q[b2] < q[b1] < q[b3]
                bool okB = true;
                for (int b1 = 0; b1 < n && okB; ++b1) if (q[b1] >= nRed) {
                    int min_mid = q[b1];
                    for (int b2 = b1 + 1; b2 < n; ++b2) if (q[b2] >= nRed) {
                        if (q[b2] < min_mid) min_mid = q[b2];
                        else if (q[b2] > q[b1] && min_mid < q[b1]) { okB = false; break; }
                    }
                }
                if (!okB) continue;
                // Red (q[i] < nRed) avoids 132: no r1 < r2 < r3 with q[r1] < q[r3] < q[r2]
                bool okR = true;
                for (int r2 = 1; r2 < n - 1 && okR; ++r2) if (q[r2] < nRed) {
                    int min_l = nRed;
                    for (int r1 = 0; r1 < r2; ++r1) if (q[r1] < min_l) min_l = q[r1];
                    if (min_l >= q[r2] - 1) continue;
                    for (int r3 = r2 + 1; r3 < n; ++r3)
                        if (q[r3] < nRed && min_l < q[r3] && q[r3] < q[r2]) { okR = false; break; }
                }
                if (!okR) continue;

                // Valid domino! Compute Blue RL-maxima and Red LR-minima
                ++doms_n;
                std::vector<int> blue_rl, red_lr;
                int cur_max = -1;
                for (int i = n - 1; i >= 0; --i) if (q[i] >= nRed && q[i] > cur_max) {
                    cur_max = q[i]; blue_rl.push_back(i);
                }
                int cur_min = nRed;
                for (int i = 0; i < n; ++i) if (q[i] < nRed && q[i] < cur_min) {
                    cur_min = q[i]; red_lr.push_back(i);
                }

                // Upper tape u(delta): values nRed .. n-1
                std::vector<int> u_lvs;
                u_lvs.reserve(static_cast<size_t>(n - nRed));
                for (int val = nRed; val < n; ++val) {
                    int pos = inv_q[val], p_ne = 0;
                    for (int rl_pos : blue_rl) {
                        if (rl_pos == pos) { p_ne = 0; break; }
                        if (rl_pos > pos && q[rl_pos] > val) ++p_ne;
                    }
                    u_lvs.push_back(p_ne >= 2 ? 2 : p_ne);
                }
                // Lower tape l(delta): values 0 .. nRed-1
                std::vector<int> l_lvs;
                l_lvs.reserve(static_cast<size_t>(nRed));
                for (int val = 0; val < nRed; ++val) {
                    int pos = inv_q[val], q_sw = 0;
                    for (int lr_pos : red_lr) {
                        if (lr_pos == pos) { q_sw = 0; break; }
                        if (lr_pos < pos && q[lr_pos] < val) ++q_sw;
                    }
                    l_lvs.push_back(q_sw >= 2 ? 2 : q_sw);
                }

                int tot_i = 0, tot_r1 = 0, tot_r2 = 0;
                tape_stats(u_lvs, tot_i, tot_r1, tot_r2);
                tape_stats(l_lvs, tot_i, tot_r1, tot_r2);
                ++bucket[tot_i + tot_r2][tot_r1];
            }
        } while (std::next_permutation(q.begin(), q.end()));

        total_dominoes += doms_n;
        if (n == 8) n8_dominoes = doms_n;

        BigRat sum_n(0);
        for (int ex = 0; ex <= 2 * n; ++ex)
            for (int ey = 0; ey <= n; ++ey)
                if (bucket[ex][ey] > 0)
                    sum_n = sum_n + BigRat::from_u64(bucket[ex][ey]) * x_pow[ex] * y1_pow[ey];
        require(sum_n == d_ser[n],
                "brute-force domino weighted polynomial mismatch at n=" + std::to_string(n));
    }
    if (max_n == 8) {
        require(total_dominoes == 61417ULL && n8_dominoes == 49335ULL,
                "unexpected domino counts for n=0..8: total=" + std::to_string(total_dominoes) +
                " n8=" + std::to_string(n8_dominoes));
    }
}

// Pure characteristic-0 subresultant-parameterization elimination proving R_K(D_2(z), U_+(z), z) == 0
// identically in Q[[z]], with zero unverified modular specialization or Yun decomposition assumptions.
void verify_characteristic_zero_catalytic_elimination(
    int64_t px_i, int64_t qx_i, int64_t py1_i, int64_t qy1_i,
    const PolyZ& q0, const PolyZ& q1, const PolyZ& q2,
    const std::vector<PolyZ>& a_rk, const std::vector<PolyZ>& b_rk,
    const std::vector<BigRat>& d_ser, const std::vector<BigRat>& u_ser,
    const std::vector<std::vector<BigRat>>& A_t_ser) {

    const int N_SER = static_cast<int>(d_ser.size()) - 1;
    require(N_SER >= 22 && static_cast<int>(u_ser.size()) == N_SER + 1 &&
            static_cast<int>(A_t_ser.size()) == N_SER + 1,
            "series length mismatch in catalytic elimination check");
    for (int n = 0; n <= N_SER; ++n) {
        require(static_cast<int>(A_t_ser[n].size()) > N_SER - n,
                "A_t_ser row too short in catalytic elimination check");
    }

    // ------------------------------------------------------------------------
    // Step A: Build integer-cleared hat_P2_int = M0_int - Y * M1_int in Z[X, v, U, z],
    //         Y-free derivative resultants GX_int and Hv_int, and reduce mod Q_U(U, z).
    // ------------------------------------------------------------------------
    BigInt px(px_i), qx(qx_i), py1(py1_i), qy1(qy1_i);
    BigInt p_dy_raw = py1 * qx - px * qy1;
    BigInt g_dy = p_dy_raw.is_zero() ? qy1 : BigInt::gcd(p_dy_raw, qy1);
    BigInt p_dy, qy1_p;
    require(BigInt::div_exact(p_dy_raw, g_dy, p_dy) && BigInt::div_exact(qy1, g_dy, qy1_p), "dy gcd div");

    // Sparse polynomial in Z[X, v, U][z]: key = (eX, ev, eU), value = PolyZ in z
    using Key3 = std::tuple<int, int, int>;
    using Poly4Z = std::map<Key3, PolyZ>;
    auto p4_trim = [&](Poly4Z& P) {
        for (auto it = P.begin(); it != P.end();) {
            it->second.trim();
            if (it->second.is_zero()) it = P.erase(it);
            else ++it;
        }
    };
    auto p4_mon = [&](int eX, int ev, int eU, PolyZ pz) -> Poly4Z {
        pz.trim();
        Poly4Z R;
        if (!pz.is_zero()) R[{eX, ev, eU}] = std::move(pz);
        return R;
    };
    auto p4_add = [&](const Poly4Z& A, const Poly4Z& B) -> Poly4Z {
        Poly4Z R = A;
        for (const auto& kv : B) {
            auto it = R.find(kv.first);
            if (it == R.end()) R[kv.first] = kv.second;
            else it->second = it->second + kv.second;
        }
        p4_trim(R);
        return R;
    };
    auto p4_sub = [&](const Poly4Z& A, const Poly4Z& B) -> Poly4Z {
        Poly4Z R = A;
        for (const auto& kv : B) {
            auto it = R.find(kv.first);
            if (it == R.end()) R[kv.first] = -kv.second;
            else it->second = it->second - kv.second;
        }
        p4_trim(R);
        return R;
    };
    auto p4_mul = [&](const Poly4Z& A, const Poly4Z& B) -> Poly4Z {
        Poly4Z R;
        for (const auto& a : A) {
            for (const auto& b : B) {
                Key3 k{std::get<0>(a.first) + std::get<0>(b.first),
                       std::get<1>(a.first) + std::get<1>(b.first),
                       std::get<2>(a.first) + std::get<2>(b.first)};
                PolyZ prod = a.second * b.second;
                auto it = R.find(k);
                if (it == R.end()) R[k] = std::move(prod);
                else it->second = it->second + prod;
            }
        }
        p4_trim(R);
        return R;
    };
    auto p4_scale_z = [&](const PolyZ& sc, const Poly4Z& A) -> Poly4Z {
        Poly4Z R;
        if (sc.is_zero()) return R;
        for (const auto& kv : A) R[kv.first] = sc * kv.second;
        p4_trim(R);
        return R;
    };
    auto p4_diff_X = [&](const Poly4Z& A) -> Poly4Z {
        Poly4Z R;
        for (const auto& kv : A) {
            int eX = std::get<0>(kv.first);
            if (eX > 0) R[{eX - 1, std::get<1>(kv.first), std::get<2>(kv.first)}] = kv.second.scale(BigInt(eX));
        }
        p4_trim(R);
        return R;
    };
    auto p4_diff_v = [&](const Poly4Z& A) -> Poly4Z {
        Poly4Z R;
        for (const auto& kv : A) {
            int ev = std::get<1>(kv.first);
            if (ev > 0) R[{std::get<0>(kv.first), ev - 1, std::get<2>(kv.first)}] = kv.second.scale(BigInt(ev));
        }
        p4_trim(R);
        return R;
    };

    PolyZ c_z({qx, -px});
    PolyZ c2_z = c_z * c_z;
    Poly4Z omxzU = p4_sub(p4_mon(0, 0, 0, {qx}), p4_mon(0, 0, 1, {BigInt(0), px}));
    Poly4Z omxzX = p4_sub(p4_mon(0, 0, 0, {qx}), p4_mon(1, 0, 0, {BigInt(0), px}));
    Poly4Z Ku_int = p4_sub(p4_mul(omxzU, omxzU), p4_mon(0, 1, 1, {BigInt(0), qx * px}));

    Poly4Z DAc_int = p4_sub(
        p4_sub(
            p4_scale_z((c2_z * PolyZ({qx, -(qx + px)})).scale(qy1_p), p4_mul(omxzU, omxzX)),
            p4_scale_z((c2_z * PolyZ({BigInt(0), BigInt(0), BigInt(1)})).scale(qy1_p * px * px),
                       p4_add(p4_mul(omxzU, p4_mon(1, 0, 0, {BigInt(1)})), p4_mon(0, 0, 1, {qx})))),
        p4_scale_z(PolyZ({BigInt(0), BigInt(0), p_dy * px}) * c_z, p4_mul(omxzU, omxzX)));

    Poly4Z DX_int = p4_mul(omxzX, DAc_int);

    Poly4Z W_nac = p4_add(
        p4_scale_z(c2_z.scale(qy1_p), p4_mul(omxzU, Ku_int)),
        p4_scale_z(PolyZ({BigInt(0), BigInt(0), p_dy * px * qx}),
                   p4_mul(p4_mon(0, 0, 1, {BigInt(1)}), p4_mul(omxzU, omxzU))));
    Poly4Z NAc_int = p4_mul(p4_mul(p4_mon(1, 0, 0, {BigInt(0), px}), omxzX), W_nac);

    Poly4Z lin1 = p4_add(p4_mon(0, 0, 0, {qx}),
                         p4_add(p4_mon(1, 0, 0, {-qx, BigInt(2) * qx}),
                                p4_mon(1, 1, 0, {BigInt(0), px})));
    Poly4Z opv = p4_add(p4_mon(0, 0, 0, {BigInt(1)}), p4_mon(0, 1, 0, {BigInt(1)}));
    Poly4Z opvKu_int = p4_mul(opv, Ku_int);
    Poly4Z M1_int = p4_scale_z(PolyZ({BigInt(0), qy1_p * px}), p4_mul(opvKu_int, DX_int));

    Poly4Z m0_1 = p4_scale_z(PolyZ({qy1_p}), p4_mul(p4_mon(0, 1, 0, {BigInt(1)}), p4_mul(Ku_int, p4_mul(DX_int, lin1))));
    Poly4Z m0_2 = p4_scale_z(PolyZ({BigInt(0), BigInt(0), qy1_p * px * px}),
                             p4_mul(p4_mon(2, 1, 0, {BigInt(1)}), p4_mul(Ku_int, DAc_int)));
    Poly4Z m0_3 = p4_scale_z(PolyZ({BigInt(0), BigInt(0), p_dy * px}),
                             p4_mul(p4_mon(1, 1, 1, {BigInt(1)}), p4_mul(DX_int, omxzU)));
    Poly4Z m0_4 = p4_mul(M1_int, p4_mon(1, 0, 0, {BigInt(1)}));
    Poly4Z m0_5 = p4_scale_z(PolyZ({BigInt(0), p_dy}),
                             p4_mul(p4_mon(0, 1, 0, {BigInt(1)}), p4_mul(omxzX, NAc_int)));
    Poly4Z M0_int = p4_add(p4_add(p4_add(m0_1, m0_2), p4_add(m0_3, m0_4)), m0_5);

    Poly4Z GX_int = p4_sub(p4_mul(DX_int, p4_diff_X(M0_int)), p4_mul(M0_int, p4_diff_X(DX_int)));
    Poly4Z Hv_int = p4_sub(p4_mul(opvKu_int, p4_diff_v(M0_int)), p4_mul(M0_int, p4_diff_v(opvKu_int)));

    // Element of (Z[z, U] / (Q_U))[v]: vector over ev of pair<PolyZ, PolyZ> = a_ev(z) + U * b_ev(z)
    using KPolyZ = std::pair<PolyZ, PolyZ>;
    using RuvPoly = std::vector<KPolyZ>;
    auto ruv_trim = [&](RuvPoly& P) {
        for (auto& ab : P) {
            ab.first.trim();
            ab.second.trim();
        }
        while (P.size() > 1 && P.back().first.is_zero() && P.back().second.is_zero()) P.pop_back();
        if (P.empty()) P.push_back({PolyZ(), PolyZ()});
    };

    // Homogeneous U-reduction in Z[v, U, z]: computes q2(z)^{max(0, DU - 1)} * E(v, U, z) mod Q_U(U, z)
    using Poly3Z = std::vector<std::vector<PolyZ>>; // [ev][eU] -> PolyZ
    auto reduce_U_mod_QU = [&](Poly3Z C) -> RuvPoly {
        if (C.empty()) return {{PolyZ(), PolyZ()}};
        int Dv = static_cast<int>(C.size()) - 1;
        int DU = 0;
        for (const auto& row : C) DU = std::max(DU, static_cast<int>(row.size()) - 1);
        for (auto& row : C) row.resize(static_cast<size_t>(std::max(2, DU + 1)), PolyZ());
        for (int du = DU; du >= 2; --du) {
            for (int ev = 0; ev <= Dv; ++ev) {
                PolyZ top = std::move(C[ev][du]);
                for (int u = 0; u < du; ++u) C[ev][u] = q2 * C[ev][u];
                if (!top.is_zero()) {
                    C[ev][du - 1] = C[ev][du - 1] - (q1 * top);
                    C[ev][du - 2] = C[ev][du - 2] - (q0 * top);
                }
            }
        }
        RuvPoly out(static_cast<size_t>(Dv + 1));
        for (int ev = 0; ev <= Dv; ++ev) out[ev] = {std::move(C[ev][0]), std::move(C[ev][1])};
        ruv_trim(out);
        return out;
    };

    auto extract_X_Slice = [&](const Poly4Z& P, int max_eX, int fixed_DU) -> std::vector<RuvPoly> {
        std::vector<Poly3Z> slices(static_cast<size_t>(max_eX + 1));
        int max_ev = 0;
        for (const auto& kv : P) {
            int eX = std::get<0>(kv.first), ev = std::get<1>(kv.first), eU = std::get<2>(kv.first);
            require(eX <= max_eX && eU <= fixed_DU, "unexpected (eX, eU) degree in catalytic system");
            max_ev = std::max(max_ev, ev);
        }
        for (int i = 0; i <= max_eX; ++i)
            slices[i].assign(static_cast<size_t>(max_ev + 1),
                             std::vector<PolyZ>(static_cast<size_t>(fixed_DU + 1), PolyZ()));
        for (const auto& kv : P) {
            slices[std::get<0>(kv.first)][std::get<1>(kv.first)][std::get<2>(kv.first)] = kv.second;
        }
        std::vector<RuvPoly> red(static_cast<size_t>(max_eX + 1));
        for (int i = 0; i <= max_eX; ++i) red[i] = reduce_U_mod_QU(std::move(slices[i]));
        return red;
    };

    std::vector<RuvPoly> GX_red = extract_X_Slice(GX_int, 4, 4);
    std::vector<RuvPoly> Hv_red = extract_X_Slice(Hv_int, 3, 5);

    // ------------------------------------------------------------------------
    // Step B: Verify Hensel root V(z) = xz + O(z^2) and common-root vanishing
    //         of hat_P2_int, d_X hat_P2_int, d_v hat_P2_int in exact BigRat[[z]]/(z^{N_SER+1})
    // ------------------------------------------------------------------------
    using ZSeries = std::vector<BigInt>;
    auto ser_add = [&](const std::vector<BigRat>& A, const std::vector<BigRat>& B, int L) {
        std::vector<BigRat> R(static_cast<size_t>(L + 1));
        for (int i = 0; i <= L; ++i) R[i] = A[i] + B[i];
        return R;
    };
    auto ser_sub = [&](const std::vector<BigRat>& A, const std::vector<BigRat>& B, int L) {
        std::vector<BigRat> R(static_cast<size_t>(L + 1));
        for (int i = 0; i <= L; ++i) R[i] = A[i] - B[i];
        return R;
    };
    auto ser_mul_L = [&](const std::vector<BigRat>& A, const std::vector<BigRat>& B, int L) {
        std::vector<BigRat> R(static_cast<size_t>(L + 1), BigRat(0));
        for (int i = 0; i <= L; ++i) if (!A[i].is_zero())
            for (int j = 0; j <= L - i; ++j) if (!B[j].is_zero())
                R[i + j] = R[i + j] + A[i] * B[j];
        return R;
    };

    auto clear_rat_series = [&](const std::vector<BigRat>& S, int L, ZSeries& out_num, BigUint& out_den) {
        out_den = BigUint(1ULL);
        for (int i = 0; i <= L; ++i) {
            if (!S[i].is_zero()) {
                BigUint g = BigUint::gcd(out_den, S[i].den);
                BigUint q;
                require(BigUint::div_exact(S[i].den, g, q), "clear_rat_series lcm div");
                out_den *= q;
            }
        }
        out_num.assign(static_cast<size_t>(L + 1), BigInt(0));
        for (int i = 0; i <= L; ++i) {
            if (!S[i].is_zero()) {
                BigUint mul;
                require(BigUint::div_exact(out_den, S[i].den, mul), "clear_rat_series mul div");
                out_num[i] = S[i].num * BigInt(mul);
            }
        }
    };
    auto zser_mul_L = [&](const ZSeries& A, const ZSeries& B, int L) {
        ZSeries R(static_cast<size_t>(L + 1), BigInt(0));
        for (int i = 0; i <= L; ++i) if (!A[i].is_zero())
            for (int j = 0; j <= L - i; ++j) if (!B[j].is_zero())
                R[i + j] += A[i] * B[j];
        return R;
    };

    auto eval_A_of_V = [&](const std::vector<BigRat>& V, int L) {
        ZSeries Vn;
        BigUint Vd;
        clear_rat_series(V, L, Vn, Vd);
        std::vector<ZSeries> Vpows(static_cast<size_t>(L + 1), ZSeries(static_cast<size_t>(L + 1), BigInt(0)));
        std::vector<BigUint> Vd_pows(static_cast<size_t>(L + 1), BigUint(1ULL));
        Vpows[0][0] = BigInt(1);
        for (int m = 1; m <= L; ++m) {
            Vpows[m] = zser_mul_L(Vpows[m - 1], Vn, L);
            Vd_pows[m] = Vd_pows[m - 1] * Vd;
        }
        BigUint A_den(1ULL);
        for (int m = 0; m <= L; ++m)
            for (int n = 0; n <= L - m; ++n)
                if (!A_t_ser[n][m].is_zero()) {
                    BigUint g = BigUint::gcd(A_den, A_t_ser[n][m].den);
                    BigUint q;
                    require(BigUint::div_exact(A_t_ser[n][m].den, g, q), "A_den lcm div");
                    A_den *= q;
                }
        ZSeries Xn(static_cast<size_t>(L + 1), BigInt(0));
        for (int m = 0; m <= L; ++m) {
            BigInt v_scale(Vd_pows[L - m]);
            for (int n = 0; n <= L - m; ++n) {
                const BigRat& coeff = A_t_ser[n][m];
                if (!coeff.is_zero()) {
                    BigUint a_mul;
                    require(BigUint::div_exact(A_den, coeff.den, a_mul), "A_den mul div");
                    BigInt c_int = coeff.num * BigInt(a_mul) * v_scale;
                    for (int k = 0; k <= L - n; ++k)
                        if (!Vpows[m][k].is_zero()) Xn[n + k] += c_int * Vpows[m][k];
                }
            }
        }
        BigUint tot_den = A_den * Vd_pows[L];
        std::vector<BigRat> X(static_cast<size_t>(L + 1));
        for (int i = 0; i <= L; ++i) X[i] = BigRat(std::move(Xn[i]), tot_den);
        return X;
    };

    auto eval_p4_series = [&](const Poly4Z& P,
                              const std::vector<BigRat>& X,
                              const std::vector<BigRat>& V,
                              int L) {
        int max_eX = 0, max_ev = 0, max_eU = 0;
        for (const auto& kv : P) {
            max_eX = std::max(max_eX, std::get<0>(kv.first));
            max_ev = std::max(max_ev, std::get<1>(kv.first));
            max_eU = std::max(max_eU, std::get<2>(kv.first));
        }
        ZSeries Xn, Vn, Un;
        BigUint Xd, Vd, Ud;
        clear_rat_series(X, L, Xn, Xd);
        clear_rat_series(V, L, Vn, Vd);
        clear_rat_series(u_ser, L, Un, Ud);

        std::vector<ZSeries> Xp(static_cast<size_t>(max_eX + 1), ZSeries(static_cast<size_t>(L + 1), BigInt(0)));
        std::vector<ZSeries> Vp(static_cast<size_t>(max_ev + 1), ZSeries(static_cast<size_t>(L + 1), BigInt(0)));
        std::vector<ZSeries> Up(static_cast<size_t>(max_eU + 1), ZSeries(static_cast<size_t>(L + 1), BigInt(0)));
        std::vector<BigUint> Xd_p(static_cast<size_t>(max_eX + 1), BigUint(1ULL));
        std::vector<BigUint> Vd_p(static_cast<size_t>(max_ev + 1), BigUint(1ULL));
        std::vector<BigUint> Ud_p(static_cast<size_t>(max_eU + 1), BigUint(1ULL));
        Xp[0][0] = BigInt(1); Vp[0][0] = BigInt(1); Up[0][0] = BigInt(1);
        for (int i = 1; i <= max_eX; ++i) { Xp[i] = zser_mul_L(Xp[i - 1], Xn, L); Xd_p[i] = Xd_p[i - 1] * Xd; }
        for (int i = 1; i <= max_ev; ++i) { Vp[i] = zser_mul_L(Vp[i - 1], Vn, L); Vd_p[i] = Vd_p[i - 1] * Vd; }
        for (int i = 1; i <= max_eU; ++i) { Up[i] = zser_mul_L(Up[i - 1], Un, L); Ud_p[i] = Ud_p[i - 1] * Ud; }

        ZSeries acc(static_cast<size_t>(L + 1), BigInt(0));
        for (const auto& kv : P) {
            int eX = std::get<0>(kv.first), ev = std::get<1>(kv.first), eU = std::get<2>(kv.first);
            BigInt scale(Xd_p[max_eX - eX] * Vd_p[max_ev - ev] * Ud_p[max_eU - eU]);
            ZSeries z_ser(static_cast<size_t>(L + 1), BigInt(0));
            for (size_t kz = 0; kz < kv.second.c.size() && static_cast<int>(kz) <= L; ++kz)
                z_ser[kz] = kv.second.c[kz] * scale;
            auto term = zser_mul_L(z_ser, Xp[eX], L);
            term = zser_mul_L(term, Vp[ev], L);
            term = zser_mul_L(term, Up[eU], L);
            for (int i = 0; i <= L; ++i) acc[i] += term[i];
        }
        BigUint tot_den = Xd_p[max_eX] * Vd_p[max_ev] * Ud_p[max_eU];
        std::vector<BigRat> out(static_cast<size_t>(L + 1));
        for (int i = 0; i <= L; ++i) out[i] = BigRat(std::move(acc[i]), tot_den);
        return out;
    };

    Poly4Z dX_M0_int = p4_diff_X(M0_int), dX_M1_int = p4_diff_X(M1_int);
    Poly4Z dv_M0_int = p4_diff_v(M0_int), dv_M1_int = p4_diff_v(M1_int);
    BigInt C0_hensel = qx.pow_u32(9) * qy1_p * qy1_p; // Psi_int(v, 0) = -C0_hensel * v
    BigRat inv_C0(BigInt(1), C0_hensel);

    std::vector<BigRat> V_ser(static_cast<size_t>(N_SER + 1), BigRat(0));
    for (int k = 1; k <= N_SER; ++k) {
        auto X_k = eval_A_of_V(V_ser, k);
        std::vector<BigRat> D_k(d_ser.begin(), d_ser.begin() + k + 1);
        auto psi_k = ser_sub(eval_p4_series(dX_M0_int, X_k, V_ser, k),
                             ser_mul_L(D_k, eval_p4_series(dX_M1_int, X_k, V_ser, k), k), k);
        V_ser[k] = V_ser[k] + psi_k[k] * inv_C0;
    }
    require(V_ser[0].is_zero() && V_ser[1] == BigRat(px, qx),
            "Hensel root V(z) did not start with x*z");

    std::vector<BigRat> X_ser = eval_A_of_V(V_ser, N_SER);
    auto p2_at = ser_sub(eval_p4_series(M0_int, X_ser, V_ser, N_SER),
                         ser_mul_L(d_ser, eval_p4_series(M1_int, X_ser, V_ser, N_SER), N_SER), N_SER);
    auto dx_p2_at = ser_sub(eval_p4_series(dX_M0_int, X_ser, V_ser, N_SER),
                            ser_mul_L(d_ser, eval_p4_series(dX_M1_int, X_ser, V_ser, N_SER), N_SER), N_SER);
    auto dv_p2_at = ser_sub(eval_p4_series(dv_M0_int, X_ser, V_ser, N_SER),
                            ser_mul_L(d_ser, eval_p4_series(dv_M1_int, X_ser, V_ser, N_SER), N_SER), N_SER);
    for (int m = 0; m <= N_SER; ++m) {
        require(p2_at[m].is_zero(), "hat_P2_int != 0 at (X(z), D_2(z), V(z), U_+(z))");
        require(dx_p2_at[m].is_zero(), "d_X hat_P2_int != 0 at (X(z), D_2(z), V(z), U_+(z))");
        require(dv_p2_at[m].is_zero(), "d_v hat_P2_int != 0 at (X(z), D_2(z), V(z), U_+(z))");
    }

    // ------------------------------------------------------------------------
    // Step C: Exact Multi-Prime CRT Reconstruction of Rv_red, s11_red, s10_red
    //         with proved bivariate L1-norm bound B_Rv = 5040 * L_Q^6 * M_G^3 * M_H^4
    // ------------------------------------------------------------------------
    BigUint L_Q = q0.l1_norm() + q1.l1_norm() + q2.l1_norm();
    int dz_Q = std::max({0, q0.deg(), q1.deg(), q2.deg()});

    auto measure_slice = [&](const std::vector<RuvPoly>& S, BigUint& out_M, int& out_dz, int& out_dv) {
        out_M = BigUint(0ULL);
        out_dz = 0;
        out_dv = 0;
        for (const auto& ruv : S) {
            out_dv = std::max(out_dv, static_cast<int>(ruv.size()) - 1);
            BigUint l1_entry(0ULL);
            for (const auto& ab : ruv) {
                l1_entry += ab.first.l1_norm() + ab.second.l1_norm();
                out_dz = std::max(out_dz, ab.first.deg());
                out_dz = std::max(out_dz, ab.second.deg());
            }
            if (l1_entry > out_M) out_M = l1_entry;
        }
    };
    BigUint M_G, M_H;
    int dz_G = 0, dz_H = 0, dv_G = 0, dv_H = 0;
    measure_slice(GX_red, M_G, dz_G, dv_G);
    measure_slice(Hv_red, M_H, dz_H, dv_H);
    require(dv_G <= 3 && dv_H <= 4, "unexpected v-degrees in GX_red / Hv_red");

    const int DV_R = 3 * dv_G + 4 * dv_H; // <= 25
    const int DV_S = 2 * dv_G + 3 * dv_H; // <= 18
    const int N_VPTS = DV_R + 1;          // 26 evaluation points v = 0 .. DV_R
    const int DZ_R = 3 * dz_G + 4 * dz_H + 6 * dz_Q;
    const int DZ_S = 2 * dz_G + 3 * dz_H + 4 * dz_Q;
    const int N_ZPTS = DZ_R + 1;

    BigUint B_Rv = BigUint(5040ULL) * L_Q.pow_u32(6) * M_G.pow_u32(3) * M_H.pow_u32(4);
    BigUint B_S1 = BigUint(120ULL) * L_Q.pow_u32(4) * M_G.pow_u32(2) * M_H.pow_u32(3);
    BigUint target_M_Rv = B_Rv.shl_bits(1) + BigUint(4ULL);

    CrtReconstructor crt_rv;
    // Storage: [prime_idx][ev][ab (0 or 1)][ez]
    using ModTable = std::vector<std::vector<std::vector<uint64_t>>>;
    std::vector<ModTable> mod_Rv, mod_s11, mod_s10;

    for (uint64_t cand = 2147483647ULL; crt_rv.total_modulus() <= target_M_Rv; cand -= 2) {
        if (!is_prime_u64(cand)) continue;
        if (qx.mod_u64(cand) == 0 || qy1.mod_u64(cand) == 0) continue;
        const uint64_t MOD = cand;

        auto to_u64_poly = [&](const PolyZ& p) {
            if (p.is_zero()) return std::vector<uint64_t>{0ULL};
            std::vector<uint64_t> r(p.c.size());
            for (size_t i = 0; i < p.c.size(); ++i) r[i] = p.c[i].mod_u64(MOD);
            return r;
        };
        auto ev_u64 = [&](const std::vector<uint64_t>& p, uint64_t z) -> uint64_t {
            uint64_t acc = 0;
            for (int i = static_cast<int>(p.size()) - 1; i >= 0; --i)
                acc = static_cast<uint64_t>((static_cast<u128>(acc) * z + p[i]) % MOD);
            return acc;
        };
        auto q0_m = to_u64_poly(q0), q1_m = to_u64_poly(q1), q2_m = to_u64_poly(q2);
        std::vector<std::vector<std::pair<std::vector<uint64_t>, std::vector<uint64_t>>>> G_mod(5), H_mod(4);
        for (int i = 0; i <= 4; ++i) {
            G_mod[i].resize(GX_red[i].size());
            for (size_t ev = 0; ev < GX_red[i].size(); ++ev)
                G_mod[i][ev] = {to_u64_poly(GX_red[i][ev].first), to_u64_poly(GX_red[i][ev].second)};
        }
        for (int i = 0; i <= 3; ++i) {
            H_mod[i].resize(Hv_red[i].size());
            for (size_t ev = 0; ev < Hv_red[i].size(); ++ev)
                H_mod[i][ev] = {to_u64_poly(Hv_red[i][ev].first), to_u64_poly(Hv_red[i][ev].second)};
        }

        std::vector<uint64_t> z_xs;
        z_xs.reserve(static_cast<size_t>(N_ZPTS));
        using KEl = std::pair<uint64_t, uint64_t>;
        std::vector<std::vector<KEl>> z_Rv(static_cast<size_t>(N_ZPTS)),
                                      z_s11(static_cast<size_t>(N_ZPTS)),
                                      z_s10(static_cast<size_t>(N_ZPTS));

        for (uint64_t zm = 1; static_cast<int>(z_xs.size()) < N_ZPTS; ++zm) {
            require(zm < MOD - 1, "ran out of etale z points in Rv_red CRT");
            uint64_t vq2 = ev_u64(q2_m, zm);
            if (vq2 == 0) continue;
            uint64_t vq1 = ev_u64(q1_m, zm);
            uint64_t vq0 = ev_u64(q0_m, zm);
            uint64_t disc = (static_cast<u128>(vq1) * vq1 + MOD - 4ULL * vq2 % MOD * vq0 % MOD) % MOD;
            if (disc == 0 || mod_pow_u64(disc, (MOD - 1) / 2, MOD) == 1) continue; // K_{p,zm} is a field!

            int zi = static_cast<int>(z_xs.size());
            z_xs.push_back(zm);

            uint64_t iq2 = mod_inv_u64(vq2, MOD);
            uint64_t r1 = (MOD - static_cast<u128>(vq1) * iq2 % MOD) % MOD;
            uint64_t r0 = (MOD - static_cast<u128>(vq0) * iq2 % MOD) % MOD;

            auto kadd = [&](KEl A, KEl B) -> KEl {
                uint64_t x0 = A.first + B.first; if (x0 >= MOD) x0 -= MOD;
                uint64_t x1 = A.second + B.second; if (x1 >= MOD) x1 -= MOD;
                return {x0, x1};
            };
            auto ksub = [&](KEl A, KEl B) -> KEl {
                return {(A.first + MOD - B.first) % MOD, (A.second + MOD - B.second) % MOD};
            };
            auto kmul = [&](KEl A, KEl B) -> KEl {
                uint64_t c2 = static_cast<u128>(A.second) * B.second % MOD;
                uint64_t x0 = (static_cast<u128>(A.first) * B.first + static_cast<u128>(c2) * r0) % MOD;
                uint64_t x1 = (static_cast<u128>(A.first) * B.second +
                               static_cast<u128>(A.second) * B.first +
                               static_cast<u128>(c2) * r1) % MOD;
                return {x0, x1};
            };
            auto ksc = [&](uint64_t s, KEl A) -> KEl {
                return {static_cast<uint64_t>(static_cast<u128>(s) * A.first % MOD),
                        static_cast<uint64_t>(static_cast<u128>(s) * A.second % MOD)};
            };
            auto kinv = [&](KEl A) -> KEl {
                uint64_t a = A.first, b = A.second;
                uint64_t n0 = (a + static_cast<u128>(b) * r1) % MOD;
                uint64_t n1 = (MOD - b) % MOD;
                uint64_t t1 = (static_cast<u128>(a) * a + static_cast<u128>(a) * b % MOD * r1) % MOD;
                uint64_t t2 = static_cast<u128>(b) * b % MOD * r0 % MOD;
                uint64_t iden = mod_inv_u64((t1 + MOD - t2) % MOD, MOD);
                return {static_cast<uint64_t>(static_cast<u128>(n0) * iden % MOD),
                        static_cast<uint64_t>(static_cast<u128>(n1) * iden % MOD)};
            };
            auto det_k = [&](int n, KEl M_in[7][7]) -> KEl {
                KEl M[7][7];
                for (int r = 0; r < n; ++r)
                    for (int c = 0; c < n; ++c) M[r][c] = M_in[r][c];
                KEl det{1, 0};
                for (int i = 0; i < n; ++i) {
                    int piv = -1;
                    for (int r = i; r < n; ++r)
                        if (M[r][i].first != 0 || M[r][i].second != 0) { piv = r; break; }
                    if (piv < 0) return {0, 0};
                    if (piv != i) {
                        for (int c = i; c < n; ++c) std::swap(M[i][c], M[piv][c]);
                        det = ksub({0, 0}, det);
                    }
                    det = kmul(det, M[i][i]);
                    KEl ip = kinv(M[i][i]);
                    for (int r = i + 1; r < n; ++r) {
                        if (M[r][i].first != 0 || M[r][i].second != 0) {
                            KEl fac = kmul(M[r][i], ip);
                            for (int c = i; c < n; ++c) M[r][c] = ksub(M[r][c], kmul(fac, M[i][c]));
                        }
                    }
                }
                return det;
            };

            std::vector<std::vector<KEl>> G_zm(5), H_zm(4);
            for (int i = 0; i <= 4; ++i) {
                G_zm[i].resize(G_mod[i].size());
                for (size_t ev = 0; ev < G_mod[i].size(); ++ev)
                    G_zm[i][ev] = {ev_u64(G_mod[i][ev].first, zm), ev_u64(G_mod[i][ev].second, zm)};
            }
            for (int i = 0; i <= 3; ++i) {
                H_zm[i].resize(H_mod[i].size());
                for (size_t ev = 0; ev < H_mod[i].size(); ++ev)
                    H_zm[i][ev] = {ev_u64(H_mod[i][ev].first, zm), ev_u64(H_mod[i][ev].second, zm)};
            }

            uint64_t q2_4 = mod_pow_u64(vq2, 4, MOD);
            uint64_t q2_6 = static_cast<uint64_t>(static_cast<u128>(q2_4) * vq2 % MOD * vq2 % MOD);

            std::vector<KEl> v_pts_R(static_cast<size_t>(N_VPTS)),
                             v_pts_11(static_cast<size_t>(N_VPTS)),
                             v_pts_10(static_cast<size_t>(N_VPTS));
            for (int vv = 0; vv < N_VPTS; ++vv) {
                auto ev_v = [&](const std::vector<KEl>& P) -> KEl {
                    KEl acc{0, 0};
                    for (int j = static_cast<int>(P.size()) - 1; j >= 0; --j)
                        acc = kadd(ksc(static_cast<uint64_t>(vv), acc), P[j]);
                    return acc;
                };
                KEl g[5], h[4];
                for (int i = 0; i <= 4; ++i) g[i] = ev_v(G_zm[i]);
                for (int i = 0; i <= 3; ++i) h[i] = ev_v(H_zm[i]);

                KEl M7[7][7];
                for (int r = 0; r < 7; ++r) for (int c = 0; c < 7; ++c) M7[r][c] = {0, 0};
                for (int r = 0; r < 3; ++r) for (int j = 0; j <= 4; ++j) M7[r][r + j] = g[4 - j];
                for (int r = 0; r < 4; ++r) for (int j = 0; j <= 3; ++j) M7[3 + r][r + j] = h[3 - j];
                v_pts_R[vv] = ksc(q2_6, det_k(7, M7));

                KEl M56[5][6];
                for (int r = 0; r < 5; ++r) for (int c = 0; c < 6; ++c) M56[r][c] = {0, 0};
                for (int r = 0; r < 2; ++r) for (int j = 0; j <= 4; ++j) M56[r][r + j] = g[4 - j];
                for (int r = 0; r < 3; ++r) for (int j = 0; j <= 3; ++j) M56[2 + r][r + j] = h[3 - j];

                KEl M5[7][7];
                for (int r = 0; r < 5; ++r) for (int c = 0; c < 5; ++c) M5[r][c] = M56[r][c];
                v_pts_11[vv] = ksc(q2_4, det_k(5, M5));
                for (int r = 0; r < 5; ++r) M5[r][4] = M56[r][5];
                v_pts_10[vv] = ksc(q2_4, det_k(5, M5));
            }

            // Newton interpolation in v over vv = 0 .. N_VPTS - 1
            auto interp_v = [&](std::vector<KEl> dd) -> std::vector<KEl> {
                std::vector<KEl> cn(static_cast<size_t>(N_VPTS));
                cn[0] = dd[0];
                for (int step = 1; step < N_VPTS; ++step) {
                    uint64_t is = mod_inv_u64(static_cast<uint64_t>(step), MOD);
                    for (int i = 0; i < N_VPTS - step; ++i)
                        dd[i] = ksc(is, ksub(dd[i + 1], dd[i]));
                    cn[step] = dd[0];
                }
                std::vector<KEl> poly(static_cast<size_t>(N_VPTS), {0, 0}), basis = {{1, 0}};
                for (int k = 0; k < N_VPTS; ++k) {
                    if (cn[k].first != 0 || cn[k].second != 0) {
                        for (size_t j = 0; j < basis.size(); ++j)
                            poly[j] = kadd(poly[j], kmul(cn[k], basis[j]));
                    }
                    if (k + 1 < N_VPTS) {
                        uint64_t neg_k = (MOD - static_cast<uint64_t>(k)) % MOD;
                        basis.push_back({0, 0});
                        for (int j = static_cast<int>(basis.size()) - 1; j >= 1; --j)
                            basis[j] = kadd(basis[j - 1], ksc(neg_k, basis[j]));
                        basis[0] = ksc(neg_k, basis[0]);
                    }
                }
                return poly;
            };

            z_Rv[zi] = interp_v(std::move(v_pts_R));
            auto p11 = interp_v(std::move(v_pts_11));
            auto p10 = interp_v(std::move(v_pts_10));
            for (int j = DV_S + 1; j <= DV_R; ++j) {
                require(p11[j].first == 0 && p11[j].second == 0 &&
                        p10[j].first == 0 && p10[j].second == 0, "subresultant v-degree exceeded DV_S");
            }
            p11.resize(static_cast<size_t>(DV_S + 1));
            p10.resize(static_cast<size_t>(DV_S + 1));
            z_s11[zi] = std::move(p11);
            z_s10[zi] = std::move(p10);
        }

        // Newton interpolation in z over z_xs[0 .. n_pts - 1]
        auto interp_z = [&](std::vector<uint64_t> dd, int n_pts) -> std::vector<uint64_t> {
            std::vector<uint64_t> newton(static_cast<size_t>(n_pts));
            newton[0] = dd[0];
            for (int step = 1; step < n_pts; ++step) {
                for (int i = 0; i < n_pts - step; ++i) {
                    uint64_t num = (dd[i + 1] + MOD - dd[i]) % MOD;
                    uint64_t den = (z_xs[i + step] + MOD - z_xs[i]) % MOD;
                    dd[i] = static_cast<uint64_t>(static_cast<u128>(num) * mod_inv_u64(den, MOD) % MOD);
                }
                newton[step] = dd[0];
            }
            std::vector<uint64_t> poly(static_cast<size_t>(n_pts), 0), basis = {1};
            basis.reserve(static_cast<size_t>(n_pts + 1));
            for (int k = 0; k < n_pts; ++k) {
                uint64_t nk = newton[k];
                if (nk != 0) {
                    for (size_t j = 0; j < basis.size(); ++j)
                        poly[j] = static_cast<uint64_t>((poly[j] + static_cast<u128>(nk) * basis[j]) % MOD);
                }
                if (k + 1 < n_pts) {
                    uint64_t neg_xk = (MOD - z_xs[k]) % MOD;
                    basis.push_back(0);
                    for (int j = static_cast<int>(basis.size()) - 1; j >= 1; --j)
                        basis[j] = static_cast<uint64_t>((basis[j - 1] + static_cast<u128>(neg_xk) * basis[j]) % MOD);
                    basis[0] = static_cast<uint64_t>(static_cast<u128>(neg_xk) * basis[0] % MOD);
                }
            }
            return poly;
        };

        ModTable tab_Rv(static_cast<size_t>(DV_R + 1), std::vector<std::vector<uint64_t>>(2));
        for (int ev = 0; ev <= DV_R; ++ev) {
            std::vector<uint64_t> va(static_cast<size_t>(N_ZPTS)), vb(static_cast<size_t>(N_ZPTS));
            for (int zi = 0; zi < N_ZPTS; ++zi) { va[zi] = z_Rv[zi][ev].first; vb[zi] = z_Rv[zi][ev].second; }
            tab_Rv[ev][0] = interp_z(std::move(va), N_ZPTS);
            tab_Rv[ev][1] = interp_z(std::move(vb), N_ZPTS);
        }
        ModTable tab_11(static_cast<size_t>(DV_S + 1), std::vector<std::vector<uint64_t>>(2));
        ModTable tab_10(static_cast<size_t>(DV_S + 1), std::vector<std::vector<uint64_t>>(2));
        const int N_Z_S = DZ_S + 1;
        for (int ev = 0; ev <= DV_S; ++ev) {
            std::vector<uint64_t> va11(static_cast<size_t>(N_Z_S)), vb11(static_cast<size_t>(N_Z_S));
            std::vector<uint64_t> va10(static_cast<size_t>(N_Z_S)), vb10(static_cast<size_t>(N_Z_S));
            for (int zi = 0; zi < N_Z_S; ++zi) {
                va11[zi] = z_s11[zi][ev].first; vb11[zi] = z_s11[zi][ev].second;
                va10[zi] = z_s10[zi][ev].first; vb10[zi] = z_s10[zi][ev].second;
            }
            tab_11[ev][0] = interp_z(std::move(va11), N_Z_S);
            tab_11[ev][1] = interp_z(std::move(vb11), N_Z_S);
            tab_10[ev][0] = interp_z(std::move(va10), N_Z_S);
            tab_10[ev][1] = interp_z(std::move(vb10), N_Z_S);
        }

        crt_rv.add_prime(MOD);
        mod_Rv.push_back(std::move(tab_Rv));
        mod_s11.push_back(std::move(tab_11));
        mod_s10.push_back(std::move(tab_10));
    }

    auto crt_table_to_ruv = [&](const std::vector<ModTable>& tabs, int max_ev, int max_ez, const BigUint& bound) {
        RuvPoly out(static_cast<size_t>(max_ev + 1));
        std::vector<uint64_t> rems(crt_rv.num_primes());
        for (int ev = 0; ev <= max_ev; ++ev) {
            std::vector<BigInt> pa(static_cast<size_t>(max_ez + 1)), pb(static_cast<size_t>(max_ez + 1));
            for (int ab = 0; ab < 2; ++ab) {
                auto& dst = (ab == 0) ? pa : pb;
                for (int ez = 0; ez <= max_ez; ++ez) {
                    for (size_t i = 0; i < crt_rv.num_primes(); ++i) rems[i] = tabs[i][ev][ab][ez];
                    dst[ez] = crt_rv.finalize_signed(rems, bound);
                }
            }
            out[ev] = {PolyZ(std::move(pa)), PolyZ(std::move(pb))};
        }
        ruv_trim(out);
        return out;
    };

    RuvPoly Rv_red = crt_table_to_ruv(mod_Rv, DV_R, DZ_R, B_Rv);
    RuvPoly s11_red = crt_table_to_ruv(mod_s11, DV_S, DZ_S, B_S1);
    RuvPoly s10_red = crt_table_to_ruv(mod_s10, DV_S, DZ_S, B_S1);

    // ------------------------------------------------------------------------
    // Step D: Dynamic Discovery of P_V, (d_X, X_tilde), and (d_Y, Y_tilde)
    //         (Untrusted discovery: every output is verified in BigInt/BigRat in Step E!)
    // ------------------------------------------------------------------------
    struct ModGroup {
        std::vector<uint64_t> D_lcm;
        std::vector<std::vector<uint64_t>> A_cl, B_cl;
    };
    auto discover_for_prime = [&](uint64_t MOD) -> std::tuple<ModGroup, ModGroup, ModGroup> {
        auto inv = [&](uint64_t a) { return mod_inv_u64(a, MOD); };
        auto padd = [&](const std::vector<uint64_t>& A, const std::vector<uint64_t>& B) {
            std::vector<uint64_t> R(std::max(A.size(), B.size()), 0);
            for (size_t i = 0; i < A.size(); ++i) R[i] = (R[i] + A[i]) % MOD;
            for (size_t i = 0; i < B.size(); ++i) R[i] = (R[i] + B[i]) % MOD;
            while (R.size() > 1 && R.back() == 0) R.pop_back();
            return R;
        };
        auto psub = [&](const std::vector<uint64_t>& A, const std::vector<uint64_t>& B) {
            std::vector<uint64_t> R(std::max(A.size(), B.size()), 0);
            for (size_t i = 0; i < A.size(); ++i) R[i] = A[i];
            for (size_t i = 0; i < B.size(); ++i) R[i] = (R[i] + MOD - B[i]) % MOD;
            while (R.size() > 1 && R.back() == 0) R.pop_back();
            return R;
        };
        auto pmul = [&](const std::vector<uint64_t>& A, const std::vector<uint64_t>& B) {
            std::vector<uint64_t> R(A.size() + B.size() - 1, 0);
            for (size_t i = 0; i < A.size(); ++i) if (A[i])
                for (size_t j = 0; j < B.size(); ++j) if (B[j])
                    R[i + j] = static_cast<uint64_t>((R[i + j] + static_cast<u128>(A[i]) * B[j]) % MOD);
            while (R.size() > 1 && R.back() == 0) R.pop_back();
            return R;
        };
        auto psc = [&](uint64_t s, const std::vector<uint64_t>& A) {
            if (s == 0) return std::vector<uint64_t>{0};
            std::vector<uint64_t> R(A.size());
            for (size_t i = 0; i < A.size(); ++i)
                R[i] = static_cast<uint64_t>(static_cast<u128>(s) * A[i] % MOD);
            while (R.size() > 1 && R.back() == 0) R.pop_back();
            return R;
        };
        auto pdivmod = [&](std::vector<uint64_t> A, std::vector<uint64_t> B)
            -> std::pair<std::vector<uint64_t>, std::vector<uint64_t>> {
            while (A.size() > 1 && A.back() == 0) A.pop_back();
            while (B.size() > 1 && B.back() == 0) B.pop_back();
            require(!(B.size() == 1 && B[0] == 0), "mod pdivmod by zero");
            if (A.size() < B.size()) return {{0}, A};
            int da = static_cast<int>(A.size()) - 1, db = static_cast<int>(B.size()) - 1;
            std::vector<uint64_t> Q(static_cast<size_t>(da - db + 1), 0);
            uint64_t ib = inv(B.back());
            for (int k = da - db; k >= 0; --k) {
                if (static_cast<int>(A.size()) - 1 < k + db || A[k + db] == 0) continue;
                uint64_t f = static_cast<uint64_t>(static_cast<u128>(A[k + db]) * ib % MOD);
                Q[k] = f;
                for (int j = 0; j <= db; ++j)
                    A[k + j] = static_cast<uint64_t>((A[k + j] + MOD - static_cast<u128>(f) * B[j] % MOD) % MOD);
                while (A.size() > 1 && A.back() == 0) A.pop_back();
            }
            while (Q.size() > 1 && Q.back() == 0) Q.pop_back();
            return {Q, A};
        };
        auto pgcd = [&](std::vector<uint64_t> A, std::vector<uint64_t> B) {
            while (!(B.size() == 1 && B[0] == 0)) {
                auto qr = pdivmod(A, B);
                A = std::move(B);
                B = std::move(qr.second);
            }
            return psc(inv(A.back()), A);
        };
        auto plcm = [&](const std::vector<uint64_t>& A, const std::vector<uint64_t>& B) {
            auto g = pgcd(A, B);
            auto res = pmul(pdivmod(A, g).first, B);
            return psc(inv(res.back()), res);
        };
        auto pextgcd = [&](std::vector<uint64_t> A, std::vector<uint64_t> B) {
            std::vector<uint64_t> u0 = {1}, u1 = {0};
            while (!(B.size() == 1 && B[0] == 0)) {
                auto [q, r] = pdivmod(A, B);
                A = std::move(B);
                B = std::move(r);
                auto nu = psub(u0, pmul(q, u1));
                u0 = std::move(u1);
                u1 = std::move(nu);
            }
            uint64_t ic = inv(A.back());
            return std::make_pair(psc(ic, A), psc(ic, u0));
        };

        uint64_t xm = static_cast<uint64_t>(static_cast<u128>(px.mod_u64(MOD)) * inv(qx.mod_u64(MOD)) % MOD);

        auto to_u64_p = [&](const PolyZ& p) {
            if (p.is_zero()) return std::vector<uint64_t>{0ULL};
            std::vector<uint64_t> r(p.c.size());
            for (size_t i = 0; i < p.c.size(); ++i) r[i] = p.c[i].mod_u64(MOD);
            return r;
        };
        auto ev_u64_p = [&](const std::vector<uint64_t>& p, uint64_t z) -> uint64_t {
            uint64_t acc = 0;
            for (int i = static_cast<int>(p.size()) - 1; i >= 0; --i)
                acc = static_cast<uint64_t>((static_cast<u128>(acc) * z + p[i]) % MOD);
            return acc;
        };
        auto q0_m = to_u64_p(q0), q1_m = to_u64_p(q1), q2_m = to_u64_p(q2);
        std::vector<std::vector<uint64_t>> ark_m(7), brk_m(7);
        for (int j = 0; j <= 6; ++j) { ark_m[j] = to_u64_p(a_rk[j]); brk_m[j] = to_u64_p(b_rk[j]); }

        using ModRuv = std::vector<std::pair<std::vector<uint64_t>, std::vector<uint64_t>>>;
        auto to_mod_ruv = [&](const RuvPoly& P) {
            ModRuv r(P.size());
            for (size_t ev = 0; ev < P.size(); ++ev) r[ev] = {to_u64_p(P[ev].first), to_u64_p(P[ev].second)};
            return r;
        };
        ModRuv s11_m = to_mod_ruv(s11_red), s10_m = to_mod_ruv(s10_red), Rv_m = to_mod_ruv(Rv_red);

        using ModP4 = std::vector<std::tuple<int, int, int, std::vector<uint64_t>>>;
        auto to_mod_p4 = [&](const Poly4Z& P) {
            ModP4 r;
            r.reserve(P.size());
            for (const auto& kv : P)
                r.emplace_back(std::get<0>(kv.first), std::get<1>(kv.first), std::get<2>(kv.first), to_u64_p(kv.second));
            return r;
        };
        ModP4 M0_m = to_mod_p4(M0_int), M1_m = to_mod_p4(M1_int);

        auto eval_p4_at_zm_Um = [&](const ModP4& P, int max_eX, uint64_t zm, uint64_t Um) {
            std::vector<std::vector<uint64_t>> out(static_cast<size_t>(max_eX + 1), {0});
            uint64_t Up[8] = {1};
            for (int i = 1; i < 8; ++i) Up[i] = static_cast<uint64_t>(static_cast<u128>(Up[i - 1]) * Um % MOD);
            for (const auto& entry : P) {
                int eX = std::get<0>(entry), ev = std::get<1>(entry), eU = std::get<2>(entry);
                uint64_t zv = ev_u64_p(std::get<3>(entry), zm);
                uint64_t c = static_cast<uint64_t>(static_cast<u128>(zv) * Up[eU] % MOD);
                if (static_cast<int>(out[eX].size()) <= ev) out[eX].resize(static_cast<size_t>(ev + 1), 0);
                out[eX][ev] = (out[eX][ev] + c) % MOD;
            }
            for (auto& row : out) while (row.size() > 1 && row.back() == 0) row.pop_back();
            return out;
        };

        auto eval_ruv_at_zm_Um = [&](const ModRuv& P, uint64_t zm, uint64_t Um) {
            std::vector<uint64_t> out(P.size(), 0);
            for (size_t ev = 0; ev < P.size(); ++ev) {
                uint64_t a = ev_u64_p(P[ev].first, zm);
                uint64_t b = ev_u64_p(P[ev].second, zm);
                out[ev] = static_cast<uint64_t>((a + static_cast<u128>(Um) * b) % MOD);
            }
            while (out.size() > 1 && out.back() == 0) out.pop_back();
            return out;
        };

        auto at_zm_Um = [&](uint64_t zm, uint64_t Um) {
            std::vector<uint64_t> s11 = eval_ruv_at_zm_Um(s11_m, zm, Um);
            std::vector<uint64_t> s10 = eval_ruv_at_zm_Um(s10_m, zm, Um);
            std::vector<uint64_t> Rv = eval_ruv_at_zm_Um(Rv_m, zm, Um);
            uint64_t xz = static_cast<uint64_t>(static_cast<u128>(xm) * zm % MOD);
            uint64_t c1mxzU = static_cast<uint64_t>((1 + MOD - static_cast<u128>(xz) * Um % MOD) % MOD);
            std::vector<uint64_t> Ku_v = {
                static_cast<uint64_t>(static_cast<u128>(c1mxzU) * c1mxzU % MOD),
                static_cast<uint64_t>((MOD - static_cast<u128>(xz) * Um % MOD) % MOD)
            };
            while (Ku_v.size() > 1 && Ku_v.back() == 0) Ku_v.pop_back();
            auto Rv_c = pdivmod(Rv, Ku_v).first;

            auto M0_xv = eval_p4_at_zm_Um(M0_m, 3, zm, Um);
            auto M1_xv = eval_p4_at_zm_Um(M1_m, 2, zm, Um);
            auto ms10 = psc(MOD - 1, s10);
            std::vector<std::vector<uint64_t>> p_ms10 = {{1}, ms10, pmul(ms10, ms10), pmul(ms10, pmul(ms10, ms10))};
            std::vector<std::vector<uint64_t>> p_s11 = {{1}, s11, pmul(s11, s11), pmul(s11, pmul(s11, s11))};
            std::vector<uint64_t> NY = {0}, DY = {0};
            for (int i = 0; i <= 3; ++i) NY = padd(NY, pmul(M0_xv[i], pmul(p_ms10[i], p_s11[3 - i])));
            for (int i = 0; i <= 2; ++i) DY = padd(DY, pmul(M1_xv[i], pmul(p_ms10[i], p_s11[2 - i])));
            DY = pmul(s11, DY);

            std::vector<std::vector<uint64_t>> pNY(7), pDY(7);
            pNY[0] = {1}; pDY[0] = {1};
            for (int j = 1; j <= 6; ++j) { pNY[j] = pmul(pNY[j - 1], NY); pDY[j] = pmul(pDY[j - 1], DY); }
            std::vector<uint64_t> RK_sub = {0};
            for (int j = 0; j <= 6; ++j) {
                uint64_t rkj = static_cast<uint64_t>((ev_u64_p(ark_m[j], zm) +
                                                      static_cast<u128>(Um) * ev_u64_p(brk_m[j], zm)) % MOD);
                RK_sub = padd(RK_sub, psc(rkj, pmul(pNY[j], pDY[6 - j])));
            }
            auto PV = pgcd(Rv_c, RK_sub);
            require(PV.size() == 7, "discovered PV did not have degree 6 in v");
            auto [g_s, inv_s11] = pextgcd(s11, PV);
            require(g_s.size() == 1, "s11 not coprime to PV at split point");
            auto Xhat = pdivmod(pmul(ms10, inv_s11), PV).second;
            auto [g_d, inv_DY] = pextgcd(DY, PV);
            require(g_d.size() == 1, "DY not coprime to PV at split point");
            auto Yhat = pdivmod(pmul(NY, inv_DY), PV).second;
            PV.resize(6, 0);
            Xhat.resize(6, 0);
            Yhat.resize(6, 0);
            return std::make_tuple(PV, Xhat, Yhat);
        };

        const int N_SPLIT = 56;
        std::vector<uint64_t> zs;
        zs.reserve(static_cast<size_t>(N_SPLIT));
        std::vector<std::vector<uint64_t>> pv_a(6), pv_b(6), xh_a(6), xh_b(6), yh_a(6), yh_b(6);
        for (uint64_t zm = 2; static_cast<int>(zs.size()) < N_SPLIT; ++zm) {
            require(zm < MOD - 1, "ran out of split z points in catalytic discovery");
            uint64_t vq2 = ev_u64_p(q2_m, zm);
            if (vq2 == 0 || (1 + MOD - static_cast<u128>(xm) * zm % MOD) % MOD == 0) continue;
            uint64_t vq1 = ev_u64_p(q1_m, zm);
            uint64_t vq0 = ev_u64_p(q0_m, zm);
            uint64_t disc = (static_cast<u128>(vq1) * vq1 + MOD - 4ULL * vq2 % MOD * vq0 % MOD) % MOD;
            if (disc == 0 || mod_pow_u64(disc, (MOD - 1) / 2, MOD) != 1) continue;
            uint64_t sU = mod_pow_u64(disc, (MOD + 1) / 4, MOD);
            uint64_t i2q2 = inv((2ULL * vq2) % MOD);
            uint64_t U1 = static_cast<uint64_t>(static_cast<u128>(MOD - vq1 + sU) * i2q2 % MOD);
            uint64_t U2 = static_cast<uint64_t>(static_cast<u128>(2ULL * MOD - vq1 - sU) * i2q2 % MOD);
            uint64_t idU = inv((U1 + MOD - U2) % MOD);
            auto [P1, X1, Y1] = at_zm_Um(zm, U1);
            auto [P2, X2, Y2] = at_zm_Um(zm, U2);
            zs.push_back(zm);
            for (int j = 0; j < 6; ++j) {
                auto split_ab = [&](uint64_t v1, uint64_t v2, std::vector<uint64_t>& aa, std::vector<uint64_t>& bb) {
                    uint64_t b = static_cast<uint64_t>(static_cast<u128>(v1 + MOD - v2) * idU % MOD);
                    uint64_t a = static_cast<uint64_t>((v1 + MOD - static_cast<u128>(U1) * b % MOD) % MOD);
                    aa.push_back(a);
                    bb.push_back(b);
                };
                split_ab(P1[j], P2[j], pv_a[j], pv_b[j]);
                split_ab(X1[j], X2[j], xh_a[j], xh_b[j]);
                split_ab(Y1[j], Y2[j], yh_a[j], yh_b[j]);
            }
        }

        auto rat_rec_group = [&](const std::vector<std::vector<uint64_t>>& a_list,
                                 const std::vector<std::vector<uint64_t>>& b_list,
                                 int d_cap) -> ModGroup {
            std::vector<std::vector<uint64_t>> nums_a(6), dens_a(6), nums_b(6), dens_b(6);
            std::vector<uint64_t> D_lcm = {1};
            for (int ab = 0; ab < 2; ++ab) {
                const auto& arr = (ab == 0) ? a_list : b_list;
                auto& ns = (ab == 0) ? nums_a : nums_b;
                auto& ds = (ab == 0) ? dens_a : dens_b;
                for (int j = 0; j < 6; ++j) {
                    const auto& ys = arr[j];
                    bool ok = false;
                    for (int d = 0; d <= d_cap; ++d) {
                        int m = 2 * d + 2;
                        int rows = m + 2;
                        std::vector<std::vector<uint64_t>> M(static_cast<size_t>(rows),
                                                             std::vector<uint64_t>(static_cast<size_t>(m), 0));
                        for (int r = 0; r < rows; ++r) {
                            uint64_t zp = 1;
                            for (int i = 0; i <= d; ++i) {
                                M[r][i] = zp;
                                M[r][d + 1 + i] = static_cast<uint64_t>((MOD - static_cast<u128>(ys[r]) * zp % MOD) % MOD);
                                zp = static_cast<uint64_t>(static_cast<u128>(zp) * zs[r] % MOD);
                            }
                        }
                        std::vector<int> pivs;
                        int rk = 0;
                        for (int col = 0; col < m && rk < rows; ++col) {
                            int piv = -1;
                            for (int r = rk; r < rows; ++r) if (M[r][col] != 0) { piv = r; break; }
                            if (piv < 0) continue;
                            std::swap(M[rk], M[piv]);
                            uint64_t iv = inv(M[rk][col]);
                            for (int c = col; c < m; ++c)
                                M[rk][c] = static_cast<uint64_t>(static_cast<u128>(M[rk][c]) * iv % MOD);
                            for (int r = 0; r < rows; ++r) {
                                if (r != rk && M[r][col] != 0) {
                                    uint64_t f = M[r][col];
                                    for (int c = col; c < m; ++c)
                                        M[r][c] = static_cast<uint64_t>((M[r][c] + MOD - static_cast<u128>(f) * M[rk][c] % MOD) % MOD);
                                }
                            }
                            pivs.push_back(col);
                            ++rk;
                        }
                        if (rk < m) {
                            std::vector<bool> is_piv(static_cast<size_t>(m), false);
                            for (int pc : pivs) is_piv[pc] = true;
                            int free_col = -1;
                            for (int c = 0; c < m; ++c) if (!is_piv[c]) { free_col = c; break; }
                            std::vector<uint64_t> vec(static_cast<size_t>(m), 0);
                            vec[free_col] = 1;
                            for (size_t r = 0; r < pivs.size(); ++r)
                                vec[pivs[r]] = (MOD - M[r][free_col]) % MOD;
                            std::vector<uint64_t> num(vec.begin(), vec.begin() + d + 1);
                            std::vector<uint64_t> den(vec.begin() + d + 1, vec.end());
                            while (num.size() > 1 && num.back() == 0) num.pop_back();
                            while (den.size() > 1 && den.back() == 0) den.pop_back();
                            uint64_t ic = inv(den.back());
                            ns[j] = psc(ic, num);
                            ds[j] = psc(ic, den);
                            D_lcm = plcm(D_lcm, ds[j]);
                            ok = true;
                            break;
                        }
                    }
                    require(ok, "rational z-reconstruction exceeded degree cap in catalytic discovery");
                }
            }
            ModGroup out;
            out.D_lcm = D_lcm;
            out.A_cl.resize(6);
            out.B_cl.resize(6);
            for (int j = 0; j < 6; ++j) {
                out.A_cl[j] = pmul(nums_a[j], pdivmod(D_lcm, dens_a[j]).first);
                out.B_cl[j] = pmul(nums_b[j], pdivmod(D_lcm, dens_b[j]).first);
            }
            return out;
        };

        return {rat_rec_group(pv_a, pv_b, 12), rat_rec_group(xh_a, xh_b, 12), rat_rec_group(yh_a, yh_b, 22)};
    };

    const int N_DISC_PRIMES = 28;
    CrtReconstructor crt_disc;
    std::vector<std::tuple<ModGroup, ModGroup, ModGroup>> d_groups;
    for (uint64_t cand = 2147483647ULL; static_cast<int>(crt_disc.num_primes()) < N_DISC_PRIMES; cand -= 4) {
        if (cand % 4 != 3 || !is_prime_u64(cand)) continue;
        if (qx.mod_u64(cand) == 0 || qy1.mod_u64(cand) == 0) continue;
        crt_disc.add_prime(cand);
        d_groups.push_back(discover_for_prime(cand));
    }

    const BigInt d_M_prod(crt_disc.total_modulus());
    auto rat_cf_big = [&](const BigUint& x_u) -> BigRat {
        BigInt r0 = d_M_prod, r1(x_u), t0(0), t1(1);
        while ((r1 * r1).mul_u64(2) >= d_M_prod) {
            auto [q, rem] = BigInt::divmod_trunc(r0, r1);
            r0 = std::move(r1);
            r1 = std::move(rem);
            BigInt tn = t0 - q * t1;
            t0 = std::move(t1);
            t1 = std::move(tn);
        }
        if (t1.sign() < 0) { r1 = -r1; t1 = -t1; }
        return BigRat(std::move(r1), t1);
    };
    auto lift_group = [&](int which, PolyZ& out_D, RuvPoly& out_ruv) {
        auto get_g = [&](size_t pi) -> const ModGroup& {
            if (which == 0) return std::get<0>(d_groups[pi]);
            if (which == 1) return std::get<1>(d_groups[pi]);
            return std::get<2>(d_groups[pi]);
        };
        size_t Ld = get_g(0).D_lcm.size();
        std::vector<BigRat> D_q(Ld);
        BigUint lcm_den(1ULL);
        auto upd_lcm = [&](const BigUint& d) {
            BigUint g = BigUint::gcd(lcm_den, d);
            BigUint q;
            require(BigUint::div_exact(d, g, q), "lcm div");
            lcm_den *= q;
        };
        for (size_t k = 0; k < Ld; ++k) {
            std::vector<uint64_t> rems(crt_disc.num_primes());
            for (size_t pi = 0; pi < crt_disc.num_primes(); ++pi) {
                const auto& dl = get_g(pi).D_lcm;
                rems[pi] = (k < dl.size()) ? dl[k] : 0;
            }
            D_q[k] = rat_cf_big(crt_disc.reconstruct_unsigned(rems));
            upd_lcm(D_q[k].den);
        }
        std::vector<std::vector<BigRat>> A_q(6), B_q(6);
        for (int j = 0; j < 6; ++j) {
            size_t La = 0, Lb = 0;
            for (size_t pi = 0; pi < crt_disc.num_primes(); ++pi) {
                La = std::max(La, get_g(pi).A_cl[j].size());
                Lb = std::max(Lb, get_g(pi).B_cl[j].size());
            }
            A_q[j].resize(La);
            B_q[j].resize(Lb);
            for (size_t k = 0; k < La; ++k) {
                std::vector<uint64_t> rems(crt_disc.num_primes());
                for (size_t pi = 0; pi < crt_disc.num_primes(); ++pi) {
                    const auto& v = get_g(pi).A_cl[j];
                    rems[pi] = (k < v.size()) ? v[k] : 0;
                }
                A_q[j][k] = rat_cf_big(crt_disc.reconstruct_unsigned(rems));
                upd_lcm(A_q[j][k].den);
            }
            for (size_t k = 0; k < Lb; ++k) {
                std::vector<uint64_t> rems(crt_disc.num_primes());
                for (size_t pi = 0; pi < crt_disc.num_primes(); ++pi) {
                    const auto& v = get_g(pi).B_cl[j];
                    rems[pi] = (k < v.size()) ? v[k] : 0;
                }
                B_q[j][k] = rat_cf_big(crt_disc.reconstruct_unsigned(rems));
                upd_lcm(B_q[j][k].den);
            }
        }
        auto clear_vec = [&](const std::vector<BigRat>& vq) -> PolyZ {
            std::vector<BigInt> r(vq.size());
            for (size_t k = 0; k < vq.size(); ++k) {
                BigUint mul;
                require(BigUint::div_exact(lcm_den, vq[k].den, mul), "clear_vec div");
                r[k] = vq[k].num * BigInt(mul);
            }
            return PolyZ(std::move(r));
        };
        out_D = clear_vec(D_q);
        out_ruv.resize(6);
        BigUint content(0ULL);
        auto upd_content = [&](const PolyZ& p) {
            for (const auto& c : p.c)
                if (!c.is_zero()) content = content.is_zero() ? c.abs() : BigUint::gcd(content, c.abs());
        };
        upd_content(out_D);
        for (int j = 0; j < 6; ++j) {
            out_ruv[j] = {clear_vec(A_q[j]), clear_vec(B_q[j])};
            upd_content(out_ruv[j].first);
            upd_content(out_ruv[j].second);
        }
        if (content > BigUint(1ULL)) {
            BigInt c_int(content);
            for (auto& c : out_D.c) require(BigInt::div_exact(c, c_int, c), "content div");
            for (int j = 0; j < 6; ++j) {
                for (auto& c : out_ruv[j].first.c) require(BigInt::div_exact(c, c_int, c), "content div");
                for (auto& c : out_ruv[j].second.c) require(BigInt::div_exact(c, c_int, c), "content div");
            }
        }
    };

    PolyZ d_lead, d_X, d_Y;
    RuvPoly PV_low, X_tilde, Y_tilde;
    lift_group(0, d_lead, PV_low);
    lift_group(1, d_X, X_tilde);
    lift_group(2, d_Y, Y_tilde);

    RuvPoly PV_poly = PV_low;
    PV_poly.resize(7);
    PV_poly[6] = {d_lead, PolyZ()};

    // ------------------------------------------------------------------------
    // Step E: Unconditional Pure-BigInt / BigRat 4-Check Verification!
    //         (Zero trust placed in Step D: every polynomial relation is checked
    //          in Z[z, U, v] and every non-vanishing side condition in BigRat[[z]].)
    // ------------------------------------------------------------------------
    require(!q2.is_zero() && !d_lead.is_zero() && !d_X.is_zero() && !d_Y.is_zero(),
            "zero denominator polynomial in characteristic-0 catalytic check");

    PolyZ S_pdiv = q2 * d_lead;
    auto pseudo_div_mod_PV = [&](RuvPoly F, RuvPoly* out_Q = nullptr) -> RuvPoly {
        ruv_trim(F);
        int D = static_cast<int>(F.size()) - 1;
        if (D < 6) {
            if (out_Q) *out_Q = {{PolyZ(), PolyZ()}};
            return F;
        }
        int n_steps = D - 5;
        std::vector<PolyZ> S_pow(static_cast<size_t>(n_steps + 1));
        S_pow[0] = PolyZ({BigInt(1)});
        for (int s = 1; s <= n_steps; ++s) S_pow[s] = S_pow[s - 1] * S_pdiv;

        std::vector<int> f_exp(static_cast<size_t>(D + 1), 0);
        RuvPoly Q(static_cast<size_t>(n_steps), {PolyZ(), PolyZ()});
        for (int k = D - 6; k >= 0; --k) {
            int step_idx = (D - 6) - k;
            if (f_exp[k + 6] < step_idx) {
                const PolyZ& sc = S_pow[step_idx - f_exp[k + 6]];
                F[k + 6].first = sc * F[k + 6].first;
                F[k + 6].second = sc * F[k + 6].second;
                f_exp[k + 6] = step_idx;
            }
            KPolyZ top = std::move(F[k + 6]);
            F.pop_back();
            for (int i = k; i <= k + 5; ++i) {
                int diff_e = (step_idx + 1) - f_exp[i];
                if (diff_e > 0) {
                    F[i].first = S_pow[diff_e] * F[i].first;
                    F[i].second = S_pow[diff_e] * F[i].second;
                    f_exp[i] = step_idx + 1;
                }
            }
            if (out_Q) {
                PolyZ qsc = q2 * S_pow[k];
                Q[k] = {qsc * top.first, qsc * top.second};
            }
            if (!top.first.is_zero() || !top.second.is_zero()) {
                PolyZ q2_ta = q2 * top.first, q2_tb = q2 * top.second;
                for (int j = 0; j < 6; ++j) {
                    const PolyZ& A = PV_poly[j].first;
                    const PolyZ& B = PV_poly[j].second;
                    PolyZ bb = top.second * B;
                    PolyZ sub_a = (q2_ta * A) - (q0 * bb);
                    PolyZ sub_b = ((q2_ta * B) + (q2_tb * A)) - (q1 * bb);
                    F[k + j].first = F[k + j].first - sub_a;
                    F[k + j].second = F[k + j].second - sub_b;
                }
            }
        }
        for (int i = 0; i <= 5; ++i) {
            if (f_exp[i] < n_steps) {
                const PolyZ& sc = S_pow[n_steps - f_exp[i]];
                F[i].first = sc * F[i].first;
                F[i].second = sc * F[i].second;
            }
        }
        ruv_trim(F);
        if (out_Q) {
            ruv_trim(Q);
            *out_Q = std::move(Q);
        }
        return F;
    };
    auto ruv_is_zero = [&](const RuvPoly& R) {
        return R.size() == 1 && R[0].first.is_zero() && R[0].second.is_zero();
    };

    auto strip_z_power_ruv = [&](const RuvPoly& R) -> RuvPoly {
        size_t min_ord = 1000000000ULL;
        auto scan_p = [&](const PolyZ& p) {
            if (p.is_zero()) return;
            size_t ord = 0;
            while (ord < p.c.size() && p.c[ord].is_zero()) ++ord;
            if (ord < min_ord) min_ord = ord;
        };
        for (const auto& ab : R) { scan_p(ab.first); scan_p(ab.second); }
        require(min_ord < 1000000000ULL, "cannot strip z^e from identically zero RuvPoly");
        if (min_ord == 0) return R;
        RuvPoly out(R.size());
        auto shift_p = [&](const PolyZ& p) -> PolyZ {
            if (p.is_zero() || p.c.size() <= min_ord) return PolyZ();
            return PolyZ(std::vector<BigInt>(p.c.begin() + static_cast<ptrdiff_t>(min_ord), p.c.end()));
        };
        for (size_t j = 0; j < R.size(); ++j) out[j] = {shift_p(R[j].first), shift_p(R[j].second)};
        ruv_trim(out);
        return out;
    };

    auto eval_ruv_series_nonzero = [&](const RuvPoly& R) -> bool {
        int dv = static_cast<int>(R.size()) - 1;
        std::vector<std::vector<BigRat>> Vp(static_cast<size_t>(dv + 1),
                                            std::vector<BigRat>(static_cast<size_t>(N_SER + 1), BigRat(0)));
        Vp[0][0] = BigRat(1);
        for (int j = 1; j <= dv; ++j) Vp[j] = ser_mul_L(Vp[j - 1], V_ser, N_SER);
        std::vector<BigRat> acc(static_cast<size_t>(N_SER + 1), BigRat(0));
        for (int j = 0; j <= dv; ++j) {
            std::vector<BigRat> cj(static_cast<size_t>(N_SER + 1), BigRat(0));
            for (size_t kz = 0; kz < R[j].first.c.size() && static_cast<int>(kz) <= N_SER; ++kz)
                cj[kz] = cj[kz] + BigRat(R[j].first.c[kz]);
            for (size_t kz = 0; kz < R[j].second.c.size() && static_cast<int>(kz) <= N_SER; ++kz) {
                if (!R[j].second.c[kz].is_zero()) {
                    BigRat bc(R[j].second.c[kz]);
                    for (int m = 0; m <= N_SER - static_cast<int>(kz); ++m)
                        cj[kz + m] = cj[kz + m] + bc * u_ser[m];
                }
            }
            acc = ser_add(acc, ser_mul_L(cj, Vp[j], N_SER), N_SER);
        }
        for (int m = 0; m <= N_SER; ++m) if (!acc[m].is_zero()) return true;
        return false;
    };

    // --- Check 1: (q2 * d_lead)^{D_R - 5} * Rv_red == P_V * Q_V (mod Q_U) AND tilde_Q_V(V, U_+, z) != 0 ---
    ruv_trim(Rv_red);
    int D_Rv = static_cast<int>(Rv_red.size()) - 1;
    require(D_Rv >= 6, "Rv_red degree < 6");
    RuvPoly Q_V;
    RuvPoly rem1 = pseudo_div_mod_PV(Rv_red, &Q_V);
    require(ruv_is_zero(rem1), "Check 1 failed: P_V does not divide Rv_red");
    {
        RuvPoly prod(PV_poly.size() + Q_V.size() - 1, {PolyZ(), PolyZ()});
        for (size_t i = 0; i < PV_poly.size(); ++i) {
            for (size_t j = 0; j < Q_V.size(); ++j) {
                PolyZ bb = PV_poly[i].second * Q_V[j].second;
                PolyZ ca = (q2 * (PV_poly[i].first * Q_V[j].first)) - (q0 * bb);
                PolyZ cb = (q2 * ((PV_poly[i].first * Q_V[j].second) + (PV_poly[i].second * Q_V[j].first))) - (q1 * bb);
                prod[i + j].first = prod[i + j].first + ca;
                prod[i + j].second = prod[i + j].second + cb;
            }
        }
        ruv_trim(prod);
        PolyZ tot_sc = q2;
        for (int s = 0; s < D_Rv - 5; ++s) tot_sc = tot_sc * S_pdiv;
        require(prod.size() == Rv_red.size(), "Check 1 product v-degree mismatch");
        for (size_t j = 0; j < Rv_red.size(); ++j) {
            require(prod[j].first == (tot_sc * Rv_red[j].first) &&
                    prod[j].second == (tot_sc * Rv_red[j].second),
                    "Check 1 direct multiplication identity mismatch at v^" + std::to_string(j));
        }
    }
    RuvPoly tilde_Q_V = strip_z_power_ruv(Q_V);
    require(eval_ruv_series_nonzero(tilde_Q_V),
            "Check 1 failed: cofactor tilde_Q_V(V(z), U_+(z), z) vanished mod z^23");

    // Helper polynomials in Z[v, U, z] (Poly3Z: [ev][eU] -> PolyZ) for exact unscaled construction
    auto ruv_to_p3 = [&](const RuvPoly& R) -> Poly3Z {
        Poly3Z P(R.size(), std::vector<PolyZ>(2));
        for (size_t j = 0; j < R.size(); ++j) { P[j][0] = R[j].first; P[j][1] = R[j].second; }
        return P;
    };
    auto p3_add = [&](const Poly3Z& A, const Poly3Z& B) -> Poly3Z {
        size_t nv = std::max(A.size(), B.size());
        size_t nu = 0;
        for (const auto& r : A) nu = std::max(nu, r.size());
        for (const auto& r : B) nu = std::max(nu, r.size());
        Poly3Z R(nv, std::vector<PolyZ>(nu, PolyZ()));
        for (size_t i = 0; i < A.size(); ++i)
            for (size_t u = 0; u < A[i].size(); ++u) R[i][u] = A[i][u];
        for (size_t i = 0; i < B.size(); ++i)
            for (size_t u = 0; u < B[i].size(); ++u) R[i][u] = R[i][u] + B[i][u];
        return R;
    };
    auto p3_sub = [&](const Poly3Z& A, const Poly3Z& B) -> Poly3Z {
        size_t nv = std::max(A.size(), B.size());
        size_t nu = 0;
        for (const auto& r : A) nu = std::max(nu, r.size());
        for (const auto& r : B) nu = std::max(nu, r.size());
        Poly3Z R(nv, std::vector<PolyZ>(nu, PolyZ()));
        for (size_t i = 0; i < A.size(); ++i)
            for (size_t u = 0; u < A[i].size(); ++u) R[i][u] = A[i][u];
        for (size_t i = 0; i < B.size(); ++i)
            for (size_t u = 0; u < B[i].size(); ++u) R[i][u] = R[i][u] - B[i][u];
        return R;
    };
    auto p3_mul = [&](const Poly3Z& A, const Poly3Z& B) -> Poly3Z {
        if (A.empty() || B.empty()) return {};
        size_t ua = 0, ub = 0;
        for (const auto& r : A) ua = std::max(ua, r.size());
        for (const auto& r : B) ub = std::max(ub, r.size());
        Poly3Z R(A.size() + B.size() - 1, std::vector<PolyZ>(ua + ub - 1, PolyZ()));
        for (size_t i1 = 0; i1 < A.size(); ++i1)
            for (size_t u1 = 0; u1 < A[i1].size(); ++u1) if (!A[i1][u1].is_zero())
                for (size_t i2 = 0; i2 < B.size(); ++i2)
                    for (size_t u2 = 0; u2 < B[i2].size(); ++u2) if (!B[i2][u2].is_zero())
                        R[i1 + i2][u1 + u2] = R[i1 + i2][u1 + u2] + (A[i1][u1] * B[i2][u2]);
        return R;
    };
    auto p3_scale_z = [&](const PolyZ& sc, const Poly3Z& A) -> Poly3Z {
        Poly3Z R(A.size());
        for (size_t i = 0; i < A.size(); ++i) {
            R[i].resize(A[i].size());
            for (size_t u = 0; u < A[i].size(); ++u) R[i][u] = sc * A[i][u];
        }
        return R;
    };
    auto p4_to_X_p3 = [&](const Poly4Z& P, int max_eX) -> std::vector<Poly3Z> {
        int max_ev = 0, max_eU = 0;
        for (const auto& kv : P) {
            require(std::get<0>(kv.first) <= max_eX, "eX > max_eX in p4_to_X_p3");
            max_ev = std::max(max_ev, std::get<1>(kv.first));
            max_eU = std::max(max_eU, std::get<2>(kv.first));
        }
        std::vector<Poly3Z> out(static_cast<size_t>(max_eX + 1),
                                Poly3Z(static_cast<size_t>(max_ev + 1),
                                       std::vector<PolyZ>(static_cast<size_t>(max_eU + 1), PolyZ())));
        for (const auto& kv : P)
            out[std::get<0>(kv.first)][std::get<1>(kv.first)][std::get<2>(kv.first)] = kv.second;
        return out;
    };

    // --- Check 2: s11_red * X_tilde + d_X * s10_red in (Q_U, P_V) AND tilde_s11(V, U_+, z) != 0 ---
    Poly3Z X_p3 = ruv_to_p3(X_tilde);
    Poly3Z E2_p3 = p3_add(p3_mul(ruv_to_p3(s11_red), X_p3), p3_scale_z(d_X, ruv_to_p3(s10_red)));
    require(ruv_is_zero(pseudo_div_mod_PV(reduce_U_mod_QU(std::move(E2_p3)))),
            "Check 2 failed: s11_red * X_tilde + d_X * s10_red != 0 mod (Q_U, P_V)");
    RuvPoly tilde_s11 = strip_z_power_ruv(s11_red);
    require(eval_ruv_series_nonzero(tilde_s11),
            "Check 2 failed: subresultant leading coeff tilde_s11(V(z), U_+(z), z) vanished mod z^23");

    // --- Check 3a: d_Y * M0_tilde - d_X * Y_tilde * M1_tilde in (Q_U, P_V) AND M1_int(X, V, U_+, z) != 0 ---
    std::vector<Poly3Z> M0_slices = p4_to_X_p3(M0_int, 3);
    std::vector<Poly3Z> M1_slices = p4_to_X_p3(M1_int, 2);
    std::vector<Poly3Z> X_pows(4);
    std::vector<PolyZ> dX_pows(4);
    X_pows[0] = {{PolyZ({BigInt(1)})}};
    dX_pows[0] = PolyZ({BigInt(1)});
    for (int i = 1; i <= 3; ++i) {
        X_pows[i] = p3_mul(X_pows[i - 1], X_p3);
        dX_pows[i] = dX_pows[i - 1] * d_X;
    }
    Poly3Z M0_tilde_p3 = {{PolyZ()}}, M1_tilde_p3 = {{PolyZ()}};
    for (int i = 0; i <= 3; ++i)
        M0_tilde_p3 = p3_add(M0_tilde_p3, p3_scale_z(dX_pows[3 - i], p3_mul(M0_slices[i], X_pows[i])));
    for (int i = 0; i <= 2; ++i)
        M1_tilde_p3 = p3_add(M1_tilde_p3, p3_scale_z(dX_pows[2 - i], p3_mul(M1_slices[i], X_pows[i])));

    Poly3Z Y_p3 = ruv_to_p3(Y_tilde);
    Poly3Z E3a_p3 = p3_sub(p3_scale_z(d_Y, M0_tilde_p3), p3_scale_z(d_X, p3_mul(Y_p3, M1_tilde_p3)));
    require(ruv_is_zero(pseudo_div_mod_PV(reduce_U_mod_QU(std::move(E3a_p3)))),
            "Check 3a failed: d_Y * M0_tilde - d_X * Y_tilde * M1_tilde != 0 mod (Q_U, P_V)");
    auto m1_at = eval_p4_series(M1_int, X_ser, V_ser, N_SER);
    require(!m1_at[1].is_zero(), "Check 3a failed: [z^1] M1_int(X(z), V(z), U_+(z), z) == 0");

    // --- Check 3b: sum_{j=0}^6 (a_j(z) + U b_j(z)) * Y_tilde^j * d_Y^{6-j} in (Q_U, P_V) ---
    std::vector<Poly3Z> Y_pows(7);
    std::vector<PolyZ> dY_pows(7);
    Y_pows[0] = {{PolyZ({BigInt(1)})}};
    dY_pows[0] = PolyZ({BigInt(1)});
    for (int j = 1; j <= 6; ++j) {
        Y_pows[j] = p3_mul(Y_pows[j - 1], Y_p3);
        dY_pows[j] = dY_pows[j - 1] * d_Y;
    }
    Poly3Z E3b_p3 = {{PolyZ()}};
    for (int j = 0; j <= 6; ++j) {
        Poly3Z c_rk = {{a_rk[j], b_rk[j]}};
        E3b_p3 = p3_add(E3b_p3, p3_scale_z(dY_pows[6 - j], p3_mul(c_rk, Y_pows[j])));
    }
    require(ruv_is_zero(pseudo_div_mod_PV(reduce_U_mod_QU(std::move(E3b_p3)))),
            "Check 3b failed: homogenized R_K(Y_tilde / d_Y, U, z) != 0 mod (Q_U, P_V)");
}

} // namespace

int main(int argc, char** argv) {
    if (argc != 2) {
        fail("usage: sw1324_checker <certificate.cert>");
    }

    StrictTokenReader reader(argv[1]);

    std::string magic = reader.require_token(32);
    require(magic == "SW1324_CERT_V1", "bad magic header '" + magic + "'");

    int maxLv = static_cast<int>(reader.next_i64(1, 2));
    int k = static_cast<int>(reader.next_i64(1, 12));
    int64_t numStates = reader.next_i64(1, 500000);

    int64_t px_i = reader.next_i64(), qx_i = reader.next_i64();
    int64_t py1_i = reader.next_i64(), qy1_i = reader.next_i64();
    int64_t py2_i = reader.next_i64(), qy2_i = reader.next_i64();
    require(0 < px_i && px_i <= qx_i, "invalid x = px/qx");
    require(0 < py1_i && py1_i <= qy1_i, "invalid y1 = py1/qy1");
    require(0 < py2_i && py2_i <= qy2_i, "invalid y2 = py2/qy2");
    if (maxLv == 1) {
        require(py1_i == py2_i && qy1_i == qy2_i, "maxLv=1 requires y1 == y2");
    }

    BigInt px(px_i), qx(qx_i), py1(py1_i), qy1(qy1_i), py2(py2_i), qy2(qy2_i);
    BigInt lamNum = BigInt::next_bigint(reader);
    BigInt lamDen = BigInt::next_bigint(reader);
    BigInt minKap = BigInt::next_bigint(reader);
    BigInt maxKap = BigInt::next_bigint(reader);
    BigInt z0Num = BigInt::next_bigint(reader);
    BigInt z0Den = BigInt::next_bigint(reader);

    require(lamNum.sign() > 0 && lamDen.sign() > 0, "lamNum, lamDen must be > 0");
    require(minKap.sign() > 0 && minKap <= maxKap, "require 0 < minKap <= maxKap");
    require(z0Num.sign() > 0 && z0Num < z0Den, "require 0 < z0Num < z0Den");
    require(px * z0Num < qx * z0Den, "require z0 < 1/x");

    // ------------------------------------------------------------------------
    // Step 1: Parse & validate all automaton states + exact CW inequalities
    // ------------------------------------------------------------------------
    std::vector<RawState> states(static_cast<size_t>(numStates));
    std::vector<BigInt> kaps(static_cast<size_t>(numStates));
    std::map<RawState, int64_t> state_id;

    for (int64_t i = 0; i < numStates; ++i) {
        RawState st{};
        st.s1 = static_cast<int>(reader.next_i64(0, 2));
        st.s2 = static_cast<int>(reader.next_i64(0, 2));
        st.bp = static_cast<int>(reader.next_i64(0, maxLv));
        st.rp = static_cast<int>(reader.next_i64(0, maxLv));
        require(st.s1 <= st.s2, "invalid threat state (s1, s2)");
        st.uWin.resize(static_cast<size_t>(k));
        st.lWin.resize(static_cast<size_t>(k));
        for (int j = 0; j < k; ++j) st.uWin[j] = static_cast<int>(reader.next_i64(0, maxLv));
        for (int j = 0; j < k; ++j) st.lWin[j] = static_cast<int>(reader.next_i64(0, maxLv));
        require(is_valid_window(maxLv, k, st.uWin, true), "invalid 12-free Blue window");
        require(is_valid_window(maxLv, k, st.lWin, false), "invalid 21-free Red window");
        require(canon_state(maxLv, st.s1, st.s2, st.bp, st.rp, st.uWin, st.lWin) == st,
                "non-canonical state in certificate");

        BigInt kap = BigInt::next_bigint(reader);
        require(minKap <= kap && kap <= maxKap, "kap out of [minKap, maxKap]");
        auto [_, inserted] = state_id.emplace(st, i);
        require(inserted, "duplicate state in certificate");
        states[static_cast<size_t>(i)] = std::move(st);
        kaps[static_cast<size_t>(i)] = std::move(kap);
    }

    // Verify 100% initial window coverage
    auto all_b_wins = enum_valid_windows(maxLv, k, true);
    auto all_r_wins = enum_valid_windows(maxLv, k, false);
    for (const auto& uw : all_b_wins) {
        for (const auto& lw : all_r_wins) {
            RawState init_st = canon_state(maxLv, 2, 2, 0, 0, uw, lw);
            require(state_id.find(init_st) != state_id.end(), "missing initial window pair state");
        }
    }

    // Verify 100% transition closure & exact BigInt Collatz-Wielandt inequality
    BigInt Dw = px * py1 * qy1 * py2;
    int64_t total_edges = 0;
    for (int64_t i = 0; i < numStates; ++i) {
        const RawState& st = states[static_cast<size_t>(i)];
        int u1 = st.uWin[0];
        int uk = st.uWin.back();
        int bs1 = (u1 == 0) ? st.s2 : 0;
        int bs2 = (u1 == 0) ? 2 : ((u1 == 1) ? st.s2 : 0);
        std::vector<int> u_tail(st.uWin.begin() + 1, st.uWin.end());

        BigInt bMax(0);
        for (int un = 0; un <= maxLv; ++un) {
            if (uk == 1 && un == 2) continue;
            auto uw2 = u_tail;
            uw2.push_back(un);
            RawState nxt = canon_state(maxLv, bs1, bs2, u1, st.rp, uw2, st.lWin);
            auto it = state_id.find(nxt);
            require(it != state_id.end(), "missing Blue transition child state");
            ++total_edges;
            const BigInt& child_kap = kaps[static_cast<size_t>(it->second)];
            if (child_kap > bMax) bMax = child_kap;
        }
        BigInt bTerm = wt_scaled_num_big(px, qx, py1, qy1, py2, qy2, blue_wt_type(st.bp, u1)) * bMax;

        int l1 = st.lWin[0];
        BigInt rTerm(0);
        if (red_allowed(maxLv, st.s1, l1)) {
            int lk = st.lWin.back();
            int rs1 = (l1 == 0) ? std::min(2, st.s1 + 1) : st.s1;
            int rs2 = (l1 == 0) ? std::min(2, st.s2 + 1) : st.s2;
            std::vector<int> l_tail(st.lWin.begin() + 1, st.lWin.end());

            BigInt rMax(0);
            for (int ln = 0; ln <= maxLv; ++ln) {
                if (lk == 2 && ln == 1) continue;
                auto lw2 = l_tail;
                lw2.push_back(ln);
                RawState nxt = canon_state(maxLv, rs1, rs2, st.bp, l1, st.uWin, lw2);
                auto it = state_id.find(nxt);
                require(it != state_id.end(), "missing Red transition child state");
                ++total_edges;
                const BigInt& child_kap = kaps[static_cast<size_t>(it->second)];
                if (child_kap > rMax) rMax = child_kap;
            }
            rTerm = wt_scaled_num_big(px, qx, py1, qy1, py2, qy2, red_wt_type(st.rp, l1)) * rMax;
        }

        BigInt lhs = lamDen * (bTerm + rTerm);
        BigInt rhs = lamNum * Dw * kaps[static_cast<size_t>(i)];
        require(lhs <= rhs, "Collatz-Wielandt inequality violated at state index " + std::to_string(i));
    }

    // ------------------------------------------------------------------------
    // Step 2: Verify Domino Generating-Function Singularity Lower Bound z0 < rho
    // ------------------------------------------------------------------------
    std::string dom_tag = reader.require_token(64);
    if (maxLv == 1) {
        require(dom_tag == "DOMINO_TRACK1_CUBIC_V1", "expected DOMINO_TRACK1_CUBIC_V1");
        BigInt ix = px, jx = qx, iy = py1, jy = qy1, iz = z0Num, jz = z0Den;
        BigInt c0 = BigInt(-4) * jx * jx * jx * jy * jy;
        BigInt c1 = (BigInt(12) * ix * jy - BigInt(9) * jx * iy + BigInt(24) * jx * jy) * jx * jx * jy;
        BigInt c2 = (BigInt(-12) * ix * ix * jy + BigInt(72) * ix * jx * iy - BigInt(48) * ix * jx * jy +
                     BigInt(36) * jx * jx * iy - BigInt(48) * jx * jx * jy) * jx * jy;
        BigInt c3 = BigInt(4) * ix * ix * ix * jy * jy - BigInt(36) * ix * ix * jx * iy * jy +
                    BigInt(24) * ix * ix * jx * jy * jy + BigInt(108) * ix * jx * jx * iy * iy -
                    BigInt(144) * ix * jx * jx * iy * jy + BigInt(48) * ix * jx * jx * jy * jy -
                    BigInt(36) * jx * jx * jx * iy * jy + BigInt(32) * jx * jx * jx * jy * jy;
        BigInt f0 = c0 * jz * jz * jz;
        BigInt f1 = c1 * iz * jz * jz;
        BigInt f2 = c2 * iz * iz * jz;
        BigInt f3 = c3 * iz * iz * iz;
        require(f0.sign() < 0, "Track 1 cubic Phi(0) >= 0");
        for (int m_int = 0; m_int < 4; ++m_int) {
            BigInt m(m_int), m2(m_int * m_int), m3(m_int * m_int * m_int);
            BigInt g0 = BigInt(64) * f0 + BigInt(16) * f1 * m + BigInt(4) * f2 * m2 + f3 * m3;
            BigInt g1 = BigInt(16) * f1 + BigInt(8) * f2 * m + BigInt(3) * f3 * m2;
            BigInt g2 = BigInt(4) * f2 + BigInt(3) * f3 * m;
            BigInt g3 = f3;
            BigInt h0 = g0 + g1 + g2 + g3;
            BigInt h1 = BigInt(3) * g0 + BigInt(2) * g1 + g2;
            BigInt h2 = BigInt(3) * g0 + g1;
            BigInt h3 = g0;
            require(h0.sign() < 0 && h1.sign() < 0 && h2.sign() < 0 && h3.sign() < 0,
                    "Track 1 cubic quarter positivity check failed at quarter " + std::to_string(m_int));
        }
    } else {
        require(dom_tag == "DOMINO_M2_ALGEBRAIC_V1", "expected DOMINO_M2_ALGEBRAIC_V1");
        require(py2 * qx == px * qy2, "DOMINO_M2_ALGEBRAIC_V1 currently requires y2 == x");

        auto read_poly = [&]() -> PolyZ {
            int64_t len = reader.next_i64(1, 1000);
            std::vector<BigInt> coeffs(static_cast<size_t>(len));
            for (int64_t i = 0; i < len; ++i) coeffs[static_cast<size_t>(i)] = BigInt::next_bigint(reader);
            require(len == 1 || !coeffs.back().is_zero(), "leading zero in certificate polynomial");
            return PolyZ(std::move(coeffs));
        };

        std::vector<PolyZ> a_rk(7), b_rk(7);
        for (int j = 0; j < 7; ++j) {
            a_rk[j] = read_poly();
            require(a_rk[j].deg() <= 23, "deg_z(a_rk[j]) > 23");
        }
        for (int j = 0; j < 7; ++j) {
            b_rk[j] = read_poly();
            require(b_rk[j].deg() <= 24, "deg_z(b_rk[j]) > 24");
        }
        int e0_Phi = static_cast<int>(reader.next_i64(0, 200));
        PolyZ Phi_2 = read_poly();
        require(Phi_2.deg() >= 1, "Phi_2 must have degree >= 1");

        int64_t n_leaves = reader.next_i64(0, 10000);
        std::vector<std::tuple<int, int64_t, int>> phi2_leaves;
        phi2_leaves.reserve(static_cast<size_t>(n_leaves));
        for (int64_t i = 0; i < n_leaves; ++i) {
            int s = static_cast<int>(reader.next_i64(0, 40));
            int64_t m = reader.next_i64(0, (1LL << s) - 1);
            int sg = static_cast<int>(reader.next_i64(-1, 1));
            require(sg == 1 || sg == -1, "invalid VCA leaf sign");
            phi2_leaves.emplace_back(s, m, sg);
        }

        struct BoxSpec {
            std::string type;
            int s, sign; int64_t m;
            BigInt ulo_n, ulo_d, uhi_n, uhi_d;
            BigInt ylo_n, ylo_d, yhi_n, yhi_d;
            int n_series_lb;
        };
        int64_t n_boxes = reader.next_i64(0, 50);
        std::vector<BoxSpec> boxes(static_cast<size_t>(n_boxes));
        for (int64_t i = 0; i < n_boxes; ++i) {
            auto& bx = boxes[static_cast<size_t>(i)];
            bx.type = reader.require_token(64);
            bx.s = static_cast<int>(reader.next_i64(0, 40));
            bx.m = reader.next_i64(0, (1LL << bx.s) - 1);
            bx.sign = static_cast<int>(reader.next_i64(-1, 1));
            require(bx.sign == 1 || bx.sign == -1, "invalid box sign");
            bx.ulo_n = BigInt::next_bigint(reader); bx.ulo_d = BigInt::next_bigint(reader);
            bx.uhi_n = BigInt::next_bigint(reader); bx.uhi_d = BigInt::next_bigint(reader);
            bx.ylo_n = BigInt::next_bigint(reader); bx.ylo_d = BigInt::next_bigint(reader);
            bx.yhi_n = BigInt::next_bigint(reader); bx.yhi_d = BigInt::next_bigint(reader);
            bx.n_series_lb = static_cast<int>(reader.next_i64(0, 22));
        }

        // 2a. Build primitive Q_U(U, z) = q2(z) U^2 + q1(z) U + q0(z) directly from (px, qx, py1, qy1, py2=px, qy2=qx)!
        PolyZ q0({-qx * qx * qy1, px * qx * qy1});
        PolyZ q1({qx * qx * qy1, -qx * qx * qy1, px * qx * qy1 - py1 * px * qx});
        PolyZ q2({BigInt(0), -px * qx * qy1, px * qx * qy1, (py1 - qy1) * px * px});
        BigUint gq(0ULL);
        for (const auto* qp : {&q0, &q1, &q2})
            for (const auto& c : qp->c) if (!c.is_zero()) gq = gq.is_zero() ? c.abs() : BigUint::gcd(gq, c.abs());
        if (gq > BigUint(1ULL)) {
            BigInt gq_int(gq);
            for (auto* qp : {&q0, &q1, &q2})
                for (auto& c : qp->c) require(BigInt::div_exact(c, gq_int, c), "q gcd div");
        }

        // 2b. Verify exact rational causal domino series d_0..d_22 > 0, Q_U(U_+(z), z) == 0 mod z^23,
        //     R_K(D_2(z), U_+(z), z) == 0 mod z^23, and Hensel simple-order condition ord_{z=0} d_Y R_K == 2!
        const int N_SER = 22;
        std::vector<std::vector<BigRat>> A_t_ser;
        auto [d_ser, u_ser] = compute_exact_domino_series_m2(px_i, qx_i, py1_i, qy1_i, N_SER, &A_t_ser);
        for (int n = 0; n <= N_SER; ++n) {
            require(d_ser[n].sign() > 0 && u_ser[n].sign() > 0, "non-positive causal series coeff");
        }
        auto ser_mul = [&](const std::vector<BigRat>& A, const std::vector<BigRat>& B) {
            std::vector<BigRat> R(static_cast<size_t>(N_SER + 1), BigRat(0));
            for (int i = 0; i <= N_SER; ++i) if (!A[i].is_zero())
                for (int j = 0; j <= N_SER - i; ++j) if (!B[j].is_zero())
                    R[i + j] = R[i + j] + A[i] * B[j];
            return R;
        };
        {
            auto poly_to_ser = [&](const PolyZ& p) {
                std::vector<BigRat> s(static_cast<size_t>(N_SER + 1), BigRat(0));
                for (size_t kz = 0; kz < p.c.size() && static_cast<int>(kz) <= N_SER; ++kz)
                    s[kz] = BigRat(p.c[kz]);
                return s;
            };
            auto u2_ser = ser_mul(u_ser, u_ser);
            auto qu_a = ser_mul(poly_to_ser(q2), u2_ser);
            auto qu_b = ser_mul(poly_to_ser(q1), u_ser);
            auto qu_c = poly_to_ser(q0);
            for (int m = 0; m <= N_SER; ++m) {
                require((qu_a[m] + qu_b[m] + qu_c[m]).is_zero(),
                        "Q_U(U_+(z), z) != 0 at z^" + std::to_string(m));
            }
        }
        std::vector<BigRat> rk_eval(static_cast<size_t>(N_SER + 1), BigRat(0));
        std::vector<BigRat> drk_eval(static_cast<size_t>(N_SER + 1), BigRat(0));
        std::vector<BigRat> d_pow(static_cast<size_t>(N_SER + 1), BigRat(0));
        d_pow[0] = BigRat(1);
        for (int j = 0; j <= 6; ++j) {
            std::vector<BigRat> cj(static_cast<size_t>(N_SER + 1), BigRat(0));
            for (size_t k_z = 0; k_z < a_rk[j].c.size() && static_cast<int>(k_z) <= N_SER; ++k_z)
                cj[k_z] = cj[k_z] + BigRat(a_rk[j].c[k_z]);
            for (size_t k_z = 0; k_z < b_rk[j].c.size() && static_cast<int>(k_z) <= N_SER; ++k_z) {
                if (!b_rk[j].c[k_z].is_zero()) {
                    BigRat b_c(b_rk[j].c[k_z]);
                    for (int m = 0; m <= N_SER - static_cast<int>(k_z); ++m)
                        cj[k_z + m] = cj[k_z + m] + b_c * u_ser[m];
                }
            }
            auto term = ser_mul(cj, d_pow);
            for (int m = 0; m <= N_SER; ++m) rk_eval[m] = rk_eval[m] + term[m];
            if (j < 6) d_pow = ser_mul(d_pow, d_ser);
        }
        for (int m = 0; m <= N_SER; ++m) {
            require(rk_eval[m].is_zero(), "R_K(D_2(z), U_+(z), z) != 0 at z^" + std::to_string(m));
        }
        // Check ord_{z=0} d_Y R_K(D_2(z), U_+(z), z) == 2 (Hensel uniqueness!)
        d_pow.assign(static_cast<size_t>(N_SER + 1), BigRat(0));
        d_pow[0] = BigRat(1);
        for (int j = 1; j <= 6; ++j) {
            std::vector<BigRat> cj(static_cast<size_t>(N_SER + 1), BigRat(0));
            for (size_t k_z = 0; k_z < a_rk[j].c.size() && static_cast<int>(k_z) <= N_SER; ++k_z)
                cj[k_z] = cj[k_z] + BigRat(a_rk[j].c[k_z]);
            for (size_t k_z = 0; k_z < b_rk[j].c.size() && static_cast<int>(k_z) <= N_SER; ++k_z) {
                if (!b_rk[j].c[k_z].is_zero()) {
                    BigRat b_c(b_rk[j].c[k_z]);
                    for (int m = 0; m <= N_SER - static_cast<int>(k_z); ++m)
                        cj[k_z + m] = cj[k_z + m] + b_c * u_ser[m];
                }
            }
            auto term = ser_mul(cj, d_pow);
            BigRat jf(j);
            for (int m = 0; m <= N_SER; ++m) drk_eval[m] = drk_eval[m] + jf * term[m];
            if (j < 6) d_pow = ser_mul(d_pow, d_ser);
        }
        require(drk_eval[0].is_zero() && drk_eval[1].is_zero() && !drk_eval[2].is_zero(),
                "Hensel condition failed: ord_{z=0} d_Y R_K != 2");

        // 2b2. Exhaustive brute-force combinatorial domino check (n = 0..8, 61,417 total dominoes; 49,335 at n = 8)
        //      and exact characteristic-0 BigInt subresultant-parameterization elimination of R_K(D_2(z), U_+(z), z) == 0!
        verify_bruteforce_domino_series_m2(px_i, qx_i, py1_i, qy1_i, d_ser, 8);
        verify_characteristic_zero_catalytic_elimination(px_i, qx_i, py1_i, qy1_i,
                                                         q0, q1, q2, a_rk, b_rk,
                                                         d_ser, u_ser, A_t_ser);

        // 2c. Independent Multi-Prime Resultant + Explicit BigInt Hadamard Bound + Signed CRT!
        int max_dz_rk = 0;
        BigUint max_l1_rk(0ULL);
        for (int j = 0; j <= 6; ++j) {
            max_dz_rk = std::max(max_dz_rk, a_rk[j].deg());
            max_dz_rk = std::max(max_dz_rk, b_rk[j].deg());
            BigUint l1 = a_rk[j].l1_norm() + b_rk[j].l1_norm();
            if (l1 > max_l1_rk) max_l1_rk = l1;
        }
        require(!a_rk[6].is_zero() || !b_rk[6].is_zero(), "R_K must have exact degree 6 in Y");
        BigUint l1_q = q0.l1_norm() + q1.l1_norm() + q2.l1_norm();

        // Explicit Hadamard L1 bound on q2(z)^10 * res_Y(R_K, d_Y R_K) = A_res(z) + U B_res(z):
        //   11! = 39916800, each row entry L1 <= 6 * max_l1_rk, 10 U^2 reductions multiply by <= l1_q^10.
        BigUint B_hadamard = BigUint(39916800ULL) * max_l1_rk.mul_u64(6).pow_u32(11) * l1_q.pow_u32(10);
        BigUint target_M = B_hadamard.shl_bits(1) + BigUint(4ULL);
        int deg_res_bound = 11 * max_dz_rk + 10 * std::max(0, q2.deg());

        CrtReconstructor crt_res;
        std::vector<std::vector<uint64_t>> mod_A, mod_B;
        for (uint64_t cand = 2147483647ULL; crt_res.total_modulus() <= target_M; cand -= 2) {
            if (!is_prime_u64(cand)) continue;
            if (qx.mod_u64(cand) == 0 || qy1.mod_u64(cand) == 0) continue;
            std::vector<uint64_t> rA, rB;
            compute_resultant_mod_prime(cand, q0, q1, q2, a_rk, b_rk, deg_res_bound, rA, rB);
            crt_res.add_prime(cand);
            mod_A.push_back(std::move(rA));
            mod_B.push_back(std::move(rB));
        }

        PolyZ A_res = crt_res.finalize_poly_signed(mod_A, static_cast<size_t>(deg_res_bound + 1), B_hadamard);
        PolyZ B_res = crt_res.finalize_poly_signed(mod_B, static_cast<size_t>(deg_res_bound + 1), B_hadamard);

        // 2d. Compute exact Phi_raw(z) = q2 A_res^2 - q1 A_res B_res + q0 B_res^2 in Z[z],
        //     strip z^e0_Phi, and verify characteristic-0 radical divisibility:
        //       tilde_Phi_nz = tilde_G * Phi_2   AND   tilde_G | tilde_Phi_nz'(z)!
        PolyZ Phi_raw = ((q2 * (A_res * A_res)) - (q1 * (A_res * B_res))) + (q0 * (B_res * B_res));
        require(Phi_raw.deg() >= e0_Phi, "Phi_raw degree < e0_Phi");
        for (int i = 0; i < e0_Phi; ++i)
            require(Phi_raw.coeff(static_cast<size_t>(i)).is_zero(), "Phi_raw[i] != 0 below e0_Phi");
        require(!Phi_raw.coeff(static_cast<size_t>(e0_Phi)).is_zero(), "Phi_raw[e0_Phi] == 0");

        PolyZ tilde_Phi_nz(std::vector<BigInt>(Phi_raw.c.begin() + e0_Phi, Phi_raw.c.end()));
        PolyZ tilde_G;
        require(tilde_Phi_nz.div_exact(Phi_2, tilde_G), "Phi_2 does NOT divide Phi_raw / z^e0");
        PolyZ dPhi_quot;
        require(tilde_Phi_nz.deriv().div_exact(tilde_G, dPhi_quot),
                "Characteristic-0 radical check failed: tilde_G does NOT divide (Phi_raw / z^e0)'");

        // 2e. Verify auxiliary non-degeneracy & global branch traps on (0, z0]:
        const BigUint z0_u = z0Num.abs();
        const BigUint z0_d = z0Den.abs();
        PolyZ delta_U = (q1 * q1) - (q2 * q0).scale(BigInt(4));
        require(verify_no_roots_0_z0(delta_U, z0_u, z0_d) == 1, "delta_U <= 0 on (0, z0]");
        require(!q2.is_zero() && q2.coeff(0).is_zero(), "q2(0) != 0");
        PolyZ q2_div_z(std::vector<BigInt>(q2.c.begin() + 1, q2.c.end()));
        require(verify_no_roots_0_z0(q2_div_z, z0_u, z0_d) == -1, "q2(z)/z not < 0 on (0, z0]");

        PolyZ Lead_raw = ((q2 * (a_rk[6] * a_rk[6])) - (q1 * (a_rk[6] * b_rk[6]))) + (q0 * (b_rk[6] * b_rk[6]));
        require(!Lead_raw.is_zero(), "Lead_raw identically zero");
        size_t eL = 0;
        while (eL < Lead_raw.c.size() && Lead_raw.c[eL].is_zero()) ++eL;
        PolyZ Lead_nz(std::vector<BigInt>(Lead_raw.c.begin() + static_cast<ptrdiff_t>(eL), Lead_raw.c.end()));
        (void)verify_no_roots_0_z0(Lead_nz, z0_u, z0_d);

        // Global traps: 1 < U_+(z) < 2 and D_2(z) < 2 on (0, z0]
        PolyZ QU_1 = q2 + q1 + q0;
        require(!QU_1.is_zero() && QU_1.coeff(0).is_zero(), "Q_U(1, 0) != 0");
        PolyZ QU_1_div_z(std::vector<BigInt>(QU_1.c.begin() + 1, QU_1.c.end()));
        PolyZ QU_2 = q2.scale(BigInt(4)) + q1.scale(BigInt(2)) + q0;
        require(verify_no_roots_0_z0(QU_1_div_z, z0_u, z0_d) == -1, "Q_U(1, z) not < 0 on (0, z0]");
        require(verify_no_roots_0_z0(QU_2, z0_u, z0_d) == 1, "Q_U(2, z) not > 0 on (0, z0]");

        PolyZ A_at2, B_at2;
        for (int j = 0; j <= 6; ++j) {
            BigInt p2(1LL << j);
            A_at2 = A_at2 + a_rk[j].scale(p2);
            B_at2 = B_at2 + b_rk[j].scale(p2);
        }
        PolyZ Norm_at2 = ((q2 * (A_at2 * A_at2)) - (q1 * (A_at2 * B_at2))) + (q0 * (B_at2 * B_at2));
        require(!Norm_at2.coeff(0).is_zero(), "R_K(2, U, 0) == 0");
        (void)verify_no_roots_0_z0(Norm_at2, z0_u, z0_d);

        // 2f. Verify exact disjoint dyadic partition of (0, 1] by phi2_leaves U boxes!
        int S_max = 0;
        std::vector<DyadicInterval> all_intervals;
        all_intervals.reserve(phi2_leaves.size() + boxes.size());
        for (auto [s, m, _] : phi2_leaves) {
            S_max = std::max(S_max, s);
            all_intervals.push_back({s, m});
        }
        for (const auto& bx : boxes) {
            S_max = std::max(S_max, bx.s);
            all_intervals.push_back({bx.s, bx.m});
        }
        verify_dyadic_cover_0_1(all_intervals, 40);

        // 2g. Verify every zero-root leaf of Phi_2 via exact Mobius-Pascal coefficient signs!
        int d_phi2 = Phi_2.deg();
        std::vector<BigInt> p0_pows(static_cast<size_t>(d_phi2 + 1), BigInt(1));
        std::vector<BigInt> q0_pows(static_cast<size_t>(d_phi2 + 1), BigInt(1));
        for (int i = 1; i <= d_phi2; ++i) {
            p0_pows[i] = p0_pows[i - 1] * z0Num;
            q0_pows[i] = q0_pows[i - 1] * z0Den;
        }
        std::vector<BigInt> F_phi2_root(static_cast<size_t>(d_phi2 + 1));
        for (int j = 0; j <= d_phi2; ++j)
            F_phi2_root[j] = Phi_2.c[j] * p0_pows[j] * q0_pows[d_phi2 - j];

        std::map<std::pair<int, int64_t>, int> leaf_map;
        for (auto [s, m, sg] : phi2_leaves) leaf_map[{s, m}] = sg;
        std::map<std::pair<int, int64_t>, size_t> box_map;
        for (size_t i = 0; i < boxes.size(); ++i) box_map[{boxes[i].s, boxes[i].m}] = i;

        std::vector<std::tuple<int, int64_t, std::vector<BigInt>>> tree_stack;
        tree_stack.emplace_back(0, 0, F_phi2_root);
        size_t checked_leaves = 0, reached_boxes = 0;
        while (!tree_stack.empty()) {
            auto [s, m, F_sub] = std::move(tree_stack.back());
            tree_stack.pop_back();
            auto it_l = leaf_map.find({s, m});
            if (it_l != leaf_map.end()) {
                int sg = it_l->second;
                BigInt vr(0);
                for (const auto& c : F_sub) vr += c;
                require(vr.sign() == sg, "Phi_2 leaf right-endpoint sign mismatch");
                std::vector<BigInt> H(F_sub.rbegin(), F_sub.rend());
                pascal_shift_plus1_inplace(H);
                for (const auto& c : H) {
                    require(c.is_zero() || c.sign() == sg, "Phi_2 leaf has mixed Mobius-Pascal signs");
                }
                ++checked_leaves;
                continue;
            }
            auto it_b = box_map.find({s, m});
            if (it_b != box_map.end()) {
                ++reached_boxes;
                continue;
            }
            require(s < S_max, "unmatched branch in Phi_2 dyadic partition");
            std::vector<BigInt> F_left(static_cast<size_t>(d_phi2 + 1));
            for (int j = 0; j <= d_phi2; ++j)
                F_left[j] = F_sub[j].shl_bits(static_cast<size_t>(d_phi2 - j));
            std::vector<BigInt> F_right = F_left;
            pascal_shift_plus1_inplace(F_right);
            tree_stack.emplace_back(s + 1, 2LL * m + 1, std::move(F_right));
            tree_stack.emplace_back(s + 1, 2LL * m, std::move(F_left));
        }
        require(checked_leaves == phi2_leaves.size() && reached_boxes == boxes.size(),
                "not all Phi_2 leaves/boxes reached in dyadic tree");

        // 2h. Verify physical-branch exclusion on every isolated crossing box!
        auto build_QU_at_rat = [&](const BigInt& pu, const BigInt& qu) -> PolyZ {
            return q2.scale(pu * pu) + q1.scale(pu * qu) + q0.scale(qu * qu);
        };

        for (const auto& bx : boxes) {
            BigUint q_box = z0_d.shl_bits(static_cast<size_t>(bx.s));
            BigInt a_box = z0Num * BigInt(bx.m);
            BigInt b_box = z0Num * BigInt(bx.m + 1);

            // Verify 1 < u_lo < u_hi < 2 and Q_U(u_lo, z) < 0 < Q_U(u_hi, z) on [a_box, b_box]/q_box
            require(bx.ulo_d.sign() > 0 && bx.uhi_d.sign() > 0, "u_lo/u_hi den <= 0");
            require(bx.ulo_d < bx.ulo_n && bx.ulo_n * bx.uhi_d < bx.uhi_n * bx.ulo_d &&
                    bx.uhi_n < bx.uhi_d.mul_u64(2), "require 1 < u_lo < u_hi < 2");
            verify_strict_sign_on_interval(build_QU_at_rat(bx.ulo_n, bx.ulo_d), a_box, b_box, q_box, -1);
            verify_strict_sign_on_interval(build_QU_at_rat(bx.uhi_n, bx.uhi_d), a_box, b_box, q_box, +1);

            if (bx.type == "conjugate_U_sheet") {
                PolyZ E_lo = A_res.scale(bx.ulo_d) + B_res.scale(bx.ulo_n);
                PolyZ E_hi = A_res.scale(bx.uhi_d) + B_res.scale(bx.uhi_n);
                verify_strict_sign_on_interval(E_lo, a_box, b_box, q_box, bx.sign);
                verify_strict_sign_on_interval(E_hi, a_box, b_box, q_box, bx.sign);
            } else if (bx.type == "unphysical_Y_node") {
                require(bx.ylo_d.sign() > 0 && bx.yhi_n == bx.yhi_d.mul_u64(2) && bx.yhi_d.sign() > 0,
                        "require y_hi == 2 in unphysical_Y_node");
                require(bx.ylo_n < bx.ylo_d.mul_u64(2), "require y_lo < 2");

                // Verify sum_{n=0..n_series_lb} d_n * (a_box / q_box)^n > y_lo_n / y_lo_d!
                BigRat sum_lb(0);
                BigRat a_rat(a_box, q_box);
                BigRat a_pow(1);
                for (int n = 0; n <= bx.n_series_lb; ++n) {
                    sum_lb = sum_lb + d_ser[n] * a_pow;
                    if (n < bx.n_series_lb) a_pow = a_pow * a_rat;
                }
                require(sum_lb.num * bx.ylo_d > bx.ylo_n * BigInt(sum_lb.den),
                        "truncated positive series lower bound failed on unphysical_Y_node box");

                // Verify 2D Mobius-Bernstein d_Y R_K has constant strict sign bx.sign on
                // [a_box/q_box, b_box/q_box] x [y_lo, 2] x [u_lo, u_hi]!
                BigInt p_yl = bx.ylo_n;
                BigInt q_yl = bx.ylo_d;
                BigInt p_yh = q_yl.mul_u64(2);
                PolyZ lin_num({p_yh, p_yl});
                PolyZ lin_den({q_yl, q_yl});
                std::vector<PolyZ> pows_num(6), pows_den(6);
                pows_num[0] = PolyZ({BigInt(1)});
                pows_den[0] = PolyZ({BigInt(1)});
                for (int i = 1; i <= 5; ++i) {
                    pows_num[i] = pows_num[i - 1] * lin_num;
                    pows_den[i] = pows_den[i - 1] * lin_den;
                }
                std::vector<PolyZ> basis_t(6);
                for (int j = 1; j <= 6; ++j) {
                    basis_t[j - 1] = pows_num[j - 1] * pows_den[6 - j];
                    require(basis_t[j - 1].size() == 6, "internal Bernstein basis degree != 5");
                }

                for (int end_idx = 0; end_idx < 2; ++end_idx) {
                    const BigInt& pu = (end_idx == 0) ? bx.ulo_n : bx.uhi_n;
                    const BigInt& qu = (end_idx == 0) ? bx.ulo_d : bx.uhi_d;
                    std::vector<PolyZ> Ck(6, PolyZ());
                    for (int j = 1; j <= 6; ++j) {
                        BigInt j_qu = BigInt(j) * qu;
                        BigInt j_pu = BigInt(j) * pu;
                        PolyZ cz = a_rk[j].scale(j_qu) + b_rk[j].scale(j_pu);
                        for (int k_t = 0; k_t < 6; ++k_t) {
                            Ck[k_t] = Ck[k_t] + cz.scale(basis_t[j - 1].c[k_t]);
                        }
                    }
                    for (int k_t = 0; k_t < 6; ++k_t) {
                        verify_strict_sign_on_interval(Ck[k_t], a_box, b_box, q_box, bx.sign);
                    }
                }
            } else {
                fail("unknown box exclusion type '" + bx.type + "'");
            }
        }
    }

    // Strict EOF check: reject any trailing tokens or embedded NUL bytes!
    reader.require_eof();

    // ------------------------------------------------------------------------
    // Step 3: Exact Reduced Rational Upper Bound & Direction-Safe Ceiling
    // ------------------------------------------------------------------------
    BigUint ub_num = lamNum.abs() * z0Den.abs();
    BigUint ub_den = lamDen.abs() * z0Num.abs();
    BigUint g_ub = BigUint::gcd(ub_num, ub_den);
    require(BigUint::div_exact(ub_num, g_ub, ub_num) && BigUint::div_exact(ub_den, g_ub, ub_den),
            "ub gcd reduction");

    std::cout << "VERIFIED SW1324_CERT_V1 (" << dom_tag << ")"
              << " maxLv=" << maxLv << " k=" << k
              << " states=" << numStates << " edges=" << total_edges
              << " p=" << ub_num.to_str() << " q=" << ub_den.to_str()
              << " L(1324) <= " << certlib::format_ceil_dec(BigInt(ub_num), ub_den, 9)
              << " L(12435) <= " << ceil_dependent_12435(ub_num, ub_den, 9)
              << "\n";
    return 0;
}
