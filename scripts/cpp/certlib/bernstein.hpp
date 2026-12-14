// certlib/bernstein.hpp — Exact Mobius-Pascal / Descartes VCA root isolation and dyadic cover check.
// Verifier-only header library: zero floating-point types, zero <cassert>.
#pragma once

#include "certlib/bigint.hpp"
#include "certlib/poly.hpp"
#include "certlib/require.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <utility>
#include <vector>

namespace certlib {

inline void pascal_shift_plus1_inplace(std::vector<BigInt>& g) {
    if (g.size() <= 1) return;
    const size_t d = g.size() - 1;
    for (size_t step = 0; step < d; ++step) {
        for (size_t j = d; j > step; --j) {
            g[j - 1] += g[j];
        }
    }
}

inline int sign_variations(const std::vector<BigInt>& seq) {
    int prev = 0;
    int changes = 0;
    for (const auto& c : seq) {
        if (!c.is_zero()) {
            if (prev != 0 && c.sign() != prev) ++changes;
            prev = c.sign();
        }
    }
    return changes;
}

// Computes exact coefficients of Q(t) = q_den^d (1+t)^d P((a_num + b_num*t) / (q_den*(1+t)))
// for 0 <= a_num < b_num and q_den > 0. Zero sign variations => zero roots on (a_num/q_den, b_num/q_den).
inline std::vector<BigInt> mobius_taylor_on_interval(const PolyZ& poly,
                                                     const BigInt& a_num,
                                                     const BigInt& b_num,
                                                     const BigUint& q_den) {
    require(!poly.is_zero(), "zero polynomial in mobius_taylor_on_interval");
    require(a_num.sign() >= 0 && a_num < b_num && !q_den.is_zero(),
            "invalid interval in mobius_taylor_on_interval");
    const size_t d = poly.size() - 1;
    if (d == 0) return {poly.c[0]};

    BigInt dp = b_num - a_num;
    PolyZ lin({a_num, dp});
    std::vector<PolyZ> lin_pows(d + 1);
    lin_pows[0] = PolyZ({BigInt(1)});
    for (size_t k = 1; k <= d; ++k) lin_pows[k] = lin_pows[k - 1] * lin;

    std::vector<BigInt> q_pows(d + 1, BigInt(1));
    BigInt q_int(q_den);
    for (size_t k = 1; k <= d; ++k) q_pows[k] = q_pows[k - 1] * q_int;

    std::vector<BigInt> f_root(d + 1, BigInt(0));
    for (size_t k = 0; k <= d; ++k) {
        if (!poly.c[k].is_zero()) {
            BigInt fac = poly.c[k] * q_pows[d - k];
            for (size_t j = 0; j < lin_pows[k].c.size(); ++j) {
                f_root[j] += fac * lin_pows[k].c[j];
            }
        }
    }
    std::vector<BigInt> h(f_root.rbegin(), f_root.rend());
    pascal_shift_plus1_inplace(h);
    return h;
}

// Automatic dyadic VCA check that P(z) != 0 and has constant strict sign (+/-1) on (0, z0_num / z0_den].
inline int verify_no_roots_0_z0(const PolyZ& poly,
                                const BigUint& z0_num,
                                const BigUint& z0_den,
                                int max_depth = 30) {
    require(!poly.is_zero(), "zero polynomial in verify_no_roots_0_z0");
    require(!z0_num.is_zero() && !z0_den.is_zero(), "z0 must be strictly positive");
    const size_t d = poly.size() - 1;
    if (d == 0) return poly.c[0].sign();

    std::vector<BigInt> p_pows(d + 1, BigInt(1));
    std::vector<BigInt> q_pows(d + 1, BigInt(1));
    BigInt p_int(z0_num), q_int(z0_den);
    for (size_t i = 1; i <= d; ++i) {
        p_pows[i] = p_pows[i - 1] * p_int;
        q_pows[i] = q_pows[i - 1] * q_int;
    }
    std::vector<BigInt> f_root(d + 1);
    for (size_t j = 0; j <= d; ++j) f_root[j] = poly.c[j] * p_pows[j] * q_pows[d - j];

    int global_sgn = 0;
    std::vector<std::pair<int, std::vector<BigInt>>> stack;
    stack.emplace_back(0, std::move(f_root));
    while (!stack.empty()) {
        auto [depth, f_sub] = std::move(stack.back());
        stack.pop_back();
        require(depth <= max_depth, "verify_no_roots_0_z0 exceeded max bisection depth");
        BigInt vr(0);
        for (const auto& c : f_sub) vr += c;
        require(!vr.is_zero(), "root hit at dyadic endpoint in verify_no_roots_0_z0");
        if (global_sgn == 0) global_sgn = vr.sign();
        require(vr.sign() == global_sgn, "sign changed across (0, z0]");

        std::vector<BigInt> h(f_sub.rbegin(), f_sub.rend());
        pascal_shift_plus1_inplace(h);
        if (sign_variations(h) == 0) continue;

        std::vector<BigInt> f_left(d + 1);
        for (size_t j = 0; j <= d; ++j) f_left[j] = f_sub[j].shl_bits(d - j);
        std::vector<BigInt> f_right = f_left;
        pascal_shift_plus1_inplace(f_right);
        stack.emplace_back(depth + 1, std::move(f_right));
        stack.emplace_back(depth + 1, std::move(f_left));
    }
    return global_sgn;
}

// Verify P(z) != 0 and has strict sign expected_sgn everywhere on [a_num / q_common, b_num / q_common].
inline void verify_strict_sign_on_interval(const PolyZ& poly,
                                           const BigInt& a_num,
                                           const BigInt& b_num,
                                           const BigUint& q_common,
                                           int expected_sgn,
                                           int max_depth = 30) {
    require(expected_sgn == 1 || expected_sgn == -1, "invalid expected_sgn");
    require(a_num.sign() >= 0 && a_num < b_num && !q_common.is_zero(), "invalid interval");
    require(!poly.is_zero(), "zero polynomial in verify_strict_sign_on_interval");
    require(poly.eval_rat_sign(a_num, q_common) == expected_sgn, "left endpoint wrong sign");
    require(poly.eval_rat_sign(b_num, q_common) == expected_sgn, "right endpoint wrong sign");
    const size_t d = poly.size() - 1;
    if (d == 0) return;

    BigInt dp = b_num - a_num;
    PolyZ lin({a_num, dp});
    std::vector<PolyZ> lin_pows(d + 1);
    lin_pows[0] = PolyZ({BigInt(1)});
    for (size_t k = 1; k <= d; ++k) lin_pows[k] = lin_pows[k - 1] * lin;

    std::vector<BigInt> q_pows(d + 1, BigInt(1));
    BigInt q_int(q_common);
    for (size_t k = 1; k <= d; ++k) q_pows[k] = q_pows[k - 1] * q_int;

    std::vector<BigInt> f_root(d + 1, BigInt(0));
    for (size_t k = 0; k <= d; ++k) {
        if (!poly.c[k].is_zero()) {
            BigInt fac = poly.c[k] * q_pows[d - k];
            for (size_t j = 0; j < lin_pows[k].c.size(); ++j) {
                f_root[j] += fac * lin_pows[k].c[j];
            }
        }
    }

    std::vector<std::pair<int, std::vector<BigInt>>> stack;
    stack.emplace_back(0, std::move(f_root));
    while (!stack.empty()) {
        auto [depth, f_sub] = std::move(stack.back());
        stack.pop_back();
        require(depth <= max_depth, "verify_strict_sign_on_interval exceeded max depth");
        BigInt vr(0);
        for (const auto& c : f_sub) vr += c;
        require(vr.sign() == expected_sgn, "midpoint sign mismatch on interval");

        std::vector<BigInt> h(f_sub.rbegin(), f_sub.rend());
        pascal_shift_plus1_inplace(h);
        if (sign_variations(h) == 0) continue;

        std::vector<BigInt> f_left(d + 1);
        for (size_t j = 0; j <= d; ++j) f_left[j] = f_sub[j].shl_bits(d - j);
        std::vector<BigInt> f_right = f_left;
        pascal_shift_plus1_inplace(f_right);
        stack.emplace_back(depth + 1, std::move(f_right));
        stack.emplace_back(depth + 1, std::move(f_left));
    }
}

struct DyadicInterval {
    int s = 0;
    int64_t m = 0;
};

inline void verify_dyadic_cover_0_1(const std::vector<DyadicInterval>& intervals, int max_s = 40) {
    require(!intervals.empty(), "empty dyadic interval list");
    require(max_s >= 0 && max_s <= 60, "invalid max_s in verify_dyadic_cover_0_1");
    int s_max = 0;
    for (const auto& iv : intervals) {
        require(iv.s >= 0 && iv.s <= max_s, "dyadic depth out of range");
        require(iv.m >= 0 && iv.m < (1LL << iv.s), "dyadic index m out of [0, 2^s)");
        s_max = std::max(s_max, iv.s);
    }
    std::vector<std::pair<int64_t, int64_t>> segs;
    segs.reserve(intervals.size());
    for (const auto& iv : intervals) {
        int64_t sh = 1LL << (s_max - iv.s);
        segs.emplace_back(iv.m * sh, (iv.m + 1) * sh);
    }
    std::sort(segs.begin(), segs.end());
    require(segs.front().first == 0 && segs.back().second == (1LL << s_max),
            "dyadic intervals do not span [0, 1]");
    for (size_t i = 0; i + 1 < segs.size(); ++i) {
        require(segs[i].second == segs[i + 1].first,
                "dyadic intervals overlap or leave a gap");
    }
}

} // namespace certlib
