// certlib/bigrat.hpp — Exact reduced rationals, BigInt decimal formatters, and rational log bounds.
// Verifier-only header library: zero floating-point types, zero <cassert>.
#pragma once

#include "certlib/bigint.hpp"
#include "certlib/require.hpp"

#include <cstdint>
#include <string>
#include <utility>

namespace certlib {

struct BigRat {
    BigInt num{0};
    BigUint den{1u};

    BigRat() = default;
    explicit BigRat(int64_t v) : num(v), den(1ULL) {}
    explicit BigRat(BigInt n) : num(std::move(n)), den(1ULL) {}

    BigRat(BigInt n, BigUint d) : num(std::move(n)), den(std::move(d)) {
        normalize();
    }

    BigRat(BigInt n, const BigInt& d) {
        require(!d.is_zero(), "BigRat zero denominator");
        num = (d.sign() < 0) ? -std::move(n) : std::move(n);
        den = d.abs();
        normalize();
    }

    static BigRat from_u64(uint64_t n, uint64_t d = 1) {
        return BigRat(BigInt::from_u64(n), BigUint(d));
    }

    bool is_zero() const { return num.is_zero(); }
    int sign() const { return num.sign(); }

    void normalize() {
        require(!den.is_zero(), "BigRat zero denominator");
        if (num.is_zero()) {
            den = BigUint(1ULL);
            return;
        }
        BigUint g = BigUint::gcd(num.abs(), den);
        if (g > BigUint(1ULL)) {
            BigUint qn, qd;
            require(BigUint::div_exact(num.abs(), g, qn) &&
                    BigUint::div_exact(den, g, qd), "BigRat gcd reduction failed");
            num = BigInt(num.sign(), std::move(qn));
            den = std::move(qd);
        }
    }

    BigRat operator-() const {
        BigRat r;
        r.num = -num;
        r.den = den;
        return r;
    }

    BigRat operator+(const BigRat& rhs) const {
        if (num.is_zero()) return rhs;
        if (rhs.num.is_zero()) return *this;
        return BigRat(num * BigInt(rhs.den) + rhs.num * BigInt(den), den * rhs.den);
    }

    BigRat operator-(const BigRat& rhs) const {
        return *this + (-rhs);
    }

    BigRat operator*(const BigRat& rhs) const {
        if (num.is_zero() || rhs.num.is_zero()) return BigRat();
        return BigRat(num * rhs.num, den * rhs.den);
    }

    BigRat operator/(const BigRat& rhs) const {
        require(!rhs.num.is_zero(), "BigRat division by zero");
        BigInt n = (rhs.num.sign() < 0) ? -(num * BigInt(rhs.den)) : (num * BigInt(rhs.den));
        return BigRat(std::move(n), den * rhs.num.abs());
    }

    int cmp(const BigRat& rhs) const {
        if (num.sign() != rhs.num.sign()) return (num.sign() < rhs.num.sign()) ? -1 : 1;
        if (num.is_zero()) return 0;
        return (num * BigInt(rhs.den)).cmp(rhs.num * BigInt(den));
    }

    bool operator==(const BigRat& rhs) const { return num == rhs.num && den == rhs.den; }
    bool operator!=(const BigRat& rhs) const { return !(*this == rhs); }
    bool operator<(const BigRat& rhs) const { return cmp(rhs) < 0; }
    bool operator<=(const BigRat& rhs) const { return cmp(rhs) <= 0; }
    bool operator>(const BigRat& rhs) const { return cmp(rhs) > 0; }
    bool operator>=(const BigRat& rhs) const { return cmp(rhs) >= 0; }
};

namespace detail {

inline std::string format_scaled_decimal(const BigInt& n_scaled, const BigUint& scale, int digits) {
    auto [whole, frac] = BigUint::divmod(n_scaled.abs(), scale);
    std::string fs = frac.to_str();
    if (static_cast<int>(fs.size()) < digits) {
        fs = std::string(static_cast<size_t>(digits) - fs.size(), '0') + fs;
    }
    std::string prefix = (n_scaled.sign() < 0) ? "-" : "";
    return prefix + whole.to_str() + "." + fs;
}

// Certified enclosure [L, U] of 2 * atanh(u_num / u_den) for 0 <= u_num < u_den using m terms.
inline std::pair<BigRat, BigRat> two_atanh_pos_bracket(const BigUint& u_num, const BigUint& u_den, uint32_t m) {
    require(m >= 1 && u_num < u_den, "two_atanh_pos_bracket requires 0 <= u < 1 and m >= 1");
    if (u_num.is_zero()) return {BigRat(), BigRat()};
    const BigRat u(BigInt(u_num), u_den);
    const BigRat u2 = u * u;
    BigRat pow_u = u;
    BigRat sum(0);
    for (uint32_t j = 0; j < m; ++j) {
        sum = sum + (pow_u / BigRat(static_cast<int64_t>(2 * j + 1)));
        pow_u = pow_u * u2;
    }
    BigRat lo = BigRat(2) * sum;
    // Geometric tail upper bound: 2 * u^(2m+1) / ((2m+1) * (1 - u^2))
    BigRat rem = (BigRat(2) * pow_u) / (BigRat(static_cast<int64_t>(2 * m + 1)) * (BigRat(1) - u2));
    return {lo, lo + rem};
}

} // namespace detail

inline std::string format_floor_dec(const BigInt& num, const BigUint& den, int digits = 9) {
    require(!den.is_zero(), "format_floor_dec division by zero");
    require(digits >= 1 && digits <= 1000, "format_floor_dec digits out of [1, 1000]");
    BigUint scale = BigUint(10ULL).pow_u32(static_cast<uint32_t>(digits));
    BigInt scaled = num * BigInt(scale);
    BigInt d_signed(den);
    BigInt q = BigInt::div_floor(scaled, d_signed);
    require(q * d_signed <= scaled && scaled < (q + BigInt(1)) * d_signed,
            "format_floor_dec 1-ULP postcondition failed");
    return detail::format_scaled_decimal(q, scale, digits);
}

inline std::string format_ceil_dec(const BigInt& num, const BigUint& den, int digits = 9) {
    require(!den.is_zero(), "format_ceil_dec division by zero");
    require(digits >= 1 && digits <= 1000, "format_ceil_dec digits out of [1, 1000]");
    BigUint scale = BigUint(10ULL).pow_u32(static_cast<uint32_t>(digits));
    BigInt scaled = num * BigInt(scale);
    BigInt d_signed(den);
    BigInt q = BigInt::div_ceil(scaled, d_signed);
    require((q - BigInt(1)) * d_signed < scaled && scaled <= q * d_signed,
            "format_ceil_dec 1-ULP postcondition failed");
    return detail::format_scaled_decimal(q, scale, digits);
}

inline std::string format_floor_dec(const BigRat& r, int digits = 9) {
    return format_floor_dec(r.num, r.den, digits);
}

inline std::string format_ceil_dec(const BigRat& r, int digits = 9) {
    return format_ceil_dec(r.num, r.den, digits);
}

// Pure rational zero-float certified enclosure [L, U] of ln(p / q) for p, q > 0 (width < 10^-28 at m=18).
inline std::pair<BigRat, BigRat> ln_rat_bracket(BigUint p, BigUint q, uint32_t m = 18) {
    require(!p.is_zero() && !q.is_zero(), "ln_rat_bracket requires p, q > 0");
    int64_t k = 0;
    while (p.mul_u64(3) < q.mul_u64(2)) {
        p = p.shl_bits(1);
        --k;
    }
    while (p.mul_u64(3) > q.mul_u64(4)) {
        q = q.shl_bits(1);
        ++k;
    }
    // Now p / q in [2/3, 4/3], so |p - q| / (p + q) <= 1/7.
    BigUint sum_pq = p + q;
    BigRat rem_lo, rem_hi;
    if (p >= q) {
        auto [lo, hi] = detail::two_atanh_pos_bracket(p - q, sum_pq, m);
        rem_lo = std::move(lo);
        rem_hi = std::move(hi);
    } else {
        auto [lo, hi] = detail::two_atanh_pos_bracket(q - p, sum_pq, m);
        rem_lo = -hi;
        rem_hi = -lo;
    }
    if (k == 0) return {rem_lo, rem_hi};
    auto [ln2_lo, ln2_hi] = detail::two_atanh_pos_bracket(BigUint(1ULL), BigUint(3ULL), m + 12);
    BigRat k_rat(k);
    if (k > 0) {
        return {k_rat * ln2_lo + rem_lo, k_rat * ln2_hi + rem_hi};
    }
    return {k_rat * ln2_hi + rem_lo, k_rat * ln2_lo + rem_hi};
}

} // namespace certlib
