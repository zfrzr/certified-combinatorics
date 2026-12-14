// certlib/bigint.hpp — Arbitrary-precision base-2^64 BigUint and signed BigInt.
// Verifier-only header library: zero floating-point types, zero <cassert>.
#pragma once

#include "certlib/checked_int.hpp"
#include "certlib/io_strict.hpp"
#include "certlib/require.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <vector>

namespace certlib {

class BigUint {
public:
    static constexpr uint64_t DEC_CHUNK_BASE = 10000000000000000000ULL; // 10^19 < 2^64
    static constexpr size_t DEC_CHUNK_DIGITS = 19;

    BigUint() = default;
    template <typename U,
              std::enable_if_t<std::is_same_v<U, u128> ||
                                   (std::is_integral_v<U> && std::is_unsigned_v<U> && !std::is_same_v<U, bool>),
                               int> = 0>
    explicit BigUint(U v) {
        u128 x = static_cast<u128>(v);
        uint64_t lo = static_cast<uint64_t>(x), hi = static_cast<uint64_t>(x >> 64);
        if (hi != 0) { limbs_.push_back(lo); limbs_.push_back(hi); }
        else if (lo != 0) { limbs_.push_back(lo); }
    }

    static BigUint from_u64(uint64_t v) { return BigUint(v); }
    static BigUint from_u128(u128 v) { return BigUint(v); }

    static BigUint parse_strict(std::string_view s) {
        require(!s.empty(), "empty BigUint string");
        require(!(s.size() > 1 && s[0] == '0'), "leading zero in BigUint string");
        for (char c : s) require(c >= '0' && c <= '9', "non-digit character in BigUint string");
        if (s.size() == 1 && s[0] == '0') return BigUint();
        auto parse_blk = [](std::string_view blk) -> uint64_t {
            uint64_t v = 0;
            for (char c : blk) v = v * 10ULL + static_cast<uint64_t>(c - '0');
            return v;
        };
        size_t first_len = s.size() % DEC_CHUNK_DIGITS;
        if (first_len == 0) first_len = DEC_CHUNK_DIGITS;
        BigUint res(parse_blk(s.substr(0, first_len)));
        for (size_t pos = first_len; pos < s.size(); pos += DEC_CHUNK_DIGITS) {
            res.mul_u64_inplace(DEC_CHUNK_BASE);
            res.add_u64_inplace(parse_blk(s.substr(pos, DEC_CHUNK_DIGITS)));
        }
        return res;
    }

    bool is_zero() const { return limbs_.empty(); }
    size_t num_limbs() const { return limbs_.size(); }
    const std::vector<uint64_t>& limbs() const { return limbs_; }

    size_t bit_len() const {
        if (limbs_.empty()) return 0;
        return (limbs_.size() - 1) * 64 + static_cast<size_t>(64 - __builtin_clzll(limbs_.back()));
    }
    size_t ctz() const {
        require(!limbs_.empty(), "BigUint::ctz on zero");
        for (size_t i = 0; i < limbs_.size(); ++i)
            if (limbs_[i] != 0) return i * 64 + static_cast<size_t>(__builtin_ctzll(limbs_[i]));
        return 0;
    }
    bool test_bit(size_t bit) const {
        size_t wi = bit >> 6;
        return (wi < limbs_.size()) && (((limbs_[wi] >> (bit & 63)) & 1ULL) != 0);
    }

    int cmp(const BigUint& rhs) const {
        if (limbs_.size() != rhs.limbs_.size()) return (limbs_.size() < rhs.limbs_.size()) ? -1 : 1;
        for (size_t k = limbs_.size(); k > 0; --k)
            if (limbs_[k - 1] != rhs.limbs_[k - 1]) return (limbs_[k - 1] < rhs.limbs_[k - 1]) ? -1 : 1;
        return 0;
    }
    bool operator==(const BigUint& rhs) const { return cmp(rhs) == 0; }
    bool operator!=(const BigUint& rhs) const { return cmp(rhs) != 0; }
    bool operator<(const BigUint& rhs) const { return cmp(rhs) < 0; }
    bool operator<=(const BigUint& rhs) const { return cmp(rhs) <= 0; }
    bool operator>(const BigUint& rhs) const { return cmp(rhs) > 0; }
    bool operator>=(const BigUint& rhs) const { return cmp(rhs) >= 0; }

    void add_u64_inplace(uint64_t v) {
        if (v == 0) return;
        if (limbs_.empty()) { limbs_.push_back(v); return; }
        uint64_t carry = v;
        for (size_t i = 0; i < limbs_.size() && carry != 0; ++i) {
            u128 s = static_cast<u128>(limbs_[i]) + carry;
            limbs_[i] = static_cast<uint64_t>(s);
            carry = static_cast<uint64_t>(s >> 64);
        }
        if (carry != 0) limbs_.push_back(carry);
    }
    BigUint add_u64(uint64_t v) const { BigUint r = *this; r.add_u64_inplace(v); return r; }

    void mul_u64_inplace(uint64_t m) {
        if (limbs_.empty() || m == 0) { limbs_.clear(); return; }
        if (m == 1) return;
        uint64_t carry = 0;
        for (uint64_t& w : limbs_) {
            u128 p = static_cast<u128>(w) * m + carry;
            w = static_cast<uint64_t>(p);
            carry = static_cast<uint64_t>(p >> 64);
        }
        if (carry != 0) limbs_.push_back(carry);
    }
    BigUint mul_u64(uint64_t m) const { BigUint r = *this; r.mul_u64_inplace(m); return r; }

    BigUint operator+(const BigUint& rhs) const {
        if (limbs_.empty()) return rhs;
        if (rhs.limbs_.empty()) return *this;
        size_t n = std::max(limbs_.size(), rhs.limbs_.size());
        BigUint res;
        res.limbs_.resize(n, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            u128 s = static_cast<u128>(carry) + (i < limbs_.size() ? limbs_[i] : 0ULL) +
                     (i < rhs.limbs_.size() ? rhs.limbs_[i] : 0ULL);
            res.limbs_[i] = static_cast<uint64_t>(s);
            carry = static_cast<uint64_t>(s >> 64);
        }
        if (carry != 0) res.limbs_.push_back(carry);
        return res;
    }
    BigUint& operator+=(const BigUint& rhs) { *this = *this + rhs; return *this; }

    BigUint operator-(const BigUint& rhs) const {
        require(*this >= rhs, "BigUint subtraction underflow");
        if (rhs.limbs_.empty()) return *this;
        BigUint res;
        res.limbs_.resize(limbs_.size(), 0);
        uint64_t borrow = 0;
        for (size_t i = 0; i < limbs_.size(); ++i) {
            u128 sub = static_cast<u128>(i < rhs.limbs_.size() ? rhs.limbs_[i] : 0ULL) + borrow;
            if (limbs_[i] < sub) {
                res.limbs_[i] = static_cast<uint64_t>((static_cast<u128>(1) << 64) + limbs_[i] - sub);
                borrow = 1;
            } else {
                res.limbs_[i] = static_cast<uint64_t>(limbs_[i] - sub);
                borrow = 0;
            }
        }
        require(borrow == 0, "BigUint subtraction internal borrow");
        res.trim();
        return res;
    }
    BigUint& operator-=(const BigUint& rhs) { *this = *this - rhs; return *this; }

    BigUint operator*(const BigUint& rhs) const {
        if (limbs_.empty() || rhs.limbs_.empty()) return BigUint();
        BigUint res;
        res.limbs_.assign(limbs_.size() + rhs.limbs_.size(), 0);
        for (size_t i = 0; i < limbs_.size(); ++i) {
            uint64_t ai = limbs_[i];
            if (ai == 0) continue;
            uint64_t carry = 0;
            for (size_t j = 0; j < rhs.limbs_.size(); ++j) {
                u128 cur = static_cast<u128>(res.limbs_[i + j]) + static_cast<u128>(ai) * rhs.limbs_[j] + carry;
                res.limbs_[i + j] = static_cast<uint64_t>(cur);
                carry = static_cast<uint64_t>(cur >> 64);
            }
            res.limbs_[i + rhs.limbs_.size()] = carry;
        }
        res.trim();
        return res;
    }
    BigUint& operator*=(const BigUint& rhs) { *this = *this * rhs; return *this; }

    BigUint shl_bits(size_t k) const {
        if (limbs_.empty()) return BigUint();
        if (k == 0) return *this;
        size_t wsh = k >> 6;
        uint32_t bsh = static_cast<uint32_t>(k & 63);
        BigUint res;
        res.limbs_.assign(wsh + limbs_.size() + (bsh ? 1 : 0), 0);
        if (bsh == 0) {
            std::copy(limbs_.begin(), limbs_.end(), res.limbs_.begin() + static_cast<ptrdiff_t>(wsh));
        } else {
            uint64_t carry = 0;
            for (size_t i = 0; i < limbs_.size(); ++i) {
                res.limbs_[wsh + i] = (limbs_[i] << bsh) | carry;
                carry = limbs_[i] >> (64u - bsh);
            }
            res.limbs_[wsh + limbs_.size()] = carry;
        }
        res.trim();
        return res;
    }

    BigUint shr_bits(size_t k) const {
        if (limbs_.empty()) return BigUint();
        if (k == 0) return *this;
        size_t wsh = k >> 6;
        if (wsh >= limbs_.size()) return BigUint();
        uint32_t bsh = static_cast<uint32_t>(k & 63);
        size_t out_n = limbs_.size() - wsh;
        BigUint res;
        res.limbs_.resize(out_n, 0);
        if (bsh == 0) {
            std::copy(limbs_.begin() + static_cast<ptrdiff_t>(wsh), limbs_.end(), res.limbs_.begin());
        } else {
            for (size_t i = 0; i < out_n; ++i) {
                uint64_t lo = limbs_[wsh + i] >> bsh;
                uint64_t hi = (wsh + i + 1 < limbs_.size()) ? (limbs_[wsh + i + 1] << (64u - bsh)) : 0ULL;
                res.limbs_[i] = lo | hi;
            }
        }
        res.trim();
        return res;
    }

    std::pair<BigUint, uint64_t> divmod_u64(uint64_t d) const {
        require(d != 0, "BigUint::divmod_u64 division by zero");
        if (limbs_.empty()) return {BigUint(), 0};
        BigUint q;
        q.limbs_.resize(limbs_.size(), 0);
        u128 rem = 0;
        for (size_t k = limbs_.size(); k > 0; --k) {
            u128 cur = (rem << 64) | limbs_[k - 1];
            q.limbs_[k - 1] = static_cast<uint64_t>(cur / d);
            rem = cur % d;
        }
        q.trim();
        return {q, static_cast<uint64_t>(rem)};
    }

    uint64_t mod_u64(uint64_t d) const {
        require(d != 0, "BigUint::mod_u64 modulo by zero");
        u128 rem = 0;
        for (size_t k = limbs_.size(); k > 0; --k) rem = ((rem << 64) | limbs_[k - 1]) % d;
        return static_cast<uint64_t>(rem);
    }

    // Knuth Algorithm D in base 2^64 with always-on algebraic verification (a == q * b + r && r < b).
    static std::pair<BigUint, BigUint> divmod(const BigUint& a, const BigUint& b) {
        require(!b.is_zero(), "BigUint::divmod division by zero");
        if (a < b) return {BigUint(), a};
        if (b.limbs_.size() == 1) {
            auto [q, r] = a.divmod_u64(b.limbs_[0]);
            BigUint rb(r);
            require(rb < b && q * b + rb == a, "BigUint::divmod 1-limb postcondition failed");
            return {std::move(q), std::move(rb)};
        }
        const size_t n = a.limbs_.size(), m = b.limbs_.size();
        const uint32_t s = static_cast<uint32_t>(__builtin_clzll(b.limbs_.back()));
        BigUint un_big = a.shl_bits(s), vn_big = b.shl_bits(s);
        std::vector<uint64_t>& u = un_big.limbs_;
        const std::vector<uint64_t>& v = vn_big.limbs_;
        u.resize(n + 1, 0);

        BigUint q;
        q.limbs_.assign(n - m + 1, 0);
        const uint64_t v1 = v[m - 1], v2 = v[m - 2];
        constexpr u128 BASE = static_cast<u128>(1) << 64;

        for (size_t step = n - m + 1; step > 0; --step) {
            const size_t j = step - 1;
            uint64_t qhat = 0;
            u128 rhat = 0;
            if (u[j + m] >= v1) {
                qhat = UINT64_MAX;
                rhat = static_cast<u128>(u[j + m - 1]) + v1;
            } else {
                u128 u2 = (static_cast<u128>(u[j + m]) << 64) | u[j + m - 1];
                qhat = static_cast<uint64_t>(u2 / v1);
                rhat = u2 % v1;
            }
            while (rhat < BASE && static_cast<u128>(qhat) * v2 > ((rhat << 64) | u[j + m - 2])) {
                --qhat;
                rhat += v1;
            }
            uint64_t mul_carry = 0, sub_borrow = 0;
            for (size_t i = 0; i < m; ++i) {
                u128 prod = static_cast<u128>(qhat) * v[i] + mul_carry;
                mul_carry = static_cast<uint64_t>(prod >> 64);
                u128 sub = static_cast<u128>(static_cast<uint64_t>(prod)) + sub_borrow;
                if (u[j + i] < sub) {
                    u[j + i] = static_cast<uint64_t>(BASE + u[j + i] - sub);
                    sub_borrow = 1;
                } else {
                    u[j + i] = static_cast<uint64_t>(u[j + i] - sub);
                    sub_borrow = 0;
                }
            }
            u128 total_hi = static_cast<u128>(mul_carry) + sub_borrow;
            if (u[j + m] < total_hi) {
                --qhat;
                uint64_t carry = 0;
                for (size_t i = 0; i < m; ++i) {
                    u128 sum = static_cast<u128>(u[j + i]) + v[i] + carry;
                    u[j + i] = static_cast<uint64_t>(sum);
                    carry = static_cast<uint64_t>(sum >> 64);
                }
                u[j + m] = static_cast<uint64_t>(static_cast<u128>(u[j + m]) + carry - total_hi);
            } else {
                u[j + m] = static_cast<uint64_t>(u[j + m] - total_hi);
            }
            q.limbs_[j] = qhat;
        }
        q.trim();
        BigUint rem_shifted;
        rem_shifted.limbs_.assign(u.begin(), u.begin() + static_cast<ptrdiff_t>(m));
        rem_shifted.trim();
        BigUint r = rem_shifted.shr_bits(s);
        require(r < b && q * b + r == a, "BigUint::divmod postcondition failed");
        return {std::move(q), std::move(r)};
    }

    static BigUint div_floor(const BigUint& a, const BigUint& b) { return divmod(a, b).first; }
    static BigUint div_ceil(const BigUint& a, const BigUint& b) {
        auto [q, r] = divmod(a, b);
        if (!r.is_zero()) q.add_u64_inplace(1);
        return q;
    }
    static uint64_t div_ceil_u64(const BigUint& a, const BigUint& b) {
        return div_ceil(a, b).to_u64_checked();
    }
    static bool div_exact(const BigUint& a, const BigUint& b, BigUint& q_out) {
        auto [q, r] = divmod(a, b);
        if (!r.is_zero()) return false;
        q_out = std::move(q);
        return true;
    }

    uint64_t to_u64_checked() const {
        require(limbs_.size() <= 1, "BigUint overflows uint64_t");
        return limbs_.empty() ? 0ULL : limbs_[0];
    }
    u128 to_u128_checked() const {
        require(limbs_.size() <= 2, "BigUint overflows u128");
        if (limbs_.empty()) return 0;
        return (limbs_.size() == 1) ? limbs_[0] : ((static_cast<u128>(limbs_[1]) << 64) | limbs_[0]);
    }

    BigUint pow_u32(uint32_t exp) const {
        BigUint res(1ULL), base = *this;
        for (uint32_t e = exp; e > 0; e >>= 1u) {
            if (e & 1u) res *= base;
            if (e > 1u) base *= base;
        }
        return res;
    }

    static BigUint gcd(BigUint a, BigUint b) {
        while (!b.is_zero()) { auto [_, r] = divmod(a, b); a = std::move(b); b = std::move(r); }
        return a;
    }

    BigUint isqrt_floor() const {
        if (is_zero()) return BigUint();
        BigUint x = BigUint(1ULL).shl_bits((bit_len() + 1) / 2);
        while (true) {
            BigUint nx = (x + div_floor(*this, x)).shr_bits(1);
            if (nx >= x) break;
            x = std::move(nx);
        }
        BigUint xp1 = x.add_u64(1);
        require(x * x <= *this && *this < xp1 * xp1, "BigUint::isqrt_floor postcondition failed");
        return x;
    }
    BigUint isqrt_ceil() const {
        if (is_zero()) return BigUint();
        BigUint f = isqrt_floor();
        if (f * f == *this) return f;
        BigUint c = f.add_u64(1);
        require(f * f < *this && *this <= c * c, "BigUint::isqrt_ceil postcondition failed");
        return c;
    }

    std::string to_str() const {
        if (limbs_.empty()) return "0";
        std::vector<uint64_t> chunks;
        for (BigUint cur = *this; !cur.is_zero();) {
            auto [q, rem] = cur.divmod_u64(DEC_CHUNK_BASE);
            chunks.push_back(rem);
            cur = std::move(q);
        }
        std::string out = std::to_string(chunks.back());
        for (size_t k = chunks.size() - 1; k > 0; --k) {
            std::string s = std::to_string(chunks[k - 1]);
            if (s.size() < DEC_CHUNK_DIGITS) out.append(DEC_CHUNK_DIGITS - s.size(), '0');
            out.append(s);
        }
        return out;
    }

private:
    void trim() { while (!limbs_.empty() && limbs_.back() == 0) limbs_.pop_back(); }
    std::vector<uint64_t> limbs_;
};

class BigInt {
public:
    BigInt() = default;
    template <typename S,
              std::enable_if_t<std::is_same_v<S, i128> || (std::is_integral_v<S> && std::is_signed_v<S>), int> = 0>
    explicit BigInt(S v) {
        i128 x = static_cast<i128>(v);
        if (x == 0) sign_ = 0;
        else if (x > 0) { sign_ = 1; mag_ = BigUint(static_cast<u128>(x)); }
        else { sign_ = -1; mag_ = BigUint(static_cast<u128>(-(x + 1)) + 1u); }
    }
    explicit BigInt(BigUint u) : sign_(u.is_zero() ? 0 : 1), mag_(std::move(u)) {}
    BigInt(int sign, BigUint mag) {
        if (mag.is_zero() || sign == 0) sign_ = 0;
        else { require(sign == 1 || sign == -1, "invalid BigInt sign"); sign_ = sign; mag_ = std::move(mag); }
    }

    static BigInt from_u64(uint64_t v) { return BigInt(BigUint(v)); }
    static BigInt parse_strict(std::string_view s) {
        require(!s.empty(), "empty BigInt token");
        if (s[0] == '-') {
            require(s.size() > 1 && s[1] != '0', "invalid negative BigInt token");
            return BigInt(-1, BigUint::parse_strict(s.substr(1)));
        }
        return BigInt(BigUint::parse_strict(s));
    }
    static BigInt next_bigint(StrictTokenReader& r, size_t max_digits = 100000) {
        return parse_strict(r.require_token(max_digits));
    }

    int sign() const { return sign_; }
    bool is_zero() const { return sign_ == 0; }
    const BigUint& abs() const { return mag_; }
    BigInt abs_bigint() const { return BigInt(mag_); }
    BigInt operator-() const { return BigInt(-sign_, mag_); }

    int cmp(const BigInt& rhs) const {
        if (sign_ != rhs.sign_) return (sign_ < rhs.sign_) ? -1 : 1;
        if (sign_ == 0) return 0;
        int c = mag_.cmp(rhs.mag_);
        return (sign_ > 0) ? c : -c;
    }
    bool operator==(const BigInt& rhs) const { return cmp(rhs) == 0; }
    bool operator!=(const BigInt& rhs) const { return cmp(rhs) != 0; }
    bool operator<(const BigInt& rhs) const { return cmp(rhs) < 0; }
    bool operator<=(const BigInt& rhs) const { return cmp(rhs) <= 0; }
    bool operator>(const BigInt& rhs) const { return cmp(rhs) > 0; }
    bool operator>=(const BigInt& rhs) const { return cmp(rhs) >= 0; }

    BigInt operator+(const BigInt& rhs) const {
        if (sign_ == 0) return rhs;
        if (rhs.sign_ == 0) return *this;
        if (sign_ == rhs.sign_) return BigInt(sign_, mag_ + rhs.mag_);
        int c = mag_.cmp(rhs.mag_);
        if (c == 0) return BigInt();
        return (c > 0) ? BigInt(sign_, mag_ - rhs.mag_) : BigInt(rhs.sign_, rhs.mag_ - mag_);
    }
    BigInt& operator+=(const BigInt& rhs) { *this = *this + rhs; return *this; }
    BigInt operator-(const BigInt& rhs) const { return *this + (-rhs); }
    BigInt& operator-=(const BigInt& rhs) { *this = *this - rhs; return *this; }
    BigInt operator*(const BigInt& rhs) const {
        return (sign_ == 0 || rhs.sign_ == 0) ? BigInt() : BigInt(sign_ * rhs.sign_, mag_ * rhs.mag_);
    }
    BigInt& operator*=(const BigInt& rhs) { *this = *this * rhs; return *this; }
    BigInt mul_u64(uint64_t m) const { return (sign_ == 0 || m == 0) ? BigInt() : BigInt(sign_, mag_.mul_u64(m)); }
    BigInt shl_bits(size_t k) const { return (sign_ == 0 || k == 0) ? *this : BigInt(sign_, mag_.shl_bits(k)); }
    BigInt shr_bits_trunc(size_t k) const { return (sign_ == 0 || k == 0) ? *this : BigInt(sign_, mag_.shr_bits(k)); }

    BigInt pow_u32(uint32_t exp) const {
        if (exp == 0) return BigInt(1);
        if (sign_ == 0) return BigInt();
        return BigInt((sign_ < 0 && (exp & 1u)) ? -1 : 1, mag_.pow_u32(exp));
    }

    static std::pair<BigInt, BigInt> divmod_trunc(const BigInt& a, const BigInt& b) {
        require(!b.is_zero(), "BigInt::divmod_trunc division by zero");
        if (a.is_zero()) return {BigInt(), BigInt()};
        auto [q, r] = BigUint::divmod(a.mag_, b.mag_);
        return {BigInt(a.sign_ * b.sign_, std::move(q)), BigInt(a.sign_, std::move(r))};
    }
    static BigInt div_floor(const BigInt& a, const BigInt& b) {
        auto [q, r] = divmod_trunc(a, b);
        if (!r.is_zero() && (a.sign_ != b.sign_)) q -= BigInt(1);
        return q;
    }
    static BigInt div_ceil(const BigInt& a, const BigInt& b) {
        auto [q, r] = divmod_trunc(a, b);
        if (!r.is_zero() && (a.sign_ == b.sign_)) q += BigInt(1);
        return q;
    }
    static bool div_exact(const BigInt& a, const BigInt& b, BigInt& q_out) {
        require(!b.is_zero(), "BigInt::div_exact division by zero");
        if (a.is_zero()) { q_out = BigInt(); return true; }
        BigUint qu;
        if (!BigUint::div_exact(a.mag_, b.mag_, qu)) return false;
        q_out = BigInt(a.sign_ * b.sign_, std::move(qu));
        return true;
    }
    bool div_exact(const BigInt& b, BigInt& q_out) const { return div_exact(*this, b, q_out); }

    uint64_t mod_u64(uint64_t p) const {
        require(p > 0, "BigInt::mod_u64 modulo by zero");
        if (sign_ == 0) return 0;
        uint64_t rem = mag_.mod_u64(p);
        return (sign_ < 0 && rem != 0) ? (p - rem) : rem;
    }

    static BigUint gcd_uint(const BigInt& a, const BigInt& b) { return BigUint::gcd(a.mag_, b.mag_); }
    static BigInt gcd(const BigInt& a, const BigInt& b) { return BigInt(BigUint::gcd(a.mag_, b.mag_)); }

    uint64_t to_u64_checked() const {
        require(sign_ >= 0, "negative BigInt in to_u64_checked");
        return mag_.to_u64_checked();
    }
    int64_t to_i64_checked() const {
        if (sign_ == 0) return 0;
        uint64_t u = mag_.to_u64_checked();
        if (sign_ > 0) {
            require(u <= static_cast<uint64_t>(INT64_MAX), "BigInt overflows int64_t");
            return static_cast<int64_t>(u);
        }
        require(u <= 9223372036854775808ULL, "BigInt underflows int64_t");
        return (u == 9223372036854775808ULL) ? INT64_MIN : -static_cast<int64_t>(u);
    }
    std::string to_str() const { return (sign_ == 0) ? "0" : ((sign_ < 0 ? "-" : "") + mag_.to_str()); }

private:
    int sign_ = 0;
    BigUint mag_;
};

} // namespace certlib
