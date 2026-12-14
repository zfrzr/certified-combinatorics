// certlib/checked_int.hpp — Overflow-checked 64/128-bit and fixed-width unsigned integers.
// Verifier-only header library: zero floating-point types, zero <cassert>.
#pragma once

#include "certlib/require.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>

namespace certlib {

__extension__ using i128 = __int128;
__extension__ using u128 = unsigned __int128;
inline constexpr u128 U128_MAX = ~static_cast<u128>(0);

inline bool try_add_u64(uint64_t a, uint64_t b, uint64_t& out) { return !__builtin_add_overflow(a, b, &out); }
inline bool try_sub_u64(uint64_t a, uint64_t b, uint64_t& out) { return !__builtin_sub_overflow(a, b, &out); }
inline bool try_mul_u64(uint64_t a, uint64_t b, uint64_t& out) { return !__builtin_mul_overflow(a, b, &out); }
inline bool try_add_i64(int64_t a, int64_t b, int64_t& out) { return !__builtin_add_overflow(a, b, &out); }
inline bool try_sub_i64(int64_t a, int64_t b, int64_t& out) { return !__builtin_sub_overflow(a, b, &out); }
inline bool try_mul_i64(int64_t a, int64_t b, int64_t& out) { return !__builtin_mul_overflow(a, b, &out); }

inline uint64_t add_u64(uint64_t a, uint64_t b) { uint64_t r = 0; require(try_add_u64(a, b, r), "u64 add overflow"); return r; }
inline uint64_t sub_u64(uint64_t a, uint64_t b) { uint64_t r = 0; require(try_sub_u64(a, b, r), "u64 sub underflow"); return r; }
inline uint64_t mul_u64(uint64_t a, uint64_t b) { uint64_t r = 0; require(try_mul_u64(a, b, r), "u64 mul overflow"); return r; }
inline int64_t add_i64(int64_t a, int64_t b) { int64_t r = 0; require(try_add_i64(a, b, r), "i64 add overflow"); return r; }
inline int64_t sub_i64(int64_t a, int64_t b) { int64_t r = 0; require(try_sub_i64(a, b, r), "i64 sub overflow"); return r; }
inline int64_t mul_i64(int64_t a, int64_t b) { int64_t r = 0; require(try_mul_i64(a, b, r), "i64 mul overflow"); return r; }

inline bool try_add_u128(u128 a, u128 b, u128& out) { if (a > U128_MAX - b) return false; out = a + b; return true; }
inline bool try_sub_u128(u128 a, u128 b, u128& out) { if (a < b) return false; out = a - b; return true; }
inline bool try_mul_u128(u128 a, u128 b, u128& out) {
    if (a == 0 || b == 0) { out = 0; return true; }
    if (a > U128_MAX / b) return false;
    out = a * b;
    return true;
}

inline u128 add_u128(u128 a, u128 b) { u128 r = 0; require(try_add_u128(a, b, r), "u128 add overflow"); return r; }
inline u128 sub_u128(u128 a, u128 b) { u128 r = 0; require(try_sub_u128(a, b, r), "u128 sub underflow"); return r; }
inline u128 mul_u128(u128 a, u128 b) { u128 r = 0; require(try_mul_u128(a, b, r), "u128 mul overflow"); return r; }

inline u128 gcd_u128(u128 a, u128 b) {
    while (b != 0) { u128 r = a % b; a = b; b = r; }
    return a;
}

inline i128 floor_div_i128(i128 a, i128 b) {
    require(b > 0, "floor_div_i128 requires positive divisor");
    i128 q = a / b, r = a % b;
    return (r < 0) ? (q - 1) : q;
}

inline i128 ceil_div_i128(i128 a, i128 b) {
    require(b > 0, "ceil_div_i128 requires positive divisor");
    i128 q = a / b, r = a % b;
    return (r > 0) ? (q + 1) : q;
}

inline u128 ceil_div_u128(u128 a, u128 b) {
    require(b > 0, "ceil_div_u128 requires nonzero divisor");
    u128 q = a / b, r = a % b;
    return (r != 0) ? add_u128(q, 1) : q;
}

template <size_t N>
struct FixedUInt {
    static_assert(N >= 1, "FixedUInt requires at least 1 limb");
    std::array<uint64_t, N> limbs{};

    static constexpr FixedUInt from_u64(uint64_t x) { FixedUInt r{}; r.limbs[0] = x; return r; }

    bool is_zero() const {
        for (uint64_t w : limbs) if (w != 0) return false;
        return true;
    }

    int cmp(const FixedUInt& rhs) const {
        for (size_t k = N; k > 0; --k)
            if (limbs[k - 1] != rhs.limbs[k - 1]) return (limbs[k - 1] < rhs.limbs[k - 1]) ? -1 : 1;
        return 0;
    }

    bool operator==(const FixedUInt& rhs) const { return cmp(rhs) == 0; }
    bool operator!=(const FixedUInt& rhs) const { return cmp(rhs) != 0; }
    bool operator<(const FixedUInt& rhs) const { return cmp(rhs) < 0; }
    bool operator<=(const FixedUInt& rhs) const { return cmp(rhs) <= 0; }
    bool operator>(const FixedUInt& rhs) const { return cmp(rhs) > 0; }
    bool operator>=(const FixedUInt& rhs) const { return cmp(rhs) >= 0; }

    std::optional<FixedUInt> checked_add(const FixedUInt& rhs) const {
        FixedUInt res{};
        uint64_t carry = 0;
        for (size_t i = 0; i < N; ++i) {
            u128 s = static_cast<u128>(limbs[i]) + rhs.limbs[i] + carry;
            res.limbs[i] = static_cast<uint64_t>(s);
            carry = static_cast<uint64_t>(s >> 64);
        }
        return (carry == 0) ? std::optional<FixedUInt>(res) : std::nullopt;
    }

    FixedUInt add_require(const FixedUInt& rhs) const {
        auto r = checked_add(rhs);
        require(r.has_value(), "FixedUInt addition overflow");
        return *r;
    }

    bool checked_mul_u64(uint64_t m) {
        uint64_t carry = 0;
        for (size_t i = 0; i < N; ++i) {
            u128 p = static_cast<u128>(limbs[i]) * m + carry;
            limbs[i] = static_cast<uint64_t>(p);
            carry = static_cast<uint64_t>(p >> 64);
        }
        return carry == 0;
    }

    std::optional<FixedUInt> checked_mul(const FixedUInt& rhs) const {
        FixedUInt res{};
        for (size_t i = 0; i < N; ++i) {
            if (limbs[i] == 0) continue;
            uint64_t carry = 0;
            for (size_t j = 0; j < N; ++j) {
                if (i + j >= N) { if (rhs.limbs[j] != 0) return std::nullopt; continue; }
                u128 cur = static_cast<u128>(res.limbs[i + j]) + static_cast<u128>(limbs[i]) * rhs.limbs[j] + carry;
                res.limbs[i + j] = static_cast<uint64_t>(cur);
                carry = static_cast<uint64_t>(cur >> 64);
            }
            if (carry != 0) return std::nullopt;
        }
        return res;
    }

    static std::optional<FixedUInt> pow_u64_checked(uint64_t base, uint32_t exp) {
        FixedUInt res = from_u64(1), cur = from_u64(base);
        for (uint32_t e = exp; e > 0; e >>= 1u) {
            if (e & 1u) { auto nr = res.checked_mul(cur); if (!nr) return std::nullopt; res = *nr; }
            if (e > 1u) { auto nc = cur.checked_mul(cur); if (!nc) return std::nullopt; cur = *nc; }
        }
        return res;
    }

    static FixedUInt pow_u64_require(uint64_t base, uint32_t exp) {
        auto r = pow_u64_checked(base, exp);
        require(r.has_value(), "FixedUInt power overflow");
        return *r;
    }
};

using UInt256 = FixedUInt<4>;
using UInt512 = FixedUInt<8>;

} // namespace certlib
