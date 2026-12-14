// certlib/format.hpp — Exact integer printers and direction-safe zero-float u128 decimal bounds.
// Verifier-only header library: zero floating-point types, zero <cassert>.
#pragma once

#include "certlib/checked_int.hpp"
#include "certlib/require.hpp"

#include <algorithm>
#include <cstdint>
#include <string>
#include <utility>

namespace certlib {

inline std::string u128_to_str(u128 v) {
    if (v == 0) return "0";
    std::string out;
    while (v > 0) {
        out.push_back(static_cast<char>('0' + static_cast<int>(v % 10u)));
        v /= 10u;
    }
    std::reverse(out.begin(), out.end());
    return out;
}

inline std::string i128_to_str(i128 v) {
    if (v >= 0) return u128_to_str(static_cast<u128>(v));
    u128 mag = static_cast<u128>(-(v + 1)) + 1u;
    return "-" + u128_to_str(mag);
}

namespace detail {

// Overflow-free exact computation of ((10 * r) / den, (10 * r) % den) for any 0 <= r < den <= U128_MAX.
inline std::pair<uint32_t, u128> mul10_divmod_u128(u128 r, u128 den) {
    auto add_mod = [den](uint32_t q_a, u128 r_a, uint32_t q_b, u128 r_b) -> std::pair<uint32_t, u128> {
        uint32_t q = q_a + q_b;
        if (r_a >= den - r_b) {
            return {q + 1u, r_a - (den - r_b)};
        }
        return {q, r_a + r_b};
    };
    auto p2 = add_mod(0u, r, 0u, r);      // 2 * r
    auto p4 = add_mod(p2.first, p2.second, p2.first, p2.second); // 4 * r
    auto p5 = add_mod(p4.first, p4.second, 0u, r);               // 5 * r
    return add_mod(p5.first, p5.second, p5.first, p5.second);    // 10 * r
}

} // namespace detail

inline std::string format_floor_dec_u128(u128 num, u128 den, int digits = 9) {
    require(den > 0, "format_floor_dec_u128 division by zero");
    require(digits >= 1 && digits <= 1000, "format_floor_dec_u128 digits out of [1, 1000]");
    u128 q = num / den;
    u128 r = num % den;
    std::string frac;
    frac.reserve(static_cast<size_t>(digits));
    for (int i = 0; i < digits; ++i) {
        auto [dig, nr] = detail::mul10_divmod_u128(r, den);
        require(dig <= 9u && nr < den, "mul10_divmod_u128 invariant");
        frac.push_back(static_cast<char>('0' + dig));
        r = nr;
    }
    return u128_to_str(q) + "." + frac;
}

inline std::string format_ceil_dec_u128(u128 num, u128 den, int digits = 9) {
    require(den > 0, "format_ceil_dec_u128 division by zero");
    require(digits >= 1 && digits <= 1000, "format_ceil_dec_u128 digits out of [1, 1000]");
    u128 q = num / den;
    u128 r = num % den;
    std::string frac;
    frac.reserve(static_cast<size_t>(digits));
    for (int i = 0; i < digits; ++i) {
        auto [dig, nr] = detail::mul10_divmod_u128(r, den);
        require(dig <= 9u && nr < den, "mul10_divmod_u128 invariant");
        frac.push_back(static_cast<char>('0' + dig));
        r = nr;
    }
    if (r > 0) {
        bool carry = true;
        for (int i = digits - 1; i >= 0 && carry; --i) {
            if (frac[static_cast<size_t>(i)] == '9') {
                frac[static_cast<size_t>(i)] = '0';
            } else {
                frac[static_cast<size_t>(i)] = static_cast<char>(frac[static_cast<size_t>(i)] + 1);
                carry = false;
            }
        }
        if (carry) {
            q = add_u128(q, 1u);
        }
    }
    return u128_to_str(q) + "." + frac;
}

} // namespace certlib
