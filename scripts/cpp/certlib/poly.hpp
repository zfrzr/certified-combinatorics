// certlib/poly.hpp — Exact integer polynomials in Z[z] and Hadamard-bounded multi-prime CRT.
// Verifier-only header library: zero floating-point types, zero <cassert>.
#pragma once

#include "certlib/bigint.hpp"
#include "certlib/require.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <utility>
#include <vector>

namespace certlib {

inline uint64_t mod_pow_u64(uint64_t a, uint64_t e, uint64_t mod) {
    require(mod > 0, "mod_pow_u64 modulo by zero");
    if (mod == 1) return 0;
    uint64_t r = 1;
    a %= mod;
    while (e > 0) {
        if (e & 1ULL) r = static_cast<uint64_t>((static_cast<u128>(r) * a) % mod);
        a = static_cast<uint64_t>((static_cast<u128>(a) * a) % mod);
        e >>= 1ULL;
    }
    return r;
}

// Deterministic Miller-Rabin primality test exact for all uint64_t < 2^64 (Sinclair 2011 bases).
inline bool is_prime_u64(uint64_t n) {
    if (n < 2) return false;
    for (uint64_t p : {2ULL, 3ULL, 5ULL, 7ULL, 11ULL, 13ULL, 17ULL, 19ULL, 23ULL, 29ULL, 31ULL, 37ULL}) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    uint64_t d = n - 1;
    uint32_t s = 0;
    while ((d & 1ULL) == 0) {
        d >>= 1ULL;
        ++s;
    }
    for (uint64_t a : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        uint64_t am = a % n;
        if (am == 0) continue;
        uint64_t x = mod_pow_u64(am, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (uint32_t r = 1; r < s; ++r) {
            x = static_cast<uint64_t>((static_cast<u128>(x) * x) % n);
            if (x == n - 1) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

inline uint64_t mod_inv_u64(uint64_t a, uint64_t prime_mod) {
    require(prime_mod >= 2 && (a % prime_mod) != 0, "mod_inv_u64 zero or invalid modulus");
    uint64_t inv = mod_pow_u64(a, prime_mod - 2, prime_mod);
    require(static_cast<uint64_t>((static_cast<u128>(a % prime_mod) * inv) % prime_mod) == 1ULL,
            "mod_inv_u64 inverse check failed (modulus not prime?)");
    return inv;
}

// Canonical polynomial in Z[z]: c.empty() iff P == 0; c.back() != 0 otherwise.
struct PolyZ {
    std::vector<BigInt> c;

    PolyZ() = default;
    explicit PolyZ(std::vector<BigInt> coeffs) : c(std::move(coeffs)) { trim(); }
    PolyZ(std::initializer_list<BigInt> init) : c(init) { trim(); }

    void trim() {
        while (!c.empty() && c.back().is_zero()) c.pop_back();
    }

    bool is_zero() const { return c.empty(); }
    int deg() const { return c.empty() ? -1 : static_cast<int>(c.size()) - 1; }
    size_t size() const { return c.size(); }

    BigInt coeff(size_t i) const {
        return (i < c.size()) ? c[i] : BigInt(0);
    }

    bool operator==(const PolyZ& rhs) const { return c == rhs.c; }
    bool operator!=(const PolyZ& rhs) const { return c != rhs.c; }

    PolyZ operator+(const PolyZ& rhs) const {
        size_t n = std::max(c.size(), rhs.c.size());
        std::vector<BigInt> r(n);
        for (size_t i = 0; i < n; ++i) {
            r[i] = coeff(i) + rhs.coeff(i);
        }
        return PolyZ(std::move(r));
    }

    PolyZ operator-(const PolyZ& rhs) const {
        size_t n = std::max(c.size(), rhs.c.size());
        std::vector<BigInt> r(n);
        for (size_t i = 0; i < n; ++i) {
            r[i] = coeff(i) - rhs.coeff(i);
        }
        return PolyZ(std::move(r));
    }

    PolyZ operator-() const {
        std::vector<BigInt> r(c.size());
        for (size_t i = 0; i < c.size(); ++i) r[i] = -c[i];
        return PolyZ(std::move(r));
    }

    PolyZ operator*(const PolyZ& rhs) const {
        if (is_zero() || rhs.is_zero()) return PolyZ();
        std::vector<BigInt> r(c.size() + rhs.c.size() - 1, BigInt(0));
        for (size_t i = 0; i < c.size(); ++i) {
            if (c[i].is_zero()) continue;
            for (size_t j = 0; j < rhs.c.size(); ++j) {
                if (!rhs.c[j].is_zero()) {
                    r[i + j] += c[i] * rhs.c[j];
                }
            }
        }
        return PolyZ(std::move(r));
    }

    PolyZ scale(const BigInt& s) const {
        if (s.is_zero() || is_zero()) return PolyZ();
        std::vector<BigInt> r(c.size());
        for (size_t i = 0; i < c.size(); ++i) r[i] = s * c[i];
        return PolyZ(std::move(r));
    }

    PolyZ deriv() const {
        if (c.size() <= 1) return PolyZ();
        std::vector<BigInt> r(c.size() - 1);
        for (size_t i = 1; i < c.size(); ++i) {
            r[i - 1] = BigInt::from_u64(static_cast<uint64_t>(i)) * c[i];
        }
        return PolyZ(std::move(r));
    }

    bool div_exact(const PolyZ& b, PolyZ& q_out) const {
        require(!b.is_zero(), "PolyZ::div_exact division by zero polynomial");
        if (is_zero()) {
            q_out = PolyZ();
            return true;
        }
        if (c.size() < b.c.size()) return false;
        std::vector<BigInt> rem = c;
        const size_t da = c.size() - 1;
        const size_t db = b.c.size() - 1;
        std::vector<BigInt> q(da - db + 1, BigInt(0));
        for (size_t step = da - db + 1; step > 0; --step) {
            size_t k = step - 1;
            BigInt qk;
            if (!BigInt::div_exact(rem[k + db], b.c[db], qk)) return false;
            q[k] = qk;
            if (!qk.is_zero()) {
                for (size_t j = 0; j <= db; ++j) {
                    rem[k + j] -= qk * b.c[j];
                }
            }
        }
        for (const auto& rc : rem) {
            if (!rc.is_zero()) return false;
        }
        q_out = PolyZ(std::move(q));
        require(q_out * b == *this, "PolyZ::div_exact postcondition failed");
        return true;
    }

    BigUint l1_norm() const {
        BigUint s(0ULL);
        for (const auto& coeff_i : c) s += coeff_i.abs();
        return s;
    }

    int eval_rat_sign(const BigInt& p_num, const BigUint& q_den) const {
        require(!q_den.is_zero(), "PolyZ::eval_rat_sign zero denominator");
        if (is_zero()) return 0;
        if (p_num.is_zero()) return c[0].sign();
        const size_t d = c.size() - 1;
        std::vector<BigInt> p_pows(d + 1, BigInt(1));
        std::vector<BigInt> q_pows(d + 1, BigInt(1));
        BigInt q_int(q_den);
        for (size_t i = 1; i <= d; ++i) {
            p_pows[i] = p_pows[i - 1] * p_num;
            q_pows[i] = q_pows[i - 1] * q_int;
        }
        BigInt acc(0);
        for (size_t i = 0; i <= d; ++i) {
            if (!c[i].is_zero()) {
                acc += c[i] * p_pows[i] * q_pows[d - i];
            }
        }
        return acc.sign();
    }

    int eval_rat_sign(const BigUint& p_num, const BigUint& q_den) const {
        return eval_rat_sign(BigInt(p_num), q_den);
    }

    uint64_t eval_mod_u64(uint64_t x, uint64_t mod) const {
        require(mod > 0, "PolyZ::eval_mod_u64 modulo by zero");
        uint64_t acc = 0;
        for (size_t k = c.size(); k > 0; --k) {
            acc = static_cast<uint64_t>((static_cast<u128>(acc) * x + c[k - 1].mod_u64(mod)) % mod);
        }
        return acc;
    }
};

// Incremental multi-prime CRT reconstructor with Hadamard-bound safety assertion.
class CrtReconstructor {
public:
    void add_prime(uint64_t p) {
        require(p >= 3 && is_prime_u64(p), "CRT modulus must be an odd prime >= 3");
        for (uint64_t existing : primes_) {
            require(existing != p, "duplicate prime in CrtReconstructor");
        }
        m_pref_.push_back(total_mod_);
        if (primes_.empty()) {
            inv_pref_.push_back(1ULL);
        } else {
            inv_pref_.push_back(mod_inv_u64(total_mod_.mod_u64(p), p));
        }
        primes_.push_back(p);
        total_mod_.mul_u64_inplace(p);
    }

    size_t num_primes() const { return primes_.size(); }
    const std::vector<uint64_t>& primes() const { return primes_; }
    const BigUint& total_modulus() const { return total_mod_; }

    BigUint reconstruct_unsigned(const std::vector<uint64_t>& residues) const {
        require(!primes_.empty() && residues.size() == primes_.size(),
                "CRT residue count mismatch");
        BigUint x(residues[0] % primes_[0]);
        for (size_t i = 1; i < primes_.size(); ++i) {
            uint64_t p = primes_[i];
            uint64_t r = residues[i] % p;
            uint64_t xm = x.mod_u64(p);
            uint64_t diff = (r >= xm) ? (r - xm) : (r + p - xm);
            if (diff != 0) {
                uint64_t k = static_cast<uint64_t>((static_cast<u128>(diff) * inv_pref_[i]) % p);
                x += m_pref_[i].mul_u64(k);
            }
        }
        return x;
    }

    BigInt finalize_signed(const std::vector<uint64_t>& residues,
                           const BigUint& hadamard_bound) const {
        require(total_mod_ > hadamard_bound.shl_bits(1),
                "CRT total modulus must exceed 2 * Hadamard bound");
        BigUint u = reconstruct_unsigned(residues);
        BigInt s = (u.shl_bits(1) >= total_mod_) ? (BigInt(u) - BigInt(total_mod_)) : BigInt(u);
        require(s.abs() <= hadamard_bound, "reconstructed CRT coefficient exceeded Hadamard bound");
        return s;
    }

    PolyZ finalize_poly_signed(const std::vector<std::vector<uint64_t>>& mod_polys,
                               size_t num_coeffs,
                               const BigUint& hadamard_bound) const {
        require(mod_polys.size() == primes_.size(), "CRT polynomial prime count mismatch");
        std::vector<BigInt> coeffs(num_coeffs);
        std::vector<uint64_t> res_k(primes_.size());
        for (size_t k = 0; k < num_coeffs; ++k) {
            for (size_t i = 0; i < primes_.size(); ++i) {
                res_k[i] = (k < mod_polys[i].size()) ? mod_polys[i][k] : 0ULL;
            }
            coeffs[k] = finalize_signed(res_k, hadamard_bound);
        }
        return PolyZ(std::move(coeffs));
    }

private:
    std::vector<uint64_t> primes_;
    std::vector<BigUint> m_pref_;
    std::vector<uint64_t> inv_pref_;
    BigUint total_mod_{1ULL};
};

} // namespace certlib
