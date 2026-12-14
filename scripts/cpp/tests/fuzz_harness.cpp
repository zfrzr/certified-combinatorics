// scripts/cpp/tests/fuzz_harness.cpp — Line-oriented exact arithmetic harness for fuzz_against_python.py.
#include "certlib/bigint.hpp"
#include "certlib/bigrat.hpp"
#include "certlib/format.hpp"
#include "certlib/poly.hpp"
#include "certlib/require.hpp"

#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace certlib;

namespace {

u128 parse_u128_str(const std::string& s) {
    BigUint b = BigUint::parse_strict(s);
    return b.to_u128_checked();
}

PolyZ parse_poly_tokens(std::istringstream& iss) {
    size_t n = 0;
    iss >> n;
    std::vector<BigInt> c(n);
    for (size_t i = 0; i < n; ++i) {
        std::string tok;
        iss >> tok;
        c[i] = BigInt::parse_strict(tok);
    }
    return PolyZ(std::move(c));
}

std::string poly_to_str(const PolyZ& p) {
    std::ostringstream oss;
    oss << p.size();
    for (const auto& c : p.c) {
        oss << " " << c.to_str();
    }
    return oss.str();
}

} // namespace

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);

    std::string line;
    while (std::getline(std::cin, line)) {
        if (line.empty()) continue;
        std::istringstream iss(line);
        std::string op;
        iss >> op;

        if (op == "ADD" || op == "SUB" || op == "MUL" ||
            op == "DIVMOD_U" || op == "DIV_FLOOR" || op == "DIV_CEIL" || op == "GCD") {
            std::string sa, sb;
            iss >> sa >> sb;
            BigInt a = BigInt::parse_strict(sa);
            BigInt b = BigInt::parse_strict(sb);
            if (op == "ADD") {
                std::cout << (a + b).to_str() << "\n";
            } else if (op == "SUB") {
                std::cout << (a - b).to_str() << "\n";
            } else if (op == "MUL") {
                std::cout << (a * b).to_str() << "\n";
            } else if (op == "DIVMOD_U") {
                auto [q, r] = BigUint::divmod(a.abs(), b.abs());
                std::cout << q.to_str() << " " << r.to_str() << "\n";
            } else if (op == "DIV_FLOOR") {
                std::cout << BigInt::div_floor(a, b).to_str() << "\n";
            } else if (op == "DIV_CEIL") {
                std::cout << BigInt::div_ceil(a, b).to_str() << "\n";
            } else if (op == "GCD") {
                std::cout << BigInt::gcd(a, b).to_str() << "\n";
            }
        } else if (op == "SHL" || op == "SHR") {
            std::string sa;
            size_t k = 0;
            iss >> sa >> k;
            BigUint a = BigUint::parse_strict(sa);
            std::cout << ((op == "SHL") ? a.shl_bits(k) : a.shr_bits(k)).to_str() << "\n";
        } else if (op == "ISQRT") {
            std::string sa;
            iss >> sa;
            BigUint a = BigUint::parse_strict(sa);
            std::cout << a.isqrt_floor().to_str() << " " << a.isqrt_ceil().to_str() << "\n";
        } else if (op == "RAT") {
            std::string an, ad, bn, bd;
            iss >> an >> ad >> bn >> bd;
            BigRat a(BigInt::parse_strict(an), BigInt::parse_strict(ad));
            BigRat b(BigInt::parse_strict(bn), BigInt::parse_strict(bd));
            BigRat s = a + b;
            BigRat d = a - b;
            BigRat m = a * b;
            std::cout << s.num.to_str() << "/" << s.den.to_str() << " "
                      << d.num.to_str() << "/" << d.den.to_str() << " "
                      << m.num.to_str() << "/" << m.den.to_str() << " "
                      << a.cmp(b);
            if (!b.is_zero()) {
                BigRat q = a / b;
                std::cout << " " << q.num.to_str() << "/" << q.den.to_str();
            }
            std::cout << "\n";
        } else if (op == "FMT_BIG") {
            std::string sn, sd;
            int digits = 9;
            iss >> sn >> sd >> digits;
            BigInt n = BigInt::parse_strict(sn);
            BigUint d = BigUint::parse_strict(sd);
            std::cout << format_floor_dec(n, d, digits) << " "
                      << format_ceil_dec(n, d, digits) << "\n";
        } else if (op == "FMT_U128") {
            std::string sn, sd;
            int digits = 9;
            iss >> sn >> sd >> digits;
            u128 n = parse_u128_str(sn);
            u128 d = parse_u128_str(sd);
            std::cout << format_floor_dec_u128(n, d, digits) << " "
                      << format_ceil_dec_u128(n, d, digits) << "\n";
        } else if (op == "POLY_DIV") {
            PolyZ a = parse_poly_tokens(iss);
            PolyZ b = parse_poly_tokens(iss);
            PolyZ q;
            if (a.div_exact(b, q)) {
                std::cout << "1 " << poly_to_str(q) << "\n";
            } else {
                std::cout << "0\n";
            }
        } else if (op == "CRT") {
            size_t np = 0;
            std::string sb;
            iss >> np >> sb;
            CrtReconstructor crt;
            for (size_t i = 0; i < np; ++i) {
                uint64_t p = 0;
                iss >> p;
                crt.add_prime(p);
            }
            std::vector<uint64_t> rems(np);
            for (size_t i = 0; i < np; ++i) iss >> rems[i];
            BigInt x = crt.finalize_signed(rems, BigUint::parse_strict(sb));
            std::cout << x.to_str() << "\n";
        } else {
            fail("unknown op in fuzz_harness: " + op);
        }
    }
    return 0;
}
