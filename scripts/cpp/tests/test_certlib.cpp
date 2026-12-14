// scripts/cpp/tests/test_certlib.cpp — Deterministic unit, boundary, and death-test suite for certlib.
#include "certlib/bernstein.hpp"
#include "certlib/bigint.hpp"
#include "certlib/bigrat.hpp"
#include "certlib/checked_int.hpp"
#include "certlib/elias_fano.hpp"
#include "certlib/format.hpp"
#include "certlib/io_strict.hpp"
#include "certlib/poly.hpp"
#include "certlib/require.hpp"

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iostream>
#include <string>
#include <sys/wait.h>
#include <unistd.h>
#include <vector>

namespace {

using namespace certlib;

void expect_death(const std::function<void()>& fn, const char* label) {
    int pipefd[2];
    require(::pipe(pipefd) == 0, "pipe failed in expect_death");
    std::fflush(nullptr);
    pid_t pid = ::fork();
    require(pid >= 0, "fork failed in expect_death");
    if (pid == 0) {
        ::close(pipefd[0]);
        ::dup2(pipefd[1], STDERR_FILENO);
        ::close(pipefd[1]);
        fn();
        std::_Exit(0);
    }
    ::close(pipefd[1]);
    std::string err_out;
    char buf[256];
    ssize_t n = 0;
    while ((n = ::read(pipefd[0], buf, sizeof(buf))) > 0) {
        err_out.append(buf, static_cast<size_t>(n));
    }
    ::close(pipefd[0]);
    int status = 0;
    require(::waitpid(pid, &status, 0) == pid, "waitpid failed");
    if (!WIFEXITED(status) || WEXITSTATUS(status) == 0 || err_out.rfind("FAIL: ", 0) != 0) {
        fail(std::string("expect_death failed for [") + label + "]: status=" +
             std::to_string(status) + " stderr='" + err_out + "'");
    }
}

StrictTokenReader reader_from_bytes(const std::string& raw, std::FILE*& tmp_out) {
    tmp_out = std::tmpfile();
    require(tmp_out != nullptr, "tmpfile failed");
    if (!raw.empty()) {
        size_t w = std::fwrite(raw.data(), 1, raw.size(), tmp_out);
        require(w == raw.size(), "fwrite tmpfile failed");
    }
    std::rewind(tmp_out);
    return StrictTokenReader(tmp_out, false);
}

void test_knuth_d_addback_and_div_ceil() {
    // 1. Explicit 3-limb Knuth Algorithm D add-back trigger:
    //    v = 2^63 * B^2 + 0 * B + (B - 1), q_trial = B - 1, u = (B - 1) * v - 1.
    //    Trial qhat = B - 1 passes the 2-limb v2 check because v_1 == 0, then underflows by 1
    //    during full subtraction and MUST trigger the rare add-back step (true q = B - 2, r = v - 1).
    const BigUint B = BigUint(1ULL).shl_bits(64);
    const BigUint Bm1(UINT64_MAX);
    const BigUint v3 = BigUint(1ULL << 63).shl_bits(128) + Bm1;
    const BigUint u3 = Bm1 * v3 - BigUint(1ULL);
    {
        auto [q, r] = BigUint::divmod(u3, v3);
        require(q == BigUint(UINT64_MAX - 1ULL), "Knuth D 3-limb add-back quotient mismatch");
        require(r == v3 - BigUint(1ULL), "Knuth D 3-limb add-back remainder mismatch");
    }

    // Exercise the same add-back vector across unnormalized shifts (s = 1, 17, 63)
    for (size_t sh : {1u, 17u, 33u, 63u}) {
        BigUint vs = v3.shl_bits(sh) + BigUint(1ULL);
        BigUint us = Bm1 * vs - BigUint(1ULL);
        auto [q, r] = BigUint::divmod(us, vs);
        require(q == BigUint(UINT64_MAX - 1ULL) && r == vs - BigUint(1ULL),
                "Knuth D shifted add-back vector failed");
    }

    // 2. 4-limb multi-step add-back + qhat == B clamping vector:
    //    v = 2^63 * B^2 + (B - 1) * B + (B - 1), u has u_hi == v_top so qhat clamps to UINT64_MAX.
    const BigUint v_clamp = BigUint(1ULL << 63).shl_bits(128) + Bm1.shl_bits(64) + Bm1;
    const BigUint u_clamp = BigUint(1ULL << 63).shl_bits(192) + (Bm1 - BigUint(1ULL)).shl_bits(128);
    {
        auto [q, r] = BigUint::divmod(u_clamp, v_clamp);
        require(q * v_clamp + r == u_clamp && r < v_clamp, "Knuth D qhat==B clamp check failed");
    }

    // 4-limb double add-back dividend
    const BigUint v4 = BigUint(1ULL << 63).shl_bits(192) + Bm1;
    const BigUint q_true = Bm1.shl_bits(64) + BigUint(UINT64_MAX - 1ULL);
    const BigUint u4 = q_true * v4 + (v4 - BigUint(1ULL));
    {
        auto [q, r] = BigUint::divmod(u4, v4);
        require(q == q_true && r == v4 - BigUint(1ULL), "Knuth D 4-limb add-back failed");
    }

    // 3. div_ceil_u64 boundary: quotient == 2^64 - 1 succeeds; quotient == 2^64 MUST fail!
    const BigUint den(7ULL);
    const BigUint max_num = den.mul_u64(UINT64_MAX);
    require(BigUint::div_ceil_u64(max_num, den) == UINT64_MAX, "div_ceil_u64 exact max failed");
    require(BigUint::div_ceil_u64(max_num - BigUint(6ULL), den) == UINT64_MAX,
            "div_ceil_u64 rounded max failed");
    expect_death([&]() {
        (void)BigUint::div_ceil_u64(max_num + BigUint(1ULL), den);
    }, "div_ceil_u64 overflow at 2^64");
}

void test_fixed_uint_boundaries() {
    UInt512 max512{};
    for (auto& w : max512.limbs) w = UINT64_MAX;

    require(!max512.checked_add(UInt512::from_u64(1)).has_value(), "2^512 - 1 + 1 must overflow");
    expect_death([&]() {
        (void)max512.add_require(UInt512::from_u64(1));
    }, "UInt512::add_require overflow");

    // 2^256 * 2^256 overflows UInt512
    UInt512 two256{};
    two256.limbs[4] = 1ULL;
    require(!two256.checked_mul(two256).has_value(), "2^256 * 2^256 must overflow UInt512");

    // (2^256 - 1) * (2^256 + 1) == 2^512 - 1 fits in UInt512!
    UInt512 m1{};
    for (size_t i = 0; i < 4; ++i) m1.limbs[i] = UINT64_MAX;
    UInt512 p1 = two256.add_require(UInt512::from_u64(1));
    auto prod = m1.checked_mul(p1);
    require(prod.has_value() && *prod == max512, "(2^256 - 1)*(2^256 + 1) != 2^512 - 1");
}

void test_strict_io_and_bigint_parse_rejections() {
    // Valid boundary integers
    {
        std::FILE* fp = nullptr;
        auto r = reader_from_bytes("0 18446744073709551615 -9223372036854775808 9223372036854775807\n", fp);
        require(r.next_u64() == 0ULL, "u64 0");
        require(r.next_u64() == UINT64_MAX, "u64 max");
        require(r.next_i64() == INT64_MIN, "i64 min");
        require(r.next_i64() == INT64_MAX, "i64 max");
        r.require_eof();
        std::fclose(fp);
    }

    // BigInt::parse_strict rejection matrix
    for (const char* bad : {"", "-0", "-00", "+1", "+0", "00", "01", "-01", "1.0", "1e5", "-", "12a"}) {
        expect_death([bad]() {
            (void)BigInt::parse_strict(bad);
        }, bad);
    }

    // StrictTokenReader next_u64 rejection matrix
    for (const char* bad : {"-1", "-0", "+1", "00", "01", "1.0", "1e5", "18446744073709551616"}) {
        expect_death([bad]() {
            std::FILE* fp = nullptr;
            auto r = reader_from_bytes(bad, fp);
            (void)r.next_u64();
        }, bad);
    }

    // StrictTokenReader next_i64 rejection matrix
    for (const char* bad : {"-0", "+1", "00", "01", "1.0", "1e5", "-9223372036854775809", "9223372036854775808"}) {
        expect_death([bad]() {
            std::FILE* fp = nullptr;
            auto r = reader_from_bytes(bad, fp);
            (void)r.next_i64();
        }, bad);
    }

    // Embedded NUL byte rejection
    expect_death([]() {
        std::string with_nul("123\0 456", 8);
        std::FILE* fp = nullptr;
        auto r = reader_from_bytes(with_nul, fp);
        (void)r.next_u64();
    }, "embedded NUL byte");

    // Trailing non-whitespace before require_eof()
    expect_death([]() {
        std::FILE* fp = nullptr;
        auto r = reader_from_bytes("42 trailing", fp);
        require(r.next_u64() == 42ULL, "42");
        r.require_eof();
    }, "trailing token before require_eof");
}

void test_decimal_formatters_and_log_brackets() {
    // Exact power of 10 (no spurious +1 ULP on ceil!)
    require(format_floor_dec_u128(1, 1000000000ULL, 9) == "0.000000001", "u128 floor 1e-9");
    require(format_ceil_dec_u128(1, 1000000000ULL, 9) == "0.000000001", "u128 ceil 1e-9");
    require(format_floor_dec(BigInt(1), BigUint(1000000000ULL), 9) == "0.000000001", "BigInt floor 1e-9");
    require(format_ceil_dec(BigInt(1), BigUint(1000000000ULL), 9) == "0.000000001", "BigInt ceil 1e-9");

    // 1/3 and 2/3
    require(format_floor_dec_u128(1, 3, 9) == "0.333333333", "u128 floor 1/3");
    require(format_ceil_dec_u128(1, 3, 9) == "0.333333334", "u128 ceil 1/3");
    require(format_floor_dec_u128(2, 3, 9) == "0.666666666", "u128 floor 2/3");
    require(format_ceil_dec_u128(2, 3, 9) == "0.666666667", "u128 ceil 2/3");

    // Negative rationals: -1/3 and -1/10^12
    require(format_floor_dec(BigInt(-1), BigUint(3ULL), 9) == "-0.333333334", "BigInt floor -1/3");
    require(format_ceil_dec(BigInt(-1), BigUint(3ULL), 9) == "-0.333333333", "BigInt ceil -1/3");
    require(format_floor_dec(BigInt(-1), BigUint(1000000000000ULL), 9) == "-0.000000001", "BigInt floor -1e-12");
    require(format_ceil_dec(BigInt(-1), BigUint(1000000000000ULL), 9) == "0.000000000", "BigInt ceil -1e-12");

    // Carry propagation across integer boundary: 9999999999 / 10^9 == 9.999999999
    require(format_ceil_dec_u128(9999999999ULL, 1000000000ULL, 9) == "9.999999999", "9-digit exact");
    require(format_ceil_dec_u128(9999999999ULL, 1000000000ULL, 8) == "10.00000000", "8-digit carry to 10");
    require(format_floor_dec_u128(9999999999ULL, 1000000000ULL, 8) == "9.99999999", "8-digit floor");
    require(format_ceil_dec(BigInt(9999999999LL), BigUint(1000000000ULL), 8) == "10.00000000", "BigInt carry");

    // Extreme u128 denominator == U128_MAX (overflow-free mul10_divmod_u128)
    require(format_floor_dec_u128(U128_MAX - 1, U128_MAX, 9) == "0.999999999", "U128_MAX-1 floor");
    require(format_ceil_dec_u128(U128_MAX - 1, U128_MAX, 9) == "1.000000000", "U128_MAX-1 ceil");
    require(format_floor_dec_u128(0, U128_MAX, 9) == "0.000000000", "zero u128 floor");
    require(format_ceil_dec_u128(0, U128_MAX, 9) == "0.000000000", "zero u128 ceil");

    // 300-bit rational
    BigInt big_n = BigInt(1).shl_bits(300) + BigInt(1);
    BigUint big_d = BigUint(1ULL).shl_bits(300);
    require(format_floor_dec(big_n, big_d, 9) == "1.000000000", "300-bit floor");
    require(format_ceil_dec(big_n, big_d, 9) == "1.000000001", "300-bit ceil");

    // ln_rat_bracket sanity: ln(2) ~ 0.6931471805599453...
    auto [ln2_lo, ln2_hi] = ln_rat_bracket(BigUint(2ULL), BigUint(1ULL), 18);
    require(ln2_lo < ln2_hi, "ln2 bracket ordered");
    require(format_floor_dec(ln2_lo, 9) == "0.693147180", "ln2 floor 9");
    require(format_ceil_dec(ln2_hi, 9) == "0.693147181", "ln2 ceil 9");
}

void test_poly_crt_and_bernstein() {
    // PolyZ::div_exact
    PolyZ a({BigInt(-3), BigInt(5), BigInt(2)}); // 2z^2 + 5z - 3 = (2z - 1)(z + 3)
    PolyZ b({BigInt(-1), BigInt(2)});
    PolyZ q;
    require(a.div_exact(b, q), "PolyZ::div_exact should divide");
    require(q == PolyZ({BigInt(3), BigInt(1)}), "PolyZ::div_exact quotient mismatch");
    PolyZ non_div = a + PolyZ({BigInt(1)});
    require(!non_div.div_exact(b, q), "PolyZ::div_exact false positive");

    // CrtReconstructor + Hadamard bound violation death test
    CrtReconstructor crt;
    crt.add_prime(2147483647ULL);
    crt.add_prime(2147483629ULL);
    BigInt secret = -BigInt::parse_strict("123456789012345678");
    std::vector<uint64_t> rems = {
        secret.mod_u64(2147483647ULL),
        secret.mod_u64(2147483629ULL),
    };
    BigUint bound = BigUint::parse_strict("200000000000000000");
    require(crt.finalize_signed(rems, bound) == secret, "CRT signed reconstruction mismatch");

    // Violate Hadamard bound: actual |secret| > tight_bound
    BigUint tight_bound = BigUint::parse_strict("100000000000000000");
    expect_death([&]() {
        (void)crt.finalize_signed(rems, tight_bound);
    }, "CRT Hadamard bound exceeded");

    // Violate M > 2 * B
    BigUint huge_bound = crt.total_modulus();
    expect_death([&]() {
        (void)crt.finalize_signed(rems, huge_bound);
    }, "CRT modulus <= 2 * Hadamard bound");

    // Bernstein / VCA root-free vs single-root vs double-root
    // 1) Root-free on (0, 1]: P(z) = z^2 - 3z + 3 > 0
    PolyZ p_pos({BigInt(3), BigInt(-3), BigInt(1)});
    require(verify_no_roots_0_z0(p_pos, BigUint(1ULL), BigUint(1ULL)) == 1, "p_pos > 0 on (0, 1]");
    verify_strict_sign_on_interval(p_pos, BigInt(0), BigInt(1), BigUint(1ULL), 1);

    // 2) Single root at z = 1/2 in (0, 1]: P(z) = 2z - 1 -> MUST fail verify_no_roots_0_z0
    PolyZ p_single({BigInt(-1), BigInt(2)});
    expect_death([&]() {
        (void)verify_no_roots_0_z0(p_single, BigUint(1ULL), BigUint(1ULL));
    }, "single root in (0, 1]");

    // 3) Double root at z = 1/3 in (0, 1]: P(z) = (3z - 1)^2 = 9z^2 - 6z + 1 >= 0 (touches 0!)
    PolyZ p_double({BigInt(1), BigInt(-6), BigInt(9)});
    expect_death([&]() {
        (void)verify_no_roots_0_z0(p_double, BigUint(1ULL), BigUint(1ULL), 16);
    }, "double root in (0, 1]");

    // Dyadic cover of [0, 1]
    verify_dyadic_cover_0_1({{1, 0}, {2, 2}, {3, 6}, {3, 7}});
    expect_death([]() {
        verify_dyadic_cover_0_1({{1, 0}, {2, 2}, {3, 6}}); // missing [7/8, 1]
    }, "dyadic cover gap");
    expect_death([]() {
        verify_dyadic_cover_0_1({{1, 0}, {1, 1}, {2, 2}}); // overlap
    }, "dyadic cover overlap");
}

void test_binary_mmap_and_elias_fano() {
    // Test BinaryFileReader & MmapFile on a temporary file
    char tmpl[] = "/tmp/certlib_test_XXXXXX";
    int fd = ::mkstemp(tmpl);
    require(fd >= 0, "mkstemp failed");
    uint64_t words[3] = {0x1122334455667788ULL, 0xAABBCCDDEEFF0011ULL, 42ULL};
    require(::write(fd, words, sizeof(words)) == static_cast<ssize_t>(sizeof(words)), "write failed");
    ::close(fd);

    {
        BinaryFileReader br(tmpl);
        require(br.read_pod<uint64_t>() == words[0], "BinaryFileReader pod 0");
        std::vector<uint64_t> tail;
        br.read_vec(tail, 2);
        require(tail[0] == words[1] && tail[1] == words[2], "BinaryFileReader vec");
        br.require_eof();
    }
    {
        MmapFile mf(tmpl);
        require(mf.size() == sizeof(words), "MmapFile size");
        const uint64_t* ptr = mf.slice<uint64_t>(0, 3);
        require(ptr[0] == words[0] && ptr[2] == words[2], "MmapFile slice");
        expect_death([&]() {
            (void)mf.slice<uint64_t>(0, 4);
        }, "MmapFile out-of-bounds slice");
    }
    ::unlink(tmpl);

    // EliasFanoView small lookup test: codes = [3, 5, 13] with ef_l = 2
    // hi = [0, 1, 3], lo = [3, 1, 1]
    // unary hi_bits: hi=0 -> '1', '0', hi=1 -> '1', '0', hi=2 -> '0', hi=3 -> '1', '0'
    // bit positions:  0:'1'(idx0), 1:'0'(z0), 2:'1'(idx1), 3:'0'(z1), 4:'0'(z2), 5:'1'(idx2), 6:'0'(z3)
    uint64_t hi_w = (1ULL << 0) | (1ULL << 2) | (1ULL << 5);
    uint64_t sel0_w = 1ULL; // z=0 is at bit 1
    uint64_t lo_w = (3ULL << 0) | (1ULL << 2) | (1ULL << 4);
    EliasFanoView ef{
        reinterpret_cast<const uint8_t*>(&hi_w), 1,
        reinterpret_cast<const uint8_t*>(&sel0_w), 1,
        reinterpret_cast<const uint8_t*>(&lo_w), 1,
        2u
    };
    require(ef.lookup_code(3) == 0, "EF lookup 3");
    require(ef.lookup_code(5) == 1, "EF lookup 5");
    require(ef.lookup_code(13) == 2, "EF lookup 13");
    require(ef.lookup_code(4) == -1 && ef.lookup_code(12) == -1, "EF lookup missing");
}

} // namespace

int main() {
    test_knuth_d_addback_and_div_ceil();
    test_fixed_uint_boundaries();
    test_strict_io_and_bigint_parse_rejections();
    test_decimal_formatters_and_log_brackets();
    test_poly_crt_and_bernstein();
    test_binary_mmap_and_elias_fano();
    std::cout << "PASS test_certlib (all deterministic, boundary, and death tests passed)\n";
    return 0;
}
