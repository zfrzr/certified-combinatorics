#!/usr/bin/env python3
"""Differential fuzzer comparing certlib against Python int / Fraction across 120,000+ operations."""
from __future__ import annotations

import argparse
import math
import random
import subprocess
import sys
from fractions import Fraction


def _is_prime_64(n: int) -> bool:
    if n < 2 or n % 2 == 0:
        return n == 2
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        am = a % n
        if am == 0:
            continue
        x = pow(am, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def _gen_primes_62(count: int = 20) -> list[int]:
    out: list[int] = []
    cand = (1 << 62) - 1
    while len(out) < count:
        if _is_prime_64(cand):
            out.append(cand)
        cand -= 2
    return out


PRIMES_62 = _gen_primes_62(20)


def rand_uint(rng: random.Random, max_bits: int = 2048) -> int:
    cap = (1 << max_bits) - 1 if max_bits > 0 else 0
    mode = rng.randrange(5)
    if mode == 0:
        return min(cap, rng.choice([0, 1, 2, (1 << 64) - 1, 1 << 64, (1 << 64) + 1]))
    if mode == 1:
        k = rng.randint(1, max(1, max_bits // 64))
        delta = rng.choice([-2, -1, 0, 1, 2])
        return min(cap, max(0, (1 << (64 * k)) + delta))
    if mode == 2:
        # Sparse limb pattern (triggers Knuth D edge cases)
        n_limbs = rng.randint(1, max(1, max_bits // 64))
        val = 0
        for i in range(n_limbs):
            limb = rng.choice([0, 1, (1 << 63), (1 << 64) - 2, (1 << 64) - 1])
            val |= limb << (64 * i)
        return min(cap, val)
    bits = rng.randint(0, max_bits)
    return rng.getrandbits(bits) if bits > 0 else 0


def rand_int(rng: random.Random, max_bits: int = 2048) -> int:
    u = rand_uint(rng, max_bits)
    return -u if (u != 0 and rng.randrange(2) == 1) else u


def fmt_floor_py(num: int, den: int, digits: int) -> str:
    scale = 10**digits
    q = (num * scale) // den
    sign = "-" if q < 0 else ""
    aq = abs(q)
    return f"{sign}{aq // scale}.{aq % scale:0{digits}d}"


def fmt_ceil_py(num: int, den: int, digits: int) -> str:
    scale = 10**digits
    q = -((-num * scale) // den)
    sign = "-" if q < 0 else ""
    aq = abs(q)
    return f"{sign}{aq // scale}.{aq % scale:0{digits}d}"


def poly_trim(c: list[int]) -> list[int]:
    while c and c[-1] == 0:
        c.pop()
    return c


def poly_mul(a: list[int], b: list[int]) -> list[int]:
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return poly_trim(r)


def poly_str(c: list[int]) -> str:
    c = poly_trim(list(c))
    return f"{len(c)}" + ("" if not c else " " + " ".join(str(x) for x in c))


def run_batch(harness: str, queries: list[str], expected: list[str]) -> None:
    payload = "\n".join(queries) + "\n"
    proc = subprocess.run(
        [harness],
        input=payload,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"fuzz_harness exited {proc.returncode}: {proc.stderr}")
    lines = proc.stdout.splitlines()
    if len(lines) != len(expected):
        raise AssertionError(f"line count mismatch: got {len(lines)} vs expected {len(expected)}")
    for idx, (got, exp) in enumerate(zip(lines, expected)):
        if got != exp:
            raise AssertionError(
                f"Mismatch at query #{idx}:\n  query:    {queries[idx]}\n  got:      {got}\n  expected: {exp}"
            )


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("harness", help="Path to compiled fuzz_harness binary")
    ap.add_argument("--ops", type=int, default=120_000, help="Total operations to fuzz")
    ap.add_argument("--seed", type=int, default=20261213, help="PRNG seed")
    args = ap.parse_args()

    rng = random.Random(args.seed)
    batch_size = 10_000
    done = 0

    while done < args.ops:
        cur = min(batch_size, args.ops - done)
        queries: list[str] = []
        expected: list[str] = []

        for _ in range(cur):
            kind = rng.randrange(13)
            if kind == 0:
                a, b = rand_int(rng, 2048), rand_int(rng, 2048)
                queries.append(f"ADD {a} {b}")
                expected.append(str(a + b))
            elif kind == 1:
                a, b = rand_int(rng, 2048), rand_int(rng, 2048)
                queries.append(f"SUB {a} {b}")
                expected.append(str(a - b))
            elif kind == 2:
                a, b = rand_int(rng, 1024), rand_int(rng, 1024)
                queries.append(f"MUL {a} {b}")
                expected.append(str(a * b))
            elif kind == 3:
                # Unsigned divmod (including Knuth D multi-limb & crafted near-multiples)
                b = rand_uint(rng, 1024) or 1
                if rng.randrange(4) == 0:
                    q_hint = rand_uint(rng, 512)
                    a = max(0, q_hint * b + rng.choice([-1, 0, 1]))
                else:
                    a = rand_uint(rng, 2048)
                q, r = divmod(a, b)
                queries.append(f"DIVMOD_U {a} {b}")
                expected.append(f"{q} {r}")
            elif kind == 4:
                a = rand_int(rng, 1024)
                b = rand_int(rng, 512) or -1
                if b > 0:
                    qf = a // b
                    qc = -((-a) // b)
                else:
                    qf = (-a) // (-b)
                    qc = -((a) // (-b))
                if rng.randrange(2) == 0:
                    queries.append(f"DIV_FLOOR {a} {b}")
                    expected.append(str(qf))
                else:
                    queries.append(f"DIV_CEIL {a} {b}")
                    expected.append(str(qc))
            elif kind == 5:
                a = rand_uint(rng, 1024)
                k = rng.randint(0, 300)
                if rng.randrange(2) == 0:
                    queries.append(f"SHL {a} {k}")
                    expected.append(str(a << k))
                else:
                    queries.append(f"SHR {a} {k}")
                    expected.append(str(a >> k))
            elif kind == 6:
                g0 = rand_uint(rng, 256) or 1
                a = rand_int(rng, 512) * g0
                b = rand_int(rng, 512) * g0
                queries.append(f"GCD {a} {b}")
                expected.append(str(math.gcd(a, b)))
            elif kind == 7:
                a = rand_uint(rng, 1024)
                if rng.randrange(3) == 0:
                    s = rand_uint(rng, 512)
                    a = max(0, s * s + rng.choice([-1, 0, 1]))
                fl = math.isqrt(a)
                cl = fl if fl * fl == a else fl + 1
                queries.append(f"ISQRT {a}")
                expected.append(f"{fl} {cl}")
            elif kind == 8:
                an = rand_int(rng, 192)
                ad = rand_int(rng, 192) or 1
                bn = rand_int(rng, 192)
                bd = rand_int(rng, 192) or 1
                fa = Fraction(an, ad)
                fb = Fraction(bn, bd)
                fs, fd, fm = fa + fb, fa - fb, fa * fb
                cmp_v = -1 if fa < fb else (1 if fa > fb else 0)
                out = (
                    f"{fs.numerator}/{fs.denominator} "
                    f"{fd.numerator}/{fd.denominator} "
                    f"{fm.numerator}/{fm.denominator} "
                    f"{cmp_v}"
                )
                if fb != 0:
                    fq = fa / fb
                    out += f" {fq.numerator}/{fq.denominator}"
                queries.append(f"RAT {an} {ad} {bn} {bd}")
                expected.append(out)
            elif kind == 9:
                n = rand_int(rng, 512)
                d = rand_uint(rng, 512) or 1
                digs = rng.choice([1, 2, 8, 9, 12, 18])
                queries.append(f"FMT_BIG {n} {d} {digs}")
                expected.append(f"{fmt_floor_py(n, d, digs)} {fmt_ceil_py(n, d, digs)}")
            elif kind == 10:
                n = rand_uint(rng, 128)
                d = rand_uint(rng, 128) or 1
                digs = rng.choice([1, 8, 9, 12])
                queries.append(f"FMT_U128 {n} {d} {digs}")
                expected.append(f"{fmt_floor_py(n, d, digs)} {fmt_ceil_py(n, d, digs)}")
            elif kind == 11:
                db = rng.randint(0, 6)
                dq = rng.randint(0, 6)
                b_poly = [rand_int(rng, 96) for _ in range(db)] + [rand_int(rng, 96) or 1]
                q_poly = [rand_int(rng, 96) for _ in range(dq + 1)]
                a_poly = poly_mul(b_poly, q_poly)
                exact = True
                if rng.randrange(3) == 0 and len(b_poly) > 1:
                    a_poly = list(a_poly) if a_poly else [0]
                    a_poly[0] += 1
                    a_poly = poly_trim(a_poly)
                    exact = False
                queries.append(f"POLY_DIV {poly_str(a_poly)} {poly_str(b_poly)}")
                expected.append(f"1 {poly_str(q_poly)}" if exact else "0")
            else:
                np = rng.randint(2, 12)
                ps = PRIMES_62[:np]
                m_tot = 1
                for p in ps:
                    m_tot *= p
                bound = (m_tot - 1) // 2 - 1
                x = rng.randint(-bound, bound)
                rems = [x % p for p in ps]
                queries.append(
                    f"CRT {np} {bound} "
                    + " ".join(str(p) for p in ps)
                    + " "
                    + " ".join(str(r) for r in rems)
                )
                expected.append(str(x))

        run_batch(args.harness, queries, expected)
        done += cur

    print(f"PASS fuzz_against_python ({done:,} exact operations matched Python int/Fraction 100%)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
