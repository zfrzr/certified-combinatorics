#!/usr/bin/env python3
"""Standalone Hardened Wreath-Closure Certificate Checker (zero floats, shares zero code).

Verifies WREATH_CERT_V1 JSON certificates for simple patterns 25314 and 31524:
  1. Independently enumerates Av_n(pattern) for 1 <= n <= 8 by brute force and verifies
     exact match with s_list[0..7] AND exact simple permutation counts sim_list[0..4] (n=4..8).
  2. Verifies sim_m >= 0 for all 4 <= m <= M and exact polynomial composition
     [y^k] F(g(y)) == (1 if k == 1 else 0) for all 1 <= k <= M in pure int arithmetic,
     where g_1 = 1, g_2 = -2, g_3 = 2, and g_m = ((-1)^{m-1} * 2) - sim_m (m >= 4).
  3. Verifies in exact fractions.Fraction arithmetic:
     - 0 < yL < yR < 1
     - phi_M(yL) > 0, phi_M'(yL) >= 0, phi_M'(yR) <= 0
     - X_ub = phi_M(yL) + phi_M'(yL) * (yR - yL) > 0
     - lb_num * X_ub.numerator <= lb_den * X_ub.denominator (exact rational inequality).
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
from itertools import permutations
import json
from pathlib import Path
import subprocess
import sys
import tempfile

EXPECTED_RAW_CPP_SHA256 = "1702f4e14a0bf1287bfb5d9ab83a50719fa56c16c6a2fe8f62d503f0eb14a0a8"


def require_strict_int(val: object, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"FAIL: field '{name}' is not a strict integer")
    return val


def avoids_25314(p: tuple[int, ...]) -> bool:
    n = len(p)
    for i1 in range(n):
        v1 = p[i1]
        for i2 in range(i1 + 1, n):
            v2 = p[i2]
            if v2 <= v1:
                continue
            for i3 in range(i2 + 1, n):
                v3 = p[i3]
                if not (v1 < v3 < v2):
                    continue
                for i4 in range(i3 + 1, n):
                    v4 = p[i4]
                    if not (v4 < v1):
                        continue
                    for i5 in range(i4 + 1, n):
                        v5 = p[i5]
                        if v3 < v5 < v2:
                            return False
    return True


def avoids_31524(p: tuple[int, ...]) -> bool:
    n = len(p)
    for i1 in range(n):
        v1 = p[i1]
        for i2 in range(i1 + 1, n):
            v2 = p[i2]
            if not (v2 < v1):
                continue
            for i3 in range(i2 + 1, n):
                v3 = p[i3]
                if not (v1 < v3):
                    continue
                for i4 in range(i3 + 1, n):
                    v4 = p[i4]
                    if not (v2 < v4 < v1):
                        continue
                    for i5 in range(i4 + 1, n):
                        v5 = p[i5]
                        if v1 < v5 < v3:
                            return False
    return True


def is_simple_perm(p: tuple[int, ...]) -> bool:
    """Return True iff p has no nontrivial interval [i..j] (1 < j-i+1 < n) with max-min == j-i."""
    n = len(p)
    for i in range(n):
        mn = p[i]
        mx = p[i]
        for j in range(i + 1, n):
            if i == 0 and j == n - 1:
                continue
            v = p[j]
            if v < mn:
                mn = v
            if v > mx:
                mx = v
            if mx - mn == j - i:
                return False
    return True


def poly_mul_trunc(a: list[int], b: list[int], deg: int) -> list[int]:
    out = [0] * (deg + 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j in range(deg - i + 1):
            bj = b[j]
            if bj != 0:
                out[i + j] += ai * bj
    return out


def verify_certificate(cert_path: Path) -> str:
    raw = json.loads(cert_path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict):
        raise ValueError("FAIL: top-level JSON is not an object")
    if raw.get("schema") != "WREATH_CERT_V1":
        raise ValueError("FAIL: invalid schema (expected WREATH_CERT_V1)")

    pattern = raw.get("pattern")
    if pattern not in ("25314", "31524"):
        raise ValueError(f"FAIL: unsupported pattern '{pattern}'")

    m_max = require_strict_int(raw.get("M"), "M")
    if m_max < 8 or m_max > 24:
        raise ValueError(f"FAIL: M={m_max} out of valid range [8, 24]")

    s_raw = raw.get("s_list")
    sim_raw = raw.get("sim_list")
    if not isinstance(s_raw, list) or len(s_raw) != m_max:
        raise ValueError("FAIL: s_list must be a list of length M")
    if not isinstance(sim_raw, list) or len(sim_raw) != m_max - 3:
        raise ValueError("FAIL: sim_list must be a list of length M - 3")

    s_list = [require_strict_int(x, f"s_list[{i}]") for i, x in enumerate(s_raw)]
    sim_list = [require_strict_int(x, f"sim_list[{i}]") for i, x in enumerate(sim_raw)]

    for i, sv in enumerate(s_list):
        if sv < 1:
            raise ValueError(f"FAIL: s_{i+1} = {sv} < 1")
    for idx, sm in enumerate(sim_list):
        if sm < 0:
            raise ValueError(f"FAIL: sim_{idx+4} = {sm} < 0")

    # 1. Brute-force check of s_1..s_8 and sim_4..sim_8
    avoids_fn = avoids_25314 if pattern == "25314" else avoids_31524
    # Verify pattern itself is simple of length 5!
    pat_tuple = tuple(int(ch) for ch in pattern)
    if not is_simple_perm(pat_tuple):
        raise ValueError(f"FAIL: pattern {pattern} is not simple")

    for n in range(1, 9):
        cnt_s = 0
        cnt_sim = 0
        for p in permutations(range(1, n + 1)):
            if avoids_fn(p):
                cnt_s += 1
                if n >= 4 and is_simple_perm(p):
                    cnt_sim += 1
        if cnt_s != s_list[n - 1]:
            raise ValueError(f"FAIL: brute-force s_{n} = {cnt_s} != certificate {s_list[n-1]}")
        if n >= 4 and cnt_sim != sim_list[n - 4]:
            raise ValueError(f"FAIL: brute-force sim_{n} = {cnt_sim} != certificate {sim_list[n-4]}")

    # 1b. Standalone raw uncanonicalized IE series verification for ALL 1 <= n <= M (M <= 24):
    # Verify exact SHA-256 of wreath_raw_series_check.cpp and compile fresh from audited source!
    raw_src = Path(__file__).resolve().parent / "wreath_raw_series_check.cpp"
    if not raw_src.is_file():
        raise ValueError(f"FAIL: audited C++ source missing at {raw_src}")
    actual_sha256 = hashlib.sha256(raw_src.read_bytes()).hexdigest()
    if actual_sha256 != EXPECTED_RAW_CPP_SHA256:
        raise ValueError(
            f"FAIL: wreath_raw_series_check.cpp SHA-256 mismatch "
            f"({actual_sha256} != {EXPECTED_RAW_CPP_SHA256})"
        )
    with tempfile.TemporaryDirectory(prefix="wreath_raw_chk_") as tmp_dir:
        tmp_bin = Path(tmp_dir) / "wreath_raw_series_check"
        comp_proc = subprocess.run(
            ["g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", str(raw_src), "-o", str(tmp_bin)],
            capture_output=True,
            text=True,
            check=False,
        )
        if comp_proc.returncode != 0:
            raise ValueError(f"FAIL: compiling wreath_raw_series_check.cpp failed: {comp_proc.stderr.strip()}")
        proc = subprocess.run(
            [str(tmp_bin), pattern, str(m_max)],
            capture_output=True,
            text=True,
            check=False,
        )
    if proc.returncode != 0:
        raise ValueError(f"FAIL: wreath_raw_series_check exited {proc.returncode}: {proc.stderr.strip()}")
    raw_terms = [int(tok) for tok in proc.stdout.strip().split(",") if tok]
    if raw_terms != s_list:
        raise ValueError("FAIL: certificate s_list does not match standalone raw IE series recomputation")

    # 2. Exact polynomial composition [y^k] F(g(y)) == [k == 1] for 1 <= k <= M
    g_poly = [0] * (m_max + 1)
    g_poly[1] = 1
    g_poly[2] = -2
    g_poly[3] = 2
    for m in range(4, m_max + 1):
        sign_two = 2 if (m % 2 == 1) else -2
        g_poly[m] = sign_two - sim_list[m - 4]

    # Evaluate H(y) = sum_{n=1}^M s_n g(y)^n mod y^{M+1} via Horner in exact int
    comp = [0] * (m_max + 1)
    for n in range(m_max, 0, -1):
        comp[0] += s_list[n - 1]
        comp = poly_mul_trunc(comp, g_poly, m_max)

    if comp[0] != 0 or comp[1] != 1:
        raise ValueError("FAIL: composition F(g(y)) failed at degree 0 or 1")
    for k in range(2, m_max + 1):
        if comp[k] != 0:
            raise ValueError(f"FAIL: [y^{k}] F(g(y)) = {comp[k]} != 0")

    # 3. Exact rational concavity / tangent verification in fractions.Fraction
    yL_num = require_strict_int(raw.get("yL_num"), "yL_num")
    yL_den = require_strict_int(raw.get("yL_den"), "yL_den")
    yR_num = require_strict_int(raw.get("yR_num"), "yR_num")
    yR_den = require_strict_int(raw.get("yR_den"), "yR_den")
    lb_num = require_strict_int(raw.get("lb_num"), "lb_num")
    lb_den = require_strict_int(raw.get("lb_den"), "lb_den")

    if yL_den <= 0 or yR_den <= 0 or lb_den <= 0 or lb_num <= 0:
        raise ValueError("FAIL: non-positive denominator or lower-bound numerator")

    yL = Fraction(yL_num, yL_den)
    yR = Fraction(yR_num, yR_den)
    if not (Fraction(0) < yL < yR < Fraction(1)):
        raise ValueError("FAIL: 0 < yL < yR < 1 violated")

    def phi_M(y: Fraction) -> Fraction:
        acc = Fraction(0)
        for m in range(4, m_max + 1):
            acc += sim_list[m - 4] * (y**m)
        return (y - y * y) / (1 + y) - acc

    def dphi_M(y: Fraction) -> Fraction:
        acc = Fraction(0)
        for m in range(4, m_max + 1):
            acc += m * sim_list[m - 4] * (y ** (m - 1))
        return (1 - 2 * y - y * y) / ((1 + y) * (1 + y)) - acc

    phi_yL = phi_M(yL)
    dphi_yL = dphi_M(yL)
    dphi_yR = dphi_M(yR)

    if phi_yL <= 0:
        raise ValueError("FAIL: phi_M(yL) <= 0")
    if dphi_yL < 0:
        raise ValueError("FAIL: phi_M'(yL) < 0")
    if dphi_yR > 0:
        raise ValueError("FAIL: phi_M'(yR) > 0")

    x_ub = phi_yL + dphi_yL * (yR - yL)
    if x_ub <= 0:
        raise ValueError("FAIL: X_ub <= 0")

    # Exact cross-multiplied integer inequality: lb_num / lb_den <= 1 / X_ub
    if lb_num * x_ub.numerator > lb_den * x_ub.denominator:
        raise ValueError("FAIL: lb_num / lb_den > 1 / X_ub")

    trunc9 = (lb_num * 1000000000) // lb_den
    whole = trunc9 // 1000000000
    frac = trunc9 % 1000000000
    return (
        f"PASS pattern={pattern} M={m_max} lb_9={whole}.{frac:09d} "
        f"lb_num={lb_num} lb_den={lb_den}"
    )


def main() -> None:
    if len(sys.argv) != 2:
        print(f"Usage: {sys.argv[0]} <wreath_cert.json>", file=sys.stderr)
        sys.exit(1)
    try:
        msg = verify_certificate(Path(sys.argv[1]))
        print(msg)
    except Exception as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
