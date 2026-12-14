#!/usr/bin/env python3
"""Exact Wreath-Closure Rational-Tangent Lower-Bound Solver for Av(25314) and Av(31524).

Given exact self-computed series [s_1, ..., s_N] from wreath_enum.cpp:
  1. Inverts F(x) = sum_{n=1}^M s_n x^n modulo y^{M+1} in exact Python integers to obtain
     g(y) = sum_{m=1}^M g_m y^m and simple counts sim_m = ((-1)^{m-1} * 2) - g_m (4 <= m <= M).
  2. Brackets the unique root y* in (0, 1) of phi_M'(y) = 0 with exact rationals
     0 < yL < yR < 1 (yR - yL = 10^-20) satisfying phi_M'(yL) >= 0 and phi_M'(yR) <= 0.
  3. Evaluates the exact rational tangent upper bound X_ub = phi_M(yL) + phi_M'(yL)*(yR - yL)
     in fractions.Fraction and emits a rational lower bound lb_num / lb_den <= 1 / X_ub.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path


def invert_series_exact(s_list: list[int]) -> list[int]:
    """Compute g_1..g_M such that F(g(y)) = y (mod y^{M+1}) in exact int arithmetic."""
    m_max = len(s_list)
    if m_max < 4 or s_list[0] != 1:
        raise ValueError("Expected s_list of length >= 4 with s_1 == 1")

    # Maintain powers g_pow[n][k] = [y^k] g(y)^n for 1 <= n <= M, 0 <= k <= M
    g = [0] * (m_max + 1)
    g[1] = 1
    # pws[n] stores coefficients [0..m_max] of g(y)^n using currently known g[1..m-1]
    pws = [[0] * (m_max + 1) for _ in range(m_max + 1)]
    pws[0][0] = 1
    pws[1][1] = 1

    for m in range(2, m_max + 1):
        # Compute [y^m] g(y)^n for n = 2..m using g[1..m-1]
        for n in range(2, m + 1):
            # g(y)^n = g(y)^{n-1} * g(y); since g[0]=0, only i in 1..m-1 with m-i >= n-1 contribute
            acc = 0
            prev = pws[n - 1]
            for i in range(1, m - n + 2):
                acc += g[i] * prev[m - i]
            pws[n][m] = acc

        total = 0
        for n in range(2, m + 1):
            total += s_list[n - 1] * pws[n][m]
        g[m] = -total
        pws[1][m] = g[m]

    return g[1:]


def eval_phi_exact(y: Fraction, sim_list: list[int]) -> Fraction:
    poly = Fraction(0)
    # Horner from m = M down to 4
    for c in reversed(sim_list):
        poly = poly * y + c
    poly *= y**4
    return (y - y * y) / (1 + y) - poly


def eval_dphi_exact(y: Fraction, sim_list: list[int]) -> Fraction:
    poly = Fraction(0)
    m_max = len(sim_list) + 3
    for idx in range(len(sim_list) - 1, -1, -1):
        m = idx + 4
        poly = poly * y + m * sim_list[idx]
    _ = m_max
    poly *= y**3
    return (1 - 2 * y - y * y) / ((1 + y) * (1 + y)) - poly


def bracket_root_exact(sim_list: list[int], grid_den: int = 10**20) -> tuple[int, int]:
    """Binary search exact integer numerator k in [1, grid_den - 2] with dphi(k/D) >= 0 >= dphi((k+1)/D)."""
    lo = 1
    hi = grid_den - 1
    # At y -> 0+, dphi(0) = 1 > 0; at y = 1/2, (1 - 1 - 1/4)/(9/4) < 0 so root is strictly in (0, 1/2)
    hi = grid_den // 2
    if eval_dphi_exact(Fraction(lo, grid_den), sim_list) < 0:
        raise RuntimeError("Unexpected dphi(1/D) < 0")
    if eval_dphi_exact(Fraction(hi, grid_den), sim_list) > 0:
        raise RuntimeError("Unexpected dphi(1/2) > 0")

    while hi - lo > 1:
        mid = (lo + hi) // 2
        val = eval_dphi_exact(Fraction(mid, grid_den), sim_list)
        if val >= 0:
            lo = mid
        else:
            hi = mid
    return lo, lo + 1


def format_floor_decimal(num: int, den: int, digits: int = 9) -> str:
    scaled = (num * (10**digits)) // den
    whole = scaled // (10**digits)
    frac = scaled % (10**digits)
    return f"{whole}.{frac:0{digits}d}"


def build_certificate(pattern: str, full_s: list[int], m_trunc: int, scale_den: int = 10**12) -> dict:
    if pattern not in ("25314", "31524"):
        raise ValueError(f"Unsupported pattern: {pattern}")
    if m_trunc < 8 or m_trunc > len(full_s):
        raise ValueError(f"Invalid truncation M={m_trunc} (series len={len(full_s)})")

    s_list = [int(x) for x in full_s[:m_trunc]]
    g_list = invert_series_exact(s_list)
    if g_list[0] != 1 or g_list[1] != -2 or g_list[2] != 2:
        raise RuntimeError(f"Unexpected g_1..g_3 = {g_list[:3]}")

    sim_list: list[int] = []
    for m in range(4, m_trunc + 1):
        sign_two = 2 if (m % 2 == 1) else -2  # (-1)^{m-1} * 2
        sim_m = sign_two - g_list[m - 1]
        if sim_m < 0:
            raise RuntimeError(f"Negative simple count sim_{m} = {sim_m}")
        sim_list.append(sim_m)

    grid_den = 10**20
    yL_num, yR_num = bracket_root_exact(sim_list, grid_den)
    yL = Fraction(yL_num, grid_den)
    yR = Fraction(yR_num, grid_den)

    phi_L = eval_phi_exact(yL, sim_list)
    dphi_L = eval_dphi_exact(yL, sim_list)
    dphi_R = eval_dphi_exact(yR, sim_list)
    if not (phi_L > 0 and dphi_L >= 0 and dphi_R <= 0):
        raise RuntimeError("Root bracket verification failed inside solver")

    x_ub = phi_L + dphi_L * (yR - yL)
    # Exact floor lower bound: lb_num / lb_den <= 1 / x_ub = x_ub.denominator / x_ub.numerator
    raw_num = (scale_den * x_ub.denominator) // x_ub.numerator
    g = math.gcd(raw_num, scale_den)
    lb_num = raw_num // g
    lb_den = scale_den // g

    return {
        "schema": "WREATH_CERT_V1",
        "pattern": pattern,
        "M": m_trunc,
        "s_list": s_list,
        "sim_list": sim_list,
        "yL_num": yL_num,
        "yL_den": grid_den,
        "yR_num": yR_num,
        "yR_den": grid_den,
        "lb_num": lb_num,
        "lb_den": lb_den,
        "lb_9": format_floor_decimal(lb_num, lb_den, 9),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Wreath-closure rational-tangent solver")
    parser.add_argument("--series-json", required=True, help="Path to exact_series.json")
    parser.add_argument("--pattern", required=True, choices=["25314", "31524"])
    parser.add_argument("--M", required=True, type=int)
    parser.add_argument("--out", required=True, help="Output certificate JSON path")
    args = parser.parse_args()

    data = json.loads(Path(args.series_json).read_text(encoding="utf-8"))
    cert = build_certificate(args.pattern, data[args.pattern], args.M)
    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")

    print(
        f"SOLVED_WREATH pattern={cert['pattern']} M={cert['M']} "
        f"sim_M={cert['sim_list'][-1]} lb_9={cert['lb_9']} "
        f"num={cert['lb_num']} den={cert['lb_den']}"
    )


if __name__ == "__main__":
    main()
