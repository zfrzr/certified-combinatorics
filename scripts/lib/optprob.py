"""Shared exact-rational decimal rounding and Markdown patch helpers for teorth/optimizationproblems."""
from __future__ import annotations

import sys
from decimal import ROUND_CEILING, ROUND_FLOOR, Decimal, getcontext
from fractions import Fraction

getcontext().prec = 80

OPTPROB_CONSTANTS_PAGE = "https://teorth.github.io/optimizationproblems/constants/"


def ceil9(x: Fraction) -> str:
    """Return 9-decimal ceiling string of `x`, verified in exact Fraction arithmetic to be 1-ULP tight."""
    getcontext().prec = 80
    d = Decimal(x.numerator) / Decimal(x.denominator)
    out = d.quantize(Decimal("0.000000001"), rounding=ROUND_CEILING)
    f_out = Fraction(int(out * Decimal(10**9)), 10**9)
    assert f_out >= x, f"ceil9 under-approximated {x}"
    assert f_out - Fraction(1, 10**9) < x, f"ceil9 not 1-ULP tight on {x}"
    return str(out)


def floor9(x: Fraction) -> str:
    """Return 9-decimal floor string of `x`, verified in exact Fraction arithmetic to be 1-ULP tight."""
    getcontext().prec = 80
    d = Decimal(x.numerator) / Decimal(x.denominator)
    out = d.quantize(Decimal("0.000000001"), rounding=ROUND_FLOOR)
    f_out = Fraction(int(out * Decimal(10**9)), 10**9)
    assert f_out <= x, f"floor9 over-approximated {x}"
    assert f_out + Fraction(1, 10**9) > x, f"floor9 not 1-ULP tight on {x}"
    return str(out)


def find_once(text: str, needle: str, label: str, prog: str = "apply") -> int:
    """Return unique index of `needle` in `text`, or exit cleanly if missing/duplicated."""
    cnt = text.count(needle)
    if cnt != 1:
        sys.exit(f"{prog}: expected exactly 1 occurrence of {label!r}, found {cnt}")
    return text.index(needle)


def insert_before_once(text: str, anchor: str, addition: str, label: str, prog: str = "apply") -> str:
    """Insert `addition` immediately before the unique occurrence of `anchor` in `text`."""
    idx = find_once(text, anchor, label, prog=prog)
    return text[:idx] + addition + text[idx:]


def insert_after_once(text: str, anchor: str, addition: str, label: str, prog: str = "apply") -> str:
    """Insert `addition` immediately after the unique occurrence of `anchor` in `text`."""
    idx = find_once(text, anchor, label, prog=prog) + len(anchor)
    return text[:idx] + addition + text[idx:]


def replace_once(text: str, old: str, new: str, label: str, prog: str = "apply") -> str:
    """Replace the unique occurrence of `old` with `new` in `text`."""
    find_once(text, old, label, prog=prog)
    return text.replace(old, new, 1)


def section_span(lines: list[str], heading: str, prog: str = "apply") -> tuple[int, int]:
    """Return `[i, j)` indices of lines belonging to the unique Markdown `## ` section `heading`."""
    starts = [n for n, line in enumerate(lines) if line.strip() == heading]
    if len(starts) != 1:
        sys.exit(f"{prog}: expected exactly 1 heading {heading!r}, found {len(starts)}")
    i = starts[0] + 1
    j = next((n for n in range(i, len(lines)) if lines[n].startswith("## ")), len(lines))
    return i, j
