"""Shared balanced binary PTree / BIdx builders and bit-reversal helpers for Lean 4 certificates."""
from __future__ import annotations


def compute_bidx_paths(lo: int, hi: int, prefix: list[int], out: dict[int, list[int]]) -> None:
    """Populate `out[idx]` with the balanced binary search tree bit-path (0 = left/b0, 1 = right/b1)."""
    if lo > hi:
        return
    mid = (lo + hi) // 2
    out[mid] = list(prefix)
    compute_bidx_paths(lo, mid - 1, prefix + [0], out)
    compute_bidx_paths(mid + 1, hi, prefix + [1], out)


def format_bidx(path: list[int], type_name: str = "BIdx") -> str:
    """Format a 0/1 bit-path as a nested Lean constructor `(BIdx.b0 (BIdx.b1 BIdx.here))`."""
    res = f"{type_name}.here"
    for bit in reversed(path):
        ctor = "b0" if bit in (0, "b0") else "b1"
        res = f"({type_name}.{ctor} {res})"
    return res


def bidx_strings(count: int, type_name: str = "BIdx") -> list[str]:
    """Return formatted Lean bit-index strings for `0 .. count - 1`."""
    paths: dict[int, list[int]] = {}
    compute_bidx_paths(0, count - 1, [], paths)
    return [format_bidx(paths[i], type_name=type_name) for i in range(count)]


def emit_inline_ptree(
    lo: int,
    hi: int,
    node_prefix: str,
    tree_type: str = "PTree",
    indent: int | None = 2,
) -> str:
    """Emit a balanced binary PTree expression over `[lo .. hi]`.

    If `indent` is None, emits a single-line parenthesized expression; otherwise emits a
    multi-line indented expression.
    """
    if indent is None:
        if lo > hi:
            return f"{tree_type}.empty"
        mid = (lo + hi) // 2
        left_s = emit_inline_ptree(lo, mid - 1, node_prefix, tree_type, None)
        right_s = emit_inline_ptree(mid + 1, hi, node_prefix, tree_type, None)
        return f"({tree_type}.node {node_prefix}{mid} {left_s} {right_s})"

    pad = " " * indent
    if lo > hi:
        return f"{pad}{tree_type}.empty"
    mid = (lo + hi) // 2
    left_s = emit_inline_ptree(lo, mid - 1, node_prefix, tree_type, indent + 2)
    right_s = emit_inline_ptree(mid + 1, hi, node_prefix, tree_type, indent + 2)
    return f"{pad}({tree_type}.node {node_prefix}{mid}\n{left_s}\n{right_s})"


def rev_int_bits(x: int, n: int) -> int:
    """Reverse the low `n` bits of non-negative integer `x`."""
    return int(format(x, f"0{n}b")[::-1], 2) if n else 0


def rev_bits_vec(arr, n: int):
    """Vectorized bit-reversal of the low `n` bits of a NumPy uint64 array."""
    import numpy as np

    out = np.zeros_like(arr)
    for i in range(n):
        out |= ((arr >> i) & 1) << (n - 1 - i)
    return out


def fmt_nat_list(xs) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def fmt_bool_list(bs) -> str:
    return "[" + ", ".join("true" if b else "false" for b in bs) + "]"
