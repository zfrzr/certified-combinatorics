"""Write a balanced corner-automaton certificate as Lean 4 files checked by the kernel.

Supports three certificate tracks via `--mode {single,eager,kary}` (default: `single`):
  - `single`: binary single-step balanced corner (`Fast.lean`), CERT = PREFIX,W_HALF,LOG2_S,R
              produced by `single_step_solver`.
  - `eager`:  binary eager-contraction corner (`EagerFast.lean`), CERT = PREFIX,W_HALF,LOG2_S,R
              produced by `export_ecert` from a `.ecert` file.
  - `kary`:   k-ary (1 <= k <= 4) single-step corner (`KaryFast.lean`), CERT = PREFIX,K_ALPHA,W_HALF,S,R
              produced by `export_kcert` from a `.kcert` file.

Usage:
  python3 projects/chvatal-sankoff/scripts/corner_automaton/gen_lean.py \\
      [--mode {single,eager,kary}] [--out-root DIR] CERT NAME [CHUNK [PACK [CHECKS=64]]]

Writes `<out-root>/NAME.lean` and `<out-root>/NAME/{Data*,Nodes*,Table,Check*,Glue*}.lean`
(where `<out-root>` defaults to `<repo>/Stats/Sequences/CornerAutomaton`).
"""
from __future__ import annotations

import argparse
from array import array
import bisect
from pathlib import Path
import sys

for _p in Path(__file__).resolve().parents:
    if (_p / "scripts" / "lib" / "repo.py").exists():
        sys.path.insert(0, str(_p))
        break

from scripts.lib.ptree import rev_bits_vec, rev_int_bits
from scripts.lib.repo import repo_root

try:
    import numpy as np
except ImportError:
    np = None

SUB = 256            # states per literal trie definition
DATA_STATES = 32768  # states per data file
PART = 8000          # definitions or glue theorems per file

# Data and tables are unfolded by the checks, so their bodies are exported; proofs are not.
EXPOSED = "@[expose] public section\n\n"
OPAQUE = "public section\n\n"

FAST_IMPORT = {
    "single": "Stats.Sequences.CornerAutomaton.Fast",
    "eager": "Stats.Sequences.CornerAutomaton.EagerFast",
    "kary": "Stats.Sequences.CornerAutomaton.KaryFast",
}


def load_sorted_trie_entries(
    prefix: str,
    w: int,
    a_chunks: int,
    y_bits: int,
    bk: int,
    pack: int,
    depth_leaf: int,
):
    """Load `PREFIX.{states,W}.u64`, convert keys to MSB-first trie order, and sort."""
    a_bits = a_chunks * w
    L = 1 << bk
    ymask = (1 << y_bits) - 1
    lmask = L - 1

    if np is not None:
        raw_states = np.fromfile(prefix + ".states.u64", dtype=np.uint64)
        W = np.fromfile(prefix + ".W.u64", dtype=np.uint64)
        assert len(raw_states) == len(W) and len(W) > 0
        keyA = raw_states >> np.uint64(y_bits)
        y = raw_states & np.uint64(ymask)
        y_lo = y & np.uint64(lmask)
        y_slot = y >> np.uint64(bk)
        trie_keys = (
            (rev_bits_vec(keyA, a_bits) << np.uint64(y_bits))
            | (rev_bits_vec(y_lo, bk) << np.uint64(pack))
            | y_slot
        )
        order = np.argsort(trie_keys)
        states = trie_keys[order]
        W = W[order]
        max_w = int(W.max())

        def split_fn(lo: int, hi: int, depth: int, pre: int) -> int:
            bound = np.uint64(((pre << 1) | 1) << (depth_leaf - depth - 1 + pack))
            return lo + int(np.searchsorted(states[lo:hi], bound))

        return states, W, max_w, split_fn

    raw_states = array("Q")
    with open(prefix + ".states.u64", "rb") as f:
        raw_states.frombytes(f.read())
    raw_W = array("Q")
    with open(prefix + ".W.u64", "rb") as f:
        raw_W.frombytes(f.read())
    assert len(raw_states) == len(raw_W) and len(raw_W) > 0

    P = 1 << w
    wmask = P - 1
    rev_w_tbl = [rev_int_bits(i, w) for i in range(P)]
    rev_bk_tbl = [rev_int_bits(i, bk) for i in range(L)] if bk <= 16 else None

    pairs = []
    max_w = 0
    for rs, wv in zip(raw_states, raw_W):
        keyA = rs >> y_bits
        y = rs & ymask
        rev_keyA = 0
        for c in range(a_chunks):
            chunk_val = (keyA >> (c * w)) & wmask
            rev_keyA |= rev_w_tbl[chunk_val] << ((a_chunks - 1 - c) * w)
        ylo = y & lmask
        rev_ylo = rev_bk_tbl[ylo] if rev_bk_tbl is not None else rev_int_bits(ylo, bk)
        tk = (rev_keyA << y_bits) | (rev_ylo << pack) | (y >> bk)
        pairs.append((tk, wv))
        if wv > max_w:
            max_w = wv
    del raw_states, raw_W

    pairs.sort(key=lambda p: p[0])
    states = [p[0] for p in pairs]
    W = [p[1] for p in pairs]
    del pairs

    def split_fn(lo: int, hi: int, depth: int, pre: int) -> int:
        bound = ((pre << 1) | 1) << (depth_leaf - depth - 1 + pack)
        return bisect.bisect_left(states, bound, lo, hi)

    return states, W, max_w, split_fn


def format_summary_module(
    *,
    mode: str,
    name: str,
    imports: str,
    head: str,
    foot: str,
    glue_tail: list[str],
    n_states: int,
    ka: int,
    w: int,
    a_bits: int,
    bk: int,
    pack: int,
    wb: int,
    L: int,
    P: int,
    mask: int,
    S: int,
    R: int,
    K: int,
    rate_trunc: str,
) -> str:
    gen_cmd = "projects/chvatal-sankoff/scripts/corner_automaton/gen_lean.py"
    if mode != "single":
        gen_cmd += f" --mode {mode}"
    glue_block = "\n".join(glue_tail)

    if mode == "single":
        return (
            "module\n\n"
            + imports
            + f"""
/-!
# Balanced corner-automaton certificate of width W = {2 * w} (leg length w = {w})

Generated by `{gen_cmd}`; do not edit by hand.
{n_states} stored canonical states, S = {S}, R = {R}, K = {K}, truncated 2R/S = {rate_trunc}.
-/

"""
            + OPAQUE
            + head
            + glue_block
            + f"""

theorem cert : CornerCert {S} {R} {K}
    (memCorner {w} {a_bits} {bk} {wb} {1 << wb} {L} {P} {mask} T_)
    (uCorner {a_bits} {bk} {wb} {1 << wb} {L} {P} {mask} T_) :=
  cornerCert_of_checkF (kk := {pack}) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c_

theorem start : ∀ x y, x.length = {w} → y.length = {w} →
    memCorner {w} {a_bits} {bk} {wb} {1 << wb} {L} {P} {mask} T_ x y
      (List.replicate {w} 0) (List.replicate {w} 0) :=
  start_of_cornerCheckF (by decide) (by decide) (by decide) (by decide +kernel)

/-- For `m ≥ n + {w}`: summed over all pairs of binary strings of length `m`, the largest LCS of
two prefixes with `n + {2 * w}` letters altogether is at least `({R} / {S}) * n - {K} / {S}` on average.
Truncated rate `2 * {R} / {S} = {rate_trunc}`. -/
theorem lower_bound (n m : Nat) (h : n + {w} ≤ m) :
    2 ^ (2 * m) * ({R} * n) ≤
      {S} * (sumStr 2 m fun X => sumStr 2 m fun Y =>
        diagMax (n + {2 * w}) fun i j => lcs (X.take i) (Y.take j)) + 2 ^ (2 * m) * {K} :=
  cert.lower {w} start n m h

/-- Asymptotic lower bound on expected LCS length `E[L_m] / m` completely inside Lean 4 core:
for every rational `p / q < 2 * {R} / {S}` (truncated `{rate_trunc}`), eventually `E[L_m] / m ≥ p / q`. -/
theorem asymptotic_lower {{p q : Nat}} (hq : 0 < q) (hlt : p * {S} < 2 * {R} * q) :
    ∃ N, ∀ m, N ≤ m → p * 2 ^ (2 * m) * m ≤ q * total 2 m :=
  cert.asymptotic_total_lower {w} start (by decide) hq hlt
"""
            + foot
        )

    if mode == "eager":
        return (
            "module\n\n"
            + imports
            + f"""
/-!
# Eager-contraction balanced corner certificate of width W = {2 * w} (leg length w = {w})

Generated by `{gen_cmd}`; do not edit by hand.
{n_states} stored canonical balanced states, S = {S}, R = {R}, K = {K}, truncated 2R/S = {rate_trunc}.
-/

"""
            + OPAQUE
            + head
            + glue_block
            + f"""

theorem cert : EagerCornerCert {w} {S} {R} {K}
    (memCorner {w} {a_bits} {bk} {wb} {1 << wb} {L} {P} {mask} T_)
    (uCorner {a_bits} {bk} {wb} {1 << wb} {L} {P} {mask} T_) :=
  eagerCornerCert_of_checkF (kk := {pack}) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c_

theorem start : ∀ x y, x.length = {w} → y.length = {w} →
    memCorner {w} {a_bits} {bk} {wb} {1 << wb} {L} {P} {mask} T_ x y
      (List.replicate {w} 0) (List.replicate {w} 0) :=
  start_of_cornerCheckF (by decide) (by decide) (by decide) (by decide +kernel)

/-- Finite diagonal-maximum lower bound (lifted via `EagerCornerCert.lower`).
Truncated rate `2 * {R} / {S} = {rate_trunc}`. -/
theorem lower_bound (n m : Nat) (h : n + {w} ≤ m) :
    2 ^ (2 * m) * ((2 ^ {w} * {R}) * n) ≤
      (2 ^ {w} * {S}) * (sumStr 2 m fun X => sumStr 2 m fun Y =>
        diagMax (n + {2 * w}) fun i j => lcs (X.take i) (Y.take j)) +
      2 ^ (2 * m) * (2 ^ {w} * {K} + 2 ^ ({w} - 1) * {S} + {w} * 2 ^ {w} * {R}) :=
  cert.lower start n m h

/-- Asymptotic lower bound on expected LCS length `E[L_m] / m` completely inside Lean 4 core:
for every rational `p / q < 2 * {R} / {S}` (truncated `{rate_trunc}`), eventually `E[L_m] / m ≥ p / q`. -/
theorem asymptotic_lower {{p q : Nat}} (hq : 0 < q) (hlt : p * {S} < 2 * {R} * q) :
    ∃ N, ∀ m, N ≤ m → p * 2 ^ (2 * m) * m ≤ q * total 2 m :=
  cert.asymptotic_total_lower start (by decide) hq hlt
"""
            + foot
        )

    return (
        "module\n\n"
        + imports
        + f"""
/-!
# {ka}-ary balanced corner certificate of width W = {2 * w} (leg length w = {w})

Generated by `{gen_cmd}`; do not edit by hand.
{n_states} stored canonical states, k = {ka}, S = {S}, R = {R}, K = {K}, truncated R/S = {rate_trunc}.
-/

"""
        + OPAQUE
        + head
        + glue_block
        + f"""

theorem cert : KaryCornerCert {ka} {S} {R} {K}
    (memKary {ka} {w} {a_bits} {bk} {wb} {1 << wb} {L} {P} T_)
    (uKary {ka} {w} {a_bits} {bk} {wb} {1 << wb} {L} {P} T_) :=
  karyCornerCert_of_checkF (kk := {pack}) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) c_

theorem start : ∀ x y : List (Fin {ka}), x.length = {w} → y.length = {w} →
    memKary {ka} {w} {a_bits} {bk} {wb} {1 << wb} {L} {P} T_ x y
      (List.replicate {w} 0) (List.replicate {w} 0) :=
  start_of_karyCheckF (by decide +kernel)

/-- Finite diagonal-maximum lower bound over `Fin {ka}` (Proposition 8.1).
Truncated rate `{R} / {S} = {rate_trunc}`. -/
theorem lower_bound (n m : Nat) (h : n + {w} ≤ m) :
    {ka} ^ (2 * m) * ({R} * n) ≤
      2 * {S} * (sumStr {ka} m fun X => sumStr {ka} m fun Y =>
        diagMax (n + {2 * w}) fun i j => lcs (X.take i) (Y.take j)) +
      {ka} ^ (2 * m) * {K} :=
  cert.lower {w} start n m h

/-- Asymptotic lower bound on expected {ka}-ary LCS length `E[L_{{m,{ka}}}] / m` completely inside
Lean 4 core: for every rational `p / q < {R} / {S}` (truncated `{rate_trunc}`), eventually
`E[L_{{m,{ka}}}] / m ≥ p / q`. -/
theorem asymptotic_lower {{p q : Nat}} (hq : 0 < q) (hlt : p * {S} < {R} * q) :
    ∃ N, ∀ m, N ≤ m → p * {ka} ^ (2 * m) * m ≤ q * total {ka} m :=
  cert.asymptotic_total_lower {w} start (by decide) (by decide) hq hlt
"""
        + foot
    )


def main() -> None:
    ap = argparse.ArgumentParser(description="Emit Lean 4 balanced corner-automaton certificate.")
    ap.add_argument(
        "--mode",
        choices=("single", "eager", "kary"),
        default="single",
        help="Certificate track: single (default), eager, or kary.",
    )
    ap.add_argument(
        "--out-root",
        type=Path,
        default=None,
        help="Output directory (defaults to <repo>/Stats/Sequences/CornerAutomaton).",
    )
    ap.add_argument(
        "cert",
        help="PREFIX,W_HALF,LOG2_S,R (single/eager) or PREFIX,K_ALPHA,W_HALF,S,R (kary)",
    )
    ap.add_argument("name", help="Target module name under Stats/Sequences/CornerAutomaton/")
    ap.add_argument("chunk", nargs="?", type=int, default=None)
    ap.add_argument("pack", nargs="?", type=int, default=None)
    ap.add_argument("checks", nargs="?", type=int, default=64)
    args = ap.parse_args()

    mode = args.mode
    out_root = (
        args.out_root.resolve()
        if args.out_root is not None
        else repo_root() / "Stats" / "Sequences" / "CornerAutomaton"
    )

    if mode == "kary":
        prefix, ka_, w_, s_, r_ = args.cert.split(",")
        ka = int(ka_)
        w = int(w_)
        S = int(s_)
        R = int(r_)
        a_chunks = 4
        y_bits = 2 * w
        assert 1 <= ka <= 4
    else:
        prefix, w_, logs_, r_ = args.cert.split(",")
        ka = 2
        w = int(w_)
        S = 1 << int(logs_)
        R = int(r_)
        a_chunks = 3
        y_bits = w

    name = args.name
    chunk = args.chunk if args.chunk is not None else (1024 if mode == "single" else 512)
    pack = args.pack if args.pack is not None else min(y_bits, 8, chunk.bit_length() - 1)
    checks = args.checks
    assert 2 <= pack <= y_bits and (1 << pack) <= chunk

    a_bits = a_chunks * w
    bk = y_bits - pack
    depth_leaf = a_bits + bk
    P = 1 << w
    P2 = P * P
    P2w = 1 << (w + 1)
    mask = P - 1
    H = 1 << (w - 1)
    Q4 = 1 << (2 * (w - 1))
    L = 1 << bk

    states, W, max_w, split = load_sorted_trie_entries(
        prefix, w, a_chunks, y_bits, bk, pack, depth_leaf
    )
    K = max_w >> 2
    wb = max_w.bit_length()
    smask = (1 << pack) - 1

    mod = f"Stats.Sequences.CornerAutomaton.{name}"
    out = out_root / name
    out.mkdir(parents=True, exist_ok=True)
    for f in out.glob("*.lean"):
        f.unlink()

    if mode == "single":
        step = f"stepCorner {a_bits} {bk} {S} {R} {K} {wb} {1 << wb} {L} {P} {P2} {mask} {H} T_"
    elif mode == "eager":
        step = (
            f"stepEagerCorner {w} {a_bits} {bk} {S} {R} {K} {wb} {1 << wb} "
            f"{L} {P} {P2} {P2w} {mask} {H} T_"
        )
    else:
        step = (
            f"stepKaryCorner {ka} {w} {a_bits} {bk} {S} {R} {K} {wb} {1 << wb} "
            f"{L} {P} {P2} {H} {Q4} T_"
        )

    def lit(lo: int, hi: int, depth: int, pre: int) -> str:
        if lo == hi:
            return "(leaf 0)"
        if depth == depth_leaf:
            v = 0
            for i in range(lo, hi):
                v |= int(W[i]) << ((int(states[i]) & smask) * wb)
            return f"(leaf {hex(v)})"
        mid = split(lo, hi, depth, pre)
        return f"(node {lit(lo, mid, depth + 1, pre << 1)} {lit(mid, hi, depth + 1, (pre << 1) | 1)})"

    def bits(depth: int, pre: int) -> str:
        return format(pre, f"0{depth}b") if depth else ""

    def where(depth: int, pre: int) -> str:
        if depth <= a_bits:
            return f"{a_bits - depth} {rev_int_bits(pre, depth)} {1 << depth}"
        low = depth - a_bits
        return (
            f"{rev_int_bits(pre >> low, a_bits)} {depth_leaf - depth} "
            f"{rev_int_bits(pre & ((1 << low) - 1), low)} {1 << low}"
        )

    def at(depth: int, pre: int) -> str:
        ws = where(depth, pre).split()
        tr = f"T_{bits(depth, pre)}"
        return (
            f"CA {ws[0]} {tr} {ws[1]} {ws[2]}"
            if depth <= a_bits
            else f"CB {ws[0]} {ws[1]} {tr} {ws[2]} {ws[3]}"
        )

    head = f"namespace Stats.Sequences.{name}\nopen Trie (node leaf)\n\n"
    foot = f"\nend Stats.Sequences.{name}\n"
    fast_imp = FAST_IMPORT[mode]
    ndata, cur, cur_n = 0, [], 0

    def flush() -> None:
        nonlocal ndata, cur, cur_n
        (out / f"Data{ndata}.lean").write_text(
            f"module\n\npublic import {fast_imp}\n\n" + EXPOSED + head + "\n".join(cur) + "\n" + foot
        )
        ndata, cur, cur_n = ndata + 1, [], 0

    table, evals, glue = [], [], []

    def emit(lo: int, hi: int, depth: int, pre: int, in_chunk: bool) -> str | None:
        nonlocal cur, cur_n
        if lo == hi:
            return None
        nm = f"T_{bits(depth, pre)}"
        n = hi - lo
        is_chunk = n <= chunk and not in_chunk
        if ((in_chunk or is_chunk) and n <= SUB) or depth == depth_leaf:
            cur.append(f"def {nm} : Trie := {lit(lo, hi, depth, pre)}")
            cur_n += n
        else:
            mid = split(lo, hi, depth, pre)
            c0 = emit(lo, mid, depth + 1, pre << 1, in_chunk or is_chunk)
            c1 = emit(mid, hi, depth + 1, (pre << 1) | 1, in_chunk or is_chunk)
            line = f"def {nm} : Trie := node {c0 or '(leaf 0)'} {c1 or '(leaf 0)'}"
            if in_chunk or is_chunk:
                cur.append(line)
            else:
                table.append(line)
                kind = "A" if depth < a_bits else "B"
                sub = [
                    f"c_{bits(depth + 1, (pre << 1) | i)}"
                    if c
                    else f"(c{kind}_empty {where(depth + 1, (pre << 1) | i)})"
                    for i, c in enumerate((c0, c1))
                ]
                ws = where(depth, pre).split()
                if depth < a_bits:
                    proof = (
                        f"cA_node (n := {a_bits - depth - 1}) (z := {c0 or '(leaf 0)'}) "
                        f"(o := {c1 or '(leaf 0)'}) (pre := {ws[1]}) (wt := {ws[2]}) {sub[0]} {sub[1]}"
                    )
                else:
                    d, tpre, twt = (ws[1], 0, 1) if depth == a_bits else (ws[0], ws[2], ws[3])
                    proof = (
                        f"cB_node (d := {d}) (n := {depth_leaf - depth - 1}) (z := {c0 or '(leaf 0)'}) "
                        f"(o := {c1 or '(leaf 0)'}) (pre := {tpre}) (wt := {twt}) {sub[0]} {sub[1]}"
                    )
                    if depth == a_bits:
                        proof = f"cA_leaf ({proof})"
                glue.append(f"theorem c_{bits(depth, pre)} : {at(depth, pre)} :=\n  {proof}")
        if is_chunk:
            kind = "A" if depth <= a_bits else "B"
            evals.append(
                f"theorem c_{bits(depth, pre)} : {at(depth, pre)} := c{kind}_all (by decide +kernel)"
            )
        if (is_chunk or not in_chunk) and cur_n >= DATA_STATES:
            flush()
        return nm

    sys.setrecursionlimit(20000)
    emit(0, len(states), 0, 0, False)
    if cur:
        flush()

    par = f"{wb} {1 << wb} {pack - 2}"
    ntab = max(1, (len(table) + PART - 1) // PART)
    for i in range(ntab - 1):
        imp = (
            f"public import {mod}.Nodes{i - 1}\n"
            if i
            else "".join(f"public import {mod}.Data{j}\n" for j in range(ndata))
        )
        (out / f"Nodes{i}.lean").write_text(
            "module\n\n" + imp + "\n" + EXPOSED + head + "\n".join(table[i * PART : (i + 1) * PART]) + "\n" + foot
        )

    (out / "Table.lean").write_text(
        "module\n\n"
        + (
            f"public import {mod}.Nodes{ntab - 2}\n"
            if ntab > 1
            else "".join(f"public import {mod}.Data{i}\n" for i in range(ndata))
        )
        + "\n"
        + EXPOSED
        + head
        + "\n".join(table[(ntab - 1) * PART :])
        + "\n\n"
        + f'local notation "Φ" => {step}\n\n'
        + "theorem F_zero (d a p i : Nat) : Φ d a p i 0 = 0 := rfl\n\n"
        + f"def CA (n : Nat) (tr : Trie) (pre wt : Nat) : Prop := ChunkA {bk} {pack} {wb} Φ n tr pre wt\n\n"
        + f"def CB (d n : Nat) (tr : Trie) (pre wt : Nat) : Prop := ChunkB {pack} {wb} (Φ d) n tr pre wt\n\n"
        + "theorem cA_all {n : Nat} {tr : Trie} {pre wt : Nat}\n"
        + f"    (h : allA {par} {bk} Φ n tr pre wt = 0) : CA n tr pre wt :=\n"
        + "  chunkA_of_all rfl rfl F_zero _ _ _ _ h\n\n"
        + "theorem cB_all {d n : Nat} {tr : Trie} {pre wt : Nat}\n"
        + f"    (h : allB {par} (Φ d) n tr pre wt = 0) : CB d n tr pre wt :=\n"
        + "  chunkB_of_all rfl rfl (F_zero d) _ _ _ _ h\n\n"
        + "theorem cA_node {n : Nat} {z o : Trie} {pre wt : Nat} (h0 : CA n z pre (wt * 2))\n"
        + "    (h1 : CA n o (pre + wt) (wt * 2)) : CA (n + 1) (node z o) pre wt :=\n"
        + "  chunkA_node h0 h1\n\n"
        + "theorem cB_node {d n : Nat} {z o : Trie} {pre wt : Nat} (h0 : CB d n z pre (wt * 2))\n"
        + "    (h1 : CB d n o (pre + wt) (wt * 2)) : CB d (n + 1) (node z o) pre wt :=\n"
        + "  chunkB_node h0 h1\n\n"
        + "theorem cA_empty (n pre wt : Nat) : CA n (leaf 0) pre wt := chunkA_empty F_zero n pre wt\n\n"
        + "theorem cB_empty (d n pre wt : Nat) : CB d n (leaf 0) pre wt := chunkB_empty (F_zero d) n pre wt\n\n"
        + f"theorem cA_leaf {{tr : Trie}} {{pre wt : Nat}} (h : CB pre {bk} tr 0 1) : CA 0 tr pre wt :=\n"
        + "  chunkA_leaf h\n"
        + foot
    )

    nfiles = (len(evals) + checks - 1) // checks
    for i in range(nfiles):
        (out / f"Check{i}.lean").write_text(
            f"module\n\npublic import {mod}.Table\n\n"
            + OPAQUE
            + head
            + "\n".join(evals[i * checks : (i + 1) * checks])
            + "\n"
            + foot
        )

    nglue = max(1, (len(glue) + PART - 1) // PART)
    for i in range(nglue - 1):
        imp = (
            f"public import {mod}.Glue{i - 1}\n"
            if i
            else "".join(f"public import {mod}.Check{j}\n" for j in range(nfiles))
        )
        (out / f"Glue{i}.lean").write_text(
            "module\n\n" + imp + "\n" + OPAQUE + head + "\n".join(glue[i * PART : (i + 1) * PART]) + "\n" + foot
        )
    glue_tail = glue[(nglue - 1) * PART :]

    rate_num = R if mode == "kary" else 2 * R
    q_trunc = (rate_num * 10**9) // S
    rate_trunc = f"{q_trunc // 10**9}.{q_trunc % 10**9:09d}"

    summary_imports = (
        f"public import {mod}.Glue{nglue - 2}\n"
        if nglue > 1
        else "".join(f"public import {mod}.Check{i}\n" for i in range(nfiles))
    )
    (out_root / f"{name}.lean").write_text(
        format_summary_module(
            mode=mode,
            name=name,
            imports=summary_imports,
            head=head,
            foot=foot,
            glue_tail=glue_tail,
            n_states=len(states),
            ka=ka,
            w=w,
            a_bits=a_bits,
            bk=bk,
            pack=pack,
            wb=wb,
            L=L,
            P=P,
            mask=mask,
            S=S,
            R=R,
            K=K,
            rate_trunc=rate_trunc,
        )
    )

    prefix_msg = f"{name}: k={ka} " if mode == "kary" else f"{name}: "
    print(
        f"{prefix_msg}W={2 * w} (w={w}) states={len(states)} S={S} R={R} K={K} "
        f"trunc_rate={rate_trunc} pack={pack} bk={bk} wb={wb} evaluations={len(evals)} "
        f"data_files={ndata} check_files={nfiles}"
    )


if __name__ == "__main__":
    main()
