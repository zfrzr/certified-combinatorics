#!/usr/bin/env python3
"""
Unified Lean 4 Collatz-Wielandt certificate generator for simple length-5 patterns
`25314` and `31524` (`Av(31524) ≅ Av(35142)` via complement) in both `raw` and `canon` modes.

Supports single-file chunked `PTree` modules (`CertK5.lean`, `CertCanonK6.lean`) and
optional multi-file parallel chunked mode (`--multi-file`) verified via `decide +kernel`
in pure Lean 4 core (zero Mathlib, zero `sorry`, zero `native_decide`).
"""
from __future__ import annotations

import argparse
import json
import math
import sys
from pathlib import Path

for _p in Path(__file__).resolve().parents:
    if (_p / "scripts" / "lib" / "repo.py").exists():
        if str(_p) not in sys.path:
            sys.path.insert(0, str(_p))
        break

from scripts.lib.ptree import bidx_strings, emit_inline_ptree, fmt_bool_list, fmt_nat_list
from scripts.lib.repo import repo_root  # noqa: F401

INF = 99
OPS = ("F", "L", "R", "M")


def map_div(op: str, s: int, d: int) -> int:
    if op == "F":
        return d if d <= s else d - 1
    if op == "M":
        return d if d <= s else d + 1
    return d


def new_dv(op: str, s: int) -> int:
    return s if op in ("F", "L") else s + 1


def slot_src(op: str, s: int, na: int) -> int:
    if op == "F":
        return na if na < s else na + 1
    if op in ("L", "R"):
        return na
    return na if na <= s else na - 1


def raw_step_25314(K: int, st: tuple, s: int, op: str):
    m, r1, md2, md1 = st
    if not (0 <= s < m):
        return ("invalid", None)
    for a in range(s):
        if md1[a] <= s:
            return ("invalid", None)
    if op == "M" and m + 1 > K:
        return ("invalid", None)
    if op == "F" and m == 1:
        return ("done", None)
    if op == "F":
        if m < 2:
            return ("invalid", None)
        m_new = m - 1
    elif op in ("L", "R"):
        m_new = m
    else:
        m_new = m + 1

    dv = new_dv(op, s)
    r1_n = [False] * (m_new + 1)
    md2_n = [INF] * (m_new + 1)
    md1_n = [INF] * m_new

    for d in range(m + 1):
        nd = map_div(op, s, d)
        if r1[d]:
            r1_n[nd] = True
        od2 = md2[d]
        if od2 < INF:
            nd2 = map_div(op, s, od2)
            if nd2 < nd and nd2 < md2_n[nd]:
                md2_n[nd] = nd2

    for na in range(m_new):
        oa = slot_src(op, s, na)
        od1 = md1[oa]
        if od1 < INF:
            nd1 = map_div(op, s, od1)
            if na < nd1 and nd1 < md1_n[na]:
                md1_n[na] = nd1

    for od1 in range(s + 1, m + 1):
        nd1 = map_div(op, s, od1)
        od2 = md2[od1]
        if od2 < INF:
            nd2 = map_div(op, s, od2)
            if nd2 < dv:
                for na in range(nd2, dv):
                    if nd1 < md1_n[na]:
                        md1_n[na] = nd1
        if r1[od1] and dv < nd1:
            if dv < md2_n[nd1]:
                md2_n[nd1] = dv

    if 1 <= dv <= m_new - 1:
        r1_n[dv] = True
    r1_n[0] = False
    r1_n[m_new] = False
    for d in (0, m_new):
        md2_n[d] = INF
    for d in range(1, m_new):
        if md2_n[d] >= d:
            md2_n[d] = INF
    for na in range(m_new):
        if md1_n[na] <= na or md1_n[na] >= m_new:
            md1_n[na] = INF

    return ("state", (m_new, tuple(r1_n), tuple(md2_n), tuple(md1_n)))


def canon_md1_pass_25314(m: int, md2: tuple[int, ...], md1: tuple[int, ...]) -> tuple[int, ...]:
    out = []
    for a in range(m):
        best = md1[a]
        for b in range(a + 1, m):
            d = md1[b]
            if d < INF and d < len(md2) and md2[d] <= a and d < best:
                best = d
        out.append(best)
    return tuple(out)


def adv_md2_25314(m: int, md1: tuple[int, ...], d: int, c: int) -> int:
    for _ in range(d):
        if c < d and c < m and md1[c] <= d:
            c += 1
        else:
            break
    return c if c < d else INF


def canon_25314(st: tuple) -> tuple:
    m, r1, md2, md1 = st
    for _ in range(m + 1):
        nxt_md1 = canon_md1_pass_25314(m, md2, md1)
        if nxt_md1 == md1:
            break
        md1 = nxt_md1
    md2_new = tuple(
        adv_md2_25314(m, md1, d, md2[d]) if (1 <= d < m) else md2[d]
        for d in range(m + 1)
    )
    return (m, r1, md2_new, md1)


def raw_step_35142(K: int, st: tuple, s: int, op: str):
    m, r1, mx2, mask54 = st
    if not (0 <= s < m):
        return ("invalid", None)
    if any(mask54[s][a] for a in range(s)):
        return ("invalid", None)
    if op == "M" and m + 1 > K:
        return ("invalid", None)
    if op == "F" and m == 1:
        return ("done", None)
    if op == "F":
        if m < 2:
            return ("invalid", None)
        m_new = m - 1
    elif op in ("L", "R"):
        m_new = m
    else:
        m_new = m + 1

    dv = new_dv(op, s)
    r1_f = tuple(
        (nd == dv or any(map_div(op, s, d) == nd and r1[d] for d in range(m + 1)))
        if 1 <= nd < m_new
        else False
        for nd in range(m_new + 1)
    )
    mx2_f = []
    for nd in range(m_new + 1):
        if 1 <= nd < m_new:
            m1 = max(
                [
                    map_div(op, s, mx2[d])
                    if (map_div(op, s, d) == nd and mx2[d] > 0 and map_div(op, s, mx2[d]) > nd)
                    else 0
                    for d in range(m + 1)
                ],
                default=0,
            )
            m2 = max(
                [
                    dv
                    if (map_div(op, s, od1) == nd and r1[od1] and dv > nd)
                    else 0
                    for od1 in range(s + 1)
                ],
                default=0,
            )
            v = max(m1, m2)
            mx2_f.append(v if (nd < v <= m_new) else 0)
        else:
            mx2_f.append(0)

    mask54_f = []
    for nb in range(m_new):
        ob = slot_src(op, s, nb)
        row = []
        for na in range(nb):
            oa = slot_src(op, s, na)
            b1 = mask54[ob][oa] if oa < len(mask54[ob]) else False
            b2 = any(
                mx2[od1] > 0 and (dv <= na < map_div(op, s, od1) <= nb < map_div(op, s, mx2[od1]))
                for od1 in range(s + 1, m + 1)
            )
            row.append(b1 or b2)
        mask54_f.append(tuple(row))

    return ("state", (m_new, r1_f, tuple(mx2_f), tuple(mask54_f)))


def canon_pass_35142(st: tuple) -> tuple:
    m, r1, mx2, mask54 = st
    mx2_1 = []
    for d in range(m + 1):
        cur = mx2[d]
        if 1 <= d < m and d < cur:
            best = max([mx2[e] for e in range(m) if d < e <= cur], default=0)
            mx2_1.append(max(cur, best))
        else:
            mx2_1.append(cur)
    mask54_1 = []
    for b in range(m):
        row = []
        for a in range(b):
            old_ba = mask54[b][a]
            r2 = any(mask54[b][mid] and mask54[mid][a] for mid in range(a + 1, b))
            r3 = (a >= 1) and any(
                (a < d <= b < mx2[d]) and any(mask54[a][c] and mask54[b][c] for c in range(a))
                for d in range(1, m)
            )
            row.append(old_ba or r2 or r3)
        mask54_1.append(tuple(row))
    return (m, r1, tuple(mx2_1), tuple(mask54_1))


def canon_35142(st: tuple) -> tuple:
    m = st[0]
    for _ in range(2 * m * m + 2):
        nxt = canon_pass_35142(st)
        if nxt == st:
            return st
        st = nxt
    return st


def load_certificate(
    in_path: Path, pattern: str, mode: str, use_1e8: bool
) -> tuple[int, int, int, list[tuple], list[int]]:
    text = in_path.read_text(encoding="utf-8")
    stripped = text.lstrip()
    if stripped.startswith("{"):
        if pattern != "25314" or mode != "raw":
            raise ValueError("JSON bundle input is only supported for --pattern 25314 --mode raw")
        data = json.loads(text)
        K = int(data["K"])
        raw_states = data["raw_states"]
        M = len(raw_states)
        assert M == data["num_raw"]
        p_raw = int(data["p_1e8"] if use_1e8 else data["p"])
        q_raw = int(data["q_1e8"] if use_1e8 else data["q"])
        canon_v = data["canon_v_1e8"] if use_1e8 else data["canon_v"]
        raw_to_canon = data["raw_to_canon"]
        g = math.gcd(p_raw, q_raw)
        p, q = p_raw // g, q_raw // g
        states = [
            (
                int(st["m"]),
                tuple(bool(x) for x in st["r1"]),
                tuple(int(x) for x in st["md2"]),
                tuple(int(x) for x in st["md1"]),
            )
            for st in raw_states
        ]
        weights = [int(canon_v[raw_to_canon[i]]) for i in range(M)]
        return K, p, q, states, weights

    if use_1e8:
        raise ValueError("--use-1e8 is only applicable to JSON bundle input")

    toks = text.split()
    it = iter(toks)
    magic = next(it)
    expected_magic = f"IE{pattern}_CERT_V1"
    assert magic == expected_magic, f"Expected header {expected_magic}, got {magic}"
    file_mode = next(it)
    assert file_mode == mode.upper(), f"Expected {mode.upper()} mode, got {file_mode}"
    K = int(next(it))
    M = int(next(it))
    p_raw = int(next(it))
    q_raw = int(next(it))
    g = math.gcd(p_raw, q_raw)
    p, q = p_raw // g, q_raw // g

    states = []
    weights = []
    for i in range(M):
        m = int(next(it))
        r1 = tuple(bool(int(next(it))) for _ in range(m + 1))
        if pattern == "25314":
            md2 = tuple(int(next(it)) for _ in range(m + 1))
            md1 = tuple(int(next(it)) for _ in range(m))
            w = int(next(it))
            st = (m, r1, md2, md1)
            if mode == "canon":
                assert canon_25314(st) == st, f"Non-canonical 25314 state at {i}"
        else:
            mx2 = tuple(int(next(it)) for _ in range(m + 1))
            mask54 = []
            for b in range(m):
                msk = int(next(it))
                mask54.append(tuple(bool((msk >> a) & 1) for a in range(b)))
            w = int(next(it))
            st = (m, r1, mx2, tuple(mask54))
            if mode == "canon":
                assert canon_35142(st) == st, f"Non-canonical 35142 state at {i}"
        states.append(st)
        weights.append(w)

    extra = list(it)
    assert not extra, f"Unexpected trailing tokens: {extra[:5]}"
    return K, p, q, states, weights


def format_state_lean(pattern: str, st: tuple) -> str:
    if pattern == "25314":
        m, r1, md2, md1 = st
        return f"(RawState25314.mk {m} {fmt_bool_list(r1)} {fmt_nat_list(md2)} {fmt_nat_list(md1)})"
    m, r1, mx2, mask54 = st
    mask54_s = "[" + ", ".join(fmt_bool_list(row) for row in mask54) + "]"
    return f"(RawState35142.mk {m} {fmt_bool_list(r1)} {fmt_nat_list(mx2)} {mask54_s})"


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--pattern", choices=["25314", "31524"], required=True)
    ap.add_argument("--mode", choices=["raw", "canon"], required=True)
    ap.add_argument("--input", required=True, help="Path to IE*_CERT_V1 .cert (or JSON) file")
    ap.add_argument("--output", required=True, help="Output .lean file path")
    ap.add_argument(
        "--split-depth",
        type=int,
        default=None,
        help="PTree chunking depth (defaults to 4 for raw, 5 for canon)",
    )
    ap.add_argument(
        "--multi-file",
        action="store_true",
        help="Split node definitions and leaf checks into parallel submodule files",
    )
    ap.add_argument(
        "--use-1e8",
        action="store_true",
        help="Use smaller 1e8-scaled weights (JSON bundle input only)",
    )
    args = ap.parse_args()

    pat = args.pattern
    mode = args.mode
    is_canon = mode == "canon"
    split_depth = args.split_depth if args.split_depth is not None else (5 if is_canon else 4)

    in_path = Path(args.input)
    K, p, q, states, weights = load_certificate(in_path, pat, mode, args.use_1e8)
    M = len(states)

    key_to_idx: dict[tuple, int] = {}
    for i, st in enumerate(states):
        assert st not in key_to_idx, f"Duplicate state at {i}"
        key_to_idx[st] = i

    if pat == "25314":
        s0 = (1, (False, False), (INF, INF), (INF,))
        node_type = "IE25314Node"
        cert_type = "IE25314CanonCert" if is_canon else "IE25314Cert"
        import_mod = (
            "Stats.Permutations.Pattern25314.Canon"
            if is_canon
            else "Stats.Permutations.Pattern25314.LowerBound"
        )
        all_n_fn = "ie25314CanonCert_all_n" if is_canon else "ie25314Cert_all_n"
        sound_fn = "ie25314CanonCert_sound" if is_canon else "ie25314Cert_sound"
        count_fn = "countAv25314"
    else:
        s0 = (1, (False, False), (0, 0), ((),))
        node_type = "IE35142Node"
        cert_type = "IE35142CanonCert" if is_canon else "IE35142Cert"
        import_mod = (
            "Stats.Permutations.Pattern31524.Canon"
            if is_canon
            else "Stats.Permutations.Pattern31524.LowerBound"
        )
        all_n_fn = "ie35142CanonCert_all_n" if is_canon else "ie35142Cert_all_n"
        sound_fn = "ie35142CanonCert_sound" if is_canon else "ie35142Cert_sound"
        count_fn = "countAv31524"

    assert s0 in key_to_idx, "Initial state s0 missing from certificate"
    s0_idx = key_to_idx[s0]
    max_w = max(weights)
    assert min(weights) >= 1

    bidx_strs = bidx_strings(M, type_name="BIdx")
    vis = "" if args.multi_file else "private "
    tag_mid = f"{pat}CK{K}" if is_canon else f"{pat}K{K}"
    nd_prefix = f"nd{tag_mid}_"
    cert_name = f"cert{pat}_canon_K{K}" if is_canon else f"cert{pat}_K{K}"
    hdr_name = f"hdr{pat}_canon_ok_K{K}" if is_canon else f"hdr{pat}_ok_K{K}"
    all_n_thm = f"{count_fn}_all_n_canon_K{K}" if is_canon else f"{count_fn}_all_n_K{K}"
    lower_thm = (
        f"stanleyWilf_{pat}_lower_canon_K{K}" if is_canon else f"stanleyWilf_{pat}_lower_K{K}"
    )
    state_kind = "canonical" if is_canon else "raw"

    node_defs = []
    total_edges = 0
    for i, st in enumerate(states):
        m = st[0]
        edges = []
        sum_w = 0
        for s in range(m):
            for op in OPS:
                if pat == "25314":
                    tag, nxt = raw_step_25314(K, st, s, op)
                    if tag == "state":
                        dst = canon_25314(nxt) if is_canon else nxt
                        if dst in key_to_idx:
                            j = key_to_idx[dst]
                            edges.append((s, op, j))
                            sum_w += weights[j]
                else:
                    tag, nxt = raw_step_35142(K, st, s, op)
                    if tag == "state":
                        dst = canon_35142(nxt) if is_canon else nxt
                        if dst in key_to_idx:
                            j = key_to_idx[dst]
                            edges.append((s, op, j))
                            sum_w += weights[j]
        assert q * sum_w >= p * weights[i], (
            f"Collatz-Wielandt failed at state {i}: {q}*{sum_w} < {p}*{weights[i]}"
        )
        total_edges += len(edges)
        edges_s = "[" + ", ".join(f"(({s}, Op.{op}), {bidx_strs[j]})" for s, op, j in edges) + "]"
        st_s = format_state_lean(pat, st)
        node_defs.append(
            f"{vis}def {nd_prefix}{i} : {node_type} := "
            f"{node_type}.mk {st_s} {weights[i]} {edges_s}"
        )

    tree_defs = []
    leaf_checks = []
    combine_defs = []

    def build_chunks(lo: int, hi: int, tag: str, depth: int) -> str:
        name = f"tr{tag_mid}_{tag}"
        if lo > hi:
            tree_defs.append(f"{vis}def {name} : PTree {node_type} := PTree.empty")
            combine_defs.append(
                f"{vis}theorem ok{tag_mid}_{tag} : {name}.all {cert_name}.nodeOk = true := rfl"
            )
            return name
        if depth >= split_depth:
            body = emit_inline_ptree(lo, hi, nd_prefix, tree_type="PTree", indent=2)
            tree_defs.append(f"{vis}def {name} : PTree {node_type} :=\n{body}")
            leaf_checks.append((tag, name))
            return name
        mid = (lo + hi) // 2
        lname = build_chunks(lo, mid - 1, tag + "0", depth + 1)
        rname = build_chunks(mid + 1, hi, tag + "1", depth + 1)
        tree_defs.append(
            f"{vis}def {name} : PTree {node_type} := PTree.node {nd_prefix}{mid} {lname} {rname}"
        )
        combine_defs.append(
            f"{vis}theorem ok{tag_mid}_{tag} : {name}.all {cert_name}.nodeOk = true :=\n"
            f"  PTree.all_node (by decide +kernel) ok{tag_mid}_{tag}0 ok{tag_mid}_{tag}1"
        )
        return name

    root_tree_name = build_chunks(0, M - 1, "root", 0)
    root_bidx = bidx_strs[s0_idx]

    lb9_num = (p * 10**9) // q
    lb9_den = 10**9
    lb_9 = f"{lb9_num // 10**9}.{lb9_num % 10**9:09d}"
    assert lb9_num * q < p * lb9_den

    mode_banner = " (`CANON`)" if is_canon else ""
    out_path = Path(args.output)
    out_path.parent.mkdir(parents=True, exist_ok=True)

    if not args.multi_file:
        nodes_block = "\n".join(node_defs)
        trees_block = "\n".join(tree_defs)
        leaf_block = "\n".join(
            f"private theorem ok{tag_mid}_{tag} : {name}.all {cert_name}.nodeOk = true := by decide +kernel"
            for tag, name in leaf_checks
        )
        combine_block = "\n".join(combine_defs)

        out_text = f"""module

public import {import_mod}

/-!
# Certified `K = {K}`{mode_banner} Insertion-Encoding Lower Bound for `{pat}`-Avoiding Permutations

Auto-generated by `projects/stanley-wilf-25314-31524/scripts/gen_lean_cert.py` from
`{in_path.name}`.

* Pattern: `{pat}` (`{mode.upper()}` Insertion-Encoding automaton).
* Automaton parameter: `K = {K}` (`{M}` {state_kind} states, `{total_edges}` transitions).
* Exact certified spectral lower bound: `p / q = {p} / {q}` (`lb_9 = {lb_9}`).
* Verification: single-file chunked `decide +kernel` in pure Lean 4 core (zero Mathlib, zero `sorry`, zero `native_decide`).
-/

public section

namespace Stats.Permutations

{nodes_block}

{trees_block}

/-- Witnessed `K = {K}` `{mode.upper()}`-mode Collatz–Wielandt spectral certificate for `Av({pat})`
(`{M}` {state_kind} states in a balanced binary `PTree`, `p = {p}`, `q = {q}`). -/
def {cert_name} : {cert_type} where
  K := {K}
  p := {p}
  q := {q}
  maxWeight := {max_w}
  rootIdx := {root_bidx}
  tree := {root_tree_name}

private theorem {hdr_name} : {cert_name}.headerOk = true := by
  decide +kernel

{leaf_block}

{combine_block}

/-- Kernel-checked boolean verification of `{cert_name}` (`{M}` {state_kind} states, `{total_edges}` edges). -/
theorem {cert_name}_valid : {cert_name}.check = true :=
  {cert_type}.check_of_parts {cert_name} {hdr_name} ok{tag_mid}_root

/-- Explicit all-`n` exponential lower bound on `{count_fn}` from `K = {K}`{mode_banner}:
`∀ n, {p} ^ n ≤ {q} ^ n * ({max_w} * {K} * {count_fn} (n + {K}))`. -/
theorem {all_n_thm} (n : Nat) :
    {p} ^ n ≤ {q} ^ n * ({max_w} * {K} * {count_fn} (n + {K})) :=
  {all_n_fn} {cert_name} {cert_name}_valid n

/-- **Certified Asymptotic Stanley–Wilf Lower Bound for `{pat}` (`K = {K}`{', `CANON`' if is_canon else ''})**:
For every rational `num / den < {p} / {q}` (`0 < den`, `num * {q} < {p} * den`),
there exists `N` such that `∀ n ≥ N, num ^ n ≤ den ^ n * {count_fn} n`
(certifying `L({pat}) ≥ {lb_9}`). -/
theorem {lower_thm} {{num den : Nat}} (hden : 0 < den)
    (hlt : num * {q} < {p} * den) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → num ^ n ≤ den ^ n * {count_fn} n :=
  {sound_fn} {cert_name} {cert_name}_valid hden hlt

/-- Concrete 9-decimal instantiation: eventually `({lb9_num} / {lb9_den}) ^ n ≤ {count_fn} n`
(`L({pat}) ≥ {lb_9}`). -/
theorem stanleyWilf_{pat}_ge_{lb_9.replace('.', '_')} :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      {lb9_num} ^ n ≤ {lb9_den} ^ n * {count_fn} n :=
  {lower_thm} (by decide) (by decide)

end Stats.Permutations
"""
        out_path.write_text(out_text, encoding="utf-8")
        print(
            f"Wrote single-file {out_path}: pat={pat}, mode={mode}, K={K}, "
            f"M={M}, edges={total_edges}, p/q={p}/{q} ({lb_9})"
        )
    else:
        sub_dir = out_path.with_suffix("")
        sub_dir.mkdir(parents=True, exist_ok=True)
        parts = out_path.with_suffix("").parts
        stats_idx = parts.index("Stats")
        mod_prefix = ".".join(parts[stats_idx:])
        data_ns = f"Cert{tag_mid}Data"

        data_mods = []
        chunk_sz = 800
        for ci in range(0, M, chunk_sz):
            d_mod = f"Data{ci // chunk_sz}"
            d_imports = (
                f"public import {import_mod}"
                if ci == 0
                else f"public import {mod_prefix}.Data{ci // chunk_sz - 1}"
            )
            d_body = "\n".join(node_defs[ci : ci + chunk_sz])
            (sub_dir / f"{d_mod}.lean").write_text(
                f"module\n\n{d_imports}\n\n@[expose] public section\n\nnamespace Stats.Permutations.{data_ns}\n\n{d_body}\n\nend Stats.Permutations.{data_ns}\n",
                encoding="utf-8",
            )
            data_mods.append(f"{mod_prefix}.{d_mod}")

        table_text = f"""module

public import {data_mods[-1]}

@[expose] public section

namespace Stats.Permutations.{data_ns}

{chr(10).join(tree_defs)}

end Stats.Permutations.{data_ns}

namespace Stats.Permutations

open Stats.Permutations.{data_ns} in
/-- Witnessed `K = {K}` `{mode.upper()}`-mode Collatz–Wielandt spectral certificate for `Av({pat})`
(`{M}` {state_kind} states in a balanced binary `PTree`, `p = {p}`, `q = {q}`). -/
def {cert_name} : {cert_type} where
  K := {K}
  p := {p}
  q := {q}
  maxWeight := {max_w}
  rootIdx := {root_bidx}
  tree := {root_tree_name}

end Stats.Permutations
"""
        (sub_dir / "Table.lean").write_text(table_text, encoding="utf-8")

        check_mods = []
        for idx, (tag, name) in enumerate(leaf_checks):
            c_mod = f"Check{idx:02d}"
            c_text = f"""module

public import {mod_prefix}.Table

public section

namespace Stats.Permutations.{data_ns}

theorem ok{tag_mid}_{tag} : {name}.all Stats.Permutations.{cert_name}.nodeOk = true := by
  decide +kernel

end Stats.Permutations.{data_ns}
"""
            (sub_dir / f"{c_mod}.lean").write_text(c_text, encoding="utf-8")
            check_mods.append(f"{mod_prefix}.{c_mod}")

        imports_block = "\n".join(f"public import {cm}" for cm in check_mods)
        combine_multi = "\n".join(combine_defs).replace(
            f"{cert_name}.nodeOk", f"Stats.Permutations.{cert_name}.nodeOk"
        )
        top_text = f"""module

{imports_block}

/-!
# Certified `K = {K}`{mode_banner} Insertion-Encoding Lower Bound for `{pat}`-Avoiding Permutations

Auto-generated by `projects/stanley-wilf-25314-31524/scripts/gen_lean_cert.py --multi-file` from
`{in_path.name}`.

* Pattern: `{pat}` (`{mode.upper()}` Insertion-Encoding automaton).
* Automaton parameter: `K = {K}` (`{M}` {state_kind} states, `{total_edges}` transitions).
* Exact certified spectral lower bound: `p / q = {p} / {q}` (`lb_9 = {lb_9}`).
* Verification: parallel chunked `decide +kernel` in pure Lean 4 core (zero Mathlib, zero `sorry`, zero `native_decide`).
-/

public section

namespace Stats.Permutations.{data_ns}

{combine_multi}

end Stats.Permutations.{data_ns}

namespace Stats.Permutations

private theorem {hdr_name} : {cert_name}.headerOk = true := by
  decide +kernel

/-- Kernel-checked boolean verification of `{cert_name}` (`{M}` {state_kind} states, `{total_edges}` edges). -/
theorem {cert_name}_valid : {cert_name}.check = true :=
  {cert_type}.check_of_parts {cert_name} {hdr_name} {data_ns}.ok{tag_mid}_root

/-- Explicit all-`n` exponential lower bound on `{count_fn}` from `K = {K}`{mode_banner}:
`∀ n, {p} ^ n ≤ {q} ^ n * ({max_w} * {K} * {count_fn} (n + {K}))`. -/
theorem {all_n_thm} (n : Nat) :
    {p} ^ n ≤ {q} ^ n * ({max_w} * {K} * {count_fn} (n + {K})) :=
  {all_n_fn} {cert_name} {cert_name}_valid n

/-- **Certified Asymptotic Stanley–Wilf Lower Bound for `{pat}` (`K = {K}`{', `CANON`' if is_canon else ''})**:
For every rational `num / den < {p} / {q}` (`0 < den`, `num * {q} < {p} * den`),
there exists `N` such that `∀ n ≥ N, num ^ n ≤ den ^ n * {count_fn} n`
(certifying `L({pat}) ≥ {lb_9}`). -/
theorem {lower_thm} {{num den : Nat}} (hden : 0 < den)
    (hlt : num * {q} < {p} * den) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → num ^ n ≤ den ^ n * {count_fn} n :=
  {sound_fn} {cert_name} {cert_name}_valid hden hlt

/-- Concrete 9-decimal instantiation: eventually `({lb9_num} / {lb9_den}) ^ n ≤ {count_fn} n`
(`L({pat}) ≥ {lb_9}`). -/
theorem stanleyWilf_{pat}_ge_{lb_9.replace('.', '_')} :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      {lb9_num} ^ n ≤ {lb9_den} ^ n * {count_fn} n :=
  {lower_thm} (by decide) (by decide)

end Stats.Permutations
"""
        out_path.write_text(top_text, encoding="utf-8")
        print(
            f"Wrote multi-file {out_path} ({len(check_mods)} parallel Check modules): "
            f"pat={pat}, mode={mode}, K={K}, M={M}, edges={total_edges}, p/q={p}/{q} ({lb_9})"
        )


if __name__ == "__main__":
    main()
