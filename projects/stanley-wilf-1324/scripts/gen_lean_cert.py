#!/usr/bin/env python3
"""
Generate single-file chunked Lean 4 certificate modules (`Stats.Permutations.Pattern1324.Cert*`)
from `SW1324_CERT_V1` certificate files (`sw1324_track1_k4.cert`, `sw1324_m2_k3.cert`).

All finite checks use `decide +kernel` (ZERO `native_decide`, ZERO `sorry`, pure Lean 4 core).
Chunks `PTree1324.all` at `--split-depth` so `LEAN_NUM_THREADS=2 lake build` verifies each
subtree (~120-165 nodes) sequentially with low peak memory (< 1.5 GB) in a few seconds.
"""
import argparse
import sys
from pathlib import Path

for _p in Path(__file__).resolve().parents:
    if (_p / "scripts" / "lib" / "repo.py").exists():
        if str(_p) not in sys.path:
            sys.path.insert(0, str(_p))
        break

from scripts.lib.ptree import bidx_strings, emit_inline_ptree, fmt_nat_list
from scripts.lib.repo import repo_root  # noqa: F401


def canon_state(max_lv: int, s1: int, s2: int, bp: int, rp: int, uw: tuple, lw: tuple) -> tuple:
    u1 = uw[0] if uw else 0
    l1 = lw[0] if lw else 0
    bp_c = 0 if u1 == 0 else (1 if (u1 == 1 and bp == 2) else bp)
    rp_c = 0 if l1 == 0 else rp
    s1_c = (0 if s1 == 0 else 2) if max_lv == 1 else s1
    s2_c = 2 if max_lv == 1 else s2
    return (s1_c, s2_c, bp_c, rp_c, uw, lw)


def all_valid_windows(max_lv: int, k: int, is_blue: bool) -> list:
    alph = [0, 1] if max_lv == 1 else [0, 1, 2]
    cur = [()]
    for _ in range(k):
        nxt = []
        for w in cur:
            for c in alph:
                if w:
                    if is_blue and w[-1] == 1 and c == 2:
                        continue
                    if (not is_blue) and w[-1] == 2 and c == 1:
                        continue
                nxt.append(w + (c,))
        cur = nxt
    return cur


def blue_next_states(max_lv: int, st: tuple) -> list:
    s1, s2, _bp, rp, uw, lw = st
    alph = [0, 1] if max_lv == 1 else [0, 1, 2]
    u1, uk = uw[0], uw[-1]
    if u1 == 0:
        bs1, bs2 = s2, 2
    elif u1 == 1:
        bs1, bs2 = 0, s2
    else:
        bs1, bs2 = 0, 0
    utail = uw[1:]
    out = []
    for un in alph:
        if uk == 1 and un == 2:
            continue
        out.append(canon_state(max_lv, bs1, bs2, u1, rp, utail + (un,), lw))
    return out


def red_allowed(max_lv: int, s1: int, l1: int) -> bool:
    if l1 == 0:
        return True
    if l1 == 1:
        return s1 >= 1
    return max_lv == 2 and s1 >= 2


def red_next_states(max_lv: int, st: tuple) -> list:
    s1, s2, bp, _rp, uw, lw = st
    alph = [0, 1] if max_lv == 1 else [0, 1, 2]
    l1, lk = lw[0], lw[-1]
    if l1 == 0:
        rs1, rs2 = min(2, s1 + 1), min(2, s2 + 1)
    else:
        rs1, rs2 = s1, s2
    ltail = lw[1:]
    out = []
    for ln in alph:
        if lk == 2 and ln == 1:
            continue
        out.append(canon_state(max_lv, rs1, rs2, bp, l1, uw, ltail + (ln,)))
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--input", required=True, help="Path to SW1324_CERT_V1 .cert file")
    ap.add_argument("--output", required=True, help="Output .lean file path")
    ap.add_argument("--name", required=True, help="Identifier suffix, e.g. Track1K4 or BudgetM2K3")
    ap.add_argument("--split-depth", type=int, default=5)
    args = ap.parse_args()

    toks = Path(args.input).read_text().split()
    it = iter(toks)
    magic = next(it)
    assert magic == "SW1324_CERT_V1", f"Unexpected header: {magic}"

    max_lv = int(next(it))
    k = int(next(it))
    num_states = int(next(it))
    px, qx = int(next(it)), int(next(it))
    py1, qy1 = int(next(it)), int(next(it))
    py2, qy2 = int(next(it)), int(next(it))
    lam_num, lam_den = int(next(it)), int(next(it))
    min_kap, max_kap = int(next(it)), int(next(it))
    z0_num, z0_den = int(next(it)), int(next(it))

    states = []
    kaps = []
    st_to_idx = {}
    for idx in range(num_states):
        s1 = int(next(it))
        s2 = int(next(it))
        bp = int(next(it))
        rp = int(next(it))
        uw = tuple(int(next(it)) for _ in range(k))
        lw = tuple(int(next(it)) for _ in range(k))
        kap = int(next(it))
        st = (s1, s2, bp, rp, uw, lw)
        assert canon_state(max_lv, s1, s2, bp, rp, uw, lw) == st
        assert st not in st_to_idx
        st_to_idx[st] = idx
        states.append(st)
        kaps.append(kap)

    dom_tag = next(it)
    assert dom_tag in ("DOMINO_TRACK1_CUBIC_V1", "DOMINO_M2_ALGEBRAIC_V1")

    bidx_strs = bidx_strings(num_states, type_name="BIdx1324")

    tag = args.name
    nd_pref = f"nd{tag}_"

    lines = []
    lines.append("module")
    lines.append("")
    lines.append("public import Stats.Permutations.Pattern1324.ShuffleAutomaton")
    lines.append("")
    lines.append("/-!")
    lines.append(f"# In-Kernel Lookahead-{k} Shuffle-Automaton Certificate (`{tag}`)")
    lines.append("")
    lines.append(f"- Mode: `maxLv = {max_lv}`, `k = {k}`, `{num_states}` reachable canonicalized states")
    lines.append(f"- Parameters: `x = {px}/{qx}`, `y1 = {py1}/{qy1}`, `y2 = {py2}/{qy2}`")
    lines.append(f"- Certified Collatz-Wielandt spectral factor: `lam = {lam_num} / {lam_den}`")
    if max_lv == 1:
        lines.append(f"- Cubic negativity parameter: `z0 = {z0_num} / {z0_den}` (`track1_cubic_neg_{tag}` on `[0, z0]`)")
        lines.append("- Kernel scope (`decide +kernel`, zero `native_decide`, zero `sorry`): all-`n` CW dominance and cubic sign.")
    else:
        lines.append(f"- Companion C++17 singularity witness (`sw1324_checker.cpp`): `z0 = {z0_num} / {z0_den}`")
        lines.append("- Kernel scope (`decide +kernel`, zero `native_decide`, zero `sorry`): all-`n` weighted domino dominance.")
    lines.append("-/")
    lines.append("")
    lines.append("public section")
    lines.append("")
    lines.append("namespace Stats.Permutations")
    lines.append("")
    lines.append(f"section {tag}")
    lines.append("")

    # Emit node definitions
    for i, st in enumerate(states):
        s1, s2, bp, rp, uw, lw = st
        b_reqs = blue_next_states(max_lv, st)
        b_idxs = [bidx_strs[st_to_idx[r]] for r in b_reqs]
        if red_allowed(max_lv, s1, lw[0]):
            r_reqs = red_next_states(max_lv, st)
            r_idxs = [bidx_strs[st_to_idx[r]] for r in r_reqs]
        else:
            r_idxs = []
        b_str = "[" + ", ".join(b_idxs) + "]"
        r_str = "[" + ", ".join(r_idxs) + "]"
        lines.append(
            f"private def {nd_pref}{i} : ShuffleNode1324 := "
            f"⟨⟨{s1}, {s2}, {bp}, {rp}, {fmt_nat_list(uw)}, {fmt_nat_list(lw)}⟩, {kaps[i]}, {b_str}, {r_str}⟩"
        )

    lines.append("")

    # Emit chunked subtrees at split_depth
    subtrees = []  # (sub_name, lo, hi)
    top_nodes = []

    def build_top_expr(lo: int, hi: int, depth: int) -> str:
        if lo > hi:
            return "PTree1324.empty"
        if depth >= args.split_depth:
            sub_id = len(subtrees)
            sname = f"subTree{tag}_{sub_id}"
            subtrees.append((sname, lo, hi))
            return sname
        mid = (lo + hi) // 2
        top_nodes.append(mid)
        l_expr = build_top_expr(lo, mid - 1, depth + 1)
        r_expr = build_top_expr(mid + 1, hi, depth + 1)
        return f"(PTree1324.node {nd_pref}{mid} {l_expr} {r_expr})"

    top_tree_expr = build_top_expr(0, num_states - 1, 0)

    for sname, lo, hi in subtrees:
        lines.append(f"private def {sname} : PTree1324 ShuffleNode1324 :=")
        lines.append(f"  {emit_inline_ptree(lo, hi, nd_pref, tree_type='PTree1324', indent=None)}")
        lines.append("")

    lines.append(f"private def tree{tag} : PTree1324 ShuffleNode1324 :=")
    lines.append(f"  {top_tree_expr}")
    lines.append("")

    # Emit initial window pair witnesses in exact order of (allValidBlueWindows.flatMap ...)
    bwins = all_valid_windows(max_lv, k, True)
    rwins = all_valid_windows(max_lv, k, False)
    init_entries = []
    for uw in bwins:
        for lw in rwins:
            init_st = canon_state(max_lv, 2, 2, 0, 0, uw, lw)
            idx = st_to_idx[init_st]
            init_entries.append(f"({fmt_nat_list(uw)}, {fmt_nat_list(lw)}, {bidx_strs[idx]})")

    lines.append(f"private def initList{tag} : List (List Nat × List Nat × BIdx1324) := [")
    for row_start in range(0, len(init_entries), 4):
        chunk = ", ".join(init_entries[row_start : row_start + 4])
        comma = "," if row_start + 4 < len(init_entries) else ""
        lines.append(f"  {chunk}{comma}")
    lines.append("]")
    lines.append("")

    cert_ident = f"cert{tag}"
    lines.append(f"/-- In-kernel lookahead-{k} weighted shuffle-automaton certificate (`{tag}`). -/")
    lines.append(f"def {cert_ident} : ShuffleCert1324 where")
    lines.append(f"  maxLv    := {max_lv}")
    lines.append(f"  k        := {k}")
    lines.append(f"  px       := {px}")
    lines.append(f"  qx       := {qx}")
    lines.append(f"  py1      := {py1}")
    lines.append(f"  qy1      := {qy1}")
    lines.append(f"  py2      := {py2}")
    lines.append(f"  qy2      := {qy2}")
    lines.append(f"  lamNum   := {lam_num}")
    lines.append(f"  lamDen   := {lam_den}")
    lines.append(f"  minKap   := {min_kap}")
    lines.append(f"  maxKap   := {max_kap}")
    lines.append(f"  initList := initList{tag}")
    lines.append(f"  tree     := tree{tag}")
    lines.append("")

    pred_ident = f"nodePred{tag}"
    lines.append(f"private abbrev {pred_ident} : ShuffleNode1324 → Bool :=")
    lines.append(
        f"  checkShuffleNode {max_lv} {k} {px} {qx} {py1} {qy1} {py2} {qy2} "
        f"{lam_num} {lam_den} {min_kap} {max_kap} tree{tag}"
    )
    lines.append("")

    lines.append(f"private theorem ptree_all_join_{tag} {{v : ShuffleNode1324}}")
    lines.append("    {l r : PTree1324 ShuffleNode1324}")
    lines.append(f"    (hv : {pred_ident} v = true) (hl : l.all {pred_ident} = true) (hr : r.all {pred_ident} = true) :")
    lines.append(f"    (PTree1324.node v l r).all {pred_ident} = true := by")
    lines.append("  simp [PTree1324.all, hv, hl, hr]")
    lines.append("")

    for idx_sub, (sname, _lo, _hi) in enumerate(subtrees):
        lines.append(f"private theorem sub_ok_{tag}_{idx_sub} : {sname}.all {pred_ident} = true := by")
        lines.append("  decide +kernel")
        lines.append("")

    for mid in top_nodes:
        lines.append(f"private theorem top_nd_ok_{tag}_{mid} : {pred_ident} {nd_pref}{mid} = true := by")
        lines.append("  decide +kernel")
        lines.append("")

    # Build proof term assembling tree{tag}.all nodePred{tag} = true
    sub_idx_map = {sname: idx_sub for idx_sub, (sname, _, _) in enumerate(subtrees)}

    def build_proof_expr(lo: int, hi: int, depth: int) -> str:
        if lo > hi:
            return "rfl"
        if depth >= args.split_depth:
            # Find matching subtree
            for sname, slo, shi in subtrees:
                if slo == lo and shi == hi:
                    return f"sub_ok_{tag}_{sub_idx_map[sname]}"
            raise AssertionError("subtree not found")
        mid = (lo + hi) // 2
        lp = build_proof_expr(lo, mid - 1, depth + 1)
        rp = build_proof_expr(mid + 1, hi, depth + 1)
        return f"(ptree_all_join_{tag} top_nd_ok_{tag}_{mid} {lp} {rp})"

    lines.append(f"private theorem tree_all_ok_{tag} : tree{tag}.all {pred_ident} = true :=")
    lines.append(f"  {build_proof_expr(0, num_states - 1, 0)}")
    lines.append("")

    lines.append(f"private theorem header_and_init_ok_{tag} :")
    lines.append(f"    (decide (({cert_ident}.maxLv = 1 ∨ {cert_ident}.maxLv = 2) ∧ 1 ≤ {cert_ident}.k ∧")
    lines.append(f"             0 < {cert_ident}.px ∧ 0 < {cert_ident}.qx ∧")
    lines.append(f"             0 < {cert_ident}.py1 ∧ 0 < {cert_ident}.qy1 ∧")
    lines.append(f"             0 < {cert_ident}.py2 ∧ 0 < {cert_ident}.qy2 ∧")
    lines.append(f"             ({cert_ident}.maxLv = 1 → {cert_ident}.py1 = {cert_ident}.py2 ∧ {cert_ident}.qy1 = {cert_ident}.qy2) ∧")
    lines.append(f"             0 < {cert_ident}.lamNum ∧ 0 < {cert_ident}.lamDen ∧")
    lines.append(f"             0 < {cert_ident}.minKap ∧ {cert_ident}.minKap ≤ {cert_ident}.maxKap) &&")
    lines.append(f"     checkInitPairs {cert_ident}.maxLv {cert_ident}.tree")
    lines.append(f"       ((allValidBlueWindows {cert_ident}.maxLv {cert_ident}.k).flatMap fun uw =>")
    lines.append(f"         (allValidRedWindows {cert_ident}.maxLv {cert_ident}.k).map fun lw => (uw, lw))")
    lines.append(f"       {cert_ident}.initList) = true := by")
    lines.append("  decide +kernel")
    lines.append("")

    lines.append(f"/-- In-kernel boolean validity of `{cert_ident}`. -/")
    lines.append(f"theorem {cert_ident}_valid : checkShuffleCert {cert_ident} = true := by")
    lines.append(f"  unfold checkShuffleCert")
    lines.append(f"  have h1 := header_and_init_ok_{tag}")
    lines.append(f"  have h2 : {cert_ident}.tree.all {pred_ident} = true := tree_all_ok_{tag}")
    lines.append(f"  rw [Bool.and_eq_true] at h1 ⊢")
    lines.append(f"  rw [Bool.and_eq_true]")
    lines.append(f"  exact ⟨h1.1, h1.2, h2⟩")
    lines.append("")

    denom_step = lam_den * qx * qy1 * qy2
    lines.append(f"/-- **All-`n` Kernel-Proved Weighted Domino Upper Bound (`{tag}`)**:")
    lines.append(f"For every `n : Nat`,")
    lines.append(f"`{min_kap} * {denom_step} ^ n * countAv1324 n ≤`")
    lines.append(f"`  {max_kap} * {lam_num} ^ n *`")
    lines.append(f"`  listSum1324 ((allDominoes n).map fun d =>`")
    lines.append(f"`    scaledDominoWeightM2 {px} {qx} {py1} {qy1} {py2} {qy2} n d.1 d.2)`. -/")
    lines.append(f"theorem countAv1324_weighted_bound_{tag} (n : Nat) :")
    lines.append(f"    {min_kap} * {denom_step} ^ n * countAv1324 n ≤")
    lines.append(f"      {max_kap} * {lam_num} ^ n *")
    lines.append(f"        listSum1324 ((allDominoes n).map fun d =>")
    lines.append(f"          scaledDominoWeightM2 {px} {qx} {py1} {qy1} {py2} {qy2} n d.1 d.2) := by")
    lines.append(f"  have h := {cert_ident}.weighted_countAv1324_bound {cert_ident}_valid n")
    lines.append(f"  simpa [{cert_ident}] using h")
    lines.append("")

    if max_lv == 1:
        lines.append(f"/-- In-kernel verification that Brignall's 4-letter domino discriminant cubic")
        lines.append(f"`Phi(z; {px}/{qx}, {py1}/{qy1})` is strictly negative across `[0, {z0_num}/{z0_den}]`. -/")
        lines.append(
            f"theorem track1_cubic_neg_{tag} : "
            f"checkTrack1CubicNegOnIntervalB {px} {qx} {py1} {qy1} {z0_num} {z0_den} = true := by"
        )
        lines.append("  decide +kernel")
        lines.append("")

    lines.append(f"end {tag}")
    lines.append("")
    lines.append("end Stats.Permutations")
    lines.append("")

    Path(args.output).write_text("\n".join(lines))
    print(f"Generated {args.output}: {num_states} nodes, {len(subtrees)} subtrees, {len(lines)} lines.")


if __name__ == "__main__":
    main()
