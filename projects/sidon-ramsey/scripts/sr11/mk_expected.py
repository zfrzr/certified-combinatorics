#!/usr/bin/env python3
"""mk_expected.py COUNTDIR OUTDIR: expected.tsv and expected_tasks_<profile>.tsv from the independent counts.
COUNTDIR holds full_a<A>.txt of count_families (lines "task set families": the families of A pairwise disjoint Sidon 14-sets of [146] by their first
set), one file per number A of 14-sets in a shape. A file counts only if it has every task of the shape exactly once; shapes without a complete file
keep "-". Profile 21 (three 14-sets) keeps its line and file: its counts are from the older counter count14h."""
import os, sys
src, out = sys.argv[1:3]
SETS = {4: [20], 5: [16, 19], 6: [11, 15, 18], 7: [6, 10, 13, 14, 17], 8: [3, 5, 8, 9, 12], 9: [1, 2, 4, 7], 10: [0]}
L = open(os.path.join(out, "expected.tsv")).read().split("\n"); R = {int(l.split("\t")[0]): l.split("\t") for l in L if l[:1].isdigit()}
for a, profs in SETS.items():
    f = os.path.join(src, "full_a%d.txt" % a)
    if not os.path.exists(f): continue
    T = [tuple(map(int, l.split())) for l in open(f) if l.strip() and l[0] != "#"]; n = int(R[profs[0]][1])
    if sorted(t for t, *_ in T) != list(range(n)): print("a=%d: %d of %d tasks, not complete" % (a, len(T), n)); continue
    s = sum(x[2] for x in T)
    for p in profs:
        assert int(R[p][1]) == n, p
        R[p] = [str(p), str(n), str(s), "independent counter count_families (families of %d disjoint 14-sets)%s" % (a, ", per task in expected_tasks_%d.tsv" % p if s else "")]
        if s:
            with open(os.path.join(out, "expected_tasks_%d.tsv" % p), "w") as g:
                g.write("# task\tfamilies   profile %d of [146] into 11: families of %d disjoint 14-sets per task, from the independent counter count_families\n" % (p, a))
                g.writelines("%d\t%d\n" % (t, c) for t, _, c in sorted(T))
    print("a=%d: %d tasks, %d families, profiles %s" % (a, n, s, profs))
open(os.path.join(out, "expected.tsv"), "w").write("\n".join("\t".join(R[int(l.split("\t")[0])]) if l[:1].isdigit() else l for l in L))
