#!/usr/bin/env python3
"""yes_leaves.py n k WITNESS OUT: leaves (LEAFBENCH format) cut from a known partition of [n] into k Sidon sets.
Fix every class of maximum size (as the packing does), then also every subset of the other classes that leaves
>= 2 classes; each remainder must be reported feasible by the leaf solver. Yes-instance control for leaf engines."""
import sys, itertools
n, k, wf, outf = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
S = [sorted(map(int, l.split())) for l in open(wf) if l.strip()]
assert sorted(x for s in S for x in s) == list(range(1, n + 1)) and len(S) <= k
M = max(len(s) for s in S)
short = [s for s in S if len(s) < M]
out = open(outf, 'w'); cnt = 0
for r in range(2, len(short) + 1):
    for sub in itertools.combinations(short, r):
        R = sorted(x for s in sub for x in s)
        sizes = sorted((len(s) for s in sub), reverse=True)
        out.write("0 %d %s | %s\n" % (len(sizes), " ".join(map(str, sizes)), " ".join(map(str, R)))); cnt += 1
print(cnt, "leaves")
