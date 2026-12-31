#!/usr/bin/env python3
"""Independent verifier: verify_partition.py n k FILE
FILE: one class per line (whitespace-separated integers), lines starting with '#' ignored.
Checks: classes are disjoint, union is exactly {1..n}, at most k classes, every class is Sidon
(all sums a+b with a<=b distinct). Exit 0 iff valid."""
import sys
n, k, fn = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
classes = []
for line in open(fn):
    line = line.strip()
    if not line or line.startswith('#'):
        continue
    classes.append([int(t) for t in line.split()])
ok = True
pts = [x for c in classes for x in c]
if len(classes) > k: print("too many classes", len(classes)); ok = False
if sorted(pts) != list(range(1, n + 1)): print("not a partition of [1..%d]" % n); ok = False
for i, c in enumerate(classes):
    sums = [a + b for ai, a in enumerate(c) for b in c[ai:]]
    if len(sums) != len(set(sums)): print("class", i, "not Sidon:", c); ok = False
print("VALID" if ok else "INVALID", "n=%d k=%d sizes=%s" % (n, k, sorted((len(c) for c in classes), reverse=True)))
sys.exit(0 if ok else 1)
