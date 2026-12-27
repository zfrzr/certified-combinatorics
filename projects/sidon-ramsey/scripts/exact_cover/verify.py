#!/usr/bin/env python3
"""Standalone partition verifier. usage: verify.py n k FILE  (FILE: one class per line, space-separated ints)"""
import sys
n, k = int(sys.argv[1]), int(sys.argv[2])
cls = [list(map(int, l.split())) for l in open(sys.argv[3]) if l.strip()]
pts = sorted(x for c in cls for x in c)
assert pts == list(range(1, n + 1)), "not a partition of [n]"
assert len(cls) <= k, "too many classes"
for c in cls:
    s = [a + b for i, a in enumerate(c) for b in c[i:]]
    assert len(s) == len(set(s)), f"class not Sidon: {c}"
print(f"OK: valid partition of [{n}] into {len(cls)} Sidon sets, sizes {sorted(map(len, cls), reverse=True)}")
