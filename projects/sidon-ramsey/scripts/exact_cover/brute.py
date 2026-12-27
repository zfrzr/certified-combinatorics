#!/usr/bin/env python3
"""Independent brute-force checker: can [n] be partitioned into k Sidon sets?
Plain DFS colouring 1..n in order, each class keeps its set of differences.
Symmetry: a new (empty) class may only be the first empty one. No other pruning.
usage: brute.py n k     -> prints 'exists <partition>' or 'none', plus node count"""
import sys
def solve(n, k):
    classes = [[] for _ in range(k)]
    diffs = [set() for _ in range(k)]
    nodes = 0
    def dfs(x):
        nonlocal nodes
        nodes += 1
        if x > n:
            return True
        opened_empty = False
        for j in range(k):
            if not classes[j]:
                if opened_empty: break
                opened_empty = True
            nd = [x - a for a in classes[j]]
            if any(t in diffs[j] for t in nd):
                continue
            classes[j].append(x); diffs[j].update(nd)
            if dfs(x + 1): return True
            classes[j].pop(); diffs[j].difference_update(nd)
        return False
    ok = dfs(1)
    return ok, [list(c) for c in classes if c], nodes
if __name__ == '__main__':
    n, k = int(sys.argv[1]), int(sys.argv[2])
    ok, part, nodes = solve(n, k)
    print(('exists ' + repr(part)) if ok else 'none', 'nodes', nodes)
