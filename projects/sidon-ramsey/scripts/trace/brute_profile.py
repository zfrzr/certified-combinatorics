#!/usr/bin/env python3
"""Brute force for one profile: can [n] be partitioned into Sidon sets of exactly the given sizes?
Plain DFS colouring 1..n in order (classes keep their difference sets; a point may open an empty class
only if it is the first empty class of its size). Not part of the trusted base; used by the tests.
usage: brute_profile.py n size1 size2 ...   -> 'exists' or 'none'"""
import sys
def solve(n, sizes):
    k = len(sizes); cls = [[] for _ in range(k)]; dif = [set() for _ in range(k)]
    def dfs(x):
        if x > n: return True
        opened = set()
        for j in range(k):
            if len(cls[j]) >= sizes[j]: continue
            if not cls[j]:
                if sizes[j] in opened: continue
                opened.add(sizes[j])
            nd = [x - a for a in cls[j]]
            if any(t in dif[j] for t in nd): continue
            cls[j].append(x); dif[j].update(nd)
            if dfs(x + 1): return True
            cls[j].pop(); dif[j].difference_update(nd)
        return False
    return sum(sizes) == n and dfs(1)
if __name__ == '__main__':
    n = int(sys.argv[1]); sizes = [int(a) for a in sys.argv[2:] if int(a) > 0]
    print('exists' if solve(n, sizes) else 'none')
