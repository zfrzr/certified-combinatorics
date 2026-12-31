"""excltest.py BINDIR: excl and ex2 against brute force (mixbrute): the number of partitions of [16], ..., [19] into 4 Sidon sets, up to reflection.

The lists hold the sets of every size and are made here in plain Python, so that no list program is involved.
"""
import os, struct, subprocess, sys, tempfile
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations
from pathlib import Path

BIN = Path(sys.argv[1]).resolve()
U = [100, 97, 92, 89, 84, 80, 75, 72, 68, 64, 60, 57, 54, 52, 48, 45, 42, 39, 37, 34, 31,
     29, 27, 25, 24, 22, 19, 17, 16, 14, 12, 10, 8, 7, 5, 4, 3, 3, 2, 1, 0]


def write_list(path, n, K):
    h = (n - 1) // 2
    w = [0] + [U[(80 * min(x - 1, n - x) + h) // (2 * h)] for x in range(1, n + 1)]
    sets = [s for s in combinations(range(1, n + 1), K) if len({b - a for a, b in combinations(s, 2)}) == K * (K - 1) // 2]
    with open(path, "wb") as f:
        f.write(struct.pack("<4sBBHQ16x", b"SID2", K, n, 2000, len(sets)))
        for s in sets:
            f.write(struct.pack("<H", sum(w[x] for x in s)) + bytes(s) + bytes(30 - K))


def canonical(line, n):
    """The split of a line "SPLIT | 1 4 6 | .." up to reflection."""
    s = [tuple(map(int, c.split())) for c in line.split("|")[1:]]
    assert sorted(x for c in s for x in c) == list(range(1, n + 1)), line
    return min(tuple(sorted(s)), tuple(sorted(tuple(n + 1 - x for x in reversed(c)) for c in s)))


def job(case):
    name, n, M, D = case
    with tempfile.TemporaryDirectory() as tmp:
        run = lambda *a: subprocess.run(list(map(str, a)), check=True, capture_output=True, text=True, cwd=tmp,
                                        env={**os.environ, "SPLITS": "1000000000", "WT": ",".join(map(str, U + [0]))}).stdout
        files = []
        for K in range(M, 0, -1):
            files.append(f"{tmp}/l{K}")
            write_list(files[-1], n, K)
        args = (1, "open") if name == "excl" else ("open", 0, 1, 1)
        lines = run(BIN / name, n, 4, M, D, *args, *files).splitlines()
        # a split is reported twice when its first set can be chosen in two ways, so compare the splits themselves
        found = {canonical(l, n) for l in lines if l.startswith("SPLIT")}
        want = int(run(BIN / "mixbrute", n).split()[-1])
        assert lines[-1].split()[-4:-1] == ["open", "0", "splits"] and len(found) == want, (case, want, len(found), lines[-1])
        return f"ok {name} [{n}] offset {D}: {want} splits"


if __name__ == "__main__":
    with ProcessPoolExecutor(4) as pool:
        for line in pool.map(job, [(name, *c) for name in ("excl", "ex2") for c in
                                   [(16, 5, 300), (17, 5, 300), (18, 6, 300), (18, 6, 170), (19, 6, 300), (19, 6, 170)]]):
            print(line, flush=True)
    print("PASS")
