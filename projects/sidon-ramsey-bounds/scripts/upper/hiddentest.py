"""hiddentest.py BINDIR: do excl, ex2, open_keys and dec2 find a known partition at full length?

Our 13-split (partitions/) and the parts of it in shorter intervals are hidden in lists with thousands of other Sidon sets, which are translates of
classes of all our partitions with some points left out. Run twice for each case: with lists that hold all classes of the split, and with lists that are
too short for its most expensive classes, so that the split passes through an open node. For that node open_keys gets lists that again miss one class.
"""
import os, random, struct, subprocess, sys, tempfile
from pathlib import Path

HERE, BIN = Path(__file__).resolve().parent, Path(sys.argv[1]).resolve()
W13 = (HERE / "w13.txt").read_text().strip()
U = [int(x) for x in W13.split(",")]
M, D, OTHERS = 16, 250, 20000


def read(path):
    return [tuple(sorted(int(x) for x in l.replace(",", " ").split())) for l in open(path) if l.strip() and l.lstrip()[0].isdigit()]


def weights(n):
    h = (n - 1) // 2
    return [0] + [U[(80 * min(x - 1, n - x) + h) // (2 * h)] for x in range(1, n + 1)]


def write_lists(tmp, n, sets, w, limit):
    """All given sets with key <= limit, one file for each size M, M-1, .."""
    files, K = [], M
    while limit - D * (M - K) >= 0:
        L = sorted(s for s in sets if len(s) == K and sum(w[x] for x in s) <= limit - D * (M - K))
        files.append(f"{tmp}/{limit}.{K}")
        with open(files[-1], "wb") as f:
            f.write(struct.pack("<4sBBHQ16x", b"SID2", K, n, limit - D * (M - K), len(L)))
            for s in L:
                f.write(struct.pack("<H", sum(w[x] for x in s)) + bytes(s) + bytes(30 - K))
        K -= 1
    return files


def check(split, n):
    assert sorted(x for c in split for x in c) == list(range(1, n + 1))
    assert all(len({b - a for i, a in enumerate(c) for b in c[i + 1:]}) == len(c) * (len(c) - 1) // 2 for c in split)


def case(name, n, start, classes, rng):
    split = [tuple(x - start for x in c if start < x <= start + n) for c in classes]
    check(split, n)
    w, sets = weights(n), set()
    key = lambda s: sum(w[x] for x in s) + D * (M - len(s))
    while len(sets) < OTHERS:
        c = rng.choice(POOL)
        lo = rng.randrange(1 - c[0], n + 1 - c[0])
        s = [x + lo for x in c if x + lo <= n]
        K = rng.randrange(12, M + 1)
        if len(s) >= K:
            s = tuple(sorted(rng.sample(s, K)))
            sets |= {s, tuple(n + 1 - x for x in reversed(s))}
    for s in split:
        sets |= {s, tuple(n + 1 - x for x in reversed(s))}
    keys = sorted(map(key, split))
    with tempfile.TemporaryDirectory() as tmp:
        run = lambda *a: subprocess.run(list(map(str, a)), check=True, capture_output=True, text=True, cwd=tmp, env={**os.environ, "WT": W13, "SPLITS": "1000"}).stdout
        search = lambda o, *lists: run(BIN / name, n, len(split), M, D, *((4, o) if name == "excl" else (o, 0, 1, 4)), *lists)
        out = search("o", *write_lists(tmp, n, sets, w, keys[-1]))
        found = [l for l in out.splitlines() if l.startswith("SPLIT")]
        assert found, (n, start, out)
        for l in found:
            check([tuple(map(int, c.split())) for c in l.split("|")[1:]], n)
        # the first m classes in the order of the keys end at an open node when the average of the other keys is above the limit
        limit = next(k for k in reversed(keys[:-1]) if sum(keys) // len(keys) <= k < keys[-1])
        out = search("open", *write_lists(tmp, n, sets, w, limit))
        got = [l for l in out.splitlines() if l.startswith("SPLIT")]
        rows = open(f"{tmp}/open").read().splitlines(True)
        nodes = len(rows)
        with open(f"{tmp}/few", "w") as f:        # the split ends at a node with few classes left, and the others can take long
            f.writelines(l for l in rows if int(l.split()[0]) <= 3)
        text = f"{name} [{n}] from {start + 1}: {len(found)} with full lists; limit {limit}, keys {keys[0]}..{keys[-1]}: {len(got)} in the search, {nodes} open nodes"
        if nodes:
            out = run(BIN / "open_keys", n, M, D, 4, "few", 0, *write_lists(tmp, n, sets, w, limit))
            more = [l for l in out.splitlines() if l.startswith("SPLIT")]
            text += f", {len(more)} there"
            got += more
            out = run(BIN / "dec2", n, M, D, "open", "rest", 4, *write_lists(tmp, n, sets, w, keys[-1]))
            text += f", {sum(l.startswith('SPLIT') for l in out.splitlines())} with dec2 and the full lists"
            assert "SPLIT" in out, text
        assert got, text
        print("ok", text, flush=True)


POOL = [c for f in sorted((HERE / "../../partitions").glob("n*_k*.txt")) for c in read(f)]
if __name__ == "__main__":
    rng = random.Random(1)
    known = read(next((HERE / "../../partitions").glob("n*_k13.txt")))
    N = sum(map(len, known))
    for less, start in [(0, 0), (1, 0), (1, 1), (2, 1), (4, 2), (6, 0)]:
        for name in ("excl", "ex2"):
            case(name, N - less, start, known, rng)
    print("PASS")
