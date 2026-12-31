"""short_rulers.py, short_rulers2.py, fixed_sets.py and ruler_bin.py, checked from the definitions."""
import subprocess, sys, tempfile
from array import array
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
U = [100, 97, 92, 89, 84, 80, 75, 72, 68, 64, 60, 57, 54, 52, 48, 45, 42, 39, 37, 34, 31,
     29, 27, 25, 24, 22, 19, 17, 16, 14, 12, 10, 8, 7, 5, 4, 3, 3, 2, 1, 0]
SHORTEST = {12: 85, 16: 177, 17: 199, 18: 216, 19: 246, 22: 356, 23: 372, 24: 425}     # optimal Golomb rulers


def run(prog, *args):
    return subprocess.run([sys.executable, HERE / prog, *map(str, args)], check=True, capture_output=True, text=True).stdout


def golomb(r):
    return len({b - a for a, b in combinations(r, 2)}) == len(r) * (len(r) - 1) // 2


def rulers(path):
    return [tuple(map(int, l.split())) for l in Path(path).read_text().splitlines()]


with tempfile.TemporaryDirectory() as tmp:
    for prog, K, L in [("short_rulers", K, L) for K, L in ((12, 110), (16, 200), (17, 216), (18, 230), (19, 260))] + [
            ("short_rulers2", K, L) for K, L in ((18, 230), (22, 390), (23, 410), (24, 450))]:
        run(prog + ".py", tmp, f"{K}:{L}")
        R = rulers(f"{tmp}/alg{K}")
        assert R and len(set(R)) == len(R)
        for r in R:
            assert len(r) == K and r[0] == 0 and list(r) == sorted(r) and golomb(r) and SHORTEST[K] <= r[-1] <= L
        S = set(R)
        assert all(tuple(r[-1] - x for x in reversed(r)) in S for r in R)
        print(f"ok {prog}: {len(R)} rulers with {K} marks, shortest {min(r[-1] for r in R)}")

    # fixed_sets.py against all pairs of placements
    for n, kinds, most in ((60, (6, 5), 40), (50, (5, 5), -20), (64, (6, 6), 100)):
        Path(tmp, "alg6").write_text("0 1 4 10 12 17\n0 5 7 13 16 17\n0 2 7 13 21 22\n")
        Path(tmp, "alg5").write_text("0 1 4 9 11\n0 2 7 8 11\n")
        h = (n - 1) // 2
        w = [0] + [U[(80 * min(x - 1, n - x) + h) // (2 * h)] for x in range(1, n + 1)]
        mean = sum(w) / n
        pool = lambda K: {tuple(x + t for x in r) for r in rulers(f"{tmp}/alg{K}") for t in range(1, n - r[-1] + 1)}
        mirror = lambda s: tuple(sorted(n + 1 - x for x in s))
        cost = lambda s: sum(w[x] - mean for x in s)
        want = set()
        for a in pool(kinds[0]):
            for b in pool(kinds[1]):
                if len(set(a) | set(b) | set(mirror(a)) | set(mirror(b))) == 2 * sum(kinds) and cost(a) + cost(b) <= most:
                    want.add(frozenset(min(s, mirror(s)) for s in (a, b)))
        got, last = [], -1e9
        for line in run("fixed_sets.py", tmp, n, "+".join(map(str, kinds)), most).splitlines():
            c, sets = line.split(" : ")
            sets = [tuple(map(int, s.split())) for s in sets.split(" / ")]
            assert int(c) >= last and abs(int(c) - sum(map(cost, sets))) <= .51
            last = int(c)
            got.append(frozenset(sets))
        assert len(got) == len(set(got)) and set(got) == want and want
        print(f"ok fixed_sets: {len(want)} choices of {kinds} on [{n}]")

    out = f"{tmp}/r6.bin"
    run("ruler_bin.py", out, f"{tmp}/alg6")
    a = array("H", Path(out).read_bytes())
    R = rulers(f"{tmp}/alg6")
    assert {tuple(a[i:i + 6]) for i in range(0, len(a), 6)} == set(R) | {tuple(r[-1] - x for x in reversed(r)) for r in R}
    assert len(a) == 6 * 4      # two of the three rulers are mirror images of each other
    print("ok ruler_bin")
print("PASS")
