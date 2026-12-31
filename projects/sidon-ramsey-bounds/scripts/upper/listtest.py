"""listtest.py BINDIR: the lists of gencat, cat_lists and gen2 against listbrute (plain enumeration), set by set.

gencat and cat_lists share their enumeration of rulers, so comparing them with each other is not enough.
"""
import os, struct, subprocess, sys, tempfile
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

BIN = Path(sys.argv[1]).resolve()
WT = "100,97,92,89,84,80,75,72,68,64,60,57,54,52,48,45,42,39,37,34,31,29,27,25,24,22,19,17,16,14,12,10,8,7,5,4,3,3,2,1,0,0"
# n, K, cap: small sizes across the 64-bit word limits (n > 64, n > 128), and sizes near the shortest ruler with K marks
CASES = [(20, 5, 2000), (30, 6, 2000), (30, 6, 250), (40, 7, 300), (45, 9, 2000), (46, 8, 350), (56, 9, 420), (66, 4, 2000),
         (66, 6, 160), (70, 6, 150), (130, 4, 60), (131, 5, 40), (174, 4, 30)]


def run(prog, *args):
    return subprocess.run([str(BIN / prog), *map(str, args)], check=True, capture_output=True, text=True, env={**os.environ, "WT": WT}).stdout


def gencat(path):
    data = path.read_bytes()
    assert len(data) % 24 == 0
    out = []
    for a, b, c in struct.iter_unpack("<QQQ", data):
        m = a | b << 64 | c << 128
        s = []
        while m:
            s.append((m & -m).bit_length())
            m &= m - 1
        out.append(tuple(s))
    return out


def sid2(path):
    data = path.read_bytes()
    assert data[:4] == b"SID2" and len(data) == 32 * (1 + struct.unpack_from("<Q", data, 8)[0])
    return [tuple(data[i + 2:i + 2 + data[4]]) for i in range(32, len(data), 32)]


def check(tmp, n, K, cap):
    total, number = map(int, run("listbrute", n, K, cap, tmp / "brute").split())
    want = [tuple(map(int, l.split())) for l in (tmp / "brute").read_text().splitlines()]
    assert len(want) == number
    run("gencat", n, 1, tmp / "a", f"{K}:{cap}")
    assert sorted(gencat(tmp / f"a.{K}.bin")) == want, ("gencat", n, K, cap)
    assert (tmp / f"a.{K}.cap").read_text().split() == [str(cap), str(total)], ("gencat count", n, K, cap)
    names = "gencat"
    if cap <= 420:
        run("gencat", n, 1, tmp / "c", f"{K}:{cap}c")
        assert sorted(gencat(tmp / f"c.{K}.bin")) == want, ("gencat, cost only", n, K, cap)
        names += ", gencat c"
    if K >= 6:
        run("cat_lists", K, n, cap, 1, tmp / "b")
        assert sorted(sid2(tmp / "b")) == want, ("cat_lists", n, K, cap)
        run("gen2", K, n, cap, tmp / "d")
        assert sorted(sid2(tmp / "d")) == want, ("gen2", n, K, cap)
        names += ", cat_lists, gen2"
    return f"ok [{n}] {K}-sets, cost <= {cap}: {number} of {total} ({names})"


def job(case):
    with tempfile.TemporaryDirectory() as tmp:
        return check(Path(tmp), *case)


if __name__ == "__main__":
    with ProcessPoolExecutor(4) as pool:
        for line in pool.map(job, CASES):
            print(line, flush=True)
    print("PASS")
