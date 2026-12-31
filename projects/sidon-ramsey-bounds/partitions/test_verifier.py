"""verify_partition.py accepts the seven partitions and rejects every kind of damaged one."""
import subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def valid(n, k, classes):
    with tempfile.NamedTemporaryFile("w", suffix=".txt") as f:
        f.write("\n".join(" ".join(map(str, c)) for c in classes) + "\n")
        f.flush()
        r = subprocess.run([sys.executable, HERE / "verify_partition.py", str(n), str(k), f.name], capture_output=True, text=True)
    assert r.returncode in (0, 1) and (r.returncode == 0) == r.stdout.splitlines()[-1].startswith("VALID"), r
    return r.returncode == 0


assert valid(7, 2, [[1, 2, 5, 7], [3, 4, 6]])
assert not valid(4, 1, [[1, 2, 3, 4]])          # not a Sidon set
assert not valid(3, 1, [[1, 2, 3]])             # 1 + 3 = 2 + 2
files = sorted(HERE.glob("n*_k*.txt"))
assert len(files) == 9
for f in files:
    n, k = (int(s[1:]) for s in f.stem.split("_"))
    good = [list(map(int, l.split())) for l in f.read_text().splitlines()]
    copy = lambda: [c[:] for c in good]
    assert valid(n, k, good)
    assert not valid(n, k - 1, good)            # too many classes
    assert not valid(n + 1, k, good)            # a point is missing
    assert not valid(n - 1, k, good)            # a point outside of [n]
    c = copy(); c[0].pop(); assert not valid(n, k, c)
    c = copy(); c[1].append(c[0][0]); assert not valid(n, k, c)            # a point in two classes
    c = copy(); c[0][0] = c[1][0]; assert not valid(n, k, c)               # one point twice, one missing
    # exchange two points of two classes so that a class is no longer a Sidon set
    sidon = lambda s: len({b - a for a in s for b in s if a < b}) == len(s) * (len(s) - 1) // 2
    done = 0
    for i in range(len(good[0])):
        c = copy(); c[0][i], c[1][0] = c[1][0], c[0][i]
        ok = sidon(c[0]) and sidon(c[1])
        assert valid(n, k, c) == ok
        done += not ok
    assert done
    print(f"ok {f.name}")
print("PASS")
