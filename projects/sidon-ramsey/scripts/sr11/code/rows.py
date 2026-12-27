#!/usr/bin/env python3
"""rows.py OUT SEED ROWSHARE RULERS LIST RUNDIR [PIECES]: cold rows of the shape 3x14 + 8x13 of [146] with two programs that share no code:
rowshare (one search for all leaves of a row) and the solver of the run (letter d, packed kernel, one thread; started in RUNDIR, which holds bin/,
data/ and tab/). For random tasks and random row classes the counts must agree: leaves, classes chosen at every level summed over the leaves, nodes
handed to the general solver. RULERS: the Golomb rulers with 14 marks up to length 146; LIST: the binary list of the 13-sets up to cost 600.
One line per piece in OUT. PIECES: pieces per range of tasks (default 10; six ranges)."""
import os, random, re, subprocess, sys, time

out, seed, prog, rulers, cat, run = sys.argv[1:7]; pieces = int(sys.argv[7]) if len(sys.argv) > 7 else 10
out, prog, rulers, cat = map(os.path.abspath, (out, prog, rulers, cat)); random.seed(int(seed)); P = []          # (task, modulus, residue)
for lo, hi, mod in [(0, 30, 4001), (30, 100, 4001), (100, 1000, 2503), (1000, 6321, 1009), (6321, 30000, 211), (30000, 58417, 53)]:
    for _ in range(pieces): P.append((random.randrange(lo, hi), mod, random.randrange(mod)))
random.shuffle(P); bad = 0
for t, mod, rem in P:
    t0 = time.time(); a = subprocess.run(["nice", "-n", "19", prog, rulers, cat, "570", "1644", str(t), str(mod), str(rem)], capture_output=True, text=True).stdout; t1 = time.time()
    b = subprocess.run(["nice", "-n", "19", "bin/pack_192s_big5d", "146", "11", "--split", "1", "--sflast", "1", "--fam", "--layer", "1", "--rulerdir", "data", "--tabdir", "tab", "--cost", "570",
                        "--costlong", "data/c13_146_570.txt", "--profile", "21", "--threads", "1", "--tasks", str(t), str(t + 1), "--famrow", str(rem), str(mod), "--coldrows", "1644",
                        "--log", out + ".solver.log", "--sol", out + ".solver.sol"], capture_output=True, text=True, cwd=run).stdout; t2 = time.time()
    m = re.search(r"rows (\d+) leaves (\d+)", a); n = re.search(r"N by level:([ \d]+)  sum (\d+), handed (\d+)", a); z = re.search(r"last tests (\d+), of them with a Sidon set left (\d+)", a)
    f = re.search(r"pairs (\d+) sets scanned 0 hits (\d+) nodes handed to the stock solver (\d+)", b); l = re.search(r"classes chosen by level ([ \d]+);", b)
    rr = re.search(r"^RESULT (\S+).* leaves (\d+) ", b, re.M); q = re.search(r"coldrows 1644: rows run (\d+)", b)
    A = (m and m[2], n and n[1].split(), n and n[2], n and n[3]); B = (f and f[1], l and l[1].split(), f and f[2], f and f[3]); split = "SPLIT FOUND" in a or (z and z[2] != "0") or (rr and rr[1] != "none-in-this-part")
    if m and m[2] == "0" and rr and rr[2] == "0": st = "EQUAL (no leaf)"
    else: st = "EQUAL" if None not in A and z and rr and A == B else "DIFFERENT"
    bad += st == "DIFFERENT" or bool(split)
    with open(out, "a") as o:
        print("%s task %d rows %d mod %d: %s%s; leaves %s / %s, classes chosen %s / %s, handed over %s / %s, last classes tested %s, rows %s / %s, %s, %.0f s / %.0f s" % (time.strftime("%H:%M:%SZ", time.gmtime()), t, rem, mod, st,
              " SPLIT REPORTED" if split else "", A[0], B[0], A[2], B[2], A[3], B[3], z and z[1], m and m[1], q and q[1], rr and rr[1], t1 - t0, t2 - t1), file=o)
        if st == "DIFFERENT" or split: print("   ", A, B, "\n   ", a[-600:], "\n   ", b[-1500:], file=o)
with open(out, "a") as o: print("end", time.strftime("%H:%M:%SZ", time.gmtime()), "%d pieces, %d different or with a split" % (len(P), bad), file=o)
sys.exit(1 if bad else 0)
