#!/bin/bash
# The programs that search for partitions. leaf.h and the Python helpers against plain programs, then short runs of anneal, anneal2, pack and mirror on boards
# below the records; every partition found is checked by verify_partition.py. Needs AVX-512 for the runs (they are skipped without it). About 1 minute.
set -eo pipefail; D=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT; cd "$W"; export OMP_NUM_THREADS=1
python3 "$D/helpertest.py"
for w in 4 6; do g++ -std=c++20 -O2 -fopenmp -DW=$w "$D/leaftest.cpp" -o leaftest$w; ./leaftest$w; done
if ! grep -q avx512dq /proc/cpuinfo; then echo "SKIPPED: runs of anneal, anneal2, pack, mirror (no AVX-512)"; exit 0; fi
for p in anneal anneal2 mirror pack; do g++ -std=c++20 -O3 -ffast-math -march=native -fopenmp -DW=6 "$D/$p.cpp" -o $p & done; wait
g++ -std=c++20 -O3 -march=native -pthread "$D/../upper/gencat.cpp" -o gencat
# rulers: all with 11 marks and length at most 77, one with 12 marks, and algebraic ones with 17 to 20 marks
./gencat 78 2 g 11:2000 > /dev/null
python3 - <<'P'
import struct
R = set()
for a, b, c in struct.iter_unpack("<QQQ", open("g.11.bin", "rb").read()):
    s = [i for i in range(192) if (a | b << 64 | c << 128) >> i & 1]
    R.add(tuple(x - s[0] for x in s))
open("alg11", "w").write("".join(" ".join(map(str, r)) + "\n" for r in sorted(R)))
open("alg12", "w").write("0 2 6 24 29 40 43 55 68 75 76 85\n")
P
python3 "$D/ruler_bin.py" r11.bin alg11 > /dev/null
python3 "$D/short_rulers.py" . 17:236 18:300 19:335 20:345 > /dev/null
python3 "$D/short_rulers2.py" . 22:425 > /dev/null; g++ -std=c++20 -O3 -march=native -fopenmp -DW=8 "$D/anneal.cpp" -o anneal8
check() { # n k OUTPUT
  grep '^[0-9][0-9 ]*$' "$3" > part || { echo "FAIL [$1], $2 classes: no partition"; exit 1; }
  python3 "$D/../../partitions/verify_partition.py" $1 $2 part; }
FIX=11:3 GENSEC=2 ./anneal 106 10 50 1 1 . > o 2> /dev/null; check 106 10 o
FIX=17:4 GENSEC=3 ./anneal 212 15 50 1 1 . > o 2> /dev/null; check 212 15 o
FIX=11:3 GENSEC=2 ./anneal2 106 10 50 1 1 . > o 2> /dev/null; check 106 10 o
FIX=20:7 GENSEC=5 FTOP=4000 ./anneal2 330 19 50 1 1 . > o 2> /dev/null; check 330 19 o
FIX=22:9 GENSEC=10 G=1.25 FPOOL=2048 SMIN=-4 ./anneal8 425 22 90 1 1 . > o 2> /dev/null; check 425 22 o
PT=400 ./pack 280 9 6 2 7 500 choices alg18 alg19 2> /dev/null
python3 - <<'P'
C = [[list(map(int, s.split())) for s in l.split("/")] for l in open("choices")]
rulers = {tuple(map(int, l.split())) for K in (18, 19) for l in open(f"alg{K}")}
assert C
for c in C:
    p = [x for s in c for x in s]
    assert len(c) == 9 and len(set(p)) == len(p) and 1 <= min(p) and max(p) <= 280 and all(tuple(x - s[0] for x in s) in rulers for s in c)
print(f"ok pack: {len(C)} choices of nine disjoint rulers on [280], up to {max(sum(map(len, c)) for c in C)} points")
P
CHOICES=choices ./anneal2 280 17 50 1 1 . > o 2> /dev/null; check 280 17 o
python3 "$D/fixed_sets.py" . 100 12 300 > fixed
MIX=2 TOT=300 CUT=-9 SEC=20 ./mirror 100 10 50 2 fixed 11:r11.bin > o 2> /dev/null; check 100 10 o
python3 - <<'P'
C = {frozenset(map(int, l.split())) for l in open("part")}
assert all(frozenset(101 - x for x in c) in C for c in C)
print("ok mirror: the partition equals its mirror image")
P
echo PASS
