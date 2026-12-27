#!/bin/bash
# Validation suite for pack_v3.cpp.
# usage: ./run_tests_v3.sh [--long]
#   short: brute.py vs pack_v3 (8 configs: DFS leaves, table leaves, --sub2 + threads, --norefl, --split 2,
#          min-first leaves only, LS leaves for >= 2 classes + weights, LS with DFS lists + no pair test,
#          full 16-byte tables instead of the compact tables, bucket index level 2 and no index,
#          shortest-first leaves off / for every leaf / with a 3-node cap (fallback path) / from 3 classes)
#          for k = 2..4 and every n <= SR(k); every 'exists' re-verified with verify.py.
#   --long: k=5 [35]/[36], k=6 [50]/[51], k=7 [65]/[66], with and without tables; yes-instance leaves cut from the
#          known [102] k=9 and [81] k=8 splits (yes_leaves.py).
set -u
cd "$(dirname "$0")"
g++ -O3 -march=native -std=c++17 -pthread -o pack_v3 pack_v3.cpp || exit 1
g++ -O3 -march=native -std=c++17 -o mktab mktab.cpp || exit 1
mkdir -p data/small
g++ -O3 -march=native -std=c++17 -o tabc tabc.cpp || exit 1
for t in 4 5 6 7 8 9; do [ -f data/small/tab${t}_L65.bin ] || ./mktab $t 65 data/small/tab${t}_L65.bin > /dev/null; done
for t in 4 5 6 7 8 9; do [ -f data/small/tab${t}_L65.cbin ] || ./tabc data/small/tab${t}_L65.bin data/small/tab${t}_L65.cbin > /dev/null; done
fail=0
CONFIGS=("--tabdir /nonexistent" "--tabdir data/small" "--tabdir data/small --sub2 --threads 3" "--norefl --tabdir data/small" "--split 2 --threads 2 --tabdir /nonexistent" "--tabdir data/small --semin 99" "--tabdir data/small --semin 2 --weights 5" "--tabdir /nonexistent --semin 2 --nopairdirect" "--tabdir data/small --nocompact" "--tabdir data/small --idx 2 --semin 2" "--tabdir data/small --noidx --sub2 --threads 2" "--tabdir data/small --sf 0" "--tabdir /nonexistent --sf 1" "--tabdir data/small --sf 1 --sfcap 3" "--tabdir data/small --sf 3 --sub2 --threads 2" "--tabdir data/small --sf 2 --share2" "--tabdir data/small --sf 2 --share2 --sub2 --threads 3" "--tabdir data/small --sf 2 --share3")
for k in 2 3 4; do
  case $k in 2) N=8;; 3) N=15;; 4) N=25;; esac
  for n in $(seq 3 $N); do
    b=$(python3 brute.py $n $k | awk '{print $1}')
    for cfg in "${CONFIGS[@]}"; do
      s=$(./pack_v3 $n $k $cfg --rulerdir /nonexistent --sol /tmp/v3_sol.txt 2>/dev/null | grep RESULT | awk '{print $2}')
      if [ "$s" = "exists" ]; then python3 verify.py $n $k /tmp/v3_sol.txt > /dev/null || { echo "  VERIFY FAIL n=$n k=$k cfg=$cfg"; fail=1; }; fi
      if [ "$s" != "$b" ]; then echo "  MISMATCH n=$n k=$k cfg='$cfg' brute=$b pack_v3=$s"; fail=1; fi
    done
  done
  echo "  k=$k: n=3..$N checked"
done
if [ "${1:-}" = "--long" ]; then
  for nk in "35 5 exists" "36 5 none" "50 6 exists" "51 6 none" "66 7 none" "65 7 exists"; do
    set -- $nk
    for cfg in "--tabdir data/small" "--tabdir /nonexistent" "--tabdir data/small --idx 2" "--tabdir data/small --sf 0" "--tabdir data/small --sf 2 --share2 --sub2"; do
      [ $1 -ge 65 ] && [ "$cfg" != "--tabdir data/small" ] && [ "$cfg" != "--tabdir data/small --sf 0" ] && [ "$cfg" != "--tabdir data/small --sf 2 --share2 --sub2" ] && continue
      out=$(./pack_v3 $1 $2 $cfg --rulerdir /nonexistent --threads 3 --sol /tmp/v3_sol.txt | grep RESULT); echo "  n=$1 k=$2 $cfg: $out"
      [ "$(echo $out | awk '{print $2}')" = "$3" ] || { echo "  EXPECTED $3"; fail=1; }
      [ "$3" = exists ] && { python3 verify.py $1 $2 /tmp/v3_sol.txt || fail=1; }
    done
  done
  # yes-instance control for the leaf engines: every remainder of the known [102] k=9 and [81] k=8 splits after
  # fixing the maximum classes (and any further classes, >= 2 left) must be found feasible, witness checked
  mkdir -p data/yes
  for tl in "9 72" "10 80"; do set -- $tl; [ -f data/yes/tab$1_L$2.cbin ] || { ./mktab $1 $2 data/yes/tab$1_L$2.bin > /dev/null && ./tabc data/yes/tab$1_L$2.bin data/yes/tab$1_L$2.cbin > /dev/null; }; done
  for w in "102 9 known_n102_k9.txt" "81 8 known_n81_k8.txt"; do
    set -- $w; nl=$(python3 yes_leaves.py $1 $2 ../witness/$3 /tmp/v3_yes.txt | awk '{print $1}')
    for cfg in "" "--sf 3"; do                         # (--sf 0, the older engines, do not finish the full remainders)
      out=$(LEAFBENCH=/tmp/v3_yes.txt timeout 1200 ./pack_v3 $1 $2 --tabdir data/yes --rulerdir /nonexistent $cfg 2>&1)
      echo "  yes-leaves n=$1 k=$2 $cfg: $(echo "$out" | tail -1 | cut -c1-60)"
      echo "$out" | grep -q "^leafbench: $nl leaves, $nl feasible" && ! echo "$out" | grep -q "BAD WITNESS" || { echo "  EXPECTED all $nl feasible"; fail=1; }
    done
  done
fi
[ $fail = 0 ] && echo "ALL TESTS PASSED" || echo "SOME TESTS FAILED"
exit $fail
