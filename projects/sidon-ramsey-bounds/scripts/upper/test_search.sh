#!/bin/bash
# The search programs for the upper bound. Lists against plain enumeration (listtest.py), excl.cpp and ex2.cpp against brute force on [16] to [19] (excltest.py),
# excl.cpp, ex2.cpp, open_keys.cpp and dec2.cpp on our 13-split, hidden among other sets (hiddentest.py),
# open_keys.cpp and open_rulers.cpp against brute force on random point sets (opentest.py), mix.cpp against brute force on the same boards (mixtest.sh), and both programs with their own lists on known cases: [65] has seven 7-splits up to reflection,
# [83] has no 8-split. mix and excl need AVX-512; without it they are not tested. About 8 minutes on 4 threads.
set -eo pipefail; D=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d); trap 'rm -rf "$W"' EXIT; cd "$W"; T=${1:-4}
for p in gencat cat_lists gen2 listbrute mixbrute cmpsets open_keys open_rulers openbrute; do g++ -std=c++20 -O3 -march=native -pthread "$D/$p.cpp" -o $p & done; wait
python3 "$D/listtest.py" .
python3 "$D/opentest.py" .
if ! grep -q avx512dq /proc/cpuinfo; then echo "SKIPPED: tests of mix and excl (no AVX-512)"; exit 0; fi
for p in mix excl ex2 dec2; do g++ -std=c++20 -O3 -march=native -pthread -DBUND=1 "$D/$p.cpp" -o $p & done; wait
python3 "$D/excltest.py" .
python3 "$D/hiddentest.py" .
bash "$D/mixtest.sh"
check() { # n k D "size:cap .." WANT
  local n=$1 k=$2 D=$3 want=$5 sizes=() two=() f; ./gencat $n $T a $4 > /dev/null
  for f in $4; do ./cat_lists ${f%:*} $n ${f#*:} $T b.${f%:*} > /dev/null; sizes+=(${f%:*}); two+=(b.${f%:*}); ./cmpsets a.${f%:*}.bin b.${f%:*}; done
  local x y; x=$(./mix $n $T any$k "a:$D ${sizes[*]}" a | sed -n 's/^RESULT COMPLETE, \([0-9]*\) .*/\1/p')
  y=$(./excl $n $k ${sizes[0]} $D $T out.open "${two[@]}" | sed -n 's/^RESULT.*open 0 splits \([0-9]*\).*/\1/p')
  [ "$x" = "$want" ] && [ "$y" = "$want" ] && echo "ok [$n] k = $k: $x and $y splits" || { echo "FAIL [$n] k = $k: '$x' and '$y', want $want"; exit 1; }
}
check 65 7 230 "10:2000 9:700 8:500" 7
check 83 8 230 "11:2000 10:450 9:220" 0
echo PASS
