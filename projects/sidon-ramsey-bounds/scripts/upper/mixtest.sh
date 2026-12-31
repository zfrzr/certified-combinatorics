#!/bin/bash
# mix.cpp against brute force: every split of [16..19] into 4 Sidon sets (counts up to reflection), per shape and all shapes at once. About 1 min.
set -e; D=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d); cd "$W"
g++ -O3 -march=native -pthread "$D/mix.cpp" -o mix; g++ -O3 -march=native -pthread "$D/gencat.cpp" -o gencat; g++ -O2 "$D/mixbrute.cpp" -o brute
bad=0; ck(){ local got; got=$(./mix $1 4 "$2" "$3" s$1 | sed -n 's/^RESULT COMPLETE, \([0-9]*\) .*/\1/p'); if [ "$got" = "$4" ]; then echo "ok [$1] $2 $3: $got"; else echo "FAIL [$1] $2 $3: $got, want $4"; bad=1; fi; }
for n in 16 17 18 19; do ./gencat $n 4 s$n 4:2000 5:2000 6:2000 >/dev/null; ./brute $n > br$n; done
tot(){ sed -n 's/^total 4 classes //p' br$1; }; sh(){ sed -n "s/^$2 : //p" br$1; }
ck 16 4x4 4:0 $(sh 16 "4 4 4 4"); ck 17 "5x1 4x3" 5:70 $(sh 17 "5 4 4 4"); ck 18 "5x2 4x2" 5:-40 $(sh 18 "5 5 4 4"); ck 19 "5x3 4x1" 5:0 $(sh 19 "5 5 5 4"); ck 19 "5x3 4x1" 5:80 $(sh 19 "5 5 5 4")
for a in 170 300; do ck 16 any4 "a:$a 5 4" $(tot 16); ck 17 any4 "a:$a 5 4" $(tot 17); ck 18 any4 "a:$a 6 5 4" $(tot 18); ck 19 any4 "a:$a 6 5 4" $(tot 19); done
# whole boards through the search from free points only (mix open), key total = cost of [n] + 4*14*230 - 230 n
for x in "16 5 630" "17 5 708" "18 6 708" "19 6 788"; do set -- $x; echo "4 $(($3+230*(56-$1))) $(seq -s' ' $1)" > o$1; got=$(./mix open $1 1 o$1 $2 230 | sed -n 's/^line 1 .*splits \([0-9]*\) .*/\1/p'); [ "$got" = "$(tot $1)" ] && echo "ok [$1] open: $got" || { echo "FAIL [$1] open: $got"; bad=1; }; done
rm -rf "$W"; [ $bad = 0 ] && echo PASS || { echo FAIL; exit 1; }
