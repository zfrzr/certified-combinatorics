#!/bin/bash
# The search for a partition of [N] into 13 Sidon sets, N = 199 or 200. usage: run_13.sh N DIR [threads]. Every step leaves its files in DIR and is skipped if they
# are there. [199]: 134 CPU hours for the search, 15 for the open nodes. [200]: about 80 CPU hours for the lists, 11 for the search, 4 for the open nodes. More for step 4.
set -eo pipefail; S=$(cd "$(dirname "$0")" && pwd); N=$1; T=${3:-4}; mkdir -p "$2"; cd "$2"
case $N in
  199) M=16; D=250; P=2000; LOW=945; HIGH=965; export WIDE=5;;
  200) M=17; D=240; P=500; LOW=1155; HIGH=1175;;
  *) echo "N must be 199 or 200"; exit 2;;
esac
for p in cat_lists excl open_keys open_rulers; do [ -x $p ] || g++ -std=c++20 -O3 -march=native -pthread "$S/$p.cpp" -o $p; done
export WT=$(cat "$S/w13.txt") PARTS=$P SPLITS=1000 N M D SIZES="$(seq -s ' ' $M -1 13)"

# 1. Lists of all Sidon sets with key = cost + D * (M - points) at most LOW, and at most HIGH for the open nodes.
for key in $LOW $HIGH; do mkdir -p $key; for K in $SIZES; do
  [ -s $key/$K ] || { ./cat_lists $K $N $((key - D * (M - K))) $T new.$K > /dev/null; mv new.$K $key/$K; }; done; done
export LISTS="$(printf "$LOW/%s " $SIZES)"; LONG="$(printf "$HIGH/%s " $SIZES)"

# 2. The search, in P parts.
part() { [ -s r.$1 ] && return; PART=$1 ./excl $N 13 $M $D 1 o.$1 $LISTS > t.$1; mv t.$1 r.$1; }
export -f part; seq 0 $((P - 1)) | xargs -P $T -I{} bash -c 'part {}'
[ $(cat r.* | grep -c ^RESULT) = $P ]
cat r.* | awk '/^RESULT/ { for (i = 1; i < NF; i++) if ($i ~ /^(nodes|open|splits)$/) s[$i] += $(i + 1) } END { printf "nodes %.0f open %d splits %d\n", s["nodes"], s["open"], s["splits"] }'

# 3. The open nodes: first the sets of the longer lists. What is left goes to open.und.
[ -s step3 ] || { cat o.* | LC_ALL=C sort > open; ./open_keys $N $M $D $T open -1 $LONG > new; mv new step3; }
cat step3; LC_ALL=C sort -u open.und > left

# 4. The complete lists of rulers with 16 and, for [200], 17 marks, from all Sidon sets of these sizes (every cost is below 9000).
BIG=15; for K in $(seq 16 $M); do [ -s R$K ] || { ./cat_lists $K $N 9000 $T all.$K > /dev/null; python3 "$S/rulers.py" all.$K R$K; }; BIG="$BIG $K R$K"; done

# 5. The rest: more than 15 points per class (open_rulers is slow on these with 6 classes), at most 3 classes, or more.
: > left.big; : > left.3; : > left.4
awk '{ m = NF - 3; print > (m > 15 * $1 && $1 < 6 ? "left.big" : $1 <= 3 ? "left.3" : "left.4") }' left
for f in left.big left.3; do ./open_rulers $N 15 $T $f ${BIG#* }; done
BIG=$BIG ./open_keys $N $M $D $T left.4 0 $LONG
