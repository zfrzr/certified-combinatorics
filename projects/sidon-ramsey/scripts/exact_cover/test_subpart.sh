#!/bin/bash
# --subpart r m (pack_v3): the union of the m subpart logs must be a complete run with the same node and leaf
# totals as the unsplit run; a split [50] k=6 run must still find a partition.
# usage: ./test_subpart.sh   (needs pack_v3 and data/small from run_tests_v3.sh)
set -u
cd "$(dirname "$0")"
D=$(mktemp -d); fail=0
tot() { cat "$@" | awk '/^sub /{for(i=1;i<=NF;i++){if($i=="nodes")n+=$(i+1);if($i=="leaves")l+=$(i+1)}} END{print n+0, l+0}'; }
for nkp in "36 5 5" "51 6 3"; do
  set -- $nkp
  for pr in $(seq 0 $(($3-1))); do
    C="--split 1 --sub2 --profile $pr --tabdir data/small --rulerdir /nonexistent"
    ./pack_v3 $1 $2 $C --threads 3 --log $D/whole_$1_$pr.log > /dev/null
    for m in 3 7; do
      for r in $(seq 0 $((m-1))); do
        ./pack_v3 $1 $2 $C --subpart $r $m --threads 2 --log $D/s_$1_${pr}_${m}_$r.log | grep -q "RESULT none " && { echo "  FAIL: subpart run claims a complete RESULT none"; fail=1; }
      done
      python3 check_complete_pack.py $D/s_$1_${pr}_${m}_*.log 2>&1 | grep -q "^COMPLETE: exhaustive" || { echo "  FAIL: union of $m subparts of [$1] profile $pr not complete"; fail=1; }
      [ "$(tot $D/whole_$1_$pr.log)" = "$(tot $D/s_$1_${pr}_${m}_*.log)" ] || { echo "  FAIL: totals differ [$1] profile $pr m=$m"; fail=1; }
      # leaving one subpart out must be detected (when that subpart has any subtask)
      if grep -q "^sub " $D/s_$1_${pr}_${m}_0.log; then
        python3 check_complete_pack.py $(ls $D/s_$1_${pr}_${m}_*.log | tail -n +2) 2>&1 | grep -q "^COMPLETE: exhaustive" && { echo "  FAIL: missing subpart not detected [$1] profile $pr m=$m"; fail=1; }
      fi
    done
    echo "  [$1] k=$2 profile $pr: unions of 3 and 7 subparts complete, totals (nodes leaves) $(tot $D/whole_$1_$pr.log)"
  done
done
f=0; for r in 0 1 2; do ./pack_v3 50 6 --split 1 --sub2 --subpart $r 3 --threads 2 --tabdir data/small --rulerdir /nonexistent --sol $D/sol_$r.txt | grep -q "RESULT exists" && { python3 verify.py 50 6 $D/sol_$r.txt > /dev/null && f=1; }; done
[ $f = 1 ] && echo "  [50] k=6: found in a subpart and verified" || { echo "  FAIL: [50] k=6 not found in any subpart"; fail=1; }
rm -rf $D
[ $fail = 0 ] && echo "SUBPART TESTS PASSED" || { echo "SUBPART TESTS FAILED"; exit 1; }
