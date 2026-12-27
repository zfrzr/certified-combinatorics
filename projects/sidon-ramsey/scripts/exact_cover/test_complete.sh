#!/bin/bash
# Tests for check_complete_pack.py: verdicts and exit codes on real pack_v3 logs of small instances.
cd "$(dirname "$0")"; fail=0; D=$(mktemp -d)
g++ -O3 -march=native -std=c++17 -pthread -o $D/pv3 pack_v3.cpp || exit 1
P="--tabdir /nonexistent --rulerdir /nonexistent"
$D/pv3 36 5 $P --log $D/n36.log > /dev/null                 # no 5-split of [36]: complete
$D/pv3 35 5 $P --log $D/y35.log > /dev/null                 # [35] splits (found at the root of an N_F = 0 profile)
$D/pv3 36 5 $P --leafskip --log $D/s36.log > /dev/null      # leaves not tested
$D/pv3 51 6 $P --profile 1 --log $D/n51p1.log > /dev/null
$D/pv3 51 6 $P --profile 2 --log $D/n51q2.log > /dev/null
for i in 0 1 2; do $D/pv3 51 6 $P --profile 2 --part $i --nparts 3 --log $D/n51q2_$i.log > /dev/null; done
for i in 0 1; do $D/pv3 51 6 $P --profile 2 --sub2 --subpart $i 2 --log $D/n51q2s_$i.log > /dev/null; done
t() {  # t NAME WANT_EXIT ARGS...
  local name=$1 want=$2; shift 2; out=$(python3 check_complete_pack.py "$@" 2>&1); got=$?
  [ $got = $want ] && echo "  ok: $name (exit $got)" || { echo "  FAIL: $name: exit $got, want $want"; echo "$out" | tail -4; fail=1; }
}
t "[36] complete" 0 $D/n36.log
t "[35] FOUND at the root (N_F = 0) is not complete" 1 $D/y35.log
t "--leafskip log refused" 1 $D/s36.log
t "two profiles, each complete" 0 $D/n51p1.log $D/n51q2.log
t "3 parts union complete" 0 $D/n51q2_0.log $D/n51q2_1.log $D/n51q2_2.log
t "2 of 3 parts: incomplete" 1 $D/n51q2_0.log $D/n51q2_2.log
t "--part 1 3 on part 1 log" 0 --part 1 3 $D/n51q2_1.log
t "--part 1 3 on part 0 log refused" 1 --part 1 3 $D/n51q2_0.log
t "2 subparts union complete" 0 $D/n51q2s_0.log $D/n51q2s_1.log
t "1 of 2 subparts: incomplete" 1 $D/n51q2s_0.log
# a part of another run cannot complete this one (different options -> different run)
sed 's/ weights=[^ ]*/ weights=other/' $D/n51q2_1.log > $D/mix.log
t "mixed headers do not complete each other" 1 $D/n51q2_0.log $D/mix.log $D/n51q2_2.log
grep -v leafskip= $D/n36.log > /dev/null; sed 's/ leafskip=0//' $D/n36.log > $D/old.log
t "old header (no leafskip=) refused" 1 $D/old.log
t "old header with --allow-old-header" 0 --allow-old-header $D/old.log
sed '0,/result none/s/result none/result FOUND/' $D/n51q2.log > $D/f.log
t "FOUND task line" 1 $D/f.log
: > $D/empty.log; t "empty log refused" 1 $D/n51p1.log $D/empty.log
rm -rf $D
[ $fail = 0 ] && echo "ALL TESTS PASSED (check_complete_pack)" || echo "SOME TESTS FAILED (check_complete_pack)"
exit $fail
