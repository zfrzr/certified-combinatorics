#!/bin/bash
# The per-leaf epoch counters of the leaf engines (sfE, lsEp) are 64-bit. A 32-bit counter would wrap after
# 2^32 leaves in one thread and could then reuse stale cached lists. This test starts the counters just below
# 2^32 (--epoch0), so every run crosses the old wrap point, and requires verdict, node and leaf counts to equal
# the default run, for the shortest-first engine, the LS engine and both together; a yes-instance must still be found.
# usage: ./test_epoch.sh   (needs pack_v3 and data/small from run_tests_v3.sh)
set -u
cd "$(dirname "$0")"
fail=0; E=4294967290
for nk in "36 5" "50 6" "51 6" "66 7"; do
  set -- $nk
  for cfg in "" "--sf 0" "--sf 3" "--sf 0 --semin 2" "--semin 99"; do
    a=$(./pack_v3 $1 $2 $cfg --tabdir data/small --rulerdir /nonexistent --threads 1 --sol /tmp/ep_a.txt | grep RESULT | awk '{print $2, $4, $6}')
    b=$(./pack_v3 $1 $2 $cfg --epoch0 $E --tabdir data/small --rulerdir /nonexistent --threads 1 --sol /tmp/ep_b.txt | grep RESULT | awk '{print $2, $4, $6}')
    [ "$a" = "$b" ] || { echo "  FAIL n=$1 k=$2 cfg='$cfg': default '$a' vs epoch0 '$b'"; fail=1; }
    case "$b" in exists*) python3 verify.py $1 $2 /tmp/ep_b.txt > /dev/null || { echo "  VERIFY FAIL n=$1 k=$2 cfg='$cfg'"; fail=1; };; esac
  done
  echo "  [$1] k=$2: 5 configs agree across the 2^32 boundary ($a)"
done
[ $fail = 0 ] && echo "EPOCH TESTS PASSED" || { echo "EPOCH TESTS FAILED"; exit 1; }
