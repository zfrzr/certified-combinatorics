#!/bin/bash
# Test suite for the proof-trace tools (enum_sidon, pack_v3 --trace, check_trace).
# usage: ./run_tests_trace.sh [enum] [trace] [mut] [split] [control]     (no argument = all sections)
set -u
cd "$(dirname "$0")"
EC=../exact_cover
SECTIONS="${*:-enum trace mut split control}"
fail=0
ok()  { echo "  ok: $*"; }
bad() { echo "  FAIL: $*"; fail=1; }
g++ -O3 -march=native -std=c++17 -pthread -o enum_sidon enum_sidon.cpp || exit 1

if [[ " $SECTIONS " == *" enum "* ]]; then
  echo "== enum_sidon"
  # optimal Golomb rulers (both reflections): 9 marks/44: 2, 10/55: 2, 11/72: 4, 12/85: 2
  for mlc in "9 44 2" "10 55 2" "11 72 4" "12 85 2"; do
    set -- $mlc
    out=$(./enum_sidon $1 $(($2 + 1)) --threads 4)
    # length exactly L: rulers of length L; none shorter (G bootstrapped by the program)
    c=$(echo "$out" | awk -v L=$2 '$1=="L="L {split($2,a,"="); print a[2]}')
    tot=$(echo "$out" | tail -1 | sed 's/.*rulers=\([0-9]*\).*/\1/')
    [ "$c" = "$3" ] && [ "$tot" = "$3" ] && ok "$1 marks: $c rulers of length $2, none shorter" || bad "$1 marks length $2: got '$c' (total $tot), want $3"
  done
  # 12-subsets of [105]: same list as derived from rulers.cpp (count 251,254, sha256 of sorted list)
  [ -f $EC/data/rulers12_L105.txt ] || { g++ -O3 -march=native -std=c++17 -o $EC/rulers $EC/rulers.cpp && mkdir -p $EC/data && $EC/rulers 12 105 $EC/data/rulers12_L105.txt > /dev/null; }
  ./enum_sidon 12 105 --threads 4 --list /tmp/enum12_105.txt | tail -1
  python3 -c "
n=105
with open('/tmp/rul12_105.txt','w') as out:
  for line in open('$EC/data/rulers12_L105.txt'):
    r=list(map(int,line.split()))
    if r[-1]<=n-1:
      for a in range(1,n-r[-1]+1): out.write(' '.join(str(x+a) for x in r)+'\n')"
  h1=$(LC_ALL=C sort /tmp/enum12_105.txt | sha256sum | cut -c1-64); c1=$(wc -l < /tmp/enum12_105.txt)
  h2=$(LC_ALL=C sort /tmp/rul12_105.txt | sha256sum | cut -c1-64); c2=$(wc -l < /tmp/rul12_105.txt)
  [ "$h1" = "$h2" ] && [ "$c1" = 251254 ] && [ "$c2" = 251254 ] && ok "12-subsets of [105]: $c1 = rulers.cpp list, sha256 $h1" || bad "12-subsets of [105]: enum $c1 $h1 vs rulers $c2 $h2"
  # no 13-element Sidon subset of [104] (no 13-mark ruler of length <= 103); positive control [107]
  out=$(./enum_sidon 13 104 --threads 4 | tail -1); echo "  $out"
  [[ "$out" == *"rulers=0 sidon_subsets=0" ]] && ok "no 13-element Sidon subset of [104]" || bad "13 in [104]"
  out=$(./enum_sidon 13 107 --threads 4 | tail -1); echo "  $out"
  [[ "$out" == *"rulers=2 sidon_subsets=2" ]] && ok "control: 13-mark rulers of length 106: 2" || bad "13 in [107]"
fi

if [[ " $SECTIONS " == *" trace "* || " $SECTIONS " == *" mut "* || " $SECTIONS " == *" split "* || " $SECTIONS " == *" control "* ]]; then
  g++ -O3 -march=native -std=c++17 -pthread -o pack_v3 $EC/pack_v3.cpp || exit 1
  g++ ${CT_CXXFLAGS:--O3 -march=native} -std=c++17 -pthread -o check_trace check_trace.cpp || exit 1    # CT_CXXFLAGS: e.g. a sanitizer build
  g++ -O3 -march=native -std=c++17 -o $EC/mktab $EC/mktab.cpp || exit 1
  mkdir -p $EC/data/small
  for t in 4 5 6 7 8 9; do [ -f $EC/data/small/tab${t}_L65.bin ] || $EC/mktab $t 65 $EC/data/small/tab${t}_L65.bin > /dev/null; done
fi
TABS="--tab 4 --tab 5 --tab 6 --tab 7 --tab 8 --tab 9"
verdict() { ./check_trace "$@" 2>&1 | grep VERDICT | awk '{print $2}'; }

if [[ " $SECTIONS " == *" trace "* ]]; then
  echo "== pack_v3 --trace + check_trace vs brute.py (k=2..4, every n <= SR(k))"
  # pack_v3 configurations: default, tables + sub2 + threads, no reflection, no clique mode (every node
  # generic), leaves not tested by pack_v3 at all (--leafskip: the checker alone decides every leaf)
  CONFIGS=("--tabdir /nonexistent" "--tabdir $EC/data/small --sub2 --threads 3" "--norefl --tabdir /nonexistent"
           "--cliquenf 0 --prenf 0 --tabdir /nonexistent" "--leafskip --tabdir /nonexistent")
  for k in 2 3 4; do
    case $k in 2) N=8;; 3) N=15;; 4) N=25;; esac
    agree=0
    for n in $(seq 3 $N); do
      b=$(python3 $EC/brute.py $n $k | awk '{print $1}')
      for ci in "${!CONFIGS[@]}"; do
        ./pack_v3 $n $k ${CONFIGS[$ci]} --rulerdir /nonexistent --trace /tmp/tt.trc > /dev/null 2>&1
        for ct in "" "$TABS"; do
          v=$(verdict $ct /tmp/tt.trc)
          if [ "$b" = none ] && [ "$v" != VALID ]; then bad "n=$n k=$k cfg='${CONFIGS[$ci]}' checker '$ct': brute none, checker $v"
          elif [ "$b" = exists ] && [ "$v" = VALID ]; then bad "n=$n k=$k cfg='${CONFIGS[$ci]}': brute exists, checker VALID"
          else agree=$((agree + 1)); fi
        done
      done
    done
    echo "  k=$k: n=3..$N, $agree (instance, pack_v3 config, checker config) triples agree with brute.py"
  done
  # per profile, leaves decided by the checker alone (--leafskip): VALID iff that profile is infeasible
  # (brute_profile.py); exercises both leaf routines (pick with a remainder class, exact cover)
  agree=0; nfeas=0; nprof=0
  for nk in "12 3" "13 3" "14 3" "17 4" "18 4" "19 4" "20 4" "21 4" "22 4" "23 4" "24 4"; do
    set -- $nk; n=$1; k=$2
    out=$(./pack_v3 $n $k --leafskip --tabdir /nonexistent --rulerdir /nonexistent --trace /tmp/tp.trc)
    M=$(echo "$out" | head -1 | sed 's/.*M=\([0-9]*\).*/\1/'); np=$(echo "$out" | grep -c "^profile")
    for p in $(seq 0 $((np - 1))); do
      parts=$(echo "$out" | grep "^profile $p " | sed 's/.*(\(.*\)).*/\1/' | tr ',' ' ')
      sizes=""; c=0; for d in $parts; do sizes="$sizes $((M - d))"; c=$((c + 1)); done
      for i in $(seq 1 $((k - c))); do sizes="$sizes $M"; done
      b=$(python3 brute_profile.py $n $sizes); [ "$b" = exists ] && nfeas=$((nfeas + 1)); nprof=$((nprof + 1))
      ./pack_v3 $n $k --profile $p --leafskip --tabdir /nonexistent --rulerdir /nonexistent --trace /tmp/tp.trc > /dev/null
      for ct in "" "$TABS" "--sf 0" "--sf 2" "$TABS --sf 2" "--tab 5:12 --tab 6:18 --tab 7:26 --tab 8:36 --sf 2"; do
        r=$(./check_trace $ct /tmp/tp.trc | grep -E "REJECT|VERDICT" | head -1)
        if [ "$b" = exists ]; then [[ "$r" == *"leaf is feasible"* ]] || { bad "[$n] k=$k profile ($parts) feasible, checker: $r"; continue; }
        else [[ "$r" == *INCOMPLETE* ]] || { bad "[$n] k=$k profile ($parts) infeasible, checker: $r"; continue; }; fi
        agree=$((agree + 1))
      done
    done
  done
  echo "  per-profile leaf decisions (pack_v3 --leafskip, single profile): $agree (profile, checker config) pairs agree with brute_profile.py ($nprof profiles, $nfeas feasible)"
  # pack_v3 output is unchanged by --trace (same nodes / leaves)
  # (the last two run the generic-node lookahead, which the default clique mode hides at these sizes)
  for nk in "51 6" "25 4" "51 6 --cliquenf 0 --prenf 0" "36 5 --cliquenf 0 --prenf 0"; do
    a=$(./pack_v3 $nk --tabdir /nonexistent --rulerdir /nonexistent | grep RESULT | awk '{print $2,$3,$4,$5,$6}')
    c=$(./pack_v3 $nk --tabdir /nonexistent --rulerdir /nonexistent --trace /tmp/tt.trc | grep RESULT | awk '{print $2,$3,$4,$5,$6}')
    [ "$a" = "$c" ] && ok "[$nk]: pack_v3 with/without --trace: $a" || bad "--trace changes pack_v3 output ($nk): '$a' vs '$c'"
  done
  echo "== larger instances"
  for nkx in "36 5 VALID" "51 6 VALID" "66 7 VALID"; do
    set -- $nkx
    ./pack_v3 $1 $2 --tabdir $EC/data/small --rulerdir /nonexistent --threads 3 --trace /tmp/tt_$1.trc | grep RESULT
    out=$(./check_trace $TABS /tmp/tt_$1.trc | tail -2 | tr '\n' ' '); echo "  check_trace: $out"
    v=$(echo "$out" | grep -o 'VERDICT: [A-Z]*' | awk '{print $2}')
    [ "$v" = "$3" ] && ok "[$1] k=$2: $v" || bad "[$1] k=$2: $v, want $3"
    o3=$(./check_trace $TABS --sf 2 /tmp/tt_$1.trc | tail -2 | tr '\n' ' ')
    [ "$o3" = "$out" ] && ok "[$1] k=$2: --sf 2 gives the identical summary" || bad "[$1] --sf 2: '$o3' vs '$out'"
    o2=$(./check_trace $TABS --threads 4 /tmp/tt_$1.trc | tail -2 | tr '\n' ' ')
    [ "$o2" = "$out" ] && ok "[$1] k=$2: --threads 4 gives the identical summary" || bad "[$1] --threads 4: '$o2' vs '$out'"
  done
  # feasible instances, traced with --leafskip (pack_v3 never finds the partition and writes a complete
  # trace): the checker must find the feasible leaf itself and reject
  for nk in "35 5" "50 6"; do
    set -- $nk
    ./pack_v3 $1 $2 --leafskip --tabdir /nonexistent --rulerdir /nonexistent --threads 3 --trace /tmp/tt_$1.trc > /dev/null
    for sf in 0 1 2; do
      out=$(./check_trace $TABS --sf $sf /tmp/tt_$1.trc | grep -E "REJECT|VERDICT" | cut -c1-60 | tr '\n' ' ')
      [[ "$out" == *"leaf is feasible"*"INVALID"* ]] && ok "[$1] k=$2 (exists), --leafskip trace, --sf $sf: $out" || bad "[$1] k=$2 --sf $sf: $out"
    done
  done
fi

if [[ " $SECTIONS " == *" mut "* ]]; then
  echo "== mutation tests (every mutated trace must be rejected or incomplete)"
  ./pack_v3 51 6 --tabdir /nonexistent --rulerdir /nonexistent --trace /tmp/mu_a.trc > /dev/null
  # mu_b, mu_c: --looknode 0, because `reason` needs "every earlier test is false at a closed node": the generic
  # lookahead writes '2' before P0 is tested, so with it a '2' -> '0' mutant can be a valid trace (stock checker
  # accepts it too). mu_d: the same search as mu_b with the lookahead ('2' children whose list was never built).
  ./pack_v3 51 6 --cliquenf 0 --prenf 0 --looknode 0 --tabdir /nonexistent --rulerdir /nonexistent --trace /tmp/mu_b.trc > /dev/null
  ./pack_v3 36 5 --cliquenf 0 --prenf 0 --looknode 0 --tabdir /nonexistent --rulerdir /nonexistent --trace /tmp/mu_c.trc > /dev/null
  ./pack_v3 51 6 --cliquenf 0 --prenf 0 --tabdir /nonexistent --rulerdir /nonexistent --trace /tmp/mu_d.trc > /dev/null
  for f in /tmp/mu_a.trc /tmp/mu_b.trc /tmp/mu_c.trc /tmp/mu_d.trc; do
    v=$(verdict $f); [ "$v" = VALID ] && ok "unmutated $(basename $f): VALID ($(python3 trace_tool.py stats $f))" || bad "unmutated $f: $v"
  done
  for kind in dropchild extrachild cover reason leaf2prune leafcount leafhash truncate dropchunk taskid to2 from2; do
    nm=0; nrej=0
    for f in /tmp/mu_a.trc /tmp/mu_b.trc /tmp/mu_c.trc /tmp/mu_d.trc; do
      [ $kind = reason ] && [ $f = /tmp/mu_d.trc ] && continue
      for seed in 1 2 3 4 5; do
        python3 trace_tool.py mutate $kind $f /tmp/mu_x.trc $seed || continue
        for th in 1 3; do
          nm=$((nm + 1)); v=$(verdict --threads $th /tmp/mu_x.trc)
          if [ "$v" = VALID ]; then bad "mutation $kind seed $seed of $f accepted (--threads $th)"; else nrej=$((nrej + 1)); fi
        done
      done
    done
    [ $nm -gt 0 ] && [ $nm = $nrej ] && ok "$kind: $nrej/$nm mutants rejected" || { [ $nm = 0 ] && bad "$kind: no applicable record"; }
  done
fi

if [[ " $SECTIONS " == *" split "* ]]; then
  echo "== split checking (--part/--nparts/--done-out, merged with --done-in)"
  ./pack_v3 66 7 --tabdir $EC/data/small --rulerdir /nonexistent --threads 3 --trace /tmp/sp66.trc > /dev/null
  ./pack_v3 51 6 --tabdir /nonexistent --rulerdir /nonexistent --trace /tmp/sp51.trc > /dev/null
  ref=$(./check_trace $TABS /tmp/sp66.trc | tail -3)
  rm -f /tmp/sp66_*.done
  for i in 0 1 2; do
    o=$(./check_trace $TABS --threads 2 --part $i --nparts 3 --done-out /tmp/sp66_$i.done /tmp/sp66.trc)
    echo "$o" | grep -q "^PART VERIFIED" && ok "part $i/3: $(echo "$o" | grep '^PART')" || bad "part $i/3: $(echo "$o" | tail -2 | tr '\n' ' ')"
  done
  # every task in exactly one part
  tot=$(cat /tmp/sp66_*.done | grep -vc '^#'); uniq=$(cat /tmp/sp66_*.done | grep -v '^#' | awk '{print $1,$2}' | sort -u | wc -l)
  [ "$tot" = "$uniq" ] && ok "parts are disjoint ($tot tasks)" || bad "parts overlap: $tot lines, $uniq distinct"
  m=$(./check_trace --done-in /tmp/sp66_0.done --done-in /tmp/sp66_1.done --done-in /tmp/sp66_2.done /tmp/sp66.trc)
  [ "$(echo "$m" | tail -3)" = "$ref" ] && ok "merge of 3 parts = single run: $(echo "$m" | tail -1)" || bad "merge differs: '$(echo "$m" | tail -3 | tr '\n' ' ')' vs '$(echo "$ref" | tr '\n' ' ')'"
  echo "$m" | grep -q "re-decided by this run: 0 task chunks" && ok "merge re-checked no task" || bad "merge re-checked tasks: $(echo "$m" | grep 're-decided')"
  # missing part: unlisted tasks are checked by the merging run itself -> still VALID, same totals
  m=$(./check_trace $TABS --done-in /tmp/sp66_0.done --done-in /tmp/sp66_2.done /tmp/sp66.trc)
  [ "$(echo "$m" | tail -3)" = "$ref" ] && ok "merge with part 1 missing: the merging run checks part 1 itself" || bad "partial merge: $(echo "$m" | tail -3 | tr '\n' ' ')"
  # done file from another trace, tampered hash, tampered task id, done file alone with a cut trace
  v=$(verdict --done-in /tmp/sp66_0.done /tmp/sp51.trc); [ "$v" = INVALID ] && ok "done file of another instance: INVALID" || bad "foreign done file: $v"
  sed '0,/^[^#]/s/^\([^#][^ ]* [^ ]* \)[0-9a-f]/\1z/' /tmp/sp66_0.done > /tmp/sp66_bad.done
  v=$(verdict --done-in /tmp/sp66_bad.done --done-in /tmp/sp66_1.done --done-in /tmp/sp66_2.done /tmp/sp66.trc); [ "$v" = INVALID ] && ok "tampered chunk hash: INVALID" || bad "tampered hash: $v"
  awk '!/^#/ && !d {$2 = $2 + 100000; d = 1} {print}' /tmp/sp66_0.done > /tmp/sp66_bad.done
  v=$(verdict --done-in /tmp/sp66_bad.done --done-in /tmp/sp66_1.done --done-in /tmp/sp66_2.done /tmp/sp66.trc); [ "$v" = INVALID ] && ok "done entry for a task not in the trace: INVALID" || bad "unknown task: $v"
  # the same trace file given twice: every task chunk appears twice
  v=$(verdict $TABS /tmp/sp66.trc /tmp/sp66.trc); [ "$v" = INVALID ] && ok "duplicate task chunks: INVALID" || bad "duplicate chunks: $v"
  v=$(verdict --done-in /tmp/sp66_0.done --done-in /tmp/sp66_1.done --done-in /tmp/sp66_2.done /tmp/sp66.trc /tmp/sp66.trc); [ "$v" = INVALID ] && ok "duplicate task chunks with done files: INVALID" || bad "duplicate chunks (merge): $v"
  # SRDONE1 done files (FNV-1a of the chunk body) written by the older build 3d2fbfd merge with SRDONE2 ones
  if g++ -O3 -march=native -std=c++17 -pthread -o /tmp/ct_old check_trace_3d2fbfd.cpp; then
    /tmp/ct_old $TABS --part 1 --nparts 3 --done-out /tmp/sp66_1v1.done /tmp/sp66.trc > /dev/null
    head -1 /tmp/sp66_1v1.done | grep -q SRDONE1 || bad "old build did not write SRDONE1"
    m=$(./check_trace --done-in /tmp/sp66_0.done --done-in /tmp/sp66_1v1.done --done-in /tmp/sp66_2.done /tmp/sp66.trc)
    [ "$(echo "$m" | tail -3)" = "$ref" ] && ok "SRDONE1 part + SRDONE2 parts merge = single run" || bad "SRDONE1 merge: $(echo "$m" | tail -2 | tr '\n' ' ')"
    sed '0,/^[^#]/s/^\([^#][^ ]* [^ ]* \)[0-9a-f]/\1z/' /tmp/sp66_1v1.done > /tmp/sp66_bad.done
    v=$(verdict --done-in /tmp/sp66_0.done --done-in /tmp/sp66_bad.done --done-in /tmp/sp66_2.done /tmp/sp66.trc); [ "$v" = INVALID ] && ok "tampered SRDONE1 hash: INVALID" || bad "tampered SRDONE1: $v"
    v=$(verdict --done-in /tmp/sp66_1.done --done-in /tmp/sp66_1v1.done /tmp/sp66.trc); [ "$v" = INVALID ] && ok "SRDONE1 and SRDONE2 records of one task: INVALID (records must agree)" || bad "mixed records: $v"
  else bad "cannot build 3d2fbfd"; fi
  # leaf sub-ranges of one task chunk (--task K:ID --sub r m): the heaviest task of [66] in 3 sub-ranges
  big=$(cat /tmp/sp66_*.done | grep -v '^#' | sort -k6,6n | tail -1); bk="$(echo $big | awk '{print $1":"$2}')"
  for r in 0 1 2; do
    o=$(./check_trace $TABS --task $bk --sub $r 3 --done-out /tmp/sp66_s$r.done /tmp/sp66.trc)
    echo "$o" | grep -q "^PART VERIFIED" || bad "sub-range $r/3 of $bk: $(echo "$o" | tail -1)"
  done
  grep -q " sub=0/3$" /tmp/sp66_s0.done && ok "sub-ranges 0..2 of task $bk verified ($(echo $big | awk '{print $6}') leaves)" || bad "sub-range done file"
  for i in 0 1 2; do grep -v "^${big%% *} $(echo $big | awk '{print $2}') " /tmp/sp66_$i.done > /tmp/sp66_x$i.done; done   # the task only in sub-range files
  [ $(cat /tmp/sp66_x*.done | grep -vc '^#') = $(( tot - 1 )) ] || bad "could not remove $bk from the part files"
  PX="--done-in /tmp/sp66_x0.done --done-in /tmp/sp66_x1.done --done-in /tmp/sp66_x2.done"
  m=$(./check_trace $PX --done-in /tmp/sp66_s0.done --done-in /tmp/sp66_s1.done --done-in /tmp/sp66_s2.done /tmp/sp66.trc)
  [ "$(echo "$m" | tail -3)" = "$ref" ] && echo "$m" | grep -q "re-decided by this run: 0 task chunks" && ok "merge with the task as 3 sub-ranges = single run, nothing re-checked" || bad "sub-range merge: $(echo "$m" | tail -2 | tr '\n' ' ')"
  v=$(verdict $PX --done-in /tmp/sp66_s0.done --done-in /tmp/sp66_s2.done /tmp/sp66.trc); [ "$v" = INVALID ] && ok "gap (sub-range 1 of 3 missing): INVALID" || bad "gap: $v"
  v=$(verdict $PX --done-in /tmp/sp66_s0.done --done-in /tmp/sp66_s1.done --done-in /tmp/sp66_s1.done --done-in /tmp/sp66_s2.done /tmp/sp66.trc); [ "$v" = INVALID ] && ok "overlap (sub-range 1 twice): INVALID" || bad "overlap: $v"
  v=$(verdict --done-in /tmp/sp66_0.done --done-in /tmp/sp66_1.done --done-in /tmp/sp66_2.done --done-in /tmp/sp66_s0.done --done-in /tmp/sp66_s1.done --done-in /tmp/sp66_s2.done /tmp/sp66.trc); [ "$v" = INVALID ] && ok "overlap (whole-chunk record and sub-ranges): INVALID" || bad "whole+sub: $v"
  ./check_trace $TABS --task $bk --sub 1 2 --done-out /tmp/sp66_t1.done /tmp/sp66.trc > /dev/null
  v=$(verdict $PX --done-in /tmp/sp66_s0.done --done-in /tmp/sp66_t1.done --done-in /tmp/sp66_s2.done /tmp/sp66.trc); [ "$v" = INVALID ] && ok "sub-ranges of different m: INVALID" || bad "mixed m: $v"
  sed 's/ sub=2\/3$/ sub=3\/3/' /tmp/sp66_s2.done > /tmp/sp66_bad.done
  v=$(verdict $PX --done-in /tmp/sp66_s0.done --done-in /tmp/sp66_s1.done --done-in /tmp/sp66_bad.done /tmp/sp66.trc); [ "$v" = INVALID ] && ok "sub-range r >= m: INVALID" || bad "r>=m: $v"
  ./check_trace $TABS --task p9:99999 --sub 0 2 --done-out /tmp/x.done /tmp/sp66.trc > /dev/null 2>&1; [ $? != 0 ] && ok "--task for a chunk not in the trace: refused" || bad "--task unknown ran"
  o=$(./check_trace $TABS --part 0 --nparts 1 --exclude-task $bk --done-out /tmp/sp66_e.done /tmp/sp66.trc); grep -q "^${big%% *} $(echo $big | awk '{print $2}') " /tmp/sp66_e.done && bad "--exclude-task listed the task" || ok "--exclude-task: the task is left out of the part"
  m=$(./check_trace --done-in /tmp/sp66_e.done --done-in /tmp/sp66_s0.done --done-in /tmp/sp66_s1.done --done-in /tmp/sp66_s2.done /tmp/sp66.trc)
  [ "$(echo "$m" | tail -3)" = "$ref" ] && ok "part with --exclude-task + 3 sub-ranges = single run" || bad "exclude merge: $(echo "$m" | tail -1)"
  # a feasible leaf is rejected by exactly the sub-range that decides it ([65] has a 7-split; task found by a plain run)
  ./pack_v3 65 7 --leafskip --tabdir /nonexistent --rulerdir /nonexistent --threads 3 --trace /tmp/sp65.trc > /dev/null
  yk=$(./check_trace -v /tmp/sp65.trc 2>&1 | grep "^start task" | tail -1 | awk '{print $3}')
  nrej=0; for r in 0 1 2 3; do [ "$(verdict --task $yk --sub $r 4 --done-out /tmp/sp65_s$r.done /tmp/sp65.trc)" = INVALID ] && nrej=$((nrej + 1)); done
  [ $nrej = 1 ] && ok "[65] feasible task $yk in 4 sub-ranges: exactly one rejects" || bad "[65] sub-ranges rejecting: $nrej of 4"
  # mutated trace: the part holding the mutated task rejects; a done file of the clean trace does not bind it
  nrej=0; nm=0
  for seed in 1 2 3; do
    python3 trace_tool.py mutate leafcount /tmp/sp51.trc /tmp/sp51_x.trc $seed || continue
    ok_parts=1; for i in 0 1; do r=$(verdict --part $i --nparts 2 --done-out /tmp/sp51x_$i.done /tmp/sp51_x.trc); [ "$r" = INVALID ] && ok_parts=0; done
    nm=$((nm + 1)); [ $ok_parts = 0 ] && nrej=$((nrej + 1))
  done
  [ $nm -gt 0 ] && [ $nm = $nrej ] && ok "leafcount mutants: rejected by some part ($nrej/$nm)" || bad "split mutants: $nrej/$nm rejected"
  ./check_trace --part 0 --nparts 2 --done-out /tmp/sp51_0.done /tmp/sp51.trc > /dev/null
  ./check_trace --part 1 --nparts 2 --done-out /tmp/sp51_1.done /tmp/sp51.trc > /dev/null
  [ "$(verdict --done-in /tmp/sp51_0.done --done-in /tmp/sp51_1.done /tmp/sp51.trc)" = VALID ] && ok "[51] 2 parts merge: VALID" || bad "[51] merge not VALID"
  nm=0; nrej=0
  for seed in 1 2 3 4 5; do
    python3 trace_tool.py mutate leafhash /tmp/sp51.trc /tmp/sp51_x.trc $seed || continue
    nm=$((nm + 1)); v=$(verdict --done-in /tmp/sp51_0.done --done-in /tmp/sp51_1.done /tmp/sp51_x.trc)
    [ "$v" = VALID ] || nrej=$((nrej + 1))
  done
  [ $nm -gt 0 ] && [ $nm = $nrej ] && ok "clean done files + mutated trace: $nrej/$nm rejected" || bad "done files bind mutated trace: $nrej/$nm"
fi

if [[ " $SECTIONS " == *" control "* ]]; then
  echo "== positive control with n >= 64: [65] has a 7-split (SR(7) = 66); a --leafskip certificate must be rejected at a feasible leaf"
  ./pack_v3 65 7 --leafskip --tabdir /nonexistent --rulerdir /nonexistent --threads 3 --trace /tmp/c65.trc > /dev/null
  for cfg in "" "--sf 2" "--tab 8 --tab 9" "--tab 8 --tab 9 --sf 2" "--tab 8:40 --tab 9:50 --sf 2" "--threads 3"; do
    out=$(./check_trace $cfg /tmp/c65.trc 2>&1)
    echo "$out" | grep -q "^REJECT: leaf is feasible" && echo "$out" | grep -q "VERDICT: INVALID" && ok "[65] '$cfg': rejected at a feasible leaf" || bad "[65] '$cfg': $(echo "$out" | tail -1)"
  done
  # --control-leaf (opt-in; decides only the named leaf, never accepts): the feasible leaf found above is rejected,
  # any other leaf is never decided, and a VALID certificate is not accepted in control mode
  R=$(./check_trace /tmp/c65.trc 2>&1 | grep "^REJECT: leaf is feasible" | sed 's/.*R = //')
  out=$(./check_trace --sf 2 --control-leaf "$R" /tmp/c65.trc 2>&1)
  echo "$out" | grep -q "^REJECT: leaf is feasible" && ok "control mode: the named feasible leaf of [65] is rejected" || bad "control mode: $(echo "$out" | tail -1)"
  out=$(./check_trace --control-leaf "1 2" /tmp/c65.trc 2>&1)
  echo "$out" | grep -q "reached 0 times" && echo "$out" | grep -q "VERDICT: INVALID" && ok "control mode: other leaves are not decided, no acceptance" || bad "control mode (other leaf): $(echo "$out" | tail -1)"
  ./pack_v3 66 7 --leafskip --tabdir /nonexistent --rulerdir /nonexistent --threads 3 --trace /tmp/c66.trc > /dev/null
  out=$(./check_trace --control-leaf "1 2" /tmp/c66.trc 2>&1)
  echo "$out" | grep -q "VERDICT: INVALID" && ! echo "$out" | grep -q "VERDICT: VALID" && ok "control mode never prints VALID (valid [66] certificate)" || bad "control mode accepted"
  ./check_trace --control-leaf "1" --part 0 --nparts 2 --done-out /tmp/x.done /tmp/c66.trc > /dev/null 2>&1; [ $? = 2 ] && ok "control mode refuses split checking" || bad "control mode with --part ran"
fi

[ $fail = 0 ] && echo "ALL TESTS PASSED ($SECTIONS)" || echo "SOME TESTS FAILED ($SECTIONS)"
exit $fail
