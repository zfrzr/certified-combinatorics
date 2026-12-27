#!/bin/bash
# make_inputs.sh OUTDIR [STEP..]: makes the input files of the [146] run with the programs of this repository alone, and compares each with the file of the run.
#   steps: rulers14 tables c10 c11 c12_370 c12_390 c12_400 c13_600 c13_570 c13_545 (default: all, in this order); THREADS=8 in the environment
# The rulers and the ruler tables come out byte for byte: compared by sha256 with sums_146.txt of the job folder. The lists of cheap Sidon sets have the same
# sets but another order of the lines each time, because several threads write them: compared by listsums (for every cost the number of sets and two sums of
# hashes) with the files in sums/. Room needed on the disk for all steps: about 45 GB. Large steps: c13_600 (all 542 million rulers with 13 marks up to length 145), c12_400.
set -eu; O=${1:?folder for the files}; shift; mkdir -p "$O"; O=$(cd "$O" && pwd); I=$(cd "$(dirname "$0")" && pwd); P=$(cd "$I/../../.." && pwd); T=${THREADS:-8}; bad=0
EC=$P/scripts/exact_cover; C11=$I; SUMS=$I/../sums_146.txt; mkdir -p "$O/bin"
b() { [ -x "$O/bin/$1" ] || g++ -O3 -march=native -std=c++17 -pthread -o "$O/bin/$1" "$2"; }
b rulers_fast $EC/rulers_fast.cpp; b mktab $EC/mktab.cpp; b tabc $EC/tabc.cpp; b cat_sets $C11/cat_sets.cpp; b cat_sets_p $C11/cat_sets_p.cpp; b bin2long $I/bin2long.cpp; b listsums $I/../code/listsums.cpp
exact() { w=$(awk -v f="$1" '$2 == f {print $1}' "$SUMS"); g=$(sha256sum < "$O/$1" | cut -d' ' -f1); [ "$g" = "$w" ] && echo "$1: the file of the run, byte for byte" || { echo "$1: DIFFERENT ($g)"; bad=1; }; }
same() { "$O/bin/listsums" "$O/$1" > "$O/$1.sums" 2> "$O/$1.note" || true; cmp -s "$O/$1.sums" "$I/sums/$2" && echo "$1: the sets of the run ($(awk '{s += $2} END {print s}' "$O/$1.sums"))" || { echo "$1: DIFFERENT sets"; bad=1; }; }
short() { "$O/bin/cat_sets_p" $1 146 $2 $T "$O/$3.bin" > "$O/$3.log"; "$O/bin/bin2long" "$O/$3.bin" $2 "$O/$3.txt" >> "$O/$3.log"; rm "$O/$3.bin"; }          # size, cost limit, name
long() { [ -e "$O/c13_146_600.bin" ] || "$O/bin/cat_sets" 13 146 600 $T "$O/c13_146_600.bin" > "$O/c13_146_600.log"; "$O/bin/bin2long" "$O/c13_146_600.bin" $1 "$O/c13_146_$1.txt" >> "$O/c13_146_600.log"; }
for s in ${*:-rulers14 tables c10 c11 c12_370 c12_390 c12_400 c13_600 c13_570 c13_545}; do case $s in
  rulers14) "$O/bin/rulers_fast" 14 147 0 1 "$O/rulers14_L147.txt" > "$O/rulers14.log"; exact rulers14_L147.txt;;
  tables) for x in 7_L50 8_L60 9_L72 10_L86 11_L104 12_L118; do "$O/bin/mktab" ${x%_*} ${x#*_L} "$O/tab$x.bin" > "$O/tab$x.log"; "$O/bin/tabc" "$O/tab$x.bin" "$O/tab$x.cbin" >> "$O/tab$x.log"; rm "$O/tab$x.bin"; exact tab$x.cbin; done;;
  c10) short 10 170 c10_146_170; same c10_146_170.txt list10_170.sums;;
  c11) short 11 230 c11_146_230; same c11_146_230.txt list11_230.sums;;
  c12_*) short 12 ${s#*_} c12_146_${s#*_}; same c12_146_${s#*_}.txt list$s.sums;;
  c13_*) long ${s#*_}; same c13_146_${s#*_}.txt list$s.sums;;
  *) echo "no step $s"; exit 2;; esac; done
[ $bad = 0 ] && echo "all as in the run" || { echo "NOT as in the run"; exit 1; }
