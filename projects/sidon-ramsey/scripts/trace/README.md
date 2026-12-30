# Checked proof traces for exhaustive Sidon-partition searches

Instead of trusting the search `pack_v3`, trust a small,
independently written checker that replays the packing tree written by `pack_v3 --trace` and verifies
every step itself.

| file | role | trusted? |
|---|---|---|
| `check_trace.cpp` | the checker (1,028 lines of C++17, reads nothing but the traces, no code shared with pack_v2/pack_v3/solver.cpp) | **yes** |
| `check_trace_3d2fbfd.cpp` | the earlier checker build 3d2fbfd, which checked the whole parts of [103] and wrote SRDONE1 done files; the tests merge its done files with the current build's | **yes** (for those parts) |
| `enum_sidon.cpp` | independent enumerator of all Sidon m-subsets of [n] (cross-checks, see below) | cross-check only |
| `../exact_cover/pack_v3.cpp` | the search, `--trace FILE` writes the trace | no |
| `trace_tool.py` | trace statistics and mutations for the tests | no |
| `brute_profile.py` | brute force for one profile (exact class sizes), for the tests | no |
| `run_tests_trace.sh` | test suite (`enum`, `trace`, `mut`, `split`, `control` sections) | - |

## What is proved, and how the checker gets there

Claim: `[n]` has no partition into `k` Sidon sets. The checker derives everything it needs itself:

1. `M` = largest size of a Sidon subset of `[n]`: the checker's ruler DFS finds an `M`-subset and finds
   no `(M+1)`-subset (for `[104]`: no 13-subset, ~20 s).
2. All Sidon `M`-subsets of `[n]` (the "full sets"), sorted by the key `(span, mask)` (mask = 128-bit
   integer with bit `x` for point `x`). For `[104]`: 144,020 (~75 s).
3. Profiles: every partition of the slack `kM - n` into at most `k` parts of size `<= M`; a profile
   `(p_1..p_d)` means `d` short classes of sizes `M - p_j` and `NF = k - d` full classes. Every
   partition of `[n]` into `k` Sidon sets has exactly one profile, so the claim is the conjunction over
   profiles.
4. Per profile, the packing tree: a node is a key-increasing sequence of disjoint full sets
   `S_1 < ... < S_j`; its candidates are the full sets with key `> S_j` disjoint from `S_1 u ... u S_j`.
   A completion of a node = `NF` more pairwise disjoint candidates plus a split of the remaining points
   into Sidon sets of the short sizes. Every partition with this profile is a completion of the root
   along exactly one path (its full classes sorted by key). The checker verifies, for every node of the
   trace, that the node has no completion:

| record | bytes | meaning | what the checker verifies |
|---|---|---|---|
| `B` children... `E` | 2 | branch | regenerates the children: candidates `x` (key order) with `NF * span(x) <= budget`, `budget = (sum of the NF largest distinct candidate maxima) - (sum of the NF smallest distinct candidate minima)` (the remaining sets have span `>= span(x)` and span sum `<= budget`); at the root also `S_1 <= refl(S_1)` (if reflection is on). Reads exactly one record per child, then `E`. More or fewer child records = reject. |
| `0` | 1 | P0 | fewer than `NF` candidates |
| `2` | 1 | P2 | fewer than `NF` distinct candidate minima (or maxima) |
| `5` c v_1..v_c | 2+c | P5 | `c < NF` and `{v_i}` (bit 7 = side: 0 minimum, 1 maximum) covers every edge `(min x, max x)` of every candidate `x`. Koenig: a matching of size `NF` (the minima/maxima of `NF` disjoint sets) needs a cover of size `>= NF`. |
| `3` | 1 | P3 | P2 false and `sum of the NF smallest per-minimum least spans > budget` |
| `4` | 1 | P4 (D-size) | more points lie in no candidate than the short classes hold |
| `C` / `c` count hash | 10-14 | clique | the checker enumerates every leaf below the node itself (rules below), compares the number of leaves and the order-independent hash `sum leafMix(R)` with the trace, and decides every leaf |
| `L` | 1 | leaf at a branch node (`NF = 0`) | decides the leaf |

   Clique rules (`C`: with budget, `c`: budget infinite, used by pack_v3 for `NF <= 2` without testing
   the prunes): list = candidates; with a budget drop the trailing candidates with
   `span > budget - (NF-1) * span(first)`; then choose `rem` more sets `c_1 < c_2 < ...` from the list:
   at a level with `rem >= 3`, if fewer than `rem` distinct minima or maxima remain, stop; set
   `left = min(left, top - bot)` and stop if the `rem` smallest per-minimum spans exceed `left`; a set
   `c` with `rem * span(c) > left` ends the level; the next level's list is the later sets disjoint
   from `c` with `span <= left - (rem-1) span(c)` (needs at least `rem-1` of them), with
   `left - span(c)`. All are the P2/P3 arguments applied to the level's list. The checker generates
   the leaves with these rules, so the leaf count must equal pack_v3's: any disagreement is a hard
   failure (it would mean the two programs disagree on the tree).
5. Leaves (all `NF` full sets chosen; `R` = the rest): the checker decides "R splits into Sidon sets of
   the short sizes" exactly: with one short class, `R` itself must be Sidon of that size; with 2-3
   classes, one of them of a size `r` needed once, it lists every Sidon subset of `R` of the other
   sizes, chooses them in every possible disjoint combination (increasing list order) and tests whether
   the rest is a Sidon set (of size `r`, automatically); otherwise it lists every Sidon `t`-subset of
   `R` for every needed size `t` and every minimum, and runs an exact cover (branch on the point of `R`
   in the fewest usable sets). Since 2026-12-19 (`--sf 1`, the default) leaves with more than 3 short
   classes and no singleton class use *shortest first* instead of the exact cover: list the classes of
   a split in key order (span, mask); with `m` classes the first has span `s` with
   `m*s <= beta(R, m)` = (sum of the `m` largest points of `R`) - (sum of the `m` smallest), because the
   spans sum to (sum of maxima) - (sum of minima) and the maxima (minima) are `m` distinct points of `R`.
   Also `s <= min_i (T_i - S_i)` (`S_i`, `T_i`: the `i`-th smallest and `i`-th of the `m` largest points,
   ascending): order the classes by minimum; classes `i..m` have minima `>= S_i` and `m-i+1` distinct
   maxima, the least `<= T_i`. A child `R \ X` must keep that bound `>= s` for its `m-1` classes. So branch
   on the first class `X` (span in `[s_prev, min(beta/m, min_i(T_i - S_i))]`, key after the previous
   class) and recurse on `R \ X` with `m-1` classes; the Sidon subsets of the leaf of each (size, span)
   are listed once per leaf, on first use. `--sf 0`: always the exact cover; `--sf 2`: shortest first
   for every leaf with at least 2 classes. The [104] check (revision 7070761) used the exact cover. Listing is a plain DFS (marks
   increasing; Sidon test by forbidden positions; bounds: enough available points; the missing gaps are
   distinct unused differences), or, with `--tab t`, a scan of the table of all `t`-mark rulers of
   length `<= n-1` that **the checker enumerates itself at start-up** with the same ruler DFS (no file
   is read; buckets by (length, 2nd mark, 2nd-to-last mark)). A feasible leaf is a hard failure.
6. Coverage: every profile has a root record; if it is a branch, every root child (task) has a task
   chunk whose first set equals the checker's own task list entry.

Verdict: `VERDICT: VALID` (exit 0) only if every chunk verifies and coverage is complete;
`VERDICT: INVALID` on the first failing check (exit 1), `VERDICT: INCOMPLETE` if all chunks verify but
some task / profile root is missing (exit 1).

## Changes for n <= 127: faster clique records

What is proved is unchanged; the list
above still describes every record. What changed in how the checker gets there:

* `n <= 127`. `G[t]` = least length of a `t`-mark ruler, for `t <= M`, is found by the checker's own ruler DFS
  at start-up (no constant is compiled in; the DFS uses the G-tail bound and enumerates one ruler of each
  mirror pair, the one with mk[p] + mk[q] < mk[m-1] for p = (m-1)/2, q = m/2); it is used as a lower bound on spans when listing Sidon subsets
  and in shortest-first leaves. The full sets are listed on `--threads` threads with a split that does not
  depend on the thread count (start-up at n = 127: 869,342 sets, 183 CPU-s, 52 s wall on 4 threads).
* Clique records: the same leaves are enumerated (count and hash must still match), but lists are first
  reduced by tests that only remove sets lying in no clique of the required size and span sum: the
  forced-endpoint filter to its fixed point (proof: Appendix B of the paper;
  the checker's version also applies per-minimum / per-maximum span sums and the bottleneck bound), the
  endpoint lookahead on suffix masks (rule 3), and re-compaction of child lists into dense contexts.
* A `2` record at a branch child is accepted without building the child's list when the minima or the
  maxima of the later candidates, minus the points of the chosen set, are fewer than `NF - 1` (the child's
  real list is a subset, so P2 holds on it). This is the record `pack_v3` writes for its generic-node
  lookahead. Any other record builds the list as before.

Check time against search time at [127], k = 10 (`pack_v3` defaults, `--leafskip --trace`; checker `--sf 2`,
one thread, start-up excluded, 4-vCPU VM):

| profile | task | search s | check s | check / search |
|---|---|---|---|---|
| 2 | 7, 1 % slice (scratch checker that skips the same subtasks) | 9.4 | 13.2 | 1.40 |
| 2 | 67, 1 % slice (same) | 12.3 | 17.1 | 1.39 |
| 2 | 5557 | 16.9 | 18.9-19.5 | 1.1-1.2 |
| 2 | 9557 | 4.2 | 5.2-5.9 | 1.2-1.4 |
| 2 | 14557 | 3.3 | 4.7-4.9 | 1.5 |
| 2 | 18557 | 1.4 | 2.4 | 1.7 |
| 2 | 30557 | 0.13-0.14 | 0.16-0.25 | 1.2-1.9 |
| 2 | 34557 | 0.34-0.48 | 0.38-0.48 | 1.0-1.4 |
| 1 | 5757 | 4.4-4.6 | 7.9-9.3 | 1.7-2.1 |
| 0 | 757 | 2.7-2.8 | 2.8-3.7 | 1.0-1.4 |

The first checker (2026-12-18) needed 18-66x longer on the same traces, and more than 70 minutes each on
the traces of tasks 7 and 67. The test outputs below were
recorded with that checker at k = 9; the test suite itself is current.

## File format (`pack_v3 --trace FILE`)

```
header : "SRTRACE1" n:u8 k:u8 refl:u8 0:u8
chunk  : type:u8 ('R' profile root | 'T' task) d:u8 parts[d]:u8 id:varint S1:16 bytes len:varint body[len]
         R: id = number of tasks, S1 = 0, body = the root record ('B' 'E' when the root branches:
            its children are the task chunks)
         T: id = task number, S1 = first full set (mask, little endian), body = records of the task node
            and everything below it, DFS preorder
record : 'L' | '0' | '2' | '3' | '4' | '5' c:u8 c bytes | 'C' leaves:varint hash:u64 |
         'c' leaves:varint hash:u64 | 'B' record* 'E'
varint : LEB128;   leafMix(R) = splitmix-style mix of (lo64(R) * 0x9E3779B97F4A7C15) ^ hi64(R)
```

Chunks are written atomically (one lock), so traces of multi-threaded runs are valid in any chunk
order; several files (e.g. from `--tasks a b` ranges or `--part/--nparts` workers) are checked together:
`check_trace f1.trc f2.trc ...`. `--trace` requires `--split 1`, no `--resume`, no `--weights`, no `--lp`, and no `--subpart r m` with m > 1 (resumed tasks would
have no chunk; just trace the missing tasks into another file). `--sub2` and `--threads` are fine.
pack_v3 output (nodes, leaves, task ids) is identical with and without `--trace` (tested, also on runs that
use the generic-node lookahead).
`--leafskip --trace` gives a complete trace in packing time only: the checker decides all leaves anyway.

The certified runs and their check times are in the paper (Section 5) and in the archive's run records.

## Usage

```
g++ -O3 -march=native -std=c++17 -pthread -o check_trace check_trace.cpp
g++ -O3 -march=native -std=c++17 -pthread -o ../exact_cover/pack_v3 ../exact_cover/pack_v3.cpp
../exact_cover/pack_v3 66 7 --tabdir ../exact_cover/data/small --threads 3 --trace t66.trc
./check_trace --tab 9 --tab 8 t66.trc        # VERDICT: VALID -- [66] has no partition into 7 Sidon sets
./run_tests_trace.sh [enum] [trace] [mut] [split]
```

`--tab t:L` builds the table only for rulers of length `<= L`; a listing that could need a longer
`t`-set (span bound above `L`) falls back to the DFS, so the result is the same. For [103] use
`--tab 11 --tab 10:86` (the full 10-mark table to length 102 does not fit in 15 GB; with `10:86` the
profile (2,1,1,1) leaves take ~0.3 ms instead of ~100 ms).

### Split checking across machines

A trace can be checked in parts on separate machines and merged. Each part re-decides the task chunks
with `(task id + profile index) mod m == i` (root chunks always) and, only if all of them verify,
writes a done file (`# SRDONE2 n= k= refl= M= part=i/m exe=` header, `exe` = SHA-256 of the checker
binary; per task: profile, id, SHA-256 and length of the whole chunk (header and body), nodes, leaves,
clique leaves; written to `F.tmp` and renamed). The merge accepts a listed task only if the trace holds a
chunk with exactly those bytes, rejects records for tasks not in the trace, records that disagree, and
duplicate task chunks, re-checks every root chunk, checks every unlisted task itself, and prints the
binary hash recorded in each done file. Done files of the older build 3d2fbfd (`SRDONE1`: FNV-1a 64 of
the chunk body with offset basis 1469598103934665603, a truncation of the standard 14695981039346656037;
no binary hash) are still accepted:

```
./check_trace --tab 11 --threads T --part i --nparts m --done-out part_i.done t103.trc   # i = 0..m-1
./check_trace --tab 11 --done-in part_0.done ... --done-in part_{m-1}.done t103.trc      # merge
```

The merging run re-checks every root chunk, accepts a listed task only if the trace has a task chunk
with that profile, id, hash and length (any mismatch, or a listed task absent from the trace, is a
REJECT), checks every unlisted task itself, and prints the usual coverage, totals and verdict. Its
summary is identical to a single-machine run (test `split`). Trust: a done file is a record that this
checker verified that chunk; the hash binds the record to the bytes (against mix-ups, not forgery).

## Tests (`run_tests_trace.sh`, 2026-12-18, 4-vCPU container)

`enum` (enum_sidon, ~1 min):
```
  ok: 9 marks: 2 rulers of length 44, none shorter
  ok: 10 marks: 2 rulers of length 55, none shorter
  ok: 11 marks: 4 rulers of length 72, none shorter
  ok: 12 marks: 2 rulers of length 85, none shorter
  ok: 12-subsets of [105]: 251254 = rulers.cpp list, sha256 b73786a896dc5b8682b02b08fdd1d32420bc715e94efe7e300fb9be2c0f7d8ee
  ok: no 13-element Sidon subset of [104]
  ok: control: 13-mark rulers of length 106: 2
```
`trace` (~5 min): brute.py vs (pack_v3 `--trace` in 5 configurations: default, tables + `--sub2
--threads 3`, `--norefl`, `--cliquenf 0 --prenf 0` (every node generic), `--leafskip`) x (checker with
and without `--tab`), for k = 2..4 and every n <= SR(k): VALID exactly for the "none" instances. Per
profile for k = 3, 4 ([12]-[14], [17]-[24]): pack_v3 `--leafskip --profile p`, so the checker decides
every leaf alone; it must reject with a feasible leaf iff `brute_profile.py` finds a partition with
exactly those class sizes (exercises both leaf routines on feasible and infeasible leaves).
```
  k=2: n=3..8, 60 (instance, pack_v3 config, checker config) triples agree with brute.py
  k=3: n=3..15, 130 (instance, pack_v3 config, checker config) triples agree with brute.py
  k=4: n=3..25, 230 (instance, pack_v3 config, checker config) triples agree with brute.py
  per-profile leaf decisions (pack_v3 --leafskip, single profile): 72 (profile, checker config) pairs agree with brute_profile.py (36 profiles, 28 feasible)
  ok: [51] k=6: pack_v3 with/without --trace: none nodes 444 leaves 7225
  ok: [36] k=5: VALID
  ok: [51] k=6: VALID
  ok: [66] k=7: VALID          (939,477 leaves re-decided)
  ok: [35] k=5 (exists), --leafskip trace: REJECT: leaf is feasible ... VERDICT: INVALID
  ok: [50] k=6 (exists), --leafskip trace: REJECT: leaf is feasible ... VERDICT: INVALID
```
`mut` (~1 min): traces of [51] (clique mode), [51] and [36] (`--cliquenf 0 --prenf 0`, every node a
record), seeds 1-5 each:
```
  ok: dropchild: 5/5 mutants rejected
  ok: extrachild: 5/5 mutants rejected
  ok: cover: 10/10 mutants rejected
  ok: reason: 15/15 mutants rejected
  ok: leaf2prune: 15/15 mutants rejected
  ok: leafcount: 5/5 mutants rejected
  ok: leafhash: 5/5 mutants rejected
  ok: truncate: 15/15 mutants rejected
  ok: dropchunk: 15/15 mutants rejected      (VERDICT: INCOMPLETE)
  ok: taskid: 11/11 mutants rejected
```
("reason" replaces a prune code by one that pack_v3 tested *earlier* at that node, so it is false; a
code replaced by a later, also-true one would be a valid proof and is rightly accepted, e.g. P0 implies P2.)

**One heavy task across machines** (opt-in): `--task K:ID --sub r m --done-out F` checks only task chunk
`K:ID` (e.g. `p1.1.1.1.1:16`; roots always), makes every structural check of it, and decides only the leaves
whose number (in the order the checker reaches them inside the chunk) is `r mod m`; the done record ends in
` sub=r/m`. Run `r = 0..m-1` (each run is one thread). A part run can leave such tasks out with
`--exclude-task K:ID` (repeatable). The merge accepts a task from sub-range records only if they share hash,
length and counts and cover `r = 0..m-1` exactly once; a gap, a repeated `r`, different `m`, or a
whole-chunk record next to sub-range records is rejected. Default runs are unchanged.

```
./check_trace --tab 11 --tab 10:86 --part i --nparts 40 --exclude-task p1.1.1.1.1:16 --done-out d_i.done t103_*.trc
./check_trace --tab 11 --tab 10:86 --task p1.1.1.1.1:16 --sub r m --done-out s16_r.done t103_*.trc   # r = 0..m-1
./check_trace --tab 11 --tab 10:86 --done-in d_0.done ... --done-in s16_0.done ... t103_*.trc        # merge
```
