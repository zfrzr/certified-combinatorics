# pack_v3 wide builds

The build of the exact-cover search `pack_v3` for boards of more than 127 points, with the leaf rules on cost lists and the unit switches used for
the exclusion of a split of [146] into 11 Sidon sets. This folder is letter e ("big5e"): big5d with four additions, each behind its own switch
(items 13 to 16 below). With no new switch on the command line the program decides every unit as big5d does and prints what big5d prints,
plus two final lines that name the defaults ("small nodes: general solver", "limits of the two-size rule: max ..").

| binary | source | leaf rule |
|---|---|---|
| `pack_192s_big5e` | `pack_v3w_big5e.cpp` + `pair_famw_s.h` + `packrow.h` + `packtwo.h` + `smallnode.h` | short classes of one size, or of two sizes (t,..,t,r,..,r with at least two t); for 8 classes of 13 points the packed leaf kernel (item 12); with `--smallnodes direct` the small nodes without the general solver (item 13); with `--limits free` the packed two-size rule (item 15) |
| `pack_192s_big5e_leaf` | the same source, built with `-DLEAFBENCH` in addition | no search: the leaf rule and the general solver on the leaves of a file |
| `pack_192s_big5e_chk`, `pack_192s_big5e_leaf_chk` | the same source with `-DPACKCHECK` in addition | test builds: with `--leafkernel check` both leaf kernels decide every leaf and are compared |

This folder has no `-DFINDRUN` source: shapes with three short sizes keep `pack_192g_big5d` of the big5d package (what this file says about
`pack_192g` and `-DFINDRUN` describes that build).

Common headers: `wideset.h`, `wide_cat.h`, `leaf_costw.h`, `wide_main.h`, `linemode_sf.h`. `packrow.h`, `packtwo.h` and `smallnode.h` are read by `pair_famw_s.h` only.
Build lines and compiler: `BUILD.txt`. Checksums of all files: `SHA256.txt`. What the programs print at the end of a unit and what a job has to check
there: `REPORTS.txt`. The LP filter (`-DUSE_HIGHS`) and the GPU leaf (`-DUSE_GPU`) of the stock program are not part of these builds.

## What differs from `scripts/exact_cover/pack_v3.cpp`

1. **Wide sets** (`-DWBITS=192`, `wideset.h`): a point set is three 64-bit words instead of `unsigned __int128`, so the board can have up to 191
   points. The search is the stock program's. The cost catalogue and the family form have wide versions (`wide_cat.h`, `leaf_costw.h`,
   `pair_famw_*.h`); a catalogue of a size without a ruler table (13 and more marks) is read from its list file alone.
2. **Large family nodes** (marked `BIG` in the source): a node with two full sets left runs in the family form also when its candidate list is longer
   than the stock limits. The final line `big: family nodes above the old candidate limit ..` counts them.
3. **Lists in pieces** (`BIG2`): list scans are fed in pieces, so memory grows with the entries kept and not with the entries scanned.
4. **Chained lists** (`BIG3`): with `--layer 1` the lists restricted to a node are filled from the lists of the full sets above it instead of from the
   whole catalogue (`CHAIN`, below). Also `--subhash`, and a fix of the family form without `--layer` (a pointer into a list was kept across calls
   that can extend the list).
5. **Unit switches** (`BIG4`, `BIG5`): `--sublist`, `--subskip`, `--quietsub`, `--hotrows`, `--coldrows`, `--rowlist`, `--rowskip`, `--leaflist`;
   (`BIG5B`) `--hotleaves`, `--coldleaves`.
6. **Leaf rule for any mix of sizes** (`-DFINDRUN`, second build only): one cost list per size below the full size.
7. **Fast list load** (`BIG5B`, in `wide_cat.h` and `leaf_costw.h`): the set lines of a list file are parsed in parallel pieces and the
   (cost, set) pairs are sorted in parallel by cost; the arrays in memory are those of the old loader (same pairs, same order). Every catalogue
   prints `cost: checksum ..` over its sets, costs and cost index; the two loaders must print the same value for the same file and limit.
   A file that is not in the plain format (header line, then one set per line, digits and single blanks) is read by the old loader.
8. **Leaf cost switch** (`BIG5B`): `--hotleaves S` / `--coldleaves S` select single leaves of the nodes with two full sets left by the cost
   of their full sets. With `--leafskip` the selected leaves are counted, and with `--dump FILE` written to a file, instead of decided.
9. **Table scan without AVX512-VBMI** (`BIG5B`): the second-level index of the ruler tables is built in every build (before: only with
   VBMI, so the other builds tested whole buckets), and the entries of an index run are tested four at a time with AVX2 (`TabScan4`); a
   build without AVX2 runs the plain loop over the same runs. All variants visit the same entries in the same order, so the counter
   `table tests` of the final line `leaf solver:` is the same on every CPU. The VBMI code is unchanged.
10. **Leaf-file build** (`-DLEAFBENCH`, `BIG5B`): a second binary from each source that runs no search: it decides the leaves listed in a
   file (`--leaffile FILE`) with the leaf rule of the family form and the general solver, the code a unit runs on such a leaf. All of it is
   inside `#ifdef LEAFBENCH`; a build without the macro is byte for byte the build without this code. See `REPORTS.txt`, section 9.
11. **Pair of switches and hit line** (`BIG5C`): `--hotrows` / `--coldrows` may be given together with `--hotleaves` / `--coldleaves`, each with its own limit. And a leaf that
   the leaf rule of the family form finds feasible is printed at once as a line `HIT ..`, before it is solved a second time for its classes;
   if the second solve does not confirm it, the program prints `HIT NOT CONFIRMED by the second solve ..` and ends with status 4 and
   without a RESULT line. See "The hit line" below and `REPORTS.txt`, sections 5 and 10.
12. **Packed leaf kernel** (`BIG5D`, first build only; the difference from the big5c sources): below a row with 8
   short classes of 13 points the leaves are decided on lists whose sets are packed into two 64-bit words, scanned with AVX-512. Same
   search, same answers; `--leafkernel lists` runs the old kernel. A final line `leaf kernel: ..` names what ran. See "The packed leaf
   kernel" below and `REPORTS.txt`, section 11. The second source (`-DFINDRUN`) has the old kernel only; it accepts `--leafkernel lists`
   and prints `leaf kernel: lists (this build has no packed kernel)`.
13. **Small nodes decided directly** (`SMALLNODE`, big5e part 1; `smallnode.h`, `SmallHand` in `pair_famw_s.h`): every node that a cost rule
   hands over because its lists end too early (from the two-size rule, the packed leaf kernel and the packed two-size rule) goes through one
   place. With `--smallnodes direct` a node with at most `--smallmax` classes left and at most 64 points is decided there without the
   general solver; with the default `stock` the general solver is called as in big5d. See "Small nodes" below.
14. **No walk over the ruler tables before the lists are read** (`--listwalk 0`, big5e part 1; `leaf_costw.h`, `wide_cat.h`): a catalogue whose
   list file is complete alone is taken from the file without the walk over the tables of the smaller sizes. Default `--listwalk 1` = big5d.
15. **Two-size rule with free limits** (`FREELIMITS`, big5e part 2; `packtwo.h`, `FreeRule` in `pair_famw_s.h`): with `--limits free` the
   leaves below a row with short classes of two sizes are decided on packed lists by a rule that chooses at every node how many sets of
   each size it tries. Default `--limits max` = the rule of big5d. See "The two-size rule with free limits" below.
16. **Leaves of a row shared out** (`BIG5E-L`, `--leafsplit M`): every task of the run is handed out in M parts; part q decides, in every row,
   the leaves at the positions q mod M of the row's list. For units with few rows and many dear leaves, where tasks and rows cannot be
   shared out evenly among the threads. Default 1 = the program without the option. See "`--leafsplit`" below.
## Switches added to those of `pack_v3.cpp`

| switch | meaning |
|---|---|
| `--subhash` | with `--sub2 --subpart r m`: subtask (task, sid) belongs to part `splitmix64(task * 2^32 + sid) mod m` instead of `sid mod m` |
| `--sublist FILE` | with `--sub2`: run exactly the listed subtasks (`task sid` per line; `#` lines and further columns are ignored); tasks without a line are skipped |
| `--subskip FILE` | with `--sub2`: run every subtask that is NOT listed (same file format; the complement of `--sublist`) |
| `--quietsub` | with `--sub2`: no `sub` line per subtask in the log; the `nsub` line of each task ends with `\| run R leaves L` instead. Such a log cannot be resumed from by subtask |
| `--hotrows S` | in every node with two full sets left, run only the rows that hold a family of full sets with cost sum <= S |
| `--coldrows S` | the complement: run only the rows that hold no such family |
| `--rowlist FILE`, `--rowskip FILE` | rows by number (`task row` per line; the number is the one `--famrow` counts): run only the listed rows / all but the listed rows |
| `--leaflist FILE` | solve only the leaves whose point set is listed (lines in the format of `--dump`); every other leaf is skipped before any leaf work. For controls |
| `--hotleaves S` | in every node with two full sets left, decide only the leaves whose full sets cost <= S together |
| `--coldleaves S` | the complement: decide only the leaves whose full sets cost more than S together |
| `--hotleaves S --leafskip` (or `--coldleaves S --leafskip`), optionally `--dump FILE` | decide nothing: count the leaves the switch selects and, with `--dump FILE`, write each one as a line `0 d T1 .. Td \| points \| task row cost` |
| `--hotrows S` or `--coldrows S` together with `--hotleaves S2` or `--coldleaves S2` | both tests, each with its own limit: the rows by S, and inside the rows that are run the leaves by S2; with `--leafskip` (and `--dump FILE`) the leaves selected by both are counted (written) |
| `--leaffile FILE` | leaf-file build only (`-DLEAFBENCH`): the file of leaves to decide; `LEAFBENCH=FILE` in the environment does the same |
| `--smallnodes stock\|direct\|check` | who decides a node that a cost rule hands over: `stock` (default) = the general solver, as big5d; `direct` = `smallnode.h` if the node has 2 to `--smallmax` classes left and at most 64 points, the general solver otherwise; `check` = both on every such node, compared (a difference ends the run with status 7). A build without the direct search (no AVX-512 or BMI2 at compile time) refuses `direct` and `check` with status 2 |
| `--smallmax N` | with `--smallnodes direct\|check`: the largest number of classes left that is decided directly, 2 to 5 (default 3) |
| `--smallevery N` | with `--smallnodes check`: only every N-th small node of a thread is also given to the general solver (default 1) |
| `--smallcut N` | TEST SWITCH: only the first N sets of every direct search are used. NOT a complete search: the run prints a WARNING line and never "RESULT none" |
| `--listwalk 0\|1` | `1` (default) = big5d; `0` = a list file that is complete alone (by its header) is taken without the walk over the ruler tables, and the least cost of the smaller size comes from its list (`K2`) instead of from a walk over its table |
| `--limits max\|free\|check` | the rule for the limits of the two-size cost rule: `max` (default) = big5d; `free` = the packed two-size rule on every row whose root has a packed form (at most 118 free points below the first full sets); `check` = both rules on every leaf (different answers end the run with status 8). A build without it (no AVX-512 or BMI2 at compile time, `-DFINDRUN`) refuses `free` and `check` with status 2 |
| `--limith HA,HB,M0` | with `--limits free\|check`: how far the choice of the limits looks ahead in the two lists, and up to how many sets of the larger size alone are taken (default 8,8,16). Hits and hand-overs depend on these three numbers: production keeps the default |
| `--leafsplit M` | every task in M parts (1 to 1024; default 1 = off): part q decides the leaves at the positions q mod M of each row's list. Only together with `--split 1 --fam --layer 1 --cost ..` and the selections `--profile`, `--tasks`, `--famrow`, `--hotrows`, `--coldrows`, `--resume`; with every other selecting, dumping or test option the program ends with status 2 |
| `--leafkernel lists\|packed\|check` | the kernel that decides the leaves below a row with short classes of one size: `packed` (default) = the packed kernel on every row it can take, the list kernel on the others; `lists` = the list kernel everywhere (what big5c does); `check` = both on every leaf of the packed rows, compared (only in a build with `-DPACKCHECK`; status 2 otherwise). The `-DFINDRUN` build accepts `lists` only |

A row of a node with two full sets left is its next full set `c` together with the partners of `c`: the later candidates of the node that are disjoint
from `c`. The row is hot iff cost(full sets above the node) + cost(c) + cost(cheapest partner) <= S. `--hotrows S` and `--coldrows S` apply the same
test at the same place, so two runs that differ only in this switch do every row exactly once. The row switches combine with each other's selections
by "and": `--famrow r m`, `--tasks a b`, `--part i --nparts m`, `--sub2 --subpart r m`, `--sublist`, `--subskip`. They act inside the family form
only; `REPORTS.txt` names the line that is printed if a leaf was solved outside it.

A leaf of a node with two full sets left is a row's set `c` together with one partner `dd` of `c`; its full sets are the full sets above the node,
`c` and `dd`. The leaf is hot iff cost(full sets above the node) + cost(c) + cost(dd) <= S, where the cost of a set is the sum of its point
weights, the number the lists are cut by. The points left for the d short classes then weigh W = (weight of the board) - (that cost), and W / d,
the number the leaf rule compares with the list limit, is at least (weight of the board - S) / d exactly on the hot leaves.
`--hotleaves S` and `--coldleaves S` apply the same test at the same place,
so two units that differ only in this switch decide every leaf exactly once; the hot unit skips a row without a hot leaf as a whole. The leaf
switch combines by "and" with `--famrow r m`, `--tasks a b`, `--part i --nparts m`, `--sub2 --subpart r m`, `--sublist`, `--subskip`.
`--hotrows S` or `--coldrows S` may be given together with `--hotleaves S2` or `--coldleaves S2`: all four pairs, with any two limits. The row
switch then selects the rows by S exactly as it does alone, and inside the rows it selects the leaf switch selects the leaves by S2 exactly
as it does alone; the two tests share no variable. So for one selection and one S the unit with `--hotleaves S2` and the unit with
`--coldleaves S2` decide every leaf of the selected rows exactly once, whatever S2 is. Together with `--rowlist` or `--rowskip` the leaf
switch ends the program with status 2. Like the row switches it acts inside
the family form only (guard line: `REPORTS.txt`, section 6). The dump of the selected leaves (`--leafskip --dump FILE`) is the input of
`--leaflist` and of the leaf-file build; its lines, counters and exit status are in `REPORTS.txt`, section 5. `--leaflist` together with the leaf
switch in one run is not a tested combination.

## The packed leaf kernel

The kernel (`packrow.h` and its calls) came as a patch against the big5c sources. It was read line by line against the list kernel, and that
reading added what is marked `BIG5D-R` in the sources: the test switch, the node sums of the compare build, exit status 5, the kernel line in
every run and in the log, the count of rows that did not fit, the choice of the kernel in the leaf-file build.

**What it does.** Below a row of a node with two full sets left, every leaf is the row's free points minus one partner set, to be split into
short classes of one size. The list kernel (`rec2`) keeps one list per level: the catalogue sets that still fit, as three-word sets with their
costs beside them. The packed kernel renumbers the free points of the row 0, 1, 2, .. and stores a set in two 64-bit words: points 0 to 63 in
the first, points 64 to 117 in the low 54 bits of the second, the cost in its top 10 bits. A node with at most 8 candidates lives in two 512-bit
registers; a larger one scans its parent list 8 entries at a time (compare, mask, compress). It is the same search: at every node the same
candidates in the same order, the same cap (cost at most W div a for a classes left), the same tie rule (only entries later in the list than
the class just chosen), the same hand-over of a node whose cap is above the list limit to the general solver, the same test of the last class.

**When it runs.** Per row, and only if all of this holds: the build has the kernel (compiled with AVX-512 F, DQ, BW, VL and BMI2, and without
`-DFINDRUN`); `--leafkernel` is not `lists`; `--layer 1`; the leaves are decided (no `--leafskip`); the short classes have one size; there are 8
of them, of 13 points; the row has 64 to 118 free points; the list limit (`--cost`) is at most 1000. Any other row is decided by the list
kernel in the same process. On the top shape of [146] (three 14-sets and eight 13-sets) a row has 14 + 8 x 13 = 118 free points, so every row
is packed. A row that fails only the last two tests is counted in the kernel line as "did not fit". No other shape of [146] reaches the kernel.

**Limits of the fields.** 118 points and costs 0 to 1000. The list limit is tested once per row; the size and the cost of every set are tested
when it is packed, and the program stops with a message if a set of the row list has another size or a cost above 1000 (not possible with a
list limit of at most 1000). A list ends with 8 entries of all ones, which no cap admits.

**What may differ between the two kernels**, by construction:
1. On a leaf that HAS a split (a HIT line): the counters. The packed kernel counts the children of a node before it enters the first one,
   the list kernel one by one, so "hits" and the hand-overs of such a leaf can differ. The answer and the HIT line of the leaf do not.
2. The line `chain:`. A packed node asks its parent list for the largest cost its children need before it looks at them; the node and row
   lists that both kernels share can therefore be filled further, and filled in fewer steps.
3. Memory: 16 bytes per set of the row list in work per thread, plus the packed lists of the leaf in work.
On a unit without a split everything else is equal: the RESULT line (same number of threads), "pairs", "hits" and the hand-overs of the `fam:`
line, every line of the log (so: the leaves per task), the lines `cost rule:`, `leaf solver:` and the HS counts (and `big:`, which
counts nodes of the packing). `REPORTS.txt`, section 11, states this as the rule for a job that compares units.

**The compare build** (`-DPACKCHECK`) with `--leafkernel check` decides every leaf of a packed row by both kernels and compares, per leaf:
the two answers; when both say no, the number of hand-overs, the number of classes chosen at each level, and at each level the sum of a
64-bit mix of the points left free by each chosen class (two kernels that visit different nodes with equal counts differ here). The first 20
differing leaves of each thread are printed as `KERNELS DIFFER (reason): ..`; a run with at least one ends with `KERNELS DIFFER on N leaves
(..): exit status 5` and status 5. The `fam:` line of such a run counts the list kernel's work; the HS lines count the hand-overs of both.
Without `--leafkernel check` the compare build decides like the search build but keeps the extra counters: do not use it for production.

**The test switch `PACKANY`.** `PACKANY=1` in the environment lets the packed kernel take 2 to 8 short classes of ANY one size (the row
must still fit). It exists so that the kernel can be run on boards that have no shape with 8 classes of 13 points: on [123] with 10 classes it
then decides 7 classes of 12 points in rows of 97 points. The kernel line names the switch. Production units do not set it. The counts by
level of a leaf with m classes stand in the levels 9 - m to 7 of the kernel line.

**The packed kernel in big5e.** `packrow.h` is the file of big5d except for five lines: the member that held the general solver now holds
`SmallHand`, and the three hand-over calls pass the weight of the node and the cost of the class chosen last (0 at a whole leaf) with it.
The search of the kernel (lists, order, caps, tie rule, last class) is unchanged. With `--smallnodes stock`, `SmallHand` calls the general
solver with the points and the class count that big5d passed. The packed two-size rule of item 15 has its own row flag (`frRow`) and its
own leaf call (`leafFree`) beside the one-size path in `FamKernel::node()`; a row is taken by at most one of the two.

## Small nodes (`--smallnodes`), big5e part 1

Part 1 and part 2 came as two patches with written proofs (Appendix E of the paper; Lean: `Rules/SmallNode.lean`, `Rules/Limits.lean`),
and each was read line by line. Nothing in them was changed here except one safeguard line in
`FreeRule::node` that both readings of part 2 asked for (marked `BIG5E-M`: a list that becomes a root list is reset completely; no count changes).

**What it does.** A node that is handed over has a classes of the larger size and b of the smaller size left, free points U of weight W,
and a lower bound for the cost of every class still to choose. One class left: is U a Sidon set (as before). Two classes left: every point
is given to one of the two classes; a point is refused by a class only if it would repeat a difference there. Three or more classes left:
the cheapest class T of the larger size costs at most x = (W - b loB) / a, where loB is a lower bound for the cost of a set of the smaller
size; every Sidon subset of U of that size and cost at most x is tried as T: the sets up to the cost to which the node's own list is
complete are read from that list, all dearer ones come from a direct search (all Sidon subsets of the lower half of the points joined
with all of the upper half, with three tests of the join). Below T the same is done with one class less and the bound cost(T).

**When it runs.** Per node, if all of this holds: `--smallnodes direct` or `check`; the build has it (AVX-512 F, DQ, BW, VL and BMI2 at
compile time, no `-DFINDRUN`); 2 to `--smallmax` classes are left; U has at most 64 points. Every other node goes to the general solver.
The leaves, the rows, the lists of the rules, "pairs", "hits" and the hand-overs do not depend on the switch, and the call and yes counts
of the HS lines do not either; the "leaf solver:" line counts the general solver's work only, so it is lower with `direct`, and the HS times
are those of the program that decided. The line `chain:` may differ (a small node may read the lists of its node further).

**Checks built in.** With `direct` and `check`, every node that reaches this place must have points whose cost is the W it is handed over
with; if not, the run prints `SMALL NODES DIFFER (the points do not have the cost of the node) ..` and ends at once with status 7 (this
catches a node unpacked wrongly). With `check`, every small node is decided by both programs and every direct search is made a second
time by an independent search (depth first by falling weight); any difference ends the run with status 7 in the same way.

## No walk over the tables (`--listwalk 0`), big5e part 1

big5d walks over the ruler tables of smaller sizes for least costs before it reads a list file. With `--listwalk 0` a list file whose
header says that it holds the short sets too is taken alone, and the least cost of a set of the smaller size is the first cost of its list
when that list follows (`K2`, `LONG2`). The catalogues are the same sets in the same order: the lines `cost: checksum ..` must be equal
to those of a run with the walk. The other `cost:` lines have another wording (they name a weaker bound from the file's header), so a job
compares the checksum lines, not these texts. Where the list of the smaller size is empty the least cost can be a weaker (still valid)
bound; then hits and hand-overs may differ from a run with the walk.

## The two-size rule with free limits (`--limits free`), big5e part 2

**What it does.** A leaf with a classes of the larger size and b of the smaller size is decided on the two cost lists A and B. At a node
with weight W the rule may take ANY numbers i and j with a al(i) + b be(j) > W (al(i), be(j): the cost of entry i of A and entry j of B
inside the free points, or the list limit + 1 behind the last entry): every split then uses one of the first i entries of A or one of the
first j entries of B, and these are the children (an A-child continues behind its entry in A with all of B; a B-child continues from
entry i in A and behind its entry in B). A node without such i and j is handed over (it goes through `SmallHand`, item 13). The rule of
big5d (`max`) is one choice of i and j; `free` chooses them afresh at every node so that few sets are tried: up to M0 entries of A alone
if they are enough, otherwise it adds entries to the list whose next entries raise the sum faster and drops what is not needed. The
lists are packed (two words per set, at most 118 points, cost in the top 10 bits) and filled on demand in the order of cost.

**When it runs.** Per row, if all of this holds: `--limits free` or `check`; the build has it; the leaves are decided (no `--leafskip`);
the short classes have two sizes; the root of the node has a packed form: the shortest prefix of at least 2 full sets of the branch below
which at most 118 points are free. Any other row is decided by the rule of big5d in the same process and is counted in the limits line
as "rows without packed form (rule max)". Rows of one size are not touched by the switch.

**What differs from the rule of big5d.** The answers do not. "hits" and the hand-overs are other numbers by design (another choice of
limits visits other nodes); they depend on the lists, their limits and the three numbers of `--limith` alone, not on threads or on the
CPU. "pairs" and the leaves per task are equal. The rows and leaves of the free rule are counted in the limits line, not in the
"leaf kernel:" line. `--limits check` decides every leaf by both rules, counts the free rule's work in the `fam:` line, and ends with status
8 if any answer differs.

## `--leafsplit M`

Written for the hot-row units: few rows, very many dear leaves, so that a few tasks hold nearly all the time and threads stand idle.
It changes which thread decides which leaf, and nothing else: no kernel is touched.

**What it does.** Every task of the run is handed out in M parts. A thread claims (task, part); all parts of a task are handed out before
the next task. Part q walks the task as a plain run does (same nodes, same rows, same row switch, its own lists) and decides, in every row
it keeps, the leaves at the positions j = q, q + M, q + 2M, .. of the row's partner list. So every leaf of the task is decided by exactly
one part, by the same kernel with the same row lists as in a plain run.

**What is counted where.** In part 0 only: packing nodes, family nodes, rows run and skipped, rows by kernel, the pairs of the rows.
Per leaf, in whichever part decides it: leaves by kernel, hits, hand-overs, classes by level, the HS and "leaf solver:" counters. One task
line per task is written when its last part has ended (nodes of part 0, leaves and time summed over the parts). A finished unit therefore
prints the lines of the plain run (apart from times, the packing node count and the `chain:` line) plus one line `leafsplit M: ..`.

**Guards.** Before the RESULT line the program tests that every task it started has all M parts ended, that M x (tasks finished) parts ran,
that the leaves decided equal the pairs of the rows, and that two 64-bit sums over (row, position) agree: part 0 adds, for every row, the
positions 1 .. n of its list times a mark of the row; every part adds the same term for each leaf it decides. A leaf decided twice or not
at all changes the second sum. If any test fails the program prints `LEAFSPLIT M: .. NO RESULT, exit status 6` and ends with status 6
and without a RESULT line.

**A split.** The part that finds it prints the HIT line at once, as a plain run does. The other parts stop before their next leaf; a part
that is inside a leaf finishes that leaf first (the plain program finishes its whole family node), which can take as long as that leaf
takes. Then the usual lines follow, and the `leafsplit` line names the task and the part.

**`--resume`.** A task line is written only when all parts of the task have ended; a task without its line is run whole again.

## The hit line

When the leaf rule of the family form finds a leaf feasible, the program prints at once, on standard output and in the log (`--log`), flushed:

    HIT task <task> sub <sid> row <row> cost <W> cap <W div d> fullcost <F> : 0 <d> <T1> .. <Td> | <points of the leaf> | full {..} {..} ..

`task`, `sub` and `row` are the numbers of the log lines and of `--famrow` (`sub` is -1 without `--sub2`); W is the weight of the leaf's points,
d the number of short classes, F the cost of the full sets of the branch: the number the leaf switch compares with its limit (the row of
the leaf is hot for every row limit at or above F). The
text after ` : ` up to the second bar is a leaf line in the format of `--dump`: it is accepted as it is by `--leaflist` and by the leaf-file
build. After `| full` come the full sets of the branch. Then the leaf is solved a second time for its classes. If that confirms it, the usual
lines follow (`RESULT exists .. verified=yes`, the classes, the file of `--sol`). If it does not, the program prints

    HIT NOT CONFIRMED by the second solve task <task> sub <sid> row <row> ..        (the same fields)

and ends at once with status 4 and without a RESULT line, so that such a unit cannot be read as "none". With `--famlog FILE` (a test switch:
every feasible leaf is written to FILE and the search goes on) the HIT line is printed as well. The leaf-file builds print
`HIT line <line> id <id> cost <W> cap <W div d> : <the leaf line>` before the second solve of a feasible line, and
`HIT NOT CONFIRMED by the second solve line ..` (then `verified=NO` and status 3) if it fails. A leaf that is solved outside the family form
(a run without `--fam`, or the guard case of `REPORTS.txt`, section 6) prints no HIT line; its split is reported by the RESULT line alone.

## Environment

| variable | build | meaning |
|---|---|---|
| `K2` | both | two short sizes: cost limit of the list of the SMALLER size (the larger one is `--cost K --costlong FILE`); set it for every shape with two short sizes |
| `LONG2` | both | list file of the sets of that size which are longer than its ruler table (format of `long_sets`); needed when the table does not reach the board |
| `K<t>`, `LONG<t>` | `pack_192g` | the same per size t below the largest short size (`K12`, `LONG12`, `K11`, `LONG11`, ..); `K<t>` defaults to 330 |
| `GENALL=1` | `pack_192g` | use the rule for any mix also on shapes with two short sizes |
| `CHAIN` | both | level from which the chained lists are kept: `CHAIN=L` fills the lists that avoid the first L full sets of a branch from the catalogue and each deeper level from the level above. Default 2; `CHAIN=0` switches the chain off |
| `LOADTHREADS` | both | threads of the list loader (default: the value of `--threads`) |
| `SLOWLOAD=1` | both | read the list files with the old loader (one thread, `fscanf`, `std::sort`); for comparing the checksums |
| `PACKANY=1` | `pack_192s` | TEST SWITCH of the packed leaf kernel (see above): any class size, 2 to 8 classes. Must be unset in production; the kernel line names it when it is set |
A list file has the header `n size Lmin Kmax count` and then `count` lines `cost x1 .. x_size`; every set read is checked (size, Sidon, cost). Every
other environment variable read by the sources is a test hook and must be unset in production runs.
The additions of big5e (items 13 to 16) read no environment variable: they are switched on the command line only.
