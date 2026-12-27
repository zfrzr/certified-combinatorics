# pack_v3 wide builds

Two builds of the exact-cover search `pack_v3` for boards of more than 127 points, with the leaf rules on cost lists and the unit switches used for
the exclusion of a split of [146] into 11 Sidon sets.

| binary | source | leaf rule |
|---|---|---|
| `pack_192s_big5` | `pack_v3w_big5.cpp` + `pair_famw_s.h` | short classes of one size, or of two sizes (t,..,t,r,..,r with at least two t) |
| `pack_192g_big5` | `pack_v3w_gbig5.cpp` + `pair_famw_g.h`, built with `-DFINDRUN` | short classes of any mix of sizes (used for three sizes) |

Common headers: `wideset.h`, `wide_cat.h`, `leaf_costw.h`, `wide_main.h`, `linemode_sf.h`, `linemode_fk.h`.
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
5. **Unit switches** (`BIG4`, `BIG5`): `--sublist`, `--subskip`, `--quietsub`, `--hotrows`, `--coldrows`, `--rowlist`, `--rowskip`, `--leaflist`.
6. **Leaf rule for any mix of sizes** (`-DFINDRUN`, second build only): one cost list per size below the full size.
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

A row of a node with two full sets left is its next full set `c` together with the partners of `c`: the later candidates of the node that are disjoint
from `c`. The row is hot iff cost(full sets above the node) + cost(c) + cost(cheapest partner) <= S. `--hotrows S` and `--coldrows S` apply the same
test at the same place, so two runs that differ only in this switch do every row exactly once. The row switches combine with each other's selections
by "and": `--famrow r m`, `--tasks a b`, `--part i --nparts m`, `--sub2 --subpart r m`, `--sublist`, `--subskip`. They act inside the family form
only; `REPORTS.txt` names the line that is printed if a leaf was solved outside it.

## Environment

| variable | build | meaning |
|---|---|---|
| `K2` | both | two short sizes: cost limit of the list of the SMALLER size (the larger one is `--cost K --costlong FILE`); set it for every shape with two short sizes |
| `LONG2` | both | list file of the sets of that size which are longer than its ruler table (format of `long_sets`); needed when the table does not reach the board |
| `K<t>`, `LONG<t>` | `pack_192g` | the same per size t below the largest short size (`K12`, `LONG12`, `K11`, `LONG11`, ..); `K<t>` defaults to 330 |
| `GENALL=1` | `pack_192g` | use the rule for any mix also on shapes with two short sizes |
| `CHAIN` | both | level from which the chained lists are kept: `CHAIN=L` fills the lists that avoid the first L full sets of a branch from the catalogue and each deeper level from the level above. Default 2; `CHAIN=0` switches the chain off |
A list file has the header `n size Lmin Kmax count` and then `count` lines `cost x1 .. x_size`; every set read is checked (size, Sidon, cost). Every
other environment variable read by the sources is a test hook and must be unset in production runs.
