# Programs of the checks beside the [146] run

None of them shares code with the solver.

- `count_families.cpp`: the number of families of a pairwise disjoint Sidon 14-sets of [146], per task. Its output becomes `expected.tsv` and
  `expected_tasks_<profile>.tsv` of the job folder (`mk_expected.py` there).
- `hotrows.cpp`: the hot rows of 3x14 + 8x13 with their leaves by cap; the estimates of the units `p21hd` come from it.
- `samp21.cpp`: draws the sample of leaves for the second program. With seed 20261226 it writes 1,105 leaves (sha256 of the file
  `57955e082954d6370e74afe8e6d6a81d5aa08e220f7e46b1f750ccd3db44ca58`).
- `rcovp.cpp`: the second program: a separately written leaf program with one addition, several processes that share the list in memory.
- `rb.cpp`: a second search of whole shapes (`../second/`). `rootcheck.cpp` checks from its output and the lists that a shape is complete; `cutcat.cpp` cuts and sorts a list for it.
- `listcheck.cpp`: all Sidon sets of a size up to a cost by a search of its own, compared with a list cost by cost.
- `rowshare.cpp`: the third program: whole rows of 3x14 + 8x13, one search for all leaves of a row. `rows.py` runs it and the solver on random row classes
  and compares leaves, classes chosen at every level, and nodes handed to the general solver. Its leaf file mode is the control with planted splits.
- `rowcount.cpp`: the leaves of a row class under two numberings of the rows. The solver numbers only the 14-sets that are disjoint from at least one
  other later set of the task; found when the first version of `rowshare.cpp` numbered all of them and one of its row classes had other leaves.
- `rulcheck2.cpp`, `rulcheck3.cpp`, `rulcheck4.cpp`: all Golomb rulers with a given number of marks and length, and all their places on [146] by cost: the
  check of the input lists (the 14-mark list was made by the second, the 13-sets by the third, the 12-sets and the ruler tables by the fourth; each adds an
  output or a bound to the one before). `setcheck2.cpp`: Sidon sets up to a cost, point by point, for the lists of 11 and 10 points. `listsums.cpp` reads a list of the solver and
  prints the same lines (cost, number, two sums of hashes). `brute2.py`, `brute_sets.py`: the comparison with brute force on small boards.

Build: `g++ -O3 -march=native -std=c++17 -fopenmp` (`-pthread` for the first); AVX-512 is needed for `rcovp.cpp` and `rb.cpp`.
