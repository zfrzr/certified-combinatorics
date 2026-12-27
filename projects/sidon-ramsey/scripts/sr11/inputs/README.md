# The input files of the [146] run: how to make them again

The run reads a list of all Golomb rulers with 14 marks, tables of rulers with 7 to 12 marks, and lists of all cheap Sidon sets with 10 to 13 points of {1, ..., 146}.
They are too big for the repository. `make_inputs.sh OUTDIR [STEP..]` makes all of them with programs of this repository and compares each with the file of the run:

- rulers and tables byte for byte (sha256 in `../sums_146.txt`);
- the lists of sets by `sums/`: for every cost the number of sets and two sums of hashes over them. The order of the lines depends on the threads, so a sha256 cannot be used.
  The same sums came from separately written programs (`../code/rulcheck3.cpp`, `rulcheck4.cpp`, `setcheck2.cpp`), so they also say that the lists are complete.

`files.tsv` has every file with its size, number of entries, sha256 (the files are not published: make them with this script).

| step | programs |
|---|---|
| `rulers14` | `scripts/exact_cover/rulers_fast.cpp` |
| `tables` | `scripts/exact_cover/mktab.cpp`, then `tabc.cpp` |
| `c10`, `c11`, `c12_*` | `cat_sets_p.cpp`, then `bin2long.cpp` (to the text form of the solver) |
| `c13_*` | `cat_sets.cpp`, then `bin2long.cpp` |

In the run itself the 12-list to cost 400 was cut from one to 410 and the 13-list to 570 from the one to 600; the sets are the same. `cat_sets_q.cpp` is the generator of the
short lists with a sharper cost bound; the 11- and 12-lists of [141] to [145] for the controls were made with it.

All 15 files were made again on the desktop on 27 December with this script, and each one is the file of the run: `rulers14` and the six tables byte for byte, the eight lists by their
sums (`rulers14` takes 9 minutes on one thread, the lists about 40 minutes on five threads with at most 6 GB of memory).
