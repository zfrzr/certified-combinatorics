# Bounds for the Sidon–Ramsey numbers SR(12) to SR(22)

Paper, partitions, search programs and Lean 4 proofs for:

> **Zachary Frazier**, *Bounds for the Sidon–Ramsey numbers SR(12) to SR(22)* (2026).

A *Sidon set* is a set of integers whose positive differences are all distinct. The Sidon–Ramsey number SR(k) is the
least n such that [n] = {1, ..., n} cannot be partitioned into k Sidon sets.

- **Preprint (Hexagon):** [hexagon:2612.13488v1](https://hexagonmath.org/2612.13488v1)
- **Partitions and full run logs (Zenodo):** <https://doi.org/10.5281/zenodo.25731864>

## Results

| result | proof |
|---|---|
| SR(13) >= 190, SR(14) >= 219, SR(15) >= 248, SR(16) >= 277, SR(17) >= 302, SR(18) >= 335, SR(19) >= 362, SR(21) >= 424, SR(22) >= 465 | the partitions in `partitions/`, checked by the Lean kernel |
| SR(12) <= 171 | exhaustive search with two separate programs on the same lists, no certificate |
| SR(13) <= 199 | exhaustive search with two separate programs on the same lists, no certificate. One of them shows SR(13) <= 200 with other keys |

The Lean file `Window.lean` also checks the bounds SR(13) <= 228, SR(14) <= 262, SR(15) <= 298, SR(17) <= 376 and
SR(20) <= 510 of J. Agustin ([doi:10.5281/zenodo.25168537](https://doi.org/10.5281/zenodo.25168537)).

## Contents

| folder | contents |
|---|---|
| `paper/` | the paper (LaTeX source and PDF) |
| `partitions/` | the nine partitions, one class per line, and a checker |
| `scripts/partitions/` | the programs that found them, and tests |
| `scripts/upper/` | the search programs for SR(12) and SR(13), their list programs, and tests |
| `logs/` | the output of the searches of [174] to [171], and the totals of the searches of [199] and [200] |
| `Axioms.lean` | prints the axioms of the Lean theorems |

The Lean proofs are in `Stats/SidonRamsey/` at the root of the repository: `Split189.lean`, `Split218.lean`,
`Split247.lean`, `Split276.lean`, `Split301.lean`, `Split334.lean`, `Split361.lean`, `Split423.lean`, `Split464.lean`, `ClassCheck.lean`, `Window.lean`.

## Check

```bash
bash projects/sidon-ramsey-bounds/partitions/check_all.sh
lake build SidonRamseyBounds
lake env lean projects/sidon-ramsey-bounds/Axioms.lean   # only propext, Classical.choice, Quot.sound
```

## Tests

```bash
python3 projects/sidon-ramsey-bounds/partitions/test_verifier.py              # damaged partitions are rejected
bash projects/sidon-ramsey-bounds/scripts/partitions/test_partitions.sh       # 1 minute
bash projects/sidon-ramsey-bounds/scripts/upper/test_search.sh                # 8 minutes on 4 threads
```

- `test_search.sh`: the lists of all three list programs equal a plain enumeration, set by set, for sets with 4 to 9 points.
  The three search programs find as many partitions of [16] to [19] into 4 Sidon sets as a brute-force count. With their own
  lists `mix` and `excl` find seven partitions of [65] into 7 sets, up to reflection, and none of [83] into 8. The lists for sets with
  12 to 15 points are beyond a plain enumeration. For these `gencat` and `cat_lists` were compared with each other on [174],
  [173] and [172], but they share the routine that enumerates rulers. `gen2` does not. `hiddentest.py`
  hides splits of [189] and of five shorter intervals among 20,000 other sets, and `excl` and `ex2` find them, also when
  the split is completed at an open node by `open_keys` or `dec2`. `open_keys` and `open_rulers`, which decide the open nodes of the searches,
  agree with plain backtracking on 680 random sets of points.
- `test_partitions.sh`: the exact last step (`leaf.h`) agrees with plain backtracking on 6,000 random sets. The helper
  scripts are checked from the definitions. Short runs of all four programs find partitions of smaller boards, and
  `verify_partition.py` checks each of them.

The search programs need a processor with AVX-512. Without it the tests skip them and say so.

## The search for SR(12)

The programs need g++ with C++20 and a processor with AVX-512. From `scripts/upper/`:

```bash
g++ -std=c++20 -O3 -march=native -pthread gencat.cpp -o gencat
g++ -std=c++20 -O3 -march=native -pthread mix.cpp -o mix
./gencat 173 THREADS c 15:2000 14:570 13:340c 12:110c
./mix 173 THREADS any12 "a:230 15 14 13 12" c
```

`logs/search_173.txt` has the output of the last two commands. The lists take 9.5 CPU hours and 0.5 GB, the search
1 CPU hour. For [174] replace 173 by 174 (`logs/search_174.txt`). The search of
[172] takes 23 CPU hours. We ran it in 100 parts (`./mix 172 THREADS any12 "a:230 15 14 13 12" c 100 r` for r = 0 to
99), and `logs/search_172.txt` has the totals.

The second program was run on [174], [173] and [172], here for [173]:

```bash
for p in cat_lists excl; do g++ -std=c++20 -O3 -march=native -pthread -fopenmp $p.cpp -o $p; done
for l in 15:2000 14:570 13:340 12:110; do ./cat_lists ${l%:*} 173 ${l#*:} THREADS b.${l%:*}; done
./excl 173 12 15 230 THREADS out.open b.15 b.14 b.13 b.12
```

`logs/search_173_second.txt` and `logs/search_174_second.txt` have its output, with the comparison of the two sets of
lists by `cmpsets.cpp`. The run on [172] was made in 38 parts (`PARTS=38 PART=r`) and took 17 CPU hours. It left 157 nodes open, for
which the lists are too short. `open_rulers` decides them from the 15-mark rulers alone:

```bash
g++ -std=c++20 -O3 -march=native -pthread open_rulers.cpp -o open_rulers
python3 rulers.py b.15 r15.bin                                       # b.15 of [172]
./open_rulers 172 14 THREADS ../../logs/search_172_second_open_nodes.txt 15 r15.bin   # 5 CPU minutes
```

`logs/search_172_second.txt` has the output.

The search of [171] was made with the second program, in 200 parts of 16 threads. The parts depend on the number of threads.
It took 819 CPU hours on several processors, with 10 to 24 GB of memory for a part:

```bash
for l in 15:2000 14:595 13:355 12:115; do ./cat_lists ${l%:*} 171 ${l#*:} THREADS d.${l%:*}; done
WIDE=5 PARTS=200 PART=r ./excl 171 12 15 240 16 out.r d.15 d.14 d.13 d.12        # r = 0 to 199
```

The 45,879 open nodes were decided with `open_keys` and lists with limits 2000, 615, 375 and 135, and the 554 cases left by these lists
once more with `open_rulers`, as for [172]. `logs/search_171.txt` has the output.
The whole search was repeated with `ex2.cpp`, and the lists were made again with `gen2.cpp` (`logs/search_171_second.txt`).

## The search for SR(13)

```bash
bash projects/sidon-ramsey-bounds/scripts/upper/run_13.sh 199 DIR THREADS    # or 200
```

- The script makes the lists, runs the search in 2,000 parts ([200]: 500) and decides the open nodes. These are the nodes for
  which the first lists are too short. `logs/search_199.txt` and `logs/search_200.txt` have the totals of our runs.
- For [199] the search takes 134 CPU hours and the open nodes 15. For [200] the lists take about 80 CPU hours and the
  search 11. A part prints the same node count on every run.
- In our runs the steps were started one by one, and the script collects them. Its first and fourth step were not run in
  full. Our list of 16-mark rulers came from another program and reached length 204. For [199] all cases left after the
  third step were decided with `open_keys` first. `open_rulers` then decided 13,358 of
  them again (`logs/search_199.txt`).

The second search for [199] used `ex2.cpp`, which was written separately, on the lists of the first step. It ran in 2,000 parts
and took 224 CPU hours. Its open nodes are those of `excl`, up to reflection. `gen2.cpp` made
the lists again with the same sets, and `dec2.cpp` settled most open nodes again (`logs/search_199_second.txt`).

```bash
g++ -std=c++20 -O3 -march=native -pthread ex2.cpp -o ex2       # the settings are explained at the top of the file
```

## The searches for partitions

From `scripts/partitions/`:

```bash
python3 short_rulers.py R                              # rulers for k = 14 to 16
python3 short_rulers.py R2 18:300 19:335 20:345 21:376 # rulers for k = 17 to 19
python3 short_rulers2.py R3 21:395 22:425 23:470 24:500 # rulers for k = 21 and 22
g++ -std=c++20 -O3 -ffast-math -march=native -fopenmp -DW=6 anneal.cpp -o anneal     # same for anneal2, mirror and pack. pack: -DW=5 for [301], -DW=8 for k = 21, 22. anneal: -DW=5 for [301], -DW=7 for [423], -DW=8 for [464]
G=1.25 FPOOL=2048 SMIN=-4 FIX=... FTOP=... GENSEC=... ./PROGRAM n k 250 SEED 1 RULERS
```

| n | k | program | settings | seed | seconds |
|---|---|---|---|---|---|
| 247 | 15 | `anneal2` | `FIX=18:4,17:4 FTOP=3000:6000 GENSEC=30` | 11004 | 89 |
| 276 | 16 | `anneal2` | `FIX=19:2,18:7 FTOP=3000:15000 GENSEC=60` | 3110 | 206 |
| 301 | 17 | `anneal` | `CHOICES=file`, nine fixed classes made by `pack` | 316156 | 109 |
| 334 | 18 | `anneal` | `FIX=20:7,19:2 FTOP=6000:12000 GENSEC=30` | 6004 | 174 |
| 361 | 19 | `anneal` | `FIX=20:9 FTOP=6000 GENSEC=20` | 1900513 | 611 |
| 423 | 21 | `anneal` | `CHOICES=file`, ten fixed classes made by `pack` | 597271 | 194 |
| 464 | 22 | `anneal2` | `CHOICES=file`, ten fixed classes made by `pack` | 895354 | 282 |

- Part of each run is limited by time, not by steps. A seed therefore does not fix the result, and many runs with
  different seeds were made for each n.
- [361]: the time limit was 1000 seconds in place of 250. The run was one of 536 on a rented server with 192 busy threads,
  each several times slower than a thread of the machine used for the others.
- [301]: `pack` was run ten times for 230 seconds with nine sets of 18 and 19 marks, `PT=300 CMAX=200` and the seeds 111112, 292887,
  344605, 411843, 437207, 474532, 508096, 532569, 685738 and 920526. Of the 12,513 choices with at least 168 points, 2,048 random
  ones were used. The choice that led to the split has 169 points. There were 47 runs, and 946 earlier ones on a rented server had failed.
- [423], [464]: `pack` was run with ten sets of 20 to 22 marks ([464]: 22 to 24), `PT=300 CMAX=150`, 230 seconds a run. For [423]
  2,048 random choices within two points of the fullest were used. The time limit of `anneal` was 300 seconds. For [423] the seeds
  of `pack` were 371134, 649398 and 961847. There were 230 runs for [423] and 155 for [464], where the seeds of `pack`
  were 309874, 875510, 925795, 940208, 981963, 633734 and 895354 and the 52 choices with at least 232 points were used.
- [189]: `anneal` with `FIX=16:4,15:3 FTOP=4000:600000 GENSEC=200 FPOOL=65536 SMIN=-4`, seed 70038, one thread, at most 900 seconds. It was the only
  split in 176 runs with five settings.
  The fixed rulers came from lists of short rulers with 16 and 15 marks. The list with 15 marks held the 60,000
  rulers of length at most 180 with the cheapest places on the board.
- [218]: `mirror` with `MIX=1:2 KMAX=200:0 TOT=420 CUT=-9.5 SEC=60`, 5 minutes on four threads. The fixed classes came
  from `fixed_sets.py R 218 18+17`. The lists were all 16-mark rulers of length at most 204 (1,488,650 up to
  reflection) and the 15-mark rulers of length at most 178, converted by `ruler_bin.py`.

## License

Code: Apache 2.0. Paper: CC BY 4.0.
