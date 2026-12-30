# The second search of [146]

Section 5.4 of the paper: a second program, which shares no code with the search in `..`, looked for a split
of [146] in 21 of the 22 profiles, all except 3x14 + 8x13, and found none. It wrote no certificate.

| file | what it is |
|---|---|
| `rb.cpp` | the program. The rule it follows is in the comment at its head |
| `rootcheck.cpp` | reads the output of `rb` for one profile and the lists, and checks that the search was complete |
| `cutcat.cpp` | cuts and sorts a list file for `rb` |
| `listcheck.cpp` | finds the sets of a list again by a search of its own and compares them cost by cost |
| `shapes146.txt` | the 22 profiles; the last one was not searched by this program |
| `results/summary.txt` | the line that `rootcheck` printed for each profile |
| `results/*.txt.gz` | one line per first set: `R number size cost splits tries nodes tests seconds points` |

Build (g++ with C++17, a processor with AVX-512):

```bash
g++ -O3 -march=native -std=c++17 -fopenmp -o rb rb.cpp       # also rootcheck, cutcat; listcheck with -pthread
```

Run: `rb n LISTS "SHAPE"`, for example `rb 146 lists.txt "14x5 13x4 12x2"`. `LISTS` has one line `size file cost`
for each class size from 10 on. The files hold all Sidon sets of that size up to a cost, written by
`../inputs/cat_sets.cpp`, and `cost` is how far `rb` reads each file at the start. It needs more only where these sets do not reach.
`PROCS=k OUT=prefix QUEUE=1` runs k processes that share the first sets.

Tests before the search: all 5,942 splits of [64] with class sizes 10 + 6x9, and 5,060 planted partitions of
[146], 230 for each of the 22 profiles, each found exactly once.
