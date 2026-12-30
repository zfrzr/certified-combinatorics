# The search

`pack_v3.cpp` decides whether [n] = {1,...,n} splits into k Sidon sets, by the search of Section 3 and
Appendix B of the paper. It chooses the full classes (largest possible size M) as whole sets in a fixed key
order, prunes with the rules of Appendix B, and decides the remaining points at the leaves. With
`--trace FILE` it writes the certificate that `../trace/check_trace.cpp` checks.

**Credits.** The model (slack, profiles, full classes taken from Golomb rulers, the rest solved exactly) is
from E. Roldán-Pensado, M. Raggi and T. Garibay and their code
(github.com/mraggi/sidon-ramsey-verification). The cost-ordered choice of the next class (`leaf_cost.h`) is
due to S. Stevens (`sr8/README.md` in that repository).

| file | purpose |
|---|---|
| `pack_v3.cpp` | the search; its header lists every option |
| `leaf_cost.h` | the cost rule of Appendix C: Stevens's cost vector, its rescaling and the caps K = 460, 510 |
| `pair_fam.h` | shared scans over leaves with common sets, the two-size rule, the pair mode used for [122] |
| `long_sets.cpp` | lists the long-span Sidon sets the cost rule needs  |
| `rulers.cpp`, `rulers_fast.cpp` | all Golomb rulers with K marks and length at most L |
| `mktab.cpp` | the ruler tables the leaf solver reads (`tab<t>_L<L>.bin`) |
| `tabc.cpp` | checks a ruler table against `rulers.cpp` |
| `brute.py`, `verify.py`, `yes_leaves.py`, `check_complete_pack.py` | brute force, partition check and test helpers |
| `run_tests_v3.sh`, `test_complete.sh`, `test_subpart.sh`, `test_epoch.sh` | tests |

Build and test:

```bash
g++ -O3 -march=native -std=c++17 -pthread -o pack_v3 pack_v3.cpp
g++ -O3 -march=native -std=c++17 -o mktab mktab.cpp
./run_tests_v3.sh          # brute force and known partitions on small cases
```

Examples:

```bash
./pack_v3 103 9 --split 1 --leafskip --trace t103.trc         # the [103] certificate (in parts: --part i --nparts m)
./pack_v3 125 10 --split 1 --sub2 --share2 --trace t125.trc    # the [125] certificate
./pack_v3 124 10 --split 1 --sub2 --sflast 1 --cost 460 --fam --costlong long12_124.txt   # the cost-rule search of [124]
```
