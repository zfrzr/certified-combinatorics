# The Sidon–Ramsey numbers SR(9), SR(10) and SR(11)

Paper, search programs, independent certificate checker, partitions and Lean 4 proofs for:

> **Zachary Frazier**, *The Sidon–Ramsey numbers SR(9), SR(10) and SR(11)* (2026).

- **Paper:** [`paper/preprint.pdf`](paper/preprint.pdf) ([source](paper/preprint.tex)), also [Hexagon 2612.09091](https://hexagonmath.org/2612.09091)
- **Certificates (Zenodo):** <https://doi.org/10.5281/zenodo.25674826>
- **How each result was computed:** [`REPRODUCIBILITY.md`](REPRODUCIBILITY.md)

## Results

A *Sidon set* is a set of integers whose pairwise differences are all distinct. The Sidon–Ramsey number
SR(k) is the least n such that {1,...,n} cannot be partitioned into k Sidon sets.

| result | how it is proved |
|---|---|
| SR(9) = 103 | partition of [102] (Roldán-Pensado, Raggi and Garibay); [103] by a search whose certificate the independent checker accepts |
| SR(10) <= 125 | search with certificate, accepted by the checker |
| SR(10) = 122 | new partition of [121], checked by the Lean kernel; [122] by one run of the cost-rule search, no certificate |
| SR(11) = 146 | new partitions of [141], ..., [145], checked by the Lean kernel; [146] by a search without a certificate; a second, separately written program repeated 21 of its 22 profiles |
| SR(12) >= 168 | new partition of [167], checked by the Lean kernel |

## What is in this folder

| folder | contents |
|---|---|
| `paper/` | the paper (LaTeX source, PDF, bibliography) |
| `scripts/exact_cover/` | the search `pack_v3.cpp` and its leaf rules; `leaf_cost.h` holds the cost rule and its weights; `long_sets.cpp` makes the lists of long-span sets it uses (also in the archive, `long_sets/`) |
| `scripts/trace/` | the independent checker `check_trace.cpp` and its tests |
| `scripts/witness/` | the partitions and `verify_partition.py`, which checks them |
| `scripts/sr11/` | the [146] search: the solver as it ran, the unit table, the input generators and the independent check programs; `second/` is the second search |
| `scripts/lean/` | turns a small certificate into Lean data |
| `scripts/CostRuleTest.lean` | tests the Lean cost rule against the search (`lake exe costruletest`) |
| `Axioms.lean` | prints the axioms of the main Lean theorems |

The Lean development is under `Stats/SidonRamsey/` at the root of this repository.

## Quick start

```bash
# The checker and its tests (needs g++ with C++17)
bash projects/sidon-ramsey/scripts/trace/run_tests_trace.sh trace mut split

# The partitions
python3 projects/sidon-ramsey/scripts/witness/verify_partition.py 102 9 projects/sidon-ramsey/scripts/witness/known_n102_k9.txt

# Lean (no Mathlib): checker soundness, the partitions, the search rules
lake build SidonRamsey
lake env lean projects/sidon-ramsey/Axioms.lean   # only [propext, Classical.choice, Quot.sound]
```

To check the [103] or [125] certificate, download it from Zenodo and follow `REPRODUCIBILITY.md`.

## Trust

- The upper bounds SR(9) <= 103 and SR(10) <= 125 rest on the checker, a single C++17 file that shares no
  code with the search, and on the paper's proof that the checker is sound. Lean proves the soundness of
  the basic checking algorithm and runs it on two small cases end to end.
- SR(10) <= 122 rests on one run of one search program. For SR(11) <= 146, two separately written programs
  searched 21 of the 22 profiles, and one program the last, 3x14 + 8x13. The search rules they use
  are proved in Lean for every n, but the runs write no certificate.
- The lower bounds are partitions. Each is checked by `verify_partition.py`, and those of [121],
  [141] to [145] and [165] to [167] also by the Lean kernel.

## License

Code: Apache 2.0. Paper: CC BY 4.0.
