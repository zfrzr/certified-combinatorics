# Reproducibility: "The Sidon–Ramsey numbers SR(9), SR(10) and SR(11)"

For every computation in the paper this file names the program and the trust level.
Paths are relative to `projects/sidon-ramsey/` of this repository, except `Stats/...` (repository root).
The certificates of [103] and [125], their checks, the exact sources that wrote and checked them, and the
logs of the searches are in the Zenodo archive (<https://doi.org/10.5281/zenodo.25674826>), under the folder names given below.

Trust levels:
- **certified**: a certificate written by the search and accepted in full by the independent checker
  `scripts/trace/check_trace.cpp` (Proposition 4 of the paper);
- **kernel**: checked by the Lean 4 kernel (`decide +kernel`; no `native_decide`, standard axioms only);
- **search**: one run of one program, no certificate;
- **search, repeated**: the same, and a second program written separately gave the same answer.

## 1. Results

| paper | result | trust | program | archive |
|---|---|---|---|---|
| Thm 2, lower | [102] splits into 9 sets (Roldán-Pensado, Raggi and Garibay) | given in full, App. A | `scripts/witness/known_n102_k9.txt` | — |
| Thm 2, upper | [103]: no 9-split | certified | `scripts/exact_cover/pack_v3.cpp`, `scripts/trace/check_trace.cpp` | `certificate_103/`, `check_103/`, `search_logs_103/`, `code_7070761/`, `code_3d2fbfd/`, `code_bb3e670/` |
| §5.1 | [104]: no 9-split | certified; certificate not archived (follows from [103]) | same | `search_logs_104/` |
| §5.2 | [125]: no 10-split, SR(10) <= 125 | certified | same | `certificate_125/`, `search_logs_125/`, `code_26f9c0c/` |
| §5.2 | [126], [127]: no 10-split | certified; certificates not archived (both follow from [125]) | same | — |
| Thm 3, lower | [121] splits into 10 sets | kernel | `Stats/SidonRamsey/Split121.lean`, `scripts/witness/found_n121_k10.txt` | — |
| §5.3 | [124]: no 10-split | search | `pack_v3.cpp` with the cost rule (`scripts/exact_cover/leaf_cost.h`) | `search_logs_124/` |
| §5.3 | [123]: no 10-split | search | same | `search_logs_123/` |
| Thm 3, upper | [122]: no 10-split, SR(10) <= 122 | search | `pack_v3.cpp` with `leaf_cost.h` and `pair_fam.h` | `search_logs_122/` |
| Thm 4, lower | [145] splits into 11 sets (also [141]–[144]) | kernel | `Stats/SidonRamsey/Split141.lean` ... `Split145.lean`, `scripts/witness/found_n14?_k11.txt` | — |
| §5.4, App. A | [167] splits into 12 sets, SR(12) >= 168 (also [165], [166]) | kernel | `Stats/SidonRamsey/Split165.lean` ... `Split167.lean`, `scripts/witness/found_n16?_k12.txt` | — |
| §5.4 | [156]: no 11-split (earlier bound) | search | not part of this release | `search_logs_156/` |
| Thm 4, upper | [146]: no 11-split, SR(11) <= 146 | search | `scripts/sr11/` (letters s, g, d, e; `rebuild_binaries.sh`) | `search_logs_146/` |
| Thm 4, upper | [146] again, 21 of the 22 profiles (all but 3x14 + 8x13) | search, repeated | `scripts/sr11/second/` | results in `scripts/sr11/second/results/` |
| §4 | split counts of [64] and [65], the [65] counterexample, the heuristic table | two programs for the counts; the heuristic is used in no proof | not part of this release | — |
| §5.5 | checker soundness; [8] with k = 2 and [15] with k = 3 end to end | kernel | `Stats/SidonRamsey/*.lean`, `scripts/lean/trace_to_lean.py` | — |
| §5.5, App. B, C | the search rules, for every n (the lists of rulers and long sets are assumed complete) | kernel | `Stats/SidonRamsey/Rules/`; `lake exe costruletest` | — |

## 2. Programs

- `scripts/exact_cover/pack_v3.cpp`: the search (packing tree, pruning rules, reflection, certificate
  writer). `leaf_cost.h` is the cost rule of Appendix C, with the cost vector, its rescaling and the caps
  K = 460, 510 printed there. `pair_fam.h` holds the shared scans and the two-size rule. `long_sets.cpp`
  builds the lists of long-span sets used by the cost rule.
- `scripts/trace/check_trace.cpp`: the checker. It shares no code with the search and computes the largest
  Sidon set size, the rulers, the profiles and its tables itself. Tests: `scripts/trace/run_tests_trace.sh`
  (brute force for k <= 4, corrupted certificates, 1 and 3 threads).
- `scripts/witness/verify_partition.py`: checks a partition of [n] into Sidon sets.
- Lean 4 (`lean-toolchain`: v4.36.0, no Mathlib): `lake build SidonRamsey`, then
  `lake env lean projects/sidon-ramsey/Axioms.lean`.

## 3. Checking a certificate

Build the checker with `g++ -O3 -march=native -std=c++17 -pthread -o check_trace check_trace.cpp`, from the
`code_<rev>/` folder named in the table for that certificate. The commands of the archived checks:

- [103], in 40 parts and a merge (Appendix B of the paper):
  `check_trace --tab 11 --tab 10:86 --part j --nparts 40 --done-out part_j.done <all traces>` for j = 0..39, then
  `check_trace --tab 11 --tab 10:86 --done-in part_0.done ... --done-in part_39.done <all traces>`
  (output: `check_103/merge.log`; the done files that it read are in `check_103/done/`). Heavy parts and
  heavy tasks were split further in the same way, so `check_103/done/` holds 164 done files, all read by the merge.
- [125], one part per trace file and a merge:
  `check_trace --tab 12:118 --tab 11:104 --sf 2 --part 0 --nparts 1 --done-out FILE.done FILE.trace` for each part, then
  the same `--tab` and `--sf` options with `--done-in` for each done file, followed by all traces
  (output: `certificate_125/merge.out`).

Every check ends with `VERDICT: VALID`. `scripts/trace/README.md` ("Split checking across machines") describes
the done files and what the merge verifies.

## 4. CPU time

CPU-hours in the paper add thread-hours on the author's desktop (Ryzen 9 9950X) and cloud vCPU-hours alike;
a cloud vCPU-hour on a Xeon 8259CL is about half a desktop thread-hour.
