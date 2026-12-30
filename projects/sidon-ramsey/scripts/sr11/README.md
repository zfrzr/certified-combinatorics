# The search behind SR(11) = 146

Section 5.4 of the paper: [146] has no split into 11 Sidon sets. The search is `../exact_cover/pack_v3.cpp`
widened to boards of up to 191 points, with the leaf rules of Appendix C (one size, two sizes, any mix of
sizes, small remainders). It ran once, on 22 class-size profiles in 891 units, and wrote no certificate. `second/` holds a second,
separately written search of 21 of these profiles.

## Files

| place | what it is |
|---|---|
| `src/` | letters `s` (`pack_192s_big5`) and `g` (`pack_192g_big5`, built with `-DFINDRUN`: any mix of sizes) |
| `src_big5d/` | letter `d`: adds the packed leaf kernel with AVX-512 (`packrow.h`) |
| `src_big5e/` | letter `e`: adds limits chosen at every node (`packtwo.h`) and the direct search for small remainders (`smallnode.h`) |
| each `src*/` | `README.md` (what differs from `pack_v3.cpp`, the switches), `BUILD.txt` (build lines), `REPORTS.txt` (what a unit prints), `SHA256.txt` |
| `rebuild_binaries.sh` | builds the twelve programs that decided the units and compares them with the sha256 the units recorded |
| `units.tsv`, `lists/` | the 891 units: profile, program letter and arguments; the subtask and row lists they name |
| `expected.tsv`, `expected_tasks_<profile>.tsv`, `mk_expected.py` | the number of families of 14-sets per profile and task, counted by `code/count_families.cpp`; together the units must cover exactly these |
| `judge_rules.tsv` | what a unit's output must show to count as "no split" |
| `sums_146.txt` | sha256 of the ruler files and ruler tables of the run |
| `inputs/` | `make_inputs.sh` makes every input file of the run again (about 45 GB) and compares it with the run's |
| `code/` | the independent programs of the checks: family counts, a second generator of rulers and lists, and a second and third solver |

## Rebuild and repeat

1. `./rebuild_binaries.sh . OUT` builds the twelve programs. With g++ 13.3.0 (Ubuntu 24.04) each has the
   sha256 that its units recorded.
2. `inputs/make_inputs.sh DATA` makes the ruler files, ruler tables and lists of cheap Sidon sets.
3. Each line of `units.tsv` is one call of the program of its letter, with the arguments of the line.

A few comment lines in the sources are reworded here, and `SHA256.txt` lists the files as published; the
compiled programs do not change.

## Credits

The model (slack, profiles, full classes taken from Golomb rulers, the rest solved exactly) is from
E. Roldán-Pensado, M. Raggi and T. Garibay and their code. The cost rule is due to S. Stevens. See the paper.
