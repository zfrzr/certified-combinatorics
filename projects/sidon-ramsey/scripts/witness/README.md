# Partitions

Each file is a partition of [n] = {1,...,n} into k Sidon sets, one set per line.

| file | n | k | gives | source |
|---|---|---|---|---|
| `known_n81_k8.txt` | 81 | 8 | SR(8) >= 82 | the repository of Roldán-Pensado, Raggi and Garibay; used by the tests |
| `known_n102_k9.txt` | 102 | 9 | SR(9) >= 103 | Roldán-Pensado, Raggi and Garibay; Appendix A of the paper |
| `found_n120_k10.txt` | 120 | 10 | SR(10) >= 121 | this work |
| `found_n121_k10.txt` | 121 | 10 | SR(10) >= 122 | this work; Appendix A |
| `found_n141_k11.txt` ... `found_n145_k11.txt` | 141 ... 145 | 11 | SR(11) >= 142, ..., 146 | this work; Appendix A has [145] |
| `found_n165_k12.txt` | 165 | 12 | SR(12) >= 166 | this work |
| `found_n166_k12.txt` | 166 | 12 | SR(12) >= 167 | this work |
| `found_n167_k12.txt` | 167 | 12 | SR(12) >= 168 | this work; Appendix A |

- `verify_partition.py n k FILE` checks that FILE is a partition of [n] into at most k Sidon sets (exit 0 iff valid).
- `lean_split.py n k FILE` writes a Lean file whose theorem `HasSplit n k` the kernel checks, with the test `classCheck` of
  `Stats/SidonRamsey/ClassCheck.lean`.
  The older files (`Split121.lean` to `Split167.lean`) use `splitCheck` of `Split121.lean`, which needs minutes.
