# Certified Combinatorics

Lean 4 proofs, solvers, standalone exact checkers and papers for certified results in
combinatorics, by Zachary Frazier. Each project has its own folder under
[`projects/`](projects/) with its README, paper, solvers/checkers (`scripts/`) and axiom audit.
The Lean code is one library, [`Stats/`](Stats/), shared by all projects, with shared verifier-only
C++17 exact-arithmetic headers under [`scripts/cpp/certlib/`](scripts/cpp/certlib/) and shared Python
build/tree helpers under [`scripts/lib/`](scripts/lib/).

## Projects

| Project | Paper | Headline | References | Lake targets | Code |
|---|---|---|---|---|---|
| [`chvatal-sankoff`](projects/chvatal-sankoff/README.md) | Certified lower bounds above 0.8 for the Chvátal–Sankoff constant via a symmetric dynamic-programming automaton (2026) | γ₂ ≥ 0.800198854, γ₃ ≥ 0.695551819, γ₄ ≥ 0.625620068 | The [Hexagon preprint (`hexagon:2612.00653v1`)](https://hexagonmath.org/2612.00653v1) of this paper.<br>The [PR (`teorth/optimizationproblems#597`)](https://github.com/teorth/optimizationproblems/pull/597) adding these bounds to the optimization problems tracker.<br>The [Zenodo archive (`10.5281/zenodo.24492459`)](https://doi.org/10.5281/zenodo.24492459) of the large external certificate files.<br>The [frozen repository snapshot (`chvatal-sankoff/v1`)](https://github.com/zfrzr/certified-combinatorics/tree/chvatal-sankoff/v1/projects/chvatal-sankoff) (originally archived at [`zfrzr/chvatal-sankoff@corner-automata-2026`](https://github.com/zfrzr/chvatal-sankoff/tree/corner-automata-2026)) referenced by the paper and tracker submission. | `ChvatalSankoff`, `ChvatalSankoffCerts` | [`projects/chvatal-sankoff/scripts/corner_automaton`](projects/chvatal-sankoff/scripts/corner_automaton/) |
| [`sidon-ramsey`](projects/sidon-ramsey/README.md) | The Sidon-Ramsey numbers SR(9), SR(10) and SR(11) (2026) | SR(9) = 103 (certified), SR(10) = 122, SR(11) = 146, SR(12) >= 168 | The [Hexagon preprint (`hexagon:2612.09091`)](https://hexagonmath.org/2612.09091) of this paper.<br>The [Zenodo archive (`10.5281/zenodo.25674826`)](https://doi.org/10.5281/zenodo.25674826) of the large external certificate files.<br>The [frozen repository snapshot (`sidon-ramsey/v5`)](https://github.com/zfrzr/certified-combinatorics/tree/sidon-ramsey/v5/projects/sidon-ramsey) referenced by the paper. | `SidonRamsey` | [`projects/sidon-ramsey/scripts/trace`](projects/sidon-ramsey/scripts/trace/), [`projects/sidon-ramsey/scripts/exact_cover`](projects/sidon-ramsey/scripts/exact_cover/), [`projects/sidon-ramsey/scripts/witness`](projects/sidon-ramsey/scripts/witness/), [`projects/sidon-ramsey/scripts/lean`](projects/sidon-ramsey/scripts/lean/), [`projects/sidon-ramsey/scripts`](projects/sidon-ramsey/scripts/), [`projects/sidon-ramsey/scripts/sr11`](projects/sidon-ramsey/scripts/sr11/), [`projects/sidon-ramsey/scripts/sr11/second`](projects/sidon-ramsey/scripts/sr11/second/), [`projects/sidon-ramsey/scripts/sr11/second/results`](projects/sidon-ramsey/scripts/sr11/second/results/), [`projects/sidon-ramsey/scripts/sr11/inputs/sums`](projects/sidon-ramsey/scripts/sr11/inputs/sums/), [`projects/sidon-ramsey/scripts/sr11/inputs`](projects/sidon-ramsey/scripts/sr11/inputs/), [`projects/sidon-ramsey`](projects/sidon-ramsey/) |
| [`sidon-ramsey-bounds`](projects/sidon-ramsey-bounds/README.md) | Bounds for the Sidon-Ramsey numbers SR(12) to SR(22) (2026) | SR(12) <= 171, 190 <= SR(13) <= 199, SR(14) >= 219, SR(15) >= 248, SR(16) >= 277, SR(17) >= 302, SR(18) >= 335, SR(19) >= 362, SR(21) >= 424, SR(22) >= 465 | The [Hexagon preprint (`hexagon:2612.13488v1`)](https://hexagonmath.org/2612.13488v1) of this paper.<br>The [Zenodo archive (`10.5281/zenodo.25731864`)](https://doi.org/10.5281/zenodo.25731864) of the partitions and the run logs.<br>The [frozen repository snapshot (`sidon-ramsey-bounds/v1`)](https://github.com/zfrzr/certified-combinatorics/tree/sidon-ramsey-bounds/v1/projects/sidon-ramsey-bounds) referenced by the paper. | `SidonRamseyBounds` | [`projects/sidon-ramsey-bounds/partitions`](projects/sidon-ramsey-bounds/partitions/), [`projects/sidon-ramsey-bounds/scripts/partitions`](projects/sidon-ramsey-bounds/scripts/partitions/), [`projects/sidon-ramsey-bounds/scripts/upper`](projects/sidon-ramsey-bounds/scripts/upper/), [`projects/sidon-ramsey-bounds/logs`](projects/sidon-ramsey-bounds/logs/) |
| [`stanley-wilf-1324`](projects/stanley-wilf-1324/README.md) | Budgeted-extrema shuffle automata and an upper bound below 13.0806 on the growth rate of 1324-avoiding permutations (2026) | L(1324) ≤ 13.080539616, L(12435) ≤ 21.313945347 | The [Hexagon preprint (`hexagon:2612.01964v1`)](https://hexagonmath.org/2612.01964v1) of this paper.<br>The [frozen repository snapshot (`stanley-wilf-1324/v1`)](https://github.com/zfrzr/certified-combinatorics/tree/stanley-wilf-1324/v1/projects/stanley-wilf-1324) referenced by the paper and tracker submission. | `StanleyWilf1324`, `StanleyWilf1324Certs` | [`projects/stanley-wilf-1324/scripts`](projects/stanley-wilf-1324/scripts/) |
| [`stanley-wilf-25314-31524`](projects/stanley-wilf-25314-31524/README.md) | Unconditional lower bounds above 11 for the simple length-5 permutation classes (2026) | L(25314) ≥ 11.006302521, L(31524) ≥ 11.505368929 | The [manuscript PDF](projects/stanley-wilf-25314-31524/paper/paper.pdf) of this paper.<br>The [frozen repository snapshot (`stanley-wilf-25314-31524/v1`)](https://github.com/zfrzr/certified-combinatorics/tree/stanley-wilf-25314-31524/v1/projects/stanley-wilf-25314-31524) referenced by the paper and tracker submission. | `Simple5` | [`projects/stanley-wilf-25314-31524/scripts`](projects/stanley-wilf-25314-31524/scripts/) |

## Snapshots

Each release of a project is an immutable git tag `<project>/v<n>` (`git tag -l 'stanley-wilf-1324/*'`).
A paper and tracker submission cite the tree of its tag,
`https://github.com/zfrzr/certified-combinatorics/tree/<project>/v<n>/projects/<project>`, linked directly in the table
above. Later shared-library refactorings on `main` keep CI green across all projects without
moving earlier release tags. Certificates too large for git are archived separately (the project
README gives where, and their SHA-256).

## Build

`leanprover/lean4:v4.36.0`, core library only (no Mathlib), no `sorry`, no `native_decide`.
Every `.lean` file uses Lean's module system (`module` header, `public import`).

```bash
lake build                                  # every project's default target
lake build <Target>                         # one project (targets in the table above)
lake env lean projects/<project>/Axioms.lean   # axioms of its main theorems
# strict audit: every declaration, only propext, Classical.choice and Quot.sound allowed
lake env lean --run scripts/lean/AxiomAudit.lean projects/<project>/Axioms.lean
```

Continuous integration builds every project and runs its strict axiom audit on each push, so a
change to the shared library cannot silently break an earlier paper.

## License

Copyright 2026 Zachary Frazier. Code, Lean 4 formalizations, verifiers, and certificates are
released under the [Apache License 2.0](LICENSE); manuscripts (`projects/*/paper/`) are licensed
under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for consistency with their Hexagon
preprint deposits.
