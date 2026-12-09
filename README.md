# Certified Combinatorics

Lean 4 proofs, solvers, standalone exact checkers and papers for certified results in
combinatorics, by Zachary Frazier. Each project has its own folder under
[`projects/`](projects/) with its README, paper and axiom audit. The Lean code is one
library, [`Stats/`](Stats/), shared by all projects; the solvers and checkers are under
[`scripts/`](scripts/).

## Projects

| Project | Paper | Headline | Status | Lake targets | Code |
|---|---|---|---|---|---|
| [`chvatal-sankoff`](projects/chvatal-sankoff/README.md) | Certified lower bounds above 0.8 for the Chvátal–Sankoff constant via a symmetric dynamic-programming automaton (2026) | γ₂ ≥ 0.800198854, γ₃ ≥ 0.695551819, γ₄ ≥ 0.625620068 | public (hexagon:2612.00653v1, teorth/optimizationproblems#597, 10.5281/zenodo.24492459) | `ChvatalSankoff`, `ChvatalSankoffCerts` | [`scripts/corner_automaton`](scripts/corner_automaton/) |

**Status:** *public* means the paper is out (identifiers given); *submitted* means it is with
a preprint server or journal. A project appears here when its paper is submitted.

## Snapshots

Each release of a project is a git tag `<project>/v<n>` (`git tag -l 'chvatal-sankoff/*'`).
A paper cites the tree of its tag,
`https://github.com/zfrzr/certified-combinatorics/tree/<project>/v<n>/projects/<project>`, which stays fixed when
the repository moves on. Certificates too large for git are archived separately (the
project README gives where, and their SHA-256).

## Build

`leanprover/lean4:v4.36.0`, core library only (no Mathlib), no `sorry`, no `native_decide`.

```bash
lake build                                  # every project's default target
lake build <Target>                         # one project (targets in the table above)
lake env lean projects/<project>/Axioms.lean   # its axiom audit
```

Continuous integration builds every project and runs its axiom audit on each push, so a
change to the shared library cannot silently break an earlier paper.

## License

Copyright 2026 Zachary Frazier. Released under the [Apache License 2.0](LICENSE).
