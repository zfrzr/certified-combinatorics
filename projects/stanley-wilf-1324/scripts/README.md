# `Av(1324)` Certified Upper-Bound Solver and Independent Verifier (`projects/stanley-wilf-1324/scripts/`)

This directory contains the standalone C++17 solver, hardened independent zero-float C++17 certificate verifier, certificate archive, and Lean 4 certificate generator for rigorous upper bounds on the Stanley–Wilf growth rate $L(1324) = \lim_{n \to \infty} |\operatorname{Av}_n(1324)|^{1/n}$ (`teorth/optimizationproblems` Constant `30a`) and the dependent length-5 class $L(12435) = (1 + \sqrt{L(1324)})^2$.

## Headline Certified Bounds

| Track | Mode | Lookahead $k$ | Canonical States | Moore Classes | Parameters | Upper Bound $L(1324)$ | Dependent $L(12435)$ |
|---|---|---:|---:|---:|---|---:|---:|
| Track 1A | 4-letter ($x = y$) | $3$ | $240$ | $208$ | $x = y = \frac{3983}{4614}$ | $\le 13.167247581$ | $\le 21.424588025$ |
| Track 1B | 4-letter (free $x, y$) | $4$ | $960$ | $832$ | $x = \frac{3028}{3549},\; y = \frac{1545}{1808}$ | $\le \mathbf{13.151893689}$ | $\le 21.405001626$ |
| Track 1B | 4-letter (free $x, y$) | $6$ | $15{,}360$ | $13{,}312$ | $x = \frac{7402}{8681},\; y = \frac{6360}{7451}$ | $\le \mathbf{13.149208548}$ | $\le 21.401576037$ |
| Track 2 | 6-letter (`M = 2` Budgeted-Extrema) | $1$ | $117$ | $90$ | $x = y_2 = \frac{558}{763},\; y_1 = \frac{414}{497}$ | $\le 13.646544454$ | $\le 22.034790377$ |
| Track 2 | 6-letter (`M = 2` Budgeted-Extrema) | $2$ | $764$ | $539$ | $x = y_2 = \frac{558}{763},\; y_1 = \frac{414}{497}$ | $\le \mathbf{13.150521683}$ | $\le 21.403251288$ |
| **Track 2** | **6-letter (`M = 2` Budgeted-Extrema)** | **$3$** | **$5{,}199$** | **$3{,}451$** | **$x = y_2 = \frac{558}{763},\; y_1 = \frac{414}{497}$** | **$\le \mathbf{13.080539616}$** | **$\le \mathbf{21.313945347}$** |

## Quick Start

Run the complete compilation, small-$n$ brute-force check, positive certificate verification, and 11-case negative mutation suite:

```bash
bash projects/stanley-wilf-1324/scripts/run_tests.sh
```

Regenerate the two in-kernel Lean 4 certificate modules (`CertTrack1K4.lean` and `CertBudgetM2K3.lean`):

```bash
python3 projects/stanley-wilf-1324/scripts/gen_lean_cert.py \
  --input projects/stanley-wilf-1324/scripts/certs/sw1324_track1_k4.cert \
  --output Stats/Permutations/Pattern1324/CertTrack1K4.lean \
  --name Track1K4 --split-depth 3

python3 projects/stanley-wilf-1324/scripts/gen_lean_cert.py \
  --input projects/stanley-wilf-1324/scripts/certs/sw1324_m2_k3.cert \
  --output Stats/Permutations/Pattern1324/CertBudgetM2K3.lean \
  --name BudgetM2K3 --split-depth 5
```

## Architecture & Trust Boundary

- **`sw1324_solver.cpp`**: Standalone C++17 solver supporting exhaustive small-$n$ self-checks (`--check-enum`), 4-letter Track 1 (`track1`), and 6-letter `M = 2` Budgeted-Extrema Track 2 (`track2`) with exact Moore-bisimulation quotient reduction and pullback integer Collatz–Wielandt eigenvectors.
- **`sw1324_checker.cpp`**: `2,526` lines of standard C++17 built on the verifier-only zero-float header library `scripts/cpp/certlib/` (base-$2^{64}$ `BigInt`/`BigRat`, `PolyZ`, `CrtReconstructor`, `bernstein`), sharing zero code with `sw1324_solver.cpp` and using zero floating-point types or operations. Verifies automaton completeness, initial-window coverage, exact integer Collatz–Wielandt inequalities, direct brute-force enumeration of all `61,417` dominoes in $\bigcup_{n=0}^8 \mathcal{D}_n$ (`49,335` in $\mathcal{D}_8$) against $[z^n] D_2(z)$, characteristic-0 `BigInt` subresultant parameterization and quotient-ideal pseudo-division proving $R_K(D_2(z), U_+(z), z) = 0$ identically in $\mathbb{Q}[[z]]$, exact `130`-prime + Hadamard-bounded Sylvester resultants, characteristic-0 radical divisibility ($\tilde{\Phi}_{\text{nz}} = \tilde{G} \cdot \Phi_2$ and $\tilde{G} \mid \tilde{\Phi}_{\text{nz}}'$), and disjoint dyadic Möbius-Pascal / 2D Bernstein positivity on $(0, z_0]$.
- **Lean 4 Kernel (`Stats/Permutations/Pattern1324/`)**: Formalizes in pure Lean 4.36.0 core (`Init`/`Std` only, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) the constructive BBEP greedy staircase colouring, the `M = 2` Budgeted-Extrema Shuffle Theorem, the 6-state threat tracker, domino compression + shuffle injectivity, and the all-$n$ weighted Collatz–Wielandt transfer inequality (`countAv1324_weighted_bound_Track1K4` and `countAv1324_weighted_bound_BudgetM2K3`).
