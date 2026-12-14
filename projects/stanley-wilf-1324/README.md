# Budgeted-Extrema Shuffle Automata and an Upper Bound Below 13.0806 on the Growth Rate of 1324-Avoiding Permutations

Lean 4 proofs, C++17 solver, standalone zero-float C++17 certificate verifier, certificates, and paper for:

> **Zachary Frazier**, *Budgeted-extrema shuffle automata and an upper bound below 13.0806 on the growth rate of 1324-avoiding permutations* (2026).

- **Paper:** [`paper/paper.pdf`](paper/paper.pdf) ([source](paper/paper.tex))

Among all classical permutation patterns of length 4, only **1324** (OEIS A061552) still has an unknown Stanley–Wilf growth rate $L(1324) = \lim_{n\to\infty} |\operatorname{Av}_n(1324)|^{1/n}$. Series analysis estimates $L(1324) \approx 11.600 \pm 0.003$, while prior rigorous bounds stood at $10.412263 \le L(1324) \le 13.167248$ (Brignall, `arXiv:2610.02535`, refining the $13.5$ domino bound of Bevan, Brignall, Elvey Price, and Pantone).

We first prove unconditionally via three explicit skew-sum domino families that **no** domino-factorized 4-letter ($M = 1$) shuffle-automaton bound $\lambda \cdot \mu_1(x, y)$, at any positive weights $(x, y) \in (0, \infty)^2$ and any lookahead $k \to \infty$, can reach below **13.135** (with exact diagonal periodic-domino minimum $\frac{38 + 19\sqrt{2} - 11\sqrt{2+\sqrt{2}}}{4(\sqrt{2+\sqrt{2}} - 1)} \approx 13.136016413$ at $x = y = \sqrt{2+\sqrt{2}} - 1$). Recording an extrema budget capped at $M = 2$ (tracked in value order by a 6-state threat automaton) and splitting pure budget-1 internal domino runs (weight $y_1$) from runs containing a budget-2 point (weight $y_2 = x$) breaks this barrier and pushes the rigorous upper bound down to $L(1324) \le 13.080539616$, yielding $L(12435) = (1 + \sqrt{L(1324)})^2 \le 21.313945347$ for $12435 = 1 \oplus 1 \oplus 213$ ($1324 = 1 \oplus 213$).

---

## Headline Certified Upper Bounds

All decimal upper bounds are **rounded up** (`ROUND_CEILING`, never truncated down) at the ninth decimal place from the exact certified rational $\lambda / z_0$.

| Certificate | Mode & lookahead | Upper bound on $L(1324)$ | Exact rational $\lambda / z_0$ | States (Moore) | Verification tier |
|---|---|---:|---|---:|---|
| **`m2_k3`** | **6-letter ($M = 2$), $k = 3$** | **13.080539616** | $1460692777947265625000 / 111669152869122162309$ | 5,199 (3,451) | **Lean 4 kernel** (all-$n$ weighted domino dominance) + **C++17 zero-float verifier** ($z_0 < \rho_2$) |
| `m2_k2` | 6-letter ($M = 2$), $k = 2$ | **13.150521683** | $4620902467200000000 / 351385487123352811$ | 764 (539) | Standalone C++17 zero-float verifier `sw1324_checker` |
| `m2_k1` | 6-letter ($M = 2$), $k = 1$ | 13.646544454 | $868272286164500000000000 / 63625798392087613942737$ | 117 (90) | Standalone C++17 zero-float verifier `sw1324_checker` |
| `track1_k6` | 4-letter ($M = 1$, free $x, y$), $k = 6$ | **13.149208548** | $13652767106547500000000 / 1038295731421250830313$ | 15,360 (13,312) | Standalone C++17 zero-float verifier `sw1324_checker` |
| `track1_k4` | 4-letter ($M = 1$, free $x, y$), $k = 4$ | **13.151893689** | $3650624145122500000000 / 277574030911900740033$ | 960 (832) | **Lean 4 kernel** (all-$n$ weighted domino dominance + cubic sign) + **C++17 verifier** |
| `track1_k3` | 4-letter ($M = 1$, $x = y$), $k = 3$ | 13.167247581 | $8796385501668000000000 / 668050437094693308397$ | 240 (208) | Standalone C++17 zero-float verifier `sw1324_checker` (reproduces Brignall Prop. 5.3) |

### Explicit Trust Boundary

- **Lean 4 kernel (`Stats/Permutations/Pattern1324/`, 6 modules, 12,923 lines).** Checked in `leanprover/lean4:v4.36.0` using only the Lean 4 core library (`Init`/`Std`, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`). The Lean kernel checks:
  1. Permutation avoidance `Avoids1324`, small-$n$ counts ($n = 0 \dots 6$), and skew-sum supermultiplicativity (`Defs.lean`).
  2. Constructive Bevan–Brignall–Elvey Price–Pantone greedy staircase colouring (`greedyGrid_isStaircaseColoured`), the **Budgeted-Extrema Shuffle Theorem** (`budgetExtrema_theorem`), and the 6-state value-order threat automaton (`threatAcceptsM2_greedyGrid` in `Staircase.lean`).
  3. Domino run compression, tape budget validity (`dominoBlueTapeM2_noB1B2`), value-word shuffle injectivity (`encodeDomino_valChi_injective`), and the exact counting reduction `countAv1324_le_sum_domino_shufflesM2` (`DominoInjection.lean`).
  4. The general $k$-lookahead Collatz–Wielandt transfer engine (`ShuffleCert1324.weighted_countAv1324_bound`) and Bernstein cubic negativity checker (`ShuffleAutomaton.lean`).
  5. Two complete in-kernel certificates checked via `decide +kernel`: `CertTrack1K4.lean` (960 states, proving `countAv1324_weighted_bound_Track1K4` and `track1_cubic_neg_Track1K4`) and `CertBudgetM2K3.lean` (5,199 states, proving `countAv1324_weighted_bound_BudgetM2K3` for all $n \in \mathbb{N}$).
- **Paper proof + standalone zero-float C++17 verifier (`projects/stanley-wilf-1324/scripts/sw1324_checker.cpp`, 2,526 lines, built on `scripts/cpp/certlib/`).** For the 4-letter domino series $D_1(z)$, the cubic equation for $\rho_1(x, y) = 1/\mu_1(x, y)$ is due to Brignall (`arXiv:2610.02535`, Theorem 3.4); for the split-run 6-letter domino series $D_2(z)$, the catalytic arch decomposition, algebraic curve elimination $R_K(D_2(z), U_+(z), z) = 0$, and Pringsheim singularity transfer (`countAv1324 n * z_0^n <= C * lambda^n` when $z_0 < \rho$) are proved in Section 4 of the paper. The standalone C++17 verifier (sharing zero code with the solver, using zero floating-point types or operations, and built on our 1,863-line verifier-only exact-arithmetic header library `scripts/cpp/certlib/` with base-$2^{64}$ `BigInt`/`BigRat` arithmetic) re-verifies every automaton transition, initial-window sum, and Collatz–Wielandt inequality, cross-checks $[z^n] D_2(z)$ against direct brute-force enumeration of all 61,417 dominoes in $\bigcup_{n=0}^8 \mathcal{D}_n$ (including all 49,335 in $\mathcal{D}_8$), proves $R_K(D_2(z), U_+(z), z) = 0$ identically in $\mathbb{Q}[[z]]$ via exact characteristic-0 `BigInt` subresultant parameterization and quotient-ideal pseudo-division over $\mathbb{Z}[z, U, v]$, and certifies $z_0 < \rho_2$ for `m2_k1`, `m2_k2`, `m2_k3` via exact 130-prime + Hadamard-bounded Sylvester resultants, characteristic-0 square-free radical divisibility ($\tilde{\Phi}_{\mathrm{nz}} = \tilde{G} \cdot \Phi_2$ with $\tilde{G} \mid \tilde{\Phi}_{\mathrm{nz}}'$), and disjoint dyadic Möbius–Pascal / 2D Bernstein positivity on $(0, z_0]$.

---

## Lean 4 Formalization (Core Library Only)

| File | Lines | Key definitions and theorems |
|---|---:|---|
| `Pattern1324/Defs.lean` | 357 | `Avoids1324`, `countAv1324`, exact $n = 0 \dots 6$ counts, `countAv1324_mul_le` |
| `Pattern1324/Staircase.lean` | 1,690 | `IsStaircaseColoured`, `greedyGrid_isStaircaseColoured`, `budgetExtrema_theorem`, `threatAcceptsM2_greedyGrid` |
| `Pattern1324/DominoInjection.lean` | 1,526 | `IsDomino`, `encodeDomino_isDomino`, `encodeDomino_valChi_injective`, `countAv1324_le_sum_domino_shufflesM2` |
| `Pattern1324/ShuffleAutomaton.lean` | 2,473 | `dominoStatsM2`, `scaledDominoWeightM2`, `ShuffleCert1324.weighted_countAv1324_bound`, `checkTrack1CubicNegOnIntervalB` |
| `Pattern1324/CertTrack1K4.lean` | 1,190 | 960-state Track 1 ($k = 4$) certificate via `decide +kernel`, `countAv1324_weighted_bound_Track1K4`, `track1_cubic_neg_Track1K4` |
| `Pattern1324/CertBudgetM2K3.lean` | 5,687 | 5,199-state Track 2 ($M = 2, k = 3$) certificate via `decide +kernel`, `countAv1324_weighted_bound_BudgetM2K3` |

### Build & Axiom Audit

```bash
LEAN_NUM_THREADS=2 lake build StanleyWilf1324 StanleyWilf1324Certs          # builds all proofs and certificates (~1 min)
LEAN_NUM_THREADS=2 lake env lean projects/stanley-wilf-1324/Axioms.lean     # [propext, Classical.choice, Quot.sound] only
```

---

## Standalone C++17 Solver, Zero-Float Verifier, and Certificates

All six certificates (`1.40 MB` total, including the algebraic witness `d2_558_763_414_497_witness.json`) are committed directly in [`scripts/certs/`](scripts/README.md) and verify end to end—together with small-$n$ brute-force checks, fresh round-trip solving, and 11 negative mutation controls—via a single command (`~16 s` for the headline `sw1324_m2_k3.cert` alone, `~2 min` for the full 6-certificate + 11-mutation suite):

```bash
bash projects/stanley-wilf-1324/scripts/run_tests.sh
```

Reference digests of the checked-in certificate artifacts:

| File | Upper bound | Bytes | SHA-256 |
|---|---:|---:|---|
| `certs/sw1324_m2_k3.cert` | 13.080539616 | 288,008 | `6fa8377e733fd9251f1f4dc3ec92630c1ba80cb7fca8131baed3d77597621081` |
| `certs/sw1324_m2_k2.cert` | 13.150521683 | 144,187 | `28b0a5716cc50bf494b10e8aecf22987b4fabd63d4077155b45447ab9d64477b` |
| `certs/sw1324_m2_k1.cert` | 13.646544454 | 125,743 | `1274885248be5e41ab228ee60a1fcb3bb3e46f8f42680df45d8c28dcd05f6a64` |
| `certs/d2_558_763_414_497_witness.json` | ($z_0 < \rho_2$ witness) | 125,159 | `702f0c2d9b6b8df9d5f9da5da21a4f3d93890e3fa64a75b42f43de27a1c0d3eb` |
| `certs/sw1324_track1_k6.cert` | 13.149208548 | 674,825 | `e2b89f61fff58618a8f6e3c9c156a6193634fd6c3d588e66bb3f218c77354714` |
| `certs/sw1324_track1_k4.cert` | 13.151893689 | 34,669 | `c04e1082080193906648928fede8036a8607d863151e6df5fa522c7654585a8d` |
| `certs/sw1324_track1_k3.cert` | 13.167247581 | 7,822 | `578465096df818d903397e8843f7b0eb07b73ee5903e0844ce05ad4790bca858` |

---

## Where the Files Are

Paths from the root of the repository. Run every command below from there.

```text
├── projects/stanley-wilf-1324/
│   ├── README.md                       # This file
│   ├── Axioms.lean                     # Axiom audit of the principal theorems
│   ├── paper/                          # Paper (paper.tex, paper.pdf, paper.bbl, references.bib)
│   └── scripts/                        # C++17 solver, zero-float verifier, all 6 certs, test suite
├── lakefile.toml                       # Lake targets StanleyWilf1324, StanleyWilf1324Certs
└── Stats/Permutations/
    ├── Basic.lean                      # Shared permutation & finite-list injection helpers
    └── Pattern1324/                    # Greedy staircase, M=2 Budgeted-Extrema Shuffle Theorem,
                                        # domino injection, CW engine, Track1K4 & BudgetM2K3 certs
```

---

## License

Copyright 2026 Zachary Frazier. Code, Lean 4 formalizations, verifiers, and certificates are released under the [Apache License 2.0](../../LICENSE); the manuscript (`paper/`) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for consistency with its Hexagon preprint deposit.
