# Unconditional Lower Bounds Above 11 for the Simple Length-5 Permutation Classes

Lean 4 proofs, solvers, standalone exact verifiers, and paper for:

> **Zachary Frazier**, *Unconditional lower bounds above 11 for the simple length-5 permutation classes* (2026).

- **Paper:** [`paper/paper.pdf`](paper/paper.pdf) ([source](paper/paper.tex))

Among the 16 Wilf classes of classical length-5 permutation patterns, the six *simple* permutations in $S_5$ fall under dihedral symmetries into two Wilf classes, represented by **25314** (OEIS A256195, estimated $L(25314) \approx 12.5670$) and **31524** (OEIS A256196, estimated $L(31524) \approx 12.7344$). Because simple classes are closed under block inflation and therefore unsplittable into merges of proper subclasses, prior unconditional lower bounds stood at the length-4 subpattern barriers $L(25314) \ge 8$ and $L(31524) \ge 9$, while the stronger numbers $10.8809$ and $11.0042$ assumed an unproved Stieltjes moment conjecture.

---

## Headline Unconditional Lower Bounds

All decimal bounds are **truncated down** (never rounded up) at the ninth decimal place from the exact certified rational $p / q$.

| Class | Lower bound on $L(\pi)$ | Exact rational $p / q$ | States / terms | Verification tier |
|---|---:|---|---:|---|
| $\operatorname{Av}(25314)$ | **11.006302521** | $687{,}893{,}907{,}563 / 62{,}500{,}000{,}000$ | 1,702,838 states | Standalone C++17 verifier `ie25314_checker` ($\operatorname{IE}_{11}^{\mathrm{CANON}}$) |
| $\operatorname{Av}(25314)$ | **10.291592779** | $514{,}579{,}638{,}993 / 50{,}000{,}000{,}000$ | 24 terms | Standalone Python exact-rational verifier `wreath_checker.py` ($M = 24$) |
| $\operatorname{Av}(25314)$ | **9.522400593** | $9{,}522{,}400{,}593{,}277 / 10^{12}$ | 1,566 states | **Lean 4 kernel** (`Pattern25314/CertCanonK6.lean`, `decide +kernel`) |
| $\operatorname{Av}(31524)$ | **11.505368929** | $11{,}505{,}368{,}929{,}169 / 10^{12}$ | 785,377 states | Standalone C++17 verifier `ie31524_checker` ($\operatorname{IE}_{11}^{\mathrm{CANON}}(35142)^c$) |
| $\operatorname{Av}(31524)$ | **10.346291575** | $10{,}346{,}291{,}575{,}759 / 10^{12}$ | 24 terms | Standalone Python exact-rational verifier `wreath_checker.py` ($M = 24$) |
| $\operatorname{Av}(31524)$ | **9.911025335** | $9{,}911{,}025{,}335{,}921 / 10^{12}$ | 1,163 states | **Lean 4 kernel** (`Pattern31524/CertCanonK6.lean`, `decide +kernel`) |

What the tiers mean:

- **Lean 4 kernel.** The Lean 4.36.0 kernel (core library only, no Mathlib, no `sorry`, no `native_decide`) checks permutation definitions, the classification and $D_4$ symmetries of the six simple length-5 patterns, block-inflation closure, formal power-series inversion uniqueness, global slot-evaluation injectivity, raw *and* dominance-canonicalized insertion-encoding soundness for **all** slot widths $1 \le K < 98$ (resp. $K \ge 1$) and lengths $N$, supermultiplicativity, every Collatz–Wielandt inequality of the width-5 raw (`CertK5.lean`, $8.843729552$ and $9.174621554$) and width-6 canonical (`CertCanonK6.lean`, $9.522400593$ and $9.911025335$) certificates, and the resulting asymptotic rational-power lower bounds.
- **Standalone C++17 verifiers (`ie25314_checker`, `ie31524_checker`).** Online dominance canonicalization (`CANON` mode, whose general soundness theorem is kernel-checked in Lean 4) compresses state growth from $\approx 6.36^K$ to $\approx 4.56^K$ for $25314$ and from $\approx 6.21^K$ to $\approx 4.31^K$ for $35142$. At $K = 11$ each certificate is checked in overflow-free `unsigned __int128` arithmetic by a 380-line (`ie25314_checker.cpp`) or 389-line (`ie31524_checker.cpp`) C++17 program built on the verifier-only zero-float header library `scripts/cpp/certlib/` and sharing zero code with the solvers.
- **Standalone Python exact-rational verifier (`wreath_checker.py`).** Uses Albert–Atkinson simple-inflation inversion $\phi(F(x)) = x$ truncated at $M = 24$ uncanonicalized series terms, with strict concavity $\phi_{24}'' < 0$ on $[0, 1]$ and a two-point rational tangent bound checked in Python `int` and `fractions.Fraction` arithmetic (zero floats), together with fresh source-pinned compilation of `wreath_raw_series_check.cpp`.

---

## Lean 4 Formalization (Core Library Only)

`leanprover/lean4:v4.36.0`, no Mathlib, no `sorry`, no `native_decide`. The simple length-5 development comprises eleven modules (23,884 lines) under `Stats/Permutations/`, importing shared permutation and supermultiplicative amplification helpers from `Stats/Permutations/Basic.lean`.

| File | Lines | Content |
|---|---:|---|
| `SimpleS5.lean` | 1,089 | `IsSimplePerm`, `isSimplePerm5_iff`, $D_4$ Wilf-equivalences, `avoids25314_inflate`, `avoids31524_inflate`, `polyCompCoeff_unique` |
| `Pattern25314/Defs.lean` | 294 | `Avoids25314`, `countAv25314`, exact $n = 0 \dots 6$ counts, `countAv25314_mul_le` |
| `Pattern25314/LowerBound.lean` | 3,473 | `evalSlots_inj`, all-$K,N$ `avoids25314_of_rawAccepts`, `PTree` engine `ie25314Cert_sound` |
| `Pattern25314/Canon.lean` | 2,142 | `canon25314`, `SimPreorder25314`, all-$K,N$ `canonAccepts25314_imp_rawAccepts`, `ie25314CanonCert_sound` |
| `Pattern25314/CertK5.lean` | 2,360 | 746-state raw `PTree` checked via `decide +kernel`, `stanleyWilf_25314_ge_8_843729552` |
| `Pattern25314/CertCanonK6.lean` | 4,885 | 1,566-state canonical `PTree` checked via `decide +kernel`, `stanleyWilf_25314_ge_9_522400593` |
| `Pattern31524/Defs.lean` | 467 | `Avoids31524`, `Avoids35142`, `compPerm`, `countAv35142_eq_countAv31524` |
| `Pattern31524/LowerBound.lean` | 2,044 | `mapDiv_le_iff_le_slotSrc`, all-$K,N$ `avoids35142_of_rawAccepts`, `ie35142Cert_sound` |
| `Pattern31524/Canon.lean` | 1,318 | `canon35142`, `SimLe35142`, all-$K,N$ `canonAccepts35142_imp_rawAccepts`, `ie35142CanonCert_sound` |
| `Pattern31524/CertK5.lean` | 2,136 | 671-state raw `PTree` checked via `decide +kernel`, `stanleyWilf_31524_ge_9_174621554` |
| `Pattern31524/CertCanonK6.lean` | 3,676 | 1,163-state canonical `PTree` checked via `decide +kernel`, `stanleyWilf_31524_ge_9_911025335` |

### Quick start

```bash
LEAN_NUM_THREADS=2 lake build Simple5                  # builds all proofs and K=5 / K=6 certificates (~7 min)
LEAN_NUM_THREADS=2 lake env lean projects/stanley-wilf-25314-31524/Axioms.lean  # [propext, Classical.choice, Quot.sound] only
```

---

## Solvers, Standalone Verifiers, and Fast Regeneration

Everything for the C++17 and Python suites is in [`scripts/`](scripts/README.md), including all ten simple-inflation certificates (`M = 12, 16, 20, 22, 24`) in `projects/stanley-wilf-25314-31524/scripts/certs/`.

```bash
cd projects/stanley-wilf-25314-31524/scripts
./run_tests.sh                                         # compiles all C++17 tools, verifies M=12..24 wreath certs,
                                                       # solves & checks K=4..8, and runs negative mutation controls
```

Unlike multi-gigabyte automaton certificates, both flagship $K = 11$ certificates regenerate and check from scratch on a single workstation in under two minutes:

```bash
cd projects/stanley-wilf-25314-31524/scripts
mkdir -p work
g++ -O3 -fopenmp -std=c++17 -Wall -Wextra -Werror ie25314_solver.cpp -o work/ie25314_solver
g++ -O3 -std=c++17 -Wall -Wextra -Werror -I../../../scripts/cpp ie25314_checker.cpp -o work/ie25314_checker
g++ -O3 -fopenmp -std=c++17 -Wall -Wextra -Werror ie31524_solver.cpp -o work/ie31524_solver
g++ -O3 -std=c++17 -Wall -Wextra -Werror -I../../../scripts/cpp ie31524_checker.cpp -o work/ie31524_checker

./work/ie25314_solver canon 11 work/ie25314_canon_K11.cert
./work/ie25314_checker work/ie25314_canon_K11.cert     # PASS ... lb_9 = 11.006302521

./work/ie31524_solver canon 11 work/ie31524_canon_K11.cert
./work/ie31524_checker work/ie31524_canon_K11.cert     # PASS ... lb_9 = 11.505368929
```

Reference digests of the certificate files recorded in Appendix A of the paper:

| File | Bound | Bytes | SHA-256 |
|---|---:|---:|---|
| `ie25314_canon_K11.cert` | 11.006302521 | 151,550,761 | `5716f849a3509c4f8019b3fb1ad4aaa1895a36ab22645b1a044c118b79905c60` |
| `ie31524_canon_K11.cert` | 11.505368929 | 67,190,904 | `a022c6b88f80ae75af069ad7f2804c8d8759cdbd4603d96ff1eb0035135f50ec` |
| `ie25314_canon_K6.cert` | 9.522400593 | 89,601 | `93337fe2d20ee567eb4f8369e9cb39ddc43c0733acfec3099fbc8898ce8341e0` |
| `ie31524_canon_K6.cert` | 9.911025335 | 59,571 | `460fdb38f5b9f65191b8601f1e437689e1ff8323a4cd57b32111da97c8650858` |
| `certs/wreath_25314_M24.json` | 10.291592779 | 1,014 | `8b74a866235dba50e18087f64a5e441348fce91d42f8877c9737ed912a038df9` |
| `certs/wreath_31524_M24.json` | 10.346291575 | 1,019 | `bed070aca36697bb4a1ef5331f9fdf3592bbb4b23557b709df20174908b3e6aa` |

---

## Where the Files Are

Paths from the root of the repository. Run every command below from there.

```text
├── projects/stanley-wilf-25314-31524/
│   ├── README.md                       # This file
│   ├── Axioms.lean                     # Axiom audit of all exported theorems
│   ├── paper/                          # Paper (paper.tex, paper.pdf, paper.bbl, references.bib)
│   └── scripts/                        # Solvers, standalone verifiers, M=12..24 wreath certs, test suite
├── lakefile.toml                       # Lake target Simple5
└── Stats/Permutations/
    ├── Basic.lean                      # Shared permutation & supermultiplicative limit helpers
    ├── SimpleS5.lean                   # Simple length-5 classification, D_4 symmetries, wreath-closure
    ├── Pattern25314/                   # Av(25314) raw & canonical IE proofs, K=5 and K=6 certificates
    └── Pattern31524/                   # Av(31524) ~= Av(35142) raw & canonical IE proofs, K=5 & K=6 certs
```

---

## License

Copyright 2026 Zachary Frazier. Code, Lean 4 formalizations, verifiers, and certificates are released under the [Apache License 2.0](../../LICENSE); the manuscript (`paper/`) is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) for consistency with its Hexagon preprint deposit.
