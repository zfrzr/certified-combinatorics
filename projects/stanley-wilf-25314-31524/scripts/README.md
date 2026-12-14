# `projects/stanley-wilf-25314-31524/scripts` — Certified Lower-Bound Suites for Open Simple Length-5 Patterns $L(25314)$ and $L(31524)$

This directory contains two orthogonal, cross-validating C++17 and exact-rational Python solver + hardened independent checker suites proving new unconditional lower bounds on the two open simple length-5 Wilf classes:
1. **`sw-25314`** ($\operatorname{Av}(25314)$, OEIS A256195; simple, unsplittable by Jelínek–Valtr 2015; trivial length-4 subpattern bound $L(1342) = 8.0$; estimated $\mu \approx 12.5670$).
2. **`sw-31524`** ($\operatorname{Av}(31524) = \operatorname{Av}(35142)^C$, OEIS A256196; simple, unsplittable; best length-4 subpattern bound $L(2143) = 9.0$; estimated $\mu \approx 12.7344$).

Every checker (`ie25314_checker.cpp`, `ie31524_checker.cpp`, `wreath_checker.py`) is **100% standalone**, shares **zero code** with its solver (`ie25314_checker.cpp` and `ie31524_checker.cpp` include only the verifier-only zero-float header library `scripts/cpp/certlib/`), enforces strict overflow/range validation prior to arithmetic, and performs all inequality checks in exact integer (`unsigned __int128` or Python `int` / `fractions.Fraction`) arithmetic.

---

## Files

### Suite 1: Dominance-Canonicalized Insertion Encoding (`IE_K`) and Lean 4 (`K=5` RAW & `K=6` CANON)
- `ie25314_solver.cpp`: Bit-packs open-slot states `(m, r1[0..m], md2[0..m], md1[0..m-1])` of $\operatorname{IE}_K(25314)$ ($K \le 14$) losslessly into `unsigned __int128`, verifies exact enumeration of $s_1 \dots s_{10}(25314)$ in both `RAW` and `CANON` modes at startup, applies 2-rule online dominance canonicalization (compressing state growth from $\approx 6.36^K$ to $\approx 4.56^K$ with $\mathcal{L}(\text{CANON}) \subseteq \mathcal{L}(\text{RAW})$), computes positive integer Perron eigenvectors $v_u \in [1, 10^{12}]$, and exports `IE25314_CERT_V1` certificates and Lean-4 JSON bundles (`--export-lean`).
- `ie25314_checker.cpp` (380 lines): Standalone hardened C++17 verifier for `IE25314_CERT_V1` built on `scripts/cpp/certlib/` (`StrictTokenReader`, `checked_int`, `format_floor_dec_u128`). Validates bounds before arithmetic, checks canonicalization fixed-point invariance in `CANON` mode, verifies uniqueness and presence of $s_0$, explicitly simulates the $m_u \le K$ step completion path `(slot 0, 'F')^m -> DONE` from every state in the certificate, and checks $q (A v)_u \ge p v_u$ in checked `unsigned __int128`.
- `ie31524_solver.cpp`: Exploits the exact complement involution $\pi \in \operatorname{Av}_n(31524) \iff \pi^C \in \operatorname{Av}_n(35142)$ to encode $\operatorname{Av}(31524)$ via $\operatorname{IE}_K(35142)$ (`(m, r1[0..m], mx2[0..m], mask54[0..m-1])`, bit-packed in `u128`), verifies brute-force $n \le 8$ and exact DP $n \le 12$ at startup, applies 3-rule online dominance canonicalization ($\approx 6.21^K \to \approx 4.31^K$: `M_total = 16, 66, 277, 1174, 5006` total reachable canonical states prior to active-support pruning for $K=3..7$), and emits `IE31524_CERT_V1` certificates.
- `ie31524_checker.cpp` (389 lines): Standalone hardened C++17 verifier for `IE31524_CERT_V1` built on `scripts/cpp/certlib/` (checked `unsigned __int128`, zero shared code with `ie31524_solver.cpp`).
- `gen_lean_cert.py`: Unified generator (`--pattern {25314,31524} --mode {raw,canon} --input CERT --output LEAN [--split-depth D] [--multi-file]`) emitting pure Lean 4.36.0 `PTree` Collatz–Wielandt certificates `CertK5.lean` ($746$ and $671$ raw states, $L(25314) > 8.843729552$ and $L(31524) > 9.174621554$) and `CertCanonK6.lean` ($1{,}566$ and $1{,}163$ canonical states, $L(25314) > 9.522400593$ and $L(31524) > 9.911025335$) verified via `decide +kernel` (`lean-kernel` tier).
- `verify_ie_lemmas_exhaustive.cpp`: Exhaustively verifies transitivity and raw-transition simulation of $\preceq_{25314}$ across all $1{,}804{,}417$ ordered well-formed syntactic state pairs for $1 \le m \le 4$.

### Suite 2: From-Scratch Series Enumeration + Wreath-Closure Rational-Tangent Certificates
- `wreath_enum.cpp`: Independently computes exact $s_1 \dots s_N(25314)$ and $s_1 \dots s_N(31524)$ up to $N = 24$ in `unsigned __int128` using layer-pruned canonical IE DP (`m_new <= N - t`), cross-validated at startup against a zero-IE prefix-backtracking permutation enumerator for $n = 1 \dots 10$.
- `wreath_raw_series_check.cpp`: Uncanonicalized raw layer-pruned IE DP enumerator compiled fresh from pinned SHA-256 source by `wreath_checker.py` to independently recompute $s_1 \dots s_{24}$ without using dominance canonicalization.
- `wreath_solver.py`: Inverts $F(x) = \sum_{n=1}^M s_n x^n \pmod{y^{M+1}}$ in exact Python `int` arithmetic to extract simple counts $\operatorname{sim}_m = ((-1)^{m-1} \cdot 2) - g_m$ ($4 \le m \le M$), brackets the root of $\phi_M'(y) = 0$ to $10^{-20}$, and emits exact `WREATH_CERT_V1` JSON certificates.
- `wreath_checker.py`: Standalone zero-float Python verifier (`int` and `fractions.Fraction` only). Verifies $s_1 \dots s_8$ and $\operatorname{sim}_4 \dots \operatorname{sim}_8$ by brute force (`avoids_*` + `is_simple_perm`), compiles and runs `wreath_raw_series_check.cpp` to verify $s_1 \dots s_M$, checks $[y^k] F(g(y)) = \mathbf{1}_{k=1}$ for $1 \le k \le M$ and $\operatorname{sim}_m \ge 0$, and verifies concavity bracket + tangent inequality $\text{lb\_num} / \text{lb\_den} \le 1 / X_{\text{ub}}$ in exact rationals.
- `run_tests.sh`: Compiles all C++17 tools, checks small-n enumerations and exhaustive preorder simulation, verifies all ten `M = 12..24` wreath certificates in `certs/`, solves and checks `K = 4..8`, and runs negative mutation controls.

---

## Build & Reproduce

```bash
mkdir -p projects/stanley-wilf-25314-31524/scripts/work/bin projects/stanley-wilf-25314-31524/scripts/work/certs

# Compile all binaries cleanly (-Wall -Wextra -Werror)
g++ -O3 -std=c++17 -Wall -Wextra -Werror projects/stanley-wilf-25314-31524/scripts/ie25314_solver.cpp -o projects/stanley-wilf-25314-31524/scripts/work/bin/ie25314_solver
g++ -O3 -std=c++17 -Wall -Wextra -Werror -Iscripts/cpp projects/stanley-wilf-25314-31524/scripts/ie25314_checker.cpp -o projects/stanley-wilf-25314-31524/scripts/work/bin/ie25314_checker
g++ -O3 -std=c++17 -Wall -Wextra -Werror projects/stanley-wilf-25314-31524/scripts/ie31524_solver.cpp -o projects/stanley-wilf-25314-31524/scripts/work/bin/ie31524_solver
g++ -O3 -std=c++17 -Wall -Wextra -Werror -Iscripts/cpp projects/stanley-wilf-25314-31524/scripts/ie31524_checker.cpp -o projects/stanley-wilf-25314-31524/scripts/work/bin/ie31524_checker
g++ -O3 -std=c++17 -Wall -Wextra -Werror projects/stanley-wilf-25314-31524/scripts/wreath_enum.cpp -o projects/stanley-wilf-25314-31524/scripts/work/bin/wreath_enum
# (Optional: add -fopenmp to ie25314_solver.cpp / ie31524_solver.cpp for multi-core power iteration at K=10..11)

# Suite 1: Solve & verify IE_K(25314) and IE_K(31524)
projects/stanley-wilf-25314-31524/scripts/work/bin/ie25314_solver --check-enum
projects/stanley-wilf-25314-31524/scripts/work/bin/ie31524_solver --check-enum
projects/stanley-wilf-25314-31524/scripts/work/bin/ie25314_solver --export-lean 5 projects/stanley-wilf-25314-31524/scripts/work/lean_ie25314_K5.json
projects/stanley-wilf-25314-31524/scripts/work/bin/ie25314_solver --export-lean 6 projects/stanley-wilf-25314-31524/scripts/work/lean_ie25314_K6.json

for K in 4 5 6 7 8 9 10 11; do
  projects/stanley-wilf-25314-31524/scripts/work/bin/ie25314_solver canon "$K" "projects/stanley-wilf-25314-31524/scripts/work/certs/ie25314_canon_K${K}.cert"
  projects/stanley-wilf-25314-31524/scripts/work/bin/ie25314_checker "projects/stanley-wilf-25314-31524/scripts/work/certs/ie25314_canon_K${K}.cert"
  projects/stanley-wilf-25314-31524/scripts/work/bin/ie31524_solver canon "$K" "projects/stanley-wilf-25314-31524/scripts/work/certs/ie31524_canon_K${K}.cert"
  projects/stanley-wilf-25314-31524/scripts/work/bin/ie31524_checker "projects/stanley-wilf-25314-31524/scripts/work/certs/ie31524_canon_K${K}.cert"
done

# Regenerate Lean 4 certificate modules (raw K=5 and canon K=6)
python3 projects/stanley-wilf-25314-31524/scripts/gen_lean_cert.py \
  --pattern 25314 --mode canon \
  --input projects/stanley-wilf-25314-31524/scripts/work/certs/ie25314_canon_K6.cert \
  --output Stats/Permutations/Pattern25314/CertCanonK6.lean
python3 projects/stanley-wilf-25314-31524/scripts/gen_lean_cert.py \
  --pattern 31524 --mode canon \
  --input projects/stanley-wilf-25314-31524/scripts/work/certs/ie31524_canon_K6.cert \
  --output Stats/Permutations/Pattern31524/CertCanonK6.lean

# Suite 2: Self-enumerate exact series up to N=24 and verify wreath-closure bounds
projects/stanley-wilf-25314-31524/scripts/work/bin/wreath_enum 24 projects/stanley-wilf-25314-31524/scripts/work/exact_series.json
for pat in 25314 31524; do
  for M in 12 16 20 22 24; do
    python3 projects/stanley-wilf-25314-31524/scripts/wreath_solver.py --series-json projects/stanley-wilf-25314-31524/scripts/work/exact_series.json --pattern "$pat" --M "$M" --out "projects/stanley-wilf-25314-31524/scripts/work/certs/wreath_${pat}_M${M}.json"
    python3 projects/stanley-wilf-25314-31524/scripts/wreath_checker.py "projects/stanley-wilf-25314-31524/scripts/work/certs/wreath_${pat}_M${M}.json"
  done
done

# Or run the automated test suite (M=12..24 wreath certs, K=4..8 IE certs, negative controls)
./projects/stanley-wilf-25314-31524/scripts/run_tests.sh
```
