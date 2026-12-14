#!/usr/bin/env bash
# End-to-end test suite for projects/stanley-wilf-1324/scripts:
#   1. Clean compilation of sw1324_solver.cpp and sw1324_checker.cpp (-O3 -std=c++17 -Wall -Wextra -Werror).
#   2. Exhaustive small-n self-check (n = 1..7) on Av_n(1324), greedy staircase domino injection,
#      and the M = 2 Budgeted-Extrema 6-state threat tracker.
#   3. Standalone zero-float verification of Track 1 (k = 3, 4, 6) and Track 2 (k = 1, 2, 3)
#      checked-in certificates in certs/.
#   4. Fresh solve -> verify round-trip check (Track 1 k = 4, Track 2 k = 2).
#   5. Eleven adversarial negative mutation controls (tampered certificates must deterministically FAIL).
#   6. Exact-rational Mobius-Bernstein & floor verification of Theorem 1.3 (M = 1 floor > 13.135).
set -euo pipefail
cd "$(dirname "$0")"
REPO_ROOT="$(cd "../../.." && pwd)"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

echo "== 1. Compiling solver and standalone verifier (-O3 -std=c++17 -Wall -Wextra -Werror)"
g++ -O3 -std=c++17 -Wall -Wextra -Werror sw1324_solver.cpp -o "$tmp/sw1324_solver"
g++ -O3 -std=c++17 -Wall -Wextra -Werror -I"$REPO_ROOT/scripts/cpp" sw1324_checker.cpp -o "$tmp/sw1324_checker"

echo "== 2. Exhaustive small-n enumeration & Budgeted-Extrema self-check (n = 1..7)"
"$tmp/sw1324_solver" --check-enum

echo "== 3. Standalone zero-float verification of all checked-in certificates"
for cert in \
    certs/sw1324_track1_k3.cert \
    certs/sw1324_track1_k4.cert \
    certs/sw1324_track1_k6.cert \
    certs/sw1324_m2_k1.cert \
    certs/sw1324_m2_k2.cert \
    certs/sw1324_m2_k3.cert; do
  "$tmp/sw1324_checker" "$cert"
done

echo "== 4. Fresh solve -> verify round-trip check (Track 1 k=4, Track 2 k=2)"
"$tmp/sw1324_solver" track1 4 auto "$tmp/fresh_t1_k4.cert" >/dev/null
"$tmp/sw1324_checker" "$tmp/fresh_t1_k4.cert" >/dev/null
"$tmp/sw1324_solver" track2 2 certs/d2_558_763_414_497_witness.json "$tmp/fresh_m2_k2.cert" >/dev/null
"$tmp/sw1324_checker" "$tmp/fresh_m2_k2.cert" >/dev/null
echo "ok  fresh round-trip solve + verify passed"

echo "== 5. Adversarial negative mutation controls (11 tampered certificates must FAIL)"
python3 - "$tmp" <<'PY'
import pathlib, subprocess, sys

tmp = pathlib.Path(sys.argv[1])
checker = str(tmp / "sw1324_checker")

def must_fail(cert_path: pathlib.Path, label: str) -> None:
    r = subprocess.run([checker, str(cert_path)], capture_output=True, text=True)
    if r.returncode == 0:
        sys.exit(f"FAIL: negative control '{label}' unexpectedly SUCCEEDED!\n{r.stdout}")
    print(f"ok  rejected ({label})")

t1_lines = pathlib.Path("certs/sw1324_track1_k4.cert").read_text().splitlines()
m2_lines = pathlib.Path("certs/sw1324_m2_k1.cert").read_text().splitlines()

# 1. Tighten lamNum -> lamNum - 1000 (violates Collatz-Wielandt inequality)
b1 = list(t1_lines)
hdr3 = b1[3].split()
hdr3[0] = str(int(hdr3[0]) - 1000)
b1[3] = " ".join(hdr3)
p1 = tmp / "bad_lam.cert"
p1.write_text("\n".join(b1) + "\n")
must_fail(p1, "Track 1: tightened lamNum violates CW")

# 2. Zero / below-minKap potential kap = 0 on state 0
b2 = list(t1_lines)
st0 = b2[5].split()
st0[-1] = "0"
b2[5] = " ".join(st0)
p2 = tmp / "bad_kap0.cert"
p2.write_text("\n".join(b2) + "\n")
must_fail(p2, "Track 1: non-positive kap = 0")

# 3. Missing state row (decrement numStates and drop first state)
b3 = list(t1_lines)
hdr1 = b3[1].split()
hdr1[2] = str(int(hdr1[2]) - 1)
b3[1] = " ".join(hdr1)
del b3[5]
p3 = tmp / "bad_missing_state.cert"
p3.write_text("\n".join(b3) + "\n")
must_fail(p3, "Track 1: truncated state table")

# 4. Float token injection
b4 = list(t1_lines)
hdr4 = b4[4].split()
hdr4[0] = hdr4[0] + ".0"
b4[4] = " ".join(hdr4)
p4 = tmp / "bad_float.cert"
p4.write_text("\n".join(b4) + "\n")
must_fail(p4, "Track 1: float token injection")

# 5. Trailing garbage token at EOF
b5 = list(t1_lines) + ["EXTRA_GARBAGE"]
p5 = tmp / "bad_eof.cert"
p5.write_text("\n".join(b5) + "\n")
must_fail(p5, "Track 1: trailing garbage token")

# 6. Track 1 z0 pushed past dominant cubic root rho_1 (z0 = 17/100 > 0.16515)
b6 = list(t1_lines)
b6[4] = "17 100"
p6 = tmp / "bad_t1_z0.cert"
p6.write_text("\n".join(b6) + "\n")
must_fail(p6, "Track 1: z0 > rho_1")

# 7. Track 2 z0 pushed past dominant branch point rho_2 (z0 = 1809852/10000000 > 0.18098515676)
b7 = list(m2_lines)
b7[4] = "1809852 10000000"
p7 = tmp / "bad_m2_z0.cert"
p7.write_text("\n".join(b7) + "\n")
must_fail(p7, "Track 2: z0 > rho_2")

# Find DOMINO_M2_ALGEBRAIC_V1 line in m2_lines
alg_idx = m2_lines.index("DOMINO_M2_ALGEBRAIC_V1")

# 8. Mutate constant term of R_K a_0(z) (breaks R_K(D_2(z), U_+(z), z) == 0 mod z^23)
b8 = list(m2_lines)
a0_toks = b8[alg_idx + 1].split()
a0_toks[1] = str(int(a0_toks[1]) + 1)
b8[alg_idx + 1] = " ".join(a0_toks)
p8 = tmp / "bad_m2_rk.cert"
p8.write_text("\n".join(b8) + "\n")
must_fail(p8, "Track 2: mutated R_K polynomial")

# 9. Mutate Phi_2(z) constant term (breaks exact polynomial division (Phi_raw/z^e0) / Phi_2)
b9 = list(m2_lines)
phi2_line_idx = alg_idx + 16
p2_toks = b9[phi2_line_idx].split()
p2_toks[1] = str(int(p2_toks[1]) + 1)
b9[phi2_line_idx] = " ".join(p2_toks)
p9 = tmp / "bad_m2_phi2.cert"
p9.write_text("\n".join(b9) + "\n")
must_fail(p9, "Track 2: mutated Phi_2 radical polynomial")

# 10. Drop one VCA dyadic interval leaf (creates a gap in the partition of (0, 1])
b10 = list(m2_lines)
n_leaves_idx = alg_idx + 17
b10[n_leaves_idx] = str(int(b10[n_leaves_idx]) - 1)
del b10[n_leaves_idx + 1]
p10 = tmp / "bad_m2_gap.cert"
p10.write_text("\n".join(b10) + "\n")
must_fail(p10, "Track 2: incomplete dyadic VCA partition")

# 11. Characteristic-0 high-order + multi-prime forgery R_K' = R_K + M_28 * z^23 * Y^6
#     (vanishes mod z^23 on (D_2, U_+), preserves ord_z d_Y R_K == 2, AND vanishes mod all 28 discovery primes!)
def is_prime(n: int) -> bool:
    if n < 2 or n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True

disc_primes = []
cand = 2147483647
while len(disc_primes) < 28:
    if cand % 4 == 3 and is_prime(cand):
        disc_primes.append(cand)
    cand -= 4
M_28 = 1
for p_i in disc_primes:
    M_28 *= p_i

b11 = list(m2_lines)
a6_toks = b11[alg_idx + 7].split()
a6_coeffs = [int(x) for x in a6_toks[1:]]
while len(a6_coeffs) < 24:
    a6_coeffs.append(0)
a6_coeffs[23] += M_28
b11[alg_idx + 7] = " ".join([str(len(a6_coeffs))] + [str(c) for c in a6_coeffs])
p11 = tmp / "bad_m2_char0_forgery.cert"
p11.write_text("\n".join(b11) + "\n")
must_fail(p11, "Track 2: characteristic-0 z^23 * prod(p_1..p_28) * Y^6 R_K forgery")
PY

echo "== 6. Exact-rational Mobius-Bernstein verification of Theorem 1.3 (M=1 floor > 13.135)"
python3 - <<'PY'
from fractions import Fraction

s2_lo = Fraction(18477, 10000)
assert (s2_lo * s2_lo - 2) ** 2 < 2
S = s2_lo * s2_lo
M = Fraction(13135, 1000)

def eval_P(xv):
    x = Fraction(xv)
    xp1 = x + 1
    zt = xp1 / (M * x)
    ylo = S * x / (xp1 * xp1)
    c0 = Fraction(-4)
    c1 = 12 * x - 9 * ylo + 24
    c2 = -12 * x * x + 72 * x * ylo - 48 * x + 36 * ylo - 48
    c3 = 4 * x**3 - 36 * x * x * ylo + 24 * x * x + 108 * x * ylo * ylo - 144 * x * ylo + 48 * x - 36 * ylo + 32
    return (M**3) * (x**3) * (xp1**4) * (c0 + c1 * zt + c2 * zt * zt + c3 * zt**3)

pts = [eval_P(i) for i in range(1, 12)]
dd = list(pts); cn = [dd[0]]
for step in range(1, 11):
    dd = [(dd[i + 1] - dd[i]) / step for i in range(len(dd) - 1)]
    cn.append(dd[0])
P_poly = [Fraction(0)]; basis = [Fraction(1)]
for idx, c in enumerate(cn):
    while len(P_poly) < len(basis): P_poly.append(Fraction(0))
    for j, b in enumerate(basis): P_poly[j] += c * b
    x_node = Fraction(idx + 1)
    nb = [Fraction(0)] * (len(basis) + 1)
    for j, b in enumerate(basis):
        nb[j] -= b * x_node; nb[j + 1] += b
    basis = nb

assert eval_P(12) == sum(P_poly[j] * (Fraction(12) ** j) for j in range(11)), "deg P > 10 mismatch!"
assert eval_P(Fraction(9, 50)) == sum(P_poly[j] * (Fraction(9, 50) ** j) for j in range(11))

a, b = Fraction(9, 50), Fraction(8477, 10000)
def pmul(A, B):
    R = [Fraction(0)] * (len(A) + len(B) - 1)
    for i, x in enumerate(A):
        for j, y in enumerate(B): R[i + j] += x * y
    return R

Q = [Fraction(0)] * 11
for j in range(11):
    t = [P_poly[j]]
    for _ in range(j): t = pmul(t, [a, b])
    for _ in range(10 - j): t = pmul(t, [Fraction(1), Fraction(1)])
    for k in range(11): Q[k] += t[k]

assert all(c > 0 for c in Q), "Mobius-Bernstein coefficient non-positive!"
assert Q[10] == min(Q) and Q[10] > Fraction(3976, 1000), "u^10 minimum bound mismatch!"
x_cert, y1_cert = Fraction(558, 763), Fraction(414, 497)
assert ((1 + x_cert) ** 2 * y1_cert / x_cert - 2) ** 2 > 2, "y1 <= y1*(x) at certificate point!"
print("ok  all 11 exact rational Mobius-Bernstein coefficients strictly positive (min =", round(float(min(Q)), 4), "> 3.976)")
PY

echo "ALL SW1324 TESTS PASSED"
