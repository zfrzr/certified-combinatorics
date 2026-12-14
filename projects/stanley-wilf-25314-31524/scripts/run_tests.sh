#!/usr/bin/env bash
# Builds all solvers and standalone verifiers in projects/stanley-wilf-25314-31524/scripts and runs the test suite:
#   1. Small-n exact enumeration self-checks (RAW and CANON vs brute force).
#   2. Exhaustive verification of the 4-row Galois connection and <=_25314 / <=_35142 simulation.
#   3. Standalone exact-rational checks of all 10 wreath-closure certificates (M = 12..24).
#   4. Solve + standalone 128-bit integer checks for RAW (K = 4..6) and CANON (K = 4..8),
#      verifying that RAW and CANON produce identical 12-digit eigenvalues at K = 4..6.
#   5. Negative mutation controls on all three standalone verifiers (must deterministically FAIL).
set -euo pipefail
cd "$(dirname "$0")"
REPO_ROOT="$(cd "../../.." && pwd)"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

echo "== 1. Compiling solvers and standalone verifiers (-O3 -std=c++17 -Wall -Wextra -Werror)"
g++ -O3 -std=c++17 -Wall -Wextra -Werror ie25314_solver.cpp -o "$tmp/ie25314_solver"
g++ -O3 -std=c++17 -Wall -Wextra -Werror -I"$REPO_ROOT/scripts/cpp" ie25314_checker.cpp -o "$tmp/ie25314_checker"
g++ -O3 -std=c++17 -Wall -Wextra -Werror ie31524_solver.cpp -o "$tmp/ie31524_solver"
g++ -O3 -std=c++17 -Wall -Wextra -Werror -I"$REPO_ROOT/scripts/cpp" ie31524_checker.cpp -o "$tmp/ie31524_checker"
g++ -O3 -std=c++17 -Wall -Wextra -Werror verify_ie_lemmas_exhaustive.cpp -o "$tmp/verify_ie_lemmas"

echo "== 2. Exact small-n enumeration and exhaustive preorder simulation"
"$tmp/ie25314_solver" --check-enum | tail -n 3
"$tmp/ie31524_solver" --check-enum | tail -n 3
"$tmp/verify_ie_lemmas" | tail -n 5

echo "== 3. Standalone zero-float verification of wreath-closure certificates (M = 12..24)"
for pat in 25314 31524; do
  for M in 12 16 20 22 24; do
    python3 wreath_checker.py "certs/wreath_${pat}_M${M}.json"
  done
done

echo "== 4. Solve + standalone C++17 verification (RAW K = 4..6, CANON K = 4..8)"
for K in 4 5 6; do
  "$tmp/ie25314_solver" raw "$K" "$tmp/ie25314_raw_K${K}.cert" >/dev/null
  out_r25=$("$tmp/ie25314_checker" "$tmp/ie25314_raw_K${K}.cert")
  "$tmp/ie25314_solver" canon "$K" "$tmp/ie25314_canon_K${K}.cert" >/dev/null
  out_c25=$("$tmp/ie25314_checker" "$tmp/ie25314_canon_K${K}.cert")
  echo "$out_c25"

  "$tmp/ie31524_solver" raw "$K" "$tmp/ie31524_raw_K${K}.cert" >/dev/null
  out_r31=$("$tmp/ie31524_checker" "$tmp/ie31524_raw_K${K}.cert")
  "$tmp/ie31524_solver" canon "$K" "$tmp/ie31524_canon_K${K}.cert" >/dev/null
  out_c31=$("$tmp/ie31524_checker" "$tmp/ie31524_canon_K${K}.cert")
  echo "$out_c31"

  python3 - "$out_r25" "$out_c25" "$out_r31" "$out_c31" <<'PY'
import re, sys
def pq(s):
    m = re.search(r"p=(\d+)\s+q=(\d+)", s)
    assert m, f"could not parse p, q from: {s}"
    return (int(m.group(1)), int(m.group(2)))
assert pq(sys.argv[1]) == pq(sys.argv[2]), (sys.argv[1], sys.argv[2])
assert pq(sys.argv[3]) == pq(sys.argv[4]), (sys.argv[3], sys.argv[4])
PY
done

for K in 7 8; do
  "$tmp/ie25314_solver" canon "$K" "$tmp/ie25314_canon_K${K}.cert" >/dev/null
  "$tmp/ie25314_checker" "$tmp/ie25314_canon_K${K}.cert"
  "$tmp/ie31524_solver" canon "$K" "$tmp/ie31524_canon_K${K}.cert" >/dev/null
  "$tmp/ie31524_checker" "$tmp/ie31524_canon_K${K}.cert"
done

echo "== 5. Negative mutation controls (tampered certificates must be rejected)"
python3 - "$tmp" <<'PY'
import json, pathlib, subprocess, sys

tmp = pathlib.Path(sys.argv[1])

def must_fail(cmd, label):
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode == 0:
        sys.exit(f"FAIL: negative control '{label}' unexpectedly succeeded")
    print(f"ok  rejected ({label})")

# 1. Perturb p -> p + 1 in IE25314 and IE31524 certificates
for name, checker in [("ie25314_canon_K5.cert", "ie25314_checker"),
                      ("ie31524_canon_K5.cert", "ie31524_checker")]:
    lines = (tmp / name).read_text().splitlines()
    hdr = lines[1].split()
    hdr[3] = str(int(hdr[3]) + 1)
    bad = tmp / ("bad_p_" + name)
    bad.write_text("\n".join([lines[0], " ".join(hdr)] + lines[2:]) + "\n")
    must_fail([str(tmp / checker), str(bad)], f"{name}: p -> p + 1")

    # 2. Delete initial state row s0
    hdr2 = lines[1].split()
    hdr2[2] = str(int(hdr2[2]) - 1)
    bad_s0 = tmp / ("bad_s0_" + name)
    bad_s0.write_text("\n".join([lines[0], " ".join(hdr2)] + lines[3:]) + "\n")
    must_fail([str(tmp / checker), str(bad_s0)], f"{name}: missing s0")

# 3. Wreath certificate mutations: lb_num + 1, sim_12 + 1, float injection
w12 = json.loads(pathlib.Path("certs/wreath_25314_M12.json").read_text())

b1 = dict(w12, lb_num=w12["lb_num"] + 1)
(tmp / "bad_w_lb.json").write_text(json.dumps(b1))
must_fail(["python3", "wreath_checker.py", str(tmp / "bad_w_lb.json")], "wreath: lb_num + 1")

b2 = dict(w12, sim_list=w12["sim_list"][:-1] + [w12["sim_list"][-1] + 1])
(tmp / "bad_w_sim.json").write_text(json.dumps(b2))
must_fail(["python3", "wreath_checker.py", str(tmp / "bad_w_sim.json")], "wreath: sim_12 + 1")

b3 = dict(w12, lb_num=float(w12["lb_num"]))
(tmp / "bad_w_flt.json").write_text(json.dumps(b3))
must_fail(["python3", "wreath_checker.py", str(tmp / "bad_w_flt.json")], "wreath: float injection")
PY

echo "ALL TESTS PASSED"
