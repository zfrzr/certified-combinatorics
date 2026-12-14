#!/usr/bin/env bash
# Dedicated static-hygiene, unit, ASan+UBSan, Clang, and Python differential fuzz suite for certlib.
set -euo pipefail

DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$DIR/../../.." && pwd)"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "== 1. Static TCB & zero-float hygiene check on scripts/cpp/certlib/*.hpp"
python3 - "$REPO_ROOT/scripts/cpp/certlib" <<'PY'
import pathlib, re, sys

cert_dir = pathlib.Path(sys.argv[1])
headers = sorted(cert_dir.glob("*.hpp"))
assert headers, f"No headers found in {cert_dir}"
bad = re.compile(
    r"(#include\s*<bits/stdc\+\+\.h>|#include\s*<cmath>|#include\s*<cfenv>|#include\s*<cassert>|\bassert\s*\(|\b(float|double)\b)"
)
errs = []
for h in headers:
    for lineno, line in enumerate(h.read_text(encoding="utf-8").splitlines(), 1):
        code = line.split("//", 1)[0]
        if bad.search(code):
            errs.append(f"{h}:{lineno}: {line.strip()}")
if errs:
    print("FAIL static TCB hygiene check:\n" + "\n".join(errs), file=sys.stderr)
    sys.exit(1)
print(f"PASS static hygiene check across {len(headers)} certlib headers")
PY

COMMON_WARN="-std=c++17 -Wall -Wextra -Werror -Wpedantic -I$REPO_ROOT/scripts/cpp"

echo "== 2. Building & running under g++ -O3 -DNDEBUG"
g++ -O3 -DNDEBUG $COMMON_WARN "$DIR/test_certlib.cpp" -o "$TMP_DIR/test_o3"
"$TMP_DIR/test_o3"
g++ -O3 -DNDEBUG $COMMON_WARN "$DIR/fuzz_harness.cpp" -o "$TMP_DIR/fuzz_o3"
python3 "$DIR/fuzz_against_python.py" "$TMP_DIR/fuzz_o3" --ops 120000

echo "== 3. Building & running under g++ -O1 -g -fsanitize=address,undefined"
g++ -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all $COMMON_WARN \
    "$DIR/test_certlib.cpp" -o "$TMP_DIR/test_san"
"$TMP_DIR/test_san"
g++ -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all $COMMON_WARN \
    "$DIR/fuzz_harness.cpp" -o "$TMP_DIR/fuzz_san"
python3 "$DIR/fuzz_against_python.py" "$TMP_DIR/fuzz_san" --ops 30000

if command -v clang++ >/dev/null 2>&1; then
    echo "== 4. Building & running under clang++ -O2 -DNDEBUG"
    clang++ -O2 -DNDEBUG $COMMON_WARN "$DIR/test_certlib.cpp" -o "$TMP_DIR/test_clang"
    "$TMP_DIR/test_clang"
    clang++ -O2 -DNDEBUG $COMMON_WARN "$DIR/fuzz_harness.cpp" -o "$TMP_DIR/fuzz_clang"
    python3 "$DIR/fuzz_against_python.py" "$TMP_DIR/fuzz_clang" --ops 30000
else
    echo "== 4. clang++ not on PATH; skipping optional Clang pass"
fi

echo "ALL CERTLIB TESTS PASSED"
