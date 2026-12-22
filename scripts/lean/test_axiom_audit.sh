#!/usr/bin/env bash
# Checks that AxiomAudit.lean accepts the standard axioms and rejects everything else.
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/Stats"

# audit BODY: compile BODY as module Stats.T and audit it
audit() {
  printf 'module\n\npublic section\n\n%s\n' "$1" > "$tmp/Stats/T.lean"
  printf 'module\n\nimport Stats.T\n' > "$tmp/Axioms.lean"
  rm -f "$tmp"/Stats/T.*olean*
  lean --root="$tmp" -o "$tmp/Stats/T.olean" -i "$tmp/Stats/T.ilean" "$tmp/Stats/T.lean" > "$tmp/out" 2>&1 ||
    { echo "FAIL: test module does not compile"; cat "$tmp/out"; exit 1; }
  LEAN_PATH="$tmp" lean --run scripts/lean/AxiomAudit.lean "$tmp/Axioms.lean" > "$tmp/out" 2>&1
}
accepts() { audit "$2" || { echo "FAIL: rejected $1"; cat "$tmp/out"; exit 1; }; echo "ok  accepted $1"; }
rejects() {  # NAME AXIOM BODY
  if audit "$3"; then echo "FAIL: accepted $1"; exit 1; fi
  grep -q "forbidden axiom .*$2" "$tmp/out" || { echo "FAIL: wrong error for $1"; cat "$tmp/out"; exit 1; }
  echo "ok  rejected $1"
}

accepts "the standard axioms" 'theorem t (p : Prop) : p ∨ ¬p := Classical.em p'
rejects "native_decide" native_decide 'theorem t : 2 ^ 10 = 1024 := by native_decide'
rejects "native_decide in a private lemma" native_decide \
  'private theorem u : 2 ^ 10 = 1024 := by native_decide
theorem t : 2 ^ 10 = 1024 := u'
rejects "sorry" sorryAx 'theorem t : 1 = 2 := sorry'
rejects "an unused axiom" cheat 'axiom cheat : False'
