module

import Lean

/-!
# Strict axiom audit

`lake env lean --run scripts/lean/AxiomAudit.lean projects/<project>/Axioms.lean`

Checks every declaration, private ones included, of every `Stats` module that the given file
imports directly or indirectly. It follows the full proof terms and fails if anything depends
on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, or if a `Stats` module
declares an axiom at all.
-/

open Lean

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Every constant `n` refers to, in its type, its value, or its constructors. -/
def references (ci : ConstantInfo) : Array Name :=
  let used := ci.getUsedConstantsAsSet.toArray
  if let .inductInfo i := ci then used ++ i.ctors else used

public def main (args : List String) : IO UInt32 := do
  let [file] := args | throw <| .userError "usage: AxiomAudit.lean AXIOMS_FILE"
  initSearchPath (← findSysroot)
  let (imports, _) ← Elab.parseImports (← IO.FS.readFile file) file
  let imports := imports.map ({ · with importAll := true })
  -- `.private` loads proofs, which modules do not export
  let env ← importModules imports {} (level := .private)
  let ours := env.header.moduleNames.zip env.header.moduleData
    |>.filter (·.1.getRoot == `Stats)
  let roots := ours.flatMap (·.2.constNames)
  if roots.isEmpty then throw <| .userError s!"{file} imports no Stats declarations"
  let mut seen : NameSet := {}
  let mut todo := roots.map fun n => (n, n)
  let mut bad : Array (Name × Name) := #[]
  let mut axioms : NameSet := {}
  while h : todo.size > 0 do
    let (n, user) := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| .userError s!"{user} refers to {n}, which was not loaded"
    if ci matches .axiomInfo _ then
      axioms := axioms.insert n
      unless allowed.contains n do bad := bad.push (n, user)
    for m in references ci do
      unless seen.contains m do todo := todo.push (m, n)
  for (ax, user) in bad do
    IO.eprintln s!"forbidden axiom {ax}, reached from {user}"
  IO.println s!"{file}: {ours.size} modules, {roots.size} declarations, axioms {axioms.toList}"
  return if bad.isEmpty then 0 else 1
