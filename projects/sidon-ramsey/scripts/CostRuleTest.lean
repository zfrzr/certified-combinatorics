import Stats.SidonRamsey.Rules.SmallNode

/-!
Differential test of the cost rule (`Stats/SidonRamsey/Rules/`) against brute force, on random point sets, weights, list
lengths, limits and point orders. The theorems say that `false` is always right; this test also checks that `true` is, that
is, that the definitions do not answer `true` for lack of a justified step.

Run: `lake exe costruletest [seed] [rounds]`
-/

open Stats.SidonRamsey

/-- Brute force: the class of the least point is chosen among all Sidon subsets. -/
def brute (N : Nat) : Nat → Nat → List Nat → Bool
  | _, U, [] => U == 0
  | 0, _, _ => false
  | f + 1, U, need =>
    match pts N U with
    | [] => false
    | p :: _ => (subs N (pts N U) 0).any fun T => T.testBit p && need.contains (size N T) &&
        brute N f (sdiff U T) (need.erase (size N T))

def sorted (N : Nat) (w : Nat → Nat) (l : List Nat) : List Nat := l.mergeSort fun a b => wsum N w a ≤ wsum N w b

/-- A point order that uses every justified step and otherwise tries both classes, starting from a pseudo-random point. -/
def sel (N seed : Nat) (F A B rA rB : Nat) : Move :=
  let aA := cand N F A rA; let aB := cand N F B rB; let l := pts N F
  let l := l.rotateLeft (seed % (l.length + 1))
  match l.find? (forced N aA aB A B rA rB) with
  | some p => .a p
  | none => match l.find? (forced N aB aA B A rB rA) with
    | some p => .b p
    | none => .both (l.headD 0)

def main (args : List String) : IO UInt32 := do
  let seed := (args[0]?.bind String.toNat?).getD 1
  let rounds := (args[1]?.bind String.toNat?).getD 200
  IO.setRandSeed seed
  let shapes := #[(4, 3, 1, 1), (4, 3, 2, 0), (5, 4, 1, 2), (5, 4, 2, 1), (4, 3, 3, 0), (5, 3, 2, 1), (5, 4, 3, 0), (4, 3, 2, 2)]
  let mut yes := 0; let mut no := 0; let mut bad := 0; let mut mixYes := 0; let mut mixNo := 0
  for r in [0:rounds] do
    let (tA, tB, a, b) := shapes[r % shapes.size]!
    let m := a * tA + b * tB
    let N := m + 1 + (← IO.rand 0 1)
    let ws ← (List.range N).mapM fun _ => IO.rand 0 6
    let w := fun i => ws.getD i 0
    let mut l := (List.range (N - 1)).map (· + 1)
    while l.length > m do l := l.eraseIdx (← IO.rand 0 (l.length - 1))
    let U := ofList l
    let all := subs N (pts N U) 0
    let W := wsum N w U
    let truth := brute N (a + b) U (List.replicate a tA ++ List.replicate b tB)
    if truth then yes := yes + 1 else no := no + 1
    for mode in [0:4] do
      let capA ← IO.rand 0 (W + 1); let capB ← IO.rand 0 (W + 1)
      let mk := fun t c cap => (⟨t, c, 0, cap, sorted N w (all.filter fun S => size N S == t && wsum N w S < cap)⟩ : Grp)
      let s ← IO.rand 0 1000
      -- 0: greedy limits; 1: whole lists; 2: pseudo-random limits (often not sufficient); 3: hand over at once
      let pick : Nat → List Grp → List Nat := fun V gs => match mode with
        | 0 => greedyPick N w V gs
        | 1 => gs.map (·.L.length)
        | 2 => gs.map fun g => (V * 7919 + s + g.t) % (g.L.length + 1)
        | _ => []
      let ans := search N w (smallGen N w (sel N s) 9) pick 9 U [mk tA a capA, mk tB b capB]
      if ans != truth then
        bad := bad + 1; IO.println s!"DIFFERENT: U={l} w={ws} shape={(tA, tB, a, b)} caps={(capA, capB)} mode={mode} brute={truth}"
    -- three sizes (rule for any mix): greedy limits, nodes handed over go to brute force
    let need := #[[6, 5, 2], [6, 4, 3], [5, 4, 3], [6, 5, 1]][r % 4]!
    let m := need.sum
    let N := max (m + 1) (need.headD 0 * 7 - 23) + (← IO.rand 0 1)   -- the longest class barely fits
    let mut q := (List.range (N - 1)).map (· + 1)
    while q.length > m do q := q.eraseIdx (← IO.rand 0 (q.length - 1))
    let ws ← (List.range N).mapM fun _ => IO.rand 0 6
    let w := fun i => ws.getD i 0
    let U := ofList q
    let all := subs N (pts N U) 0
    let gs ← (need.map (·, 1)).mapM fun (t, c) => do
      let cap ← IO.rand 0 (wsum N w U + 1)
      return (⟨t, c, 0, cap, sorted N w (all.filter fun S => size N S == t && wsum N w S < cap)⟩ : Grp)
    let ans := search N w (fun V hs => brute N 9 V (sizes hs)) (greedyPick N w) 9 U gs
    let truth := brute N 9 U need
    if truth then mixYes := mixYes + 1 else mixNo := mixNo + 1
    if ans != truth then bad := bad + 1; IO.println s!"DIFFERENT: U={q} w={ws} need={need} brute={truth}"
  IO.println s!"{rounds} point sets ({yes} with a split, {no} without), 4 choices of limits each; three sizes: {mixYes} with a split, {mixNo} without: {bad} different"
  return if bad == 0 then 0 else 1
