module

public import Stats.Permutations.Pattern1324.DominoInjection

/-!
# Weighted Lookahead Shuffle-Automaton Transfer Theorem for `Av(1324)`

This module formalizes in pure Lean 4.36.0 core (`Init`/`Std` only, zero Mathlib, zero `sorry`,
zero `native_decide`) the unified weighted lookahead-$k$ shuffle-automaton upper-bound engine
covering both:
- **Track 1 (`maxLv = 1`)**: 4-letter (`{B0, BI, R0, RI}`) lookahead-$k$ shuffle automata with free
  rational parameters `(x, y) = (px / qx, py / qy)` (`y1 = y2 = y`).
- **Track 2 (`maxLv = 2`)**: 6-letter (`{B0, B1, B2, R0, R1, R2}`) Budgeted-Extrema lookahead-$k$
  shuffle automata with rational parameters `(x, y1, y2) = (px / qx, py1 / qy1, py2 / qy2)`,
  `12`-free Blue windows, `21`-free Red windows, and dead-history canonicalization (supporting
  pullback potentials from Moore bisimulation quotients).

Main kernel-verified result (`ShuffleCert1324.weighted_countAv1324_bound`):
Whenever `checkShuffleCert cert = true`, for **every** `n : Nat`,
`cert.minKap * (cert.lamDen * cert.qx * cert.qy1 * cert.qy2) ^ n * countAv1324 n ≤`
`cert.maxKap * cert.lamNum ^ n *`
`  listSum1324 ((allDominoes n).map fun d =>`
`    scaledDominoWeightM2 cert.px cert.qx cert.py1 cert.qy1 cert.py2 cert.qy2 n d.1 d.2)`.
-/

@[expose] public section

namespace Stats.Permutations

attribute [-simp] List.getD_eq_getElem?_getD

local macro "by_contra " h:ident : tactic =>
  `(tactic| refine Classical.byContradiction fun $h => ?_)

/-! ### 1. `O(log N)` Binary Trie (`BIdx1324`, `PTree1324`) for Fast Kernel Certificate Lookup -/

/-- Binary path index into a `PTree1324`. -/
inductive BIdx1324 where
  | here : BIdx1324
  | b0 : BIdx1324 → BIdx1324
  | b1 : BIdx1324 → BIdx1324
  deriving DecidableEq, Repr

/-- Prefix binary tree storing certificate states for `O(log N)` lookup under `decide +kernel`. -/
inductive PTree1324 (α : Type) where
  | empty : PTree1324 α
  | node : α → PTree1324 α → PTree1324 α → PTree1324 α
  deriving DecidableEq, Repr

/-- `O(log N)` lookup in a `PTree1324`. -/
def PTree1324.get {α : Type} : PTree1324 α → BIdx1324 → Option α
  | PTree1324.empty, _ => none
  | PTree1324.node v _ _, BIdx1324.here => some v
  | PTree1324.node _ l _, BIdx1324.b0 p => l.get p
  | PTree1324.node _ _ r, BIdx1324.b1 p => r.get p

/-- Universal boolean quantifier over all nodes of a `PTree1324`. -/
def PTree1324.all {α : Type} (pred : α → Bool) : PTree1324 α → Bool
  | PTree1324.empty => true
  | PTree1324.node v l r => pred v && l.all pred && r.all pred

theorem PTree1324.all_get {α : Type} {pred : α → Bool} :
    ∀ {tr : PTree1324 α} {idx : BIdx1324} {v : α},
      tr.all pred = true → tr.get idx = some v → pred v = true
  | PTree1324.empty, _, _, _, hg => by simp [PTree1324.get] at hg
  | PTree1324.node v _ _, BIdx1324.here, _, hall, hg => by
    simp only [PTree1324.get, Option.some.injEq] at hg; subst hg
    simp only [PTree1324.all, Bool.and_eq_true] at hall
    exact hall.1.1
  | PTree1324.node _ l _, BIdx1324.b0 p, _, hall, hg => by
    simp only [PTree1324.all, Bool.and_eq_true] at hall
    exact PTree1324.all_get hall.1.2 hg
  | PTree1324.node _ _ r, BIdx1324.b1 p, _, hall, hg => by
    simp only [PTree1324.all, Bool.and_eq_true] at hall
    exact PTree1324.all_get hall.2 hg

/-! ### 2. Exact Domino Internal-Point and Internal-Run Statistics (`i`, `r1`, `r2`) -/

/-- Level `0, 1, 2` of an `M = 2` decorated letter (`0` = extremal, `1` = budget 1, `2` = budget ≥ 2). -/
def decorLevelM2 : DecorM2 → Nat
  | DecorM2.B0 | DecorM2.R0 => 0
  | DecorM2.B1 | DecorM2.R1 => 1
  | DecorM2.B2 | DecorM2.R2 => 2

/-- Coarsen level `lv ∈ {0, 1, 2}` to `{0, ..., maxLv}` (`maxLv = 1` maps `≥ 2 ↦ 1`; `maxLv = 2` is identity). -/
def collapseLevel (maxLv lv : Nat) : Nat :=
  if maxLv == 1 && decide (2 ≤ lv) then 1 else lv

/-- Exact combinatorial `(numInternal, numRuns1Only, numRunsWith2)` accumulator on a level list `lvs`,
where `openSt = 0` means not currently inside an internal run, `openSt = 1` means inside an open
internal run that so far contains only `1`s, and `openSt = 2` means inside an open internal run
that already contains at least one `2`. -/
def levelTapeStatsAux : Nat → List Nat → Nat × Nat × Nat
  | 0, [] => (0, 0, 0)
  | 1, [] => (0, 1, 0)
  | _, [] => (0, 0, 1)
  | st, lv :: lvs =>
    if lv == 0 then
      let res := levelTapeStatsAux 0 lvs
      if st == 0 then res
      else if st == 1 then (res.1, res.2.1 + 1, res.2.2)
      else (res.1, res.2.1, res.2.2 + 1)
    else if lv == 1 then
      let st' := if st == 2 then 2 else 1
      let res := levelTapeStatsAux st' lvs
      (res.1 + 1, res.2.1, res.2.2)
    else
      let res := levelTapeStatsAux 2 lvs
      (res.1 + 1, res.2.1, res.2.2)

/-- `(numInternal, numRuns1Only, numRunsWith2)` of a decorated tape `w : List DecorM2`. -/
def tapeStatsM2 (w : List DecorM2) : Nat × Nat × Nat :=
  levelTapeStatsAux 0 (w.map decorLevelM2)

/-- Total `(numInternal, numRuns1Only, numRunsWith2)` of a domino `(nRed, q)` of size `n`
across its upper Blue tape `u(δ)` and lower Red tape `ℓ(δ)`. -/
def dominoStatsM2 (n nRed : Nat) (q : List Nat) : Nat × Nat × Nat :=
  let su := tapeStatsM2 (dominoBlueTapeM2 n nRed q)
  let sl := tapeStatsM2 (dominoRedTapeM2 nRed q)
  (su.1 + sl.1, su.2.1 + sl.2.1, su.2.2 + sl.2.2)

private theorem levelTapeStatsAux_bounds :
    ∀ (lvs : List Nat) (st : Nat),
      (levelTapeStatsAux st lvs).1 ≤ lvs.length ∧
      (levelTapeStatsAux st lvs).2.1 + (levelTapeStatsAux st lvs).2.2 ≤
        (levelTapeStatsAux st lvs).1 + (if st == 0 then 0 else 1)
  | [], 0 => by simp [levelTapeStatsAux]
  | [], 1 => by simp [levelTapeStatsAux]
  | [], _ + 2 => by simp [levelTapeStatsAux]
  | lv :: lvs, st => by
    simp only [levelTapeStatsAux, List.length_cons]
    by_cases h0 : lv == 0
    · simp only [h0, ↓reduceIte]
      have ih := levelTapeStatsAux_bounds lvs 0
      simp only [beq_self_eq_true, ↓reduceIte] at ih
      by_cases hs0 : st == 0
      · simp only [hs0, ↓reduceIte]; omega
      · simp only [hs0, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : st == 1 <;> simp only [hs1, Bool.false_eq_true, ↓reduceIte] <;> omega
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : lv == 1
      · simp only [h1, ↓reduceIte]
        have ih := levelTapeStatsAux_bounds lvs (if st == 2 then 2 else 1)
        have hne : ((if st == 2 then 2 else 1) == 0) = false := by
          by_cases hs2 : st == 2 <;> simp [hs2]
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at ih
        by_cases hs0 : st == 0 <;> simp only [hs0, Bool.false_eq_true, ↓reduceIte] <;> omega
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        have ih := levelTapeStatsAux_bounds lvs 2
        have hne : (2 == 0) = false := rfl
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at ih
        by_cases hs0 : st == 0 <;> simp only [hs0, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem dominoStatsM2_bounds {n nRed : Nat} (q : List Nat) (hle : nRed ≤ n) :
    let s := dominoStatsM2 n nRed q
    s.1 ≤ n ∧ s.2.1 + s.2.2 ≤ s.1 ∧ s.2.1 ≤ n ∧ s.2.2 ≤ n := by
  dsimp only [dominoStatsM2, tapeStatsM2]
  have hu := levelTapeStatsAux_bounds ((dominoBlueTapeM2 n nRed q).map decorLevelM2) 0
  have hl := levelTapeStatsAux_bounds ((dominoRedTapeM2 nRed q).map decorLevelM2) 0
  simp only [beq_self_eq_true, ↓reduceIte] at hu hl
  have hlu : ((dominoBlueTapeM2 n nRed q).map decorLevelM2).length = n - nRed := by
    simp [dominoBlueTapeM2]
  have hll : ((dominoRedTapeM2 nRed q).map decorLevelM2).length = nRed := by
    simp [dominoRedTapeM2]
  omega

/-- Exact cleared-denominator integer domino weight `(qx * qy1 * qy2)^n * x^i * y1^r1 * y2^r2`
for rational parameters `x = px / qx`, `y1 = py1 / qy1`, `y2 = py2 / qy2`. -/
def scaledDominoWeightM2 (px qx py1 qy1 py2 qy2 n nRed : Nat) (q : List Nat) : Nat :=
  let s := dominoStatsM2 n nRed q
  px ^ s.1 * qx ^ (n - s.1) *
  py1 ^ s.2.1 * qy1 ^ (n - s.2.1) *
  py2 ^ s.2.2 * qy2 ^ (n - s.2.2)

/-- Coarsening invariance for Track 1 (`maxLv = 1`, `y1 = y2 = y`): collapsing level `2 ↦ 1`
preserves `i` and sends `(r1, r2) ↦ (r1 + r2, 0)`. -/
theorem levelTapeStatsAux_collapse1 :
    ∀ (lvs : List Nat) (st : Nat),
      (levelTapeStatsAux (if st == 0 then 0 else 1) (lvs.map (collapseLevel 1))).1 =
        (levelTapeStatsAux st lvs).1 ∧
      (levelTapeStatsAux (if st == 0 then 0 else 1) (lvs.map (collapseLevel 1))).2.1 =
        (levelTapeStatsAux st lvs).2.1 + (levelTapeStatsAux st lvs).2.2 ∧
      (levelTapeStatsAux (if st == 0 then 0 else 1) (lvs.map (collapseLevel 1))).2.2 = 0
  | [], 0 => by simp [levelTapeStatsAux]
  | [], 1 => by simp [levelTapeStatsAux]
  | [], _ + 2 => by simp [levelTapeStatsAux]
  | lv :: lvs, st => by
    simp only [List.map_cons]
    by_cases h0 : lv == 0
    · have hlv : lv = 0 := eq_of_beq h0; subst hlv
      have ih := levelTapeStatsAux_collapse1 lvs 0
      simp only [beq_self_eq_true, ↓reduceIte] at ih
      have hcol : collapseLevel 1 0 = 0 := rfl
      rw [hcol]
      by_cases hs0 : st == 0
      · have hst : st = 0 := eq_of_beq hs0; subst hst
        simpa [levelTapeStatsAux] using ih
      · simp only [hs0, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : st == 1
        · have hst : st = 1 := eq_of_beq hs1; subst hst
          simp only [levelTapeStatsAux, beq_self_eq_true, ↓reduceIte,
            show (1 == 0) = false by rfl, Bool.false_eq_true]
          omega
        · simp only [levelTapeStatsAux, beq_self_eq_true, ↓reduceIte,
            hs0, hs1, show (1 == 0) = false by rfl, Bool.false_eq_true]
          omega
    · by_cases h1 : lv == 1
      · have hlv : lv = 1 := eq_of_beq h1; subst hlv
        have ih := levelTapeStatsAux_collapse1 lvs (if st == 2 then 2 else 1)
        have hst1 : (if (if st == 2 then 2 else 1) == 0 then 0 else 1) = 1 := by
          by_cases hs2 : st == 2 <;> simp [hs2]
        rw [hst1] at ih
        have hcol : collapseLevel 1 1 = 1 := rfl
        rw [hcol]
        by_cases hs0 : st == 0
        · have hst : st = 0 := eq_of_beq hs0; subst hst
          simp only [beq_self_eq_true, ↓reduceIte, levelTapeStatsAux,
            show (1 == 0) = false by rfl, show (0 == 2) = false by rfl,
            Bool.false_eq_true] at ih ⊢
          omega
        · simp only [hs0, Bool.false_eq_true, ↓reduceIte, levelTapeStatsAux,
            show (1 == 0) = false by rfl, beq_self_eq_true, show (1 == 2) = false by rfl]
          omega
      · have hlv2 : 2 ≤ lv := by
          have hne0 : lv ≠ 0 := fun e => h0 (beq_iff_eq.mpr e)
          have hne1 : lv ≠ 1 := fun e => h1 (beq_iff_eq.mpr e)
          omega
        have ih := levelTapeStatsAux_collapse1 lvs 2
        have h20 : (2 == 0) = false := rfl
        simp only [h20, Bool.false_eq_true, ↓reduceIte] at ih
        have hcol : collapseLevel 1 lv = 1 := by
          unfold collapseLevel; simp [hlv2]
        rw [hcol]
        by_cases hs0 : st == 0
        · simp only [hs0, ↓reduceIte, levelTapeStatsAux, h0, h1,
            show (1 == 0) = false by rfl, beq_self_eq_true, show (0 == 2) = false by rfl,
            Bool.false_eq_true]
          omega
        · simp only [hs0, Bool.false_eq_true, ↓reduceIte, levelTapeStatsAux, h0, h1,
            show (1 == 0) = false by rfl, beq_self_eq_true, show (1 == 2) = false by rfl]
          omega

/-! ### 3. Dead-History Canonicalized Lookahead-$k$ Automaton and Step Weights -/

/-- Dead-history canonicalized lookahead-$k$ shuffle automaton state. -/
structure RawShuffleState where
  s1   : Nat
  s2   : Nat
  bp   : Nat
  rp   : Nat
  uWin : List Nat
  lWin : List Nat
  deriving DecidableEq, Repr

/-- Canonicalize dead history `(bp, rp)` and threat `(s1, s2)` (for `maxLv = 1`):
- If next Blue letter is `0`, `bp` is irrelevant -> `0`; if next Blue letter is `1` and `bp == 2`,
  merge `bp := 1` (valid whenever `y_{21} = y_2`, since continuing `B2 ... B1` charges `x` just like `B1 ... B1`).
- If next Red letter is `0`, `rp` is irrelevant -> `0`.
- If `maxLv == 1`, threat states `s1 ≥ 1` are equivalent -> `(if s1 == 0 then 0 else 2, 2)`. -/
def canonShuffleState (maxLv s1 s2 bp rp : Nat) (uWin lWin : List Nat) : RawShuffleState :=
  let u1 := uWin.headD 0
  let l1 := lWin.headD 0
  let bp' := if u1 == 0 then 0 else if u1 == 1 && bp == 2 then 1 else bp
  let rp' := if l1 == 0 then 0 else rp
  let s1' := if maxLv == 1 then (if s1 == 0 then 0 else 2) else s1
  let s2' := if maxLv == 1 then 2 else s2
  { s1 := s1', s2 := s2', bp := bp', rp := rp', uWin := uWin, lWin := lWin }

/-- Blue step weight type `0..4` when consuming `u1` after `bp`. -/
def blueWtType (bp u1 : Nat) : Nat :=
  if u1 == 0 then 0
  else if u1 == 1 then (if bp == 0 then 3 else 1)
  else (if bp == 0 then 4 else 2)

/-- Whether consuming Red letter `l1` is permitted from threat `s1` at level cap `maxLv`. -/
def redAllowed (maxLv s1 l1 : Nat) : Bool :=
  if l1 == 0 then true
  else if l1 == 1 then decide (1 ≤ s1)
  else decide (maxLv == 2 ∧ 2 ≤ s1)

/-- Red step weight type `0..5` when consuming `l1` after `rp`. -/
def redWtType (rp l1 : Nat) : Nat :=
  if l1 == 0 then 0
  else if l1 == 1 then (if rp == 0 then 3 else 1)
  else (if rp == 0 then 4 else if rp == 1 then 5 else 2)

/-- Common cleared denominator `Dw = px * py1 * qy1 * py2` of the 6 inverse step multipliers. -/
def commonWtDen (px py1 qy1 py2 : Nat) : Nat :=
  px * py1 * qy1 * py2

/-- Cleared numerator `Dw * (1 / w_step)` for weight type `wt ∈ {0..5}`:
- `0`: `1`                       -> `px * py1 * qy1 * py2`
- `1`: `qx / px`                 -> `qx * py1 * qy1 * py2`
- `2`: `qx / px`                 -> `qx * py1 * qy1 * py2`
- `3`: `(qx * qy1) / (px * py1)` -> `qx * qy1 * qy1 * py2`
- `4`: `(qx * qy2) / (px * py2)` -> `qx * py1 * qy1 * qy2`
- `5`: `(qx * py1 * qy2) / (px * qy1 * py2)` -> `qx * py1 * py1 * qy2`. -/
def wtScaledNum (px qx py1 qy1 py2 qy2 wt : Nat) : Nat :=
  match wt with
  | 0 => px * py1 * qy1 * py2
  | 1 => qx * py1 * qy1 * py2
  | 2 => qx * py1 * qy1 * py2
  | 3 => qx * qy1 * qy1 * py2
  | 4 => qx * py1 * qy1 * qy2
  | _ => qx * py1 * py1 * qy2

/-- Step numerator `num(w_step)` and denominator `den(w_step)` so that
`wtScaledNum wt * num(w_step) = commonWtDen * den(w_step)`. -/
def stepDomNum (px py1 qy1 py2 wt : Nat) : Nat :=
  match wt with
  | 0 => 1
  | 1 => px
  | 2 => px
  | 3 => px * py1
  | 4 => px * py2
  | _ => px * qy1 * py2

def stepDomDen (qx py1 qy1 qy2 wt : Nat) : Nat :=
  match wt with
  | 0 => 1
  | 1 => qx
  | 2 => qx
  | 3 => qx * qy1
  | 4 => qx * qy2
  | _ => qx * py1 * qy2

theorem wtScaledNum_mul_stepDomNum (px qx py1 qy1 py2 qy2 wt : Nat) :
    wtScaledNum px qx py1 qy1 py2 qy2 wt * stepDomNum px py1 qy1 py2 wt =
      commonWtDen px py1 qy1 py2 * stepDomDen qx py1 qy1 qy2 wt := by
  unfold wtScaledNum stepDomNum commonWtDen stepDomDen
  cases wt with
  | zero => simp
  | succ w1 =>
    cases w1 with
    | zero => simp only [Nat.mul_left_comm, Nat.mul_comm]
    | succ w2 =>
      cases w2 with
      | zero => simp only [Nat.mul_left_comm, Nat.mul_comm]
      | succ w3 =>
        cases w3 with
        | zero => simp only [Nat.mul_left_comm, Nat.mul_comm]
        | succ w4 =>
          cases w4 with
          | zero => simp only [Nat.mul_left_comm, Nat.mul_comm]
          | succ _ => simp only [Nat.mul_left_comm, Nat.mul_comm]

/-- Next threat state `(bs1, bs2)` after consuming Blue level `u1 ∈ {0, 1, 2}`. -/
def blueStepThreat (s1 s2 u1 : Nat) : Nat × Nat :=
  let _ := s1
  if u1 == 0 then (s2, 2)
  else if u1 == 1 then (0, s2)
  else (0, 0)

/-- Next threat state `(rs1, rs2)` after consuming Red level `l1 ∈ {0, 1, 2}`. -/
def redStepThreat (s1 s2 l1 : Nat) : Nat × Nat :=
  if l1 == 0 then (min 2 (s1 + 1), min 2 (s2 + 1))
  else (s1, s2)

/-- Allowed alphabet `[0, 1]` (if `maxLv == 1`) or `[0, 1, 2]` (if `maxLv == 2`). -/
def levelAlphabet (maxLv : Nat) : List Nat :=
  if maxLv == 1 then [0, 1] else [0, 1, 2]

/-- Deterministic list of next canonicalized states upon consuming `uWin.headD 0` from the Blue tape,
ranging over all allowed incoming Blue letters `un ∈ levelAlphabet maxLv` with `¬(uk == 1 && un == 2)`. -/
def blueNextStates (maxLv : Nat) (st : RawShuffleState) : List RawShuffleState :=
  let u1 := st.uWin.headD 0
  let uk := st.uWin.getLastD 0
  let (bs1, bs2) := blueStepThreat st.s1 st.s2 u1
  let uTail := st.uWin.drop 1
  ((levelAlphabet maxLv).filter fun un => !(uk == 1 && un == 2)).map fun un =>
    canonShuffleState maxLv bs1 bs2 u1 st.rp (uTail ++ [un]) st.lWin

/-- Deterministic list of next canonicalized states upon consuming `lWin.headD 0` from the Red tape,
ranging over all allowed incoming Red letters `ln ∈ levelAlphabet maxLv` with `¬(lk == 2 && ln == 1)`. -/
def redNextStates (maxLv : Nat) (st : RawShuffleState) : List RawShuffleState :=
  let l1 := st.lWin.headD 0
  let lk := st.lWin.getLastD 0
  let (rs1, rs2) := redStepThreat st.s1 st.s2 l1
  let lTail := st.lWin.drop 1
  ((levelAlphabet maxLv).filter fun ln => !(lk == 2 && ln == 1)).map fun ln =>
    canonShuffleState maxLv rs1 rs2 st.bp l1 st.uWin (lTail ++ [ln])

/-! ### 4. Certificate Structure (`ShuffleCert1324`) and Boolean Kernel Verifier -/

/-- A single node in `ShuffleCert1324`: canonicalized raw state, positive integer potential `kap`,
and witnessed `BIdx1324` target lists aligned one-to-one with `blueNextStates` and `redNextStates`. -/
structure ShuffleNode1324 where
  st    : RawShuffleState
  kap   : Nat
  bIdxs : List BIdx1324
  rIdxs : List BIdx1324
  deriving DecidableEq, Repr

/-- Complete lookahead-$k$ weighted shuffle-automaton certificate. -/
structure ShuffleCert1324 where
  maxLv    : Nat
  k        : Nat
  px       : Nat
  qx       : Nat
  py1      : Nat
  qy1      : Nat
  py2      : Nat
  qy2      : Nat
  lamNum   : Nat
  lamDen   : Nat
  minKap   : Nat
  maxKap   : Nat
  initList : List (List Nat × List Nat × BIdx1324)
  tree     : PTree1324 ShuffleNode1324
  deriving DecidableEq, Repr

/-- Verify that `idxs` matches `reqStates` one-to-one in `tree`, returning the maximum `kap` among them. -/
def checkChildrenMaxKap (tree : PTree1324 ShuffleNode1324) :
    List RawShuffleState → List BIdx1324 → Option Nat
  | [], [] => some 0
  | req :: reqs, idx :: idxs =>
    match tree.get idx with
    | none => none
    | some child =>
      if child.st == req then
        match checkChildrenMaxKap tree reqs idxs with
        | none => none
        | some mRest => some (max child.kap mRest)
      else none
  | _, _ => none

/-- Boolean check on a single `ShuffleNode1324`: bounds `minKap ≤ kap ≤ maxKap`, full Blue/Red
transition closure, and exact integer Collatz–Wielandt inequality `(T kap)(st) ≤ (lamNum / lamDen) * kap(st)`. -/
def checkShuffleNode (maxLv k px qx py1 qy1 py2 qy2 lamNum lamDen minKap maxKap : Nat)
    (tree : PTree1324 ShuffleNode1324) (nd : ShuffleNode1324) : Bool :=
  decide (minKap ≤ nd.kap ∧ nd.kap ≤ maxKap ∧ nd.st.uWin.length = k ∧ nd.st.lWin.length = k) &&
  match checkChildrenMaxKap tree (blueNextStates maxLv nd.st) nd.bIdxs with
  | none => false
  | some bMax =>
    let bTerm := wtScaledNum px qx py1 qy1 py2 qy2 (blueWtType nd.st.bp (nd.st.uWin.headD 0)) * bMax
    let l1 := nd.st.lWin.headD 0
    let rOpt : Option Nat :=
      if redAllowed maxLv nd.st.s1 l1 then
        match checkChildrenMaxKap tree (redNextStates maxLv nd.st) nd.rIdxs with
        | none => none
        | some rMax =>
          some (wtScaledNum px qx py1 qy1 py2 qy2 (redWtType nd.st.rp l1) * rMax)
      else some 0
    match rOpt with
    | none => false
    | some rTerm =>
      let dw := commonWtDen px py1 qy1 py2
      decide (lamDen * (bTerm + rTerm) ≤ lamNum * dw * nd.kap)

/-- Enumerate all `12`-free windows of length `k` over `levelAlphabet maxLv`. -/
def allValidBlueWindows (maxLv : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => (levelAlphabet maxLv).map (fun x => [x])
  | m + 2 =>
    (allValidBlueWindows maxLv (m + 1)).flatMap fun w =>
      let last := w.getLastD 0
      ((levelAlphabet maxLv).filter fun un => !(last == 1 && un == 2)).map fun un => w ++ [un]

/-- Enumerate all `21`-free windows of length `k` over `levelAlphabet maxLv`. -/
def allValidRedWindows (maxLv : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => (levelAlphabet maxLv).map (fun x => [x])
  | m + 2 =>
    (allValidRedWindows maxLv (m + 1)).flatMap fun w =>
      let last := w.getLastD 0
      ((levelAlphabet maxLv).filter fun ln => !(last == 2 && ln == 1)).map fun ln => w ++ [ln]

/-- Check that every initial window pair `(uw, lw)` (`uw ∈ allValidBlueWindows`, `lw ∈ allValidRedWindows`)
is witnessed in `initList` at a valid node of `tree` with state `canonShuffleState maxLv 2 2 0 0 uw lw`. -/
def checkInitPairs (maxLv : Nat) (tree : PTree1324 ShuffleNode1324) :
    List (List Nat × List Nat) → List (List Nat × List Nat × BIdx1324) → Bool
  | [], [] => true
  | (uw, lw) :: reqs, (uw', lw', idx) :: wits =>
    (uw == uw') && (lw == lw') &&
    (match tree.get idx with
     | none => false
     | some nd => nd.st == canonShuffleState maxLv 2 2 0 0 uw lw) &&
    checkInitPairs maxLv tree reqs wits
  | _, _ => false

/-- Complete executable boolean verifier for `ShuffleCert1324`. -/
def checkShuffleCert (c : ShuffleCert1324) : Bool :=
  decide ((c.maxLv = 1 ∨ c.maxLv = 2) ∧ 1 ≤ c.k ∧
          0 < c.px ∧ 0 < c.qx ∧ 0 < c.py1 ∧ 0 < c.qy1 ∧ 0 < c.py2 ∧ 0 < c.qy2 ∧
          (c.maxLv = 1 → c.py1 = c.py2 ∧ c.qy1 = c.qy2) ∧
          0 < c.lamNum ∧ 0 < c.lamDen ∧ 0 < c.minKap ∧ c.minKap ≤ c.maxKap) &&
  let allPairs := (allValidBlueWindows c.maxLv c.k).flatMap fun uw =>
    (allValidRedWindows c.maxLv c.k).map fun lw => (uw, lw)
  checkInitPairs c.maxLv c.tree allPairs c.initList &&
  c.tree.all (checkShuffleNode c.maxLv c.k c.px c.qx c.py1 c.qy1 c.py2 c.qy2
    c.lamNum c.lamDen c.minKap c.maxKap c.tree)

/-! ### 5. Soundness of `ShuffleCert1324`: The Weighted Shuffle-Automaton Transfer Theorem -/

/-- `no12Level us` checks that `1` is never immediately followed by `2` in `us : List Nat`. -/
def no12Level : List Nat → Bool
  | [] | [_] => true
  | 1 :: 2 :: _ => false
  | _ :: y :: rest => no12Level (y :: rest)

/-- `no21Level ls` checks that `2` is never immediately followed by `1` in `ls : List Nat`. -/
def no21Level : List Nat → Bool
  | [] | [_] => true
  | 2 :: 1 :: _ => false
  | _ :: y :: rest => no21Level (y :: rest)

/-- Length-`k` zero-padded lookahead window of a level list `xs`. -/
def padWindow (k : Nat) (xs : List Nat) : List Nat :=
  (xs ++ List.replicate k 0).take k

/-- Left-to-right step numerator product along a Blue level list `us` from history `bp`. -/
def blueProdNum (px py1 qy1 py2 : Nat) : Nat → List Nat → Nat
  | _, [] => 1
  | bp, u1 :: us =>
    let bp0 := if u1 == 0 then 0 else if u1 == 1 && bp == 2 then 1 else bp
    stepDomNum px py1 qy1 py2 (blueWtType bp0 u1) * blueProdNum px py1 qy1 py2 u1 us

/-- Left-to-right step denominator product along a Blue level list `us` from history `bp`. -/
def blueProdDen (qx py1 qy1 qy2 : Nat) : Nat → List Nat → Nat
  | _, [] => 1
  | bp, u1 :: us =>
    let bp0 := if u1 == 0 then 0 else if u1 == 1 && bp == 2 then 1 else bp
    stepDomDen qx py1 qy1 qy2 (blueWtType bp0 u1) * blueProdDen qx py1 qy1 qy2 u1 us

/-- Left-to-right step numerator product along a Red level list `ls` from history `rp`. -/
def redProdNum (px py1 qy1 py2 : Nat) : Nat → List Nat → Nat
  | _, [] => 1
  | rp, l1 :: ls =>
    let rp0 := if l1 == 0 then 0 else rp
    stepDomNum px py1 qy1 py2 (redWtType rp0 l1) * redProdNum px py1 qy1 py2 l1 ls

/-- Left-to-right step denominator product along a Red level list `ls` from history `rp`. -/
def redProdDen (qx py1 qy1 qy2 : Nat) : Nat → List Nat → Nat
  | _, [] => 1
  | rp, l1 :: ls =>
    let rp0 := if l1 == 0 then 0 else rp
    stepDomDen qx py1 qy1 qy2 (redWtType rp0 l1) * redProdDen qx py1 qy1 qy2 l1 ls

private theorem stepDomNum_pos {px py1 qy1 py2 : Nat}
    (hpx : 0 < px) (hpy1 : 0 < py1) (hqy1 : 0 < qy1) (hpy2 : 0 < py2) (wt : Nat) :
    0 < stepDomNum px py1 qy1 py2 wt := by
  cases wt with
  | zero => simp [stepDomNum]
  | succ w1 =>
    cases w1 with
    | zero => simpa [stepDomNum] using hpx
    | succ w2 =>
      cases w2 with
      | zero => simpa [stepDomNum] using hpx
      | succ w3 =>
        cases w3 with
        | zero => simpa [stepDomNum] using Nat.mul_pos hpx hpy1
        | succ w4 =>
          cases w4 with
          | zero => simpa [stepDomNum] using Nat.mul_pos hpx hpy2
          | succ _ => simpa [stepDomNum] using Nat.mul_pos (Nat.mul_pos hpx hqy1) hpy2

private theorem blueProdNum_pos {px py1 qy1 py2 : Nat}
    (hpx : 0 < px) (hpy1 : 0 < py1) (hqy1 : 0 < qy1) (hpy2 : 0 < py2) :
    ∀ (us : List Nat) (bp : Nat), 0 < blueProdNum px py1 qy1 py2 bp us
  | [], _ => by simp [blueProdNum]
  | u1 :: us, bp =>
    Nat.mul_pos (stepDomNum_pos hpx hpy1 hqy1 hpy2 _) (blueProdNum_pos hpx hpy1 hqy1 hpy2 us u1)

private theorem redProdNum_pos {px py1 qy1 py2 : Nat}
    (hpx : 0 < px) (hpy1 : 0 < py1) (hqy1 : 0 < qy1) (hpy2 : 0 < py2) :
    ∀ (ls : List Nat) (rp : Nat), 0 < redProdNum px py1 qy1 py2 rp ls
  | [], _ => by simp [redProdNum]
  | l1 :: ls, rp =>
    Nat.mul_pos (stepDomNum_pos hpx hpy1 hqy1 hpy2 _) (redProdNum_pos hpx hpy1 hqy1 hpy2 ls l1)

/-- Exact identity between `blueProdNum`/`blueProdDen` and `levelTapeStatsAux` on any `12`-free
Blue level list `us` with entries `≤ 2`! -/
private theorem blueProd_eq_stats (px qx py1 qy1 py2 qy2 : Nat) :
    ∀ (us : List Nat) (openSt bp : Nat),
      (∀ x ∈ us, x ≤ 2) →
      no12Level us = true →
      ((openSt = 0 ∧ bp = 0) ∨
       (openSt = 1 ∧ bp = 1 ∧ us.headD 0 ≠ 2) ∨
       (openSt = 2 ∧ bp = 2) ∨
       (openSt = 2 ∧ bp = 1 ∧ us.headD 0 ≠ 2)) →
      let bankNum := if openSt == 0 then 1 else if openSt == 1 then py1 else py2
      let bankDen := if openSt == 0 then 1 else if openSt == 1 then qy1 else qy2
      let s := levelTapeStatsAux openSt us
      bankNum * blueProdNum px py1 qy1 py2 bp us = px ^ s.1 * py1 ^ s.2.1 * py2 ^ s.2.2 ∧
      bankDen * blueProdDen qx py1 qy1 qy2 bp us = qx ^ s.1 * qy1 ^ s.2.1 * qy2 ^ s.2.2
  | [], openSt, bp, _, _, hinv => by
    rcases hinv with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ <;>
      simp [blueProdNum, blueProdDen, levelTapeStatsAux]
  | u1 :: us, openSt, bp, hle, hno12, hinv => by
    have hu1_le : u1 ≤ 2 := hle u1 List.mem_cons_self
    have hus_le : ∀ x ∈ us, x ≤ 2 := fun x hx => hle x (List.mem_cons_of_mem u1 hx)
    have hno12_tail : no12Level us = true := by
      cases us with
      | nil => rfl
      | cons u2 rest =>
        cases u1 with
        | zero => simpa [no12Level] using hno12
        | succ a =>
          cases a with
          | zero =>
            cases u2 with
            | zero => simpa [no12Level] using hno12
            | succ b =>
              cases b with
              | zero => simpa [no12Level] using hno12
              | succ c =>
                cases c with
                | zero => simp [no12Level] at hno12
                | succ _ => simpa [no12Level] using hno12
          | succ _ => simpa [no12Level] using hno12
    by_cases h0 : u1 = 0
    · subst h0
      have ih := blueProd_eq_stats px qx py1 qy1 py2 qy2 us 0 0 hus_le hno12_tail (Or.inl ⟨rfl, rfl⟩)
      dsimp only at ih
      simp only [beq_self_eq_true, ↓reduceIte, Nat.one_mul] at ih
      rcases hinv with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
      · simpa [blueProdNum, blueProdDen, blueWtType, stepDomNum, stepDomDen, levelTapeStatsAux] using ih
      · simp only [blueProdNum, blueProdDen, blueWtType, stepDomNum, stepDomDen, levelTapeStatsAux,
          beq_self_eq_true, ↓reduceIte, show (1 == 0) = false by rfl, Bool.false_eq_true,
          Nat.one_mul, ih.1, ih.2, Nat.pow_succ]
        constructor <;> simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      · simp only [blueProdNum, blueProdDen, blueWtType, stepDomNum, stepDomDen, levelTapeStatsAux,
          beq_self_eq_true, ↓reduceIte, show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
          Bool.false_eq_true, Nat.one_mul, ih.1, ih.2, Nat.pow_succ]
        constructor <;> simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      · simp only [blueProdNum, blueProdDen, blueWtType, stepDomNum, stepDomDen, levelTapeStatsAux,
          beq_self_eq_true, ↓reduceIte, show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
          Bool.false_eq_true, Nat.one_mul, ih.1, ih.2, Nat.pow_succ]
        constructor <;> simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    · by_cases h1 : u1 = 1
      · subst h1
        have hhead_ne2 : us.headD 0 ≠ 2 := by
          cases us with
          | nil => simp
          | cons u2 rest =>
            intro heq; dsimp only [List.headD] at heq; subst heq
            simp [no12Level] at hno12
        rcases hinv with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
        · have ih := blueProd_eq_stats px qx py1 qy1 py2 qy2 us 1 1 hus_le hno12_tail
            (Or.inr (Or.inl ⟨rfl, rfl, hhead_ne2⟩))
          dsimp only at ih
          simp only [show (1 == 0) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at ih
          simp only [blueProdNum, blueProdDen, blueWtType, stepDomNum, stepDomDen, levelTapeStatsAux,
            beq_self_eq_true, ↓reduceIte, show (1 == 0) = false by rfl, show (0 == 2) = false by rfl,
            Bool.and_false, Bool.false_eq_true, Nat.one_mul, Nat.pow_succ]
          have e1 : px * py1 * blueProdNum px py1 qy1 py2 1 us =
              px * (py1 * blueProdNum px py1 qy1 py2 1 us) := by
            simp only [Nat.mul_assoc]
          have e2 : qx * qy1 * blueProdDen qx py1 qy1 qy2 1 us =
              qx * (qy1 * blueProdDen qx py1 qy1 qy2 1 us) := by
            simp only [Nat.mul_assoc]
          rw [e1, e2, ih.1, ih.2]
          constructor <;> simp only [Nat.mul_assoc, Nat.mul_comm]
        · have ih := blueProd_eq_stats px qx py1 qy1 py2 qy2 us 1 1 hus_le hno12_tail
            (Or.inr (Or.inl ⟨rfl, rfl, hhead_ne2⟩))
          dsimp only at ih
          simp only [show (1 == 0) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at ih
          simp only [blueProdNum, blueProdDen, blueWtType, stepDomNum, stepDomDen, levelTapeStatsAux,
            beq_self_eq_true, ↓reduceIte, show (1 == 0) = false by rfl, show (1 == 2) = false by rfl,
            Bool.and_false, Bool.false_eq_true, Nat.pow_succ]
          have e1 : py1 * (px * blueProdNum px py1 qy1 py2 1 us) =
              px * (py1 * blueProdNum px py1 qy1 py2 1 us) := by
            simp only [Nat.mul_left_comm]
          have e2 : qy1 * (qx * blueProdDen qx py1 qy1 qy2 1 us) =
              qx * (qy1 * blueProdDen qx py1 qy1 qy2 1 us) := by
            simp only [Nat.mul_left_comm]
          rw [e1, e2, ih.1, ih.2]
          constructor <;> simp only [Nat.mul_assoc, Nat.mul_comm]
        · have ih := blueProd_eq_stats px qx py1 qy1 py2 qy2 us 2 1 hus_le hno12_tail
            (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hhead_ne2⟩)))
          dsimp only at ih
          simp only [show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
            Bool.false_eq_true, ↓reduceIte] at ih
          simp only [blueProdNum, blueProdDen, blueWtType, stepDomNum, stepDomDen, levelTapeStatsAux,
            beq_self_eq_true, ↓reduceIte, show (1 == 0) = false by rfl, show (2 == 0) = false by rfl,
            show (2 == 1) = false by rfl, Bool.and_true, Bool.false_eq_true, Nat.pow_succ]
          have e1 : py2 * (px * blueProdNum px py1 qy1 py2 1 us) =
              px * (py2 * blueProdNum px py1 qy1 py2 1 us) := by
            simp only [Nat.mul_left_comm]
          have e2 : qy2 * (qx * blueProdDen qx py1 qy1 qy2 1 us) =
              qx * (qy2 * blueProdDen qx py1 qy1 qy2 1 us) := by
            simp only [Nat.mul_left_comm]
          rw [e1, e2, ih.1, ih.2]
          constructor <;> simp only [Nat.mul_assoc, Nat.mul_comm]
        · have ih := blueProd_eq_stats px qx py1 qy1 py2 qy2 us 2 1 hus_le hno12_tail
            (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hhead_ne2⟩)))
          dsimp only at ih
          simp only [show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
            Bool.false_eq_true, ↓reduceIte] at ih
          simp only [blueProdNum, blueProdDen, blueWtType, stepDomNum, stepDomDen, levelTapeStatsAux,
            beq_self_eq_true, ↓reduceIte, show (1 == 0) = false by rfl, show (2 == 0) = false by rfl,
            show (2 == 1) = false by rfl, show (1 == 2) = false by rfl, Bool.and_false,
            Bool.false_eq_true, Nat.pow_succ]
          have e1 : py2 * (px * blueProdNum px py1 qy1 py2 1 us) =
              px * (py2 * blueProdNum px py1 qy1 py2 1 us) := by
            simp only [Nat.mul_left_comm]
          have e2 : qy2 * (qx * blueProdDen qx py1 qy1 qy2 1 us) =
              qx * (qy2 * blueProdDen qx py1 qy1 qy2 1 us) := by
            simp only [Nat.mul_left_comm]
          rw [e1, e2, ih.1, ih.2]
          constructor <;> simp only [Nat.mul_assoc, Nat.mul_comm]
      · have hu1_2 : u1 = 2 := by omega
        subst hu1_2
        rcases hinv with ⟨rfl, rfl⟩ | ⟨_, _, hne2⟩ | ⟨rfl, rfl⟩ | ⟨_, _, hne2⟩
        · have ih := blueProd_eq_stats px qx py1 qy1 py2 qy2 us 2 2 hus_le hno12_tail
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          dsimp only at ih
          simp only [show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
            Bool.false_eq_true, ↓reduceIte] at ih
          simp only [blueProdNum, blueProdDen, blueWtType, stepDomNum, stepDomDen, levelTapeStatsAux,
            beq_self_eq_true, ↓reduceIte, show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
            Bool.false_and, Bool.false_eq_true, Nat.one_mul, Nat.pow_succ]
          have e1 : px * py2 * blueProdNum px py1 qy1 py2 2 us =
              px * (py2 * blueProdNum px py1 qy1 py2 2 us) := by
            simp only [Nat.mul_assoc]
          have e2 : qx * qy2 * blueProdDen qx py1 qy1 qy2 2 us =
              qx * (qy2 * blueProdDen qx py1 qy1 qy2 2 us) := by
            simp only [Nat.mul_assoc]
          rw [e1, e2, ih.1, ih.2]
          constructor <;> simp only [Nat.mul_assoc, Nat.mul_comm]
        · exact absurd rfl hne2
        · have ih := blueProd_eq_stats px qx py1 qy1 py2 qy2 us 2 2 hus_le hno12_tail
            (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          dsimp only at ih
          simp only [show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
            Bool.false_eq_true, ↓reduceIte] at ih
          simp only [blueProdNum, blueProdDen, blueWtType, stepDomNum, stepDomDen, levelTapeStatsAux,
            show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.pow_succ]
          have e1 : py2 * (px * blueProdNum px py1 qy1 py2 2 us) =
              px * (py2 * blueProdNum px py1 qy1 py2 2 us) := by
            simp only [Nat.mul_left_comm]
          have e2 : qy2 * (qx * blueProdDen qx py1 qy1 qy2 2 us) =
              qx * (qy2 * blueProdDen qx py1 qy1 qy2 2 us) := by
            simp only [Nat.mul_left_comm]
          rw [e1, e2, ih.1, ih.2]
          constructor <;> simp only [Nat.mul_assoc, Nat.mul_comm]
        · exact absurd rfl hne2

/-- Exact cross-multiplied identity (with positive upgrade factor `C = (py1 * qy1)^u_up > 0`)
between `redProdNum`/`redProdDen` and `levelTapeStatsAux` on any `21`-free Red level list `ls`! -/
private theorem redProd_eq_stats {px qx py1 qy1 py2 qy2 : Nat}
    (hpy1 : 0 < py1) (hqy1 : 0 < qy1) :
    ∀ (ls : List Nat) (openSt rp : Nat),
      (∀ x ∈ ls, x ≤ 2) →
      no21Level ls = true →
      ((openSt = 0 ∧ rp = 0) ∨
       (openSt = 1 ∧ rp = 1) ∨
       (openSt = 2 ∧ rp = 2 ∧ ls.headD 0 ≠ 1)) →
      let bankNum := if openSt == 0 then 1 else if openSt == 1 then py1 else py2
      let bankDen := if openSt == 0 then 1 else if openSt == 1 then qy1 else qy2
      let s := levelTapeStatsAux openSt ls
      ∃ C : Nat, 0 < C ∧
        bankNum * redProdNum px py1 qy1 py2 rp ls = C * (px ^ s.1 * py1 ^ s.2.1 * py2 ^ s.2.2) ∧
        bankDen * redProdDen qx py1 qy1 qy2 rp ls = C * (qx ^ s.1 * qy1 ^ s.2.1 * qy2 ^ s.2.2)
  | [], openSt, rp, _, _, hinv => by
    refine ⟨1, by omega, ?_⟩
    rcases hinv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ <;>
      simp [redProdNum, redProdDen, levelTapeStatsAux]
  | l1 :: ls, openSt, rp, hle, hno21, hinv => by
    have hl1_le : l1 ≤ 2 := hle l1 List.mem_cons_self
    have hls_le : ∀ x ∈ ls, x ≤ 2 := fun x hx => hle x (List.mem_cons_of_mem l1 hx)
    have hno21_tail : no21Level ls = true := by
      cases ls with
      | nil => rfl
      | cons l2 rest =>
        cases l1 with
        | zero => simpa [no21Level] using hno21
        | succ a =>
          cases a with
          | zero => simpa [no21Level] using hno21
          | succ b =>
            cases b with
            | zero =>
              cases l2 with
              | zero => simpa [no21Level] using hno21
              | succ c =>
                cases c with
                | zero => simp [no21Level] at hno21
                | succ _ => simpa [no21Level] using hno21
            | succ _ => simpa [no21Level] using hno21
    by_cases h0 : l1 = 0
    · subst h0
      obtain ⟨C, hC_pos, ih1, ih2⟩ :=
        redProd_eq_stats hpy1 hqy1 ls 0 0 hls_le hno21_tail (Or.inl ⟨rfl, rfl⟩)
      simp only [beq_self_eq_true, ↓reduceIte, Nat.one_mul] at ih1 ih2
      refine ⟨C, hC_pos, ?_⟩
      rcases hinv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
      · simpa [redProdNum, redProdDen, redWtType, stepDomNum, stepDomDen, levelTapeStatsAux] using
          And.intro ih1 ih2
      · simp only [redProdNum, redProdDen, redWtType, stepDomNum, stepDomDen, levelTapeStatsAux,
          beq_self_eq_true, ↓reduceIte, show (1 == 0) = false by rfl, Bool.false_eq_true,
          Nat.one_mul, ih1, ih2, Nat.pow_succ]
        constructor <;> simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      · simp only [redProdNum, redProdDen, redWtType, stepDomNum, stepDomDen, levelTapeStatsAux,
          beq_self_eq_true, ↓reduceIte, show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
          Bool.false_eq_true, Nat.one_mul, ih1, ih2, Nat.pow_succ]
        constructor <;> simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    · by_cases h1 : l1 = 1
      · subst h1
        rcases hinv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, hne1⟩
        · obtain ⟨C, hC_pos, ih1, ih2⟩ :=
            redProd_eq_stats hpy1 hqy1 ls 1 1 hls_le hno21_tail (Or.inr (Or.inl ⟨rfl, rfl⟩))
          simp only [show (1 == 0) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at ih1 ih2
          refine ⟨C, hC_pos, ?_⟩
          simp only [redProdNum, redProdDen, redWtType, stepDomNum, stepDomDen, levelTapeStatsAux,
            beq_self_eq_true, ↓reduceIte, show (1 == 0) = false by rfl, show (0 == 2) = false by rfl,
            Bool.false_eq_true, Nat.one_mul, Nat.pow_succ]
          have e1 : px * py1 * redProdNum px py1 qy1 py2 1 ls =
              px * (py1 * redProdNum px py1 qy1 py2 1 ls) := by simp only [Nat.mul_assoc]
          have e2 : qx * qy1 * redProdDen qx py1 qy1 qy2 1 ls =
              qx * (qy1 * redProdDen qx py1 qy1 qy2 1 ls) := by simp only [Nat.mul_assoc]
          rw [e1, e2, ih1, ih2]
          constructor <;> simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        · obtain ⟨C, hC_pos, ih1, ih2⟩ :=
            redProd_eq_stats hpy1 hqy1 ls 1 1 hls_le hno21_tail (Or.inr (Or.inl ⟨rfl, rfl⟩))
          simp only [show (1 == 0) = false by rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at ih1 ih2
          refine ⟨C, hC_pos, ?_⟩
          simp only [redProdNum, redProdDen, redWtType, stepDomNum, stepDomDen, levelTapeStatsAux,
            beq_self_eq_true, ↓reduceIte, show (1 == 0) = false by rfl, show (1 == 2) = false by rfl,
            Bool.false_eq_true, Nat.pow_succ]
          have e1 : py1 * (px * redProdNum px py1 qy1 py2 1 ls) =
              px * (py1 * redProdNum px py1 qy1 py2 1 ls) := by simp only [Nat.mul_left_comm]
          have e2 : qy1 * (qx * redProdDen qx py1 qy1 qy2 1 ls) =
              qx * (qy1 * redProdDen qx py1 qy1 qy2 1 ls) := by simp only [Nat.mul_left_comm]
          rw [e1, e2, ih1, ih2]
          constructor <;> simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        · exact absurd rfl hne1
      · have hl1_2 : l1 = 2 := by omega
        subst hl1_2
        have hhead_ne1 : ls.headD 0 ≠ 1 := by
          cases ls with
          | nil => simp
          | cons l2 rest =>
            intro heq; dsimp only [List.headD] at heq; subst heq
            simp [no21Level] at hno21
        obtain ⟨C, hC_pos, ih1, ih2⟩ :=
          redProd_eq_stats hpy1 hqy1 ls 2 2 hls_le hno21_tail
            (Or.inr (Or.inr ⟨rfl, rfl, hhead_ne1⟩))
        simp only [show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
          Bool.false_eq_true, ↓reduceIte] at ih1 ih2
        rcases hinv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
        · refine ⟨C, hC_pos, ?_⟩
          simp only [redProdNum, redProdDen, redWtType, stepDomNum, stepDomDen, levelTapeStatsAux,
            beq_self_eq_true, ↓reduceIte, show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
            Bool.false_eq_true, Nat.one_mul, Nat.pow_succ]
          have e1 : px * py2 * redProdNum px py1 qy1 py2 2 ls =
              px * (py2 * redProdNum px py1 qy1 py2 2 ls) := by simp only [Nat.mul_assoc]
          have e2 : qx * qy2 * redProdDen qx py1 qy1 qy2 2 ls =
              qx * (qy2 * redProdDen qx py1 qy1 qy2 2 ls) := by simp only [Nat.mul_assoc]
          rw [e1, e2, ih1, ih2]
          constructor <;> simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        · -- The `R1 -> R2` upgrade step (`wt = 5`), multiplying `C` by `py1 * qy1 > 0`!
          refine ⟨py1 * qy1 * C, Nat.mul_pos (Nat.mul_pos hpy1 hqy1) hC_pos, ?_⟩
          simp only [redProdNum, redProdDen, redWtType, stepDomNum, stepDomDen, levelTapeStatsAux,
            beq_self_eq_true, ↓reduceIte, show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
            show (1 == 0) = false by rfl, Bool.false_eq_true, Nat.pow_succ]
          have e1 : py1 * (px * qy1 * py2 * redProdNum px py1 qy1 py2 2 ls) =
              py1 * qy1 * px * (py2 * redProdNum px py1 qy1 py2 2 ls) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          have e2 : qy1 * (qx * py1 * qy2 * redProdDen qx py1 qy1 qy2 2 ls) =
              py1 * qy1 * qx * (qy2 * redProdDen qx py1 qy1 qy2 2 ls) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          rw [e1, e2, ih1, ih2]
          constructor <;> simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        · refine ⟨C, hC_pos, ?_⟩
          simp only [redProdNum, redProdDen, redWtType, stepDomNum, stepDomDen, levelTapeStatsAux,
            show (2 == 0) = false by rfl, show (2 == 1) = false by rfl,
            Bool.false_eq_true, ↓reduceIte, Nat.pow_succ]
          have e1 : py2 * (px * redProdNum px py1 qy1 py2 2 ls) =
              px * (py2 * redProdNum px py1 qy1 py2 2 ls) := by simp only [Nat.mul_left_comm]
          have e2 : qy2 * (qx * redProdDen qx py1 qy1 qy2 2 ls) =
              qx * (qy2 * redProdDen qx py1 qy1 qy2 2 ls) := by simp only [Nat.mul_left_comm]
          rw [e1, e2, ih1, ih2]
          constructor <;> simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-! ### 6. Window Shifting, Tree Witnesses, and the Weighted Transfer Induction -/

private theorem no12Level_of_no_adj {w : List Nat}
    (h : ∀ i, i + 1 < w.length → ¬ (w.getD i 0 = 1 ∧ w.getD (i + 1) 0 = 2)) :
    no12Level w = true := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      have h0 := h 0 (by simp)
      change ¬ (a = 1 ∧ b = 2) at h0
      have htl : no12Level (b :: tail) = true :=
        ih (fun i hi => h (i + 1) (by simp at hi ⊢; omega))
      cases a with
      | zero => simpa [no12Level] using htl
      | succ a1 =>
        cases a1 with
        | zero =>
          cases b with
          | zero => simpa [no12Level] using htl
          | succ b1 =>
            cases b1 with
            | zero => simpa [no12Level] using htl
            | succ b2 =>
              cases b2 with
              | zero => exact absurd ⟨rfl, rfl⟩ h0
              | succ _ => simpa [no12Level] using htl
        | succ _ => simpa [no12Level] using htl

private theorem no21Level_of_no_adj {w : List Nat}
    (h : ∀ i, i + 1 < w.length → ¬ (w.getD i 0 = 2 ∧ w.getD (i + 1) 0 = 1)) :
    no21Level w = true := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      have h0 := h 0 (by simp)
      change ¬ (a = 2 ∧ b = 1) at h0
      have htl : no21Level (b :: tail) = true :=
        ih (fun i hi => h (i + 1) (by simp at hi ⊢; omega))
      cases a with
      | zero => simpa [no21Level] using htl
      | succ a1 =>
        cases a1 with
        | zero => simpa [no21Level] using htl
        | succ a2 =>
          cases a2 with
          | zero =>
            cases b with
            | zero => simpa [no21Level] using htl
            | succ b1 =>
              cases b1 with
              | zero => exact absurd ⟨rfl, rfl⟩ h0
              | succ _ => simpa [no21Level] using htl
          | succ _ => simpa [no21Level] using htl

private theorem no12Level_no_adj :
    ∀ {w : List Nat}, no12Level w = true →
      ∀ i, i + 1 < w.length → ¬ (w.getD i 0 = 1 ∧ w.getD (i + 1) 0 = 2)
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | a :: b :: tail, h, 0, _ => by
    rintro ⟨rfl, rfl⟩; simp [no12Level] at h
  | a :: b :: tail, h, k + 1, hi => by
    have htl : no12Level (b :: tail) = true := by
      cases a with
      | zero => simpa [no12Level] using h
      | succ a1 =>
        cases a1 with
        | zero =>
          cases b with
          | zero => simpa [no12Level] using h
          | succ b1 =>
            cases b1 with
            | zero => simpa [no12Level] using h
            | succ b2 =>
              cases b2 with
              | zero => simp [no12Level] at h
              | succ _ => simpa [no12Level] using h
        | succ _ => simpa [no12Level] using h
    exact no12Level_no_adj htl k (by simp at hi ⊢; omega)

private theorem no21Level_no_adj :
    ∀ {w : List Nat}, no21Level w = true →
      ∀ i, i + 1 < w.length → ¬ (w.getD i 0 = 2 ∧ w.getD (i + 1) 0 = 1)
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | a :: b :: tail, h, 0, _ => by
    rintro ⟨rfl, rfl⟩; simp [no21Level] at h
  | a :: b :: tail, h, k + 1, hi => by
    have htl : no21Level (b :: tail) = true := by
      cases a with
      | zero => simpa [no21Level] using h
      | succ a1 =>
        cases a1 with
        | zero => simpa [no21Level] using h
        | succ a2 =>
          cases a2 with
          | zero =>
            cases b with
            | zero => simpa [no21Level] using h
            | succ b1 =>
              cases b1 with
              | zero => simp [no21Level] at h
              | succ _ => simpa [no21Level] using h
          | succ _ => simpa [no21Level] using h
    exact no21Level_no_adj htl k (by simp at hi ⊢; omega)

private theorem getD_append_left_shuf {l1 l2 : List Nat} {i : Nat} (hi : i < l1.length) :
    (l1 ++ l2).getD i 0 = l1.getD i 0 := by
  induction l1 generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (by simp at hi; omega)

private theorem getD_mem_shuf {l : List Nat} {i : Nat} (hi : i < l.length) :
    l.getD i 0 ∈ l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => exact List.mem_cons_self
    | succ k => exact List.mem_cons_of_mem a (ih (by simp at hi; omega))

private theorem getD_append_right_shuf {l1 l2 : List Nat} {i : Nat} (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i 0 = l2.getD (i - l1.length) 0 := by
  induction l1 generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp at hi
    | succ k =>
      change (as ++ l2).getD k 0 = l2.getD (k + 1 - (as.length + 1)) 0
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (by simp at hi; omega)

private theorem getD_replicate_zero :
    ∀ (k i : Nat), (List.replicate k 0).getD i 0 = 0
  | 0, _ => by simp
  | _ + 1, 0 => rfl
  | m + 1, i + 1 => getD_replicate_zero m i

private theorem getD_take_shuf {l : List Nat} {k i : Nat} (hi : i < k) :
    (l.take k).getD i 0 = l.getD i 0 := by
  induction l generalizing k i with
  | nil => simp
  | cons a as ih =>
    cases k with
    | zero => omega
    | succ m =>
      cases i with
      | zero => rfl
      | succ j => exact ih (by omega)

private theorem no12Level_append_zeros {us : List Nat} (h : no12Level us = true) (k : Nat) :
    no12Level (us ++ List.replicate k 0) = true := by
  apply no12Level_of_no_adj
  intro i hi ⟨h1, h2⟩
  by_cases hi1 : i + 1 < us.length
  · rw [getD_append_left_shuf (by omega)] at h1
    rw [getD_append_left_shuf hi1] at h2
    exact no12Level_no_adj h i hi1 ⟨h1, h2⟩
  · rw [getD_append_right_shuf (by omega), getD_replicate_zero] at h2
    omega

private theorem no21Level_append_zeros {ls : List Nat} (h : no21Level ls = true) (k : Nat) :
    no21Level (ls ++ List.replicate k 0) = true := by
  apply no21Level_of_no_adj
  intro i hi ⟨h1, h2⟩
  by_cases hi1 : i + 1 < ls.length
  · rw [getD_append_left_shuf (by omega)] at h1
    rw [getD_append_left_shuf hi1] at h2
    exact no21Level_no_adj h i hi1 ⟨h1, h2⟩
  · rw [getD_append_right_shuf (by omega), getD_replicate_zero] at h2
    omega

private theorem no12Level_take {w : List Nat} (h : no12Level w = true) (k : Nat) :
    no12Level (w.take k) = true := by
  apply no12Level_of_no_adj
  intro i hi ⟨h1, h2⟩
  have hik : (w.take k).length ≤ k := List.length_take_le k w
  have hlen : (w.take k).length ≤ w.length := List.length_take_le' k w
  rw [getD_take_shuf (by omega)] at h1 h2
  exact no12Level_no_adj h i (by omega) ⟨h1, h2⟩

private theorem no21Level_take {w : List Nat} (h : no21Level w = true) (k : Nat) :
    no21Level (w.take k) = true := by
  apply no21Level_of_no_adj
  intro i hi ⟨h1, h2⟩
  have hik : (w.take k).length ≤ k := List.length_take_le k w
  have hlen : (w.take k).length ≤ w.length := List.length_take_le' k w
  rw [getD_take_shuf (by omega)] at h1 h2
  exact no21Level_no_adj h i (by omega) ⟨h1, h2⟩

private theorem take_succ_eq_append_getD :
    ∀ (m : Nat) (l : List Nat), m < l.length →
      l.take (m + 1) = l.take m ++ [l.getD m 0]
  | 0, [], h => by simp at h
  | 0, a :: _, _ => rfl
  | m + 1, [], h => by simp at h
  | m + 1, a :: as, h => by
    simp only [List.take_succ_cons, List.cons_append]
    exact congrArg (a :: ·) (take_succ_eq_append_getD m as (by simp at h; omega))

private theorem getLastD_eq_getD_pred :
    ∀ (l : List Nat), 1 ≤ l.length → l.getLastD 0 = l.getD (l.length - 1) 0
  | [], h => by simp at h
  | [a], _ => rfl
  | a :: b :: rest, _ => by
    have ih := getLastD_eq_getD_pred (b :: rest) (by simp)
    have hl : (a :: b :: rest).getLastD 0 = (b :: rest).getLastD 0 := rfl
    have hr : (a :: b :: rest).getD ((a :: b :: rest).length - 1) 0 =
        (b :: rest).getD ((b :: rest).length - 1) 0 := rfl
    rw [hl, hr]
    exact ih

private theorem allValidBlueWindows_mem (maxLv : Nat) :
    ∀ (k : Nat), 1 ≤ k → ∀ (w : List Nat),
      w.length = k → (∀ x ∈ w, x ∈ levelAlphabet maxLv) → no12Level w = true →
      w ∈ allValidBlueWindows maxLv k
  | 0, hk, _, _, _, _ => by omega
  | 1, _, w, hlen, hmem, _ => by
    cases w with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [allValidBlueWindows, List.mem_map]
        exact ⟨a, hmem a List.mem_cons_self, rfl⟩
      | cons _ _ => simp at hlen
  | m + 2, _, w, hlen, hmem, hno12 => by
    have hw_split : w = w.take (m + 1) ++ [w.getD (m + 1) 0] := by
      have h1 := take_succ_eq_append_getD (m + 1) w (by omega)
      have h2 : w.take (m + 2) = w := List.take_of_length_le (by omega)
      rw [h2] at h1; exact h1
    let pre := w.take (m + 1)
    let un := w.getD (m + 1) 0
    have hpre_len : pre.length = m + 1 := by simp [pre]; omega
    have hpre_mem : ∀ x ∈ pre, x ∈ levelAlphabet maxLv :=
      fun x hx => hmem x (List.mem_of_mem_take hx)
    have hpre_no12 : no12Level pre = true := no12Level_take hno12 (m + 1)
    have hun_mem : un ∈ levelAlphabet maxLv := by
      apply hmem
      have : un ∈ pre ++ [un] := by simp
      rwa [← hw_split] at this
    have hlast_eq : pre.getLastD 0 = w.getD m 0 := by
      rw [getLastD_eq_getD_pred pre (by omega), hpre_len]
      exact getD_take_shuf (by omega)
    have hnot12 : !(pre.getLastD 0 == 1 && un == 2) = true := by
      rw [hlast_eq]
      by_cases hbad : w.getD m 0 == 1 && un == 2
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbad
        exact absurd hbad (no12Level_no_adj hno12 m (by omega))
      · simp [hbad]
    have ih := allValidBlueWindows_mem maxLv (m + 1) (by omega) pre hpre_len hpre_mem hpre_no12
    simp only [allValidBlueWindows, List.mem_flatMap]
    refine ⟨pre, ih, ?_⟩
    rw [List.mem_map]
    refine ⟨un, ?_, hw_split.symm⟩
    rw [List.mem_filter]
    exact ⟨hun_mem, hnot12⟩

private theorem allValidRedWindows_mem (maxLv : Nat) :
    ∀ (k : Nat), 1 ≤ k → ∀ (w : List Nat),
      w.length = k → (∀ x ∈ w, x ∈ levelAlphabet maxLv) → no21Level w = true →
      w ∈ allValidRedWindows maxLv k
  | 0, hk, _, _, _, _ => by omega
  | 1, _, w, hlen, hmem, _ => by
    cases w with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [allValidRedWindows, List.mem_map]
        exact ⟨a, hmem a List.mem_cons_self, rfl⟩
      | cons _ _ => simp at hlen
  | m + 2, _, w, hlen, hmem, hno21 => by
    have hw_split : w = w.take (m + 1) ++ [w.getD (m + 1) 0] := by
      have h1 := take_succ_eq_append_getD (m + 1) w (by omega)
      have h2 : w.take (m + 2) = w := List.take_of_length_le (by omega)
      rw [h2] at h1; exact h1
    let pre := w.take (m + 1)
    let ln := w.getD (m + 1) 0
    have hpre_len : pre.length = m + 1 := by simp [pre]; omega
    have hpre_mem : ∀ x ∈ pre, x ∈ levelAlphabet maxLv :=
      fun x hx => hmem x (List.mem_of_mem_take hx)
    have hpre_no21 : no21Level pre = true := no21Level_take hno21 (m + 1)
    have hln_mem : ln ∈ levelAlphabet maxLv := by
      apply hmem
      have : ln ∈ pre ++ [ln] := by simp
      rwa [← hw_split] at this
    have hlast_eq : pre.getLastD 0 = w.getD m 0 := by
      rw [getLastD_eq_getD_pred pre (by omega), hpre_len]
      exact getD_take_shuf (by omega)
    have hnot21 : !(pre.getLastD 0 == 2 && ln == 1) = true := by
      rw [hlast_eq]
      by_cases hbad : w.getD m 0 == 2 && ln == 1
      · simp only [Bool.and_eq_true, beq_iff_eq] at hbad
        exact absurd hbad (no21Level_no_adj hno21 m (by omega))
      · simp [hbad]
    have ih := allValidRedWindows_mem maxLv (m + 1) (by omega) pre hpre_len hpre_mem hpre_no21
    simp only [allValidRedWindows, List.mem_flatMap]
    refine ⟨pre, ih, ?_⟩
    rw [List.mem_map]
    refine ⟨ln, ?_, hw_split.symm⟩
    rw [List.mem_filter]
    exact ⟨hln_mem, hnot21⟩

private theorem checkInitPairs_spec {maxLv : Nat} {tree : PTree1324 ShuffleNode1324} :
    ∀ {reqs : List (List Nat × List Nat)} {wits : List (List Nat × List Nat × BIdx1324)},
      checkInitPairs maxLv tree reqs wits = true →
      ∀ uw lw, (uw, lw) ∈ reqs →
        ∃ idx nd, tree.get idx = some nd ∧ nd.st = canonShuffleState maxLv 2 2 0 0 uw lw
  | [], [], _, _, _, hm => by simp at hm
  | [], _ :: _, h, _, _, _ => by simp [checkInitPairs] at h
  | _ :: _, [], h, _, _, _ => by simp [checkInitPairs] at h
  | (u0, l0) :: reqs, (u0', l0', idx0) :: wits, h, uw, lw, hm => by
    simp only [checkInitPairs, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hu, hl⟩, hg⟩, hrest⟩ := h
    rw [List.mem_cons] at hm
    rcases hm with heq | hm'
    · injection heq with huw hlw; subst huw hlw
      cases hget : tree.get idx0 with
      | none => rw [hget] at hg; simp at hg
      | some nd0 =>
        rw [hget] at hg
        exact ⟨idx0, nd0, hget, eq_of_beq hg⟩
    · exact checkInitPairs_spec hrest uw lw hm'

private theorem checkChildrenMaxKap_spec {tree : PTree1324 ShuffleNode1324} :
    ∀ {reqs : List RawShuffleState} {idxs : List BIdx1324} {mKap : Nat},
      checkChildrenMaxKap tree reqs idxs = some mKap →
      ∀ req ∈ reqs, ∃ idx nd, tree.get idx = some nd ∧ nd.st = req ∧ nd.kap ≤ mKap
  | [], [], _, _, _, hm => by simp at hm
  | [], _ :: _, _, h, _, _ => by simp [checkChildrenMaxKap] at h
  | _ :: _, [], _, h, _, _ => by simp [checkChildrenMaxKap] at h
  | r0 :: reqs, idx0 :: idxs, mKap, h, req, hm => by
    unfold checkChildrenMaxKap at h
    cases hg0 : tree.get idx0 with
    | none => rw [hg0] at h; simp at h
    | some nd0 =>
      rw [hg0] at h; dsimp only at h
      by_cases heq0 : nd0.st == r0
      · simp only [heq0, ↓reduceIte] at h
        cases hrest : checkChildrenMaxKap tree reqs idxs with
        | none => rw [hrest] at h; simp at h
        | some mr =>
          rw [hrest, Option.some.injEq] at h
          rw [List.mem_cons] at hm
          rcases hm with rfl | hm'
          · exact ⟨idx0, nd0, hg0, eq_of_beq heq0, by omega⟩
          · obtain ⟨idx', nd', hg', hst', hle'⟩ := checkChildrenMaxKap_spec hrest req hm'
            exact ⟨idx', nd', hg', hst', by omega⟩
      · simp [heq0] at h

private theorem collapse_decor_mem_alphabet (maxLv : Nat)
    (hm : maxLv = 1 ∨ maxLv = 2) (x : DecorM2) :
    collapseLevel maxLv (decorLevelM2 x) ∈ levelAlphabet maxLv := by
  rcases hm with rfl | rfl <;> cases x <;> decide

private theorem zero_mem_alphabet (maxLv : Nat) : 0 ∈ levelAlphabet maxLv := by
  unfold levelAlphabet; by_cases h : maxLv == 1 <;> simp [h]

private theorem level_le_two_of_mem_alphabet {maxLv x : Nat}
    (hm : maxLv = 1 ∨ maxLv = 2) (hx : x ∈ levelAlphabet maxLv) : x ≤ 2 := by
  rcases hm with rfl | rfl <;> simp [levelAlphabet] at hx <;> omega

private theorem no12Level_of_noB1B2 (maxLv : Nat) (hm : maxLv = 1 ∨ maxLv = 2)
    {u : List DecorM2} (hno : noB1B2 u = true)
    (hblue : ∀ x ∈ u, isBlueDecorM2 x = true) :
    no12Level ((u.map decorLevelM2).map (collapseLevel maxLv)) = true := by
  rcases hm with rfl | rfl
  · apply no12Level_of_no_adj
    intro i hi ⟨_, h2⟩
    have hi1_lt : i + 1 < ((u.map decorLevelM2).map (collapseLevel 1)).length := by omega
    have hmem : ((u.map decorLevelM2).map (collapseLevel 1)).getD (i + 1) 0 ∈
        (u.map decorLevelM2).map (collapseLevel 1) := getD_mem_shuf hi1_lt
    rw [h2, List.mem_map] at hmem
    obtain ⟨lv, _, hcol⟩ := hmem
    unfold collapseLevel at hcol
    by_cases hge : 2 ≤ lv <;> simp [hge] at hcol <;> omega
  · have hmap_eq : ((u.map decorLevelM2).map (collapseLevel 2)) = u.map decorLevelM2 := by
      clear hno hblue
      induction u with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons]; exact congrArg _ ih
    rw [hmap_eq]
    clear hmap_eq
    induction u with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tail =>
        have ha_b := hblue a List.mem_cons_self
        have hb_b := hblue b (List.mem_cons_of_mem a List.mem_cons_self)
        have htl_b : ∀ z ∈ b :: tail, isBlueDecorM2 z = true :=
          fun z hz => hblue z (List.mem_cons_of_mem a hz)
        cases a <;> cases b <;>
          first
          | (exfalso; simp [isBlueDecorM2] at ha_b; done)
          | (exfalso; simp [isBlueDecorM2] at hb_b; done)
          | (exfalso; simp [noB1B2] at hno; done)
          | simpa [decorLevelM2, no12Level] using ih (by simpa [noB1B2] using hno) htl_b

private theorem no21Level_of_noR2R1 (maxLv : Nat) (hm : maxLv = 1 ∨ maxLv = 2)
    {l : List DecorM2} (hno : noR2R1 l = true)
    (hred : ∀ x ∈ l, isBlueDecorM2 x = false) :
    no21Level ((l.map decorLevelM2).map (collapseLevel maxLv)) = true := by
  rcases hm with rfl | rfl
  · apply no21Level_of_no_adj
    intro i hi ⟨h2, _⟩
    have hi_lt : i < ((l.map decorLevelM2).map (collapseLevel 1)).length := by omega
    have hmem : ((l.map decorLevelM2).map (collapseLevel 1)).getD i 0 ∈
        (l.map decorLevelM2).map (collapseLevel 1) := getD_mem_shuf hi_lt
    rw [h2, List.mem_map] at hmem
    obtain ⟨lv, _, hcol⟩ := hmem
    unfold collapseLevel at hcol
    by_cases hge : 2 ≤ lv <;> simp [hge] at hcol <;> omega
  · have hmap_eq : ((l.map decorLevelM2).map (collapseLevel 2)) = l.map decorLevelM2 := by
      clear hno hred
      induction l with
      | nil => rfl
      | cons x xs ih => simp only [List.map_cons]; exact congrArg _ ih
    rw [hmap_eq]
    clear hmap_eq
    induction l with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tail =>
        have ha_r := hred a List.mem_cons_self
        have hb_r := hred b (List.mem_cons_of_mem a List.mem_cons_self)
        have htl_r : ∀ z ∈ b :: tail, isBlueDecorM2 z = false :=
          fun z hz => hred z (List.mem_cons_of_mem a hz)
        cases a <;> cases b <;>
          first
          | (exfalso; simp [isBlueDecorM2] at ha_r; done)
          | (exfalso; simp [isBlueDecorM2] at hb_r; done)
          | (exfalso; simp [noR2R1] at hno; done)
          | simpa [decorLevelM2, no21Level] using ih (by simpa [noR2R1] using hno) htl_r

private theorem padWindow_shift_spec (maxLv k : Nat) (hk : 1 ≤ k) (x0 : Nat) (xs : List Nat)
    (hmem : ∀ z ∈ x0 :: xs, z ∈ levelAlphabet maxLv) :
    (padWindow k (x0 :: xs)).headD 0 = x0 ∧
    ∃ nxt ∈ levelAlphabet maxLv,
      padWindow k xs = (padWindow k (x0 :: xs)).drop 1 ++ [nxt] ∧
      (no12Level (x0 :: xs) = true → !((padWindow k (x0 :: xs)).getLastD 0 == 1 && nxt == 2) = true) ∧
      (no21Level (x0 :: xs) = true → !((padWindow k (x0 :: xs)).getLastD 0 == 2 && nxt == 1) = true) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let L := xs ++ List.replicate (m + 1) 0
  have hL_len : m < L.length := by simp [L]; omega
  have hpad_cons : padWindow (m + 1) (x0 :: xs) = x0 :: L.take m := by
    unfold padWindow; rfl
  have hpad_tail : padWindow (m + 1) xs = L.take m ++ [L.getD m 0] := by
    unfold padWindow
    exact take_succ_eq_append_getD m L hL_len
  refine ⟨by rw [hpad_cons]; rfl, L.getD m 0, ?_, ?_, ?_, ?_⟩
  · have hmem_L : L.getD m 0 ∈ L := getD_mem_shuf hL_len
    dsimp only [L] at hmem_L
    rw [List.mem_append] at hmem_L
    rcases hmem_L with h1 | h2
    · exact hmem _ (List.mem_cons_of_mem x0 h1)
    · rw [List.mem_replicate] at h2
      rw [h2.2]; exact zero_mem_alphabet maxLv
  · rw [hpad_cons, hpad_tail]; rfl
  · intro hno12
    have hno12_ext : no12Level (x0 :: L) = true :=
      no12Level_append_zeros hno12 (m + 1)
    have hlast_eq : (padWindow (m + 1) (x0 :: xs)).getLastD 0 = (x0 :: L).getD m 0 := by
      rw [hpad_cons]
      have hlen_w : (x0 :: L.take m).length = m + 1 := by
        simp; omega
      rw [getLastD_eq_getD_pred (x0 :: L.take m) (by omega), hlen_w]
      have htake_eq : x0 :: L.take m = (x0 :: L).take (m + 1) := rfl
      rw [htake_eq]
      exact getD_take_shuf (by omega)
    rw [hlast_eq]
    have hnxt_eq : L.getD m 0 = (x0 :: L).getD (m + 1) 0 := rfl
    rw [hnxt_eq]
    by_cases hbad : (x0 :: L).getD m 0 == 1 && (x0 :: L).getD (m + 1) 0 == 2
    · simp only [Bool.and_eq_true, beq_iff_eq] at hbad
      exact absurd hbad (no12Level_no_adj hno12_ext m (by simp; omega))
    · simp [hbad]
  · intro hno21
    have hno21_ext : no21Level (x0 :: L) = true :=
      no21Level_append_zeros hno21 (m + 1)
    have hlast_eq : (padWindow (m + 1) (x0 :: xs)).getLastD 0 = (x0 :: L).getD m 0 := by
      rw [hpad_cons]
      have hlen_w : (x0 :: L.take m).length = m + 1 := by
        simp; omega
      rw [getLastD_eq_getD_pred (x0 :: L.take m) (by omega), hlen_w]
      have htake_eq : x0 :: L.take m = (x0 :: L).take (m + 1) := rfl
      rw [htake_eq]
      exact getD_take_shuf (by omega)
    rw [hlast_eq]
    have hnxt_eq : L.getD m 0 = (x0 :: L).getD (m + 1) 0 := rfl
    rw [hnxt_eq]
    by_cases hbad : (x0 :: L).getD m 0 == 2 && (x0 :: L).getD (m + 1) 0 == 1
    · simp only [Bool.and_eq_true, beq_iff_eq] at hbad
      exact absurd hbad (no21Level_no_adj hno21_ext m (by simp; omega))
    · simp [hbad]

/-! ### 7. Inductive Collatz–Wielandt Transfer Proof and Main All-`n` Weighted Upper Bound -/

/-- Count of `χ ∈ allChiWords u.length l.length` accepted by `threatRunM2 (s1, s2)`. -/
def countThreatShufflesFrom (s1 s2 : Nat) (u l : List DecorM2) : Nat :=
  ((allChiWords u.length l.length).filter fun χ =>
    threatRunM2 (s1, s2) (interleaveByChi χ u l)).length

private theorem filter_map_length_shuf {α β : Type} (f : α → β) (p : β → Bool) :
    ∀ (xs : List α), ((xs.map f).filter p).length = (xs.filter (fun x => p (f x))).length
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.filter]
    cases p (f x) <;> simp [filter_map_length_shuf f p xs]

private theorem countThreatShufflesFrom_nil_nil (s1 s2 : Nat) :
    countThreatShufflesFrom s1 s2 [] [] = 1 := by
  simp [countThreatShufflesFrom, allChiWords, interleaveByChi, threatRunM2]

private theorem filter_ext_shuf {α : Type} {p q : α → Bool} (h : ∀ x, p x = q x) (xs : List α) :
    xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.filter, h x, ih]

private theorem filter_false_length_shuf {α : Type} :
    ∀ (ws : List α), (ws.filter (fun _ => false)).length = 0
  | [] => rfl
  | _ :: ws => filter_false_length_shuf ws

private theorem countThreatShufflesFrom_cons_nil (s1 s2 : Nat) (x0 : DecorM2) (u' : List DecorM2) :
    countThreatShufflesFrom s1 s2 (x0 :: u') [] =
      match threatStepM2 (s1, s2) x0 with
      | none => 0
      | some (ns1, ns2) => countThreatShufflesFrom ns1 ns2 u' [] := by
  have hall_def : allChiWords (u'.length + 1) 0 = (allChiWords u'.length 0).map (true :: ·) := by
    simp [allChiWords]
  unfold countThreatShufflesFrom
  simp only [List.length_cons, List.length_nil, hall_def, filter_map_length_shuf]
  cases hst : threatStepM2 (s1, s2) x0 with
  | none =>
    rw [filter_ext_shuf (q := fun _ => false) (fun χ => by simp [interleaveByChi, threatRunM2, hst])]
    exact filter_false_length_shuf _
  | some p =>
    cases p with
    | mk ns1 ns2 =>
      dsimp only
      congr 1
      apply filter_ext_shuf
      intro χ
      simp [interleaveByChi, threatRunM2, hst]

private theorem countThreatShufflesFrom_nil_cons (s1 s2 : Nat) (y0 : DecorM2) (l' : List DecorM2) :
    countThreatShufflesFrom s1 s2 [] (y0 :: l') =
      match threatStepM2 (s1, s2) y0 with
      | none => 0
      | some (ns1, ns2) => countThreatShufflesFrom ns1 ns2 [] l' := by
  have hall_def : allChiWords 0 (l'.length + 1) = (allChiWords 0 l'.length).map (false :: ·) := by
    simp [allChiWords]
  unfold countThreatShufflesFrom
  simp only [List.length_nil, List.length_cons, hall_def, filter_map_length_shuf]
  cases hst : threatStepM2 (s1, s2) y0 with
  | none =>
    rw [filter_ext_shuf (q := fun _ => false) (fun χ => by simp [interleaveByChi, threatRunM2, hst])]
    exact filter_false_length_shuf _
  | some p =>
    cases p with
    | mk ns1 ns2 =>
      dsimp only
      congr 1
      apply filter_ext_shuf
      intro χ
      simp [interleaveByChi, threatRunM2, hst]

private theorem countThreatShufflesFrom_cons_cons (s1 s2 : Nat)
    (x0 : DecorM2) (u' : List DecorM2) (y0 : DecorM2) (l' : List DecorM2) :
    countThreatShufflesFrom s1 s2 (x0 :: u') (y0 :: l') =
      (match threatStepM2 (s1, s2) x0 with
       | none => 0
       | some (ns1, ns2) => countThreatShufflesFrom ns1 ns2 u' (y0 :: l')) +
      (match threatStepM2 (s1, s2) y0 with
       | none => 0
       | some (ns1, ns2) => countThreatShufflesFrom ns1 ns2 (x0 :: u') l') := by
  have hall_def : allChiWords (u'.length + 1) (l'.length + 1) =
      (allChiWords u'.length (l'.length + 1)).map (true :: ·) ++
      (allChiWords (u'.length + 1) l'.length).map (false :: ·) := by
    simp [allChiWords]
  unfold countThreatShufflesFrom
  simp only [List.length_cons, hall_def, List.filter_append, List.length_append,
    filter_map_length_shuf]
  congr 1
  · cases hst : threatStepM2 (s1, s2) x0 with
    | none =>
      rw [filter_ext_shuf (q := fun _ => false) (fun χ => by simp [interleaveByChi, threatRunM2, hst])]
      exact filter_false_length_shuf _
    | some p =>
      cases p with
      | mk ns1 ns2 =>
        dsimp only
        congr 1
        apply filter_ext_shuf
        intro χ
        simp [interleaveByChi, threatRunM2, hst]
  · cases hst : threatStepM2 (s1, s2) y0 with
    | none =>
      rw [filter_ext_shuf (q := fun _ => false) (fun χ => by simp [interleaveByChi, threatRunM2, hst])]
      exact filter_false_length_shuf _
    | some p =>
      cases p with
      | mk ns1 ns2 =>
        dsimp only
        congr 1
        apply filter_ext_shuf
        intro χ
        simp [interleaveByChi, threatRunM2, hst]

private theorem canonShuffleState_threat_bounds {maxLv ts1 ts2 bp rp : Nat}
    (hm : maxLv = 1 ∨ maxLv = 2) (h1 : ts1 ≤ 2) (h2 : ts2 ≤ 2) (uw lw : List Nat) :
    let st := canonShuffleState maxLv ts1 ts2 bp rp uw lw
    ts1 ≤ st.s1 ∧ st.s1 ≤ 2 ∧ ts2 ≤ st.s2 ∧ st.s2 ≤ 2 := by
  rcases hm with rfl | rfl <;> unfold canonShuffleState <;> dsimp only
  · by_cases hz : ts1 == 0
    · have : ts1 = 0 := eq_of_beq hz; subst this; simp; omega
    · have : ts1 ≠ 0 := fun e => hz (beq_iff_eq.mpr e); simp [hz]; omega
  · simp; omega

private theorem blue_threatStep_compat {maxLv s1 s2 st1 st2 : Nat} {x0 : DecorM2}
    (hm : maxLv = 1 ∨ maxLv = 2) (hb : isBlueDecorM2 x0 = true)
    (_hs1 : s1 ≤ st1) (_hst1 : st1 ≤ 2) (hs2 : s2 ≤ st2) (hst2 : st2 ≤ 2) :
    ∃ ns1 ns2,
      threatStepM2 (s1, s2) x0 = some (ns1, ns2) ∧
      ns1 ≤ (blueStepThreat st1 st2 (collapseLevel maxLv (decorLevelM2 x0))).1 ∧
      (blueStepThreat st1 st2 (collapseLevel maxLv (decorLevelM2 x0))).1 ≤ 2 ∧
      ns2 ≤ (blueStepThreat st1 st2 (collapseLevel maxLv (decorLevelM2 x0))).2 ∧
      (blueStepThreat st1 st2 (collapseLevel maxLv (decorLevelM2 x0))).2 ≤ 2 := by
  rcases hm with rfl | rfl <;> cases x0 <;>
    first
    | (exfalso; simp [isBlueDecorM2] at hb; done)
    | (refine ⟨_, _, rfl, ?_⟩;
       simp [decorLevelM2, collapseLevel, blueStepThreat] <;> omega)

private theorem red_threatStep_compat {maxLv s1 s2 st1 st2 ns1 ns2 : Nat} {y0 : DecorM2}
    (hm : maxLv = 1 ∨ maxLv = 2) (hr : isBlueDecorM2 y0 = false)
    (hs1 : s1 ≤ st1) (hst1 : st1 ≤ 2) (hs2 : s2 ≤ st2) (hst2 : st2 ≤ 2)
    (hstep : threatStepM2 (s1, s2) y0 = some (ns1, ns2)) :
    let l1 := collapseLevel maxLv (decorLevelM2 y0)
    redAllowed maxLv st1 l1 = true ∧
    ns1 ≤ (redStepThreat st1 st2 l1).1 ∧ (redStepThreat st1 st2 l1).1 ≤ 2 ∧
    ns2 ≤ (redStepThreat st1 st2 l1).2 ∧ (redStepThreat st1 st2 l1).2 ≤ 2 := by
  rcases hm with rfl | rfl <;> cases y0
  all_goals
    first
    | (exfalso; simp [isBlueDecorM2] at hr; done)
    | (dsimp only [threatStepM2] at hstep;
       injection hstep with hpair; injection hpair with e1 e2; subst e1 e2;
       simp [decorLevelM2, collapseLevel, redAllowed, redStepThreat]; omega)
    | (dsimp only [threatStepM2] at hstep;
       by_cases hc : s1 == 0;
       · simp [hc] at hstep
       · simp [hc] at hstep;
         have hne : s1 ≠ 0 := fun e => hc (beq_iff_eq.mpr e);
         rcases hstep with ⟨rfl, rfl⟩;
         simp [decorLevelM2, collapseLevel, redAllowed, redStepThreat]; omega)
    | (dsimp only [threatStepM2] at hstep;
       by_cases hc : s1 ≤ 1;
       · simp [hc] at hstep
       · simp [hc] at hstep;
         rcases hstep with ⟨rfl, rfl⟩;
         simp [decorLevelM2, collapseLevel, redAllowed, redStepThreat]; omega)

private theorem canon_blue_rp_idem (maxLv ts1 ts2 bs1 bs2 bp rp u1 : Nat)
    (uw uw' lw : List Nat) :
    let st := canonShuffleState maxLv ts1 ts2 bp rp uw lw
    canonShuffleState maxLv bs1 bs2 u1 st.rp uw' st.lWin =
      canonShuffleState maxLv bs1 bs2 u1 rp uw' lw := by
  unfold canonShuffleState
  dsimp only
  generalize lw.headD 0 = l1
  by_cases hl : l1 == 0
  · simp only [hl, ↓reduceIte]
  · simp only [hl, Bool.false_eq_true, ↓reduceIte]

private theorem canon_red_bp_idem (maxLv ts1 ts2 rs1 rs2 bp rp l1 : Nat)
    (uw lw lw' : List Nat) :
    let st := canonShuffleState maxLv ts1 ts2 bp rp uw lw
    canonShuffleState maxLv rs1 rs2 st.bp l1 st.uWin lw' =
      canonShuffleState maxLv rs1 rs2 bp l1 uw lw' := by
  unfold canonShuffleState
  dsimp only
  generalize uw.headD 0 = u1
  by_cases hu0 : u1 == 0
  · simp only [hu0, ↓reduceIte]
  · simp only [hu0, Bool.false_eq_true, ↓reduceIte]
    by_cases hu1 : u1 == 1
    · by_cases hbp2 : bp == 2
      · simp only [hu1, hbp2, Bool.and_self, ↓reduceIte, show (1 == 2) = false by rfl,
          Bool.and_false, Bool.false_eq_true]
      · simp only [hu1, hbp2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    · simp only [hu1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem checkShuffleNode_unpack {c : ShuffleCert1324} {nd : ShuffleNode1324}
    (hnode : checkShuffleNode c.maxLv c.k c.px c.qx c.py1 c.qy1 c.py2 c.qy2
      c.lamNum c.lamDen c.minKap c.maxKap c.tree nd = true) :
    c.minKap ≤ nd.kap ∧ nd.kap ≤ c.maxKap ∧
    ∃ bMax rTerm,
      checkChildrenMaxKap c.tree (blueNextStates c.maxLv nd.st) nd.bIdxs = some bMax ∧
      (redAllowed c.maxLv nd.st.s1 (nd.st.lWin.headD 0) = true →
        ∃ rMax,
          checkChildrenMaxKap c.tree (redNextStates c.maxLv nd.st) nd.rIdxs = some rMax ∧
          rTerm = wtScaledNum c.px c.qx c.py1 c.qy1 c.py2 c.qy2
            (redWtType nd.st.rp (nd.st.lWin.headD 0)) * rMax) ∧
      c.lamDen *
        (wtScaledNum c.px c.qx c.py1 c.qy1 c.py2 c.qy2
          (blueWtType nd.st.bp (nd.st.uWin.headD 0)) * bMax + rTerm) ≤
        c.lamNum * commonWtDen c.px c.py1 c.qy1 c.py2 * nd.kap := by
  unfold checkShuffleNode at hnode
  rw [Bool.and_eq_true, decide_eq_true_eq] at hnode
  obtain ⟨⟨hmin, hmax, _, _⟩, hrest⟩ := hnode
  refine ⟨hmin, hmax, ?_⟩
  cases hb : checkChildrenMaxKap c.tree (blueNextStates c.maxLv nd.st) nd.bIdxs with
  | none => rw [hb] at hrest; simp at hrest
  | some bMax =>
    rw [hb] at hrest; dsimp only at hrest
    by_cases hred : redAllowed c.maxLv nd.st.s1 (nd.st.lWin.headD 0) = true
    · simp only [hred, ↓reduceIte] at hrest
      cases hr : checkChildrenMaxKap c.tree (redNextStates c.maxLv nd.st) nd.rIdxs with
      | none => rw [hr] at hrest; simp at hrest
      | some rMax =>
        rw [hr] at hrest; dsimp only at hrest
        rw [decide_eq_true_eq] at hrest
        exact ⟨bMax, _, rfl, fun _ => ⟨rMax, rfl, rfl⟩, hrest⟩
    · have hrf : redAllowed c.maxLv nd.st.s1 (nd.st.lWin.headD 0) = false :=
        Bool.eq_false_iff.mpr hred
      simp only [hrf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hrest
      exact ⟨bMax, 0, rfl, fun ht => absurd ht hred, hrest⟩

private theorem noB1B2_tail {x0 : DecorM2} {u' : List DecorM2} (h : noB1B2 (x0 :: u') = true) :
    noB1B2 u' = true := by
  cases u' with
  | nil => rfl
  | cons x1 xs =>
    cases x0 <;> cases x1 <;>
      first | (exfalso; simp [noB1B2] at h; done) | simpa [noB1B2] using h

private theorem noR2R1_tail {y0 : DecorM2} {l' : List DecorM2} (h : noR2R1 (y0 :: l') = true) :
    noR2R1 l' = true := by
  cases l' with
  | nil => rfl
  | cons y1 ys =>
    cases y0 <;> cases y1 <;>
      first | (exfalso; simp [noR2R1] at h; done) | simpa [noR2R1] using h

/-- Core inductive Collatz–Wielandt transfer inequality across all `m = u.length + l.length` steps
of interleaving a `B1 B2`-free Blue tape `u` and an `R2 R1`-free Red tape `l`. -/
private theorem shuffle_transfer_aux (c : ShuffleCert1324)
    (hm_lv : c.maxLv = 1 ∨ c.maxLv = 2) (hk : 1 ≤ c.k)
    (hpx : 0 < c.px) (hpy1 : 0 < c.py1) (hqy1 : 0 < c.qy1) (hpy2 : 0 < c.py2)
    (hall : c.tree.all (checkShuffleNode c.maxLv c.k c.px c.qx c.py1 c.qy1 c.py2 c.qy2
      c.lamNum c.lamDen c.minKap c.maxKap c.tree) = true) :
    ∀ (m : Nat) (u l : List DecorM2),
      u.length + l.length = m →
      (∀ x ∈ u, isBlueDecorM2 x = true) →
      (∀ y ∈ l, isBlueDecorM2 y = false) →
      noB1B2 u = true →
      noR2R1 l = true →
      ∀ (s1 s2 ts1 ts2 bp rp : Nat) (idx : BIdx1324) (nd : ShuffleNode1324),
        s1 ≤ ts1 → ts1 ≤ 2 → s2 ≤ ts2 → ts2 ≤ 2 →
        c.tree.get idx = some nd →
        nd.st = canonShuffleState c.maxLv ts1 ts2 bp rp
          (padWindow c.k ((u.map decorLevelM2).map (collapseLevel c.maxLv)))
          (padWindow c.k ((l.map decorLevelM2).map (collapseLevel c.maxLv))) →
        c.minKap * c.lamDen ^ m *
          blueProdDen c.qx c.py1 c.qy1 c.qy2 bp ((u.map decorLevelM2).map (collapseLevel c.maxLv)) *
          redProdDen c.qx c.py1 c.qy1 c.qy2 rp ((l.map decorLevelM2).map (collapseLevel c.maxLv)) *
          countThreatShufflesFrom s1 s2 u l ≤
        nd.kap * c.lamNum ^ m *
          blueProdNum c.px c.py1 c.qy1 c.py2 bp ((u.map decorLevelM2).map (collapseLevel c.maxLv)) *
          redProdNum c.px c.py1 c.qy1 c.py2 rp ((l.map decorLevelM2).map (collapseLevel c.maxLv))
  | 0, u, l, hlen, _, _, _, _, s1, s2, _, _, bp, rp, idx, nd, _, _, _, _, hget, _ => by
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu hl
    have hnode := PTree1324.all_get hall hget
    obtain ⟨hmin, _, _⟩ := checkShuffleNode_unpack hnode
    simp [countThreatShufflesFrom_nil_nil, blueProdDen, redProdDen, blueProdNum, redProdNum]
    exact hmin
  | m' + 1, [], [], hlen, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp at hlen
  | m' + 1, x0 :: u', l, hlen, hblue, hred, hnoB, hnoR,
    s1, s2, ts1, ts2, bp, rp, idx, nd, hs1, hts1, hs2, hts2, hget, hst => by
    have hDw : 0 < commonWtDen c.px c.py1 c.qy1 c.py2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hpx hpy1) hqy1) hpy2
    have hnode := PTree1324.all_get hall hget
    obtain ⟨_, _, bMax, rTerm, hb_chk, hr_chk, hcw⟩ := checkShuffleNode_unpack hnode
    have hst_tb := canonShuffleState_threat_bounds hm_lv hts1 hts2
      (bp := bp) (rp := rp)
      (padWindow c.k (((x0 :: u').map decorLevelM2).map (collapseLevel c.maxLv)))
      (padWindow c.k ((l.map decorLevelM2).map (collapseLevel c.maxLv)))
    rw [← hst] at hst_tb
    have hs1_st : s1 ≤ nd.st.s1 := Nat.le_trans hs1 hst_tb.1
    have hst1_2 : nd.st.s1 ≤ 2 := hst_tb.2.1
    have hs2_st : s2 ≤ nd.st.s2 := Nat.le_trans hs2 hst_tb.2.2.1
    have hst2_2 : nd.st.s2 ≤ 2 := hst_tb.2.2.2

    -- Blue step helper (valid regardless of whether `l` is `[]` or `y0 :: l'`!)
    let u1 := collapseLevel c.maxLv (decorLevelM2 x0)
    let us' := (u'.map decorLevelM2).map (collapseLevel c.maxLv)
    let ls := (l.map decorLevelM2).map (collapseLevel c.maxLv)
    have hus_mem : ∀ z ∈ u1 :: us', z ∈ levelAlphabet c.maxLv := by
      intro z hz
      change z ∈ ((x0 :: u').map decorLevelM2).map (collapseLevel c.maxLv) at hz
      rw [List.mem_map] at hz; obtain ⟨_, h1, rfl⟩ := hz
      rw [List.mem_map] at h1; obtain ⟨x, hx, rfl⟩ := h1
      exact collapse_decor_mem_alphabet c.maxLv hm_lv x
    have hno12_us : no12Level (u1 :: us') = true :=
      no12Level_of_noB1B2 c.maxLv hm_lv hnoB hblue
    obtain ⟨hhead_u, un, hun_mem, hpad_u', hnot12_u, _⟩ :=
      padWindow_shift_spec c.maxLv c.k hk u1 us' hus_mem
    have huWin_eq : nd.st.uWin = padWindow c.k (u1 :: us') := by rw [hst]; rfl
    have hlWin_eq : nd.st.lWin = padWindow c.k ls := by rw [hst]; rfl
    have huWin_head : nd.st.uWin.headD 0 = u1 := by rw [huWin_eq]; exact hhead_u
    have hbp_eq : nd.st.bp = (if u1 == 0 then 0 else if u1 == 1 && bp == 2 then 1 else bp) := by
      have h1 : nd.st.bp = (if nd.st.uWin.headD 0 == 0 then 0 else if nd.st.uWin.headD 0 == 1 && bp == 2 then 1 else bp) := by
        rw [hst]; rfl
      rw [h1, huWin_head]

    obtain ⟨ns1_b, ns2_b, hstep_b, hns1_b, hbs1_2, hns2_b, hbs2_2⟩ :=
      blue_threatStep_compat hm_lv (hblue x0 List.mem_cons_self) hs1_st hst1_2 hs2_st hst2_2
    let bs1 := (blueStepThreat nd.st.s1 nd.st.s2 u1).1
    let bs2 := (blueStepThreat nd.st.s1 nd.st.s2 u1).2
    have req_b_mem : canonShuffleState c.maxLv bs1 bs2 u1 rp (padWindow c.k us') (padWindow c.k ls) ∈
        blueNextStates c.maxLv nd.st := by
      unfold blueNextStates
      dsimp only
      rw [huWin_head]
      rw [List.mem_map]
      refine ⟨un, ?_, ?_⟩
      · rw [List.mem_filter]
        refine ⟨hun_mem, ?_⟩
        rw [huWin_eq]
        exact hnot12_u hno12_us
      · have htail_eq : nd.st.uWin.drop 1 ++ [un] = padWindow c.k us' := by
          rw [huWin_eq, hpad_u']
        rw [htail_eq]
        have hidem := canon_blue_rp_idem c.maxLv ts1 ts2 bs1 bs2 bp rp u1
          (padWindow c.k (((x0 :: u').map decorLevelM2).map (collapseLevel c.maxLv)))
          (padWindow c.k us')
          (padWindow c.k ((l.map decorLevelM2).map (collapseLevel c.maxLv)))
        dsimp only at hidem
        rw [← hst] at hidem
        exact hidem
    obtain ⟨idx_b, nd_b, hget_b, hst_b, hkap_b⟩ := checkChildrenMaxKap_spec hb_chk _ req_b_mem
    have hblue_u' : ∀ x ∈ u', isBlueDecorM2 x = true :=
      fun x hx => hblue x (List.mem_cons_of_mem x0 hx)
    have hnoB' : noB1B2 u' = true := noB1B2_tail hnoB
    have ih_b := shuffle_transfer_aux c hm_lv hk hpx hpy1 hqy1 hpy2 hall
      m' u' l (by simp at hlen; omega) hblue_u' hred hnoB' hnoR
      ns1_b ns2_b bs1 bs2 u1 rp idx_b nd_b hns1_b hbs1_2 hns2_b hbs2_2 hget_b hst_b

    -- Scale `ih_b` by `Dw * c.lamDen * stepDomDen(bWt)`:
    let Dw := commonWtDen c.px c.py1 c.qy1 c.py2
    let bWt := blueWtType nd.st.bp u1
    have hb_step_ineq :
        Dw * (c.minKap * c.lamDen ^ (m' + 1) *
          blueProdDen c.qx c.py1 c.qy1 c.qy2 bp (u1 :: us') *
          redProdDen c.qx c.py1 c.qy1 c.qy2 rp ls *
          countThreatShufflesFrom ns1_b ns2_b u' l) ≤
        c.lamDen * (wtScaledNum c.px c.qx c.py1 c.qy1 c.py2 c.qy2 bWt * bMax) *
          (c.lamNum ^ m' *
            blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') *
            redProdNum c.px c.py1 c.qy1 c.py2 rp ls) := by
      have h1 := Nat.mul_le_mul_left (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 bWt) ih_b
      have h2 : nd_b.kap * c.lamNum ^ m' *
          blueProdNum c.px c.py1 c.qy1 c.py2 u1 us' *
          redProdNum c.px c.py1 c.qy1 c.py2 rp ls ≤
        bMax * c.lamNum ^ m' *
          blueProdNum c.px c.py1 c.qy1 c.py2 u1 us' *
          redProdNum c.px c.py1 c.qy1 c.py2 rp ls :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkap_b))
      have h3 := Nat.le_trans h1
        (Nat.mul_le_mul_left (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 bWt) h2)
      have hbDen_def : blueProdDen c.qx c.py1 c.qy1 c.qy2 bp (u1 :: us') =
          stepDomDen c.qx c.py1 c.qy1 c.qy2 bWt * blueProdDen c.qx c.py1 c.qy1 c.qy2 u1 us' := by
        simp only [blueProdDen, bWt, hbp_eq]
      have hbNum_def : blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') =
          stepDomNum c.px c.py1 c.qy1 c.py2 bWt * blueProdNum c.px c.py1 c.qy1 c.py2 u1 us' := by
        simp only [blueProdNum, bWt, hbp_eq]
      have hlhs : (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 bWt) *
          (c.minKap * c.lamDen ^ m' *
            blueProdDen c.qx c.py1 c.qy1 c.qy2 u1 us' *
            redProdDen c.qx c.py1 c.qy1 c.qy2 rp ls *
            countThreatShufflesFrom ns1_b ns2_b u' l) =
          Dw * (c.minKap * c.lamDen ^ (m' + 1) *
            blueProdDen c.qx c.py1 c.qy1 c.qy2 bp (u1 :: us') *
            redProdDen c.qx c.py1 c.qy1 c.qy2 rp ls *
            countThreatShufflesFrom ns1_b ns2_b u' l) := by
        rw [hbDen_def, Nat.pow_succ]
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      have hrhs : (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 bWt) *
          (bMax * c.lamNum ^ m' *
            blueProdNum c.px c.py1 c.qy1 c.py2 u1 us' *
            redProdNum c.px c.py1 c.qy1 c.py2 rp ls) =
          c.lamDen * (wtScaledNum c.px c.qx c.py1 c.qy1 c.py2 c.qy2 bWt * bMax) *
            (c.lamNum ^ m' *
              blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') *
              redProdNum c.px c.py1 c.qy1 c.py2 rp ls) := by
        rw [hbNum_def]
        have hswap : (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 bWt) =
            c.lamDen * (Dw * stepDomDen c.qx c.py1 c.qy1 c.qy2 bWt) := by
          simp only [Nat.mul_assoc, Nat.mul_comm]
        rw [hswap, ← wtScaledNum_mul_stepDomNum c.px c.qx c.py1 c.qy1 c.py2 c.qy2 bWt]
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      change (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 bWt) *
          (c.minKap * c.lamDen ^ m' *
            blueProdDen c.qx c.py1 c.qy1 c.qy2 u1 us' *
            redProdDen c.qx c.py1 c.qy1 c.qy2 rp ls *
            countThreatShufflesFrom ns1_b ns2_b u' l) ≤
          (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 bWt) *
          (bMax * c.lamNum ^ m' *
            blueProdNum c.px c.py1 c.qy1 c.py2 u1 us' *
            redProdNum c.px c.py1 c.qy1 c.py2 rp ls) at h3
      rw [hlhs, hrhs] at h3
      exact h3

    cases l with
    | nil =>
      -- `l = []`: only Blue can step!
      have hcnt : countThreatShufflesFrom s1 s2 (x0 :: u') [] =
          countThreatShufflesFrom ns1_b ns2_b u' [] := by
        rw [countThreatShufflesFrom_cons_nil, hstep_b]
      apply Nat.le_of_mul_le_mul_left _ hDw
      change Dw * (c.minKap * c.lamDen ^ (m' + 1) *
        blueProdDen c.qx c.py1 c.qy1 c.qy2 bp (u1 :: us') *
        redProdDen c.qx c.py1 c.qy1 c.qy2 rp ls *
        countThreatShufflesFrom s1 s2 (x0 :: u') []) ≤
        Dw * (nd.kap * c.lamNum ^ (m' + 1) *
          blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') *
          redProdNum c.px c.py1 c.qy1 c.py2 rp ls)
      rw [hcnt]
      refine Nat.le_trans hb_step_ineq ?_
      have hcw_u1 : c.lamDen * (wtScaledNum c.px c.qx c.py1 c.qy1 c.py2 c.qy2 bWt * bMax + rTerm) ≤
          c.lamNum * Dw * nd.kap := by
        dsimp only [bWt, Dw]; rw [← huWin_head]; exact hcw
      have hle_cw : c.lamDen * (wtScaledNum c.px c.qx c.py1 c.qy1 c.py2 c.qy2 bWt * bMax) ≤
          c.lamNum * Dw * nd.kap :=
        Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) hcw_u1
      have hmul := Nat.mul_le_mul_right
        (c.lamNum ^ m' * blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') *
          redProdNum c.px c.py1 c.qy1 c.py2 rp ls) hle_cw
      refine Nat.le_trans hmul ?_
      rw [Nat.pow_succ]
      have heq : c.lamNum * Dw * nd.kap *
          (c.lamNum ^ m' * blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') *
            redProdNum c.px c.py1 c.qy1 c.py2 rp ls) =
          Dw * (nd.kap * (c.lamNum ^ m' * c.lamNum) *
            blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') *
            redProdNum c.px c.py1 c.qy1 c.py2 rp ls) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [heq]; exact Nat.le_refl _
    | cons y0 l' =>
      -- Both `x0 :: u'` and `y0 :: l'` are non-empty!
      let l1 := collapseLevel c.maxLv (decorLevelM2 y0)
      let ls' := (l'.map decorLevelM2).map (collapseLevel c.maxLv)
      have hls_def : ls = l1 :: ls' := rfl
      have hcnt_split : countThreatShufflesFrom s1 s2 (x0 :: u') (y0 :: l') =
          countThreatShufflesFrom ns1_b ns2_b u' (y0 :: l') +
          (match threatStepM2 (s1, s2) y0 with
           | none => 0
           | some (ns1_r, ns2_r) => countThreatShufflesFrom ns1_r ns2_r (x0 :: u') l') := by
        rw [countThreatShufflesFrom_cons_cons, hstep_b]
      -- Bound the Red branch!
      have hr_step_ineq :
          Dw * (c.minKap * c.lamDen ^ (m' + 1) *
            blueProdDen c.qx c.py1 c.qy1 c.qy2 bp (u1 :: us') *
            redProdDen c.qx c.py1 c.qy1 c.qy2 rp ls *
            (match threatStepM2 (s1, s2) y0 with
             | none => 0
             | some (ns1_r, ns2_r) => countThreatShufflesFrom ns1_r ns2_r (x0 :: u') l')) ≤
          c.lamDen * rTerm *
            (c.lamNum ^ m' *
              blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') *
              redProdNum c.px c.py1 c.qy1 c.py2 rp ls) := by
        cases hstep_r : threatStepM2 (s1, s2) y0 with
        | none => simp
        | some pr =>
          cases pr with
          | mk ns1_r ns2_r =>
            dsimp only
            obtain ⟨hallowed, hns1_r, hrs1_2, hns2_r, hrs2_2⟩ :=
              red_threatStep_compat hm_lv (hred y0 List.mem_cons_self)
                hs1_st hst1_2 hs2_st hst2_2 hstep_r
            have hls_mem : ∀ z ∈ l1 :: ls', z ∈ levelAlphabet c.maxLv := by
              intro z hz
              change z ∈ ((y0 :: l').map decorLevelM2).map (collapseLevel c.maxLv) at hz
              rw [List.mem_map] at hz; obtain ⟨_, h1, rfl⟩ := hz
              rw [List.mem_map] at h1; obtain ⟨y, hy, rfl⟩ := h1
              exact collapse_decor_mem_alphabet c.maxLv hm_lv y
            have hno21_ls : no21Level (l1 :: ls') = true :=
              no21Level_of_noR2R1 c.maxLv hm_lv hnoR hred
            obtain ⟨hhead_l, ln, hln_mem, hpad_l', _, hnot21_l⟩ :=
              padWindow_shift_spec c.maxLv c.k hk l1 ls' hls_mem
            have hlWin_head : nd.st.lWin.headD 0 = l1 := by
              rw [hlWin_eq, hls_def]; exact hhead_l
            have hrp_eq : nd.st.rp = (if l1 == 0 then 0 else rp) := by
              have h1 : nd.st.rp = (if nd.st.lWin.headD 0 == 0 then 0 else rp) := by
                rw [hst]; rfl
              rw [h1, hlWin_head]
            have hallowed' : redAllowed c.maxLv nd.st.s1 (nd.st.lWin.headD 0) = true := by
              rw [hlWin_head]; exact hallowed
            obtain ⟨rMax, hr_max_chk, hrTerm_eq⟩ := hr_chk hallowed'
            rw [hlWin_head] at hrTerm_eq
            let rs1 := (redStepThreat nd.st.s1 nd.st.s2 l1).1
            let rs2 := (redStepThreat nd.st.s1 nd.st.s2 l1).2
            have req_r_mem :
                canonShuffleState c.maxLv rs1 rs2 bp l1
                  (padWindow c.k (u1 :: us')) (padWindow c.k ls') ∈
                redNextStates c.maxLv nd.st := by
              unfold redNextStates
              dsimp only
              rw [hlWin_head, List.mem_map]
              refine ⟨ln, ?_, ?_⟩
              · rw [List.mem_filter]
                refine ⟨hln_mem, ?_⟩
                rw [hlWin_eq, hls_def]
                exact hnot21_l hno21_ls
              · have htail_eq : nd.st.lWin.drop 1 ++ [ln] = padWindow c.k ls' := by
                  rw [hlWin_eq, hls_def, hpad_l']
                rw [htail_eq]
                have hidem := canon_red_bp_idem c.maxLv ts1 ts2 rs1 rs2 bp rp l1
                  (padWindow c.k (((x0 :: u').map decorLevelM2).map (collapseLevel c.maxLv)))
                  (padWindow c.k (((y0 :: l').map decorLevelM2).map (collapseLevel c.maxLv)))
                  (padWindow c.k ls')
                dsimp only at hidem
                rw [← hst] at hidem
                exact hidem
            obtain ⟨idx_r, nd_r, hget_r, hst_r, hkap_r⟩ :=
              checkChildrenMaxKap_spec hr_max_chk _ req_r_mem
            have hred_l' : ∀ y ∈ l', isBlueDecorM2 y = false :=
              fun y hy => hred y (List.mem_cons_of_mem y0 hy)
            have hnoR' : noR2R1 l' = true := noR2R1_tail hnoR
            have ih_r := shuffle_transfer_aux c hm_lv hk hpx hpy1 hqy1 hpy2 hall
              m' (x0 :: u') l' (by simp at hlen ⊢; omega) hblue hred_l' hnoB hnoR'
              ns1_r ns2_r rs1 rs2 bp l1 idx_r nd_r hns1_r hrs1_2 hns2_r hrs2_2 hget_r hst_r
            let rWt := redWtType nd.st.rp l1
            have h1 := Nat.mul_le_mul_left (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt) ih_r
            have h2 : nd_r.kap * c.lamNum ^ m' *
                blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') *
                redProdNum c.px c.py1 c.qy1 c.py2 l1 ls' ≤
              rMax * c.lamNum ^ m' *
                blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') *
                redProdNum c.px c.py1 c.qy1 c.py2 l1 ls' :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkap_r))
            have h3 := Nat.le_trans h1
              (Nat.mul_le_mul_left (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt) h2)
            have hrDen_def : redProdDen c.qx c.py1 c.qy1 c.qy2 rp ls =
                stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt * redProdDen c.qx c.py1 c.qy1 c.qy2 l1 ls' := by
              rw [hls_def]; simp only [redProdDen, rWt, hrp_eq]
            have hrNum_def : redProdNum c.px c.py1 c.qy1 c.py2 rp ls =
                stepDomNum c.px c.py1 c.qy1 c.py2 rWt * redProdNum c.px c.py1 c.qy1 c.py2 l1 ls' := by
              rw [hls_def]; simp only [redProdNum, rWt, hrp_eq]
            have hlhs : (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt) *
                (c.minKap * c.lamDen ^ m' *
                  blueProdDen c.qx c.py1 c.qy1 c.qy2 bp (u1 :: us') *
                  redProdDen c.qx c.py1 c.qy1 c.qy2 l1 ls' *
                  countThreatShufflesFrom ns1_r ns2_r (x0 :: u') l') =
                Dw * (c.minKap * c.lamDen ^ (m' + 1) *
                  blueProdDen c.qx c.py1 c.qy1 c.qy2 bp (u1 :: us') *
                  redProdDen c.qx c.py1 c.qy1 c.qy2 rp ls *
                  countThreatShufflesFrom ns1_r ns2_r (x0 :: u') l') := by
              rw [hrDen_def, Nat.pow_succ]
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            have hrhs : (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt) *
                (rMax * c.lamNum ^ m' *
                  blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') *
                  redProdNum c.px c.py1 c.qy1 c.py2 l1 ls') =
                c.lamDen * rTerm *
                  (c.lamNum ^ m' *
                    blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') *
                    redProdNum c.px c.py1 c.qy1 c.py2 rp ls) := by
              rw [hrNum_def, hrTerm_eq]
              have hswap : (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt) =
                  c.lamDen * (Dw * stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt) := by
                simp only [Nat.mul_assoc, Nat.mul_comm]
              rw [hswap, ← wtScaledNum_mul_stepDomNum c.px c.qx c.py1 c.qy1 c.py2 c.qy2 rWt]
              dsimp only [rWt]
              simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            change (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt) *
                (c.minKap * c.lamDen ^ m' *
                  blueProdDen c.qx c.py1 c.qy1 c.qy2 bp (u1 :: us') *
                  redProdDen c.qx c.py1 c.qy1 c.qy2 l1 ls' *
                  countThreatShufflesFrom ns1_r ns2_r (x0 :: u') l') ≤
                (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt) *
                (rMax * c.lamNum ^ m' *
                  blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') *
                  redProdNum c.px c.py1 c.qy1 c.py2 l1 ls') at h3
            rw [hlhs, hrhs] at h3
            exact h3
      -- Add `hb_step_ineq` and `hr_step_ineq`, apply `hcw`, and cancel `0 < Dw`!
      apply Nat.le_of_mul_le_mul_left _ hDw
      change Dw * (c.minKap * c.lamDen ^ (m' + 1) *
        blueProdDen c.qx c.py1 c.qy1 c.qy2 bp (u1 :: us') *
        redProdDen c.qx c.py1 c.qy1 c.qy2 rp ls *
        countThreatShufflesFrom s1 s2 (x0 :: u') (y0 :: l')) ≤
        Dw * (nd.kap * c.lamNum ^ (m' + 1) *
          blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') *
          redProdNum c.px c.py1 c.qy1 c.py2 rp ls)
      rw [hcnt_split, Nat.mul_add, Nat.mul_add]
      refine Nat.le_trans (Nat.add_le_add hb_step_ineq hr_step_ineq) ?_
      rw [← Nat.add_mul, ← Nat.mul_add]
      have hcw_u1 : c.lamDen * (wtScaledNum c.px c.qx c.py1 c.qy1 c.py2 c.qy2 bWt * bMax + rTerm) ≤
          c.lamNum * Dw * nd.kap := by
        dsimp only [bWt, Dw]; rw [← huWin_head]; exact hcw
      have hmul := Nat.mul_le_mul_right
        (c.lamNum ^ m' * blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') *
          redProdNum c.px c.py1 c.qy1 c.py2 rp ls) hcw_u1
      refine Nat.le_trans hmul ?_
      rw [Nat.pow_succ]
      have heq : c.lamNum * Dw * nd.kap *
          (c.lamNum ^ m' * blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') *
            redProdNum c.px c.py1 c.qy1 c.py2 rp ls) =
          Dw * (nd.kap * (c.lamNum ^ m' * c.lamNum) *
            blueProdNum c.px c.py1 c.qy1 c.py2 bp (u1 :: us') *
            redProdNum c.px c.py1 c.qy1 c.py2 rp ls) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      rw [heq]; exact Nat.le_refl _
  | m' + 1, [], y0 :: l', hlen, hblue, hred, hnoB, hnoR,
    s1, s2, ts1, ts2, bp, rp, idx, nd, hs1, hts1, hs2, hts2, hget, hst => by
    -- `u = []`, `l = y0 :: l'`: only Red can step!
    have hDw : 0 < commonWtDen c.px c.py1 c.qy1 c.py2 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hpx hpy1) hqy1) hpy2
    have hnode := PTree1324.all_get hall hget
    obtain ⟨_, _, bMax, rTerm, _, hr_chk, hcw⟩ := checkShuffleNode_unpack hnode
    have hst_tb := canonShuffleState_threat_bounds hm_lv hts1 hts2
      (bp := bp) (rp := rp)
      (padWindow c.k (([] : List DecorM2).map decorLevelM2 |>.map (collapseLevel c.maxLv)))
      (padWindow c.k (((y0 :: l').map decorLevelM2).map (collapseLevel c.maxLv)))
    rw [← hst] at hst_tb
    have hs1_st : s1 ≤ nd.st.s1 := Nat.le_trans hs1 hst_tb.1
    have hst1_2 : nd.st.s1 ≤ 2 := hst_tb.2.1
    have hs2_st : s2 ≤ nd.st.s2 := Nat.le_trans hs2 hst_tb.2.2.1
    have hst2_2 : nd.st.s2 ≤ 2 := hst_tb.2.2.2

    let l1 := collapseLevel c.maxLv (decorLevelM2 y0)
    let ls' := (l'.map decorLevelM2).map (collapseLevel c.maxLv)
    rw [countThreatShufflesFrom_nil_cons]
    cases hstep_r : threatStepM2 (s1, s2) y0 with
    | none => simp
    | some pr =>
      cases pr with
      | mk ns1_r ns2_r =>
        dsimp only
        obtain ⟨hallowed, hns1_r, hrs1_2, hns2_r, hrs2_2⟩ :=
          red_threatStep_compat hm_lv (hred y0 List.mem_cons_self)
            hs1_st hst1_2 hs2_st hst2_2 hstep_r
        have hls_mem : ∀ z ∈ l1 :: ls', z ∈ levelAlphabet c.maxLv := by
          intro z hz
          change z ∈ ((y0 :: l').map decorLevelM2).map (collapseLevel c.maxLv) at hz
          rw [List.mem_map] at hz; obtain ⟨_, h1, rfl⟩ := hz
          rw [List.mem_map] at h1; obtain ⟨y, hy, rfl⟩ := h1
          exact collapse_decor_mem_alphabet c.maxLv hm_lv y
        have hno21_ls : no21Level (l1 :: ls') = true :=
          no21Level_of_noR2R1 c.maxLv hm_lv hnoR hred
        obtain ⟨hhead_l, ln, hln_mem, hpad_l', _, hnot21_l⟩ :=
          padWindow_shift_spec c.maxLv c.k hk l1 ls' hls_mem
        have hlWin_eq : nd.st.lWin = padWindow c.k (l1 :: ls') := by rw [hst]; rfl
        have hlWin_head : nd.st.lWin.headD 0 = l1 := by rw [hlWin_eq]; exact hhead_l
        have hrp_eq : nd.st.rp = (if l1 == 0 then 0 else rp) := by
          have h1 : nd.st.rp = (if nd.st.lWin.headD 0 == 0 then 0 else rp) := by
            rw [hst]; rfl
          rw [h1, hlWin_head]
        have hallowed' : redAllowed c.maxLv nd.st.s1 (nd.st.lWin.headD 0) = true := by
          rw [hlWin_head]; exact hallowed
        obtain ⟨rMax, hr_max_chk, hrTerm_eq⟩ := hr_chk hallowed'
        rw [hlWin_head] at hrTerm_eq
        let rs1 := (redStepThreat nd.st.s1 nd.st.s2 l1).1
        let rs2 := (redStepThreat nd.st.s1 nd.st.s2 l1).2
        have req_r_mem :
            canonShuffleState c.maxLv rs1 rs2 bp l1 (padWindow c.k []) (padWindow c.k ls') ∈
            redNextStates c.maxLv nd.st := by
          unfold redNextStates
          dsimp only
          rw [hlWin_head, List.mem_map]
          refine ⟨ln, ?_, ?_⟩
          · rw [List.mem_filter]
            refine ⟨hln_mem, ?_⟩
            rw [hlWin_eq]
            exact hnot21_l hno21_ls
          · have htail_eq : nd.st.lWin.drop 1 ++ [ln] = padWindow c.k ls' := by
              rw [hlWin_eq, hpad_l']
            rw [htail_eq]
            have hidem := canon_red_bp_idem c.maxLv ts1 ts2 rs1 rs2 bp rp l1
              (padWindow c.k (([] : List DecorM2).map decorLevelM2 |>.map (collapseLevel c.maxLv)))
              (padWindow c.k (((y0 :: l').map decorLevelM2).map (collapseLevel c.maxLv)))
              (padWindow c.k ls')
            dsimp only at hidem
            rw [← hst] at hidem
            exact hidem
        obtain ⟨idx_r, nd_r, hget_r, hst_r, hkap_r⟩ :=
          checkChildrenMaxKap_spec hr_max_chk _ req_r_mem
        have hred_l' : ∀ y ∈ l', isBlueDecorM2 y = false :=
          fun y hy => hred y (List.mem_cons_of_mem y0 hy)
        have hnoR' : noR2R1 l' = true := noR2R1_tail hnoR
        have ih_r := shuffle_transfer_aux c hm_lv hk hpx hpy1 hqy1 hpy2 hall
          m' [] l' (by simp at hlen ⊢; omega) hblue hred_l' hnoB hnoR'
          ns1_r ns2_r rs1 rs2 bp l1 idx_r nd_r hns1_r hrs1_2 hns2_r hrs2_2 hget_r hst_r
        let Dw := commonWtDen c.px c.py1 c.qy1 c.py2
        let rWt := redWtType nd.st.rp l1
        apply Nat.le_of_mul_le_mul_left _ hDw
        have h1 := Nat.mul_le_mul_left (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt) ih_r
        have h2 : nd_r.kap * c.lamNum ^ m' *
            blueProdNum c.px c.py1 c.qy1 c.py2 bp [] *
            redProdNum c.px c.py1 c.qy1 c.py2 l1 ls' ≤
          rMax * c.lamNum ^ m' *
            blueProdNum c.px c.py1 c.qy1 c.py2 bp [] *
            redProdNum c.px c.py1 c.qy1 c.py2 l1 ls' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkap_r))
        have h3 := Nat.le_trans h1
          (Nat.mul_le_mul_left (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt) h2)
        have hrDen_def : redProdDen c.qx c.py1 c.qy1 c.qy2 rp (l1 :: ls') =
            stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt * redProdDen c.qx c.py1 c.qy1 c.qy2 l1 ls' := by
          simp only [redProdDen, rWt, hrp_eq]
        have hrNum_def : redProdNum c.px c.py1 c.qy1 c.py2 rp (l1 :: ls') =
            stepDomNum c.px c.py1 c.qy1 c.py2 rWt * redProdNum c.px c.py1 c.qy1 c.py2 l1 ls' := by
          simp only [redProdNum, rWt, hrp_eq]
        change Dw * (c.minKap * c.lamDen ^ (m' + 1) *
          blueProdDen c.qx c.py1 c.qy1 c.qy2 bp [] *
          redProdDen c.qx c.py1 c.qy1 c.qy2 rp (l1 :: ls') *
          countThreatShufflesFrom ns1_r ns2_r [] l') ≤
          Dw * (nd.kap * c.lamNum ^ (m' + 1) *
            blueProdNum c.px c.py1 c.qy1 c.py2 bp [] *
            redProdNum c.px c.py1 c.qy1 c.py2 rp (l1 :: ls'))
        have hlhs : (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt) *
            (c.minKap * c.lamDen ^ m' *
              blueProdDen c.qx c.py1 c.qy1 c.qy2 bp [] *
              redProdDen c.qx c.py1 c.qy1 c.qy2 l1 ls' *
              countThreatShufflesFrom ns1_r ns2_r [] l') =
            Dw * (c.minKap * c.lamDen ^ (m' + 1) *
              blueProdDen c.qx c.py1 c.qy1 c.qy2 bp [] *
              redProdDen c.qx c.py1 c.qy1 c.qy2 rp (l1 :: ls') *
              countThreatShufflesFrom ns1_r ns2_r [] l') := by
          rw [hrDen_def, Nat.pow_succ]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        have hrhs : (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt) *
            (rMax * c.lamNum ^ m' *
              blueProdNum c.px c.py1 c.qy1 c.py2 bp [] *
              redProdNum c.px c.py1 c.qy1 c.py2 l1 ls') =
            c.lamDen * rTerm *
              (c.lamNum ^ m' *
                blueProdNum c.px c.py1 c.qy1 c.py2 bp [] *
                redProdNum c.px c.py1 c.qy1 c.py2 rp (l1 :: ls')) := by
          rw [hrNum_def, hrTerm_eq]
          have hswap : (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt) =
              c.lamDen * (Dw * stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt) := by
            simp only [Nat.mul_assoc, Nat.mul_comm]
          rw [hswap, ← wtScaledNum_mul_stepDomNum c.px c.qx c.py1 c.qy1 c.py2 c.qy2 rWt]
          dsimp only [rWt]
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        change (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt) *
            (c.minKap * c.lamDen ^ m' *
              blueProdDen c.qx c.py1 c.qy1 c.qy2 bp [] *
              redProdDen c.qx c.py1 c.qy1 c.qy2 l1 ls' *
              countThreatShufflesFrom ns1_r ns2_r [] l') ≤
            (Dw * c.lamDen * stepDomDen c.qx c.py1 c.qy1 c.qy2 rWt) *
            (rMax * c.lamNum ^ m' *
              blueProdNum c.px c.py1 c.qy1 c.py2 bp [] *
              redProdNum c.px c.py1 c.qy1 c.py2 l1 ls') at h3
        rw [hlhs, hrhs] at h3
        refine Nat.le_trans h3 ?_
        have hle_cw : c.lamDen * rTerm ≤ c.lamNum * Dw * nd.kap := by
          have : c.lamDen * rTerm ≤
              c.lamDen * (wtScaledNum c.px c.qx c.py1 c.qy1 c.py2 c.qy2
                (blueWtType nd.st.bp (nd.st.uWin.headD 0)) * bMax + rTerm) :=
            Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
          exact Nat.le_trans this hcw
        have hmul := Nat.mul_le_mul_right
          (c.lamNum ^ m' * blueProdNum c.px c.py1 c.qy1 c.py2 bp [] *
            redProdNum c.px c.py1 c.qy1 c.py2 rp (l1 :: ls')) hle_cw
        refine Nat.le_trans hmul ?_
        rw [Nat.pow_succ]
        have heq : c.lamNum * Dw * nd.kap *
            (c.lamNum ^ m' * blueProdNum c.px c.py1 c.qy1 c.py2 bp [] *
              redProdNum c.px c.py1 c.qy1 c.py2 rp (l1 :: ls')) =
            Dw * (nd.kap * (c.lamNum ^ m' * c.lamNum) *
              blueProdNum c.px c.py1 c.qy1 c.py2 bp [] *
              redProdNum c.px c.py1 c.qy1 c.py2 rp (l1 :: ls')) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        rw [heq]; exact Nat.le_refl _

private theorem padWindow_length (k : Nat) (xs : List Nat) :
    (padWindow k xs).length = k := by
  unfold padWindow
  rw [List.length_take]
  simp

private theorem padWindow_mem_alphabet {maxLv : Nat} (k : Nat) {xs : List Nat}
    (hmem : ∀ x ∈ xs, x ∈ levelAlphabet maxLv) :
    ∀ x ∈ padWindow k xs, x ∈ levelAlphabet maxLv := by
  intro x hx
  unfold padWindow at hx
  have h1 := List.mem_of_mem_take hx
  rw [List.mem_append] at h1
  rcases h1 with hxs | hrep
  · exact hmem x hxs
  · rw [List.mem_replicate] at hrep
    rw [hrep.2]; exact zero_mem_alphabet maxLv

private theorem collapse_stats_weight_eq {maxLv px py1 py2 : Nat}
    (hm : maxLv = 1 ∨ maxLv = 2) (h1 : maxLv = 1 → py1 = py2) (lvs : List Nat) :
    let sc := levelTapeStatsAux 0 (lvs.map (collapseLevel maxLv))
    let s  := levelTapeStatsAux 0 lvs
    px ^ sc.1 * py1 ^ sc.2.1 * py2 ^ sc.2.2 = px ^ s.1 * py1 ^ s.2.1 * py2 ^ s.2.2 := by
  dsimp only
  rcases hm with hlv1 | hlv2
  · have hpy : py1 = py2 := h1 hlv1
    rw [hlv1, ← hpy]
    have hcol := levelTapeStatsAux_collapse1 lvs 0
    simp only [beq_self_eq_true, ↓reduceIte] at hcol
    rw [hcol.1, hcol.2.1, hcol.2.2, Nat.pow_zero, Nat.mul_one, Nat.pow_add, Nat.mul_assoc]
  · rw [hlv2]
    have hid : lvs.map (collapseLevel 2) = lvs := by
      induction lvs with
      | nil => rfl
      | cons a as ih => simp only [List.map_cons]; exact congrArg _ ih
    rw [hid]

/-- Per-domino weighted shuffle bound certified by `checkShuffleCert c = true`:
for every domino `(nRed, q)` of size `n`,
`c.minKap * (c.lamDen * c.qx * c.qy1 * c.qy2)^n * validShufflesM2 n nRed q ≤`
`c.maxKap * c.lamNum^n * scaledDominoWeightM2 c.px c.qx c.py1 c.qy1 c.py2 c.qy2 n nRed q`. -/
theorem ShuffleCert1324.domino_shuffles_bound (c : ShuffleCert1324)
    (hcert : checkShuffleCert c = true) {n nRed : Nat} {q : List Nat}
    (hdom : IsDomino n nRed q) :
    c.minKap * (c.lamDen * c.qx * c.qy1 * c.qy2) ^ n * validShufflesM2 n nRed q ≤
      c.maxKap * c.lamNum ^ n *
        scaledDominoWeightM2 c.px c.qx c.py1 c.qy1 c.py2 c.qy2 n nRed q := by
  unfold checkShuffleCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨hdec, hinit, hall⟩ := hcert
  have hm_lv := hdec.1
  have hk := hdec.2.1
  have hpx := hdec.2.2.1
  have hpy1 := hdec.2.2.2.2.1
  have hqy1 := hdec.2.2.2.2.2.1
  have hpy2 := hdec.2.2.2.2.2.2.1
  have hlv1_eq := hdec.2.2.2.2.2.2.2.2.1
  let u := dominoBlueTapeM2 n nRed q
  let l := dominoRedTapeM2 nRed q
  have hu_len : u.length = n - nRed := by simp [u, dominoBlueTapeM2]
  have hl_len : l.length = nRed := by simp [l, dominoRedTapeM2]
  have hnred_le : nRed ≤ n := hdom.1
  have hsum_len : u.length + l.length = n := by omega
  have hblue_u : ∀ x ∈ u, isBlueDecorM2 x = true := by
    have h := dominoBlueTapeM2_allBlue hdom
    rw [List.all_eq_true] at h; exact h
  have hred_l : ∀ y ∈ l, isBlueDecorM2 y = false := by
    have h := dominoRedTapeM2_allRed hdom
    rw [List.all_eq_true] at h
    intro y hy
    have hny := h y hy
    simpa using hny
  have hnoB : noB1B2 u = true := dominoBlueTapeM2_noB1B2 hdom
  have hnoR : noR2R1 l = true := dominoRedTapeM2_noR2R1 hdom

  let us := (u.map decorLevelM2).map (collapseLevel c.maxLv)
  let ls := (l.map decorLevelM2).map (collapseLevel c.maxLv)
  have hus_mem : ∀ x ∈ us, x ∈ levelAlphabet c.maxLv := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨_, h1, rfl⟩ := hx
    rw [List.mem_map] at h1; obtain ⟨z, _, rfl⟩ := h1
    exact collapse_decor_mem_alphabet c.maxLv hm_lv z
  have hls_mem : ∀ x ∈ ls, x ∈ levelAlphabet c.maxLv := by
    intro x hx; rw [List.mem_map] at hx; obtain ⟨_, h1, rfl⟩ := hx
    rw [List.mem_map] at h1; obtain ⟨z, _, rfl⟩ := h1
    exact collapse_decor_mem_alphabet c.maxLv hm_lv z
  have hus_no12 : no12Level us = true := no12Level_of_noB1B2 c.maxLv hm_lv hnoB hblue_u
  have hls_no21 : no21Level ls = true := no21Level_of_noR2R1 c.maxLv hm_lv hnoR hred_l

  let uw := padWindow c.k us
  let lw := padWindow c.k ls
  have huw_in : uw ∈ allValidBlueWindows c.maxLv c.k :=
    allValidBlueWindows_mem c.maxLv c.k hk uw
      (padWindow_length c.k us) (padWindow_mem_alphabet c.k hus_mem)
      (no12Level_take (no12Level_append_zeros hus_no12 c.k) c.k)
  have hlw_in : lw ∈ allValidRedWindows c.maxLv c.k :=
    allValidRedWindows_mem c.maxLv c.k hk lw
      (padWindow_length c.k ls) (padWindow_mem_alphabet c.k hls_mem)
      (no21Level_take (no21Level_append_zeros hls_no21 c.k) c.k)
  have hpair_in : (uw, lw) ∈ (allValidBlueWindows c.maxLv c.k).flatMap (fun u0 =>
      (allValidRedWindows c.maxLv c.k).map fun l0 => (u0, l0)) := by
    rw [List.mem_flatMap]
    refine ⟨uw, huw_in, ?_⟩
    rw [List.mem_map]
    exact ⟨lw, hlw_in, rfl⟩
  obtain ⟨idx0, nd0, hget0, hst0⟩ := checkInitPairs_spec hinit uw lw hpair_in
  have hnd0_max : nd0.kap ≤ c.maxKap :=
    (checkShuffleNode_unpack (PTree1324.all_get hall hget0)).2.1

  have htrans := shuffle_transfer_aux c hm_lv hk hpx hpy1 hqy1 hpy2 hall
    n u l hsum_len hblue_u hred_l hnoB hnoR
    2 2 2 2 0 0 idx0 nd0 (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2) (Nat.le_refl 2)
    hget0 hst0
  have htrans_max :
      c.minKap * c.lamDen ^ n *
        blueProdDen c.qx c.py1 c.qy1 c.qy2 0 us *
        redProdDen c.qx c.py1 c.qy1 c.qy2 0 ls *
        validShufflesM2 n nRed q ≤
      c.maxKap * c.lamNum ^ n *
        blueProdNum c.px c.py1 c.qy1 c.py2 0 us *
        redProdNum c.px c.py1 c.qy1 c.py2 0 ls := by
    have hcnt_eq : countThreatShufflesFrom 2 2 u l = validShufflesM2 n nRed q := by
      unfold countThreatShufflesFrom validShufflesM2 threatAcceptsM2
      rw [hu_len, hl_len]
    rw [← hcnt_eq]
    exact Nat.le_trans htrans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnd0_max)))

  -- Convert `blueProd * redProd` to exact `levelTapeStatsAux` powers and cancel `C > 0`!
  have hus_le2 : ∀ x ∈ us, x ≤ 2 :=
    fun x hx => level_le_two_of_mem_alphabet hm_lv (hus_mem x hx)
  have hls_le2 : ∀ x ∈ ls, x ≤ 2 :=
    fun x hx => level_le_two_of_mem_alphabet hm_lv (hls_mem x hx)
  have hb_st := blueProd_eq_stats c.px c.qx c.py1 c.qy1 c.py2 c.qy2 us 0 0 hus_le2 hus_no12 (Or.inl ⟨rfl, rfl⟩)
  dsimp only at hb_st
  simp only [beq_self_eq_true, ↓reduceIte, Nat.one_mul] at hb_st
  obtain ⟨C, hC_pos, hr_num, hr_den⟩ :=
    redProd_eq_stats (px := c.px) (qx := c.qx) (py2 := c.py2) (qy2 := c.qy2)
      hpy1 hqy1 ls 0 0 hls_le2 hls_no21 (Or.inl ⟨rfl, rfl⟩)
  simp only [beq_self_eq_true, ↓reduceIte, Nat.one_mul] at hr_num hr_den

  rw [hb_st.1, hb_st.2, hr_num, hr_den] at htrans_max
  rw [collapse_stats_weight_eq hm_lv (fun h => (hlv1_eq h).1) (u.map decorLevelM2),
      collapse_stats_weight_eq hm_lv (fun h => (hlv1_eq h).2) (u.map decorLevelM2),
      collapse_stats_weight_eq hm_lv (fun h => (hlv1_eq h).1) (l.map decorLevelM2),
      collapse_stats_weight_eq hm_lv (fun h => (hlv1_eq h).2) (l.map decorLevelM2)] at htrans_max

  let su := tapeStatsM2 u
  let sl := tapeStatsM2 l
  let s := dominoStatsM2 n nRed q
  have hs_def : s = (su.1 + sl.1, su.2.1 + sl.2.1, su.2.2 + sl.2.2) := rfl
  have hs_bds := dominoStatsM2_bounds q hnred_le
  dsimp only at hs_bds
  change s.1 ≤ n ∧ s.2.1 + s.2.2 ≤ s.1 ∧ s.2.1 ≤ n ∧ s.2.2 ≤ n at hs_bds

  have hcancel_C :
      c.minKap * c.lamDen ^ n *
        (c.qx ^ s.1 * c.qy1 ^ s.2.1 * c.qy2 ^ s.2.2) *
        validShufflesM2 n nRed q ≤
      c.maxKap * c.lamNum ^ n *
        (c.px ^ s.1 * c.py1 ^ s.2.1 * c.py2 ^ s.2.2) := by
    apply Nat.le_of_mul_le_mul_left _ hC_pos
    have hl_c : C * (c.minKap * c.lamDen ^ n *
        (c.qx ^ s.1 * c.qy1 ^ s.2.1 * c.qy2 ^ s.2.2) *
        validShufflesM2 n nRed q) =
      c.minKap * c.lamDen ^ n *
        (c.qx ^ su.1 * c.qy1 ^ su.2.1 * c.qy2 ^ su.2.2) *
        (C * (c.qx ^ sl.1 * c.qy1 ^ sl.2.1 * c.qy2 ^ sl.2.2)) *
        validShufflesM2 n nRed q := by
      rw [hs_def]; dsimp only
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    have hr_c : C * (c.maxKap * c.lamNum ^ n *
        (c.px ^ s.1 * c.py1 ^ s.2.1 * c.py2 ^ s.2.2)) =
      c.maxKap * c.lamNum ^ n *
        (c.px ^ su.1 * c.py1 ^ su.2.1 * c.py2 ^ su.2.2) *
        (C * (c.px ^ sl.1 * c.py1 ^ sl.2.1 * c.py2 ^ sl.2.2)) := by
      rw [hs_def]; dsimp only
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]
      simp only [Nat.mul_assoc, Nat.mul_left_comm]
    rw [hl_c, hr_c]
    exact htrans_max

  -- Multiply both sides by `qx^(n - s.1) * qy1^(n - s.2.1) * qy2^(n - s.2.2)`!
  let remQ := c.qx ^ (n - s.1) * c.qy1 ^ (n - s.2.1) * c.qy2 ^ (n - s.2.2)
  have hmul_rem := Nat.mul_le_mul_right remQ hcancel_C
  have hl_fin : c.minKap * c.lamDen ^ n *
      (c.qx ^ s.1 * c.qy1 ^ s.2.1 * c.qy2 ^ s.2.2) *
      validShufflesM2 n nRed q * remQ =
    c.minKap * (c.lamDen * c.qx * c.qy1 * c.qy2) ^ n * validShufflesM2 n nRed q := by
    dsimp only [remQ]
    have hqx_n : c.qx ^ s.1 * c.qx ^ (n - s.1) = c.qx ^ n := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hs_bds.1]
    have hqy1_n : c.qy1 ^ s.2.1 * c.qy1 ^ (n - s.2.1) = c.qy1 ^ n := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hs_bds.2.2.1]
    have hqy2_n : c.qy2 ^ s.2.2 * c.qy2 ^ (n - s.2.2) = c.qy2 ^ n := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hs_bds.2.2.2]
    have hpow_prod : c.lamDen ^ n * c.qx ^ n * c.qy1 ^ n * c.qy2 ^ n =
        (c.lamDen * c.qx * c.qy1 * c.qy2) ^ n := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
    rw [← hpow_prod, ← hqx_n, ← hqy1_n, ← hqy2_n]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hr_fin : c.maxKap * c.lamNum ^ n *
      (c.px ^ s.1 * c.py1 ^ s.2.1 * c.py2 ^ s.2.2) * remQ =
    c.maxKap * c.lamNum ^ n *
      scaledDominoWeightM2 c.px c.qx c.py1 c.qy1 c.py2 c.qy2 n nRed q := by
    dsimp only [remQ, scaledDominoWeightM2]
    change c.maxKap * c.lamNum ^ n * (c.px ^ s.1 * c.py1 ^ s.2.1 * c.py2 ^ s.2.2) *
        (c.qx ^ (n - s.1) * c.qy1 ^ (n - s.2.1) * c.qy2 ^ (n - s.2.2)) =
      c.maxKap * c.lamNum ^ n *
        (c.px ^ s.1 * c.qx ^ (n - s.1) * c.py1 ^ s.2.1 * c.qy1 ^ (n - s.2.1) *
          c.py2 ^ s.2.2 * c.qy2 ^ (n - s.2.2))
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [hl_fin, hr_fin] at hmul_rem
  exact hmul_rem

private theorem listSum1324_mul_left (k : Nat) :
    ∀ (xs : List Nat), k * listSum1324 xs = listSum1324 (xs.map (k * ·))
  | [] => by simp [listSum1324]
  | x :: xs => by
    simp only [listSum1324, List.map_cons, Nat.mul_add, listSum1324_mul_left k xs]

private theorem listSum1324_map_le {α : Type} (f g : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≤ g x) →
      listSum1324 (xs.map f) ≤ listSum1324 (xs.map g)
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    simp only [List.map_cons, listSum1324]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (listSum1324_map_le f g xs (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- **Main All-`n` Kernel-Verified Weighted Domino Dominance Theorem (`Av_n(1324)`)**:
Whenever `checkShuffleCert c = true`, for **every** `n : Nat`,
`c.minKap * (c.lamDen * c.qx * c.qy1 * c.qy2) ^ n * countAv1324 n ≤`
`c.maxKap * c.lamNum ^ n *`
`  listSum1324 ((allDominoes n).map fun d =>`
`    scaledDominoWeightM2 c.px c.qx c.py1 c.qy1 c.py2 c.qy2 n d.1 d.2)`.

Dividing by `(qx * qy1 * qy2)^n` expresses the exact coefficientwise generating-function dominance
`c.minKap * |Av_n(1324)| ≤ c.maxKap * (c.lamNum / c.lamDen)^n * [z^n] D_{maxLv}(z; x, y1, y2)`
for all `n ≥ 0` in pure natural-number arithmetic. -/
theorem ShuffleCert1324.weighted_countAv1324_bound (c : ShuffleCert1324)
    (hcert : checkShuffleCert c = true) (n : Nat) :
    c.minKap * (c.lamDen * c.qx * c.qy1 * c.qy2) ^ n * countAv1324 n ≤
      c.maxKap * c.lamNum ^ n *
        listSum1324 ((allDominoes n).map fun d =>
          scaledDominoWeightM2 c.px c.qx c.py1 c.qy1 c.py2 c.qy2 n d.1 d.2) := by
  let A := c.minKap * (c.lamDen * c.qx * c.qy1 * c.qy2) ^ n
  let B := c.maxKap * c.lamNum ^ n
  refine Nat.le_trans (Nat.mul_le_mul_left A (countAv1324_le_sum_domino_shufflesM2 n)) ?_
  rw [listSum1324_mul_left A, listSum1324_mul_left B, List.map_map, List.map_map]
  refine listSum1324_map_le _ _ (allDominoes n) ?_
  intro d hd
  have hdom : IsDomino n d.1 d.2 := (mem_allDominoes_iff n d.1 d.2).mp hd
  exact c.domino_shuffles_bound hcert hdom

/-! ### 8. Track 1 Exact Integer Cubic Singularity Witness (`Phi(z; x, y) < 0` on `[0, z0]`) -/

/-- Helper checking that `(1 + t)^3 * G(1 / (1 + t))` has all 4 coefficients `< 0` on `u ∈ (0, 1]`,
where `G(u) = 64 * F((m + u) / 4)` represents the quarter-subinterval `w ∈ (m/4, (m+1)/4]`. -/
def checkCubicQuarterNegB (f0 f1 f2 f3 : Int) (m : Int) : Bool :=
  let m2 := m * m
  let m3 := m2 * m
  let g0 := 64 * f0 + 16 * f1 * m + 4 * f2 * m2 + f3 * m3
  let g1 := 16 * f1 + 8 * f2 * m + 3 * f3 * m2
  let g2 := 4 * f2 + 3 * f3 * m
  let g3 := f3
  let h0 := g0 + g1 + g2 + g3
  let h1 := 3 * g0 + 2 * g1 + g2
  let h2 := 3 * g0 + g1
  let h3 := g0
  decide (h0 < 0 ∧ h1 < 0 ∧ h2 < 0 ∧ h3 < 0)

/-- Exact cleared-denominator 4-quarter Möbius-Pascal check on `[0, z0]` (`z0 = zNum / zDen`)
verifying that `0 < z0 < min(1, 1/x)`, `Phi(0; x, y) < 0`, and Brignall's 4-letter domino
discriminant cubic `Phi(z; x, y) = -4 + c1 z + c2 z^2 + c3 z^3` satisfies `Phi(z; x, y) < 0`
for all `z ∈ [0, z0]`. -/
def checkTrack1CubicNegOnIntervalB (px qx py qy zNum zDen : Nat) : Bool :=
  let ix : Int := Int.ofNat px
  let jx : Int := Int.ofNat qx
  let iy : Int := Int.ofNat py
  let jy : Int := Int.ofNat qy
  let iz : Int := Int.ofNat zNum
  let jz : Int := Int.ofNat zDen
  let c0 : Int := -4 * jx * jx * jx * jy * jy
  let c1 : Int := (12 * ix * jy - 9 * jx * iy + 24 * jx * jy) * jx * jx * jy
  let c2 : Int := (-12 * ix * ix * jy + 72 * ix * jx * iy - 48 * ix * jx * jy +
                    36 * jx * jx * iy - 48 * jx * jx * jy) * jx * jy
  let c3 : Int := 4 * ix * ix * ix * jy * jy - 36 * ix * ix * jx * iy * jy +
                  24 * ix * ix * jx * jy * jy + 108 * ix * jx * jx * iy * iy -
                  144 * ix * jx * jx * iy * jy + 48 * ix * jx * jx * jy * jy -
                  36 * jx * jx * jx * iy * jy + 32 * jx * jx * jx * jy * jy
  let f0 : Int := c0 * jz * jz * jz
  let f1 : Int := c1 * iz * jz * jz
  let f2 : Int := c2 * iz * iz * jz
  let f3 : Int := c3 * iz * iz * iz
  decide (0 < px ∧ px ≤ qx ∧ 0 < py ∧ py ≤ qy ∧ 0 < zNum ∧ zNum < zDen ∧
          px * zNum < qx * zDen ∧ f0 < 0) &&
  checkCubicQuarterNegB f0 f1 f2 f3 0 &&
  checkCubicQuarterNegB f0 f1 f2 f3 1 &&
  checkCubicQuarterNegB f0 f1 f2 f3 2 &&
  checkCubicQuarterNegB f0 f1 f2 f3 3

end Stats.Permutations
