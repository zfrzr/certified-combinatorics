module

public import Stats.Permutations.Pattern1324.Defs

/-!
# Staircase Decomposition, Budgeted-Extrema Shuffle Lemma, and `M = 2` Threat Automaton

This module formalizes in pure Lean 4.36.0 core (`Init`/`Std` only, zero Mathlib, zero `sorry`,
zero `native_decide`) the combinatorial core of our upper-bound framework for `Av(1324)`:

1. **Staircase Colourings & Greedy Staircase Decomposition (`IsStaircaseColoured`, `greedyGrid`,
   `greedyGrid_isStaircaseColoured`)**:
   Every `1324`-avoiding permutation `p` (`IsPerm n p`, `Avoids1324 p`) admits a canonical
   blue/red colouring (`true` = Blue, `false` = Red) in which the blue points avoid `213`,
   the red points avoid `132`, and no red point lies northeast of a blue point
   (Bevan–Brignall–Elvey Price–Pantone 2020, Proposition 2.1).
2. **Extremal Budgets (`isBlueRLMaxB`, `isRedLRMinB`, `p_ne`, `q_sw`)**:
   Counts the number `p_ne p col i` of blue right-to-left maxima strictly northeast of a blue
   point `i`, and the number `q_sw p col i` of red left-to-right minima strictly southwest of
   a red point `i`, proving `p_ne ≥ 1` for internal blue points and `q_sw ≥ 1` for internal
   red points.
3. **The Budgeted-Extrema Shuffle Lemma (`budgetExtrema_theorem`)**:
   In any `1324`-avoiding staircase-coloured permutation `(p, col)`, whenever a blue point `ib`
   lies below a red point `ir` (`p[ib] < p[ir]`), it is impossible for both the intervening
   `B0`-count in `(p[ib], p[ir])` to be `< p_ne(ib)` and the intervening `R0`-count in
   `(p[ib], p[ir])` to be `< q_sw(ir)`.
4. **Internal Run Monotonicity (`blue_p_ne_monotone`, `red_q_sw_monotone`)**:
   Along consecutive blue points in value order (`u(δ)`), `p_ne` is monotone non-increasing inside
   every internal run (`B1` is never followed immediately by `B2`). Along consecutive red points
   in value order (`ℓ(δ)`), `q_sw` is monotone non-decreasing inside every internal run (`R2` is
   never followed immediately by `R1`).
5. **`M = 2` 6-State Threat Automaton (`DecorM2`, `ThreatM2`, `threatStepM2`,
   `threatAcceptsM2_valueWordM2`)**:
   Proves that our 6-state threat tracker `(s1, s2)` (`0 ≤ s1 ≤ s2 ≤ 2`) accepts the `M = 2`
   decorated value word `valueWordM2 n p col` of every `1324`-avoiding staircase-coloured
   permutation `(p, col)`.
-/

@[expose] public section

namespace Stats.Permutations

attribute [-simp] List.getD_eq_getElem?_getD

local macro "by_contra " h:ident : tactic =>
  `(tactic| refine Classical.byContradiction fun $h => ?_)

/-! ### 1. Staircase Colourings and Constructive Greedy Staircase Gridding -/

/-- Blue entries (`col[i] = true`) avoid `213`: no `i1 < i2 < i3 < p.length` all blue satisfy
`p[i2] < p[i1] < p[i3]`. -/
def BlueAvoids213 (p : List Nat) (col : List Bool) : Prop :=
  ∀ i1 i2 i3 : Nat,
    i1 < i2 → i2 < i3 → i3 < p.length →
    col.getD i1 false = true → col.getD i2 false = true → col.getD i3 false = true →
    ¬ (p.getD i2 0 < p.getD i1 0 ∧ p.getD i1 0 < p.getD i3 0)

/-- Red entries (`col[i] = false`) avoid `132`: no `i1 < i2 < i3 < p.length` all red satisfy
`p[i1] < p[i3] < p[i2]`. -/
def RedAvoids132 (p : List Nat) (col : List Bool) : Prop :=
  ∀ i1 i2 i3 : Nat,
    i1 < i2 → i2 < i3 → i3 < p.length →
    col.getD i1 false = false → col.getD i2 false = false → col.getD i3 false = false →
    ¬ (p.getD i1 0 < p.getD i3 0 ∧ p.getD i3 0 < p.getD i2 0)

/-- Staircase separation: no red point lies northeast of a blue point
(`ib < ir → col[ib] = true → col[ir] = false → ¬ (p[ib] < p[ir])`). -/
def NoRedNEBlue (p : List Nat) (col : List Bool) : Prop :=
  ∀ ib ir : Nat,
    ib < ir → ir < p.length →
    col.getD ib false = true → col.getD ir false = false →
    ¬ (p.getD ib 0 < p.getD ir 0)

/-- `col` is a valid descending `(Av(213), Av(132))` staircase colouring of `p`. -/
def IsStaircaseColoured (p : List Nat) (col : List Bool) : Prop :=
  col.length = p.length ∧ BlueAvoids213 p col ∧ RedAvoids132 p col ∧ NoRedNEBlue p col

/-- Test whether index `j` (`xMin ≤ j < p.length`, `p[j] < yMax`) acts as `'1'` in a `213`
among indices in `[xMin, p.length)` with values `< yMax`. -/
def actsAs1In213B (p : List Nat) (xMin yMax j : Nat) : Bool :=
  let n := p.length
  decide (xMin ≤ j ∧ j < n ∧ p.getD j 0 < yMax) &&
  (List.range n).any fun a =>
    decide (xMin ≤ a ∧ a < j ∧ p.getD a 0 < yMax ∧ p.getD j 0 < p.getD a 0) &&
    (List.range n).any fun c =>
      decide (j < c ∧ p.getD c 0 < yMax ∧ p.getD a 0 < p.getD c 0)

/-- Test whether index `k` (`xMin ≤ k < p.length`, `p[k] < yMax`) acts as `'2'` in a `132`
among indices in `[xMin, p.length)` with values `< yMax`. -/
def actsAs2In132B (p : List Nat) (xMin yMax k : Nat) : Bool :=
  let n := p.length
  decide (xMin ≤ k ∧ k < n ∧ p.getD k 0 < yMax) &&
  (List.range n).any fun a =>
    decide (xMin ≤ a ∧ a < k ∧ p.getD a 0 < yMax ∧ p.getD a 0 < p.getD k 0) &&
    (List.range n).any fun b =>
      decide (a < b ∧ b < k ∧ p.getD b 0 < yMax ∧ p.getD k 0 < p.getD b 0)

/-- Pick the element `j ∈ l` maximizing `p.getD j 0`. -/
def argmaxVal (p : List Nat) : List Nat → Option Nat
  | [] => none
  | j :: js =>
    match argmaxVal p js with
    | none => some j
    | some best => if p.getD best 0 < p.getD j 0 then some j else some best

/-- Update unsettled entries (`xMin ≤ i ∧ p[i] < yMax`) satisfying `pred i` to `val`. -/
def settleEntries (p : List Nat) (xMin yMax : Nat) (pred : Nat → Bool) (val : Bool)
    (col : List Bool) : List Bool :=
  (List.range p.length).map fun i =>
    if decide (xMin ≤ i ∧ p.getD i 0 < yMax) && pred i then val else col.getD i false

/-- Recursive greedy staircase gridding loop (Bevan et al. 2020, Proposition 2.1). -/
def greedyGridLoop (p : List Nat) : Nat → Bool → Nat → Nat → List Bool → List Bool
  | 0, _, xMin, yMax, col =>
    settleEntries p xMin yMax (fun _ => true) true col
  | fuel + 1, true, xMin, yMax, col =>
    let cands := (List.range p.length).filter (actsAs1In213B p xMin yMax)
    match argmaxVal p cands with
    | none => settleEntries p xMin yMax (fun _ => true) true col
    | some jPiv =>
      let yNew := p.getD jPiv 0 + 1
      let col' := settleEntries p xMin yMax (fun i => decide (yNew ≤ p.getD i 0)) true col
      greedyGridLoop p fuel false xMin yNew col'
  | fuel + 1, false, xMin, yMax, col =>
    let cands := (List.range p.length).filter (actsAs2In132B p xMin yMax)
    match cands with
    | [] => settleEntries p xMin yMax (fun _ => true) false col
    | kPiv :: _ =>
      let col' := settleEntries p xMin yMax (fun i => decide (i < kPiv)) false col
      greedyGridLoop p fuel true kPiv yMax col'

/-- Canonical greedy staircase colouring of a permutation `p` of length `n`. -/
def greedyGrid (p : List Nat) : List Bool :=
  let n := p.length
  greedyGridLoop p (2 * n + 1) true 0 n (List.replicate n false)

private theorem actsAs1In213B_iff (p : List Nat) (xMin yMax j : Nat) :
    actsAs1In213B p xMin yMax j = true ↔
      (xMin ≤ j ∧ j < p.length ∧ p.getD j 0 < yMax) ∧
      ∃ a < p.length, (xMin ≤ a ∧ a < j ∧ p.getD a 0 < yMax ∧ p.getD j 0 < p.getD a 0) ∧
        ∃ c < p.length, j < c ∧ p.getD c 0 < yMax ∧ p.getD a 0 < p.getD c 0 := by
  unfold actsAs1In213B
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]

private theorem actsAs2In132B_iff (p : List Nat) (xMin yMax k : Nat) :
    actsAs2In132B p xMin yMax k = true ↔
      (xMin ≤ k ∧ k < p.length ∧ p.getD k 0 < yMax) ∧
      ∃ a < p.length, (xMin ≤ a ∧ a < k ∧ p.getD a 0 < yMax ∧ p.getD a 0 < p.getD k 0) ∧
        ∃ b < p.length, a < b ∧ b < k ∧ p.getD b 0 < yMax ∧ p.getD k 0 < p.getD b 0 := by
  unfold actsAs2In132B
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]

private theorem argmaxVal_none_iff (p : List Nat) :
    ∀ l : List Nat, argmaxVal p l = none ↔ l = []
  | [] => by simp [argmaxVal]
  | j :: js => by
    simp only [argmaxVal]
    cases argmaxVal p js with
    | none => simp
    | some best =>
      by_cases hlt : p.getD best 0 < p.getD j 0 <;> simp [hlt]

private theorem argmaxVal_some_spec (p : List Nat) :
    ∀ {l : List Nat} {m : Nat}, argmaxVal p l = some m →
      m ∈ l ∧ ∀ x ∈ l, p.getD x 0 ≤ p.getD m 0
  | [], _, h => by simp [argmaxVal] at h
  | j :: js, m, h => by
    simp only [argmaxVal] at h
    cases hrec : argmaxVal p js with
    | none =>
      rw [hrec] at h
      injection h with hm; subst hm
      have hnil : js = [] := (argmaxVal_none_iff p js).mp hrec
      subst hnil
      exact ⟨List.mem_cons_self, fun x hx => by
        rw [List.mem_singleton] at hx; subst hx; exact Nat.le_refl _⟩
    | some best =>
      rw [hrec] at h
      have ⟨hmem_b, hmax_b⟩ := argmaxVal_some_spec p hrec
      by_cases hlt : p.getD best 0 < p.getD j 0
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h
        refine ⟨List.mem_cons_self, fun x hx => ?_⟩
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact Nat.le_refl _
        · have := hmax_b x hx'; omega
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h
        refine ⟨List.mem_cons_of_mem j hmem_b, fun x hx => ?_⟩
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · omega
        · exact hmax_b x hx'

private theorem getD_map_range_st {α : Type} (n : Nat) (f : Nat → α) (d : α) {i : Nat}
    (hi : i < n) : ((List.range n).map f).getD i d = f i := by
  have h1 : ∀ (k : Nat) (g : Nat → α), i < k → ((List.range k).map g).getD i d = g i := by
    intro k
    induction k with
    | zero => intro _ h; omega
    | succ m ih =>
      intro g hlt
      rw [List.range_succ, List.map_append, List.map_singleton]
      by_cases him : i < m
      · have hlen : ((List.range m).map g).length = m := by simp
        have hleft : ∀ (l1 l2 : List α) (idx : Nat),
            idx < l1.length → (l1 ++ l2).getD idx d = l1.getD idx d := by
          intro l1 l2
          induction l1 with
          | nil => intro idx h; simp at h
          | cons a as ihl =>
            intro idx h
            cases idx with
            | zero => rfl
            | succ ii => exact ihl ii (by simp at h; omega)
        rw [hleft _ _ i (by omega)]
        exact ih g him
      · have hieq : i = m := by omega
        subst hieq
        have hlen : ((List.range i).map g).length = i := by simp
        have hright : ∀ (l1 : List α) (x : α), (l1 ++ [x]).getD l1.length d = x := by
          intro l1 x
          induction l1 with
          | nil => rfl
          | cons a as ihl => exact ihl
        have := hright ((List.range i).map g) (g i)
        rwa [hlen] at this
  exact h1 n f hi

private theorem settleEntries_length (p : List Nat) (xMin yMax : Nat) (pred : Nat → Bool)
    (val : Bool) (col : List Bool) :
    (settleEntries p xMin yMax pred val col).length = p.length := by
  simp [settleEntries]

private theorem getD_settleEntries (p : List Nat) (xMin yMax : Nat) (pred : Nat → Bool)
    (val : Bool) (col : List Bool) {i : Nat} (hi : i < p.length) :
    (settleEntries p xMin yMax pred val col).getD i false =
      if decide (xMin ≤ i ∧ p.getD i 0 < yMax) && pred i then val else col.getD i false :=
  getD_map_range_st p.length _ false hi

private theorem getD_mem_of_lt_1324 {l : List Nat} {i : Nat} (hi : i < l.length) :
    l.getD i 0 ∈ l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => exact List.mem_cons_self
    | succ k => exact List.mem_cons_of_mem b (ih (by simp at hi; omega))

theorem nodup_getD_ne_1324 {p : List Nat} (hnd : p.Nodup) {i j : Nat}
    (hi : i < p.length) (hj : j < p.length) (hne : i ≠ j) :
    p.getD i 0 ≠ p.getD j 0 := by
  induction p generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ jj =>
        have hmem : as.getD jj 0 ∈ as := getD_mem_of_lt_1324 (by simp at hj; omega)
        intro heq
        change a = as.getD jj 0 at heq
        rw [← heq] at hmem
        exact hnd.1 hmem
    | succ ii =>
      cases j with
      | zero =>
        have hmem : as.getD ii 0 ∈ as := getD_mem_of_lt_1324 (by simp at hi; omega)
        intro heq
        change as.getD ii 0 = a at heq
        rw [heq] at hmem
        exact hnd.1 hmem
      | succ jj =>
        exact ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) (by omega)

private theorem getD_lt_len_of_isPerm {n : Nat} {p : List Nat} (hp : IsPerm n p) {i : Nat}
    (hi : i < p.length) : p.getD i 0 < n :=
  hp.2.2 _ (getD_mem_of_lt_1324 hi)

/-- Exact loop invariant of `greedyGridLoop`:
- When `turnBlue = true`: settled indices are precisely `{i | i < xMin}` (`yMax ≤ p[i] → i < xMin`),
  and every settled Blue index (`i < xMin`, `col[i] = true`) has `yMax ≤ p[i]`.
- When `turnBlue = false`: settled indices are precisely `{i | yMax ≤ p[i]}` (`i < xMin → yMax ≤ p[i]`),
  and every settled Red index (`yMax ≤ p[i]`, `col[i] = false`) has `i < xMin`.
- Among settled indices, `BlueAvoids213`, `RedAvoids132`, and `NoRedNEBlue` hold. -/
private structure GreedyInv (p : List Nat) (turnBlue : Bool) (xMin yMax : Nat)
    (col : List Bool) : Prop where
  len_eq : col.length = p.length
  box_clean :
    if turnBlue then
      (∀ i < p.length, yMax ≤ p.getD i 0 → i < xMin) ∧
      (∀ i < p.length, i < xMin → col.getD i false = true → yMax ≤ p.getD i 0)
    else
      (∀ i < p.length, i < xMin → yMax ≤ p.getD i 0) ∧
      (∀ i < p.length, yMax ≤ p.getD i 0 → col.getD i false = false → i < xMin)
  blue_213 :
    ∀ i1 i2 i3, i1 < i2 → i2 < i3 → i3 < p.length →
      (i1 < xMin ∨ yMax ≤ p.getD i1 0) →
      (i2 < xMin ∨ yMax ≤ p.getD i2 0) →
      (i3 < xMin ∨ yMax ≤ p.getD i3 0) →
      col.getD i1 false = true → col.getD i2 false = true → col.getD i3 false = true →
      ¬ (p.getD i2 0 < p.getD i1 0 ∧ p.getD i1 0 < p.getD i3 0)
  red_132 :
    ∀ i1 i2 i3, i1 < i2 → i2 < i3 → i3 < p.length →
      (i1 < xMin ∨ yMax ≤ p.getD i1 0) →
      (i2 < xMin ∨ yMax ≤ p.getD i2 0) →
      (i3 < xMin ∨ yMax ≤ p.getD i3 0) →
      col.getD i1 false = false → col.getD i2 false = false → col.getD i3 false = false →
      ¬ (p.getD i1 0 < p.getD i3 0 ∧ p.getD i3 0 < p.getD i2 0)
  no_ne :
    ∀ ib ir, ib < ir → ir < p.length →
      (ib < xMin ∨ yMax ≤ p.getD ib 0) →
      (ir < xMin ∨ yMax ≤ p.getD ir 0) →
      col.getD ib false = true → col.getD ir false = false →
      ¬ (p.getD ib 0 < p.getD ir 0)

private theorem filter_head_min {pred : Nat → Bool} {n k : Nat} {ks : List Nat}
    (h : (List.range n).filter pred = k :: ks) :
    k < n ∧ pred k = true ∧ ∀ x < k, pred x = false := by
  have hk_mem : k ∈ (List.range n).filter pred := by rw [h]; exact List.mem_cons_self
  rw [List.mem_filter, List.mem_range] at hk_mem
  refine ⟨hk_mem.1, hk_mem.2, fun x hxk => ?_⟩
  cases hpx : pred x with
  | false => rfl
  | true =>
    have hx_mem : x ∈ (List.range n).filter pred := by
      rw [List.mem_filter, List.mem_range]; exact ⟨by omega, hpx⟩
    have hpw : List.Pairwise (· < ·) ((List.range n).filter pred) :=
      List.Pairwise.filter pred List.pairwise_lt_range
    rw [h, List.pairwise_cons] at hpw
    rw [h, List.mem_cons] at hx_mem
    rcases hx_mem with rfl | hx_tail
    · omega
    · have := hpw.1 x hx_tail; omega

private theorem greedyGridLoop_sound {n : Nat} {p : List Nat}
    (hp : IsPerm n p) (hav : Avoids1324 p) :
    ∀ (fuel : Nat) (turnBlue : Bool) (xMin yMax : Nat) (col : List Bool),
      (p.length - xMin) + yMax ≤ fuel →
      GreedyInv p turnBlue xMin yMax col →
      IsStaircaseColoured p (greedyGridLoop p fuel turnBlue xMin yMax col)
  | 0, turnBlue, xMin, yMax, col, hfuel, hinv => by
    have hx : p.length ≤ xMin := by omega
    unfold greedyGridLoop
    have hsame : ∀ i < p.length,
        (settleEntries p xMin yMax (fun _ => true) true col).getD i false = col.getD i false := by
      intro i hi
      rw [getD_settleEntries p xMin yMax _ _ col hi]
      have hf : decide (xMin ≤ i ∧ p.getD i 0 < yMax) = false :=
        decide_eq_false (fun ⟨h1, _⟩ => by omega)
      simp [hf]
    refine ⟨settleEntries_length p xMin yMax _ _ col, ?_, ?_, ?_⟩
    · intro i1 i2 i3 h12 h23 h3n c1 c2 c3
      rw [hsame i1 (by omega)] at c1; rw [hsame i2 (by omega)] at c2; rw [hsame i3 h3n] at c3
      exact hinv.blue_213 i1 i2 i3 h12 h23 h3n
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) c1 c2 c3
    · intro i1 i2 i3 h12 h23 h3n c1 c2 c3
      rw [hsame i1 (by omega)] at c1; rw [hsame i2 (by omega)] at c2; rw [hsame i3 h3n] at c3
      exact hinv.red_132 i1 i2 i3 h12 h23 h3n
        (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) c1 c2 c3
    · intro ib ir hbr hrn cb cr
      rw [hsame ib (by omega)] at cb; rw [hsame ir hrn] at cr
      exact hinv.no_ne ib ir hbr hrn (Or.inl (by omega)) (Or.inl (by omega)) cb cr
  | fuel + 1, true, xMin, yMax, col, hfuel, hinv => by
    unfold greedyGridLoop
    dsimp only
    have ⟨h_high_left, h_oldB_high⟩ :
        (∀ i < p.length, yMax ≤ p.getD i 0 → i < xMin) ∧
        (∀ i < p.length, i < xMin → col.getD i false = true → yMax ≤ p.getD i 0) := by
      simpa using hinv.box_clean
    have h_right_low : ∀ i < p.length, xMin ≤ i → p.getD i 0 < yMax := by
      intro i hi hxi
      by_contra hge
      have := h_high_left i hi (by omega)
      omega
    cases harg : argmaxVal p ((List.range p.length).filter (actsAs1In213B p xMin yMax)) with
    | none =>
      have hnil : (List.range p.length).filter (actsAs1In213B p xMin yMax) = [] :=
        (argmaxVal_none_iff p _).mp harg
      have hno213 : ∀ i1 i2 i3, i1 < i2 → i2 < i3 → i3 < p.length → xMin ≤ i1 →
          ¬ (p.getD i2 0 < p.getD i1 0 ∧ p.getD i1 0 < p.getD i3 0) := by
        intro i1 i2 i3 h12 h23 h3n hx1 hbad
        have hact : actsAs1In213B p xMin yMax i2 = true := by
          rw [actsAs1In213B_iff]
          exact ⟨⟨by omega, by omega, h_right_low i2 (by omega) (by omega)⟩,
                 i1, by omega, ⟨hx1, h12, h_right_low i1 (by omega) hx1, hbad.1⟩,
                 i3, h3n, h23, h_right_low i3 h3n (by omega), hbad.2⟩
        have hmem : i2 ∈ (List.range p.length).filter (actsAs1In213B p xMin yMax) := by
          rw [List.mem_filter, List.mem_range]; exact ⟨by omega, hact⟩
        rw [hnil] at hmem; simp at hmem
      refine ⟨settleEntries_length p xMin yMax _ _ col, ?_, ?_, ?_⟩
      · intro i1 i2 i3 h12 h23 h3n c1 c2 c3 ⟨h21, h13⟩
        have hi1 : i1 < p.length := by omega
        have hi2 : i2 < p.length := by omega
        rw [getD_settleEntries p xMin yMax _ _ col hi1] at c1
        rw [getD_settleEntries p xMin yMax _ _ col hi2] at c2
        rw [getD_settleEntries p xMin yMax _ _ col h3n] at c3
        by_cases hx3 : i3 < xMin
        · have hf1 : decide (xMin ≤ i1 ∧ p.getD i1 0 < yMax) = false := by simp; omega
          have hf2 : decide (xMin ≤ i2 ∧ p.getD i2 0 < yMax) = false := by simp; omega
          have hf3 : decide (xMin ≤ i3 ∧ p.getD i3 0 < yMax) = false := by simp; omega
          simp only [hf1, hf2, hf3, Bool.false_and] at c1 c2 c3
          exact hinv.blue_213 i1 i2 i3 h12 h23 h3n
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl hx3) c1 c2 c3 ⟨h21, h13⟩
        · have hy3 : p.getD i3 0 < yMax := h_right_low i3 h3n (by omega)
          have hx1 : xMin ≤ i1 := by
            by_contra hlt1
            have hf1 : decide (xMin ≤ i1 ∧ p.getD i1 0 < yMax) = false := by simp; omega
            simp only [hf1, Bool.false_and] at c1
            have := h_oldB_high i1 hi1 (by omega) c1
            omega
          exact hno213 i1 i2 i3 h12 h23 h3n hx1 ⟨h21, h13⟩
      · intro i1 i2 i3 h12 h23 h3n c1 c2 c3
        have hi1 : i1 < p.length := by omega
        have hi2 : i2 < p.length := by omega
        rw [getD_settleEntries p xMin yMax _ _ col hi1] at c1
        rw [getD_settleEntries p xMin yMax _ _ col hi2] at c2
        rw [getD_settleEntries p xMin yMax _ _ col h3n] at c3
        have hx3 : i3 < xMin := by
          by_contra hge
          have ht : decide (xMin ≤ i3 ∧ p.getD i3 0 < yMax) = true := by
            simp [show xMin ≤ i3 by omega, h_right_low i3 h3n (by omega)]
          simp [ht] at c3
        have hf1 : decide (xMin ≤ i1 ∧ p.getD i1 0 < yMax) = false := by simp; omega
        have hf2 : decide (xMin ≤ i2 ∧ p.getD i2 0 < yMax) = false := by simp; omega
        have hf3 : decide (xMin ≤ i3 ∧ p.getD i3 0 < yMax) = false := by simp; omega
        simp only [hf1, hf2, hf3, Bool.false_and] at c1 c2 c3
        exact hinv.red_132 i1 i2 i3 h12 h23 h3n
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl hx3) c1 c2 c3
      · intro ib ir hbr hrn cb cr
        have hib : ib < p.length := by omega
        rw [getD_settleEntries p xMin yMax _ _ col hib] at cb
        rw [getD_settleEntries p xMin yMax _ _ col hrn] at cr
        have hxr : ir < xMin := by
          by_contra hge
          have ht : decide (xMin ≤ ir ∧ p.getD ir 0 < yMax) = true := by
            simp [show xMin ≤ ir by omega, h_right_low ir hrn (by omega)]
          simp [ht] at cr
        have hfb : decide (xMin ≤ ib ∧ p.getD ib 0 < yMax) = false := by simp; omega
        have hfr : decide (xMin ≤ ir ∧ p.getD ir 0 < yMax) = false := by simp; omega
        simp only [hfb, hfr, Bool.false_and] at cb cr
        exact hinv.no_ne ib ir hbr hrn (Or.inl (by omega)) (Or.inl hxr) cb cr
    | some jPiv =>
      have ⟨hmem_j, hmax_j⟩ := argmaxVal_some_spec p harg
      rw [List.mem_filter, List.mem_range] at hmem_j
      obtain ⟨hj_len, hj_act⟩ := hmem_j
      rw [actsAs1In213B_iff] at hj_act
      obtain ⟨⟨hx_j, _, hy_j⟩, a, ha_len, ⟨hx_a, ha_j, hy_a, h_ja⟩, c, hc_len, hj_c, hy_c, h_ac⟩ := hj_act
      let yNew := p.getD jPiv 0 + 1
      let col' := settleEntries p xMin yMax (fun i => decide (yNew ≤ p.getD i 0)) true col
      -- Key 1324 step: NO index `i < xMin` can have `p[i] < yNew`!
      have h_left_above_yNew : ∀ i < p.length, i < xMin → yNew ≤ p.getD i 0 := by
        intro i hi hix
        by_contra hlt
        have hne : p.getD i 0 ≠ p.getD jPiv 0 := nodup_getD_ne_1324 hp.2.1 hi hj_len (by omega)
        have hi_lt_j : p.getD i 0 < p.getD jPiv 0 := by omega
        exact hav i a jPiv c (by omega) ha_j hj_c hc_len ⟨hi_lt_j, h_ja, h_ac⟩
      -- Also NO index `xMin ≤ j` with `yNew ≤ p[j] < yMax` acts as `'1'` in a `213` below `yMax`!
      have hno213_band : ∀ i1 i2 i3, i1 < i2 → i2 < i3 → i3 < p.length →
          xMin ≤ i1 → yNew ≤ p.getD i2 0 →
          ¬ (p.getD i2 0 < p.getD i1 0 ∧ p.getD i1 0 < p.getD i3 0) := by
        intro i1 i2 i3 h12 h23 h3n hx1 hy2_new hbad
        have hact2 : actsAs1In213B p xMin yMax i2 = true := by
          rw [actsAs1In213B_iff]
          exact ⟨⟨by omega, by omega, h_right_low i2 (by omega) (by omega)⟩,
                 i1, by omega, ⟨hx1, h12, h_right_low i1 (by omega) hx1, hbad.1⟩,
                 i3, h3n, h23, h_right_low i3 h3n (by omega), hbad.2⟩
        have hmem2 : i2 ∈ (List.range p.length).filter (actsAs1In213B p xMin yMax) := by
          rw [List.mem_filter, List.mem_range]; exact ⟨by omega, hact2⟩
        have := hmax_j i2 hmem2
        omega
      refine greedyGridLoop_sound hp hav fuel false xMin yNew col' (by omega) ?_
      refine ⟨settleEntries_length p xMin yMax _ _ col, ?_, ?_, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨h_left_above_yNew, fun i hi hyi hci => ?_⟩
        rw [getD_settleEntries p xMin yMax _ _ col hi] at hci
        by_contra hge
        have ht1 : decide (xMin ≤ i ∧ p.getD i 0 < yMax) = true := by
          simp [show xMin ≤ i by omega, h_right_low i hi (by omega)]
        have ht2 : decide (yNew ≤ p.getD i 0) = true := by simp [hyi]
        simp [ht1, ht2] at hci
      · intro i1 i2 i3 h12 h23 h3n hs1 hs2 hs3 c1 c2 c3 ⟨h21, h13⟩
        have hi1 : i1 < p.length := by omega
        have hi2 : i2 < p.length := by omega
        have hy1_new : yNew ≤ p.getD i1 0 := hs1.elim (h_left_above_yNew i1 hi1) id
        have hy2_new : yNew ≤ p.getD i2 0 := hs2.elim (h_left_above_yNew i2 hi2) id
        rw [getD_settleEntries p xMin yMax _ _ col hi1] at c1
        rw [getD_settleEntries p xMin yMax _ _ col hi2] at c2
        rw [getD_settleEntries p xMin yMax _ _ col h3n] at c3
        by_cases hx3 : i3 < xMin
        · have hf1 : decide (xMin ≤ i1 ∧ p.getD i1 0 < yMax) = false := by simp; omega
          have hf2 : decide (xMin ≤ i2 ∧ p.getD i2 0 < yMax) = false := by simp; omega
          have hf3 : decide (xMin ≤ i3 ∧ p.getD i3 0 < yMax) = false := by simp; omega
          simp only [hf1, hf2, hf3, Bool.false_and] at c1 c2 c3
          exact hinv.blue_213 i1 i2 i3 h12 h23 h3n
            (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl hx3) c1 c2 c3 ⟨h21, h13⟩
        · have hx1 : xMin ≤ i1 := by
            by_contra hlt1
            have hf1 : decide (xMin ≤ i1 ∧ p.getD i1 0 < yMax) = false := by simp; omega
            simp only [hf1, Bool.false_and] at c1
            have hy1_max := h_oldB_high i1 hi1 (by omega) c1
            have hy3_lt := h_right_low i3 h3n (by omega)
            omega
          exact hno213_band i1 i2 i3 h12 h23 h3n hx1 hy2_new ⟨h21, h13⟩
      · intro i1 i2 i3 h12 h23 h3n hs1 hs2 hs3 c1 c2 c3
        have hi1 : i1 < p.length := by omega
        have hi2 : i2 < p.length := by omega
        have hy3_new : yNew ≤ p.getD i3 0 := hs3.elim (h_left_above_yNew i3 h3n) id
        rw [getD_settleEntries p xMin yMax _ _ col hi1] at c1
        rw [getD_settleEntries p xMin yMax _ _ col hi2] at c2
        rw [getD_settleEntries p xMin yMax _ _ col h3n] at c3
        have hx3 : i3 < xMin := by
          by_contra hge
          have ht1 : decide (xMin ≤ i3 ∧ p.getD i3 0 < yMax) = true := by
            simp [show xMin ≤ i3 by omega, h_right_low i3 h3n (by omega)]
          have ht2 : decide (yNew ≤ p.getD i3 0) = true := by simp [hy3_new]
          simp [ht1, ht2] at c3
        have hf1 : decide (xMin ≤ i1 ∧ p.getD i1 0 < yMax) = false := by simp; omega
        have hf2 : decide (xMin ≤ i2 ∧ p.getD i2 0 < yMax) = false := by simp; omega
        have hf3 : decide (xMin ≤ i3 ∧ p.getD i3 0 < yMax) = false := by simp; omega
        simp only [hf1, hf2, hf3, Bool.false_and] at c1 c2 c3
        exact hinv.red_132 i1 i2 i3 h12 h23 h3n
          (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl hx3) c1 c2 c3
      · intro ib ir hbr hrn hsb hsr cb cr
        have hib : ib < p.length := by omega
        have hyr_new : yNew ≤ p.getD ir 0 := hsr.elim (h_left_above_yNew ir hrn) id
        rw [getD_settleEntries p xMin yMax _ _ col hib] at cb
        rw [getD_settleEntries p xMin yMax _ _ col hrn] at cr
        have hxr : ir < xMin := by
          by_contra hge
          have ht1 : decide (xMin ≤ ir ∧ p.getD ir 0 < yMax) = true := by
            simp [show xMin ≤ ir by omega, h_right_low ir hrn (by omega)]
          have ht2 : decide (yNew ≤ p.getD ir 0) = true := by simp [hyr_new]
          simp [ht1, ht2] at cr
        have hfb : decide (xMin ≤ ib ∧ p.getD ib 0 < yMax) = false := by simp; omega
        have hfr : decide (xMin ≤ ir ∧ p.getD ir 0 < yMax) = false := by simp; omega
        simp only [hfb, hfr, Bool.false_and] at cb cr
        exact hinv.no_ne ib ir hbr hrn (Or.inl (by omega)) (Or.inl hxr) cb cr
  | fuel + 1, false, xMin, yMax, col, hfuel, hinv => by
    unfold greedyGridLoop
    dsimp only
    have ⟨h_left_high, h_oldR_left⟩ :
        (∀ i < p.length, i < xMin → yMax ≤ p.getD i 0) ∧
        (∀ i < p.length, yMax ≤ p.getD i 0 → col.getD i false = false → i < xMin) := by
      simpa using hinv.box_clean
    have h_low_right : ∀ i < p.length, p.getD i 0 < yMax → xMin ≤ i := by
      intro i hi hyi
      by_contra hlt
      have := h_left_high i hi (by omega)
      omega
    cases hcands : (List.range p.length).filter (actsAs2In132B p xMin yMax) with
    | nil =>
      have hno132 : ∀ i1 i2 i3, i1 < i2 → i2 < i3 → i3 < p.length →
          p.getD i1 0 < yMax → p.getD i2 0 < yMax → p.getD i3 0 < yMax →
          ¬ (p.getD i1 0 < p.getD i3 0 ∧ p.getD i3 0 < p.getD i2 0) := by
        intro i1 i2 i3 h12 h23 h3n hy1 hy2 hy3 hbad
        have hact : actsAs2In132B p xMin yMax i3 = true := by
          rw [actsAs2In132B_iff]
          exact ⟨⟨h_low_right i3 h3n hy3, h3n, hy3⟩,
                 i1, by omega, ⟨h_low_right i1 (by omega) hy1, by omega, hy1, hbad.1⟩,
                 i2, by omega, h12, h23, hy2, hbad.2⟩
        have hmem : i3 ∈ (List.range p.length).filter (actsAs2In132B p xMin yMax) := by
          rw [List.mem_filter, List.mem_range]; exact ⟨h3n, hact⟩
        rw [hcands] at hmem; simp at hmem
      refine ⟨settleEntries_length p xMin yMax _ _ col, ?_, ?_, ?_⟩
      · intro i1 i2 i3 h12 h23 h3n c1 c2 c3
        have hi1 : i1 < p.length := by omega
        have hi2 : i2 < p.length := by omega
        rw [getD_settleEntries p xMin yMax _ _ col hi1] at c1
        rw [getD_settleEntries p xMin yMax _ _ col hi2] at c2
        rw [getD_settleEntries p xMin yMax _ _ col h3n] at c3
        have hy1 : yMax ≤ p.getD i1 0 := by
          by_contra hlt
          have ht : decide (xMin ≤ i1 ∧ p.getD i1 0 < yMax) = true := by
            simp [h_low_right i1 hi1 (by omega), show p.getD i1 0 < yMax by omega]
          simp [ht] at c1
        have hy2 : yMax ≤ p.getD i2 0 := by
          by_contra hlt
          have ht : decide (xMin ≤ i2 ∧ p.getD i2 0 < yMax) = true := by
            simp [h_low_right i2 hi2 (by omega), show p.getD i2 0 < yMax by omega]
          simp [ht] at c2
        have hy3 : yMax ≤ p.getD i3 0 := by
          by_contra hlt
          have ht : decide (xMin ≤ i3 ∧ p.getD i3 0 < yMax) = true := by
            simp [h_low_right i3 h3n (by omega), show p.getD i3 0 < yMax by omega]
          simp [ht] at c3
        have hf1 : decide (xMin ≤ i1 ∧ p.getD i1 0 < yMax) = false := by simp; omega
        have hf2 : decide (xMin ≤ i2 ∧ p.getD i2 0 < yMax) = false := by simp; omega
        have hf3 : decide (xMin ≤ i3 ∧ p.getD i3 0 < yMax) = false := by simp; omega
        simp only [hf1, hf2, hf3, Bool.false_and] at c1 c2 c3
        exact hinv.blue_213 i1 i2 i3 h12 h23 h3n (Or.inr hy1) (Or.inr hy2) (Or.inr hy3) c1 c2 c3
      · intro i1 i2 i3 h12 h23 h3n c1 c2 c3 ⟨h13, h32⟩
        have hi1 : i1 < p.length := by omega
        have hi2 : i2 < p.length := by omega
        rw [getD_settleEntries p xMin yMax _ _ col hi1] at c1
        rw [getD_settleEntries p xMin yMax _ _ col hi2] at c2
        rw [getD_settleEntries p xMin yMax _ _ col h3n] at c3
        by_cases hy2 : yMax ≤ p.getD i2 0
        · have hf2 : decide (xMin ≤ i2 ∧ p.getD i2 0 < yMax) = false := by simp; omega
          simp only [hf2, Bool.false_and] at c2
          have hx2 : i2 < xMin := h_oldR_left i2 hi2 hy2 c2
          have hy1 : yMax ≤ p.getD i1 0 := h_left_high i1 hi1 (by omega)
          have hy3 : yMax ≤ p.getD i3 0 := by
            by_contra hlt3
            have hx3 : xMin ≤ i3 := h_low_right i3 h3n (by omega)
            omega
          -- Wait: in `by_contra hlt3`: `p[i1] < p[i3]` and `yMax ≤ p[i1]` IMMEDIATELY gives `yMax ≤ p[i3]`!
          have hf1 : decide (xMin ≤ i1 ∧ p.getD i1 0 < yMax) = false := by simp; omega
          have hf3 : decide (xMin ≤ i3 ∧ p.getD i3 0 < yMax) = false := by simp; omega
          simp only [hf1, hf3, Bool.false_and] at c1 c3
          exact hinv.red_132 i1 i2 i3 h12 h23 h3n
            (Or.inr hy1) (Or.inr hy2) (Or.inr hy3) c1 c2 c3 ⟨h13, h32⟩
        · have hy2_lt : p.getD i2 0 < yMax := by omega
          exact hno132 i1 i2 i3 h12 h23 h3n (by omega) hy2_lt (by omega) ⟨h13, h32⟩
      · intro ib ir hbr hrn cb cr hbad
        have hib : ib < p.length := by omega
        rw [getD_settleEntries p xMin yMax _ _ col hib] at cb
        rw [getD_settleEntries p xMin yMax _ _ col hrn] at cr
        have hyb : yMax ≤ p.getD ib 0 := by
          by_contra hlt
          have ht : decide (xMin ≤ ib ∧ p.getD ib 0 < yMax) = true := by
            simp [h_low_right ib hib (by omega), show p.getD ib 0 < yMax by omega]
          simp [ht] at cb
        have hyr : yMax ≤ p.getD ir 0 := by omega
        have hfb : decide (xMin ≤ ib ∧ p.getD ib 0 < yMax) = false := by simp; omega
        have hfr : decide (xMin ≤ ir ∧ p.getD ir 0 < yMax) = false := by simp; omega
        simp only [hfb, hfr, Bool.false_and] at cb cr
        exact hinv.no_ne ib ir hbr hrn (Or.inr hyb) (Or.inr hyr) cb cr hbad
    | cons kPiv ks =>
      have ⟨hk_len, hk_act, hk_min⟩ := filter_head_min hcands
      rw [actsAs2In132B_iff] at hk_act
      obtain ⟨⟨hx_k, _, hy_k⟩, a, ha_len, ⟨hx_a, ha_k, hy_a, h_ak⟩, b, hb_len, ha_b, hb_k, hy_b, h_kb⟩ := hk_act
      let col' := settleEntries p xMin yMax (fun i => decide (i < kPiv)) false col
      -- Key 1324 step: NO index `i ≥ kPiv` can have `yMax ≤ p[i]`!
      have h_high_lt_kPiv : ∀ i < p.length, yMax ≤ p.getD i 0 → i < kPiv := by
        intro i hi hyi
        by_contra hge
        have hne : i ≠ kPiv := fun heq => by subst heq; omega
        exact hav a b kPiv i ha_b hb_k (by omega) hi ⟨h_ak, h_kb, by omega⟩
      have hno132_band : ∀ i1 i2 i3, i1 < i2 → i2 < i3 → i3 < kPiv →
          p.getD i1 0 < yMax → p.getD i2 0 < yMax → p.getD i3 0 < yMax →
          ¬ (p.getD i1 0 < p.getD i3 0 ∧ p.getD i3 0 < p.getD i2 0) := by
        intro i1 i2 i3 h12 h23 h3k hy1 hy2 hy3 hbad
        have h3n : i3 < p.length := by omega
        have hact3 : actsAs2In132B p xMin yMax i3 = true := by
          rw [actsAs2In132B_iff]
          exact ⟨⟨h_low_right i3 h3n hy3, h3n, hy3⟩,
                 i1, by omega, ⟨h_low_right i1 (by omega) hy1, by omega, hy1, hbad.1⟩,
                 i2, by omega, h12, h23, hy2, hbad.2⟩
        have := hk_min i3 h3k
        rw [this] at hact3; simp at hact3
      refine greedyGridLoop_sound hp hav fuel true kPiv yMax col' (by omega) ?_
      refine ⟨settleEntries_length p xMin yMax _ _ col, ?_, ?_, ?_, ?_⟩
      · simp only [↓reduceIte]
        refine ⟨h_high_lt_kPiv, fun i hi hxi hci => ?_⟩
        rw [getD_settleEntries p xMin yMax _ _ col hi] at hci
        by_contra hlt
        have ht1 : decide (xMin ≤ i ∧ p.getD i 0 < yMax) = true := by
          simp [h_low_right i hi (by omega), show p.getD i 0 < yMax by omega]
        have ht2 : decide (i < kPiv) = true := by simp [hxi]
        simp [ht1, ht2] at hci
      · intro i1 i2 i3 h12 h23 h3n hs1 hs2 hs3 c1 c2 c3
        have hi1 : i1 < p.length := by omega
        have hi2 : i2 < p.length := by omega
        have hx1 : i1 < kPiv := hs1.elim id (h_high_lt_kPiv i1 hi1)
        have hx2 : i2 < kPiv := hs2.elim id (h_high_lt_kPiv i2 hi2)
        have hx3 : i3 < kPiv := hs3.elim id (h_high_lt_kPiv i3 h3n)
        rw [getD_settleEntries p xMin yMax _ _ col hi1] at c1
        rw [getD_settleEntries p xMin yMax _ _ col hi2] at c2
        rw [getD_settleEntries p xMin yMax _ _ col h3n] at c3
        have hy1 : yMax ≤ p.getD i1 0 := by
          by_contra hlt
          have ht1 : decide (xMin ≤ i1 ∧ p.getD i1 0 < yMax) = true := by
            simp [h_low_right i1 hi1 (by omega), show p.getD i1 0 < yMax by omega]
          have ht2 : decide (i1 < kPiv) = true := by simp [hx1]
          simp [ht1, ht2] at c1
        have hy2 : yMax ≤ p.getD i2 0 := by
          by_contra hlt
          have ht1 : decide (xMin ≤ i2 ∧ p.getD i2 0 < yMax) = true := by
            simp [h_low_right i2 hi2 (by omega), show p.getD i2 0 < yMax by omega]
          have ht2 : decide (i2 < kPiv) = true := by simp [hx2]
          simp [ht1, ht2] at c2
        have hy3 : yMax ≤ p.getD i3 0 := by
          by_contra hlt
          have ht1 : decide (xMin ≤ i3 ∧ p.getD i3 0 < yMax) = true := by
            simp [h_low_right i3 h3n (by omega), show p.getD i3 0 < yMax by omega]
          have ht2 : decide (i3 < kPiv) = true := by simp [hx3]
          simp [ht1, ht2] at c3
        have hf1 : decide (xMin ≤ i1 ∧ p.getD i1 0 < yMax) = false := by simp; omega
        have hf2 : decide (xMin ≤ i2 ∧ p.getD i2 0 < yMax) = false := by simp; omega
        have hf3 : decide (xMin ≤ i3 ∧ p.getD i3 0 < yMax) = false := by simp; omega
        simp only [hf1, hf2, hf3, Bool.false_and] at c1 c2 c3
        exact hinv.blue_213 i1 i2 i3 h12 h23 h3n (Or.inr hy1) (Or.inr hy2) (Or.inr hy3) c1 c2 c3
      · intro i1 i2 i3 h12 h23 h3n hs1 hs2 hs3 c1 c2 c3 ⟨h13, h32⟩
        have hi1 : i1 < p.length := by omega
        have hi2 : i2 < p.length := by omega
        have hx3 : i3 < kPiv := hs3.elim id (h_high_lt_kPiv i3 h3n)
        rw [getD_settleEntries p xMin yMax _ _ col hi1] at c1
        rw [getD_settleEntries p xMin yMax _ _ col hi2] at c2
        rw [getD_settleEntries p xMin yMax _ _ col h3n] at c3
        by_cases hy2 : yMax ≤ p.getD i2 0
        · have hf2 : decide (xMin ≤ i2 ∧ p.getD i2 0 < yMax) = false := by simp; omega
          simp only [hf2, Bool.false_and] at c2
          have hx2_old : i2 < xMin := h_oldR_left i2 hi2 hy2 c2
          have hy1 : yMax ≤ p.getD i1 0 := h_left_high i1 hi1 (by omega)
          have hy3 : yMax ≤ p.getD i3 0 := by omega
          have hf1 : decide (xMin ≤ i1 ∧ p.getD i1 0 < yMax) = false := by simp; omega
          have hf3 : decide (xMin ≤ i3 ∧ p.getD i3 0 < yMax) = false := by simp; omega
          simp only [hf1, hf3, Bool.false_and] at c1 c3
          exact hinv.red_132 i1 i2 i3 h12 h23 h3n
            (Or.inr hy1) (Or.inr hy2) (Or.inr hy3) c1 c2 c3 ⟨h13, h32⟩
        · have hy2_lt : p.getD i2 0 < yMax := by omega
          exact hno132_band i1 i2 i3 h12 h23 hx3 (by omega) hy2_lt (by omega) ⟨h13, h32⟩
      · intro ib ir hbr hrn hsb hsr cb cr hbad
        have hib : ib < p.length := by omega
        have hxb : ib < kPiv := hsb.elim id (h_high_lt_kPiv ib hib)
        rw [getD_settleEntries p xMin yMax _ _ col hib] at cb
        rw [getD_settleEntries p xMin yMax _ _ col hrn] at cr
        have hyb : yMax ≤ p.getD ib 0 := by
          by_contra hlt
          have ht1 : decide (xMin ≤ ib ∧ p.getD ib 0 < yMax) = true := by
            simp [h_low_right ib hib (by omega), show p.getD ib 0 < yMax by omega]
          have ht2 : decide (ib < kPiv) = true := by simp [hxb]
          simp [ht1, ht2] at cb
        have hyr : yMax ≤ p.getD ir 0 := by omega
        have hfb : decide (xMin ≤ ib ∧ p.getD ib 0 < yMax) = false := by simp; omega
        have hfr : decide (xMin ≤ ir ∧ p.getD ir 0 < yMax) = false := by simp; omega
        simp only [hfb, hfr, Bool.false_and] at cb cr
        exact hinv.no_ne ib ir hbr hrn (Or.inr hyb) (Or.inr hyr) cb cr hbad

/-- **Proposition 2.1 (Bevan–Brignall–Elvey Price–Pantone 2020)**:
For every `1324`-avoiding permutation `p` of `{0, ..., n - 1}`, `greedyGrid p` produces a valid
descending `(Av(213), Av(132))` staircase colouring of `p`. -/
theorem greedyGrid_isStaircaseColoured {n : Nat} {p : List Nat}
    (hp : IsPerm n p) (hav : Avoids1324 p) :
    IsStaircaseColoured p (greedyGrid p) := by
  unfold greedyGrid
  refine greedyGridLoop_sound hp hav (2 * p.length + 1) true 0 p.length
    (List.replicate p.length false) (by omega) ?_
  have hlt : ∀ i < p.length, p.getD i 0 < p.length := by
    intro i hi
    rw [hp.1]
    exact getD_lt_len_of_isPerm hp hi
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · simp only [↓reduceIte]
    exact ⟨fun i hi hy => absurd hy (Nat.not_le_of_lt (hlt i hi)), fun i _ h0 _ => by omega⟩
  · intro i1 _ _ h12 h23 h3n hs1 _ _ _ _ _
    rcases hs1 with h | h
    · omega
    · exact absurd h (Nat.not_le_of_lt (hlt i1 (by omega)))
  · intro i1 _ _ h12 h23 h3n hs1 _ _ _ _ _
    rcases hs1 with h | h
    · omega
    · exact absurd h (Nat.not_le_of_lt (hlt i1 (by omega)))
  · intro ib _ hbr hrn hsb _ _ _
    rcases hsb with h | h
    · omega
    · exact absurd h (Nat.not_le_of_lt (hlt ib (by omega)))

/-! ### 2. Extremal Points and Northeast / Southwest Budgets (`p_ne`, `q_sw`) -/

/-- `i` is a blue right-to-left maximum (`B0`): `col[i] = true` and no blue `j > i` has `p[j] > p[i]`. -/
def isBlueRLMaxB (p : List Nat) (col : List Bool) (i : Nat) : Bool :=
  col.getD i false &&
  (List.range p.length).all fun j =>
    if i < j && col.getD j false then decide (p.getD j 0 ≤ p.getD i 0) else true

/-- `i` is a red left-to-right minimum (`R0`): `col[i] = false` and no red `j < i` has `p[j] < p[i]`. -/
def isRedLRMinB (p : List Nat) (col : List Bool) (i : Nat) : Bool :=
  !(col.getD i false) &&
  (List.range p.length).all fun j =>
    if j < i && !(col.getD j false) then decide (p.getD i 0 ≤ p.getD j 0) else true

/-- List of blue right-to-left maxima strictly northeast of `i` (`j > i` and `p[j] > p[i]`). -/
def neBlueRLMaxList (p : List Nat) (col : List Bool) (i : Nat) : List Nat :=
  (List.range p.length).filter fun j =>
    decide (i < j ∧ p.getD i 0 < p.getD j 0) && isBlueRLMaxB p col j

/-- Number `p(b)` of blue right-to-left maxima strictly northeast of `i`. -/
def p_ne (p : List Nat) (col : List Bool) (i : Nat) : Nat :=
  (neBlueRLMaxList p col i).length

/-- List of red left-to-right minima strictly southwest of `i` (`j < i` and `p[j] < p[i]`). -/
def swRedLRMinList (p : List Nat) (col : List Bool) (i : Nat) : List Nat :=
  (List.range p.length).filter fun j =>
    decide (j < i ∧ p.getD j 0 < p.getD i 0) && isRedLRMinB p col j

/-- Number `q(r)` of red left-to-right minima strictly southwest of `i`. -/
def q_sw (p : List Nat) (col : List Bool) (i : Nat) : Nat :=
  (swRedLRMinList p col i).length

theorem p_ne_eq_zero_of_isBlueRLMaxB {p : List Nat} {col : List Bool} {i : Nat}
    (h : isBlueRLMaxB p col i = true) : p_ne p col i = 0 := by
  unfold p_ne neBlueRLMaxList
  suffices hnil :
      ((List.range p.length).filter fun j =>
        decide (i < j ∧ p.getD i 0 < p.getD j 0) && isBlueRLMaxB p col j) = [] by
    rw [hnil]; rfl
  rw [List.filter_eq_nil_iff]
  intro j hj
  rw [List.mem_range] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  rintro ⟨hij, hpij⟩ hrlj
  unfold isBlueRLMaxB at h hrlj
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h hrlj
  have step := h.2 j hj
  have hd : decide (i < j) = true := decide_eq_true hij
  simp [hd, hrlj.1] at step
  omega

theorem q_sw_eq_zero_of_isRedLRMinB {p : List Nat} {col : List Bool} {i : Nat}
    (h : isRedLRMinB p col i = true) : q_sw p col i = 0 := by
  unfold q_sw swRedLRMinList
  suffices hnil :
      ((List.range p.length).filter fun j =>
        decide (j < i ∧ p.getD j 0 < p.getD i 0) && isRedLRMinB p col j) = [] by
    rw [hnil]; rfl
  rw [List.filter_eq_nil_iff]
  intro j hj
  rw [List.mem_range] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  rintro ⟨hji, hpji⟩ hlrj
  unfold isRedLRMinB at h hlrj
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at h hlrj
  have step := h.2 j hj
  have hd : decide (j < i) = true := decide_eq_true hji
  simp [hd, hlrj.1] at step
  omega

/-- Every internal blue point (`col[i] = true`, `isBlueRLMaxB p col i = false`) has `1 ≤ p_ne p col i`:
choosing the rightmost blue point northeast of `i` gives a blue right-to-left maximum northeast of `i`. -/
theorem p_ne_pos_of_internal_blue {p : List Nat} {col : List Bool} {i : Nat}
    (_hi : i < p.length) (hblue : col.getD i false = true)
    (hint : isBlueRLMaxB p col i = false) : 1 ≤ p_ne p col i := by
  -- Induct from the right end `k = p.length - 1 - j`!
  suffices haux : ∀ (d : Nat) (j : Nat), p.length - j ≤ d → j < p.length →
      col.getD j false = true → i ≤ j → (i = j ∨ p.getD i 0 < p.getD j 0) →
      (j = i → isBlueRLMaxB p col i = false) →
      ∃ m ∈ neBlueRLMaxList p col i, True by
    obtain ⟨m, hm, _⟩ := haux (p.length - i) i (Nat.le_refl _) _hi hblue (Nat.le_refl _)
      (Or.inl rfl) (fun _ => hint)
    have hpos := List.length_pos_of_mem hm
    unfold p_ne; omega
  intro d
  induction d with
  | zero =>
    intro j hle hj; omega
  | succ d ih =>
    intro j hle hj hbj hij hval hji
    by_cases hrl : isBlueRLMaxB p col j = true
    · rcases Decidable.em (j = i) with rfl | hne
      · rw [hji rfl] at hrl; simp at hrl
      · refine ⟨j, ?_, trivial⟩
        unfold neBlueRLMaxList
        rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        have hpij : p.getD i 0 < p.getD j 0 := hval.elim (fun e => absurd e.symm hne) id
        exact ⟨hj, ⟨by omega, hpij⟩, hrl⟩
    · -- `j` is NOT a blue RL-max, so there exists `k > j` blue with `p[k] > p[j]`!
      have hrl_f : isBlueRLMaxB p col j = false := Bool.eq_false_iff.mpr hrl
      unfold isBlueRLMaxB at hrl_f
      rw [hbj, Bool.true_and] at hrl_f
      have hex : ∃ k ∈ List.range p.length,
          (if j < k && col.getD k false then decide (p.getD k 0 ≤ p.getD j 0) else true) = false := by
        by_contra hall
        have htrue : ((List.range p.length).all fun k =>
            if j < k && col.getD k false then decide (p.getD k 0 ≤ p.getD j 0) else true) = true := by
          rw [List.all_eq_true]
          intro k hk
          cases hck : (if j < k && col.getD k false then decide (p.getD k 0 ≤ p.getD j 0) else true) with
          | true => rfl
          | false => exact absurd ⟨k, hk, hck⟩ hall
        rw [htrue] at hrl_f; simp at hrl_f
      obtain ⟨k, hk_mem, hk_neg⟩ := hex
      rw [List.mem_range] at hk_mem
      have hjk_b : j < k ∧ col.getD k false = true := by
        by_contra hnot
        have hf : (decide (j < k) && col.getD k false) = false := by
          cases Decidable.em (j < k) with
          | inl h1 =>
            cases h2 : col.getD k false with
            | false => simp
            | true => exact absurd ⟨h1, h2⟩ hnot
          | inr h1 => simp [h1]
        rw [hf] at hk_neg; simp at hk_neg
      have hdj : decide (j < k) = true := decide_eq_true hjk_b.1
      simp [hdj, hjk_b.2] at hk_neg
      have hpik : p.getD i 0 < p.getD k 0 := by
        rcases hval with rfl | hlt <;> omega
      exact ih k (by omega) hk_mem hjk_b.2 (by omega) (Or.inr hpik) (by omega)

/-- Symmetrically, every internal red point (`col[i] = false`, `isRedLRMinB p col i = false`)
has `1 ≤ q_sw p col i`. -/
theorem q_sw_pos_of_internal_red {p : List Nat} {col : List Bool} {i : Nat}
    (hi : i < p.length) (hred : col.getD i false = false)
    (hint : isRedLRMinB p col i = false) : 1 ≤ q_sw p col i := by
  suffices haux : ∀ (j : Nat), j < p.length →
      col.getD j false = false → j ≤ i → (j = i ∨ p.getD j 0 < p.getD i 0) →
      (j = i → isRedLRMinB p col i = false) →
      ∃ m ∈ swRedLRMinList p col i, True by
    obtain ⟨m, hm, _⟩ := haux i hi hred (Nat.le_refl _) (Or.inl rfl) (fun _ => hint)
    have hpos := List.length_pos_of_mem hm
    unfold q_sw; omega
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj hrj hji hval heqi
    by_cases hlr : isRedLRMinB p col j = true
    · rcases Decidable.em (j = i) with rfl | hne
      · rw [heqi rfl] at hlr; simp at hlr
      · refine ⟨j, ?_, trivial⟩
        unfold swRedLRMinList
        rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        have hpji : p.getD j 0 < p.getD i 0 := hval.elim (fun e => absurd e hne) id
        exact ⟨hj, ⟨by omega, hpji⟩, hlr⟩
    · have hlr_f : isRedLRMinB p col j = false := Bool.eq_false_iff.mpr hlr
      unfold isRedLRMinB at hlr_f
      rw [hrj] at hlr_f
      simp only [Bool.not_false, Bool.true_and] at hlr_f
      have hex : ∃ k ∈ List.range p.length,
          (if k < j && !(col.getD k false) then decide (p.getD j 0 ≤ p.getD k 0) else true) = false := by
        by_contra hall
        have htrue : ((List.range p.length).all fun k =>
            if k < j && !(col.getD k false) then decide (p.getD j 0 ≤ p.getD k 0) else true) = true := by
          rw [List.all_eq_true]
          intro k hk
          cases hck : (if k < j && !(col.getD k false) then decide (p.getD j 0 ≤ p.getD k 0) else true) with
          | true => rfl
          | false => exact absurd ⟨k, hk, hck⟩ hall
        rw [htrue] at hlr_f; simp at hlr_f
      obtain ⟨k, hk_mem, hk_neg⟩ := hex
      rw [List.mem_range] at hk_mem
      have hkj_r : k < j ∧ col.getD k false = false := by
        by_contra hnot
        have hf : (decide (k < j) && !(col.getD k false)) = false := by
          cases Decidable.em (k < j) with
          | inl h1 =>
            cases h2 : col.getD k false with
            | false => exact absurd ⟨h1, h2⟩ hnot
            | true => simp
          | inr h1 => simp [h1]
        rw [hf] at hk_neg; simp at hk_neg
      have hdk : decide (k < j) = true := decide_eq_true hkj_r.1
      simp [hdk, hkj_r.2] at hk_neg
      have hpki : p.getD k 0 < p.getD i 0 := by
        rcases hval with rfl | hlt <;> omega
      exact ih k hkj_r.1 hk_mem hkj_r.2 (by omega) (Or.inr hpki) (by omega)

/-! ### 3. The Budgeted-Extrema Shuffle Theorem (`budgetExtrema_theorem`) -/

/-- Number of `B0` points (blue right-to-left maxima) whose values lie strictly between `vLow` and `vHigh`. -/
def countB0InValRange (p : List Nat) (col : List Bool) (vLow vHigh : Nat) : Nat :=
  ((List.range p.length).filter fun j =>
    decide (vLow < p.getD j 0 ∧ p.getD j 0 < vHigh) && isBlueRLMaxB p col j).length

/-- Number of `R0` points (red left-to-right minima) whose values lie strictly between `vLow` and `vHigh`. -/
def countR0InValRange (p : List Nat) (col : List Bool) (vLow vHigh : Nat) : Nat :=
  ((List.range p.length).filter fun j =>
    decide (vLow < p.getD j 0 ∧ p.getD j 0 < vHigh) && isRedLRMinB p col j).length

private theorem exists_not_in_of_length_lt {α : Type} [DecidableEq α] {a b : List α}
    (hnd : a.Nodup) (hlt : b.length < a.length) : ∃ x ∈ a, x ∉ b := by
  by_contra hall
  have hsub : ∀ x ∈ a, x ∈ b := by
    intro x hx
    by_contra hnotin
    exact hall ⟨x, hx, hnotin⟩
  have hle := length_le_of_nodup_subset hnd hsub
  omega

/-- **The Budgeted-Extrema Shuffle Theorem**:
In any `1324`-avoiding staircase-coloured permutation `(p, col)` (`p.Nodup`), if a blue point `ib`
lies below a red point `ir` (`p[ib] < p[ir]`), then we CANNOT simultaneously have
`countB0InValRange p col p[ib] p[ir] < p_ne p col ib` and
`countR0InValRange p col p[ib] p[ir] < q_sw p col ir`. -/
theorem budgetExtrema_theorem {p : List Nat} {col : List Bool}
    (hnd : p.Nodup) (hav : Avoids1324 p) (hst : IsStaircaseColoured p col)
    {ib ir : Nat} (hib : ib < p.length) (hir : ir < p.length)
    (hblue : col.getD ib false = true) (hred : col.getD ir false = false)
    (hval : p.getD ib 0 < p.getD ir 0) :
    ¬ (countB0InValRange p col (p.getD ib 0) (p.getD ir 0) < p_ne p col ib ∧
       countR0InValRange p col (p.getD ib 0) (p.getD ir 0) < q_sw p col ir) := by
  rintro ⟨hb_lt, hr_lt⟩
  -- 1. Staircase separation forces `ir < ib` (`ib ≠ ir` since `col[ib] = true ≠ false = col[ir]`).
  have hne_br : ir ≠ ib := fun e => by subst e; rw [hblue] at hred; simp at hred
  have hir_lt_ib : ir < ib := by
    by_contra hge
    have hlt : ib < ir := by omega
    exact hst.2.2.2 ib ir hlt hir hblue hred hval
  -- 2. Pigeonhole on `neBlueRLMaxList p col ib` produces a blue RL-max `d > ib` with `p[ir] < p[d]`.
  have hnd_b : (neBlueRLMaxList p col ib).Nodup :=
    List.Pairwise.filter _ (List.Pairwise.imp (fun h => Nat.ne_of_lt h) List.pairwise_lt_range)
  obtain ⟨d, hd_in, hd_out⟩ := exists_not_in_of_length_lt hnd_b hb_lt
  unfold neBlueRLMaxList at hd_in
  rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hd_in
  obtain ⟨hd_len, ⟨hib_d, hp_ib_d⟩, hd_rl⟩ := hd_in
  have hd_blue : col.getD d false = true := by
    unfold isBlueRLMaxB at hd_rl
    rw [Bool.and_eq_true] at hd_rl; exact hd_rl.1
  have hp_ir_d : p.getD ir 0 < p.getD d 0 := by
    by_contra hle
    have hne_dr : d ≠ ir := fun e => by subst e; rw [hd_blue] at hred; simp at hred
    have hne_v : p.getD d 0 ≠ p.getD ir 0 := nodup_getD_ne_1324 hnd hd_len hir hne_dr
    have hlt_v : p.getD d 0 < p.getD ir 0 := by omega
    apply hd_out
    unfold countB0InValRange at hb_lt
    rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hd_len, ⟨hp_ib_d, hlt_v⟩, hd_rl⟩
  -- 3. Pigeonhole on `swRedLRMinList p col ir` produces a red LR-min `a < ir` with `p[a] < p[ib]`.
  have hnd_r : (swRedLRMinList p col ir).Nodup :=
    List.Pairwise.filter _ (List.Pairwise.imp (fun h => Nat.ne_of_lt h) List.pairwise_lt_range)
  obtain ⟨a, ha_in, ha_out⟩ := exists_not_in_of_length_lt hnd_r hr_lt
  unfold swRedLRMinList at ha_in
  rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at ha_in
  obtain ⟨ha_len, ⟨ha_ir, hp_a_ir⟩, ha_lr⟩ := ha_in
  have ha_red : col.getD a false = false := by
    unfold isRedLRMinB at ha_lr
    rw [Bool.and_eq_true, Bool.not_eq_true'] at ha_lr; exact ha_lr.1
  have hp_a_ib : p.getD a 0 < p.getD ib 0 := by
    by_contra hge
    have hne_ab : a ≠ ib := fun e => by subst e; rw [ha_red] at hblue; simp at hblue
    have hne_v : p.getD a 0 ≠ p.getD ib 0 := nodup_getD_ne_1324 hnd ha_len hib hne_ab
    have hgt_v : p.getD ib 0 < p.getD a 0 := by omega
    apply ha_out
    rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ha_len, ⟨hgt_v, hp_a_ir⟩, ha_lr⟩
  -- 4. `(a, ir, ib, d)` forms an occurrence of `1324` in `p`!
  exact hav a ir ib d ha_ir hir_lt_ib hib_d hd_len ⟨hp_a_ib, hval, hp_ir_d⟩

/-! ### 4. Internal Run Monotonicity (`B1 B2`-Free Blue Runs, `R2 R1`-Free Red Runs) -/

/-- Along consecutive blue points in value order (`p[b1] < p[b2]`, no blue point with value in
`(p[b1], p[b2])`), if `b1` is internal (`1 ≤ p_ne p col b1`), then `b1 < b2` and hence
`p_ne p col b2 ≤ p_ne p col b1` (`B1` is never immediately followed by `B2` in `u(δ)`!). -/
theorem blue_p_ne_monotone {p : List Nat} {col : List Bool}
    (hnd : p.Nodup) (h213 : BlueAvoids213 p col)
    {b1 b2 : Nat} (_hb1 : b1 < p.length) (hb2 : b2 < p.length)
    (hc1 : col.getD b1 false = true) (hc2 : col.getD b2 false = true)
    (hval : p.getD b1 0 < p.getD b2 0)
    (hcons : ∀ z < p.length, col.getD z false = true → ¬ (p.getD b1 0 < p.getD z 0 ∧ p.getD z 0 < p.getD b2 0))
    (hint1 : 1 ≤ p_ne p col b1) :
    b1 < b2 ∧ p_ne p col b2 ≤ p_ne p col b1 := by
  have hb1_lt_b2 : b1 < b2 := by
    by_contra hge
    have hne : b1 ≠ b2 := fun e => by subst e; omega
    have hb2_lt_b1 : b2 < b1 := by omega
    -- Pick a blue RL-max `d ∈ neBlueRLMaxList p col b1` (`b1 < d`, `p[b1] < p[d]`).
    cases hlist : neBlueRLMaxList p col b1 with
    | nil => unfold p_ne at hint1; rw [hlist] at hint1; simp at hint1
    | cons d _ =>
      have hd_mem : d ∈ neBlueRLMaxList p col b1 := by rw [hlist]; exact List.mem_cons_self
      unfold neBlueRLMaxList at hd_mem
      rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hd_mem
      obtain ⟨hd_len, ⟨hb1_d, hp_b1_d⟩, hd_rl⟩ := hd_mem
      have hd_blue : col.getD d false = true := by
        unfold isBlueRLMaxB at hd_rl; rw [Bool.and_eq_true] at hd_rl; exact hd_rl.1
      have hno_mid := hcons d hd_len hd_blue
      have hne_db2 : p.getD d 0 ≠ p.getD b2 0 := nodup_getD_ne_1324 hnd hd_len hb2 (by omega)
      have hp_b2_d : p.getD b2 0 < p.getD d 0 := by omega
      exact h213 b2 b1 d hb2_lt_b1 hb1_d hd_len hc2 hc1 hd_blue ⟨hval, hp_b2_d⟩
  refine ⟨hb1_lt_b2, ?_⟩
  unfold p_ne
  refine length_le_of_nodup_subset
    (List.Pairwise.filter _ (List.Pairwise.imp (fun h => Nat.ne_of_lt h) List.pairwise_lt_range)) ?_
  intro d hd
  unfold neBlueRLMaxList at hd ⊢
  rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hd ⊢
  exact ⟨hd.1, ⟨by omega, by omega⟩, hd.2.2⟩

/-- Symmetrically, along consecutive red points in value order (`p[r1] < p[r2]`, no red point with
value in `(p[r1], p[r2])`), if `r2` is internal (`1 ≤ q_sw p col r2`), then `r1 < r2` and hence
`q_sw p col r1 ≤ q_sw p col r2` (`R2` is never immediately followed by `R1` in `ℓ(δ)`!). -/
theorem red_q_sw_monotone {p : List Nat} {col : List Bool}
    (hnd : p.Nodup) (h132 : RedAvoids132 p col)
    {r1 r2 : Nat} (hr1 : r1 < p.length) (_hr2 : r2 < p.length)
    (hc1 : col.getD r1 false = false) (hc2 : col.getD r2 false = false)
    (hval : p.getD r1 0 < p.getD r2 0)
    (hcons : ∀ z < p.length, col.getD z false = false → ¬ (p.getD r1 0 < p.getD z 0 ∧ p.getD z 0 < p.getD r2 0))
    (hint2 : 1 ≤ q_sw p col r2) :
    r1 < r2 ∧ q_sw p col r1 ≤ q_sw p col r2 := by
  have hr1_lt_r2 : r1 < r2 := by
    by_contra hge
    have hne : r1 ≠ r2 := fun e => by subst e; omega
    have hr2_lt_r1 : r2 < r1 := by omega
    cases hlist : swRedLRMinList p col r2 with
    | nil => unfold q_sw at hint2; rw [hlist] at hint2; simp at hint2
    | cons a _ =>
      have ha_mem : a ∈ swRedLRMinList p col r2 := by rw [hlist]; exact List.mem_cons_self
      unfold swRedLRMinList at ha_mem
      rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at ha_mem
      obtain ⟨ha_len, ⟨ha_r2, hp_a_r2⟩, ha_lr⟩ := ha_mem
      have ha_red : col.getD a false = false := by
        unfold isRedLRMinB at ha_lr; rw [Bool.and_eq_true, Bool.not_eq_true'] at ha_lr; exact ha_lr.1
      have hno_mid := hcons a ha_len ha_red
      have hne_ar1 : p.getD a 0 ≠ p.getD r1 0 := nodup_getD_ne_1324 hnd ha_len hr1 (by omega)
      have hp_a_r1 : p.getD a 0 < p.getD r1 0 := by omega
      exact h132 a r2 r1 ha_r2 hr2_lt_r1 hr1 ha_red hc2 hc1 ⟨hp_a_r1, hval⟩
  refine ⟨hr1_lt_r2, ?_⟩
  unfold q_sw
  refine length_le_of_nodup_subset
    (List.Pairwise.filter _ (List.Pairwise.imp (fun h => Nat.ne_of_lt h) List.pairwise_lt_range)) ?_
  intro a ha
  unfold swRedLRMinList at ha ⊢
  rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
  exact ⟨ha.1, ⟨by omega, by omega⟩, ha.2.2⟩

/-! ### 5. The `M = 2` Decorated Value Word and 6-State Threat Automaton -/

/-- The 6-letter `M = 2` decorated alphabet `{B0, B1, B2, R0, R1, R2}`. -/
inductive DecorM2 where
  | B0 : DecorM2
  | B1 : DecorM2
  | B2 : DecorM2
  | R0 : DecorM2
  | R1 : DecorM2
  | R2 : DecorM2
  deriving DecidableEq, Repr

/-- Decorate position `i` of `(p, col)` with its `M = 2` letter. -/
def decorLetterAtM2 (p : List Nat) (col : List Bool) (i : Nat) : DecorM2 :=
  if col.getD i false then
    let b := p_ne p col i
    if b == 0 then DecorM2.B0 else if b == 1 then DecorM2.B1 else DecorM2.B2
  else
    let r := q_sw p col i
    if r == 0 then DecorM2.R0 else if r == 1 then DecorM2.R1 else DecorM2.R2

/-- Position of value `v` in `p` (`0` if absent). -/
def invPos1324 (p : List Nat) (v : Nat) : Nat :=
  match (List.range p.length).find? (fun i => p.getD i 0 == v) with
  | some i => i
  | none => 0

/-- Bottom-to-top (`v = 0, ..., n - 1`) `M = 2` decorated value word `w_v(p)`. -/
def valueWordM2 (n : Nat) (p : List Nat) (col : List Bool) : List DecorM2 :=
  (List.range n).map fun v => decorLetterAtM2 p col (invPos1324 p v)

/-- Direct word-level `M = 2` Budgeted-Extrema predicate on `w : List DecorM2`. -/
def WordBudgetValidM2 (w : List DecorM2) : Prop :=
  ∀ t1 t2 : Nat, t1 < t2 → t2 < w.length →
    let sub := (w.drop (t1 + 1)).take (t2 - t1 - 1)
    let cb0 := (sub.filter (· == DecorM2.B0)).length
    let cr0 := (sub.filter (· == DecorM2.R0)).length
    (w.getD t1 DecorM2.B0 = DecorM2.B1 → w.getD t2 DecorM2.B0 = DecorM2.R1 → ¬ (cb0 < 1 ∧ cr0 < 1)) ∧
    (w.getD t1 DecorM2.B0 = DecorM2.B1 → w.getD t2 DecorM2.B0 = DecorM2.R2 → ¬ (cb0 < 1 ∧ cr0 < 2)) ∧
    (w.getD t1 DecorM2.B0 = DecorM2.B2 → w.getD t2 DecorM2.B0 = DecorM2.R1 → ¬ (cb0 < 2 ∧ cr0 < 1)) ∧
    (w.getD t1 DecorM2.B0 = DecorM2.B2 → w.getD t2 DecorM2.B0 = DecorM2.R2 → ¬ (cb0 < 2 ∧ cr0 < 2))

/-- Transition function of the 6-state threat tracker `(s1, s2)` (`0 ≤ s1 ≤ s2 ≤ 2`, initial `(2, 2)`). -/
def threatStepM2 (st : Nat × Nat) : DecorM2 → Option (Nat × Nat)
  | DecorM2.B0 => some (st.2, 2)
  | DecorM2.B1 => some (0, st.2)
  | DecorM2.B2 => some (0, 0)
  | DecorM2.R0 => some (min 2 (st.1 + 1), min 2 (st.2 + 1))
  | DecorM2.R1 => if st.1 == 0 then none else some st
  | DecorM2.R2 => if st.1 ≤ 1 then none else some st

/-- Run `threatStepM2` across a word `w` from state `st`. -/
def threatRunM2 : (Nat × Nat) → List DecorM2 → Bool
  | _, [] => true
  | st, x :: xs =>
    match threatStepM2 st x with
    | none => false
    | some st' => threatRunM2 st' xs

/-- Acceptance of `w` by the 6-state threat automaton starting from `(2, 2)`. -/
def threatAcceptsM2 (w : List DecorM2) : Bool :=
  threatRunM2 (2, 2) w

/-- Exact characterization of `(s1, s2)` after processing a prefix `pref : List DecorM2`:
- `s1 < 2` implies there exists an index `t < pref.length` in `pref` whose suffix after `t` has
  `cr0 = s1` occurrences of `R0`, and EITHER `pref[t] = B1 ∧ cb0 = 0` OR `pref[t] = B2 ∧ cb0 ≤ 1`!
- `s2 < 2` implies there exists an index `t < pref.length` in `pref` with `pref[t] = B2`,
  `cb0 = 0`, and `cr0 = s2`! -/
private def ThreatInv (pref : List DecorM2) (st : Nat × Nat) : Prop :=
  st.1 ≤ st.2 ∧ st.2 ≤ 2 ∧
  (st.1 < 2 →
    ∃ t < pref.length,
      ((pref.drop (t + 1)).filter (· == DecorM2.R0)).length = st.1 ∧
      ((pref.getD t DecorM2.B0 = DecorM2.B1 ∧
        ((pref.drop (t + 1)).filter (· == DecorM2.B0)).length < 1) ∨
       (pref.getD t DecorM2.B0 = DecorM2.B2 ∧
        ((pref.drop (t + 1)).filter (· == DecorM2.B0)).length < 2))) ∧
  (st.2 < 2 →
    ∃ t < pref.length,
      ((pref.drop (t + 1)).filter (· == DecorM2.R0)).length = st.2 ∧
      pref.getD t DecorM2.B0 = DecorM2.B2 ∧
      ((pref.drop (t + 1)).filter (· == DecorM2.B0)).length < 1)

private theorem getD_append_left_decor {l1 l2 : List DecorM2} {t : Nat} (ht : t < l1.length) :
    (l1 ++ l2).getD t DecorM2.B0 = l1.getD t DecorM2.B0 := by
  induction l1 generalizing t with
  | nil => simp at ht
  | cons a as ih =>
    cases t with
    | zero => rfl
    | succ k => exact ih (by simp at ht; omega)

private theorem getD_append_singleton_last (l : List DecorM2) (x : DecorM2) :
    (l ++ [x]).getD l.length DecorM2.B0 = x := by
  induction l with
  | nil => rfl
  | cons _ as ih => exact ih

private theorem drop_append_singleton {l : List DecorM2} {t : Nat} (ht : t < l.length) (x : DecorM2) :
    (l ++ [x]).drop (t + 1) = l.drop (t + 1) ++ [x] := by
  rw [List.drop_append_of_le_length (by omega)]

/-- Every `WordBudgetValidM2` word is accepted by our 6-state threat automaton `threatAcceptsM2`! -/
theorem threatAcceptsM2_of_wordBudgetValid {w : List DecorM2}
    (hbud : WordBudgetValidM2 w) : threatAcceptsM2 w = true := by
  suffices hstep : ∀ (suff pref : List DecorM2) (st : Nat × Nat),
      pref ++ suff = w → ThreatInv pref st → threatRunM2 st suff = true by
    exact hstep w [] (2, 2) rfl ⟨by omega, by omega, fun h => by omega, fun h => by omega⟩
  intro suff
  induction suff with
  | nil => intros; rfl
  | cons x xs ih =>
    intro pref st hcat ⟨hle12, hle2, hinv1, hinv2⟩
    have hx_pos : pref.length < w.length := by rw [← hcat]; simp
    have hw_at : w.getD pref.length DecorM2.B0 = x := by
      rw [← hcat]
      clear hcat hinv1 hinv2
      induction pref with
      | nil => rfl
      | cons _ as iha => exact iha (by simp at hx_pos; omega)
    have htake_drop : ∀ t < pref.length,
        (w.drop (t + 1)).take (pref.length - t - 1) = pref.drop (t + 1) := by
      intro t ht
      rw [← hcat, List.drop_append_of_le_length (by omega)]
      have hdl : (pref.drop (t + 1)).length = pref.length - t - 1 := by simp; omega
      rw [List.take_append_of_le_length (by omega), ← hdl, List.take_length]
    have hw_t : ∀ t < pref.length, w.getD t DecorM2.B0 = pref.getD t DecorM2.B0 := by
      intro t ht; rw [← hcat]; exact getD_append_left_decor ht
    have hcat' : (pref ++ [x]) ++ xs = w := by simp [hcat]
    cases x with
    | B0 =>
      simp only [threatRunM2, threatStepM2]
      refine ih (pref ++ [DecorM2.B0]) (st.2, 2) hcat' ⟨hle2, Nat.le_refl 2, ?_, fun h => by omega⟩
      intro hs2
      obtain ⟨t, ht, hcr, hpb2, hcb⟩ := hinv2 hs2
      refine ⟨t, by simp; omega, ?_⟩
      rw [drop_append_singleton ht, List.filter_append, List.filter_append,
          getD_append_left_decor ht]
      simp only [List.filter, List.length_append, List.length_singleton, List.append_nil,
        show (DecorM2.B0 == DecorM2.R0) = false by rfl,
        show (DecorM2.B0 == DecorM2.B0) = true by rfl]
      exact ⟨hcr, Or.inr ⟨hpb2, by omega⟩⟩
    | B1 =>
      simp only [threatRunM2, threatStepM2]
      refine ih (pref ++ [DecorM2.B1]) (0, st.2) hcat' ⟨Nat.zero_le _, hle2, ?_, ?_⟩
      · intro _
        refine ⟨pref.length, by simp, ?_⟩
        rw [getD_append_singleton_last]
        simp
      · intro hs2
        obtain ⟨t, ht, hcr, hpb2, hcb⟩ := hinv2 hs2
        refine ⟨t, by simp; omega, ?_⟩
        rw [drop_append_singleton ht, List.filter_append, List.filter_append,
            getD_append_left_decor ht]
        simp only [List.filter, show (DecorM2.B1 == DecorM2.B0) = false by rfl,
          show (DecorM2.B1 == DecorM2.R0) = false by rfl, List.append_nil]
        exact ⟨hcr, hpb2, hcb⟩
    | B2 =>
      simp only [threatRunM2, threatStepM2]
      refine ih (pref ++ [DecorM2.B2]) (0, 0) hcat' ⟨Nat.le_refl 0, by omega, ?_, ?_⟩
      · intro _
        refine ⟨pref.length, by simp, ?_⟩
        rw [getD_append_singleton_last]
        simp
      · intro _
        refine ⟨pref.length, by simp, ?_⟩
        rw [getD_append_singleton_last]
        simp
    | R0 =>
      simp only [threatRunM2, threatStepM2]
      refine ih (pref ++ [DecorM2.R0]) (min 2 (st.1 + 1), min 2 (st.2 + 1)) hcat'
        ⟨by omega, by omega, ?_, ?_⟩
      · intro hlt1
        have hs1 : st.1 < 1 := by omega
        obtain ⟨t, ht, hcr, hcase⟩ := hinv1 (by omega)
        refine ⟨t, by simp; omega, ?_⟩
        rw [drop_append_singleton ht, List.filter_append, List.filter_append,
            getD_append_left_decor ht]
        simp only [List.filter, show (DecorM2.R0 == DecorM2.B0) = false by rfl,
          show (DecorM2.R0 == DecorM2.R0) = true by rfl, List.append_nil, List.length_append,
          List.length_singleton]
        exact ⟨by omega, hcase⟩
      · intro hlt2
        have hs2 : st.2 < 1 := by omega
        obtain ⟨t, ht, hcr, hpb2, hcb⟩ := hinv2 (by omega)
        refine ⟨t, by simp; omega, ?_⟩
        rw [drop_append_singleton ht, List.filter_append, List.filter_append,
            getD_append_left_decor ht]
        simp only [List.filter, show (DecorM2.R0 == DecorM2.B0) = false by rfl,
          show (DecorM2.R0 == DecorM2.R0) = true by rfl, List.append_nil, List.length_append,
          List.length_singleton]
        exact ⟨by omega, hpb2, hcb⟩
    | R1 =>
      have hs1_ne : st.1 ≠ 0 := by
        intro hs1_0
        obtain ⟨t, ht, hcr, hcase⟩ := hinv1 (by omega)
        have hspec := hbud t pref.length ht hx_pos
        dsimp only at hspec
        rw [htake_drop t ht, hw_t t ht, hw_at] at hspec
        rcases hcase with ⟨hb1, hcb⟩ | ⟨hb2, hcb⟩
        · exact hspec.1 hb1 rfl ⟨hcb, by omega⟩
        · exact hspec.2.2.1 hb2 rfl ⟨hcb, by omega⟩
      have hbeq : (st.1 == 0) = false := beq_false_of_ne hs1_ne
      simp only [threatRunM2, threatStepM2, hbeq]
      refine ih (pref ++ [DecorM2.R1]) st hcat' ⟨hle12, hle2, ?_, ?_⟩
      · intro hs1
        obtain ⟨t, ht, hcr, hcase⟩ := hinv1 hs1
        refine ⟨t, by simp; omega, ?_⟩
        rw [drop_append_singleton ht, List.filter_append, List.filter_append,
            getD_append_left_decor ht]
        simp only [List.filter, show (DecorM2.R1 == DecorM2.B0) = false by rfl,
          show (DecorM2.R1 == DecorM2.R0) = false by rfl, List.append_nil]
        exact ⟨hcr, hcase⟩
      · intro hs2
        obtain ⟨t, ht, hcr, hpb2, hcb⟩ := hinv2 hs2
        refine ⟨t, by simp; omega, ?_⟩
        rw [drop_append_singleton ht, List.filter_append, List.filter_append,
            getD_append_left_decor ht]
        simp only [List.filter, show (DecorM2.R1 == DecorM2.B0) = false by rfl,
          show (DecorM2.R1 == DecorM2.R0) = false by rfl, List.append_nil]
        exact ⟨hcr, hpb2, hcb⟩
    | R2 =>
      have hs1_gt1 : ¬ (st.1 ≤ 1) := by
        intro hs1_le1
        obtain ⟨t, ht, hcr, hcase⟩ := hinv1 (by omega)
        have hspec := hbud t pref.length ht hx_pos
        dsimp only at hspec
        rw [htake_drop t ht, hw_t t ht, hw_at] at hspec
        rcases hcase with ⟨hb1, hcb⟩ | ⟨hb2, hcb⟩
        · exact hspec.2.1 hb1 rfl ⟨hcb, by omega⟩
        · exact hspec.2.2.2 hb2 rfl ⟨hcb, by omega⟩
      simp only [threatRunM2, threatStepM2, hs1_gt1, ↓reduceIte]
      refine ih (pref ++ [DecorM2.R2]) st hcat'
        ⟨hle12, hle2, fun h => by omega, fun h => by omega⟩

/-! ### 6. End-to-End Bridge: Every `1324`-Avoiding Permutation Is Accepted by `threatAcceptsM2` -/

theorem isPerm_mem_of_lt_1324 {n : Nat} {p : List Nat} (hp : IsPerm n p) {v : Nat} (hv : v < n) :
    v ∈ p := by
  by_contra hnot
  have hsub : ∀ x ∈ p, x ∈ (List.range n).erase v := by
    intro x hx
    have hne : x ≠ v := fun e => hnot (e ▸ hx)
    rw [List.mem_erase_of_ne hne, List.mem_range]
    exact hp.2.2 x hx
  have hle := length_le_of_nodup_subset hp.2.1 hsub
  have hlen := List.length_erase_of_mem (List.mem_range.mpr hv)
  rw [List.length_range] at hlen
  have hplen := hp.1
  omega

private theorem exists_idx_of_mem_1324 {p : List Nat} {v : Nat} (h : v ∈ p) :
    ∃ i < p.length, p.getD i 0 = v := by
  induction p with
  | nil => simp at h
  | cons a as ih =>
    rw [List.mem_cons] at h
    rcases h with rfl | h'
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨k, hk, heq⟩ := ih h'
      exact ⟨k + 1, by simp; omega, heq⟩

private theorem find?_none_imp_1324 {α : Type} (f : α → Bool) :
    ∀ (l : List α), l.find? f = none → ∀ x ∈ l, f x = false
  | [], _, _, hx => by simp at hx
  | a :: as, h, x, hx => by
    simp only [List.find?] at h
    cases hfa : f a with
    | true => rw [hfa] at h; simp at h
    | false =>
      rw [hfa] at h
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hfa
      · exact find?_none_imp_1324 f as h x hx'

private theorem find?_some_imp_1324 {α : Type} (f : α → Bool) :
    ∀ {l : List α} {x : α}, l.find? f = some x → x ∈ l ∧ f x = true
  | [], _, h => by simp [List.find?] at h
  | a :: as, x, h => by
    simp only [List.find?] at h
    cases hfa : f a with
    | true =>
      rw [hfa] at h; injection h with hax; subst hax
      exact ⟨List.mem_cons_self, hfa⟩
    | false =>
      rw [hfa] at h
      obtain ⟨hm, hf⟩ := find?_some_imp_1324 f h
      exact ⟨List.mem_cons_of_mem a hm, hf⟩

theorem invPos1324_spec {n : Nat} {p : List Nat} (hp : IsPerm n p) {v : Nat} (hv : v < n) :
    invPos1324 p v < p.length ∧ p.getD (invPos1324 p v) 0 = v := by
  unfold invPos1324
  cases hf : (List.range p.length).find? (fun i => p.getD i 0 == v) with
  | none =>
    obtain ⟨i, hi, heq⟩ := exists_idx_of_mem_1324 (isPerm_mem_of_lt_1324 hp hv)
    have hfalse := find?_none_imp_1324 _ _ hf i (List.mem_range.mpr hi)
    simp [heq] at hfalse
  | some idx =>
    obtain ⟨hm, hbeq⟩ := find?_some_imp_1324 _ hf
    rw [List.mem_range] at hm
    exact ⟨hm, eq_of_beq hbeq⟩

theorem invPos1324_getD {p : List Nat} (hnd : p.Nodup) {j : Nat} (hj : j < p.length) :
    invPos1324 p (p.getD j 0) = j := by
  unfold invPos1324
  cases hf : (List.range p.length).find? (fun i => p.getD i 0 == p.getD j 0) with
  | none =>
    have hfalse := find?_none_imp_1324 _ _ hf j (List.mem_range.mpr hj)
    simp at hfalse
  | some idx =>
    obtain ⟨hm, hbeq⟩ := find?_some_imp_1324 _ hf
    rw [List.mem_range] at hm
    have heq : p.getD idx 0 = p.getD j 0 := eq_of_beq hbeq
    by_contra hne
    exact nodup_getD_ne_1324 hnd hm hj hne heq

private theorem drop_map_st {α β : Type} (f : α → β) :
    ∀ (k : Nat) (l : List α), (l.map f).drop k = (l.drop k).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: as => drop_map_st f k as

private theorem take_map_st {α β : Type} (f : α → β) :
    ∀ (k : Nat) (l : List α), (l.map f).take k = (l.take k).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, a :: as => congrArg (f a :: ·) (take_map_st f k as)

private theorem length_filter_map_st {α β : Type} (f : α → β) (pred : β → Bool) :
    ∀ (l : List α), ((l.map f).filter pred).length = (l.filter (fun x => pred (f x))).length
  | [] => rfl
  | a :: as => by
    simp only [List.map_cons, List.filter]
    cases pred (f a) <;> simp [length_filter_map_st f pred as]

private theorem getD_take_st {l : List Nat} {b k : Nat} (hk : k < b) :
    (l.take b).getD k 0 = l.getD k 0 := by
  induction l generalizing b k with
  | nil => simp
  | cons a as ih =>
    cases b with
    | zero => omega
    | succ b' =>
      cases k with
      | zero => rfl
      | succ k' => exact ih (by omega)

private theorem getD_drop_st {l : List Nat} :
    ∀ (a k : Nat), (l.drop a).getD k 0 = l.getD (a + k) 0
  | 0, k => by simp
  | a + 1, k => by
    cases l with
    | nil => simp
    | cons _ as =>
      rw [List.drop_succ_cons, getD_drop_st (l := as) a k]
      have hidx : a + 1 + k = (a + k) + 1 := by omega
      rw [hidx]; rfl

private theorem mem_drop_take_range_1324 {n a b v : Nat}
    (ha : a ≤ v) (hb : v < a + b) (hn : a + b ≤ n) :
    v ∈ ((List.range n).drop a).take b := by
  have hlen : (((List.range n).drop a).take b).length = b := by simp; omega
  have hlt : v - a < (((List.range n).drop a).take b).length := by omega
  have hmem := getD_mem_of_lt_1324 hlt
  rw [getD_take_st (by omega), getD_drop_st] at hmem
  have hrange : (List.range n).getD (a + (v - a)) 0 = a + (v - a) := by
    have hm := getD_map_range_st n id 0 (i := a + (v - a)) (by omega)
    rw [List.map_id] at hm; exact hm
  rw [hrange, show a + (v - a) = v by omega] at hmem
  exact hmem

private theorem nodup_map_getD_1324 {p : List Nat} (hnd : p.Nodup) :
    ∀ {l : List Nat}, l.Nodup → (∀ j ∈ l, j < p.length) → (l.map (fun j => p.getD j 0)).Nodup
  | [], _, _ => List.nodup_nil
  | j :: js, hnd_l, hlt => by
    simp only [List.map_cons]
    rw [List.nodup_cons] at hnd_l ⊢
    refine ⟨?_, nodup_map_getD_1324 hnd hnd_l.2 (fun x hx => hlt x (List.mem_cons_of_mem j hx))⟩
    rw [List.mem_map]
    rintro ⟨k, hk, heq⟩
    have hjk : k ≠ j := fun e => hnd_l.1 (e ▸ hk)
    exact nodup_getD_ne_1324 hnd (hlt k (List.mem_cons_of_mem j hk))
      (hlt j List.mem_cons_self) hjk heq

private theorem decorLetterAtM2_eq_B0_of_rlmax {p : List Nat} {col : List Bool} {j : Nat}
    (hrl : isBlueRLMaxB p col j = true) : decorLetterAtM2 p col j = DecorM2.B0 := by
  have hcol : col.getD j false = true := by
    unfold isBlueRLMaxB at hrl; rw [Bool.and_eq_true] at hrl; exact hrl.1
  have hp0 : p_ne p col j = 0 := p_ne_eq_zero_of_isBlueRLMaxB hrl
  unfold decorLetterAtM2
  simp [hcol, hp0]

private theorem decorLetterAtM2_eq_R0_of_lrmin {p : List Nat} {col : List Bool} {j : Nat}
    (hlr : isRedLRMinB p col j = true) : decorLetterAtM2 p col j = DecorM2.R0 := by
  have hcol : col.getD j false = false := by
    unfold isRedLRMinB at hlr; rw [Bool.and_eq_true, Bool.not_eq_true'] at hlr; exact hlr.1
  have hq0 : q_sw p col j = 0 := q_sw_eq_zero_of_isRedLRMinB hlr
  unfold decorLetterAtM2
  simp [hcol, hq0]

private theorem decorLetterAtM2_B1_inv {p : List Nat} {col : List Bool} {i : Nat}
    (h : decorLetterAtM2 p col i = DecorM2.B1) :
    col.getD i false = true ∧ p_ne p col i = 1 := by
  unfold decorLetterAtM2 at h
  cases hc : col.getD i false with
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h0 : q_sw p col i == 0
    · simp [h0] at h
    · by_cases h1 : q_sw p col i == 1 <;> simp [h0, h1] at h
  | true =>
    simp only [hc, ↓reduceIte] at h
    by_cases h0 : p_ne p col i == 0
    · simp [h0] at h
    · by_cases h1 : p_ne p col i == 1
      · exact ⟨rfl, eq_of_beq h1⟩
      · simp [h0, h1] at h

private theorem decorLetterAtM2_B2_inv {p : List Nat} {col : List Bool} {i : Nat}
    (h : decorLetterAtM2 p col i = DecorM2.B2) :
    col.getD i false = true ∧ 2 ≤ p_ne p col i := by
  unfold decorLetterAtM2 at h
  cases hc : col.getD i false with
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h0 : q_sw p col i == 0
    · simp [h0] at h
    · by_cases h1 : q_sw p col i == 1 <;> simp [h0, h1] at h
  | true =>
    simp only [hc, ↓reduceIte] at h
    by_cases h0 : p_ne p col i == 0
    · simp [h0] at h
    · by_cases h1 : p_ne p col i == 1
      · simp [h0, h1] at h
      · have hne0 : p_ne p col i ≠ 0 := fun e => h0 (beq_iff_eq.mpr e)
        have hne1 : p_ne p col i ≠ 1 := fun e => h1 (beq_iff_eq.mpr e)
        exact ⟨rfl, by omega⟩

private theorem decorLetterAtM2_R1_inv {p : List Nat} {col : List Bool} {i : Nat}
    (h : decorLetterAtM2 p col i = DecorM2.R1) :
    col.getD i false = false ∧ q_sw p col i = 1 := by
  unfold decorLetterAtM2 at h
  cases hc : col.getD i false with
  | true =>
    simp only [hc, ↓reduceIte] at h
    by_cases h0 : p_ne p col i == 0
    · simp [h0] at h
    · by_cases h1 : p_ne p col i == 1 <;> simp [h0, h1] at h
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h0 : q_sw p col i == 0
    · simp [h0] at h
    · by_cases h1 : q_sw p col i == 1
      · exact ⟨rfl, eq_of_beq h1⟩
      · simp [h0, h1] at h

private theorem decorLetterAtM2_R2_inv {p : List Nat} {col : List Bool} {i : Nat}
    (h : decorLetterAtM2 p col i = DecorM2.R2) :
    col.getD i false = false ∧ 2 ≤ q_sw p col i := by
  unfold decorLetterAtM2 at h
  cases hc : col.getD i false with
  | true =>
    simp only [hc, ↓reduceIte] at h
    by_cases h0 : p_ne p col i == 0
    · simp [h0] at h
    · by_cases h1 : p_ne p col i == 1 <;> simp [h0, h1] at h
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h0 : q_sw p col i == 0
    · simp [h0] at h
    · by_cases h1 : q_sw p col i == 1
      · simp [h0, h1] at h
      · have hne0 : q_sw p col i ≠ 0 := fun e => h0 (beq_iff_eq.mpr e)
        have hne1 : q_sw p col i ≠ 1 := fun e => h1 (beq_iff_eq.mpr e)
        exact ⟨rfl, by omega⟩

/-- The `M = 2` decorated value word `valueWordM2 n p col` of any `1324`-avoiding staircase-coloured
permutation `(p, col)` satisfies `WordBudgetValidM2`. -/
theorem wordBudgetValidM2_valueWordM2 {n : Nat} {p : List Nat} {col : List Bool}
    (hp : IsPerm n p) (hav : Avoids1324 p) (hst : IsStaircaseColoured p col) :
    WordBudgetValidM2 (valueWordM2 n p col) := by
  intro t1 t2 ht12 ht2w
  have hwlen : (valueWordM2 n p col).length = n := by simp [valueWordM2]
  have ht2 : t2 < n := by omega
  have ht1 : t1 < n := by omega
  dsimp only
  have hget1 : (valueWordM2 n p col).getD t1 DecorM2.B0 =
      decorLetterAtM2 p col (invPos1324 p t1) :=
    getD_map_range_st n _ DecorM2.B0 ht1
  have hget2 : (valueWordM2 n p col).getD t2 DecorM2.B0 =
      decorLetterAtM2 p col (invPos1324 p t2) :=
    getD_map_range_st n _ DecorM2.B0 ht2
  rw [hget1, hget2]
  obtain ⟨hib, hp_ib⟩ := invPos1324_spec hp ht1
  obtain ⟨hir, hp_ir⟩ := invPos1324_spec hp ht2
  have hval : p.getD (invPos1324 p t1) 0 < p.getD (invPos1324 p t2) 0 := by omega
  -- Lower bound `countB0InValRange ≤ cb0` and `countR0InValRange ≤ cr0` via `j ↦ p.getD j 0`!
  have hcb_ge : countB0InValRange p col t1 t2 ≤
      ((((valueWordM2 n p col).drop (t1 + 1)).take (t2 - t1 - 1)).filter
        (· == DecorM2.B0)).length := by
    unfold valueWordM2 countB0InValRange
    rw [drop_map_st, take_map_st, length_filter_map_st]
    let src := (List.range p.length).filter fun j =>
      decide (t1 < p.getD j 0 ∧ p.getD j 0 < t2) && isBlueRLMaxB p col j
    have hnd_src : src.Nodup :=
      List.Pairwise.filter _ (List.Pairwise.imp (fun h => Nat.ne_of_lt h) List.pairwise_lt_range)
    have hlt_src : ∀ j ∈ src, j < p.length := by
      intro j hj; rw [List.mem_filter, List.mem_range] at hj; exact hj.1
    have hnd_img : (src.map (fun j => p.getD j 0)).Nodup :=
      nodup_map_getD_1324 hp.2.1 hnd_src hlt_src
    have hlen_eq : (src.map (fun j => p.getD j 0)).length = src.length := List.length_map _
    rw [← hlen_eq]
    refine length_le_of_nodup_subset hnd_img ?_
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hj_len, ⟨ht1_j, hj_t2⟩, hrl_j⟩ := hj
    rw [List.mem_filter]
    refine ⟨mem_drop_take_range_1324 (by omega) (by omega) (by omega), ?_⟩
    rw [invPos1324_getD hp.2.1 hj_len, decorLetterAtM2_eq_B0_of_rlmax hrl_j]
    rfl
  have hcr_ge : countR0InValRange p col t1 t2 ≤
      ((((valueWordM2 n p col).drop (t1 + 1)).take (t2 - t1 - 1)).filter
        (· == DecorM2.R0)).length := by
    unfold valueWordM2 countR0InValRange
    rw [drop_map_st, take_map_st, length_filter_map_st]
    let src := (List.range p.length).filter fun j =>
      decide (t1 < p.getD j 0 ∧ p.getD j 0 < t2) && isRedLRMinB p col j
    have hnd_src : src.Nodup :=
      List.Pairwise.filter _ (List.Pairwise.imp (fun h => Nat.ne_of_lt h) List.pairwise_lt_range)
    have hlt_src : ∀ j ∈ src, j < p.length := by
      intro j hj; rw [List.mem_filter, List.mem_range] at hj; exact hj.1
    have hnd_img : (src.map (fun j => p.getD j 0)).Nodup :=
      nodup_map_getD_1324 hp.2.1 hnd_src hlt_src
    have hlen_eq : (src.map (fun j => p.getD j 0)).length = src.length := List.length_map _
    rw [← hlen_eq]
    refine length_le_of_nodup_subset hnd_img ?_
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hj_len, ⟨ht1_j, hj_t2⟩, hlr_j⟩ := hj
    rw [List.mem_filter]
    refine ⟨mem_drop_take_range_1324 (by omega) (by omega) (by omega), ?_⟩
    rw [invPos1324_getD hp.2.1 hj_len, decorLetterAtM2_eq_R0_of_lrmin hlr_j]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hb1 hr1 ⟨hcb_lt, hcr_lt⟩
    obtain ⟨hblue, hp_eq⟩ := decorLetterAtM2_B1_inv hb1
    obtain ⟨hred, hq_eq⟩ := decorLetterAtM2_R1_inv hr1
    have hmain := budgetExtrema_theorem hp.2.1 hav hst hib hir hblue hred hval
    rw [hp_ib, hp_ir] at hmain
    exact hmain ⟨by omega, by omega⟩
  · intro hb1 hr2 ⟨hcb_lt, hcr_lt⟩
    obtain ⟨hblue, hp_eq⟩ := decorLetterAtM2_B1_inv hb1
    obtain ⟨hred, hq_ge⟩ := decorLetterAtM2_R2_inv hr2
    have hmain := budgetExtrema_theorem hp.2.1 hav hst hib hir hblue hred hval
    rw [hp_ib, hp_ir] at hmain
    exact hmain ⟨by omega, by omega⟩
  · intro hb2 hr1 ⟨hcb_lt, hcr_lt⟩
    obtain ⟨hblue, hp_ge⟩ := decorLetterAtM2_B2_inv hb2
    obtain ⟨hred, hq_eq⟩ := decorLetterAtM2_R1_inv hr1
    have hmain := budgetExtrema_theorem hp.2.1 hav hst hib hir hblue hred hval
    rw [hp_ib, hp_ir] at hmain
    exact hmain ⟨by omega, by omega⟩
  · intro hb2 hr2 ⟨hcb_lt, hcr_lt⟩
    obtain ⟨hblue, hp_ge⟩ := decorLetterAtM2_B2_inv hb2
    obtain ⟨hred, hq_ge⟩ := decorLetterAtM2_R2_inv hr2
    have hmain := budgetExtrema_theorem hp.2.1 hav hst hib hir hblue hred hval
    rw [hp_ib, hp_ir] at hmain
    exact hmain ⟨by omega, by omega⟩

/-- **End-to-End `M = 2` Threat-Automaton Soundness Theorem**:
For every `1324`-avoiding permutation `p` of `{0, ..., n - 1}` and any valid staircase colouring `col`
(in particular `col = greedyGrid p`), the 6-state threat automaton accepts `valueWordM2 n p col`. -/
theorem threatAcceptsM2_valueWordM2 {n : Nat} {p : List Nat} {col : List Bool}
    (hp : IsPerm n p) (hav : Avoids1324 p) (hst : IsStaircaseColoured p col) :
    threatAcceptsM2 (valueWordM2 n p col) = true :=
  threatAcceptsM2_of_wordBudgetValid (wordBudgetValidM2_valueWordM2 hp hav hst)

theorem threatAcceptsM2_greedyGrid {n : Nat} {p : List Nat}
    (hp : IsPerm n p) (hav : Avoids1324 p) :
    threatAcceptsM2 (valueWordM2 n p (greedyGrid p)) = true :=
  threatAcceptsM2_valueWordM2 hp hav (greedyGrid_isStaircaseColoured hp hav)

end Stats.Permutations
