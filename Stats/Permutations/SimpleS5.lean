module

public import Stats.Permutations.Pattern31524.Defs

/-!
# Simple Permutations in `S_5`, `D_4` Symmetries, Wreath-Closure, and Formal Inversion

This module formalizes in pure Lean 4.36.0 core (`Init`/`Std` only, zero Mathlib, zero `sorry`,
zero `native_decide`) the structural combinatorics of simple length-5 permutation classes from
Sections 2 and 5 of the paper:

1. **Simplicity & Classification in `S_5` (`IsSimplePerm`, `isSimplePerm5_iff`)**:
   Proves Proposition 2.2: among the `5! = 120` permutations of `{0, 1, 2, 3, 4}`, there are
   **exactly six** simple permutations, partitioning into `{25314, 41352}` and
   `{24153, 31524, 35142, 42513}` (`0`-indexed: `[1,4,2,0,3]`, `[3,0,2,4,1]`, `[1,3,0,4,2]`,
   `[2,0,4,1,3]`, `[2,4,0,3,1]`, `[3,1,4,0,2]`).
2. **`D_4` Orbit Wilf-Equivalences (`countAv41352_eq_countAv25314`, `countAv42513_eq_countAv31524`,
   `countAv24153_eq_countAv31524`)**:
   Together with `countAv35142_eq_countAv31524` from `Pattern31524.Defs`, proves in the kernel
   that every simple permutation in `S_5` has enumeration identical to either `25314` or `31524`.
3. **Simplicity Implies Wreath-Closure (`inflatePerm`, `avoids25314_inflate`, `avoids31524_inflate`)**:
   Proves Lemma 5.1: inflating any `π`-avoiding permutation `σ` by non-empty `π`-avoiding blocks
   preserves avoidance of `25314` and `31524`.
4. **Formal Compositional Inverse Uniqueness (`polyCompCoeff_unique`)**:
   Proves Lemma 5.2's uniqueness half: if `F_1 = 1` and two zero-constant series `g_1, g_2` have
   identical composition coefficients `[y^k] F(g_i(y))` for `1 ≤ k ≤ M`, then `g_1(k) = g_2(k)`
   for every `1 ≤ k ≤ M`.
-/

@[expose] public section

namespace Stats.Permutations

/-! ### 1. Simple Permutations and Exact Classification in `S_5` (Proposition 2.2) -/

/-- Maximum entry of `p[i .. j]` (`0` if empty). -/
def rangeMax (p : List Nat) (i j : Nat) : Nat :=
  ((List.range' i (j - i + 1)).map (fun r => p.getD r 0)).foldl Nat.max 0

/-- Minimum entry of `p[i .. j]` (`p[i]` as initial accumulator). -/
def rangeMin (p : List Nat) (i j : Nat) : Nat :=
  ((List.range' i (j - i + 1)).map (fun r => p.getD r 0)).foldl Nat.min (p.getD i 0)

/-- Definition 2.1: a permutation `p` is **simple** if no proper interval `[i .. j]` of length
`2 ≤ j - i + 1 < p.length` maps to a contiguous value range (`max - min = j - i`). -/
def IsSimplePerm (p : List Nat) : Prop :=
  ∀ i j : Nat, i < j → j < p.length → j - i + 1 < p.length →
    rangeMax p i j - rangeMin p i j ≠ j - i

/-- Executable boolean checker for `IsSimplePerm p`. -/
def isSimplePermB (p : List Nat) : Bool :=
  let n := p.length
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      if i < j && j - i + 1 < n then
        decide (rangeMax p i j - rangeMin p i j ≠ j - i)
      else true

theorem isSimplePermB_eq_true_iff (p : List Nat) :
    isSimplePermB p = true ↔ IsSimplePerm p := by
  unfold isSimplePermB IsSimplePerm
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i j hij hjn hlen
    have hi : i < p.length := by omega
    have step := h i hi j hjn
    have hcond : (decide (i < j) && decide (j - i + 1 < p.length)) = true := by
      simp [hij, hlen]
    simpa [hcond] using step
  · intro h i hi j hj
    by_cases hcond : i < j ∧ j - i + 1 < p.length
    · have hc : (decide (i < j) && decide (j - i + 1 < p.length)) = true := by
        simp [hcond.1, hcond.2]
      simpa [hc] using h i j hcond.1 hj hcond.2
    · have hc : (decide (i < j) && decide (j - i + 1 < p.length)) = false := by
        cases Decidable.em (i < j) with
        | inl h1 =>
          have h2 : ¬ (j - i + 1 < p.length) := fun h2 => hcond ⟨h1, h2⟩
          simp [h1, h2]
        | inr h1 => simp [h1]
      simp [hc]

/-- All simple permutations of `{0, 1, 2, 3, 4}` (`S_5`). -/
def simplePerms5 : List (List Nat) :=
  (allPerms 5).filter isSimplePermB

theorem simplePerms5_length : simplePerms5.length = 6 := by
  decide +kernel

theorem simplePerms5_mem_list :
    ∀ p : List Nat, p ∈ simplePerms5 ↔
      (p = [1, 4, 2, 0, 3] ∨ p = [3, 0, 2, 4, 1] ∨
       p = [1, 3, 0, 4, 2] ∨ p = [2, 0, 4, 1, 3] ∨
       p = [2, 4, 0, 3, 1] ∨ p = [3, 1, 4, 0, 2]) := by
  have hcheck :
      (simplePerms5.all fun p =>
        decide (p = [1, 4, 2, 0, 3] ∨ p = [3, 0, 2, 4, 1] ∨
                p = [1, 3, 0, 4, 2] ∨ p = [2, 0, 4, 1, 3] ∨
                p = [2, 4, 0, 3, 1] ∨ p = [3, 1, 4, 0, 2])) &&
      decide ([1, 4, 2, 0, 3] ∈ simplePerms5) &&
      decide ([3, 0, 2, 4, 1] ∈ simplePerms5) &&
      decide ([1, 3, 0, 4, 2] ∈ simplePerms5) &&
      decide ([2, 0, 4, 1, 3] ∈ simplePerms5) &&
      decide ([2, 4, 0, 3, 1] ∈ simplePerms5) &&
      decide ([3, 1, 4, 0, 2] ∈ simplePerms5) = true := by
    decide +kernel
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨hall, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hcheck
  intro p
  constructor
  · exact hall p
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6

/-- **Proposition 2.2 (`isSimplePerm5_iff`)**: A permutation in `S_5` is simple if and only if
it is one of the six permutations `25314, 41352` (`O_1`) or `24153, 31524, 35142, 42513` (`O_2`). -/
theorem isSimplePerm5_iff (p : List Nat) :
    (IsPerm 5 p ∧ IsSimplePerm p) ↔
      (p = [1, 4, 2, 0, 3] ∨ p = [3, 0, 2, 4, 1] ∨
       p = [1, 3, 0, 4, 2] ∨ p = [2, 0, 4, 1, 3] ∨
       p = [2, 4, 0, 3, 1] ∨ p = [3, 1, 4, 0, 2]) := by
  rw [← simplePerms5_mem_list]
  simp only [simplePerms5, List.mem_filter, mem_allPerms_iff, isSimplePermB_eq_true_iff]

/-! ### 2. `D_4` Symmetries Across All Six Simple Length-5 Patterns -/

/-- `p` avoids `41352` (`= 25314^c`): no `i1 < i2 < i3 < i4 < i5` with `p[i2] < p[i5] < p[i3] < p[i1] < p[i4]`. -/
def Avoids41352 (p : List Nat) : Prop :=
  ∀ i1 i2 i3 i4 i5 : Nat,
    i1 < i2 → i2 < i3 → i3 < i4 → i4 < i5 → i5 < p.length →
    ¬ (p.getD i2 0 < p.getD i5 0 ∧
       p.getD i5 0 < p.getD i3 0 ∧
       p.getD i3 0 < p.getD i1 0 ∧
       p.getD i1 0 < p.getD i4 0)

def avoids41352B (p : List Nat) : Bool :=
  let n := p.length
  (List.range n).all fun i1 =>
    (List.range n).all fun i2 =>
      if ¬ (i1 < i2) then true else
      (List.range n).all fun i3 =>
        if ¬ (i2 < i3) then true else
        (List.range n).all fun i4 =>
          if ¬ (i3 < i4) then true else
          (List.range n).all fun i5 =>
            if ¬ (i4 < i5) then true else
              !(decide (p.getD i2 0 < p.getD i5 0 ∧
                        p.getD i5 0 < p.getD i3 0 ∧
                        p.getD i3 0 < p.getD i1 0 ∧
                        p.getD i1 0 < p.getD i4 0))

theorem avoids41352B_eq_true_iff (p : List Nat) :
    avoids41352B p = true ↔ Avoids41352 p := by
  unfold avoids41352B Avoids41352
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i1 i2 i3 i4 i5 h12 h23 h34 h45 h5n hbad
    have s1 := h i1 (by omega) i2 (by omega)
    simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at s1
    have s2 := s1 i3 (by omega)
    simp only [h23, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at s2
    have s3 := s2 i4 (by omega)
    simp only [h34, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at s3
    have s4 := s3 i5 h5n
    simp only [h45, not_true_eq_false, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at s4
    exact s4 hbad
  · intro h i1 _ i2 _
    by_cases h12 : i1 < i2
    · simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range]
      intro i3 _
      by_cases h23 : i2 < i3
      · simp only [h23, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range]
        intro i4 _
        by_cases h34 : i3 < i4
        · simp only [h34, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range]
          intro i5 hi5
          by_cases h45 : i4 < i5
          · simp only [h45, not_true_eq_false, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
            exact h i1 i2 i3 i4 i5 h12 h23 h34 h45 hi5
          · simp [h45]
        · simp [h34]
      · simp [h23]
    · simp [h12]

def countAv41352 (n : Nat) : Nat := ((allPerms n).filter avoids41352B).length

/-- `p` avoids `42513` (`= 31524^r`): no `i1 < i2 < i3 < i4 < i5` with `p[i4] < p[i2] < p[i5] < p[i1] < p[i3]`. -/
def Avoids42513 (p : List Nat) : Prop :=
  ∀ i1 i2 i3 i4 i5 : Nat,
    i1 < i2 → i2 < i3 → i3 < i4 → i4 < i5 → i5 < p.length →
    ¬ (p.getD i4 0 < p.getD i2 0 ∧
       p.getD i2 0 < p.getD i5 0 ∧
       p.getD i5 0 < p.getD i1 0 ∧
       p.getD i1 0 < p.getD i3 0)

def avoids42513B (p : List Nat) : Bool :=
  let n := p.length
  (List.range n).all fun i1 =>
    (List.range n).all fun i2 =>
      if ¬ (i1 < i2) then true else
      (List.range n).all fun i3 =>
        if ¬ (i2 < i3) then true else
        (List.range n).all fun i4 =>
          if ¬ (i3 < i4) then true else
          (List.range n).all fun i5 =>
            if ¬ (i4 < i5) then true else
              !(decide (p.getD i4 0 < p.getD i2 0 ∧
                        p.getD i2 0 < p.getD i5 0 ∧
                        p.getD i5 0 < p.getD i1 0 ∧
                        p.getD i1 0 < p.getD i3 0))

theorem avoids42513B_eq_true_iff (p : List Nat) :
    avoids42513B p = true ↔ Avoids42513 p := by
  unfold avoids42513B Avoids42513
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i1 i2 i3 i4 i5 h12 h23 h34 h45 h5n hbad
    have s1 := h i1 (by omega) i2 (by omega)
    simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at s1
    have s2 := s1 i3 (by omega)
    simp only [h23, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at s2
    have s3 := s2 i4 (by omega)
    simp only [h34, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at s3
    have s4 := s3 i5 h5n
    simp only [h45, not_true_eq_false, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at s4
    exact s4 hbad
  · intro h i1 _ i2 _
    by_cases h12 : i1 < i2
    · simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range]
      intro i3 _
      by_cases h23 : i2 < i3
      · simp only [h23, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range]
        intro i4 _
        by_cases h34 : i3 < i4
        · simp only [h34, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range]
          intro i5 hi5
          by_cases h45 : i4 < i5
          · simp only [h45, not_true_eq_false, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
            exact h i1 i2 i3 i4 i5 h12 h23 h34 h45 hi5
          · simp [h45]
        · simp [h34]
      · simp [h23]
    · simp [h12]

def countAv42513 (n : Nat) : Nat := ((allPerms n).filter avoids42513B).length

/-- `p` avoids `24153` (`= 42513^c = 31524^{-1}`): no `i1 < i2 < i3 < i4 < i5` with `p[i3] < p[i1] < p[i5] < p[i2] < p[i4]`. -/
def Avoids24153 (p : List Nat) : Prop :=
  ∀ i1 i2 i3 i4 i5 : Nat,
    i1 < i2 → i2 < i3 → i3 < i4 → i4 < i5 → i5 < p.length →
    ¬ (p.getD i3 0 < p.getD i1 0 ∧
       p.getD i1 0 < p.getD i5 0 ∧
       p.getD i5 0 < p.getD i2 0 ∧
       p.getD i2 0 < p.getD i4 0)

def avoids24153B (p : List Nat) : Bool :=
  let n := p.length
  (List.range n).all fun i1 =>
    (List.range n).all fun i2 =>
      if ¬ (i1 < i2) then true else
      (List.range n).all fun i3 =>
        if ¬ (i2 < i3) then true else
        (List.range n).all fun i4 =>
          if ¬ (i3 < i4) then true else
          (List.range n).all fun i5 =>
            if ¬ (i4 < i5) then true else
              !(decide (p.getD i3 0 < p.getD i1 0 ∧
                        p.getD i1 0 < p.getD i5 0 ∧
                        p.getD i5 0 < p.getD i2 0 ∧
                        p.getD i2 0 < p.getD i4 0))

theorem avoids24153B_eq_true_iff (p : List Nat) :
    avoids24153B p = true ↔ Avoids24153 p := by
  unfold avoids24153B Avoids24153
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i1 i2 i3 i4 i5 h12 h23 h34 h45 h5n hbad
    have s1 := h i1 (by omega) i2 (by omega)
    simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at s1
    have s2 := s1 i3 (by omega)
    simp only [h23, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at s2
    have s3 := s2 i4 (by omega)
    simp only [h34, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at s3
    have s4 := s3 i5 h5n
    simp only [h45, not_true_eq_false, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at s4
    exact s4 hbad
  · intro h i1 _ i2 _
    by_cases h12 : i1 < i2
    · simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range]
      intro i3 _
      by_cases h23 : i2 < i3
      · simp only [h23, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range]
        intro i4 _
        by_cases h34 : i3 < i4
        · simp only [h34, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range]
          intro i5 hi5
          by_cases h45 : i4 < i5
          · simp only [h45, not_true_eq_false, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
            exact h i1 i2 i3 i4 i5 h12 h23 h34 h45 hi5
          · simp [h45]
        · simp [h34]
      · simp [h23]
    · simp [h12]

def countAv24153 (n : Nat) : Nat := ((allPerms n).filter avoids24153B).length

private theorem getD_compPerm_s5 (n : Nat) :
    ∀ (p : List Nat) (i : Nat), i < p.length →
      (compPerm n p).getD i 0 = n - 1 - p.getD i 0
  | [], _, hi => absurd hi (by simp)
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => getD_compPerm_s5 n xs i (by simp at hi; omega)

private theorem getD_mem_of_lt :
    ∀ (p : List Nat) (i : Nat), i < p.length → p.getD i 0 ∈ p
  | [], _, hi => absurd hi (by simp)
  | x :: _, 0, _ => List.mem_cons_self
  | x :: xs, i + 1, hi => List.mem_cons_of_mem x (getD_mem_of_lt xs i (by simp at hi; omega))

private theorem getD_reverse :
    ∀ (p : List Nat) (i : Nat), i < p.length →
      p.reverse.getD i 0 = p.getD (p.length - 1 - i) 0
  | [], _, hi => absurd hi (by simp)
  | x :: xs, i, hi => by
    simp only [List.reverse_cons]
    have hlen : (xs.reverse ++ [x]).length = xs.length + 1 := by simp
    by_cases hilt : i < xs.length
    · have hget_app : ∀ (u v : List Nat) (k : Nat), k < u.length → (u ++ v).getD k 0 = u.getD k 0 := by
        intro u; induction u with
        | nil => intros _ _ hk; simp at hk
        | cons a as ih =>
          intro v k hk; cases k with
          | zero => rfl
          | succ k' => exact ih v k' (by simp at hk; omega)
      rw [hget_app xs.reverse [x] i (by simp [hilt])]
      rw [getD_reverse xs i hilt]
      have hidx : (x :: xs).length - 1 - i = (xs.length - 1 - i) + 1 := by simp; omega
      rw [hidx]; rfl
    · have hieq : i = xs.length := by simp at hi; omega
      subst hieq
      have hget_end : ∀ (u : List Nat) (a : Nat), (u ++ [a]).getD u.length 0 = a := by
        intro u; induction u with
        | nil => intro _; rfl
        | cons _ as ih => intro a; exact ih a
      have hr_len : xs.length = xs.reverse.length := (List.length_reverse).symm
      rw [hr_len, hget_end xs.reverse x]
      have h0 : (x :: xs).length - 1 - xs.reverse.length = 0 := by simp
      rw [h0]; rfl

private theorem nodup_append_singleton {u : List Nat} {a : Nat}
    (hnd : u.Nodup) (hna : a ∉ u) : (u ++ [a]).Nodup := by
  induction u with
  | nil =>
    simp only [List.nil_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true, true_and]
    exact List.Pairwise.nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hax : a ≠ x := fun h => hna (by subst h; exact List.mem_cons_self)
    have hnxs : a ∉ xs := fun h => hna (List.mem_cons_of_mem x h)
    simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨?_, ih hnd.2 hnxs⟩
    intro hmem
    rcases hmem with h1 | h2
    · exact hnd.1 h1
    · exact hax h2.symm

private theorem nodup_reverse {l : List Nat} (hnd : l.Nodup) : l.reverse.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.reverse_cons]
    exact nodup_append_singleton (ih hnd.2) (fun h => hnd.1 (List.mem_reverse.mp h))

private theorem reverse_isPerm {n : Nat} {p : List Nat} (hp : IsPerm n p) :
    IsPerm n p.reverse :=
  ⟨by simp [hp.1], nodup_reverse hp.2.1, fun x hx => hp.2.2 x (List.mem_reverse.mp hx)⟩

private theorem nodup_le_of_inj_map {α β : Type} [DecidableEq β] :
    ∀ (l : List α) (t : List β) (f : α → β),
      l.Nodup → t.Nodup →
      (∀ x ∈ l, f x ∈ t) →
      (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) →
      l.length ≤ t.length := by
  intro l t f hnd_l _ hmem hinj
  have hnd_map : (l.map f).Nodup := by
    induction l with
    | nil => exact List.Pairwise.nil
    | cons a as ih =>
      rw [List.nodup_cons] at hnd_l
      have hsub := ih hnd_l.2
        (fun x hx => hmem x (List.mem_cons_of_mem a hx))
        (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, hsub⟩
      intro hfa
      rw [List.mem_map] at hfa
      obtain ⟨b, hb, hfb⟩ := hfa
      have hab := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfb
      subst hab
      exact hnd_l.1 hb
  have hsub_len : ∀ (u v : List β), u.Nodup → (∀ z ∈ u, z ∈ v) → u.length ≤ v.length := by
    intro u
    induction u with
    | nil => intros; simp
    | cons x xs ih =>
      intro v hnd hsub
      rw [List.nodup_cons] at hnd
      have hx : x ∈ v := hsub x List.mem_cons_self
      obtain ⟨v1, v2, hv⟩ := List.append_of_mem hx
      subst hv
      have hxs : ∀ z ∈ xs, z ∈ v1 ++ v2 := by
        intro z hz
        have hzv := hsub z (List.mem_cons_of_mem x hz)
        rw [List.mem_append, List.mem_cons] at hzv
        rw [List.mem_append]
        rcases hzv with h1 | rfl | h2
        · exact Or.inl h1
        · exact absurd hz hnd.1
        · exact Or.inr h2
      have hlen := ih (v1 ++ v2) hnd.2 hxs
      simp at hlen ⊢; omega
  have h := hsub_len (l.map f) t hnd_map (by
    intro z hz; rw [List.mem_map] at hz; obtain ⟨x, hx, rfl⟩ := hz; exact hmem x hx)
  simpa using h

private theorem bijection_filter_allPerms (n : Nat) (pA pB : List Nat → Bool)
    (P Q : List Nat → Prop)
    (hpA : ∀ p, pA p = true ↔ P p)
    (hpB : ∀ p, pB p = true ↔ Q p)
    (ψ : List Nat → List Nat)
    (hψ_inv : ∀ p, IsPerm n p → ψ (ψ p) = p)
    (hψ_perm : ∀ p, IsPerm n p → IsPerm n (ψ p))
    (hψ_PQ : ∀ p, IsPerm n p → P p → Q (ψ p))
    (hψ_QP : ∀ p, IsPerm n p → Q p → P (ψ p)) :
    ((allPerms n).filter pA).length = ((allPerms n).filter pB).length := by
  let lA := (allPerms n).filter pA
  let lB := (allPerms n).filter pB
  have hndA : lA.Nodup := (allPerms_nodup n).1.filter _
  have hndB : lB.Nodup := (allPerms_nodup n).1.filter _
  have hAB : lA.length ≤ lB.length :=
    nodup_le_of_inj_map lA lB ψ hndA hndB
      (fun p hp => by
        simp only [lA, lB, List.mem_filter, mem_allPerms_iff, hpA, hpB] at hp ⊢
        exact ⟨hψ_perm p hp.1, hψ_PQ p hp.1 hp.2⟩)
      (fun x hx y hy hxy => by
        simp only [lA, List.mem_filter, mem_allPerms_iff] at hx hy
        calc x = ψ (ψ x) := (hψ_inv x hx.1).symm
             _ = ψ (ψ y) := congrArg ψ hxy
             _ = y := hψ_inv y hy.1)
  have hBA : lB.length ≤ lA.length :=
    nodup_le_of_inj_map lB lA ψ hndB hndA
      (fun p hp => by
        simp only [lA, lB, List.mem_filter, mem_allPerms_iff, hpA, hpB] at hp ⊢
        exact ⟨hψ_perm p hp.1, hψ_QP p hp.1 hp.2⟩)
      (fun x hx y hy hxy => by
        simp only [lB, List.mem_filter, mem_allPerms_iff] at hx hy
        calc x = ψ (ψ x) := (hψ_inv x hx.1).symm
             _ = ψ (ψ y) := congrArg ψ hxy
             _ = y := hψ_inv y hy.1)
  dsimp only [lA, lB] at hAB hBA
  omega

/-- Value-complementation bijects `Av_n(41352)` onto `Av_n(25314)`. -/
theorem countAv41352_eq_countAv25314 (n : Nat) : countAv41352 n = countAv25314 n :=
  bijection_filter_allPerms n avoids41352B avoids25314B Avoids41352 Avoids25314
    avoids41352B_eq_true_iff avoids25314B_eq_true_iff (compPerm n)
    (fun _ hp => compPerm_involutive hp.2.2)
    (fun _ hp => compPerm_isPerm hp)
    (fun p hp hav i1 i2 i3 i4 i5 h12 h23 h34 h45 h5n hbad => by
      have hlen : (compPerm n p).length = p.length := by simp [compPerm]
      rw [hlen] at h5n
      rw [getD_compPerm_s5 n p i1 (by omega), getD_compPerm_s5 n p i2 (by omega),
          getD_compPerm_s5 n p i3 (by omega), getD_compPerm_s5 n p i4 (by omega),
          getD_compPerm_s5 n p i5 h5n] at hbad
      have b1 := hp.2.2 _ (getD_mem_of_lt p i1 (by omega))
      have b2 := hp.2.2 _ (getD_mem_of_lt p i2 (by omega))
      have b3 := hp.2.2 _ (getD_mem_of_lt p i3 (by omega))
      have b4 := hp.2.2 _ (getD_mem_of_lt p i4 (by omega))
      have b5 := hp.2.2 _ (getD_mem_of_lt p i5 h5n)
      exact hav i1 i2 i3 i4 i5 h12 h23 h34 h45 h5n ⟨by omega, by omega, by omega, by omega⟩)
    (fun p hp hav i1 i2 i3 i4 i5 h12 h23 h34 h45 h5n hbad => by
      have hlen : (compPerm n p).length = p.length := by simp [compPerm]
      rw [hlen] at h5n
      rw [getD_compPerm_s5 n p i1 (by omega), getD_compPerm_s5 n p i2 (by omega),
          getD_compPerm_s5 n p i3 (by omega), getD_compPerm_s5 n p i4 (by omega),
          getD_compPerm_s5 n p i5 h5n] at hbad
      have b1 := hp.2.2 _ (getD_mem_of_lt p i1 (by omega))
      have b2 := hp.2.2 _ (getD_mem_of_lt p i2 (by omega))
      have b3 := hp.2.2 _ (getD_mem_of_lt p i3 (by omega))
      have b4 := hp.2.2 _ (getD_mem_of_lt p i4 (by omega))
      have b5 := hp.2.2 _ (getD_mem_of_lt p i5 h5n)
      exact hav i1 i2 i3 i4 i5 h12 h23 h34 h45 h5n ⟨by omega, by omega, by omega, by omega⟩)

/-- Reversal bijects `Av_n(42513)` onto `Av_n(31524)`. -/
theorem countAv42513_eq_countAv31524 (n : Nat) : countAv42513 n = countAv31524 n :=
  bijection_filter_allPerms n avoids42513B avoids31524B Avoids42513 Avoids31524
    avoids42513B_eq_true_iff avoids31524B_eq_true_iff List.reverse
    (fun p _ => List.reverse_reverse p)
    (fun _ hp => reverse_isPerm hp)
    (fun p _ hav i1 i2 i3 i4 i5 h12 h23 h34 h45 h5n hbad => by
      rw [List.length_reverse] at h5n
      rw [getD_reverse p i1 (by omega), getD_reverse p i2 (by omega),
          getD_reverse p i3 (by omega), getD_reverse p i4 (by omega),
          getD_reverse p i5 h5n] at hbad
      exact hav (p.length - 1 - i5) (p.length - 1 - i4) (p.length - 1 - i3)
        (p.length - 1 - i2) (p.length - 1 - i1)
        (by omega) (by omega) (by omega) (by omega) (by omega) hbad)
    (fun p _ hav i1 i2 i3 i4 i5 h12 h23 h34 h45 h5n hbad => by
      rw [List.length_reverse] at h5n
      rw [getD_reverse p i1 (by omega), getD_reverse p i2 (by omega),
          getD_reverse p i3 (by omega), getD_reverse p i4 (by omega),
          getD_reverse p i5 h5n] at hbad
      exact hav (p.length - 1 - i5) (p.length - 1 - i4) (p.length - 1 - i3)
        (p.length - 1 - i2) (p.length - 1 - i1)
        (by omega) (by omega) (by omega) (by omega) (by omega) hbad)

/-- Value-complementation bijects `Av_n(24153)` onto `Av_n(42513)`, hence equals `countAv31524 n`. -/
theorem countAv24153_eq_countAv31524 (n : Nat) : countAv24153 n = countAv31524 n := by
  rw [← countAv42513_eq_countAv31524 n]
  exact bijection_filter_allPerms n avoids24153B avoids42513B Avoids24153 Avoids42513
    avoids24153B_eq_true_iff avoids42513B_eq_true_iff (compPerm n)
    (fun _ hp => compPerm_involutive hp.2.2)
    (fun _ hp => compPerm_isPerm hp)
    (fun p hp hav i1 i2 i3 i4 i5 h12 h23 h34 h45 h5n hbad => by
      have hlen : (compPerm n p).length = p.length := by simp [compPerm]
      rw [hlen] at h5n
      rw [getD_compPerm_s5 n p i1 (by omega), getD_compPerm_s5 n p i2 (by omega),
          getD_compPerm_s5 n p i3 (by omega), getD_compPerm_s5 n p i4 (by omega),
          getD_compPerm_s5 n p i5 h5n] at hbad
      have b1 := hp.2.2 _ (getD_mem_of_lt p i1 (by omega))
      have b2 := hp.2.2 _ (getD_mem_of_lt p i2 (by omega))
      have b3 := hp.2.2 _ (getD_mem_of_lt p i3 (by omega))
      have b4 := hp.2.2 _ (getD_mem_of_lt p i4 (by omega))
      have b5 := hp.2.2 _ (getD_mem_of_lt p i5 h5n)
      exact hav i1 i2 i3 i4 i5 h12 h23 h34 h45 h5n ⟨by omega, by omega, by omega, by omega⟩)
    (fun p hp hav i1 i2 i3 i4 i5 h12 h23 h34 h45 h5n hbad => by
      have hlen : (compPerm n p).length = p.length := by simp [compPerm]
      rw [hlen] at h5n
      rw [getD_compPerm_s5 n p i1 (by omega), getD_compPerm_s5 n p i2 (by omega),
          getD_compPerm_s5 n p i3 (by omega), getD_compPerm_s5 n p i4 (by omega),
          getD_compPerm_s5 n p i5 h5n] at hbad
      have b1 := hp.2.2 _ (getD_mem_of_lt p i1 (by omega))
      have b2 := hp.2.2 _ (getD_mem_of_lt p i2 (by omega))
      have b3 := hp.2.2 _ (getD_mem_of_lt p i3 (by omega))
      have b4 := hp.2.2 _ (getD_mem_of_lt p i4 (by omega))
      have b5 := hp.2.2 _ (getD_mem_of_lt p i5 h5n)
      exact hav i1 i2 i3 i4 i5 h12 h23 h34 h45 h5n ⟨by omega, by omega, by omega, by omega⟩)

/-! ### 3. Simplicity Implies Wreath-Closure Under Inflation (Lemma 5.1) -/

/-- Value offset added to block `r` in the inflation `σ[B_0, ..., B_{m-1}]`: sum of `|B_q|` over
all `q < σ.length` with `σ[q] < σ[r]`. -/
def inflateOffset (σ : List Nat) (blocks : List (List Nat)) (r : Nat) : Nat :=
  (((List.range σ.length).filter (fun q => decide (σ.getD q 0 < σ.getD r 0))).map
    (fun q => (blocks.getD q []).length)).sum

/-- Inflation `σ[B_0, ..., B_{m-1}]` replacing each `σ[r]` by `B_r` shifted by `inflateOffset`. -/
def inflatePerm (σ : List Nat) (blocks : List (List Nat)) : List Nat :=
  ((List.range σ.length).map fun r =>
    let off := inflateOffset σ blocks r
    (blocks.getD r []).map (· + off)).flatten

private theorem inflateOffset_add_len_le {σ : List Nat} {blocks : List (List Nat)}
    {ra rb : Nat} (hra : ra < σ.length) (hlt : σ.getD ra 0 < σ.getD rb 0) :
    inflateOffset σ blocks ra + (blocks.getD ra []).length ≤ inflateOffset σ blocks rb := by
  unfold inflateOffset
  rw [List.range_eq_range']
  have aux : ∀ (s cnt : Nat),
      (((List.range' s cnt).filter (fun q => decide (σ.getD q 0 < σ.getD ra 0))).map
        (fun q => (blocks.getD q []).length)).sum +
      (if s ≤ ra ∧ ra < s + cnt then (blocks.getD ra []).length else 0) ≤
      (((List.range' s cnt).filter (fun q => decide (σ.getD q 0 < σ.getD rb 0))).map
        (fun q => (blocks.getD q []).length)).sum := by
    intro s cnt
    induction cnt generalizing s with
    | zero =>
      split
      · omega
      · simp
    | succ cnt' ih =>
      have hsub := ih (s + 1)
      simp only [List.range'_succ, List.filter_cons]
      by_cases hsq : s = ra
      · subst hsq
        have hfalse : decide (σ.getD s 0 < σ.getD s 0) = false := by simp
        have htrue : decide (σ.getD s 0 < σ.getD rb 0) = true := decide_eq_true hlt
        have hcond1 : (s ≤ s ∧ s < s + (cnt' + 1)) := ⟨Nat.le_refl s, by omega⟩
        have hcond2 : ¬ (s + 1 ≤ s ∧ s < s + 1 + cnt') := by omega
        rw [ite_eq_left_iff.mpr (fun h => absurd hcond1 h)]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hcond2)] at hsub
        simp only [hfalse, htrue, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.sum_cons, Nat.add_zero] at hsub ⊢
        omega
      · have hiff : (s ≤ ra ∧ ra < s + (cnt' + 1)) ↔ (s + 1 ≤ ra ∧ ra < s + 1 + cnt') := by omega
        by_cases h1 : σ.getD s 0 < σ.getD ra 0
        · have h2 : σ.getD s 0 < σ.getD rb 0 := Nat.lt_trans h1 hlt
          simp only [decide_eq_true h1, decide_eq_true h2, ↓reduceIte, List.map_cons,
            List.sum_cons]
          by_cases hc2 : s + 1 ≤ ra ∧ ra < s + 1 + cnt'
          · have hc1 : s ≤ ra ∧ ra < s + (cnt' + 1) := hiff.mpr hc2
            simp only [hc1, hc2, and_self, ↓reduceIte] at hsub ⊢; omega
          · have hc1 : ¬ (s ≤ ra ∧ ra < s + (cnt' + 1)) := fun h => hc2 (hiff.mp h)
            simp only [hc1, hc2, ↓reduceIte] at hsub ⊢; omega
        · simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : σ.getD s 0 < σ.getD rb 0
          · simp only [decide_eq_true h2, ↓reduceIte, List.map_cons, List.sum_cons]
            by_cases hc2 : s + 1 ≤ ra ∧ ra < s + 1 + cnt'
            · have hc1 : s ≤ ra ∧ ra < s + (cnt' + 1) := hiff.mpr hc2
              simp only [hc1, hc2, and_self, ↓reduceIte] at hsub ⊢; omega
            · have hc1 : ¬ (s ≤ ra ∧ ra < s + (cnt' + 1)) := fun h => hc2 (hiff.mp h)
              simp only [hc1, hc2, ↓reduceIte] at hsub ⊢; omega
          · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
            by_cases hc2 : s + 1 ≤ ra ∧ ra < s + 1 + cnt'
            · have hc1 : s ≤ ra ∧ ra < s + (cnt' + 1) := hiff.mpr hc2
              simp only [hc1, hc2, and_self, ↓reduceIte] at hsub ⊢; exact hsub
            · have hc1 : ¬ (s ≤ ra ∧ ra < s + (cnt' + 1)) := fun h => hc2 (hiff.mp h)
              simp only [hc1, hc2, ↓reduceIte] at hsub ⊢; exact hsub
  have h0 := aux 0 σ.length
  have hra_in : 0 ≤ ra ∧ ra < 0 + σ.length := ⟨Nat.zero_le ra, by omega⟩
  rw [ite_eq_left_iff.mpr (fun h => absurd hra_in h)] at h0
  exact h0

private theorem nodup_getD_ne {p : List Nat} (hnd : p.Nodup) :
    ∀ {i j : Nat}, i < p.length → j < p.length → i ≠ j → p.getD i 0 ≠ p.getD j 0 := by
  induction p with
  | nil => intros _ _ hi; simp at hi
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    intro i j hi hj hne
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        intro heq
        have hmem : xs.getD j' 0 ∈ xs := getD_mem_of_lt xs j' (by simp at hj; omega)
        simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
        rw [← heq] at hmem
        exact hnd.1 hmem
    | succ i' =>
      cases j with
      | zero =>
        intro heq
        have hmem : xs.getD i' 0 ∈ xs := getD_mem_of_lt xs i' (by simp at hi; omega)
        simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
        rw [heq] at hmem
        exact hnd.1 hmem
      | succ j' =>
        exact ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-- Decompose a flattened list position `p < (chunks.flatten).length` into `(r, j)` with
`r < chunks.length`, `j < (chunks[r]).length`, and monotonic `(r, j)` ordering. -/
private theorem flatten_index_decomp :
    ∀ (chunks : List (List Nat)),
      ∃ (blkIdx locIdx : Nat → Nat),
        (∀ p < chunks.flatten.length,
          blkIdx p < chunks.length ∧
          locIdx p < (chunks.getD (blkIdx p) []).length ∧
          chunks.flatten.getD p 0 = (chunks.getD (blkIdx p) []).getD (locIdx p) 0) ∧
        (∀ p1 p2, p1 < p2 → p2 < chunks.flatten.length →
          blkIdx p1 < blkIdx p2 ∨ (blkIdx p1 = blkIdx p2 ∧ locIdx p1 < locIdx p2))
  | [] => ⟨fun _ => 0, fun _ => 0, (fun _ hp => by simp at hp), (fun _ _ _ hp => by simp at hp)⟩
  | c0 :: cs => by
    obtain ⟨bTail, lTail, hSpec, hMono⟩ := flatten_index_decomp cs
    let blk : Nat → Nat := fun p => if p < c0.length then 0 else bTail (p - c0.length) + 1
    let loc : Nat → Nat := fun p => if p < c0.length then p else lTail (p - c0.length)
    have hblk_pos : ∀ {q}, q < c0.length → blk q = 0 :=
      fun h => ite_eq_left_iff.mpr (fun hn => absurd h hn)
    have hloc_pos : ∀ {q}, q < c0.length → loc q = q :=
      fun h => ite_eq_left_iff.mpr (fun hn => absurd h hn)
    have hblk_neg : ∀ {q}, ¬ q < c0.length → blk q = bTail (q - c0.length) + 1 :=
      fun h => ite_eq_right_iff.mpr (fun hp => absurd hp h)
    have hloc_neg : ∀ {q}, ¬ q < c0.length → loc q = lTail (q - c0.length) :=
      fun h => ite_eq_right_iff.mpr (fun hp => absurd hp h)
    refine ⟨blk, loc, ?_, ?_⟩
    · intro p hp
      simp only [List.flatten_cons, List.length_append] at hp
      by_cases hp0 : p < c0.length
      · rw [hblk_pos hp0, hloc_pos hp0]
        simp only [List.length_cons, List.getD_cons_zero, List.flatten_cons]
        have hget_l : ∀ (u v : List Nat) (k : Nat), k < u.length → (u ++ v).getD k 0 = u.getD k 0 := by
          intro u; induction u with
          | nil => intros _ _ hk; simp at hk
          | cons _ as ih => intro v k hk; cases k with
            | zero => rfl
            | succ k' => exact ih v k' (by simp at hk; omega)
        exact ⟨Nat.zero_lt_succ _, hp0, hget_l c0 cs.flatten p hp0⟩
      · have hrem : p - c0.length < cs.flatten.length := by omega
        obtain ⟨hb, hl, hv⟩ := hSpec (p - c0.length) hrem
        rw [hblk_neg hp0, hloc_neg hp0]
        simp only [List.length_cons, List.getD_cons_succ, List.flatten_cons]
        have hget_r : ∀ (u v : List Nat) (k : Nat), u.length ≤ k →
            (u ++ v).getD k 0 = v.getD (k - u.length) 0 := by
          intro u; induction u with
          | nil => intros _ _; simp
          | cons _ as ih => intro v k hk; cases k with
            | zero => simp at hk
            | succ k' =>
              simp only [List.cons_append, List.getD_cons_succ]
              rw [ih v k' (by simp at hk; omega)]
              congr 1; simp
        refine ⟨by omega, hl, ?_⟩
        rw [hget_r c0 cs.flatten p (by omega), hv]
    · intro p1 p2 h12 hp2
      simp only [List.flatten_cons, List.length_append] at hp2
      by_cases h1 : p1 < c0.length <;> by_cases h2 : p2 < c0.length
      · rw [hblk_pos h1, hblk_pos h2, hloc_pos h1, hloc_pos h2]; exact Or.inr ⟨rfl, h12⟩
      · rw [hblk_pos h1, hblk_neg h2]; exact Or.inl (by omega)
      · omega
      · rw [hblk_neg h1, hblk_neg h2, hloc_neg h1, hloc_neg h2]
        rcases hMono (p1 - c0.length) (p2 - c0.length) (by omega) (by omega) with hlt | ⟨heq, hloc⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, hloc⟩

private theorem getD_map_add (l : List Nat) (off j : Nat) (hj : j < l.length) :
    (l.map (· + off)).getD j 0 = l.getD j 0 + off := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j' => exact ih j' (by simp at hj; omega)

private theorem getD_map_range_list (n : Nat) (f : Nat → List Nat) (r : Nat) (hr : r < n) :
    ((List.range n).map f).getD r [] = f r := by
  rw [List.range_eq_range']
  have aux : ∀ s m j, j < m → ((List.range' s m).map f).getD j [] = f (s + j) := by
    intro s m; induction m generalizing s with
    | zero => intro _ hj; omega
    | succ m' ih =>
      intro j hj; cases j with
      | zero => simp [List.range'_succ]
      | succ j' =>
        simp only [List.range'_succ, List.map_cons, List.getD_cons_succ]
        rw [ih (s + 1) j' (by omega)]; congr 1; omega
  simpa using aux 0 n r hr

/-- Core value-comparison lemma for inflations `τ = inflatePerm σ blocks`:
entries in distinct blocks compare just like `σ[ra] < σ[rb]`, and entries in the same block
compare just like `blocks[r][ja] < blocks[r][jb]`. -/
private theorem inflatePerm_decomp {m : Nat} {σ : List Nat} {blocks : List (List Nat)}
    (hσ : IsPerm m σ)
    (hblk : ∀ r < m, IsPerm (blocks.getD r []).length (blocks.getD r [])) :
    ∃ (blkIdx locIdx : Nat → Nat),
      (∀ p < (inflatePerm σ blocks).length,
        blkIdx p < m ∧
        locIdx p < (blocks.getD (blkIdx p) []).length ∧
        (inflatePerm σ blocks).getD p 0 =
          (blocks.getD (blkIdx p) []).getD (locIdx p) 0 + inflateOffset σ blocks (blkIdx p)) ∧
      (∀ p1 p2, p1 < p2 → p2 < (inflatePerm σ blocks).length →
        blkIdx p1 < blkIdx p2 ∨ (blkIdx p1 = blkIdx p2 ∧ locIdx p1 < locIdx p2)) ∧
      (∀ p1 p2, p1 < (inflatePerm σ blocks).length → p2 < (inflatePerm σ blocks).length →
        blkIdx p1 ≠ blkIdx p2 →
        ((inflatePerm σ blocks).getD p1 0 < (inflatePerm σ blocks).getD p2 0 ↔
         σ.getD (blkIdx p1) 0 < σ.getD (blkIdx p2) 0)) := by
  let chunks := (List.range σ.length).map fun r =>
    (blocks.getD r []).map (· + inflateOffset σ blocks r)
  obtain ⟨blkIdx, locIdx, hSpec, hMono⟩ := flatten_index_decomp chunks
  have hσlen : σ.length = m := hσ.1
  refine ⟨blkIdx, locIdx, ?_, hMono, ?_⟩
  · intro p hp
    obtain ⟨hb, hl, hv⟩ := hSpec p hp
    have hclen : chunks.length = m := by simp [chunks, hσlen]
    have hbm : blkIdx p < m := by omega
    have hchunk : chunks.getD (blkIdx p) [] =
        (blocks.getD (blkIdx p) []).map (· + inflateOffset σ blocks (blkIdx p)) := by
      dsimp only [chunks]
      exact getD_map_range_list σ.length _ (blkIdx p) (by omega)
    rw [hchunk] at hl hv
    simp only [List.length_map] at hl
    rw [getD_map_add _ _ _ hl] at hv
    exact ⟨hbm, hl, hv⟩
  · intro p1 p2 hp1 hp2 hne
    obtain ⟨hb1, hl1, hv1⟩ := hSpec p1 hp1
    obtain ⟨hb2, hl2, hv2⟩ := hSpec p2 hp2
    have hclen : chunks.length = m := by simp [chunks, hσlen]
    have hbm1 : blkIdx p1 < m := by omega
    have hbm2 : blkIdx p2 < m := by omega
    have hchunk1 : chunks.getD (blkIdx p1) [] =
        (blocks.getD (blkIdx p1) []).map (· + inflateOffset σ blocks (blkIdx p1)) :=
      getD_map_range_list σ.length _ (blkIdx p1) (by omega)
    have hchunk2 : chunks.getD (blkIdx p2) [] =
        (blocks.getD (blkIdx p2) []).map (· + inflateOffset σ blocks (blkIdx p2)) :=
      getD_map_range_list σ.length _ (blkIdx p2) (by omega)
    rw [hchunk1] at hl1 hv1; simp only [List.length_map] at hl1
    rw [hchunk2] at hl2 hv2; simp only [List.length_map] at hl2
    rw [getD_map_add _ _ _ hl1] at hv1
    rw [getD_map_add _ _ _ hl2] at hv2
    have hval1_lt : (blocks.getD (blkIdx p1) []).getD (locIdx p1) 0 <
        (blocks.getD (blkIdx p1) []).length :=
      (hblk (blkIdx p1) hbm1).2.2 _ (getD_mem_of_lt _ _ hl1)
    have hval2_lt : (blocks.getD (blkIdx p2) []).getD (locIdx p2) 0 <
        (blocks.getD (blkIdx p2) []).length :=
      (hblk (blkIdx p2) hbm2).2.2 _ (getD_mem_of_lt _ _ hl2)
    have hσ_ne : σ.getD (blkIdx p1) 0 ≠ σ.getD (blkIdx p2) 0 :=
      nodup_getD_ne hσ.2.1 (by omega) (by omega) hne
    change chunks.flatten.getD p1 0 < chunks.flatten.getD p2 0 ↔ _
    rw [hv1, hv2]
    constructor
    · intro hlt_v
      refine Classical.byContradiction fun hnot => ?_
      have hgt : σ.getD (blkIdx p2) 0 < σ.getD (blkIdx p1) 0 := by omega
      have hoff := inflateOffset_add_len_le (blocks := blocks) (by omega) hgt
      omega
    · intro hlt_σ
      have hoff := inflateOffset_add_len_le (blocks := blocks) (by omega) hlt_σ
      omega

/-- **Lemma 5.1 for `25314` (`avoids25314_inflate`)**: `Av(25314)` is wreath-closed under inflation. -/
theorem avoids25314_inflate {m : Nat} {σ : List Nat} {blocks : List (List Nat)}
    (hσ_perm : IsPerm m σ)
    (hblk_perm : ∀ r < m, IsPerm (blocks.getD r []).length (blocks.getD r []))
    (hσ_av : Avoids25314 σ)
    (hblk_av : ∀ r < m, Avoids25314 (blocks.getD r [])) :
    Avoids25314 (inflatePerm σ blocks) := by
  obtain ⟨b, l, hPos, hMono, hCmp⟩ := inflatePerm_decomp hσ_perm hblk_perm
  intro p1 p2 p3 p4 p5 h12 h23 h34 h45 h5n ⟨v41, v13, v35, v52⟩
  have hp1 : p1 < (inflatePerm σ blocks).length := by omega
  have hp2 : p2 < (inflatePerm σ blocks).length := by omega
  have hp3 : p3 < (inflatePerm σ blocks).length := by omega
  have hp4 : p4 < (inflatePerm σ blocks).length := by omega
  have hp5 : p5 < (inflatePerm σ blocks).length := by omega
  have hb12 : b p1 ≤ b p2 := by rcases hMono p1 p2 h12 hp2 with h | ⟨h, _⟩ <;> omega
  have hb23 : b p2 ≤ b p3 := by rcases hMono p2 p3 h23 hp3 with h | ⟨h, _⟩ <;> omega
  have hb34 : b p3 ≤ b p4 := by rcases hMono p3 p4 h34 hp4 with h | ⟨h, _⟩ <;> omega
  have hb45 : b p4 ≤ b p5 := by rcases hMono p4 p5 h45 hp5 with h | ⟨h, _⟩ <;> omega
  -- Helper: no element `pc` outside block `b pa = b pb` can have value strictly between `pa` and `pb`.
  have no_sandwiched : ∀ pa pb pc,
      pa < (inflatePerm σ blocks).length →
      pb < (inflatePerm σ blocks).length →
      pc < (inflatePerm σ blocks).length →
      b pa = b pb → b pc ≠ b pa →
      (inflatePerm σ blocks).getD pa 0 < (inflatePerm σ blocks).getD pc 0 →
      (inflatePerm σ blocks).getD pc 0 < (inflatePerm σ blocks).getD pb 0 → False := by
    intro pa pb pc hpa hpb hpc hab hca hlt1 hlt2
    have s1 := (hCmp pa pc hpa hpc (Ne.symm hca)).mp hlt1
    have s2 := (hCmp pc pb hpc hpb (by rw [← hab]; exact hca)).mp hlt2
    rw [hab] at s1; omega
  by_cases hsame : b p1 = b p5
  · -- Case 1: all 5 indices lie in the single block `r = b p1`.
    have e2 : b p2 = b p1 := by omega
    have e3 : b p3 = b p1 := by omega
    have e4 : b p4 = b p1 := by omega
    have e5 : b p5 = b p1 := hsame.symm
    have hl12 : l p1 < l p2 := (hMono p1 p2 h12 hp2).elim (fun _ => by omega) (fun h => h.2)
    have hl23 : l p2 < l p3 := (hMono p2 p3 h23 hp3).elim (fun _ => by omega) (fun h => h.2)
    have hl34 : l p3 < l p4 := (hMono p3 p4 h34 hp4).elim (fun _ => by omega) (fun h => h.2)
    have hl45 : l p4 < l p5 := (hMono p4 p5 h45 hp5).elim (fun _ => by omega) (fun h => h.2)
    obtain ⟨hb1, _, hv1⟩ := hPos p1 hp1
    obtain ⟨_, _, hv2⟩ := hPos p2 hp2
    obtain ⟨_, _, hv3⟩ := hPos p3 hp3
    obtain ⟨_, _, hv4⟩ := hPos p4 hp4
    obtain ⟨_, hl5, hv5⟩ := hPos p5 hp5
    rw [e2] at hv2; rw [e3] at hv3; rw [e4] at hv4; rw [e5] at hv5 hl5
    rw [hv4, hv1] at v41; rw [hv1, hv3] at v13; rw [hv3, hv5] at v35; rw [hv5, hv2] at v52
    exact hblk_av (b p1) hb1 (l p1) (l p2) (l p3) (l p4) (l p5) hl12 hl23 hl34 hl45 hl5
      ⟨by omega, by omega, by omega, by omega⟩
  · -- Either all 5 blocks are strictly increasing, or an adjacent pair shares a block.
    by_cases hd12 : b p1 = b p2
    · -- `b p1 = b p2`: `v1 < v3 < v2` forces `b p3 = b p1`, then `v1 < v5 < v2` forces `b p5 = b p1`!
      have hc5 : b p5 ≠ b p1 := Ne.symm hsame
      exact no_sandwiched p1 p2 p5 hp1 hp2 hp5 hd12 hc5 (Nat.lt_trans v13 v35) v52
    · by_cases hd23 : b p2 = b p3
      · -- `b p2 = b p3`: `v3 < v5 < v2` forces `b p5 = b p2`, so `b p2 = b p3 = b p4 = b p5`,
        -- and `v4 < v1 < v3` forces `b p1 = b p2 = b p5`!
        have he53 : b p5 = b p3 := Classical.byContradiction fun hne =>
          no_sandwiched p3 p2 p5 hp3 hp2 hp5 hd23.symm hne v35 v52
        have he43 : b p4 = b p3 := by omega
        have hc1 : b p1 ≠ b p4 := by omega
        exact no_sandwiched p4 p3 p1 hp4 hp3 hp1 he43 hc1 v41 v13
      · by_cases hd34 : b p3 = b p4
        · -- `b p3 = b p4`: `v4 < v1 < v3` forces `b p1 = b p3`, contradicting `b p1 < b p2 < b p3`!
          have hc1 : b p1 ≠ b p4 := by omega
          exact no_sandwiched p4 p3 p1 hp4 hp3 hp1 hd34.symm hc1 v41 v13
        · by_cases hd45 : b p4 = b p5
          · -- `b p4 = b p5`: `v4 < v1 < v5` forces `b p1 = b p4`, contradicting `b p1 < b p4`!
            have hc1 : b p1 ≠ b p4 := by omega
            exact no_sandwiched p4 p5 p1 hp4 hp5 hp1 hd45 hc1 v41 (Nat.lt_trans v13 v35)
          · -- Case 2: `b p1 < b p2 < b p3 < b p4 < b p5`!
            have s41 := (hCmp p4 p1 hp4 hp1 (by omega)).mp v41
            have s13 := (hCmp p1 p3 hp1 hp3 (by omega)).mp v13
            have s35 := (hCmp p3 p5 hp3 hp5 (by omega)).mp v35
            have s52 := (hCmp p5 p2 hp5 hp2 (by omega)).mp v52
            have hb5 : b p5 < σ.length := by rw [hσ_perm.1]; exact (hPos p5 hp5).1
            exact hσ_av (b p1) (b p2) (b p3) (b p4) (b p5)
              (by omega) (by omega) (by omega) (by omega) hb5 ⟨s41, s13, s35, s52⟩

/-- **Lemma 5.1 for `31524` (`avoids31524_inflate`)**: `Av(31524)` is wreath-closed under inflation. -/
theorem avoids31524_inflate {m : Nat} {σ : List Nat} {blocks : List (List Nat)}
    (hσ_perm : IsPerm m σ)
    (hblk_perm : ∀ r < m, IsPerm (blocks.getD r []).length (blocks.getD r []))
    (hσ_av : Avoids31524 σ)
    (hblk_av : ∀ r < m, Avoids31524 (blocks.getD r [])) :
    Avoids31524 (inflatePerm σ blocks) := by
  obtain ⟨b, l, hPos, hMono, hCmp⟩ := inflatePerm_decomp hσ_perm hblk_perm
  intro p1 p2 p3 p4 p5 h12 h23 h34 h45 h5n ⟨v24, v41, v15, v53⟩
  have hp1 : p1 < (inflatePerm σ blocks).length := by omega
  have hp2 : p2 < (inflatePerm σ blocks).length := by omega
  have hp3 : p3 < (inflatePerm σ blocks).length := by omega
  have hp4 : p4 < (inflatePerm σ blocks).length := by omega
  have hp5 : p5 < (inflatePerm σ blocks).length := by omega
  have hb12 : b p1 ≤ b p2 := by rcases hMono p1 p2 h12 hp2 with h | ⟨h, _⟩ <;> omega
  have hb23 : b p2 ≤ b p3 := by rcases hMono p2 p3 h23 hp3 with h | ⟨h, _⟩ <;> omega
  have hb34 : b p3 ≤ b p4 := by rcases hMono p3 p4 h34 hp4 with h | ⟨h, _⟩ <;> omega
  have hb45 : b p4 ≤ b p5 := by rcases hMono p4 p5 h45 hp5 with h | ⟨h, _⟩ <;> omega
  have no_sandwiched : ∀ pa pb pc,
      pa < (inflatePerm σ blocks).length →
      pb < (inflatePerm σ blocks).length →
      pc < (inflatePerm σ blocks).length →
      b pa = b pb → b pc ≠ b pa →
      (inflatePerm σ blocks).getD pa 0 < (inflatePerm σ blocks).getD pc 0 →
      (inflatePerm σ blocks).getD pc 0 < (inflatePerm σ blocks).getD pb 0 → False := by
    intro pa pb pc hpa hpb hpc hab hca hlt1 hlt2
    have s1 := (hCmp pa pc hpa hpc (Ne.symm hca)).mp hlt1
    have s2 := (hCmp pc pb hpc hpb (by rw [← hab]; exact hca)).mp hlt2
    rw [hab] at s1; omega
  by_cases hsame : b p1 = b p5
  · have e2 : b p2 = b p1 := by omega
    have e3 : b p3 = b p1 := by omega
    have e4 : b p4 = b p1 := by omega
    have e5 : b p5 = b p1 := hsame.symm
    have hl12 : l p1 < l p2 := (hMono p1 p2 h12 hp2).elim (fun _ => by omega) (fun h => h.2)
    have hl23 : l p2 < l p3 := (hMono p2 p3 h23 hp3).elim (fun _ => by omega) (fun h => h.2)
    have hl34 : l p3 < l p4 := (hMono p3 p4 h34 hp4).elim (fun _ => by omega) (fun h => h.2)
    have hl45 : l p4 < l p5 := (hMono p4 p5 h45 hp5).elim (fun _ => by omega) (fun h => h.2)
    obtain ⟨hb1, _, hv1⟩ := hPos p1 hp1
    obtain ⟨_, _, hv2⟩ := hPos p2 hp2
    obtain ⟨_, _, hv3⟩ := hPos p3 hp3
    obtain ⟨_, _, hv4⟩ := hPos p4 hp4
    obtain ⟨_, hl5, hv5⟩ := hPos p5 hp5
    rw [e2] at hv2; rw [e3] at hv3; rw [e4] at hv4; rw [e5] at hv5 hl5
    rw [hv2, hv4] at v24; rw [hv4, hv1] at v41; rw [hv1, hv5] at v15; rw [hv5, hv3] at v53
    exact hblk_av (b p1) hb1 (l p1) (l p2) (l p3) (l p4) (l p5) hl12 hl23 hl34 hl45 hl5
      ⟨by omega, by omega, by omega, by omega⟩
  · by_cases hd12 : b p1 = b p2
    · -- `b p1 = b p2`: `v2 < v4 < v1` forces `b p4 = b p1`, so `b p1 = b p2 = b p3 = b p4`,
      -- and then `v1 < v5 < v3` forces `b p5 = b p1`!
      have he42 : b p4 = b p2 := Classical.byContradiction fun hne =>
        no_sandwiched p2 p1 p4 hp2 hp1 hp4 hd12.symm hne v24 v41
      have he13 : b p1 = b p3 := by omega
      exact no_sandwiched p1 p3 p5 hp1 hp3 hp5 he13 (Ne.symm hsame) v15 v53
    · by_cases hd23 : b p2 = b p3
      · -- `b p2 = b p3`: `v2 < v1 < v3` forces `b p1 = b p2`, contradicting `hd12`!
        exact no_sandwiched p2 p3 p1 hp2 hp3 hp1 hd23 (by omega) (Nat.lt_trans v24 v41)
          (Nat.lt_trans v15 v53)
      · by_cases hd34 : b p3 = b p4
        · -- `b p3 = b p4`: `v4 < v1 < v3` forces `b p1 = b p4`, contradicting `b p1 < b p2 < b p3`!
          exact no_sandwiched p4 p3 p1 hp4 hp3 hp1 hd34.symm (by omega) v41 (Nat.lt_trans v15 v53)
        · by_cases hd45 : b p4 = b p5
          · -- `b p4 = b p5`: `v4 < v1 < v5` forces `b p1 = b p4`, contradicting `b p1 < b p4`!
            exact no_sandwiched p4 p5 p1 hp4 hp5 hp1 hd45 (by omega) v41 v15
          · have s24 := (hCmp p2 p4 hp2 hp4 (by omega)).mp v24
            have s41 := (hCmp p4 p1 hp4 hp1 (by omega)).mp v41
            have s15 := (hCmp p1 p5 hp1 hp5 (by omega)).mp v15
            have s53 := (hCmp p5 p3 hp5 hp3 (by omega)).mp v53
            have hb5 : b p5 < σ.length := by rw [hσ_perm.1]; exact (hPos p5 hp5).1
            exact hσ_av (b p1) (b p2) (b p3) (b p4) (b p5)
              (by omega) (by omega) (by omega) (by omega) hb5 ⟨s24, s41, s15, s53⟩

/-! ### 4. Formal Compositional Inverse Uniqueness (Lemma 5.2) -/

/-- Sum an integer function `f` over `List.range' s cnt`. -/
def intRangeSum (s cnt : Nat) (f : Nat → Int) : Int :=
  ((List.range' s cnt).map f).foldl (· + ·) 0

/-- Coefficient `[y^k] (g(y))^n` for a formal power series `g` with `g(0) = 0`:
since `g(y) = y * (g_1 + g_2 y + ...)`, for `n ≥ 1` only positive splits `j ∈ 1 .. k - 1`
contribute to `(g(y))^{n+1}`. -/
def seriesPowCoeff (g : Nat → Int) : Nat → Nat → Int
  | 0, k => if k == 0 then 1 else 0
  | 1, k => if k == 0 then 0 else g k
  | n + 2, k =>
    if k < n + 2 then 0
    else intRangeSum 1 (k - 1) fun j => g j * seriesPowCoeff g (n + 1) (k - j)

/-- Coefficient `[y^k] ∑_{n=1}^M F_n * g(y)^n`. -/
def polyCompCoeff (F g : Nat → Int) (M k : Nat) : Int :=
  intRangeSum 1 M fun n => F n * seriesPowCoeff g n k

private theorem intRangeSum_congr (s cnt : Nat) (f1 f2 : Nat → Int)
    (heq : ∀ j, s ≤ j → j < s + cnt → f1 j = f2 j) :
    intRangeSum s cnt f1 = intRangeSum s cnt f2 := by
  unfold intRangeSum
  have aux : ∀ a c, (∀ j, a ≤ j → j < a + c → f1 j = f2 j) →
      (List.range' a c).map f1 = (List.range' a c).map f2 := by
    intro a c
    induction c generalizing a with
    | zero => intros; rfl
    | succ c' ih =>
      intro h
      simp only [List.range'_succ, List.map_cons, List.cons.injEq]
      exact ⟨h a (Nat.le_refl a) (by omega), ih (a + 1) (fun j h1 h2 => h j (by omega) (by omega))⟩
  rw [aux s cnt heq]

private theorem intRangeSum_zero (s cnt : Nat) :
    intRangeSum s cnt (fun _ => 0) = 0 := by
  unfold intRangeSum
  have aux : ∀ a c (acc : Int), ((List.range' a c).map (fun _ => (0 : Int))).foldl (· + ·) acc = acc := by
    intro a c; induction c generalizing a with
    | zero => intro acc; rfl
    | succ c' ih => intro acc; simp [List.range'_succ, ih]
  exact aux s cnt 0

private theorem intRangeSum_succ_left (cnt : Nat) (f : Nat → Int) :
    intRangeSum 1 (cnt + 1) f = f 1 + intRangeSum 2 cnt f := by
  unfold intRangeSum
  simp only [List.range'_succ, List.map_cons, List.foldl_cons, Int.zero_add]
  have aux : ∀ (l : List Int) (a : Int), l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a
      simp only [List.foldl_cons, Int.zero_add]
      rw [ih (a + x), ih x, Int.add_assoc]
  exact aux _ (f 1)

private theorem seriesPowCoeff_congr_below {g1 g2 : Nat → Int} :
    ∀ (m k : Nat),
      (∀ j, 1 ≤ j → j < k → g1 j = g2 j) →
      seriesPowCoeff g1 (m + 2) k = seriesPowCoeff g2 (m + 2) k := by
  intro m
  induction m with
  | zero =>
    intro k hbelow
    simp only [seriesPowCoeff]
    split
    · rfl
    · refine intRangeSum_congr 1 (k - 1) _ _ fun j hj1 hjk => ?_
      have hj_lt : j < k := by omega
      have hkj_lt : k - j < k := by omega
      have hkj_pos : k - j ≠ 0 := by omega
      simp only [hbelow j hj1 hj_lt, hkj_pos, beq_iff_eq, ↓reduceIte,
        hbelow (k - j) (by omega) hkj_lt]
  | succ m' ih =>
    intro k hbelow
    conv => lhs; unfold seriesPowCoeff
    conv => rhs; unfold seriesPowCoeff
    split
    · rfl
    · refine intRangeSum_congr 1 (k - 1) _ _ fun j hj1 hjk => ?_
      have hj_lt : j < k := by omega
      have hkj_lt : k - j < k := by omega
      rw [hbelow j hj1 hj_lt, ih (k - j) (fun r hr1 hr2 => hbelow r hr1 (by omega))]

/-- **Lemma 5.2 Uniqueness (`polyCompCoeff_unique`)**: If `F(1) = 1` and two series `g1, g2` have
identical composition coefficients `[y^k] F_M(g_i(y))` for all `1 ≤ k ≤ M`, then `g1 k = g2 k` for
all `1 ≤ k ≤ M` (so `F_M(g_M(y)) ≡ y (mod y^{M+1})` uniquely determines `sim_4, ..., sim_M`). -/
theorem polyCompCoeff_unique (F g1 g2 : Nat → Int) (M : Nat)
    (hF1 : F 1 = 1)
    (heq : ∀ k, 1 ≤ k → k ≤ M → polyCompCoeff F g1 M k = polyCompCoeff F g2 M k) :
    ∀ k, 1 ≤ k → k ≤ M → g1 k = g2 k := by
  cases M with
  | zero => intro _ h1 h2; omega
  | succ M' =>
    have hstrong : ∀ k, k ≤ M' + 1 → (∀ j, 1 ≤ j → j ≤ k → g1 j = g2 j) := by
      intro k
      induction k with
      | zero => intro _ _ h1 h2; omega
      | succ k' ih =>
        intro hk_le
        have hprev : ∀ j, 1 ≤ j → j < k' + 1 → g1 j = g2 j := by
          intro j hj1 hj_lt
          exact ih (by omega) j hj1 (by omega)
        intro j hj1 hjk
        by_cases hjeq : j = k' + 1
        · subst hjeq
          have hk_eq := heq (k' + 1) (by omega) hk_le
          unfold polyCompCoeff at hk_eq
          rw [intRangeSum_succ_left M', intRangeSum_succ_left M'] at hk_eq
          have htail :
              intRangeSum 2 M' (fun n => F n * seriesPowCoeff g1 n (k' + 1)) =
              intRangeSum 2 M' (fun n => F n * seriesPowCoeff g2 n (k' + 1)) := by
            refine intRangeSum_congr 2 M' _ _ fun n hn2 _ => ?_
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
            rw [seriesPowCoeff_congr_below m (k' + 1) hprev]
          rw [htail] at hk_eq
          have h11 : seriesPowCoeff g1 1 (k' + 1) = g1 (k' + 1) := rfl
          have h21 : seriesPowCoeff g2 1 (k' + 1) = g2 (k' + 1) := rfl
          rw [h11, h21, hF1, Int.one_mul, Int.one_mul] at hk_eq
          omega
        · exact hprev j hj1 (by omega)
    intro k hk1 hkM
    exact hstrong (M' + 1) (Nat.le_refl _) k hk1 hkM

end Stats.Permutations
