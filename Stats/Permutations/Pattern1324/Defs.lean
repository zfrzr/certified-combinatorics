module

public import Stats.Permutations.Basic

/-!
# Definitions for `1324`-Avoiding Permutations (`sw-1324`, Constant `30a`)

A permutation `p` of `{0, ..., n - 1}` **avoids the classical pattern `1324`** if there exist no
four indices `i1 < i2 < i3 < i4 < p.length` whose entries have the relative order `(1, 3, 2, 4)`,
i.e.: `p[i1] < p[i3] < p[i2] < p[i4]`.

Among all classical patterns of length 4 (three Wilf equivalence classes: `Av(1234)`, `Av(1342)`,
and `Av(1324)`), `Av(1324)` (OEIS A061552) is the sole class whose exact Stanley–Wilf growth rate
`L(1324) = lim_{n → ∞} |Av_n(1324)|^{1/n}` remains open.

This module defines in pure Lean 4.36.0 core (`Init`/`Std` only, zero Mathlib, zero `sorry`,
zero `native_decide`):
1. `Avoids1324`, `Avoids213`, and `Avoids132`, together with their executable boolean checkers
   `avoids1324B`, `avoids213B`, `avoids132B` and equivalence theorems.
2. Exact enumerator `countAv1324 n` over `allPerms n` (`IsPerm n p`), verifying OEIS A061552 for
   `n = 0 .. 6` (`1, 1, 2, 6, 23, 103, 513`) inside the Lean kernel.
3. Skew-sum closure (`avoids1324_skewSum`) and supermultiplicativity
   `countAv1324 m * countAv1324 n ≤ countAv1324 (m + n)`.
4. Exact rational exponential upper-bound predicate `StanleyWilfUpperBound1324 num den`.
-/

@[expose] public section

namespace Stats.Permutations

/-! ### 1. Pattern Avoidance Predicates (`1324`, `213`, `132`) and Executable Checkers -/

/-- `p` avoids the classical length-4 pattern `1324`: there are no indices
`i1 < i2 < i3 < i4 < p.length` with `p[i1] < p[i3] < p[i2] < p[i4]`. -/
def Avoids1324 (p : List Nat) : Prop :=
  ∀ i1 i2 i3 i4 : Nat,
    i1 < i2 → i2 < i3 → i3 < i4 → i4 < p.length →
    ¬ (p.getD i1 0 < p.getD i3 0 ∧
       p.getD i3 0 < p.getD i2 0 ∧
       p.getD i2 0 < p.getD i4 0)

/-- Executable boolean checker for `Avoids1324 p`. -/
def avoids1324B (p : List Nat) : Bool :=
  let n := p.length
  (List.range n).all fun i1 =>
    (List.range n).all fun i2 =>
      if ¬ (i1 < i2) then true else
      (List.range n).all fun i3 =>
        if ¬ (i2 < i3) then true else
        (List.range n).all fun i4 =>
          if ¬ (i3 < i4) then true else
            !(decide (p.getD i1 0 < p.getD i3 0 ∧
                      p.getD i3 0 < p.getD i2 0 ∧
                      p.getD i2 0 < p.getD i4 0))

theorem avoids1324B_eq_true_iff (p : List Nat) :
    avoids1324B p = true ↔ Avoids1324 p := by
  unfold avoids1324B Avoids1324
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i1 i2 i3 i4 h12 h23 h34 h4n hbad
    have hi3 : i3 < p.length := by omega
    have hi2 : i2 < p.length := by omega
    have hi1 : i1 < p.length := by omega
    have s1 := h i1 hi1 i2 hi2
    simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at s1
    have s2 := s1 i3 hi3
    simp only [h23, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at s2
    have s3 := s2 i4 h4n
    simp only [h34, not_true_eq_false, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at s3
    exact s3 hbad
  · intro h i1 _ i2 _
    by_cases h12 : i1 < i2
    · simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range]
      intro i3 _
      by_cases h23 : i2 < i3
      · simp only [h23, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range]
        intro i4 hi4
        by_cases h34 : i3 < i4
        · simp only [h34, not_true_eq_false, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
          exact h i1 i2 i3 i4 h12 h23 h34 hi4
        · simp [h34]
      · simp [h23]
    · simp [h12]

/-- `p` avoids the length-3 pattern `213` (upper domino cell condition): there are no indices
`i1 < i2 < i3 < p.length` with `p[i2] < p[i1] < p[i3]`. -/
def Avoids213 (p : List Nat) : Prop :=
  ∀ i1 i2 i3 : Nat,
    i1 < i2 → i2 < i3 → i3 < p.length →
    ¬ (p.getD i2 0 < p.getD i1 0 ∧ p.getD i1 0 < p.getD i3 0)

/-- Executable boolean checker for `Avoids213 p`. -/
def avoids213B (p : List Nat) : Bool :=
  let n := p.length
  (List.range n).all fun i1 =>
    (List.range n).all fun i2 =>
      if ¬ (i1 < i2) then true else
      (List.range n).all fun i3 =>
        if ¬ (i2 < i3) then true else
          !(decide (p.getD i2 0 < p.getD i1 0 ∧ p.getD i1 0 < p.getD i3 0))

theorem avoids213B_eq_true_iff (p : List Nat) :
    avoids213B p = true ↔ Avoids213 p := by
  unfold avoids213B Avoids213
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i1 i2 i3 h12 h23 h3n hbad
    have hi2 : i2 < p.length := by omega
    have hi1 : i1 < p.length := by omega
    have s1 := h i1 hi1 i2 hi2
    simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at s1
    have s2 := s1 i3 h3n
    simp only [h23, not_true_eq_false, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at s2
    exact s2 hbad
  · intro h i1 _ i2 _
    by_cases h12 : i1 < i2
    · simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range]
      intro i3 hi3
      by_cases h23 : i2 < i3
      · simp only [h23, not_true_eq_false, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
        exact h i1 i2 i3 h12 h23 hi3
      · simp [h23]
    · simp [h12]

/-- `p` avoids the length-3 pattern `132` (lower domino cell condition): there are no indices
`i1 < i2 < i3 < p.length` with `p[i1] < p[i3] < p[i2]`. -/
def Avoids132 (p : List Nat) : Prop :=
  ∀ i1 i2 i3 : Nat,
    i1 < i2 → i2 < i3 → i3 < p.length →
    ¬ (p.getD i1 0 < p.getD i3 0 ∧ p.getD i3 0 < p.getD i2 0)

/-- Executable boolean checker for `Avoids132 p`. -/
def avoids132B (p : List Nat) : Bool :=
  let n := p.length
  (List.range n).all fun i1 =>
    (List.range n).all fun i2 =>
      if ¬ (i1 < i2) then true else
      (List.range n).all fun i3 =>
        if ¬ (i2 < i3) then true else
          !(decide (p.getD i1 0 < p.getD i3 0 ∧ p.getD i3 0 < p.getD i2 0))

theorem avoids132B_eq_true_iff (p : List Nat) :
    avoids132B p = true ↔ Avoids132 p := by
  unfold avoids132B Avoids132
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i1 i2 i3 h12 h23 h3n hbad
    have hi2 : i2 < p.length := by omega
    have hi1 : i1 < p.length := by omega
    have s1 := h i1 hi1 i2 hi2
    simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at s1
    have s2 := s1 i3 h3n
    simp only [h23, not_true_eq_false, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at s2
    exact s2 hbad
  · intro h i1 _ i2 _
    by_cases h12 : i1 < i2
    · simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range]
      intro i3 hi3
      by_cases h23 : i2 < i3
      · simp only [h23, not_true_eq_false, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
        exact h i1 i2 i3 h12 h23 hi3
      · simp [h23]
    · simp [h12]

/-! ### 2. Exact Enumerator and Kernel-Checked Ground Truth (`n = 0 .. 6`, OEIS A061552) -/

/-- Duplicate-free list of all `1324`-avoiding permutations of `{0, ..., n - 1}`. -/
def avoidsPerms1324 (n : Nat) : List (List Nat) :=
  (allPerms n).filter avoids1324B

/-- Exact count `S_n(1324) = |Av_n(1324)|` of `1324`-avoiding permutations of length `n`. -/
def countAv1324 (n : Nat) : Nat :=
  (avoidsPerms1324 n).length

theorem avoidsPerms1324_nodup (n : Nat) : (avoidsPerms1324 n).Nodup :=
  (allPerms_nodup n).1.filter _

theorem mem_avoidsPerms1324_iff (n : Nat) (p : List Nat) :
    p ∈ avoidsPerms1324 n ↔ IsPerm n p ∧ Avoids1324 p := by
  simp only [avoidsPerms1324, List.mem_filter, mem_allPerms_iff, avoids1324B_eq_true_iff]

theorem countAv1324_0 : countAv1324 0 = 1 := by decide +kernel
theorem countAv1324_1 : countAv1324 1 = 1 := by decide +kernel
theorem countAv1324_2 : countAv1324 2 = 2 := by decide +kernel
theorem countAv1324_3 : countAv1324 3 = 6 := by decide +kernel
theorem countAv1324_4 : countAv1324 4 = 23 := by decide +kernel
theorem countAv1324_5 : countAv1324 5 = 103 := by decide +kernel
theorem countAv1324_6 : countAv1324 6 = 513 := by decide +kernel

/-! ### 3. Skew-Sum Closure and Supermultiplicativity (`countAv1324 m * countAv1324 n ≤ countAv1324 (m + n)`) -/

private theorem getD_append_left_nat {l1 l2 : List Nat} {i : Nat} (hi : i < l1.length) :
    (l1 ++ l2).getD i 0 = l1.getD i 0 := by
  induction l1 generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons] at hi
      exact ih (by omega)

private theorem getD_append_right_nat {l1 l2 : List Nat} {i : Nat} (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i 0 = l2.getD (i - l1.length) 0 := by
  induction l1 generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp at hi
    | succ k =>
      simp only [List.length_cons] at hi
      simpa [Nat.succ_sub_succ_eq_sub] using ih (by omega)

private theorem getD_map_add_nat {l : List Nat} {c i : Nat} (hi : i < l.length) :
    (l.map (· + c)).getD i 0 = l.getD i 0 + c := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons] at hi
      exact ih (by omega)

private theorem getD_lt_of_isPerm {n : Nat} {p : List Nat} (hp : IsPerm n p) {i : Nat}
    (hi : i < p.length) : p.getD i 0 < n := by
  have hmem : p.getD i 0 ∈ p := by
    clear hp
    induction p generalizing i with
    | nil => simp at hi
    | cons a as ih =>
      cases i with
      | zero => exact List.mem_cons_self
      | succ k =>
        simp only [List.length_cons] at hi
        exact List.mem_cons_of_mem a (ih (by omega))
  exact hp.2.2 _ hmem

/-- Skew sum `p ⊖ q = p.map (· + n) ++ q` preserves `Avoids1324`, since every entry in the left
block is `≥ n` and every entry in the right block is `< n`, whereas `1324` satisfies both
`p[i1] < p[i2]` and `p[i3] < p[i4]` (`p[i1] < p[i3] < p[i2] < p[i4]`). -/
theorem avoids1324_skewSum {m n : Nat} {p q : List Nat}
    (hp : IsPerm m p) (hq : IsPerm n q)
    (havp : Avoids1324 p) (havq : Avoids1324 q) :
    Avoids1324 (skewSum n p q) := by
  intro i1 i2 i3 i4 h12 h23 h34 h4len ⟨h_13, h_32, h_24⟩
  unfold skewSum at h4len h_13 h_32 h_24
  have hplen : (p.map (· + n)).length = m := by simp [hp.1]
  have hqlen : q.length = n := hq.1
  rw [List.length_append, hplen, hqlen] at h4len
  by_cases h4_lt : i4 < m
  · -- All four indices lie in the left block `p.map (· + n)`
    have h1 : i1 < p.length := by rw [hp.1]; omega
    have h2 : i2 < p.length := by rw [hp.1]; omega
    have h3 : i3 < p.length := by rw [hp.1]; omega
    have h4 : i4 < p.length := by rw [hp.1]; omega
    rw [getD_append_left_nat (by rw [hplen]; omega), getD_map_add_nat h1] at h_13
    rw [getD_append_left_nat (by rw [hplen]; omega), getD_map_add_nat h3] at h_13 h_32
    rw [getD_append_left_nat (by rw [hplen]; omega), getD_map_add_nat h2] at h_32 h_24
    rw [getD_append_left_nat (by rw [hplen]; omega), getD_map_add_nat h4] at h_24
    exact havp i1 i2 i3 i4 h12 h23 h34 h4 ⟨by omega, by omega, by omega⟩
  · -- `i4 ≥ m`, so entry `i4` lies in `q` and has value `< n`!
    have h4_ge : m ≤ i4 := by omega
    have hv4_eq : (p.map (· + n) ++ q).getD i4 0 = q.getD (i4 - m) 0 := by
      rw [getD_append_right_nat (by rw [hplen]; exact h4_ge), hplen]
    have hv4_lt : q.getD (i4 - m) 0 < n :=
      getD_lt_of_isPerm hq (by rw [hq.1]; omega)
    by_cases h1_lt : i1 < m
    · -- `i1 < m`, so entry `i1` lies in `p.map (· + n)` and has value `≥ n`, contradicting `v1 < v4 < n`!
      have hv1_eq : (p.map (· + n) ++ q).getD i1 0 = p.getD i1 0 + n := by
        rw [getD_append_left_nat (by rw [hplen]; exact h1_lt),
            getD_map_add_nat (by rw [hp.1]; exact h1_lt)]
      rw [hv1_eq] at h_13
      rw [hv4_eq] at h_24
      omega
    · -- `m ≤ i1 < i2 < i3 < i4`, so all four indices lie in the right block `q`!
      have h1_ge : m ≤ i1 := by omega
      have h2_ge : m ≤ i2 := by omega
      have h3_ge : m ≤ i3 := by omega
      rw [getD_append_right_nat (by rw [hplen]; exact h1_ge), hplen] at h_13
      rw [getD_append_right_nat (by rw [hplen]; exact h3_ge), hplen] at h_13 h_32
      rw [getD_append_right_nat (by rw [hplen]; exact h2_ge), hplen] at h_32 h_24
      rw [hv4_eq] at h_24
      exact havq (i1 - m) (i2 - m) (i3 - m) (i4 - m)
        (by omega) (by omega) (by omega) (by rw [hq.1]; omega)
        ⟨h_13, h_32, h_24⟩

private theorem skewSum_inj {m n : Nat} {p1 q1 p2 q2 : List Nat}
    (hp1 : p1.length = m) (hp2 : p2.length = m)
    (heq : skewSum n p1 q1 = skewSum n p2 q2) : p1 = p2 ∧ q1 = q2 := by
  unfold skewSum at heq
  have hml1 : (p1.map (· + n)).length = m := by simp [hp1]
  have hml2 : (p2.map (· + n)).length = m := by simp [hp2]
  have ⟨htake, hdrop⟩ := List.append_inj heq (by rw [hml1, hml2])
  refine ⟨?_, hdrop⟩
  clear hdrop heq hml1 hml2 hp1 hp2
  induction p1 generalizing p2 with
  | nil =>
    cases p2 with
    | nil => rfl
    | cons _ _ => simp at htake
  | cons a as ih =>
    cases p2 with
    | nil => simp at htake
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at htake
      rw [show a = b by omega, ih htake.2]

/-- Supermultiplicativity of `Av(1324)`: `|Av_m(1324)| * |Av_n(1324)| ≤ |Av_{m+n}(1324)|`. -/
theorem countAv1324_mul_le (m n : Nat) :
    countAv1324 m * countAv1324 n ≤ countAv1324 (m + n) := by
  unfold countAv1324
  let pairs := (avoidsPerms1324 m).flatMap fun p => (avoidsPerms1324 n).map fun q => (p, q)
  have hp_len : pairs.length = (avoidsPerms1324 m).length * (avoidsPerms1324 n).length :=
    product_list_length _ _
  rw [← hp_len]
  refine length_le_of_injOn (fun pq => skewSum n pq.1 pq.2)
    (product_list_nodup (avoidsPerms1324_nodup m) (avoidsPerms1324_nodup n)) ?_ ?_
  · intro ⟨p, q⟩ hpq
    simp only [pairs, List.mem_flatMap, List.mem_map] at hpq
    obtain ⟨p', hp', q', hq', heq⟩ := hpq
    injection heq with ep eq
    subst ep; subst eq
    rw [mem_avoidsPerms1324_iff] at hp' hq' ⊢
    refine ⟨?_, avoids1324_skewSum hp'.1 hq'.1 hp'.2 hq'.2⟩
    unfold skewSum
    refine ⟨by simp [hp'.1.1, hq'.1.1], ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨nodup_map_of_injOn hp'.1.2.1 (fun x _ y _ h => by omega), hq'.1.2.1, ?_⟩
      intro u hu v hv heq2
      subst heq2
      rw [List.mem_map] at hu
      obtain ⟨x, _, rfl⟩ := hu
      have := hq'.1.2.2 _ hv
      omega
    · intro z hz
      rw [List.mem_append, List.mem_map] at hz
      rcases hz with ⟨x, hx, rfl⟩ | hz'
      · have := hp'.1.2.2 x hx; omega
      · have := hq'.1.2.2 z hz'; omega
  · intro ⟨p1, q1⟩ h1 ⟨p2, q2⟩ h2 heq
    simp only [pairs, List.mem_flatMap, List.mem_map] at h1 h2
    obtain ⟨p1', hp1', q1', _, e1⟩ := h1
    obtain ⟨p2', hp2', q2', _, e2⟩ := h2
    injection e1 with ep1 eq1; subst ep1; subst eq1
    injection e2 with ep2 eq2; subst ep2; subst eq2
    rw [mem_avoidsPerms1324_iff] at hp1' hp2'
    dsimp only at heq
    have ⟨ep, eq⟩ := skewSum_inj hp1'.1.1 hp2'.1.1 heq
    rw [ep, eq]

/-! ### 4. Rational Stanley–Wilf Exponential Upper-Bound Predicate -/

/-- Exact rational exponential upper bound `L(1324) ≤ num / den`: there exist positive integers
`C, D > 0` such that `D * den^n * |Av_n(1324)| ≤ C * num^n` for all `n : Nat`. -/
def StanleyWilfUpperBound1324 (num den : Nat) : Prop :=
  0 < den ∧ ∃ C D : Nat, 0 < C ∧ 0 < D ∧
    ∀ n : Nat, D * den ^ n * countAv1324 n ≤ C * num ^ n

end Stats.Permutations
