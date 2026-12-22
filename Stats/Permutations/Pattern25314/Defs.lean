module

public import Stats.Permutations.Basic

/-!
# Definitions for `25314`-Avoiding Permutations (`sw-25314`)

A permutation `p` of `{0, ..., n - 1}` **avoids the pattern `25314`** if there exist no five indices
`i1 < i2 < i3 < i4 < i5 < p.length` whose entries have the relative order of `(2, 5, 3, 1, 4)`, i.e.:
`p[i4] < p[i1] < p[i3] < p[i5] < p[i2]`.

Among all 120 classical patterns of length 5 (16 Wilf classes), `25314` (`= 41352` up to symmetry,
OEIS A256195) is one of only two simple permutation classes and has the smallest growth rate
(estimated numerically around `12.5670`, exact Stanley–Wilf limit open).

This module defines `Avoids25314`, its decidable checker `avoids25314B`, and the exact enumerator
`countAv25314 n` over `allPerms n` (`IsPerm n p`), verifying `countAv25314 n` for `n = 0 .. 6`
(`1, 1, 2, 6, 24, 119, 694`) inside the Lean kernel.
-/

@[expose] public section

namespace Stats.Permutations

/-- `p` avoids the classical length-5 pattern `25314`: there are no indices
`i1 < i2 < i3 < i4 < i5 < p.length` with `p[i4] < p[i1] < p[i3] < p[i5] < p[i2]`. -/
def Avoids25314 (p : List Nat) : Prop :=
  ∀ i1 i2 i3 i4 i5 : Nat,
    i1 < i2 → i2 < i3 → i3 < i4 → i4 < i5 → i5 < p.length →
    ¬ (p.getD i4 0 < p.getD i1 0 ∧
       p.getD i1 0 < p.getD i3 0 ∧
       p.getD i3 0 < p.getD i5 0 ∧
       p.getD i5 0 < p.getD i2 0)

/-- Executable boolean checker for `Avoids25314 p`. -/
def avoids25314B (p : List Nat) : Bool :=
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
              !(decide (p.getD i4 0 < p.getD i1 0 ∧
                        p.getD i1 0 < p.getD i3 0 ∧
                        p.getD i3 0 < p.getD i5 0 ∧
                        p.getD i5 0 < p.getD i2 0))

theorem avoids25314B_eq_true_iff (p : List Nat) :
    avoids25314B p = true ↔ Avoids25314 p := by
  unfold avoids25314B Avoids25314
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i1 i2 i3 i4 i5 h12 h23 h34 h45 h5n hbad
    have hi4 : i4 < p.length := by omega
    have hi3 : i3 < p.length := by omega
    have hi2 : i2 < p.length := by omega
    have hi1 : i1 < p.length := by omega
    have step1 := h i1 hi1 i2 hi2
    simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at step1
    have step2 := step1 i3 hi3
    simp only [h23, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at step2
    have step3 := step2 i4 hi4
    simp only [h34, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at step3
    have step4 := step3 i5 h5n
    simp only [h45, not_true_eq_false, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at step4
    exact step4 hbad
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

/-- Duplicate-free list of all `25314`-avoiding permutations of `{0, ..., n - 1}`. -/
def avoidsPerms25314 (n : Nat) : List (List Nat) :=
  (allPerms n).filter avoids25314B

/-- Exact count `S_n(25314) = |Av_n(25314)|` of `25314`-avoiding permutations of length `n`. -/
def countAv25314 (n : Nat) : Nat :=
  (avoidsPerms25314 n).length

theorem avoidsPerms25314_nodup (n : Nat) : (avoidsPerms25314 n).Nodup :=
  (allPerms_nodup n).1.filter _

theorem mem_avoidsPerms25314_iff (n : Nat) (p : List Nat) :
    p ∈ avoidsPerms25314 n ↔ IsPerm n p ∧ Avoids25314 p := by
  simp only [avoidsPerms25314, List.mem_filter, mem_allPerms_iff, avoids25314B_eq_true_iff]

/-! ### Kernel-Checked Ground-Truth Enumerations (`n = 0 .. 6`, OEIS A256195) -/

theorem countAv25314_0 : countAv25314 0 = 1 := by decide +kernel
theorem countAv25314_1 : countAv25314 1 = 1 := by decide +kernel
theorem countAv25314_2 : countAv25314 2 = 2 := by decide +kernel
theorem countAv25314_3 : countAv25314 3 = 6 := by decide +kernel
theorem countAv25314_4 : countAv25314 4 = 24 := by decide +kernel
theorem countAv25314_5 : countAv25314 5 = 119 := by decide +kernel
theorem countAv25314_6 : countAv25314 6 = 694 := by decide +kernel

/-! ### Direct-Sum Supermultiplicativity (`countAv25314 m * countAv25314 n ≤ countAv25314 (m + n)`) -/

/-- Direct sum `p ⊕ q` of a permutation `p` on `{0, ..., m - 1}` and `q` on `{0, ..., n - 1}`:
`p ++ q.map (· + m)`. Since `25314` is sum-indecomposable (`25314` starts with `2` and has `1`
at position 4, so no prefix `{1..r}` has values `{1..r}`), `Av(25314)` is closed under `⊕`. -/
def directSum (m : Nat) (p q : List Nat) : List Nat :=
  p ++ q.map (· + m)

theorem getD_append_left {l1 l2 : List Nat} {i : Nat} (hi : i < l1.length) :
    (l1 ++ l2).getD i 0 = l1.getD i 0 := by
  induction l1 generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' => simp only [List.length_cons] at hi; exact ih (by omega)

private theorem getD_append_right {l1 l2 : List Nat} {i : Nat} (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i 0 = l2.getD (i - l1.length) 0 := by
  induction l1 generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp at hi
    | succ i' =>
      simp only [List.length_cons] at hi
      simpa [Nat.succ_sub_succ_eq_sub] using ih (by omega)

private theorem getD_map_add {q : List Nat} {m j : Nat} (hj : j < q.length) :
    (q.map (· + m)).getD j 0 = q.getD j 0 + m := by
  induction q generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => rfl
    | succ j' => simp only [List.length_cons] at hj; exact ih (by omega)

private theorem getD_lt_of_isPerm {n : Nat} {p : List Nat} (hp : IsPerm n p) {i : Nat}
    (hi : i < p.length) : p.getD i 0 < n := by
  have hmem : ∀ (l : List Nat) (j : Nat), j < l.length → l.getD j 0 ∈ l := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons a as ih =>
      intro j hj
      cases j with
      | zero => exact List.mem_cons_self
      | succ j' => exact List.mem_cons_of_mem a (ih j' (by simp at hj; omega))
  exact hp.2.2 _ (hmem p i hi)

theorem directSum_isPerm {m n : Nat} {p q : List Nat}
    (hp : IsPerm m p) (hq : IsPerm n q) : IsPerm (m + n) (directSum m p q) := by
  unfold directSum
  refine ⟨by simp [hp.1, hq.1], ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hp.2.1, nodup_map_of_injOn hq.2.1 (fun _ _ _ _ h => by omega), ?_⟩
    intro x hx y hy heq
    subst heq
    rw [List.mem_map] at hy
    obtain ⟨z, _, rfl⟩ := hy
    have hxm := hp.2.2 _ hx
    omega
  · intro x hx
    rw [List.mem_append, List.mem_map] at hx
    rcases hx with hxp | ⟨z, hzq, rfl⟩
    · have := hp.2.2 x hxp; omega
    · have := hq.2.2 z hzq; omega

theorem directSum_avoids25314 {m n : Nat} {p q : List Nat}
    (hp_perm : IsPerm m p) (hq_perm : IsPerm n q)
    (hp : Avoids25314 p) (hq : Avoids25314 q) :
    Avoids25314 (directSum m p q) := by
  intro i1 i2 i3 i4 i5 h12 h23 h34 h45 h5len hbad
  have hplen : p.length = m := hp_perm.1
  have hqlen : q.length = n := hq_perm.1
  have htot : (directSum m p q).length = m + n := by simp [directSum, hplen, hqlen]
  by_cases hi5 : i5 < m
  · -- All 5 indices lie in `p`
    have e1 : (directSum m p q).getD i1 0 = p.getD i1 0 := getD_append_left (by omega)
    have e2 : (directSum m p q).getD i2 0 = p.getD i2 0 := getD_append_left (by omega)
    have e3 : (directSum m p q).getD i3 0 = p.getD i3 0 := getD_append_left (by omega)
    have e4 : (directSum m p q).getD i4 0 = p.getD i4 0 := getD_append_left (by omega)
    have e5 : (directSum m p q).getD i5 0 = p.getD i5 0 := getD_append_left (by omega)
    rw [e1, e2, e3, e4, e5] at hbad
    exact hp i1 i2 i3 i4 i5 h12 h23 h34 h45 (by omega) hbad
  · by_cases hi1 : m ≤ i1
    · -- All 5 indices lie in `q.map (· + m)`
      have rw_q : ∀ idx, m ≤ idx → idx < m + n →
          (directSum m p q).getD idx 0 = q.getD (idx - m) 0 + m := by
        intro idx hge hlt
        unfold directSum
        rw [getD_append_right (by omega), hplen, getD_map_add (by omega)]
      rw [rw_q i1 (by omega) (by omega), rw_q i2 (by omega) (by omega),
          rw_q i3 (by omega) (by omega), rw_q i4 (by omega) (by omega),
          rw_q i5 (by omega) (by omega)] at hbad
      exact hq (i1 - m) (i2 - m) (i3 - m) (i4 - m) (i5 - m)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        ⟨by omega, by omega, by omega, by omega⟩
    · -- `i1 < m ≤ i5`: then `p[i1] < m`, while `(directSum)[i5] ≥ m` and `(directSum)[i4] < p[i1] < m`,
      -- wait: if `i2 < m`, `(directSum)[i2] < m ≤ (directSum)[i5]`, contradicting `d < e` (`[i5] < [i2]`)!
      -- If `m ≤ i2`, then `i4 ≥ i2 ≥ m`, so `(directSum)[i4] ≥ m > p[i1]`, contradicting `a < b` (`[i4] < [i1]`)!
      have hv1_lt : (directSum m p q).getD i1 0 < m := by
        unfold directSum
        rw [getD_append_left (by omega)]
        exact getD_lt_of_isPerm hp_perm (by omega)
      have hv5_ge : m ≤ (directSum m p q).getD i5 0 := by
        unfold directSum
        rw [getD_append_right (by omega), hplen, getD_map_add (by omega)]
        omega
      by_cases hi2 : i2 < m
      · have hv2_lt : (directSum m p q).getD i2 0 < m := by
          unfold directSum
          rw [getD_append_left (by omega)]
          exact getD_lt_of_isPerm hp_perm (by omega)
        omega
      · have hv4_ge : m ≤ (directSum m p q).getD i4 0 := by
          unfold directSum
          rw [getD_append_right (by omega), hplen, getD_map_add (by omega)]
          omega
        omega

/-- **Supermultiplicativity of `S_n(25314)`**:
`countAv25314 m * countAv25314 n ≤ countAv25314 (m + n)` for all `m, n : Nat`. -/
theorem countAv25314_mul_le (m n : Nat) :
    countAv25314 m * countAv25314 n ≤ countAv25314 (m + n) := by
  let pairs := (avoidsPerms25314 m).flatMap fun p =>
    (avoidsPerms25314 n).map fun q => (p, q)
  have hp_len : pairs.length = countAv25314 m * countAv25314 n :=
    product_list_length (avoidsPerms25314 m) (avoidsPerms25314 n)
  have hp_nd : pairs.Nodup :=
    product_list_nodup (avoidsPerms25314_nodup m) (avoidsPerms25314_nodup n)
  rw [← hp_len]
  refine length_le_of_injOn (fun pq => directSum m pq.1 pq.2) hp_nd ?_ ?_
  · intro ⟨p, q⟩ hmem
    simp only [pairs, List.mem_flatMap, List.mem_map, mem_avoidsPerms25314_iff] at hmem
    obtain ⟨p', ⟨hp_perm, hp_av⟩, q', ⟨hq_perm, hq_av⟩, heq⟩ := hmem
    injection heq with ep eq; subst ep eq
    rw [mem_avoidsPerms25314_iff]
    exact ⟨directSum_isPerm hp_perm hq_perm, directSum_avoids25314 hp_perm hq_perm hp_av hq_av⟩
  · intro ⟨p1, q1⟩ h1 ⟨p2, q2⟩ h2 heq
    simp only [pairs, List.mem_flatMap, List.mem_map, mem_avoidsPerms25314_iff] at h1 h2
    obtain ⟨p1', ⟨hp1, _⟩, q1', ⟨hq1, _⟩, e1⟩ := h1
    obtain ⟨p2', ⟨hp2, _⟩, q2', ⟨hq2, _⟩, e2⟩ := h2
    injection e1 with ep1 eq1; subst ep1 eq1
    injection e2 with ep2 eq2; subst ep2 eq2
    dsimp only [directSum] at heq
    have hplen : p1'.length = p2'.length := by have := hp1.1; have := hp2.1; omega
    have hsplit : ∀ {a1 b1 a2 b2 : List Nat}, a1.length = a2.length →
        a1 ++ b1 = a2 ++ b2 → a1 = a2 ∧ b1 = b2 := by
      intro a1
      induction a1 with
      | nil =>
        intro b1 a2 b2 hl he
        have ha2 := List.eq_nil_of_length_eq_zero hl.symm
        subst ha2; exact ⟨rfl, he⟩
      | cons x xs ih =>
        intro b1 a2 b2 hl he
        cases a2 with
        | nil => simp at hl
        | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rest_eq⟩ := he
          obtain ⟨exs, eb⟩ := ih (by simp at hl; omega) rest_eq
          exact ⟨by rw [exs], eb⟩
    obtain ⟨ep, eq_map⟩ := hsplit hplen heq
    subst ep
    have eq_q : q1' = q2' := by
      have aux : ∀ {u v : List Nat}, u.map (· + m) = v.map (· + m) → u = v := by
        intro u
        induction u with
        | nil => intro v hv; cases v <;> simp at hv; rfl
        | cons a as ih =>
          intro v hv
          cases v with
          | nil => simp at hv
          | cons b bs =>
            simp only [List.map_cons, List.cons.injEq] at hv
            have hab : a = b := by omega
            subst hab
            rw [ih hv.2]
      exact aux eq_map
    subst eq_q
    rfl

end Stats.Permutations
