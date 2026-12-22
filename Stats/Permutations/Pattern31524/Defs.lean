module

public import Stats.Permutations.Pattern25314.Defs

/-!
# Definitions for `31524`-Avoiding and `35142`-Avoiding Permutations (`sw-31524`)

A permutation `p` of `{0, ..., n - 1}` **avoids the pattern `31524`** if there exist no five indices
`i1 < i2 < i3 < i4 < i5 < p.length` whose entries have the relative order of `(3, 1, 5, 2, 4)`, i.e.:
`p[i2] < p[i4] < p[i1] < p[i5] < p[i3]`.

Up to the eight symmetries of the square `D_4`, the six simple permutations in `S_5` split into
exactly two Wilf classes:
1. `{25314, 41352}` (formalized in `Stats.Permutations.Pattern25314`), and
2. `{24153, 31524, 35142, 42513}` (OEIS A256196, formalized here).

In particular, the value-complement involution `compPerm n p := p.map (fun x => n - 1 - x)` maps
`35142` (`p[i3] < p[i5] < p[i1] < p[i4] < p[i2]`) bijectively onto `31524`
(`p'[i2] < p'[i4] < p'[i1] < p'[i5] < p'[i3]`), establishing `countAv35142 n = countAv31524 n`
for every `n : Nat`.
-/

@[expose] public section

namespace Stats.Permutations

/-! ### 1. Pattern `31524`: Predicate, Decidable Checker, and Ground-Truth Counts -/

/-- `p` avoids the classical length-5 pattern `31524`: there are no indices
`i1 < i2 < i3 < i4 < i5 < p.length` with `p[i2] < p[i4] < p[i1] < p[i5] < p[i3]`. -/
def Avoids31524 (p : List Nat) : Prop :=
  ∀ i1 i2 i3 i4 i5 : Nat,
    i1 < i2 → i2 < i3 → i3 < i4 → i4 < i5 → i5 < p.length →
    ¬ (p.getD i2 0 < p.getD i4 0 ∧
       p.getD i4 0 < p.getD i1 0 ∧
       p.getD i1 0 < p.getD i5 0 ∧
       p.getD i5 0 < p.getD i3 0)

/-- Executable boolean checker for `Avoids31524 p`. -/
def avoids31524B (p : List Nat) : Bool :=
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
              !(decide (p.getD i2 0 < p.getD i4 0 ∧
                        p.getD i4 0 < p.getD i1 0 ∧
                        p.getD i1 0 < p.getD i5 0 ∧
                        p.getD i5 0 < p.getD i3 0))

theorem avoids31524B_eq_true_iff (p : List Nat) :
    avoids31524B p = true ↔ Avoids31524 p := by
  unfold avoids31524B Avoids31524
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

/-- Duplicate-free list of all `31524`-avoiding permutations of `{0, ..., n - 1}`. -/
def avoidsPerms31524 (n : Nat) : List (List Nat) :=
  (allPerms n).filter avoids31524B

/-- Exact count `S_n(31524) = |Av_n(31524)|` of `31524`-avoiding permutations of length `n`. -/
def countAv31524 (n : Nat) : Nat :=
  (avoidsPerms31524 n).length

theorem avoidsPerms31524_nodup (n : Nat) : (avoidsPerms31524 n).Nodup :=
  (allPerms_nodup n).1.filter _

theorem mem_avoidsPerms31524_iff (n : Nat) (p : List Nat) :
    p ∈ avoidsPerms31524 n ↔ IsPerm n p ∧ Avoids31524 p := by
  simp only [avoidsPerms31524, List.mem_filter, mem_allPerms_iff, avoids31524B_eq_true_iff]

/-! ### Kernel-Checked Ground-Truth Enumerations (`n = 0 .. 6`, OEIS A256196) -/

theorem countAv31524_0 : countAv31524 0 = 1 := by decide +kernel
theorem countAv31524_1 : countAv31524 1 = 1 := by decide +kernel
theorem countAv31524_2 : countAv31524 2 = 2 := by decide +kernel
theorem countAv31524_3 : countAv31524 3 = 6 := by decide +kernel
theorem countAv31524_4 : countAv31524 4 = 24 := by decide +kernel
theorem countAv31524_5 : countAv31524 5 = 119 := by decide +kernel
theorem countAv31524_6 : countAv31524 6 = 694 := by decide +kernel

/-! ### 2. Direct-Sum Supermultiplicativity and Length Monotonicity for `31524` -/

private theorem getD_append_right_31524 {l1 l2 : List Nat} {i : Nat} (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i 0 = l2.getD (i - l1.length) 0 := by
  induction l1 generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simp at hi
    | succ i' =>
      simp only [List.length_cons] at hi
      simpa [Nat.succ_sub_succ_eq_sub] using ih (by omega)

private theorem getD_map_add_31524 {q : List Nat} {m j : Nat} (hj : j < q.length) :
    (q.map (· + m)).getD j 0 = q.getD j 0 + m := by
  induction q generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero => rfl
    | succ j' => simp only [List.length_cons] at hj; exact ih (by omega)

private theorem getD_lt_of_isPerm_31524 {n : Nat} {p : List Nat} (hp : IsPerm n p) {i : Nat}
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

theorem directSum_avoids31524 {m n : Nat} {p q : List Nat}
    (hp_perm : IsPerm m p) (hq_perm : IsPerm n q)
    (hp : Avoids31524 p) (hq : Avoids31524 q) :
    Avoids31524 (directSum m p q) := by
  intro i1 i2 i3 i4 i5 h12 h23 h34 h45 h5len hbad
  have hplen : p.length = m := hp_perm.1
  have hqlen : q.length = n := hq_perm.1
  have htot : (directSum m p q).length = m + n := by simp [directSum, hplen, hqlen]
  by_cases hi5 : i5 < m
  · have e1 : (directSum m p q).getD i1 0 = p.getD i1 0 := getD_append_left (by omega)
    have e2 : (directSum m p q).getD i2 0 = p.getD i2 0 := getD_append_left (by omega)
    have e3 : (directSum m p q).getD i3 0 = p.getD i3 0 := getD_append_left (by omega)
    have e4 : (directSum m p q).getD i4 0 = p.getD i4 0 := getD_append_left (by omega)
    have e5 : (directSum m p q).getD i5 0 = p.getD i5 0 := getD_append_left (by omega)
    rw [e1, e2, e3, e4, e5] at hbad
    exact hp i1 i2 i3 i4 i5 h12 h23 h34 h45 (by omega) hbad
  · by_cases hi1 : m ≤ i1
    · have rw_q : ∀ idx, m ≤ idx → idx < m + n →
          (directSum m p q).getD idx 0 = q.getD (idx - m) 0 + m := by
        intro idx hge hlt
        unfold directSum
        rw [getD_append_right_31524 (by omega), hplen, getD_map_add_31524 (by omega)]
      rw [rw_q i1 (by omega) (by omega), rw_q i2 (by omega) (by omega),
          rw_q i3 (by omega) (by omega), rw_q i4 (by omega) (by omega),
          rw_q i5 (by omega) (by omega)] at hbad
      exact hq (i1 - m) (i2 - m) (i3 - m) (i4 - m) (i5 - m)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        ⟨by omega, by omega, by omega, by omega⟩
    · -- `i1 < m ≤ i5`: `(directSum)[i1] < m` and `m ≤ (directSum)[i5]`.
      -- If `i3 < m`, `(directSum)[i3] < m ≤ (directSum)[i5]`, contradicting `[i5] < [i3]`.
      -- If `m ≤ i3`, then `m ≤ i3 < i4`, so `m ≤ (directSum)[i4]`, contradicting `[i4] < [i1] < m`.
      have hv1_lt : (directSum m p q).getD i1 0 < m := by
        unfold directSum
        rw [getD_append_left (by omega)]
        exact getD_lt_of_isPerm_31524 hp_perm (by omega)
      have hv5_ge : m ≤ (directSum m p q).getD i5 0 := by
        unfold directSum
        rw [getD_append_right_31524 (by omega), hplen, getD_map_add_31524 (by omega)]
        omega
      by_cases hi3 : i3 < m
      · have hv3_lt : (directSum m p q).getD i3 0 < m := by
          unfold directSum
          rw [getD_append_left (by omega)]
          exact getD_lt_of_isPerm_31524 hp_perm (by omega)
        omega
      · have hv4_ge : m ≤ (directSum m p q).getD i4 0 := by
          unfold directSum
          rw [getD_append_right_31524 (by omega), hplen, getD_map_add_31524 (by omega)]
          omega
        omega

/-- **Supermultiplicativity of `S_n(31524)`**:
`countAv31524 m * countAv31524 n ≤ countAv31524 (m + n)` for all `m, n : Nat`. -/
theorem countAv31524_mul_le (m n : Nat) :
    countAv31524 m * countAv31524 n ≤ countAv31524 (m + n) := by
  let pairs := (avoidsPerms31524 m).flatMap fun p =>
    (avoidsPerms31524 n).map fun q => (p, q)
  have hp_len : pairs.length = countAv31524 m * countAv31524 n :=
    product_list_length (avoidsPerms31524 m) (avoidsPerms31524 n)
  have hp_nd : pairs.Nodup :=
    product_list_nodup (avoidsPerms31524_nodup m) (avoidsPerms31524_nodup n)
  rw [← hp_len]
  refine length_le_of_injOn (fun pq => directSum m pq.1 pq.2) hp_nd ?_ ?_
  · intro ⟨p, q⟩ hmem
    simp only [pairs, List.mem_flatMap, List.mem_map, mem_avoidsPerms31524_iff] at hmem
    obtain ⟨p', ⟨hp_perm, hp_av⟩, q', ⟨hq_perm, hq_av⟩, heq⟩ := hmem
    injection heq with ep eq; subst ep eq
    rw [mem_avoidsPerms31524_iff]
    exact ⟨directSum_isPerm hp_perm hq_perm, directSum_avoids31524 hp_perm hq_perm hp_av hq_av⟩
  · intro ⟨p1, q1⟩ h1 ⟨p2, q2⟩ h2 heq
    simp only [pairs, List.mem_flatMap, List.mem_map, mem_avoidsPerms31524_iff] at h1 h2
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

theorem countAv31524_le_succ (n : Nat) :
    countAv31524 n ≤ countAv31524 (n + 1) := by
  have h := countAv31524_mul_le n 1
  rw [countAv31524_1, Nat.mul_one] at h
  exact h

theorem countAv31524_mono {m n : Nat} (hle : m ≤ n) :
    countAv31524 m ≤ countAv31524 n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  induction d with
  | zero => simp
  | succ d' ih =>
    exact Nat.le_trans (ih (by omega)) (by simpa [Nat.add_assoc] using countAv31524_le_succ (m + d'))

/-! ### 3. Pattern `35142` and Value-Complement Bijection `compPerm` (`countAv35142 n = countAv31524 n`) -/

/-- `p` avoids the classical length-5 pattern `35142`: there are no indices
`i1 < i2 < i3 < i4 < i5 < p.length` with `p[i3] < p[i5] < p[i1] < p[i4] < p[i2]`. -/
def Avoids35142 (p : List Nat) : Prop :=
  ∀ i1 i2 i3 i4 i5 : Nat,
    i1 < i2 → i2 < i3 → i3 < i4 → i4 < i5 → i5 < p.length →
    ¬ (p.getD i3 0 < p.getD i5 0 ∧
       p.getD i5 0 < p.getD i1 0 ∧
       p.getD i1 0 < p.getD i4 0 ∧
       p.getD i4 0 < p.getD i2 0)

/-- Executable boolean checker for `Avoids35142 p`. -/
def avoids35142B (p : List Nat) : Bool :=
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
              !(decide (p.getD i3 0 < p.getD i5 0 ∧
                        p.getD i5 0 < p.getD i1 0 ∧
                        p.getD i1 0 < p.getD i4 0 ∧
                        p.getD i4 0 < p.getD i2 0))

theorem avoids35142B_eq_true_iff (p : List Nat) :
    avoids35142B p = true ↔ Avoids35142 p := by
  unfold avoids35142B Avoids35142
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

/-- Duplicate-free list of all `35142`-avoiding permutations of `{0, ..., n - 1}`. -/
def avoidsPerms35142 (n : Nat) : List (List Nat) :=
  (allPerms n).filter avoids35142B

/-- Exact count `S_n(35142) = |Av_n(35142)|` of `35142`-avoiding permutations of length `n`. -/
def countAv35142 (n : Nat) : Nat :=
  (avoidsPerms35142 n).length

theorem avoidsPerms35142_nodup (n : Nat) : (avoidsPerms35142 n).Nodup :=
  (allPerms_nodup n).1.filter _

theorem mem_avoidsPerms35142_iff (n : Nat) (p : List Nat) :
    p ∈ avoidsPerms35142 n ↔ IsPerm n p ∧ Avoids35142 p := by
  simp only [avoidsPerms35142, List.mem_filter, mem_allPerms_iff, avoids35142B_eq_true_iff]

/-- Value-complement involution on `{0, ..., n - 1}`: maps each entry `x` to `n - 1 - x`. -/
def compPerm (n : Nat) (p : List Nat) : List Nat :=
  p.map fun x => n - 1 - x

private theorem getD_compPerm (n : Nat) :
    ∀ (p : List Nat) (i : Nat), i < p.length →
      (compPerm n p).getD i 0 = n - 1 - p.getD i 0
  | [], _, hi => absurd hi (by simp)
  | x :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => getD_compPerm n xs i (by simp at hi; omega)

theorem compPerm_involutive {n : Nat} {p : List Nat} (hbnd : ∀ x ∈ p, x < n) :
    compPerm n (compPerm n p) = p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < n := hbnd x List.mem_cons_self
    have hxs := ih (fun z hz => hbnd z (List.mem_cons_of_mem x hz))
    simp only [compPerm, List.map_cons, List.cons.injEq] at hxs ⊢
    exact ⟨by omega, hxs⟩

theorem compPerm_isPerm {n : Nat} {p : List Nat} (hp : IsPerm n p) :
    IsPerm n (compPerm n p) := by
  refine ⟨by simp [compPerm, hp.1], ?_, ?_⟩
  · exact nodup_map_of_injOn hp.2.1 (fun x hx y hy heq => by
      have hxn := hp.2.2 x hx
      have hyn := hp.2.2 y hy
      omega)
  · intro y hy
    rw [compPerm, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hxn := hp.2.2 x hx
    omega

theorem compPerm_avoids31524_of_avoids35142 {n : Nat} {p : List Nat}
    (hp : IsPerm n p) (hav : Avoids35142 p) :
    Avoids31524 (compPerm n p) := by
  intro i1 i2 i3 i4 i5 h12 h23 h34 h45 h5len hbad
  have hplen : p.length = n := hp.1
  have hclen : (compPerm n p).length = p.length := by simp [compPerm]
  rw [hclen] at h5len
  have v1_lt : p.getD i1 0 < n := getD_lt_of_isPerm_31524 hp (by omega)
  have v2_lt : p.getD i2 0 < n := getD_lt_of_isPerm_31524 hp (by omega)
  have v3_lt : p.getD i3 0 < n := getD_lt_of_isPerm_31524 hp (by omega)
  have v4_lt : p.getD i4 0 < n := getD_lt_of_isPerm_31524 hp (by omega)
  have v5_lt : p.getD i5 0 < n := getD_lt_of_isPerm_31524 hp (by omega)
  rw [getD_compPerm n p i1 (by omega), getD_compPerm n p i2 (by omega),
      getD_compPerm n p i3 (by omega), getD_compPerm n p i4 (by omega),
      getD_compPerm n p i5 (by omega)] at hbad
  exact hav i1 i2 i3 i4 i5 h12 h23 h34 h45 h5len ⟨by omega, by omega, by omega, by omega⟩

theorem compPerm_avoids35142_of_avoids31524 {n : Nat} {p : List Nat}
    (hp : IsPerm n p) (hav : Avoids31524 p) :
    Avoids35142 (compPerm n p) := by
  intro i1 i2 i3 i4 i5 h12 h23 h34 h45 h5len hbad
  have hplen : p.length = n := hp.1
  have hclen : (compPerm n p).length = p.length := by simp [compPerm]
  rw [hclen] at h5len
  have v1_lt : p.getD i1 0 < n := getD_lt_of_isPerm_31524 hp (by omega)
  have v2_lt : p.getD i2 0 < n := getD_lt_of_isPerm_31524 hp (by omega)
  have v3_lt : p.getD i3 0 < n := getD_lt_of_isPerm_31524 hp (by omega)
  have v4_lt : p.getD i4 0 < n := getD_lt_of_isPerm_31524 hp (by omega)
  have v5_lt : p.getD i5 0 < n := getD_lt_of_isPerm_31524 hp (by omega)
  rw [getD_compPerm n p i1 (by omega), getD_compPerm n p i2 (by omega),
      getD_compPerm n p i3 (by omega), getD_compPerm n p i4 (by omega),
      getD_compPerm n p i5 (by omega)] at hbad
  exact hav i1 i2 i3 i4 i5 h12 h23 h34 h45 h5len ⟨by omega, by omega, by omega, by omega⟩

/-- `compPerm n` maps `avoidsPerms35142 n` bijectively onto `avoidsPerms31524 n` as an involution. -/
theorem compPerm_mem_avoidsPerms31524_iff {n : Nat} {p : List Nat} :
    p ∈ avoidsPerms35142 n ↔ compPerm n p ∈ avoidsPerms31524 n ∧ IsPerm n p := by
  rw [mem_avoidsPerms35142_iff, mem_avoidsPerms31524_iff]
  constructor
  · rintro ⟨hp, hav⟩
    exact ⟨⟨compPerm_isPerm hp, compPerm_avoids31524_of_avoids35142 hp hav⟩, hp⟩
  · rintro ⟨⟨_, havc⟩, hp⟩
    have hinv := compPerm_involutive hp.2.2
    have hav : Avoids35142 (compPerm n (compPerm n p)) :=
      compPerm_avoids35142_of_avoids31524 (compPerm_isPerm hp) havc
    rw [hinv] at hav
    exact ⟨hp, hav⟩

/-- **Exact Equinumerosity `S_n(35142) = S_n(31524)`** for all `n : Nat` via value-complementation. -/
theorem countAv35142_eq_countAv31524 (n : Nat) :
    countAv35142 n = countAv31524 n := by
  have hle1 : countAv35142 n ≤ countAv31524 n := by
    refine length_le_of_injOn (compPerm n) (avoidsPerms35142_nodup n) ?_ ?_
    · intro p hp
      rw [mem_avoidsPerms35142_iff] at hp
      rw [mem_avoidsPerms31524_iff]
      exact ⟨compPerm_isPerm hp.1, compPerm_avoids31524_of_avoids35142 hp.1 hp.2⟩
    · intro p1 h1 p2 h2 heq
      rw [mem_avoidsPerms35142_iff] at h1 h2
      have e1 := compPerm_involutive h1.1.2.2
      have e2 := compPerm_involutive h2.1.2.2
      rw [← e1, ← e2, heq]
  have hle2 : countAv31524 n ≤ countAv35142 n := by
    refine length_le_of_injOn (compPerm n) (avoidsPerms31524_nodup n) ?_ ?_
    · intro p hp
      rw [mem_avoidsPerms31524_iff] at hp
      rw [mem_avoidsPerms35142_iff]
      exact ⟨compPerm_isPerm hp.1, compPerm_avoids35142_of_avoids31524 hp.1 hp.2⟩
    · intro p1 h1 p2 h2 heq
      rw [mem_avoidsPerms31524_iff] at h1 h2
      have e1 := compPerm_involutive h1.1.2.2
      have e2 := compPerm_involutive h2.1.2.2
      rw [← e1, ← e2, heq]
  omega

end Stats.Permutations
