import Stats.SidonRamsey.Node
import Stats.SidonRamsey.Rules.Direct

/-!
# Bounds from the least and the greatest points of disjoint sets

A family of `m` pairwise disjoint nonempty sets has `m` different least points and `m` different greatest points. Let the
least points be in the rising list `Y` and the greatest points in the rising list `Z`, let `y i` be entry `i` of `Y` and
`z i` entry `i` among the last `m` entries of `Z`. The sets enter only through their pairs (least point, greatest point).

* `exists_short`: for each `i < m` some set of the family has span at most `z i - y i`.
* `sum_span_le`: the spans sum to at most `∑ (last m entries of Z) - ∑ (first m entries of Y)`.
* `lookahead`: the lookahead of the checker for ten classes.
* `held_*`: the same for a family in which one set is never chosen (the class of the smallest size).
* `endpoint_filter`: the endpoint filter of the paper, for pairs; `endpoint_filter_sets`: for sets.
-/

namespace Stats.SidonRamsey

/-! ## Sums of the smallest and the largest entries -/

theorem take_sum_le_succ {α} (f : α → Nat) : ∀ (l : List α) (a : α) (n : Nat), (a :: l).Pairwise (fun x y => f x ≤ f y) →
    n ≤ l.length → (((a :: l).take n).map f).sum ≤ ((l.take n).map f).sum
  | _, _, 0, _, _ => by simp
  | b :: l, a, n + 1, h, hn => by
    have h1 := List.rel_of_pairwise_cons h List.mem_cons_self
    have := take_sum_le_succ f l b n h.of_cons (by simpa using hn)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons] at this ⊢; omega

/-- Different members of a sorted list sum to at least as much as its first entries. -/
theorem take_sum_le {α} [DecidableEq α] (f : α → Nat) : ∀ (Y A : List α), Y.Pairwise (fun x y => f x ≤ f y) →
    A.Nodup → (∀ a ∈ A, a ∈ Y) → ((Y.take A.length).map f).sum ≤ (A.map f).sum
  | [], A, _, _, hs => by
    cases A with
    | nil => simp
    | cons a A => exact absurd (hs a List.mem_cons_self) (by simp)
  | y :: Y, A, h, hn, hs => by
    by_cases hy : y ∈ A
    · have hp := List.perm_cons_erase hy
      have hlen : A.length = (A.erase y).length + 1 := by simpa using hp.length_eq
      have ih := take_sum_le f Y (A.erase y) h.of_cons (hn.erase y) fun a ha => by
        obtain ⟨h1, h2⟩ := hn.mem_erase_iff.1 ha
        exact (List.mem_cons.1 (hs a h2)).resolve_left h1
      have e := (hp.map f).sum_nat
      rw [hlen, List.take_succ_cons]
      simp only [List.map_cons, List.sum_cons] at e ⊢; omega
    · have hs' : ∀ a ∈ A, a ∈ Y := fun a ha => (List.mem_cons.1 (hs a ha)).resolve_left fun e => hy (e ▸ ha)
      exact Nat.le_trans (take_sum_le_succ f Y y _ h (List.Nodup.length_le_of_subset hn hs'))
        (take_sum_le f Y A h.of_cons hn hs')

/-- Different members of a rising list sum to at most as much as its last entries. -/
theorem sum_le_drop : ∀ (Z A : List Nat), Z.Pairwise (· < ·) → A.Nodup → (∀ a ∈ A, a ∈ Z) →
    A.sum ≤ (Z.drop (Z.length - A.length)).sum
  | [], A, _, _, hs => by
    cases A with
    | nil => simp
    | cons a A => exact absurd (hs a List.mem_cons_self) (by simp)
  | z :: Z, A, h, hn, hs => by
    by_cases hz : z ∈ A
    · have hp := List.perm_cons_erase hz
      have hlen : A.length = (A.erase z).length + 1 := by simpa using hp.length_eq
      have hs' : ∀ a ∈ A.erase z, a ∈ Z := fun a ha => by
        obtain ⟨h1, h2⟩ := hn.mem_erase_iff.1 ha
        exact (List.mem_cons.1 (hs a h2)).resolve_left h1
      have ih := sum_le_drop Z (A.erase z) h.of_cons (hn.erase z) hs'
      have hle := List.Nodup.length_le_of_subset (hn.erase z) hs'
      have e := hp.sum_nat
      simp only [List.sum_cons] at e
      by_cases hall : (A.erase z).length = Z.length
      · have h0 : (z :: Z).length - A.length = 0 := by simp only [List.length_cons]; omega
        rw [h0, List.drop_zero, List.sum_cons]
        rw [hall, Nat.sub_self, List.drop_zero] at ih; omega
      · -- the entry just before the last ones is at least `z`
        have hk : (z :: Z).length - A.length = (Z.length - (A.erase z).length - 1) + 1 := by
          simp only [List.length_cons]; omega
        rw [hk, List.drop_succ_cons]
        have hlt : Z.length - (A.erase z).length - 1 < Z.length := by omega
        rw [List.drop_eq_getElem_cons hlt, List.sum_cons,
          show Z.length - (A.erase z).length - 1 + 1 = Z.length - (A.erase z).length by omega]
        have := List.rel_of_pairwise_cons h (List.getElem_mem hlt)
        omega
    · have hs' : ∀ a ∈ A, a ∈ Z := fun a ha => (List.mem_cons.1 (hs a ha)).resolve_left fun e => hz (e ▸ ha)
      have hle := List.Nodup.length_le_of_subset hn hs'
      rw [show (z :: Z).length - A.length = (Z.length - A.length) + 1 by simp only [List.length_cons]; omega,
        List.drop_succ_cons]
      exact sum_le_drop Z A h.of_cons hn hs'

/-! ## Counting -/

theorem countP_lt_getElem {Y : List Nat} (h : Y.Pairwise (· < ·)) (i : Nat) (hi : i < Y.length) :
    Y.countP (· < Y[i]) ≤ i := by
  have h0 : Y.countP (· < Y[i]) = (Y.take i).countP (· < Y[i]) + (Y.drop i).countP (· < Y[i]) := by
    rw [← List.countP_append, List.take_append_drop]
  have h1 := List.countP_le_length (p := fun x => decide (x < Y[i])) (l := Y.take i)
  rw [List.length_take] at h1
  have h2 : (Y.drop i).countP (· < Y[i]) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    simp only [decide_eq_true_eq]
    have hs := h.sublist (List.drop_sublist i Y)
    rw [List.drop_eq_getElem_cons hi] at hx hs
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := List.rel_of_pairwise_cons hs hx; omega
  omega

theorem countP_gt_getElem {Z : List Nat} (h : Z.Pairwise (· < ·)) (i : Nat) (hi : i < Z.length) :
    Z.countP (Z[i] < ·) ≤ Z.length - 1 - i := by
  have h0 : Z.countP (Z[i] < ·) = (Z.take (i + 1)).countP (Z[i] < ·) + (Z.drop (i + 1)).countP (Z[i] < ·) := by
    rw [← List.countP_append, List.take_append_drop]
  have h1 : (Z.take (i + 1)).countP (Z[i] < ·) = 0 := by
    rw [List.countP_eq_zero]
    intro x hx
    simp only [decide_eq_true_eq]
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [List.length_take] at hj
    rw [List.getElem_take]
    rcases Nat.lt_or_ge j i with hji | hji
    · have := (List.pairwise_iff_getElem.1 h) j i (by omega) hi hji; omega
    · have : j = i := by omega
      subst this; omega
  have h2 := List.countP_le_length (p := fun x => decide (Z[i] < x)) (l := Z.drop (i + 1))
  rw [List.length_drop] at h2; omega

/-- If fewer than `l.length - k` entries fail `p` or fail `q`, more than `k` satisfy both. -/
theorem countP_and_ge {α} (p q : α → Bool) (l : List α) :
    l.length ≤ l.countP (fun a => p a && q a) + l.countP (fun a => !p a) + l.countP (fun a => !q a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> cases q a <;> simp <;> omega

/-! ## The family -/

/-- A family of `m` sets given by (least point, greatest point): the least points are different members of the rising list
`Y`, the greatest points are different members of the rising list `Z`. -/
structure Family (Y Z : List Nat) (F : List (Nat × Nat)) : Prop where
  sortedY : Y.Pairwise (· < ·)
  sortedZ : Z.Pairwise (· < ·)
  nodupLo : (F.map (·.1)).Nodup
  nodupHi : (F.map (·.2)).Nodup
  memLo : ∀ c ∈ F, c.1 ∈ Y
  memHi : ∀ c ∈ F, c.2 ∈ Z

variable {Y Z : List Nat} {F : List (Nat × Nat)}

theorem Family.lenY (h : Family Y Z F) : F.length ≤ Y.length := by
  have := List.Nodup.length_le_of_subset h.nodupLo (l₂ := Y) fun a ha => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha; exact h.memLo c hc
  simpa using this

theorem Family.lenZ (h : Family Y Z F) : F.length ≤ Z.length := by
  have := List.Nodup.length_le_of_subset h.nodupHi (l₂ := Z) fun a ha => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha; exact h.memHi c hc
  simpa using this

/-- Many members of the family start at `Y[i]` or later and end at `Z[k]` or earlier. -/
theorem Family.count (h : Family Y Z F) {i k : Nat} (hi : i < Y.length) (hk : k < Z.length) :
    F.length ≤ F.countP (fun c => decide (Y[i] ≤ c.1) && decide (c.2 ≤ Z[k])) + i + (Z.length - 1 - k) := by
  have h0 := countP_and_ge (fun c : Nat × Nat => decide (Y[i] ≤ c.1)) (fun c => decide (c.2 ≤ Z[k])) F
  have h1 : F.countP (fun c => !decide (Y[i] ≤ c.1)) ≤ i := by
    refine Nat.le_trans ?_ (countP_lt_getElem h.sortedY i hi)
    refine Nat.le_trans (Nat.le_of_eq ?_) (countP_le_of_nodup_subset (fun x => decide (x < Y[i])) h.nodupLo fun a ha => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha; exact h.memLo c hc)
    rw [List.countP_map]; congr 1; funext c; apply Bool.eq_iff_iff.2; simp [Function.comp]
  have h2 : F.countP (fun c => !decide (c.2 ≤ Z[k])) ≤ Z.length - 1 - k := by
    refine Nat.le_trans ?_ (countP_gt_getElem h.sortedZ k hk)
    refine Nat.le_trans (Nat.le_of_eq ?_) (countP_le_of_nodup_subset (fun x => decide (Z[k] < x)) h.nodupHi fun a ha => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha; exact h.memHi c hc)
    rw [List.countP_map]; congr 1; funext c; apply Bool.eq_iff_iff.2; simp [Function.comp]
  omega

/-- For each `i` some member starts at `y i` or later and ends at `z i` or earlier. -/
theorem Family.exists_between (h : Family Y Z F) {i : Nat} (hi : i < F.length) :
    ∃ c ∈ F, Y[i]'(Nat.lt_of_lt_of_le hi h.lenY) ≤ c.1 ∧ c.2 ≤ Z[Z.length - F.length + i]'(by have := h.lenZ; omega) := by
  have hZ := h.lenZ
  have := h.count (i := i) (k := Z.length - F.length + i) (Nat.lt_of_lt_of_le hi h.lenY) (by omega)
  obtain ⟨c, hc, hp⟩ := List.countP_pos_iff.1 (by omega :
    0 < F.countP (fun c => decide (Y[i]'(Nat.lt_of_lt_of_le hi h.lenY) ≤ c.1) &&
      decide (c.2 ≤ Z[Z.length - F.length + i]'(by omega))))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨c, hc, hp⟩

/-- For each `i` some member has span at most `z i - y i`. -/
theorem Family.exists_short (h : Family Y Z F) {i : Nat} (hi : i < F.length) :
    ∃ c ∈ F, c.2 - c.1 ≤ Z[Z.length - F.length + i]'(by have := h.lenZ; omega) -
      Y[i]'(Nat.lt_of_lt_of_le hi h.lenY) := by
  obtain ⟨c, hc, h1, h2⟩ := h.exists_between hi
  exact ⟨c, hc, by omega⟩

/-- The spans together are at most the sum of the last entries of `Z` minus the sum of the first entries of `Y`. -/
theorem Family.sum_span_le (h : Family Y Z F) (hle : ∀ c ∈ F, c.1 ≤ c.2) :
    (F.map fun c => c.2 - c.1).sum + (Y.take F.length).sum ≤ (Z.drop (Z.length - F.length)).sum := by
  have h1 := take_sum_le id Y (F.map (·.1)) (h.sortedY.imp Nat.le_of_lt) h.nodupLo fun a ha => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha; exact h.memLo c hc
  have h2 := sum_le_drop Z (F.map (·.2)) h.sortedZ h.nodupHi fun a ha => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha; exact h.memHi c hc
  simp only [List.length_map, List.map_id] at h1 h2
  have h3 : (F.map fun c => c.2 - c.1).sum + (F.map (·.1)).sum = (F.map (·.2)).sum := by
    clear h h1 h2
    induction F with
    | nil => rfl
    | cons c F ih =>
      have := ih fun c hc => hle c (List.mem_cons_of_mem _ hc)
      have := hle c List.mem_cons_self
      simp only [List.map_cons, List.sum_cons]; omega
  omega

/-- **The lookahead.** If the members of the family have span at least `s` and total span at most `b`, and
`β = ∑ (last entries of Z) - ∑ (first entries of Y)`, then `|F| s ≤ β`, `s ≤ z i - y i` for each `i`, and each member has
span at most `min b β - (|F| - 1) s`. (In the paper: `F` is `A₂, …, A_r`, `s = span A₁`, and `Y`, `Z` are the endpoints
of the sets after `A₁` that are not in `A₁`.) -/
theorem Family.lookahead (h : Family Y Z F) {s b : Nat} (hle : ∀ c ∈ F, c.1 ≤ c.2) (hs : ∀ c ∈ F, s ≤ c.2 - c.1)
    (hb : (F.map fun c => c.2 - c.1).sum ≤ b) :
    let β := (Z.drop (Z.length - F.length)).sum - (Y.take F.length).sum
    F.length * s ≤ β ∧
    (∀ i (hi : i < F.length), s ≤ Z[Z.length - F.length + i]'(by have := h.lenZ; omega) -
      Y[i]'(Nat.lt_of_lt_of_le hi h.lenY)) ∧
    ∀ c ∈ F, c.2 - c.1 + (F.length - 1) * s ≤ min b β := by
  intro β
  have h1 := h.sum_span_le hle
  have h2 := sum_ge_mul (ys := F.map fun c => c.2 - c.1) (a := s) fun y hy => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy; exact hs c hc
  rw [List.length_map] at h2
  refine ⟨by omega, fun i hi => ?_, fun c hc => ?_⟩
  · obtain ⟨c, hc, h3⟩ := h.exists_short hi
    exact Nat.le_trans (hs c hc) h3
  · have h3 := ((List.perm_cons_erase hc).map fun c => c.2 - c.1).sum_nat
    have h4 := sum_ge_mul (ys := (F.erase c).map fun c => c.2 - c.1) (a := s) fun y hy => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy; exact hs d (List.mem_of_mem_erase hd)
    rw [List.length_map, List.length_erase_of_mem hc] at h4
    simp only [List.map_cons, List.sum_cons] at h3; omega

/-! ## One member is held back

Let `H` be a member that is never chosen (in the paper, the class of the smallest size, which is the remainder at the
end), and let `s` be a lower bound for the spans of the other members, for instance the least of them. -/

/-- `s ≤ z (i + 1) - y i`: two members start at `y i` or later and end at `z (i + 1)` or earlier. -/
theorem Family.held_shift (h : Family Y Z F) {H : Nat × Nat} {s i : Nat} (hs : ∀ c ∈ F, c ≠ H → s ≤ c.2 - c.1)
    (hi : i + 1 < F.length) :
    s ≤ Z[Z.length - F.length + (i + 1)]'(by have := h.lenZ; omega) - Y[i]'(by have := h.lenY; omega) := by
  have hZ := h.lenZ
  have hY := h.lenY
  have h1 := h.count (i := i) (k := Z.length - F.length + (i + 1)) (by omega) (by omega)
  have hn : F.Nodup := nodup_of_map (·.1) h.nodupLo
  have h2 : 2 ≤ (F.filter fun c => decide (Y[i]'(by omega) ≤ c.1) &&
      decide (c.2 ≤ Z[Z.length - F.length + (i + 1)]'(by omega))).length := by
    rw [← List.countP_eq_length_filter]; omega
  -- one of two different members is not `H`
  have h3 : ∃ c ∈ F.filter (fun c => decide (Y[i]'(by omega) ≤ c.1) &&
      decide (c.2 ≤ Z[Z.length - F.length + (i + 1)]'(by omega))), c ≠ H := by
    have hn' := hn.sublist (List.filter_sublist (l := F) (p := fun c => decide (Y[i]'(by omega) ≤ c.1) &&
      decide (c.2 ≤ Z[Z.length - F.length + (i + 1)]'(by omega))))
    generalize F.filter _ = G at h2 hn'
    match G, h2, hn' with
    | a :: b :: G, _, hn' =>
      by_cases ha : a = H
      · refine ⟨b, by simp, fun hb => ?_⟩
        rw [List.nodup_cons] at hn'; exact hn'.1 (by rw [ha, ← hb]; simp)
      · exact ⟨a, by simp, ha⟩
  obtain ⟨c, hc, hcH⟩ := h3
  obtain ⟨hcF, hp⟩ := List.mem_filter.1 hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  have := hs c hcF hcH; omega

/-- If `H` has span at least `g` and `z p - y q < g`, then `s ≤ max (z p - y p) (z q - y q)`. (The condition `p < q` of the
paper is not needed.) -/
theorem Family.held_pair (h : Family Y Z F) {H : Nat × Nat} {s g p q : Nat} (hs : ∀ c ∈ F, c ≠ H → s ≤ c.2 - c.1)
    (hg : g ≤ H.2 - H.1) (hp : p < F.length) (hq : q < F.length)
    (hpq : Z[Z.length - F.length + p]'(by have := h.lenZ; omega) - Y[q]'(by have := h.lenY; omega) < g) :
    s ≤ max (Z[Z.length - F.length + p]'(by have := h.lenZ; omega) - Y[p]'(by have := h.lenY; omega))
      (Z[Z.length - F.length + q]'(by have := h.lenZ; omega) - Y[q]'(by have := h.lenY; omega)) := by
  obtain ⟨c, hc, c1, c2⟩ := h.exists_between hp
  obtain ⟨d, hd, d1, d2⟩ := h.exists_between hq
  by_cases hcH : c = H
  · by_cases hdH : d = H
    · subst hcH; subst hdH; omega
    · have := hs d hd hdH; omega
  · have := hs c hc hcH; omega

/-! ## The endpoint filter -/

/-- The points that are the least point of a member of `Q`, in rising order. (`key = (·.1)`; with `(·.2)` the greatest
points.) -/
def ends (N : Nat) (key : Nat × Nat → Nat) (Q : List (Nat × Nat)) : List Nat :=
  (List.range N).filter fun u => Q.any fun c => key c == u

/-- The least span of a member of `Q` whose endpoint is `u`. -/
def leastSpan (key : Nat × Nat → Nat) (Q : List (Nat × Nat)) (u : Nat) : Nat :=
  ((Q.filter fun c => key c == u).map fun c => c.2 - c.1).min?.getD 0

/-- The sum of the `r` smallest of these spans: `λ_r` for `key = (·.1)`, `λ⁺_r` for `key = (·.2)`. -/
def lam (N : Nat) (key : Nat × Nat → Nat) (r : Nat) (Q : List (Nat × Nat)) : Nat :=
  ((((ends N key Q).mergeSort fun a b => leastSpan key Q a ≤ leastSpan key Q b).take r).map (leastSpan key Q)).sum

theorem mem_ends {N : Nat} {key : Nat × Nat → Nat} {Q : List (Nat × Nat)} {u : Nat} :
    u ∈ ends N key Q ↔ u < N ∧ ∃ c ∈ Q, key c = u := by
  simp [ends]

theorem leastSpan_le {key : Nat × Nat → Nat} {Q : List (Nat × Nat)} {c : Nat × Nat} (hc : c ∈ Q) :
    leastSpan key Q (key c) ≤ c.2 - c.1 := by
  have hm : c.2 - c.1 ∈ (Q.filter fun d => key d == key c).map fun c => c.2 - c.1 :=
    List.mem_map_of_mem (f := fun c : Nat × Nat => c.2 - c.1) (List.mem_filter.2 ⟨hc, by simp⟩)
  unfold leastSpan
  cases h : ((Q.filter fun d => key d == key c).map fun c => c.2 - c.1).min? with
  | none => rw [List.min?_eq_none_iff] at h; rw [h] at hm; simp at hm
  | some m => exact (List.min?_eq_some_iff.1 h).2 _ hm

/-- Members of `Q` with different endpoints have total span at least `lam`. -/
theorem lam_le {N : Nat} {key : Nat × Nat → Nat} {Q G : List (Nat × Nat)} (hG : ∀ c ∈ G, c ∈ Q)
    (hN : ∀ c ∈ Q, key c < N) (hn : (G.map key).Nodup) :
    lam N key G.length Q ≤ (G.map fun c => c.2 - c.1).sum := by
  have hsort : ((ends N key Q).mergeSort fun a b => decide (leastSpan key Q a ≤ leastSpan key Q b)).Pairwise
      fun a b => leastSpan key Q a ≤ leastSpan key Q b := by
    have := List.pairwise_mergeSort (le := fun a b => decide (leastSpan key Q a ≤ leastSpan key Q b))
      (by intro a b c; simp only [decide_eq_true_eq]; omega) (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (ends N key Q)
    exact this.imp (by simp)
  have h1 := take_sum_le (leastSpan key Q) _ (G.map key) hsort hn fun a ha => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_mergeSort, mem_ends]; exact ⟨hN c (hG c hc), c, hG c hc, rfl⟩
  rw [List.length_map, List.map_map] at h1
  exact Nat.le_trans h1 (sum_map_le fun c hc => leastSpan_le (hG c hc))

/-- `F` is a family of pairwise disjoint members of `Q`: `sets` are the sets, `F` their pairs of endpoints. -/
theorem family_of_disjoint {N : Nat} {Q F : List (Nat × Nat)} {S : Nat × Nat → Nat} (hF : ∀ c ∈ F, c ∈ Q)
    (hN : ∀ c ∈ Q, c.1 < N ∧ c.2 < N) (hlo : ∀ c ∈ F, (S c).testBit c.1 = true)
    (hhi : ∀ c ∈ F, (S c).testBit c.2 = true) (hd : F.Pairwise fun c d => S c &&& S d = 0) :
    Family (ends N (·.1) Q) (ends N (·.2) Q) F where
  sortedY := List.pairwise_lt_range.sublist List.filter_sublist
  sortedZ := List.pairwise_lt_range.sublist List.filter_sublist
  nodupLo := by
    rw [List.Nodup, List.pairwise_map]
    exact hd.imp_of_mem fun {c d} hc hd' h e => disj_iff.1 h c.1 ⟨hlo c hc, by rw [e]; exact hlo d hd'⟩
  nodupHi := by
    rw [List.Nodup, List.pairwise_map]
    exact hd.imp_of_mem fun {c d} hc hd' h e => disj_iff.1 h c.2 ⟨hhi c hc, by rw [e]; exact hhi d hd'⟩
  memLo := fun c hc => mem_ends.2 ⟨(hN c (hF c hc)).1, c, hF c hc, rfl⟩
  memHi := fun c hc => mem_ends.2 ⟨(hN c (hF c hc)).2, c, hF c hc, rfl⟩

/-- **The endpoint filter.** Let `F` be `r ≥ 1` pairwise disjoint members of `Q` with total span at most `b`, and let `Y`,
`Z` be the least and the greatest points of the members of `Q`. Put `β = ∑ (last r of Z) - ∑ (first r of Y)` and
`b* = min b β`.
(a) `λ_r` and `λ⁺_r` are at most `b*`.
(b) For each `i < r` some member of `F` has span at most `z i - y i`.
(c) Every `C ∈ F` has span at most `b* - max λ_{r-1} λ⁺_{r-1}`, and at least `r - 1` points of `Y`, and of `Z`, are not
in `C`. -/
theorem endpoint_filter {N b : Nat} {Q F : List (Nat × Nat)} {S : Nat × Nat → Nat} (hF : ∀ c ∈ F, c ∈ Q)
    (hN : ∀ c ∈ Q, c.1 < N ∧ c.2 < N) (hle : ∀ c ∈ F, c.1 ≤ c.2) (hlo : ∀ c ∈ F, (S c).testBit c.1 = true)
    (hhi : ∀ c ∈ F, (S c).testBit c.2 = true) (hd : F.Pairwise fun c d => S c &&& S d = 0)
    (hb : (F.map fun c => c.2 - c.1).sum ≤ b) :
    let Y := ends N (·.1) Q
    let Z := ends N (·.2) Q
    let b' := min b ((Z.drop (Z.length - F.length)).sum - (Y.take F.length).sum)
    (lam N (·.1) F.length Q ≤ b' ∧ lam N (·.2) F.length Q ≤ b') ∧
    (∀ i, i < F.length → ∃ c ∈ F, ∃ (h1 : i < Y.length) (h2 : Z.length - F.length + i < Z.length),
      c.2 - c.1 ≤ Z[Z.length - F.length + i] - Y[i]) ∧
    (∀ C ∈ F, C.2 - C.1 + max (lam N (·.1) (F.length - 1) Q) (lam N (·.2) (F.length - 1) Q) ≤ b' ∧
      F.length - 1 ≤ (Y.filter fun u => !(S C).testBit u).length ∧
      F.length - 1 ≤ (Z.filter fun u => !(S C).testBit u).length) := by
  intro Y Z b'
  have fam : Family Y Z F := family_of_disjoint hF hN hlo hhi hd
  have hsum : (F.map fun c => c.2 - c.1).sum ≤ b' := by have := fam.sum_span_le hle; omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact Nat.le_trans (lam_le hF (fun c hc => (hN c hc).1) fam.nodupLo) hsum
  · exact Nat.le_trans (lam_le hF (fun c hc => (hN c hc).2) fam.nodupHi) hsum
  · intro i hi
    obtain ⟨c, hc, h⟩ := fam.exists_short hi
    exact ⟨c, hc, _, _, h⟩
  · intro C hC
    have hp := List.perm_cons_erase hC
    have hlen : (F.erase C).length = F.length - 1 := List.length_erase_of_mem hC
    have hsub : ∀ c ∈ F.erase C, c ∈ F := fun c h => List.mem_of_mem_erase h
    have hsum' := (hp.map fun c => c.2 - c.1).sum_nat
    simp only [List.map_cons, List.sum_cons] at hsum'
    have n1 := (List.erase_sublist (a := C) (l := F)).map (·.1) |>.nodup fam.nodupLo
    have n2 := (List.erase_sublist (a := C) (l := F)).map (·.2) |>.nodup fam.nodupHi
    have l1 : lam N (·.1) (F.length - 1) Q ≤ ((F.erase C).map fun c => c.2 - c.1).sum := by
      rw [← hlen]; exact lam_le (fun c h => hF c (hsub c h)) (fun c hc => (hN c hc).1) n1
    have l2 : lam N (·.2) (F.length - 1) Q ≤ ((F.erase C).map fun c => c.2 - c.1).sum := by
      rw [← hlen]; exact lam_le (fun c h => hF c (hsub c h)) (fun c hc => (hN c hc).2) n2
    have hdis : ∀ c ∈ F.erase C, S C &&& S c = 0 := by
      have := (hp.pairwise_iff (R := fun c d => S c &&& S d = 0) fun h => by rw [Nat.and_comm]; exact h).1 hd
      exact (List.pairwise_cons.1 this).1
    refine ⟨Nat.le_trans (Nat.add_le_add_left (Nat.max_le.2 ⟨l1, l2⟩) _) (hsum' ▸ hsum), ?_, ?_⟩
    · have := List.Nodup.length_le_of_subset n1 (l₂ := Y.filter fun u => !(S C).testBit u) fun a ha => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
        refine List.mem_filter.2 ⟨fam.memLo c (hsub c hc), ?_⟩
        cases h : (S C).testBit c.1
        · rfl
        · exact absurd ⟨h, hlo c (hsub c hc)⟩ (disj_iff.1 (hdis c hc) c.1)
      rwa [List.length_map, hlen] at this
    · have := List.Nodup.length_le_of_subset n2 (l₂ := Z.filter fun u => !(S C).testBit u) fun a ha => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
        refine List.mem_filter.2 ⟨fam.memHi c (hsub c hc), ?_⟩
        cases h : (S C).testBit c.2
        · rfl
        · exact absurd ⟨h, hhi c (hsub c hc)⟩ (disj_iff.1 (hdis c hc) c.2)
      rwa [List.length_map, hlen] at this

/-! ## The filter for sets -/

/-- Least point (0 for the empty set). -/
def loP (N S : Nat) : Nat := (pts N S).headD 0

/-- Greatest point (0 for the empty set). -/
def hiP (N S : Nat) : Nat := (pts N S).getLastD 0

def spanP (N S : Nat) : Nat := hiP N S - loP N S

theorem loP_mem {S : Nat} (h : 0 < size N S) : loP N S ∈ pts N S := by
  obtain ⟨i, hi, hS⟩ := size_pos_testBit h
  have : i ∈ pts N S := mem_pts.2 ⟨hi, hS⟩
  unfold loP
  cases e : pts N S with
  | nil => rw [e] at this; simp at this
  | cons a l => simp

theorem hiP_mem {S : Nat} (h : 0 < size N S) : hiP N S ∈ pts N S := by
  obtain ⟨i, hi, hS⟩ := size_pos_testBit h
  have : i ∈ pts N S := mem_pts.2 ⟨hi, hS⟩
  have hne : pts N S ≠ [] := by intro e; rw [e] at this; simp at this
  rw [hiP, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  exact List.getLast_mem hne

theorem loP_le {S i : Nat} (h : i ∈ pts N S) : loP N S ≤ i := by
  have hs := pts_sorted N S
  unfold loP
  cases e : pts N S with
  | nil => simp
  | cons a l =>
    rw [e] at h hs
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · exact Nat.le_of_lt (List.rel_of_pairwise_cons hs h)

/-- (Least point, greatest point). -/
def endsOf (N S : Nat) : Nat × Nat := (loP N S, hiP N S)

/-- **The endpoint filter for sets.** Let `F` be `r` pairwise disjoint nonempty members of `Q` with total span at most `b`,
let `Y` and `Z` be the rising lists of the least and of the greatest points of the members of `Q`, and put
`b* = min b (∑ (last r of Z) - ∑ (first r of Y))`. Then (a), (b), (c) of `endpoint_filter` hold. -/
theorem endpoint_filter_sets {N b : Nat} {Q F : List Nat} (hF : ∀ C ∈ F, C ∈ Q) (hQ : ∀ C ∈ Q, 0 < size N C)
    (hd : F.Pairwise fun C D => C &&& D = 0) (hb : (F.map (spanP N)).sum ≤ b) :
    let E := Q.map (endsOf N)
    let Y := ends N (·.1) E
    let Z := ends N (·.2) E
    let b' := min b ((Z.drop (Z.length - F.length)).sum - (Y.take F.length).sum)
    (lam N (·.1) F.length E ≤ b' ∧ lam N (·.2) F.length E ≤ b') ∧
    (∀ i, i < F.length → ∃ C ∈ F, ∃ (h1 : i < Y.length) (h2 : Z.length - F.length + i < Z.length),
      spanP N C ≤ Z[Z.length - F.length + i] - Y[i]) ∧
    (∀ C ∈ F, spanP N C + max (lam N (·.1) (F.length - 1) E) (lam N (·.2) (F.length - 1) E) ≤ b' ∧
      F.length - 1 ≤ (Y.filter fun u => !C.testBit u).length ∧
      F.length - 1 ≤ (Z.filter fun u => !C.testBit u).length) := by
  have hlo : ∀ C ∈ Q, loP N C < N ∧ C.testBit (loP N C) = true := fun C h => mem_pts.1 (loP_mem (hQ C h))
  have hhi : ∀ C ∈ Q, hiP N C < N ∧ C.testBit (hiP N C) = true := fun C h => mem_pts.1 (hiP_mem (hQ C h))
  -- the set with given endpoints; it is unique in `F`
  let S : Nat × Nat → Nat := fun p => (F.find? fun C => endsOf N C == p).getD 0
  have hS : ∀ C ∈ F, S (endsOf N C) = C := fun C hC => by
    cases h : F.find? fun D => endsOf N D == endsOf N C with
    | none => exact absurd (List.find?_eq_none.1 h C hC) (by simp)
    | some D =>
      have hD := List.mem_of_find?_eq_some h
      have he : loP N D = loP N C := by
        have := List.find?_some h
        simp only [beq_iff_eq, endsOf, Prod.mk.injEq] at this; exact this.1
      simp only [S, h, Option.getD_some]
      by_cases e : D = C
      · exact e
      · have h1 := ((List.perm_cons_erase hD).pairwise_iff fun h => disj_symm' h).1 hd
        have := (List.pairwise_cons.1 h1).1 C ((List.mem_erase_of_ne fun h => e h.symm).2 hC)
        exact absurd ⟨(hlo D (hF D hD)).2, by rw [he]; exact (hlo C (hF C hC)).2⟩ (disj_iff.1 this (loP N D))
  have key := endpoint_filter (N := N) (b := b) (Q := Q.map (endsOf N)) (F := F.map (endsOf N)) (S := S)
    (fun p hp => by obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hp; exact List.mem_map_of_mem (hF C hC))
    (fun p hp => by obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hp; exact ⟨(hlo C hC).1, (hhi C hC).1⟩)
    (fun p hp => by obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hp; exact loP_le (hiP_mem (hQ C (hF C hC))))
    (fun p hp => by obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hp; rw [hS C hC]; exact (hlo C (hF C hC)).2)
    (fun p hp => by obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hp; rw [hS C hC]; exact (hhi C (hF C hC)).2)
    (by rw [List.pairwise_map]; exact hd.imp_of_mem fun {C D} hC hD h => by rw [hS C hC, hS D hD]; exact h)
    (by rw [List.map_map]; exact hb)
  rw [List.length_map] at key
  refine ⟨key.1, fun i hi => ?_, fun C hC => ?_⟩
  · obtain ⟨p, hp, h⟩ := key.2.1 i hi
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hp
    exact ⟨C, hC, h⟩
  · have := key.2.2 _ (List.mem_map_of_mem hC)
    rw [hS C hC] at this; exact this

end Stats.SidonRamsey
