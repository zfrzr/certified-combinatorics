import Stats.SidonRamsey.Check

/-!
# Arithmetic lemmas: layer-cake sums and the greedy gap bound
-/

namespace Stats.SidonRamsey

theorem sumBelow_mono {B : Nat} {g h : Nat → Nat} (H : ∀ t, t < B → g t ≤ h t) :
    sumBelow B g ≤ sumBelow B h := by
  induction B with
  | zero => simp [sumBelow]
  | succ B ih =>
    simp only [sumBelow]
    have := ih (fun t ht => H t (by omega)); have := H B (by omega); omega

theorem sumBelow_add (B : Nat) (g h : Nat → Nat) :
    sumBelow B (fun t => g t + h t) = sumBelow B g + sumBelow B h := by
  induction B with
  | zero => simp [sumBelow]
  | succ B ih => simp only [sumBelow, ih]; omega

theorem sumBelow_zero (B : Nat) : sumBelow B (fun _ => 0) = 0 := by
  induction B with
  | zero => rfl
  | succ B ih => simp [sumBelow, ih]

/-- `min y B = ∑_{t < B} [t < y]`. -/
theorem sumBelow_ind (B y : Nat) : sumBelow B (fun t => if t < y then 1 else 0) = min y B := by
  induction B with
  | zero => simp [sumBelow]
  | succ B ih => simp only [sumBelow, ih]; split <;> omega

/-- `∑_{z ∈ zs} min (f z) B = ∑_{t < B} #{z ∈ zs : t < f z}`. -/
theorem sum_min_eq {α} (B : Nat) (f : α → Nat) (zs : List α) :
    (zs.map fun z => min (f z) B).sum = sumBelow B (fun t => zs.countP fun z => t < f z) := by
  induction zs with
  | nil => simp [sumBelow_zero]
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    rw [← sumBelow_ind B (f z), ← sumBelow_add]
    congr 1; funext t; by_cases h : t < f z <;> simp [h]; omega

theorem countP_le_of_nodup_subset {α} [DecidableEq α] (p : α → Bool) {zs ws : List α}
    (hn : zs.Nodup) (hs : zs ⊆ ws) : zs.countP p ≤ ws.countP p := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset (List.Nodup.sublist (List.filter_sublist) hn)
  intro a ha; rw [List.mem_filter] at ha ⊢; exact ⟨hs ha.1, ha.2⟩

theorem sum_map_le {α} {f g : α → Nat} {zs : List α} (H : ∀ z ∈ zs, f z ≤ g z) :
    (zs.map f).sum ≤ (zs.map g).sum := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := H z (by simp); have := ih (fun y hy => H y (by simp [hy])); omega

theorem countP_lt_add_le {α} (f : α → Nat) (t : Nat) (zs : List α) :
    zs.countP (fun z => t < f z) + zs.countP (fun z => f z ≤ t) = zs.length := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.countP_cons, List.length_cons]
    by_cases h : t < f z
    · have : ¬ f z ≤ t := by omega
      simp [h, this]; omega
    · have : f z ≤ t := by omega
      simp [h, this]; omega

/-- Layer cake, lower bound: `r` distinct elements of `ws` have `f`-sum at least `lowSum`. -/
theorem lowSum_le {α} [DecidableEq α] (B r : Nat) (f : α → Nat) {zs ws : List α}
    (hn : zs.Nodup) (hs : zs ⊆ ws) (hl : zs.length = r) :
    lowSum B r f ws ≤ (zs.map f).sum := by
  have h1 : (zs.map fun z => min (f z) B).sum ≤ (zs.map f).sum :=
    sum_map_le (fun z _ => Nat.min_le_left _ _)
  rw [sum_min_eq] at h1
  refine Nat.le_trans (sumBelow_mono fun t _ => ?_) h1
  have e := countP_lt_add_le f t zs
  have c := countP_le_of_nodup_subset (fun z => decide (f z ≤ t)) hn hs
  subst hl; omega

/-- Layer cake, upper bound: `r` distinct elements of `ws` with values `≤ B` have `f`-sum at most
`topSum`. -/
theorem le_topSum {α} [DecidableEq α] (B r : Nat) (f : α → Nat) {zs ws : List α}
    (hn : zs.Nodup) (hs : zs ⊆ ws) (hl : zs.length = r) (hB : ∀ z ∈ zs, f z ≤ B) :
    (zs.map f).sum ≤ topSum B r f ws := by
  have h1 : (zs.map f).sum = (zs.map fun z => min (f z) B).sum := by
    congr 1; apply List.map_congr_left; intro z hz; have := hB z hz; omega
  rw [h1, sum_min_eq]
  refine sumBelow_mono fun t _ => ?_
  have e := countP_lt_add_le f t zs
  have c := countP_le_of_nodup_subset (fun z => decide (t < f z)) hn hs
  subst hl; omega

/-! ## The greedy bound `gl` -/

theorem gl_zero (good : Nat → Bool) (f a : Nat) : gl good f a 0 = 0 := by
  cases f <;> simp [gl]

/-- One more number costs at least `a`. -/
theorem gl_succ_ge (good : Nat → Bool) (f : Nat) : ∀ a t, gl good f a t + a ≤ gl good f a (t + 1) := by
  induction f with
  | zero => intro a t; simp [gl, Nat.succ_mul]
  | succ f ih =>
    intro a t
    cases t with
    | zero =>
      simp only [gl, gl_zero]
      split
      · omega
      · have := ih (a + 1) 0; rw [gl_zero] at this; omega
    | succ t =>
      simp only [gl]
      split
      · have := ih (a + 1) t; omega
      · have := ih (a + 1) (t + 1); omega

theorem sum_ge_mul {ys : List Nat} {a : Nat} (h : ∀ y ∈ ys, a ≤ y) : ys.length * a ≤ ys.sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    have := h y (by simp); have := ih (fun z hz => h z (by simp [hz])); omega

theorem sum_erase_of_mem {ys : List Nat} {a : Nat} (h : a ∈ ys) : (ys.erase a).sum + a = ys.sum := by
  induction ys with
  | nil => simp at h
  | cons y ys ih =>
    by_cases hy : y = a
    · subst hy; simp; omega
    · have h' : a ∈ ys := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hy
        · exact h
      simp [hy]; have := ih h'; omega

/-- `t` distinct `good` numbers, all `≥ a`, sum to at least `gl good f a t`. -/
theorem gl_le_sum (good : Nat → Bool) (f : Nat) :
    ∀ (a : Nat) (ys : List Nat), ys.Nodup → (∀ y ∈ ys, good y = true ∧ a ≤ y) →
      gl good f a ys.length ≤ ys.sum := by
  induction f with
  | zero => intro a ys _ h; simp only [gl]; exact sum_ge_mul fun y hy => (h y hy).2
  | succ f ih =>
    intro a ys hn h
    cases hl : ys.length with
    | zero => simp [gl]
    | succ t =>
      simp only [gl]
      by_cases ha : a ∈ ys
      · have hg : good a = true := (h a ha).1
        simp only [hg, ↓reduceIte]
        have hn' := hn.erase a
        have hl' : (ys.erase a).length = t := by rw [List.length_erase_of_mem ha]; omega
        have := ih (a + 1) (ys.erase a) hn' (by
          intro y hy
          have hya : y ≠ a := fun e => (hn.not_mem_erase) (e ▸ hy)
          have := h y (List.mem_of_mem_erase hy); exact ⟨this.1, by omega⟩)
        rw [hl'] at this; have := sum_erase_of_mem ha; omega
      · have h' : ∀ y ∈ ys, good y = true ∧ a + 1 ≤ y := by
          intro y hy; have := h y hy
          have : y ≠ a := fun e => ha (e ▸ hy)
          exact ⟨(h y hy).1, by omega⟩
        have := ih (a + 1) ys hn h'; rw [hl] at this
        split
        · have := gl_succ_ge good f (a + 1) t; omega
        · exact this

end Stats.SidonRamsey
