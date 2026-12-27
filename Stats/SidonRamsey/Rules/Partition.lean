import Stats.SidonRamsey.Leaf

/-!
# Weighted sums over masks and partitions of a mask

`wsum N w S` is the sum of the weights `w i` over the points `i < N` of the mask `S`; `size N S` is the number of
these points. Unlike `card`, the bound `N` is a parameter, so the results apply to `[n]` for every `n`.
-/

namespace Stats.SidonRamsey

/-- Total weight of the points of `S` below `N`. -/
def wsum (N : Nat) (w : Nat → Nat) (S : Nat) : Nat := sumBelow N fun i => if S.testBit i then w i else 0

/-- Number of points of `S` below `N`. -/
def size (N S : Nat) : Nat := wsum N (fun _ => 1) S

theorem wsum_zero (N : Nat) (w : Nat → Nat) : wsum N w 0 = 0 := by
  simp [wsum, sumBelow_zero]

theorem wsum_or {N : Nat} {w : Nat → Nat} {a b : Nat} (h : a &&& b = 0) :
    wsum N w (a ||| b) = wsum N w a + wsum N w b := by
  rw [disj_iff] at h
  simp only [wsum, ← sumBelow_add]
  congr 1; funext i
  have := h i
  rw [Nat.testBit_or]
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem wsum_mono {N : Nat} {w : Nat → Nat} {a b : Nat} (h : ∀ i, a.testBit i = true → b.testBit i = true) :
    wsum N w a ≤ wsum N w b := by
  apply sumBelow_mono; intro i _
  cases ha : a.testBit i
  · simp
  · simp [h i ha]

theorem size_pos_testBit {N S : Nat} (h : 0 < size N S) : ∃ i, i < N ∧ S.testBit i = true := by
  unfold size wsum at h
  induction N with
  | zero => simp [sumBelow] at h
  | succ N ih =>
    simp only [sumBelow] at h
    cases hN : S.testBit N
    · simp only [hN, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i, hi, hS⟩ := ih (by omega); exact ⟨i, by omega, hS⟩
    · exact ⟨N, by omega, hN⟩

/-- `cs` is a list of pairwise disjoint sets with union `U`. -/
def IsPart (U : Nat) (cs : List Nat) : Prop := cs.Pairwise (fun a b => a &&& b = 0) ∧ unionOf cs = U

theorem IsPart.subset {U : Nat} {cs : List Nat} (h : IsPart U cs) {X : Nat} (hX : X ∈ cs) :
    ∀ i, X.testBit i = true → U.testBit i = true := fun i hi => by
  rw [← h.2]; exact (testBit_unionOf cs i).2 ⟨X, hX, hi⟩

theorem IsPart.perm {U : Nat} {cs ds : List Nat} (h : IsPart U cs) (hp : cs.Perm ds) : IsPart U ds := by
  refine ⟨(hp.pairwise_iff (fun h => disj_symm' h)).1 h.1, ?_⟩
  rw [← h.2]; apply eq_of_testBit; intro i; apply Bool.eq_iff_iff.2
  simp only [testBit_unionOf, hp.mem_iff]

/-- Taking one class out of a partition. -/
theorem IsPart.tail {U X : Nat} {cs : List Nat} (h : IsPart U (X :: cs)) : IsPart (sdiff U X) cs := by
  obtain ⟨hd, hu⟩ := h
  rw [List.pairwise_cons] at hd
  refine ⟨hd.2, ?_⟩
  apply eq_of_testBit; intro i
  have e := congrArg (fun y => y.testBit i) hu
  simp only [unionOf, List.foldr_cons, Nat.testBit_or] at e
  rw [testBit_sdiff, ← e]
  change (unionOf cs).testBit i = ((X.testBit i || (unionOf cs).testBit i) && !X.testBit i)
  cases hX : X.testBit i
  · simp
  · cases hc : (unionOf cs).testBit i
    · simp
    · obtain ⟨c, hc', hci⟩ := (testBit_unionOf cs i).1 hc
      exact absurd ⟨hX, hci⟩ (disj_iff.1 (hd.1 c hc') i)

/-- The weight of a set is the sum of the weights of the classes of a partition. -/
theorem IsPart.wsum_eq {N : Nat} {w : Nat → Nat} {U : Nat} {cs : List Nat} (h : IsPart U cs) :
    wsum N w U = (cs.map (wsum N w)).sum := by
  obtain ⟨hd, hu⟩ := h
  subst hu
  induction cs with
  | nil => simp [unionOf, wsum_zero]
  | cons c l ih =>
    rw [List.pairwise_cons] at hd
    simp only [unionOf, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [wsum_or, ih hd.2]
    rw [disj_iff]; intro i ⟨h1, h2⟩
    obtain ⟨d, hd', hdi⟩ := (testBit_unionOf l i).1 h2
    exact disj_iff.1 (hd.1 d hd') i ⟨h1, hdi⟩

/-- Two different places of a partition hold different sets, if the sets have points. -/
theorem IsPart.ne_of_size {N U X Y : Nat} {cs : List Nat} (h : IsPart U (X :: cs)) (hY : Y ∈ cs)
    (hs : 0 < size N X) : Y ≠ X := by
  rintro rfl
  obtain ⟨i, _, hi⟩ := size_pos_testBit hs
  exact disj_iff.1 ((List.pairwise_cons.1 h.1).1 Y hY) i ⟨hi, hi⟩

/-- `a` is a subset of `b`. -/
def subB (a b : Nat) : Bool := a &&& b == a

theorem subB_iff {a b : Nat} : subB a b = true ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  simp only [subB, beq_iff_eq]
  constructor
  · intro h i hi; have := congrArg (fun y => y.testBit i) h; simp [Nat.testBit_and, hi] at this; exact this
  · intro h; apply eq_of_testBit; intro i; rw [Nat.testBit_and]
    cases ha : a.testBit i
    · simp
    · simp [h i ha]

theorem or_sdiff {a b : Nat} (h : ∀ i, b.testBit i = true → a.testBit i = true) : b ||| sdiff a b = a := by
  apply eq_of_testBit; intro i
  rw [Nat.testBit_or, testBit_sdiff]
  have := h i
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem disj_sdiff (a b : Nat) : b &&& sdiff a b = 0 := by
  rw [disj_iff]; intro i ⟨h1, h2⟩; rw [testBit_sdiff, h1] at h2; simp at h2

/-- A list with prescribed images up to order can be put in that order. -/
theorem exists_perm_map_eq {α β : Type} [DecidableEq β] (f : α → β) (m : List β) : ∀ l : List α,
    (l.map f).Perm m → ∃ l' : List α, l'.Perm l ∧ l'.map f = m := by
  induction m with
  | nil => intro l h; have := h.length_eq; simp at this; subst this; exact ⟨[], List.Perm.refl _, rfl⟩
  | cons b m ih =>
    intro l h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (h.mem_iff.2 List.mem_cons_self)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    have e : ((l₁ ++ a :: l₂).map f).Perm (f a :: (l₁ ++ l₂).map f) := List.Perm.map f List.perm_middle
    obtain ⟨l', hp, he⟩ := ih _ (e.symm.trans h).cons_inv
    exact ⟨a :: l', (hp.cons a).trans List.perm_middle.symm, by simp [he]⟩

end Stats.SidonRamsey
