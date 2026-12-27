import Stats.SidonRamsey.Arith

/-!
# Bit-mask lemmas
-/

namespace Stats.SidonRamsey

/-- All points of `S` are below `W`. -/
def Bnd (S : Nat) : Prop := ∀ i, W ≤ i → S.testBit i = false

theorem bit_eq (x : Nat) : bit x = 2 ^ x := by simp [bit, Nat.shiftLeft_eq]

@[simp] theorem testBit_bit (x i : Nat) : (bit x).testBit i = decide (x = i) := by
  rw [bit_eq, Nat.testBit_two_pow]

@[simp] theorem testBit_sdiff (a b i : Nat) : (sdiff a b).testBit i = (a.testBit i && !b.testBit i) := by
  simp only [sdiff, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem testBit_ofList (l : List Nat) (i : Nat) : (ofList l).testBit i = decide (i ∈ l) := by
  induction l with
  | nil => simp [ofList]
  | cons x l ih =>
    simp only [ofList, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, testBit_bit, ih]
    by_cases h : x = i
    · subst h; simp
    · simp [h, Ne.symm h]

theorem mem_elems {S x : Nat} : x ∈ elems S ↔ x < W ∧ S.testBit x = true := by
  simp [elems, List.mem_filter, List.mem_range]

theorem elems_sorted (S : Nat) : (elems S).Pairwise (· < ·) :=
  List.Pairwise.sublist List.filter_sublist (List.pairwise_lt_range)

theorem elems_nodup (S : Nat) : (elems S).Nodup :=
  (elems_sorted S).imp Nat.ne_of_lt

theorem eq_of_testBit {a b : Nat} (h : ∀ i, a.testBit i = b.testBit i) : a = b := Nat.eq_of_testBit_eq h

theorem disj_iff {a b : Nat} : a &&& b = 0 ↔ ∀ i, ¬ (a.testBit i = true ∧ b.testBit i = true) := by
  constructor
  · intro h i ⟨ha, hb⟩
    have := congrArg (fun x => x.testBit i) h
    simp [Nat.testBit_and, ha, hb] at this
  · intro h; apply eq_of_testBit; intro i
    simp only [Nat.testBit_and, Nat.zero_testBit]
    have := h i; cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

theorem disj_eq_true {a b : Nat} : disj a b = true ↔ a &&& b = 0 := by simp [disj]

theorem bnd_of_lt {S : Nat} (h : S < 2 ^ W) : Bnd S := fun _ hi =>
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))

theorem bnd_or {a b : Nat} (ha : Bnd a) (hb : Bnd b) : Bnd (a ||| b) := by
  intro i hi; simp [Nat.testBit_or, ha i hi, hb i hi]

theorem bnd_sdiff {a b : Nat} (ha : Bnd a) : Bnd (sdiff a b) := by
  intro i hi; simp [ha i hi]

theorem bnd_bit {x : Nat} (h : x < W) : Bnd (bit x) := by
  intro i hi; simp; omega

/-- Membership of the elements list. -/
theorem testBit_iff_mem_elems {S : Nat} (hS : Bnd S) (x : Nat) : S.testBit x = true ↔ x ∈ elems S := by
  rw [mem_elems]; constructor
  · intro h; refine ⟨?_, h⟩
    rcases Nat.lt_or_ge x W with hx | hx
    · exact hx
    · rw [hS x hx] at h; exact absurd h (by decide)
  · exact fun h => h.2

theorem card_eq_countP (S : Nat) : card S = (List.range W).countP S.testBit := by
  simp [card, elems, List.countP_eq_length_filter]

/-- Cardinality of a disjoint union. -/
theorem card_or_of_disj {a b : Nat} (h : a &&& b = 0) : card (a ||| b) = card a + card b := by
  simp only [card_eq_countP]
  rw [disj_iff] at h
  induction (List.range W) with
  | nil => simp
  | cons i l ih =>
    simp only [List.countP_cons, Nat.testBit_or]
    have := h i
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all <;> omega

theorem card_le_of_subset {a b : Nat} (h : ∀ i, a.testBit i = true → b.testBit i = true) :
    card a ≤ card b := by
  simp only [card_eq_countP]
  exact List.countP_mono_left (fun i _ hi => h i hi)

theorem card_zero : card 0 = 0 := by simp [card, elems]

theorem eq_zero_of_card {a : Nat} (hb : Bnd a) (h : card a = 0) : a = 0 := by
  apply eq_of_testBit; intro i
  simp only [Nat.zero_testBit]
  cases hi : a.testBit i
  · rfl
  · have : i ∈ elems a := (testBit_iff_mem_elems hb i).1 hi
    simp [card] at h; rw [h] at this; simp at this

/-! ## Union of a list of masks -/

def unionOf (l : List Nat) : Nat := l.foldr (· ||| ·) 0

theorem testBit_unionOf (l : List Nat) (i : Nat) :
    (unionOf l).testBit i = true ↔ ∃ c ∈ l, c.testBit i = true := by
  induction l with
  | nil => simp [unionOf]
  | cons c l ih =>
    simp only [unionOf, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, ih]; simp

theorem bnd_unionOf {l : List Nat} (h : ∀ c ∈ l, Bnd c) : Bnd (unionOf l) := by
  intro i hi
  cases hu : (unionOf l).testBit i
  · rfl
  · obtain ⟨c, hc, hci⟩ := (testBit_unionOf l i).1 hu; rw [h c hc i hi] at hci; exact hci.symm

/-- Cardinality of a union of pairwise disjoint masks. -/
theorem card_unionOf {l : List Nat} (h : l.Pairwise (fun a b => a &&& b = 0)) :
    card (unionOf l) = (l.map card).sum := by
  induction l with
  | nil => simp [unionOf, card_zero]
  | cons c l ih =>
    rw [List.pairwise_cons] at h
    simp only [unionOf, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [card_or_of_disj, ih h.2]
    rw [disj_iff]; intro i ⟨h1, h2⟩
    obtain ⟨d, hd, hdi⟩ := (testBit_unionOf l i).1 h2
    exact (disj_iff.1 (h.1 d hd)) i ⟨h1, hdi⟩

end Stats.SidonRamsey
