import Stats.SidonRamsey.Statement

/-!
# A light test for splits into Sidon sets

Core Lean only. `classCheck n cls` is a Boolean test of a list `cls` of classes, each a list of numbers: in every class all
sums `a + b` are distinct (found with one number used as a bit mask), and every point of `[n]` lies in a class.
`classCheck_sound` turns a passing test into `HasSplit n cls.length`. The test looks at the pairs of points of one class only,
so the kernel needs far less time and memory for it than for `splitCheck` of `Stats/SidonRamsey/Split121.lean`.
-/

namespace Stats.SidonRamsey

/-- All pairs of entries of a list, each unordered pair once, the pairs `(x, x)` included. -/
def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => (x :: xs).map (fun y => (x, y)) ++ pairs xs

/-- No sum of the list repeats, and none is a set bit of the mask `m`. -/
def freshSums : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | p :: ps, m => !m.testBit (p.1 + p.2) && freshSums ps (m ||| 1 <<< (p.1 + p.2))

/-- The test: every class has distinct pairwise sums, and every point of `[n]` lies in a class. -/
def classCheck (n : Nat) (cls : List (List Nat)) : Bool :=
  cls.all (fun c => freshSums (pairs c) 0) &&
    (List.range n).all fun x => cls.any fun c => c.contains (x + 1)

theorem mem_pairs {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) :
    (a, b) ∈ pairs l ∨ (b, a) ∈ pairs l := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [pairs, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact Or.inl (Or.inl ⟨b, hb, rfl⟩)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
      · rcases ih ha' hb' with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)

theorem freshSums_spec {l : List (Nat × Nat)} : ∀ {m : Nat}, freshSums l m = true →
    (∀ p ∈ l, m.testBit (p.1 + p.2) = false) ∧
      ∀ p ∈ l, ∀ q ∈ l, p.1 + p.2 = q.1 + q.2 → p = q := by
  induction l with
  | nil => intro m _; exact ⟨fun p hp => (by cases hp), fun p hp => (by cases hp)⟩
  | cons r rs ih =>
    intro m h
    simp only [freshSums, Bool.and_eq_true, Bool.not_eq_true'] at h
    have ⟨h1, h2⟩ := ih h.2
    have h3 : ∀ p ∈ rs, m.testBit (p.1 + p.2) = false ∧ p.1 + p.2 ≠ r.1 + r.2 := by
      intro p hp
      have h4 := h1 p hp
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at h4
      refine ⟨h4.1, fun he => ?_⟩
      have h5 := h4.2
      rw [he, Nat.one_shiftLeft, Nat.testBit_two_pow_self] at h5
      cases h5
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact h.1
      · exact (h3 p hp').1
    · intro p hp q hq he
      rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact absurd he.symm (h3 q hq').2
      · exact absurd he (h3 p hp').2
      · exact h2 p hp' q hq' he

/-- A list with distinct pairwise sums is a Sidon set. -/
theorem isSidon_of_freshSums {l : List Nat} (h : freshSums (pairs l) 0 = true) : IsSidon (· ∈ l) := by
  have H := (freshSums_spec h).2
  intro a b c d ha hb hc hd he
  rcases mem_pairs ha hb with h1 | h1 <;> rcases mem_pairs hc hd with h2 | h2 <;>
    have h3 := H _ h1 _ h2 (by simp only; omega) <;> simp only [Prod.mk.injEq] at h3 <;> omega

/-- Classes that pass the test give a split of `[n]`. -/
theorem classCheck_sound {n : Nat} {cls : List (List Nat)} (h : classCheck n cls = true) :
    HasSplit n cls.length := by
  simp only [classCheck, Bool.and_eq_true] at h
  have hs := List.all_eq_true.mp h.1
  have hc : ∀ x, 1 ≤ x → x ≤ n → cls.findIdx (fun c => c.contains x) < cls.length := by
    intro x h1 h2
    have h3 := List.all_eq_true.mp h.2 (x - 1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel h1] at h3
    exact List.findIdx_lt_length.mpr (List.any_eq_true.mp h3)
  refine ⟨fun x => cls.findIdx (fun c => c.contains x), hc, ?_⟩
  intro i a b c d ha hb hc' hd he
  have hi : i < cls.length := ha.2.2 ▸ hc a ha.1 ha.2.1
  have hm : ∀ x, 1 ≤ x ∧ x ≤ n ∧ cls.findIdx (fun c => c.contains x) = i → x ∈ cls[i] := by
    intro x hx
    have h4 : cls.findIdx (fun c => c.contains x) < cls.length := hx.2.2 ▸ hi
    have h5 := List.findIdx_getElem (w := h4)
    simp only [hx.2.2] at h5
    exact List.contains_iff_mem.mp h5
  exact isSidon_of_freshSums (hs _ (List.getElem_mem hi)) a b c d (hm a ha) (hm b hb) (hm c hc') (hm d hd) he

end Stats.SidonRamsey
