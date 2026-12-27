import Stats.SidonRamsey.Sidon

/-!
# Leaves: soundness of the exact split search `feas`
-/

namespace Stats.SidonRamsey

/-- `R` is split into Sidon sets whose sizes are the list `need` (as a multiset). -/
def Splits (R : Nat) (need : List Nat) : Prop :=
  ∃ cs : List Nat, (cs.map card).Perm need ∧ cs.Pairwise (fun a b => a &&& b = 0) ∧
    unionOf cs = R ∧ ∀ c ∈ cs, SidonM c ∧ Bnd c

theorem disj_symm' : ∀ {a b : Nat}, a &&& b = 0 → b &&& a = 0 := by
  intro a b h; rw [disj_iff] at h ⊢; exact fun i ⟨h1, h2⟩ => h i ⟨h2, h1⟩

/-- Removing one class from a split. -/
theorem Splits.erase {R : Nat} {need : List Nat} {cs : List Nat}
    (hp : (cs.map card).Perm need) (hd : cs.Pairwise (fun a b => a &&& b = 0))
    (hu : unionOf cs = R) (hc : ∀ c ∈ cs, SidonM c ∧ Bnd c) {X : Nat} (hX : X ∈ cs) :
    Splits (sdiff R X) (need.erase (card X)) := by
  have hperm := List.perm_cons_erase hX
  refine ⟨cs.erase X, ?_, ?_, ?_, ?_⟩
  · have h1 : (cs.map card).Perm (card X :: (cs.erase X).map card) := by
      have := hperm.map card; simpa using this
    have h2 := (h1.symm.trans hp).erase (card X)
    simpa using h2
  · exact hd.sublist (List.erase_sublist)
  · have hd' := (hperm.pairwise_iff (fun h => disj_symm' h)).1 hd
    rw [List.pairwise_cons] at hd'
    apply eq_of_testBit; intro i
    rw [testBit_sdiff]
    apply Bool.eq_iff_iff.2
    rw [testBit_unionOf, Bool.and_eq_true, Bool.not_eq_true', ← hu, testBit_unionOf]
    constructor
    · rintro ⟨c, hc', hci⟩
      refine ⟨⟨c, List.mem_of_mem_erase hc', hci⟩, ?_⟩
      cases hXi : X.testBit i
      · rfl
      · exact absurd ⟨hXi, hci⟩ (disj_iff.1 (hd'.1 c hc') i)
    · rintro ⟨⟨c, hc', hci⟩, hXi⟩
      refine ⟨c, ?_, hci⟩
      have : c ∈ X :: cs.erase X := hperm.mem_iff.1 hc'
      rcases List.mem_cons.1 this with rfl | h
      · rw [hXi] at hci; exact absurd hci (by decide)
      · exact h
  · exact fun c h => hc c (List.mem_of_mem_erase h)

theorem feas_complete : ∀ (f R : Nat) (need : List Nat), need.length ≤ f → (∀ t ∈ need, 0 < t) →
    Bnd R → Splits R need → feas f R need = true := by
  intro f
  induction f with
  | zero =>
    intro R need hl _ _ hs
    cases need with
    | cons _ _ => simp at hl
    | nil =>
      obtain ⟨cs, hp, _, hu, _⟩ := hs
      have : cs = [] := by have := hp.length_eq; simpa using this
      subst this; simp [feas, ← hu, unionOf]
  | succ f ih =>
    intro R need hl hpos hR hs
    cases need with
    | nil =>
      obtain ⟨cs, hp, _, hu, _⟩ := hs
      have : cs = [] := by have := hp.length_eq; simpa using this
      subst this; simp [feas, ← hu, unionOf]
    | cons t0 ts =>
      obtain ⟨cs, hp, hd, hu, hc⟩ := hs
      -- R ≠ 0
      have hcs : cs ≠ [] := by intro h; subst h; have := hp.length_eq; simp at this
      obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil cs hcs
      have hcard0 : 0 < card c0 := hpos _ (hp.mem_iff.1 (List.mem_map_of_mem hc0))
      have hR0 : R ≠ 0 := by
        intro h
        have : c0 = 0 := by
          apply eq_of_testBit; intro i
          cases hi : c0.testBit i
          · simp
          · have : (unionOf cs).testBit i = true := (testBit_unionOf cs i).2 ⟨c0, hc0, hi⟩
            rw [hu, h] at this; simp at this
        rw [this, card_zero] at hcard0; omega
      obtain ⟨hq, hmin⟩ := lowest_spec hR hR0
      obtain ⟨X, hX, hXq⟩ := (testBit_unionOf cs (lowest R)).1 (by rw [hu]; exact hq)
      have hXR : ∀ i, X.testBit i = true → R.testBit i = true := fun i hi => by
        rw [← hu]; exact (testBit_unionOf cs i).2 ⟨X, hX, hi⟩
      have htmem : card X ∈ t0 :: ts := hp.mem_iff.1 (List.mem_map_of_mem hX)
      have hmemS : X ∈ sidonWithMin R (lowest R) (card X) :=
        mem_sidonWithMin (hc X hX).2 hR hXR (hc X hX).1 hXq (fun y hy => hmin y (hXR y hy))
      have hrec : feas f (sdiff R X) ((t0 :: ts).erase (card X)) = true := by
        apply ih
        · rw [List.length_erase_of_mem htmem]; simp at hl ⊢; omega
        · exact fun t ht => hpos t (List.mem_of_mem_erase ht)
        · exact bnd_sdiff hR
        · exact Splits.erase hp hd hu hc hX
      simp only [feas]
      simp only [beq_iff_eq, hR0, ↓reduceIte]
      rw [List.any_eq_true]
      refine ⟨card X, List.mem_eraseDups.2 htmem, ?_⟩
      rw [List.any_eq_true]
      exact ⟨X, hmemS, hrec⟩

/-- A refuted leaf has no split. -/
theorem not_splits_of_feas {R : Nat} {need : List Nat} (hpos : ∀ t ∈ need, 0 < t) (hR : Bnd R)
    (h : feas need.length R need = false) : ¬ Splits R need := fun hs => by
  rw [feas_complete _ R need (Nat.le_refl _) hpos hR hs] at h; exact absurd h (by decide)

end Stats.SidonRamsey
