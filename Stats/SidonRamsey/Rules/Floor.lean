import Stats.SidonRamsey.Rules.Partition

/-!
# The weight floor

`light` lists the Sidon `t`-sets of weight less than `c`. `floorW` is a lower bound for the total weight of `d` pairwise
disjoint Sidon `t`-sets inside `U`: if a light set lies inside `U`, take one of least weight, and go on with `d - 1` sets
in `U` without one point; otherwise each of the `d` sets weighs at least `c`. The point removed may be any point.
-/

namespace Stats.SidonRamsey

/-- The light sets inside `U`. -/
def lightIn (light : List Nat) (U : Nat) : List Nat := light.filter (subB · U)

/-- The floor `F(U, d)`. `pick U` is the point removed. -/
def floorW (N : Nat) (w : Nat → Nat) (light : List Nat) (c : Nat) (pick : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, U =>
    match ((lightIn light U).map (wsum N w)).min? with
    | none => c * (d + 1)
    | some m => m + floorW N w light c pick d (sdiff U (bit (pick U)))

/-- **The weight floor.** If `light` contains every Sidon `t`-set of weight less than `c`, and only sets of weight at most
`c`, then `d` pairwise disjoint Sidon `t`-sets inside `U` weigh at least `floorW d U`. -/
theorem floorW_le {N t c : Nat} {w : Nat → Nat} {light : List Nat} {pick : Nat → Nat}
    (hall : ∀ S, size N S = t → SidonM S → wsum N w S < c → S ∈ light) (honly : ∀ S ∈ light, wsum N w S ≤ c) :
    ∀ (cs : List Nat) (U : Nat), cs.Pairwise (fun a b => a &&& b = 0) →
      (∀ S ∈ cs, subB S U = true ∧ size N S = t ∧ SidonM S) →
      floorW N w light c pick cs.length U ≤ (cs.map (wsum N w)).sum := by
  intro cs
  generalize hd : cs.length = d
  induction d generalizing cs with
  | zero => intro U _ _; simp [floorW]
  | succ d ih =>
    intro U hdis hcs
    unfold floorW
    split
    · rename_i hmin
      rw [List.min?_eq_none_iff, List.map_eq_nil_iff] at hmin
      have := sum_ge_mul (ys := cs.map (wsum N w)) (a := c) fun y hy => by
        obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hy
        obtain ⟨h1, h2, h3⟩ := hcs S hS
        rcases Nat.lt_or_ge (wsum N w S) c with h | h
        · have : S ∈ lightIn light U := List.mem_filter.2 ⟨hall S h2 h3 h, h1⟩
          rw [hmin] at this; simp at this
        · exact h
      rwa [List.length_map, hd, Nat.mul_comm] at this
    · rename_i m hmin
      obtain ⟨hm, hle⟩ := List.min?_eq_some_iff.1 hmin
      obtain ⟨X, hX, hXm⟩ := List.mem_map.1 hm
      have hmc : m ≤ c := hXm ▸ honly X (List.mem_filter.1 hX).1
      -- each of the sets weighs at least `m`
      have hge : ∀ S ∈ cs, m ≤ wsum N w S := fun S hS => by
        obtain ⟨h1, h2, h3⟩ := hcs S hS
        rcases Nat.lt_or_ge (wsum N w S) c with h | h
        · exact hle _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hall S h2 h3 h, h1⟩))
        · omega
      -- one of them, `D`, such that no other contains the point removed
      have hD : ∃ D ∈ cs, ∀ S ∈ cs.erase D, S.testBit (pick U) = false := by
        by_cases h : ∃ D ∈ cs, D.testBit (pick U) = true
        · obtain ⟨D, hD, hp⟩ := h
          refine ⟨D, hD, fun S hS => ?_⟩
          have h1 := ((List.perm_cons_erase hD).pairwise_iff fun h => disj_symm' h).1 hdis
          cases hSp : S.testBit (pick U)
          · rfl
          · exact absurd ⟨hp, hSp⟩ (disj_iff.1 ((List.pairwise_cons.1 h1).1 S hS) _)
        · obtain ⟨D, l, rfl⟩ := List.exists_cons_of_length_eq_add_one hd
          refine ⟨D, List.mem_cons_self, fun S hS => ?_⟩
          have := List.mem_of_mem_erase hS
          cases hSp : S.testBit (pick U)
          · rfl
          · exact absurd ⟨S, this, hSp⟩ h
      obtain ⟨D, hD, hrest⟩ := hD
      have h1 := ih (cs.erase D) (by rw [List.length_erase_of_mem hD, hd]; rfl)
        (sdiff U (bit (pick U))) (hdis.sublist List.erase_sublist) fun S hS => by
          obtain ⟨h1, h2, h3⟩ := hcs S (List.mem_of_mem_erase hS)
          refine ⟨subB_iff.2 fun i hi => ?_, h2, h3⟩
          rw [testBit_sdiff, Bool.and_eq_true]
          refine ⟨subB_iff.1 h1 i hi, ?_⟩
          rw [testBit_bit]
          have := hrest S hS
          by_cases e : pick U = i
          · rw [e, hi] at this; exact absurd this (by decide)
          · simp [e]
      have h2 := ((List.perm_cons_erase hD).map (wsum N w)).sum_nat
      have h3 := hge D hD
      simp only [List.map_cons, List.sum_cons] at h2; omega

/-- A leaf that weighs less than its floor is not a union of `d` disjoint Sidon `t`-sets. -/
theorem not_isPart_of_lt_floor {N t c R : Nat} {w : Nat → Nat} {light : List Nat} {pick : Nat → Nat}
    (hall : ∀ S, size N S = t → SidonM S → wsum N w S < c → S ∈ light) (honly : ∀ S ∈ light, wsum N w S ≤ c)
    {cs : List Nat} (h : wsum N w R < floorW N w light c pick cs.length R) :
    ¬ (IsPart R cs ∧ ∀ S ∈ cs, size N S = t ∧ SidonM S) := fun ⟨hp, hcs⟩ => by
  have := floorW_le (pick := pick) hall honly cs R hp.1 fun S hS => ⟨subB_iff.2 (hp.subset hS), hcs S hS⟩
  rw [← hp.wsum_eq] at this; omega

/-- The bound for the full classes: if `R ⊆ U` is a union of `d` disjoint Sidon `t`-sets, then `U` without `R` weighs at
most `w(U) - F(U, d)`. -/
theorem full_le_of_floor {N t c U R : Nat} {w : Nat → Nat} {light : List Nat} {pick : Nat → Nat}
    (hall : ∀ S, size N S = t → SidonM S → wsum N w S < c → S ∈ light) (honly : ∀ S ∈ light, wsum N w S ≤ c)
    {cs : List Nat} (hRU : subB R U = true) (hp : IsPart R cs) (hcs : ∀ S ∈ cs, size N S = t ∧ SidonM S) :
    wsum N w (sdiff U R) + floorW N w light c pick cs.length U ≤ wsum N w U := by
  have h1 := floorW_le (pick := pick) hall honly cs U hp.1 fun S hS =>
    ⟨subB_iff.2 fun i hi => subB_iff.1 hRU i (hp.subset hS i hi), hcs S hS⟩
  rw [← hp.wsum_eq] at h1
  have h2 := wsum_or (N := N) (w := w) (disj_sdiff U R)
  rw [or_sdiff (subB_iff.1 hRU)] at h2; omega

end Stats.SidonRamsey
