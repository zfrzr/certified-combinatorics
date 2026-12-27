import Stats.SidonRamsey.Bits

/-!
# Sidon sets: difference form and completeness of the depth-first enumeration
-/

namespace Stats.SidonRamsey

/-- The mask `S` is a Sidon set. -/
def SidonM (S : Nat) : Prop := IsSidon (fun x => S.testBit x = true)
/-- The list `l` (as a set) is a Sidon set. -/
def SidonL (l : List Nat) : Prop := IsSidon (· ∈ l)

/-- Difference form: in a Sidon set, `a - b = c - d` with `b < a`, `d < c` forces `a = c`, `b = d`. -/
theorem IsSidon.diff {P : Nat → Prop} (h : IsSidon P) {a b c d : Nat} (ha : P a) (hb : P b) (hc : P c)
    (hd : P d) (hab : b < a) (hcd : d < c) (e : a - b = c - d) : a = c ∧ b = d := by
  have := h a d c b ha hd hc hb (by omega)
  omega

theorem IsSidon.mono {P Q : Nat → Prop} (h : IsSidon P) (hQ : ∀ x, Q x → P x) : IsSidon Q :=
  fun a b c d ha hb hc hd e => h a b c d (hQ a ha) (hQ b hb) (hQ c hc) (hQ d hd) e

theorem sidonL_iff_ofList (l : List Nat) : SidonL l ↔ SidonM (ofList l) := by
  simp [SidonL, SidonM, testBit_ofList]

/-! ## Difference masks -/

/-- `D` is exactly the set of differences of `cur`. -/
def DiffInv (cur : List Nat) (D : Nat) : Prop :=
  ∀ d, D.testBit d = true ↔ ∃ a ∈ cur, ∃ b ∈ cur, b < a ∧ d = a - b

theorem testBit_addDiffs (p : Nat) (cur : List Nat) (D d : Nat) :
    (addDiffs p cur D).testBit d = true ↔ D.testBit d = true ∨ ∃ c ∈ cur, d = p - c := by
  induction cur generalizing D with
  | nil => simp [addDiffs]
  | cons c cur ih =>
    simp only [addDiffs, List.foldl_cons] at ih ⊢
    rw [ih, Nat.testBit_or, testBit_bit]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨c', hc', rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨c, Or.inl rfl, h.symm⟩
      · exact Or.inr ⟨c', Or.inr hc', rfl⟩
    · rintro (h | ⟨c', (rfl | hc'), rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨c', hc', rfl⟩

theorem diffInv_nil : DiffInv [] 0 := by intro d; simp

theorem diffInv_cons {p : Nat} {cur : List Nat} {D : Nat} (h : DiffInv cur D)
    (hp : ∀ c ∈ cur, c < p) : DiffInv (p :: cur) (addDiffs p cur D) := by
  intro d
  rw [testBit_addDiffs, h d]
  constructor
  · rintro (⟨a, ha, b, hb, hab, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hab, rfl⟩
    · exact ⟨p, List.mem_cons_self, c, List.mem_cons_of_mem _ hc, hp c hc, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩
    rcases List.mem_cons.1 ha with ha1 | ha1 <;> rcases List.mem_cons.1 hb with hb1 | hb1
    · omega
    · subst ha1; exact Or.inr ⟨b, hb1, rfl⟩
    · have := hp a ha1; omega
    · exact Or.inl ⟨a, ha1, b, hb1, hab, rfl⟩

theorem fresh_of_sidon {p : Nat} {cur : List Nat} {D : Nat} (h : DiffInv cur D)
    (hp : ∀ c ∈ cur, c < p) (hs : SidonL (p :: cur)) : fresh p cur D = true := by
  simp only [fresh, List.all_eq_true, Bool.not_eq_true']
  intro c hc
  cases hD : D.testBit (p - c)
  · rfl
  · obtain ⟨a, ha, b, hb, hab, e⟩ := (h _).1 hD
    have := hs.diff (List.mem_cons_self) (List.mem_cons_of_mem _ hc) (List.mem_cons_of_mem _ ha)
      (List.mem_cons_of_mem _ hb) (hp c hc) hab e
    have := hp a ha; omega

/-! ## Gaps -/

/-- Consecutive gaps of `h :: rem`. -/
def gapsOf : Nat → List Nat → List Nat
  | _, [] => []
  | h, r :: rs => (r - h) :: gapsOf r rs

theorem gapsOf_length (h : Nat) (rem : List Nat) : (gapsOf h rem).length = rem.length := by
  induction rem generalizing h with
  | nil => rfl
  | cons r rs ih => simp [gapsOf, ih]

/-- Every gap is `y - x` with `x < y`, `x ∈ h :: rem`, `y ∈ rem`. -/
theorem gapsOf_mem {h : Nat} {rem : List Nat} (hs : (h :: rem).Pairwise (· < ·)) {g : Nat}
    (hg : g ∈ gapsOf h rem) : ∃ x ∈ h :: rem, ∃ y ∈ rem, x < y ∧ g = y - x ∧ h ≤ x := by
  induction rem generalizing h with
  | nil => simp [gapsOf] at hg
  | cons r rs ih =>
    simp only [gapsOf, List.mem_cons] at hg
    have hhr : h < r := List.rel_of_pairwise_cons hs List.mem_cons_self
    rcases hg with rfl | hg
    · exact ⟨h, List.mem_cons_self, r, List.mem_cons_self, hhr, rfl, Nat.le_refl _⟩
    · obtain ⟨x, hx, y, hy, hxy, rfl, hrx⟩ := ih (List.Pairwise.of_cons hs) hg
      refine ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, hxy, rfl, by omega⟩

theorem gapsOf_sum {h : Nat} {rem : List Nat} (hs : (h :: rem).Pairwise (· < ·)) :
    (gapsOf h rem).sum + h = (h :: rem).getLast (by simp) := by
  induction rem generalizing h with
  | nil => simp [gapsOf]
  | cons r rs ih =>
    have hhr : h < r := List.rel_of_pairwise_cons hs List.mem_cons_self
    simp only [gapsOf, List.sum_cons]
    have := ih (List.Pairwise.of_cons hs)
    rw [List.getLast_cons (by simp)]; omega

/-- In a Sidon set, the gaps of an increasing chain are distinct. -/
theorem gapsOf_nodup {h : Nat} {rem : List Nat} (hs : (h :: rem).Pairwise (· < ·))
    (hS : IsSidon (· ∈ h :: rem)) : (gapsOf h rem).Nodup := by
  induction rem generalizing h with
  | nil => simp [gapsOf]
  | cons r rs ih =>
    simp only [gapsOf, List.nodup_cons]
    have hhr : h < r := List.rel_of_pairwise_cons hs List.mem_cons_self
    refine ⟨fun hg => ?_, ih (List.Pairwise.of_cons hs) (hS.mono fun x hx => List.mem_cons_of_mem _ hx)⟩
    obtain ⟨x, hx, y, hy, hxy, e, hrx⟩ := gapsOf_mem (List.Pairwise.of_cons hs) hg
    have := hS.diff (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)) (List.mem_cons_of_mem _ hx) hhr hxy e
    omega

end Stats.SidonRamsey

namespace Stats.SidonRamsey

/-! ## Completeness of `enumS` -/

theorem gapLB_le {cur rem : List Nat} {D h : Nat} (hD : DiffInv cur D) (hhc : h ∈ cur)
    (hcur : ∀ c ∈ cur, c ≤ h)
    (hs : (h :: rem).Pairwise (· < ·)) (hS : SidonL (rem ++ cur)) :
    h + gapLB D rem.length ≤ (h :: rem).getLast (by simp) := by
  have hS' : IsSidon (· ∈ h :: rem) := hS.mono fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_append_right _ hhc
    · exact List.mem_append_left _ hx
  have hsum := gapsOf_sum hs
  have hle := gl_le_sum (fun d => !D.testBit d) W 1 (gapsOf h rem) (gapsOf_nodup hs hS') (by
    intro g hg
    obtain ⟨x, hx, y, hy, hxy, rfl, hhx⟩ := gapsOf_mem hs hg
    refine ⟨?_, by omega⟩
    simp only [Bool.not_eq_true']
    cases hd : D.testBit (y - x)
    · rfl
    · obtain ⟨a, ha, b, hb, hab, e⟩ := (hD _).1 hd
      have hxm : x ∈ rem ++ cur := by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_append_right _ hhc
        · exact List.mem_append_left _ hx
      have := hS.diff (List.mem_append_left _ hy) hxm (List.mem_append_right _ ha)
        (List.mem_append_right _ hb) hxy hab e
      have hya : y = a := this.1
      have : h < y := List.rel_of_pairwise_cons hs hy
      have := hcur a ha; omega)
  rw [gapsOf_length] at hle
  unfold gapLB; omega

end Stats.SidonRamsey

namespace Stats.SidonRamsey

theorem getLast_le_of_forall {l : List Nat} (hl : l ≠ []) {m : Nat} (h : ∀ x ∈ l, x ≤ m) :
    l.getLast hl ≤ m := h _ (List.getLast_mem hl)

theorem enumS_complete (maxPt : Nat) : ∀ (pts : List Nat) (t : Nat) (cur : List Nat) (D : Nat)
    (rem : List Nat),
    pts.Pairwise (· < ·) → rem.Pairwise (· < ·) → rem.length = t → (∀ x ∈ rem, x ∈ pts) →
    (∀ x ∈ rem, x ≤ maxPt) → cur.headD 0 ∈ cur → (∀ c ∈ cur, c ≤ cur.headD 0) →
    (∀ x ∈ rem, cur.headD 0 < x) → DiffInv cur D → SidonL (rem ++ cur) →
    rem.reverse ++ cur ∈ enumS maxPt pts pts.length t cur D := by
  intro pts
  induction pts with
  | nil =>
    intro t cur D rem _ _ hl hsub _ _ _ _ _ _
    cases rem with
    | nil => subst hl; simp [enumS]
    | cons r _ => exact absurd (hsub r List.mem_cons_self) (by simp)
  | cons p ps ih =>
    intro t cur D rem hpts hrem hl hsub hmax hhc hcur habove hD hS
    cases t with
    | zero =>
      have : rem = [] := List.eq_nil_of_length_eq_zero hl
      subst this; simp [enumS]
    | succ t =>
      cases rem with
      | nil => simp at hl
      | cons r rs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        -- no prune
        have hlen : t ≤ ps.length := by
          have := List.Nodup.length_le_of_subset (hrem.imp Nat.ne_of_lt) hsub
          simp only [List.length_cons] at this; omega
        have hgap : ¬ (cur.headD 0 + gapLB D (t + 1) > maxPt) := by
          have hs : (cur.headD 0 :: r :: rs).Pairwise (· < ·) := by
            refine List.Pairwise.cons ?_ hrem
            intro x hx; exact habove x hx
          have := gapLB_le hD hhc hcur hs hS
          have hl2 : (r :: rs).length = t + 1 := by simp [hl]
          rw [hl2] at this
          have hlast := getLast_le_of_forall (l := cur.headD 0 :: r :: rs) (by simp) (m := maxPt)
            (by
              intro x hx
              rcases List.mem_cons.1 hx with rfl | hx
              · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (habove r List.mem_cons_self)
                  (hmax r List.mem_cons_self))
              · exact hmax x hx)
          omega
        simp only [enumS, List.length_cons, Nat.add_sub_cancel]
        rw [ite_eq_right_iff.mpr (by intro h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h; omega)]
        apply List.mem_append.2
        have hrp : p ≤ r := by
          rcases List.mem_cons.1 (hsub r List.mem_cons_self) with h | h
          · omega
          · exact Nat.le_of_lt (List.rel_of_pairwise_cons hpts h)
        by_cases hpr : p = r
        · subst hpr
          left
          have hfresh : fresh p cur D = true := by
            apply fresh_of_sidon hD (fun c hc => Nat.lt_of_le_of_lt (hcur c hc) (habove p List.mem_cons_self))
            exact hS.mono fun x hx => by
              rcases List.mem_cons.1 hx with rfl | hx
              · exact List.mem_append_left _ List.mem_cons_self
              · exact List.mem_append_right _ hx
          simp only [hfresh, ↓reduceIte]
          have key := ih t (p :: cur) (addDiffs p cur D) rs (List.Pairwise.of_cons hpts)
            (List.Pairwise.of_cons hrem) hl
            (by
              intro x hx
              have hpx : p < x := List.rel_of_pairwise_cons hrem hx
              rcases List.mem_cons.1 (hsub x (List.mem_cons_of_mem _ hx)) with h | h
              · omega
              · exact h)
            (fun x hx => hmax x (List.mem_cons_of_mem _ hx))
            (by simp)
            (by
              intro c hc
              rcases List.mem_cons.1 hc with rfl | hc
              · simp
              · have := hcur c hc; have := habove p List.mem_cons_self; simp; omega)
            (by intro x hx; simpa using List.rel_of_pairwise_cons hrem hx)
            (diffInv_cons hD fun c hc => Nat.lt_of_le_of_lt (hcur c hc) (habove p List.mem_cons_self))
            (by
              simpa [SidonL, List.mem_append, List.mem_cons, or_assoc, or_comm, or_left_comm] using hS)
          simpa [List.reverse_cons, List.append_assoc] using key
        · right
          have hlt : p < r := by omega
          apply ih (t + 1) cur D (r :: rs) (List.Pairwise.of_cons hpts) hrem (by simp [hl])
            (by
              intro x hx
              have hrx : r ≤ x := by
                rcases List.mem_cons.1 hx with rfl | hx
                · exact Nat.le_refl _
                · exact Nat.le_of_lt (List.rel_of_pairwise_cons hrem hx)
              rcases List.mem_cons.1 (hsub x hx) with h | h
              · omega
              · exact h)
            hmax hhc hcur habove hD hS

end Stats.SidonRamsey

namespace Stats.SidonRamsey

/-! ## Masks: least / largest element, `sidonWithMin` -/

theorem elems_head {X q : Nat} (hX : Bnd X) (hq : X.testBit q = true)
    (hmin : ∀ y, X.testBit y = true → q ≤ y) : elems X = q :: (elems X).tail := by
  have hm : q ∈ elems X := (testBit_iff_mem_elems hX q).1 hq
  match h : elems X with
  | [] => rw [h] at hm; simp at hm
  | a :: l =>
    have ha : a ∈ elems X := by rw [h]; exact List.mem_cons_self
    have hqa : q ≤ a := hmin a ((testBit_iff_mem_elems hX a).2 ha)
    have : a = q := by
      rw [h] at hm
      rcases List.mem_cons.1 hm with e | hm
      · exact e.symm
      · have := List.rel_of_pairwise_cons (h ▸ elems_sorted X) hm; omega
    subst this; rfl

theorem le_getLastD_of_sorted : ∀ {l : List Nat}, l.Pairwise (· < ·) → ∀ x ∈ l, x ≤ l.getLastD 0
  | [], _, x, hx => by simp at hx
  | [a], _, x, hx => by simp at hx; simp [hx]
  | a :: b :: l, hs, x, hx => by
    have ih := le_getLastD_of_sorted (List.Pairwise.of_cons hs)
    have e : (a :: b :: l).getLastD 0 = (b :: l).getLastD 0 := by
      simp [List.getLastD_eq_getLast?, List.getLast?_cons_cons]
    rw [e]
    rcases List.mem_cons.1 hx with rfl | hx
    · have hab := List.rel_of_pairwise_cons hs List.mem_cons_self
      have := ih b List.mem_cons_self; omega
    · exact ih x hx

theorem le_highest {A x : Nat} (hx : x ∈ elems A) : x ≤ highest A :=
  le_getLastD_of_sorted (elems_sorted A) x hx

theorem ofList_elems {X : Nat} (hX : Bnd X) : ofList (elems X) = X := by
  apply eq_of_testBit; intro i
  rw [testBit_ofList]
  cases h : X.testBit i
  · simp only [decide_eq_false_iff_not]; intro hm; rw [(testBit_iff_mem_elems hX i).2 hm] at h; simp at h
  · simp [(testBit_iff_mem_elems hX i).1 h]

/-- Every Sidon subset of `A` with least element `q` is listed by `sidonWithMin A q`. -/
theorem mem_sidonWithMin {A X q : Nat} (hX : Bnd X) (hA : Bnd A)
    (hsub : ∀ i, X.testBit i = true → A.testBit i = true) (hS : SidonM X) (hq : X.testBit q = true)
    (hmin : ∀ y, X.testBit y = true → q ≤ y) : X ∈ sidonWithMin A q (card X) := by
  have he := elems_head hX hq hmin
  generalize hrem : (elems X).tail = rem at he
  have hcard : card X = rem.length + 1 := by simp [card, he]
  rw [hcard]
  simp only [sidonWithMin, List.mem_map]
  have hsorted : (q :: rem).Pairwise (· < ·) := he ▸ elems_sorted X
  have hmemX : ∀ x, x ∈ q :: rem ↔ X.testBit x = true := fun x => by
    rw [testBit_iff_mem_elems hX, he]
  refine ⟨rem.reverse ++ [q], ?_, ?_⟩
  · apply enumS_complete
    · exact List.Pairwise.sublist List.filter_sublist (elems_sorted A)
    · exact List.Pairwise.of_cons hsorted
    · rfl
    · intro x hx
      have hqx : q < x := List.rel_of_pairwise_cons hsorted hx
      rw [List.mem_filter]
      exact ⟨(testBit_iff_mem_elems hA x).1 (hsub x ((hmemX x).1 (List.mem_cons_of_mem _ hx))),
        by simpa using hqx⟩
    · intro x hx
      exact le_highest ((testBit_iff_mem_elems hA x).1 (hsub x ((hmemX x).1 (List.mem_cons_of_mem _ hx))))
    · simp
    · simp
    · intro x hx; simpa using List.rel_of_pairwise_cons hsorted hx
    · intro d; simp
    · intro a b c d ha hb hc hd e
      have m : ∀ x, x ∈ rem ++ [q] → X.testBit x = true := fun x hx => (hmemX x).1 (by
        rcases List.mem_append.1 hx with h | h
        · exact List.mem_cons_of_mem _ h
        · simp at h; subst h; exact List.mem_cons_self)
      exact hS a b c d (m a ha) (m b hb) (m c hc) (m d hd) e
  · apply eq_of_testBit; intro i
    rw [testBit_ofList]
    cases h : X.testBit i
    · simp only [decide_eq_false_iff_not]; intro hm
      have : i ∈ q :: rem := by
        simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hm
        rcases hm with hm | hm
        · exact List.mem_cons_of_mem _ hm
        · subst hm; exact List.mem_cons_self
      rw [(hmemX i).1 this] at h; simp at h
    · simp only [decide_eq_true_eq, List.mem_append, List.mem_reverse, List.mem_singleton]
      rcases List.mem_cons.1 ((hmemX i).2 h) with e | e
      · exact Or.inr e
      · exact Or.inl e

end Stats.SidonRamsey

namespace Stats.SidonRamsey

/-! ## `allMask`, least/largest points, translation -/

theorem testBit_allMask (n i : Nat) : (allMask n).testBit i = true ↔ 1 ≤ i ∧ i ≤ n := by
  simp only [allMask, testBit_ofList, decide_eq_true_eq, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨i - 1, by omega, by omega⟩

theorem bnd_allMask {n : Nat} (hn : n < W) : Bnd (allMask n) := by
  intro i hi; cases h : (allMask n).testBit i
  · rfl
  · have := (testBit_allMask n i).1 h; omega

theorem mem_elems_of_testBit {S x : Nat} (hS : Bnd S) (h : S.testBit x = true) : x ∈ elems S :=
  (testBit_iff_mem_elems hS x).1 h

theorem lowest_spec {X : Nat} (hX : Bnd X) (h0 : X ≠ 0) :
    X.testBit (lowest X) = true ∧ ∀ y, X.testBit y = true → lowest X ≤ y := by
  have hne : elems X ≠ [] := by
    intro he; apply h0; apply eq_zero_of_card hX; simp [card, he]
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
  have hs := elems_sorted X; rw [hal] at hs
  have hl : lowest X = a := by simp [lowest, hal]
  rw [hl]
  refine ⟨(mem_elems.1 (hal ▸ List.mem_cons_self)).2, fun y hy => ?_⟩
  have hy' := mem_elems_of_testBit hX hy; rw [hal] at hy'
  rcases List.mem_cons.1 hy' with rfl | hy'
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (List.rel_of_pairwise_cons hs hy')

theorem getLastD_mem_or : ∀ (l : List Nat) (d : Nat), l.getLastD d = d ∨ l.getLastD d ∈ l
  | [], d => Or.inl rfl
  | a :: l, d => by
    rw [List.getLastD_cons]
    rcases getLastD_mem_or l a with h | h
    · rw [h]; exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem highest_le {X m : Nat} (_hX : Bnd X) (h : ∀ y, X.testBit y = true → y ≤ m) : highest X ≤ m := by
  unfold highest
  rcases getLastD_mem_or (elems X) 0 with e | e
  · rw [e]; exact Nat.zero_le _
  · exact h _ (mem_elems.1 e).2

/-- Strictly sorted lists with the same members are equal. -/
theorem eq_of_sorted_mem_iff : ∀ {l₁ l₂ : List Nat}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).2 List.mem_cons_self) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).1 List.mem_cons_self) (by simp)
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    have hab : a = b := by
      rcases List.mem_cons.1 ((h a).1 List.mem_cons_self) with e | ha
      · exact e
      rcases List.mem_cons.1 ((h b).2 List.mem_cons_self) with e | hb
      · exact e.symm
      have := List.rel_of_pairwise_cons h₂ ha; have := List.rel_of_pairwise_cons h₁ hb; omega
    subst hab
    congr 1
    apply eq_of_sorted_mem_iff (List.Pairwise.of_cons h₁) (List.Pairwise.of_cons h₂)
    intro x
    constructor
    · intro hx
      have hax := List.rel_of_pairwise_cons h₁ hx
      rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with e | e
      · omega
      · exact e
    · intro hx
      have hax := List.rel_of_pairwise_cons h₂ hx
      rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with e | e
      · omega
      · exact e

theorem sorted_map_sub {l : List Nat} {s : Nat} (hl : l.Pairwise (· < ·)) (hs : ∀ x ∈ l, s ≤ x) :
    (l.map (· - s)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact hl.imp_of_mem fun {a b} ha hb hab => by have := hs a ha; have := hs b hb; omega

/-- Translating a mask down by `s` (all points `≥ s`) keeps the cardinality. -/
theorem card_shiftRight {X s : Nat} (hX : Bnd X) (hs : ∀ y, X.testBit y = true → s ≤ y) :
    card (X >>> s) = card X := by
  have hY : Bnd (X >>> s) := by
    intro i hi; rw [Nat.testBit_shiftRight]; exact hX _ (by omega)
  have e : elems (X >>> s) = (elems X).map (· - s) := by
    apply eq_of_sorted_mem_iff (elems_sorted _)
      (sorted_map_sub (elems_sorted X) fun x hx => hs x (mem_elems.1 hx).2)
    intro x
    rw [← testBit_iff_mem_elems hY, Nat.testBit_shiftRight, List.mem_map]
    constructor
    · intro h; refine ⟨s + x, mem_elems_of_testBit hX h, by omega⟩
    · rintro ⟨y, hy, rfl⟩
      have := hs y (mem_elems.1 hy).2
      rw [show s + (y - s) = y by omega]; exact (mem_elems.1 hy).2
  simp [card, e]

theorem IsSidon.shift {P : Nat → Prop} (h : IsSidon P) (s : Nat) : IsSidon (fun x => P (s + x)) :=
  fun a b c d ha hb hc hd e => by
    have := h _ _ _ _ ha hb hc hd (by omega); omega

theorem IsSidon.shift_down {P : Nat → Prop} (h : IsSidon P) (s : Nat) :
    IsSidon (fun x => s ≤ x ∧ P (x - s)) :=
  fun a b c d ha hb hc hd e => by
    have := h _ _ _ _ ha.2 hb.2 hc.2 hd.2 (by omega); omega

/-- Every Sidon subset of `[n]` (of size `t ≥ 1`) is a translate of a set in `rulers n t`. -/
theorem mem_sidonOfSize {n X : Nat} (hn : n < W) (hX : Bnd X)
    (hsub : ∀ i, X.testBit i = true → 1 ≤ i ∧ i ≤ n) (hS : SidonM X) (h0 : X ≠ 0) :
    X ∈ sidonOfSize n (card X) := by
  obtain ⟨hq, hmin⟩ := lowest_spec hX h0
  have hq1 := (hsub _ hq).1
  let s := lowest X - 1
  let Y := X >>> s
  have hY : Bnd Y := by intro i hi; show (X >>> s).testBit i = false; rw [Nat.testBit_shiftRight]; exact hX _ (by omega)
  have hYb : ∀ i, Y.testBit i = true ↔ X.testBit (s + i) = true := fun i => by
    show (X >>> s).testBit i = true ↔ _; rw [Nat.testBit_shiftRight]
  have hcard : card Y = card X := card_shiftRight hX fun y hy => by have := hmin y hy; omega
  have hR : Y ∈ rulers n (card X) := by
    rw [← hcard]
    apply mem_sidonWithMin hY (bnd_allMask hn)
    · intro i hi; rw [testBit_allMask]; have := hsub _ ((hYb i).1 hi); have := hmin _ ((hYb i).1 hi); omega
    · exact (hS.shift s).mono fun x hx => (hYb x).1 hx
    · rw [hYb]; rw [show s + 1 = lowest X by omega]; exact hq
    · intro y hy; have := hmin _ ((hYb y).1 hy); omega
  simp only [sidonOfSize, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨Y, hR, s, ?_, ?_⟩
  · have : highest Y ≤ n - s := highest_le hY fun y hy => by have := hsub _ ((hYb y).1 hy); omega
    have := (hsub _ hq).2
    omega
  · apply eq_of_testBit; intro i
    rw [Nat.testBit_shiftLeft]
    by_cases hi : s ≤ i
    · simp only [hi, decide_true, Bool.true_and]
      have := hYb (i - s); rw [show s + (i - s) = i by omega] at this
      cases h1 : Y.testBit (i - s) <;> cases h2 : X.testBit i <;> simp_all
    · simp only [show ¬ (i ≥ s) by omega, decide_false, Bool.false_and]
      cases h2 : X.testBit i
      · rfl
      · have := hmin i h2; omega

end Stats.SidonRamsey
