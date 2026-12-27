import Stats.SidonRamsey.Rules.Endpoints
import Stats.SidonRamsey.Rules.Limits

/-!
# The class of least span first

`sf` decides whether `R` splits into Sidon sets with sizes `need` by choosing the classes in key order (span, then mask).
A class `X` of span `b` is tried only if, with `m` classes left, `b ≤ γ_m(R)`, `m b ≤ Δ_m(R)` and `b ≤ γ_{m-1}(R \ X)`,
where `γ_m` and `Δ_m` are the minimum and the sum of the `m` differences between the largest and the smallest points.

`sf_iff`: the answer is right, both ways, if `cand R need` lists exactly the Sidon subsets of `R` with a size in `need`.
-/

namespace Stats.SidonRamsey

variable {N : Nat}

/-- `Y` comes after `X` in key order. The empty set comes before every other set. -/
def After (N X Y : Nat) : Prop := spanP N X < spanP N Y ∨ (spanP N X = spanP N Y ∧ X < Y)

instance (N X Y : Nat) : Decidable (After N X Y) := inferInstanceAs (Decidable (_ ∨ _))

/-- `b ≤ γ_m(R)`. -/
def gammaB (N m R b : Nat) : Bool :=
  (List.range m).all fun i => b ≤ (pts N R).getD ((pts N R).length - m + i) 0 - (pts N R).getD i 0

/-- `Δ_m(R)`. -/
def deltaP (N m R : Nat) : Nat := ((pts N R).drop ((pts N R).length - m)).sum - ((pts N R).take m).sum

/-- The procedure. The first argument is the number of classes; `X0` is the class chosen last. -/
def sf (N : Nat) (cand : Nat → List Nat → List Nat) : Nat → Nat → List Nat → Nat → Bool
  | 0, _, _, _ => false
  | 1, R, _, _ => sidonB N R
  | m + 2, R, need, X0 => (cand R need).any fun X =>
      decide (After N X0 X) && gammaB N (m + 2) R (spanP N X) && decide ((m + 2) * spanP N X ≤ deltaP N (m + 2) R) &&
        gammaB N (m + 1) (sdiff R X) (spanP N X) && sf N cand (m + 1) (sdiff R X) (need.erase (size N X)) X

theorem Below.sdiff {R : Nat} (h : Below N R) (X : Nat) : Below N (sdiff R X) :=
  h.mono fun i hi => by rw [testBit_sdiff, Bool.and_eq_true] at hi; exact hi.1

theorem After.trans {X Y Z : Nat} (h1 : After N X Y) (h2 : After N Y Z) : After N X Z := by
  unfold After at *; omega

/-- A nonempty list has a first member in key order. -/
theorem exists_first : ∀ l : List Nat, l ≠ [] → ∃ X ∈ l, ∀ Y ∈ l, Y = X ∨ After N X Y
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun Y hY => Or.inl (by simpa using hY)⟩
  | a :: b :: l, _ => by
    obtain ⟨X, hX, h⟩ := exists_first (b :: l) (by simp)
    by_cases ha : After N a X
    · refine ⟨a, List.mem_cons_self, fun Y hY => ?_⟩
      rcases List.mem_cons.1 hY with rfl | hY
      · exact Or.inl rfl
      · rcases h Y hY with rfl | h
        · exact Or.inr ha
        · exact Or.inr (ha.trans h)
    · refine ⟨X, List.mem_cons_of_mem _ hX, fun Y hY => ?_⟩
      rcases List.mem_cons.1 hY with rfl | hY
      · unfold After at *; omega
      · exact h Y hY

/-- The endpoints of the classes of a partition of `R` are a family for the points of `R`. -/
theorem family_of_isPart {R : Nat} {cs : List Nat} (h : IsPart R cs) (hpos : ∀ c ∈ cs, 0 < size N c) :
    Family (pts N R) (pts N R) (cs.map fun c => (loP N c, hiP N c)) where
  sortedY := pts_sorted N R
  sortedZ := pts_sorted N R
  nodupLo := by
    rw [List.map_map, List.Nodup, List.pairwise_map]
    exact h.1.imp_of_mem fun {c d} hc hd h e => disj_iff.1 h (loP N c)
      ⟨(mem_pts.1 (loP_mem (hpos c hc))).2, by
        have e : loP N c = loP N d := e
        rw [e]; exact (mem_pts.1 (loP_mem (hpos d hd))).2⟩
  nodupHi := by
    rw [List.map_map, List.Nodup, List.pairwise_map]
    exact h.1.imp_of_mem fun {c d} hc hd h e => disj_iff.1 h (hiP N c)
      ⟨(mem_pts.1 (hiP_mem (hpos c hc))).2, by
        have e : hiP N c = hiP N d := e
        rw [e]; exact (mem_pts.1 (hiP_mem (hpos d hd))).2⟩
  memLo := fun p hp => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
    have := mem_pts.1 (loP_mem (hpos c hc))
    exact mem_pts.2 ⟨this.1, h.subset hc _ this.2⟩
  memHi := fun p hp => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
    have := mem_pts.1 (hiP_mem (hpos c hc))
    exact mem_pts.2 ⟨this.1, h.subset hc _ this.2⟩

/-- If `m` classes of span at least `b` partition `R`, then `b ≤ γ_m(R)`. -/
theorem gammaB_of_isPart {R b : Nat} {cs : List Nat} (h : IsPart R cs) (hpos : ∀ c ∈ cs, 0 < size N c)
    (hb : ∀ c ∈ cs, b ≤ spanP N c) : gammaB N cs.length R b = true := by
  have fam := family_of_isPart h hpos
  simp only [gammaB, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  intro i hi
  have hi' : i < (cs.map fun c => (loP N c, hiP N c)).length := by simpa using hi
  obtain ⟨p, hp, h1⟩ := fam.exists_short hi'
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  have h2 := hb c hc
  have hl := fam.lenY
  simp only [List.length_map] at h1 hl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega)]
  exact Nat.le_trans h2 h1

/-- If `m` classes of span at least `b` partition `R`, then `m b ≤ Δ_m(R)`. -/
theorem deltaP_of_isPart {R b : Nat} {cs : List Nat} (h : IsPart R cs) (hpos : ∀ c ∈ cs, 0 < size N c)
    (hb : ∀ c ∈ cs, b ≤ spanP N c) : cs.length * b ≤ deltaP N cs.length R := by
  have h1 := (family_of_isPart h hpos).sum_span_le fun p hp => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp; exact loP_le (hiP_mem (hpos c hc))
  have h2 := sum_ge_mul (ys := cs.map (spanP N)) (a := b) fun y hy => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy; exact hb c hc
  rw [List.map_map, List.length_map] at h1
  rw [List.length_map] at h2
  have e : ((fun c : Nat × Nat => c.2 - c.1) ∘ fun c => (loP N c, hiP N c)) = spanP N := rfl
  rw [e] at h1
  unfold deltaP; omega

/-- **Shortest first, no yes-instance is refuted.** `cand R need` must contain every Sidon subset of `R` with a size in
`need`. -/
theorem sf_complete {cand : Nat → List Nat → List Nat}
    (hcand : ∀ R need X, Below N R → (∀ i, X.testBit i = true → R.testBit i = true) → SidonM X → size N X ∈ need →
      X ∈ cand R need) :
    ∀ (cs : List Nat) (R : Nat) (need : List Nat) (X0 : Nat), Below N R → cs ≠ [] →
      (∀ t ∈ need, 0 < t) →
      (cs.map (size N)).Perm need → IsPart R cs → (∀ c ∈ cs, SidonM c) → (∀ c ∈ cs, After N X0 c) →
      sf N cand cs.length R need X0 = true := by
  intro cs
  generalize hm : cs.length = m
  induction m generalizing cs with
  | zero => intro R need X0 _ h; exact absurd (List.length_eq_zero_iff.1 hm) h
  | succ m ih =>
    intro R need X0 hN hne hpos hp hR hS hX0
    have hpos' : ∀ c ∈ cs, 0 < size N c := fun c hc => hpos _ (hp.mem_iff.1 (List.mem_map_of_mem hc))
    cases m with
    | zero =>
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hm
      have e : c = R := by have := hR.2; simpa [unionOf] using this
      subst e
      exact sidonB_of_sidon (hS c (by simp))
    | succ m =>
      obtain ⟨X, hX, hfirst⟩ := exists_first (N := N) cs hne
      have hperm := List.perm_cons_erase hX
      have hR' := hR.perm hperm
      have hlen : (cs.erase X).length = m + 1 := by rw [List.length_erase_of_mem hX, hm]; rfl
      have hsub : ∀ c ∈ cs.erase X, c ∈ cs := fun c h => List.mem_of_mem_erase h
      have hb : ∀ c ∈ cs, spanP N X ≤ spanP N c := fun c hc => by
        rcases hfirst c hc with rfl | h
        · exact Nat.le_refl _
        · unfold After at h; omega
      have g1 := gammaB_of_isPart hR hpos' hb
      have g2 := deltaP_of_isPart hR hpos' hb
      have g3 := gammaB_of_isPart hR'.tail (fun c hc => hpos' c (hsub c hc)) fun c hc => hb c (hsub c hc)
      rw [hm] at g1 g2; rw [hlen] at g3
      have hneed : size N X ∈ need := hp.mem_iff.1 (List.mem_map_of_mem hX)
      have hp' : ((cs.erase X).map (size N)).Perm (need.erase (size N X)) :=
        (((hperm.map (size N)).symm.trans hp).trans (List.perm_cons_erase hneed)).cons_inv
      have hrec := ih (cs.erase X) hlen (sdiff R X) (need.erase (size N X)) X (hN.sdiff X)
        (by intro e; rw [e] at hlen; simp at hlen) (fun t ht => hpos t (List.mem_of_mem_erase ht)) hp' hR'.tail
        (fun c hc => hS c (hsub c hc)) fun c hc =>
          (hfirst c (hsub c hc)).resolve_left (hR'.ne_of_size hc (hpos' X hX))
      simp only [sf, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨X, hcand R need X hN (hR.subset hX) (hS X hX) hneed, ⟨⟨⟨hX0 X hX, g1⟩, g2⟩, g3⟩, hrec⟩

/-- A yes of the procedure is a split. -/
theorem splitsN_of_sf {cand : Nat → List Nat → List Nat}
    (hcand : ∀ R need, Below N R → ∀ X ∈ cand R need, (∀ i, X.testBit i = true → R.testBit i = true) ∧ SidonM X ∧ size N X ∈ need) :
    ∀ (m R : Nat) (need : List Nat) (X0 : Nat), Below N R → need.length = m → size N R = need.sum →
      sf N cand m R need X0 = true → SplitsN N R need
  | 0, _, _, _, _, _, _, h => by simp [sf] at h
  | 1, R, need, _, hR, hl, hs, h => by
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hl
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hs
    refine ⟨[R], by simp [hs], ⟨by simp, by simp [unionOf]⟩, fun c hc => ?_⟩
    rw [List.mem_singleton.1 hc]; exact (sidonB_iff hR).1 h
  | m + 2, R, need, X0, hR, hl, hs, h => by
    simp only [sf, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨X, hX, _, h⟩ := h
    obtain ⟨h1, h2, h3⟩ := hcand R need hR X hX
    have hsz : size N R = size N X + size N (sdiff R X) := by
      have := wsum_or (N := N) (w := fun _ => 1) (disj_sdiff R X)
      rwa [or_sdiff h1] at this
    have hsum := (List.perm_cons_erase h3).sum_nat
    simp only [List.sum_cons] at hsum
    obtain ⟨cs, c1, c2, c3⟩ := splitsN_of_sf hcand (m + 1) (sdiff R X) (need.erase (size N X)) X
      (hR.sdiff X)
      (by rw [List.length_erase_of_mem h3, hl]; rfl) (by omega) h
    refine ⟨X :: cs, (c1.cons _).trans (List.perm_cons_erase h3).symm, ⟨List.pairwise_cons.2 ⟨fun c hc => ?_, c2.1⟩, ?_⟩,
      fun c hc => ?_⟩
    · rw [disj_iff]; intro i ⟨hi, hj⟩
      exact disj_iff.1 (disj_sdiff R X) i ⟨hi, c2.subset hc i hj⟩
    · have : unionOf (X :: cs) = X ||| unionOf cs := rfl
      rw [this, c2.2, or_sdiff h1]
    · rcases List.mem_cons.1 hc with rfl | hc
      · exact h2
      · exact c3 c hc

theorem after_zero {X : Nat} (h : 0 < size N X) : After N 0 X := by
  have hX : 0 < X := by
    rcases Nat.eq_zero_or_pos X with rfl | hX
    · simp [size, wsum_zero] at h
    · exact hX
  have h0 : spanP N 0 = 0 := by
    have : pts N 0 = [] := by simp [pts]
    simp [spanP, hiP, loP, this]
  unfold After; rw [h0]; omega

/-- **Shortest first.** The procedure decides whether `R` splits into Sidon sets with the sizes `need`, if `cand` lists
exactly the Sidon subsets of `R` with a size in `need`. -/
theorem sf_iff {cand : Nat → List Nat → List Nat}
    (hcand : ∀ R need X, Below N R → (X ∈ cand R need ↔
      (∀ i, X.testBit i = true → R.testBit i = true) ∧ SidonM X ∧ size N X ∈ need))
    {R : Nat} {need : List Nat} (hR : Below N R) (hne : need ≠ []) (hpos : ∀ t ∈ need, 0 < t)
    (hs : size N R = need.sum) : sf N cand need.length R need 0 = true ↔ SplitsN N R need := by
  constructor
  · exact splitsN_of_sf (fun R need hR X hX => (hcand R need X hR).1 hX) _ R need 0 hR rfl hs
  · rintro ⟨cs, h1, h2, h3⟩
    have hlen : cs.length = need.length := by simpa using h1.length_eq
    rw [← hlen]
    refine sf_complete (fun R need X hR a b c => (hcand R need X hR).2 ⟨a, b, c⟩) cs R need 0 hR ?_ hpos h1 h2 h3 fun c hc =>
      after_zero (hpos _ (h1.mem_iff.1 (List.mem_map_of_mem hc)))
    rintro rfl; exact hne (List.length_eq_zero_iff.1 hlen.symm)

/-- One list of candidates that will do. -/
def sidonSubs (N R : Nat) (need : List Nat) : List Nat := (subs N (pts N R) 0).filter fun X => need.contains (size N X)

theorem mem_sidonSubs {R X : Nat} {need : List Nat} (hR : Below N R) :
    X ∈ sidonSubs N R need ↔ (∀ i, X.testBit i = true → R.testBit i = true) ∧ SidonM X ∧ size N X ∈ need := by
  simp only [sidonSubs, List.mem_filter, List.contains_iff_mem]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := of_mem_subs (pts N R) 0 (fun p hp => (mem_pts.1 hp).1) (fun i hi => by simp at hi) sidonM_zero h1
    exact ⟨fun i hi => hR.mem_pts.1 ((h4 i hi).resolve_left (by simp)), h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨mem_subs_of h2 _ _ (fun i hi => by simp at hi) fun i hi => Or.inr (hR.mem_pts.2 (h1 i hi)), h3⟩

/-- The procedure with this list decides the question, with nothing left to assume. -/
theorem sf_sidonSubs_iff {R : Nat} {need : List Nat} (hR : Below N R) (hne : need ≠ []) (hpos : ∀ t ∈ need, 0 < t)
    (hs : size N R = need.sum) : sf N (sidonSubs N) need.length R need 0 = true ↔ SplitsN N R need :=
  sf_iff (fun _ _ _ hR => mem_sidonSubs hR) hR hne hpos hs

end Stats.SidonRamsey
