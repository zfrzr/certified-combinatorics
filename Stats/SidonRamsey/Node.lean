import Stats.SidonRamsey.Leaf

/-!
# Packing nodes: semantics and the prune lemmas
-/

namespace Stats.SidonRamsey

/-! ## Full classes with checked `lo`/`hi` -/

theorem fsOK_spec {n : Nat} {x : FS} (h : fsOK n x = true) :
    x.m.testBit x.lo = true ∧ x.m.testBit x.hi = true ∧ 1 ≤ x.lo ∧ x.lo ≤ x.hi ∧ x.hi ≤ n ∧
      ∀ i, x.m.testBit i = true → x.lo ≤ i ∧ i ≤ x.hi := by
  simp only [fsOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun i hi => ⟨?_, ?_⟩⟩
  · rcases Nat.lt_or_ge i x.lo with hlt | hge
    · have := congrArg (fun y => y.testBit i) h7
      simp only [Nat.testBit_mod_two_pow, Nat.zero_testBit] at this
      simp [hlt, hi] at this
    · exact hge
  · rcases Nat.lt_or_ge x.hi i with hlt | hge
    · have := congrArg (fun y => y.testBit (i - (x.hi + 1))) h6
      simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at this
      rw [show x.hi + 1 + (i - (x.hi + 1)) = i by omega, hi] at this; exact absurd this (by decide)
    · exact hge

theorem fs_bnd {n : Nat} (hn : n < W) {x : FS} (h : fsOK n x = true) : Bnd x.m := by
  intro i hi
  cases hx : x.m.testBit i
  · rfl
  · have := ((fsOK_spec h).2.2.2.2.2 i hx).2; have := (fsOK_spec h).2.2.2.2.1; omega

/-- Two disjoint full classes have different least and different largest points. -/
theorem lo_ne_of_disj {n : Nat} {x y : FS} (hx : fsOK n x = true) (hy : fsOK n y = true)
    (h : x.m &&& y.m = 0) : x.lo ≠ y.lo ∧ x.hi ≠ y.hi := by
  constructor
  · intro e; exact disj_iff.1 h x.lo ⟨(fsOK_spec hx).1, e ▸ (fsOK_spec hy).1⟩
  · intro e; exact disj_iff.1 h x.hi ⟨(fsOK_spec hx).2.1, e ▸ (fsOK_spec hy).2.1⟩

/-- Pairwise disjoint checked full classes. -/
def PD (xs : List FS) : Prop := (xs.map (·.m)).Pairwise (fun a b => a &&& b = 0)

theorem PD.lo_nodup {n : Nat} {xs : List FS} (hd : PD xs) (hok : ∀ x ∈ xs, fsOK n x = true) :
    (xs.map (·.lo)).Nodup := by
  unfold PD at hd
  rw [List.pairwise_map] at hd
  rw [List.Nodup, List.pairwise_map]
  exact hd.imp_of_mem fun ha hb h => (lo_ne_of_disj (hok _ ha) (hok _ hb) h).1

theorem PD.hi_nodup {n : Nat} {xs : List FS} (hd : PD xs) (hok : ∀ x ∈ xs, fsOK n x = true) :
    (xs.map (·.hi)).Nodup := by
  unfold PD at hd
  rw [List.pairwise_map] at hd
  rw [List.Nodup, List.pairwise_map]
  exact hd.imp_of_mem fun ha hb h => (lo_ne_of_disj (hok _ ha) (hok _ hb) h).2

/-! ## Minima / maxima masks -/

theorem testBit_minMask (P : List FS) (i : Nat) : (minMask P).testBit i = true ↔ ∃ c ∈ P, c.lo = i := by
  induction P with
  | nil => simp [minMask]
  | cons c P ih =>
    simp only [minMask, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq, ih]; simp

theorem testBit_maxMask (P : List FS) (i : Nat) : (maxMask P).testBit i = true ↔ ∃ c ∈ P, c.hi = i := by
  induction P with
  | nil => simp [maxMask]
  | cons c P ih =>
    simp only [maxMask, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq, ih]; simp

theorem lo_mem_minMask {n : Nat} (hn : n < W) {P : List FS} (hok : ∀ x ∈ P, fsOK n x = true)
    {x : FS} (hx : x ∈ P) : x.lo ∈ elems (minMask P) := by
  rw [mem_elems]
  exact ⟨by have := (fsOK_spec (hok x hx)).2.2.2.1; have := (fsOK_spec (hok x hx)).2.2.2.2.1; omega,
    (testBit_minMask P _).2 ⟨x, hx, rfl⟩⟩

theorem hi_mem_maxMask {n : Nat} (hn : n < W) {P : List FS} (hok : ∀ x ∈ P, fsOK n x = true)
    {x : FS} (hx : x ∈ P) : x.hi ∈ elems (maxMask P) := by
  rw [mem_elems]
  exact ⟨by have := (fsOK_spec (hok x hx)).2.2.2.2.1; omega, (testBit_maxMask P _).2 ⟨x, hx, rfl⟩⟩

/-! ## P2 and the span budget -/

/-- `r` pairwise disjoint candidates force `r` distinct minima and maxima. -/
theorem not_p2 {n : Nat} (hn : n < W) {P xs : List FS} (hok : ∀ x ∈ P, fsOK n x = true)
    (hsub : xs.Sublist P) (hd : PD xs) : (bounds n P xs.length).p2 xs.length = false := by
  have hok' : ∀ x ∈ xs, fsOK n x = true := fun x hx => hok x (hsub.subset hx)
  have h1 := List.Nodup.length_le_of_subset (hd.lo_nodup hok') (fun a ha => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha; exact lo_mem_minMask hn hok (hsub.subset hx))
  have h2 := List.Nodup.length_le_of_subset (hd.hi_nodup hok') (fun a ha => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha; exact hi_mem_maxMask hn hok (hsub.subset hx))
  simp only [List.length_map] at h1 h2
  have e1 : (bounds n P xs.length).nmin = (elems (minMask P)).length := rfl
  have e2 : (bounds n P xs.length).nmax = (elems (maxMask P)).length := rfl
  simp only [Bounds.p2, e1, e2, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem sum_span_add {n : Nat} {xs : List FS} (hok : ∀ x ∈ xs, fsOK n x = true) :
    (xs.map FS.span).sum + (xs.map (·.lo)).sum = (xs.map (·.hi)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := ih (fun y hy => hok y (List.mem_cons_of_mem _ hy))
    have := (fsOK_spec (hok x List.mem_cons_self)).2.2.2.1
    simp only [FS.span]; omega

/-- The span budget: `r` pairwise disjoint candidates have span sum `≤ top - bot`. -/
theorem span_sum_le_budget {n : Nat} (hn : n < W) {P xs : List FS} (hok : ∀ x ∈ P, fsOK n x = true)
    (hsub : xs.Sublist P) (hd : PD xs) :
    (xs.map FS.span).sum ≤ (bounds n P xs.length).top - (bounds n P xs.length).bot := by
  have hok' : ∀ x ∈ xs, fsOK n x = true := fun x hx => hok x (hsub.subset hx)
  have hlo := lowSum_le (n + 1) xs.length id (hd.lo_nodup hok') (fun a ha => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha; exact lo_mem_minMask hn hok (hsub.subset hx))
    (by simp)
  have hhi := le_topSum (n + 1) xs.length id (hd.hi_nodup hok') (fun a ha => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha; exact hi_mem_maxMask hn hok (hsub.subset hx))
    (by simp) (fun a ha => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      have := (fsOK_spec (hok' x hx)).2.2.2.2.1; simp; omega)
  simp only [List.map_map, Function.comp_def, id] at hlo hhi
  have := sum_span_add hok'
  have e1 : (bounds n P xs.length).bot = lowSum (n + 1) xs.length id (elems (minMask P)) := rfl
  have e2 : (bounds n P xs.length).top = topSum (n + 1) xs.length id (elems (maxMask P)) := rfl
  rw [e1, e2]
  omega

end Stats.SidonRamsey

namespace Stats.SidonRamsey

/-! ## Least span per minimum (P3) -/

theorem nodup_of_map {α β} (f : α → β) {l : List α} (h : (l.map f).Nodup) : l.Nodup := by
  rw [List.Nodup, List.pairwise_map] at h
  exact h.imp fun hne e => hne (congrArg f e)

def lsStep (acc : Nat × List (Nat × Nat)) (c : FS) : Nat × List (Nat × Nat) :=
  if acc.1.testBit c.lo then acc else (acc.1 ||| bit c.lo, (c.lo, c.span) :: acc.2)

theorem leastSpans_eq (P : List FS) : leastSpans P = (P.foldl lsStep (0, [])).2 := rfl

structure LSInv (P pre : List FS) (acc : Nat × List (Nat × Nat)) : Prop where
  mask : ∀ i, acc.1.testBit i = true ↔ ∃ s, (i, s) ∈ acc.2
  nodup : (acc.2.map Prod.fst).Nodup
  cover : ∀ c ∈ pre, ∃ s, (c.lo, s) ∈ acc.2
  least : ∀ p ∈ acc.2, ∀ c ∈ P, c.lo = p.1 → p.2 ≤ c.span

theorem lsInv_foldl {P : List FS} (hs : P.Pairwise (fun a b => a.span ≤ b.span)) :
    ∀ (post pre : List FS) (acc : Nat × List (Nat × Nat)), pre ++ post = P → LSInv P pre acc →
      LSInv P P (post.foldl lsStep acc) := by
  intro post
  induction post with
  | nil => intro pre acc e h; simp at e; subst e; simpa using h
  | cons c post ih =>
    intro pre acc e h
    rw [List.foldl_cons]
    apply ih (pre ++ [c]) _ (by rw [← e]; simp)
    unfold lsStep
    split
    · rename_i hc
      obtain ⟨s, hs'⟩ := (h.mask c.lo).1 hc
      exact ⟨h.mask, h.nodup, fun c' hc' => by
        rcases List.mem_append.1 hc' with hc' | hc'
        · exact h.cover c' hc'
        · simp at hc'; subst hc'; exact ⟨s, hs'⟩, h.least⟩
    · rename_i hc
      have hnot : ∀ s, (c.lo, s) ∉ acc.2 := fun s hm => hc ((h.mask c.lo).2 ⟨s, hm⟩)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        simp only [Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq, h.mask, List.mem_cons,
          Prod.mk.injEq]
        constructor
        · rintro (⟨s, hs'⟩ | rfl)
          · exact ⟨s, Or.inr hs'⟩
          · exact ⟨c.span, Or.inl ⟨rfl, rfl⟩⟩
        · rintro ⟨s, ⟨rfl, rfl⟩ | hs'⟩
          · exact Or.inr rfl
          · exact Or.inl ⟨s, hs'⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, h.nodup⟩
        obtain ⟨p, hp, hp1⟩ := List.mem_map.1 hm
        exact hnot p.2 (by rw [← hp1]; exact hp)
      · intro c' hc'
        rcases List.mem_append.1 hc' with hc' | hc'
        · obtain ⟨s, hs'⟩ := h.cover c' hc'; exact ⟨s, List.mem_cons_of_mem _ hs'⟩
        · simp at hc'; subst hc'; exact ⟨c'.span, List.mem_cons_self⟩
      · intro p hp c' hc' hlo
        rcases List.mem_cons.1 hp with rfl | hp
        · -- c' has the same minimum as c, so it is not in pre: it is c or comes after c
          have hnpre : c' ∉ pre := fun hm => by
            obtain ⟨s, hs'⟩ := h.cover c' hm; rw [hlo] at hs'; exact hnot s hs'
          rw [← e] at hc' hs
          rcases List.mem_append.1 hc' with hc' | hc'
          · exact absurd hc' hnpre
          · rcases List.mem_cons.1 hc' with rfl | hc'
            · exact Nat.le_refl _
            · rw [List.pairwise_append] at hs
              exact List.rel_of_pairwise_cons hs.2.1 hc'
        · exact h.least p hp c' hc' hlo

theorem leastSpans_spec {P : List FS} (hs : P.Pairwise (fun a b => a.span ≤ b.span)) :
    ((leastSpans P).map Prod.fst).Nodup ∧
      (∀ x ∈ P, ∃ s, (x.lo, s) ∈ leastSpans P) ∧
      (∀ p ∈ leastSpans P, ∀ c ∈ P, c.lo = p.1 → p.2 ≤ c.span) := by
  have h := lsInv_foldl hs P [] (0, []) rfl ⟨fun i => by simp, by simp, by simp, by simp⟩
  rw [leastSpans_eq]
  exact ⟨h.nodup, h.cover, h.least⟩

open Classical in
/-- P3: the span sum of `r` pairwise disjoint candidates is at least `low`. -/
theorem low_le_span_sum {n : Nat} (_hn : n < W) {P xs : List FS} (hok : ∀ x ∈ P, fsOK n x = true)
    (hs : P.Pairwise (fun a b => a.span ≤ b.span)) (hsub : xs.Sublist P) (hd : PD xs) :
    (bounds n P xs.length).low ≤ (xs.map FS.span).sum := by
  have hok' : ∀ x ∈ xs, fsOK n x = true := fun x hx => hok x (hsub.subset hx)
  obtain ⟨hnd, hcov, hleast⟩ := leastSpans_spec hs
  let g : FS → Nat × Nat := fun x =>
    if h : ∃ s, (x.lo, s) ∈ leastSpans P then (x.lo, Classical.choose h) else (x.lo, 0)
  have hg : ∀ x ∈ xs, g x ∈ leastSpans P ∧ (g x).1 = x.lo := fun x hx => by
    have h := hcov x (hsub.subset hx)
    simp only [g, dite_eq_left h]
    exact ⟨Classical.choose_spec h, trivial⟩
  have hzs : ((xs.map g).map Prod.fst) = xs.map (·.lo) := by
    rw [List.map_map]; apply List.map_congr_left; intro x hx; exact (hg x hx).2
  have hnd' : (xs.map g).Nodup := nodup_of_map Prod.fst (by rw [hzs]; exact hd.lo_nodup hok')
  have hlow := lowSum_le (n + 1) xs.length Prod.snd hnd' (fun p hp => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp; exact (hg x hx).1) (by simp)
  have e : (bounds n P xs.length).low = lowSum (n + 1) xs.length Prod.snd (leastSpans P) := rfl
  rw [e]
  refine Nat.le_trans hlow ?_
  rw [List.map_map]
  apply sum_map_le
  intro x hx
  exact hleast (g x) (hg x hx).1 x (hsub.subset hx) (hg x hx).2.symm

end Stats.SidonRamsey
