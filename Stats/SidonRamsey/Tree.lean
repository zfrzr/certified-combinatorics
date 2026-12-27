import Stats.SidonRamsey.Node

/-!
# Soundness of node records, clique enumeration and branch records
-/

namespace Stats.SidonRamsey

def unionFS (l : List FS) : Nat := unionOf (l.map (·.m))

theorem unionFS_cons (x : FS) (l : List FS) : unionFS (x :: l) = x.m ||| unionFS l := rfl

theorem unionFS_nil : unionFS [] = 0 := rfl

theorem sdiff_sdiff (A a b : Nat) : sdiff (sdiff A a) b = sdiff A (a ||| b) := by
  apply eq_of_testBit; intro i; simp [Nat.testBit_or, Bool.not_or, Bool.and_assoc]

theorem sdiff_zero (A : Nat) : sdiff A 0 = A := by
  apply eq_of_testBit; intro i; simp

/-- Facts about the per-profile context. -/
structure CtxOK (c : Ctx) : Prop where
  hn : c.n < W
  all : c.all = allMask c.n
  pos : ∀ t ∈ c.need, 0 < t
  sumT : c.sumT = c.need.sum

/-- Node invariants: checked candidates, disjoint from `U`, spans non-decreasing. -/
structure Good (c : Ctx) (cand : List FS) (U : Nat) : Prop where
  fs : ∀ x ∈ cand, fsOK c.n x = true
  disjU : ∀ x ∈ cand, x.m &&& U = 0
  sorted : cand.Pairwise (fun a b => a.span ≤ b.span)

/-- The node `(cand, U, NF)` has a completion: `NF` pairwise disjoint candidates (in list order) and a
split of the remaining points into Sidon sets of the short sizes. -/
def Completion (c : Ctx) (cand : List FS) (U NF : Nat) : Prop :=
  ∃ xs : List FS, xs.Sublist cand ∧ xs.length = NF ∧ PD xs ∧
    Splits (sdiff (sdiff c.all U) (unionFS xs)) c.need

theorem bnd_all {c : Ctx} (cok : CtxOK c) : Bnd c.all := cok.all ▸ bnd_allMask cok.hn

theorem leafNo_sound {c : Ctx} (cok : CtxOK c) {R : Nat} (hR : Bnd R) (h : c.leafNo R = true) :
    ¬ Splits R c.need := by
  apply not_splits_of_feas cok.pos hR
  simpa [Ctx.leafNo] using h

/-! ## Lists sorted by span -/

theorem span_ge_head {x : FS} {rest xs : List FS} (hs : (x :: rest).Pairwise (fun a b => a.span ≤ b.span))
    (hsub : xs.Sublist (x :: rest)) : ∀ y ∈ xs, x.span ≤ y.span := by
  intro y hy
  rcases List.mem_cons.1 (hsub.subset hy) with rfl | hy'
  · exact Nat.le_refl _
  · exact List.rel_of_pairwise_cons hs hy'

theorem sum_ge_len_mul {xs : List FS} {m : Nat} (h : ∀ y ∈ xs, m ≤ y.span) :
    xs.length * m ≤ (xs.map FS.span).sum := by
  have := sum_ge_mul (ys := xs.map FS.span) (a := m) (by
    intro v hv; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv; exact h y hy)
  simpa using this

/-- One element plus the others, each at least `m`. -/
theorem span_add_le_sum {xs : List FS} {m : Nat} (h : ∀ y ∈ xs, m ≤ y.span) {y : FS} (hy : y ∈ xs) :
    y.span + (xs.length - 1) * m ≤ (xs.map FS.span).sum := by
  induction xs with
  | nil => simp at hy
  | cons z zs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
    rcases List.mem_cons.1 hy with rfl | hy'
    · have := sum_ge_len_mul (xs := zs) fun w hw => h w (List.mem_cons_of_mem _ hw); omega
    · have h1 := ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) hy'
      have h2 := h z List.mem_cons_self
      cases zs with
      | nil => simp at hy'
      | cons _ _ => simp only [List.length_cons, Nat.add_sub_cancel] at h1 ⊢; rw [Nat.succ_mul]; omega

/-- A sublist all of whose elements satisfy a span-monotone predicate lies in the `takeWhile`. -/
theorem sublist_takeWhile {p : FS → Bool} (hp : ∀ a b : FS, a.span ≤ b.span → p b = true → p a = true) :
    ∀ {l ys : List FS}, l.Pairwise (fun a b => a.span ≤ b.span) → ys.Sublist l → (∀ y ∈ ys, p y = true) →
      ys.Sublist (l.takeWhile p)
  | [], ys, _, hsub, _ => by simp at hsub; subst hsub; simp
  | a :: l, ys, hs, hsub, hall => by
    by_cases ha : p a = true
    · rw [List.takeWhile_cons_of_pos ha]
      rcases List.sublist_cons_iff.1 hsub with h | ⟨ys', rfl, h⟩
      · exact (sublist_takeWhile hp (List.Pairwise.of_cons hs) h hall).cons _
      · exact (sublist_takeWhile hp (List.Pairwise.of_cons hs) h
          (fun y hy => hall y (List.mem_cons_of_mem _ hy))).cons_cons _
    · rw [List.takeWhile_cons_of_neg ha]
      cases ys with
      | nil => exact List.Sublist.slnil
      | cons y ys =>
        exfalso; apply ha
        have hy := hall y List.mem_cons_self
        exact hp a y (span_ge_head hs hsub y List.mem_cons_self) hy

theorem sublist_filter_of_all {p : FS → Bool} {ys l : List FS} (h : ys.Sublist l) (hall : ∀ y ∈ ys, p y = true) :
    ys.Sublist (l.filter p) := by
  have := h.filter p
  rwa [List.filter_eq_self.2 hall] at this

end Stats.SidonRamsey

namespace Stats.SidonRamsey

/-! ## Clique enumeration -/

/-- Hypotheses on a candidate list inside the clique enumeration. -/
def CL (c : Ctx) (P : List FS) : Prop :=
  (∀ x ∈ P, fsOK c.n x = true) ∧ P.Pairwise (fun a b => a.span ≤ b.span)

theorem CL.sublist {c : Ctx} {P Q : List FS} (h : CL c P) (hs : Q.Sublist P) : CL c Q :=
  ⟨fun x hx => h.1 x (hs.subset hx), h.2.sublist hs⟩

theorem PD.cons_inv {x : FS} {xs : List FS} (h : PD (x :: xs)) :
    (∀ y ∈ xs, x.m &&& y.m = 0) ∧ PD xs := by
  unfold PD at h ⊢
  simp only [List.map_cons, List.pairwise_cons, List.mem_map] at h
  exact ⟨fun y hy => h.1 _ ⟨y, hy, rfl⟩, h.2⟩

theorem PD.sublist {xs ys : List FS} (h : PD ys) (hs : xs.Sublist ys) : PD xs :=
  List.Pairwise.sublist (hs.map _) h

/-- The level iteration is sound if the sub-call is. -/
theorem cliqueIter_sound (c : Ctx) (r : Nat) (hr : 2 ≤ r) (sub : List FS → Nat → Nat → Bool)
    (hsub : ∀ Q l R' ys, sub Q l R' = true → CL c Q → Bnd R' → ys.Sublist Q → ys.length = r - 1 →
      PD ys → (ys.map FS.span).sum ≤ l → ¬ Splits (sdiff R' (unionFS ys)) c.need)
    (left R : Nat) (hR : Bnd R) :
    ∀ (P xs : List FS), cliqueIter r sub left R P = true → CL c P → xs.Sublist P → xs.length = r →
      PD xs → (xs.map FS.span).sum ≤ left → ¬ Splits (sdiff R (unionFS xs)) c.need := by
  intro P
  induction P with
  | nil => intro xs _ _ hs hl; simp at hs; subst hs; simp at hl; omega
  | cons x rest ih =>
    intro xs hit hP hs hl hpd hsum
    have hge := span_ge_head hP.2 hs
    simp only [cliqueIter] at hit
    by_cases hover : x.span * r > left
    · have := sum_ge_len_mul hge; rw [hl] at this; rw [Nat.mul_comm] at this; omega
    · rw [ite_eq_right hover, Bool.and_eq_true] at hit
      rcases List.sublist_cons_iff.1 hs with hs' | ⟨xs', rfl, hs'⟩
      · exact ih xs hit.2 (hP.sublist (List.sublist_cons_self _ _)) hs' hl hpd hsum
      · obtain ⟨hdx, hpd'⟩ := hpd.cons_inv
        simp only [List.length_cons] at hl
        simp only [List.map_cons, List.sum_cons] at hsum
        have hge' : ∀ y ∈ xs', x.span ≤ y.span := fun y hy => hge y (List.mem_cons_of_mem _ hy)
        -- xs' lies in Q
        have hQ : xs'.Sublist ((rest.takeWhile (·.span ≤ left - (r - 1) * x.span)).filter
            (fun y => disj x.m y.m)) := by
          apply sublist_filter_of_all
          · apply sublist_takeWhile (fun a b hab hb => by simp at hb ⊢; omega)
              (List.Pairwise.of_cons hP.2) hs'
            intro y hy
            have h1 := span_add_le_sum hge' hy
            simp only [decide_eq_true_eq]
            have h2 : (xs'.length - 1) * x.span + x.span = (r - 1) * x.span := by
              rw [← Nat.succ_mul]; congr 1; omega
            omega
          · intro y hy; rw [disj_eq_true]; exact hdx y hy
        have hlen := hQ.length_le
        have hcall := hit.1
        rw [Bool.or_eq_true, decide_eq_true_eq] at hcall
        rcases hcall with hc | hc
        · omega
        · have := hsub _ _ _ xs' hc
            (CL.sublist hP (List.Sublist.trans (List.filter_sublist)
              (List.Sublist.trans (List.takeWhile_sublist _) (List.sublist_cons_self _ _))))
            (bnd_sdiff hR) hQ (by omega) hpd' (by omega)
          rwa [sdiff_sdiff, ← unionFS_cons] at this

theorem cliqueOK_sound (c : Ctx) (cok : CtxOK c) :
    ∀ (rem : Nat) (P : List FS) (left R : Nat) (xs : List FS), cliqueOK c rem P left R = true →
      CL c P → Bnd R → xs.Sublist P → xs.length = rem → PD xs → (xs.map FS.span).sum ≤ left →
      ¬ Splits (sdiff R (unionFS xs)) c.need := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
  intro P left R xs hok hP hR hs hl hpd hsum
  match rem, hok with
  | 0, hok => simp [cliqueOK] at hok
  | 1, hok =>
    simp only [cliqueOK, List.all_eq_true] at hok
    match xs, hl with
    | [x], _ =>
      have := leafNo_sound cok (bnd_sdiff hR) (hok x (hs.subset List.mem_cons_self))
      simpa [unionFS_cons, unionFS_nil] using this
  | rem + 2, hok =>
    have hsubOK : ∀ Q l R' ys, cliqueOK c (rem + 1) Q l R' = true → CL c Q → Bnd R' → ys.Sublist Q →
        ys.length = rem + 2 - 1 → PD ys → (ys.map FS.span).sum ≤ l →
        ¬ Splits (sdiff R' (unionFS ys)) c.need :=
      fun Q l R' ys h1 h2 h3 h4 h5 h6 h7 => ih (rem + 1) (by omega) Q l R' ys h1 h2 h3 h4 (by omega) h6 h7
    simp only [cliqueOK] at hok
    split at hok
    · -- at least three sets: bounds
      have hnp := not_p2 cok.hn hP.1 hs hpd
      have hbud := span_sum_le_budget cok.hn hP.1 hs hpd
      have hlow := low_le_span_sum cok.hn hP.1 hP.2 hs hpd
      rw [hl] at hnp hbud hlow
      rw [hnp] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      split at hok
      · omega
      · exact cliqueIter_sound c (rem + 2) (by omega) _ hsubOK _ R hR P xs hok hP hs hl hpd (by omega)
    · exact cliqueIter_sound c (rem + 2) (by omega) _ hsubOK left R hR P xs hok hP hs hl hpd hsum

end Stats.SidonRamsey

namespace Stats.SidonRamsey

/-! ## P4 and P5 -/

theorem perm_sum_eq {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => omega

theorem Splits.card_eq {R : Nat} {need : List Nat} (h : Splits R need) : card R = need.sum := by
  obtain ⟨cs, hp, hd, hu, _⟩ := h
  rw [← hu, card_unionOf hd, perm_sum_eq hp]

theorem foldr_eq_unionFS (P : List FS) : P.foldr (fun x m => x.m ||| m) 0 = unionFS P := by
  induction P with
  | nil => rfl
  | cons x P ih => simp only [List.foldr_cons, ih, unionFS_cons]

theorem testBit_unionFS (l : List FS) (i : Nat) :
    (unionFS l).testBit i = true ↔ ∃ x ∈ l, x.m.testBit i = true := by
  rw [unionFS, testBit_unionOf]
  constructor
  · rintro ⟨_, hc, hi⟩; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc; exact ⟨x, hx, hi⟩
  · rintro ⟨x, hx, hi⟩; exact ⟨x.m, List.mem_map_of_mem hx, hi⟩

/-- P4: points in no candidate must go to the short classes. -/
theorem p4_sound {c : Ctx} (cok : CtxOK c) {cand xs : List FS} {U : Nat} (hs : xs.Sublist cand)
    (hsp : Splits (sdiff (sdiff c.all U) (unionFS xs)) c.need) :
    card (sdiff (sdiff c.all U) (unionFS cand)) ≤ c.sumT := by
  rw [cok.sumT, ← hsp.card_eq]
  apply card_le_of_subset
  intro i hi
  simp only [testBit_sdiff, Bool.and_eq_true, Bool.not_eq_true'] at hi ⊢
  refine ⟨hi.1, ?_⟩
  cases h : (unionFS xs).testBit i
  · rfl
  · obtain ⟨x, hx, hxi⟩ := (testBit_unionFS xs i).1 h
    have := (testBit_unionFS cand i).2 ⟨x, hs.subset hx, hxi⟩
    rw [hi.2] at this; exact absurd this (by decide)

/-- P5: a vertex cover of the (min, max) graph with fewer than `NF` vertices rules out `NF` pairwise
disjoint candidates (König: they would form a matching). -/
theorem p5_sound {c : Ctx} (cok : CtxOK c) {cand xs : List FS} {cover : List Nat}
    (hok : ∀ x ∈ cand, fsOK c.n x = true) (hs : xs.Sublist cand) (hpd : PD xs)
    (hcov : coverOK cand xs.length cover = true) : False := by
  simp only [coverOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcov
  obtain ⟨hlen, hall⟩ := hcov
  let h : FS → Nat := fun x => if cover.contains x.lo then x.lo else x.hi + 128
  have hmem : ∀ x ∈ xs, h x ∈ cover := fun x hx => by
    have := hall x (hs.subset hx)
    simp only [h]
    split
    · rename_i hc; exact List.elem_iff.1 (by simpa using hc)
    · rename_i hc; simp only [Bool.or_eq_true, hc] at this; exact List.elem_iff.1 (by simpa using this)
  have hok' : ∀ x ∈ xs, fsOK c.n x = true := fun x hx => hok x (hs.subset hx)
  have hnd : (xs.map h).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    unfold PD at hpd; rw [List.pairwise_map] at hpd
    refine hpd.imp_of_mem fun {a b} ha hb hab => ?_
    have hne := lo_ne_of_disj (hok' a ha) (hok' b hb) hab
    have hla := (fsOK_spec (hok' a ha)).2.2.2.2.1; have hlb := (fsOK_spec (hok' b hb)).2.2.2.2.1
    have hla' := (fsOK_spec (hok' a ha)).2.2.2.1; have hlb' := (fsOK_spec (hok' b hb)).2.2.2.1
    have hn := cok.hn; simp only [W] at hn
    simp only [h]; split <;> split <;> omega
  have := List.Nodup.length_le_of_subset hnd (fun v hv => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact hmem x hx)
  simp at this; omega

end Stats.SidonRamsey

namespace Stats.SidonRamsey

/-! ## Node and branch records -/

theorem disj_or {a b d : Nat} (h1 : a &&& b = 0) (h2 : a &&& d = 0) : a &&& (b ||| d) = 0 := by
  rw [disj_iff] at h1 h2 ⊢
  intro i ⟨ha, hbd⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hbd
  rcases hbd with hb | hd
  · exact h1 i ⟨ha, hb⟩
  · exact h2 i ⟨ha, hd⟩

theorem sum_le_len_mul {xs : List FS} {m : Nat} (h : ∀ y ∈ xs, y.span ≤ m) :
    (xs.map FS.span).sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h x List.mem_cons_self; have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)); omega

theorem Good.sublist {c : Ctx} {cand Q : List FS} {U : Nat} (h : Good c cand U) (hs : Q.Sublist cand) :
    Good c Q U :=
  ⟨fun x hx => h.fs x (hs.subset hx), fun x hx => h.disjU x (hs.subset hx), h.sorted.sublist hs⟩

/-- The child of a branch node at candidate `x`. -/
theorem Good.child {c : Ctx} (_cok : CtxOK c) {x : FS} {rest : List FS} {U : Nat}
    (h : Good c (x :: rest) U) : Good c (rest.filter fun y => disj x.m y.m) (U ||| x.m) := by
  refine ⟨fun y hy => h.fs y (List.mem_cons_of_mem _ (List.mem_filter.1 hy).1), fun y hy => ?_,
    (List.Pairwise.of_cons h.sorted).sublist List.filter_sublist⟩
  have hy' := List.mem_filter.1 hy
  have h1 := h.disjU y (List.mem_cons_of_mem _ hy'.1)
  have h2 : y.m &&& x.m = 0 := disj_symm' ((disj_eq_true).1 hy'.2)
  exact disj_or h1 h2

theorem Completion.child {c : Ctx} {x : FS} {rest xs' : List FS} {U NF : Nat}
    (hs : xs'.Sublist rest) (hl : (x :: xs').length = NF) (hpd : PD (x :: xs'))
    (hsp : Splits (sdiff (sdiff c.all U) (unionFS (x :: xs'))) c.need) :
    Completion c (rest.filter fun y => disj x.m y.m) (U ||| x.m) (NF - 1) := by
  obtain ⟨hdx, hpd'⟩ := hpd.cons_inv
  refine ⟨xs', sublist_filter_of_all hs (fun y hy => disj_eq_true.2 (hdx y hy)),
    by simp at hl; omega, hpd', ?_⟩
  rwa [← sdiff_sdiff, sdiff_sdiff, ← unionFS_cons]

mutual

theorem nodeOK_sound (c : Ctx) (cok : CtxOK c) : ∀ (r : Rec) (cand : List FS) (U NF : Nat),
    nodeOK c cand U NF r = true → Good c cand U → Bnd U → ¬ Completion c cand U NF
  | .leaf, cand, U, NF, h, _, hU, ⟨xs, _, hl, _, hsp⟩ => by
    simp only [nodeOK, Bool.and_eq_true, beq_iff_eq] at h
    have : xs = [] := by subst hl; exact List.eq_nil_of_length_eq_zero h.1
    subst this
    rw [unionFS_nil, sdiff_zero] at hsp
    exact leafNo_sound cok (bnd_sdiff (bnd_all cok)) h.2 hsp
  | .p0, cand, U, NF, h, _, _, ⟨xs, hs, hl, _, _⟩ => by
    simp only [nodeOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have := hs.length_le; omega
  | .p2, cand, U, NF, h, hg, _, ⟨xs, hs, hl, hpd, _⟩ => by
    simp only [nodeOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have := not_p2 cok.hn hg.fs hs hpd
    rw [hl, h.2] at this; exact absurd this (by decide)
  | .p3, cand, U, NF, h, hg, _, ⟨xs, hs, hl, hpd, _⟩ => by
    simp only [nodeOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    have h1 := span_sum_le_budget cok.hn hg.fs hs hpd
    have h2 := low_le_span_sum cok.hn hg.fs hg.sorted hs hpd
    rw [hl] at h1 h2; omega
  | .p4, cand, U, NF, h, _, _, ⟨xs, hs, _, _, hsp⟩ => by
    simp only [nodeOK, Bool.and_eq_true, decide_eq_true_eq] at h
    have := p4_sound cok hs hsp
    rw [foldr_eq_unionFS] at h; omega
  | .p5 cover, cand, U, NF, h, hg, _, ⟨xs, hs, hl, hpd, _⟩ => by
    simp only [nodeOK, Bool.and_eq_true] at h
    exact p5_sound cok hg.fs hs hpd (hl ▸ h.2)
  | .clique budgeted, cand, U, NF, h, hg, hU, ⟨xs, hs, hl, hpd, hsp⟩ => by
    simp only [nodeOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hNF, h⟩ := h
    have hR : Bnd (sdiff c.all U) := bnd_sdiff (bnd_all cok)
    cases budgeted with
    | true =>
      simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨_, h⟩ := h
      match cand, hs, hg, h with
      | [], hs, _, _ => simp at hs; subst hs; simp at hl; omega
      | x0 :: rest, hs, hg, h =>
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        have hbud := span_sum_le_budget cok.hn hg.fs hs hpd
        rw [hl] at hbud
        have hge := span_ge_head hg.sorted hs
        have hsl : xs.Sublist ((x0 :: rest).takeWhile fun y =>
            decide (x0.span * (NF - 1) + y.span ≤ (bounds c.n (x0 :: rest) NF).top -
              (bounds c.n (x0 :: rest) NF).bot)) := by
          apply sublist_takeWhile (fun a b hab hb => by simp at hb ⊢; omega) hg.sorted hs
          intro y hy
          have := span_add_le_sum hge hy
          rw [hl] at this
          simp only [decide_eq_true_eq]; rw [Nat.mul_comm]; omega
        rcases h with h | h
        · have := hsl.length_le; omega
        · exact cliqueOK_sound c cok NF _ _ _ xs h
            (CL.sublist ⟨hg.fs, hg.sorted⟩ (List.takeWhile_sublist _)) hR hsl hl hpd hbud hsp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · have := hs.length_le; omega
      · refine cliqueOK_sound c cok NF cand _ _ xs h ⟨hg.fs, hg.sorted⟩ hR hs hl hpd ?_ hsp
        have := sum_le_len_mul (xs := xs) (m := c.n) (fun y hy => by
          have := fsOK_spec (hg.fs y (hs.subset hy)); simp only [FS.span]; omega)
        rw [hl] at this; exact this
  | .br kids, cand, U, NF, h, hg, hU, hc => by
    simp only [nodeOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨hNF, _, hbr⟩ := h
    exact brOK_sound c cok kids cand U NF _ hbr hg hU hNF (fun xs hs hl hpd => by
      have := span_sum_le_budget cok.hn hg.fs hs hpd; rw [hl] at this; exact this) hc

theorem brOK_sound (c : Ctx) (cok : CtxOK c) : ∀ (kids : List Rec) (cand : List FS) (U NF budget : Nat),
    brOK c U NF budget cand kids = true → Good c cand U → Bnd U → 0 < NF →
    (∀ xs : List FS, xs.Sublist cand → xs.length = NF → PD xs → (xs.map FS.span).sum ≤ budget) →
    ¬ Completion c cand U NF
  | [], [], _, NF, _, _, _, _, hNF, _, ⟨xs, hs, hl, _, _⟩ => by
    simp at hs; subst hs; simp at hl; omega
  | [], x :: rest, _, NF, budget, h, hg, _, _, hbud, ⟨xs, hs, hl, hpd, _⟩ => by
    simp only [brOK, decide_eq_true_eq] at h
    have := sum_ge_len_mul (span_ge_head hg.sorted hs)
    have := hbud xs hs hl hpd
    rw [hl, Nat.mul_comm] at *; omega
  | _ :: _, [], _, _, _, h, _, _, _, _, _ => by simp [brOK] at h
  | r :: rs, x :: rest, U, NF, budget, h, hg, hU, hNF, hbud, ⟨xs, hs, hl, hpd, hsp⟩ => by
    simp only [brOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, hnode⟩, hrest⟩ := h
    rcases List.sublist_cons_iff.1 hs with hs' | ⟨xs', rfl, hs'⟩
    · exact brOK_sound c cok rs rest U NF budget hrest (hg.sublist (List.sublist_cons_self _ _)) hU hNF
        (fun ys hys hl' hpd' => hbud ys (hys.trans (List.sublist_cons_self _ _)) hl' hpd')
        ⟨xs, hs', hl, hpd, hsp⟩
    · exact nodeOK_sound c cok r _ _ _ hnode (hg.child cok)
        (bnd_or hU (fs_bnd cok.hn (hg.fs x List.mem_cons_self)))
        (Completion.child hs' hl hpd hsp)

end

end Stats.SidonRamsey
