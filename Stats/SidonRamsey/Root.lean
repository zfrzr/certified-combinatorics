import Stats.SidonRamsey.Tree
import Stats.SidonRamsey.Statement

/-!
# The root: from a split of `[1, n]` to a checked profile and a refuted packing node
-/

namespace Stats.SidonRamsey

/-! ## Sorting and the list of full classes -/

theorem mergeF_perm {α} (le : α → α → Bool) : ∀ (f : Nat) (a b : List α), (mergeF le f a b).Perm (a ++ b)
  | 0, a, b => by simp [mergeF]
  | _ + 1, [], b => by simp [mergeF]
  | _ + 1, _ :: _, [] => by simp [mergeF]
  | f + 1, x :: xs, y :: ys => by
    simp only [mergeF]
    split
    · exact (mergeF_perm le f xs (y :: ys)).cons x
    · refine ((mergeF_perm le f (x :: xs) ys).cons y).trans ?_
      exact (List.perm_middle (l₁ := x :: xs) (a := y) (l₂ := ys)).symm

theorem msortF_perm {α} (le : α → α → Bool) : ∀ (f : Nat) (l : List α), (msortF le f l).Perm l
  | 0, l => by simp [msortF]
  | f + 1, l => by
    match l with
    | [] => simp [msortF]
    | [x] => simp [msortF]
    | a :: b :: l =>
      simp only [msortF]
      refine (mergeF_perm _ _ _ _).trans ?_
      refine ((msortF_perm le f _).append (msortF_perm le f _)).trans ?_
      rw [List.take_append_drop]

theorem mem_fulls {n M X : Nat} (h : X ∈ sidonOfSize n M) : toFS X ∈ fulls n M := by
  unfold fulls
  exact List.mem_map_of_mem ((msortF_perm _ _ _).mem_iff.2 h)

theorem keyLt_iff {a b : FS} : keyLt a b = true ↔ a.span < b.span ∨ (a.span = b.span ∧ a.m < b.m) := by
  simp [keyLt]

theorem keyLt_trans {a b c : FS} (h1 : keyLt a b = true) (h2 : keyLt b c = true) : keyLt a c = true := by
  rw [keyLt_iff] at *; omega

theorem pairwise_of_sortedKey : ∀ {l : List FS}, sortedKey l = true → l.Pairwise (fun a b => keyLt a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | a :: b :: l, h => by
    simp only [sortedKey, Bool.and_eq_true] at h
    have ih := pairwise_of_sortedKey h.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact h.1
    · exact keyLt_trans h.1 (List.rel_of_pairwise_cons ih hc)

theorem span_sorted {l : List FS} (h : l.Pairwise (fun a b => keyLt a b = true)) :
    l.Pairwise (fun a b => a.span ≤ b.span) :=
  h.imp fun h => by rw [keyLt_iff] at h; omega

theorem fs_eq_of_m {n : Nat} {x y : FS} (hx : fsOK n x = true) (hy : fsOK n y = true) (e : x.m = y.m) :
    x.lo = y.lo ∧ x.hi = y.hi := by
  have sx := fsOK_spec hx; have sy := fsOK_spec hy
  have a1 := (sy.2.2.2.2.2 x.lo (e ▸ sx.1)); have a2 := (sx.2.2.2.2.2 y.lo (e ▸ sy.1))
  have a3 := (sy.2.2.2.2.2 x.hi (e ▸ sx.2.1)); have a4 := (sx.2.2.2.2.2 y.hi (e ▸ sy.2.1))
  omega

theorem mask_nodup {n : Nat} {l : List FS} (hok : ∀ x ∈ l, fsOK n x = true)
    (h : l.Pairwise (fun a b => keyLt a b = true)) : (l.map (·.m)).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  refine h.imp_of_mem fun {a b} ha hb h e => ?_
  have := fs_eq_of_m (hok a ha) (hok b hb) e
  rw [keyLt_iff] at h; simp only [FS.span] at h; omega

/-! ## Mask helpers -/

theorem card_ofList {l : List Nat} (hnd : l.Nodup) (hW : ∀ x ∈ l, x < W) : card (ofList l) = l.length := by
  have hmem : ∀ x, x ∈ elems (ofList l) ↔ x ∈ l := fun x => by
    rw [mem_elems, testBit_ofList, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hW x h, h⟩⟩
  have h1 := List.Nodup.length_le_of_subset (elems_nodup (ofList l)) fun x hx => (hmem x).1 hx
  have h2 := List.Nodup.length_le_of_subset hnd fun x hx => (hmem x).2 hx
  unfold card; omega

theorem bnd_ofList {l : List Nat} (hW : ∀ x ∈ l, x < W) : Bnd (ofList l) := by
  intro i hi; rw [testBit_ofList]; simp only [decide_eq_false_iff_not]
  intro h; have := hW i h; omega

theorem ne_zero_of_testBit {S i : Nat} (h : S.testBit i = true) : S ≠ 0 := by
  intro e; subst e; simp at h

theorem card_pos_of_testBit {S i : Nat} (hS : Bnd S) (h : S.testBit i = true) : 0 < card S := by
  rcases Nat.eq_zero_or_pos (card S) with e | e
  · exact absurd (eq_zero_of_card hS e) (ne_zero_of_testBit h)
  · exact e

/-- A Sidon subset of `[1, n]` has at most `M` points when there is no Sidon set of `M + 1` points. -/
theorem card_le_of_rulers {n M S : Nat} (hn : n < W) (hr : rulers n (M + 1) = [])
    (hsub : ∀ i, S.testBit i = true → 1 ≤ i ∧ i ≤ n) (hsid : SidonM S) : card S ≤ M := by
  rcases Nat.lt_or_ge M (card S) with hlt | hle
  · exfalso
    let T := ofList ((elems S).take (M + 1))
    have hW : ∀ x ∈ (elems S).take (M + 1), x < W := fun x hx => (mem_elems.1 (List.mem_of_mem_take hx)).1
    have hTS : ∀ i, T.testBit i = true → S.testBit i = true := fun i hi => by
      rw [testBit_ofList, decide_eq_true_eq] at hi
      exact (mem_elems.1 (List.mem_of_mem_take hi)).2
    have hcard : card T = M + 1 := by
      rw [card_ofList ((elems_nodup S).sublist (List.take_sublist _ _)) hW, List.length_take]
      unfold card at hlt; omega
    have hT0 : T ≠ 0 := by intro e; rw [e, card_zero] at hcard; omega
    have := mem_sidonOfSize hn (bnd_ofList hW) (fun i hi => hsub i (hTS i hi))
      (hsid.mono fun x hx => hTS x hx) hT0
    rw [hcard] at this
    simp [sidonOfSize, hr] at this
  · exact hle

end Stats.SidonRamsey

namespace Stats.SidonRamsey

/-! ## Profiles -/

theorem exists_max : ∀ {d : List Nat}, d ≠ [] → ∃ m ∈ d, ∀ x ∈ d, x ≤ m
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: l, _ => by
    obtain ⟨m, hm, hmax⟩ := exists_max (d := b :: l) (by simp)
    rcases Nat.le_total a m with h | h
    · exact ⟨m, List.mem_cons_of_mem _ hm, fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h
        · exact hmax x hx⟩
    · exact ⟨a, List.mem_cons_self, fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax x hx) h⟩

theorem eq_nil_of_sum_zero {d : List Nat} (hpos : ∀ x ∈ d, 1 ≤ x) (h : d.sum = 0) : d = [] := by
  cases d with
  | nil => rfl
  | cons a l => have := hpos a List.mem_cons_self; simp at h; omega

/-- Every multiset of positive parts `≤ mp` with sum `s` and at most `k` parts is listed. -/
theorem mem_partitions : ∀ (k s mp : Nat) (d : List Nat), d.length ≤ k → d.sum = s →
    (∀ x ∈ d, 1 ≤ x ∧ x ≤ mp) → ∃ p ∈ partitions s mp k, p.Perm d := by
  intro k
  induction k with
  | zero =>
    intro s mp d hl hs _
    have : d = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; subst hs
    exact ⟨[], by simp [partitions], List.Perm.refl _⟩
  | succ k ih =>
    intro s mp d hl hs hb
    by_cases h0 : s = 0
    · have := eq_nil_of_sum_zero (fun x hx => (hb x hx).1) (hs.trans h0)
      subst this
      exact ⟨[], by rw [partitions]; simp [h0], List.Perm.refl _⟩
    · have hd : d ≠ [] := by intro e; subst e; simp at hs; omega
      obtain ⟨m, hm, hmax⟩ := exists_max hd
      have hse := sum_erase_of_mem hm
      have hm1 := (hb m hm).1; have hm2 := (hb m hm).2
      have hms : m ≤ s := by omega
      obtain ⟨p', hp', hperm⟩ := ih (s - m) m (d.erase m)
        (by have := List.length_erase_of_mem hm; omega) (by omega)
        (fun x hx => ⟨(hb x (List.mem_of_mem_erase hx)).1, hmax x (List.mem_of_mem_erase hx)⟩)
      refine ⟨m :: p', ?_, (hperm.cons m).trans (List.perm_cons_erase hm).symm⟩
      rw [partitions]
      simp only [h0, ↓reduceIte, List.mem_flatMap, List.mem_map, List.mem_reverse, List.mem_range]
      exact ⟨m, ⟨m - 1, by omega, by omega⟩, p', hp', rfl⟩

/-! ## The classes of a colouring -/

structure SplitHyp (n k : Nat) (col : Nat → Nat) : Prop where
  hn : n < W
  col_lt : ∀ x, 1 ≤ x → x ≤ n → col x < k
  sidon : ∀ c, IsSidon (fun x => 1 ≤ x ∧ x ≤ n ∧ col x = c)

def classMask (n : Nat) (col : Nat → Nat) (c : Nat) : Nat :=
  ofList (((List.range n).map (· + 1)).filter (fun x => col x == c))

def classes (n k : Nat) (col : Nat → Nat) : List Nat := (List.range k).map (classMask n col)

theorem testBit_classMask (n : Nat) (col : Nat → Nat) (c i : Nat) :
    (classMask n col c).testBit i = true ↔ 1 ≤ i ∧ i ≤ n ∧ col i = c := by
  simp only [classMask, testBit_ofList, decide_eq_true_eq, List.mem_filter, List.mem_map, List.mem_range,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, h⟩; exact ⟨by omega, by omega, h⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨i - 1, by omega, by omega⟩, h3⟩

section
variable {n k : Nat} {col : Nat → Nat}

theorem classMask_bnd (hs : SplitHyp n k col) (c : Nat) : Bnd (classMask n col c) := by
  intro i hi
  cases h : (classMask n col c).testBit i
  · rfl
  · have := ((testBit_classMask n col c i).1 h).2.1; have := hs.hn; omega

theorem classMask_sub (c i : Nat) (h : (classMask n col c).testBit i = true) : 1 ≤ i ∧ i ≤ n :=
  ⟨((testBit_classMask n col c i).1 h).1, ((testBit_classMask n col c i).1 h).2.1⟩

theorem classMask_sidon (hs : SplitHyp n k col) (c : Nat) : SidonM (classMask n col c) :=
  (hs.sidon c).mono fun x hx => (testBit_classMask n col c x).1 hx

theorem classMask_disj {c c' : Nat} (h : c ≠ c') : classMask n col c &&& classMask n col c' = 0 := by
  rw [disj_iff]; intro i ⟨h1, h2⟩
  rw [testBit_classMask] at h1 h2; omega

theorem mem_classes {C : Nat} : C ∈ classes n k col ↔ ∃ c < k, classMask n col c = C := by
  simp [classes]

theorem classes_pairwise : (classes n k col).Pairwise (fun a b => a &&& b = 0) := by
  unfold classes
  rw [List.pairwise_map]
  exact (List.nodup_range).imp fun h => classMask_disj h

theorem classes_union (hs : SplitHyp n k col) : unionOf (classes n k col) = allMask n := by
  apply eq_of_testBit; intro i
  apply Bool.eq_iff_iff.2
  rw [testBit_unionOf, testBit_allMask]
  constructor
  · rintro ⟨C, hC, hi⟩
    obtain ⟨c, _, rfl⟩ := mem_classes.1 hC
    exact classMask_sub c i hi
  · rintro ⟨h1, h2⟩
    exact ⟨classMask n col (col i), mem_classes.2 ⟨col i, hs.col_lt i h1 h2, rfl⟩,
      (testBit_classMask n col _ i).2 ⟨h1, h2, rfl⟩⟩

theorem card_allMask {n : Nat} (hn : n < W) : card (allMask n) = n := by
  unfold allMask
  rw [card_ofList]
  · simp
  · rw [List.Nodup, List.pairwise_map]; exact (List.nodup_range).imp fun h e => h (by omega)
  · intro x hx; simp at hx; omega

theorem classes_card_sum (hs : SplitHyp n k col) : ((classes n k col).map card).sum = n := by
  rw [← card_unionOf classes_pairwise, classes_union hs, card_allMask hs.hn]

theorem classes_length : (classes n k col).length = k := by simp [classes]

end

end Stats.SidonRamsey

namespace Stats.SidonRamsey

/-! ## The witness: full classes in list order and a split of the rest -/

def defs (M : Nat) (cls : List Nat) : List Nat :=
  (cls.filter (fun C => 0 < M - card C)).map (fun C => M - card C)

def fullFS (M : Nat) (cls : List Nat) (fl : List FS) : List FS :=
  fl.filter (fun x => decide (x.m ∈ cls) && card x.m == M)

theorem length_filter_not {α} (q : α → Bool) : ∀ l : List α,
    (l.filter q).length + (l.filter (fun a => !q a)).length = l.length
  | [] => rfl
  | a :: l => by
    have := length_filter_not q l
    cases h : q a <;> simp [h] <;> omega

theorem sum_filter_pos (f : Nat → Nat) : ∀ l : List Nat,
    ((l.filter (fun C => 0 < f C)).map f).sum = (l.map f).sum
  | [] => rfl
  | a :: l => by
    have := sum_filter_pos f l
    by_cases h : 0 < f a <;> simp [h] <;> omega

theorem sum_sub_add {M : Nat} : ∀ l : List Nat, (∀ C ∈ l, card C ≤ M) →
    (l.map (fun C => M - card C)).sum + (l.map card).sum = l.length * M
  | [], _ => by simp
  | a :: l, h => by
    have := sum_sub_add l fun C hC => h C (List.mem_cons_of_mem _ hC)
    have := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

section
variable {n k M : Nat} {col : Nat → Nat}

theorem defs_spec (hs : SplitHyp n k col) (hcard : ∀ C ∈ classes n k col, card C ≤ M) :
    (defs M (classes n k col)).length ≤ k ∧ (defs M (classes n k col)).sum = k * M - n ∧
      ∀ x ∈ defs M (classes n k col), 1 ≤ x ∧ x ≤ M := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [defs, List.length_map]
    have := List.length_filter_le (fun C => decide (0 < M - card C)) (classes n k col)
    rw [classes_length] at this; exact this
  · unfold defs
    rw [sum_filter_pos (fun C => M - card C)]
    have := sum_sub_add (M := M) _ hcard
    rw [classes_card_sum hs, classes_length] at this; omega
  · intro x hx
    simp only [defs, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨C, ⟨_, h⟩, rfl⟩ := hx; omega

theorem ne_of_disj_pos {a b : Nat} (hd : a &&& b = 0) (ha : 0 < card a) : a ≠ b := by
  intro e; subst e
  rw [Nat.and_self] at hd; rw [hd, card_zero] at ha; omega

theorem classes_disj_of_ne {C D : Nat} (hC : C ∈ classes n k col) (hD : D ∈ classes n k col) (h : C ≠ D) :
    C &&& D = 0 := by
  obtain ⟨c, _, rfl⟩ := mem_classes.1 hC
  obtain ⟨d, _, rfl⟩ := mem_classes.1 hD
  exact classMask_disj fun e => h (e ▸ rfl)

/-- Every full class is the mask of an element of `fullFS`. -/
theorem full_mem_fullFS (hs : SplitHyp n k col) (hM : 1 ≤ M) {fl : List FS}
    (hfl : ∀ X ∈ sidonOfSize n M, ∃ x ∈ fl, x.m = X) {C : Nat} (hC : C ∈ classes n k col)
    (hCM : card C = M) : ∃ x ∈ fullFS M (classes n k col) fl, x.m = C := by
  obtain ⟨c, _, rfl⟩ := mem_classes.1 hC
  have hpos : classMask n col c ≠ 0 := by intro e; rw [e, card_zero] at hCM; omega
  obtain ⟨x, hx, hxm⟩ := hfl _ (hCM ▸ mem_sidonOfSize hs.hn (classMask_bnd hs c) (classMask_sub c)
    (classMask_sidon hs c) hpos)
  refine ⟨x, List.mem_filter.2 ⟨hx, ?_⟩, hxm⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, hxm]; exact ⟨hC, hCM⟩

theorem mem_fullFS {M : Nat} {cls : List Nat} {fl : List FS} {x : FS} (hx : x ∈ fullFS M cls fl) :
    x ∈ fl ∧ x.m ∈ cls ∧ card x.m = M := by
  have := List.mem_filter.1 hx
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨this.1, this.2.1, this.2.2⟩

theorem witness (hs : SplitHyp n k col) (hM : 1 ≤ M) (hcard : ∀ C ∈ classes n k col, card C ≤ M)
    {fl : List FS} (hnd : (fl.map (·.m)).Nodup)
    (hfl : ∀ X ∈ sidonOfSize n M, ∃ x ∈ fl, x.m = X)
    {p : List Nat} (hp : p.Perm (defs M (classes n k col))) :
    (fullFS M (classes n k col) fl).Sublist fl ∧ (fullFS M (classes n k col) fl).length = k - p.length ∧
      PD (fullFS M (classes n k col) fl) ∧
      Splits (sdiff (sdiff (allMask n) 0) (unionFS (fullFS M (classes n k col) fl)))
        ((p.map (M - ·)).filter (0 < ·)) := by
  generalize hcls : classes n k col = cls at *
  have hcls' : ∀ C, C ∈ cls ↔ C ∈ classes n k col := fun C => by rw [hcls]
  generalize hxs : fullFS M cls fl = xs
  have hmem_xs : ∀ x ∈ xs, x ∈ fl ∧ x.m ∈ cls ∧ card x.m = M := fun x hx => mem_fullFS (hxs ▸ hx)
  have hxs_sub : xs.Sublist fl := hxs ▸ List.filter_sublist
  let short := cls.filter (fun C => 0 < M - card C)
  let full := cls.filter (fun C => !decide (0 < M - card C))
  let cs := short.filter (fun C => 0 < card C)
  have hfull : ∀ C, C ∈ full ↔ C ∈ cls ∧ card C = M := fun C => by
    simp only [full, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨h1, h2⟩; have := hcard C h1; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  have hfull_sub : ∀ C ∈ full, C ∈ xs.map (·.m) := fun C hC => by
    obtain ⟨hC1, hC2⟩ := (hfull C).1 hC
    obtain ⟨x, hx, hxm⟩ := full_mem_fullFS (fl := fl) hs hM hfl ((hcls' C).1 hC1) hC2
    rw [hcls, hxs] at hx
    exact List.mem_map.2 ⟨x, hx, hxm⟩
  have hpwc : cls.Pairwise (fun a b => a &&& b = 0) := hcls ▸ classes_pairwise
  have hxnd : (xs.map (·.m)).Nodup := hnd.sublist (hxs_sub.map _)
  have hfnd : full.Nodup :=
    (hpwc.sublist List.filter_sublist).imp_of_mem fun {a b} ha _ hab =>
      ne_of_disj_pos hab (by rw [((hfull a).1 ha).2]; omega)
  have hlen_full : xs.length = full.length := by
    have h1 := List.Nodup.length_le_of_subset hxnd fun C hC => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hC
      exact (hfull _).2 ⟨(hmem_xs x hx).2.1, (hmem_xs x hx).2.2⟩
    have h2 := List.Nodup.length_le_of_subset hfnd hfull_sub
    simp only [List.length_map] at h1 h2; omega
  have hlen_p : p.length = short.length := by rw [hp.length_eq]; simp [defs, short]
  have hsplit := length_filter_not (fun C => decide (0 < M - card C)) cls
  have hcl : cls.length = k := hcls ▸ classes_length
  have hfl' : full.length = (cls.filter (fun a => !decide (0 < M - card a))).length := rfl
  have hsl' : short.length = (cls.filter (fun C => decide (0 < M - card C))).length := rfl
  refine ⟨hxs_sub, by omega, ?_, ?_⟩
  · unfold PD
    exact hxnd.imp_of_mem fun {a b} ha hb hab => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      exact classes_disj_of_ne ((hcls' _).1 (hmem_xs x hx).2.1) ((hcls' _).1 (hmem_xs y hy).2.1) hab
  · refine ⟨cs, ?_, ?_, ?_, ?_⟩
    · have e1 : (defs M cls).map (M - ·) = short.map card := by
        simp only [defs, List.map_map]
        apply List.map_congr_left; intro C hC
        have := hcard C (List.mem_filter.1 hC).1; simp; omega
      have h1 := (hp.map (M - ·)).filter (fun t => decide (0 < t))
      have h2 : (short.map card).filter (fun t => decide (0 < t)) = cs.map card := by
        simp only [cs]; rw [List.filter_map]; rfl
      rw [e1, h2] at h1
      exact h1.symm
    · exact hpwc.sublist (List.filter_sublist.trans List.filter_sublist)
    · apply eq_of_testBit; intro i
      apply Bool.eq_iff_iff.2
      rw [testBit_unionOf, testBit_sdiff, testBit_sdiff, Bool.and_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', Bool.not_eq_true', testBit_allMask]
      simp only [Nat.zero_testBit, and_true]
      constructor
      · rintro ⟨C, hC, hi⟩
        have hC' := List.mem_filter.1 hC
        have hCs := List.mem_filter.1 hC'.1
        obtain ⟨c, _, rfl⟩ := mem_classes.1 ((hcls' _).1 hCs.1)
        refine ⟨classMask_sub c i hi, ?_⟩
        cases hu : (unionFS xs).testBit i
        · rfl
        · obtain ⟨x, hx, hxi⟩ := (testBit_unionFS xs i).1 hu
          obtain ⟨_, hxc, hxM⟩ := hmem_xs x hx
          obtain ⟨c', _, hc'⟩ := mem_classes.1 ((hcls' _).1 hxc)
          have h1 := (testBit_classMask n col c i).1 hi
          have h2 := (testBit_classMask n col c' i).1 (hc' ▸ hxi)
          have hxe : x.m = classMask n col c := by rw [← hc', show c' = c by omega]
          have h3 := hCs.2; simp only [decide_eq_true_eq] at h3
          rw [← hxe, hxM] at h3; omega
      · rintro ⟨⟨h1, h2⟩, hu⟩
        have hCi : (classMask n col (col i)).testBit i = true := (testBit_classMask n col _ i).2 ⟨h1, h2, rfl⟩
        have hCcls : classMask n col (col i) ∈ cls :=
          (hcls' _).2 (mem_classes.2 ⟨col i, hs.col_lt i h1 h2, rfl⟩)
        refine ⟨classMask n col (col i), ?_, hCi⟩
        refine List.mem_filter.2 ⟨List.mem_filter.2 ⟨hCcls, ?_⟩, ?_⟩
        · simp only [decide_eq_true_eq]
          rcases Nat.lt_or_ge 0 (M - card (classMask n col (col i))) with h | h
          · exact h
          · exfalso
            have hCf := (hfull _).2 ⟨hCcls, by have := hcard _ hCcls; omega⟩
            obtain ⟨x, hx, hxm⟩ := List.mem_map.1 (hfull_sub _ hCf)
            have := (testBit_unionFS xs i).2 ⟨x, hx, hxm ▸ hCi⟩
            rw [hu] at this; exact absurd this (by decide)
        · simp only [decide_eq_true_eq]; exact card_pos_of_testBit (classMask_bnd hs _) hCi
    · intro C hC
      obtain ⟨c, _, rfl⟩ := mem_classes.1 ((hcls' _).1 (List.mem_filter.1 (List.mem_filter.1 hC).1).1)
      exact ⟨classMask_sidon hs c, classMask_bnd hs c⟩

end

end Stats.SidonRamsey

namespace Stats.SidonRamsey

/-! ## The root record -/

theorem rootKids_mem {n NF budget : Nat} {refl : Bool} {x : FS} {rest : List FS} :
    ∀ pre : List FS, (pre ++ x :: rest).Pairwise (fun a b => a.span ≤ b.span) → NF * x.span ≤ budget →
      (!refl || decide (x.m ≤ reflMask n x.m)) = true → (x, rest) ∈ rootKids n NF budget refl (pre ++ x :: rest)
  | [], _, hb, hr => by
    simp only [List.nil_append, rootKids]
    rw [ite_eq_right (by omega)]
    simp only [hr, ↓reduceIte, List.mem_cons, true_or]
  | a :: pre, hs, hb, hr => by
    have ha : a.span ≤ x.span := List.rel_of_pairwise_cons hs (by simp)
    have ih := rootKids_mem pre (List.Pairwise.of_cons hs) hb hr
    simp only [List.cons_append, rootKids]
    rw [ite_eq_right (by have := Nat.mul_le_mul_left NF ha; omega)]
    split
    · exact List.mem_cons_of_mem _ ih
    · exact ih

theorem mem_zip_of_length {α β} {a : α} : ∀ {l₁ : List α} {l₂ : List β}, a ∈ l₁ → l₁.length = l₂.length →
    ∃ b, (a, b) ∈ l₁.zip l₂
  | [], _, h, _ => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: l₁, y :: l₂, h, hl => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨y, by simp⟩
    · obtain ⟨b, hb⟩ := mem_zip_of_length h (by simpa using hl)
      exact ⟨b, by simp [hb]⟩

theorem sublist_cons_split {x : FS} {xs' : List FS} : ∀ {fl : List FS}, (x :: xs').Sublist fl →
    ∃ pre rest, fl = pre ++ x :: rest ∧ xs'.Sublist rest
  | [], h => by simp at h
  | a :: fl, h => by
    rcases List.sublist_cons_iff.1 h with h | ⟨_, e, h⟩
    · obtain ⟨pre, rest, rfl, hr⟩ := sublist_cons_split h
      exact ⟨a :: pre, rest, rfl, hr⟩
    · simp only [List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨[], fl, rfl, h⟩

theorem ctxOK_profile {n M : Nat} (hn : n < W) (p : List Nat) :
    CtxOK ⟨n, allMask n, (p.map (M - ·)).filter (0 < ·), ((p.map (M - ·)).filter (0 < ·)).foldl (· + ·) 0⟩ :=
  ⟨hn, rfl, fun t ht => by simpa using (List.mem_filter.1 ht).2, List.sum_eq_foldl_nat.symm⟩

/-- A checked profile admits no witness whose first full class passes the reflection test. -/
theorem root_contra {n k M : Nat} {refl : Bool} {fl : List FS} {p : List Nat} {root : Rec} {tasks : List Rec}
    (hpok : profileOK n k M refl fl p root tasks = true) (hn : n < W) (hok : ∀ x ∈ fl, fsOK n x = true)
    (hsorted : fl.Pairwise (fun a b => a.span ≤ b.span))
    {xs : List FS} (hsub : xs.Sublist fl) (hlen : xs.length = k - p.length) (hpd : PD xs)
    (hsp : Splits (sdiff (sdiff (allMask n) 0) (unionFS xs)) ((p.map (M - ·)).filter (0 < ·)))
    (hrefl : ∀ x0 xs', xs = x0 :: xs' → (!refl || decide (x0.m ≤ reflMask n x0.m)) = true) : False := by
  have cok := ctxOK_profile (M := M) hn p
  have hgood : Good ⟨n, allMask n, (p.map (M - ·)).filter (0 < ·),
      ((p.map (M - ·)).filter (0 < ·)).foldl (· + ·) 0⟩ fl 0 :=
    ⟨hok, fun x _ => Nat.and_zero _, hsorted⟩
  have hcomp : Completion ⟨n, allMask n, (p.map (M - ·)).filter (0 < ·),
      ((p.map (M - ·)).filter (0 < ·)).foldl (· + ·) 0⟩ fl 0 (k - p.length) := ⟨xs, hsub, hlen, hpd, hsp⟩
  have hb0 : Bnd 0 := fun i _ => Nat.zero_testBit i
  cases root with
  | br kids =>
    cases kids with
    | cons _ _ => simp [profileOK] at hpok
    | nil =>
      simp only [profileOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq,
        List.all_eq_true] at hpok
      obtain ⟨hNF, hp2, hkl, hall⟩ := hpok
      match xs, hsub, hlen, hpd, hsp, hrefl with
      | [], _, hlen, _, _, _ => simp at hlen; omega
      | x0 :: xs', hsub, hlen, hpd, hsp, hrefl =>
        obtain ⟨pre, rest, rfl, hr⟩ := sublist_cons_split hsub
        have hbud := span_sum_le_budget hn hok hsub hpd
        have hge := sum_ge_len_mul (span_ge_head (hsorted.sublist hsub) (List.Sublist.refl _))
        rw [hlen] at hbud hge
        have hkid := rootKids_mem (n := n) (refl := refl) (NF := k - p.length)
          (budget := (bounds n (pre ++ x0 :: rest) (k - p.length)).top -
            (bounds n (pre ++ x0 :: rest) (k - p.length)).bot) pre hsorted
          (by omega) (hrefl x0 xs' rfl)
        obtain ⟨t, ht⟩ := mem_zip_of_length hkid hkl
        have hnode := hall _ ht
        have hg' : Good _ (x0 :: rest) 0 := hgood.sublist (List.sublist_append_right pre _)
        have hc := Completion.child (c := ⟨n, allMask n, (p.map (M - ·)).filter (0 < ·),
          ((p.map (M - ·)).filter (0 < ·)).foldl (· + ·) 0⟩) (U := 0) hr hlen hpd hsp
        have hgc := hg'.child cok
        rw [Nat.zero_or] at hc hgc
        exact nodeOK_sound _ cok t _ _ _ hnode hgc
          (fs_bnd hn (hok x0 (List.mem_append_right _ List.mem_cons_self))) hc
  | clique _ => simp [profileOK] at hpok
  | leaf | p0 | p2 | p3 | p4 =>
    simp only [profileOK, Bool.and_eq_true] at hpok
    exact nodeOK_sound _ cok _ fl 0 _ hpok.2 hgood hb0 hcomp
  | p5 cover =>
    simp only [profileOK, Bool.and_eq_true] at hpok
    exact nodeOK_sound _ cok _ fl 0 _ hpok.2 hgood hb0 hcomp

end Stats.SidonRamsey

namespace Stats.SidonRamsey

/-! ## Reflection `x ↦ n + 1 - x` -/

section
variable {n : Nat}

/-- Points of `S`, all in `[1, n]`. -/
def InRange (n S : Nat) : Prop := ∀ i, S.testBit i = true → 1 ≤ i ∧ i ≤ n

theorem testBit_reflMask (hn : n < W) {S : Nat} (hS : InRange n S) (i : Nat) :
    (reflMask n S).testBit i = true ↔ 1 ≤ i ∧ i ≤ n ∧ S.testBit (n + 1 - i) = true := by
  rw [reflMask, testBit_ofList, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' := mem_elems.1 hj
    have := hS j hj'.2
    refine ⟨by omega, by omega, ?_⟩
    rw [show n + 1 - (n + 1 - j) = j by omega]; exact hj'.2
  · rintro ⟨h1, h2, h3⟩
    exact ⟨n + 1 - i, mem_elems.2 ⟨by omega, h3⟩, by omega⟩

theorem reflMask_inRange (hn : n < W) (S : Nat) (hS : InRange n S) : InRange n (reflMask n S) :=
  fun i hi => by have := (testBit_reflMask hn hS i).1 hi; omega

theorem reflMask_reflMask (hn : n < W) {S : Nat} (hS : InRange n S) (_hb : Bnd S) :
    reflMask n (reflMask n S) = S := by
  apply eq_of_testBit; intro i
  apply Bool.eq_iff_iff.2
  rw [testBit_reflMask hn (reflMask_inRange hn S hS), testBit_reflMask hn hS]
  constructor
  · rintro ⟨h1, h2, _, _, h⟩; rwa [show n + 1 - (n + 1 - i) = i by omega] at h
  · intro h
    have := hS i h
    exact ⟨by omega, by omega, by omega, by omega, by rwa [show n + 1 - (n + 1 - i) = i by omega]⟩

theorem card_reflMask (hn : n < W) {S : Nat} (hS : InRange n S) : card (reflMask n S) = card S := by
  have hmem : ∀ i, i ∈ elems (reflMask n S) ↔ i ∈ (elems S).map (n + 1 - ·) := fun i => by
    rw [mem_elems, List.mem_map]
    constructor
    · rintro ⟨_, h⟩
      have := (testBit_reflMask hn hS i).1 h
      exact ⟨n + 1 - i, mem_elems.2 ⟨by omega, this.2.2⟩, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      have hj' := mem_elems.1 hj
      have := hS j hj'.2
      refine ⟨by omega, (testBit_reflMask hn hS _).2 ⟨by omega, by omega, ?_⟩⟩
      rw [show n + 1 - (n + 1 - j) = j by omega]; exact hj'.2
  have hnd : ((elems S).map (n + 1 - ·)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact (elems_nodup S).imp_of_mem fun {a b} ha hb hab e => by
      have := hS a (mem_elems.1 ha).2; have := hS b (mem_elems.1 hb).2; omega
  have h1 := List.Nodup.length_le_of_subset (elems_nodup _) fun i hi => (hmem i).1 hi
  have h2 := List.Nodup.length_le_of_subset hnd fun i hi => (hmem i).2 hi
  simp only [List.length_map] at h1 h2
  unfold card; omega

theorem fs_inRange {x : FS} (h : fsOK n x = true) : InRange n x.m := fun i hi => by
  have := fsOK_spec h; have := this.2.2.2.2.2 i hi; omega

/-- Reflection keeps the span of a checked full set. -/
theorem span_refl (hn : n < W) {x y : FS} (hx : fsOK n x = true) (hy : fsOK n y = true)
    (e : y.m = reflMask n x.m) : y.span = x.span := by
  have sx := fsOK_spec hx; have sy := fsOK_spec hy
  have hR := testBit_reflMask hn (fs_inRange hx)
  have a1 := (hR y.lo).1 (e ▸ sy.1)
  have a2 := (hR y.hi).1 (e ▸ sy.2.1)
  have a3 := sx.2.2.2.2.2 _ a1.2.2
  have a4 := sx.2.2.2.2.2 _ a2.2.2
  have b1 := sy.2.2.2.2.2 (n + 1 - x.hi) (e ▸ (hR _).2 ⟨by omega, by omega, by
    rw [show n + 1 - (n + 1 - x.hi) = x.hi by omega]; exact sx.2.1⟩)
  have b2 := sy.2.2.2.2.2 (n + 1 - x.lo) (e ▸ (hR _).2 ⟨by omega, by omega, by
    rw [show n + 1 - (n + 1 - x.lo) = x.lo by omega]; exact sx.1⟩)
  simp only [FS.span]; omega

/-- The reflected colouring. -/
def reflCol (n : Nat) (col : Nat → Nat) : Nat → Nat := fun x => col (n + 1 - x)

theorem splitHyp_refl {k : Nat} {col : Nat → Nat} (hs : SplitHyp n k col) : SplitHyp n k (reflCol n col) := by
  refine ⟨hs.hn, fun x h1 h2 => hs.col_lt _ (by omega) (by omega), fun c => ?_⟩
  intro a b c' d ha hb hc hd e
  have := hs.sidon c (n + 1 - a) (n + 1 - b) (n + 1 - c') (n + 1 - d)
    ⟨by omega, by omega, ha.2.2⟩ ⟨by omega, by omega, hb.2.2⟩ ⟨by omega, by omega, hc.2.2⟩
    ⟨by omega, by omega, hd.2.2⟩ (by omega)
  omega

theorem classMask_refl (hn : n < W) (col : Nat → Nat) (c : Nat) :
    classMask n (reflCol n col) c = reflMask n (classMask n col c) := by
  apply eq_of_testBit; intro i
  apply Bool.eq_iff_iff.2
  rw [testBit_reflMask hn (classMask_sub (col := col) c), testBit_classMask, testBit_classMask]
  simp only [reflCol]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega, by omega, h3⟩
  · rintro ⟨h1, h2, _, _, h3⟩; exact ⟨h1, h2, h3⟩

theorem classes_refl {k : Nat} (hn : n < W) (col : Nat → Nat) :
    classes n k (reflCol n col) = (classes n k col).map (reflMask n) := by
  simp only [classes, List.map_map]
  apply List.map_congr_left; intro c _; exact classMask_refl hn col c

theorem defs_map {M : Nat} (f : Nat → Nat) : ∀ l : List Nat, (∀ C ∈ l, card (f C) = card C) →
    defs M (l.map f) = defs M l
  | [], _ => rfl
  | a :: l, h => by
    have ih := defs_map (M := M) f l fun C hC => h C (List.mem_cons_of_mem _ hC)
    have ha := h a List.mem_cons_self
    simp only [defs, List.map_cons, List.filter_cons, ha] at ih ⊢
    split <;> simp [ih, ha]

end

end Stats.SidonRamsey

namespace Stats.SidonRamsey

/-! ## Soundness of the whole check -/

theorem classes_card_le {n k M : Nat} {col : Nat → Nat} (hs : SplitHyp n k col)
    (hr : rulers n (M + 1) = []) : ∀ C ∈ classes n k col, card C ≤ M := fun C hC => by
  obtain ⟨c, _, rfl⟩ := mem_classes.1 hC
  exact card_le_of_rulers hs.hn hr (classMask_sub c) (classMask_sidon hs c)

/-- Head of a key-sorted list is key-least. -/
theorem head_key_le {x0 : FS} {xs' : List FS} (h : (x0 :: xs').Pairwise (fun a b => keyLt a b = true))
    {w : FS} (hw : w ∈ x0 :: xs') : x0.span < w.span ∨ (x0.span = w.span ∧ x0.m ≤ w.m) := by
  rcases List.mem_cons.1 hw with rfl | hw
  · right; exact ⟨rfl, Nat.le_refl _⟩
  · have := List.rel_of_pairwise_cons h hw; rw [keyLt_iff] at this; omega

theorem check_sound {n k M : Nat} {refl : Bool} {data : List (List Nat × Rec × List Rec)}
    (h : check n k M refl data = true) : ¬ HasSplit n k := by
  rintro ⟨col, hcol, hsid⟩
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.all_eq_true] at h
  obtain ⟨⟨hn126, hr⟩, h⟩ := h
  have hn : n < W := by simp only [W]; omega
  have hs : SplitHyp n k col := ⟨hn, hcol, hsid⟩
  have hM : 1 ≤ M := by
    rcases Nat.eq_zero_or_pos M with e | e
    · subst e; rw [show rulers n (0 + 1) = [ofList [1]] by simp [rulers, sidonWithMin, enumS]] at hr
      simp at hr
    · exact e
  have hcard := classes_card_le hs hr
  have hsum := sum_sub_add (M := M) _ hcard
  rw [classes_card_sum hs, classes_length] at hsum
  rcases h with hlt | ⟨⟨hsk, hfs⟩, hprof⟩
  · omega
  generalize hfl : fulls n M = fl at hsk hfs hprof
  have hfl_mem : ∀ X ∈ sidonOfSize n M, ∃ x ∈ fl, x.m = X := fun X hX =>
    ⟨toFS X, hfl ▸ mem_fulls hX, rfl⟩
  have hkey := pairwise_of_sortedKey hsk
  have hnd := mask_nodup hfs hkey
  have hsorted := span_sorted hkey
  obtain ⟨dl, dsum, db⟩ := defs_spec hs hcard
  obtain ⟨p, hpmem, hpperm⟩ := mem_partitions k (k * M - n) M _ dl dsum db
  have hpp := hprof p hpmem
  split at hpp
  · rename_i root tasks _ _
    -- the witness of `col`
    obtain ⟨hsub, hlen, hpd, hsp⟩ := witness hs hM hcard hnd hfl_mem hpperm
    by_cases hh : ∀ x0 xs', fullFS M (classes n k col) fl = x0 :: xs' →
        (!refl || decide (x0.m ≤ reflMask n x0.m)) = true
    · exact root_contra hpp hn hfs hsorted hsub hlen hpd hsp hh
    · -- the first full class fails the reflection test: use the reflected colouring
      have hs' := splitHyp_refl hs
      have hcard' := classes_card_le hs' hr
      have hcl' := classes_refl (k := k) hn col
      have hd' : defs M (classes n k (reflCol n col)) = defs M (classes n k col) := by
        rw [hcl']; apply defs_map; intro C hC
        obtain ⟨c, _, rfl⟩ := mem_classes.1 hC
        exact card_reflMask hn (classMask_sub c)
      obtain ⟨hsub', hlen', hpd', hsp'⟩ := witness hs' hM hcard' hnd hfl_mem (hd' ▸ hpperm)
      refine root_contra hpp hn hfs hsorted hsub' hlen' hpd' hsp' ?_
      intro y0 ys' hy
      cases refl with
      | false => rfl
      | true =>
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
      apply Classical.byContradiction; intro hy0
      apply hh; intro x0 xs' hx
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
      apply Classical.byContradiction; intro hx0
      -- facts on x0 and y0
      have hx0m := mem_fullFS (hx ▸ List.mem_cons_self : x0 ∈ fullFS M (classes n k col) fl)
      have hy0m := mem_fullFS (hy ▸ List.mem_cons_self : y0 ∈ fullFS M (classes n k (reflCol n col)) fl)
      -- z: the reflection of x0, a full class of the reflected colouring
      obtain ⟨c0, _, hc0⟩ := mem_classes.1 hx0m.2.1
      have hz := full_mem_fullFS hs' hM hfl_mem (C := reflMask n x0.m)
        (by rw [hcl']; exact List.mem_map_of_mem hx0m.2.1)
        (by rw [card_reflMask hn (fs_inRange (hfs x0 hx0m.1))]; exact hx0m.2.2)
      obtain ⟨z, hzm, hzz⟩ := hz
      -- w: the reflection of y0, a full class of `col`
      obtain ⟨c1, _, hc1⟩ := mem_classes.1 hy0m.2.1
      have hy0r : y0.m = reflMask n (classMask n col c1) := by rw [← hc1, classMask_refl hn]
      have hrr : reflMask n y0.m = classMask n col c1 := by
        rw [hy0r, reflMask_reflMask hn (classMask_sub c1) (classMask_bnd hs c1)]
      have hw := full_mem_fullFS hs hM hfl_mem (C := reflMask n y0.m)
        (by rw [hrr]; exact mem_classes.2 ⟨c1, by assumption, rfl⟩)
        (by rw [card_reflMask hn (fs_inRange (hfs y0 hy0m.1))]; exact hy0m.2.2)
      obtain ⟨w, hwm, hww⟩ := hw
      -- key comparisons with the heads
      have hk1 := head_key_le (hx ▸ hkey.sublist List.filter_sublist) (hx ▸ hwm)
      have hk2 := head_key_le (hy ▸ hkey.sublist List.filter_sublist) (hy ▸ hzm)
      have hs1 := span_refl hn (hfs y0 hy0m.1) (hfs w (mem_fullFS hwm).1) hww
      have hs2 := span_refl hn (hfs x0 hx0m.1) (hfs z (mem_fullFS hzm).1) hzz
      omega
  · simp at hpp

end Stats.SidonRamsey
