module

public import Stats.Permutations.Pattern1324.Staircase

/-!
# Domino Compression, Value-Shuffle Bijection, and Tape Monotonicity for `Av(1324)`

This module formalizes in pure Lean 4.36.0 core (`Init`/`Std` only, zero Mathlib, zero `sorry`,
zero `native_decide`) the exact compression from `1324`-avoiding permutations to dominoes and
admissible decorated value-order shuffles (Bevan–Brignall–Elvey Price–Pantone 2020, Section 2;
Brignall 2026, Section 2.2), upgraded to our `M = 2` Budgeted-Extrema decorated alphabet:

1. **Dominoes (`IsDomino`, `isDominoB`, `allDominoes`)**:
   A domino of size `n` with split height `nRed ≤ n` is a `1324`-avoiding permutation `q` of
   `{0, ..., n - 1}` whose values `≥ nRed` (upper/Blue cell) avoid `213` and whose values `< nRed`
   (lower/Red cell) avoid `132`.
2. **Staircase-to-Domino Compression (`encodeDominoPerm`, `encodeDomino_isDomino`)**:
   Collapsing all Blue entries above all Red entries while preserving horizontal order and
   within-colour vertical order maps every staircase-coloured `1324`-avoider `(p, col)` to a valid
   domino `(nRed, q)` with identical `M = 2` point decorations (`decorLetterAtM2 q col i =
   decorLetterAtM2 p col i`).
3. **Shuffle Interleaving & Injectivity (`allChiWords`, `interleaveByChi`,
   `valueWordM2_eq_interleaveByChi`, `encodeDomino_valChi_injective`)**:
   Every `(p, col)` is uniquely determined by its domino `(nRed, q)` together with its binary
   value-colour word `valChi n p col ∈ allChiWords (n - nRed) nRed`, and `valueWordM2 n p col` is
   the exact shuffle `interleaveByChi (valChi n p col) u(δ) ℓ(δ)`.
4. **Main Upper-Bound Reduction (`countAv1324_le_sum_domino_shufflesM2`)**:
   `|Av_n(1324)| ≤ ∑_{(nRed, q) ∈ allDominoes n} validShufflesM2 n nRed q`.
5. **Domino Tape Invariants (`dominoBlueTapeM2_noB1B2`, `dominoRedTapeM2_noR2R1`)**:
   Proves that for every domino, the upper decorated tape `u(δ)` is purely Blue, `B1 B2`-free, and
   ends with `B0` (when non-empty), while the lower decorated tape `ℓ(δ)` is purely Red,
   `R2 R1`-free, and starts with `R0` (when non-empty).
-/

@[expose] public section

namespace Stats.Permutations

attribute [-simp] List.getD_eq_getElem?_getD

local macro "by_contra " h:ident : tactic =>
  `(tactic| refine Classical.byContradiction fun $h => ?_)

/-! ### 1. Dominoes and Finite Domino Enumeration -/

/-- Canonical blue/red colouring of a domino with split height `nRed`:
entries with value `≥ nRed` are Blue (`true`), entries with value `< nRed` are Red (`false`). -/
def dominoCol (nRed : Nat) (q : List Nat) : List Bool :=
  q.map fun v => decide (nRed ≤ v)

theorem dominoCol_length (nRed : Nat) (q : List Nat) :
    (dominoCol nRed q).length = q.length := by
  simp [dominoCol]

theorem getD_dominoCol (nRed : Nat) (q : List Nat) {i : Nat} (hi : i < q.length) :
    (dominoCol nRed q).getD i false = decide (nRed ≤ q.getD i 0) := by
  unfold dominoCol
  induction q generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (by simp at hi; omega)

/-- A domino of size `n` with horizontal split `nRed ≤ n` is a `1324`-avoiding permutation `q` of
`{0, ..., n - 1}` whose canonical split colouring `dominoCol nRed q` is a valid staircase colouring. -/
def IsDomino (n nRed : Nat) (q : List Nat) : Prop :=
  nRed ≤ n ∧ IsPerm n q ∧ Avoids1324 q ∧ IsStaircaseColoured q (dominoCol nRed q)

/-- Executable boolean checker for `BlueAvoids213 p col`. -/
def blueAvoids213B (p : List Nat) (col : List Bool) : Bool :=
  let n := p.length
  (List.range n).all fun i1 =>
    (List.range n).all fun i2 =>
      if ¬ (i1 < i2) then true else
      (List.range n).all fun i3 =>
        if ¬ (i2 < i3) then true else
          if col.getD i1 false && col.getD i2 false && col.getD i3 false then
            !(decide (p.getD i2 0 < p.getD i1 0 ∧ p.getD i1 0 < p.getD i3 0))
          else true

/-- Executable boolean checker for `RedAvoids132 p col`. -/
def redAvoids132B (p : List Nat) (col : List Bool) : Bool :=
  let n := p.length
  (List.range n).all fun i1 =>
    (List.range n).all fun i2 =>
      if ¬ (i1 < i2) then true else
      (List.range n).all fun i3 =>
        if ¬ (i2 < i3) then true else
          if !(col.getD i1 false) && !(col.getD i2 false) && !(col.getD i3 false) then
            !(decide (p.getD i1 0 < p.getD i3 0 ∧ p.getD i3 0 < p.getD i2 0))
          else true

theorem blueAvoids213B_eq_true_iff (p : List Nat) (col : List Bool) :
    blueAvoids213B p col = true ↔ BlueAvoids213 p col := by
  unfold blueAvoids213B BlueAvoids213
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i1 i2 i3 h12 h23 h3n c1 c2 c3 hbad
    have s1 := h i1 (by omega) i2 (by omega)
    simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at s1
    have s2 := s1 i3 h3n
    simp [h23, c1, c2, c3] at s2
    omega
  · intro h i1 _ i2 _
    by_cases h12 : i1 < i2
    · simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range]
      intro i3 hi3
      by_cases h23 : i2 < i3
      · simp only [h23, not_true_eq_false, ↓reduceIte]
        cases c1 : col.getD i1 false <;> cases c2 : col.getD i2 false <;> cases c3 : col.getD i3 false
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp only [Bool.and_self, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
          exact h i1 i2 i3 h12 h23 hi3 c1 c2 c3
      · simp [h23]
    · simp [h12]

theorem redAvoids132B_eq_true_iff (p : List Nat) (col : List Bool) :
    redAvoids132B p col = true ↔ RedAvoids132 p col := by
  unfold redAvoids132B RedAvoids132
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i1 i2 i3 h12 h23 h3n c1 c2 c3 hbad
    have s1 := h i1 (by omega) i2 (by omega)
    simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range] at s1
    have s2 := s1 i3 h3n
    simp [h23, c1, c2, c3] at s2
    omega
  · intro h i1 _ i2 _
    by_cases h12 : i1 < i2
    · simp only [h12, not_true_eq_false, ↓reduceIte, List.all_eq_true, List.mem_range]
      intro i3 hi3
      by_cases h23 : i2 < i3
      · simp only [h23, not_true_eq_false, ↓reduceIte]
        cases c1 : col.getD i1 false <;> cases c2 : col.getD i2 false <;> cases c3 : col.getD i3 false
        · simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Bool.not_eq_true',
            decide_eq_false_iff_not]
          exact h i1 i2 i3 h12 h23 hi3 c1 c2 c3
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
        · simp
      · simp [h23]
    · simp [h12]

theorem dominoCol_noRedNEBlue (nRed : Nat) (q : List Nat) :
    NoRedNEBlue q (dominoCol nRed q) := by
  intro ib ir hbr hrn cb cr hlt
  rw [getD_dominoCol nRed q (by omega), decide_eq_true_eq] at cb
  rw [getD_dominoCol nRed q hrn, decide_eq_false_iff_not] at cr
  omega

/-- Executable boolean checker for `IsDomino n nRed q` on `q ∈ avoids1324Perms n` with `nRed ≤ n`. -/
def isDominoCellsB (nRed : Nat) (q : List Nat) : Bool :=
  let col := dominoCol nRed q
  blueAvoids213B q col && redAvoids132B q col

/-- Duplicate-free list of all dominoes `(nRed, q)` of size `n`. -/
def allDominoes (n : Nat) : List (Nat × List Nat) :=
  (List.range (n + 1)).flatMap fun nRed =>
    ((avoidsPerms1324 n).filter (isDominoCellsB nRed)).map fun q => (nRed, q)

private theorem nodup_append_disjoint {α : Type} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hd : ∀ x ∈ l1, x ∉ l2) :
    (l1 ++ l2).Nodup := by
  induction l1 with
  | nil => exact h2
  | cons z zs ih =>
    rw [List.nodup_cons] at h1
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    exact ⟨⟨h1.1, hd z List.mem_cons_self⟩,
           ih h1.2 (fun y hy => hd y (List.mem_cons_of_mem z hy))⟩

private theorem nodup_map_inj_on {α β : Type} {l : List α} (f : α → β)
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2 (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)⟩
    rintro ⟨x, hx, hxa⟩
    have hxe : x = a := hinj x (List.mem_cons_of_mem a hx) a List.mem_cons_self hxa
    exact hnd.1 (hxe ▸ hx)

private theorem nodup_flatMap_disjoint_fst {α β : Type} :
    ∀ {xs : List α} (f : α → List β),
      xs.Nodup →
      (∀ a ∈ xs, (f a).Nodup) →
      (∀ a1 ∈ xs, ∀ a2 ∈ xs, a1 ≠ a2 → ∀ y ∈ f a1, y ∉ f a2) →
      (xs.flatMap f).Nodup
  | [], _, _, _, _ => List.nodup_nil
  | a :: as, f, hnd, hfa, hdisj => by
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    refine nodup_append_disjoint (hfa a List.mem_cons_self)
      (nodup_flatMap_disjoint_fst f hnd.2
        (fun x hx => hfa x (List.mem_cons_of_mem a hx))
        (fun x1 hx1 x2 hx2 hne =>
          hdisj x1 (List.mem_cons_of_mem a hx1) x2 (List.mem_cons_of_mem a hx2) hne)) ?_
    intro y hy hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨a2, ha2, hy2⟩ := hmem
    have hne : a ≠ a2 := fun e => hnd.1 (e ▸ ha2)
    exact hdisj a List.mem_cons_self a2 (List.mem_cons_of_mem a ha2) hne y hy hy2

theorem allDominoes_nodup (n : Nat) : (allDominoes n).Nodup := by
  unfold allDominoes
  refine nodup_flatMap_disjoint_fst _
    (List.Pairwise.imp (fun h => Nat.ne_of_lt h) List.pairwise_lt_range) ?_ ?_
  · intro nRed _
    refine nodup_map_inj_on (fun q => (nRed, q))
      (List.Pairwise.filter _ (avoidsPerms1324_nodup n)) ?_
    intro x _ y _ hxy
    injection hxy
  · intro a1 _ a2 _ hne y hy1 hy2
    rw [List.mem_map] at hy1 hy2
    obtain ⟨q1, _, rfl⟩ := hy1
    obtain ⟨q2, _, heq⟩ := hy2
    injection heq with ha _
    exact hne ha.symm

theorem mem_allDominoes_iff (n nRed : Nat) (q : List Nat) :
    (nRed, q) ∈ allDominoes n ↔ IsDomino n nRed q := by
  unfold allDominoes IsDomino isDominoCellsB IsStaircaseColoured
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨nr, hnr, hmem⟩
    rw [List.mem_range] at hnr
    rw [List.mem_map] at hmem
    obtain ⟨q', hq', heq⟩ := hmem
    injection heq with hnr_eq hq_eq
    subst hnr_eq; subst hq_eq
    rw [List.mem_filter, mem_avoidsPerms1324_iff, Bool.and_eq_true,
        blueAvoids213B_eq_true_iff, redAvoids132B_eq_true_iff] at hq'
    exact ⟨by omega, hq'.1.1, hq'.1.2, dominoCol_length _ _,
           hq'.2.1, hq'.2.2, dominoCol_noRedNEBlue _ _⟩
  · rintro ⟨hle, hp, hav, _, hb, hr, _⟩
    refine ⟨nRed, List.mem_range.mpr (by omega), ?_⟩
    rw [List.mem_map]
    refine ⟨q, ?_, rfl⟩
    rw [List.mem_filter, mem_avoidsPerms1324_iff, Bool.and_eq_true,
        blueAvoids213B_eq_true_iff, redAvoids132B_eq_true_iff]
    exact ⟨⟨hp, hav⟩, hb, hr⟩

/-! ### 2. Staircase-to-Domino Compression (`encodeDomino`) -/

/-- Number of Red indices in `[0, m)` under colouring `col`. -/
def countRedIdx (m : Nat) (col : List Bool) : Nat :=
  ((List.range m).filter fun j => !(col.getD j false)).length

/-- Within-colour value rank of index `i` in `(p, col)`:
`#{j < p.length | col[j] == c ∧ p[j] < p[i]}`. -/
def rankInColor (p : List Nat) (col : List Bool) (c : Bool) (i : Nat) : Nat :=
  ((List.range p.length).filter fun j =>
    (col.getD j false == c) && decide (p.getD j 0 < p.getD i 0)).length

/-- Compressed domino permutation obtained by placing all Blue entries above all Red entries. -/
def encodeDominoPerm (p : List Nat) (col : List Bool) : List Nat :=
  let nRed := countRedIdx p.length col
  (List.range p.length).map fun i =>
    if col.getD i false then nRed + rankInColor p col true i
    else rankInColor p col false i

/-- Domino `(nRed, q)` associated to `(p, col)`. -/
def encodeDomino (p : List Nat) (col : List Bool) : Nat × List Nat :=
  (countRedIdx p.length col, encodeDominoPerm p col)

private theorem getD_map_range_nat (m : Nat) (f : Nat → Nat) {i : Nat} (hi : i < m) :
    ((List.range m).map f).getD i 0 = f i := by
  induction m with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    by_cases hik : i < k
    · have hleft : ∀ (l1 l2 : List Nat) (idx : Nat),
          idx < l1.length → (l1 ++ l2).getD idx 0 = l1.getD idx 0 := by
        intro l1 l2
        induction l1 with
        | nil => intro idx h; simp at h
        | cons a as ihl =>
          intro idx h
          cases idx with
          | zero => rfl
          | succ ii => exact ihl ii (by simp at h; omega)
      rw [hleft _ _ i (by simp; omega)]
      exact ih hik
    · have hieq : i = k := by omega
      subst hieq
      have hright : ∀ (l1 : List Nat) (x : Nat), (l1 ++ [x]).getD l1.length 0 = x := by
        intro l1 x
        induction l1 with
        | nil => rfl
        | cons _ as ihl => exact ihl
      have hr := hright ((List.range i).map f) (f i)
      simpa using hr

theorem encodeDominoPerm_length (p : List Nat) (col : List Bool) :
    (encodeDominoPerm p col).length = p.length := by
  simp [encodeDominoPerm]

theorem getD_encodeDominoPerm (p : List Nat) (col : List Bool) {i : Nat} (hi : i < p.length) :
    (encodeDominoPerm p col).getD i 0 =
      if col.getD i false then countRedIdx p.length col + rankInColor p col true i
      else rankInColor p col false i :=
  getD_map_range_nat p.length _ hi

private theorem filter_bool_partition_len (m : Nat) (col : List Bool) :
    ((List.range m).filter (fun j => col.getD j false)).length +
    ((List.range m).filter (fun j => !(col.getD j false))).length = m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append]
    cases hck : col.getD k false <;> simp [hck] <;> omega

theorem countRedIdx_le (m : Nat) (col : List Bool) : countRedIdx m col ≤ m := by
  have := filter_bool_partition_len m col
  unfold countRedIdx; omega

theorem rankInColor_lt_bound (p : List Nat) (col : List Bool) {i : Nat}
    (hi : i < p.length) :
    (col.getD i false = false → rankInColor p col false i < countRedIdx p.length col) ∧
    (col.getD i false = true → rankInColor p col true i < p.length - countRedIdx p.length col) := by
  constructor
  · intro hred
    unfold rankInColor countRedIdx
    have hnd_S : ((List.range p.length).filter fun j =>
        (col.getD j false == false) && decide (p.getD j 0 < p.getD i 0)).Nodup :=
      List.Pairwise.filter _ (List.Pairwise.imp (fun h => Nat.ne_of_lt h) List.pairwise_lt_range)
    have hi_not : i ∉ (List.range p.length).filter fun j =>
        (col.getD j false == false) && decide (p.getD j 0 < p.getD i 0) := by
      intro hm; rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm; omega
    have hnd_cons := List.nodup_cons.mpr ⟨hi_not, hnd_S⟩
    have hle := length_le_of_nodup_subset hnd_cons
      (b := (List.range p.length).filter fun j => !(col.getD j false)) ?_
    · rw [List.length_cons] at hle; omega
    · intro x hx
      rw [List.mem_cons] at hx
      rw [List.mem_filter, List.mem_range]
      rcases hx with rfl | hx'
      · exact ⟨hi, by simp [hred]⟩
      · rw [List.mem_filter, List.mem_range, Bool.and_eq_true] at hx'
        have hcx : col.getD x false = false := eq_of_beq hx'.2.1
        exact ⟨hx'.1, by simp [hcx]⟩
  · intro hblue
    unfold rankInColor
    have hnd_S : ((List.range p.length).filter fun j =>
        (col.getD j false == true) && decide (p.getD j 0 < p.getD i 0)).Nodup :=
      List.Pairwise.filter _ (List.Pairwise.imp (fun h => Nat.ne_of_lt h) List.pairwise_lt_range)
    have hi_not : i ∉ (List.range p.length).filter fun j =>
        (col.getD j false == true) && decide (p.getD j 0 < p.getD i 0) := by
      intro hm; rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm; omega
    have hnd_cons := List.nodup_cons.mpr ⟨hi_not, hnd_S⟩
    have hle := length_le_of_nodup_subset hnd_cons
      (b := (List.range p.length).filter fun j => col.getD j false) ?_
    · have hpart := filter_bool_partition_len p.length col
      unfold countRedIdx
      rw [List.length_cons] at hle; omega
    · intro x hx
      rw [List.mem_cons] at hx
      rw [List.mem_filter, List.mem_range]
      rcases hx with rfl | hx'
      · exact ⟨hi, hblue⟩
      · rw [List.mem_filter, List.mem_range, Bool.and_eq_true] at hx'
        exact ⟨hx'.1, eq_of_beq hx'.2.1⟩

theorem rankInColor_strict_mono {p : List Nat} {col : List Bool} {c : Bool} {i j : Nat}
    (hi : i < p.length) (_hj : j < p.length) (hci : col.getD i false = c)
    (hlt : p.getD i 0 < p.getD j 0) :
    rankInColor p col c i < rankInColor p col c j := by
  unfold rankInColor
  have hnd_Si : ((List.range p.length).filter fun k =>
      (col.getD k false == c) && decide (p.getD k 0 < p.getD i 0)).Nodup :=
    List.Pairwise.filter _ (List.Pairwise.imp (fun h => Nat.ne_of_lt h) List.pairwise_lt_range)
  have hi_not : i ∉ (List.range p.length).filter fun k =>
      (col.getD k false == c) && decide (p.getD k 0 < p.getD i 0) := by
    intro hm; rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm; omega
  have hnd_cons := List.nodup_cons.mpr ⟨hi_not, hnd_Si⟩
  have hle := length_le_of_nodup_subset hnd_cons
    (b := (List.range p.length).filter fun k =>
      (col.getD k false == c) && decide (p.getD k 0 < p.getD j 0)) ?_
  · rw [List.length_cons] at hle; omega
  · intro x hx
    rw [List.mem_cons] at hx
    rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    rcases hx with rfl | hx'
    · exact ⟨hi, beq_iff_eq.mpr hci, hlt⟩
    · rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hx'
      exact ⟨hx'.1, hx'.2.1, by omega⟩

theorem encodeDomino_same_color_lt_iff {p : List Nat} {col : List Bool}
    (hnd : p.Nodup) {i j : Nat} (hi : i < p.length) (hj : j < p.length)
    (hcol : col.getD i false = col.getD j false) :
    (encodeDominoPerm p col).getD i 0 < (encodeDominoPerm p col).getD j 0 ↔
      p.getD i 0 < p.getD j 0 := by
  rw [getD_encodeDominoPerm p col hi, getD_encodeDominoPerm p col hj]
  constructor
  · intro hq_lt
    by_contra hnot
    rcases Decidable.em (i = j) with rfl | hne
    · omega
    · have hne_v := nodup_getD_ne_1324 hnd hi hj hne
      have hp_ji : p.getD j 0 < p.getD i 0 := by omega
      cases hci : col.getD i false
      · have hcj : col.getD j false = false := hcol ▸ hci
        have hrm := rankInColor_strict_mono hj hi hcj hp_ji
        rw [hci, hcj] at hq_lt; simp at hq_lt; omega
      · have hcj : col.getD j false = true := hcol ▸ hci
        have hrm := rankInColor_strict_mono hj hi hcj hp_ji
        rw [hci, hcj] at hq_lt; simp at hq_lt; omega
  · intro hp_ij
    cases hci : col.getD i false
    · have hcj : col.getD j false = false := hcol ▸ hci
      have hrm := rankInColor_strict_mono hi hj hci hp_ij
      simp [hcj]; omega
    · have hcj : col.getD j false = true := hcol ▸ hci
      have hrm := rankInColor_strict_mono hi hj hci hp_ij
      simp [hcj]; omega

private theorem list_eq_of_len_getD_bool {a b : List Bool}
    (hlen : a.length = b.length)
    (hget : ∀ i < a.length, a.getD i false = b.getD i false) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have h0 := hget 0 (by simp)
      change x = y at h0
      subst h0
      congr 1
      exact ih (by simp at hlen; omega) (fun i hi => hget (i + 1) (by simp; omega))

theorem dominoCol_encodeDominoPerm (p : List Nat) (col : List Bool)
    (hclen : col.length = p.length) :
    dominoCol (countRedIdx p.length col) (encodeDominoPerm p col) = col := by
  apply list_eq_of_len_getD_bool
  · rw [dominoCol_length, encodeDominoPerm_length, hclen]
  · intro i hi
    rw [dominoCol_length, encodeDominoPerm_length] at hi
    rw [getD_dominoCol _ _ (by rw [encodeDominoPerm_length]; exact hi),
        getD_encodeDominoPerm p col hi]
    have hbd := rankInColor_lt_bound p col hi
    cases hci : col.getD i false
    · have hlt := hbd.1 hci
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
      omega
    · simp only [↓reduceIte, decide_eq_true_eq]
      omega

theorem encodeDominoPerm_isPerm {n : Nat} {p : List Nat} (hp : IsPerm n p) (col : List Bool) :
    IsPerm n (encodeDominoPerm p col) := by
  refine ⟨by rw [encodeDominoPerm_length, hp.1], ?_, ?_⟩
  · -- Prove `Nodup` from pairwise distinct `getD` entries!
    suffices hno : ∀ i j, i < j → j < (encodeDominoPerm p col).length →
        (encodeDominoPerm p col).getD i 0 ≠ (encodeDominoPerm p col).getD j 0 by
      clear hp
      generalize encodeDominoPerm p col = l at hno ⊢
      induction l with
      | nil => exact List.nodup_nil
      | cons a as ih =>
        rw [List.nodup_cons]
        refine ⟨?_, ih (fun i j hij hjl => hno (i + 1) (j + 1) (by omega) (by simp; omega))⟩
        intro hmem
        obtain ⟨k, hk, heq⟩ := (show ∃ k < as.length, as.getD k 0 = a by
          clear hno ih
          induction as with
          | nil => simp at hmem
          | cons b bs ih2 =>
            rw [List.mem_cons] at hmem
            rcases hmem with rfl | hm'
            · exact ⟨0, by simp, rfl⟩
            · obtain ⟨m, hm, hmeq⟩ := ih2 hm'
              exact ⟨m + 1, by simp; omega, hmeq⟩)
        exact hno 0 (k + 1) (by omega) (by simp; omega) heq.symm
    intro i j hij hjl
    rw [encodeDominoPerm_length] at hjl
    have hi : i < p.length := by omega
    have hbi := rankInColor_lt_bound p col hi
    have hbj := rankInColor_lt_bound p col hjl
    cases hci : col.getD i false <;> cases hcj : col.getD j false
    · -- Both Red
      have hiff := encodeDomino_same_color_lt_iff hp.2.1 hi hjl (by rw [hci, hcj])
      have hiff2 := encodeDomino_same_color_lt_iff hp.2.1 hjl hi (by rw [hcj, hci])
      have hne_v := nodup_getD_ne_1324 hp.2.1 hi hjl (by omega)
      intro heq
      rcases Nat.lt_or_gt_of_ne hne_v with h1 | h2
      · have := hiff.mpr h1; omega
      · have := hiff2.mpr h2; omega
    · -- `i` Red (`< nRed`), `j` Blue (`≥ nRed`)
      rw [getD_encodeDominoPerm p col hi, getD_encodeDominoPerm p col hjl]
      have := hbi.1 hci
      simp [hci, hcj]; omega
    · -- `i` Blue (`≥ nRed`), `j` Red (`< nRed`)
      rw [getD_encodeDominoPerm p col hi, getD_encodeDominoPerm p col hjl]
      have := hbj.1 hcj
      simp [hci, hcj]; omega
    · -- Both Blue
      have hiff := encodeDomino_same_color_lt_iff hp.2.1 hi hjl (by rw [hci, hcj])
      have hiff2 := encodeDomino_same_color_lt_iff hp.2.1 hjl hi (by rw [hcj, hci])
      have hne_v := nodup_getD_ne_1324 hp.2.1 hi hjl (by omega)
      intro heq
      rcases Nat.lt_or_gt_of_ne hne_v with h1 | h2
      · have := hiff.mpr h1; omega
      · have := hiff2.mpr h2; omega
  · intro x hx
    obtain ⟨i, hi, rfl⟩ : ∃ i < p.length, (encodeDominoPerm p col).getD i 0 = x := by
      clear hp
      have hlen := encodeDominoPerm_length p col
      suffices haux : ∀ (l : List Nat), x ∈ l → ∃ i < l.length, l.getD i 0 = x by
        obtain ⟨i, hi, heq⟩ := haux _ hx
        exact ⟨i, by omega, heq⟩
      intro l hl
      induction l with
      | nil => simp at hl
      | cons a as ih =>
        rw [List.mem_cons] at hl
        rcases hl with rfl | hl'
        · exact ⟨0, by simp, rfl⟩
        · obtain ⟨k, hk, heq⟩ := ih hl'
          exact ⟨k + 1, by simp; omega, heq⟩
    rw [getD_encodeDominoPerm p col hi]
    have hbd := rankInColor_lt_bound p col hi
    have hred_le := countRedIdx_le p.length col
    have hplen := hp.1
    cases hci : col.getD i false
    · have := hbd.1 hci; simp; omega
    · have := hbd.2 hci; simp; omega

/-- **Observation 2.2 (Bevan–Brignall–Elvey Price–Pantone 2020)**:
For every `1324`-avoiding staircase-coloured permutation `(p, col)` of length `n`,
`encodeDomino p col` is a valid domino of size `n`! -/
theorem encodeDomino_isDomino {n : Nat} {p : List Nat} {col : List Bool}
    (hp : IsPerm n p) (hav : Avoids1324 p) (hst : IsStaircaseColoured p col) :
    IsDomino n (countRedIdx p.length col) (encodeDominoPerm p col) := by
  have hcol_eq : dominoCol (countRedIdx p.length col) (encodeDominoPerm p col) = col :=
    dominoCol_encodeDominoPerm p col hst.1
  have hq_perm : IsPerm n (encodeDominoPerm p col) := encodeDominoPerm_isPerm hp col
  have hq_213 : BlueAvoids213 (encodeDominoPerm p col) col := by
    intro i1 i2 i3 h12 h23 h3q c1 c2 c3 ⟨hq21, hq13⟩
    rw [encodeDominoPerm_length] at h3q
    have hp21 := (encodeDomino_same_color_lt_iff hp.2.1 (by omega) (by omega) (by rw [c2, c1])).mp hq21
    have hp13 := (encodeDomino_same_color_lt_iff hp.2.1 (by omega) h3q (by rw [c1, c3])).mp hq13
    exact hst.2.1 i1 i2 i3 h12 h23 h3q c1 c2 c3 ⟨hp21, hp13⟩
  have hq_132 : RedAvoids132 (encodeDominoPerm p col) col := by
    intro i1 i2 i3 h12 h23 h3q c1 c2 c3 ⟨hq13, hq32⟩
    rw [encodeDominoPerm_length] at h3q
    have hp13 := (encodeDomino_same_color_lt_iff hp.2.1 (by omega) h3q (by rw [c1, c3])).mp hq13
    have hp32 := (encodeDomino_same_color_lt_iff hp.2.1 h3q (by omega) (by rw [c3, c2])).mp hq32
    exact hst.2.2.1 i1 i2 i3 h12 h23 h3q c1 c2 c3 ⟨hp13, hp32⟩
  refine ⟨by have := countRedIdx_le p.length col; have := hp.1; omega, hq_perm, ?_, ?_⟩
  · intro i1 i2 i3 i4 h12 h23 h34 h4q ⟨hq13, hq32, hq24⟩
    rw [encodeDominoPerm_length] at h4q
    have hi1 : i1 < p.length := by omega
    have hi2 : i2 < p.length := by omega
    have hi3 : i3 < p.length := by omega
    have hval_split : ∀ idx (hidx : idx < p.length),
        (col.getD idx false = true → countRedIdx p.length col ≤ (encodeDominoPerm p col).getD idx 0) ∧
        (col.getD idx false = false → (encodeDominoPerm p col).getD idx 0 < countRedIdx p.length col) := by
      intro idx hidx
      rw [getD_encodeDominoPerm p col hidx]
      have hbd := rankInColor_lt_bound p col hidx
      constructor
      · intro hb; simp [hb]
      · intro hr; have := hbd.1 hr; simp [hr]; omega
    by_cases hc3 : col.getD i3 false = true
    · have hge3 := (hval_split i3 hi3).1 hc3
      have hc2 : col.getD i2 false = true := by
        cases h : col.getD i2 false with
        | true => rfl
        | false => have := (hval_split i2 hi2).2 h; omega
      have hc4 : col.getD i4 false = true := by
        cases h : col.getD i4 false with
        | true => rfl
        | false => have := (hval_split i4 h4q).2 h; omega
      exact hq_213 i2 i3 i4 h23 h34 (by rw [encodeDominoPerm_length]; exact h4q)
        hc2 hc3 hc4 ⟨hq32, hq24⟩
    · have hc3_f : col.getD i3 false = false := Bool.eq_false_iff.mpr hc3
      by_cases hc2 : col.getD i2 false = false
      · have hlt2 := (hval_split i2 hi2).2 hc2
        have hc1 : col.getD i1 false = false := by
          cases h : col.getD i1 false with
          | false => rfl
          | true => have := (hval_split i1 hi1).1 h; omega
        exact hq_132 i1 i2 i3 h12 h23 (by rw [encodeDominoPerm_length]; exact hi3)
          hc1 hc2 hc3_f ⟨hq13, hq32⟩
      · have hc2_t : col.getD i2 false = true := by
          cases h : col.getD i2 false with
          | true => rfl
          | false => exact absurd h hc2
        have hlt3 := (hval_split i3 hi3).2 hc3_f
        have hc1_f : col.getD i1 false = false := by
          cases h : col.getD i1 false with
          | false => rfl
          | true => have := (hval_split i1 hi1).1 h; omega
        have hge2 := (hval_split i2 hi2).1 hc2_t
        have hc4_t : col.getD i4 false = true := by
          cases h : col.getD i4 false with
          | true => rfl
          | false => have := (hval_split i4 h4q).2 h; omega
        have hp13 := (encodeDomino_same_color_lt_iff hp.2.1 hi1 hi3 (by rw [hc1_f, hc3_f])).mp hq13
        have hp24 := (encodeDomino_same_color_lt_iff hp.2.1 hi2 h4q (by rw [hc2_t, hc4_t])).mp hq24
        have hno_ne := hst.2.2.2 i2 i3 h23 hi3 hc2_t hc3_f
        have hne_23 := nodup_getD_ne_1324 hp.2.1 hi2 hi3 (by omega)
        have hp32 : p.getD i3 0 < p.getD i2 0 := by omega
        exact hav i1 i2 i3 i4 h12 h23 h34 h4q ⟨hp13, hp32, hp24⟩
  · have hno_q := dominoCol_noRedNEBlue (countRedIdx p.length col) (encodeDominoPerm p col)
    rw [hcol_eq] at hno_q ⊢
    exact ⟨by rw [hst.1, encodeDominoPerm_length], hq_213, hq_132, hno_q⟩

/-! ### 3. Exact Invariance of `M = 2` Point Decorations Under Domino Compression -/

private theorem list_all_congr_1324 {α : Type} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem isBlueRLMaxB_encodeDominoPerm {p : List Nat} {col : List Bool}
    (hnd : p.Nodup) {i : Nat} (hi : i < p.length) :
    isBlueRLMaxB (encodeDominoPerm p col) col i = isBlueRLMaxB p col i := by
  unfold isBlueRLMaxB
  rw [encodeDominoPerm_length]
  cases hci : col.getD i false
  · simp
  · simp only [Bool.true_and]
    refine list_all_congr_1324 fun j hj => ?_
    rw [List.mem_range] at hj
    by_cases hij : i < j
    · cases hcj : col.getD j false
      · simp [hij]
      · have hiff := encodeDomino_same_color_lt_iff hnd hi hj (by rw [hci, hcj])
        have hd : decide (i < j) = true := decide_eq_true hij
        simp only [hd, Bool.and_self, ↓reduceIte]
        by_cases hle : p.getD j 0 ≤ p.getD i 0
        · have hqle : (encodeDominoPerm p col).getD j 0 ≤ (encodeDominoPerm p col).getD i 0 := by
            by_contra hgt
            have := hiff.mp (by omega); omega
          simp [hle, hqle]
        · have hqgt : ¬ ((encodeDominoPerm p col).getD j 0 ≤ (encodeDominoPerm p col).getD i 0) := by
            have := hiff.mpr (by omega); omega
          simp [hle, hqgt]
    · simp [hij]

theorem isRedLRMinB_encodeDominoPerm {p : List Nat} {col : List Bool}
    (hnd : p.Nodup) {i : Nat} (hi : i < p.length) :
    isRedLRMinB (encodeDominoPerm p col) col i = isRedLRMinB p col i := by
  unfold isRedLRMinB
  rw [encodeDominoPerm_length]
  cases hci : col.getD i false
  · simp only [Bool.not_false, Bool.true_and]
    refine list_all_congr_1324 fun j hj => ?_
    rw [List.mem_range] at hj
    by_cases hji : j < i
    · cases hcj : col.getD j false
      · have hiff := encodeDomino_same_color_lt_iff hnd hj hi (by rw [hcj, hci])
        have hd : decide (j < i) = true := decide_eq_true hji
        simp only [hd, Bool.not_false, Bool.and_self, ↓reduceIte]
        by_cases hle : p.getD i 0 ≤ p.getD j 0
        · have hqle : (encodeDominoPerm p col).getD i 0 ≤ (encodeDominoPerm p col).getD j 0 := by
            by_contra hgt
            have := hiff.mp (by omega); omega
          simp [hle, hqle]
        · have hqgt : ¬ ((encodeDominoPerm p col).getD i 0 ≤ (encodeDominoPerm p col).getD j 0) := by
            have := hiff.mpr (by omega); omega
          simp [hle, hqgt]
      · simp [hji]
    · simp [hji]
  · simp

theorem p_ne_encodeDominoPerm {p : List Nat} {col : List Bool}
    (hnd : p.Nodup) {i : Nat} (hi : i < p.length) (hblue : col.getD i false = true) :
    p_ne (encodeDominoPerm p col) col i = p_ne p col i := by
  unfold p_ne neBlueRLMaxList
  rw [encodeDominoPerm_length]
  refine congrArg List.length (List.filter_congr fun j hj => ?_)
  rw [List.mem_range] at hj
  rw [isBlueRLMaxB_encodeDominoPerm hnd hj]
  cases hrl : isBlueRLMaxB p col j
  · simp
  · have hcj : col.getD j false = true := by
      unfold isBlueRLMaxB at hrl; rw [Bool.and_eq_true] at hrl; exact hrl.1
    have hiff := encodeDomino_same_color_lt_iff hnd hi hj (by rw [hblue, hcj])
    simp only [Bool.and_true]
    by_cases h1 : i < j ∧ p.getD i 0 < p.getD j 0
    · have h2 : i < j ∧ (encodeDominoPerm p col).getD i 0 < (encodeDominoPerm p col).getD j 0 :=
        ⟨h1.1, hiff.mpr h1.2⟩
      simp [h1, h2]
    · have h2 : ¬ (i < j ∧ (encodeDominoPerm p col).getD i 0 < (encodeDominoPerm p col).getD j 0) :=
        fun ⟨ha, hb⟩ => h1 ⟨ha, hiff.mp hb⟩
      simp [h1, h2]

theorem q_sw_encodeDominoPerm {p : List Nat} {col : List Bool}
    (hnd : p.Nodup) {i : Nat} (hi : i < p.length) (hred : col.getD i false = false) :
    q_sw (encodeDominoPerm p col) col i = q_sw p col i := by
  unfold q_sw swRedLRMinList
  rw [encodeDominoPerm_length]
  refine congrArg List.length (List.filter_congr fun j hj => ?_)
  rw [List.mem_range] at hj
  rw [isRedLRMinB_encodeDominoPerm hnd hj]
  cases hlr : isRedLRMinB p col j
  · simp
  · have hcj : col.getD j false = false := by
      unfold isRedLRMinB at hlr; rw [Bool.and_eq_true, Bool.not_eq_true'] at hlr; exact hlr.1
    have hiff := encodeDomino_same_color_lt_iff hnd hj hi (by rw [hcj, hred])
    simp only [Bool.and_true]
    by_cases h1 : j < i ∧ p.getD j 0 < p.getD i 0
    · have h2 : j < i ∧ (encodeDominoPerm p col).getD j 0 < (encodeDominoPerm p col).getD i 0 :=
        ⟨h1.1, hiff.mpr h1.2⟩
      simp [h1, h2]
    · have h2 : ¬ (j < i ∧ (encodeDominoPerm p col).getD j 0 < (encodeDominoPerm p col).getD i 0) :=
        fun ⟨ha, hb⟩ => h1 ⟨ha, hiff.mp hb⟩
      simp [h1, h2]

theorem decorLetterAtM2_encodeDominoPerm {p : List Nat} {col : List Bool}
    (hnd : p.Nodup) {i : Nat} (hi : i < p.length) :
    decorLetterAtM2 (encodeDominoPerm p col) col i = decorLetterAtM2 p col i := by
  unfold decorLetterAtM2
  cases hci : col.getD i false
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [q_sw_encodeDominoPerm hnd hi hci]
  · simp only [↓reduceIte]
    rw [p_ne_encodeDominoPerm hnd hi hci]

/-! ### 4. Decorated Domino Tapes, Binary Value-Colour Shuffles, and Injectivity -/

/-- Upper (Blue) `M = 2` decorated tape `u(δ)` of a domino `(nRed, q)` of size `n`,
ordered from bottom to top (`v = nRed, ..., n - 1`). -/
def dominoBlueTapeM2 (n nRed : Nat) (q : List Nat) : List DecorM2 :=
  let col := dominoCol nRed q
  (List.range (n - nRed)).map fun r => decorLetterAtM2 q col (invPos1324 q (nRed + r))

/-- Lower (Red) `M = 2` decorated tape `ℓ(δ)` of a domino `(nRed, q)` of size `n`,
ordered from bottom to top (`v = 0, ..., nRed - 1`). -/
def dominoRedTapeM2 (nRed : Nat) (q : List Nat) : List DecorM2 :=
  let col := dominoCol nRed q
  (List.range nRed).map fun r => decorLetterAtM2 q col (invPos1324 q r)

/-- Binary value-colour word `χ(p, col)` reading `v = 0, ..., n - 1` (`true` = Blue, `false` = Red). -/
def valChi (n : Nat) (p : List Nat) (col : List Bool) : List Bool :=
  (List.range n).map fun v => col.getD (invPos1324 p v) false

/-- Interleave a Blue tape `xs` and a Red tape `ys` according to a binary word `χ : List Bool`. -/
def interleaveByChi {α : Type} : List Bool → List α → List α → List α
  | [], _, _ => []
  | true :: cs, x :: xs, ys => x :: interleaveByChi cs xs ys
  | true :: cs, [], ys => interleaveByChi cs [] ys
  | false :: cs, xs, y :: ys => y :: interleaveByChi cs xs ys
  | false :: cs, xs, [] => interleaveByChi cs xs []

theorem map_interleaveByChi {α β : Type} (f : α → β) :
    ∀ (χ : List Bool) (xs ys : List α),
      (interleaveByChi χ xs ys).map f = interleaveByChi χ (xs.map f) (ys.map f)
  | [], _, _ => rfl
  | true :: cs, [], ys => map_interleaveByChi f cs [] ys
  | true :: cs, x :: xs, ys => congrArg (f x :: ·) (map_interleaveByChi f cs xs ys)
  | false :: cs, xs, [] => map_interleaveByChi f cs xs []
  | false :: cs, xs, y :: ys => congrArg (f y :: ·) (map_interleaveByChi f cs xs ys)

/-- Duplicate-free enumeration of all `C(a + b, a)` binary words with `a` `true`s and `b` `false`s. -/
def allChiWords : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | a + 1, 0 => (allChiWords a 0).map (true :: ·)
  | 0, b + 1 => (allChiWords 0 b).map (false :: ·)
  | a + 1, b + 1 =>
    (allChiWords a (b + 1)).map (true :: ·) ++
    (allChiWords (a + 1) b).map (false :: ·)

private theorem nodup_map_cons_bool (b : Bool) {ls : List (List Bool)} (h : ls.Nodup) :
    (ls.map (b :: ·)).Nodup := by
  induction ls with
  | nil => exact List.nodup_nil
  | cons w ws ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih h.2⟩
    rintro ⟨w', hw', heq⟩
    injection heq with _ hww
    exact h.1 (hww ▸ hw')

theorem allChiWords_nodup : ∀ (a b : Nat), (allChiWords a b).Nodup
  | 0, 0 => by simp [allChiWords]
  | a + 1, 0 => by unfold allChiWords; exact nodup_map_cons_bool true (allChiWords_nodup a 0)
  | 0, b + 1 => by unfold allChiWords; exact nodup_map_cons_bool false (allChiWords_nodup 0 b)
  | a + 1, b + 1 => by
    unfold allChiWords
    refine nodup_append_disjoint
      (nodup_map_cons_bool true (allChiWords_nodup a (b + 1)))
      (nodup_map_cons_bool false (allChiWords_nodup (a + 1) b)) ?_
    intro w hw1 hw2
    rw [List.mem_map] at hw1 hw2
    obtain ⟨_, _, rfl⟩ := hw1
    obtain ⟨_, _, heq⟩ := hw2
    simp at heq

/-- Count occurrences of boolean `c` in `χ : List Bool`. -/
def countBool (c : Bool) (χ : List Bool) : Nat :=
  (χ.filter (· == c)).length

private theorem countBool_nil (c : Bool) : countBool c [] = 0 := rfl

private theorem countBool_cons (c b : Bool) (cs : List Bool) :
    countBool c (b :: cs) = (if b == c then 1 else 0) + countBool c cs := by
  unfold countBool
  simp only [List.filter]
  cases b == c <;> simp <;> omega

theorem mem_allChiWords_iff :
    ∀ (a b : Nat) (χ : List Bool),
      χ ∈ allChiWords a b ↔ countBool true χ = a ∧ countBool false χ = b
  | 0, 0, [] => by simp [allChiWords, countBool_nil]
  | 0, 0, b0 :: cs => by
    simp only [allChiWords, List.mem_singleton, reduceCtorEq, false_iff, countBool_cons]
    cases b0 <;> simp <;> omega
  | a + 1, 0, [] => by simp [allChiWords, countBool_nil]
  | a + 1, 0, true :: cs => by
    simp only [allChiWords, List.mem_map, countBool_cons]
    constructor
    · rintro ⟨w, hw, heq⟩
      injection heq with _ hwc; subst hwc
      obtain ⟨h1, h2⟩ := (mem_allChiWords_iff a 0 w).mp hw
      exact ⟨by simp; omega, by simpa using h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨cs, (mem_allChiWords_iff a 0 cs).mpr ⟨by simp at h1; omega, by simpa using h2⟩, rfl⟩
  | a + 1, 0, false :: cs => by
    simp only [allChiWords, List.mem_map, countBool_cons]
    constructor
    · rintro ⟨_, _, heq⟩; simp at heq
    · rintro ⟨_, h2⟩; simp at h2
  | 0, b + 1, [] => by simp [allChiWords, countBool_nil]
  | 0, b + 1, true :: cs => by
    simp only [allChiWords, List.mem_map, countBool_cons]
    constructor
    · rintro ⟨_, _, heq⟩; simp at heq
    · rintro ⟨h1, _⟩; simp at h1
  | 0, b + 1, false :: cs => by
    simp only [allChiWords, List.mem_map, countBool_cons]
    constructor
    · rintro ⟨w, hw, heq⟩
      injection heq with _ hwc; subst hwc
      obtain ⟨h1, h2⟩ := (mem_allChiWords_iff 0 b w).mp hw
      exact ⟨by simpa using h1, by simp; omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨cs, (mem_allChiWords_iff 0 b cs).mpr ⟨by simpa using h1, by simp at h2; omega⟩, rfl⟩
  | a + 1, b + 1, [] => by simp [allChiWords, countBool_nil]
  | a + 1, b + 1, true :: cs => by
    simp only [allChiWords, List.mem_append, List.mem_map, countBool_cons]
    constructor
    · rintro (⟨w, hw, heq⟩ | ⟨_, _, heq⟩)
      · injection heq with _ hwc; subst hwc
        obtain ⟨h1, h2⟩ := (mem_allChiWords_iff a (b + 1) w).mp hw
        exact ⟨by simp; omega, by simpa using h2⟩
      · simp at heq
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨cs, (mem_allChiWords_iff a (b + 1) cs).mpr
        ⟨by simp at h1; omega, by simpa using h2⟩, rfl⟩
  | a + 1, b + 1, false :: cs => by
    simp only [allChiWords, List.mem_append, List.mem_map, countBool_cons]
    constructor
    · rintro (⟨_, _, heq⟩ | ⟨w, hw, heq⟩)
      · simp at heq
      · injection heq with _ hwc; subst hwc
        obtain ⟨h1, h2⟩ := (mem_allChiWords_iff (a + 1) b w).mp hw
        exact ⟨by simpa using h1, by simp; omega⟩
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨cs, (mem_allChiWords_iff (a + 1) b cs).mpr
        ⟨by simpa using h1, by simp at h2; omega⟩, rfl⟩

private theorem getD_interleaveByChi {α : Type} (d : α) :
    ∀ (χ : List Bool) (xs ys : List α) (k : Nat),
      countBool true χ ≤ xs.length →
      countBool false χ ≤ ys.length →
      k < χ.length →
      (interleaveByChi χ xs ys).getD k d =
        if χ.getD k false then xs.getD (countBool true (χ.take k)) d
        else ys.getD (countBool false (χ.take k)) d
  | [], _, _, _, _, _, hk => by simp at hk
  | true :: cs, [], _, _, htx, _, _ => by rw [countBool_cons] at htx; simp at htx
  | true :: cs, x :: xs, ys, 0, _, _, _ => rfl
  | true :: cs, x :: xs, ys, k + 1, htx, hfy, hk => by
    simp only [interleaveByChi, List.take_succ_cons]
    have h1 : countBool true cs ≤ xs.length := by
      rw [countBool_cons] at htx; simp at htx; omega
    have h2 : countBool true (true :: cs.take k) = countBool true (cs.take k) + 1 := by
      rw [countBool_cons]; simp; omega
    have h3 : countBool false (true :: cs.take k) = countBool false (cs.take k) := by
      rw [countBool_cons]; simp
    have ih := getD_interleaveByChi d cs xs ys k h1
      (by rw [countBool_cons] at hfy; simpa using hfy) (by simp at hk; omega)
    change (interleaveByChi cs xs ys).getD k d =
      if cs.getD k false then (x :: xs).getD (countBool true (true :: cs.take k)) d
      else ys.getD (countBool false (true :: cs.take k)) d
    rw [ih, h2, h3]
    cases cs.getD k false <;> rfl
  | false :: cs, _, [], _, _, hfy, _ => by rw [countBool_cons] at hfy; simp at hfy
  | false :: cs, xs, y :: ys, 0, _, _, _ => rfl
  | false :: cs, xs, y :: ys, k + 1, htx, hfy, hk => by
    simp only [interleaveByChi, List.take_succ_cons]
    have h1 : countBool false cs ≤ ys.length := by
      rw [countBool_cons] at hfy; simp at hfy; omega
    have h2 : countBool true (false :: cs.take k) = countBool true (cs.take k) := by
      rw [countBool_cons]; simp
    have h3 : countBool false (false :: cs.take k) = countBool false (cs.take k) + 1 := by
      rw [countBool_cons]; simp; omega
    have ih := getD_interleaveByChi d cs xs ys k
      (by rw [countBool_cons] at htx; simpa using htx) h1 (by simp at hk; omega)
    change (interleaveByChi cs xs ys).getD k d =
      if cs.getD k false then xs.getD (countBool true (false :: cs.take k)) d
      else (y :: ys).getD (countBool false (false :: cs.take k)) d
    rw [ih, h2, h3]
    cases cs.getD k false <;> rfl

private theorem length_interleaveByChi {α : Type} :
    ∀ (χ : List Bool) (xs ys : List α),
      countBool true χ ≤ xs.length →
      countBool false χ ≤ ys.length →
      (interleaveByChi χ xs ys).length = χ.length
  | [], _, _, _, _ => rfl
  | true :: cs, [], _, htx, _ => by rw [countBool_cons] at htx; simp at htx
  | true :: cs, _ :: xs, ys, htx, hfy => by
    simp only [interleaveByChi, List.length_cons]
    rw [length_interleaveByChi cs xs ys
      (by rw [countBool_cons] at htx; simp at htx; omega)
      (by rw [countBool_cons] at hfy; simpa using hfy)]
  | false :: cs, _, [], _, hfy => by rw [countBool_cons] at hfy; simp at hfy
  | false :: cs, xs, _ :: ys, htx, hfy => by
    simp only [interleaveByChi, List.length_cons]
    rw [length_interleaveByChi cs xs ys
      (by rw [countBool_cons] at htx; simpa using htx)
      (by rw [countBool_cons] at hfy; simp at hfy; omega)]

private theorem take_map_range_eq {α : Type} (f : Nat → α) :
    ∀ (n k : Nat), k ≤ n → ((List.range n).map f).take k = (List.range k).map f
  | _, 0, _ => by simp
  | 0, _ + 1, hle => by omega
  | m + 1, k + 1, hle => by
    by_cases hkm : k = m
    · subst hkm
      exact List.take_of_length_le (by simp)
    · rw [List.range_succ, List.map_append,
          List.take_append_of_le_length (by simp; omega)]
      exact take_map_range_eq f m (k + 1) (by omega)

private theorem getD_mem_nat_dom {l : List Nat} {i : Nat} (hi : i < l.length) :
    l.getD i 0 ∈ l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => exact List.mem_cons_self
    | succ m => exact List.mem_cons_of_mem a (ih (by simp at hi; omega))

/-- Exact identity between `countBool c ((valChi n p col).take k)` (`k ≤ n`) and the number of
positions `j < p.length` of colour `c` with `p[j] < k`! -/
theorem countBool_valChi_take {n : Nat} {p : List Nat} (hp : IsPerm n p) (col : List Bool)
    (c : Bool) {k : Nat} (hk : k ≤ n) :
    countBool c ((valChi n p col).take k) =
      ((List.range p.length).filter fun j =>
        (col.getD j false == c) && decide (p.getD j 0 < k)).length := by
  unfold countBool valChi
  rw [take_map_range_eq _ n k hk]
  have hfl : ∀ (l : List Nat),
      ((l.map fun v => col.getD (invPos1324 p v) false).filter (· == c)).length =
        (l.filter fun v => col.getD (invPos1324 p v) false == c).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, List.filter]
      cases (col.getD (invPos1324 p a) false == c) <;> simp [ih]
  rw [hfl]
  have hnd_lhs : ((List.range k).filter fun v => col.getD (invPos1324 p v) false == c).Nodup :=
    List.Pairwise.filter _ (List.Pairwise.imp (fun h => Nat.ne_of_lt h) List.pairwise_lt_range)
  have hnd_rhs : ((List.range p.length).filter fun j =>
      (col.getD j false == c) && decide (p.getD j 0 < k)).Nodup :=
    List.Pairwise.filter _ (List.Pairwise.imp (fun h => Nat.ne_of_lt h) List.pairwise_lt_range)
  have hle1 : ((List.range k).filter fun v => col.getD (invPos1324 p v) false == c).length ≤
      ((List.range p.length).filter fun j =>
        (col.getD j false == c) && decide (p.getD j 0 < k)).length := by
    have hmap_nd : (((List.range k).filter fun v => col.getD (invPos1324 p v) false == c).map
        (invPos1324 p)).Nodup := by
      refine nodup_map_inj_on (invPos1324 p) hnd_lhs ?_
      intro u hu v hv heq
      rw [List.mem_filter, List.mem_range] at hu hv
      have hu_spec := invPos1324_spec hp (v := u) (by omega)
      have hv_spec := invPos1324_spec hp (v := v) (by omega)
      rw [← hu_spec.2, heq, hv_spec.2]
    rw [← List.length_map (f := invPos1324 p)]
    refine length_le_of_nodup_subset hmap_nd ?_
    intro j hj
    rw [List.mem_map] at hj
    obtain ⟨v, hv, rfl⟩ := hj
    rw [List.mem_filter, List.mem_range] at hv
    obtain ⟨hv_lt, hcv⟩ := hv
    obtain ⟨hj_len, hp_j⟩ := invPos1324_spec hp (v := v) (by omega)
    rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hj_len, hcv, by omega⟩
  have hle2 : ((List.range p.length).filter fun j =>
      (col.getD j false == c) && decide (p.getD j 0 < k)).length ≤
      ((List.range k).filter fun v => col.getD (invPos1324 p v) false == c).length := by
    have hmap_nd : (((List.range p.length).filter fun j =>
        (col.getD j false == c) && decide (p.getD j 0 < k)).map (fun j => p.getD j 0)).Nodup := by
      refine nodup_map_inj_on (fun j => p.getD j 0) hnd_rhs ?_
      intro i hi j hj heq
      rw [List.mem_filter, List.mem_range] at hi hj
      by_contra hne
      exact nodup_getD_ne_1324 hp.2.1 hi.1 hj.1 hne heq
    rw [← List.length_map (f := fun j => p.getD j 0)]
    refine length_le_of_nodup_subset hmap_nd ?_
    intro v hv
    rw [List.mem_map] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hj_len, hcj, hpj_k⟩ := hj
    rw [List.mem_filter, List.mem_range, invPos1324_getD hp.2.1 hj_len]
    exact ⟨hpj_k, hcj⟩
  omega

theorem valChi_mem_allChiWords {n : Nat} {p : List Nat} (hp : IsPerm n p) (col : List Bool) :
    valChi n p col ∈ allChiWords (n - countRedIdx p.length col) (countRedIdx p.length col) := by
  rw [mem_allChiWords_iff]
  have htake : (valChi n p col).take n = valChi n p col :=
    List.take_of_length_le (by simp [valChi])
  have ht := countBool_valChi_take hp col true (Nat.le_refl n)
  have hf := countBool_valChi_take hp col false (Nat.le_refl n)
  rw [htake] at ht hf
  have hall_lt : ∀ j ∈ List.range p.length, decide (p.getD j 0 < n) = true := by
    intro j hj; rw [List.mem_range] at hj
    exact decide_eq_true (hp.2.2 _ (getD_mem_nat_dom hj))
  have hft : ((List.range p.length).filter fun j =>
      (col.getD j false == true) && decide (p.getD j 0 < n)) =
      (List.range p.length).filter (fun j => col.getD j false) := by
    refine List.filter_congr fun j hj => ?_
    rw [hall_lt j hj]; cases col.getD j false <;> rfl
  have hff : ((List.range p.length).filter fun j =>
      (col.getD j false == false) && decide (p.getD j 0 < n)) =
      (List.range p.length).filter (fun j => !(col.getD j false)) := by
    refine List.filter_congr fun j hj => ?_
    rw [hall_lt j hj]; cases col.getD j false <;> rfl
  rw [hft] at ht; rw [hff] at hf
  have hpart := filter_bool_partition_len p.length col
  have hplen := hp.1
  unfold countRedIdx at *
  omega

private theorem list_eq_of_len_getD_decor {a b : List DecorM2}
    (hlen : a.length = b.length)
    (hget : ∀ i < a.length, a.getD i DecorM2.B0 = b.getD i DecorM2.B0) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have h0 := hget 0 (by simp)
      change x = y at h0
      subst h0
      congr 1
      exact ih (by simp at hlen; omega) (fun i hi => hget (i + 1) (by simp; omega))

private theorem getD_map_range_decor (m : Nat) (f : Nat → DecorM2) {i : Nat} (hi : i < m) :
    ((List.range m).map f).getD i DecorM2.B0 = f i := by
  induction m with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    by_cases hik : i < k
    · have hleft : ∀ (l1 l2 : List DecorM2) (idx : Nat),
          idx < l1.length → (l1 ++ l2).getD idx DecorM2.B0 = l1.getD idx DecorM2.B0 := by
        intro l1 l2
        induction l1 with
        | nil => intro idx h; simp at h
        | cons a as ihl =>
          intro idx h
          cases idx with
          | zero => rfl
          | succ ii => exact ihl ii (by simp at h; omega)
      rw [hleft _ _ i (by simp; omega)]
      exact ih hik
    · have hieq : i = k := by omega
      subst hieq
      have hright : ∀ (l1 : List DecorM2) (x : DecorM2),
          (l1 ++ [x]).getD l1.length DecorM2.B0 = x := by
        intro l1 x
        induction l1 with
        | nil => rfl
        | cons _ as ihl => exact ihl
      have hr := hright ((List.range i).map f) (f i)
      simpa using hr

private theorem getD_valChi (m : Nat) (p : List Nat) (col : List Bool) {v : Nat} (hv : v < m) :
    (valChi m p col).getD v false = col.getD (invPos1324 p v) false := by
  unfold valChi
  induction m with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    by_cases hvk : v < k
    · have hleft : ∀ (l1 l2 : List Bool) (idx : Nat),
          idx < l1.length → (l1 ++ l2).getD idx false = l1.getD idx false := by
        intro l1 l2
        induction l1 with
        | nil => intro idx h; simp at h
        | cons a as ihl =>
          intro idx h
          cases idx with
          | zero => rfl
          | succ ii => exact ihl ii (by simp at h; omega)
      rw [hleft _ _ v (by simp; omega)]
      exact ih hvk
    · have hveq : v = k := by omega
      subst hveq
      have hright : ∀ (l1 : List Bool) (x : Bool),
          (l1 ++ [x]).getD l1.length false = x := by
        intro l1 x
        induction l1 with
        | nil => rfl
        | cons _ as ihl => exact ihl
      have hr := hright ((List.range v).map fun u => col.getD (invPos1324 p u) false)
        (col.getD (invPos1324 p v) false)
      simpa using hr

/-- **Exact Decorated Value-Shuffle Identity**:
For every permutation `p` (`IsPerm n p`) and colouring `col` (`col.length = p.length`),
`valueWordM2 n p col` is the exact shuffle of `dominoBlueTapeM2` and `dominoRedTapeM2` of
`encodeDomino p col` controlled by `valChi n p col`! -/
theorem valueWordM2_eq_interleaveByChi {n : Nat} {p : List Nat} {col : List Bool}
    (hp : IsPerm n p) (hclen : col.length = p.length) :
    let nRed := countRedIdx p.length col
    let q := encodeDominoPerm p col
    valueWordM2 n p col =
      interleaveByChi (valChi n p col) (dominoBlueTapeM2 n nRed q) (dominoRedTapeM2 nRed q) := by
  dsimp only
  have hchi_mem := valChi_mem_allChiWords hp col
  rw [mem_allChiWords_iff] at hchi_mem
  have hub_len : (dominoBlueTapeM2 n (countRedIdx p.length col) (encodeDominoPerm p col)).length =
      n - countRedIdx p.length col := by simp [dominoBlueTapeM2]
  have hlb_len : (dominoRedTapeM2 (countRedIdx p.length col) (encodeDominoPerm p col)).length =
      countRedIdx p.length col := by simp [dominoRedTapeM2]
  have hchi_len : (valChi n p col).length = n := by simp [valChi]
  have hq_perm : IsPerm n (encodeDominoPerm p col) := encodeDominoPerm_isPerm hp col
  have hcol_q : dominoCol (countRedIdx p.length col) (encodeDominoPerm p col) = col :=
    dominoCol_encodeDominoPerm p col hclen
  apply list_eq_of_len_getD_decor
  · rw [show (valueWordM2 n p col).length = n by simp [valueWordM2],
        length_interleaveByChi _ _ _ (by omega) (by omega), hchi_len]
  · intro v hv
    rw [show (valueWordM2 n p col).length = n by simp [valueWordM2]] at hv
    rw [show (valueWordM2 n p col).getD v DecorM2.B0 =
          decorLetterAtM2 p col (invPos1324 p v) from getD_map_range_decor n _ hv]
    rw [getD_interleaveByChi DecorM2.B0 _ _ _ v (by omega) (by omega) (by omega),
        getD_valChi n p col hv]
    obtain ⟨hi_len, hp_i⟩ := invPos1324_spec hp hv
    cases hci : col.getD (invPos1324 p v) false
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcnt := countBool_valChi_take hp col false (Nat.le_of_lt hv)
      have hrk : rankInColor p col false (invPos1324 p v) =
          countBool false ((valChi n p col).take v) := by
        rw [hcnt]; unfold rankInColor; rw [hp_i]
      have hrk_lt : rankInColor p col false (invPos1324 p v) < countRedIdx p.length col :=
        (rankInColor_lt_bound p col hi_len).1 hci
      rw [← hrk]
      unfold dominoRedTapeM2
      rw [getD_map_range_decor (countRedIdx p.length col) _ hrk_lt, hcol_q]
      have hq_at : (encodeDominoPerm p col).getD (invPos1324 p v) 0 =
          rankInColor p col false (invPos1324 p v) := by
        rw [getD_encodeDominoPerm p col hi_len, hci]; simp
      have hinv_q : invPos1324 (encodeDominoPerm p col) (rankInColor p col false (invPos1324 p v)) =
          invPos1324 p v := by
        rw [← hq_at]
        exact invPos1324_getD hq_perm.2.1 (by rw [encodeDominoPerm_length]; exact hi_len)
      rw [hinv_q, decorLetterAtM2_encodeDominoPerm hp.2.1 hi_len]
    · simp only [↓reduceIte]
      have hcnt := countBool_valChi_take hp col true (Nat.le_of_lt hv)
      have hrk : rankInColor p col true (invPos1324 p v) =
          countBool true ((valChi n p col).take v) := by
        rw [hcnt]; unfold rankInColor; rw [hp_i]
      have hrk_lt : rankInColor p col true (invPos1324 p v) < n - countRedIdx p.length col := by
        have := (rankInColor_lt_bound p col hi_len).2 hci
        have hplen := hp.1; omega
      rw [← hrk]
      unfold dominoBlueTapeM2
      rw [getD_map_range_decor (n - countRedIdx p.length col) _ hrk_lt, hcol_q]
      have hq_at : (encodeDominoPerm p col).getD (invPos1324 p v) 0 =
          countRedIdx p.length col + rankInColor p col true (invPos1324 p v) := by
        rw [getD_encodeDominoPerm p col hi_len, hci]; simp
      have hinv_q : invPos1324 (encodeDominoPerm p col)
          (countRedIdx p.length col + rankInColor p col true (invPos1324 p v)) =
          invPos1324 p v := by
        rw [← hq_at]
        exact invPos1324_getD hq_perm.2.1 (by rw [encodeDominoPerm_length]; exact hi_len)
      rw [hinv_q, decorLetterAtM2_encodeDominoPerm hp.2.1 hi_len]

/-! ### 5. Main Domino-Shuffle Counting Inequality for `countAv1324 n` -/

/-- Sum of a list of natural numbers. -/
def listSum1324 : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum1324 xs

/-- Number of `M = 2` threat-accepted shuffles of a domino `(nRed, q)` of size `n`. -/
def validShufflesM2 (n nRed : Nat) (q : List Nat) : Nat :=
  let u := dominoBlueTapeM2 n nRed q
  let l := dominoRedTapeM2 nRed q
  ((allChiWords (n - nRed) nRed).filter fun χ =>
    threatAcceptsM2 (interleaveByChi χ u l)).length

private theorem length_flatMap_eq_listSum {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = listSum1324 (xs.map fun x => (f x).length) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, listSum1324, ih]

private theorem list_eq_of_len_getD_nat {a b : List Nat}
    (hlen : a.length = b.length)
    (hget : ∀ i < a.length, a.getD i 0 = b.getD i 0) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have h0 := hget 0 (by simp)
      change x = y at h0
      subst h0
      congr 1
      exact ih (by simp at hlen; omega) (fun i hi => hget (i + 1) (by simp; omega))

/-- **Injectivity of `(encodeDomino p col, valChi n p col)`**:
Two permutations `p1, p2` (`IsPerm n p1`, `IsPerm n p2`) with `encodeDomino p1 col1 =
encodeDomino p2 col2` and `valChi n p1 col1 = valChi n p2 col2` are identical (`p1 = p2`). -/
theorem encodeDomino_valChi_injective {n : Nat} {p1 p2 : List Nat} {col1 col2 : List Bool}
    (hp1 : IsPerm n p1) (hp2 : IsPerm n p2)
    (hdom : encodeDomino p1 col1 = encodeDomino p2 col2)
    (hchi : valChi n p1 col1 = valChi n p2 col2) :
    p1 = p2 := by
  unfold encodeDomino at hdom
  injection hdom with hnred hq_eq
  have hinv_eq : ∀ v < n, invPos1324 p1 v = invPos1324 p2 v := by
    intro v hv
    obtain ⟨hi1, hp1_i⟩ := invPos1324_spec hp1 hv
    obtain ⟨hi2, hp2_i⟩ := invPos1324_spec hp2 hv
    have hc_eq : col1.getD (invPos1324 p1 v) false = col2.getD (invPos1324 p2 v) false := by
      rw [← getD_valChi n p1 col1 hv, hchi, getD_valChi n p2 col2 hv]
    have hrk_eq : ∀ c : Bool,
        rankInColor p1 col1 c (invPos1324 p1 v) = rankInColor p2 col2 c (invPos1324 p2 v) := by
      intro c
      have h1 := countBool_valChi_take hp1 col1 c (Nat.le_of_lt hv)
      have h2 := countBool_valChi_take hp2 col2 c (Nat.le_of_lt hv)
      unfold rankInColor
      rw [hp1_i, hp2_i, ← h1, hchi, h2]
    have hq_val_eq :
        (encodeDominoPerm p1 col1).getD (invPos1324 p1 v) 0 =
        (encodeDominoPerm p2 col2).getD (invPos1324 p2 v) 0 := by
      rw [getD_encodeDominoPerm p1 col1 hi1, getD_encodeDominoPerm p2 col2 hi2,
          hnred, hc_eq, hrk_eq true, hrk_eq false]
    rw [hq_eq] at hq_val_eq
    have hq2_perm : IsPerm n (encodeDominoPerm p2 col2) := encodeDominoPerm_isPerm hp2 col2
    have hplen12 : p1.length = p2.length := by rw [hp1.1, hp2.1]
    by_contra hne
    exact nodup_getD_ne_1324 hq2_perm.2.1
      (by rw [encodeDominoPerm_length]; omega)
      (by rw [encodeDominoPerm_length]; exact hi2)
      hne hq_val_eq
  apply list_eq_of_len_getD_nat (by rw [hp1.1, hp2.1])
  intro i hi
  have hv1 : p1.getD i 0 < n := hp1.2.2 _ (getD_mem_nat_dom hi)
  have hpos2 : invPos1324 p2 (p1.getD i 0) = i := by
    rw [← hinv_eq _ hv1, invPos1324_getD hp1.2.1 hi]
  have hspec2 := (invPos1324_spec hp2 hv1).2
  rw [hpos2] at hspec2
  exact hspec2.symm

/-- **Main Combinatorial Domino-Shuffle Upper Bound on `|Av_n(1324)|`**:
Every `1324`-avoiding permutation `p` of length `n` injects via
`p ↦ (encodeDomino p (greedyGrid p), valChi n p (greedyGrid p))`
into the disjoint union over all dominoes `(nRed, q) ∈ allDominoes n` of `M = 2` threat-accepted
value shuffles! -/
theorem countAv1324_le_sum_domino_shufflesM2 (n : Nat) :
    countAv1324 n ≤ listSum1324 ((allDominoes n).map fun d => validShufflesM2 n d.1 d.2) := by
  let pairs : List ((Nat × List Nat) × List Bool) :=
    (allDominoes n).flatMap fun d =>
      ((allChiWords (n - d.1) d.1).filter fun χ =>
        threatAcceptsM2 (interleaveByChi χ (dominoBlueTapeM2 n d.1 d.2) (dominoRedTapeM2 d.1 d.2))).map
        fun χ => (d, χ)
  have hpairs_len : pairs.length =
      listSum1324 ((allDominoes n).map fun d => validShufflesM2 n d.1 d.2) := by
    unfold pairs
    rw [length_flatMap_eq_listSum]
    congr 1
    suffices hmap : ∀ ds : List (Nat × List Nat),
        (ds.map fun d =>
          (((allChiWords (n - d.1) d.1).filter fun χ =>
            threatAcceptsM2 (interleaveByChi χ (dominoBlueTapeM2 n d.1 d.2)
              (dominoRedTapeM2 d.1 d.2))).map fun χ => (d, χ)).length) =
        (ds.map fun d => validShufflesM2 n d.1 d.2) from hmap (allDominoes n)
    intro ds
    induction ds with
    | nil => rfl
    | cons d rest _ =>
      simp only [List.map_cons, List.length_map, validShufflesM2]
  rw [← hpairs_len]
  unfold countAv1324
  let enc : List Nat → (Nat × List Nat) × List Bool :=
    fun p => (encodeDomino p (greedyGrid p), valChi n p (greedyGrid p))
  have hnd_src : (avoidsPerms1324 n).Nodup := avoidsPerms1324_nodup n
  have hmem_src : ∀ p ∈ avoidsPerms1324 n, IsPerm n p ∧ Avoids1324 p :=
    fun p hp => (mem_avoidsPerms1324_iff n p).mp hp
  have hnd_img : ((avoidsPerms1324 n).map enc).Nodup := by
    refine nodup_map_inj_on enc hnd_src ?_
    intro q1 hq1 q2 hq2 heq
    have h1 := hmem_src q1 hq1
    have h2 := hmem_src q2 hq2
    unfold enc at heq
    injection heq with hdom hchi
    exact encodeDomino_valChi_injective h1.1 h2.1 hdom hchi
  rw [← List.length_map (f := enc) (as := avoidsPerms1324 n)]
  refine length_le_of_nodup_subset hnd_img ?_
  intro y hy
  rw [List.mem_map] at hy
  obtain ⟨p, hp_in, rfl⟩ := hy
  obtain ⟨hp, hav⟩ := hmem_src p hp_in
  have hst := greedyGrid_isStaircaseColoured hp hav
  have hdom := encodeDomino_isDomino hp hav hst
  have hacc := threatAcceptsM2_greedyGrid hp hav
  rw [valueWordM2_eq_interleaveByChi hp hst.1] at hacc
  unfold pairs enc
  rw [List.mem_flatMap]
  refine ⟨encodeDomino p (greedyGrid p), ?_, ?_⟩
  · unfold encodeDomino; rw [mem_allDominoes_iff]; exact hdom
  · rw [List.mem_map]
    refine ⟨valChi n p (greedyGrid p), ?_, rfl⟩
    rw [List.mem_filter]
    have hchi_in := valChi_mem_allChiWords hp (greedyGrid p)
    exact ⟨hchi_in, hacc⟩

/-! ### 6. Domino Tape Shape Invariants (`u(δ)` is `B1 B2`-Free, `ℓ(δ)` is `R2 R1`-Free) -/

/-- `isBlueDecorM2 x` is `true` on `{B0, B1, B2}` and `false` on `{R0, R1, R2}`. -/
def isBlueDecorM2 : DecorM2 → Bool
  | DecorM2.B0 | DecorM2.B1 | DecorM2.B2 => true
  | DecorM2.R0 | DecorM2.R1 | DecorM2.R2 => false

/-- `noB1B2 u` checks that `B1` is never immediately followed by `B2` in `u`. -/
def noB1B2 : List DecorM2 → Bool
  | [] | [_] => true
  | DecorM2.B1 :: DecorM2.B2 :: _ => false
  | _ :: y :: rest => noB1B2 (y :: rest)

/-- `noR2R1 l` checks that `R2` is never immediately followed by `R1` in `l`. -/
def noR2R1 : List DecorM2 → Bool
  | [] | [_] => true
  | DecorM2.R2 :: DecorM2.R1 :: _ => false
  | _ :: y :: rest => noR2R1 (y :: rest)

private theorem noB1B2_of_no_adj {u : List DecorM2}
    (h : ∀ k, k + 1 < u.length →
      ¬ (u.getD k DecorM2.B0 = DecorM2.B1 ∧ u.getD (k + 1) DecorM2.B0 = DecorM2.B2)) :
    noB1B2 u = true := by
  induction u with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      have h0 := h 0 (by simp)
      change ¬ (a = DecorM2.B1 ∧ b = DecorM2.B2) at h0
      have htail : noB1B2 (b :: tail) = true :=
        ih (fun k hk => h (k + 1) (by simp at hk ⊢; omega))
      cases a <;> cases b <;> first | exact absurd ⟨rfl, rfl⟩ h0 | exact htail

private theorem noR2R1_of_no_adj {l : List DecorM2}
    (h : ∀ k, k + 1 < l.length →
      ¬ (l.getD k DecorM2.B0 = DecorM2.R2 ∧ l.getD (k + 1) DecorM2.B0 = DecorM2.R1)) :
    noR2R1 l = true := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      have h0 := h 0 (by simp)
      change ¬ (a = DecorM2.R2 ∧ b = DecorM2.R1) at h0
      have htail : noR2R1 (b :: tail) = true :=
        ih (fun k hk => h (k + 1) (by simp at hk ⊢; omega))
      cases a <;> cases b <;> first | exact absurd ⟨rfl, rfl⟩ h0 | exact htail

theorem dominoBlueTapeM2_allBlue {n nRed : Nat} {q : List Nat}
    (hd : IsDomino n nRed q) :
    (dominoBlueTapeM2 n nRed q).all isBlueDecorM2 = true := by
  unfold dominoBlueTapeM2
  rw [List.all_map, List.all_eq_true]
  intro r hr
  rw [List.mem_range] at hr
  obtain ⟨hi, hqi⟩ := invPos1324_spec hd.2.1 (v := nRed + r) (by omega)
  have hc : (dominoCol nRed q).getD (invPos1324 q (nRed + r)) false = true := by
    rw [getD_dominoCol nRed q hi, hqi, decide_eq_true_eq]; omega
  unfold decorLetterAtM2
  simp only [hc, ↓reduceIte, Function.comp_apply]
  by_cases h0 : p_ne q (dominoCol nRed q) (invPos1324 q (nRed + r)) == 0
  · simp [h0, isBlueDecorM2]
  · by_cases h1 : p_ne q (dominoCol nRed q) (invPos1324 q (nRed + r)) == 1 <;>
      simp [h0, h1, isBlueDecorM2]

theorem dominoRedTapeM2_allRed {n nRed : Nat} {q : List Nat}
    (hd : IsDomino n nRed q) :
    (dominoRedTapeM2 nRed q).all (fun x => !(isBlueDecorM2 x)) = true := by
  unfold dominoRedTapeM2
  rw [List.all_map, List.all_eq_true]
  intro r hr
  rw [List.mem_range] at hr
  obtain ⟨hi, hqi⟩ := invPos1324_spec hd.2.1 (v := r) (by have := hd.1; omega)
  have hc : (dominoCol nRed q).getD (invPos1324 q r) false = false := by
    rw [getD_dominoCol nRed q hi, hqi, decide_eq_false_iff_not]; omega
  unfold decorLetterAtM2
  simp only [hc, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
  by_cases h0 : q_sw q (dominoCol nRed q) (invPos1324 q r) == 0
  · simp [h0, isBlueDecorM2]
  · by_cases h1 : q_sw q (dominoCol nRed q) (invPos1324 q r) == 1 <;>
      simp [h0, h1, isBlueDecorM2]

theorem dominoBlueTapeM2_noB1B2 {n nRed : Nat} {q : List Nat}
    (hd : IsDomino n nRed q) :
    noB1B2 (dominoBlueTapeM2 n nRed q) = true := by
  apply noB1B2_of_no_adj
  intro k hk ⟨hb1, hb2⟩
  have hlen : (dominoBlueTapeM2 n nRed q).length = n - nRed := by simp [dominoBlueTapeM2]
  rw [hlen] at hk
  rw [show (dominoBlueTapeM2 n nRed q).getD k DecorM2.B0 =
        decorLetterAtM2 q (dominoCol nRed q) (invPos1324 q (nRed + k)) from
      getD_map_range_decor (n - nRed) _ (by omega)] at hb1
  rw [show (dominoBlueTapeM2 n nRed q).getD (k + 1) DecorM2.B0 =
        decorLetterAtM2 q (dominoCol nRed q) (invPos1324 q (nRed + (k + 1))) from
      getD_map_range_decor (n - nRed) _ hk] at hb2
  obtain ⟨hi1, hq1⟩ := invPos1324_spec hd.2.1 (v := nRed + k) (by omega)
  obtain ⟨hi2, hq2⟩ := invPos1324_spec hd.2.1 (v := nRed + (k + 1)) (by omega)
  have hc1 : (dominoCol nRed q).getD (invPos1324 q (nRed + k)) false = true := by
    rw [getD_dominoCol nRed q hi1, hq1, decide_eq_true_eq]; omega
  have hc2 : (dominoCol nRed q).getD (invPos1324 q (nRed + (k + 1))) false = true := by
    rw [getD_dominoCol nRed q hi2, hq2, decide_eq_true_eq]; omega
  have hp1 : p_ne q (dominoCol nRed q) (invPos1324 q (nRed + k)) = 1 := by
    unfold decorLetterAtM2 at hb1
    simp only [hc1, ↓reduceIte] at hb1
    by_cases h0 : p_ne q (dominoCol nRed q) (invPos1324 q (nRed + k)) == 0
    · simp [h0] at hb1
    · by_cases h1 : p_ne q (dominoCol nRed q) (invPos1324 q (nRed + k)) == 1
      · exact eq_of_beq h1
      · simp [h0, h1] at hb1
  have hp2 : 2 ≤ p_ne q (dominoCol nRed q) (invPos1324 q (nRed + (k + 1))) := by
    unfold decorLetterAtM2 at hb2
    simp only [hc2, ↓reduceIte] at hb2
    by_cases h0 : p_ne q (dominoCol nRed q) (invPos1324 q (nRed + (k + 1))) == 0
    · simp [h0] at hb2
    · by_cases h1 : p_ne q (dominoCol nRed q) (invPos1324 q (nRed + (k + 1))) == 1
      · simp [h0, h1] at hb2
      · have hne0 : p_ne q (dominoCol nRed q) (invPos1324 q (nRed + (k + 1))) ≠ 0 :=
          fun e => h0 (beq_iff_eq.mpr e)
        have hne1 : p_ne q (dominoCol nRed q) (invPos1324 q (nRed + (k + 1))) ≠ 1 :=
          fun e => h1 (beq_iff_eq.mpr e)
        omega
  have hmono := blue_p_ne_monotone hd.2.1.2.1 hd.2.2.2.2.1 hi1 hi2 hc1 hc2
    (by omega)
    (fun z _ _ ⟨hz1, hz2⟩ => by omega)
    (by omega)
  omega

theorem dominoRedTapeM2_noR2R1 {n nRed : Nat} {q : List Nat}
    (hd : IsDomino n nRed q) :
    noR2R1 (dominoRedTapeM2 nRed q) = true := by
  apply noR2R1_of_no_adj
  intro k hk ⟨hr2, hr1⟩
  have hlen : (dominoRedTapeM2 nRed q).length = nRed := by simp [dominoRedTapeM2]
  rw [hlen] at hk
  have hnred := hd.1
  rw [show (dominoRedTapeM2 nRed q).getD k DecorM2.B0 =
        decorLetterAtM2 q (dominoCol nRed q) (invPos1324 q k) from
      getD_map_range_decor nRed _ (by omega)] at hr2
  rw [show (dominoRedTapeM2 nRed q).getD (k + 1) DecorM2.B0 =
        decorLetterAtM2 q (dominoCol nRed q) (invPos1324 q (k + 1)) from
      getD_map_range_decor nRed _ hk] at hr1
  obtain ⟨hi1, hq1⟩ := invPos1324_spec hd.2.1 (v := k) (by omega)
  obtain ⟨hi2, hq2⟩ := invPos1324_spec hd.2.1 (v := k + 1) (by omega)
  have hc1 : (dominoCol nRed q).getD (invPos1324 q k) false = false := by
    rw [getD_dominoCol nRed q hi1, hq1, decide_eq_false_iff_not]; omega
  have hc2 : (dominoCol nRed q).getD (invPos1324 q (k + 1)) false = false := by
    rw [getD_dominoCol nRed q hi2, hq2, decide_eq_false_iff_not]; omega
  have hqs1 : 2 ≤ q_sw q (dominoCol nRed q) (invPos1324 q k) := by
    unfold decorLetterAtM2 at hr2
    simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hr2
    by_cases h0 : q_sw q (dominoCol nRed q) (invPos1324 q k) == 0
    · simp [h0] at hr2
    · by_cases h1 : q_sw q (dominoCol nRed q) (invPos1324 q k) == 1
      · simp [h0, h1] at hr2
      · have hne0 : q_sw q (dominoCol nRed q) (invPos1324 q k) ≠ 0 :=
          fun e => h0 (beq_iff_eq.mpr e)
        have hne1 : q_sw q (dominoCol nRed q) (invPos1324 q k) ≠ 1 :=
          fun e => h1 (beq_iff_eq.mpr e)
        omega
  have hqs2 : q_sw q (dominoCol nRed q) (invPos1324 q (k + 1)) = 1 := by
    unfold decorLetterAtM2 at hr1
    simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hr1
    by_cases h0 : q_sw q (dominoCol nRed q) (invPos1324 q (k + 1)) == 0
    · simp [h0] at hr1
    · by_cases h1 : q_sw q (dominoCol nRed q) (invPos1324 q (k + 1)) == 1
      · exact eq_of_beq h1
      · simp [h0, h1] at hr1
  have hmono := red_q_sw_monotone hd.2.1.2.1 hd.2.2.2.2.2.1 hi1 hi2 hc1 hc2
    (by omega)
    (fun z _ _ ⟨hz1, hz2⟩ => by omega)
    (by omega)
  omega

end Stats.Permutations
