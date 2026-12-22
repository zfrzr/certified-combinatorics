module

/-!
# Core Permutation & Finite-List Counting Foundations (`Stats.Permutations.Basic`)

Shared zero-Mathlib (`Init`/`Std` only) foundations for classical permutation pattern avoidance:

1. **Permutations of `{0, ..., n - 1}` (`IsPerm`, `allPerms`)**:
   Executable duplicate-free enumeration `allPerms n` with `allPerms_nodup`, pigeonhole
   surjectivity `IsPerm.mem_of_lt`, and exact membership characterization `mem_allPerms_iff`.
2. **Finite-list injection & product cardinality helpers**:
   `length_le_of_nodup_subset`, `nodup_map_of_injOn`, `length_le_of_injOn`,
   `product_list_nodup`, `product_list_length`, and `flatMap_length_le`.
3. **Skew sum (`skewSum`) & exponential-vs-polynomial amplification (`two_mul_pow_le_succ_pow`, `poly_le_pow2`)**:
   Reusable building blocks for supermultiplicativity and asymptotic rational-power bounds.
-/

@[expose] public section

namespace Stats.Permutations

/-! ### 1. Permutations of `{0, ..., n - 1}` and Exact Enumeration (`allPerms`) -/

/-- `IsPerm n p` holds when `p` has length `n`, has no duplicate entries, and every entry is `< n`. -/
def IsPerm (n : Nat) (p : List Nat) : Prop :=
  p.length = n ∧ p.Nodup ∧ ∀ x ∈ p, x < n

/-- Insert `x` at every position `0 .. l.length` of `l`. -/
def insertEverywhere (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | a :: as => (x :: a :: as) :: (insertEverywhere x as).map (a :: ·)

/-- Enumerate all `n!` permutations of `{0, ..., n - 1}`. -/
def allPerms : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (allPerms n).flatMap (insertEverywhere n)

private theorem length_of_mem_insertEverywhere {x : Nat} {l q : List Nat}
    (hq : q ∈ insertEverywhere x l) : q.length = l.length + 1 := by
  induction l generalizing q with
  | nil =>
    simp only [insertEverywhere, List.mem_singleton] at hq
    subst hq; simp
  | cons a as ih =>
    simp only [insertEverywhere, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨q', hq', rfl⟩
    · simp
    · simp [ih hq']

private theorem mem_of_mem_insertEverywhere {x y : Nat} {l q : List Nat}
    (hq : q ∈ insertEverywhere x l) : y ∈ q ↔ y = x ∨ y ∈ l := by
  induction l generalizing q with
  | nil =>
    simp only [insertEverywhere, List.mem_singleton] at hq
    subst hq; simp
  | cons a as ih =>
    simp only [insertEverywhere, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨q', hq', rfl⟩
    · simp
    · simp only [List.mem_cons, ih hq']
      constructor
      · rintro (rfl | rfl | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | rfl | h')
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h')

private theorem nodup_of_mem_insertEverywhere {x : Nat} {l q : List Nat}
    (hl : l.Nodup) (hx : x ∉ l) (hq : q ∈ insertEverywhere x l) : q.Nodup := by
  induction l generalizing q with
  | nil =>
    simp only [insertEverywhere, List.mem_singleton] at hq
    subst hq; simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    simp only [List.mem_cons, not_or] at hx
    simp only [insertEverywhere, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨q', hq', rfl⟩
    · rw [List.nodup_cons]
      refine ⟨?_, List.nodup_cons.mpr hl⟩
      simp [hx.1, hx.2]
    · rw [List.nodup_cons]
      refine ⟨fun ha => ?_, ih hl.2 hx.2 hq'⟩
      rw [mem_of_mem_insertEverywhere hq'] at ha
      rcases ha with rfl | ha'
      · exact hx.1 rfl
      · exact hl.1 ha'

private theorem erase_of_mem_insertEverywhere {x : Nat} {l q : List Nat}
    (hx : x ∉ l) (hq : q ∈ insertEverywhere x l) : q.erase x = l := by
  induction l generalizing q with
  | nil =>
    simp only [insertEverywhere, List.mem_singleton] at hq
    subst hq; simp
  | cons a as ih =>
    simp only [List.mem_cons, not_or] at hx
    simp only [insertEverywhere, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨q', hq', rfl⟩
    · simp
    · have hax : (a == x) = false := beq_false_of_ne (Ne.symm hx.1)
      simp [hax, ih hx.2 hq']

private theorem nodup_map_of_injective {α β : Type} {f : α → β}
    (hinj : ∀ x y, f x = f y → x = y) : ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: as, h => by
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, nodup_map_of_injective hinj h.2⟩
    rintro ⟨b, hb, hfb⟩
    exact h.1 (hinj b a hfb ▸ hb)

private theorem insertEverywhere_nodup (x : Nat) {l : List Nat} (hx : x ∉ l) :
    (insertEverywhere x l).Nodup := by
  induction l with
  | nil => simp [insertEverywhere]
  | cons a as ih =>
    simp only [List.mem_cons, not_or] at hx
    simp only [insertEverywhere]
    rw [List.nodup_cons]
    refine ⟨?_, nodup_map_of_injective (fun q1 q2 h => by injection h) (ih hx.2)⟩
    simp only [List.mem_map]
    rintro ⟨q', _, heq⟩
    injection heq with hxa _
    exact hx.1 hxa.symm

private theorem mem_insertEverywhere_of_mem_nodup {x : Nat} {q : List Nat}
    (hq : q.Nodup) (hx : x ∈ q) : q ∈ insertEverywhere x (q.erase x) := by
  induction q with
  | nil => cases hx
  | cons a as ih =>
    rw [List.nodup_cons] at hq
    by_cases hax : a = x
    · subst hax
      simp only [List.erase_cons_head]
      cases as <;> simp [insertEverywhere]
    · have hbeq : (a == x) = false := beq_false_of_ne hax
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact absurd rfl hax
      · simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, insertEverywhere,
          List.mem_cons, List.mem_map]
        exact Or.inr ⟨as, ih hq.2 hx', rfl⟩

theorem allPerms_nodup (n : Nat) : (allPerms n).Nodup ∧ ∀ p ∈ allPerms n, IsPerm n p := by
  induction n with
  | zero =>
    refine ⟨by simp [allPerms], ?_⟩
    intro p hp
    simp only [allPerms, List.mem_singleton] at hp
    subst hp
    exact ⟨rfl, List.Pairwise.nil, fun _ h => nomatch h⟩
  | succ n ih =>
    rcases ih with ⟨hnodup, hisperm⟩
    have h_isperm_succ : ∀ p ∈ allPerms (n + 1), IsPerm (n + 1) p := by
      intro p hp
      simp only [allPerms, List.mem_flatMap] at hp
      obtain ⟨l, hl, hp_in⟩ := hp
      obtain ⟨hlen, hlnodup, hlt⟩ := hisperm l hl
      have hnot : n ∉ l := fun hn => Nat.lt_irrefl n (hlt n hn)
      refine ⟨by rw [length_of_mem_insertEverywhere hp_in, hlen],
        nodup_of_mem_insertEverywhere hlnodup hnot hp_in, fun y hy => ?_⟩
      rw [mem_of_mem_insertEverywhere hp_in] at hy
      rcases hy with rfl | hy'
      · omega
      · have := hlt y hy'; omega
    refine ⟨?_, h_isperm_succ⟩
    simp only [allPerms]
    have hdisj : ∀ l1 ∈ allPerms n, ∀ l2 ∈ allPerms n, ∀ p,
        p ∈ insertEverywhere n l1 → p ∈ insertEverywhere n l2 → l1 = l2 := by
      intro l1 hl1 l2 hl2 p hp1 hp2
      have hn1 : n ∉ l1 := fun hn => Nat.lt_irrefl n ((hisperm l1 hl1).2.2 n hn)
      have hn2 : n ∉ l2 := fun hn => Nat.lt_irrefl n ((hisperm l2 hl2).2.2 n hn)
      rw [← erase_of_mem_insertEverywhere hn1 hp1, erase_of_mem_insertEverywhere hn2 hp2]
    have aux : ∀ xs : List (List Nat), xs.Nodup →
        (∀ l ∈ xs, n ∉ l) →
        (∀ l1 ∈ xs, ∀ l2 ∈ xs, ∀ p, p ∈ insertEverywhere n l1 → p ∈ insertEverywhere n l2 → l1 = l2) →
        (xs.flatMap (insertEverywhere n)).Nodup := by
      intro xs
      induction xs with
      | nil => intros; simp
      | cons l ls ihl =>
        intro hnd hnot hd
        rw [List.nodup_cons] at hnd
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨insertEverywhere_nodup n (hnot l List.mem_cons_self),
          ihl hnd.2 (fun u hu => hnot u (List.mem_cons_of_mem l hu))
            (fun l1 h1 l2 h2 => hd l1 (List.mem_cons_of_mem l h1) l2 (List.mem_cons_of_mem l h2)),
          ?_⟩
        intro p1 hp1 p2 hp2 heq
        subst heq
        rw [List.mem_flatMap] at hp2
        obtain ⟨l2, hl2, hp2'⟩ := hp2
        have hl_eq := hd l List.mem_cons_self l2 (List.mem_cons_of_mem l hl2) p1 hp1 hp2'
        subst hl_eq
        exact hnd.1 hl2
    exact aux (allPerms n) hnodup
      (fun l hl hn => Nat.lt_irrefl n ((hisperm l hl).2.2 n hn)) hdisj

/-- Pigeonhole surjectivity: every duplicate-free list of `n` naturals `< n` contains every `v < n`. -/
theorem IsPerm.mem_of_lt {n : Nat} {p : List Nat} (hp : IsPerm n p) :
    ∀ v, v < n → v ∈ p := by
  have pool_le : ∀ (q pool : List Nat), q.Nodup → (∀ x ∈ q, x ∈ pool) → q.length ≤ pool.length := by
    intro q
    induction q with
    | nil => intros; simp
    | cons a as ih =>
      intro pool hnd hsub
      rw [List.nodup_cons] at hnd
      have ha_in : a ∈ pool := hsub a List.mem_cons_self
      have has_sub : ∀ x ∈ as, x ∈ pool.erase a := by
        intro x hx
        have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
      have hlen_er : (pool.erase a).length + 1 = pool.length := by
        have := List.length_erase_of_mem ha_in
        have hpos : 0 < pool.length := List.length_pos_of_mem ha_in
        omega
      have := ih (pool.erase a) hnd.2 has_sub
      simp only [List.length_cons]
      omega
  intro v hv
  refine Classical.byContradiction fun hnot => ?_
  let pool := (List.range n).erase v
  have hv_in : v ∈ List.range n := List.mem_range.mpr hv
  have hpool_len : pool.length = n - 1 := by
    simp [pool, List.length_erase_of_mem hv_in]
  have hsub : ∀ x ∈ p, x ∈ pool := by
    intro x hx
    have hne : x ≠ v := fun h => hnot (h ▸ hx)
    exact (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr (hp.2.2 x hx))
  have hle := pool_le p pool hp.2.1 hsub
  rw [hp.1, hpool_len] at hle
  omega

private theorem not_mem_erase_of_nodup {x : Nat} : ∀ {p : List Nat}, p.Nodup → x ∉ p.erase x
  | [], _ => by simp
  | b :: bs, hnd => by
    rw [List.nodup_cons] at hnd
    by_cases hbx : b = x
    · subst hbx; simpa using hnd.1
    · have hbeq : (b == x) = false := beq_false_of_ne hbx
      simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨Ne.symm hbx, not_mem_erase_of_nodup hnd.2⟩

theorem mem_allPerms_iff (n : Nat) (p : List Nat) : p ∈ allPerms n ↔ IsPerm n p := by
  constructor
  · exact (allPerms_nodup n).2 p
  · intro hp
    induction n generalizing p with
    | zero =>
      rcases p with _ | ⟨a, as⟩
      · simp [allPerms]
      · simp [IsPerm] at hp
    | succ n ih =>
      have hn_mem : n ∈ p := hp.mem_of_lt n (by omega)
      let p' := p.erase n
      have hp' : IsPerm n p' := by
        refine ⟨?_, hp.2.1.erase n, fun x hx => ?_⟩
        · have := List.length_erase_of_mem hn_mem
          rw [hp.1] at this; exact this
        · have hx_in : x ∈ p := List.mem_of_mem_erase hx
          have hlt : x < n + 1 := hp.2.2 x hx_in
          have hne : x ≠ n := fun heq => not_mem_erase_of_nodup hp.2.1 (heq ▸ hx)
          omega
      simp only [allPerms, List.mem_flatMap]
      exact ⟨p', ih p' hp', mem_insertEverywhere_of_mem_nodup hp.2.1 hn_mem⟩

/-! ### 2. Reusable Finite-List Injection & Product Cardinality Helpers -/

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] :
    ∀ {a b : List α}, a.Nodup → (∀ x ∈ a, x ∈ b) → a.length ≤ b.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, b, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hx_in : x ∈ b := hsub x List.mem_cons_self
    have hxs_sub : ∀ y ∈ xs, y ∈ b.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hlen_er : (b.erase x).length + 1 = b.length := by
      have := List.length_erase_of_mem hx_in
      have hpos : 0 < b.length := List.length_pos_of_mem hx_in
      omega
    have ih := length_le_of_nodup_subset hnd.2 hxs_sub
    simp only [List.length_cons]
    omega

theorem nodup_map_of_injOn {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | a :: as, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine And.intro ?_ (nodup_map_of_injOn hnd.2
      (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)))
    rintro ⟨b, hb, hfb⟩
    have hba := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfb
    exact hnd.1 (hba ▸ hb)

theorem length_le_of_injOn {α β : Type} [DecidableEq β] {a : List α} {b : List β} (f : α → β)
    (ha : a.Nodup) (hinto : ∀ x ∈ a, f x ∈ b)
    (hinj : ∀ x ∈ a, ∀ y ∈ a, f x = f y → x = y) : a.length ≤ b.length := by
  have hnd : (a.map f).Nodup := nodup_map_of_injOn ha hinj
  have hsub : ∀ z ∈ a.map f, z ∈ b := by
    intro z hz
    rw [List.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact hinto x hx
  have hle := length_le_of_nodup_subset hnd hsub
  simpa using hle

theorem product_list_nodup {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.Nodup → ys.Nodup →
      (xs.flatMap fun x => ys.map fun y => (x, y)).Nodup
  | [], _, _, _ => List.Pairwise.nil
  | x :: xs, ys, hnx, hny => by
    rw [List.nodup_cons] at hnx
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_map_of_injOn hny (fun y1 _ y2 _ h => by injection h),
      product_list_nodup hnx.2 hny, ?_⟩
    intro p1 hp1 p2 hp2 heq
    subst heq
    rw [List.mem_map] at hp1
    obtain ⟨y1, _, rfl⟩ := hp1
    rw [List.mem_flatMap] at hp2
    obtain ⟨x2, hx2, hp2'⟩ := hp2
    rw [List.mem_map] at hp2'
    obtain ⟨y2, _, heq2⟩ := hp2'
    injection heq2 with hx_eq _
    subst hx_eq
    exact hnx.1 hx2

theorem product_list_length {α β : Type} :
    ∀ (xs : List α) (ys : List β),
      (xs.flatMap fun x => ys.map fun y => (x, y)).length = xs.length * ys.length
  | [], _ => by simp
  | x :: xs, ys => by
    simp only [List.flatMap_cons, List.length_append, List.length_map,
      product_list_length xs ys, List.length_cons, Nat.succ_mul]
    omega

theorem flatMap_length_le {α β : Type} {B : Nat} :
    ∀ (xs : List α) (f : α → List β),
      (∀ x ∈ xs, (f x).length ≤ B) → (xs.flatMap f).length ≤ xs.length * B
  | [], _, _ => by simp
  | x :: xs, f, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self
    have hxs := flatMap_length_le xs f (fun z hz => h z (List.mem_cons_of_mem x hz))
    omega

/-! ### 3. Skew Sum & Exponential-Dominates-Polynomial Helpers -/

/-- Skew sum of two permutations: shift `p` up by `n` and append `q`. -/
def skewSum (n : Nat) (p q : List Nat) : List Nat :=
  p.map (· + n) ++ q

theorem isPerm_skewSum {m n : Nat} {p q : List Nat}
    (hp : IsPerm m p) (hq : IsPerm n q) : IsPerm (m + n) (skewSum n p q) := by
  unfold skewSum
  refine ⟨by simp [hp.1, hq.1], ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨nodup_map_of_injOn hp.2.1 (fun x _ y _ h => by omega), hq.2.1, ?_⟩
    intro u hu v hv heq
    subst heq
    rw [List.mem_map] at hu
    obtain ⟨x, _, rfl⟩ := hu
    have := hq.2.2 _ hv
    omega
  · intro z hz
    rw [List.mem_append, List.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩ | hz'
    · have := hp.2.2 x hx; omega
    · have := hq.2.2 z hz'; omega

private theorem bernoulli_step (p : Nat) (hp : 1 ≤ p) :
    ∀ k : Nat, 1 ≤ k → p ^ k + k * p ^ (k - 1) ≤ (p + 1) ^ k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := bernoulli_step p hp (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ih
    change p ^ (k + 2) + (k + 2) * p ^ (k + 1) ≤ (p + 1) ^ (k + 1) * (p + 1)
    have hmul := Nat.mul_le_mul_right (p + 1) ih
    have hexp : (p ^ (k + 1) + (k + 1) * p ^ k) * (p + 1) =
        p ^ (k + 2) + (k + 2) * p ^ (k + 1) + (k + 1) * p ^ k := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one,
        show p ^ (k + 1) * p = p ^ (k + 2) from (Nat.pow_succ p (k + 1)).symm,
        show (k + 1) * p ^ k * p = (k + 1) * p ^ (k + 1) by
          rw [Nat.mul_assoc, ← Nat.pow_succ p k],
        show (k + 2) * p ^ (k + 1) = (k + 1) * p ^ (k + 1) + p ^ (k + 1) by
          rw [Nat.succ_mul (k + 1)]]
      omega
    rw [hexp] at hmul
    omega

theorem two_mul_pow_le_succ_pow (p : Nat) (hp : 1 ≤ p) :
    2 * p ^ p ≤ (p + 1) ^ p := by
  have h := bernoulli_step p hp p hp
  have hp_eq : p * p ^ (p - 1) = p ^ p := by
    cases p with
    | zero => omega
    | succ p' => simp [Nat.pow_succ, Nat.mul_comm]
  rw [hp_eq] at h
  omega

private theorem id_le_pow2 : ∀ m : Nat, m ≤ 2 ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := id_le_pow2 m
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [Nat.pow_succ]
    omega

private theorem two_mul_succ_le_pow2 : ∀ j : Nat, 3 ≤ j → 2 * (j + 1) ≤ 2 ^ j
  | 0, h | 1, h | 2, h => absurd h (by omega)
  | 3, _ => by decide
  | j + 4, _ => by
    have ih := two_mul_succ_le_pow2 (j + 3) (by omega)
    rw [Nat.pow_succ]
    omega

theorem poly_le_pow2 : ∀ (d C : Nat), ∃ M : Nat, ∀ m : Nat, M ≤ m →
    C * (m + 1) ^ d ≤ 2 ^ m
  | 0, C =>
    ⟨C, fun m hm => by
      simp only [Nat.pow_zero, Nat.mul_one]
      exact Nat.le_trans (id_le_pow2 C) (Nat.pow_le_pow_right (by omega) hm)⟩
  | d + 1, C => by
    obtain ⟨M', hM'⟩ := poly_le_pow2 d (C * 2 ^ d)
    refine ⟨2 * (M' + 3), fun m hm => ?_⟩
    let j := m / 2
    have hj_ge3 : 3 ≤ j := by omega
    have hj_geM : M' ≤ j := by omega
    have hm_le : m + 1 ≤ 2 * (j + 1) := by omega
    have hm_pow : m + 1 ≤ 2 ^ j :=
      Nat.le_trans hm_le (two_mul_succ_le_pow2 j hj_ge3)
    have h_ih : (C * 2 ^ d) * (j + 1) ^ d ≤ 2 ^ j := hM' j hj_geM
    have hj_le_rem : j ≤ m - j := by omega
    have hrem_pow : 2 ^ j ≤ 2 ^ (m - j) := Nat.pow_le_pow_right (by omega) hj_le_rem
    have h1 : C * (m + 1) ^ d ≤ (C * 2 ^ d) * (j + 1) ^ d := by
      have hp : (m + 1) ^ d ≤ (2 * (j + 1)) ^ d := Nat.pow_le_pow_left hm_le d
      rw [Nat.mul_pow] at hp
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left C hp
    have h2 : C * (m + 1) ^ d ≤ 2 ^ (m - j) :=
      Nat.le_trans h1 (Nat.le_trans h_ih hrem_pow)
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul h2 hm_pow) ?_
    rw [← Nat.pow_add, show m - j + j = m by omega]
    exact Nat.le_refl _

end Stats.Permutations
