import Stats.SidonRamsey.Statement

/-!
# An upper bound for Sidon–Ramsey numbers from weighted sliding windows

Core Lean only. Suppose `[n]` is split into `k` Sidon sets. Slide a window of `u` consecutive places over the board, also partly off
both ends, and give place `j` of the window the weight `g j`. In every window add up the weight of each colour, and square.

* From above: the square of a colour's weight is the sum of `g i * g j` over the pairs of places of that colour. Fix two places
  `i < j`. As the window moves, the points at these places keep the difference `j - i`, so each colour is met there at most once.
  All windows together give at most `n * ∑ (g j)^2 + 2 * k * ∑_{i < j} g i * g j`.
* From below: a window of weight `V` in `k` colours has squares adding up to at least `(2 * q + 1) * V - k * q * (q + 1)`, for every `q`.

If the second count exceeds the first, there is no split (`not_hasSplit_of_windowCheck`). This needs no search. With
`g j = (j + 1) * (u - j)` it gives `SR(13) ≤ 228`, `SR(14) ≤ 262`, `SR(15) ≤ 298`, `SR(17) ≤ 376`, `SR(20) ≤ 510`.
Constant weights give one or two more.

The window theorem, these weights and these five bounds are due to Agustin (13 December 2026, doi 10.5281/zenodo.25168537), who also has
`SR(15) ≤ 297`.
-/

namespace Stats.SidonRamsey.Window

/-- `f 0 + … + f (N - 1)`. -/
def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | N + 1, f => sum N f + f N

theorem sum_le {N : Nat} {f g : Nat → Nat} (h : ∀ i, i < N → f i ≤ g i) : sum N f ≤ sum N g := by
  induction N with
  | zero => exact Nat.le_refl _
  | succ N ih =>
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h N (by omega)
    simp only [sum]; omega

theorem sum_congr {N : Nat} {f g : Nat → Nat} (h : ∀ i, i < N → f i = g i) : sum N f = sum N g :=
  Nat.le_antisymm (sum_le fun i hi => Nat.le_of_eq (h i hi)) (sum_le fun i hi => Nat.le_of_eq (h i hi).symm)

theorem sum_add (N : Nat) (f g : Nat → Nat) : sum N (fun i => f i + g i) = sum N f + sum N g := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [sum, ih]; omega

theorem sum_const (N c : Nat) : sum N (fun _ => c) = N * c := by
  induction N with
  | zero => simp [sum]
  | succ N ih => simp only [sum, ih, Nat.succ_mul]

theorem sum_mul (N c : Nat) (f : Nat → Nat) : sum N (fun i => c * f i) = c * sum N f := by
  induction N with
  | zero => simp [sum]
  | succ N ih => simp only [sum, ih, Nat.mul_add]

theorem sum_comm (N M : Nat) (f : Nat → Nat → Nat) :
    sum N (fun i => sum M (fun j => f i j)) = sum M (fun j => sum N (fun i => f i j)) := by
  induction N with
  | zero => simp [sum, sum_const]
  | succ N ih => simp only [sum, ih, sum_add]

/-- Summing over the colours an amount that belongs to one colour `c`. -/
theorem sum_single (N c a : Nat) : sum N (fun i => if c = i then a else 0) = if c < N then a else 0 := by
  induction N with
  | zero => simp [sum]
  | succ N ih =>
    simp only [sum, ih]
    by_cases h1 : c < N
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    · by_cases h2 : c = N
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega)]; omega
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]

/-- A condition that holds at most once is counted at most once. -/
theorem sum_le_one {N : Nat} {p : Nat → Prop} [DecidablePred p] (h : ∀ i j, p i → p j → i = j) :
    sum N (fun i => if p i then 1 else 0) ≤ 1 ∧
      (0 < sum N (fun i => if p i then 1 else 0) → ∃ i, i < N ∧ p i) := by
  induction N with
  | zero => simp [sum]
  | succ N ih =>
    simp only [sum]
    by_cases hN : p N
    · have h0 : sum N (fun i => if p i then 1 else 0) = 0 := by
        rcases Nat.eq_zero_or_pos (sum N (fun i => if p i then 1 else 0)) with h0 | h0
        · exact h0
        · obtain ⟨i, hi, hp⟩ := ih.2 h0
          have := h i N hp hN
          omega
      rw [ite_eq_left hN, h0]
      exact ⟨by omega, fun _ => ⟨N, by omega, hN⟩⟩
    · rw [ite_eq_right hN]
      refine ⟨by omega, fun h0 => ?_⟩
      obtain ⟨i, hi, hp⟩ := ih.2 (by omega)
      exact ⟨i, by omega, hp⟩

/-! ## The count from below, inside one window

`cl j` is the colour at place `j` of the window; `cl j ≥ k` means that the place is off the board. -/

/-- Weight of the places below `m` with colour `c`. -/
def part (g cl : Nat → Nat) (m c : Nat) : Nat := sum m (fun i => if cl i = c then g i else 0)

/-- Weight of the places below `m` that lie on the board. -/
def onBoard (k : Nat) (g cl : Nat → Nat) (m : Nat) : Nat := sum m (fun i => if cl i < k then g i else 0)

/-- Sum of `g i * g j` over the pairs `i < j < m` of one colour on the board. -/
def pairs (k : Nat) (g cl : Nat → Nat) (m : Nat) : Nat :=
  sum m (fun j => sum j (fun i => if cl j < k ∧ cl i = cl j then g i * g j else 0))

theorem sum_part (k : Nat) (g cl : Nat → Nat) (m : Nat) : sum k (part g cl m) = onBoard k g cl m := by
  unfold part onBoard
  rw [sum_comm]
  exact sum_congr fun i _ => sum_single k (cl i) (g i)

theorem pairs_step (k : Nat) (g cl : Nat → Nat) (m : Nat) :
    sum m (fun i => if cl m < k ∧ cl i = cl m then g i * g m else 0) =
      if cl m < k then g m * part g cl m (cl m) else 0 := by
  by_cases h : cl m < k
  · rw [ite_eq_left h]
    unfold part
    rw [← sum_mul]
    apply sum_congr
    intro i _
    by_cases h2 : cl i = cl m
    · rw [ite_eq_left ⟨h, h2⟩, ite_eq_left h2, Nat.mul_comm]
    · rw [ite_eq_right (fun h3 => h2 h3.2), ite_eq_right h2, Nat.mul_zero]
  · simp [h, sum_const]

theorem two_pairs (k : Nat) (g cl : Nat → Nat) (m : Nat) :
    2 * pairs k g cl m + onBoard k (fun j => g j * g j) cl m = sum k (fun c => part g cl m c * part g cl m c) := by
  induction m with
  | zero => simp [pairs, onBoard, part, sum, sum_const]
  | succ m ih =>
    have e : sum k (fun c => part g cl (m + 1) c * part g cl (m + 1) c) =
        sum k (fun c => part g cl m c * part g cl m c +
          if cl m = c then 2 * (g m * part g cl m (cl m)) + g m * g m else 0) := by
      apply sum_congr
      intro c _
      by_cases h : cl m = c
      · subst h
        have : part g cl (m + 1) (cl m) = part g cl m (cl m) + g m := by simp [part, sum]
        rw [this, ite_eq_left rfl]; grind
      · have : part g cl (m + 1) c = part g cl m c := by simp [part, sum, h]
        rw [this, ite_eq_right h]; omega
    rw [e, sum_add, sum_single, ← ih]
    have h1 : pairs k g cl (m + 1) = pairs k g cl m + if cl m < k then g m * part g cl m (cl m) else 0 := by
      rw [← pairs_step]; rfl
    have h2 : onBoard k (fun j => g j * g j) cl (m + 1) =
        onBoard k (fun j => g j * g j) cl m + if cl m < k then g m * g m else 0 := rfl
    rw [h1, h2]
    by_cases h : cl m < k
    · simp only [ite_eq_left h]; omega
    · simp only [ite_eq_right h]; omega

theorem square_bound (a q : Nat) : (2 * q + 1) * a ≤ a * a + q * (q + 1) := by
  rcases Nat.le_total a q with h | h
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have : a * a + (a + t) * (a + t + 1) = (2 * (a + t) + 1) * a + (t * t + t) := by grind
    omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    have h3 : (q + t) * (q + t) + q * (q + 1) + t = (2 * q + 1) * (q + t) + t * t := by grind
    have : t ≤ t * t := Nat.le_mul_self t
    omega

/-- Weight `V` in `k` colours: the squares add up to at least `(2 * q + 1) * V - k * q * (q + 1)`. -/
theorem squares_lower (k : Nat) (g cl : Nat → Nat) (m q : Nat) :
    (2 * q + 1) * onBoard k g cl m ≤
      2 * pairs k g cl m + onBoard k (fun j => g j * g j) cl m + k * (q * (q + 1)) := by
  have h1 : sum k (fun c => (2 * q + 1) * part g cl m c) ≤ sum k (fun c => part g cl m c * part g cl m c + q * (q + 1)) :=
    sum_le fun c _ => square_bound _ q
  rwa [sum_mul, sum_part, sum_add, sum_const, ← two_pairs] at h1

/-! ## The windows -/

/-- Colour at place `j` of window `s`: this place is the point `s + j + 2 - u` of the board; off the board the colour is `k`. -/
def place (n k u : Nat) (col : Nat → Nat) (s j : Nat) : Nat :=
  if u < s + j + 2 ∧ s + j + 2 ≤ n + u then col (s + j + 2 - u) else k

/-- Weight of the places of window `s` on the board. -/
def weight (n u : Nat) (g : Nat → Nat) (s : Nat) : Nat :=
  sum u (fun j => if u < s + j + 2 ∧ s + j + 2 ≤ n + u then g j else 0)

/-- The two counts contradict each other, with `q = V / k` for a window of weight `V`. -/
def windowCheck (n k u : Nat) (g : Nat → Nat) : Bool :=
  decide (2 * (k * sum u (fun j => g j * sum j g)) + n * sum u (fun j => g j * g j) +
      sum (n + u) (fun s => k * (weight n u g s / k * (weight n u g s / k + 1))) <
    sum (n + u) (fun s => (2 * (weight n u g s / k) + 1) * weight n u g s))

/-- A fixed place is on the board in at most `n` windows. -/
theorem sum_range_le (N a b n : Nat) : sum N (fun s => if a < s + b ∧ s + b ≤ n + a then 1 else 0) ≤ n ∧
    sum N (fun s => if a < s + b ∧ s + b ≤ n + a then 1 else 0) ≤ N + b - (a + 1) := by
  induction N with
  | zero => simp [sum]
  | succ N ih => simp only [sum]; split <;> omega

/-- Two fixed places have the same colour in at most `k` windows. -/
theorem same_le {n k u : Nat} {col : Nat → Nat} (hS : ∀ c, IsSidon (fun x => 1 ≤ x ∧ x ≤ n ∧ col x = c)) {i j : Nat}
    (hi : i < j) :
    sum (n + u) (fun s => if place n k u col s j < k ∧ place n k u col s i = place n k u col s j then 1 else 0) ≤ k := by
  have e : sum (n + u) (fun s =>
      if place n k u col s j < k ∧ place n k u col s i = place n k u col s j then 1 else 0) =
      sum k (fun c => sum (n + u) (fun s => if place n k u col s j = c ∧ place n k u col s i = c ∧ c < k then 1 else 0)) := by
    rw [sum_comm]
    apply sum_congr
    intro s _
    have := sum_single k (place n k u col s j) (if place n k u col s i = place n k u col s j then 1 else 0)
    by_cases h1 : place n k u col s j < k <;> by_cases h2 : place n k u col s i = place n k u col s j
    · rw [ite_eq_left ⟨h1, h2⟩]
      rw [ite_eq_left h1, ite_eq_left h2] at this
      refine this.symm.trans (sum_congr fun c hc => ?_)
      by_cases h3 : place n k u col s j = c
      · rw [ite_eq_left h3, ite_eq_left ⟨h3, by omega, hc⟩]
      · rw [ite_eq_right h3, ite_eq_right (fun h => h3 h.1)]
    all_goals
      rw [ite_eq_right (by omega)]
      refine Eq.trans ?_ (sum_congr (f := fun _ => 0) (N := k) fun c hc => ?_)
      · rw [sum_const, Nat.mul_zero]
      · exact (ite_eq_right (by omega)).symm
  rw [e]
  have : sum k (fun c => sum (n + u) (fun s =>
      if place n k u col s j = c ∧ place n k u col s i = c ∧ c < k then 1 else 0)) ≤ sum k (fun _ => 1) := by
    apply sum_le
    intro c _
    refine (sum_le_one ?_).1
    rintro s t ⟨s1, s2, hc⟩ ⟨t1, t2, _⟩
    unfold place at s1 s2 t1 t2
    split at s1
    case isFalse => omega
    split at s2
    case isFalse => omega
    split at t1
    case isFalse => omega
    split at t2
    case isFalse => omega
    have := hS c (s + j + 2 - u) (t + i + 2 - u) (s + i + 2 - u) (t + j + 2 - u) ⟨by omega, by omega, s1⟩
      ⟨by omega, by omega, t2⟩ ⟨by omega, by omega, s2⟩ ⟨by omega, by omega, t1⟩ (by omega)
    omega
  rw [sum_const] at this
  omega

theorem ite_mul (p : Prop) [Decidable p] (a : Nat) : (if p then a else 0) = a * (if p then 1 else 0) := by
  split <;> simp

/-- If the test passes for some window length `u` and weights `g`, then `[n]` has no split into `k` Sidon sets. -/
theorem not_hasSplit_of_windowCheck {n k u : Nat} (g : Nat → Nat) (h : windowCheck n k u g = true) : ¬ HasSplit n k := by
  rintro ⟨col, hk, hS⟩
  have hlt := of_decide_eq_true h
  -- from above: pairs of places
  have hup : sum (n + u) (fun s => pairs k g (place n k u col s) u) ≤ k * sum u (fun j => g j * sum j g) := by
    unfold pairs
    rw [sum_comm, ← sum_mul]
    apply sum_le
    intro j _
    rw [sum_comm, ← Nat.mul_assoc, ← sum_mul]
    apply sum_le
    intro i hi
    rw [sum_congr fun s _ => ite_mul _ (g i * g j), sum_mul]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (same_le hS hi)) (Nat.le_of_eq ?_)
    grind
  have hon : ∀ s j, j < u → (place n k u col s j < k ↔ u < s + (j + 2) ∧ s + (j + 2) ≤ n + u) := by
    intro s j _
    unfold place
    by_cases h1 : u < s + j + 2 ∧ s + j + 2 ≤ n + u
    · rw [ite_eq_left h1]
      exact ⟨fun _ => by omega, fun _ => hk _ (by omega) (by omega)⟩
    · rw [ite_eq_right h1]
      exact ⟨fun h2 => by omega, fun h2 => by omega⟩
  -- from above: single places
  have hsq : sum (n + u) (fun s => onBoard k (fun j => g j * g j) (place n k u col s) u) ≤ n * sum u (fun j => g j * g j) := by
    unfold onBoard
    rw [sum_comm, ← sum_mul]
    apply sum_le
    intro j hj
    rw [sum_congr fun s _ => ite_mul _ (g j * g j), sum_mul, Nat.mul_comm n]
    apply Nat.mul_le_mul_left
    refine Nat.le_trans (Nat.le_of_eq (sum_congr fun s _ => ?_)) (sum_range_le (n + u) u (j + 2) n).1
    simp only [hon s j hj]
  -- from below
  have hw : ∀ s, onBoard k g (place n k u col s) u = weight n u g s := by
    intro s
    apply sum_congr
    intro j hj
    simp only [hon s j hj, Nat.add_assoc]
  have hlow : sum (n + u) (fun s => (2 * (weight n u g s / k) + 1) * weight n u g s) ≤
      sum (n + u) (fun s => (2 * pairs k g (place n k u col s) u + onBoard k (fun j => g j * g j) (place n k u col s) u) +
        k * (weight n u g s / k * (weight n u g s / k + 1))) := by
    apply sum_le
    intro s _
    have := squares_lower k g (place n k u col s) u (weight n u g s / k)
    rwa [hw s] at this
  rw [sum_add, sum_add, sum_mul (n + u) 2 (fun s => pairs k g (place n k u col s) u)] at hlow
  omega

end Stats.SidonRamsey.Window

namespace Stats.SidonRamsey

open Window in
/-- `[228]` has no split into 13 Sidon sets, so `SR(13) ≤ 228`. -/
theorem not_hasSplit_228_13 : ¬ HasSplit 228 13 :=
  not_hasSplit_of_windowCheck (u := 103) (fun j => (j + 1) * (103 - j)) (by decide +kernel)

open Window in
/-- `[262]` has no split into 14 Sidon sets, so `SR(14) ≤ 262`. -/
theorem not_hasSplit_262_14 : ¬ HasSplit 262 14 :=
  not_hasSplit_of_windowCheck (u := 111) (fun j => (j + 1) * (111 - j)) (by decide +kernel)

open Window in
/-- `[298]` has no split into 15 Sidon sets, so `SR(15) ≤ 298`. -/
theorem not_hasSplit_298_15 : ¬ HasSplit 298 15 :=
  not_hasSplit_of_windowCheck (u := 123) (fun j => (j + 1) * (123 - j)) (by decide +kernel)

open Window in
/-- `[376]` has no split into 17 Sidon sets, so `SR(17) ≤ 376`. -/
theorem not_hasSplit_376_17 : ¬ HasSplit 376 17 :=
  not_hasSplit_of_windowCheck (u := 157) (fun j => (j + 1) * (157 - j)) (by decide +kernel)

open Window in
/-- `[510]` has no split into 20 Sidon sets, so `SR(20) ≤ 510`. -/
theorem not_hasSplit_510_20 : ¬ HasSplit 510 20 :=
  not_hasSplit_of_windowCheck (u := 209) (fun j => (j + 1) * (209 - j)) (by decide +kernel)

end Stats.SidonRamsey
