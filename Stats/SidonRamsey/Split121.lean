import Stats.SidonRamsey.Statement

/-!
# `[121]` splits into ten Sidon sets

Core Lean only. `splitCheck n k col` is a Boolean test of a colouring `col` of `[n]`, and
`splitCheck_sound` turns a passing test into `HasSplit n k`. The colouring of `[121]` is stored as the
decimal digits of one number (`split121`); the test is reduced by the kernel (`decide +kernel`), so no
compiled code is trusted. Since `SR(k)` is the least `n` with `¬ HasSplit n k`, this gives `SR(10) ≥ 122`.

The colouring is the one in `projects/sidon-ramsey/scripts/witness/found_n121_k10.txt`.
-/

namespace Stats.SidonRamsey

/-- The decimal digit of `N` at position `x`, lowest position first: the colour of the point `x`. -/
def digitCol (N x : Nat) : Nat := N / 10 ^ x % 10

/-- One instance of the Sidon condition. If `c` and `d = a + b - c` lie in `[n]` and both have the
colour of `a`, then `c = a` or `c = b`. -/
def tripleOK (n : Nat) (col : Nat → Nat) (a b c : Nat) : Bool :=
  c == 0 || decide (a + b ≤ c) || decide (n < a + b - c) || col c != col a ||
    col (a + b - c) != col a || c == a || c == b

/-- The test: every point of `[n]` has a colour below `k`, and for every two points `a`, `b` of one
colour, every further point `c` passes `tripleOK`. -/
def splitCheck (n k : Nat) (col : Nat → Nat) : Bool :=
  (List.range (n + 1)).all fun a =>
    a == 0 || (decide (col a < k) &&
      (List.range (n + 1)).all fun b =>
        b == 0 || col b != col a || (List.range (n + 1)).all fun c => tripleOK n col a b c)

theorem tripleOK_spec {n : Nat} {col : Nat → Nat} {a b c : Nat} (h : tripleOK n col a b c = true)
    (h1 : 1 ≤ c) (h2 : c < a + b) (h3 : a + b - c ≤ n) (h4 : col c = col a)
    (h5 : col (a + b - c) = col a) : c = a ∨ c = b := by
  simp only [tripleOK, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · omega
  · omega
  · omega
  · exact absurd h4 h
  · exact absurd h5 h
  · exact Or.inl h
  · exact Or.inr h

/-- A colouring that passes the test is a split of `[n]` into `k` Sidon sets. -/
theorem splitCheck_sound {n k : Nat} {col : Nat → Nat} (h : splitCheck n k col = true) :
    HasSplit n k := by
  have H : ∀ a, 1 ≤ a → a ≤ n → col a < k ∧ ∀ b, 1 ≤ b → b ≤ n → col b = col a →
      ∀ c, c ≤ n → tripleOK n col a b c = true := by
    intro a ha1 han
    have h1 := List.all_eq_true.mp h a (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    rcases h1 with h1 | ⟨h1, h2⟩
    · omega
    · refine ⟨h1, ?_⟩
      intro b hb1 hbn hcol
      have h3 := List.all_eq_true.mp h2 b (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h3
      rcases h3 with (h3 | h3) | h3
      · omega
      · exact absurd hcol h3
      · intro c hcn
        exact List.all_eq_true.mp h3 c (List.mem_range.mpr (by omega))
  refine ⟨col, fun x h1 hn => (H x h1 hn).1, ?_⟩
  intro c0 a b c d ⟨ha1, han, hac⟩ ⟨hb1, hbn, hbc⟩ ⟨hc1, hcn, hcc⟩ ⟨hd1, hdn, hdc⟩ hsum
  have ht := (H a ha1 han).2 b hb1 hbn (by rw [hbc, hac]) c hcn
  have hd : a + b - c = d := by omega
  have hor := tripleOK_spec ht hc1 (by omega) (by omega) (by rw [hcc, hac]) (by rw [hd, hdc, hac])
  rcases hor with h' | h'
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- The colours `0, …, 9` of the points `1, …, 121` as decimal digits; the digit at position `x` is the
colour of `x` (position `0` is not used). -/
def split121 : Nat :=
  72423583508757703161961225300998042789431648366708911675450612947951332480269157090373285361655484492679898840765142302100

/-- `[121]` has a split into ten Sidon sets. -/
theorem hasSplit_121_10 : HasSplit 121 10 :=
  splitCheck_sound (col := digitCol split121) (by decide +kernel)

end Stats.SidonRamsey
