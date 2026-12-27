import Stats.SidonRamsey.Rules.Direct

/-!
# Two classes left: search by points

Every free point goes to one of two classes. A point is refused by a class only if the class would lose the Sidon property.
Points are placed one at a time. A point goes to one class without trying the other if the other refuses it, if the
class needs all the points it can still take, or if both classes are empty and of equal size.
`assign_complete`: the search is complete for every rule `sel` that chooses the next point.
-/

namespace Stats.SidonRamsey

/-- The next step: put `p` into the first class, into the second class, or try both. -/
inductive Move where
  | a (p : Nat)
  | b (p : Nat)
  | both (p : Nat)
deriving Repr

/-- The free points that the class `A` can take, if it still needs `r` points. -/
def cand (N F A r : Nat) : Nat := if r = 0 then 0 else ofList ((pts N F).filter fun p => sidonB N (A ||| bit p))

/-- `p` may go to the first of two classes without trying the second: `aA`, `aB` are the points they can take. -/
def forced (N aA aB A B rA rB p : Nat) : Bool :=
  aA.testBit p && (!aB.testBit p || size N aA == rA || (A == 0 && B == 0 && rA == rB))

/-- The search. `F`: free points; `A`, `B`: the two classes so far; `rA`, `rB`: the numbers of points they still need.
`false` means that there is no solution. A step that `sel` proposes without justification ends with `true`. -/
def assign (N : Nat) (sel : Nat → Nat → Nat → Nat → Nat → Move) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _, _ => true
  | f + 1, F, A, B, rA, rB =>
    if F = 0 then true else
    let aA := cand N F A rA
    let aB := cand N F B rB
    if size N aA < rA ∨ size N aB < rB ∨ aA ||| aB ≠ F then false else
    match sel F A B rA rB with
    | .a p => if forced N aA aB A B rA rB p then assign N sel f (sdiff F (bit p)) (A ||| bit p) B (rA - 1) rB else true
    | .b p => if forced N aB aA B A rB rA p then assign N sel f (sdiff F (bit p)) A (B ||| bit p) rA (rB - 1) else true
    | .both p =>
      if F.testBit p then
        (aA.testBit p && assign N sel f (sdiff F (bit p)) (A ||| bit p) B (rA - 1) rB) ||
          (aB.testBit p && assign N sel f (sdiff F (bit p)) A (B ||| bit p) rA (rB - 1))
      else true

/-- `F` can be divided so that both classes become Sidon sets and get the points they need. -/
def Completable (N F A B rA rB : Nat) : Prop :=
  ∃ X Y, X &&& Y = 0 ∧ X ||| Y = F ∧ SidonM (A ||| X) ∧ SidonM (B ||| Y) ∧ size N X = rA ∧ size N Y = rB

theorem Completable.swap {N F A B rA rB : Nat} : Completable N F A B rA rB → Completable N F B A rB rA :=
  fun ⟨X, Y, h1, h2, h3, h4, h5, h6⟩ => ⟨Y, X, disj_symm' h1, by rw [Nat.or_comm]; exact h2, h4, h3, h6, h5⟩

theorem sumBelow_single (N p : Nat) (h : p < N) : sumBelow N (fun i => if p = i then 1 else 0) = 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [sumBelow]
    by_cases e : p = N
    · subst e
      have : sumBelow p (fun i => if p = i then 1 else 0) = 0 := by
        refine Nat.le_antisymm (Nat.le_trans (sumBelow_mono fun t ht => ?_) (Nat.le_of_eq (sumBelow_zero p))) (Nat.zero_le _)
        simp [show p ≠ t by omega]
      simp [this]
    · rw [ih (by omega)]; simp [e]

theorem size_bit {N p : Nat} (h : p < N) : size N (bit p) = 1 := by
  rw [← sumBelow_single N p h]; simp [size, wsum]

theorem size_sdiff_bit {N X p : Nat} (hp : p < N) (h : X.testBit p = true) : size N (sdiff X (bit p)) = size N X - 1 := by
  have e : bit p ||| sdiff X (bit p) = X := or_sdiff fun i hi => by
    rw [testBit_bit, decide_eq_true_eq] at hi; exact hi ▸ h
  have h1 := wsum_or (N := N) (w := fun _ => 1) (disj_sdiff X (bit p))
  rw [e] at h1
  have h2 := size_bit hp
  simp only [size] at h2 ⊢; omega

/-- A subset with as many points is the whole set. -/
theorem eq_of_subset_size {N X Y : Nat} (hY : Below N Y) (h : ∀ i, X.testBit i = true → Y.testBit i = true)
    (hs : size N Y ≤ size N X) : X = Y := by
  have h1 := wsum_or (N := N) (w := fun _ => 1) (disj_sdiff Y X)
  rw [or_sdiff h] at h1
  apply eq_of_testBit; intro i; apply Bool.eq_iff_iff.2
  refine ⟨h i, fun hi => ?_⟩
  cases hX : X.testBit i
  · have hb : ∀ j, (bit i).testBit j = true → (sdiff Y X).testBit j = true := fun j hj => by
      rw [testBit_bit, decide_eq_true_eq] at hj; subst hj; simp [hi, hX]
    have h2 := wsum_mono (N := N) (w := fun _ => 1) hb
    have h3 := size_bit (hY i hi)
    simp only [size] at h3 hs; omega
  · rfl

theorem testBit_cand {N F A r i : Nat} (hF : Below N F) :
    (cand N F A r).testBit i = true ↔ r ≠ 0 ∧ F.testBit i = true ∧ sidonB N (A ||| bit i) = true := by
  unfold cand; split <;> simp_all [testBit_ofList, hF.mem_pts]

theorem subset_cand {N F A X r : Nat} (hF : Below N F) (hXF : ∀ i, X.testBit i = true → F.testBit i = true)
    (hS : SidonM (A ||| X)) (hr : size N X = r) : ∀ i, X.testBit i = true → (cand N F A r).testBit i = true := by
  intro i hi
  refine (testBit_cand hF).2 ⟨?_, hXF i hi, sidonB_of_sidon (IsSidon.mono hS fun j hj => ?_)⟩
  · have h1 := size_bit (hF i (hXF i hi))
    have := wsum_mono (N := N) (w := fun _ => 1) (a := bit i) (b := X) fun j hj => by
      rw [testBit_bit, decide_eq_true_eq] at hj; exact hj ▸ hi
    simp only [size] at h1 hr; omega
  · rw [Nat.testBit_or, Bool.or_eq_true]
    rcases (testBit_or_bit A i j).1 hj with h | rfl
    · exact Or.inl h
    · exact Or.inr hi

/-- Placing a point of the first part into the first class. -/
theorem Completable.step {N F A B rA rB X Y p : Nat} (hF : Below N F) (h1 : X &&& Y = 0) (h2 : X ||| Y = F)
    (h3 : SidonM (A ||| X)) (h4 : SidonM (B ||| Y)) (h5 : size N X = rA) (h6 : size N Y = rB)
    (hp : X.testBit p = true) : Completable N (sdiff F (bit p)) (A ||| bit p) B (rA - 1) rB := by
  have hpY : Y.testBit p = false := by
    cases h : Y.testBit p
    · rfl
    · exact absurd ⟨hp, h⟩ (disj_iff.1 h1 p)
  have hpF : p < N := hF p (by rw [← h2, Nat.testBit_or, hp]; rfl)
  have hbX : ∀ i, (bit p).testBit i = true → X.testBit i = true := fun i hi => by
    rw [testBit_bit, decide_eq_true_eq] at hi; exact hi ▸ hp
  refine ⟨sdiff X (bit p), Y, ?_, ?_, ?_, h4, by rw [size_sdiff_bit hpF hp, h5], h6⟩
  · rw [disj_iff] at h1 ⊢; intro i ⟨a, b⟩
    rw [testBit_sdiff, Bool.and_eq_true] at a; exact h1 i ⟨a.1, b⟩
  · rw [← h2]; apply eq_of_testBit; intro i
    simp only [Nat.testBit_or, testBit_sdiff, testBit_bit]
    by_cases e : p = i
    · subst e; simp [hpY]
    · simp [e]
  · rw [Nat.or_assoc, or_sdiff hbX]; exact h3

/-- If a step into the first class is justified and there is a solution, there is one with this step. -/
theorem Completable.forced {N F A B rA rB p : Nat} (hF : Below N F) (h : Completable N F A B rA rB)
    (hf : forced N (cand N F A rA) (cand N F B rB) A B rA rB p = true) :
    Completable N (sdiff F (bit p)) (A ||| bit p) B (rA - 1) rB := by
  obtain ⟨X, Y, h1, h2, h3, h4, h5, h6⟩ := h
  have hXF : ∀ i, X.testBit i = true → F.testBit i = true := fun i hi => by rw [← h2, Nat.testBit_or, hi]; rfl
  have hYF : ∀ i, Y.testBit i = true → F.testBit i = true := fun i hi => by
    rw [← h2, Nat.testBit_or, hi, Bool.or_true]
  simp only [Stats.SidonRamsey.forced, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hf
  obtain ⟨hpA, hf⟩ := hf
  by_cases hpX : X.testBit p = true
  · exact Completable.step hF h1 h2 h3 h4 h5 h6 hpX
  · have hpF : F.testBit p = true := ((testBit_cand hF).1 hpA).2.1
    have hpY : Y.testBit p = true := by
      rw [← h2, Nat.testBit_or, Bool.or_eq_true] at hpF; exact hpF.resolve_left hpX
    rcases hf with (hf | hf) | ⟨⟨rfl, rfl⟩, rfl⟩
    · rw [subset_cand hF hYF h4 h6 p hpY] at hf; exact absurd hf (by decide)
    · have hsub := subset_cand hF hXF h3 h5
      have hB : Below N (cand N F A rA) := fun i hi => hF i ((testBit_cand hF).1 hi).2.1
      rw [← eq_of_subset_size hB hsub (by omega)] at hpA
      exact absurd hpA hpX
    · exact Completable.step hF (disj_symm' h1) (by rw [Nat.or_comm]; exact h2) h4 h3 h6 h5 hpY

/-- **Completeness of the search by points**, for every choice of the next point. -/
theorem assign_complete {N : Nat} {sel : Nat → Nat → Nat → Nat → Nat → Move} : ∀ (f F A B rA rB : Nat), Below N F →
    Completable N F A B rA rB → assign N sel f F A B rA rB = true := by
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro F A B rA rB hF h
    have hF' : ∀ p, Below N (sdiff F (bit p)) := fun p => hF.mono fun i hi => by
      rw [testBit_sdiff, Bool.and_eq_true] at hi; exact hi.1
    simp only [assign]
    split
    · rfl
    have h' := h
    obtain ⟨X, Y, h1, h2, h3, h4, h5, h6⟩ := h'
    have hXF : ∀ i, X.testBit i = true → F.testBit i = true := fun i hi => by rw [← h2, Nat.testBit_or, hi]; rfl
    have hYF : ∀ i, Y.testBit i = true → F.testBit i = true := fun i hi => by
      rw [← h2, Nat.testBit_or, hi, Bool.or_true]
    have hX := subset_cand hF hXF h3 h5
    have hY := subset_cand hF hYF h4 h6
    have hcover : cand N F A rA ||| cand N F B rB = F := by
      apply eq_of_testBit; intro i; apply Bool.eq_iff_iff.2
      rw [Nat.testBit_or, Bool.or_eq_true]
      constructor
      · rintro (h | h) <;> exact ((testBit_cand hF).1 h).2.1
      · intro h; rw [← h2, Nat.testBit_or, Bool.or_eq_true] at h; exact h.imp (hX i) (hY i)
    have c1 : rA ≤ size N (cand N F A rA) := by rw [← h5]; exact wsum_mono (by rw [h5]; exact hX)
    have c2 : rB ≤ size N (cand N F B rB) := by rw [← h6]; exact wsum_mono (by rw [h6]; exact hY)
    have hno : ¬ (size N (cand N F A rA) < rA ∨ size N (cand N F B rB) < rB ∨ cand N F A rA ||| cand N F B rB ≠ F) := by
      rintro (h | h | h)
      · omega
      · omega
      · exact h hcover
    rw [ite_eq_right hno]
    split
    · split
      · rename_i hf; exact ih _ _ _ _ _ (hF' _) (h.forced hF hf)
      · rfl
    · split
      · rename_i hf; exact ih _ _ _ _ _ (hF' _) (h.swap.forced hF hf).swap
      · rfl
    · rename_i p _
      split
      · rename_i hp
        rw [← h2, Nat.testBit_or, Bool.or_eq_true] at hp
        rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
        rcases hp with hp | hp
        · exact Or.inl ⟨hX p hp, ih _ _ _ _ _ (hF' _) (Completable.step hF h1 h2 h3 h4 h5 h6 hp)⟩
        · refine Or.inr ⟨hY p hp, ih _ _ _ _ _ (hF' _) ?_⟩
          exact (Completable.step hF (disj_symm' h1) (by rw [Nat.or_comm]; exact h2) h4 h3 h6 h5 hp).swap
      · rfl

end Stats.SidonRamsey
