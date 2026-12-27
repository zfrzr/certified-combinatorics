import Stats.SidonRamsey.Rules.Partition

/-!
# Direct search for Sidon subsets by joining two halves

`direct N w U t lo hi` lists all Sidon subsets of `U` with `t` points and cost between `lo` and `hi`. The points of `U`
are cut into a lower and an upper half, the Sidon subsets of each half are listed point by point, and two of them are
joined if they pass three tests on their differences (`isSidon_union_iff`). `mem_direct`: the list is exactly right.
-/

namespace Stats.SidonRamsey

/-! ## Differences -/

/-- `d` is a positive difference of two members of `P`. -/
def IsDiff (P : Nat → Prop) (d : Nat) : Prop := ∃ a b, P a ∧ P b ∧ b < a ∧ d = a - b

/-- A set is Sidon if and only if no positive difference occurs for two different pairs. -/
theorem isSidon_iff_diff {P : Nat → Prop} :
    IsSidon P ↔ ∀ a b c d, P a → P b → P c → P d → b < a → d < c → a - b = c - d → a = c ∧ b = d := by
  constructor
  · exact fun h a b c d ha hb hc hd hab hcd e => h.diff ha hb hc hd hab hcd e
  · intro h a b c d ha hb hc hd e
    rcases Nat.lt_trichotomy a c with hac | hac | hac
    · have := h c a b d hc ha hb hd hac (by omega) (by omega); omega
    · omega
    · have := h a c d b ha hc hd hb hac (by omega) (by omega); omega

/-- **Joining two halves.** Let every point of `P` lie below every point of `Q`. Then `P ∪ Q` is Sidon if and only if `P`
and `Q` are, no difference occurs in both, and no distance from a point of `P` to a point of `Q` is a difference of `P` or
of `Q`. -/
theorem isSidon_union_iff {P Q : Nat → Prop} (hlt : ∀ p q, P p → Q q → p < q) :
    IsSidon (fun x => P x ∨ Q x) ↔ IsSidon P ∧ IsSidon Q ∧ (∀ d, ¬ (IsDiff P d ∧ IsDiff Q d)) ∧
      (∀ p q, P p → Q q → ¬ IsDiff P (q - p)) ∧ ∀ p q, P p → Q q → ¬ IsDiff Q (q - p) := by
  constructor
  · intro h
    refine ⟨h.mono fun _ => Or.inl, h.mono fun _ => Or.inr, ?_, ?_, ?_⟩
    · rintro d ⟨⟨a, b, ha, hb, hab, rfl⟩, c, e, hc, he, hce, hd⟩
      have := h.diff (Or.inl ha) (Or.inl hb) (Or.inr hc) (Or.inr he) hab hce hd
      have := hlt a c ha hc; omega
    · rintro p q hp hq ⟨a, b, ha, hb, hab, hd⟩
      have := h.diff (Or.inr hq) (Or.inl hp) (Or.inl ha) (Or.inl hb) (hlt p q hp hq) hab hd
      have := hlt a q ha hq; omega
    · rintro p q hp hq ⟨a, b, ha, hb, hab, hd⟩
      have := h.diff (Or.inr hq) (Or.inl hp) (Or.inr ha) (Or.inr hb) (hlt p q hp hq) hab hd
      have := hlt p b hp hb; omega
  · rintro ⟨hP, hQ, h1, h2, h3⟩
    rw [isSidon_iff_diff]
    intro a b c d ha hb hc hd hab hcd e
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> rcases hd with hd | hd
    · exact hP.diff ha hb hc hd hab hcd e
    · have := hlt c d hc hd; omega
    · exact absurd ⟨a, b, ha, hb, hab, e.symm⟩ (h2 d c hd hc)
    · exact absurd ⟨⟨a, b, ha, hb, hab, rfl⟩, c, d, hc, hd, hcd, e⟩ (h1 _)
    · have := hlt a b ha hb; omega
    · have := hlt a b ha hb; omega
    · have := hlt a b ha hb; omega
    · have := hlt a b ha hb; omega
    · exact absurd ⟨c, d, hc, hd, hcd, e⟩ (h2 b a hb ha)
    · have := hlt c d hc hd; omega
    · -- both across: `a - b = c - d` gives `a - c = b - d`
      rcases Nat.lt_trichotomy a c with hac | hac | hac
      · exact absurd ⟨⟨d, b, hd, hb, by omega, rfl⟩, c, a, hc, ha, hac, by omega⟩ (h1 (d - b))
      · omega
      · exact absurd ⟨⟨b, d, hb, hd, by omega, rfl⟩, a, c, ha, hc, hac, by omega⟩ (h1 (b - d))
    · exact absurd ⟨c, d, hc, hd, hcd, e⟩ (h3 b a hb ha)
    · exact absurd ⟨⟨c, d, hc, hd, hcd, e⟩, a, b, ha, hb, hab, rfl⟩ (h1 _)
    · have := hlt c d hc hd; omega
    · exact absurd ⟨a, b, ha, hb, hab, e.symm⟩ (h3 d c hd hc)
    · exact hQ.diff ha hb hc hd hab hcd e

/-! ## Points and tests on masks -/

/-- The points of `S` below `N`, in rising order. -/
def pts (N S : Nat) : List Nat := (List.range N).filter S.testBit

/-- All points of `S` are below `N`. -/
def Below (N S : Nat) : Prop := ∀ i, S.testBit i = true → i < N

theorem mem_pts {N S x : Nat} : x ∈ pts N S ↔ x < N ∧ S.testBit x = true := by simp [pts]

theorem Below.mem_pts {N S : Nat} (h : Below N S) {x : Nat} : x ∈ pts N S ↔ S.testBit x = true := by
  rw [Stats.SidonRamsey.mem_pts]; exact ⟨fun h => h.2, fun hx => ⟨h x hx, hx⟩⟩

theorem Below.mono {N S T : Nat} (h : Below N S) (hT : ∀ i, T.testBit i = true → S.testBit i = true) : Below N T :=
  fun i hi => h i (hT i hi)

theorem pts_sorted (N S : Nat) : (pts N S).Pairwise (· < ·) := List.pairwise_lt_range.sublist List.filter_sublist

/-- Test for the Sidon property. -/
def sidonB (N S : Nat) : Bool :=
  let l := pts N S
  l.all fun a => l.all fun b => l.all fun c => l.all fun d => !(a + b == c + d) || (a == c && b == d) || (a == d && b == c)

theorem sidonB_of_sidon {N S : Nat} (h : SidonM S) : sidonB N S = true := by
  simp only [sidonB, List.all_eq_true]
  intro a ha b hb c hc d hd
  have := h a b c d (mem_pts.1 ha).2 (mem_pts.1 hb).2 (mem_pts.1 hc).2 (mem_pts.1 hd).2
  by_cases e : a + b = c + d
  · rcases this e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · simp [e]

theorem sidonB_iff {N S : Nat} (hS : Below N S) : sidonB N S = true ↔ SidonM S := by
  refine ⟨fun h a b c d ha hb hc hd e => ?_, sidonB_of_sidon⟩
  simp only [sidonB, List.all_eq_true] at h
  have := h a (hS.mem_pts.2 ha) b (hS.mem_pts.2 hb) c (hS.mem_pts.2 hc) d (hS.mem_pts.2 hd)
  simpa [e] using this

/-- The set of the differences of `S`, as a mask. -/
def diffMask (N S : Nat) : Nat := ofList ((pts N S).flatMap fun a => ((pts N S).filter (· < a)).map (a - ·))

theorem testBit_diffMask {N S : Nat} (hS : Below N S) (d : Nat) :
    (diffMask N S).testBit d = true ↔ IsDiff (fun x => S.testBit x = true) d := by
  simp only [diffMask, testBit_ofList, decide_eq_true_eq, List.mem_flatMap, List.mem_map, List.mem_filter, hS.mem_pts]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩; exact ⟨a, b, ha, hb, hab, rfl⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩; exact ⟨a, ha, b, ⟨hb, by simpa using hab⟩, rfl⟩

/-- The three tests for joining `P` and `Q`. -/
def joinB (N P Q : Nat) : Bool :=
  disj (diffMask N P) (diffMask N Q) &&
    (pts N P).all fun p => (pts N Q).all fun q =>
      !(diffMask N P).testBit (q - p) && !(diffMask N Q).testBit (q - p)

theorem sidonM_or_iff {N P Q : Nat} (hP : Below N P) (hQ : Below N Q)
    (hlt : ∀ p q, P.testBit p = true → Q.testBit q = true → p < q) :
    SidonM (P ||| Q) ↔ SidonM P ∧ SidonM Q ∧ joinB N P Q = true := by
  have e : (fun x => (P ||| Q).testBit x = true) = fun x => P.testBit x = true ∨ Q.testBit x = true := by
    funext x; simp [Nat.testBit_or]
  unfold SidonM
  rw [e, isSidon_union_iff hlt]
  simp only [joinB, Bool.and_eq_true, disj_eq_true, disj_iff, testBit_diffMask hP, testBit_diffMask hQ,
    List.all_eq_true, hP.mem_pts, hQ.mem_pts, Bool.not_eq_true', ← Bool.not_eq_true]
  constructor
  · rintro ⟨a, b, c, d, e⟩; exact ⟨a, b, c, fun p hp q hq => ⟨d p q hp hq, e p q hp hq⟩⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨a, b, c, fun p q hp hq => (d p hp q hq).1, fun p q hp hq => (d p hp q hq).2⟩

/-! ## All Sidon subsets of a list of points -/

/-- All Sidon sets `F ∪ X` with `X` a subset of the points listed; a point is refused only if it spoils the property. -/
def subs (N : Nat) : List Nat → Nat → List Nat
  | [], F => [F]
  | p :: ps, F => (if sidonB N (F ||| bit p) then subs N ps (F ||| bit p) else []) ++ subs N ps F

theorem testBit_or_bit (F p i : Nat) : (F ||| bit p).testBit i = true ↔ F.testBit i = true ∨ i = p := by
  rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq]
  exact or_congr_right ⟨Eq.symm, Eq.symm⟩

theorem mem_subs_of {N T : Nat} (hT : SidonM T) : ∀ (ps : List Nat) (F : Nat),
    (∀ i, F.testBit i = true → T.testBit i = true) → (∀ i, T.testBit i = true → F.testBit i = true ∨ i ∈ ps) →
    T ∈ subs N ps F := by
  intro ps
  induction ps with
  | nil =>
    intro F h1 h2
    have : T = F := eq_of_testBit fun i => Bool.eq_iff_iff.2 ⟨fun h => (h2 i h).resolve_right (by simp), h1 i⟩
    simp [subs, this]
  | cons p ps ih =>
    intro F h1 h2
    rw [subs, List.mem_append]
    by_cases hp : T.testBit p = true
    · left
      have hsub : ∀ i, (F ||| bit p).testBit i = true → T.testBit i = true := fun i hi => by
        rcases (testBit_or_bit F p i).1 hi with h | rfl
        · exact h1 i h
        · exact hp
      rw [ite_eq_left (sidonB_of_sidon (IsSidon.mono hT hsub))]
      apply ih _ hsub
      intro i hi
      rcases h2 i hi with h | h
      · exact Or.inl ((testBit_or_bit F p i).2 (Or.inl h))
      · rcases List.mem_cons.1 h with h | h
        · exact Or.inl ((testBit_or_bit F p i).2 (Or.inr h))
        · exact Or.inr h
    · right
      apply ih _ h1
      intro i hi
      rcases h2 i hi with h | h
      · exact Or.inl h
      · rcases List.mem_cons.1 h with rfl | h
        · exact absurd hi hp
        · exact Or.inr h

theorem of_mem_subs {N T : Nat} : ∀ (ps : List Nat) (F : Nat), (∀ p ∈ ps, p < N) → Below N F → SidonM F →
    T ∈ subs N ps F → SidonM T ∧ ∀ i, T.testBit i = true → F.testBit i = true ∨ i ∈ ps := by
  intro ps
  induction ps with
  | nil => intro F _ _ hS h; simp [subs] at h; subst h; exact ⟨hS, fun i hi => Or.inl hi⟩
  | cons p ps ih =>
    intro F hp hF hS h
    have hp' : ∀ q ∈ ps, q < N := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    rw [subs, List.mem_append] at h
    rcases h with h | h
    · split at h
      · rename_i hB
        have hF' : Below N (F ||| bit p) := fun i hi => by
          rcases (testBit_or_bit F p i).1 hi with h | rfl
          · exact hF i h
          · exact hp i List.mem_cons_self
        obtain ⟨h1, h2⟩ := ih _ hp' hF' ((sidonB_iff hF').1 hB) h
        refine ⟨h1, fun i hi => ?_⟩
        rcases h2 i hi with h | h
        · exact ((testBit_or_bit F p i).1 h).imp_right fun e => by rw [e]; exact List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · simp at h
    · obtain ⟨h1, h2⟩ := ih F hp' hF hS h
      exact ⟨h1, fun i hi => (h2 i hi).imp_right (List.mem_cons_of_mem _)⟩

/-! ## The direct search -/

/-- All Sidon subsets of `U` with `t` points and cost from `lo` to `hi`. -/
def direct (N : Nat) (w : Nat → Nat) (U t lo hi : Nat) : List Nat :=
  let l := pts N U
  let h := l.length / 2
  (subs N (l.take h) 0).flatMap fun P =>
    ((subs N (l.drop h) 0).filter fun Q =>
      size N P + size N Q == t && lo ≤ wsum N w P + wsum N w Q && wsum N w P + wsum N w Q ≤ hi && joinB N P Q).map (P ||| ·)

theorem sidonM_zero : SidonM 0 := fun a _ _ _ ha => by simp at ha

/-- The direct search finds exactly the sets wanted. -/
theorem mem_direct {N : Nat} {w : Nat → Nat} {U t lo hi T : Nat} (hU : Below N U) :
    T ∈ direct N w U t lo hi ↔ (∀ i, T.testBit i = true → U.testBit i = true) ∧ SidonM T ∧ size N T = t ∧
      lo ≤ wsum N w T ∧ wsum N w T ≤ hi := by
  simp only [direct]
  generalize hh : (pts N U).length / 2 = h
  have hsplit : (pts N U).take h ++ (pts N U).drop h = pts N U := List.take_append_drop _ _
  have hmem : ∀ i, U.testBit i = true ↔ i ∈ (pts N U).take h ∨ i ∈ (pts N U).drop h := fun i => by
    rw [← List.mem_append, hsplit, hU.mem_pts]
  have hsort := pts_sorted N U
  rw [← hsplit, List.pairwise_append] at hsort
  have hlt := hsort.2.2
  have h1 : ∀ p ∈ (pts N U).take h, p < N := fun p hp => hU p ((hmem p).2 (Or.inl hp))
  have h2 : ∀ p ∈ (pts N U).drop h, p < N := fun p hp => hU p ((hmem p).2 (Or.inr hp))
  generalize (pts N U).take h = L at *
  generalize (pts N U).drop h = R at *
  -- the two parts of a set that passes
  have parts : ∀ P Q, (∀ i, P.testBit i = true → i ∈ L) → (∀ i, Q.testBit i = true → i ∈ R) →
      P &&& Q = 0 ∧ (SidonM (P ||| Q) ↔ SidonM P ∧ SidonM Q ∧ joinB N P Q = true) := fun P Q hP hQ =>
    ⟨disj_iff.2 fun i ⟨a, b⟩ => Nat.lt_irrefl i (hlt i (hP i a) i (hQ i b)),
      sidonM_or_iff (fun i hi => h1 i (hP i hi)) (fun i hi => h2 i (hQ i hi))
        fun p q hp hq => hlt p (hP p hp) q (hQ q hq)⟩
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨P, hP, Q, ⟨hQ, ⟨⟨hs, hlo⟩, hhi⟩, hj⟩, rfl⟩
    obtain ⟨sP, bP⟩ := of_mem_subs L 0 h1 (fun i hi => by simp at hi) sidonM_zero hP
    obtain ⟨sQ, bQ⟩ := of_mem_subs R 0 h2 (fun i hi => by simp at hi) sidonM_zero hQ
    have bP' : ∀ i, P.testBit i = true → i ∈ L := fun i hi => (bP i hi).resolve_left (by simp)
    have bQ' : ∀ i, Q.testBit i = true → i ∈ R := fun i hi => (bQ i hi).resolve_left (by simp)
    obtain ⟨hd, hiff⟩ := parts P Q bP' bQ'
    refine ⟨fun i hi => ?_, hiff.2 ⟨sP, sQ, hj⟩, ?_, ?_⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at hi
      exact (hmem i).2 (hi.imp (bP' i) (bQ' i))
    · unfold size at hs ⊢; rw [wsum_or hd, hs]
    · rw [wsum_or hd]; exact ⟨hlo, hhi⟩
  · rintro ⟨hTU, hT, hs, hc⟩
    let P := ofList (L.filter T.testBit)
    let Q := ofList (R.filter T.testBit)
    have bP : ∀ i, P.testBit i = true ↔ i ∈ L ∧ T.testBit i = true := fun i => by simp [P, testBit_ofList]
    have bQ : ∀ i, Q.testBit i = true ↔ i ∈ R ∧ T.testBit i = true := fun i => by simp [Q, testBit_ofList]
    have e : P ||| Q = T := by
      apply eq_of_testBit; intro i; apply Bool.eq_iff_iff.2
      rw [Nat.testBit_or, Bool.or_eq_true, bP, bQ, ← or_and_right]
      exact ⟨fun h => h.2, fun h => ⟨(hmem i).1 (hTU i h), h⟩⟩
    obtain ⟨hd, hiff⟩ := parts P Q (fun i hi => ((bP i).1 hi).1) (fun i hi => ((bQ i).1 hi).1)
    obtain ⟨sP, sQ, hj⟩ := hiff.1 (by rw [e]; exact hT)
    rw [← e] at hs hc
    unfold size at hs
    rw [wsum_or hd] at hs hc
    refine ⟨P, mem_subs_of sP L 0 (by simp) fun i hi => Or.inr ((bP i).1 hi).1, Q,
      ⟨mem_subs_of sQ R 0 (by simp) fun i hi => Or.inr ((bQ i).1 hi).1, ⟨⟨hs, hc.1⟩, hc.2⟩, hj⟩, e⟩

end Stats.SidonRamsey
