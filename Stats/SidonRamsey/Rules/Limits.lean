import Stats.SidonRamsey.Rules.CostRule

/-!
# Choices of the limits, and the cost rule for sets

* `exists_limits_iff`: sufficient limits exist if and only if `∑ c * max lb cap` exceeds the cost of `U`. (With complete
  lists up to cost `K` one has `cap = K + 1`; for two sizes this is `a (KA + 1) + b (KB + 1) > W`.)
* `greedy`: the limits of the rule for any mix of sizes. The sizes are gone through in order; the first size for which
  the entries up to cost `(W - rest) / c` lie in its list gets this limit, and each size before it gets its whole list.
  `greedy_spec` and `greedyPick_total`: these limits are sufficient whenever any limits are.
* `cost_rule`: the rule as a statement about partitions into Sidon sets of given sizes, for complete lists.
-/

namespace Stats.SidonRamsey

variable {N : Nat} {w : Nat → Nat}

/-! ## Limits given by costs -/

/-- Number of entries of cost less than `z`. -/
def Grp.upto (N : Nat) (w : Nat → Nat) (g : Grp) (z : Nat) : Nat := (g.L.takeWhile fun S => wsum N w S < z).length

theorem drop_takeWhile_length {α} (p : α → Bool) (l : List α) :
    l.drop (l.takeWhile p).length = l.dropWhile p := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

/-- Behind the entries of cost less than `z` every class costs at least `z`. -/
theorem Grp.le_low_upto {g : Grp} {z : Nat} (hz : z ≤ max g.lb g.cap) : z ≤ g.low N w (g.upto N w z) := by
  simp only [Grp.low, Grp.upto, drop_takeWhile_length]
  cases h : g.L.dropWhile (fun S => decide (wsum N w S < z)) with
  | nil => simpa using hz
  | cons S L =>
    have := List.head_dropWhile_not (fun S => decide (wsum N w S < z)) (l := g.L) (by rw [h]; simp)
    simp only [h, List.head_cons, decide_eq_false_iff_not] at this
    simp only; omega

/-- No limit does better than the whole list. -/
theorem Grp.low_le {g : Grp} (hw : g.WF N w) (i : Nat) : g.low N w i ≤ max g.lb g.cap := by
  simp only [Grp.low]
  cases h : g.L.drop i with
  | nil => simp
  | cons S L =>
    have := hw.2.2 S ((List.drop_sublist i g.L).subset (by rw [h]; exact List.mem_cons_self))
    simp only; omega

theorem Grp.low_length (g : Grp) : g.low N w g.L.length = max g.lb g.cap := by simp [Grp.low]

/-- The least total cost if every list is used up. -/
def capTotal (gs : List Grp) : Nat := (gs.map fun g => g.c * max g.lb g.cap).sum

theorem total_le_capTotal {gs : List Grp} (hw : ∀ g ∈ gs, g.WF N w) : ∀ is : List Nat,
    total N w (gs.zip is) ≤ capTotal gs := by
  induction gs with
  | nil => intro is; simp [total, capTotal]
  | cons g gs ih =>
    intro is
    cases is with
    | nil => simp [total]
    | cons i is =>
      have h1 := ih (fun g' h => hw g' (List.mem_cons_of_mem _ h)) is
      have h2 := Nat.mul_le_mul_left g.c (Grp.low_le (hw g List.mem_cons_self) i)
      simp only [total, capTotal, List.zip_cons_cons, List.map_cons, List.sum_cons] at h1 h2 ⊢
      omega

/-- Sufficient limits exist if and only if the lists reach far enough. -/
theorem exists_limits_iff {gs : List Grp} (hw : ∀ g ∈ gs, g.WF N w) (W : Nat) :
    (∃ is : List Nat, is.length = gs.length ∧ W < total N w (gs.zip is)) ↔ W < capTotal gs := by
  constructor
  · rintro ⟨is, _, h⟩; exact Nat.lt_of_lt_of_le h (total_le_capTotal hw is)
  · intro h
    refine ⟨gs.map (·.L.length), by simp, ?_⟩
    have e : total N w (gs.zip (gs.map (·.L.length))) = capTotal gs := by
      clear h hw
      induction gs with
      | nil => rfl
      | cons g gs ih =>
        simp only [total, capTotal, List.map_cons, List.zip_cons_cons, List.sum_cons, Grp.low_length] at ih ⊢
        rw [ih]
    omega

/-! ## The greedy limits for any mix of sizes -/

/-- `S` is the sum of `c * lb` over the sizes that have no limit yet and of `c * cap` over those that got their whole
list. The result gives for each size a cost `z`: its limit is the number of entries of cost less than `z`. -/
def greedy (W : Nat) : Nat → List Grp → Option (List Nat)
  | _, [] => none
  | S, g :: gs =>
    if g.c = 0 ∨ g.cap ≤ g.lb then (greedy W S gs).map (g.lb :: ·) else
    let rest := S - g.c * g.lb
    let q := (W - rest) / g.c
    if q < g.cap then some ((q + 1) :: gs.map (·.lb)) else (greedy W (rest + g.c * g.cap) gs).map (g.cap :: ·)

/-- `∑ c * z`. -/
def costTotal (gs : List Grp) (zs : List Nat) : Nat := ((gs.zip zs).map fun p => p.1.c * p.2).sum

theorem mem_zip_map {α β} (f : α → β) {l : List α} {p : α × β} (h : p ∈ l.zip (l.map f)) : p.2 = f p.1 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.map_cons, List.zip_cons_cons] at h
    rcases List.mem_cons.1 h with h | h
    · rw [h]
    · exact ih h

theorem greedy_spec {W : Nat} : ∀ (gs : List Grp) (S D : Nat), S = D + (gs.map fun g => g.c * g.lb).sum → S ≤ W →
    match greedy W S gs with
    | some zs => zs.length = gs.length ∧ W < D + costTotal gs zs ∧ ∀ p ∈ gs.zip zs, p.2 ≤ max p.1.lb p.1.cap
    | none => D + capTotal gs ≤ W := by
  intro gs
  induction gs with
  | nil => intro S D h hS; simp [greedy, capTotal] at h ⊢; omega
  | cons g gs ih =>
    intro S D h hS
    simp only [List.map_cons, List.sum_cons] at h
    simp only [greedy]
    by_cases hc : g.c = 0 ∨ g.cap ≤ g.lb
    · rw [ite_eq_left hc]
      have hmax : g.c * max g.lb g.cap = g.c * g.lb := by
        rcases hc with hc | hc
        · simp [hc]
        · rw [Nat.max_eq_left hc]
      have := ih S (D + g.c * g.lb) (by omega) hS
      cases hg : greedy W S gs with
      | none =>
        rw [hg] at this
        simp only [Option.map_none, capTotal, List.map_cons, List.sum_cons, hmax] at this ⊢; omega
      | some zs =>
        rw [hg] at this
        obtain ⟨h1, h2, h3⟩ := this
        simp only [Option.map_some, List.length_cons, costTotal, List.zip_cons_cons, List.map_cons,
          List.sum_cons] at h1 h2 ⊢
        refine ⟨by omega, by omega, fun p hp => ?_⟩
        rcases List.mem_cons.1 hp with rfl | hp
        · simp only; omega
        · exact h3 p hp
    · rw [ite_eq_right hc]
      have hc0 : 0 < g.c := by omega
      have hcap : g.lb < g.cap := by omega
      by_cases hq : (W - (S - g.c * g.lb)) / g.c < g.cap
      · rw [ite_eq_left hq]
        have hdiv := Nat.lt_mul_div_succ (W - (S - g.c * g.lb)) hc0
        have hrest : costTotal gs (gs.map (·.lb)) = (gs.map fun g => g.c * g.lb).sum := by
          clear ih h
          induction gs with
          | nil => rfl
          | cons g gs ih => simp only [costTotal, List.map_cons, List.zip_cons_cons, List.sum_cons] at ih ⊢; rw [ih]
        refine ⟨by simp, ?_, fun p hp => ?_⟩
        · have e : costTotal (g :: gs) (((W - (S - g.c * g.lb)) / g.c + 1) :: gs.map (·.lb)) =
              g.c * ((W - (S - g.c * g.lb)) / g.c + 1) + costTotal gs (gs.map (·.lb)) := by
            simp [costTotal]
          rw [e, hrest]; omega
        · rcases List.mem_cons.1 hp with rfl | hp
          · simp only; omega
          · rw [mem_zip_map (·.lb) hp]; exact Nat.le_max_left _ _
      · rw [ite_eq_right hq]
        have hq' : g.c * g.cap ≤ W - (S - g.c * g.lb) := by
          have := (Nat.le_div_iff_mul_le hc0).1 (Nat.le_of_not_lt hq); rwa [Nat.mul_comm] at this
        have hmax : g.c * max g.lb g.cap = g.c * g.cap := by rw [Nat.max_eq_right (by omega)]
        have := ih (S - g.c * g.lb + g.c * g.cap) (D + g.c * g.cap) (by omega) (by omega)
        cases hg : greedy W (S - g.c * g.lb + g.c * g.cap) gs with
        | none =>
          rw [hg] at this
          simp only [Option.map_none, capTotal, List.map_cons, List.sum_cons, hmax] at this ⊢; omega
        | some zs =>
          rw [hg] at this
          obtain ⟨h1, h2, h3⟩ := this
          simp only [Option.map_some, List.length_cons, costTotal, List.zip_cons_cons, List.map_cons,
            List.sum_cons] at h1 h2 ⊢
          refine ⟨by omega, by omega, fun p hp => ?_⟩
          rcases List.mem_cons.1 hp with rfl | hp
          · simp only; omega
          · exact h3 p hp

/-- The limits of the rule for any mix of sizes. A node whose least total cost exceeds `W` gets the limits `0`: it has no
children. The empty list hands the node over. -/
def greedyPick (N : Nat) (w : Nat → Nat) (U : Nat) (gs : List Grp) : List Nat :=
  let S := (gs.map fun g => g.c * g.lb).sum
  if wsum N w U < S then gs.map fun _ => 0 else
  match greedy (wsum N w U) S gs with
  | some zs => (gs.zip zs).map fun p => p.1.upto N w p.2
  | none => []

theorem costTotal_le_total {gs : List Grp} : ∀ zs : List Nat, (∀ p ∈ gs.zip zs, p.2 ≤ max p.1.lb p.1.cap) →
    costTotal gs zs ≤ total N w (gs.zip ((gs.zip zs).map fun p => p.1.upto N w p.2)) := by
  induction gs with
  | nil => intro zs _; simp [costTotal]
  | cons g gs ih =>
    intro zs h
    cases zs with
    | nil => simp [costTotal]
    | cons z zs =>
      have h1 := ih zs fun p hp => h p (List.mem_cons_of_mem _ hp)
      have h2 := Nat.mul_le_mul_left g.c (Grp.le_low_upto (N := N) (w := w) (h (g, z) List.mem_cons_self))
      simp only [costTotal, total, List.zip_cons_cons, List.map_cons, List.sum_cons] at h1 h2 ⊢
      omega

/-- The greedy limits are sufficient whenever sufficient limits exist. -/
theorem greedyPick_total {U : Nat} {gs : List Grp} (h : wsum N w U < capTotal gs) :
    (greedyPick N w U gs).length = gs.length ∧ wsum N w U < total N w (gs.zip (greedyPick N w U gs)) := by
  simp only [greedyPick]
  split
  · rename_i hS
    refine ⟨by simp, Nat.lt_of_lt_of_le hS ?_⟩
    clear h hS
    induction gs with
    | nil => simp [total]
    | cons g gs ih =>
      have h2 : g.c * g.lb ≤ g.c * g.low N w 0 := Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
      simp only [total, List.map_cons, List.zip_cons_cons, List.sum_cons] at ih ⊢; omega
  · rename_i hS
    have := greedy_spec (W := wsum N w U) gs _ 0 (Nat.zero_add _).symm (Nat.le_of_not_lt hS)
    split <;> rename_i heq
    · rw [heq] at this
      obtain ⟨h1, h2, h3⟩ := this
      have := costTotal_le_total (N := N) (w := w) _ h3
      exact ⟨by simp [h1], by omega⟩
    · rw [heq] at this; simp only at this; omega

/-! ## The rules of the paper for one and two sizes

The entries up to cost `x` are those of cost less than `x + 1`. -/

/-- One size, `m` classes left: the entries up to cost `x = ⌊W / m⌋` are a sufficient limit, if the list reaches `x`. -/
theorem total_one_size {g : Grp} {W : Nat} (hm : 0 < g.c) (hK : W / g.c < g.cap) :
    W < total N w [(g, g.upto N w (W / g.c + 1))] := by
  have h1 := Nat.mul_le_mul_left g.c (Grp.le_low_upto (N := N) (w := w) (g := g) (z := W / g.c + 1) (by omega))
  have h2 := Nat.lt_mul_div_succ W hm
  simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

/-- Two sizes, `a` and `b` classes left, first case: the entries of the first list up to cost
`x = ⌊(W - b ℓ₂) / a⌋`, and none of the second, if the first list reaches `x`. -/
theorem total_two_sizes_first {g₁ g₂ : Grp} {W : Nat} (ha : 0 < g₁.c) (hW : g₂.c * g₂.lb ≤ W)
    (hK : (W - g₂.c * g₂.lb) / g₁.c < g₁.cap) :
    W < total N w [(g₁, g₁.upto N w ((W - g₂.c * g₂.lb) / g₁.c + 1)), (g₂, 0)] := by
  have h1 := Nat.mul_le_mul_left g₁.c (Grp.le_low_upto (N := N) (w := w) (g := g₁)
    (z := (W - g₂.c * g₂.lb) / g₁.c + 1) (by omega))
  have h2 := Nat.lt_mul_div_succ (W - g₂.c * g₂.lb) ha
  have h3 : g₂.c * g₂.lb ≤ g₂.c * g₂.low N w 0 := Nat.mul_le_mul_left _ (Nat.le_max_left _ _)
  simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

/-- Two sizes, second case: the whole first list (complete below `cap = K + 1`), and the entries of the second list up to
cost `y = ⌊(W - a (K + 1)) / b⌋`, if the second list reaches `y`. -/
theorem total_two_sizes_second {g₁ g₂ : Grp} {W : Nat} (hb : 0 < g₂.c) (hW : g₁.c * g₁.cap ≤ W)
    (hK : (W - g₁.c * g₁.cap) / g₂.c < g₂.cap) :
    W < total N w [(g₁, g₁.L.length), (g₂, g₂.upto N w ((W - g₁.c * g₁.cap) / g₂.c + 1))] := by
  have h1 : g₁.c * g₁.cap ≤ g₁.c * g₁.low N w g₁.L.length := by
    rw [Grp.low_length]; exact Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
  have h2 := Nat.mul_le_mul_left g₂.c (Grp.le_low_upto (N := N) (w := w) (g := g₂)
    (z := (W - g₁.c * g₁.cap) / g₂.c + 1) (by omega))
  have h3 := Nat.lt_mul_div_succ (W - g₁.c * g₁.cap) hb
  simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

/-! ## The rule for sets -/

/-- `U` is a disjoint union of Sidon sets with the sizes `need` (in any order). -/
def SplitsN (N U : Nat) (need : List Nat) : Prop :=
  ∃ cs : List Nat, (cs.map (size N)).Perm need ∧ IsPart U cs ∧ ∀ c ∈ cs, SidonM c

/-- The sizes asked for by the groups. -/
def sizes (gs : List Grp) : List Nat := gs.flatMap fun g => List.replicate g.c g.t

/-- The list of the group is complete for `U`: every Sidon subset of `U` of size `t` costs at least `lb`, and is in the
list if it costs less than `cap`. -/
def Grp.Complete (N : Nat) (w : Nat → Nat) (g : Grp) (U : Nat) : Prop :=
  ∀ S, (∀ i, S.testBit i = true → U.testBit i = true) → size N S = g.t → SidonM S →
    g.lb ≤ wsum N w S ∧ (wsum N w S < g.cap → S ∈ g.L)

theorem nodeSplit_of_splitsN {U : Nat} {gs : List Grp} (hc : ∀ g ∈ gs, g.Complete N w U)
    (h : SplitsN N U (sizes gs)) : NodeSplit N w U gs := by
  obtain ⟨cs, hp, hU, hS⟩ := h
  obtain ⟨ds, hperm, hds⟩ := exists_perm_map_eq (size N) _ _ hp
  have hU' := hU.perm hperm.symm
  refine ⟨ds, ?_, hU'⟩
  have hsub := fun X hX => hU'.subset (X := X) hX
  have hSd : ∀ c ∈ ds, SidonM c := fun c h => hS c (hperm.mem_iff.1 h)
  clear hp hU hS hperm hU'
  induction gs generalizing ds with
  | nil => simp [sizes] at hds; exact hds
  | cons g gs ih =>
    simp only [sizes, List.flatMap_cons] at hds
    obtain ⟨P, Q, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hds
    refine ⟨P, Q, rfl, by simpa using congrArg List.length h1, fun S hS => ?_, ?_⟩
    · have ht : size N S = g.t := (List.eq_replicate_iff.1 h1).2 _ (List.mem_map_of_mem hS)
      have hm := List.mem_append_left Q hS
      obtain ⟨hl, hL⟩ := hc g List.mem_cons_self S (hsub S hm) ht (hSd S hm)
      refine ⟨ht, hSd S hm, hl, ?_⟩
      rcases Nat.lt_or_ge (wsum N w S) g.cap with h | h
      · exact Or.inl (hL h)
      · exact Or.inr h
    · exact ih (fun g' h => hc g' (List.mem_cons_of_mem _ h)) Q h2
        (fun S hS => hsub S (List.mem_append_right _ hS)) (fun S hS => hSd S (List.mem_append_right _ hS))

/-- **The cost rule.** `U` is to be split into Sidon sets, `g.c` of them of size `g.t` for each group `g`, with complete
lists sorted by cost. If the search answers `false`, there is no such split, whatever the choice of the limits and
whatever procedure decides the nodes handed over, provided it is right when it answers `false`. -/
theorem cost_rule {gen : Nat → List Grp → Bool} {pick : Nat → List Grp → List Nat}
    (hgen : ∀ U gs, (∀ g ∈ gs, g.WF N w) → gen U gs = false → ¬ NodeSplit N w U gs)
    {fuel U : Nat} {gs : List Grp} (hw : ∀ g ∈ gs, g.WF N w) (hc : ∀ g ∈ gs, g.Complete N w U)
    (h : search N w gen pick fuel U gs = false) : ¬ SplitsN N U (sizes gs) :=
  fun hs => search_complete hgen fuel U gs hw h (nodeSplit_of_splitsN hc hs)

end Stats.SidonRamsey
