import Stats.SidonRamsey.Rules.Partition

/-!
# The cost rule for any mix of class sizes and any choice of limits

Every point has a weight, the cost of a set is the sum of its weights. A *node* is a set `U` that is to be split into
Sidon sets, given as groups: group `g` asks for `g.c` classes of `g.t` points. Of these classes it is known that each
costs at least `g.lb`, and that each stands in the list `g.L` (sorted by cost) or costs at least `g.cap`.

At a node the rule takes *limits*: a number `i` for each group. If no class of any group is among the first `i` entries
of its list, then every class of `g` costs at least `g.low i`, the cost of entry `i` (`g.cap` behind the last entry).
If `∑ g.c * g.low i` exceeds the cost of `U`, this is impossible, so some class is among these entries, and the rule
branches on the first group and the first entry for which this happens. Otherwise the node is handed to another procedure
`gen`.

`search_complete`: if `search` answers `false`, then `U` has no such split. This holds for *every* function `pick` that
chooses the limits, and for every procedure `gen` that is right when it answers `false`.

Special cases: one size (`CR` of the paper), two sizes with limits read off from the costs, two sizes with free limits,
and any number of sizes with the greedy limits `greedy` below.
-/

namespace Stats.SidonRamsey

/-- A group of classes of one size: `c` classes of `t` points, each of cost at least `lb`, and each in the list `L` or of
cost at least `cap`. -/
structure Grp where
  t : Nat
  c : Nat
  lb : Nat
  cap : Nat
  L : List Nat
deriving Repr

variable (N : Nat) (w : Nat → Nat)

/-- What is known about a class of the group. -/
def Grp.Adm (g : Grp) (S : Nat) : Prop :=
  size N S = g.t ∧ SidonM S ∧ g.lb ≤ wsum N w S ∧ (S ∈ g.L ∨ g.cap ≤ wsum N w S)

/-- The list is sorted by cost, up to `cap`, and the size is positive. -/
def Grp.WF (g : Grp) : Prop :=
  0 < g.t ∧ g.L.Pairwise (fun a b => wsum N w a ≤ wsum N w b) ∧ ∀ S ∈ g.L, wsum N w S ≤ g.cap

/-- `cs` consists of the classes of the first group, then those of the second, and so on. -/
def Groups : List Grp → List Nat → Prop
  | [], cs => cs = []
  | g :: gs, cs => ∃ P Q, cs = P ++ Q ∧ P.length = g.c ∧ (∀ S ∈ P, g.Adm N w S) ∧ Groups gs Q

/-- The node `(U, gs)` has a split. -/
def NodeSplit (U : Nat) (gs : List Grp) : Prop := ∃ cs, Groups N w gs cs ∧ IsPart U cs

/-! ## The procedure -/

/-- Least cost of a class of `g` that is not among the first `i` entries of the list. -/
def Grp.low (g : Grp) (i : Nat) : Nat :=
  max g.lb (match g.L.drop i with | [] => g.cap | S :: _ => wsum N w S)

/-- The group when none of its classes is among the first `i` entries. -/
def Grp.skip (g : Grp) (i : Nat) : Grp := { g with lb := g.low N w i, L := g.L.drop i }

/-- The group after the class `z` has been chosen as the first one in the list, `L` being the entries after `z`. -/
def Grp.take (g : Grp) (z : Nat) (L : List Nat) : Grp :=
  { g with c := g.c - 1, lb := max g.lb (wsum N w z), L := L }

/-- Only the entries inside `U`. -/
def Grp.inside (g : Grp) (U : Nat) : Grp := { g with L := g.L.filter (subB · U) }

/-- Try the first `i` entries of `L` as the first class of `g`. -/
def tryEntries (f : Nat → Grp → Bool) (g : Grp) : Nat → List Nat → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | i + 1, z :: L => f z (g.take N w z L) || tryEntries f g i L

/-- The branches of all groups, each with its limit; in the branch of a group the groups before it are skipped. -/
def branches (rec : Nat → List Grp → Bool) (U : Nat) : List Grp → List (Grp × Nat) → Bool
  | _, [] => false
  | done, (g, i) :: rest =>
    (g.c != 0 && tryEntries N w (fun z g' => rec (sdiff U z) (done ++ g' :: rest.map (·.1))) g i g.L) ||
      branches rec U (done ++ [g.skip N w i]) rest

/-- Least total cost if no class is among the entries up to its limit. -/
def total (gl : List (Grp × Nat)) : Nat := (gl.map fun p => p.1.c * p.1.low N w p.2).sum

/-- The search below a node. `false` means that there is no split. `pick` chooses the limits; a node whose limits are not
sufficient, or that is reached with `fuel = 0`, is decided by `gen`. (So `pick` may also hand a node over at will.) -/
def search (gen : Nat → List Grp → Bool) (pick : Nat → List Grp → List Nat) : Nat → Nat → List Grp → Bool
  | 0, U, gs => gen U gs
  | fuel + 1, U, gs =>
    let hs := gs.map (·.inside U)
    let is := pick U hs
    if is.length = hs.length ∧ wsum N w U < total N w (hs.zip is) then
      branches N w (search gen pick fuel) U [] (hs.zip is)
    else gen U hs

/-! ## Completeness -/

variable {N w}

theorem Grp.WF.mk' {g : Grp} {L : List Nat} (h : g.WF N w) (hL : L.Sublist g.L) (c lb : Nat) :
    ({ g with c := c, lb := lb, L := L } : Grp).WF N w :=
  ⟨h.1, h.2.1.sublist hL, fun S hS => h.2.2 S (hL.subset hS)⟩

/-- A class that is not among the first `i` entries is a class of the skipped group. -/
theorem Grp.Adm.skip {g : Grp} {S i : Nat} (hw : g.WF N w) (h : g.Adm N w S) (hS : S ∉ g.L.take i) :
    (g.skip N w i).Adm N w S := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h4' : S ∈ g.L.drop i ∨ g.cap ≤ wsum N w S := by
    rcases h4 with h | h
    · rw [← List.take_append_drop i g.L] at h
      exact Or.inl ((List.mem_append.1 h).resolve_left hS)
    · exact Or.inr h
  refine ⟨h1, h2, ?_, h4'⟩
  simp only [Grp.skip, Grp.low]
  have hsub : (g.L.drop i).Sublist g.L := List.drop_sublist i g.L
  cases hd : g.L.drop i with
  | nil => rw [hd] at h4'; simp at h4'; simp only; omega
  | cons z L =>
    rw [hd] at h4' hsub
    have hz : wsum N w z ≤ wsum N w S := by
      rcases h4' with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact Nat.le_refl _
        · exact List.rel_of_pairwise_cons (hw.2.1.sublist hsub) h
      · have := hw.2.2 z (hsub.subset List.mem_cons_self); omega
    simp only; omega

theorem tryEntries_complete {f : Nat → Grp → Bool} {g : Grp} {P : List Nat} (hn : P.Nodup) : ∀ (i : Nat) (L : List Nat),
    ({ g with L := L } : Grp).WF N w → (∀ S ∈ P, ({ g with L := L } : Grp).Adm N w S) →
    (∀ z L', z ∈ P → (g.take N w z L').WF N w → (∀ S ∈ P.erase z, (g.take N w z L').Adm N w S) →
      f z (g.take N w z L') = true) →
    (∃ z ∈ P, z ∈ L.take i) → tryEntries N w f g i L = true := by
  intro i
  induction i with
  | zero => intro L _ _ _ ⟨z, _, hz⟩; simp at hz
  | succ i ih =>
    intro L hw hP hf ⟨z, hzP, hz⟩
    cases L with
    | nil => simp at hz
    | cons x L =>
      simp only [tryEntries, Bool.or_eq_true]
      have hw' : ({ g with L := L } : Grp).WF N w := hw.mk' (List.sublist_cons_self x L) _ _
      by_cases hx : x ∈ P
      · left
        apply hf x L hx
        · exact hw.mk' (List.sublist_cons_self x L) _ _
        · intro S hS
          obtain ⟨hne, hSP⟩ := (hn.mem_erase_iff).1 hS
          obtain ⟨h1, h2, h3, h4⟩ := hP S hSP
          have h4' : S ∈ L ∨ g.cap ≤ wsum N w S := by
            rcases h4 with h | h
            · exact Or.inl ((List.mem_cons.1 h).resolve_left hne)
            · exact Or.inr h
          refine ⟨h1, h2, ?_, h4'⟩
          have hxS : wsum N w x ≤ wsum N w S := by
            rcases h4' with h | h
            · exact List.rel_of_pairwise_cons hw.2.1 h
            · have := hw.2.2 x List.mem_cons_self; simp only at this; omega
          simp only [Grp.take] at h3 ⊢; omega
      · right
        apply ih L hw' _ hf
        · rw [List.take_succ_cons] at hz
          rcases List.mem_cons.1 hz with rfl | hz
          · exact absurd hzP hx
          · exact ⟨z, hzP, hz⟩
        · intro S hS
          obtain ⟨h1, h2, h3, h4⟩ := hP S hS
          refine ⟨h1, h2, h3, ?_⟩
          rcases h4 with h | h
          · rcases List.mem_cons.1 h with rfl | h
            · exact absurd hS hx
            · exact Or.inl h
          · exact Or.inr h

theorem groups_append {xs ys : List Grp} {cs : List Nat} :
    Groups N w (xs ++ ys) cs ↔ ∃ A B, cs = A ++ B ∧ Groups N w xs A ∧ Groups N w ys B := by
  induction xs generalizing cs with
  | nil =>
    constructor
    · exact fun h => ⟨[], cs, rfl, rfl, h⟩
    · rintro ⟨A, B, rfl, rfl, h⟩; exact h
  | cons g xs ih =>
    simp only [List.cons_append, Groups, ih]
    constructor
    · rintro ⟨P, Q, rfl, h1, h2, A, B, rfl, h3, h4⟩
      exact ⟨P ++ A, B, by simp, ⟨P, A, rfl, h1, h2, h3⟩, h4⟩
    · rintro ⟨A, B, rfl, ⟨P, Q, rfl, h1, h2, h3⟩, h4⟩
      exact ⟨P, Q ++ B, by simp, h1, h2, Q, B, rfl, h3, h4⟩

theorem groups_size_pos {gs : List Grp} {cs : List Nat} (hw : ∀ g ∈ gs, g.WF N w) (h : Groups N w gs cs) :
    ∀ S ∈ cs, 0 < size N S := by
  induction gs generalizing cs with
  | nil => intro S hS; rw [show cs = [] from h] at hS; simp at hS
  | cons g gs ih =>
    obtain ⟨P, Q, rfl, _, h2, h3⟩ := h
    intro S hS
    rcases List.mem_append.1 hS with hS | hS
    · rw [(h2 S hS).1]; exact (hw g List.mem_cons_self).1
    · exact ih (fun g' hg => hw g' (List.mem_cons_of_mem _ hg)) h3 S hS

theorem isPart_nodup {U : Nat} {cs : List Nat} (h : IsPart U cs) (hs : ∀ S ∈ cs, 0 < size N S) : cs.Nodup := by
  refine h.1.imp_of_mem fun {a b} ha _ hab e => ?_
  subst e
  obtain ⟨i, _, hi⟩ := size_pos_testBit (hs a ha)
  exact disj_iff.1 hab i ⟨hi, hi⟩

/-- Either the branches find the split, or no class is among the entries up to the limits and the classes cost at least
`total`. -/
theorem branches_complete {rec : Nat → List Grp → Bool} {U : Nat}
    (hrec : ∀ z gs, (∀ g ∈ gs, g.WF N w) → NodeSplit N w (sdiff U z) gs → rec (sdiff U z) gs = true) :
    ∀ (rest : List (Grp × Nat)) (done : List Grp) (A B : List Nat),
      (∀ g ∈ done, g.WF N w) → (∀ g ∈ rest.map (·.1), g.WF N w) →
      Groups N w done A → Groups N w (rest.map (·.1)) B → IsPart U (A ++ B) →
      branches N w rec U done rest = true ∨ total N w rest ≤ (B.map (wsum N w)).sum := by
  intro rest
  induction rest with
  | nil => intro done A B _ _ _ _ _; right; simp [total]
  | cons gi rest ih =>
    obtain ⟨g, i⟩ := gi
    intro done A B hwd hwr hA hB hU
    simp only [List.map_cons] at hwr hB
    obtain ⟨P, Q, rfl, hlen, hP, hQ⟩ := hB
    have hwg : g.WF N w := hwr g List.mem_cons_self
    have hwr' : ∀ g' ∈ rest.map (·.1), g'.WF N w := fun g' h => hwr g' (List.mem_cons_of_mem _ h)
    have hPpos : ∀ S ∈ P, 0 < size N S := fun S hS => by rw [(hP S hS).1]; exact hwg.1
    simp only [branches, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne]
    by_cases hit : ∃ z ∈ P, z ∈ g.L.take i
    · left; left
      have hc : g.c ≠ 0 := by
        obtain ⟨z, hz, _⟩ := hit
        have := List.length_pos_of_mem hz; omega
      refine ⟨hc, tryEntries_complete (P := P) ?_ i g.L hwg hP ?_ hit⟩
      · have hd : P.Pairwise (fun a b => a &&& b = 0) :=
          hU.1.sublist ((List.sublist_append_left P Q).trans (List.sublist_append_right A _))
        exact isPart_nodup (N := N) ⟨hd, rfl⟩ hPpos
      · intro z L' hz hwz hPz
        apply hrec
        · intro g' hg'
          rcases List.mem_append.1 hg' with h | h
          · exact hwd g' h
          · rcases List.mem_cons.1 h with rfl | h
            · exact hwz
            · exact hwr' g' h
        · refine ⟨A ++ (P.erase z ++ Q), groups_append.2 ⟨A, _, rfl, hA, P.erase z, Q, rfl, ?_, hPz, hQ⟩, ?_⟩
          · rw [List.length_erase_of_mem hz, hlen]; rfl
          · apply IsPart.tail
            refine hU.perm ?_
            have h1 : (P ++ Q).Perm (z :: (P.erase z ++ Q)) := (List.perm_cons_erase hz).append_right Q
            exact (h1.append_left A).trans List.perm_middle
    · have hPs : ∀ S ∈ P, (g.skip N w i).Adm N w S := fun S hS =>
        (hP S hS).skip hwg fun h => hit ⟨S, hS, h⟩
      have hws : (g.skip N w i).WF N w := hwg.mk' (List.drop_sublist i g.L) _ _
      rcases ih (done ++ [g.skip N w i]) (A ++ P) Q
        (fun g' h => by
          rcases List.mem_append.1 h with h | h
          · exact hwd g' h
          · rw [List.mem_singleton.1 h]; exact hws)
        hwr' (groups_append.2 ⟨A, P, rfl, hA, P, [], by simp, hlen, hPs, rfl⟩) hQ
        (by simpa using hU) with h | h
      · exact Or.inl (Or.inr h)
      · right
        have hcost : g.c * g.low N w i ≤ (P.map (wsum N w)).sum := by
          have := sum_ge_mul (ys := P.map (wsum N w)) (a := g.low N w i) (fun y hy => by
            obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hy; exact (hPs S hS).2.2.1)
          rwa [List.length_map, hlen] at this
        simp only [total, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at h ⊢
        omega

theorem Grp.WF.inside {g : Grp} (h : g.WF N w) (U : Nat) : (g.inside U).WF N w :=
  h.mk' List.filter_sublist _ _

/-- Entries that do not lie inside `U` play no role. -/
theorem NodeSplit.inside {U : Nat} {gs : List Grp} (h : NodeSplit N w U gs) :
    NodeSplit N w U (gs.map (·.inside U)) := by
  obtain ⟨cs, hg, hp⟩ := h
  refine ⟨cs, ?_, hp⟩
  have hsub : ∀ S ∈ cs, subB S U = true := fun S hS => subB_iff.2 (hp.subset hS)
  clear hp
  induction gs generalizing cs with
  | nil => exact hg
  | cons g gs ih =>
    obtain ⟨P, Q, rfl, h1, h2, h3⟩ := hg
    refine ⟨P, Q, rfl, h1, fun S hS => ?_, ih Q h3 fun S hS => hsub S (List.mem_append_right _ hS)⟩
    obtain ⟨a, b, c, d⟩ := h2 S hS
    refine ⟨a, b, c, d.imp_left fun h => ?_⟩
    exact List.mem_filter.2 ⟨h, hsub S (List.mem_append_left _ hS)⟩

/-- **Completeness of the cost rule**, for every choice of the limits. -/
theorem search_complete {gen : Nat → List Grp → Bool} {pick : Nat → List Grp → List Nat}
    (hgen : ∀ U gs, (∀ g ∈ gs, g.WF N w) → gen U gs = false → ¬ NodeSplit N w U gs) :
    ∀ (fuel U : Nat) (gs : List Grp), (∀ g ∈ gs, g.WF N w) → search N w gen pick fuel U gs = false →
      ¬ NodeSplit N w U gs := by
  have hgen' : ∀ U gs, (∀ g ∈ gs, g.WF N w) → NodeSplit N w U gs → gen U gs = true := fun U gs hw hs => by
    cases h : gen U gs
    · exact absurd hs (hgen U gs hw h)
    · rfl
  suffices H : ∀ (fuel U : Nat) (gs : List Grp), (∀ g ∈ gs, g.WF N w) → NodeSplit N w U gs →
      search N w gen pick fuel U gs = true by
    intro fuel U gs hw h hs; rw [H fuel U gs hw hs] at h; exact absurd h (by decide)
  intro fuel
  induction fuel with
  | zero => intro U gs hw hs; exact hgen' U gs hw hs
  | succ fuel ih =>
    intro U gs hw hs
    have hw' : ∀ g ∈ gs.map (·.inside U), g.WF N w := fun g hg => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg; exact (hw g' hg').inside U
    have hs' := hs.inside
    simp only [search]
    split
    · rename_i hc
      have hfst : ((gs.map (·.inside U)).zip (pick U (gs.map (·.inside U)))).map (·.1) = gs.map (·.inside U) :=
        List.map_fst_zip (by omega)
      obtain ⟨cs, hg, hp⟩ := hs'
      rcases branches_complete (fun z gs hw hs => ih _ gs hw hs) _ [] [] cs (by simp) (by rw [hfst]; exact hw')
        rfl (by rw [hfst]; exact hg) (by simpa using hp) with h | h
      · exact h
      · rw [← hp.wsum_eq] at h; omega
    · exact hgen' U _ hw' hs'

end Stats.SidonRamsey
