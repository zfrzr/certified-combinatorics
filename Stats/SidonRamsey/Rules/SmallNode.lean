import Stats.SidonRamsey.Rules.Limits
import Stats.SidonRamsey.Rules.TwoClass

/-!
# Small remainders decided directly

A node with few classes left: `h.c` classes of the first size (group `h`, with a list that is complete below cost
`h.cap`) and `b` classes of the second size `tB`, each of cost at least `loB`.

* One class left: test the Sidon property.
* Two classes left: search by points (`assign`).
* Otherwise let `T` be the cheapest class of the first size. Then `h.c * cost T + b * loB ≤ cost U`, so `T` costs at most
  `x = (cost U - b * loB) / h.c`. Every list entry of cost at most `x` is tried as `T`, and every Sidon subset of `U` of
  the first size with cost from `h.cap` to `x`; the latter come from the direct search. If `T` came from the list, the
  other classes stand after `T` or cost at least `h.cap`; if it came from the search, they cost at least `cost T`.
  Once the first size is used up, the second one takes its place, with no list.

`small_complete`: if the answer is `false`, there is no split. `cost_rule_small`: the cost rule for two sizes with
arbitrary limits, in which every node may be handed to this procedure.
-/

namespace Stats.SidonRamsey

variable (N : Nat) (w : Nat → Nat) (sel : Nat → Nat → Nat → Nat → Nat → Move)

/-- The second size: `b` classes of `tB` points of cost at least `loB`, no list. -/
def second (tB loB b : Nat) : Grp := ⟨tB, b, loB, 0, []⟩

/-- The search. `false` means that there is no split of `U` into the classes of `h` and of `second tB loB b`. -/
def small (tB loB : Nat) : Nat → Nat → Grp → Nat → Bool
  | 0, _, _, _ => true
  | f + 1, U, h, b =>
    if h.c + b = 1 then size N U == (if h.c = 1 then h.t else tB) && sidonB N U else
    if h.c + b = 2 then
      assign N sel (size N U + 1) U 0 0 (if h.c = 0 then tB else h.t) (if b = 0 then h.t else tB) else
    if h.c = 0 then true else
    if wsum N w U < b * loB then false else
    let x := (wsum N w U - b * loB) / h.c
    let next (T : Nat) (h' : Grp) : Bool :=
      if h'.c = 0 then small tB loB f (sdiff U T) ⟨tB, b, loB, loB, []⟩ 0 else small tB loB f (sdiff U T) h' b
    tryEntries N w (fun T h' => next T { h' with L := h'.L.filter (disj T) }) h (h.upto N w (x + 1)) h.L ||
      (h.cap ≤ x && (direct N w U h.t h.cap x).any fun T =>
        next T { h with c := h.c - 1, lb := wsum N w T, cap := wsum N w T, L := [] })

variable {N w sel}

/-- An entry of cost less than `z` is among the first `upto z` entries. -/
theorem Grp.mem_take_upto {g : Grp} (hw : g.WF N w) {S z : Nat} (hS : S ∈ g.L) (hz : wsum N w S < z) :
    S ∈ g.L.take (g.upto N w z) := by
  have h := hS
  rw [← List.take_append_drop (g.upto N w z) g.L] at h
  rcases List.mem_append.1 h with h | h
  · exact h
  · exfalso
    simp only [Grp.upto, drop_takeWhile_length] at h
    cases hd : g.L.dropWhile (fun S => decide (wsum N w S < z)) with
    | nil => rw [hd] at h; simp at h
    | cons y l =>
      have hy := List.head_dropWhile_not (fun S => decide (wsum N w S < z)) (l := g.L) (by rw [hd]; simp)
      simp only [hd, List.head_cons, decide_eq_false_iff_not] at hy
      have hsub : (y :: l).Sublist g.L := hd ▸ List.dropWhile_sublist _
      rw [hd] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact hy hz
      · have := List.rel_of_pairwise_cons (hw.2.1.sublist hsub) h; omega

theorem exists_min {f : Nat → Nat} : ∀ {l : List Nat}, l ≠ [] → ∃ m ∈ l, ∀ y ∈ l, f m ≤ f y
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: l, _ => by
    obtain ⟨m, hm, h⟩ := exists_min (f := f) (l := b :: l) (by simp)
    by_cases hc : f a ≤ f m
    · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Nat.le_refl _
      · exact Nat.le_trans hc (h y hy)
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · exact h y hy

theorem length_eq_two' : ∀ {l : List Nat}, l.length = 2 → ∃ a b, l = [a, b]
  | [a, b], _ => ⟨a, b, rfl⟩

theorem unionOf_pair (X Y : Nat) : unionOf [X, Y] = X ||| Y := by simp [unionOf]

/-- Two classes left. -/
theorem assign_of_pair {U X Y f s t : Nat} (hU : Below N U) (hp : IsPart U [X, Y]) (hX : SidonM X) (hY : SidonM Y)
    (h1 : size N X = s) (h2 : size N Y = t) : assign N sel f U 0 0 s t = true := by
  obtain ⟨hd, hu⟩ := hp
  rw [unionOf_pair] at hu
  exact assign_complete f U 0 0 s t hU ⟨X, Y, by simpa using hd, hu, by simpa using hX, by simpa using hY, h1, h2⟩

/-- When the first size is used up, the second one takes its place. -/
theorem nodeSplit_shift {U tB loB b : Nat} {h : Grp} (h0 : h.c = 0) (hs : NodeSplit N w U [h, second tB loB b]) :
    NodeSplit N w U [⟨tB, b, loB, loB, []⟩, second tB loB 0] := by
  obtain ⟨cs, ⟨P, Q, rfl, hlen, _, Q', R, rfl, hQ, hQ', hR⟩, hp⟩ := hs
  have hP : P = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hR' : R = [] := hR
  subst hP; subst hR'
  refine ⟨Q', ⟨Q', [], by simp, hQ, fun S hS => ?_, [], [], rfl, rfl, by simp, rfl⟩, by simpa using hp⟩
  obtain ⟨a, b, c, _⟩ := hQ' S hS
  exact ⟨a, b, c, Or.inr c⟩

/-- **Completeness of the search for small remainders.** -/
theorem small_split {tB loB : Nat} (htB : 0 < tB) : ∀ (f U : Nat) (h : Grp) (b : Nat), Below N U → h.WF N w →
    NodeSplit N w U [h, second tB loB b] → small N w sel tB loB f U h b = true := by
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro U h b hU hw hs
    have hs0 := hs
    obtain ⟨cs, ⟨P, Q, rfl, hPlen, hP, Q', R, rfl, hQlen, hQ, hR⟩, hp⟩ := hs
    have hR' : R = [] := hR
    subst hR'
    rw [List.append_nil] at hp
    have hQlen : Q'.length = b := hQlen
    simp only [small]
    by_cases h1 : h.c + b = 1
    · rw [ite_eq_left h1]
      by_cases hc : h.c = 1
      · obtain ⟨X, rfl⟩ := List.length_eq_one_iff.1 (hPlen.trans hc)
        have hQ0 : Q' = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hQ0
        obtain ⟨a, c, _⟩ := hP X (by simp)
        have hUX : U = X := by rw [← hp.2]; simp [unionOf]
        rw [hUX, a, sidonB_of_sidon c]; simp [hc]
      · obtain ⟨X, rfl⟩ := List.length_eq_one_iff.1 (hQlen.trans (by omega : b = 1))
        have hP0 : P = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hP0
        obtain ⟨a, c, _⟩ := hQ X (by simp)
        have hUX : U = X := by rw [← hp.2]; simp [unionOf]
        rw [hUX, a, sidonB_of_sidon c]; simp [hc, second]
    rw [ite_eq_right h1]
    by_cases h2 : h.c + b = 2
    · rw [ite_eq_left h2]
      by_cases hc0 : h.c = 0
      · obtain ⟨X, Y, rfl⟩ := length_eq_two' (hQlen.trans (by omega : b = 2))
        have hP0 : P = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hP0
        have hX := hQ X (by simp); have hY := hQ Y (by simp)
        rw [ite_eq_left hc0, ite_eq_right (by omega : ¬ b = 0)]
        exact assign_of_pair hU hp hX.2.1 hY.2.1 hX.1 hY.1
      · rw [ite_eq_right hc0]
        by_cases hb : b = 0
        · obtain ⟨X, Y, rfl⟩ := length_eq_two' (hPlen.trans (by omega : h.c = 2))
          have hQ0 : Q' = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hQ0
          have hX := hP X (by simp); have hY := hP Y (by simp)
          rw [ite_eq_left hb]
          exact assign_of_pair hU hp hX.2.1 hY.2.1 hX.1 hY.1
        · obtain ⟨X, rfl⟩ := List.length_eq_one_iff.1 (hPlen.trans (by omega : h.c = 1))
          obtain ⟨Y, rfl⟩ := List.length_eq_one_iff.1 (hQlen.trans (by omega : b = 1))
          have hX := hP X (by simp); have hY := hQ Y (by simp)
          rw [ite_eq_right hb]
          exact assign_of_pair hU hp hX.2.1 hY.2.1 hX.1 hY.1
    rw [ite_eq_right h2]
    by_cases hc0 : h.c = 0
    · rw [ite_eq_left hc0]
    rw [ite_eq_right hc0]
    -- three or more classes left, at least one of the first size
    have hcost := hp.wsum_eq (N := N) (w := w)
    rw [List.map_append, List.sum_append] at hcost
    have hQcost : b * loB ≤ (Q'.map (wsum N w)).sum := by
      have := sum_ge_mul (ys := Q'.map (wsum N w)) (a := loB) (fun y hy => by
        obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hy; exact (hQ S hS).2.2.1)
      rwa [List.length_map, hQlen] at this
    rw [ite_eq_right (by omega : ¬ wsum N w U < b * loB)]
    -- the child of a class `T` of the first size
    have child : ∀ T ∈ P, ∀ h' : Grp, h'.WF N w → h'.c = h.c - 1 → (∀ S ∈ P.erase T, h'.Adm N w S) →
        (if h'.c = 0 then small N w sel tB loB f (sdiff U T) ⟨tB, b, loB, loB, []⟩ 0
          else small N w sel tB loB f (sdiff U T) h' b) = true := by
      intro T hT h' hw' hc' hadm
      have hU' : Below N (sdiff U T) := hU.mono fun i hi => by
        rw [testBit_sdiff, Bool.and_eq_true] at hi; exact hi.1
      have hsplit : NodeSplit N w (sdiff U T) [h', second tB loB b] := by
        refine ⟨P.erase T ++ Q', ⟨P.erase T, Q', rfl, ?_, hadm, Q', [], by simp, hQlen, hQ, rfl⟩, ?_⟩
        · rw [List.length_erase_of_mem hT, hPlen, hc']
        · exact (hp.perm ((List.perm_cons_erase hT).append_right Q')).tail
      split
      · rename_i h0; exact ih _ _ _ hU' ⟨htB, by simp, by simp⟩ (nodeSplit_shift h0 hsplit)
      · exact ih _ _ _ hU' hw' hsplit
    rw [Bool.or_eq_true]
    by_cases hit : ∃ z ∈ P, z ∈ h.L.take (h.upto N w ((wsum N w U - b * loB) / h.c + 1))
    · left
      have hPd : IsPart (unionOf P) P := ⟨hp.1.sublist (List.sublist_append_left P Q'), rfl⟩
      refine tryEntries_complete (P := P)
        (isPart_nodup (N := N) hPd fun S hS => by rw [(hP S hS).1]; exact hw.1) _ h.L hw hP ?_ hit
      intro z L hz hwz hadm
      refine child z hz _ (hwz.mk' List.filter_sublist _ _) rfl fun S hS => ?_
      obtain ⟨a, b, c, d⟩ := hadm S hS
      refine ⟨a, b, c, d.imp_left fun h => List.mem_filter.2 ⟨h, disj_eq_true.2 ?_⟩⟩
      exact (List.pairwise_cons.1 (hPd.perm (List.perm_cons_erase hz)).1).1 S hS
    · right
      have hne : P ≠ [] := by rintro rfl; exact hc0 hPlen.symm
      obtain ⟨T, hT, hmin⟩ := exists_min (f := wsum N w) hne
      have hTx : wsum N w T ≤ (wsum N w U - b * loB) / h.c := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have := sum_ge_mul (ys := P.map (wsum N w)) (a := wsum N w T) (fun y hy => by
          obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hy; exact hmin S hS)
        rw [List.length_map, hPlen, Nat.mul_comm] at this; omega
      have hTa := hP T hT
      have hcap : h.cap ≤ wsum N w T := hTa.2.2.2.resolve_left fun hL =>
        hit ⟨T, hT, Grp.mem_take_upto hw hL (Nat.lt_succ_of_le hTx)⟩
      rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
      refine ⟨by omega, T, (mem_direct hU).2 ⟨hp.subset (List.mem_append_left _ hT), hTa.2.1, hTa.1, hcap, hTx⟩, ?_⟩
      refine child T hT { h with c := h.c - 1, lb := wsum N w T, cap := wsum N w T, L := [] }
        ⟨hw.1, List.Pairwise.nil, fun S hS => by simp at hS⟩ rfl fun S hS => ?_
      have hSP := List.mem_of_mem_erase hS
      exact ⟨(hP S hSP).1, (hP S hSP).2.1, hmin S hSP, Or.inr (hmin S hSP)⟩

theorem small_complete {tB loB : Nat} (htB : 0 < tB) {f U : Nat} {h : Grp} {b : Nat} (hU : Below N U) (hw : h.WF N w)
    (hf : small N w sel tB loB f U h b = false) : ¬ NodeSplit N w U [h, second tB loB b] := fun hs => by
  rw [small_split htB f U h b hU hw hs] at hf; exact absurd hf (by decide)

/-! ## The cost rule with small remainders -/

variable (N w sel) in
/-- `small` as the procedure for the nodes handed over by the cost rule for two sizes. Every class of the second size
costs at least as much as the first entry of its list. -/
def smallGen (fuel U : Nat) (gs : List Grp) : Bool :=
  match gs with
  | [g, h] => if U < 2 ^ N then small N w sel h.t (h.low N w 0) fuel U g h.c else true
  | _ => true

theorem smallGen_complete {fuel U : Nat} {gs : List Grp} (hw : ∀ g ∈ gs, g.WF N w)
    (h : smallGen N w sel fuel U gs = false) : ¬ NodeSplit N w U gs := by
  unfold smallGen at h
  split at h
  · rename_i g k
    split at h
    · rename_i hU
      have hwk := hw k (by simp)
      have hB : Below N U := fun i hi => by
        rcases Nat.lt_or_ge i N with hiN | hiN
        · exact hiN
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hU (Nat.pow_le_pow_right (by decide) hiN))] at hi
          exact absurd hi (by decide)
      rintro ⟨cs, ⟨P, Q, rfl, hP, hPa, R, S, rfl, hR, hRa, hS⟩, hp⟩
      refine small_complete hwk.1 hB (hw g (by simp)) h
        ⟨P ++ (R ++ S), ⟨P, _, rfl, hP, hPa, R, S, rfl, hR, fun X hX => ?_, hS⟩, hp⟩
      have := (hRa X hX).skip (i := 0) hwk (by simp)
      exact ⟨this.1, this.2.1, this.2.2.1, Or.inr (Nat.zero_le _)⟩
    · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- **The cost rule for two sizes, free limits, direct search for the nodes handed over.** If the search answers `false`,
then `U` is not a disjoint union of `a` Sidon sets of size `tA` and `b` Sidon sets of size `tB`. The lists `A` and `B` hold
all Sidon subsets of `U` of these sizes of cost less than `capA` and `capB`, sorted by cost. Nothing is assumed about the
functions `pick`, which chooses the limits and may hand over any node, and `sel`, which orders the search by points. -/
theorem cost_rule_small {pick : Nat → List Grp → List Nat} {f fuel U tA tB a b capA capB : Nat} {A B : List Nat}
    (hA : Grp.WF N w ⟨tA, a, 0, capA, A⟩) (hB : Grp.WF N w ⟨tB, b, 0, capB, B⟩)
    (cA : Grp.Complete N w ⟨tA, a, 0, capA, A⟩ U) (cB : Grp.Complete N w ⟨tB, b, 0, capB, B⟩ U)
    (h : search N w (smallGen N w sel f) pick fuel U [⟨tA, a, 0, capA, A⟩, ⟨tB, b, 0, capB, B⟩] = false) :
    ¬ SplitsN N U (List.replicate a tA ++ List.replicate b tB) := by
  have := cost_rule (fun U gs hw h => smallGen_complete hw h) (by simpa using ⟨hA, hB⟩) (by simpa using ⟨cA, cB⟩) h
  simpa [sizes] using this

end Stats.SidonRamsey
