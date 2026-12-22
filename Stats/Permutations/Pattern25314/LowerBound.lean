module

public import Stats.Permutations.Pattern25314.Defs

/-!
# Bounded-Slot Insertion Encoding & Kernel-Checked Collatz–Wielandt Engine for `Av(25314)`

This module formalizes in pure Lean 4 core (`Init`/`Std` only, zero Mathlib) a general,
kernel-verifiable lower-bound framework for the open simple length-5 pattern `25314`
(`OEIS A256195`):

1. **Concrete Slotted Execution (`evalSlots`, `weaveBlocks`, `applyBlocks`)**:
   Inserting `0, 1, ..., n - 1` into `m ∈ {1, ..., K}` active open slots via operations
   `Op ∈ {F, L, R, M}` produces permutations `p ∈ IsPerm n` **injectively** (`evalSlots_inj`).
2. **Exact Raw Insertion-Encoding Automaton (`RawState25314`, `rawStep`)**:
   Tracks `(m, r1, md2, md1)` and rejects slot `s` whenever `∃ a < s, md1[a] ≤ s`.
   We prove the simulation invariant `Simulates blocks st` across every valid step and
   prove that every completed trace avoids `25314` (`Avoids25314 p`).
3. **Always-Completable Suffix (`closeAllMoves`)**:
   From any valid state with `1 ≤ m ≤ K`, repeating `(0, Op.F)` `m` times (`s = 0` is never
   blocked by `∃ a < 0, ...`) completes a valid `25314`-avoiding permutation in `m` steps.
4. **Witnessed Collatz–Wielandt Certificate Checker (`IE25314Cert`, `ie25314Cert_sound`)**:
   Verifies `q * (A v)_u ≥ p * v_u` in `O(edges)` kernel steps (via witnessed target indices,
   zero state-table search), establishing for every rational `num / den < p / q`:
   `∃ N, ∀ n ≥ N, num ^ n ≤ den ^ n * countAv25314 n`.
-/

@[expose] public section

namespace Stats.Permutations

/-! ### 1. Insertion Operations, Concrete Slot Evaluation, and Global Injectivity -/

/-- The four slot-insertion operations of the Insertion Encoding (Albert–Linton–Ruškuc 2005). -/
inductive Op where
  | F : Op  -- fill/close slot: `[t]`
  | L : Op  -- insert at left of slot: `t :: S`
  | R : Op  -- insert at right of slot: `S ++ [t]`
  | M : Op  -- split slot in middle: `S_1 ++ [t] ++ S_2`
  deriving DecidableEq, Repr

/-- A single insertion move `(slotIdx, op)`. -/
abbrev Move25314 := Nat × Op

/-- Next slot count after applying `op` to one of `m` open slots (`m ≥ 1`, non-terminal). -/
def nextSlotCount (m : Nat) : Op → Option Nat
  | Op.F => if 2 ≤ m then some (m - 1) else none
  | Op.L => some m
  | Op.R => some m
  | Op.M => some (m + 1)

/-- Apply `(s, op)` with value `t` to the `m'` non-empty slot lists returned by the suffix trace. -/
def applyOpSlots (t : Nat) : Nat → Op → List (List Nat) → Option (List (List Nat))
  | 0, Op.F, ss => some ([t] :: ss)
  | 0, Op.L, s0 :: ss => some ((t :: s0) :: ss)
  | 0, Op.L, [] => none
  | 0, Op.R, s0 :: ss => some ((s0 ++ [t]) :: ss)
  | 0, Op.R, [] => none
  | 0, Op.M, s0 :: s1 :: ss => some ((s0 ++ [t] ++ s1) :: ss)
  | 0, Op.M, _ => none
  | s + 1, op, u :: ss =>
    match applyOpSlots t s op ss with
    | none => none
    | some ss' => some (u :: ss')
  | _ + 1, _, [] => none

/-- Compositional concrete semantics: evaluate a non-empty suffix of moves starting at value `t`
with `m` open slots, returning the `m` non-empty slot expansions `[S_0, ..., S_{m-1}]`. -/
def evalSlots : Nat → Nat → List Move25314 → Option (List (List Nat))
  | _, _, [] => none
  | t, 1, [(0, Op.F)] => some [[t]]
  | _, _, [_] => none
  | t, m, (s, op) :: mv :: rest =>
    if s < m then
      match nextSlotCount m op with
      | none => none
      | some m' =>
        match evalSlots (t + 1) m' (mv :: rest) with
        | none => none
        | some ss' => applyOpSlots t s op ss'
    else none

private theorem applyOpSlots_core :
    ∀ (t s : Nat) (op : Op) (ss' ss : List (List Nat)),
      (∀ u ∈ ss', u ≠ []) →
      ss'.flatten.Nodup →
      t ∉ ss'.flatten →
      applyOpSlots t s op ss' = some ss →
      (op = Op.F → ss.length = ss'.length + 1) ∧
      ((op = Op.L ∨ op = Op.R) → ss.length = ss'.length) ∧
      (op = Op.M → ss.length + 1 = ss'.length) ∧
      (∀ u ∈ ss, u ≠ []) ∧
      ss.flatten.Nodup ∧
      ss.flatten.length = ss'.flatten.length + 1 ∧
      (∀ z, z ∈ ss.flatten ↔ z = t ∨ z ∈ ss'.flatten) ∧
      t ∈ ss.getD s []
  | t, 0, op, ss', ss, hne', hnd', ht_not, happ => by
    cases op with
    | F =>
      simp only [applyOpSlots, Option.some.injEq] at happ; subst happ
      refine ⟨(fun _ => by simp), (fun h => by rcases h with h | h <;> nomatch h),
        (fun h => nomatch h), ?_, ?_, by simp, ?_, by simp⟩
      · intro u hu; rw [List.mem_cons] at hu; exact hu.elim (by rintro rfl; simp) (hne' u)
      · rw [List.flatten_cons, List.singleton_append, List.nodup_cons]
        exact ⟨ht_not, hnd'⟩
      · intro z; rw [List.flatten_cons, List.singleton_append, List.mem_cons]
    | L =>
      cases ss' with
      | nil => simp [applyOpSlots] at happ
      | cons s0 rest =>
        simp only [applyOpSlots, Option.some.injEq] at happ; subst happ
        rw [List.flatten_cons] at hnd' ht_not
        refine ⟨(fun h => nomatch h), (fun _ => by simp), (fun h => nomatch h), ?_, ?_,
          by simp [List.flatten_cons], ?_, by simp⟩
        · intro u hu; rw [List.mem_cons] at hu
          exact hu.elim (by rintro rfl; simp) (fun h => hne' u (List.mem_cons_of_mem s0 h))
        · rw [List.flatten_cons, List.cons_append, List.nodup_cons]
          exact ⟨ht_not, hnd'⟩
        · intro z; rw [List.flatten_cons, List.flatten_cons, List.cons_append, List.mem_cons]
    | R =>
      cases ss' with
      | nil => simp [applyOpSlots] at happ
      | cons s0 rest =>
        simp only [applyOpSlots, Option.some.injEq] at happ; subst happ
        have hnd_sp := List.nodup_append.mp (by rwa [List.flatten_cons] at hnd')
        rw [List.flatten_cons, List.mem_append] at ht_not
        refine ⟨(fun h => nomatch h), (fun _ => by simp), (fun h => nomatch h), ?_, ?_,
          by simp [List.flatten_cons]; omega, ?_, by simp⟩
        · intro u hu; rw [List.mem_cons] at hu
          exact hu.elim (by rintro rfl; simp) (fun h => hne' u (List.mem_cons_of_mem s0 h))
        · rw [List.flatten_cons, List.append_assoc, List.singleton_append, List.nodup_append]
          refine ⟨hnd_sp.1, List.nodup_cons.mpr ⟨fun h => ht_not (Or.inr h), hnd_sp.2.1⟩, ?_⟩
          intro x hx y hy heq; subst heq; rw [List.mem_cons] at hy
          exact hy.elim (fun e => by subst e; exact ht_not (Or.inl hx)) (fun hy' => hnd_sp.2.2 x hx x hy' rfl)
        · intro z
          rw [List.flatten_cons, List.flatten_cons, List.mem_append, List.mem_append, List.mem_singleton, List.mem_append]
          exact ⟨by rintro ((h0 | rfl) | hr); exact Or.inr (Or.inl h0); exact Or.inl rfl; exact Or.inr (Or.inr hr),
                 by rintro (rfl | h0 | hr); exact Or.inl (Or.inr rfl); exact Or.inl (Or.inl h0); exact Or.inr hr⟩
    | M =>
      cases ss' with
      | nil => simp [applyOpSlots] at happ
      | cons s0 rest0 =>
        cases rest0 with
        | nil => simp [applyOpSlots] at happ
        | cons s1 rest =>
          simp only [applyOpSlots, Option.some.injEq] at happ; subst happ
          have hf0 : (s0 :: s1 :: rest).flatten = s0 ++ (s1 ++ rest.flatten) := by simp [List.flatten_cons]
          have hnd1 := List.nodup_append.mp (by rwa [hf0] at hnd')
          rw [hf0, List.mem_append, List.mem_append] at ht_not
          have hf1 : ((s0 ++ [t] ++ s1) :: rest).flatten = s0 ++ (t :: (s1 ++ rest.flatten)) := by
            simp [List.flatten_cons, List.append_assoc]
          refine ⟨(fun h => nomatch h), (fun h => by rcases h with h | h <;> nomatch h),
            (fun _ => by simp), ?_, ?_, by rw [hf0, hf1]; simp; omega, ?_, by simp⟩
          · intro u hu; rw [List.mem_cons] at hu
            exact hu.elim (by rintro rfl; simp)
              (fun h => hne' u (List.mem_cons_of_mem s0 (List.mem_cons_of_mem s1 h)))
          · rw [hf1, List.nodup_append]
            refine ⟨hnd1.1, List.nodup_cons.mpr ⟨fun h => ?_, hnd1.2.1⟩, ?_⟩
            · rw [List.mem_append] at h
              exact h.elim (fun h1 => ht_not (Or.inr (Or.inl h1))) (fun hr => ht_not (Or.inr (Or.inr hr)))
            · intro x hx y hy heq; subst heq; rw [List.mem_cons] at hy
              exact hy.elim (fun e => by subst e; exact ht_not (Or.inl hx)) (fun hy' => hnd1.2.2 x hx x hy' rfl)
          · intro z
            rw [hf0, hf1, List.mem_append, List.mem_cons, List.mem_append, List.mem_append, List.mem_append]
            exact ⟨by rintro (h0 | rfl | h1 | hr)
                      · exact Or.inr (Or.inl h0)
                      · exact Or.inl rfl
                      · exact Or.inr (Or.inr (Or.inl h1))
                      · exact Or.inr (Or.inr (Or.inr hr)),
                   by rintro (rfl | h0 | h1 | hr)
                      · exact Or.inr (Or.inl rfl)
                      · exact Or.inl h0
                      · exact Or.inr (Or.inr (Or.inl h1))
                      · exact Or.inr (Or.inr (Or.inr hr))⟩
  | t, s + 1, op, [], _, _, _, _, happ => by simp [applyOpSlots] at happ
  | t, s + 1, op, u :: rest, ss, hne', hnd', ht_not, happ => by
    simp only [applyOpSlots] at happ
    cases hsub : applyOpSlots t s op rest with
    | none => rw [hsub] at happ; simp at happ
    | some rest_out =>
      rw [hsub, Option.some.injEq] at happ; subst happ
      have hnd_sp := List.nodup_append.mp (by rwa [List.flatten_cons] at hnd')
      rw [List.flatten_cons, List.mem_append] at ht_not
      obtain ⟨hf, hlr, hm, hne_r, hnd_r, hlen_r, hmem_r, htin_r⟩ :=
        applyOpSlots_core t s op rest rest_out
          (fun w hw => hne' w (List.mem_cons_of_mem u hw))
          hnd_sp.2.1 (fun h => ht_not (Or.inr h)) hsub
      refine ⟨(fun e => by simp [hf e]), (fun e => by simp [hlr e]),
        (fun e => by have := hm e; simp; omega), ?_, ?_,
        by simp [List.flatten_cons, hlen_r]; omega, ?_, by simpa using htin_r⟩
      · intro w hw; rw [List.mem_cons] at hw
        exact hw.elim (fun e => e ▸ hne' u List.mem_cons_self) (hne_r w)
      · rw [List.flatten_cons, List.nodup_append]
        refine ⟨hnd_sp.1, hnd_r, ?_⟩
        intro x hx y hy heq; subst heq
        rcases (hmem_r x).mp hy with rfl | hxr
        · exact ht_not (Or.inl hx)
        · exact hnd_sp.2.2 x hx x hxr rfl
      · intro z
        rw [List.flatten_cons, List.flatten_cons, List.mem_append, List.mem_append, hmem_r]
        exact ⟨by rintro (hzu | rfl | hzr)
                  · exact Or.inr (Or.inl hzu)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr hzr),
               by rintro (rfl | hzu | hzr)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl hzu
                  · exact Or.inr (Or.inr hzr)⟩

theorem evalSlots_spec :
    ∀ (moves : List Move25314) (t m : Nat) (ss : List (List Nat)),
      evalSlots t m moves = some ss →
      1 ≤ m ∧
      ss.length = m ∧
      (∀ u ∈ ss, u ≠ []) ∧
      ss.flatten.length = moves.length ∧
      ss.flatten.Nodup ∧
      (∀ z, z ∈ ss.flatten ↔ t ≤ z ∧ z < t + moves.length)
  | [], _, _, _, h => by simp [evalSlots] at h
  | [mv], t, m, ss, h => by
    cases m with
    | zero => simp [evalSlots] at h
    | succ m0 =>
      cases m0 with
      | succ _ => simp [evalSlots] at h
      | zero =>
        rcases mv with ⟨s, op⟩
        cases s with
        | succ _ => simp [evalSlots] at h
        | zero =>
          cases op <;> simp [evalSlots] at h
          subst h
          refine ⟨by omega, rfl, ?_, rfl, by simp, ?_⟩
          · intro u hu; simp at hu; subst hu; simp
          · intro z; simp; omega
  | (s, op) :: mv :: rest, t, m, ss, h => by
    simp only [evalSlots] at h
    split at h
    · next hsm =>
      cases hnext : nextSlotCount m op with
      | none => rw [hnext] at h; simp at h
      | some m' =>
        rw [hnext] at h
        change (match evalSlots (t + 1) m' (mv :: rest) with
          | none => none | some ss' => applyOpSlots t s op ss') = some ss at h
        cases hev : evalSlots (t + 1) m' (mv :: rest) with
        | none => rw [hev] at h; simp at h
        | some ss' =>
          rw [hev] at h
          obtain ⟨_, hlen', hne', hflen', hnd', hmem'⟩ :=
            evalSlots_spec (mv :: rest) (t + 1) m' ss' hev
          have ht_not : t ∉ ss'.flatten := fun ht => by have := (hmem' t).mp ht; omega
          obtain ⟨hf, hlr, hM, hne, hnd, hflen, hmem, _⟩ :=
            applyOpSlots_core t s op ss' ss hne' hnd' ht_not h
          have hslen : ss.length = m := by
            cases op with
            | F =>
              simp only [nextSlotCount] at hnext
              split at hnext <;> simp at hnext
              have := hf rfl; omega
            | L => simp only [nextSlotCount, Option.some.injEq] at hnext; have := hlr (Or.inl rfl); omega
            | R => simp only [nextSlotCount, Option.some.injEq] at hnext; have := hlr (Or.inr rfl); omega
            | M => simp only [nextSlotCount, Option.some.injEq] at hnext; have := hM rfl; omega
          refine ⟨by omega, hslen, hne, by simp [hflen, hflen'], hnd, ?_⟩
          intro z
          rw [hmem, hmem']
          simp only [List.length_cons] at hflen' ⊢
          constructor
          · rintro (rfl | hz) <;> omega
          · intro hz
            by_cases hzt : z = t
            · exact Or.inl hzt
            · exact Or.inr (by omega)
    · simp at h

private theorem split_at_notin {t : Nat} :
    ∀ {a1 b1 a2 b2 : List Nat},
      t ∉ a1 → t ∉ a2 → a1 ++ (t :: b1) = a2 ++ (t :: b2) → a1 = a2 ∧ b1 = b2
  | [], b1, [], b2, _, _, h => by
    simp only [List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.2⟩
  | [], _, y :: ys, _, _, ha2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) ha2
  | x :: xs, _, [], _, ha1, _, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact absurd (h.1.symm ▸ List.mem_cons_self) ha1
  | x :: xs, b1, y :: ys, b2, ha1, ha2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, hrest⟩ := h
    obtain ⟨e1, e2⟩ := split_at_notin
      (fun hx => ha1 (List.mem_cons_of_mem x hx))
      (fun hy => ha2 (List.mem_cons_of_mem x hy)) hrest
    exact ⟨by rw [e1], e2⟩

private theorem mem_head_of_applyOpSlots_zero {t : Nat} {op : Op} {ss' ss : List (List Nat)}
    (h : applyOpSlots t 0 op ss' = some ss) :
    ∃ hd tl, ss = hd :: tl ∧ t ∈ hd := by
  cases op with
  | F => simp [applyOpSlots] at h; subst h; exact ⟨[t], ss', rfl, by simp⟩
  | L =>
    cases ss' with
    | nil => simp [applyOpSlots] at h
    | cons s0 r => simp [applyOpSlots] at h; subst h; exact ⟨t :: s0, r, rfl, by simp⟩
  | R =>
    cases ss' with
    | nil => simp [applyOpSlots] at h
    | cons s0 r => simp [applyOpSlots] at h; subst h; exact ⟨s0 ++ [t], r, rfl, by simp⟩
  | M =>
    cases ss' with
    | nil => simp [applyOpSlots] at h
    | cons s0 r0 =>
      cases r0 with
      | nil => simp [applyOpSlots] at h
      | cons s1 r =>
        simp only [applyOpSlots, Option.some.injEq] at h
        subst h
        exact ⟨s0 ++ [t] ++ s1, r, rfl, by simp⟩

private theorem applyOpSlots_inj :
    ∀ {t s1 s2 : Nat} {op1 op2 : Op} {ss1 ss2 ss : List (List Nat)},
      (∀ u ∈ ss1, u ≠ []) →
      (∀ z ∈ ss1.flatten, t < z) →
      (∀ u ∈ ss2, u ≠ []) →
      (∀ z ∈ ss2.flatten, t < z) →
      applyOpSlots t s1 op1 ss1 = some ss →
      applyOpSlots t s2 op2 ss2 = some ss →
      s1 = s2 ∧ op1 = op2 ∧ ss1 = ss2
  | t, 0, s2 + 1, op1, op2, ss1, ss2, ss, _, _, _, hgt2, h1, h2 => by
    cases ss2 with
    | nil => simp [applyOpSlots] at h2
    | cons u2 r2 =>
      simp only [applyOpSlots] at h2
      cases hs2 : applyOpSlots t s2 op2 r2 with
      | none => rw [hs2] at h2; simp at h2
      | some out2 =>
        rw [hs2, Option.some.injEq] at h2; subst h2
        obtain ⟨hd, tl, heq, htin⟩ := mem_head_of_applyOpSlots_zero h1
        injection heq with ehd _; subst ehd
        have hgt := hgt2 t (by rw [List.flatten_cons, List.mem_append]; exact Or.inl htin)
        omega
  | t, s1 + 1, 0, op1, op2, ss1, ss2, ss, _, hgt1, _, _, h1, h2 => by
    cases ss1 with
    | nil => simp [applyOpSlots] at h1
    | cons u1 r1 =>
      simp only [applyOpSlots] at h1
      cases hs1 : applyOpSlots t s1 op1 r1 with
      | none => rw [hs1] at h1; simp at h1
      | some out1 =>
        rw [hs1, Option.some.injEq] at h1; subst h1
        obtain ⟨hd, tl, heq, htin⟩ := mem_head_of_applyOpSlots_zero h2
        injection heq with ehd _; subst ehd
        have hgt := hgt1 t (by rw [List.flatten_cons, List.mem_append]; exact Or.inl htin)
        omega
  | t, s1 + 1, s2 + 1, op1, op2, ss1, ss2, ss, hne1, hgt1, hne2, hgt2, h1, h2 => by
    cases ss1 with
    | nil => simp [applyOpSlots] at h1
    | cons u1 r1 =>
      cases ss2 with
      | nil => simp [applyOpSlots] at h2
      | cons u2 r2 =>
        simp only [applyOpSlots] at h1 h2
        cases hs1 : applyOpSlots t s1 op1 r1 with
        | none => rw [hs1] at h1; simp at h1
        | some out1 =>
          rw [hs1, Option.some.injEq] at h1
          cases hs2 : applyOpSlots t s2 op2 r2 with
          | none => rw [hs2] at h2; simp at h2
          | some out2 =>
            rw [hs2, Option.some.injEq] at h2
            have heq := h1.trans h2.symm
            injection heq with eu eout
            subst eu eout
            obtain ⟨es, eop, er⟩ := applyOpSlots_inj
              (fun u hu => hne1 u (List.mem_cons_of_mem u1 hu))
              (fun z hz => hgt1 z (by rw [List.flatten_cons, List.mem_append]; exact Or.inr hz))
              (fun u hu => hne2 u (List.mem_cons_of_mem u1 hu))
              (fun z hz => hgt2 z (by rw [List.flatten_cons, List.mem_append]; exact Or.inr hz))
              hs1 hs2
            exact ⟨by omega, eop, by rw [er]⟩
  | t, 0, 0, op1, op2, ss1, ss2, ss, hne1, hgt1, hne2, hgt2, h1, h2 => by
    -- Extract the canonical decomposition `hd = left ++ (t :: right)` for each `op`!
    have decomp : ∀ (op : Op) (ss' : List (List Nat)),
        (∀ u ∈ ss', u ≠ []) → (∀ z ∈ ss'.flatten, t < z) →
        applyOpSlots t 0 op ss' = some ss →
        ∃ left right tl, ss = (left ++ (t :: right)) :: tl ∧ t ∉ left ∧
          ((op = Op.F ∧ left = [] ∧ right = [] ∧ ss' = tl) ∨
           (op = Op.L ∧ left = [] ∧ right ≠ [] ∧ ss' = right :: tl) ∨
           (op = Op.R ∧ left ≠ [] ∧ right = [] ∧ ss' = left :: tl) ∨
           (op = Op.M ∧ left ≠ [] ∧ right ≠ [] ∧ ss' = left :: right :: tl)) := by
      intro op ss' hne hgt happ
      cases op with
      | F =>
        simp [applyOpSlots] at happ; subst happ
        exact ⟨[], [], ss', rfl, by simp, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      | L =>
        cases ss' with
        | nil => simp [applyOpSlots] at happ
        | cons s0 r =>
          simp [applyOpSlots] at happ; subst happ
          exact ⟨[], s0, r, rfl, by simp,
            Or.inr (Or.inl ⟨rfl, rfl, hne s0 List.mem_cons_self, rfl⟩)⟩
      | R =>
        cases ss' with
        | nil => simp [applyOpSlots] at happ
        | cons s0 r =>
          simp [applyOpSlots] at happ; subst happ
          have ht_not : t ∉ s0 := fun ht => by
            have := hgt t (by rw [List.flatten_cons, List.mem_append]; exact Or.inl ht); omega
          exact ⟨s0, [], r, rfl, ht_not,
            Or.inr (Or.inr (Or.inl ⟨rfl, hne s0 List.mem_cons_self, rfl, rfl⟩))⟩
      | M =>
        cases ss' with
        | nil => simp [applyOpSlots] at happ
        | cons s0 r0 =>
          cases r0 with
          | nil => simp [applyOpSlots] at happ
          | cons s1 r =>
            simp [applyOpSlots] at happ; subst happ
            have ht_not : t ∉ s0 := fun ht => by
              have := hgt t (by rw [List.flatten_cons, List.mem_append]; exact Or.inl ht); omega
            exact ⟨s0, s1, r, rfl, ht_not,
              Or.inr (Or.inr (Or.inr ⟨rfl, hne s0 List.mem_cons_self,
                hne s1 (List.mem_cons_of_mem s0 List.mem_cons_self), rfl⟩))⟩
    obtain ⟨l1, r1, tl1, e1, hnot1, hcases1⟩ := decomp op1 ss1 hne1 hgt1 h1
    obtain ⟨l2, r2, tl2, e2, hnot2, hcases2⟩ := decomp op2 ss2 hne2 hgt2 h2
    have econs := e1.symm.trans e2
    injection econs with ehd etl
    subst etl
    obtain ⟨el, er⟩ := split_at_notin hnot1 hnot2 ehd
    subst el er
    refine ⟨rfl, ?_⟩
    rcases hcases1 with ⟨rfl, hl0, hr0, rfl⟩ | ⟨rfl, hl0, hr_ne, rfl⟩ |
                        ⟨rfl, hl_ne, hr0, rfl⟩ | ⟨rfl, hl_ne, hr_ne, rfl⟩ <;>
    rcases hcases2 with ⟨rfl, hl0', hr0', rfl⟩ | ⟨rfl, hl0', hr_ne', rfl⟩ |
                        ⟨rfl, hl_ne', hr0', rfl⟩ | ⟨rfl, hl_ne', hr_ne', rfl⟩ <;>
    first
    | exact ⟨rfl, rfl⟩
    | exact absurd hl0 hl_ne'
    | exact absurd hl0' hl_ne
    | exact absurd hr0 hr_ne'
    | exact absurd hr0' hr_ne

/-- **Global Injectivity of Slotted Insertion Encoding**: distinct move sequences starting at `(t, m)`
never evaluate to the same slot expansion `ss`. -/
theorem evalSlots_inj :
    ∀ {moves1 moves2 : List Move25314} {t m : Nat} {ss : List (List Nat)},
      evalSlots t m moves1 = some ss →
      evalSlots t m moves2 = some ss →
      moves1 = moves2
  | [], _, _, _, _, h1, _ => by simp [evalSlots] at h1
  | [mv1], moves2, t, m, ss, h1, h2 => by
    obtain ⟨_, _, _, hfl1, _, _⟩ := evalSlots_spec [mv1] t m ss h1
    obtain ⟨_, _, _, hfl2, _, _⟩ := evalSlots_spec moves2 t m ss h2
    have hlen2 : moves2.length = 1 := by rw [hfl1] at hfl2; simp at hfl2; omega
    cases moves2 with
    | nil => simp at hlen2
    | cons mv2 rest2 =>
      cases rest2 with
      | cons _ _ => simp at hlen2
      | nil =>
        cases m with
        | zero => simp [evalSlots] at h1
        | succ m0 =>
          cases m0 with
          | succ _ => simp [evalSlots] at h1
          | zero =>
            rcases mv1 with ⟨s1, op1⟩; rcases mv2 with ⟨s2, op2⟩
            cases s1 with
            | succ _ => simp [evalSlots] at h1
            | zero =>
              cases s2 with
              | succ _ => simp [evalSlots] at h2
              | zero =>
                cases op1 <;> simp [evalSlots] at h1
                cases op2 <;> simp [evalSlots] at h2
                rfl
  | (s1, op1) :: mv1 :: rest1, moves2, t, m, ss, h1, h2 => by
    obtain ⟨_, _, _, hfl1, _, _⟩ := evalSlots_spec ((s1, op1) :: mv1 :: rest1) t m ss h1
    obtain ⟨_, _, _, hfl2, _, _⟩ := evalSlots_spec moves2 t m ss h2
    have hlen2 : 2 ≤ moves2.length := by rw [hfl1] at hfl2; simp at hfl2; omega
    cases moves2 with
    | nil => simp at hlen2
    | cons mv_head rest_all =>
      cases rest_all with
      | nil => simp at hlen2
      | cons mv2 rest2 =>
        rcases mv_head with ⟨s2, op2⟩
        simp only [evalSlots] at h1 h2
        split at h1
        · next hs1 =>
          split at h2
          · next hs2 =>
            cases hn1 : nextSlotCount m op1 with
            | none => rw [hn1] at h1; simp at h1
            | some m1' =>
              rw [hn1] at h1
              cases hn2 : nextSlotCount m op2 with
              | none => rw [hn2] at h2; simp at h2
              | some m2' =>
                rw [hn2] at h2
                change (match evalSlots (t + 1) m1' (mv1 :: rest1) with
                  | none => none | some ss' => applyOpSlots t s1 op1 ss') = some ss at h1
                change (match evalSlots (t + 1) m2' (mv2 :: rest2) with
                  | none => none | some ss' => applyOpSlots t s2 op2 ss') = some ss at h2
                cases hev1 : evalSlots (t + 1) m1' (mv1 :: rest1) with
                | none => rw [hev1] at h1; simp at h1
                | some ss1' =>
                  rw [hev1] at h1
                  cases hev2 : evalSlots (t + 1) m2' (mv2 :: rest2) with
                  | none => rw [hev2] at h2; simp at h2
                  | some ss2' =>
                    rw [hev2] at h2
                    obtain ⟨_, _, hne1, _, _, hmem1⟩ := evalSlots_spec (mv1 :: rest1) (t + 1) m1' ss1' hev1
                    obtain ⟨_, _, hne2, _, _, hmem2⟩ := evalSlots_spec (mv2 :: rest2) (t + 1) m2' ss2' hev2
                    obtain ⟨es, eop, ess'⟩ := applyOpSlots_inj
                      hne1 (fun z hz => by have := (hmem1 z).mp hz; omega)
                      hne2 (fun z hz => by have := (hmem2 z).mp hz; omega)
                      h1 h2
                    subst es eop ess'
                    have em : m1' = m2' := by rw [hn1] at hn2; injection hn2
                    subst em
                    have erest := evalSlots_inj hev1 hev2
                    rw [erest]
          · simp at h2
        · simp at h1

/-! ### 2. Block Weaving (`weaveBlocks`, `applyBlocks`) and Order Characterization -/

/-- Interleave `m + 1` closed blocks `[B_0, ..., B_m]` with `m` open slot expansions `[S_0, ..., S_{m-1}]`. -/
def weaveBlocks : List (List Nat) → List (List Nat) → List Nat
  | [b0], [] => b0
  | b :: bs, s :: ss => b ++ s ++ weaveBlocks bs ss
  | _, _ => []

/-- Update `m + 1` closed blocks `[B_0, ..., B_m]` when value `t` is inserted at slot `s` with `op`. -/
def applyBlocks (t : Nat) : Nat → Op → List (List Nat) → List (List Nat)
  | 0, Op.F, b0 :: b1 :: bs => (b0 ++ [t] ++ b1) :: bs
  | 0, Op.L, b0 :: bs => (b0 ++ [t]) :: bs
  | 0, Op.R, b0 :: b1 :: bs => b0 :: ([t] ++ b1) :: bs
  | 0, Op.M, b0 :: b1 :: bs => b0 :: [t] :: b1 :: bs
  | s + 1, op, b0 :: bs => b0 :: applyBlocks t s op bs
  | _, _, bs => bs

private theorem weaveBlocks_step :
    ∀ (t s : Nat) (op : Op) (blocks : List (List Nat)) (ss' ss : List (List Nat)),
      blocks.length = ss.length + 1 →
      s < ss.length →
      applyOpSlots t s op ss' = some ss →
      weaveBlocks blocks ss = weaveBlocks (applyBlocks t s op blocks) ss'
  | t, 0, op, blocks, ss', ss, hblen, hlt, happ => by
    cases op with
    | F =>
      simp only [applyOpSlots, Option.some.injEq] at happ; subst happ
      cases blocks with
      | nil => simp at hblen
      | cons b0 bs0 =>
        cases bs0 with
        | nil => simp at hblen
        | cons b1 bs =>
          cases ss' with
          | nil =>
            have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons, List.length_nil] at hblen; omega)
            subst hbs
            simp [weaveBlocks, applyBlocks, List.append_assoc]
          | cons s1 ss_tl =>
            simp [weaveBlocks, applyBlocks, List.append_assoc]
    | L =>
      cases ss' with
      | nil => simp [applyOpSlots] at happ
      | cons s0 ss_tl =>
        simp only [applyOpSlots, Option.some.injEq] at happ; subst happ
        cases blocks with
        | nil => simp at hblen
        | cons b0 bs0 =>
          cases bs0 with
          | nil => simp at hblen
          | cons b1 bs =>
            simp [weaveBlocks, applyBlocks, List.append_assoc]
    | R =>
      cases ss' with
      | nil => simp [applyOpSlots] at happ
      | cons s0 ss_tl =>
        simp only [applyOpSlots, Option.some.injEq] at happ; subst happ
        cases blocks with
        | nil => simp at hblen
        | cons b0 bs0 =>
          cases bs0 with
          | nil => simp at hblen
          | cons b1 bs =>
            cases ss_tl with
            | nil =>
              have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons, List.length_nil] at hblen; omega)
              subst hbs
              simp [weaveBlocks, applyBlocks, List.append_assoc]
            | cons s1 ss_tl' =>
              simp [weaveBlocks, applyBlocks, List.append_assoc]
    | M =>
      cases ss' with
      | nil => simp [applyOpSlots] at happ
      | cons s0 r0 =>
        cases r0 with
        | nil => simp [applyOpSlots] at happ
        | cons s1 ss_tl =>
          simp only [applyOpSlots, Option.some.injEq] at happ; subst happ
          cases blocks with
          | nil => simp at hblen
          | cons b0 bs0 =>
            cases bs0 with
            | nil => simp at hblen
            | cons b1 bs =>
              cases ss_tl with
              | nil =>
                have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons, List.length_nil] at hblen; omega)
                subst hbs
                simp [weaveBlocks, applyBlocks, List.append_assoc]
              | cons s2 ss_tl' =>
                simp [weaveBlocks, applyBlocks, List.append_assoc]
  | t, s + 1, op, blocks, ss', ss, hblen, hlt, happ => by
    cases ss' with
    | nil => simp [applyOpSlots] at happ
    | cons u rest' =>
      simp only [applyOpSlots] at happ
      cases hsub : applyOpSlots t s op rest' with
      | none => rw [hsub] at happ; simp at happ
      | some rest_out =>
        rw [hsub, Option.some.injEq] at happ; subst happ
        cases blocks with
        | nil => simp at hblen
        | cons b0 bs =>
          have ih := weaveBlocks_step t s op bs rest' rest_out
            (by simp at hblen ⊢; omega) (by simp at hlt; omega) hsub
          have hrest_ne : rest_out ≠ [] := by
            intro hnil; rw [hnil] at hlt; simp at hlt
          cases rest_out with
          | nil => exact absurd rfl hrest_ne
          | cons r0 rs_out =>
            cases hb_out : applyBlocks t s op bs with
            | nil =>
              -- `applyBlocks` preserves positive length on `bs` (since `bs.length ≥ 2`)
              have hbs_len : 2 ≤ bs.length := by simp at hblen; omega
              have hne_app : ∀ (s0 : Nat) (op0 : Op) (l : List (List Nat)),
                  2 ≤ l.length → applyBlocks t s0 op0 l ≠ [] := by
                intro s0
                induction s0 with
                | zero =>
                  intro op0 l hl
                  cases l with
                  | nil => simp at hl
                  | cons x xs =>
                    cases xs with
                    | nil => simp at hl
                    | cons y ys => cases op0 <;> simp [applyBlocks]
                | succ k _ =>
                  intro op0 l hl
                  cases l with
                  | nil => simp at hl
                  | cons x xs => simp [applyBlocks]
              exact absurd hb_out (hne_app s op bs hbs_len)
            | cons b1 bs_out =>
              -- Notice `weaveBlocks (b0 :: bs) (u :: r0 :: rs_out) = b0 ++ u ++ weaveBlocks bs (r0 :: rs_out)`
              -- requires `bs` to be `cons` (`hbs_len : 2 ≤ bs.length`), which is true!
              have hbs_cons : ∃ x y ys, bs = x :: y :: ys := by
                cases bs with
                | nil => simp at hblen
                | cons x xs =>
                  cases xs with
                  | nil => simp at hblen
                  | cons y ys => exact ⟨x, y, ys, rfl⟩
              obtain ⟨x, y, ys, hbs_eq⟩ := hbs_cons
              rw [hbs_eq] at ih hb_out ⊢
              dsimp only [applyBlocks]
              rw [hb_out]
              dsimp only [weaveBlocks] at ih ⊢
              rw [← hb_out, ih]

/-- `AppearsBefore x y l` holds when `[x, y]` occurs as a length-2 subsequence of `l`. -/
def AppearsBefore {α : Type} (x y : α) (l : List α) : Prop :=
  ∃ p1 p2 p3, l = p1 ++ [x] ++ p2 ++ [y] ++ p3

/-- `HasSubseq5 b e c a d l` holds when `[b, e, c, a, d]` occurs as a length-5 subsequence of `l`. -/
def HasSubseq5 {α : Type} (b e c a d : α) (l : List α) : Prop :=
  ∃ p1 p2 p3 p4 p5 p6,
    l = p1 ++ [b] ++ p2 ++ [e] ++ p3 ++ [c] ++ p4 ++ [a] ++ p5 ++ [d] ++ p6

private theorem split_getD :
    ∀ (l : List Nat) (i : Nat), i < l.length →
      ∃ pre suf, l = pre ++ [l.getD i 0] ++ suf ∧ pre.length = i
  | [], _, hi => absurd hi (by simp)
  | x :: xs, 0, _ => ⟨[], xs, rfl, rfl⟩
  | x :: xs, i + 1, hi => by
    obtain ⟨pre, suf, heq, hlen⟩ := split_getD xs i (by simp at hi; omega)
    refine ⟨x :: pre, suf, ?_, by simp [hlen]⟩
    simp only [List.getD_cons_succ, List.cons_append]
    exact congrArg (x :: ·) heq

private theorem hasSubseq5_of_indices {p : List Nat} {i1 i2 i3 i4 i5 : Nat}
    (h12 : i1 < i2) (h23 : i2 < i3) (h34 : i3 < i4) (h45 : i4 < i5) (h5 : i5 < p.length) :
    HasSubseq5 (p.getD i1 0) (p.getD i2 0) (p.getD i3 0) (p.getD i4 0) (p.getD i5 0) p := by
  obtain ⟨pre5, p6, heq5, hlen5⟩ := split_getD p i5 h5
  obtain ⟨pre4, p5, heq4, hlen4⟩ := split_getD pre5 i4 (by omega)
  obtain ⟨pre3, p4, heq3, hlen3⟩ := split_getD pre4 i3 (by omega)
  obtain ⟨pre2, p3, heq2, hlen2⟩ := split_getD pre3 i2 (by omega)
  obtain ⟨p1, p2, heq1, _⟩ := split_getD pre2 i1 (by omega)
  have g5 : ∀ j < i5, pre5.getD j 0 = p.getD j 0 := fun j hj => by
    have h := getD_append_left (l1 := pre5) (l2 := [p.getD i5 0] ++ p6) (i := j) (by omega)
    have he : p = pre5 ++ ([p.getD i5 0] ++ p6) := by simpa [List.append_assoc] using heq5
    rw [← he] at h; exact h.symm
  have g4 : ∀ j < i4, pre4.getD j 0 = p.getD j 0 := fun j hj => by
    have h := getD_append_left (l1 := pre4) (l2 := [pre5.getD i4 0] ++ p5) (i := j) (by omega)
    have he : pre5 = pre4 ++ ([pre5.getD i4 0] ++ p5) := by simpa [List.append_assoc] using heq4
    rw [← he] at h; exact h.symm.trans (g5 j (by omega))
  have g3 : ∀ j < i3, pre3.getD j 0 = p.getD j 0 := fun j hj => by
    have h := getD_append_left (l1 := pre3) (l2 := [pre4.getD i3 0] ++ p4) (i := j) (by omega)
    have he : pre4 = pre3 ++ ([pre4.getD i3 0] ++ p4) := by simpa [List.append_assoc] using heq3
    rw [← he] at h; exact h.symm.trans (g4 j (by omega))
  have g2 : ∀ j < i2, pre2.getD j 0 = p.getD j 0 := fun j hj => by
    have h := getD_append_left (l1 := pre2) (l2 := [pre3.getD i2 0] ++ p3) (i := j) (by omega)
    have he : pre3 = pre2 ++ ([pre3.getD i2 0] ++ p3) := by simpa [List.append_assoc] using heq2
    rw [← he] at h; exact h.symm.trans (g3 j (by omega))
  refine ⟨p1, p2, p3, p4, p5, p6, ?_⟩
  rw [g2 i1 h12] at heq1
  rw [g3 i2 h23, heq1] at heq2
  rw [g4 i3 h34, heq2] at heq3
  rw [g5 i4 h45, heq3] at heq4
  rw [heq4] at heq5
  simpa [List.append_assoc] using heq5

/-! ### 3. Raw Insertion-Encoding Automaton (`RawState25314`, `rawStep`) and Simulation Proof -/

/-- Sentinel value `99` representing `∞` in `md2` and `md1` arrays (matches C++ `INF = 99`). -/
def INF25314 : Nat := 99

/-- Raw state of the Insertion-Encoding pattern automaton `IE_K(25314)`. -/
structure RawState25314 where
  m   : Nat
  r1  : List Bool
  md2 : List Nat
  md1 : List Nat
  deriving DecidableEq, Repr

/-- Initial 1-slot state `s0 = (1, [false, false], [99, 99], [99])`. -/
def initRawState25314 : RawState25314 :=
  { m := 1, r1 := [false, false], md2 := [INF25314, INF25314], md1 := [INF25314] }

/-- Divider coordinate mapping `mapDiv op s d` on `0 .. m`. -/
def mapDiv25314 (op : Op) (s d : Nat) : Nat :=
  match op with
  | Op.F => if d ≤ s then d else d - 1
  | Op.L => d
  | Op.R => d
  | Op.M => if d ≤ s then d else d + 1

/-- Divider index `dv` where the newly inserted element lands. -/
def newDv25314 (op : Op) (s : Nat) : Nat :=
  match op with
  | Op.F => s
  | Op.L => s
  | Op.R => s + 1
  | Op.M => s + 1

/-- Source old-slot index `oa` for each new slot `na ∈ 0 .. m_new - 1`. -/
def slotSrc25314 (op : Op) (s na : Nat) : Nat :=
  match op with
  | Op.F => if na < s then na else na + 1
  | Op.L => na
  | Op.R => na
  | Op.M => if na ≤ s then na else na - 1

/-- Check whether slot `s` is blocked by the `25314` value-4 guard `∃ a < s, md1[a] ≤ s`. -/
def slotBlocked25314 (md1 : List Nat) (s : Nat) : Bool :=
  (List.range s).any fun a => decide (md1.getD a INF25314 ≤ s)

/-- Helper: functional point-update `l[idx] := min(l[idx], val)`. -/
def chminList (l : List Nat) (idx val : Nat) : List Nat :=
  l.set idx (Nat.min (l.getD idx INF25314) val)

/-- Phase 1 of `rawStep25314`: propagate `(r1, md2)` across `d ∈ 0 .. st.m`. -/
def propR1Md2 (op : Op) (s m_new : Nat) (st : RawState25314) : List Bool × List Nat :=
  (List.range (st.m + 1)).foldl
    (fun (acc : List Bool × List Nat) d =>
      let nd := mapDiv25314 op s d
      let r1' := if st.r1.getD d false then acc.1.set nd true else acc.1
      let od2 := st.md2.getD d INF25314
      let md2' :=
        if od2 < INF25314 then
          let nd2 := mapDiv25314 op s od2
          if nd2 < nd then chminList acc.2 nd nd2 else acc.2
        else acc.2
      (r1', md2'))
    (List.replicate (m_new + 1) false, List.replicate (m_new + 1) INF25314)

/-- Phase 2 of `rawStep25314`: propagate `md1` across `na ∈ 0 .. m_new - 1`. -/
def propMd1 (op : Op) (s m_new : Nat) (st : RawState25314) : List Nat :=
  (List.range m_new).foldl
    (fun acc na =>
      let oa := slotSrc25314 op s na
      let od1 := st.md1.getD oa INF25314
      if od1 < INF25314 then
        let nd1 := mapDiv25314 op s od1
        if na < nd1 then chminList acc na nd1 else acc
      else acc)
    (List.replicate m_new INF25314)

/-- Phase 3 of `rawStep25314`: update `(md2, md1)` with newly placed element at `dv = newDv25314 op s`. -/
def updateNew25314 (op : Op) (s : Nat) (st : RawState25314) (md2_p md1_p : List Nat) :
    List Nat × List Nat :=
  let dv := newDv25314 op s
  (List.range' (s + 1) (st.m - s)).foldl
    (fun (acc : List Nat × List Nat) od1 =>
      let nd1 := mapDiv25314 op s od1
      let od2 := st.md2.getD od1 INF25314
      let md1' :=
        if od2 < INF25314 then
          let nd2 := mapDiv25314 op s od2
          if nd2 < dv then
            (List.range' nd2 (dv - nd2)).foldl (fun a_acc na => chminList a_acc na nd1) acc.2
          else acc.2
        else acc.2
      let md2' :=
        if st.r1.getD od1 false && decide (dv < nd1) then
          chminList acc.1 nd1 dv
        else acc.1
      (md2', md1'))
    (md2_p, md1_p)

/-- Phase 4 of `rawStep25314`: boundary cleanup constructing the next `RawState25314`. -/
def buildRawNext25314 (op : Op) (s m_new : Nat) (st : RawState25314) : RawState25314 :=
  let dv := newDv25314 op s
  let p1 := propR1Md2 op s m_new st
  let r1_p := p1.1
  let md2_p := p1.2
  let md1_p := propMd1 op s m_new st
  let p3 := updateNew25314 op s st md2_p md1_p
  let md2_u := p3.1
  let md1_u := p3.2
  let r1_u := if 1 ≤ dv && dv + 1 ≤ m_new then r1_p.set dv true else r1_p
  let r1_f := (r1_u.set 0 false).set m_new false
  let md2_f := (List.range (m_new + 1)).map fun d =>
    if d == 0 || d == m_new then INF25314
    else
      let v := md2_u.getD d INF25314
      if v < d then v else INF25314
  let md1_f := (List.range m_new).map fun na =>
    let v := md1_u.getD na INF25314
    if na < v && v < m_new then v else INF25314
  { m := m_new, r1 := r1_f, md2 := md2_f, md1 := md1_f }

@[simp] theorem buildRawNext25314_m (op : Op) (s m_new : Nat) (st : RawState25314) :
    (buildRawNext25314 op s m_new st).m = m_new := rfl

/-- Result of a single `IE_K(25314)` transition: invalid (`none`), completed (`some none`),
or next open-slot state (`some (some st')`). -/
def rawStep25314 (K : Nat) (st : RawState25314) (mv : Move25314) :
    Option (Option RawState25314) :=
  let (s, op) := mv
  let m := st.m
  if ¬ (s < m) then none
  else if slotBlocked25314 st.md1 s then none
  else if op == Op.M && decide (K < m + 1) then none
  else if op == Op.F && decide (m == 1) then some none
  else
    match nextSlotCount m op with
    | none => none
    | some m_new => some (some (buildRawNext25314 op s m_new st))

/-- Execute a full move sequence `moves` in `IE_K(25314)` from `st`, returning `true` iff it
reaches `DONE` (`some none`) at the final step. -/
def rawAcceptsFrom (K : Nat) : RawState25314 → List Move25314 → Bool
  | _, [] => false
  | st, [mv] => rawStep25314 K st mv == some none
  | st, mv :: mv2 :: rest =>
    match rawStep25314 K st mv with
    | some (some st') => rawAcceptsFrom K st' (mv2 :: rest)
    | _ => false

/-- Soundness predicates connecting concrete placed blocks `blocks` (`blocks.length = st.m + 1`)
with abstract state `st : RawState25314` at time `t` (`m < INF25314`). -/
def InOrderAfter (a d1 u3 u1 : Nat) (blocks : List (List Nat)) : Prop :=
  ∃ d3, a < d3 ∧
    ((d3 < d1 ∧ u3 ∈ blocks.getD d3 [] ∧ u1 ∈ blocks.getD d1 []) ∨
     (d3 = d1 ∧ AppearsBefore u3 u1 (blocks.getD d1 [])))

def PairInBlocks (d2 d1 u2 u1 : Nat) (blocks : List (List Nat)) : Prop :=
  d2 < d1 ∧ u2 ∈ blocks.getD d2 [] ∧ u1 ∈ blocks.getD d1 []

def Simulates25314 (t : Nat) (blocks : List (List Nat)) (st : RawState25314) : Prop :=
  1 ≤ st.m ∧
  st.m + 1 < INF25314 ∧
  blocks.length = st.m + 1 ∧
  (∀ z ∈ blocks.flatten, z < t) ∧
  (∀ a < st.m, a < st.md1.getD a INF25314) ∧
  -- (I1) `r1` records every interior divider containing at least one placed element:
  (∀ d1 u1, 1 ≤ d1 → d1 < st.m → u1 ∈ blocks.getD d1 [] → st.r1.getD d1 false = true) ∧
  -- (I2) `md2[d1]` lower-bounds every placed `(u2 at d2, u1 at d1)` with `u1 < u2` and `d2 < d1 < m`:
  (∀ d2 d1 u1 u2, u1 < u2 → d2 < d1 → d1 < st.m →
    u2 ∈ blocks.getD d2 [] → u1 ∈ blocks.getD d1 [] →
    st.md2.getD d1 INF25314 ≤ d2) ∧
  -- (I3) `md1[a]` lower-bounds every placed `(u2 at d2 ≤ a, u3, u1 at d1 < m)` with `u1 < u2 < u3`:
  (∀ a d2 d1 u1 u2 u3, u1 < u2 → u2 < u3 → d2 ≤ a → a < st.m → d1 < st.m →
    u2 ∈ blocks.getD d2 [] → InOrderAfter a d1 u3 u1 blocks →
    st.md1.getD a INF25314 ≤ d1)

/-! ### Helper Lemmas on `set`, `chminList`, `foldl`, and `applyBlocks` -/

private theorem getD_set_eq {α : Type} : ∀ (l : List α) (i : Nat) (v d : α),
    i < l.length → (l.set i v).getD i d = v
  | [], _, _, _, hi => absurd hi (by simp)
  | _ :: _, 0, v, _, _ => rfl
  | _ :: xs, i + 1, v, d, hi => getD_set_eq xs i v d (by simp at hi; omega)

private theorem getD_set_ne {α : Type} : ∀ (l : List α) (i j : Nat) (v d : α),
    i ≠ j → (l.set i v).getD j d = l.getD j d
  | [], _, _, _, _, _ => rfl
  | _ :: _, 0, 0, _, _, hne => absurd rfl hne
  | _ :: _, 0, _ + 1, _, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _, _ => rfl
  | _ :: xs, i + 1, j + 1, v, d, hne => getD_set_ne xs i j v d (by omega)

private theorem chminList_length (l : List Nat) (idx val : Nat) :
    (chminList l idx val).length = l.length := by
  simp [chminList]

private theorem chminList_getD_le_orig (l : List Nat) (idx val j : Nat) :
    (chminList l idx val).getD j INF25314 ≤ l.getD j INF25314 := by
  unfold chminList
  by_cases hij : idx = j
  · subst hij
    by_cases hlt : idx < l.length
    · rw [getD_set_eq l idx _ INF25314 hlt]; exact Nat.min_le_left _ _
    · have hset_oob : ∀ (xs : List Nat) (k w : Nat), xs.length ≤ k → xs.set k w = xs := by
        intro xs; induction xs with
        | nil => intros; rfl
        | cons _ tl ih =>
          intro k w hk; cases k with
          | zero => simp at hk
          | succ k' => simp [ih k' w (by simp at hk; omega)]
      rw [hset_oob l idx _ (by omega)]; exact Nat.le_refl _
  · rw [getD_set_ne l idx j _ INF25314 hij]; exact Nat.le_refl _

private theorem chminList_getD_le_val {l : List Nat} {idx val : Nat} (hlt : idx < l.length) :
    (chminList l idx val).getD idx INF25314 ≤ val := by
  unfold chminList
  rw [getD_set_eq l idx _ INF25314 hlt]
  exact Nat.min_le_right _ _

private theorem getD_map_range (n : Nat) (f : Nat → Nat) (i d : Nat) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.range_eq_range']
  have aux : ∀ s m j, j < m → ((List.range' s m).map f).getD j d = f (s + j) := by
    intro s m
    induction m generalizing s with
    | zero => intro _ hj; omega
    | succ m' ih =>
      intro j hj
      cases j with
      | zero => simp [List.range'_succ]
      | succ j' =>
        simp only [List.range'_succ, List.map_cons, List.getD_cons_succ]
        rw [ih (s + 1) j' (by omega)]
        congr 1; omega
  simpa using aux 0 n i hi

private theorem nextSlotCount_spec {m m_new : Nat} {op : Op}
    (h : nextSlotCount m op = some m_new) :
    (op = Op.F ∧ 2 ≤ m ∧ m_new = m - 1) ∨
    (op = Op.L ∧ m_new = m) ∨
    (op = Op.R ∧ m_new = m) ∨
    (op = Op.M ∧ m_new = m + 1) := by
  cases op with
  | F =>
    simp only [nextSlotCount] at h
    split at h
    · next h2 => simp at h; exact Or.inl ⟨rfl, h2, h.symm⟩
    · simp at h
  | L => simp [nextSlotCount] at h; exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
  | R => simp [nextSlotCount] at h; exact Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))
  | M => simp [nextSlotCount] at h; exact Or.inr (Or.inr (Or.inr ⟨rfl, h.symm⟩))

private theorem nextSlotCount_F {m m_new : Nat} (h : nextSlotCount m Op.F = some m_new) :
    2 ≤ m ∧ m_new = m - 1 := by
  rcases nextSlotCount_spec h with ⟨_, h2, he⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
  · exact ⟨h2, he⟩
  · nomatch hc
  · nomatch hc
  · nomatch hc

private theorem foldl_mono_nat {α : Type} {B : α → Nat → Nat} (xs : List α) (step : List Nat → α → List Nat)
    (N : Nat)
    (hlen_pres : ∀ acc x, acc.length = N → (step acc x).length = N)
    (hdec : ∀ acc x j, acc.length = N → (step acc x).getD j INF25314 ≤ acc.getD j INF25314) :
    ∀ init, init.length = N →
      (xs.foldl step init).length = N ∧
      (∀ j, (xs.foldl step init).getD j INF25314 ≤ init.getD j INF25314) ∧
      (∀ x ∈ xs, ∀ j,
        (∀ acc, acc.length = N → (step acc x).getD j INF25314 ≤ B x j) →
        (xs.foldl step init).getD j INF25314 ≤ B x j) := by
  induction xs with
  | nil =>
    intro init hlen
    exact ⟨hlen, (fun _ => Nat.le_refl _), (fun _ hm => nomatch hm)⟩
  | cons x xs' ih =>
    intro init hlen
    have h1 := hlen_pres init x hlen
    obtain ⟨hl_f, hdec_f, hmem_f⟩ := ih (step init x) h1
    refine ⟨hl_f, (fun j => Nat.le_trans (hdec_f j) (hdec init x j hlen)), ?_⟩
    intro y hy j hB
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact Nat.le_trans (hdec_f j) (hB init hlen)
    · exact hmem_f y hy' j hB

private theorem foldl_r1_md2_spec (op : Op) (s m_new : Nat) (st : RawState25314)
    (hmap_lt : ∀ d ≤ st.m, mapDiv25314 op s d ≤ m_new) :
    let res := propR1Md2 op s m_new st
    res.1.length = m_new + 1 ∧
    res.2.length = m_new + 1 ∧
    (∀ d ≤ st.m, st.r1.getD d false = true → res.1.getD (mapDiv25314 op s d) false = true) ∧
    (∀ d ≤ st.m, st.md2.getD d INF25314 < INF25314 →
      mapDiv25314 op s (st.md2.getD d INF25314) < mapDiv25314 op s d →
      res.2.getD (mapDiv25314 op s d) INF25314 ≤ mapDiv25314 op s (st.md2.getD d INF25314)) := by
  let step := fun (acc : List Bool × List Nat) d =>
    let nd := mapDiv25314 op s d
    let r1' := if st.r1.getD d false then acc.1.set nd true else acc.1
    let od2 := st.md2.getD d INF25314
    let md2' :=
      if od2 < INF25314 then
        let nd2 := mapDiv25314 op s od2
        if nd2 < nd then chminList acc.2 nd nd2 else acc.2
      else acc.2
    (r1', md2')
  intro res
  have aux : ∀ (ds : List Nat) (init1 : List Bool) (init2 : List Nat),
      (∀ d ∈ ds, d ≤ st.m) →
      init1.length = m_new + 1 →
      init2.length = m_new + 1 →
      let out := ds.foldl step (init1, init2)
      out.1.length = m_new + 1 ∧
      out.2.length = m_new + 1 ∧
      (∀ j, init1.getD j false = true → out.1.getD j false = true) ∧
      (∀ j, out.2.getD j INF25314 ≤ init2.getD j INF25314) ∧
      (∀ d ∈ ds, st.r1.getD d false = true → out.1.getD (mapDiv25314 op s d) false = true) ∧
      (∀ d ∈ ds, st.md2.getD d INF25314 < INF25314 →
        mapDiv25314 op s (st.md2.getD d INF25314) < mapDiv25314 op s d →
        out.2.getD (mapDiv25314 op s d) INF25314 ≤ mapDiv25314 op s (st.md2.getD d INF25314)) := by
    intro ds
    induction ds with
    | nil =>
      intro i1 i2 _ hl1 hl2
      exact ⟨hl1, hl2, (fun _ h => h), (fun _ => Nat.le_refl _),
        (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    | cons d ds' ih =>
      intro i1 i2 hds hl1 hl2
      have hd_le : d ≤ st.m := hds d List.mem_cons_self
      have hnd_lt : mapDiv25314 op s d < m_new + 1 := by have := hmap_lt d hd_le; omega
      let s1 := step (i1, i2) d
      have hs1_l1 : s1.1.length = m_new + 1 := by
        dsimp only [s1, step]; split <;> simp [hl1]
      have hs1_l2 : s1.2.length = m_new + 1 := by
        dsimp only [s1, step]
        split
        · split <;> simp [chminList_length, hl2]
        · exact hl2
      have hs1_mono1 : ∀ j, i1.getD j false = true → s1.1.getD j false = true := by
        intro j hj; dsimp only [s1, step]
        split
        · by_cases heq : mapDiv25314 op s d = j
          · subst heq; rw [getD_set_eq i1 _ true false (by omega)]
          · rw [getD_set_ne i1 _ j true false heq]; exact hj
        · exact hj
      have hs1_mono2 : ∀ j, s1.2.getD j INF25314 ≤ i2.getD j INF25314 := by
        intro j; dsimp only [s1, step]
        split
        · split
          · exact chminList_getD_le_orig i2 _ _ j
          · exact Nat.le_refl _
        · exact Nat.le_refl _
      obtain ⟨ol1, ol2, om1, om2, or1, omd2⟩ := ih s1.1 s1.2
        (fun z hz => hds z (List.mem_cons_of_mem d hz)) hs1_l1 hs1_l2
      refine ⟨ol1, ol2, (fun j hj => om1 j (hs1_mono1 j hj)),
        (fun j => Nat.le_trans (om2 j) (hs1_mono2 j)), ?_, ?_⟩
      · intro x hx hrx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · apply om1
          dsimp only [s1, step]
          simp only [hrx, ↓reduceIte]
          exact getD_set_eq i1 _ true false (by omega)
        · exact or1 x hx' hrx
      · intro x hx hlt_inf hlt_nd
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · refine Nat.le_trans (om2 _) ?_
          dsimp only [s1, step]
          simp only [hlt_inf, hlt_nd, ↓reduceIte]
          exact chminList_getD_le_val (by omega)
        · exact omd2 x hx' hlt_inf hlt_nd
  obtain ⟨hl1, hl2, _, _, hr1, hmd2⟩ := aux (List.range (st.m + 1))
    (List.replicate (m_new + 1) false) (List.replicate (m_new + 1) INF25314)
    (fun d hd => by rw [List.mem_range] at hd; omega)
    (by simp) (by simp)
  exact ⟨hl1, hl2,
    (fun d hd h => hr1 d (List.mem_range.mpr (by omega)) h),
    (fun d hd h1 h2 => hmd2 d (List.mem_range.mpr (by omega)) h1 h2)⟩

/-! ### Concrete Block Indexing Lemmas for `applyBlocks` -/

private theorem applyBlocks_length :
    ∀ (t s : Nat) (op : Op) (blocks : List (List Nat)) (m m_new : Nat),
      blocks.length = m + 1 →
      s < m →
      nextSlotCount m op = some m_new →
      (applyBlocks t s op blocks).length = m_new + 1
  | t, 0, op, blocks, m, m_new, hblen, hsm, hnext => by
    cases blocks with
    | nil => simp at hblen
    | cons b0 bs0 =>
      cases bs0 with
      | nil => simp at hblen; omega
      | cons b1 bs =>
        cases op with
        | F =>
          simp only [nextSlotCount] at hnext; split at hnext <;> simp at hnext
          simp [applyBlocks] at hblen ⊢; omega
        | L => simp [nextSlotCount] at hnext; simp [applyBlocks] at hblen ⊢; omega
        | R => simp [nextSlotCount] at hnext; simp [applyBlocks] at hblen ⊢; omega
        | M => simp [nextSlotCount] at hnext; simp [applyBlocks] at hblen ⊢; omega
  | t, s + 1, op, blocks, m, m_new, hblen, hsm, hnext => by
    cases blocks with
    | nil => simp at hblen
    | cons b0 bs =>
      cases m with
      | zero => omega
      | succ m0 =>
        by_cases hm0_1 : m0 = 1 ∧ op = Op.F
        · obtain ⟨rfl, rfl⟩ := hm0_1
          have hs0 : s = 0 := by omega
          subst hs0
          simp [nextSlotCount] at hnext; subst hnext
          cases bs with
          | nil => simp at hblen
          | cons b1 bs1 =>
            cases bs1 with
            | nil => simp at hblen
            | cons b2 bs2 => simp [applyBlocks] at hblen ⊢; omega
        · have hnext0 : ∃ m0_new, nextSlotCount m0 op = some m0_new ∧ m_new = m0_new + 1 := by
            rcases nextSlotCount_spec hnext with ⟨rfl, h2, hm_eq⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hm0_ne1 : m0 ≠ 1 := fun h => hm0_1 ⟨h, rfl⟩
              have hm0_ge2 : 2 ≤ m0 := by omega
              exact ⟨m0 - 1, by simp only [nextSlotCount, hm0_ge2, ↓reduceIte], by omega⟩
            · exact ⟨m0, rfl, rfl⟩
            · exact ⟨m0, rfl, rfl⟩
            · exact ⟨m0 + 1, rfl, rfl⟩
          obtain ⟨m0_new, hn0, rfl⟩ := hnext0
          have ih := applyBlocks_length t s op bs m0 m0_new (by simp at hblen; omega) (by omega) hn0
          simp [applyBlocks, ih]

private theorem applyBlocks_getD_eq :
    ∀ (t s : Nat) (op : Op) (blocks : List (List Nat)),
      s + 1 < blocks.length →
      (op = Op.F →
        (applyBlocks t s op blocks).getD s [] = blocks.getD s [] ++ [t] ++ blocks.getD (s + 1) [] ∧
        (∀ d, d < s → (applyBlocks t s op blocks).getD d [] = blocks.getD d []) ∧
        (∀ d, s < d → (applyBlocks t s op blocks).getD d [] = blocks.getD (d + 1) [])) ∧
      (op = Op.L →
        (applyBlocks t s op blocks).getD s [] = blocks.getD s [] ++ [t] ∧
        (∀ d, d ≠ s → (applyBlocks t s op blocks).getD d [] = blocks.getD d [])) ∧
      (op = Op.R →
        (applyBlocks t s op blocks).getD (s + 1) [] = [t] ++ blocks.getD (s + 1) [] ∧
        (∀ d, d ≠ s + 1 → (applyBlocks t s op blocks).getD d [] = blocks.getD d [])) ∧
      (op = Op.M →
        (applyBlocks t s op blocks).getD (s + 1) [] = [t] ∧
        (∀ d, d ≤ s → (applyBlocks t s op blocks).getD d [] = blocks.getD d []) ∧
        (∀ d, s + 2 ≤ d → (applyBlocks t s op blocks).getD d [] = blocks.getD (d - 1) []))
  | t, 0, op, blocks, hlt => by
    cases blocks with
    | nil => simp at hlt
    | cons b0 bs0 =>
      cases bs0 with
      | nil => simp at hlt
      | cons b1 bs =>
        refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
        · subst e; refine ⟨rfl, (fun _ hd => absurd hd (by omega)), ?_⟩
          intro d hd; cases d with | zero => omega | succ d' => rfl
        · subst e; refine ⟨rfl, ?_⟩
          intro d hd; cases d with | zero => exact absurd rfl hd | succ d' => rfl
        · subst e; refine ⟨rfl, ?_⟩
          intro d hd; cases d with
          | zero => rfl
          | succ d' => cases d' with | zero => exact absurd rfl hd | succ _ => rfl
        · subst e; refine ⟨rfl, (fun d hd => by cases d with | zero => rfl | succ _ => omega), ?_⟩
          intro d hd; cases d with
          | zero => omega
          | succ d1 => cases d1 with | zero => omega | succ d2 => rfl
  | t, s + 1, op, blocks, hlt => by
    cases blocks with
    | nil => simp at hlt
    | cons b0 bs =>
      obtain ⟨hF, hL, hR, hM⟩ := applyBlocks_getD_eq t s op bs (by simp at hlt; omega)
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hF e
        refine ⟨by simpa [applyBlocks] using h1, ?_, ?_⟩
        · intro d hd; cases d with
          | zero => rfl
          | succ d' => simpa [applyBlocks] using h2 d' (by omega)
        · intro d hd; cases d with
          | zero => omega
          | succ d' => simpa [applyBlocks] using h3 d' (by omega)
      · obtain ⟨h1, h2⟩ := hL e
        refine ⟨by simpa [applyBlocks] using h1, ?_⟩
        intro d hd; cases d with
        | zero => rfl
        | succ d' => simpa [applyBlocks] using h2 d' (by omega)
      · obtain ⟨h1, h2⟩ := hR e
        refine ⟨by simpa [applyBlocks] using h1, ?_⟩
        intro d hd; cases d with
        | zero => rfl
        | succ d' => simpa [applyBlocks] using h2 d' (by omega)
      · obtain ⟨h1, h2, h3⟩ := hM e
        refine ⟨by simpa [applyBlocks] using h1, ?_, ?_⟩
        · intro d hd; cases d with
          | zero => rfl
          | succ d' => simpa [applyBlocks] using h2 d' (by omega)
        · intro d hd; cases d with
          | zero => omega
          | succ d' =>
            have hsub : d' + 1 - 1 = (d' - 1) + 1 := by omega
            rw [hsub]
            simpa [applyBlocks] using h3 d' (by omega)

private theorem mem_applyBlocks_iff {t s : Nat} {op : Op} {blocks : List (List Nat)}
    {m m_new : Nat} (hblen : blocks.length = m + 1) (hsm : s < m)
    (hnext : nextSlotCount m op = some m_new) :
    ∀ (nd : Nat) (x : Nat), nd ≤ m_new →
      (x ∈ (applyBlocks t s op blocks).getD nd [] ↔
        (x = t ∧ nd = newDv25314 op s) ∨
        (∃ od ≤ m, mapDiv25314 op s od = nd ∧ x ∈ blocks.getD od [])) := by
  have hs_blen : s + 1 < blocks.length := by omega
  obtain ⟨hF, hL, hR, hM⟩ := applyBlocks_getD_eq t s op blocks hs_blen
  intro nd x hnd_le
  cases op with
  | F =>
    obtain ⟨_, _⟩ := nextSlotCount_F hnext
    obtain ⟨heq_s, hlt_s, hgt_s⟩ := hF rfl
    simp only [newDv25314, mapDiv25314]
    by_cases hnds : nd = s
    · subst hnds
      rw [heq_s, List.mem_append, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((hx0 | rfl) | hx1)
        · exact Or.inr ⟨nd, by omega, by simp, hx0⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨nd + 1, by omega, by simp, hx1⟩
      · rintro (⟨rfl, _⟩ | ⟨od, hod, hmap, hx⟩)
        · exact Or.inl (Or.inr rfl)
        · by_cases hods : od ≤ nd
          · simp [hods] at hmap; subst hmap; exact Or.inl (Or.inl hx)
          · simp [hods] at hmap; have : od = nd + 1 := by omega
            subst this; exact Or.inr hx
    · by_cases hlt : nd < s
      · rw [hlt_s nd hlt]
        constructor
        · intro hx; exact Or.inr ⟨nd, by omega, by simp [show nd ≤ s by omega], hx⟩
        · rintro (⟨_, h2⟩ | ⟨od, _, hmap, hx⟩)
          · exact absurd h2 hnds
          · split at hmap
            · subst hmap; exact hx
            · omega
      · rw [hgt_s nd (by omega)]
        constructor
        · intro hx; exact Or.inr ⟨nd + 1, by omega, by simp [show ¬(nd + 1 ≤ s) by omega], hx⟩
        · rintro (⟨_, h2⟩ | ⟨od, _, hmap, hx⟩)
          · exact absurd h2 hnds
          · split at hmap
            · omega
            · have : od = nd + 1 := by omega
              subst this; exact hx
  | L =>
    simp [nextSlotCount] at hnext; subst hnext
    obtain ⟨heq_s, hne_s⟩ := hL rfl
    simp only [newDv25314, mapDiv25314]
    by_cases hnds : nd = s
    · subst hnds
      rw [heq_s, List.mem_append, List.mem_singleton]
      exact ⟨by rintro (hx | rfl); exact Or.inr ⟨nd, hnd_le, rfl, hx⟩; exact Or.inl ⟨rfl, rfl⟩,
             by rintro (⟨rfl, _⟩ | ⟨od, _, rfl, hx⟩); exact Or.inr rfl; exact Or.inl hx⟩
    · rw [hne_s nd hnds]
      exact ⟨fun hx => Or.inr ⟨nd, hnd_le, rfl, hx⟩,
             by rintro (⟨_, h2⟩ | ⟨od, _, rfl, hx⟩); exact absurd h2 hnds; exact hx⟩
  | R =>
    simp [nextSlotCount] at hnext; subst hnext
    obtain ⟨heq_s1, hne_s1⟩ := hR rfl
    simp only [newDv25314, mapDiv25314]
    by_cases hnds : nd = s + 1
    · subst hnds
      rw [heq_s1, List.singleton_append, List.mem_cons]
      exact ⟨by rintro (rfl | hx); exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨s + 1, hnd_le, rfl, hx⟩,
             by rintro (⟨rfl, _⟩ | ⟨od, _, rfl, hx⟩); exact Or.inl rfl; exact Or.inr hx⟩
    · rw [hne_s1 nd hnds]
      exact ⟨fun hx => Or.inr ⟨nd, hnd_le, rfl, hx⟩,
             by rintro (⟨_, h2⟩ | ⟨od, _, rfl, hx⟩); exact absurd h2 hnds; exact hx⟩
  | M =>
    simp [nextSlotCount] at hnext; subst hnext
    obtain ⟨heq_s1, hle_s, hge_s2⟩ := hM rfl
    simp only [newDv25314, mapDiv25314]
    by_cases hnds : nd = s + 1
    · subst hnds
      rw [heq_s1, List.mem_singleton]
      constructor
      · intro rfl; exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨rfl, _⟩ | ⟨od, _, hmap, _⟩)
        · rfl
        · split at hmap <;> omega
    · by_cases hle : nd ≤ s
      · rw [hle_s nd hle]
        constructor
        · intro hx; exact Or.inr ⟨nd, by omega, by simp [hle], hx⟩
        · rintro (⟨_, h2⟩ | ⟨od, _, hmap, hx⟩)
          · exact absurd h2 hnds
          · split at hmap
            · subst hmap; exact hx
            · omega
      · rw [hge_s2 nd (by omega)]
        constructor
        · intro hx; exact Or.inr ⟨nd - 1, by omega, by simp [show ¬(nd - 1 ≤ s) by omega]; omega, hx⟩
        · rintro (⟨_, h2⟩ | ⟨od, _, hmap, hx⟩)
          · exact absurd h2 hnds
          · split at hmap
            · omega
            · have : od = nd - 1 := by omega
              subst this; exact hx

private theorem getD_mem_flatten : ∀ (blocks : List (List Nat)) (d x : Nat),
    x ∈ blocks.getD d [] → x ∈ blocks.flatten
  | [], _, _, hx => by simp at hx
  | b :: _, 0, x, hx => by rw [List.flatten_cons, List.mem_append]; exact Or.inl hx
  | b :: bs, d + 1, x, hx => by
    rw [List.flatten_cons, List.mem_append]
    exact Or.inr (getD_mem_flatten bs d x hx)

private theorem flatten_mem_exists_getD : ∀ (blocks : List (List Nat)) (x : Nat),
    x ∈ blocks.flatten → ∃ d < blocks.length, x ∈ blocks.getD d []
  | [], _, hx => nomatch hx
  | b :: bs, x, hx => by
    rw [List.flatten_cons, List.mem_append] at hx
    rcases hx with hxb | hxbs
    · exact ⟨0, by simp, hxb⟩
    · obtain ⟨d, hd, hxd⟩ := flatten_mem_exists_getD bs x hxbs
      exact ⟨d + 1, by simp; omega, hxd⟩

private theorem appearsBefore_append_mid_iff {t u1 : Nat} {b0 b1 : List Nat}
    (ht_b0 : t ∉ b0) :
    AppearsBefore t u1 (b0 ++ [t] ++ b1) → u1 ∈ b1 := by
  rintro ⟨p1, p2, p3, heq⟩
  -- Since `t ∉ b0`, `p1` cannot end strictly inside `b0`!
  have aux : ∀ (l0 p : List Nat), t ∉ l0 →
      l0 ++ (t :: b1) = p ++ (t :: (p2 ++ [u1] ++ p3)) →
      ∃ q, p2 ++ [u1] ++ p3 = q ∨ b1 = q ++ (p2 ++ [u1] ++ p3) := by
    intro l0
    induction l0 with
    | nil =>
      intro p _ he
      cases p with
      | nil => simp at he; exact ⟨p2 ++ [u1] ++ p3, by omega |> fun _ => Or.inl rfl⟩
      | cons a as =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
        exact ⟨as ++ [t], Or.inr (by simpa [List.append_assoc] using he.2)⟩
    | cons c cs ih =>
      intro p hnot he
      cases p with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        exact absurd (he.1 ▸ List.mem_cons_self) hnot
      | cons a as =>
        simp only [List.cons_append, List.cons.injEq] at he
        exact ih as (fun ht => hnot (List.mem_cons_of_mem c ht)) he.2
  have heq' : b0 ++ (t :: b1) = p1 ++ (t :: (p2 ++ [u1] ++ p3)) := by
    simpa [List.append_assoc] using heq
  obtain ⟨q, hq⟩ := aux b0 p1 ht_b0 heq'
  rcases hq with hq1 | hq2
  · -- Wait: in `nil / nil` case of `aux`, `b1 = p2 ++ [u1] ++ p3`! Let's prove `u1 ∈ b1` directly!
    -- Even simpler direct induction on `b0`:
    have direct : ∀ (l0 p : List Nat), t ∉ l0 →
        l0 ++ (t :: b1) = p ++ (t :: (p2 ++ [u1] ++ p3)) → u1 ∈ b1 := by
      intro l0
      induction l0 with
      | nil =>
        intro p _ he
        cases p with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          rw [he.2]; simp
        | cons a as =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
          rw [he.2]; simp
      | cons c cs ihc =>
        intro p hnot he
        cases p with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
          exact absurd (he.1 ▸ List.mem_cons_self) hnot
        | cons a as =>
          simp only [List.cons_append, List.cons.injEq] at he
          exact ihc as (fun ht => hnot (List.mem_cons_of_mem c ht)) he.2
    exact direct b0 p1 ht_b0 heq'
  · rw [hq2]; simp

private theorem not_appearsBefore_snoc {t u1 : Nat} {b0 : List Nat} (ht_b0 : t ∉ b0) :
    ¬ AppearsBefore t u1 (b0 ++ [t]) := by
  intro hab
  have h := appearsBefore_append_mid_iff (b1 := []) ht_b0 (by simpa using hab)
  nomatch h

private theorem appearsBefore_sub_iff {u3 u1 t : Nat} {b0 b1 : List Nat}
    (hu3 : u3 ≠ t) (hu1 : u1 ≠ t) :
    AppearsBefore u3 u1 (b0 ++ [t] ++ b1) →
    AppearsBefore u3 u1 b0 ∨ AppearsBefore u3 u1 b1 ∨ (u3 ∈ b0 ∧ u1 ∈ b1) := by
  rintro ⟨p1, p2, p3, heq⟩
  -- Induction on `b0`!
  have aux : ∀ (l0 q1 : List Nat),
      l0 ++ (t :: b1) = q1 ++ (u3 :: (p2 ++ [u1] ++ p3)) →
      AppearsBefore u3 u1 l0 ∨ AppearsBefore u3 u1 b1 ∨ (u3 ∈ l0 ∧ u1 ∈ b1) := by
    intro l0
    induction l0 with
    | nil =>
      intro q1 he
      cases q1 with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        exact absurd he.1.symm hu3
      | cons a as =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
        exact Or.inr (Or.inl ⟨as, p2, p3, by simpa [List.append_assoc] using he.2⟩)
    | cons c cs ih =>
      intro q1 he
      cases q1 with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, hrest⟩ := he
        -- Now `cs ++ (t :: b1) = p2 ++ (u1 :: p3)`! Split on where `u1` lands:
        have aux2 : ∀ (cs0 r2 : List Nat),
            cs0 ++ (t :: b1) = r2 ++ (u1 :: p3) →
            (∃ s2 s3, cs0 = s2 ++ [u1] ++ s3) ∨ u1 ∈ b1 := by
          intro cs0
          induction cs0 with
          | nil =>
            intro r2 he2
            cases r2 with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at he2
              exact absurd he2.1.symm hu1
            | cons d ds =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at he2
              rw [he2.2]; exact Or.inr (by simp)
          | cons d ds ih2 =>
            intro r2 he2
            cases r2 with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at he2
              obtain ⟨rfl, _⟩ := he2
              exact Or.inl ⟨[], ds, rfl⟩
            | cons e es =>
              simp only [List.cons_append, List.cons.injEq] at he2
              rcases ih2 es he2.2 with ⟨s2, s3, hds⟩ | hb1
              · exact Or.inl ⟨d :: s2, s3, by simp [hds]⟩
              · exact Or.inr hb1
        rcases aux2 cs p2 (by simpa [List.append_assoc] using hrest) with ⟨s2, s3, hcs⟩ | hb1
        · exact Or.inl ⟨[], s2, s3, by simp [hcs]⟩
        · exact Or.inr (Or.inr ⟨List.mem_cons_self, hb1⟩)
      | cons a as =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, hrest⟩ := he
        rcases ih as hrest with ⟨r1, r2, r3, hcs⟩ | hb1 | ⟨hcs, hb1⟩
        · exact Or.inl ⟨c :: r1, r2, r3, by simp [hcs]⟩
        · exact Or.inr (Or.inl hb1)
        · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem c hcs, hb1⟩)
  exact aux b0 p1 (by simpa [List.append_assoc] using heq)

private theorem inOrderAfter_preimage {t s : Nat} {op : Op} {blocks : List (List Nat)}
    {m m_new : Nat} (hblen : blocks.length = m + 1) (hsm : s < m)
    (hnext : nextSlotCount m op = some m_new)
    (hlt_t : ∀ z ∈ blocks.flatten, z < t)
    {na nd1 u3 u1 : Nat} (hna : na < m_new) (hnd1 : nd1 < m_new)
    (hu1_lt : u1 < t) (hu3_le : u3 ≤ t)
    (hord : InOrderAfter na nd1 u3 u1 (applyBlocks t s op blocks)) :
    (u3 < t ∧ ∃ od1, od1 < m ∧ mapDiv25314 op s od1 = nd1 ∧
      InOrderAfter (slotSrc25314 op s na) od1 u3 u1 blocks) ∨
    (u3 = t ∧ na < newDv25314 op s ∧
      ∃ od1, s < od1 ∧ od1 < m ∧ mapDiv25314 op s od1 = nd1 ∧ u1 ∈ blocks.getD od1 []) := by
  have hs_blen : s + 1 < blocks.length := by omega
  obtain ⟨hF, hL, hR, hM⟩ := applyBlocks_getD_eq t s op blocks hs_blen
  have hmap_le : ∀ od ≤ m, mapDiv25314 op s od ≤ m_new := by
    intro od hod; cases op with
    | F => obtain ⟨_, _⟩ := nextSlotCount_F hnext; simp [mapDiv25314]; split <;> omega
    | L => simp [nextSlotCount] at hnext; simp [mapDiv25314]; omega
    | R => simp [nextSlotCount] at hnext; simp [mapDiv25314]; omega
    | M => simp [nextSlotCount] at hnext; simp [mapDiv25314]; split <;> omega
  have hod_lt_m : ∀ od ≤ m, mapDiv25314 op s od < m_new → od < m := by
    intro od hod hlt_m
    cases op with
    | F => obtain ⟨_, _⟩ := nextSlotCount_F hnext; simp [mapDiv25314] at hlt_m; split at hlt_m <;> omega
    | L => simp [nextSlotCount] at hnext; simp [mapDiv25314] at hlt_m; omega
    | R => simp [nextSlotCount] at hnext; simp [mapDiv25314] at hlt_m; omega
    | M => simp [nextSlotCount] at hnext; simp [mapDiv25314] at hlt_m; split at hlt_m <;> omega
  have hslot_lt : ∀ od ≤ m, na < mapDiv25314 op s od → slotSrc25314 op s na < od := by
    intro od hod hlt_na
    cases op with
    | F => simp [mapDiv25314, slotSrc25314] at hlt_na ⊢; split at hlt_na <;> split <;> omega
    | L => simpa [mapDiv25314, slotSrc25314] using hlt_na
    | R => simpa [mapDiv25314, slotSrc25314] using hlt_na
    | M => simp [mapDiv25314, slotSrc25314] at hlt_na ⊢; split at hlt_na <;> split <;> omega
  obtain ⟨nd3, hna_nd3, hcases⟩ := hord
  rcases hcases with ⟨hnd3_lt, hu3_mem, hu1_mem⟩ | ⟨hnd3_eq, hab⟩
  · -- `nd3 < nd1`
    have hu1_pre := (mem_applyBlocks_iff hblen hsm hnext nd1 u1 (by omega)).mp hu1_mem
    rcases hu1_pre with ⟨rfl, _⟩ | ⟨od1, hod1_le, hmap1, hu1_b⟩
    · omega
    have hod1_lt : od1 < m := hod_lt_m od1 hod1_le (by omega)
    have hu3_pre := (mem_applyBlocks_iff hblen hsm hnext nd3 u3 (by omega)).mp hu3_mem
    rcases hu3_pre with ⟨rfl, rfl⟩ | ⟨od3, hod3_le, hmap3, hu3_b⟩
    · refine Or.inr ⟨rfl, hna_nd3, od1, ?_, hod1_lt, hmap1, hu1_b⟩
      cases op with
      | F => simp [newDv25314, mapDiv25314] at hnd3_lt hmap1; split at hmap1 <;> omega
      | L => simp [newDv25314, mapDiv25314] at hnd3_lt hmap1; omega
      | R => simp [newDv25314, mapDiv25314] at hnd3_lt hmap1; omega
      | M => simp [newDv25314, mapDiv25314] at hnd3_lt hmap1; split at hmap1 <;> omega
    · have hu3_lt : u3 < t := hlt_t u3 (getD_mem_flatten blocks od3 u3 hu3_b)
      have hod3_lt_od1 : od3 < od1 := by
        cases op with
        | F => simp [mapDiv25314] at hmap3 hmap1; split at hmap3 <;> split at hmap1 <;> omega
        | L => simp [mapDiv25314] at hmap3 hmap1; omega
        | R => simp [mapDiv25314] at hmap3 hmap1; omega
        | M => simp [mapDiv25314] at hmap3 hmap1; split at hmap3 <;> split at hmap1 <;> omega
      exact Or.inl ⟨hu3_lt, od1, hod1_lt, hmap1, od3, hslot_lt od3 hod3_le (by omega),
        Or.inl ⟨hod3_lt_od1, hu3_b, hu1_b⟩⟩
  · -- `nd3 = nd1` and `AppearsBefore u3 u1 (blocks'[nd1])`
    subst nd3
    have ht_not_b : ∀ d, t ∉ blocks.getD d [] := fun d ht =>
      Nat.lt_irrefl t (hlt_t t (getD_mem_flatten blocks d t ht))
    by_cases hu3_eq : u3 = t
    · subst u3
      -- Then `blocks'[nd1]` must contain `t` BEFORE `u1` (`u1 ≠ t`)!
      cases op with
      | F =>
        obtain ⟨heq_s, hlt_s, hgt_s⟩ := hF rfl
        by_cases hnds : nd1 = s
        · subst hnds
          rw [heq_s] at hab
          have hu1_b1 := appearsBefore_append_mid_iff (ht_not_b nd1) hab
          have hs1_lt : nd1 + 1 < m := by
            obtain ⟨_, _⟩ := nextSlotCount_F hnext; omega
          exact Or.inr ⟨rfl, by simpa [newDv25314] using hna_nd3, nd1 + 1, by omega, hs1_lt,
            by simp [mapDiv25314], hu1_b1⟩
        · have ht_in : t ∈ (applyBlocks t s Op.F blocks).getD nd1 [] := by
            rcases hab with ⟨p1, p2, p3, he⟩; rw [he]; simp
          by_cases hlt : nd1 < s
          · rw [hlt_s nd1 hlt] at ht_in; exact absurd ht_in (ht_not_b nd1)
          · rw [hgt_s nd1 (by omega)] at ht_in; exact absurd ht_in (ht_not_b (nd1 + 1))
      | L =>
        obtain ⟨heq_s, hne_s⟩ := hL rfl
        by_cases hnds : nd1 = s
        · subst hnds; rw [heq_s] at hab; exact absurd hab (not_appearsBefore_snoc (ht_not_b nd1))
        · have ht_in : t ∈ (applyBlocks t s Op.L blocks).getD nd1 [] := by
            rcases hab with ⟨p1, p2, p3, he⟩; rw [he]; simp
          rw [hne_s nd1 hnds] at ht_in; exact absurd ht_in (ht_not_b nd1)
      | R =>
        obtain ⟨heq_s1, hne_s1⟩ := hR rfl
        by_cases hnds : nd1 = s + 1
        · subst hnds
          rw [heq_s1] at hab
          have hu1_b1 := appearsBefore_append_mid_iff (b0 := []) (by simp) (by simpa using hab)
          have hs1_lt : s + 1 < m := by simp [nextSlotCount] at hnext; omega
          exact Or.inr ⟨rfl, by simpa [newDv25314] using hna_nd3, s + 1, by omega, hs1_lt,
            rfl, hu1_b1⟩
        · have ht_in : t ∈ (applyBlocks t s Op.R blocks).getD nd1 [] := by
            rcases hab with ⟨p1, p2, p3, he⟩; rw [he]; simp
          rw [hne_s1 nd1 hnds] at ht_in; exact absurd ht_in (ht_not_b nd1)
      | M =>
        obtain ⟨heq_s1, hle_s, hge_s2⟩ := hM rfl
        by_cases hnds : nd1 = s + 1
        · subst hnds; rw [heq_s1] at hab
          rcases hab with ⟨p1, p2, p3, he⟩
          have hlen := congrArg List.length he
          simp at hlen; omega
        · have ht_in : t ∈ (applyBlocks t s Op.M blocks).getD nd1 [] := by
            rcases hab with ⟨p1, p2, p3, he⟩; rw [he]; simp
          by_cases hle : nd1 ≤ s
          · rw [hle_s nd1 hle] at ht_in; exact absurd ht_in (ht_not_b nd1)
          · rw [hge_s2 nd1 (by omega)] at ht_in; exact absurd ht_in (ht_not_b (nd1 - 1))
    · -- `u3 ≠ t` (`u3 < t` and `u1 < t`)
      have hu3_lt : u3 < t := by omega
      have hu1_ne : u1 ≠ t := by omega
      refine Or.inl ⟨hu3_lt, ?_⟩
      cases op with
      | F =>
        obtain ⟨heq_s, hlt_s, hgt_s⟩ := hF rfl
        obtain ⟨_, _⟩ := nextSlotCount_F hnext
        by_cases hnds : nd1 = s
        · subst hnds; rw [heq_s] at hab
          rcases appearsBefore_sub_iff hu3_eq hu1_ne hab with hab0 | hab1 | ⟨hm0, hm1⟩
          · exact ⟨nd1, by omega, by simp [mapDiv25314], nd1,
              hslot_lt nd1 (by omega) (by simp [mapDiv25314]; omega), Or.inr ⟨rfl, hab0⟩⟩
          · exact ⟨nd1 + 1, by omega, by simp [mapDiv25314], nd1 + 1,
              hslot_lt (nd1 + 1) (by omega) (by simp [mapDiv25314]; split <;> omega), Or.inr ⟨rfl, hab1⟩⟩
          · exact ⟨nd1 + 1, by omega, by simp [mapDiv25314], nd1,
              hslot_lt nd1 (by omega) (by simp [mapDiv25314]; omega), Or.inl ⟨by omega, hm0, hm1⟩⟩
        · by_cases hlt : nd1 < s
          · rw [hlt_s nd1 hlt] at hab
            exact ⟨nd1, by omega, by simp [mapDiv25314, show nd1 ≤ s by omega], nd1,
              hslot_lt nd1 (by omega) (by simp [mapDiv25314, show nd1 ≤ s by omega]; omega),
              Or.inr ⟨rfl, hab⟩⟩
          · rw [hgt_s nd1 (by omega)] at hab
            exact ⟨nd1 + 1, by omega, by simp [mapDiv25314, show ¬(nd1 + 1 ≤ s) by omega], nd1 + 1,
              hslot_lt (nd1 + 1) (by omega) (by simp [mapDiv25314, show ¬(nd1 + 1 ≤ s) by omega]; omega),
              Or.inr ⟨rfl, hab⟩⟩
      | L =>
        obtain ⟨heq_s, hne_s⟩ := hL rfl
        simp [nextSlotCount] at hnext; subst hnext
        by_cases hnds : nd1 = s
        · subst hnds; rw [heq_s] at hab
          rcases appearsBefore_sub_iff (b1 := []) hu3_eq hu1_ne (by simpa using hab) with
            hab0 | ⟨_, _, _, he⟩ | ⟨_, hm1⟩
          · exact ⟨nd1, hnd1, rfl, nd1, hna_nd3, Or.inr ⟨rfl, hab0⟩⟩
          · simp at he
          · nomatch hm1
        · rw [hne_s nd1 hnds] at hab
          exact ⟨nd1, hnd1, rfl, nd1, hna_nd3, Or.inr ⟨rfl, hab⟩⟩
      | R =>
        obtain ⟨heq_s1, hne_s1⟩ := hR rfl
        simp [nextSlotCount] at hnext; subst hnext
        by_cases hnds : nd1 = s + 1
        · subst hnds; rw [heq_s1] at hab
          rcases appearsBefore_sub_iff (b0 := []) hu3_eq hu1_ne (by simpa using hab) with
            ⟨_, _, _, he⟩ | hab1 | ⟨hm0, _⟩
          · simp at he
          · exact ⟨s + 1, hnd1, rfl, s + 1, hna_nd3, Or.inr ⟨rfl, hab1⟩⟩
          · nomatch hm0
        · rw [hne_s1 nd1 hnds] at hab
          exact ⟨nd1, hnd1, rfl, nd1, hna_nd3, Or.inr ⟨rfl, hab⟩⟩
      | M =>
        obtain ⟨heq_s1, hle_s, hge_s2⟩ := hM rfl
        simp [nextSlotCount] at hnext; subst hnext
        by_cases hnds : nd1 = s + 1
        · subst hnds; rw [heq_s1] at hab
          rcases hab with ⟨p1, p2, p3, he⟩
          have hlen := congrArg List.length he; simp at hlen; omega
        · by_cases hle : nd1 ≤ s
          · rw [hle_s nd1 hle] at hab
            exact ⟨nd1, by omega, by simp [mapDiv25314, hle], nd1,
              hslot_lt nd1 (by omega) (by simp [mapDiv25314, hle]; omega), Or.inr ⟨rfl, hab⟩⟩
          · rw [hge_s2 nd1 (by omega)] at hab
            exact ⟨nd1 - 1, by omega, by simp [mapDiv25314, show ¬(nd1 - 1 ≤ s) by omega]; omega,
              nd1 - 1, hslot_lt (nd1 - 1) (by omega)
                (by simp [mapDiv25314, show ¬(nd1 - 1 ≤ s) by omega]; omega), Or.inr ⟨rfl, hab⟩⟩

/-- Every valid non-terminal `rawStep25314` transition preserves `Simulates25314` (provided `K + 1 < INF25314`). -/
theorem rawStep25314_preserves_simulates {K t : Nat} {blocks : List (List Nat)}
    {st st' : RawState25314} {mv : Move25314}
    (hK : K + 1 < INF25314)
    (hsim : Simulates25314 t blocks st)
    (hm_le_K : st.m ≤ K)
    (hstep : rawStep25314 K st mv = some (some st')) :
    Simulates25314 (t + 1) (applyBlocks t mv.1 mv.2 blocks) st' ∧ st'.m ≤ K ∧
    nextSlotCount st.m mv.2 = some st'.m ∧ mv.1 < st.m := by
  rcases mv with ⟨s, op⟩
  obtain ⟨hm_pos, hm_inf, hblen, hlt_t, hmd1_gt, hI1, hI2, hI3⟩ := hsim
  unfold rawStep25314 at hstep
  dsimp only at hstep
  split at hstep
  · simp at hstep
  · next hs_not =>
    have hsm : s < st.m := Classical.not_not.mp hs_not
    split at hstep
    · simp at hstep
    · next hnot_blocked =>
      split at hstep
      · simp at hstep
      · next hM_cap =>
        split at hstep
        · simp at hstep
        · next hnot_done =>
          cases hnext : nextSlotCount st.m op with
          | none => rw [hnext] at hstep; simp at hstep
          | some m_new =>
            rw [hnext] at hstep
            simp only [Option.some.injEq] at hstep
            have hm_new_pos : 1 ≤ m_new := by
              cases op with
              | F => obtain ⟨_, _⟩ := nextSlotCount_F hnext; omega
              | L => simp [nextSlotCount] at hnext; omega
              | R => simp [nextSlotCount] at hnext; omega
              | M => simp [nextSlotCount] at hnext; omega
            have hm_new_le_K : m_new ≤ K := by
              cases op with
              | F => obtain ⟨_, _⟩ := nextSlotCount_F hnext; omega
              | L => simp [nextSlotCount] at hnext; omega
              | R => simp [nextSlotCount] at hnext; omega
              | M =>
                simp [nextSlotCount] at hnext
                simp at hM_cap
                omega
            have hmap_le : ∀ d ≤ st.m, mapDiv25314 op s d ≤ m_new := by
              intro d hd; cases op with
              | F => obtain ⟨_, _⟩ := nextSlotCount_F hnext; simp [mapDiv25314]; split <;> omega
              | L => simp [nextSlotCount] at hnext; simp [mapDiv25314]; omega
              | R => simp [nextSlotCount] at hnext; simp [mapDiv25314]; omega
              | M => simp [nextSlotCount] at hnext; simp [mapDiv25314]; split <;> omega
            have hod_lt_m : ∀ d ≤ st.m, mapDiv25314 op s d < m_new → d < st.m := by
              intro d hd hlt_m; cases op with
              | F => obtain ⟨_, _⟩ := nextSlotCount_F hnext; simp [mapDiv25314] at hlt_m; split at hlt_m <;> omega
              | L => simp [nextSlotCount] at hnext; simp [mapDiv25314] at hlt_m; omega
              | R => simp [nextSlotCount] at hnext; simp [mapDiv25314] at hlt_m; omega
              | M => simp [nextSlotCount] at hnext; simp [mapDiv25314] at hlt_m; split at hlt_m <;> omega
            subst hstep
            dsimp only [buildRawNext25314_m]
            refine ⟨?_, hm_new_le_K, rfl, hsm⟩
            -- Unpack foldl specifications for the 3 phases of `rawStep25314`
            obtain ⟨hr1p_len, hmd2p_len, hr1p_prop, hmd2p_prop⟩ :=
              foldl_r1_md2_spec op s m_new st hmap_le
            -- Phase 2 (`md1_p`) monotonicity & bound
            let md1_step1 := fun (acc : List Nat) (na : Nat) =>
              let oa := slotSrc25314 op s na
              let od1 := st.md1.getD oa INF25314
              if od1 < INF25314 then
                let nd1 := mapDiv25314 op s od1
                if na < nd1 then chminList acc na nd1 else acc
              else acc
            let md1_p := propMd1 op s m_new st
            have hmd1p_spec : md1_p.length = m_new ∧
                ∀ na < m_new, st.md1.getD (slotSrc25314 op s na) INF25314 < INF25314 →
                  na < mapDiv25314 op s (st.md1.getD (slotSrc25314 op s na) INF25314) →
                  md1_p.getD na INF25314 ≤
                    mapDiv25314 op s (st.md1.getD (slotSrc25314 op s na) INF25314) := by
              have hmono := foldl_mono_nat
                (B := fun na _ => mapDiv25314 op s (st.md1.getD (slotSrc25314 op s na) INF25314))
                (List.range m_new) md1_step1 m_new
                (fun acc na hl => by
                  dsimp only [md1_step1]; split
                  · split <;> simp [chminList_length, hl]
                  · exact hl)
                (fun acc na j _ => by
                  dsimp only [md1_step1]; split
                  · split
                    · exact chminList_getD_le_orig acc _ _ j
                    · exact Nat.le_refl _
                  · exact Nat.le_refl _)
                (List.replicate m_new INF25314) (by simp)
              refine ⟨hmono.1, fun na hna hinf hlt_nd1 => ?_⟩
              exact hmono.2.2 na (List.mem_range.mpr hna) na fun acc hl => by
                dsimp only [md1_step1]
                simp only [hinf, hlt_nd1, ↓reduceIte]
                exact chminList_getD_le_val (by omega)
            -- Phase 3 (`(md2_u, md1_u)`) monotonicity & bounds
            let dv := newDv25314 op s
            let inner_chmin := fun (nd2 nd1 : Nat) (acc : List Nat) =>
              (List.range' nd2 (dv - nd2)).foldl (fun a_acc na => chminList a_acc na nd1) acc
            have hinner_spec : ∀ nd2 nd1 (acc : List Nat), acc.length = m_new → nd2 < dv → dv ≤ m_new →
                (inner_chmin nd2 nd1 acc).length = m_new ∧
                (∀ j, (inner_chmin nd2 nd1 acc).getD j INF25314 ≤ acc.getD j INF25314) ∧
                (∀ na, nd2 ≤ na → na < dv → na < m_new →
                  (inner_chmin nd2 nd1 acc).getD na INF25314 ≤ nd1) := by
              intro nd2 nd1 acc hl hlt_dv hdv_le
              have hm := foldl_mono_nat (B := fun _ _ => nd1)
                (List.range' nd2 (dv - nd2)) (fun a_acc na => chminList a_acc na nd1) m_new
                (fun a _ ha => by simp [chminList_length, ha])
                (fun a na j _ => chminList_getD_le_orig a na nd1 j)
                acc hl
              refine ⟨hm.1, hm.2.1, fun na h1 h2 h3 => ?_⟩
              exact hm.2.2 na (List.mem_range'.mpr ⟨na - nd2, by omega, by omega⟩) na
                (fun a ha => chminList_getD_le_val (by omega))
            let step3 := fun (acc : List Nat × List Nat) (od1 : Nat) =>
              let nd1 := mapDiv25314 op s od1
              let od2 := st.md2.getD od1 INF25314
              let md1' :=
                if od2 < INF25314 then
                  let nd2 := mapDiv25314 op s od2
                  if nd2 < dv then inner_chmin nd2 nd1 acc.2 else acc.2
                else acc.2
              let md2' :=
                if st.r1.getD od1 false && decide (dv < nd1) then
                  chminList acc.1 nd1 dv
                else acc.1
              (md2', md1')
            have hdv_le : dv ≤ m_new := by
              cases op with
              | F => obtain ⟨_, _⟩ := nextSlotCount_F hnext; simp [dv, newDv25314]; omega
              | L => simp [nextSlotCount] at hnext; simp [dv, newDv25314]; omega
              | R => simp [nextSlotCount] at hnext; simp [dv, newDv25314]; omega
              | M => simp [nextSlotCount] at hnext; simp [dv, newDv25314]; omega
            have hstep3_spec : ∀ (ods : List Nat) (i2 i1 : List Nat),
                (∀ od1 ∈ ods, od1 ≤ st.m) →
                i2.length = m_new + 1 →
                i1.length = m_new →
                let out := ods.foldl step3 (i2, i1)
                out.1.length = m_new + 1 ∧
                out.2.length = m_new ∧
                (∀ j, out.1.getD j INF25314 ≤ i2.getD j INF25314) ∧
                (∀ j, out.2.getD j INF25314 ≤ i1.getD j INF25314) ∧
                (∀ od1 ∈ ods, st.r1.getD od1 false = true → dv < mapDiv25314 op s od1 →
                  out.1.getD (mapDiv25314 op s od1) INF25314 ≤ dv) ∧
                (∀ od1 ∈ ods, st.md2.getD od1 INF25314 < INF25314 →
                  ∀ na < m_new, mapDiv25314 op s (st.md2.getD od1 INF25314) ≤ na → na < dv →
                    out.2.getD na INF25314 ≤ mapDiv25314 op s od1) := by
              intro ods
              induction ods with
              | nil =>
                intro i2 i1 _ hl2 hl1
                exact ⟨hl2, hl1, (fun _ => Nat.le_refl _), (fun _ => Nat.le_refl _),
                  (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
              | cons od1 ods' ih =>
                intro i2 i1 hods hl2 hl1
                have hod1_le : od1 ≤ st.m := hods od1 List.mem_cons_self
                have hnd1_lt : mapDiv25314 op s od1 < m_new + 1 := by
                  have := hmap_le od1 hod1_le; omega
                let nx := step3 (i2, i1) od1
                have hnx_l2 : nx.1.length = m_new + 1 := by
                  dsimp only [nx, step3]; split <;> simp [chminList_length, hl2]
                have hnx_l1 : nx.2.length = m_new := by
                  dsimp only [nx, step3]
                  split
                  · split
                    · next hlt_dv => exact (hinner_spec _ _ i1 hl1 hlt_dv hdv_le).1
                    · exact hl1
                  · exact hl1
                have hnx_m2 : ∀ j, nx.1.getD j INF25314 ≤ i2.getD j INF25314 := by
                  intro j; dsimp only [nx, step3]
                  split
                  · exact chminList_getD_le_orig i2 _ _ j
                  · exact Nat.le_refl _
                have hnx_m1 : ∀ j, nx.2.getD j INF25314 ≤ i1.getD j INF25314 := by
                  intro j; dsimp only [nx, step3]
                  split
                  · split
                    · next hlt_dv => exact (hinner_spec _ _ i1 hl1 hlt_dv hdv_le).2.1 j
                    · exact Nat.le_refl _
                  · exact Nat.le_refl _
                obtain ⟨ol2, ol1, om2, om1, or1_u, omd1_u⟩ := ih nx.1 nx.2
                  (fun z hz => hods z (List.mem_cons_of_mem od1 hz)) hnx_l2 hnx_l1
                refine ⟨ol2, ol1, (fun j => Nat.le_trans (om2 j) (hnx_m2 j)),
                  (fun j => Nat.le_trans (om1 j) (hnx_m1 j)), ?_, ?_⟩
                · intro x hx hrx hdv_lt
                  rw [List.mem_cons] at hx
                  rcases hx with rfl | hx'
                  · refine Nat.le_trans (om2 _) ?_
                    dsimp only [nx, step3]
                    simp only [hrx, hdv_lt, decide_true, Bool.and_self, ↓reduceIte]
                    exact chminList_getD_le_val (by omega)
                  · exact or1_u x hx' hrx hdv_lt
                · intro x hx hinf na hna hnd2_le hna_dv
                  rw [List.mem_cons] at hx
                  rcases hx with rfl | hx'
                  · refine Nat.le_trans (om1 na) ?_
                    dsimp only [nx, step3]
                    have hlt_dv : mapDiv25314 op s (st.md2.getD x INF25314) < dv := by omega
                    simp only [hinf, hlt_dv, ↓reduceIte]
                    exact (hinner_spec _ _ i1 hl1 hlt_dv hdv_le).2.2 na hnd2_le hna_dv hna
                  · exact omd1_u x hx' hinf na hna hnd2_le hna_dv
            -- Instantiate `hstep3_spec` on `List.range' (s + 1) (st.m - s)`
            obtain ⟨_, _, hmd2u_mono, hmd1u_mono, hmd2u_new, hmd1u_new⟩ :=
              hstep3_spec (List.range' (s + 1) (st.m - s))
                (propR1Md2 op s m_new st).2
                md1_p
                (fun od1 hod1 => by rw [List.mem_range'] at hod1; omega)
                hmd2p_len hmd1p_spec.1
            -- Now prove all 8 conjuncts of `Simulates25314 (t + 1) (applyBlocks t s op blocks) (buildRawNext25314 ...)`!
            have hblen' := applyBlocks_length t s op blocks st.m m_new hblen hsm hnext
            refine ⟨hm_new_pos, by dsimp [buildRawNext25314]; omega, hblen', ?_, ?_, ?_, ?_, ?_⟩
            · -- (0) All elements of `(applyBlocks ...).flatten` are `< t + 1`
              intro z hz
              obtain ⟨nd, hnd, hz_nd⟩ := flatten_mem_exists_getD _ z hz
              rcases (mem_applyBlocks_iff hblen hsm hnext nd z (by omega)).mp hz_nd with
                ⟨rfl, _⟩ | ⟨od, _, _, hz_od⟩
              · omega
              · have := hlt_t z (getD_mem_flatten blocks od z hz_od); omega
            · -- (0b) `∀ na < m_new, na < st'.md1[na]`
              intro na hna_lt
              dsimp only [buildRawNext25314] at hna_lt ⊢
              rw [getD_map_range m_new _ na INF25314 hna_lt]
              split
              · next hcond =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                exact hcond.1
              · omega
            · -- (I1) `r1` invariant on `st'`
              intro nd1 u1 hnd1_ge1 hnd1_lt hu1_mem
              dsimp only [buildRawNext25314] at hnd1_lt ⊢
              have hr1_set_mid : ∀ (l : List Bool), l.length = m_new + 1 →
                  ((l.set 0 false).set m_new false).getD nd1 false = l.getD nd1 false := by
                intro l hl
                rw [getD_set_ne _ m_new nd1 false false (by omega),
                    getD_set_ne _ 0 nd1 false false (by omega)]
              rcases (mem_applyBlocks_iff hblen hsm hnext nd1 u1 (by omega)).mp hu1_mem with
                ⟨rfl, rfl⟩ | ⟨od1, hod1_le, hmap1, hu1_b⟩
              · have hcond : (1 ≤ dv && dv + 1 ≤ m_new) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
                rw [hr1_set_mid]
                · simp only [dv, hcond, ↓reduceIte]
                  exact getD_set_eq _ _ true false (by omega)
                · simp only [dv, hcond, ↓reduceIte, List.length_set]; exact hr1p_len
              · have hod1_pos : 1 ≤ od1 := by
                  cases od1 with
                  | zero =>
                    have : mapDiv25314 op s 0 = 0 := by cases op <;> simp [mapDiv25314]
                    omega
                  | succ _ => omega
                have hod1_lt : od1 < st.m := hod_lt_m od1 hod1_le (by omega)
                have hr1_old := hI1 od1 u1 hod1_pos hod1_lt hu1_b
                have hr1_prop := hr1p_prop od1 hod1_le hr1_old
                rw [hmap1] at hr1_prop
                rw [hr1_set_mid]
                · split
                  · by_cases heq : newDv25314 op s = nd1
                    · subst heq; exact getD_set_eq _ _ true false (by omega)
                    · rw [getD_set_ne _ (newDv25314 op s) nd1 true false heq]; exact hr1_prop
                  · exact hr1_prop
                · split <;> simp [hr1p_len]
            · -- (I2) `md2` invariant on `st'`
              intro nd2 nd1 u1 u2 hu12 hnd2_lt hnd1_lt hu2_mem hu1_mem
              dsimp only [buildRawNext25314] at hnd1_lt ⊢
              rw [getD_map_range (m_new + 1) _ nd1 INF25314 (by omega)]
              have hne_end : (nd1 == 0 || nd1 == m_new) = false := by
                simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega
              simp only [hne_end, Bool.false_eq_true, ↓reduceIte]
              -- Suffices to show `(updateNew25314 ...).1.getD nd1 INF25314 ≤ nd2` (since `nd2 < nd1`)!
              suffices hle_u :
                  (updateNew25314 op s st (propR1Md2 op s m_new st).2 md1_p).1.getD nd1 INF25314 ≤ nd2 by
                have hlt_d :
                    (updateNew25314 op s st (propR1Md2 op s m_new st).2 md1_p).1.getD nd1 INF25314 < nd1 :=
                  by omega
                dsimp only [md1_p] at hlt_d hle_u
                simp only [hlt_d, ↓reduceIte]
                exact hle_u
              change (((List.range' (s + 1) (st.m - s)).foldl step3 ((propR1Md2 op s m_new st).2, md1_p)).1).getD nd1 INF25314 ≤ nd2
              rcases (mem_applyBlocks_iff hblen hsm hnext nd1 u1 (by omega)).mp hu1_mem with
                ⟨rfl, _⟩ | ⟨od1, hod1_le, hmap1, hu1_b⟩
              · -- Impossible: `u1 = t`, while `u2 > u1 = t` is in `blocks'`, contradicting `z ≤ t`!
                rcases (mem_applyBlocks_iff hblen hsm hnext nd2 u2 (by omega)).mp hu2_mem with
                  ⟨rfl, _⟩ | ⟨od2, _, _, hu2_b⟩
                · omega
                · have := hlt_t u2 (getD_mem_flatten blocks od2 u2 hu2_b); omega
              · have hod1_lt : od1 < st.m := hod_lt_m od1 hod1_le (by omega)
                rcases (mem_applyBlocks_iff hblen hsm hnext nd2 u2 (by omega)).mp hu2_mem with
                  ⟨rfl, rfl⟩ | ⟨od2, hod2_le, hmap2, hu2_b⟩
                · -- `u2 = t` (`nd2 = dv < nd1`): then `s < od1`!
                  have hs_lt_od1 : s < od1 := by
                    cases op with
                    | F => simp [newDv25314, mapDiv25314] at hnd2_lt hmap1; split at hmap1 <;> omega
                    | L => simp [newDv25314, mapDiv25314] at hnd2_lt hmap1; omega
                    | R => simp [newDv25314, mapDiv25314] at hnd2_lt hmap1; omega
                    | M => simp [newDv25314, mapDiv25314] at hnd2_lt hmap1; split at hmap1 <;> omega
                  have hod1_pos : 1 ≤ od1 := by omega
                  have hr1_old := hI1 od1 u1 hod1_pos hod1_lt hu1_b
                  have hod1_in : od1 ∈ List.range' (s + 1) (st.m - s) :=
                    List.mem_range'.mpr ⟨od1 - (s + 1), by omega, by omega⟩
                  have hnew := hmd2u_new od1 hod1_in hr1_old (by rw [hmap1]; exact hnd2_lt)
                  rwa [hmap1] at hnew
                · -- Both `u2, u1` were already in `blocks` at `od2 < od1`
                  have hod2_lt_od1 : od2 < od1 := by
                    cases op with
                    | F => simp [mapDiv25314] at hmap2 hmap1; split at hmap2 <;> split at hmap1 <;> omega
                    | L => simp [mapDiv25314] at hmap2 hmap1; omega
                    | R => simp [mapDiv25314] at hmap2 hmap1; omega
                    | M => simp [mapDiv25314] at hmap2 hmap1; split at hmap2 <;> split at hmap1 <;> omega
                  have hmd2_old := hI2 od2 od1 u1 u2 hu12 hod2_lt_od1 hod1_lt hu2_b hu1_b
                  have hmd2_inf : st.md2.getD od1 INF25314 < INF25314 := by omega
                  have hmap_mono : mapDiv25314 op s (st.md2.getD od1 INF25314) ≤ nd2 := by
                    rw [← hmap2]
                    cases op with
                    | F => dsimp only [mapDiv25314]; split <;> split <;> omega
                    | L => simpa [mapDiv25314] using hmd2_old
                    | R => simpa [mapDiv25314] using hmd2_old
                    | M => dsimp only [mapDiv25314]; split <;> split <;> omega
                  have hprop := hmd2p_prop od1 hod1_le hmd2_inf (by rw [hmap1]; omega)
                  rw [hmap1] at hprop
                  exact Nat.le_trans (hmd2u_mono nd1) (Nat.le_trans hprop hmap_mono)
            · -- (I3) `md1` invariant on `st'`
              intro na nd2 nd1 u1 u2 u3 hu12 hu23 hnd2_na hna_lt hnd1_lt hu2_mem hord
              dsimp only [buildRawNext25314] at hna_lt hnd1_lt ⊢
              rw [getD_map_range m_new _ na INF25314 hna_lt]
              have hna_lt_nd1 : na < nd1 := by
                obtain ⟨nd3, h1, hc⟩ := hord
                rcases hc with ⟨h2, _, _⟩ | ⟨rfl, _⟩ <;> omega
              suffices hle_u :
                  (updateNew25314 op s st (propR1Md2 op s m_new st).2 md1_p).2.getD na INF25314 ≤ nd1 by
                have hgt_na :
                    na < (updateNew25314 op s st (propR1Md2 op s m_new st).2 md1_p).2.getD na INF25314 := by
                  change na < (((List.range' (s + 1) (st.m - s)).foldl step3 ((propR1Md2 op s m_new st).2, md1_p)).2).getD na INF25314
                  have hp_gt : ∀ (ns : List Nat) (acc : List Nat),
                      acc.length = m_new →
                      (∀ j < m_new, j < acc.getD j INF25314) →
                      (∀ j < m_new, j < (ns.foldl md1_step1 acc).getD j INF25314) := by
                    intro ns
                    induction ns with
                    | nil => intro acc _ h; exact h
                    | cons x ns' ih_ns =>
                      intro acc hl h
                      have hl' : (md1_step1 acc x).length = m_new := by
                        dsimp only [md1_step1]; split
                        · split <;> simp [chminList_length, hl]
                        · exact hl
                      refine ih_ns (md1_step1 acc x) hl' fun j hj => ?_
                      dsimp only [md1_step1]
                      split
                      · split
                        · next hlt_x =>
                          unfold chminList
                          by_cases hxj : x = j
                          · subst hxj; rw [getD_set_eq acc x _ INF25314 (by omega)]
                            exact Nat.lt_min.mpr ⟨h x hj, hlt_x⟩
                          · rw [getD_set_ne acc x j _ INF25314 hxj]; exact h j hj
                        · exact h j hj
                      · exact h j hj
                  have hmd1p_gt : ∀ j < m_new, j < md1_p.getD j INF25314 := by
                    refine hp_gt (List.range m_new) (List.replicate m_new INF25314) (by simp) ?_
                    intro j hj
                    have hget_rep : ∀ m0 k, k < m0 → (List.replicate m0 INF25314).getD k INF25314 = INF25314 := by
                      intro m0; induction m0 with
                      | zero => intro _ hk; omega
                      | succ m0' ihm =>
                        intro k hk; cases k with
                        | zero => rfl
                        | succ k' => exact ihm k' (by omega)
                    rw [hget_rep m_new j hj]; omega
                  have hu_gt : ∀ (ods : List Nat) (i2 i1 : List Nat),
                      (∀ od1 ∈ ods, s < od1) →
                      i1.length = m_new →
                      (∀ j < m_new, j < i1.getD j INF25314) →
                      ∀ j < m_new, j < (ods.foldl step3 (i2, i1)).2.getD j INF25314 := by
                    intro ods
                    induction ods with
                    | nil => intro _ _ _ _ h; exact h
                    | cons od1 ods' ih_o =>
                      intro i2 i1 hods hl1 h
                      have hs_lt : s < od1 := hods od1 List.mem_cons_self
                      have hdv_le_nd1 : dv ≤ mapDiv25314 op s od1 := by
                        cases op <;> simp [dv, newDv25314, mapDiv25314] <;> (try split) <;> omega
                      have hnx_l1 : (step3 (i2, i1) od1).2.length = m_new := by
                        dsimp only [step3]; split
                        · split
                          · next hlt_dv => exact (hinner_spec _ _ i1 hl1 hlt_dv hdv_le).1
                          · exact hl1
                        · exact hl1
                      refine ih_o (step3 (i2, i1) od1).1 (step3 (i2, i1) od1).2
                        (fun z hz => hods z (List.mem_cons_of_mem od1 hz)) hnx_l1 ?_
                      intro j hj; dsimp only [step3]
                      split
                      · split
                        · next hlt_dv =>
                          have hin_gt : ∀ (xs : List Nat) (a : List Nat),
                              (∀ x ∈ xs, x < mapDiv25314 op s od1) →
                              a.length = m_new →
                              (∀ q < m_new, q < a.getD q INF25314) →
                              ∀ q < m_new, q < (xs.foldl (fun a_acc x => chminList a_acc x (mapDiv25314 op s od1)) a).getD q INF25314 := by
                            intro xs
                            induction xs with
                            | nil => intro a _ _ ha; exact ha
                            | cons x xs' ihx =>
                              intro a hxs hal ha
                              refine ihx _ (fun z hz => hxs z (List.mem_cons_of_mem x hz))
                                (by simp [chminList_length, hal]) ?_
                              intro q hq; unfold chminList
                              by_cases hxq : x = q
                              · subst hxq; rw [getD_set_eq a x _ INF25314 (by omega)]
                                exact Nat.lt_min.mpr ⟨ha x hq, hxs x List.mem_cons_self⟩
                              · rw [getD_set_ne a x q _ INF25314 hxq]; exact ha q hq
                          exact hin_gt (List.range' _ _) i1
                            (fun x hx => by rw [List.mem_range'] at hx; omega) hl1 h j hj
                        · exact h j hj
                      · exact h j hj
                  exact hu_gt (List.range' (s + 1) (st.m - s)) _ md1_p
                    (fun od1 hod1 => by rw [List.mem_range'] at hod1; omega)
                    hmd1p_spec.1 hmd1p_gt na hna_lt
                have hlt_m :
                    (updateNew25314 op s st (propR1Md2 op s m_new st).2 md1_p).2.getD na INF25314 < m_new :=
                  by omega
                have hcond_v : (na < (updateNew25314 op s st (propR1Md2 op s m_new st).2 md1_p).2.getD na INF25314 &&
                    (updateNew25314 op s st (propR1Md2 op s m_new st).2 md1_p).2.getD na INF25314 < m_new) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨hgt_na, hlt_m⟩
                dsimp only [md1_p] at hcond_v hle_u
                simp only [hcond_v, ↓reduceIte]
                exact hle_u
              change (((List.range' (s + 1) (st.m - s)).foldl step3 ((propR1Md2 op s m_new st).2, md1_p)).2).getD na INF25314 ≤ nd1
              -- Now prove `md1_u[na] ≤ nd1` using `inOrderAfter_preimage`!
              have hu2_pre := (mem_applyBlocks_iff hblen hsm hnext nd2 u2 (by omega)).mp hu2_mem
              have hu3_le_t : u3 ≤ t := by
                obtain ⟨nd3, _, hc⟩ := hord
                rcases hc with ⟨_, hu3_m, _⟩ | ⟨hnd3_eq, ⟨p1, p2, p3, he⟩⟩
                · rcases (mem_applyBlocks_iff hblen hsm hnext nd3 u3 (by omega)).mp hu3_m with
                    ⟨rfl, _⟩ | ⟨od3, _, _, hu3_b⟩
                  · omega
                  · have := hlt_t u3 (getD_mem_flatten blocks od3 u3 hu3_b); omega
                · subst nd3
                  have hu3_m : u3 ∈ (applyBlocks t s op blocks).getD nd1 [] := by rw [he]; simp
                  rcases (mem_applyBlocks_iff hblen hsm hnext nd1 u3 (by omega)).mp hu3_m with
                    ⟨rfl, _⟩ | ⟨od3, _, _, hu3_b⟩
                  · omega
                  · have := hlt_t u3 (getD_mem_flatten blocks od3 u3 hu3_b); omega
              have hu2_lt_t : u2 < t := by omega
              have hu1_lt_t : u1 < t := by omega
              rcases hu2_pre with ⟨rfl, _⟩ | ⟨od2, hod2_le, hmap2, hu2_b⟩
              · omega
              have hod2_oa : od2 ≤ slotSrc25314 op s na := by
                rw [← hmap2] at hnd2_na
                cases op with
                | F => simp [mapDiv25314, slotSrc25314] at hnd2_na ⊢; split at hnd2_na <;> split <;> omega
                | L => simpa [mapDiv25314, slotSrc25314] using hnd2_na
                | R => simpa [mapDiv25314, slotSrc25314] using hnd2_na
                | M => simp [mapDiv25314, slotSrc25314] at hnd2_na ⊢; split at hnd2_na <;> split <;> omega
              have hoa_lt_m : slotSrc25314 op s na < st.m := by
                cases op with
                | F => obtain ⟨_, _⟩ := nextSlotCount_F hnext; simp [slotSrc25314]; split <;> omega
                | L => simp [nextSlotCount] at hnext; simp [slotSrc25314]; omega
                | R => simp [nextSlotCount] at hnext; simp [slotSrc25314]; omega
                | M => simp [nextSlotCount] at hnext; simp [slotSrc25314]; split <;> omega
              rcases inOrderAfter_preimage hblen hsm hnext hlt_t hna_lt hnd1_lt hu1_lt_t hu3_le_t hord with
                ⟨hu3_lt_t, od1, hod1_lt, hmap1, hord_old⟩ |
                ⟨rfl, hna_dv, od1, hs_lt_od1, hod1_lt, hmap1, hu1_b⟩
              · -- Case A (`u3 < t`): propagated from `st.md1[oa] ≤ od1` via Phase 2!
                have hmd1_old := hI3 (slotSrc25314 op s na) od2 od1 u1 u2 u3
                  hu12 hu23 hod2_oa hoa_lt_m hod1_lt hu2_b hord_old
                have hinf : st.md1.getD (slotSrc25314 op s na) INF25314 < INF25314 := by omega
                have hmap_mono : mapDiv25314 op s (st.md1.getD (slotSrc25314 op s na) INF25314) ≤ nd1 := by
                  rw [← hmap1]
                  cases op with
                  | F => dsimp only [mapDiv25314]; split <;> split <;> omega
                  | L => simpa [mapDiv25314] using hmd1_old
                  | R => simpa [mapDiv25314] using hmd1_old
                  | M => dsimp only [mapDiv25314]; split <;> split <;> omega
                have hna_lt_mapped : na < mapDiv25314 op s (st.md1.getD (slotSrc25314 op s na) INF25314) := by
                  have hoa_gt := hmd1_gt (slotSrc25314 op s na) hoa_lt_m
                  cases op with
                  | F =>
                    dsimp only [mapDiv25314, slotSrc25314] at hoa_gt ⊢
                    by_cases hnas : na < s
                    · simp only [hnas, ↓reduceIte] at hoa_gt ⊢
                      have hnb : ¬ (st.md1.getD na INF25314 ≤ s) := by
                        intro hle_s
                        apply hnot_blocked
                        simp only [slotBlocked25314, List.any_eq_true, List.mem_range, decide_eq_true_eq]
                        exact ⟨na, hnas, hle_s⟩
                      split <;> omega
                    · simp only [hnas, ↓reduceIte] at hoa_gt ⊢
                      split <;> omega
                  | L => simpa [mapDiv25314, slotSrc25314] using hoa_gt
                  | R => simpa [mapDiv25314, slotSrc25314] using hoa_gt
                  | M =>
                    dsimp only [mapDiv25314, slotSrc25314] at hoa_gt ⊢
                    by_cases hnas : na ≤ s <;>
                      simp only [hnas, ↓reduceIte] at hoa_gt ⊢ <;>
                      split <;> omega
                have hprop := hmd1p_spec.2 na hna_lt hinf hna_lt_mapped
                exact Nat.le_trans (hmd1u_mono na) (Nat.le_trans hprop hmap_mono)
              · -- Case B (`u3 = t`, `na < dv`, `s < od1 < st.m`):
                have hod2_lt_od1 : od2 < od1 := by
                  cases op <;> simp [newDv25314, mapDiv25314] at hmap2 hna_dv <;>
                    (try split at hmap2) <;> omega
                have hmd2_old := hI2 od2 od1 u1 u2 hu12 hod2_lt_od1 hod1_lt hu2_b hu1_b
                have hinf : st.md2.getD od1 INF25314 < INF25314 := by omega
                have hnd2_le_na : mapDiv25314 op s (st.md2.getD od1 INF25314) ≤ na := by
                  have : mapDiv25314 op s (st.md2.getD od1 INF25314) ≤ nd2 := by
                    rw [← hmap2]
                    cases op <;> dsimp only [mapDiv25314] <;> (try split) <;> (try split) <;> omega
                  omega
                have hod1_in : od1 ∈ List.range' (s + 1) (st.m - s) :=
                  List.mem_range'.mpr ⟨od1 - (s + 1), by omega, by omega⟩
                have hnew := hmd1u_new od1 hod1_in hinf na hna_lt hnd2_le_na hna_dv
                rwa [hmap1] at hnew


/-! ### 4. Tagged Weaving (`tagWeave`) and `Avoids25314` Soundness -/

/-- Tagged interleaving of `blocks` (`(false, d, x)`) and `ss` (`(true, a, y)`). -/
def tagWeave : Nat → List (List Nat) → List (List Nat) → List (Bool × Nat × Nat)
  | d, [b0], [] => b0.map fun x => (false, d, x)
  | d, b :: bs, s :: ss =>
    (b.map fun x => (false, d, x)) ++
    (s.map fun y => (true, d, y)) ++
    tagWeave (d + 1) bs ss
  | _, _, _ => []

private theorem tagWeave_map_val :
    ∀ (k : Nat) (blocks ss : List (List Nat)),
      blocks.length = ss.length + 1 →
      (tagWeave k blocks ss).map (fun e => e.2.2) = weaveBlocks blocks ss
  | _, [], _, h => by simp at h
  | k, [b0], [], _ => by
    simp only [tagWeave, weaveBlocks, List.map_map]
    exact List.map_id b0
  | _, [_], _ :: _, h => by simp at h
  | _, _ :: _ :: _, [], h => by simp at h
  | k, b :: b1 :: bs, s :: ss, h => by
    have ih := tagWeave_map_val (k + 1) (b1 :: bs) ss (by simp at h ⊢; omega)
    simp only [tagWeave, weaveBlocks, List.map_append, List.map_map]
    rw [ih]
    have e1 : List.map ((fun e : Bool × Nat × Nat => e.2.2) ∘ fun x => (false, k, x)) b = b :=
      List.map_id b
    have e2 : List.map ((fun e : Bool × Nat × Nat => e.2.2) ∘ fun y => (true, k, y)) s = s :=
      List.map_id s
    rw [e1, e2]

private theorem tagWeave_mem_inv :
    ∀ (k : Nat) (blocks ss : List (List Nat)) (flag : Bool) (idx val : Nat),
      blocks.length = ss.length + 1 →
      (flag, idx, val) ∈ tagWeave k blocks ss →
      k ≤ idx ∧
      (flag = false → idx - k < blocks.length ∧ val ∈ blocks.getD (idx - k) []) ∧
      (flag = true → idx - k < ss.length ∧ val ∈ ss.getD (idx - k) [])
  | _, [], _, _, _, _, h, _ => by simp at h
  | k, [b0], [], flag, idx, val, _, hm => by
    simp only [tagWeave, List.mem_map] at hm
    obtain ⟨x, hx, heq⟩ := hm
    injection heq with ef er; injection er with ei ev
    subst ef ei ev
    exact ⟨Nat.le_refl k, (fun _ => ⟨by simp, by simpa using hx⟩), (fun hf => nomatch hf)⟩
  | _, [_], _ :: _, _, _, _, h, _ => by simp at h
  | _, _ :: _ :: _, [], _, _, _, h, _ => by simp at h
  | k, b :: b1 :: bs, s :: ss, flag, idx, val, hlen, hm => by
    simp only [tagWeave, List.mem_append, List.mem_map] at hm
    rcases hm with (⟨x, hx, heq⟩ | ⟨y, hy, heq⟩) | hrest
    · injection heq with ef er; injection er with ei ev; subst ef ei ev
      exact ⟨Nat.le_refl k, (fun _ => ⟨by simp, by simpa using hx⟩), (fun hf => nomatch hf)⟩
    · injection heq with ef er; injection er with ei ev; subst ef ei ev
      exact ⟨Nat.le_refl k, (fun hf => nomatch hf), (fun _ => ⟨by simp, by simpa using hy⟩)⟩
    · obtain ⟨hge, hfb, hfs⟩ := tagWeave_mem_inv (k + 1) (b1 :: bs) ss flag idx val
        (by simp at hlen ⊢; omega) hrest
      have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
      refine ⟨by omega, fun hf => ?_, fun ht => ?_⟩
      · obtain ⟨h1, h2⟩ := hfb hf
        exact ⟨by simp at h1 ⊢; omega, by rw [hsub]; simpa using h2⟩
      · obtain ⟨h1, h2⟩ := hfs ht
        exact ⟨by simp at h1 ⊢; omega, by rw [hsub]; simpa using h2⟩

private theorem subseq2_append {α : Type} {A B p1 p2 p3 : List α} {t1 t2 : α}
    (h : A ++ B = p1 ++ [t1] ++ p2 ++ [t2] ++ p3) :
    (∃ q1 q2 q3, A = q1 ++ [t1] ++ q2 ++ [t2] ++ q3) ∨
    (∃ q1 q2 q3, B = q1 ++ [t1] ++ q2 ++ [t2] ++ q3) ∨
    (t1 ∈ A ∧ t2 ∈ B) := by
  induction A generalizing p1 with
  | nil =>
    exact Or.inr (Or.inl ⟨p1, p2, p3, by simpa [List.append_assoc] using h⟩)
  | cons a as ih =>
    cases p1 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      -- Now `as ++ B = p2 ++ (a2 :: p3)` (`a2 = t2`). Check whether `t2` lands in `as` or `B`!
      have aux : ∀ (l q2 : List α), l ++ B = q2 ++ (t2 :: p3) →
          (∃ r2 r3, l = r2 ++ [t2] ++ r3) ∨ t2 ∈ B := by
        intro l
        induction l with
        | nil =>
          intro q2 he; simp only [List.nil_append] at he; rw [he]; exact Or.inr (by simp)
        | cons x xs ih2 =>
          intro q2 he
          cases q2 with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
            obtain ⟨rfl, _⟩ := he; exact Or.inl ⟨[], xs, rfl⟩
          | cons y ys =>
            simp only [List.cons_append, List.cons.injEq] at he
            rcases ih2 ys he.2 with ⟨r2, r3, hxs⟩ | hb
            · exact Or.inl ⟨x :: r2, r3, by simp [hxs]⟩
            · exact Or.inr hb
      rcases aux as p2 (by simpa [List.append_assoc] using hrest) with ⟨r2, r3, has⟩ | hb
      · exact Or.inl ⟨[], r2, r3, by simp [has]⟩
      · exact Or.inr (Or.inr ⟨List.mem_cons_self, hb⟩)
    | cons x xs =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hrest⟩ := h
      rcases ih (by simpa [List.append_assoc] using hrest) with
        ⟨q1, q2, q3, has⟩ | hB | ⟨ha, hb⟩
      · exact Or.inl ⟨a :: q1, q2, q3, by simp [has]⟩
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr ⟨List.mem_cons_of_mem a ha, hb⟩)

private theorem subseq2_map_inv {α β : Type} {f : α → β} {l : List α} {p1 p2 p3 : List β} {y1 y2 : β}
    (h : l.map f = p1 ++ [y1] ++ p2 ++ [y2] ++ p3) :
    ∃ x1 x2 q1 q2 q3, f x1 = y1 ∧ f x2 = y2 ∧ l = q1 ++ [x1] ++ q2 ++ [x2] ++ q3 := by
  induction l generalizing p1 with
  | nil =>
    have hlen := congrArg List.length h; simp at hlen
  | cons a as ih =>
    cases p1 with
    | nil =>
      simp only [List.map_cons, List.nil_append, List.cons_append, List.cons.injEq] at h
      obtain ⟨ef1, hrest⟩ := h
      have aux : ∀ (xs : List α) (r2 : List β), xs.map f = r2 ++ (y2 :: p3) →
          ∃ x2 s2 s3, f x2 = y2 ∧ xs = s2 ++ [x2] ++ s3 := by
        intro xs
        induction xs with
        | nil => intro r2 he; have hl := congrArg List.length he; simp at hl
        | cons c cs ih2 =>
          intro r2 he
          cases r2 with
          | nil =>
            simp only [List.map_cons, List.nil_append, List.cons.injEq] at he
            exact ⟨c, [], cs, he.1, rfl⟩
          | cons d ds =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at he
            obtain ⟨x2, s2, s3, fx2, hcs⟩ := ih2 ds he.2
            exact ⟨x2, c :: s2, s3, fx2, by simp [hcs]⟩
      obtain ⟨x2, s2, s3, fx2, has⟩ := aux as p2 (by simpa [List.append_assoc] using hrest)
      exact ⟨a, x2, [], s2, s3, ef1, fx2, by simp [has]⟩
    | cons b bs =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨x1, x2, q1, q2, q3, fx1, fx2, has⟩ := ih (by simpa [List.append_assoc] using h.2)
      exact ⟨x1, x2, a :: q1, q2, q3, fx1, fx2, by simp [has]⟩

private theorem tagWeave_order :
    ∀ (k : Nat) (blocks ss : List (List Nat)) (p1 p2 p3 : List (Bool × Nat × Nat))
      (t1 t2 : Bool × Nat × Nat),
      blocks.length = ss.length + 1 →
      tagWeave k blocks ss = p1 ++ [t1] ++ p2 ++ [t2] ++ p3 →
      (t1.1 = false → t2.1 = true → t1.2.1 ≤ t2.2.1) ∧
      (t1.1 = true → t2.1 = false → t1.2.1 < t2.2.1) ∧
      (t1.1 = false → t2.1 = false →
        t1.2.1 < t2.2.1 ∨
        (t1.2.1 = t2.2.1 ∧ AppearsBefore t1.2.2 t2.2.2 (blocks.getD (t2.2.1 - k) [])))
  | _, [], _, _, _, _, _, _, hlen, _ => by simp at hlen
  | k, [b0], [], p1, p2, p3, t1, t2, _, heq => by
    simp only [tagWeave] at heq
    obtain ⟨x1, x2, q1, q2, q3, e1, e2, hb0⟩ := subseq2_map_inv heq
    subst e1 e2
    refine ⟨(fun _ h => nomatch h), (fun h _ => nomatch h), fun _ _ => Or.inr ⟨rfl, ?_⟩⟩
    simp only [Nat.sub_self, List.getD_cons_zero]
    exact ⟨q1, q2, q3, hb0⟩
  | _, [_], _ :: _, _, _, _, _, _, hlen, _ => by simp at hlen
  | _, _ :: _ :: _, [], _, _, _, _, _, hlen, _ => by simp at hlen
  | k, b :: b1 :: bs, s :: ss, p1, p2, p3, t1, t2, hlen, heq => by
    have hlen' : (b1 :: bs).length = ss.length + 1 := by simp at hlen ⊢; omega
    simp only [tagWeave] at heq
    have heq_assoc : ((b.map fun x => (false, k, x)) ++ (s.map fun y => (true, k, y))) ++
        tagWeave (k + 1) (b1 :: bs) ss = p1 ++ [t1] ++ p2 ++ [t2] ++ p3 := by
      simpa [List.append_assoc] using heq
    rcases subseq2_append heq_assoc with ⟨q1, q2, q3, hBS⟩ | ⟨q1, q2, q3, hRest⟩ | ⟨ht1_BS, ht2_Rest⟩
    · rcases subseq2_append hBS with ⟨r1, r2, r3, hB⟩ | ⟨r1, r2, r3, hS⟩ | ⟨ht1_B, ht2_S⟩
      · obtain ⟨x1, x2, u1, u2, u3, e1, e2, hb⟩ := subseq2_map_inv hB
        subst e1 e2
        refine ⟨(fun _ h => nomatch h), (fun h _ => nomatch h), fun _ _ => Or.inr ⟨rfl, ?_⟩⟩
        simp only [Nat.sub_self, List.getD_cons_zero]
        exact ⟨u1, u2, u3, hb⟩
      · obtain ⟨y1, y2, _, _, _, e1, e2, _⟩ := subseq2_map_inv hS
        subst e1 e2
        exact ⟨(fun h _ => nomatch h), (fun _ h => nomatch h), (fun h _ => nomatch h)⟩
      · rw [List.mem_map] at ht1_B ht2_S
        obtain ⟨x1, _, rfl⟩ := ht1_B
        obtain ⟨y2, _, rfl⟩ := ht2_S
        exact ⟨(fun _ _ => Nat.le_refl k), (fun h _ => nomatch h), (fun _ h => nomatch h)⟩
    · obtain ⟨o1, o2, o3⟩ := tagWeave_order (k + 1) (b1 :: bs) ss q1 q2 q3 t1 t2 hlen' hRest
      refine ⟨o1, o2, fun hf1 hf2 => ?_⟩
      rcases o3 hf1 hf2 with hlt | ⟨heq_i, hab⟩
      · exact Or.inl hlt
      · refine Or.inr ⟨heq_i, ?_⟩
        have ht2_mem : t2 ∈ tagWeave (k + 1) (b1 :: bs) ss := by rw [hRest]; simp
        obtain ⟨hge_k1, _, _⟩ := tagWeave_mem_inv (k + 1) (b1 :: bs) ss t2.1 t2.2.1 t2.2.2 hlen'
          (by rcases t2 with ⟨_, _, _⟩; exact ht2_mem)
        have hsub : t2.2.1 - k = (t2.2.1 - (k + 1)) + 1 := by omega
        rw [hsub, List.getD_cons_succ]
        exact hab
    · obtain ⟨hge_k1, _, _⟩ := tagWeave_mem_inv (k + 1) (b1 :: bs) ss t2.1 t2.2.1 t2.2.2 hlen'
        (by rcases t2 with ⟨_, _, _⟩; exact ht2_Rest)
      rw [List.mem_append, List.mem_map, List.mem_map] at ht1_BS
      rcases ht1_BS with ⟨x1, _, rfl⟩ | ⟨y1, _, rfl⟩
      · exact ⟨(fun _ _ => by dsimp; omega), (fun h _ => nomatch h), (fun _ _ => Or.inl (by dsimp; omega))⟩
      · exact ⟨(fun h _ => nomatch h), (fun _ _ => by dsimp; omega), (fun h _ => nomatch h)⟩

private theorem hasSubseq5_map_inv {α β : Type} {f : α → β} {l : List α} {b e c a d : β}
    (h : HasSubseq5 b e c a d (l.map f)) :
    ∃ t1 t2 t3 t4 t5 q1 q2 q3 q4 q5 q6,
      f t1 = b ∧ f t2 = e ∧ f t3 = c ∧ f t4 = a ∧ f t5 = d ∧
      l = q1 ++ [t1] ++ q2 ++ [t2] ++ q3 ++ [t3] ++ q4 ++ [t4] ++ q5 ++ [t5] ++ q6 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, heq⟩ := h
  have split1 : ∀ {xs : List α} {r1 r2 : List β} {y : β},
      xs.map f = r1 ++ [y] ++ r2 →
      ∃ u s1 s2, f u = y ∧ xs = s1 ++ [u] ++ s2 ∧ s1.map f = r1 ∧ s2.map f = r2 := by
    intro xs
    induction xs with
    | nil => intros _ _ _ he; have hl := congrArg List.length he; simp at hl
    | cons x xs' ih =>
      intro r1 r2 y he
      cases r1 with
      | nil =>
        simp only [List.map_cons, List.nil_append, List.cons_append, List.cons.injEq] at he
        exact ⟨x, [], xs', he.1, rfl, rfl, he.2⟩
      | cons z zs =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at he
        obtain ⟨u, s1, s2, fu, hxs', hm1, hm2⟩ := ih (by simpa [List.append_assoc] using he.2)
        exact ⟨u, x :: s1, s2, fu, by simp [hxs'], by simp [he.1, hm1], hm2⟩
  have heq1 : l.map f = p1 ++ [b] ++ (p2 ++ [e] ++ p3 ++ [c] ++ p4 ++ [a] ++ p5 ++ [d] ++ p6) := by
    simpa [List.append_assoc] using heq
  obtain ⟨t1, q1, rem1, ft1, hl1, _, hm1⟩ := split1 heq1
  obtain ⟨t2, q2, rem2, ft2, hrem1, _, hm2⟩ :=
    split1 (r1 := p2) (y := e) (r2 := p3 ++ [c] ++ p4 ++ [a] ++ p5 ++ [d] ++ p6)
      (by simpa [List.append_assoc] using hm1)
  obtain ⟨t3, q3, rem3, ft3, hrem2, _, hm3⟩ :=
    split1 (r1 := p3) (y := c) (r2 := p4 ++ [a] ++ p5 ++ [d] ++ p6)
      (by simpa [List.append_assoc] using hm2)
  obtain ⟨t4, q4, rem4, ft4, hrem3, _, hm4⟩ :=
    split1 (r1 := p4) (y := a) (r2 := p5 ++ [d] ++ p6)
      (by simpa [List.append_assoc] using hm3)
  obtain ⟨t5, q5, q6, ft5, hrem4, _, _⟩ :=
    split1 (r1 := p5) (y := d) (r2 := p6)
      (by simpa [List.append_assoc] using hm4)
  rw [hrem4] at hrem3; rw [hrem3] at hrem2; rw [hrem2] at hrem1; rw [hrem1] at hl1
  exact ⟨t1, t2, t3, t4, t5, q1, q2, q3, q4, q5, q6, ft1, ft2, ft3, ft4, ft5,
    by simpa [List.append_assoc] using hl1⟩

private theorem nodup_unique_slot_idx :
    ∀ (ss : List (List Nat)) (i j x : Nat),
      ss.flatten.Nodup → i < ss.length → j < ss.length →
      x ∈ ss.getD i [] → x ∈ ss.getD j [] → i = j
  | [], _, _, _, _, hi, _, _, _ => absurd hi (by simp)
  | _ :: _, 0, 0, _, _, _, _, _, _ => rfl
  | u :: rs, 0, j + 1, x, hnd, _, hj, hxi, hxj => by
    have hsp := List.nodup_append.mp (by rwa [List.flatten_cons] at hnd)
    have hxr : x ∈ rs.flatten := getD_mem_flatten rs j x hxj
    exact absurd rfl (hsp.2.2 x hxi x hxr)
  | u :: rs, i + 1, 0, x, hnd, hi, _, hxi, hxj => by
    have hsp := List.nodup_append.mp (by rwa [List.flatten_cons] at hnd)
    have hxr : x ∈ rs.flatten := getD_mem_flatten rs i x hxi
    exact absurd rfl (hsp.2.2 x hxj x hxr)
  | u :: rs, i + 1, j + 1, x, hnd, hi, hj, hxi, hxj => by
    have hsp := List.nodup_append.mp (by rwa [List.flatten_cons] at hnd)
    have eq := nodup_unique_slot_idx rs i j x hsp.2.1 (by simp at hi; omega) (by simp at hj; omega)
      hxi hxj
    omega

/-- Key simulation safety theorem: from any `Simulates25314 t blocks st` with `t ≤ d`,
no accepted suffix trace can create an occurrence `(b, e, c, a, d)` of `25314` (`a < b < c < d < e`). -/
private theorem not_hasSubseq5_of_simulates {K : Nat} (hK : K + 1 < INF25314) :
    ∀ (moves : List Move25314) (t : Nat) (blocks : List (List Nat)) (st : RawState25314)
      (ss : List (List Nat)) (a b c d e : Nat),
      Simulates25314 t blocks st →
      st.m ≤ K →
      rawAcceptsFrom K st moves = true →
      evalSlots t st.m moves = some ss →
      t ≤ d → a < b → b < c → c < d → d < e →
      ¬ HasSubseq5 b e c a d (weaveBlocks blocks ss)
  | [], _, _, _, _, _, _, _, _, _, _, _, hacc, _, _, _, _, _, _ => by
    simp [rawAcceptsFrom] at hacc
  | [mv], t, blocks, st, ss, a, b, c, d, e, hsim, _, hacc, hev, htd, _, _, _, hde => by
    obtain ⟨_, _, hblen, hlt_t, _, _, _, _⟩ := hsim
    obtain ⟨_, hslen, _, hflen, _, hsmem⟩ := evalSlots_spec [mv] t st.m ss hev
    intro hsub5
    obtain ⟨p1, p2, p3, p4, p5, p6, heq⟩ := hsub5
    have he_in : e ∈ weaveBlocks blocks ss := by rw [heq]; simp
    -- Every element of `weaveBlocks blocks ss` is in `blocks.flatten` (`< t`) or `ss.flatten` (`< t + 1`)!
    have hmem_weave : ∀ (bs slots : List (List Nat)) (z : Nat),
        bs.length = slots.length + 1 → z ∈ weaveBlocks bs slots →
        z ∈ bs.flatten ∨ z ∈ slots.flatten := by
      intro bs
      induction bs with
      | nil => intros _ _ hl; simp at hl
      | cons b0 bs' ih =>
        intro slots z hl hz
        cases slots with
        | nil =>
          have hbs' : bs' = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons, List.length_nil] at hl; omega)
          subst hbs'
          simp only [weaveBlocks] at hz
          exact Or.inl (by rw [List.flatten_cons, List.mem_append]; exact Or.inl hz)
        | cons s0 ss' =>
          cases bs' with
          | nil => simp at hl
          | cons b1 bs'' =>
            simp only [weaveBlocks, List.mem_append] at hz
            rcases hz with (hzb | hzs) | hzw
            · exact Or.inl (by rw [List.flatten_cons, List.mem_append]; exact Or.inl hzb)
            · exact Or.inr (by rw [List.flatten_cons, List.mem_append]; exact Or.inl hzs)
            · rcases ih ss' z (by simp at hl ⊢; omega) hzw with hfb | hfs
              · exact Or.inl (by rw [List.flatten_cons, List.mem_append]; exact Or.inr hfb)
              · exact Or.inr (by rw [List.flatten_cons, List.mem_append]; exact Or.inr hfs)
    rcases hmem_weave blocks ss e (by omega) he_in with heb | hes
    · have := hlt_t e heb; omega
    · have := (hsmem e).mp hes; simp at this; omega
  | (s, op) :: mv2 :: rest, t, blocks, st, ss, a, b, c, d, e,
      hsim, hm_le_K, hacc, hev, htd, hab, hbc, hcd, hde => by
    simp only [rawAcceptsFrom] at hacc
    cases hstep : rawStep25314 K st (s, op) with
    | none => rw [hstep] at hacc; simp at hacc
    | some opt_st =>
      cases opt_st with
      | none => rw [hstep] at hacc; simp at hacc
      | some st' =>
        rw [hstep] at hacc
        obtain ⟨hsim', hm'_le_K, hnext, hsm⟩ :=
          rawStep25314_preserves_simulates hK hsim hm_le_K hstep
        simp only [evalSlots, hsm, ↓reduceIte, hnext] at hev
        cases hev' : evalSlots (t + 1) st'.m (mv2 :: rest) with
        | none => rw [hev'] at hev; simp at hev
        | some ss' =>
          rw [hev'] at hev
          obtain ⟨_, hslen', hne', _, hnd', hmem'⟩ :=
            evalSlots_spec (mv2 :: rest) (t + 1) st'.m ss' hev'
          have ht_not : t ∉ ss'.flatten := fun ht => by have := (hmem' t).mp ht; omega
          obtain ⟨_, _, _, _, hnd_ss, _, hmem_ss, ht_in_s⟩ :=
            applyOpSlots_core t s op ss' ss hne' hnd' ht_not hev
          obtain ⟨_, hslen, _, _, _, hsmem_all⟩ :=
            evalSlots_spec ((s, op) :: mv2 :: rest) t st.m ss
              (by simp [evalSlots, hsm, hnext, hev', hev])
          by_cases hd_eq : d = t
          · -- Crucial case `d = t` (`a < b < c < t < e`): contradicts `¬ slotBlocked25314 st.md1 s`!
            subst t
            intro hsub5
            have hblen_ss : blocks.length = ss.length + 1 := by have := hsim.2.2.1; omega
            rw [← tagWeave_map_val 0 blocks ss hblen_ss] at hsub5
            obtain ⟨t1, t2, t3, t4, t5, q1, q2, q3, q4, q5, q6,
              ft1, ft2, ft3, ft4, ft5, htag_eq⟩ := hasSubseq5_map_inv hsub5
            rcases t1 with ⟨f1, d2, v1⟩; dsimp only at ft1; subst v1
            rcases t2 with ⟨f2, a_idx, v2⟩; dsimp only at ft2; subst v2
            rcases t3 with ⟨f3, d3, v3⟩; dsimp only at ft3; subst v3
            rcases t4 with ⟨f4, d1, v4⟩; dsimp only at ft4; subst v4
            rcases t5 with ⟨f5, s_idx, v5⟩; dsimp only at ft5; subst v5
            have mem1 : (f1, d2, b) ∈ tagWeave 0 blocks ss := by rw [htag_eq]; simp
            have mem2 : (f2, a_idx, e) ∈ tagWeave 0 blocks ss := by rw [htag_eq]; simp
            have mem3 : (f3, d3, c) ∈ tagWeave 0 blocks ss := by rw [htag_eq]; simp
            have mem4 : (f4, d1, a) ∈ tagWeave 0 blocks ss := by rw [htag_eq]; simp
            have mem5 : (f5, s_idx, d) ∈ tagWeave 0 blocks ss := by rw [htag_eq]; simp
            obtain ⟨_, hb_f, hb_t⟩ := tagWeave_mem_inv 0 blocks ss f1 d2 b hblen_ss mem1
            obtain ⟨_, he_f, he_t⟩ := tagWeave_mem_inv 0 blocks ss f2 a_idx e hblen_ss mem2
            obtain ⟨_, hc_f, hc_t⟩ := tagWeave_mem_inv 0 blocks ss f3 d3 c hblen_ss mem3
            obtain ⟨_, ha_f, ha_t⟩ := tagWeave_mem_inv 0 blocks ss f4 d1 a hblen_ss mem4
            obtain ⟨_, hd_f, hd_t⟩ := tagWeave_mem_inv 0 blocks ss f5 s_idx d hblen_ss mem5
            -- Determine `f1..f5` from `< d` vs `≥ d`!
            have hf1 : f1 = false := by
              cases f1 with
              | false => rfl
              | true =>
                have := (hsmem_all b).mp (getD_mem_flatten ss d2 b (hb_t rfl).2); omega
            have hf2 : f2 = true := by
              cases f2 with
              | true => rfl
              | false =>
                have := hsim.2.2.2.1 e (getD_mem_flatten blocks a_idx e (he_f rfl).2); omega
            have hf3 : f3 = false := by
              cases f3 with
              | false => rfl
              | true =>
                have := (hsmem_all c).mp (getD_mem_flatten ss d3 c (hc_t rfl).2); omega
            have hf4 : f4 = false := by
              cases f4 with
              | false => rfl
              | true =>
                have := (hsmem_all a).mp (getD_mem_flatten ss d1 a (ha_t rfl).2); omega
            have hf5 : f5 = true := by
              cases f5 with
              | true => rfl
              | false =>
                have := hsim.2.2.2.1 d (getD_mem_flatten blocks s_idx d (hd_f rfl).2); omega
            subst hf1 hf2 hf3 hf4 hf5
            dsimp only [Nat.sub_zero] at hb_f he_t hc_f ha_f hd_t
            -- `s_idx = s` by uniqueness of `d` in `ss` (`hnd_ss`)!
            have hs_eq : s_idx = s := nodup_unique_slot_idx ss s_idx s d hnd_ss
              (hd_t rfl).1 (by omega) (hd_t rfl).2 ht_in_s
            subst s_idx
            -- Extract pairwise ordering on indices from `htag_eq` via `tagWeave_order`:
            have ord12 := (tagWeave_order 0 blocks ss q1 q2
              (q3 ++ [(false, d3, c)] ++ q4 ++ [(false, d1, a)] ++ q5 ++ [(true, s, d)] ++ q6)
              (false, d2, b) (true, a_idx, e) hblen_ss
              (by simpa [List.append_assoc] using htag_eq)).1 rfl rfl
            have ord23 := (tagWeave_order 0 blocks ss (q1 ++ [(false, d2, b)] ++ q2) q3
              (q4 ++ [(false, d1, a)] ++ q5 ++ [(true, s, d)] ++ q6)
              (true, a_idx, e) (false, d3, c) hblen_ss
              (by simpa [List.append_assoc] using htag_eq)).2.1 rfl rfl
            have ord34 := (tagWeave_order 0 blocks ss
              (q1 ++ [(false, d2, b)] ++ q2 ++ [(true, a_idx, e)] ++ q3) q4
              (q5 ++ [(true, s, d)] ++ q6)
              (false, d3, c) (false, d1, a) hblen_ss
              (by simpa [List.append_assoc] using htag_eq)).2.2 rfl rfl
            have ord45 := (tagWeave_order 0 blocks ss
              (q1 ++ [(false, d2, b)] ++ q2 ++ [(true, a_idx, e)] ++ q3 ++ [(false, d3, c)] ++ q4) q5 q6
              (false, d1, a) (true, s, d) hblen_ss
              (by simpa [List.append_assoc] using htag_eq)).1 rfl rfl
            dsimp only [Nat.sub_zero] at ord12 ord23 ord34 ord45
            have hord_ca : InOrderAfter a_idx d1 c a blocks := by
              refine ⟨d3, ord23, ?_⟩
              rcases ord34 with hlt34 | ⟨rfl, hab_ca⟩
              · exact Or.inl ⟨hlt34, (hc_f rfl).2, (ha_f rfl).2⟩
              · exact Or.inr ⟨rfl, hab_ca⟩
            have hd1_lt_m : d1 < st.m := by omega
            have ha_lt_s : a_idx < s := by omega
            have ha_lt_m : a_idx < st.m := by omega
            have hmd1_le_d1 := hsim.2.2.2.2.2.2.2 a_idx d2 d1 a b c hab hbc
              ord12 ha_lt_m hd1_lt_m (hb_f rfl).2 hord_ca
            -- Contradict `rawStep25314 K st (s, op) = some (some st')` (which requires `slotBlocked25314 = false`)!
            have hblocked : slotBlocked25314 st.md1 s = true := by
              simp only [slotBlocked25314, List.any_eq_true, List.mem_range, decide_eq_true_eq]
              exact ⟨a_idx, ha_lt_s, by omega⟩
            unfold rawStep25314 at hstep
            dsimp only at hstep
            simp [hsm, hblocked] at hstep
          · -- `t + 1 ≤ d`: advance `weaveBlocks` to `t + 1` and apply IH!
            have hblen_ss : blocks.length = ss.length + 1 := by have := hsim.2.2.1; omega
            rw [weaveBlocks_step t s op blocks ss' ss hblen_ss (by omega) hev]
            exact not_hasSubseq5_of_simulates hK (mv2 :: rest) (t + 1)
              (applyBlocks t s op blocks) st' ss' a b c d e hsim' hm'_le_K hacc hev'
              (by omega) hab hbc hcd hde

/-- Every move sequence `moves` accepted by `rawAcceptsFrom K initRawState25314` evaluates via `evalSlots`
to a valid `25314`-avoiding permutation `p ∈ avoidsPerms25314 moves.length`! -/
theorem evalSlots_of_rawAccepts :
    ∀ (K : Nat) (moves : List Move25314) (t : Nat) (st : RawState25314),
      1 ≤ st.m → rawAcceptsFrom K st moves = true →
      ∃ ss, evalSlots t st.m moves = some ss
  | _, [], _, _, _, hacc => by simp [rawAcceptsFrom] at hacc
  | K, [mv], t, st, _, hacc => by
    simp only [rawAcceptsFrom, beq_iff_eq] at hacc
    rcases mv with ⟨s, op⟩
    unfold rawStep25314 at hacc
    dsimp only at hacc
    split at hacc
    · simp at hacc
    · next hs_not =>
      have hsm : s < st.m := Classical.not_not.mp hs_not
      split at hacc
      · simp at hacc
      · split at hacc
        · simp at hacc
        · split at hacc
          · next hdone =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdone
            obtain ⟨rfl, hm1⟩ := hdone
            have hs0 : s = 0 := by omega
            subst hs0
            rw [hm1]
            exact ⟨[[t]], rfl⟩
          · cases hnx : nextSlotCount st.m op <;> rw [hnx] at hacc <;> simp at hacc
  | K, (s, op) :: mv2 :: rest, t, st, hm_pos, hacc => by
    simp only [rawAcceptsFrom] at hacc
    cases hstep : rawStep25314 K st (s, op) with
    | none => rw [hstep] at hacc; simp at hacc
    | some opt_st =>
      cases opt_st with
      | none => rw [hstep] at hacc; simp at hacc
      | some st' =>
        rw [hstep] at hacc
        -- Extract `s < st.m`, `nextSlotCount st.m op = some st'.m`, and `1 ≤ st'.m` directly from `hstep`
        have hex : s < st.m ∧ nextSlotCount st.m op = some st'.m ∧ 1 ≤ st'.m := by
          unfold rawStep25314 at hstep; dsimp only at hstep
          split at hstep
          · simp at hstep
          · next hsn =>
            have hsm : s < st.m := Classical.not_not.mp hsn
            split at hstep
            · simp at hstep
            · split at hstep
              · simp at hstep
              · split at hstep
                · simp at hstep
                · cases hn : nextSlotCount st.m op with
                  | none => rw [hn] at hstep; simp at hstep
                  | some m_new =>
                    rw [hn] at hstep; simp only [Option.some.injEq] at hstep
                    have hm_new_pos : 1 ≤ m_new := by
                      cases op with
                      | F => obtain ⟨_, _⟩ := nextSlotCount_F hn; omega
                      | L => simp [nextSlotCount] at hn; omega
                      | R => simp [nextSlotCount] at hn; omega
                      | M => simp [nextSlotCount] at hn; omega
                    subst hstep; dsimp only [buildRawNext25314_m]; exact ⟨hsm, rfl, hm_new_pos⟩
        obtain ⟨hsm, hnext, hm'_pos⟩ := hex
        obtain ⟨ss', hev'⟩ := evalSlots_of_rawAccepts K (mv2 :: rest) (t + 1) st' hm'_pos hacc
        obtain ⟨_, hslen', _, _, _, _⟩ := evalSlots_spec (mv2 :: rest) (t + 1) st'.m ss' hev'
        -- Show `applyOpSlots t s op ss'` succeeds whenever `s < st.m` and `nextSlotCount st.m op = some ss'.length`!
        have happ_ok : ∀ (s0 m0 : Nat) (op0 : Op) (l : List (List Nat)),
            s0 < m0 → nextSlotCount m0 op0 = some l.length →
            ∃ out, applyOpSlots t s0 op0 l = some out := by
          intro s0
          induction s0 with
          | zero =>
            intro m0 op0 l _ hn0
            cases op0 with
            | F => exact ⟨[t] :: l, rfl⟩
            | L =>
              simp [nextSlotCount] at hn0
              cases l with | nil => simp at hn0; omega | cons u us => exact ⟨(t :: u) :: us, rfl⟩
            | R =>
              simp [nextSlotCount] at hn0
              cases l with | nil => simp at hn0; omega | cons u us => exact ⟨(u ++ [t]) :: us, rfl⟩
            | M =>
              simp [nextSlotCount] at hn0
              cases l with
              | nil => simp at hn0
              | cons u0 r0 =>
                cases r0 with
                | nil => simp at hn0; omega
                | cons u1 us => exact ⟨(u0 ++ [t] ++ u1) :: us, rfl⟩
          | succ s0' ihs =>
            intro m0 op0 l hs0 hn0
            cases m0 with
            | zero => omega
            | succ m0' =>
              cases l with
              | nil =>
                cases op0 with
                | F =>
                  obtain ⟨h2, hm_eq⟩ := nextSlotCount_F hn0
                  simp at hm_eq; omega
                | L => simp [nextSlotCount] at hn0
                | R => simp [nextSlotCount] at hn0
                | M => simp [nextSlotCount] at hn0
              | cons u us =>
                by_cases hm0'1 : m0' = 1 ∧ op0 = Op.F
                · obtain ⟨rfl, rfl⟩ := hm0'1
                  obtain ⟨_, hm_eq⟩ := nextSlotCount_F hn0
                  have hus : us = [] := by simpa using hm_eq
                  have hs0'0 : s0' = 0 := by omega
                  subst hus hs0'0
                  exact ⟨[u, [t]], rfl⟩
                · have hn_us : nextSlotCount m0' op0 = some us.length := by
                    cases op0 with
                    | F =>
                      have hm0_ne1 : m0' ≠ 1 := fun h => hm0'1 ⟨h, rfl⟩
                      obtain ⟨h2, hm_eq⟩ := nextSlotCount_F hn0
                      have hm2 : 2 ≤ m0' := by omega
                      simp only [nextSlotCount, hm2, ↓reduceIte, Option.some.injEq]
                      simp at hm_eq; omega
                    | L => simp [nextSlotCount] at hn0 ⊢; omega
                    | R => simp [nextSlotCount] at hn0 ⊢; omega
                    | M => simp [nextSlotCount] at hn0 ⊢; omega
                  obtain ⟨out_us, hout⟩ := ihs m0' op0 us (by omega) hn_us
                  exact ⟨u :: out_us, by simp [applyOpSlots, hout]⟩
        obtain ⟨ss, hss⟩ := happ_ok s st.m op ss' hsm (by rw [hslen']; exact hnext)
        exact ⟨ss, by simp [evalSlots, hsm, hnext, hev', hss]⟩

theorem avoids25314_of_rawAccepts {K : Nat} (hK1 : 1 ≤ K) (hK : K + 1 < INF25314)
    {moves : List Move25314}
    (hacc : rawAcceptsFrom K initRawState25314 moves = true) :
    ∃ p, evalSlots 0 1 moves = some [p] ∧ p ∈ avoidsPerms25314 moves.length := by
  obtain ⟨ss, hev⟩ := evalSlots_of_rawAccepts K moves 0 initRawState25314 (by decide) hacc
  obtain ⟨_, hslen, _, hflen, hnd, hmem⟩ := evalSlots_spec moves 0 1 ss hev
  cases ss with
  | nil => simp at hslen
  | cons p ss_tl =>
    have htl : ss_tl = [] := by simpa using hslen
    subst htl
    refine ⟨p, hev, ?_⟩
    rw [mem_avoidsPerms25314_iff]
    have hp_len : p.length = moves.length := by simpa using hflen
    have hp_nd : p.Nodup := by simpa using hnd
    have hp_perm : IsPerm moves.length p := ⟨hp_len, hp_nd, (fun z hz => by
      have := (hmem z).mp (by simpa using hz); omega)⟩
    refine ⟨hp_perm, ?_⟩
    intro i1 i2 i3 i4 i5 h12 h23 h34 h45 h5 hbad
    have hsub := hasSubseq5_of_indices h12 h23 h34 h45 h5
    have hsim0 : Simulates25314 0 [[], []] initRawState25314 := by
      refine ⟨by decide, by decide, rfl, (fun _ h => by simp at h),
        (fun a ha => by
          have ha0 : a = 0 := by simp [initRawState25314] at ha; omega
          rw [ha0]; decide),
        (fun d1 _ h1 h2 => by simp [initRawState25314] at h2; omega),
        (fun _ d1 _ _ _ hlt h2 => by simp [initRawState25314] at h2; omega),
        (fun a _ d1 _ _ _ _ _ _ _ hd1 _ hord => ?_)⟩
      simp [initRawState25314] at hd1
      obtain ⟨d3, _, hc⟩ := hord
      rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
    have hw_eq : weaveBlocks [[], []] [p] = p := by simp [weaveBlocks]
    have hsub' : HasSubseq5 (p.getD i1 0) (p.getD i2 0) (p.getD i3 0)
        (p.getD i4 0) (p.getD i5 0) (weaveBlocks [[], []] [p]) := by rwa [hw_eq]
    exact not_hasSubseq5_of_simulates hK moves 0 [[], []] initRawState25314 [p]
      (p.getD i4 0) (p.getD i1 0) (p.getD i3 0) (p.getD i5 0) (p.getD i2 0)
      hsim0 hK1 hacc hev (Nat.zero_le _) hbad.1 hbad.2.1 hbad.2.2.1 hbad.2.2.2 hsub'

/-! ### 5. Always-Completable Suffix (`closeAllMoves`) -/

/-- Canonical closing suffix of length `m`: close slot `0` `m` consecutive times. -/
def closeAllMoves (m : Nat) : List Move25314 :=
  List.replicate m (0, Op.F)

theorem rawAccepts_closeAllMoves (K : Nat) :
    ∀ (m : Nat) (st : RawState25314),
      1 ≤ m → st.m = m → rawAcceptsFrom K st (closeAllMoves m) = true
  | 0, _, hm, _ => absurd hm (by omega)
  | 1, st, _, hst => by
    have hblk : slotBlocked25314 st.md1 0 = false := rfl
    simp [closeAllMoves, rawAcceptsFrom, rawStep25314, hst, hblk]
  | m + 2, st, _, hst => by
    have hblk : slotBlocked25314 st.md1 0 = false := rfl
    have hstep : ∃ st', rawStep25314 K st (0, Op.F) = some (some st') ∧ st'.m = m + 1 := by
      have h1 : 0 < m + 2 := by omega
      have h2 : ¬ (m + 2 = 1) := by omega
      have h3 : 2 ≤ m + 2 := by omega
      exact ⟨buildRawNext25314 Op.F 0 (m + 1) st,
        by simp [rawStep25314, hst, hblk, nextSlotCount, h1, h3], rfl⟩
    obtain ⟨st', hst_step, hst'_m⟩ := hstep
    have hrep : closeAllMoves (m + 2) = (0, Op.F) :: (0, Op.F) :: List.replicate m (0, Op.F) := rfl
    rw [hrep]
    simp only [rawAcceptsFrom, hst_step]
    exact rawAccepts_closeAllMoves K (m + 1) st' (by omega) hst'_m

/-- Run a move prefix `pref` (of any length `≥ 0`) from `st`, returning `some st_end` if every step
transitions to an open-slot state. -/
def rawRunPrefix (K : Nat) : RawState25314 → List Move25314 → Option RawState25314
  | st, [] => some st
  | st, mv :: rest =>
    match rawStep25314 K st mv with
    | some (some st') => rawRunPrefix K st' rest
    | _ => none

theorem rawAccepts_of_rawRunPrefix {K : Nat} :
    ∀ (pref : List Move25314) (st st_end : RawState25314),
      1 ≤ st_end.m →
      rawRunPrefix K st pref = some st_end →
      rawAcceptsFrom K st (pref ++ closeAllMoves st_end.m) = true
  | [], st, st_end, hm_pos, hrun => by
    simp only [rawRunPrefix, Option.some.injEq] at hrun; subst hrun
    simpa using rawAccepts_closeAllMoves K st.m st hm_pos rfl
  | [mv], st, st_end, hm_pos, hrun => by
    simp only [rawRunPrefix] at hrun
    cases hstep : rawStep25314 K st mv with
    | none => rw [hstep] at hrun; simp at hrun
    | some opt =>
      cases opt with
      | none => rw [hstep] at hrun; simp at hrun
      | some st' =>
        rw [hstep, Option.some.injEq] at hrun; subst hrun
        cases hm_eq : st'.m with
        | zero => omega
        | succ m0 =>
          have hclose : closeAllMoves (m0 + 1) = (0, Op.F) :: List.replicate m0 (0, Op.F) := rfl
          simp only [List.singleton_append, hclose, rawAcceptsFrom, hstep]
          simpa [← hclose, ← hm_eq] using rawAccepts_closeAllMoves K st'.m st' hm_pos rfl
  | mv1 :: mv2 :: rest, st, st_end, hm_pos, hrun => by
    simp only [rawRunPrefix] at hrun
    cases hstep : rawStep25314 K st mv1 with
    | none => rw [hstep] at hrun; simp at hrun
    | some opt =>
      cases opt with
      | none => rw [hstep] at hrun; simp at hrun
      | some st' =>
        rw [hstep] at hrun
        have ih := rawAccepts_of_rawRunPrefix (mv2 :: rest) st' st_end hm_pos hrun
        simp only [List.cons_append, rawAcceptsFrom, hstep]
        exact ih

/-! ### 6. Binary-Tree Witnessed Collatz–Wielandt Certificate (`IE25314Cert`) and Main Theorem -/

/-- Binary path index into a `PTree` (`O(log M)` constructor steps in `decide +kernel`, zero arithmetic). -/
inductive BIdx where
  | here : BIdx
  | b0   : BIdx → BIdx
  | b1   : BIdx → BIdx
  deriving DecidableEq, Repr

/-- Pointer-based binary tree storing certificate nodes for `O(log M)` kernel lookup. -/
inductive PTree (α : Type) where
  | empty : PTree α
  | node  : α → PTree α → PTree α → PTree α
  deriving DecidableEq, Repr

/-- `O(depth)` lookup in a `PTree` with zero integer division. -/
def PTree.get {α : Type} : PTree α → BIdx → Option α
  | PTree.empty, _ => none
  | PTree.node v _ _, BIdx.here => some v
  | PTree.node _ l _, BIdx.b0 p => l.get p
  | PTree.node _ _ r, BIdx.b1 p => r.get p

/-- Boolean universal quantifier over every node stored in a `PTree`. -/
def PTree.all {α : Type} (pred : α → Bool) : PTree α → Bool
  | PTree.empty => true
  | PTree.node v l r => pred v && l.all pred && r.all pred

theorem PTree.all_get {α : Type} {pred : α → Bool} :
    ∀ {tr : PTree α} {idx : BIdx} {v : α},
      tr.all pred = true → tr.get idx = some v → pred v = true
  | PTree.empty, _, _, _, hg => by simp [PTree.get] at hg
  | PTree.node v _ _, BIdx.here, v', hall, hg => by
    simp only [PTree.get, Option.some.injEq] at hg; subst hg
    simp only [PTree.all, Bool.and_eq_true] at hall
    exact hall.1.1
  | PTree.node _ l _, BIdx.b0 p, v', hall, hg => by
    simp only [PTree.all, Bool.and_eq_true] at hall
    exact PTree.all_get hall.1.2 hg
  | PTree.node _ _ r, BIdx.b1 p, v', hall, hg => by
    simp only [PTree.all, Bool.and_eq_true] at hall
    exact PTree.all_get hall.2 hg

/-- Check pairwise distinctness of moves in an edge list (`O(|edges|^2)` where `|edges| ≤ 4K ≤ 24`). -/
def distinctMoves : List (Move25314 × BIdx) → Bool
  | [] => true
  | (mv, _) :: rest =>
    !(rest.any fun (mv2, _) => mv == mv2) && distinctMoves rest

private theorem distinctMoves_nodup :
    ∀ (es : List (Move25314 × BIdx)),
      distinctMoves es = true → (es.map Prod.fst).Nodup
  | [], _ => List.Pairwise.nil
  | (mv, idx) :: rest, h => by
    simp only [distinctMoves, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, distinctMoves_nodup rest h.2⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨⟨mv2, idx2⟩, hmem, rfl⟩ := hm
    have hany : (rest.any fun x => mv2 == x.1) = true := by
      rw [List.any_eq_true]
      exact ⟨(mv2, idx2), hmem, beq_self_eq_true mv2⟩
    rw [hany] at h; simp at h

/-- A single node in an `IE25314Cert`: raw state, integer eigenvector entry `weight`, and witnessed outgoing edges. -/
structure IE25314Node where
  st     : RawState25314
  weight : Nat
  edges  : List (Move25314 × BIdx)
  deriving DecidableEq, Repr

/-- Kernel-verifiable Collatz–Wielandt spectral certificate for `IE_K(25314)`. -/
structure IE25314Cert where
  K         : Nat
  p         : Nat
  q         : Nat
  maxWeight : Nat
  rootIdx   : BIdx
  tree      : PTree IE25314Node
  deriving DecidableEq, Repr

/-- Sum target weights along `edges`, returning `none` if any edge fails `rawStep25314` or tree lookup. -/
def checkEdgesSum (K : Nat) (tree : PTree IE25314Node) (st_u : RawState25314) :
    List (Move25314 × BIdx) → Option Nat
  | [] => some 0
  | (mv, dstIdx) :: rest =>
    match tree.get dstIdx with
    | none => none
    | some dstNode =>
      if rawStep25314 K st_u mv == some (some dstNode.st) then
        match checkEdgesSum K tree st_u rest with
        | none => none
        | some s => some (dstNode.weight + s)
      else none

/-- Total boolean certificate verifier executed by `decide +kernel`. -/
def IE25314Cert.check (cert : IE25314Cert) : Bool :=
  1 ≤ cert.K &&
  cert.K + 1 < INF25314 &&
  1 ≤ cert.p &&
  1 ≤ cert.q &&
  1 ≤ cert.maxWeight &&
  (match cert.tree.get cert.rootIdx with
   | none => false
   | some root => root.st == initRawState25314 && 1 ≤ root.weight) &&
  cert.tree.all fun node =>
    1 ≤ node.st.m &&
    node.st.m ≤ cert.K &&
    1 ≤ node.weight &&
    node.weight ≤ cert.maxWeight &&
    distinctMoves node.edges &&
    match checkEdgesSum cert.K cert.tree node.st node.edges with
    | none => false
    | some sumW => decide (cert.q * sumW ≥ cert.p * node.weight)

/-- Per-node verification predicate inside `IE25314Cert.check`. -/
def IE25314Cert.nodeOk (cert : IE25314Cert) (node : IE25314Node) : Bool :=
  1 ≤ node.st.m &&
  node.st.m ≤ cert.K &&
  1 ≤ node.weight &&
  node.weight ≤ cert.maxWeight &&
  distinctMoves node.edges &&
  match checkEdgesSum cert.K cert.tree node.st node.edges with
  | none => false
  | some sumW => decide (cert.q * sumW ≥ cert.p * node.weight)

/-- Header verification predicate inside `IE25314Cert.check`. -/
def IE25314Cert.headerOk (cert : IE25314Cert) : Bool :=
  1 ≤ cert.K &&
  cert.K + 1 < INF25314 &&
  1 ≤ cert.p &&
  1 ≤ cert.q &&
  1 ≤ cert.maxWeight &&
  match cert.tree.get cert.rootIdx with
  | none => false
  | some root => root.st == initRawState25314 && 1 ≤ root.weight

theorem PTree.all_node {α : Type} {pred : α → Bool} {v : α} {l r : PTree α}
    (hv : pred v = true) (hl : l.all pred = true) (hr : r.all pred = true) :
    (PTree.node v l r).all pred = true := by
  simp [PTree.all, hv, hl, hr]

theorem IE25314Cert.check_of_parts (cert : IE25314Cert)
    (hhdr : cert.headerOk = true)
    (htree : cert.tree.all cert.nodeOk = true) :
    cert.check = true := by
  unfold IE25314Cert.check IE25314Cert.headerOk IE25314Cert.nodeOk at *
  rw [hhdr, htree]
  rfl

/-! ### Path Enumeration and Soundness Proof of `IE25314Cert` -/

/-- Enumerate all length-`n` witnessed `(moveSeq, endIdx)` paths in `cert.tree` starting at `idx`. -/
def certPaths (tree : PTree IE25314Node) : Nat → BIdx → List (List Move25314 × BIdx)
  | 0, idx => [([], idx)]
  | n + 1, idx =>
    match tree.get idx with
    | none => []
    | some node =>
      node.edges.flatMap fun (mv, dstIdx) =>
        (certPaths tree n dstIdx).map fun (mvs, endIdx) => (mv :: mvs, endIdx)

private def nodeWeight (tree : PTree IE25314Node) (idx : BIdx) : Nat :=
  match tree.get idx with
  | none => 0
  | some node => node.weight

private theorem sum_flatMap_edges {tree : PTree IE25314Node} {K q p n : Nat}
    {st_u : RawState25314} :
    ∀ (es : List (Move25314 × BIdx)) (sumW : Nat),
      checkEdgesSum K tree st_u es = some sumW →
      (∀ dstIdx, tree.get dstIdx ≠ none →
        p ^ n * nodeWeight tree dstIdx ≤
        q ^ n * (((certPaths tree n dstIdx).map fun pr => nodeWeight tree pr.2).sum)) →
      p ^ n * sumW ≤
      q ^ n * (((es.flatMap fun (mv, dstIdx) =>
        (certPaths tree n dstIdx).map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map
          fun pr => nodeWeight tree pr.2).sum)
  | [], sumW, hc, _ => by
    simp only [checkEdgesSum, Option.some.injEq] at hc; subst hc; simp
  | (mv, dstIdx) :: rest, sumW, hc, hih => by
    unfold checkEdgesSum at hc
    cases hget : tree.get dstIdx with
    | none => rw [hget] at hc; simp at hc
    | some dstNode =>
      rw [hget] at hc
      dsimp only at hc
      split at hc
      · cases hrest : checkEdgesSum K tree st_u rest with
        | none => rw [hrest] at hc; simp at hc
        | some s_rest =>
          rw [hrest, Option.some.injEq] at hc; subst hc
          have hdst := hih dstIdx (by rw [hget]; simp)
          have hnw : nodeWeight tree dstIdx = dstNode.weight := by simp [nodeWeight, hget]
          rw [hnw] at hdst
          have htl := sum_flatMap_edges rest s_rest hrest hih
          have hmap_eq : ∀ (ps : List (List Move25314 × BIdx)),
              ((ps.map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map fun pr => nodeWeight tree pr.2) =
              ps.map fun pr => nodeWeight tree pr.2 := by
            intro ps; induction ps with
            | nil => rfl
            | cons a as ihp => simp [ihp]
          let restSum := (((rest.flatMap fun (mv, dstIdx) =>
            (certPaths tree n dstIdx).map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map
              fun pr => nodeWeight tree pr.2).sum)
          change p ^ n * s_rest ≤ q ^ n * restSum at htl
          simp only [List.flatMap_cons, List.map_append, List.sum_append, hmap_eq,
            Nat.mul_add]
          change p ^ n * dstNode.weight + p ^ n * s_rest ≤
            q ^ n * (((certPaths tree n dstIdx).map fun pr => nodeWeight tree pr.2).sum) + q ^ n * restSum
          omega
      · simp at hc

private theorem certPaths_spec {cert : IE25314Cert} (hchk : cert.check = true) :
    ∀ (n : Nat) (idx : BIdx) (node : IE25314Node),
      cert.tree.get idx = some node →
      -- (1) Move sequences of all paths from `idx` are pairwise distinct:
      ((certPaths cert.tree n idx).map Prod.fst).Nodup ∧
      -- (2) Every path `(mvs, endIdx)` has length `n`, reaches a valid `endNode`, and `rawRunPrefix` succeeds:
      (∀ mvs endIdx, (mvs, endIdx) ∈ certPaths cert.tree n idx →
        mvs.length = n ∧
        ∃ endNode, cert.tree.get endIdx = some endNode ∧
          1 ≤ endNode.st.m ∧ endNode.st.m ≤ cert.K ∧
          endNode.weight ≤ cert.maxWeight ∧
          rawRunPrefix cert.K node.st mvs = some endNode.st) ∧
      -- (3) Collatz–Wielandt lower bound `p^n * node.weight ≤ q^n * ∑ weight(endIdx)`:
      cert.p ^ n * node.weight ≤
        cert.q ^ n * (((certPaths cert.tree n idx).map fun pr => nodeWeight cert.tree pr.2).sum) := by
  -- Extract `cert.tree.all` from `cert.check = true`
  have hall_tree : cert.tree.all (fun node =>
      1 ≤ node.st.m &&
      node.st.m ≤ cert.K &&
      1 ≤ node.weight &&
      node.weight ≤ cert.maxWeight &&
      distinctMoves node.edges &&
      match checkEdgesSum cert.K cert.tree node.st node.edges with
      | none => false
      | some sumW => decide (cert.q * sumW ≥ cert.p * node.weight)) = true := by
    unfold IE25314Cert.check at hchk
    simp only [Bool.and_eq_true] at hchk
    exact hchk.2
  intro n
  induction n with
  | zero =>
    intro idx node hget
    have hpred := PTree.all_get hall_tree hget
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    obtain ⟨⟨⟨⟨⟨hm1, hmK⟩, _⟩, hw_max⟩, _⟩, _⟩ := hpred
    refine ⟨by simp [certPaths], ?_, by simp [certPaths, nodeWeight, hget]⟩
    intro mvs endIdx hmem
    simp only [certPaths, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    exact ⟨rfl, node, hget, hm1, hmK, hw_max, rfl⟩
  | succ n' ih =>
    intro idx node hget
    have hpred := PTree.all_get hall_tree hget
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hdist⟩, hsum_ok⟩ := hpred
    cases hces : checkEdgesSum cert.K cert.tree node.st node.edges with
    | none => rw [hces] at hsum_ok; simp at hsum_ok
    | some sumW =>
      rw [hces, decide_eq_true_eq] at hsum_ok
      -- Helper that every `(mv, dstIdx) ∈ node.edges` has a valid `dstNode` and `rawStep25314` match
      have hedge_valid : ∀ (es : List (Move25314 × BIdx)) (s : Nat),
          checkEdgesSum cert.K cert.tree node.st es = some s →
          ∀ mv dstIdx, (mv, dstIdx) ∈ es →
            ∃ dstNode, cert.tree.get dstIdx = some dstNode ∧
              rawStep25314 cert.K node.st mv = some (some dstNode.st) := by
        intro es
        induction es with
        | nil => intros _ _ _ _ hm; nomatch hm
        | cons e es' ihe =>
          rcases e with ⟨mv0, d0⟩
          intro s hc mv dstIdx hm
          unfold checkEdgesSum at hc
          cases hg0 : cert.tree.get d0 with
          | none => rw [hg0] at hc; simp at hc
          | some dn0 =>
            rw [hg0] at hc
            dsimp only at hc
            split at hc
            · next hst0 =>
              rw [beq_iff_eq] at hst0
              cases hr0 : checkEdgesSum cert.K cert.tree node.st es' with
              | none => rw [hr0] at hc; simp at hc
              | some sr =>
                rw [List.mem_cons, Prod.mk.injEq] at hm
                rcases hm with ⟨rfl, rfl⟩ | hm'
                · exact ⟨dn0, hg0, hst0⟩
                · exact ihe sr hr0 mv dstIdx hm'
            · simp at hc
      have hev := hedge_valid node.edges sumW hces
      refine ⟨?_, ?_, ?_⟩
      · -- (1) Nodup of `(certPaths cert.tree (n' + 1) idx).map Prod.fst`
        simp only [certPaths, hget]
        have hnd_mvs := distinctMoves_nodup node.edges hdist
        have nodup_aux : ∀ (es : List (Move25314 × BIdx)),
            (es.map Prod.fst).Nodup →
            (∀ mv dstIdx, (mv, dstIdx) ∈ es →
              ∃ dn, cert.tree.get dstIdx = some dn) →
            ((es.flatMap fun (mv, dstIdx) =>
              (certPaths cert.tree n' dstIdx).map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map
                Prod.fst).Nodup := by
          intro es
          induction es with
          | nil => intros; simp
          | cons e es' ihe =>
            rcases e with ⟨mv0, d0⟩
            intro hnd_e hok
            rw [List.map_cons, List.nodup_cons] at hnd_e
            obtain ⟨dn0, hg0⟩ := hok mv0 d0 List.mem_cons_self
            have ih0 := (ih d0 dn0 hg0).1
            simp only [List.flatMap_cons, List.map_append, List.nodup_append]
            have hhead_eq : (((certPaths cert.tree n' d0).map fun (mvs, endIdx) =>
                (mv0 :: mvs, endIdx)).map Prod.fst) =
                ((certPaths cert.tree n' d0).map Prod.fst).map (mv0 :: ·) := by
              induction (certPaths cert.tree n' d0) with
              | nil => rfl
              | cons a as iha => simp [iha]
            rw [hhead_eq]
            refine ⟨nodup_map_of_injOn ih0 (fun _ _ _ _ h => by injection h),
              ihe hnd_e.2 (fun m d hm => hok m d (List.mem_cons_of_mem _ hm)), ?_⟩
            intro w1 hw1 w2 hw2 heq; subst heq
            rw [List.mem_map] at hw1
            obtain ⟨_, _, rfl⟩ := hw1
            rw [List.mem_map] at hw2
            obtain ⟨⟨_, _⟩, hmem_fl, heq_fst⟩ := hw2
            dsimp only at heq_fst
            rw [List.mem_flatMap] at hmem_fl
            obtain ⟨⟨mv2, d2⟩, hm_es', hmem_map⟩ := hmem_fl
            rw [List.mem_map] at hmem_map
            obtain ⟨⟨_, _⟩, _, heq_pair⟩ := hmem_map
            dsimp only at heq_pair
            injection heq_pair with emvs _
            rw [heq_fst] at emvs
            injection emvs with emv _
            subst emv
            exact hnd_e.1 (List.mem_map.mpr ⟨(mv2, d2), hm_es', rfl⟩)
        exact nodup_aux node.edges hnd_mvs (fun mv dst hm =>
          let ⟨dn, hg, _⟩ := hev mv dst hm; ⟨dn, hg⟩)
      · -- (2) Path membership spec
        intro mvs endIdx hmem
        simp only [certPaths, hget, List.mem_flatMap, List.mem_map] at hmem
        obtain ⟨⟨mv, dstIdx⟩, hm_edge, ⟨mvs', endIdx'⟩, hm_sub, heq⟩ := hmem
        injection heq with emvs eend; subst emvs eend
        obtain ⟨dstNode, hg_dst, hstep_mv⟩ := hev mv dstIdx hm_edge
        obtain ⟨hlen_sub, endNode, hg_end, hm1, hmK, hw_max, hrun_sub⟩ :=
          (ih dstIdx dstNode hg_dst).2.1 mvs' endIdx' hm_sub
        exact ⟨by simp [hlen_sub], endNode, hg_end, hm1, hmK, hw_max,
          by simp [rawRunPrefix, hstep_mv, hrun_sub]⟩
      · -- (3) Collatz–Wielandt step
        simp only [certPaths, hget]
        have hsum_ih := sum_flatMap_edges node.edges sumW hces (fun dstIdx hne => by
          cases hg : cert.tree.get dstIdx with
          | none => exact absurd hg hne
          | some dn => simpa [nodeWeight, hg] using (ih dstIdx dn hg).2.2)
        -- Multiply `cert.p * node.weight ≤ cert.q * sumW` by `cert.p ^ n'` and chain with `hsum_ih`!
        let totalSum := (((node.edges.flatMap fun (mv, dstIdx) =>
          (certPaths cert.tree n' dstIdx).map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map
            fun pr => nodeWeight cert.tree pr.2).sum)
        change cert.p ^ n' * sumW ≤ cert.q ^ n' * totalSum at hsum_ih
        change cert.p ^ (n' + 1) * node.weight ≤ cert.q ^ (n' + 1) * totalSum
        calc
          cert.p ^ (n' + 1) * node.weight
            = cert.p ^ n' * (cert.p * node.weight) := by
              rw [Nat.pow_succ, Nat.mul_assoc]
          _ ≤ cert.p ^ n' * (cert.q * sumW) :=
              Nat.mul_le_mul_left (cert.p ^ n') hsum_ok
          _ = cert.q * (cert.p ^ n' * sumW) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (cert.p ^ n') cert.q, Nat.mul_assoc]
          _ ≤ cert.q * (cert.q ^ n' * totalSum) :=
              Nat.mul_le_mul_left cert.q hsum_ih
          _ = cert.q ^ (n' + 1) * totalSum := by
              rw [← Nat.mul_assoc, Nat.mul_comm cert.q (cert.q ^ n'), ← Nat.pow_succ]

private theorem countAv25314_mono {m n : Nat} (hle : m ≤ n) :
    countAv25314 m ≤ countAv25314 n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  induction d with
  | zero => simp
  | succ d' ih =>
    have hstep := countAv25314_mul_le (m + d') 1
    rw [countAv25314_1, Nat.mul_one] at hstep
    exact Nat.le_trans (ih (by omega)) (by simpa [Nat.add_assoc] using hstep)

private theorem sum_le_length_mul_const :
    ∀ (xs : List Nat) (C : Nat), (∀ x ∈ xs, x ≤ C) → xs.sum ≤ xs.length * C
  | [], _, _ => by simp
  | x :: xs, C, h => by
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self
    have hxs := sum_le_length_mul_const xs C (fun z hz => h z (List.mem_cons_of_mem x hz))
    omega

/-- **Main Soundness Theorem for `IE25314Cert`**:
If `cert.check = true` (discharged in the Lean kernel via `decide +kernel`), then:
1. All-`n` exponential lower bound with explicit constant:
   `∀ n, cert.p ^ n ≤ cert.q ^ n * (cert.maxWeight * cert.K * countAv25314 (n + cert.K))`.
2. Asymptotic Stanley–Wilf rational lower bound: for every rational `num / den < cert.p / cert.q`
   (`0 < den`, `num * cert.q < cert.p * den`), there exists `N` such that
   `∀ n ≥ N, num ^ n ≤ den ^ n * countAv25314 n`. -/
theorem ie25314Cert_all_n (cert : IE25314Cert) (hchk : cert.check = true) (n : Nat) :
    cert.p ^ n ≤ cert.q ^ n * (cert.maxWeight * cert.K * countAv25314 (n + cert.K)) := by
  have hchk_u := hchk
  unfold IE25314Cert.check at hchk_u
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk_u
  obtain ⟨⟨⟨⟨⟨⟨hK1, hK_inf⟩, _⟩, _⟩, _⟩, hroot_ok⟩, _⟩ := hchk_u
  cases hroot : cert.tree.get cert.rootIdx with
  | none => rw [hroot] at hroot_ok; simp at hroot_ok
  | some root =>
    rw [hroot] at hroot_ok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hroot_ok
    obtain ⟨hroot_st, hroot_w⟩ := hroot_ok
    obtain ⟨hnd_paths, hpath_spec, hcw⟩ := certPaths_spec hchk n cert.rootIdx root hroot
    let paths := certPaths cert.tree n cert.rootIdx
    -- Bound `∑ nodeWeight ≤ paths.length * cert.maxWeight`
    have hsum_le : ((paths.map fun pr => nodeWeight cert.tree pr.2).sum) ≤
        paths.length * cert.maxWeight := by
      have hm_len : (paths.map fun pr => nodeWeight cert.tree pr.2).length = paths.length :=
        List.length_map _
      rw [← hm_len]
      apply sum_le_length_mul_const
      intro w hw
      rw [List.mem_map] at hw
      obtain ⟨⟨mvs, endIdx⟩, hmem, rfl⟩ := hw
      obtain ⟨_, endNode, hg_end, _, _, hw_max, _⟩ := hpath_spec mvs endIdx hmem
      simpa [nodeWeight, hg_end] using hw_max
    -- Inject `paths` into `∑_{r = 1}^{cert.K} countAv25314 (n + r)` via `mvs ++ closeAllMoves endNode.st.m`!
    let targetSpace : List (Nat × List Nat) :=
      (List.range' 1 cert.K).flatMap fun r =>
        (avoidsPerms25314 (n + r)).map fun perm => (r, perm)
    have htarget_len : targetSpace.length ≤ cert.K * countAv25314 (n + cert.K) := by
      have hf := flatMap_length_le (B := countAv25314 (n + cert.K)) (List.range' 1 cert.K)
        (fun r => (avoidsPerms25314 (n + r)).map fun perm => (r, perm))
        (fun r hr => by
          rw [List.length_map, List.mem_range'] at *
          exact countAv25314_mono (by omega))
      dsimp only [targetSpace]
      rw [List.length_flatMap]
      simpa using hf
    -- Define the injection `pathPerm : (List Move25314 × BIdx) → (Nat × List Nat)`
    let pathPerm (pr : List Move25314 × BIdx) : Nat × List Nat :=
      match cert.tree.get pr.2 with
      | none => (0, [])
      | some endNode =>
        let r := endNode.st.m
        match evalSlots 0 1 (pr.1 ++ closeAllMoves r) with
        | some [perm] => (r, perm)
        | _ => (0, [])
    -- Prove `paths.length ≤ targetSpace.length` via `length_le_of_injOn pathPerm`!
    have hpaths_le_target : paths.length ≤ targetSpace.length := by
      have hnd_pr : paths.Nodup := by
        -- `paths.map Prod.fst` is Nodup (`hnd_paths`), which implies `paths.Nodup`!
        have aux : ∀ {α β : Type} {f : α → β} {l : List α}, (l.map f).Nodup → l.Nodup := by
          intro _ _ f l
          induction l with
          | nil => intros; exact List.Pairwise.nil
          | cons x xs ih =>
            intro h; rw [List.map_cons, List.nodup_cons] at h
            exact List.nodup_cons.mpr ⟨fun hx => h.1 (List.mem_map.mpr ⟨x, hx, rfl⟩), ih h.2⟩
        exact aux hnd_paths
      refine length_le_of_injOn pathPerm hnd_pr ?_ ?_
      · intro ⟨mvs, endIdx⟩ hmem
        obtain ⟨hlen_mvs, endNode, hg_end, hm1, hmK, _, hrun⟩ := hpath_spec mvs endIdx hmem
        rw [hroot_st] at hrun
        have hacc := rawAccepts_of_rawRunPrefix mvs initRawState25314 endNode.st hm1 hrun
        obtain ⟨perm, hev_p, hp_in⟩ := avoids25314_of_rawAccepts hK1 hK_inf hacc
        have hlen_tot : (mvs ++ closeAllMoves endNode.st.m).length = n + endNode.st.m := by
          simp [closeAllMoves, hlen_mvs]
        rw [hlen_tot] at hp_in
        dsimp only [pathPerm]
        rw [hg_end]; dsimp only; rw [hev_p]
        simp only [targetSpace, List.mem_flatMap, List.mem_range', List.mem_map]
        exact ⟨endNode.st.m, ⟨endNode.st.m - 1, by omega, by omega⟩, perm, hp_in, rfl⟩
      · intro ⟨mvs1, end1⟩ hm1_in ⟨mvs2, end2⟩ hm2_in heq
        obtain ⟨hlen1, en1, hg1, hm1_pos, _, _, hrun1⟩ := hpath_spec mvs1 end1 hm1_in
        obtain ⟨hlen2, en2, hg2, hm2_pos, _, _, hrun2⟩ := hpath_spec mvs2 end2 hm2_in
        rw [hroot_st] at hrun1 hrun2
        obtain ⟨p1, hev1, _⟩ :=
          avoids25314_of_rawAccepts hK1 hK_inf (rawAccepts_of_rawRunPrefix mvs1 _ en1.st hm1_pos hrun1)
        obtain ⟨p2, hev2, _⟩ :=
          avoids25314_of_rawAccepts hK1 hK_inf (rawAccepts_of_rawRunPrefix mvs2 _ en2.st hm2_pos hrun2)
        dsimp only [pathPerm] at heq
        rw [hg1, hg2] at heq; dsimp only at heq; rw [hev1, hev2] at heq
        injection heq with er ep; subst ep
        have hfull_eq := evalSlots_inj hev1 hev2
        have hmvs_eq : mvs1 = mvs2 := by
          have aux : ∀ {u1 v1 u2 v2 : List Move25314}, u1.length = u2.length →
              u1 ++ v1 = u2 ++ v2 → u1 = u2 := by
            intro u1; induction u1 with
            | nil => intro _ u2 _ hl _; exact (List.eq_nil_of_length_eq_zero hl.symm).symm
            | cons x xs ih =>
              intro v1 u2 v2 hl he
              cases u2 with
              | nil => simp at hl
              | cons y ys =>
                simp only [List.cons_append, List.cons.injEq] at he
                rw [he.1, ih (by simp at hl; omega) he.2]
          exact aux (hlen1.trans hlen2.symm) hfull_eq
        subst hmvs_eq
        -- Wait: could `(mvs1, end1)` and `(mvs1, end2)` both be in `paths` with `end1 ≠ end2`?
        -- NO! Because `(paths.map Prod.fst).Nodup` (`hnd_paths`)!
        have nodup_pair : ∀ {α β : Type} {l : List (α × β)},
            (l.map Prod.fst).Nodup → ∀ a b1 b2, (a, b1) ∈ l → (a, b2) ∈ l → b1 = b2 := by
          intro _ _ l
          induction l with
          | nil => intros _ _ _ _ h; nomatch h
          | cons hd tl iht =>
            rcases hd with ⟨a0, b0⟩
            intro hnd a b1 b2 h1 h2
            rw [List.map_cons, List.nodup_cons] at hnd
            rw [List.mem_cons] at h1 h2
            rcases h1 with e1 | h1' <;> rcases h2 with e2 | h2'
            · injection e1 with _ eb1; injection e2 with _ eb2; exact eb1.trans eb2.symm
            · injection e1 with ea _; subst a
              exact absurd (List.mem_map.mpr ⟨(a0, b2), h2', rfl⟩) hnd.1
            · injection e2 with ea _; subst a
              exact absurd (List.mem_map.mpr ⟨(a0, b1), h1', rfl⟩) hnd.1
            · exact iht hnd.2 a b1 b2 h1' h2'
        rw [nodup_pair hnd_paths mvs1 end1 end2 hm1_in hm2_in]
    calc
      cert.p ^ n
        ≤ cert.p ^ n * root.weight := by
          simpa using Nat.mul_le_mul_left (cert.p ^ n) hroot_w
      _ ≤ cert.q ^ n * ((paths.map fun pr => nodeWeight cert.tree pr.2).sum) := hcw
      _ ≤ cert.q ^ n * (paths.length * cert.maxWeight) :=
          Nat.mul_le_mul_left (cert.q ^ n) hsum_le
      _ ≤ cert.q ^ n * (targetSpace.length * cert.maxWeight) :=
          Nat.mul_le_mul_left (cert.q ^ n) (Nat.mul_le_mul_right cert.maxWeight hpaths_le_target)
      _ ≤ cert.q ^ n * ((cert.K * countAv25314 (n + cert.K)) * cert.maxWeight) :=
          Nat.mul_le_mul_left (cert.q ^ n) (Nat.mul_le_mul_right cert.maxWeight htarget_len)
      _ = cert.q ^ n * (cert.maxWeight * cert.K * countAv25314 (n + cert.K)) := by
          have : (cert.K * countAv25314 (n + cert.K)) * cert.maxWeight =
              cert.maxWeight * cert.K * countAv25314 (n + cert.K) := by
            rw [Nat.mul_comm _ cert.maxWeight, Nat.mul_assoc]
          rw [this]

/-- **Asymptotic Rational Stanley–Wilf Lower Bound Theorem (`ie25314Cert_sound`)**:
If `cert.check = true` and `num / den < cert.p / cert.q` (`0 < den`, `num * cert.q < cert.p * den`),
there exists `N` such that `∀ n ≥ N, num ^ n ≤ den ^ n * countAv25314 n`. -/
theorem ie25314Cert_sound (cert : IE25314Cert) (hchk : cert.check = true)
    {num den : Nat} (_hden : 0 < den) (hlt : num * cert.q < cert.p * den) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → num ^ n ≤ den ^ n * countAv25314 n := by
  by_cases hnum0 : num = 0
  · subst hnum0
    refine ⟨1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ _ => simp
  · have hnum1 : 1 ≤ num := by omega
    have hchk_u := hchk
    unfold IE25314Cert.check at hchk_u
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk_u
    have hp1 : 1 ≤ cert.p := hchk_u.1.1.1.1.2
    have hq1 : 1 ≤ cert.q := hchk_u.1.1.1.2
    have hmw1 : 1 ≤ cert.maxWeight := hchk_u.1.1.2
    have hK1 : 1 ≤ cert.K := hchk_u.1.1.1.1.1.1
    -- Constant prefactor `C := cert.p ^ cert.K * cert.maxWeight * cert.K ≥ 1`:
    -- For every `n ≥ cert.K`, setting `m_n := n - cert.K`:
    -- `cert.p ^ n = cert.p ^ cert.K * cert.p ^ m_n ≤ C * cert.q ^ m_n * countAv25314 n ≤ C * cert.q ^ n * countAv25314 n`!
    let C := cert.p ^ cert.K * cert.maxWeight * cert.K
    have hC_pos : 1 ≤ C := by
      have hpK : 1 ≤ cert.p ^ cert.K := Nat.one_le_pow cert.K cert.p hp1
      have h1 : 1 ≤ cert.p ^ cert.K * cert.maxWeight := by
        simpa using Nat.mul_le_mul hpK hmw1
      simpa [C] using Nat.mul_le_mul h1 hK1
    have hall_ge_K : ∀ n : Nat, cert.K ≤ n →
        cert.p ^ n ≤ C * (cert.q ^ n * countAv25314 n) := by
      intro n hnK
      have hcore := ie25314Cert_all_n cert hchk (n - cert.K)
      have hn_eq : n - cert.K + cert.K = n := by omega
      rw [hn_eq] at hcore
      have hq_mono : cert.q ^ (n - cert.K) ≤ cert.q ^ n :=
        Nat.pow_le_pow_right hq1 (by omega)
      calc
        cert.p ^ n
          = cert.p ^ cert.K * cert.p ^ (n - cert.K) := by
            rw [← Nat.pow_add, Nat.add_comm cert.K, hn_eq]
        _ ≤ cert.p ^ cert.K * (cert.q ^ (n - cert.K) * (cert.maxWeight * cert.K * countAv25314 n)) :=
            Nat.mul_le_mul_left (cert.p ^ cert.K) hcore
        _ ≤ cert.p ^ cert.K * (cert.q ^ n * (cert.maxWeight * cert.K * countAv25314 n)) :=
            Nat.mul_le_mul_left (cert.p ^ cert.K) (Nat.mul_le_mul_right _ hq_mono)
        _ = C * (cert.q ^ n * countAv25314 n) := by
            simp only [C, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    -- Absorb constant `C` using `(num * cert.q + 1) ^ B ≥ 2 * (num * cert.q) ^ B`:
    let A := num * cert.q
    have hA1 : 1 ≤ A := by simpa [A] using Nat.mul_le_mul hnum1 hq1
    obtain ⟨M, hM⟩ := poly_le_pow2 0 C
    refine ⟨cert.K + A * M, fun n hn => ?_⟩
    let m := n / A
    let r := n % A
    have hdiv : A * m + r = n := Nat.div_add_mod n A
    have hr_lt : r < A := Nat.mod_lt n hA1
    have hm_ge : M ≤ m := by
      refine Classical.byContradiction fun hlt_m => ?_
      have hm1 : m + 1 ≤ M := by omega
      have hAm : A * (m + 1) ≤ A * M := Nat.mul_le_mul_left A hm1
      rw [Nat.mul_add, Nat.mul_one] at hAm
      omega
    have hC_le : C ≤ 2 ^ m := by simpa using hM m hm_ge
    have hstep_m : (2 * A ^ A) ^ m ≤ ((A + 1) ^ A) ^ m :=
      Nat.pow_le_pow_left (two_mul_pow_le_succ_pow A hA1) m
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hstep_m
    have hstep_r : A ^ r ≤ (A + 1) ^ r := Nat.pow_le_pow_left (by omega) r
    have hcomb : C * A ^ n ≤ (A + 1) ^ n := by
      calc
        C * A ^ n
          ≤ 2 ^ m * A ^ (A * m + r) := by rw [hdiv]; exact Nat.mul_le_mul_right (A ^ n) hC_le
        _ = (2 ^ m * A ^ (A * m)) * A ^ r := by rw [Nat.pow_add, ← Nat.mul_assoc]
        _ ≤ (A + 1) ^ (A * m) * (A + 1) ^ r := Nat.mul_le_mul hstep_m hstep_r
        _ = (A + 1) ^ n := by rw [← Nat.pow_add, hdiv]
    have hA_le_pd : (A + 1) ^ n ≤ (cert.p * den) ^ n :=
      Nat.pow_le_pow_left hlt n
    have hcore_n := hall_ge_K n (by omega)
    -- Multiply `C * (num * cert.q)^n ≤ (cert.p * den)^n` with `cert.p^n ≤ C * cert.q^n * countAv25314 n`
    -- and cancel `C * cert.p^n * cert.q^n > 0`!
    have h1 : C * num ^ n * cert.q ^ n ≤ cert.p ^ n * den ^ n := by
      calc
        C * num ^ n * cert.q ^ n
          = C * A ^ n := by dsimp only [A]; rw [Nat.mul_pow, Nat.mul_assoc]
        _ ≤ (A + 1) ^ n := hcomb
        _ ≤ (cert.p * den) ^ n := hA_le_pd
        _ = cert.p ^ n * den ^ n := Nat.mul_pow cert.p den n
    have h2 : (C * cert.q ^ n) * num ^ n ≤ (C * cert.q ^ n) * (den ^ n * countAv25314 n) := by
      calc
        (C * cert.q ^ n) * num ^ n
          = C * num ^ n * cert.q ^ n := by
            rw [Nat.mul_assoc, Nat.mul_comm (cert.q ^ n) (num ^ n), ← Nat.mul_assoc]
        _ ≤ cert.p ^ n * den ^ n := h1
        _ ≤ (C * (cert.q ^ n * countAv25314 n)) * den ^ n :=
            Nat.mul_le_mul_right (den ^ n) hcore_n
        _ = (C * cert.q ^ n) * (den ^ n * countAv25314 n) := by
            rw [← Nat.mul_assoc C (cert.q ^ n), Nat.mul_assoc (C * cert.q ^ n),
                Nat.mul_comm (countAv25314 n) (den ^ n)]
    have hpos_Cq : 0 < C * cert.q ^ n := by
      have hqn : 1 ≤ cert.q ^ n := Nat.one_le_pow n cert.q hq1
      have hm_pos : 1 ≤ C * cert.q ^ n := by simpa using Nat.mul_le_mul hC_pos hqn
      omega
    exact Nat.le_of_mul_le_mul_left h2 hpos_Cq

end Stats.Permutations
