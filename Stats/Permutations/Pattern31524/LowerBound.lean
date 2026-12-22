module

public import Stats.Permutations.Pattern31524.Defs
public import Stats.Permutations.Pattern25314.LowerBound

/-!
# Bounded-Slot Insertion Encoding & Kernel-Checked Collatz–Wielandt Engine for `Av(31524)`

This module formalizes in pure Lean 4 core (`Init`/`Std` only, zero Mathlib) a kernel-verifiable
lower-bound framework for the second open simple length-5 Wilf class `31524` (`OEIS A256196`),
via value-complementation `Av_n(31524) ≅ Av_n(35142)` (`countAv35142_eq_countAv31524`) and
reusing the slotted execution engine (`Op`, `evalSlots`, `evalSlots_spec`, `evalSlots_inj`,
`weaveBlocks`, `applyBlocks`, `tagWeave`, `PTree`, `BIdx`) from
`Stats.Permutations.Pattern25314.LowerBound`.

1. **Galois Connection (`mapDiv_le_iff_le_slotSrc`)**:
   Across all four insertion operations `F, L, R, M`, `mapDiv25314 op s d ≤ k ↔ d ≤ slotSrc25314 op s k`.
2. **Exact Raw Insertion-Encoding Automaton for `35142` (`RawState35142`, `rawStep35142`)**:
   Tracks `(m, r1, mx2, mask54)` and rejects slot `s` whenever `∃ a < s, mask54[s][a] = true`.
   In `35142 = (x_3, x_5, x_1, x_4, x_2)`, the placed entries `x_3, x_1, x_2` are separated by
   open slots containing `x_5` and `x_4`, so they lie in strictly distinct closed blocks
   `0 ≤ d_3 ≤ a < d_1 ≤ b < d_2 ≤ m`, making invariants `(J1)-(J3)` purely block-indexed.
3. **Witnessed Collatz–Wielandt Certificate Checker (`IE35142Cert`, `ie35142Cert_sound`)**:
   Verifies `q * (A v)_u ≥ p * v_u` in `O(edges)` kernel steps and bridges directly via
   `countAv35142_eq_countAv31524` to `countAv31524`.
-/

@[expose] public section

namespace Stats.Permutations

/-! ### 1. Raw `IE_K(35142)` State and Declarative Transition Function -/

/-- Raw state of the Insertion-Encoding pattern automaton `IE_K(35142)`:
- `m`: number of active open slots (`1 ≤ m ≤ K`)
- `r1`: length `m + 1` boolean list (`r1[d] = true` if interior block `1 ≤ d < m` is non-empty)
- `mx2`: length `m + 1` natural list (`mx2[d1]` = largest `d2 ∈ [d1+1, m]` with `u1 < u2` in `B_{d1}, B_{d2}`, or `0`)
- `mask54`: length `m` list where `mask54[b]` (`0 ≤ b < m`) has length `b` and `mask54[b][a] = true`
  when `(x_3, _, x_1, _, x_2)` witnesses `0 ≤ d_3 ≤ a < d_1 ≤ b < d_2 ≤ m`. -/
structure RawState35142 where
  m      : Nat
  r1     : List Bool
  mx2    : List Nat
  mask54 : List (List Bool)
  deriving DecidableEq, Repr

/-- Initial 1-slot state `s0 = (1, [false, false], [0, 0], [[]])`. -/
def initRawState35142 : RawState35142 :=
  { m := 1, r1 := [false, false], mx2 := [0, 0], mask54 := [[]] }

/-- Check whether slot `s` is blocked by the `35142` value-4 guard `∃ a < s, mask54[s][a] = true`. -/
def slotBlocked35142 (mask54 : List (List Bool)) (s : Nat) : Bool :=
  (List.range s).any fun a => (mask54.getD s []).getD a false

/-- Maximum element of a `List Nat` (`0` on `[]`). -/
def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (listMax xs)

/-- Construct the next `RawState35142` after an unblocked non-terminal move `(s, op)`. -/
def buildRawNext35142 (op : Op) (s m_new : Nat) (st : RawState35142) : RawState35142 :=
  let dv := newDv25314 op s
  let r1_f := (List.range (m_new + 1)).map fun nd =>
    if 1 ≤ nd && nd < m_new then
      (nd == dv) || (List.range (st.m + 1)).any (fun d =>
        mapDiv25314 op s d == nd && st.r1.getD d false)
    else false
  let mx2_f := (List.range (m_new + 1)).map fun nd =>
    if 1 ≤ nd && nd < m_new then
      let m1 := listMax ((List.range (st.m + 1)).map fun d =>
        let mx := st.mx2.getD d 0
        if mapDiv25314 op s d == nd && decide (0 < mx) then
          let nd2 := mapDiv25314 op s mx
          if nd < nd2 then nd2 else 0
        else 0)
      let m2 := listMax ((List.range (s + 1)).map fun od1 =>
        if mapDiv25314 op s od1 == nd && st.r1.getD od1 false && decide (nd < dv) then dv
        else 0)
      let v := Nat.max m1 m2
      if nd < v && v ≤ m_new then v else 0
    else 0
  let mask54_f := (List.range m_new).map fun nb =>
    let ob := slotSrc25314 op s nb
    (List.range nb).map fun na =>
      let oa := slotSrc25314 op s na
      ((st.mask54.getD ob []).getD oa false) ||
      (List.range' (s + 1) (st.m - s)).any fun od1 =>
        let mx := st.mx2.getD od1 0
        if 0 < mx then
          let nd1 := mapDiv25314 op s od1
          let nd2 := mapDiv25314 op s mx
          decide (dv ≤ na ∧ na < nd1 ∧ nd1 ≤ nb ∧ nb < nd2)
        else false
  { m := m_new, r1 := r1_f, mx2 := mx2_f, mask54 := mask54_f }

@[simp] theorem buildRawNext35142_m (op : Op) (s m_new : Nat) (st : RawState35142) :
    (buildRawNext35142 op s m_new st).m = m_new := rfl

/-- Result of a single `IE_K(35142)` transition: invalid (`none`), completed (`some none`),
or next open-slot state (`some (some st')`). -/
def rawStep35142 (K : Nat) (st : RawState35142) (mv : Move25314) :
    Option (Option RawState35142) :=
  let (s, op) := mv
  let m := st.m
  if ¬ (s < m) then none
  else if slotBlocked35142 st.mask54 s then none
  else if op == Op.M && decide (K < m + 1) then none
  else if op == Op.F && decide (m == 1) then some none
  else
    match nextSlotCount m op with
    | none => none
    | some m_new => some (some (buildRawNext35142 op s m_new st))

/-- Execute a full move sequence `moves` in `IE_K(35142)` from `st`, returning `true` iff it
reaches `DONE` (`some none`) at the final step. -/
def rawAcceptsFrom35142 (K : Nat) : RawState35142 → List Move25314 → Bool
  | _, [] => false
  | st, [mv] => rawStep35142 K st mv == some none
  | st, mv :: mv2 :: rest =>
    match rawStep35142 K st mv with
    | some (some st') => rawAcceptsFrom35142 K st' (mv2 :: rest)
    | _ => false

/-! ### 2. Galois Connection & Block-Weaving Helper Lemmas -/

private theorem getD_map_range_gen {α : Type} (n : Nat) (f : Nat → α) (i : Nat) (d : α)
    (hi : i < n) : ((List.range n).map f).getD i d = f i := by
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

private theorem le_listMax_of_mem {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ listMax l
  | [], h => nomatch h
  | y :: _ys, h => by
    rw [List.mem_cons] at h
    rcases h with rfl | hy
    · exact Nat.le_max_left x _
    · exact Nat.le_trans (le_listMax_of_mem hy) (Nat.le_max_right y _)

private theorem listMax_le_of_forall {B : Nat} :
    ∀ {l : List Nat}, (∀ x ∈ l, x ≤ B) → listMax l ≤ B
  | [], _ => Nat.zero_le B
  | y :: _ys, h => Nat.max_le.mpr ⟨h y List.mem_cons_self,
      listMax_le_of_forall (fun z hz => h z (List.mem_cons_of_mem y hz))⟩

private theorem nextSlotCount_spec_35142 {m m_new : Nat} {op : Op}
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

/-- **Exact Galois Connection (`mapDiv_le_iff_le_slotSrc`)**:
Across all four insertion operations `Op ∈ {F, L, R, M}`, for `0 ≤ d ≤ m` and `0 ≤ k < m_new`,
`mapDiv25314 op s d ≤ k ↔ d ≤ slotSrc25314 op s k`. -/
theorem mapDiv_le_iff_le_slotSrc {op : Op} {s m m_new d k : Nat}
    (hsm : s < m) (hnext : nextSlotCount m op = some m_new)
    (hd : d ≤ m) (hk : k < m_new) :
    mapDiv25314 op s d ≤ k ↔ d ≤ slotSrc25314 op s k := by
  rcases nextSlotCount_spec_35142 hnext with
    ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [mapDiv25314, slotSrc25314] <;>
    repeat (first | split | omega)

private theorem lt_mapDiv_iff_slotSrc_lt {op : Op} {s m m_new d k : Nat}
    (hsm : s < m) (hnext : nextSlotCount m op = some m_new)
    (hd : d ≤ m) (hk : k < m_new) :
    k < mapDiv25314 op s d ↔ slotSrc25314 op s k < d := by
  have h := mapDiv_le_iff_le_slotSrc hsm hnext hd hk
  omega

private theorem mapDiv_mono {op : Op} {s d1 d2 : Nat} (hle : d1 ≤ d2) :
    mapDiv25314 op s d1 ≤ mapDiv25314 op s d2 := by
  cases op <;> simp only [mapDiv25314] <;> repeat (first | split | omega)

private theorem mapDiv_le_m_new {op : Op} {s m m_new d : Nat}
    (hsm : s < m) (hnext : nextSlotCount m op = some m_new) (hd : d ≤ m) :
    mapDiv25314 op s d ≤ m_new := by
  rcases nextSlotCount_spec_35142 hnext with
    ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [mapDiv25314] <;>
    repeat (first | split | omega)

private theorem newDv_le_m_new {op : Op} {s m m_new : Nat}
    (hsm : s < m) (hnext : nextSlotCount m op = some m_new) :
    newDv25314 op s ≤ m_new := by
  rcases nextSlotCount_spec_35142 hnext with
    ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [newDv25314] <;> omega

private theorem weaveBlocks_step_35142 :
    ∀ (t s : Nat) (op : Op) (blocks : List (List Nat)) (ss' ss : List (List Nat)),
      blocks.length = ss.length + 1 →
      s < ss.length →
      applyOpSlots t s op ss' = some ss →
      weaveBlocks blocks ss = weaveBlocks (applyBlocks t s op blocks) ss'
  | t, 0, op, blocks, ss', ss, hblen, _, happ => by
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
          have ih := weaveBlocks_step_35142 t s op bs rest' rest_out
            (by simp at hblen ⊢; omega) (by simp at hlt; omega) hsub
          cases rest_out with
          | nil => simp at hlt
          | cons r0 rs_out =>
            have hbs_cons : ∃ x y ys, bs = x :: y :: ys := by
              cases bs with
              | nil => simp at hblen
              | cons x xs =>
                cases xs with
                | nil => simp at hblen
                | cons y ys => exact ⟨x, y, ys, rfl⟩
            obtain ⟨x, y, ys, hbs_eq⟩ := hbs_cons
            rw [hbs_eq] at ih ⊢
            cases hb_out : applyBlocks t s op (x :: y :: ys) with
            | nil =>
              have hne_app : ∀ (s0 : Nat) (op0 : Op) (l : List (List Nat)),
                  2 ≤ l.length → applyBlocks t s0 op0 l ≠ [] := by
                intro s0
                induction s0 with
                | zero =>
                  intro op0 l hl
                  cases l with
                  | nil => simp at hl
                  | cons a as =>
                    cases as with
                    | nil => simp at hl
                    | cons b bs' => cases op0 <;> simp [applyBlocks]
                | succ _ _ =>
                  intro op0 l hl
                  cases l with
                  | nil => simp at hl
                  | cons _ _ => simp [applyBlocks]
              exact absurd hb_out (hne_app s op (x :: y :: ys) (by simp))
            | cons b1 bs_out =>
              dsimp only [applyBlocks]
              rw [hb_out]
              dsimp only [weaveBlocks] at ih ⊢
              rw [← hb_out, ih]

private theorem applyBlocks_length_35142 :
    ∀ (t s : Nat) (op : Op) (blocks : List (List Nat)) (m m_new : Nat),
      blocks.length = m + 1 →
      s < m →
      nextSlotCount m op = some m_new →
      (applyBlocks t s op blocks).length = m_new + 1
  | t, 0, op, blocks, m, m_new, hblen, _, hnext => by
    cases blocks with
    | nil => simp at hblen
    | cons b0 bs0 =>
      cases bs0 with
      | nil => simp at hblen; omega
      | cons b1 bs =>
        rcases nextSlotCount_spec_35142 hnext with
          ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (simp [applyBlocks] at hblen ⊢; omega)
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
            rcases nextSlotCount_spec_35142 hnext with
              ⟨rfl, _, hm_eq⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · have hm0_ne1 : m0 ≠ 1 := fun h => hm0_1 ⟨h, rfl⟩
              have hm0_ge2 : 2 ≤ m0 := by omega
              exact ⟨m0 - 1, by simp only [nextSlotCount, hm0_ge2, ↓reduceIte], by omega⟩
            · exact ⟨m0, rfl, rfl⟩
            · exact ⟨m0, rfl, rfl⟩
            · exact ⟨m0 + 1, rfl, rfl⟩
          obtain ⟨m0_new, hn0, rfl⟩ := hnext0
          have ih := applyBlocks_length_35142 t s op bs m0 m0_new (by simp at hblen; omega) (by omega) hn0
          simp [applyBlocks, ih]

private theorem applyBlocks_getD_eq_35142 :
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
          intro d hd; cases d with | zero => omega | succ _ => rfl
        · subst e; refine ⟨rfl, ?_⟩
          intro d hd; cases d with | zero => exact absurd rfl hd | succ _ => rfl
        · subst e; refine ⟨rfl, ?_⟩
          intro d hd; cases d with
          | zero => rfl
          | succ d' => cases d' with | zero => exact absurd rfl hd | succ _ => rfl
        · subst e; refine ⟨rfl, (fun d hd => by cases d with | zero => rfl | succ _ => omega), ?_⟩
          intro d hd; cases d with
          | zero => omega
          | succ d1 => cases d1 with | zero => omega | succ _ => rfl
  | t, s + 1, op, blocks, hlt => by
    cases blocks with
    | nil => simp at hlt
    | cons b0 bs =>
      obtain ⟨hF, hL, hR, hM⟩ := applyBlocks_getD_eq_35142 t s op bs (by simp at hlt; omega)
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

private theorem mem_applyBlocks_iff_35142 {t s : Nat} {op : Op} {blocks : List (List Nat)}
    {m m_new : Nat} (hblen : blocks.length = m + 1) (hsm : s < m)
    (hnext : nextSlotCount m op = some m_new) :
    ∀ (nd : Nat) (x : Nat), nd ≤ m_new →
      (x ∈ (applyBlocks t s op blocks).getD nd [] ↔
        (x = t ∧ nd = newDv25314 op s) ∨
        (∃ od ≤ m, mapDiv25314 op s od = nd ∧ x ∈ blocks.getD od [])) := by
  have hs_blen : s + 1 < blocks.length := by omega
  obtain ⟨hF, hL, hR, hM⟩ := applyBlocks_getD_eq_35142 t s op blocks hs_blen
  intro nd x hnd_le
  rcases nextSlotCount_spec_35142 hnext with
    ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨heq_s, hlt_s, hgt_s⟩ := hF rfl
    simp only [newDv25314, mapDiv25314]
    by_cases hnds : nd = s
    · subst hnds
      rw [heq_s, List.mem_append, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((hx0 | rfl) | hx1)
        · exact Or.inr ⟨nd, by omega, by simp, hx0⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨nd + 1, by omega, by simp, hx1⟩
      · rintro (⟨rfl, _⟩ | ⟨od, _, hmap, hx⟩)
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
          · split at hmap; subst hmap; exact hx; omega
      · rw [hgt_s nd (by omega)]
        constructor
        · intro hx; exact Or.inr ⟨nd + 1, by omega, by simp [show ¬(nd + 1 ≤ s) by omega], hx⟩
        · rintro (⟨_, h2⟩ | ⟨od, _, hmap, hx⟩)
          · exact absurd h2 hnds
          · split at hmap
            · omega
            · have heq_od : od = nd + 1 := by omega
              rwa [← heq_od]
  · obtain ⟨heq_s, hne_s⟩ := hL rfl
    simp only [newDv25314, mapDiv25314]
    by_cases hnds : nd = s
    · subst hnds; rw [heq_s, List.mem_append, List.mem_singleton]
      exact ⟨by rintro (hx | rfl); exact Or.inr ⟨nd, hnd_le, rfl, hx⟩; exact Or.inl ⟨rfl, rfl⟩,
             by rintro (⟨rfl, _⟩ | ⟨od, _, rfl, hx⟩); exact Or.inr rfl; exact Or.inl hx⟩
    · rw [hne_s nd hnds]
      exact ⟨fun hx => Or.inr ⟨nd, hnd_le, rfl, hx⟩,
             by rintro (⟨_, h2⟩ | ⟨od, _, rfl, hx⟩); exact absurd h2 hnds; exact hx⟩
  · obtain ⟨heq_s1, hne_s1⟩ := hR rfl
    simp only [newDv25314, mapDiv25314]
    by_cases hnds : nd = s + 1
    · subst hnds; rw [heq_s1, List.singleton_append, List.mem_cons]
      exact ⟨by rintro (rfl | hx); exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨s + 1, hnd_le, rfl, hx⟩,
             by rintro (⟨rfl, _⟩ | ⟨od, _, rfl, hx⟩); exact Or.inl rfl; exact Or.inr hx⟩
    · rw [hne_s1 nd hnds]
      exact ⟨fun hx => Or.inr ⟨nd, hnd_le, rfl, hx⟩,
             by rintro (⟨_, h2⟩ | ⟨od, _, rfl, hx⟩); exact absurd h2 hnds; exact hx⟩
  · obtain ⟨heq_s1, hle_s, hge_s2⟩ := hM rfl
    simp only [newDv25314, mapDiv25314]
    by_cases hnds : nd = s + 1
    · subst hnds; rw [heq_s1, List.mem_singleton]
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
          · split at hmap; subst hmap; exact hx; omega
      · rw [hge_s2 nd (by omega)]
        constructor
        · intro hx; exact Or.inr ⟨nd - 1, by omega, by simp [show ¬(nd - 1 ≤ s) by omega]; omega, hx⟩
        · rintro (⟨_, h2⟩ | ⟨od, _, hmap, hx⟩)
          · exact absurd h2 hnds
          · split at hmap
            · omega
            · have heq_od : od = nd - 1 := by omega
              rwa [← heq_od]

private theorem getD_mem_flatten_35142 : ∀ (blocks : List (List Nat)) (d x : Nat),
    x ∈ blocks.getD d [] → x ∈ blocks.flatten
  | [], _, _, hx => by simp at hx
  | _ :: _, 0, x, hx => by rw [List.flatten_cons, List.mem_append]; exact Or.inl hx
  | _ :: bs, d + 1, x, hx => by
    rw [List.flatten_cons, List.mem_append]
    exact Or.inr (getD_mem_flatten_35142 bs d x hx)

private theorem flatten_mem_exists_getD_35142 : ∀ (blocks : List (List Nat)) (x : Nat),
    x ∈ blocks.flatten → ∃ d < blocks.length, x ∈ blocks.getD d []
  | [], _, hx => nomatch hx
  | _ :: bs, x, hx => by
    rw [List.flatten_cons, List.mem_append] at hx
    rcases hx with hxb | hxbs
    · exact ⟨0, by simp, hxb⟩
    · obtain ⟨d, hd, hxd⟩ := flatten_mem_exists_getD_35142 bs x hxbs
      exact ⟨d + 1, by simp; omega, hxd⟩

/-! ### 3. Simulation Invariant `(J1)-(J3)` and Preservation (`rawStep35142_preserves_simulates`) -/

/-- Simulation relation connecting concrete placed blocks `blocks` (`blocks.length = st.m + 1`)
with abstract state `st : RawState35142` after inserting `{0, ..., t - 1}`. -/
def Simulates35142 (t : Nat) (blocks : List (List Nat)) (st : RawState35142) : Prop :=
  1 ≤ st.m ∧
  blocks.length = st.m + 1 ∧
  (∀ z ∈ blocks.flatten, z < t) ∧
  (∀ d ≤ st.m, st.mx2.getD d 0 ≤ st.m) ∧
  -- (J1) `r1` records every non-empty interior closed block `1 ≤ d < st.m`:
  (∀ d u, 1 ≤ d → d < st.m → u ∈ blocks.getD d [] → st.r1.getD d false = true) ∧
  -- (J2) `mx2[d1]` upper-bounds every placed `(u1 at d1, u2 at d2)` with `u1 < u2` and `1 ≤ d1 < d2 ≤ st.m`:
  (∀ d1 d2 u1 u2, u1 < u2 → 1 ≤ d1 → d1 < d2 → d2 ≤ st.m →
    u1 ∈ blocks.getD d1 [] → u2 ∈ blocks.getD d2 [] →
    d2 ≤ st.mx2.getD d1 0) ∧
  -- (J3) `mask54[b][a]` records every placed `(u3 at d3 ≤ a < d1 ≤ b < d2 ≤ st.m)` with `u1 < u2 < u3`:
  (∀ a b d3 d1 d2 u1 u2 u3,
    u1 < u2 → u2 < u3 →
    d3 ≤ a → a < d1 → d1 ≤ b → b < d2 → d2 ≤ st.m →
    u3 ∈ blocks.getD d3 [] → u1 ∈ blocks.getD d1 [] → u2 ∈ blocks.getD d2 [] →
    (st.mask54.getD b []).getD a false = true)

theorem rawStep35142_preserves_simulates {K t : Nat} {blocks : List (List Nat)}
    {st st' : RawState35142} {s : Nat} {op : Op}
    (hsim : Simulates35142 t blocks st)
    (hm_le_K : st.m ≤ K)
    (hstep : rawStep35142 K st (s, op) = some (some st')) :
    Simulates35142 (t + 1) (applyBlocks t s op blocks) st' ∧
    st'.m ≤ K ∧
    nextSlotCount st.m op = some st'.m ∧
    s < st.m := by
  obtain ⟨hm_pos, hblen, hlt_t, hmx_le, hJ1, hJ2, hJ3⟩ := hsim
  unfold rawStep35142 at hstep
  dsimp only at hstep
  split at hstep
  · simp at hstep
  · next hs_not =>
    have hsm : s < st.m := Classical.not_not.mp hs_not
    split at hstep
    · simp at hstep
    · next _ =>
      split at hstep
      · simp at hstep
      · next hnot_K =>
        split at hstep
        · simp at hstep
        · next _ =>
          cases hnext : nextSlotCount st.m op with
          | none => rw [hnext] at hstep; simp at hstep
          | some m_new =>
            rw [hnext] at hstep
            simp only [Option.some.injEq] at hstep
            subst hstep
            have hm_new_pos : 1 ≤ m_new := by
              rcases nextSlotCount_spec_35142 hnext with
                ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            have hm_new_le_K : m_new ≤ K := by
              rcases nextSlotCount_spec_35142 hnext with
                ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨rfl, rfl⟩
              · omega
              · omega
              · omega
              · simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at hnot_K
                omega
            have hod_lt_m : ∀ od ≤ st.m, mapDiv25314 op s od < m_new → od < st.m := by
              intro od hod hlt_m
              rcases nextSlotCount_spec_35142 hnext with
                ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                simp only [mapDiv25314] at hlt_m <;>
                repeat (first | split at hlt_m | omega)
            have hblen' := applyBlocks_length_35142 t s op blocks st.m m_new hblen hsm hnext
            refine ⟨⟨hm_new_pos, hblen', ?_, ?_, ?_, ?_, ?_⟩, hm_new_le_K, rfl, hsm⟩
            · -- (0a) All elements of `blocks'` are `< t + 1`
              intro z hz
              obtain ⟨nd, hnd, hz_nd⟩ := flatten_mem_exists_getD_35142 _ z hz
              rcases (mem_applyBlocks_iff_35142 hblen hsm hnext nd z (by omega)).mp hz_nd with
                ⟨rfl, _⟩ | ⟨od, _, _, hz_od⟩
              · omega
              · have := hlt_t z (getD_mem_flatten_35142 blocks od z hz_od); omega
            · -- (0b) `st'.mx2[nd] ≤ m_new` for all `nd ≤ m_new`
              intro nd hnd_le
              dsimp only [buildRawNext35142] at hnd_le ⊢
              rw [getD_map_range_gen (m_new + 1) _ nd 0 (by omega)]
              split
              · split
                · next hcond =>
                  exact of_decide_eq_true (Bool.and_eq_true_iff.mp hcond).2
                · exact Nat.zero_le m_new
              · exact Nat.zero_le m_new
            · -- (J1) `r1` preservation
              intro nd u hnd_ge1 hnd_lt hu_mem
              dsimp only [buildRawNext35142] at hnd_lt ⊢
              rw [getD_map_range_gen (m_new + 1) _ nd false (by omega)]
              have hcond : (1 ≤ nd && nd < m_new) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hnd_ge1, hnd_lt⟩
              simp only [hcond, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
                List.mem_range, Bool.and_eq_true]
              rcases (mem_applyBlocks_iff_35142 hblen hsm hnext nd u (by omega)).mp hu_mem with
                ⟨_, rfl⟩ | ⟨od, hod_le, hmap, hu_b⟩
              · exact Or.inl rfl
              · have hod_pos : 1 ≤ od := by
                  cases od with
                  | zero =>
                    have : mapDiv25314 op s 0 = 0 := by cases op <;> simp [mapDiv25314]
                    omega
                  | succ _ => omega
                have hod_lt : od < st.m := hod_lt_m od hod_le (by omega)
                exact Or.inr ⟨od, by omega, hmap, hJ1 od u hod_pos hod_lt hu_b⟩
            · -- (J2) `mx2` preservation
              intro nd1 nd2 u1 u2 hu12 hnd1_ge1 hnd1_lt_nd2 hnd2_le hu1_mem hu2_mem
              dsimp only [buildRawNext35142] at hnd2_le ⊢
              have hnd1_lt : nd1 < m_new := by omega
              rw [getD_map_range_gen (m_new + 1) _ nd1 0 (by omega)]
              have hcond : (1 ≤ nd1 && nd1 < m_new) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hnd1_ge1, hnd1_lt⟩
              simp only [hcond, ↓reduceIte]
              -- Upper bound `v ≤ m_new` holds unconditionally because `st.mx2[d] ≤ st.m` and `dv ≤ m_new`!
              let f1 := fun d =>
                let mx := st.mx2.getD d 0
                if mapDiv25314 op s d == nd1 && decide (0 < mx) then
                  let nd2' := mapDiv25314 op s mx
                  if nd1 < nd2' then nd2' else 0
                else 0
              let f2 := fun od1 =>
                if mapDiv25314 op s od1 == nd1 && st.r1.getD od1 false && decide (nd1 < newDv25314 op s) then
                  newDv25314 op s
                else 0
              have hm1_le : listMax ((List.range (st.m + 1)).map f1) ≤ m_new := by
                apply listMax_le_of_forall
                intro x hx
                rw [List.mem_map] at hx
                obtain ⟨d, hd_in, rfl⟩ := hx
                rw [List.mem_range] at hd_in
                dsimp only [f1]
                split
                · split
                  · exact mapDiv_le_m_new hsm hnext (hmx_le d (by omega))
                  · exact Nat.zero_le m_new
                · exact Nat.zero_le m_new
              have hm2_le : listMax ((List.range (s + 1)).map f2) ≤ m_new := by
                apply listMax_le_of_forall
                intro x hx
                rw [List.mem_map] at hx
                obtain ⟨od1, _, rfl⟩ := hx
                dsimp only [f2]
                split
                · exact newDv_le_m_new hsm hnext
                · exact Nat.zero_le m_new
              have hv_le : Nat.max (listMax ((List.range (st.m + 1)).map f1))
                  (listMax ((List.range (s + 1)).map f2)) ≤ m_new :=
                Nat.max_le.mpr ⟨hm1_le, hm2_le⟩
              suffices hge : nd2 ≤ Nat.max (listMax ((List.range (st.m + 1)).map f1))
                  (listMax ((List.range (s + 1)).map f2)) by
                have hlt_v : nd1 < Nat.max (listMax ((List.range (st.m + 1)).map f1))
                    (listMax ((List.range (s + 1)).map f2)) := by omega
                have hvc : (nd1 < Nat.max (listMax ((List.range (st.m + 1)).map f1))
                    (listMax ((List.range (s + 1)).map f2)) &&
                  Nat.max (listMax ((List.range (st.m + 1)).map f1))
                    (listMax ((List.range (s + 1)).map f2)) ≤ m_new) = true := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨hlt_v, hv_le⟩
                change nd2 ≤ (if (nd1 < Nat.max (listMax ((List.range (st.m + 1)).map f1))
                    (listMax ((List.range (s + 1)).map f2)) &&
                  Nat.max (listMax ((List.range (st.m + 1)).map f1))
                    (listMax ((List.range (s + 1)).map f2)) ≤ m_new) = true
                  then Nat.max (listMax ((List.range (st.m + 1)).map f1))
                    (listMax ((List.range (s + 1)).map f2))
                  else 0)
                rw [hvc]; simp only [↓reduceIte]; exact hge
              -- Extract preimage of `u1` (`u1 < u2 ≤ t`, so `u1 < t`)
              rcases (mem_applyBlocks_iff_35142 hblen hsm hnext nd1 u1 (by omega)).mp hu1_mem with
                ⟨rfl, _⟩ | ⟨od1, hod1_le, hmap1, hu1_b⟩
              · rcases (mem_applyBlocks_iff_35142 hblen hsm hnext nd2 u2 hnd2_le).mp hu2_mem with
                  ⟨rfl, _⟩ | ⟨od2, _, _, hu2_b⟩
                · omega
                · have := hlt_t u2 (getD_mem_flatten_35142 blocks od2 u2 hu2_b); omega
              · have hod1_pos : 1 ≤ od1 := by
                  cases od1 with
                  | zero =>
                    have : mapDiv25314 op s 0 = 0 := by cases op <;> simp [mapDiv25314]
                    omega
                  | succ _ => omega
                have hod1_lt : od1 < st.m := hod_lt_m od1 hod1_le (by omega)
                rcases (mem_applyBlocks_iff_35142 hblen hsm hnext nd2 u2 hnd2_le).mp hu2_mem with
                  ⟨rfl, rfl⟩ | ⟨od2, hod2_le, hmap2, hu2_b⟩
                · -- `u2 = t` (`nd2 = dv > nd1`): `od1 ≤ s`, witnessed in `m2`!
                  have hod1_le_s : od1 ≤ s := by
                    cases op <;> simp only [newDv25314, mapDiv25314] at hnd1_lt_nd2 hmap1 <;>
                      repeat (first | split at hmap1 | omega)
                  have hr1_old := hJ1 od1 u1 hod1_pos hod1_lt hu1_b
                  have hf2_eq : f2 od1 = newDv25314 op s := by
                    dsimp only [f2]
                    simp only [hmap1, beq_self_eq_true, hr1_old, hnd1_lt_nd2, decide_true,
                      Bool.and_self, ↓reduceIte]
                  have hmem2 : newDv25314 op s ∈ (List.range (s + 1)).map f2 :=
                    List.mem_map.mpr ⟨od1, List.mem_range.mpr (by omega), hf2_eq⟩
                  exact Nat.le_trans (le_listMax_of_mem hmem2) (Nat.le_max_right _ _)
                · -- `u2 < t` at `od2 > od1`: witnessed in `m1`!
                  have hod1_lt_od2 : od1 < od2 := by
                    refine Classical.byContradiction fun hle => ?_
                    have := mapDiv_mono (op := op) (s := s) (show od2 ≤ od1 by omega)
                    omega
                  have hmx_old := hJ2 od1 od2 u1 u2 hu12 hod1_pos hod1_lt_od2 hod2_le hu1_b hu2_b
                  have hmx_pos : 0 < st.mx2.getD od1 0 := by omega
                  have hnd2_le_mx : nd2 ≤ mapDiv25314 op s (st.mx2.getD od1 0) := by
                    rw [← hmap2]; exact mapDiv_mono hmx_old
                  have hf1_eq : f1 od1 = mapDiv25314 op s (st.mx2.getD od1 0) := by
                    dsimp only [f1]
                    have hlt_mx : nd1 < mapDiv25314 op s (st.mx2.getD od1 0) := by omega
                    simp only [hmap1, beq_self_eq_true, hmx_pos, decide_true, Bool.and_self,
                      ↓reduceIte, hlt_mx]
                  have hmem1 : mapDiv25314 op s (st.mx2.getD od1 0) ∈ (List.range (st.m + 1)).map f1 :=
                    List.mem_map.mpr ⟨od1, List.mem_range.mpr (by omega), hf1_eq⟩
                  exact Nat.le_trans hnd2_le_mx
                    (Nat.le_trans (le_listMax_of_mem hmem1) (Nat.le_max_left _ _))
            · -- (J3) `mask54` preservation via Galois connection `mapDiv_le_iff_le_slotSrc`!
              intro na nb nd3 nd1 nd2 u1 u2 u3 hu12 hu23 hnd3_na hna_nd1 hnd1_nb hnb_nd2 hnd2_le
                hu3_mem hu1_mem hu2_mem
              dsimp only [buildRawNext35142] at hnd2_le ⊢
              have hnb_lt : nb < m_new := by omega
              have hna_lt : na < nb := by omega
              rw [getD_map_range_gen m_new _ nb [] hnb_lt,
                  getD_map_range_gen nb _ na false hna_lt]
              simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range']
              -- Extract preimages of `u1 < u2 < u3 ≤ t` (`u1 < t`, `u2 < t`)
              have hu3_le_t : u3 ≤ t := by
                rcases (mem_applyBlocks_iff_35142 hblen hsm hnext nd3 u3 (by omega)).mp hu3_mem with
                  ⟨rfl, _⟩ | ⟨od3, _, _, hu3_b⟩
                · omega
                · have := hlt_t u3 (getD_mem_flatten_35142 blocks od3 u3 hu3_b); omega
              rcases (mem_applyBlocks_iff_35142 hblen hsm hnext nd1 u1 (by omega)).mp hu1_mem with
                ⟨rfl, _⟩ | ⟨od1, hod1_le, hmap1, hu1_b⟩
              · omega
              rcases (mem_applyBlocks_iff_35142 hblen hsm hnext nd2 u2 hnd2_le).mp hu2_mem with
                ⟨rfl, _⟩ | ⟨od2, hod2_le, hmap2, hu2_b⟩
              · omega
              rcases (mem_applyBlocks_iff_35142 hblen hsm hnext nd3 u3 (by omega)).mp hu3_mem with
                ⟨rfl, rfl⟩ | ⟨od3, hod3_le, hmap3, hu3_b⟩
              · -- Case B (`u3 = t`, `nd3 = dv`): Phase 3 sets `mask54[nb][na]` from `st.mx2[od1]`!
                have hs_lt_od1 : s < od1 := by
                  cases op <;> simp only [newDv25314, mapDiv25314] at hnd3_na hna_nd1 hmap1 <;>
                    repeat (first | split at hmap1 | omega)
                have hod1_lt_od2 : od1 < od2 := by
                  refine Classical.byContradiction fun hle => ?_
                  have := mapDiv_mono (op := op) (s := s) (show od2 ≤ od1 by omega)
                  omega
                have hmx_old := hJ2 od1 od2 u1 u2 hu12 (by omega) hod1_lt_od2 hod2_le hu1_b hu2_b
                have hmx_pos : 0 < st.mx2.getD od1 0 := by omega
                have hnd2_le_mx : nd2 ≤ mapDiv25314 op s (st.mx2.getD od1 0) := by
                  rw [← hmap2]; exact mapDiv_mono hmx_old
                refine Or.inr ⟨od1, ⟨od1 - (s + 1), by omega, by omega⟩, ?_⟩
                simp only [hmx_pos, ↓reduceIte, decide_eq_true_eq]
                exact ⟨hnd3_na, by omega, by omega, by omega⟩
              · -- Case A (`u3 < t` at `od3`): 4 applications of Galois connection `mapDiv_le_iff_le_slotSrc`!
                have hod3_oa : od3 ≤ slotSrc25314 op s na :=
                  (mapDiv_le_iff_le_slotSrc hsm hnext hod3_le (by omega)).mp (by omega)
                have hoa_od1 : slotSrc25314 op s na < od1 :=
                  (lt_mapDiv_iff_slotSrc_lt hsm hnext hod1_le (by omega)).mp (by omega)
                have hod1_ob : od1 ≤ slotSrc25314 op s nb :=
                  (mapDiv_le_iff_le_slotSrc hsm hnext hod1_le hnb_lt).mp (by omega)
                have hob_od2 : slotSrc25314 op s nb < od2 :=
                  (lt_mapDiv_iff_slotSrc_lt hsm hnext hod2_le hnb_lt).mp (by omega)
                exact Or.inl (hJ3 (slotSrc25314 op s na) (slotSrc25314 op s nb)
                  od3 od1 od2 u1 u2 u3 hu12 hu23 hod3_oa hoa_od1 hod1_ob hob_od2 hod2_le
                  hu3_b hu1_b hu2_b)

/-! ### 4. Tagged Weaving Order & `Avoids35142` Soundness (`avoids35142_of_rawAccepts`) -/

private theorem tagWeave_map_val_35142 :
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
    have ih := tagWeave_map_val_35142 (k + 1) (b1 :: bs) ss (by simp at h ⊢; omega)
    simp only [tagWeave, weaveBlocks, List.map_append, List.map_map]
    rw [ih]
    have e1 : List.map ((fun e : Bool × Nat × Nat => e.2.2) ∘ fun x => (false, k, x)) b = b :=
      List.map_id b
    have e2 : List.map ((fun e : Bool × Nat × Nat => e.2.2) ∘ fun y => (true, k, y)) s = s :=
      List.map_id s
    rw [e1, e2]

private theorem tagWeave_mem_inv_35142 :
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
    injection heq with ef er; injection er with ei ev; subst ef ei ev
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
    · obtain ⟨hge, hfb, hfs⟩ := tagWeave_mem_inv_35142 (k + 1) (b1 :: bs) ss flag idx val
        (by simp at hlen ⊢; omega) hrest
      have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
      refine ⟨by omega, fun hf => ?_, fun ht => ?_⟩
      · obtain ⟨h1, h2⟩ := hfb hf
        exact ⟨by simp at h1 ⊢; omega, by rw [hsub]; simpa using h2⟩
      · obtain ⟨h1, h2⟩ := hfs ht
        exact ⟨by simp at h1 ⊢; omega, by rw [hsub]; simpa using h2⟩

private theorem subseq2_append_35142 {α : Type} {A B p1 p2 p3 : List α} {t1 t2 : α}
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

private theorem subseq2_map_inv_35142 {α β : Type} {f : α → β} {l : List α} {p1 p2 p3 : List β} {y1 y2 : β}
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

private theorem tagWeave_order_fs :
    ∀ (k : Nat) (blocks ss : List (List Nat)) (p1 p2 p3 : List (Bool × Nat × Nat))
      (t1 t2 : Bool × Nat × Nat),
      blocks.length = ss.length + 1 →
      tagWeave k blocks ss = p1 ++ [t1] ++ p2 ++ [t2] ++ p3 →
      (t1.1 = false → t2.1 = true → t1.2.1 ≤ t2.2.1) ∧
      (t1.1 = true → t2.1 = false → t1.2.1 < t2.2.1)
  | _, [], _, _, _, _, _, _, hlen, _ => by simp at hlen
  | _, [_], [], _, _, _, t1, t2, _, heq => by
    simp only [tagWeave] at heq
    obtain ⟨_, _, _, _, _, e1, e2, _⟩ := subseq2_map_inv_35142 heq
    subst e1 e2
    exact ⟨(fun _ h => nomatch h), (fun h _ => nomatch h)⟩
  | _, [_], _ :: _, _, _, _, _, _, hlen, _ => by simp at hlen
  | _, _ :: _ :: _, [], _, _, _, _, _, hlen, _ => by simp at hlen
  | k, b :: b1 :: bs, s :: ss, p1, p2, p3, t1, t2, hlen, heq => by
    have hlen' : (b1 :: bs).length = ss.length + 1 := by simp at hlen ⊢; omega
    simp only [tagWeave] at heq
    have heq_assoc : ((b.map fun x => (false, k, x)) ++ (s.map fun y => (true, k, y))) ++
        tagWeave (k + 1) (b1 :: bs) ss = p1 ++ [t1] ++ p2 ++ [t2] ++ p3 := by
      simpa [List.append_assoc] using heq
    rcases subseq2_append_35142 heq_assoc with ⟨q1, q2, q3, hBS⟩ | ⟨q1, q2, q3, hRest⟩ | ⟨ht1_BS, ht2_Rest⟩
    · rcases subseq2_append_35142 hBS with ⟨r1, r2, r3, hB⟩ | ⟨r1, r2, r3, hS⟩ | ⟨ht1_B, ht2_S⟩
      · obtain ⟨_, _, _, _, _, e1, e2, _⟩ := subseq2_map_inv_35142 hB
        subst e1 e2; exact ⟨(fun _ h => nomatch h), (fun h _ => nomatch h)⟩
      · obtain ⟨_, _, _, _, _, e1, e2, _⟩ := subseq2_map_inv_35142 hS
        subst e1 e2; exact ⟨(fun h _ => nomatch h), (fun _ h => nomatch h)⟩
      · rw [List.mem_map] at ht1_B ht2_S
        obtain ⟨_, _, rfl⟩ := ht1_B; obtain ⟨_, _, rfl⟩ := ht2_S
        exact ⟨(fun _ _ => Nat.le_refl k), (fun h _ => nomatch h)⟩
    · exact tagWeave_order_fs (k + 1) (b1 :: bs) ss q1 q2 q3 t1 t2 hlen' hRest
    · obtain ⟨hge_k1, _, _⟩ := tagWeave_mem_inv_35142 (k + 1) (b1 :: bs) ss t2.1 t2.2.1 t2.2.2 hlen'
        (by rcases t2 with ⟨_, _, _⟩; exact ht2_Rest)
      rw [List.mem_append, List.mem_map, List.mem_map] at ht1_BS
      rcases ht1_BS with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact ⟨(fun _ _ => by dsimp; omega), (fun h _ => nomatch h)⟩
      · exact ⟨(fun h _ => nomatch h), (fun _ _ => by dsimp; omega)⟩

private theorem split_getD_35142 :
    ∀ (l : List Nat) (i : Nat), i < l.length →
      ∃ pre suf, l = pre ++ [l.getD i 0] ++ suf ∧ pre.length = i
  | [], _, hi => absurd hi (by simp)
  | x :: xs, 0, _ => ⟨[], xs, rfl, rfl⟩
  | x :: xs, i + 1, hi => by
    obtain ⟨pre, suf, heq, hlen⟩ := split_getD_35142 xs i (by simp at hi; omega)
    refine ⟨x :: pre, suf, ?_, by simp [hlen]⟩
    simp only [List.getD_cons_succ, List.cons_append]
    exact congrArg (x :: ·) heq

private theorem hasSubseq5_of_indices_35142 {p : List Nat} {i1 i2 i3 i4 i5 : Nat}
    (h12 : i1 < i2) (h23 : i2 < i3) (h34 : i3 < i4) (h45 : i4 < i5) (h5 : i5 < p.length) :
    HasSubseq5 (p.getD i1 0) (p.getD i2 0) (p.getD i3 0) (p.getD i4 0) (p.getD i5 0) p := by
  obtain ⟨pre5, p6, heq5, hlen5⟩ := split_getD_35142 p i5 h5
  obtain ⟨pre4, p5, heq4, hlen4⟩ := split_getD_35142 pre5 i4 (by omega)
  obtain ⟨pre3, p4, heq3, hlen3⟩ := split_getD_35142 pre4 i3 (by omega)
  obtain ⟨pre2, p3, heq2, hlen2⟩ := split_getD_35142 pre3 i2 (by omega)
  obtain ⟨p1, p2, heq1, _⟩ := split_getD_35142 pre2 i1 (by omega)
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

private theorem hasSubseq5_map_inv_35142 {α β : Type} {f : α → β} {l : List α} {b e c a d : β}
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

private theorem nodup_unique_slot_idx_35142 :
    ∀ (ss : List (List Nat)) (i j x : Nat),
      ss.flatten.Nodup → i < ss.length → j < ss.length →
      x ∈ ss.getD i [] → x ∈ ss.getD j [] → i = j
  | [], _, _, _, _, hi, _, _, _ => absurd hi (by simp)
  | _ :: _, 0, 0, _, _, _, _, _, _ => rfl
  | u :: rs, 0, j + 1, x, hnd, _, _, hxi, hxj => by
    have hsp := List.nodup_append.mp (by rwa [List.flatten_cons] at hnd)
    have hxr : x ∈ rs.flatten := getD_mem_flatten_35142 rs j x hxj
    exact absurd rfl (hsp.2.2 x hxi x hxr)
  | u :: rs, i + 1, 0, x, hnd, _, _, hxi, hxj => by
    have hsp := List.nodup_append.mp (by rwa [List.flatten_cons] at hnd)
    have hxr : x ∈ rs.flatten := getD_mem_flatten_35142 rs i x hxi
    exact absurd rfl (hsp.2.2 x hxj x hxr)
  | u :: rs, i + 1, j + 1, x, hnd, hi, hj, hxi, hxj => by
    have hsp := List.nodup_append.mp (by rwa [List.flatten_cons] at hnd)
    have eq := nodup_unique_slot_idx_35142 rs i j x hsp.2.1 (by simp at hi; omega) (by simp at hj; omega)
      hxi hxj
    omega

private theorem mem_slot_of_applyOpSlots :
    ∀ (t s : Nat) (op : Op) (ss' ss : List (List Nat)),
      applyOpSlots t s op ss' = some ss →
      t ∈ ss.getD s []
  | t, 0, Op.F, _, ss, h => by simp [applyOpSlots] at h; subst h; simp
  | t, 0, Op.L, ss', ss, h => by
    cases ss' with | nil => simp [applyOpSlots] at h | cons s0 r => simp [applyOpSlots] at h; subst h; simp
  | t, 0, Op.R, ss', ss, h => by
    cases ss' with | nil => simp [applyOpSlots] at h | cons s0 r => simp [applyOpSlots] at h; subst h; simp
  | t, 0, Op.M, ss', ss, h => by
    cases ss' with
    | nil => simp [applyOpSlots] at h
    | cons s0 r0 =>
      cases r0 with
      | nil => simp [applyOpSlots] at h
      | cons s1 r => simp [applyOpSlots] at h; subst h; simp
  | t, s + 1, op, [], _, h => by simp [applyOpSlots] at h
  | t, s + 1, op, u :: rest, ss, h => by
    simp only [applyOpSlots] at h
    cases hs : applyOpSlots t s op rest with
    | none => rw [hs] at h; simp at h
    | some out =>
      rw [hs, Option.some.injEq] at h; subst h
      simpa using mem_slot_of_applyOpSlots t s op rest out hs

/-- Key simulation safety theorem: from any `Simulates35142 t blocks st` with `t ≤ x4`,
no accepted suffix trace can create an occurrence `(x3, x5, x1, x4, x2)` of `35142`
(`x1 < x2 < x3 < x4 < x5`). -/
private theorem not_hasSubseq5_35142_of_simulates {K : Nat} :
    ∀ (moves : List Move25314) (t : Nat) (blocks : List (List Nat)) (st : RawState35142)
      (ss : List (List Nat)) (x1 x2 x3 x4 x5 : Nat),
      Simulates35142 t blocks st →
      st.m ≤ K →
      rawAcceptsFrom35142 K st moves = true →
      evalSlots t st.m moves = some ss →
      t ≤ x4 → x1 < x2 → x2 < x3 → x3 < x4 → x4 < x5 →
      ¬ HasSubseq5 x3 x5 x1 x4 x2 (weaveBlocks blocks ss)
  | [], _, _, _, _, _, _, _, _, _, _, _, hacc, _, _, _, _, _, _ => by
    simp [rawAcceptsFrom35142] at hacc
  | [mv], t, blocks, st, ss, x1, x2, x3, x4, x5, hsim, _, _, hev, htx4, _, _, _, hx45 => by
    obtain ⟨_, hblen, hlt_t, _, _, _, _⟩ := hsim
    obtain ⟨_, hslen, _, _, _, hsmem⟩ := evalSlots_spec [mv] t st.m ss hev
    intro hsub5
    obtain ⟨p1, p2, p3, p4, p5, p6, heq⟩ := hsub5
    have hx5_in : x5 ∈ weaveBlocks blocks ss := by rw [heq]; simp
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
    rcases hmem_weave blocks ss x5 (by omega) hx5_in with hxb | hxs
    · have := hlt_t x5 hxb; omega
    · have := (hsmem x5).mp hxs; simp at this; omega
  | (s, op) :: mv2 :: rest, t, blocks, st, ss, x1, x2, x3, x4, x5,
      hsim, hm_le_K, hacc, hev, htx4, hx12, hx23, hx34, hx45 => by
    simp only [rawAcceptsFrom35142] at hacc
    cases hstep : rawStep35142 K st (s, op) with
    | none => rw [hstep] at hacc; simp at hacc
    | some opt_st =>
      cases opt_st with
      | none => rw [hstep] at hacc; simp at hacc
      | some st' =>
        rw [hstep] at hacc
        obtain ⟨hsim', hm'_le_K, hnext, hsm⟩ :=
          rawStep35142_preserves_simulates hsim hm_le_K hstep
        have hev_orig := hev
        simp only [evalSlots, hsm, ↓reduceIte, hnext] at hev
        cases hev' : evalSlots (t + 1) st'.m (mv2 :: rest) with
        | none => rw [hev'] at hev; simp at hev
        | some ss' =>
          rw [hev'] at hev
          obtain ⟨_, hslen, _, _, hnd_ss, hsmem_all⟩ :=
            evalSlots_spec ((s, op) :: mv2 :: rest) t st.m ss hev_orig
          have ht_in_s : t ∈ ss.getD s [] := mem_slot_of_applyOpSlots t s op ss' ss hev
          by_cases hx4_eq : x4 = t
          · -- Crucial case `x4 = t`: contradicts `slotBlocked35142 st.mask54 s = false`!
            subst t
            intro hsub5
            have hblen_ss : blocks.length = ss.length + 1 := by have := hsim.2.1; omega
            rw [← tagWeave_map_val_35142 0 blocks ss hblen_ss] at hsub5
            obtain ⟨t1, t2, t3, t4, t5, q1, q2, q3, q4, q5, q6,
              ft1, ft2, ft3, ft4, ft5, htag_eq⟩ := hasSubseq5_map_inv_35142 hsub5
            rcases t1 with ⟨f1, d3, v1⟩; dsimp only at ft1; subst v1
            rcases t2 with ⟨f2, a_idx, v2⟩; dsimp only at ft2; subst v2
            rcases t3 with ⟨f3, d1, v3⟩; dsimp only at ft3; subst v3
            rcases t4 with ⟨f4, s_idx, v4⟩; dsimp only at ft4; subst v4
            rcases t5 with ⟨f5, d2, v5⟩; dsimp only at ft5; subst v5
            have mem1 : (f1, d3, x3) ∈ tagWeave 0 blocks ss := by rw [htag_eq]; simp
            have mem2 : (f2, a_idx, x5) ∈ tagWeave 0 blocks ss := by rw [htag_eq]; simp
            have mem3 : (f3, d1, x1) ∈ tagWeave 0 blocks ss := by rw [htag_eq]; simp
            have mem4 : (f4, s_idx, x4) ∈ tagWeave 0 blocks ss := by rw [htag_eq]; simp
            have mem5 : (f5, d2, x2) ∈ tagWeave 0 blocks ss := by rw [htag_eq]; simp
            obtain ⟨_, hx3_f, hx3_t⟩ := tagWeave_mem_inv_35142 0 blocks ss f1 d3 x3 hblen_ss mem1
            obtain ⟨_, hx5_f, hx5_t⟩ := tagWeave_mem_inv_35142 0 blocks ss f2 a_idx x5 hblen_ss mem2
            obtain ⟨_, hx1_f, hx1_t⟩ := tagWeave_mem_inv_35142 0 blocks ss f3 d1 x1 hblen_ss mem3
            obtain ⟨_, hx4_f, hx4_t⟩ := tagWeave_mem_inv_35142 0 blocks ss f4 s_idx x4 hblen_ss mem4
            obtain ⟨_, hx2_f, hx2_t⟩ := tagWeave_mem_inv_35142 0 blocks ss f5 d2 x2 hblen_ss mem5
            have hf1 : f1 = false := by
              cases f1 with
              | false => rfl
              | true => have := (hsmem_all x3).mp (getD_mem_flatten_35142 ss d3 x3 (hx3_t rfl).2); omega
            have hf2 : f2 = true := by
              cases f2 with
              | true => rfl
              | false => have := hsim.2.2.1 x5 (getD_mem_flatten_35142 blocks a_idx x5 (hx5_f rfl).2); omega
            have hf3 : f3 = false := by
              cases f3 with
              | false => rfl
              | true => have := (hsmem_all x1).mp (getD_mem_flatten_35142 ss d1 x1 (hx1_t rfl).2); omega
            have hf4 : f4 = true := by
              cases f4 with
              | true => rfl
              | false => have := hsim.2.2.1 x4 (getD_mem_flatten_35142 blocks s_idx x4 (hx4_f rfl).2); omega
            have hf5 : f5 = false := by
              cases f5 with
              | false => rfl
              | true => have := (hsmem_all x2).mp (getD_mem_flatten_35142 ss d2 x2 (hx2_t rfl).2); omega
            subst hf1 hf2 hf3 hf4 hf5
            dsimp only [Nat.sub_zero] at hx3_f hx5_t hx1_f hx4_t hx2_f
            have hs_eq : s_idx = s := nodup_unique_slot_idx_35142 ss s_idx s x4 hnd_ss
              (hx4_t rfl).1 (by omega) (hx4_t rfl).2 ht_in_s
            subst s_idx
            have ord12 := (tagWeave_order_fs 0 blocks ss q1 q2
              (q3 ++ [(false, d1, x1)] ++ q4 ++ [(true, s, x4)] ++ q5 ++ [(false, d2, x2)] ++ q6)
              (false, d3, x3) (true, a_idx, x5) hblen_ss
              (by simpa [List.append_assoc] using htag_eq)).1 rfl rfl
            have ord23 := (tagWeave_order_fs 0 blocks ss (q1 ++ [(false, d3, x3)] ++ q2) q3
              (q4 ++ [(true, s, x4)] ++ q5 ++ [(false, d2, x2)] ++ q6)
              (true, a_idx, x5) (false, d1, x1) hblen_ss
              (by simpa [List.append_assoc] using htag_eq)).2 rfl rfl
            have ord34 := (tagWeave_order_fs 0 blocks ss
              (q1 ++ [(false, d3, x3)] ++ q2 ++ [(true, a_idx, x5)] ++ q3) q4
              (q5 ++ [(false, d2, x2)] ++ q6)
              (false, d1, x1) (true, s, x4) hblen_ss
              (by simpa [List.append_assoc] using htag_eq)).1 rfl rfl
            have ord45 := (tagWeave_order_fs 0 blocks ss
              (q1 ++ [(false, d3, x3)] ++ q2 ++ [(true, a_idx, x5)] ++ q3 ++ [(false, d1, x1)] ++ q4) q5 q6
              (true, s, x4) (false, d2, x2) hblen_ss
              (by simpa [List.append_assoc] using htag_eq)).2 rfl rfl
            dsimp only at ord12 ord23 ord34 ord45
            have hd2_le_m : d2 ≤ st.m := by have := (hx2_f rfl).1; have := hsim.2.1; omega
            have hbit := hsim.2.2.2.2.2.2 a_idx s d3 d1 d2 x1 x2 x3 hx12 hx23
              ord12 ord23 ord34 ord45 hd2_le_m (hx3_f rfl).2 (hx1_f rfl).2 (hx2_f rfl).2
            have hblocked : slotBlocked35142 st.mask54 s = true := by
              simp only [slotBlocked35142, List.any_eq_true, List.mem_range]
              exact ⟨a_idx, by omega, hbit⟩
            unfold rawStep35142 at hstep
            dsimp only at hstep
            simp [hsm, hblocked] at hstep
          · -- `t + 1 ≤ x4`: advance `weaveBlocks` to `t + 1` and apply IH!
            have hblen_ss : blocks.length = ss.length + 1 := by have := hsim.2.1; omega
            rw [weaveBlocks_step_35142 t s op blocks ss' ss hblen_ss (by omega) hev]
            exact not_hasSubseq5_35142_of_simulates (mv2 :: rest) (t + 1)
              (applyBlocks t s op blocks) st' ss' x1 x2 x3 x4 x5 hsim' hm'_le_K hacc hev'
              (by omega) hx12 hx23 hx34 hx45

theorem evalSlots_of_rawAccepts35142 :
    ∀ (K : Nat) (moves : List Move25314) (t : Nat) (st : RawState35142),
      1 ≤ st.m → rawAcceptsFrom35142 K st moves = true →
      ∃ ss, evalSlots t st.m moves = some ss
  | _, [], _, _, _, hacc => by simp [rawAcceptsFrom35142] at hacc
  | K, [mv], t, st, _, hacc => by
    simp only [rawAcceptsFrom35142, beq_iff_eq] at hacc
    rcases mv with ⟨s, op⟩
    unfold rawStep35142 at hacc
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
  | K, (s, op) :: mv2 :: rest, t, st, _, hacc => by
    simp only [rawAcceptsFrom35142] at hacc
    cases hstep : rawStep35142 K st (s, op) with
    | none => rw [hstep] at hacc; simp at hacc
    | some opt_st =>
      cases opt_st with
      | none => rw [hstep] at hacc; simp at hacc
      | some st' =>
        rw [hstep] at hacc
        have hex : s < st.m ∧ nextSlotCount st.m op = some st'.m ∧ 1 ≤ st'.m := by
          unfold rawStep35142 at hstep; dsimp only at hstep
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
                      rcases nextSlotCount_spec_35142 hn with
                        ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
                    subst hstep; dsimp only [buildRawNext35142_m]; exact ⟨hsm, rfl, hm_new_pos⟩
        obtain ⟨hsm, hnext, hm'_pos⟩ := hex
        obtain ⟨ss', hev'⟩ := evalSlots_of_rawAccepts35142 K (mv2 :: rest) (t + 1) st' hm'_pos hacc
        obtain ⟨_, hslen', _, _, _, _⟩ := evalSlots_spec (mv2 :: rest) (t + 1) st'.m ss' hev'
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
                rcases nextSlotCount_spec_35142 hn0 with
                  ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> simp at * <;> omega
              | cons u us =>
                by_cases hm0'1 : m0' = 1 ∧ op0 = Op.F
                · obtain ⟨rfl, rfl⟩ := hm0'1
                  rcases nextSlotCount_spec_35142 hn0 with
                    ⟨_, _, hm_eq⟩ | ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
                  · have hus : us = [] := by simpa using hm_eq
                    have hs0'0 : s0' = 0 := by omega
                    subst hus hs0'0
                    exact ⟨[u, [t]], rfl⟩
                  · nomatch hc
                  · nomatch hc
                  · nomatch hc
                · have hn_us : nextSlotCount m0' op0 = some us.length := by
                    rcases nextSlotCount_spec_35142 hn0 with
                      ⟨rfl, _, hm_eq⟩ | ⟨rfl, hm_eq⟩ | ⟨rfl, hm_eq⟩ | ⟨rfl, hm_eq⟩
                    · have hm0_ne1 : m0' ≠ 1 := fun h => hm0'1 ⟨h, rfl⟩
                      have hm2 : 2 ≤ m0' := by omega
                      simp only [nextSlotCount, hm2, ↓reduceIte, Option.some.injEq]
                      simp at hm_eq; omega
                    · simp [nextSlotCount] at hm_eq ⊢; omega
                    · simp [nextSlotCount] at hm_eq ⊢; omega
                    · simp [nextSlotCount] at hm_eq ⊢; omega
                  obtain ⟨out_us, hout⟩ := ihs m0' op0 us (by omega) hn_us
                  exact ⟨u :: out_us, by simp [applyOpSlots, hout]⟩
        obtain ⟨ss, hss⟩ := happ_ok s st.m op ss' hsm (by rw [hslen']; exact hnext)
        exact ⟨ss, by simp [evalSlots, hsm, hnext, hev', hss]⟩

/-- Every move sequence `moves` accepted by `rawAcceptsFrom35142 K initRawState35142` evaluates via
`evalSlots` to a valid `35142`-avoiding permutation `p ∈ avoidsPerms35142 moves.length`. -/
theorem avoids35142_of_rawAccepts {K : Nat} (hK1 : 1 ≤ K)
    {moves : List Move25314}
    (hacc : rawAcceptsFrom35142 K initRawState35142 moves = true) :
    ∃ p, evalSlots 0 1 moves = some [p] ∧ p ∈ avoidsPerms35142 moves.length := by
  obtain ⟨ss, hev⟩ := evalSlots_of_rawAccepts35142 K moves 0 initRawState35142 (by decide) hacc
  obtain ⟨_, hslen, _, hflen, hnd, hmem⟩ := evalSlots_spec moves 0 1 ss hev
  cases ss with
  | nil => simp at hslen
  | cons p ss_tl =>
    have htl : ss_tl = [] := by simpa using hslen
    subst htl
    refine ⟨p, hev, ?_⟩
    rw [mem_avoidsPerms35142_iff]
    have hp_len : p.length = moves.length := by simpa using hflen
    have hp_nd : p.Nodup := by simpa using hnd
    have hp_perm : IsPerm moves.length p := ⟨hp_len, hp_nd, (fun z hz => by
      have := (hmem z).mp (by simpa using hz); omega)⟩
    refine ⟨hp_perm, ?_⟩
    intro i1 i2 i3 i4 i5 h12 h23 h34 h45 h5 hbad
    have hsub := hasSubseq5_of_indices_35142 h12 h23 h34 h45 h5
    have hsim0 : Simulates35142 0 [[], []] initRawState35142 := by
      refine ⟨by decide, rfl, (fun _ h => by simp at h),
        (fun d hd => by
          have : d = 0 ∨ d = 1 := by simp [initRawState35142] at hd; omega
          rcases this with rfl | rfl <;> decide),
        (fun d _ h1 h2 => by simp [initRawState35142] at h2; omega),
        (fun d1 d2 _ _ _ h1 hlt h2 => by simp [initRawState35142] at h2; omega),
        (fun a b _ d1 d2 _ _ _ _ _ _ had1 hd1b hbd2 hd2m => by
          simp [initRawState35142] at hd2m; omega)⟩
    have hw_eq : weaveBlocks [[], []] [p] = p := by simp [weaveBlocks]
    have hsub' : HasSubseq5 (p.getD i1 0) (p.getD i2 0) (p.getD i3 0)
        (p.getD i4 0) (p.getD i5 0) (weaveBlocks [[], []] [p]) := by rwa [hw_eq]
    exact not_hasSubseq5_35142_of_simulates moves 0 [[], []] initRawState35142 [p]
      (p.getD i3 0) (p.getD i5 0) (p.getD i1 0) (p.getD i4 0) (p.getD i2 0)
      hsim0 hK1 hacc hev (Nat.zero_le _) hbad.1 hbad.2.1 hbad.2.2.1 hbad.2.2.2 hsub'

/-! ### 5. Always-Completable `(0, Op.F)` Suffix & Prefix Runner -/

theorem rawAccepts35142_closeAllMoves (K : Nat) :
    ∀ (m : Nat) (st : RawState35142),
      1 ≤ m → st.m = m → rawAcceptsFrom35142 K st (closeAllMoves m) = true
  | 0, _, hm, _ => absurd hm (by omega)
  | 1, st, _, hst => by
    have hblk : slotBlocked35142 st.mask54 0 = false := rfl
    simp [closeAllMoves, rawAcceptsFrom35142, rawStep35142, hst, hblk]
  | m + 2, st, _, hst => by
    have hblk : slotBlocked35142 st.mask54 0 = false := rfl
    have hstep : ∃ st', rawStep35142 K st (0, Op.F) = some (some st') ∧ st'.m = m + 1 := by
      have h1 : 0 < m + 2 := by omega
      have h3 : 2 ≤ m + 2 := by omega
      exact ⟨buildRawNext35142 Op.F 0 (m + 1) st,
        by simp [rawStep35142, hst, hblk, nextSlotCount, h1, h3], rfl⟩
    obtain ⟨st', hst_step, hst'_m⟩ := hstep
    have hrep : closeAllMoves (m + 2) = (0, Op.F) :: (0, Op.F) :: List.replicate m (0, Op.F) := rfl
    rw [hrep]
    simp only [rawAcceptsFrom35142, hst_step]
    exact rawAccepts35142_closeAllMoves K (m + 1) st' (by omega) hst'_m

/-- Run a move prefix `pref` from `st` in `IE_K(35142)`, returning `some st_end` if every step
transitions to an open-slot state. -/
def rawRunPrefix35142 (K : Nat) : RawState35142 → List Move25314 → Option RawState35142
  | st, [] => some st
  | st, mv :: rest =>
    match rawStep35142 K st mv with
    | some (some st') => rawRunPrefix35142 K st' rest
    | _ => none

theorem rawAccepts35142_of_rawRunPrefix {K : Nat} :
    ∀ (pref : List Move25314) (st st_end : RawState35142),
      1 ≤ st_end.m →
      rawRunPrefix35142 K st pref = some st_end →
      rawAcceptsFrom35142 K st (pref ++ closeAllMoves st_end.m) = true
  | [], st, st_end, hm_pos, hrun => by
    simp only [rawRunPrefix35142, Option.some.injEq] at hrun; subst hrun
    simpa using rawAccepts35142_closeAllMoves K st.m st hm_pos rfl
  | [mv], st, st_end, hm_pos, hrun => by
    simp only [rawRunPrefix35142] at hrun
    cases hstep : rawStep35142 K st mv with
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
          simp only [List.singleton_append, hclose, rawAcceptsFrom35142, hstep]
          simpa [← hclose, ← hm_eq] using rawAccepts35142_closeAllMoves K st'.m st' hm_pos rfl
  | mv1 :: mv2 :: rest, st, st_end, hm_pos, hrun => by
    simp only [rawRunPrefix35142] at hrun
    cases hstep : rawStep35142 K st mv1 with
    | none => rw [hstep] at hrun; simp at hrun
    | some opt =>
      cases opt with
      | none => rw [hstep] at hrun; simp at hrun
      | some st' =>
        rw [hstep] at hrun
        have ih := rawAccepts35142_of_rawRunPrefix (mv2 :: rest) st' st_end hm_pos hrun
        simp only [List.cons_append, rawAcceptsFrom35142, hstep]
        exact ih

/-! ### 6. Witnessed Collatz–Wielandt Certificate (`IE35142Cert`) & Bridge to `countAv31524` -/

/-- A single node in an `IE35142Cert`: raw state, integer eigenvector entry `weight`, and witnessed outgoing edges. -/
structure IE35142Node where
  st     : RawState35142
  weight : Nat
  edges  : List (Move25314 × BIdx)
  deriving DecidableEq, Repr

/-- Kernel-verifiable Collatz–Wielandt spectral certificate for `IE_K(35142)` (`Av(31524)`). -/
structure IE35142Cert where
  K         : Nat
  p         : Nat
  q         : Nat
  maxWeight : Nat
  rootIdx   : BIdx
  tree      : PTree IE35142Node
  deriving DecidableEq, Repr

/-- Sum target weights along `edges`, returning `none` if any edge fails `rawStep35142` or tree lookup. -/
def checkEdgesSum35142 (K : Nat) (tree : PTree IE35142Node) (st_u : RawState35142) :
    List (Move25314 × BIdx) → Option Nat
  | [] => some 0
  | (mv, dstIdx) :: rest =>
    match tree.get dstIdx with
    | none => none
    | some dstNode =>
      if rawStep35142 K st_u mv == some (some dstNode.st) then
        match checkEdgesSum35142 K tree st_u rest with
        | none => none
        | some s => some (dstNode.weight + s)
      else none

/-- Total boolean certificate verifier executed by `decide +kernel`. -/
def IE35142Cert.check (cert : IE35142Cert) : Bool :=
  1 ≤ cert.K &&
  1 ≤ cert.p &&
  1 ≤ cert.q &&
  1 ≤ cert.maxWeight &&
  (match cert.tree.get cert.rootIdx with
   | none => false
   | some root => root.st == initRawState35142 && 1 ≤ root.weight) &&
  cert.tree.all fun node =>
    1 ≤ node.st.m &&
    node.st.m ≤ cert.K &&
    1 ≤ node.weight &&
    node.weight ≤ cert.maxWeight &&
    distinctMoves node.edges &&
    match checkEdgesSum35142 cert.K cert.tree node.st node.edges with
    | none => false
    | some sumW => decide (cert.q * sumW ≥ cert.p * node.weight)

/-- Per-node verification predicate inside `IE35142Cert.check`. -/
def IE35142Cert.nodeOk (cert : IE35142Cert) (node : IE35142Node) : Bool :=
  1 ≤ node.st.m &&
  node.st.m ≤ cert.K &&
  1 ≤ node.weight &&
  node.weight ≤ cert.maxWeight &&
  distinctMoves node.edges &&
  match checkEdgesSum35142 cert.K cert.tree node.st node.edges with
  | none => false
  | some sumW => decide (cert.q * sumW ≥ cert.p * node.weight)

/-- Header verification predicate inside `IE35142Cert.check`. -/
def IE35142Cert.headerOk (cert : IE35142Cert) : Bool :=
  1 ≤ cert.K &&
  1 ≤ cert.p &&
  1 ≤ cert.q &&
  1 ≤ cert.maxWeight &&
  match cert.tree.get cert.rootIdx with
  | none => false
  | some root => root.st == initRawState35142 && 1 ≤ root.weight

theorem IE35142Cert.check_of_parts (cert : IE35142Cert)
    (hhdr : cert.headerOk = true)
    (htree : cert.tree.all cert.nodeOk = true) :
    cert.check = true := by
  unfold IE35142Cert.check IE35142Cert.headerOk IE35142Cert.nodeOk at *
  rw [hhdr, htree]
  rfl

private theorem distinctMoves_nodup_35142 :
    ∀ (es : List (Move25314 × BIdx)),
      distinctMoves es = true → (es.map Prod.fst).Nodup
  | [], _ => List.Pairwise.nil
  | (mv, _) :: rest, h => by
    simp only [distinctMoves, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, distinctMoves_nodup_35142 rest h.2⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨⟨mv2, idx2⟩, hmem, rfl⟩ := hm
    have hany : (rest.any fun x => mv2 == x.1) = true := by
      rw [List.any_eq_true]
      exact ⟨(mv2, idx2), hmem, beq_self_eq_true mv2⟩
    rw [hany] at h; simp at h

/-- Enumerate all length-`n` witnessed `(moveSeq, endIdx)` paths in `cert.tree` starting at `idx`. -/
def certPaths35142 (tree : PTree IE35142Node) : Nat → BIdx → List (List Move25314 × BIdx)
  | 0, idx => [([], idx)]
  | n + 1, idx =>
    match tree.get idx with
    | none => []
    | some node =>
      node.edges.flatMap fun (mv, dstIdx) =>
        (certPaths35142 tree n dstIdx).map fun (mvs, endIdx) => (mv :: mvs, endIdx)

private def nodeWeight35142 (tree : PTree IE35142Node) (idx : BIdx) : Nat :=
  match tree.get idx with
  | none => 0
  | some node => node.weight

private theorem sum_flatMap_edges_35142 {tree : PTree IE35142Node} {K q p n : Nat}
    {st_u : RawState35142} :
    ∀ (es : List (Move25314 × BIdx)) (sumW : Nat),
      checkEdgesSum35142 K tree st_u es = some sumW →
      (∀ dstIdx, tree.get dstIdx ≠ none →
        p ^ n * nodeWeight35142 tree dstIdx ≤
        q ^ n * (((certPaths35142 tree n dstIdx).map fun pr => nodeWeight35142 tree pr.2).sum)) →
      p ^ n * sumW ≤
      q ^ n * (((es.flatMap fun (mv, dstIdx) =>
        (certPaths35142 tree n dstIdx).map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map
          fun pr => nodeWeight35142 tree pr.2).sum)
  | [], sumW, hc, _ => by
    simp only [checkEdgesSum35142, Option.some.injEq] at hc; subst hc; simp
  | (mv, dstIdx) :: rest, sumW, hc, hih => by
    unfold checkEdgesSum35142 at hc
    cases hget : tree.get dstIdx with
    | none => rw [hget] at hc; simp at hc
    | some dstNode =>
      rw [hget] at hc
      dsimp only at hc
      split at hc
      · cases hrest : checkEdgesSum35142 K tree st_u rest with
        | none => rw [hrest] at hc; simp at hc
        | some s_rest =>
          rw [hrest, Option.some.injEq] at hc; subst hc
          have hdst := hih dstIdx (by rw [hget]; simp)
          have hnw : nodeWeight35142 tree dstIdx = dstNode.weight := by simp [nodeWeight35142, hget]
          rw [hnw] at hdst
          have htl := sum_flatMap_edges_35142 rest s_rest hrest hih
          have hmap_eq : ∀ (ps : List (List Move25314 × BIdx)),
              ((ps.map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map fun pr => nodeWeight35142 tree pr.2) =
              ps.map fun pr => nodeWeight35142 tree pr.2 := by
            intro ps; induction ps with
            | nil => rfl
            | cons _ _ ihp => simp [ihp]
          let restSum := (((rest.flatMap fun (mv, dstIdx) =>
            (certPaths35142 tree n dstIdx).map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map
              fun pr => nodeWeight35142 tree pr.2).sum)
          change p ^ n * s_rest ≤ q ^ n * restSum at htl
          simp only [List.flatMap_cons, List.map_append, List.sum_append, hmap_eq, Nat.mul_add]
          change p ^ n * dstNode.weight + p ^ n * s_rest ≤
            q ^ n * (((certPaths35142 tree n dstIdx).map fun pr => nodeWeight35142 tree pr.2).sum) + q ^ n * restSum
          omega
      · simp at hc

private theorem certPaths35142_spec {cert : IE35142Cert} (hchk : cert.check = true) :
    ∀ (n : Nat) (idx : BIdx) (node : IE35142Node),
      cert.tree.get idx = some node →
      ((certPaths35142 cert.tree n idx).map Prod.fst).Nodup ∧
      (∀ mvs endIdx, (mvs, endIdx) ∈ certPaths35142 cert.tree n idx →
        mvs.length = n ∧
        ∃ endNode, cert.tree.get endIdx = some endNode ∧
          1 ≤ endNode.st.m ∧ endNode.st.m ≤ cert.K ∧
          endNode.weight ≤ cert.maxWeight ∧
          rawRunPrefix35142 cert.K node.st mvs = some endNode.st) ∧
      cert.p ^ n * node.weight ≤
        cert.q ^ n * (((certPaths35142 cert.tree n idx).map fun pr => nodeWeight35142 cert.tree pr.2).sum) := by
  have hall_tree : cert.tree.all (fun node =>
      1 ≤ node.st.m &&
      node.st.m ≤ cert.K &&
      1 ≤ node.weight &&
      node.weight ≤ cert.maxWeight &&
      distinctMoves node.edges &&
      match checkEdgesSum35142 cert.K cert.tree node.st node.edges with
      | none => false
      | some sumW => decide (cert.q * sumW ≥ cert.p * node.weight)) = true := by
    unfold IE35142Cert.check at hchk
    simp only [Bool.and_eq_true] at hchk
    exact hchk.2
  intro n
  induction n with
  | zero =>
    intro idx node hget
    have hpred := PTree.all_get hall_tree hget
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    obtain ⟨⟨⟨⟨⟨hm1, hmK⟩, _⟩, hw_max⟩, _⟩, _⟩ := hpred
    refine ⟨by simp [certPaths35142], ?_, by simp [certPaths35142, nodeWeight35142, hget]⟩
    intro mvs endIdx hmem
    simp only [certPaths35142, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    exact ⟨rfl, node, hget, hm1, hmK, hw_max, rfl⟩
  | succ n' ih =>
    intro idx node hget
    have hpred := PTree.all_get hall_tree hget
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hdist⟩, hsum_ok⟩ := hpred
    cases hces : checkEdgesSum35142 cert.K cert.tree node.st node.edges with
    | none => rw [hces] at hsum_ok; simp at hsum_ok
    | some sumW =>
      rw [hces, decide_eq_true_eq] at hsum_ok
      have hedge_valid : ∀ (es : List (Move25314 × BIdx)) (s : Nat),
          checkEdgesSum35142 cert.K cert.tree node.st es = some s →
          ∀ mv dstIdx, (mv, dstIdx) ∈ es →
            ∃ dstNode, cert.tree.get dstIdx = some dstNode ∧
              rawStep35142 cert.K node.st mv = some (some dstNode.st) := by
        intro es
        induction es with
        | nil => intros _ _ _ _ hm; nomatch hm
        | cons e es' ihe =>
          rcases e with ⟨mv0, d0⟩
          intro s hc mv dstIdx hm
          unfold checkEdgesSum35142 at hc
          cases hg0 : cert.tree.get d0 with
          | none => rw [hg0] at hc; simp at hc
          | some dn0 =>
            rw [hg0] at hc
            dsimp only at hc
            split at hc
            · next hst0 =>
              rw [beq_iff_eq] at hst0
              cases hr0 : checkEdgesSum35142 cert.K cert.tree node.st es' with
              | none => rw [hr0] at hc; simp at hc
              | some sr =>
                rw [List.mem_cons, Prod.mk.injEq] at hm
                rcases hm with ⟨rfl, rfl⟩ | hm'
                · exact ⟨dn0, hg0, hst0⟩
                · exact ihe sr hr0 mv dstIdx hm'
            · simp at hc
      have hev := hedge_valid node.edges sumW hces
      refine ⟨?_, ?_, ?_⟩
      · simp only [certPaths35142, hget]
        have hnd_mvs := distinctMoves_nodup_35142 node.edges hdist
        have nodup_aux : ∀ (es : List (Move25314 × BIdx)),
            (es.map Prod.fst).Nodup →
            (∀ mv dstIdx, (mv, dstIdx) ∈ es →
              ∃ dn, cert.tree.get dstIdx = some dn) →
            ((es.flatMap fun (mv, dstIdx) =>
              (certPaths35142 cert.tree n' dstIdx).map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map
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
            have hhead_eq : (((certPaths35142 cert.tree n' d0).map fun (mvs, endIdx) =>
                (mv0 :: mvs, endIdx)).map Prod.fst) =
                ((certPaths35142 cert.tree n' d0).map Prod.fst).map (mv0 :: ·) := by
              induction (certPaths35142 cert.tree n' d0) with
              | nil => rfl
              | cons _ _ iha => simp [iha]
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
      · intro mvs endIdx hmem
        simp only [certPaths35142, hget, List.mem_flatMap, List.mem_map] at hmem
        obtain ⟨⟨mv, dstIdx⟩, hm_edge, ⟨mvs', endIdx'⟩, hm_sub, heq⟩ := hmem
        injection heq with emvs eend; subst emvs eend
        obtain ⟨dstNode, hg_dst, hstep_mv⟩ := hev mv dstIdx hm_edge
        obtain ⟨hlen_sub, endNode, hg_end, hm1, hmK, hw_max, hrun_sub⟩ :=
          (ih dstIdx dstNode hg_dst).2.1 mvs' endIdx' hm_sub
        exact ⟨by simp [hlen_sub], endNode, hg_end, hm1, hmK, hw_max,
          by simp [rawRunPrefix35142, hstep_mv, hrun_sub]⟩
      · simp only [certPaths35142, hget]
        have hsum_ih := sum_flatMap_edges_35142 node.edges sumW hces (fun dstIdx hne => by
          cases hg : cert.tree.get dstIdx with
          | none => exact absurd hg hne
          | some dn => simpa [nodeWeight35142, hg] using (ih dstIdx dn hg).2.2)
        let totalSum := (((node.edges.flatMap fun (mv, dstIdx) =>
          (certPaths35142 cert.tree n' dstIdx).map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map
            fun pr => nodeWeight35142 cert.tree pr.2).sum)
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

private theorem sum_le_length_mul_const_35142 :
    ∀ (xs : List Nat) (C : Nat), (∀ x ∈ xs, x ≤ C) → xs.sum ≤ xs.length * C
  | [], _, _ => by simp
  | x :: xs, C, h => by
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self
    have hxs := sum_le_length_mul_const_35142 xs C (fun z hz => h z (List.mem_cons_of_mem x hz))
    omega

/-- **All-`n` Exponential Lower Bound for `countAv31524` from `IE35142Cert`**:
If `cert.check = true`, then for every `n : Nat`,
`cert.p ^ n ≤ cert.q ^ n * (cert.maxWeight * cert.K * countAv31524 (n + cert.K))`. -/
theorem ie35142Cert_all_n (cert : IE35142Cert) (hchk : cert.check = true) (n : Nat) :
    cert.p ^ n ≤ cert.q ^ n * (cert.maxWeight * cert.K * countAv31524 (n + cert.K)) := by
  have hchk_u := hchk
  unfold IE35142Cert.check at hchk_u
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk_u
  obtain ⟨⟨⟨⟨⟨hK1, _⟩, _⟩, _⟩, hroot_ok⟩, _⟩ := hchk_u
  cases hroot : cert.tree.get cert.rootIdx with
  | none => rw [hroot] at hroot_ok; simp at hroot_ok
  | some root =>
    rw [hroot] at hroot_ok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hroot_ok
    obtain ⟨hroot_st, hroot_w⟩ := hroot_ok
    obtain ⟨hnd_paths, hpath_spec, hcw⟩ := certPaths35142_spec hchk n cert.rootIdx root hroot
    let paths := certPaths35142 cert.tree n cert.rootIdx
    have hsum_le : ((paths.map fun pr => nodeWeight35142 cert.tree pr.2).sum) ≤
        paths.length * cert.maxWeight := by
      have hm_len : (paths.map fun pr => nodeWeight35142 cert.tree pr.2).length = paths.length :=
        List.length_map _
      rw [← hm_len]
      apply sum_le_length_mul_const_35142
      intro w hw
      rw [List.mem_map] at hw
      obtain ⟨⟨mvs, endIdx⟩, hmem, rfl⟩ := hw
      obtain ⟨_, endNode, hg_end, _, _, hw_max, _⟩ := hpath_spec mvs endIdx hmem
      simpa [nodeWeight35142, hg_end] using hw_max
    let targetSpace : List (Nat × List Nat) :=
      (List.range' 1 cert.K).flatMap fun r =>
        (avoidsPerms35142 (n + r)).map fun perm => (r, perm)
    have htarget_len : targetSpace.length ≤ cert.K * countAv31524 (n + cert.K) := by
      have hf := flatMap_length_le (B := countAv31524 (n + cert.K)) (List.range' 1 cert.K)
        (fun r => (avoidsPerms35142 (n + r)).map fun perm => (r, perm))
        (fun r hr => by
          rw [List.length_map, List.mem_range'] at *
          change countAv35142 (n + r) ≤ countAv31524 (n + cert.K)
          rw [countAv35142_eq_countAv31524]
          exact countAv31524_mono (by omega))
      dsimp only [targetSpace]
      rw [List.length_flatMap]
      simpa using hf
    let pathPerm (pr : List Move25314 × BIdx) : Nat × List Nat :=
      match cert.tree.get pr.2 with
      | none => (0, [])
      | some endNode =>
        let r := endNode.st.m
        match evalSlots 0 1 (pr.1 ++ closeAllMoves r) with
        | some [perm] => (r, perm)
        | _ => (0, [])
    have hpaths_le_target : paths.length ≤ targetSpace.length := by
      have hnd_pr : paths.Nodup := by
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
        have hacc := rawAccepts35142_of_rawRunPrefix mvs initRawState35142 endNode.st hm1 hrun
        obtain ⟨perm, hev_p, hp_in⟩ := avoids35142_of_rawAccepts hK1 hacc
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
          avoids35142_of_rawAccepts hK1 (rawAccepts35142_of_rawRunPrefix mvs1 _ en1.st hm1_pos hrun1)
        obtain ⟨p2, hev2, _⟩ :=
          avoids35142_of_rawAccepts hK1 (rawAccepts35142_of_rawRunPrefix mvs2 _ en2.st hm2_pos hrun2)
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
      _ ≤ cert.q ^ n * ((paths.map fun pr => nodeWeight35142 cert.tree pr.2).sum) := hcw
      _ ≤ cert.q ^ n * (paths.length * cert.maxWeight) :=
          Nat.mul_le_mul_left (cert.q ^ n) hsum_le
      _ ≤ cert.q ^ n * (targetSpace.length * cert.maxWeight) :=
          Nat.mul_le_mul_left (cert.q ^ n) (Nat.mul_le_mul_right cert.maxWeight hpaths_le_target)
      _ ≤ cert.q ^ n * ((cert.K * countAv31524 (n + cert.K)) * cert.maxWeight) :=
          Nat.mul_le_mul_left (cert.q ^ n) (Nat.mul_le_mul_right cert.maxWeight htarget_len)
      _ = cert.q ^ n * (cert.maxWeight * cert.K * countAv31524 (n + cert.K)) := by
          have : (cert.K * countAv31524 (n + cert.K)) * cert.maxWeight =
              cert.maxWeight * cert.K * countAv31524 (n + cert.K) := by
            rw [Nat.mul_comm _ cert.maxWeight, Nat.mul_assoc]
          rw [this]

/-- **Asymptotic Rational Stanley–Wilf Lower Bound Theorem (`ie35142Cert_sound`)**:
If `cert.check = true` and `num / den < cert.p / cert.q` (`0 < den`, `num * cert.q < cert.p * den`),
there exists `N` such that `∀ n ≥ N, num ^ n ≤ den ^ n * countAv31524 n`. -/
theorem ie35142Cert_sound (cert : IE35142Cert) (hchk : cert.check = true)
    {num den : Nat} (_hden : 0 < den) (hlt : num * cert.q < cert.p * den) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → num ^ n ≤ den ^ n * countAv31524 n := by
  by_cases hnum0 : num = 0
  · subst hnum0
    refine ⟨1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ _ => simp
  · have hnum1 : 1 ≤ num := by omega
    have hchk_u := hchk
    unfold IE35142Cert.check at hchk_u
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk_u
    have hp1 : 1 ≤ cert.p := hchk_u.1.1.1.1.2
    have hq1 : 1 ≤ cert.q := hchk_u.1.1.1.2
    have hmw1 : 1 ≤ cert.maxWeight := hchk_u.1.1.2
    have hK1 : 1 ≤ cert.K := hchk_u.1.1.1.1.1
    let C := cert.p ^ cert.K * cert.maxWeight * cert.K
    have hC_pos : 1 ≤ C := by
      have hpK : 1 ≤ cert.p ^ cert.K := Nat.one_le_pow cert.K cert.p hp1
      have h1 : 1 ≤ cert.p ^ cert.K * cert.maxWeight := by
        simpa using Nat.mul_le_mul hpK hmw1
      simpa [C] using Nat.mul_le_mul h1 hK1
    have hall_ge_K : ∀ n : Nat, cert.K ≤ n →
        cert.p ^ n ≤ C * (cert.q ^ n * countAv31524 n) := by
      intro n hnK
      have hcore := ie35142Cert_all_n cert hchk (n - cert.K)
      have hn_eq : n - cert.K + cert.K = n := by omega
      rw [hn_eq] at hcore
      have hq_mono : cert.q ^ (n - cert.K) ≤ cert.q ^ n :=
        Nat.pow_le_pow_right hq1 (by omega)
      calc
        cert.p ^ n
          = cert.p ^ cert.K * cert.p ^ (n - cert.K) := by
            rw [← Nat.pow_add, Nat.add_comm cert.K, hn_eq]
        _ ≤ cert.p ^ cert.K * (cert.q ^ (n - cert.K) * (cert.maxWeight * cert.K * countAv31524 n)) :=
            Nat.mul_le_mul_left (cert.p ^ cert.K) hcore
        _ ≤ cert.p ^ cert.K * (cert.q ^ n * (cert.maxWeight * cert.K * countAv31524 n)) :=
            Nat.mul_le_mul_left (cert.p ^ cert.K) (Nat.mul_le_mul_right _ hq_mono)
        _ = C * (cert.q ^ n * countAv31524 n) := by
            simp only [C, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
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
    have h1 : C * num ^ n * cert.q ^ n ≤ cert.p ^ n * den ^ n := by
      calc
        C * num ^ n * cert.q ^ n
          = C * A ^ n := by dsimp only [A]; rw [Nat.mul_pow, Nat.mul_assoc]
        _ ≤ (A + 1) ^ n := hcomb
        _ ≤ (cert.p * den) ^ n := hA_le_pd
        _ = cert.p ^ n * den ^ n := Nat.mul_pow cert.p den n
    have h2 : (C * cert.q ^ n) * num ^ n ≤ (C * cert.q ^ n) * (den ^ n * countAv31524 n) := by
      calc
        (C * cert.q ^ n) * num ^ n
          = C * num ^ n * cert.q ^ n := by
            rw [Nat.mul_assoc, Nat.mul_comm (cert.q ^ n) (num ^ n), ← Nat.mul_assoc]
        _ ≤ cert.p ^ n * den ^ n := h1
        _ ≤ (C * (cert.q ^ n * countAv31524 n)) * den ^ n :=
            Nat.mul_le_mul_right (den ^ n) hcore_n
        _ = (C * cert.q ^ n) * (den ^ n * countAv31524 n) := by
            rw [← Nat.mul_assoc C (cert.q ^ n), Nat.mul_assoc (C * cert.q ^ n),
                Nat.mul_comm (countAv31524 n) (den ^ n)]
    have hpos_Cq : 0 < C * cert.q ^ n := by
      have hqn : 1 ≤ cert.q ^ n := Nat.one_le_pow n cert.q hq1
      have hm_pos : 1 ≤ C * cert.q ^ n := by simpa using Nat.mul_le_mul hC_pos hqn
      omega
    exact Nat.le_of_mul_le_mul_left h2 hpos_Cq

end Stats.Permutations
