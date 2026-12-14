import Stats.Permutations.Pattern31524.LowerBound

/-!
# Dominance Canonicalization & `CANON`-Mode Collatz–Wielandt Engine for `Av(31524)`

This module formalizes in pure Lean 4 core (`Init`/`Std` only, zero Mathlib) **Theorem 4.2 (Part 2)**
and **Theorem 4.3 (`CANON` mode)** for `IE_K(35142)` (`Av(31524) ≅ Av(35142)`):

1. **Declarative Dominance Canonicalizer (`canonPass35142`, `canon35142`)**:
   Implements Rules 1–3 of `canonicalize_35142` (`mx2` transitive chain closure, `mask54`
   transitive row OR-closure, and the `mx2`–`mask54` bridge), iterated to fixed point.
2. **Componentwise Simulation Preorder (`SimLe35142`) & Soundness (`canonAccepts35142_imp_rawAccepts`)**:
   Proves that `canon35142` is inflationary (`SimLe35142 st (canon35142 st)`), that `rawStep35142`
   is monotone under `SimLe35142` on well-formed states (`mx2[d] ≤ m`), and hence that every move
   sequence accepted by `IE_K^CANON(35142)` is accepted by `IE_K^RAW(35142)`:
   `canonAcceptsFrom35142 K (canon35142 st) moves = true → rawAcceptsFrom35142 K st moves = true`.
3. **Witnessed `CANON`-Mode Collatz–Wielandt Certificate Checker (`IE35142CanonCert`)**:
   Verifies `q * (A v)_u ≥ p * v_u` directly on the dominance-collapsed canonical state graph
   (reducing `K = 6` from `4,117` raw states to `1,163` canonical states and `K = 7` from `25,213`
   raw states to `4,889` canonical states) and bridges to `countAv31524`.
-/

namespace Stats.Permutations

/-! ### 1. Declarative Dominance Canonicalizer `canon35142` and `canonStep35142` -/

/-- Structural well-formedness of a `RawState35142` needed for canonical simulation:
`mask54` has `m` triangular rows of lengths `0, 1, ..., m - 1`, and every `mx2` entry is `≤ m`. -/
def WellFormed35142 (st : RawState35142) : Prop :=
  st.mask54.length = st.m ∧
  (∀ b < st.m, (st.mask54.getD b []).length = b) ∧
  (∀ d ≤ st.m, st.mx2.getD d 0 ≤ st.m)

/-- Strict normal-form evaluator for `Bool`, `Nat`, `List`, and `RawState35142` so `decide +kernel`
never duplicates unreduced `List.map` thunks across `canonLoop35142` passes. -/
private def forceBool35 {α : Type} (b : Bool) (k : Bool → α) : α :=
  match b with
  | true => k true
  | false => k false

private def forceNat35 {α : Type} : Nat → (Nat → α) → α
  | 0, k => k 0
  | n + 1, k => forceNat35 n (fun m => k (m + 1))

private def forceList35 {β α : Type} (f : β → (β → α) → α) : List β → (List β → α) → α
  | [], k => k []
  | x :: xs, k => f x (fun x' => forceList35 f xs (fun xs' => k (x' :: xs')))

def forceState35142 {α : Type} (st : RawState35142) (k : RawState35142 → α) : α :=
  match st with
  | RawState35142.mk m r1 mx2 mask54 =>
    forceNat35 m fun m' =>
      forceList35 forceBool35 r1 fun r1' =>
        forceList35 forceNat35 mx2 fun mx2' =>
          forceList35 (forceList35 forceBool35) mask54 fun mask54' =>
            k (RawState35142.mk m' r1' mx2' mask54')

private theorem forceBool35_eq {α : Type} (b : Bool) (k : Bool → α) :
    forceBool35 b k = k b := by
  cases b <;> rfl

private theorem forceNat35_eq {α : Type} :
    ∀ (n : Nat) (k : Nat → α), forceNat35 n k = k n
  | 0, _ => rfl
  | n + 1, k => by simp [forceNat35, forceNat35_eq]

private theorem forceList35_eq {β α : Type} (f : β → (β → α) → α)
    (hf : ∀ (x : β) (k : β → α), f x k = k x) :
    ∀ (xs : List β) (k : List β → α), forceList35 f xs k = k xs
  | [], _ => rfl
  | x :: xs, k => by simp [forceList35, hf, forceList35_eq f hf]

@[simp] theorem forceState35142_eq {α : Type} (st : RawState35142) (k : RawState35142 → α) :
    forceState35142 st k = k st := by
  cases st with
  | mk m r1 mx2 mask54 =>
    simp [forceState35142, forceNat35_eq, forceList35_eq, forceBool35_eq]

/-- Pure boolean equality on `RawState35142` using kernel `Nat.beq` primitives (avoiding
`DecidableEq` proof-term construction inside `decide +kernel`). -/
private def listBoolEq35 : List Bool → List Bool → Bool
  | [], [] => true
  | a :: as, b :: bs => (a == b) && listBoolEq35 as bs
  | _, _ => false

private def listNatEq35 : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && listNatEq35 as bs
  | _, _ => false

private def listListBoolEq35 : List (List Bool) → List (List Bool) → Bool
  | [], [] => true
  | a :: as, b :: bs => listBoolEq35 a b && listListBoolEq35 as bs
  | _, _ => false

def rawState35142Eq (a b : RawState35142) : Bool :=
  Nat.beq a.m b.m &&
  listBoolEq35 a.r1 b.r1 &&
  listNatEq35 a.mx2 b.mx2 &&
  listListBoolEq35 a.mask54 b.mask54

private theorem listBoolEq35_iff : ∀ {u v : List Bool}, listBoolEq35 u v = true ↔ u = v
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => by simp [listBoolEq35] at h, fun h => nomatch h⟩
  | _ :: _, [] => ⟨fun h => by simp [listBoolEq35] at h, fun h => nomatch h⟩
  | a :: as, b :: bs => by
    simp only [listBoolEq35, Bool.and_eq_true, beq_iff_eq, listBoolEq35_iff, List.cons.injEq]

private theorem listNatEq35_iff : ∀ {u v : List Nat}, listNatEq35 u v = true ↔ u = v
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => by simp [listNatEq35] at h, fun h => nomatch h⟩
  | _ :: _, [] => ⟨fun h => by simp [listNatEq35] at h, fun h => nomatch h⟩
  | a :: as, b :: bs => by
    simp only [listNatEq35, Bool.and_eq_true, Nat.beq_eq, listNatEq35_iff, List.cons.injEq]

private theorem listListBoolEq35_iff :
    ∀ {u v : List (List Bool)}, listListBoolEq35 u v = true ↔ u = v
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => by simp [listListBoolEq35] at h, fun h => nomatch h⟩
  | _ :: _, [] => ⟨fun h => by simp [listListBoolEq35] at h, fun h => nomatch h⟩
  | a :: as, b :: bs => by
    simp only [listListBoolEq35, Bool.and_eq_true, listBoolEq35_iff, listListBoolEq35_iff,
      List.cons.injEq]

theorem rawState35142Eq_iff {a b : RawState35142} : rawState35142Eq a b = true ↔ a = b := by
  cases a; cases b
  simp only [rawState35142Eq, Bool.and_eq_true, Nat.beq_eq, listBoolEq35_iff, listNatEq35_iff,
    listListBoolEq35_iff, RawState35142.mk.injEq]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
         fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

/-- Single parallel closure pass of Rules 1, 2, 3 from `canonicalize_35142` (`ie31524_checker.cpp`). -/
def canonPass35142 (st : RawState35142) : RawState35142 :=
  let m := st.m
  let mx2_1 := (List.range (m + 1)).map fun d =>
    let cur := st.mx2.getD d 0
    if Nat.ble 1 d && Nat.ble (d + 1) m && Nat.ble (d + 1) cur then
      Nat.max cur (listMax ((List.range m).map fun e =>
        if Nat.ble (d + 1) e && Nat.ble e cur then st.mx2.getD e 0 else 0))
    else cur
  let mask54_1 := (List.range m).map fun b =>
    (List.range b).map fun a =>
      let old_ba := (st.mask54.getD b []).getD a false
      let r2 := (List.range b).any fun mid =>
        Nat.ble (a + 1) mid &&
        ((st.mask54.getD b []).getD mid false) &&
        ((st.mask54.getD mid []).getD a false)
      let r3 := Nat.ble 1 a && (List.range m).any fun d =>
        Nat.ble 1 d && Nat.ble (a + 1) d && Nat.ble d b && Nat.ble (b + 1) (st.mx2.getD d 0) &&
        (List.range a).any fun c =>
          ((st.mask54.getD a []).getD c false) &&
          ((st.mask54.getD b []).getD c false)
      old_ba || r2 || r3
  { m := m, r1 := st.r1, mx2 := mx2_1, mask54 := mask54_1 }

/-- Iterate `canonPass35142` up to `fuel` steps, forcing each pass to normal form and stopping at fixed point. -/
def canonLoop35142 : Nat → RawState35142 → RawState35142
  | 0, st => st
  | fuel + 1, st =>
    forceState35142 (canonPass35142 st) fun nxt =>
      if rawState35142Eq nxt st then st else canonLoop35142 fuel nxt

/-- Online dominance canonicalizer `canon35142` with `2 * m^2 + 2` fuel (strictly exceeding the
maximum `m(m-1) + m(m-1)/2` possible monotonic increments on `m` slots). -/
def canon35142 (st : RawState35142) : RawState35142 :=
  forceState35142 st fun st' => canonLoop35142 (2 * st'.m * st'.m + 2) st'

@[simp] theorem canonPass35142_m (st : RawState35142) : (canonPass35142 st).m = st.m := rfl

theorem canonLoop35142_m : ∀ (fuel : Nat) (st : RawState35142), (canonLoop35142 fuel st).m = st.m
  | 0, _ => rfl
  | fuel + 1, st => by
    unfold canonLoop35142
    rw [forceState35142_eq]
    split
    · rfl
    · rw [canonLoop35142_m fuel (canonPass35142 st), canonPass35142_m]

@[simp] theorem canon35142_m (st : RawState35142) : (canon35142 st).m = st.m := by
  unfold canon35142
  rw [forceState35142_eq]
  exact canonLoop35142_m _ st

/-- Result of a single `IE_K^CANON(35142)` transition: applies `canon35142` to any open successor. -/
def canonStep35142 (K : Nat) (st : RawState35142) (mv : Move25314) :
    Option (Option RawState35142) :=
  match rawStep35142 K st mv with
  | none => none
  | some none => some none
  | some (some nxt) => some (some (canon35142 nxt))

/-- Execute a full move sequence `moves` in `IE_K^CANON(35142)` from `st`. -/
def canonAcceptsFrom35142 (K : Nat) : RawState35142 → List Move25314 → Bool
  | _, [] => false
  | st, [mv] => canonStep35142 K st mv == some none
  | st, mv :: mv2 :: rest =>
    match canonStep35142 K st mv with
    | some (some st') => canonAcceptsFrom35142 K st' (mv2 :: rest)
    | _ => false

/-- Execute a move prefix `pref` in `IE_K^CANON(35142)` starting from `st`. -/
def canonRunPrefix35142 (K : Nat) : RawState35142 → List Move25314 → Option RawState35142
  | st, [] => some st
  | st, mv :: rest =>
    match canonStep35142 K st mv with
    | some (some st') => canonRunPrefix35142 K st' rest
    | _ => none

/-! ### 2. Componentwise Simulation Preorder `SimLe35142` & Theorem 4.2 (Part 2) -/

/-- Componentwise simulation preorder `SimLe35142 rawSt canonSt` (`canonSt` is at least as
constraining as `rawSt`, corresponding to `canonSt ≼_{35142} rawSt` in Theorem 4.2). -/
def SimLe35142 (st1 st2 : RawState35142) : Prop :=
  st1.m = st2.m ∧
  (∀ d ≤ st1.m, st1.r1.getD d false = true → st2.r1.getD d false = true) ∧
  (∀ d ≤ st1.m, st1.mx2.getD d 0 ≤ st2.mx2.getD d 0) ∧
  (∀ b a : Nat, (st1.mask54.getD b []).getD a false = true →
    (st2.mask54.getD b []).getD a false = true)

theorem SimLe35142_refl (st : RawState35142) : SimLe35142 st st :=
  ⟨rfl, fun _ _ h => h, fun _ _ => Nat.le_refl _, fun _ _ h => h⟩

theorem SimLe35142_trans {s1 s2 s3 : RawState35142}
    (h12 : SimLe35142 s1 s2) (h23 : SimLe35142 s2 s3) : SimLe35142 s1 s3 := by
  obtain ⟨hm12, hr12, hmx12, hmk12⟩ := h12
  obtain ⟨hm23, hr23, hmx23, hmk23⟩ := h23
  refine ⟨hm12.trans hm23, ?_, ?_, ?_⟩
  · intro d hd h
    exact hr23 d (hm12 ▸ hd) (hr12 d hd h)
  · intro d hd
    exact Nat.le_trans (hmx12 d hd) (hmx23 d (hm12 ▸ hd))
  · intro b a h
    exact hmk23 b a (hmk12 b a h)

private theorem getD_map_range_c35 {α : Type} (n : Nat) (f : Nat → α) (i : Nat) (d : α)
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

private theorem getD_out_of_bounds {α : Type} :
    ∀ (l : List α) (i : Nat) (d : α), l.length ≤ i → l.getD i d = d
  | [], _, d, _ => rfl
  | _ :: xs, i, d, h => by
    cases i with
    | zero => simp at h
    | succ i' =>
      simp only [List.getD_cons_succ]
      exact getD_out_of_bounds xs i' d (by simp at h; omega)

private theorem listMax_le_of_forall_c35 {B : Nat} :
    ∀ {l : List Nat}, (∀ x ∈ l, x ≤ B) → listMax l ≤ B
  | [], _ => Nat.zero_le B
  | y :: _ys, h => Nat.max_le.mpr ⟨h y List.mem_cons_self,
      listMax_le_of_forall_c35 (fun z hz => h z (List.mem_cons_of_mem y hz))⟩

private theorem listMax_map_mono_c35 {α : Type} (f g : α → Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → listMax (l.map f) ≤ listMax (l.map g)
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    simp only [List.map_cons, listMax]
    have h1 : f x ≤ Nat.max (g x) (listMax (xs.map g)) :=
      Nat.le_trans (h x List.mem_cons_self) (Nat.le_max_left _ _)
    have h2 : listMax (xs.map f) ≤ Nat.max (g x) (listMax (xs.map g)) :=
      Nat.le_trans (listMax_map_mono_c35 f g xs (fun z hz => h z (List.mem_cons_of_mem x hz)))
        (Nat.le_max_right _ _)
    exact Nat.max_le.mpr ⟨h1, h2⟩

theorem initRawState35142_wf : WellFormed35142 initRawState35142 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro b hb
    have hb0 : b = 0 := by simp [initRawState35142] at hb; omega
    subst hb0; rfl
  · intro d hd
    cases d with
    | zero => decide
    | succ d0 =>
      cases d0 with
      | zero => decide
      | succ _ => simp [initRawState35142] at hd

theorem buildRawNext35142_wf (op : Op) (s m_new : Nat) (st : RawState35142) :
    WellFormed35142 (buildRawNext35142 op s m_new st) := by
  refine ⟨by simp [buildRawNext35142], ?_, ?_⟩
  · intro b hb
    simp only [buildRawNext35142_m] at hb
    dsimp only [buildRawNext35142]
    rw [getD_map_range_c35 m_new _ b [] hb]
    simp
  · intro d hd
    simp only [buildRawNext35142_m] at hd ⊢
    dsimp only [buildRawNext35142]
    rw [getD_map_range_c35 (m_new + 1) _ d 0 (by omega)]
    split
    · split
      · next hcond =>
        exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).2
      · exact Nat.zero_le m_new
    · exact Nat.zero_le m_new

theorem canonPass35142_wf {st : RawState35142} (hwf : WellFormed35142 st) :
    WellFormed35142 (canonPass35142 st) := by
  obtain ⟨_, _, hmx⟩ := hwf
  refine ⟨by simp [canonPass35142], ?_, ?_⟩
  · intro b hb
    simp only [canonPass35142_m] at hb
    dsimp only [canonPass35142]
    rw [getD_map_range_c35 st.m _ b [] hb]
    simp
  · intro d hd
    simp only [canonPass35142_m] at hd ⊢
    dsimp only [canonPass35142]
    rw [getD_map_range_c35 (st.m + 1) _ d 0 (by omega)]
    split
    · refine Nat.max_le.mpr ⟨hmx d hd, listMax_le_of_forall_c35 ?_⟩
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨e, he_mem, rfl⟩ := hx
      rw [List.mem_range] at he_mem
      split
      · exact hmx e (by omega)
      · exact Nat.zero_le st.m
    · exact hmx d hd

theorem canonPass35142_simLe {st : RawState35142} (hwf : WellFormed35142 st) :
    SimLe35142 st (canonPass35142 st) := by
  obtain ⟨hlen_mk, hrow_mk, _⟩ := hwf
  refine ⟨rfl, fun _ _ h => h, ?_, ?_⟩
  · intro d hd
    dsimp only [canonPass35142]
    rw [getD_map_range_c35 (st.m + 1) _ d 0 (by omega)]
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _
  · intro b a hba
    have hb_lt : b < st.m := Classical.byContradiction fun hge => by
      have hout := getD_out_of_bounds st.mask54 b [] (by omega)
      rw [hout] at hba; simp at hba
    have ha_lt : a < b := Classical.byContradiction fun hge => by
      have hout := getD_out_of_bounds (st.mask54.getD b []) a false (by rw [hrow_mk b hb_lt]; omega)
      rw [hout] at hba; simp at hba
    dsimp only [canonPass35142]
    rw [getD_map_range_c35 st.m _ b [] hb_lt]
    rw [getD_map_range_c35 b _ a false ha_lt]
    simp only [Bool.or_eq_true]
    exact Or.inl (Or.inl hba)

theorem canonLoop35142_wf_and_simLe :
    ∀ (fuel : Nat) {st : RawState35142},
      WellFormed35142 st →
      WellFormed35142 (canonLoop35142 fuel st) ∧ SimLe35142 st (canonLoop35142 fuel st)
  | 0, _, hwf => ⟨hwf, SimLe35142_refl _⟩
  | fuel + 1, st, hwf => by
    unfold canonLoop35142
    rw [forceState35142_eq]
    split
    · exact ⟨hwf, SimLe35142_refl st⟩
    · have hwf1 := canonPass35142_wf hwf
      have hsim1 := canonPass35142_simLe hwf
      obtain ⟨hwf_end, hsim_end⟩ := canonLoop35142_wf_and_simLe fuel hwf1
      exact ⟨hwf_end, SimLe35142_trans hsim1 hsim_end⟩

theorem canon35142_wf {st : RawState35142} (hwf : WellFormed35142 st) :
    WellFormed35142 (canon35142 st) := by
  unfold canon35142; rw [forceState35142_eq]
  exact (canonLoop35142_wf_and_simLe _ hwf).1

theorem canon35142_simLe {st : RawState35142} (hwf : WellFormed35142 st) :
    SimLe35142 st (canon35142 st) := by
  unfold canon35142; rw [forceState35142_eq]
  exact (canonLoop35142_wf_and_simLe _ hwf).2

private theorem mapDiv_mono_c35 {op : Op} {s d1 d2 : Nat} (hle : d1 ≤ d2) :
    mapDiv25314 op s d1 ≤ mapDiv25314 op s d2 := by
  cases op <;> simp only [mapDiv25314] <;> repeat (first | split | omega)

private theorem nextSlotCount_spec_c35 {m m_new : Nat} {op : Op}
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

private theorem mapDiv_le_m_new_c35 {op : Op} {s m m_new d : Nat}
    (hsm : s < m) (hnext : nextSlotCount m op = some m_new) (hd : d ≤ m) :
    mapDiv25314 op s d ≤ m_new := by
  rcases nextSlotCount_spec_c35 hnext with
    ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [mapDiv25314] <;>
    repeat (first | split | omega)

private theorem newDv_le_m_new_c35 {op : Op} {s m m_new : Nat}
    (hsm : s < m) (hnext : nextSlotCount m op = some m_new) :
    newDv25314 op s ≤ m_new := by
  rcases nextSlotCount_spec_c35 hnext with
    ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [newDv25314] <;> omega

/-- `buildRawNext35142` is monotone with respect to `SimLe35142` whenever the upper state is well-formed. -/
theorem buildRawNext35142_mono {op : Op} {s m_new : Nat} {st1 st2 : RawState35142}
    (hsim : SimLe35142 st1 st2) (hwf2 : WellFormed35142 st2)
    (hsm : s < st1.m) (hnext : nextSlotCount st1.m op = some m_new) :
    SimLe35142 (buildRawNext35142 op s m_new st1) (buildRawNext35142 op s m_new st2) := by
  obtain ⟨hm_eq, hr_le, hmx_le, hmk_le⟩ := hsim
  obtain ⟨_, _, hmx2_bound⟩ := hwf2
  refine ⟨rfl, ?_, ?_, ?_⟩
  · -- (1) `r1` monotonicity
    intro nd hnd hr1
    simp only [buildRawNext35142_m] at hnd
    dsimp only [buildRawNext35142] at hr1 ⊢
    rw [getD_map_range_c35 (m_new + 1) _ nd false (by omega)] at hr1 ⊢
    split at hr1
    · next hcond =>
      rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hr1 ⊢
      rcases hr1 with hdv | ⟨d, hd_lt, hmap, hrd⟩
      · exact Or.inl hdv
      · exact Or.inr ⟨d, hm_eq ▸ hd_lt, hmap, hr_le d (by omega) hrd⟩
    · simp at hr1
  · -- (2) `mx2` monotonicity
    intro nd hnd
    simp only [buildRawNext35142_m] at hnd
    dsimp only [buildRawNext35142]
    rw [getD_map_range_c35 (m_new + 1) _ nd 0 (by omega)]
    rw [getD_map_range_c35 (m_new + 1) _ nd 0 (by omega)]
    split
    · let f1 (st : RawState35142) (d : Nat) : Nat :=
        let mx := st.mx2.getD d 0
        if mapDiv25314 op s d == nd && decide (0 < mx) then
          let nd2 := mapDiv25314 op s mx
          if nd < nd2 then nd2 else 0
        else 0
      let f2 (st : RawState35142) (od1 : Nat) : Nat :=
        if mapDiv25314 op s od1 == nd && st.r1.getD od1 false && decide (nd < newDv25314 op s) then
          newDv25314 op s
        else 0
      have hm1_le : listMax ((List.range (st1.m + 1)).map (f1 st1)) ≤
          listMax ((List.range (st2.m + 1)).map (f1 st2)) := by
        rw [← hm_eq]
        refine listMax_map_mono_c35 (f1 st1) (f1 st2) (List.range (st1.m + 1)) fun d hd => ?_
        rw [List.mem_range] at hd
        dsimp only [f1]
        have hle_d := hmx_le d (by omega)
        by_cases hmap : (mapDiv25314 op s d == nd) = true
        · by_cases hpos1 : 0 < st1.mx2.getD d 0
          · have hpos2 : 0 < st2.mx2.getD d 0 := by omega
            simp only [hmap, decide_eq_true hpos1, decide_eq_true hpos2, Bool.true_and, ↓reduceIte]
            have hnd2_le := mapDiv_mono_c35 (op := op) (s := s) hle_d
            by_cases hlt1 : nd < mapDiv25314 op s (st1.mx2.getD d 0)
            · have hlt2 : nd < mapDiv25314 op s (st2.mx2.getD d 0) := Nat.lt_of_lt_of_le hlt1 hnd2_le
              rw [ite_eq_left_iff.mpr (fun hn => absurd hlt1 hn),
                  ite_eq_left_iff.mpr (fun hn => absurd hlt2 hn)]
              exact hnd2_le
            · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hlt1)]
              exact Nat.zero_le _
          · simp only [decide_eq_false hpos1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact Nat.zero_le _
        · have hmap_f : (mapDiv25314 op s d == nd) = false :=
            Bool.eq_false_iff.mpr hmap
          simp only [hmap_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.le_refl]
      have hm2_le : listMax ((List.range (s + 1)).map (f2 st1)) ≤
          listMax ((List.range (s + 1)).map (f2 st2)) := by
        refine listMax_map_mono_c35 (f2 st1) (f2 st2) (List.range (s + 1)) fun od1 hod1 => ?_
        rw [List.mem_range] at hod1
        dsimp only [f2]
        by_cases hc1 : (mapDiv25314 op s od1 == nd && st1.r1.getD od1 false &&
            decide (nd < newDv25314 op s)) = true
        · simp only [Bool.and_eq_true] at hc1
          have hr2 : st2.r1.getD od1 false = true := hr_le od1 (by omega) hc1.1.2
          simp only [hc1.1.1, hc1.1.2, hr2, hc1.2, Bool.and_self, ↓reduceIte, Nat.le_refl]
        · have hc1_f : (mapDiv25314 op s od1 == nd && st1.r1.getD od1 false &&
              decide (nd < newDv25314 op s)) = false := Bool.eq_false_iff.mpr hc1
          simp only [hc1_f, Bool.false_eq_true, ↓reduceIte]
          exact Nat.zero_le _
      have hm1_ub : listMax ((List.range (st2.m + 1)).map (f1 st2)) ≤ m_new := by
        refine listMax_le_of_forall_c35 fun x hx => ?_
        rw [List.mem_map] at hx
        obtain ⟨d, hd_mem, rfl⟩ := hx
        rw [List.mem_range] at hd_mem
        dsimp only [f1]
        split
        · split
          · exact mapDiv_le_m_new_c35 (hm_eq ▸ hsm) (hm_eq ▸ hnext) (hmx2_bound d (by omega))
          · exact Nat.zero_le m_new
        · exact Nat.zero_le m_new
      have hm2_ub : listMax ((List.range (s + 1)).map (f2 st2)) ≤ m_new := by
        refine listMax_le_of_forall_c35 fun x hx => ?_
        rw [List.mem_map] at hx
        obtain ⟨od1, _, rfl⟩ := hx
        dsimp only [f2]
        split
        · exact newDv_le_m_new_c35 hsm hnext
        · exact Nat.zero_le m_new
      let v1 := Nat.max (listMax ((List.range (st1.m + 1)).map (f1 st1)))
                        (listMax ((List.range (s + 1)).map (f2 st1)))
      let v2 := Nat.max (listMax ((List.range (st2.m + 1)).map (f1 st2)))
                        (listMax ((List.range (s + 1)).map (f2 st2)))
      have hv_le : v1 ≤ v2 := Nat.max_le.mpr
        ⟨Nat.le_trans hm1_le (Nat.le_max_left _ _), Nat.le_trans hm2_le (Nat.le_max_right _ _)⟩
      have hv2_ub : v2 ≤ m_new := Nat.max_le.mpr ⟨hm1_ub, hm2_ub⟩
      change (if decide (nd < v1) && decide (v1 ≤ m_new) then v1 else 0) ≤
             (if decide (nd < v2) && decide (v2 ≤ m_new) then v2 else 0)
      by_cases hnd_v1 : nd < v1
      · have hnd_v2 : nd < v2 := Nat.lt_of_lt_of_le hnd_v1 hv_le
        have hv1_ub : v1 ≤ m_new := Nat.le_trans hv_le hv2_ub
        simp only [decide_eq_true hnd_v1, decide_eq_true hv1_ub,
          decide_eq_true hnd_v2, decide_eq_true hv2_ub, Bool.and_self, ↓reduceIte]
        exact hv_le
      · simp only [decide_eq_false hnd_v1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact Nat.zero_le _
    · exact Nat.le_refl 0
  · -- (3) `mask54` monotonicity
    intro nb na hbit
    by_cases hnb : nb < m_new
    · by_cases hna : na < nb
      · dsimp only [buildRawNext35142] at hbit ⊢
        rw [getD_map_range_c35 m_new _ nb [] hnb, getD_map_range_c35 nb _ na false hna] at hbit ⊢
        simp only [Bool.or_eq_true, List.any_eq_true] at hbit ⊢
        rcases hbit with hold | ⟨od1, hod1_mem, hnew⟩
        · exact Or.inl (hmk_le _ _ hold)
        · have hod1_mem2 : od1 ∈ List.range' (s + 1) (st2.m - s) := hm_eq ▸ hod1_mem
          have hod1_ub : od1 ≤ st1.m := by
            rw [List.mem_range'] at hod1_mem
            obtain ⟨k, hk_lt, rfl⟩ := hod1_mem
            omega
          refine Or.inr ⟨od1, hod1_mem2, ?_⟩
          have hmx_od := hmx_le od1 hod1_ub
          split at hnew
          · next hpos1 =>
            have hpos2 : 0 < st2.mx2.getD od1 0 := by omega
            rw [ite_eq_left_iff.mpr (fun hn => absurd hpos2 hn)]
            simp only [decide_eq_true_eq] at hnew ⊢
            have hnd2_le := mapDiv_mono_c35 (op := op) (s := s) hmx_od
            exact ⟨hnew.1, hnew.2.1, hnew.2.2.1, Nat.lt_of_lt_of_le hnew.2.2.2 hnd2_le⟩
          · simp at hnew
      · have hout := getD_out_of_bounds ((buildRawNext35142 op s m_new st1).mask54.getD nb [])
          na false (by
            dsimp only [buildRawNext35142]
            rw [getD_map_range_c35 m_new _ nb [] hnb]; simp; omega)
        rw [hout] at hbit; simp at hbit
    · have hout := getD_out_of_bounds (buildRawNext35142 op s m_new st1).mask54 nb [] (by
        dsimp only [buildRawNext35142]; simp; omega)
      rw [hout] at hbit; simp at hbit

private theorem slotBlocked35142_mono {st1 st2 : RawState35142} (hsim : SimLe35142 st1 st2)
    (s : Nat) (hblk2 : slotBlocked35142 st2.mask54 s = false) :
    slotBlocked35142 st1.mask54 s = false := by
  refine Bool.eq_false_iff.mpr fun h1 => ?_
  unfold slotBlocked35142 at h1 hblk2
  rw [List.any_eq_true] at h1
  obtain ⟨a, ha_mem, hbit1⟩ := h1
  have hbit2 := hsim.2.2.2 s a hbit1
  have h2 : ((List.range s).any fun a => (st2.mask54.getD s []).getD a false) = true :=
    List.any_eq_true.mpr ⟨a, ha_mem, hbit2⟩
  rw [h2] at hblk2; simp at hblk2

/-- Single-step simulation between `canonStep35142` and `rawStep35142`. -/
theorem canonStep35142_sim_rawStep35142 {K : Nat} {st1 st2 : RawState35142} {mv : Move25314}
    (hsim : SimLe35142 st1 st2) (hwf2 : WellFormed35142 st2) :
    (canonStep35142 K st2 mv = some none → rawStep35142 K st1 mv = some none) ∧
    (∀ st2', canonStep35142 K st2 mv = some (some st2') →
      ∃ st1', rawStep35142 K st1 mv = some (some st1') ∧
        SimLe35142 st1' st2' ∧ WellFormed35142 st2') := by
  rcases mv with ⟨s, op⟩
  have hm_eq : st1.m = st2.m := hsim.1
  constructor
  · intro hdone
    unfold canonStep35142 at hdone
    cases hr2 : rawStep35142 K st2 (s, op) with
    | none => rw [hr2] at hdone; simp at hdone
    | some opt =>
      rw [hr2] at hdone
      cases opt with
      | some _ => simp at hdone
      | none =>
        unfold rawStep35142 at hr2 ⊢
        dsimp only at hr2 ⊢
        rw [← hm_eq] at hr2
        split at hr2
        · simp at hr2
        · next hsm =>
          split at hr2
          · simp at hr2
          · next hnb2 =>
            have hnb2_f : slotBlocked35142 st2.mask54 s = false := Bool.eq_false_iff.mpr hnb2
            have hnb1_f := slotBlocked35142_mono hsim s hnb2_f
            rw [ite_eq_right_iff.mpr (fun hp => absurd hp hsm), hnb1_f]
            simp only [Bool.false_eq_true, ↓reduceIte]
            split at hr2
            · simp at hr2
            · next hM =>
              rw [ite_eq_right_iff.mpr (fun hp => absurd hp hM)]
              split at hr2
              · next hF =>
                rw [ite_eq_left_iff.mpr (fun hn => absurd hF hn)]
              · cases hnext : nextSlotCount st1.m op with
                | none => rw [hnext] at hr2; simp at hr2
                | some _ => rw [hnext] at hr2; simp at hr2
  · intro st2' hopen
    unfold canonStep35142 at hopen
    cases hr2 : rawStep35142 K st2 (s, op) with
    | none => rw [hr2] at hopen; simp at hopen
    | some opt =>
      rw [hr2] at hopen
      cases opt with
      | none => simp at hopen
      | some nxt2 =>
        simp only [Option.some.injEq] at hopen
        subst hopen
        unfold rawStep35142 at hr2 ⊢
        dsimp only at hr2 ⊢
        rw [← hm_eq] at hr2
        split at hr2
        · simp at hr2
        · next hsm =>
          have hsm_lt : s < st1.m := Classical.byContradiction hsm
          split at hr2
          · simp at hr2
          · next hnb2 =>
            have hnb2_f : slotBlocked35142 st2.mask54 s = false := Bool.eq_false_iff.mpr hnb2
            have hnb1_f := slotBlocked35142_mono hsim s hnb2_f
            rw [ite_eq_right_iff.mpr (fun hp => absurd hp hsm), hnb1_f]
            simp only [Bool.false_eq_true, ↓reduceIte]
            split at hr2
            · simp at hr2
            · next hM =>
              rw [ite_eq_right_iff.mpr (fun hp => absurd hp hM)]
              split at hr2
              · simp at hr2
              · next hF =>
                rw [ite_eq_right_iff.mpr (fun hp => absurd hp hF)]
                cases hnext : nextSlotCount st1.m op with
                | none => rw [hnext] at hr2; simp at hr2
                | some m_new =>
                  rw [hnext] at hr2
                  simp only [Option.some.injEq] at hr2
                  subst hr2
                  have hsim_nx := buildRawNext35142_mono hsim hwf2 hsm_lt hnext
                  have hwf_nx2 := buildRawNext35142_wf op s m_new st2
                  exact ⟨buildRawNext35142 op s m_new st1, rfl,
                    SimLe35142_trans hsim_nx (canon35142_simLe hwf_nx2),
                    canon35142_wf hwf_nx2⟩

/-- **Theorem 4.2 (Part 2, general start state)**:
Whenever `SimLe35142 st1 st2` and `WellFormed35142 st2`, every move sequence accepted from `st2`
in `CANON` mode is accepted from `st1` in `RAW` mode. -/
theorem canonAcceptsFrom35142_imp_rawAcceptsFrom35142 (K : Nat) :
    ∀ (moves : List Move25314) {st1 st2 : RawState35142},
      SimLe35142 st1 st2 →
      WellFormed35142 st2 →
      canonAcceptsFrom35142 K st2 moves = true →
      rawAcceptsFrom35142 K st1 moves = true
  | [], _, _, _, _, h => by simp [canonAcceptsFrom35142] at h
  | [mv], _, _, hsim, hwf2, h => by
    simp only [canonAcceptsFrom35142, beq_iff_eq] at h
    simp only [rawAcceptsFrom35142, beq_iff_eq]
    exact (canonStep35142_sim_rawStep35142 hsim hwf2).1 h
  | mv1 :: mv2 :: rest, _, _, hsim, hwf2, h => by
    simp only [canonAcceptsFrom35142] at h
    cases hc : canonStep35142 K _ mv1 with
    | none => rw [hc] at h; simp at h
    | some opt =>
      rw [hc] at h
      cases opt with
      | none => simp at h
      | some st2' =>
        obtain ⟨st1', hr1, hsim', hwf2'⟩ :=
          (canonStep35142_sim_rawStep35142 hsim hwf2).2 st2' hc
        simp only [rawAcceptsFrom35142, hr1]
        exact canonAcceptsFrom35142_imp_rawAcceptsFrom35142 K (mv2 :: rest) hsim' hwf2' h

/-- **Theorem 4.2 (Part 2, `canonAccepts35142_imp_rawAccepts`)**:
`L(IE_K^CANON(35142), st) ⊆ L(IE_K^RAW(35142), st)` for every well-formed state `st`, and in
particular from `initRawState35142`. -/
theorem canonAccepts35142_imp_rawAccepts (K : Nat) {st : RawState35142} (hwf : WellFormed35142 st)
    (moves : List Move25314)
    (hacc : canonAcceptsFrom35142 K (canon35142 st) moves = true) :
    rawAcceptsFrom35142 K st moves = true :=
  canonAcceptsFrom35142_imp_rawAcceptsFrom35142 K moves
    (canon35142_simLe hwf) (canon35142_wf hwf) hacc

theorem canon35142_init_eq : canon35142 initRawState35142 = initRawState35142 := by
  decide

/-- From any state `st` with `1 ≤ st.m`, `closeAllMoves st.m = (0, Op.F)^m` is accepted in `CANON` mode. -/
theorem canonAccepts35142_closeAllMoves (K : Nat) :
    ∀ (m : Nat) (st : RawState35142),
      1 ≤ m → st.m = m →
      canonAcceptsFrom35142 K st (closeAllMoves m) = true
  | 0, _, hm, _ => by omega
  | 1, st, _, hst_m => by
    have hblk : slotBlocked35142 st.mask54 0 = false := rfl
    have hr : rawStep35142 K st (0, Op.F) = some none := by
      unfold rawStep35142
      simp [hst_m, hblk]
    simp [closeAllMoves, canonAcceptsFrom35142, canonStep35142, hr]
  | m0 + 2, st, _, hst_m => by
    have hblk : slotBlocked35142 st.mask54 0 = false := rfl
    have hr : rawStep35142 K st (0, Op.F) =
        some (some (buildRawNext35142 Op.F 0 (m0 + 1) st)) := by
      unfold rawStep35142
      simp [hst_m, hblk, nextSlotCount]
    have hc : canonStep35142 K st (0, Op.F) =
        some (some (canon35142 (buildRawNext35142 Op.F 0 (m0 + 1) st))) := by
      simp [canonStep35142, hr]
    have hclose : closeAllMoves (m0 + 2) = (0, Op.F) :: closeAllMoves (m0 + 1) := rfl
    rw [hclose]
    have hclose1 : closeAllMoves (m0 + 1) = (0, Op.F) :: List.replicate m0 (0, Op.F) := rfl
    rw [hclose1]
    simp only [canonAcceptsFrom35142, hc]
    rw [← hclose1]
    exact canonAccepts35142_closeAllMoves K (m0 + 1)
      (canon35142 (buildRawNext35142 Op.F 0 (m0 + 1) st)) (by omega) (by simp)

theorem canonAccepts35142_of_canonRunPrefix {K : Nat} :
    ∀ (pref : List Move25314) (st st_end : RawState35142),
      1 ≤ st_end.m →
      canonRunPrefix35142 K st pref = some st_end →
      canonAcceptsFrom35142 K st (pref ++ closeAllMoves st_end.m) = true
  | [], st, st_end, hm_pos, hrun => by
    simp only [canonRunPrefix35142, Option.some.injEq] at hrun; subst hrun
    exact canonAccepts35142_closeAllMoves K st.m st hm_pos rfl
  | [mv], st, st_end, hm_pos, hrun => by
    simp only [canonRunPrefix35142] at hrun
    cases hstep : canonStep35142 K st mv with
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
          simp only [List.singleton_append, hclose, canonAcceptsFrom35142, hstep]
          simpa [← hclose, ← hm_eq] using canonAccepts35142_closeAllMoves K st'.m st' hm_pos rfl
  | mv1 :: mv2 :: rest, st, st_end, hm_pos, hrun => by
    simp only [canonRunPrefix35142] at hrun
    cases hstep : canonStep35142 K st mv1 with
    | none => rw [hstep] at hrun; simp at hrun
    | some opt =>
      cases opt with
      | none => rw [hstep] at hrun; simp at hrun
      | some st' =>
        rw [hstep] at hrun
        have ih := canonAccepts35142_of_canonRunPrefix (mv2 :: rest) st' st_end hm_pos hrun
        simp only [List.cons_append, canonAcceptsFrom35142, hstep]
        exact ih

/-! ### 3. Witnessed `CANON`-Mode Collatz–Wielandt Certificate (`IE35142CanonCert`) -/

/-- Kernel-verifiable `CANON`-mode Collatz–Wielandt certificate for `IE_K^CANON(35142)` (`Av(31524)`). -/
structure IE35142CanonCert where
  K         : Nat
  p         : Nat
  q         : Nat
  maxWeight : Nat
  rootIdx   : BIdx
  tree      : PTree IE35142Node
  deriving DecidableEq, Repr

/-- Sum target weights along `edges`, verifying each transition under `canonStep35142`. -/
def checkCanonEdgesSum35142 (K : Nat) (tree : PTree IE35142Node) (st_u : RawState35142) :
    List (Move25314 × BIdx) → Option Nat
  | [] => some 0
  | (mv, dstIdx) :: rest =>
    match tree.get dstIdx with
    | none => none
    | some dstNode =>
      match canonStep35142 K st_u mv with
      | some (some nxt) =>
        if rawState35142Eq nxt dstNode.st then
          match checkCanonEdgesSum35142 K tree st_u rest with
          | none => none
          | some s => some (dstNode.weight + s)
        else none
      | _ => none

/-- Total boolean certificate verifier executed by `decide +kernel`. -/
def IE35142CanonCert.check (cert : IE35142CanonCert) : Bool :=
  Nat.ble 1 cert.K &&
  Nat.ble 1 cert.p &&
  Nat.ble 1 cert.q &&
  Nat.ble 1 cert.maxWeight &&
  (match cert.tree.get cert.rootIdx with
   | none => false
   | some root => rawState35142Eq root.st initRawState35142 && Nat.ble 1 root.weight) &&
  cert.tree.all fun node =>
    Nat.ble 1 node.st.m &&
    Nat.ble node.st.m cert.K &&
    Nat.ble 1 node.weight &&
    Nat.ble node.weight cert.maxWeight &&
    distinctMoves node.edges &&
    match checkCanonEdgesSum35142 cert.K cert.tree node.st node.edges with
    | none => false
    | some sumW => Nat.ble (cert.p * node.weight) (cert.q * sumW)

def IE35142CanonCert.nodeOk (cert : IE35142CanonCert) (node : IE35142Node) : Bool :=
  Nat.ble 1 node.st.m &&
  Nat.ble node.st.m cert.K &&
  Nat.ble 1 node.weight &&
  Nat.ble node.weight cert.maxWeight &&
  distinctMoves node.edges &&
  match checkCanonEdgesSum35142 cert.K cert.tree node.st node.edges with
  | none => false
  | some sumW => Nat.ble (cert.p * node.weight) (cert.q * sumW)

def IE35142CanonCert.headerOk (cert : IE35142CanonCert) : Bool :=
  Nat.ble 1 cert.K &&
  Nat.ble 1 cert.p &&
  Nat.ble 1 cert.q &&
  Nat.ble 1 cert.maxWeight &&
  match cert.tree.get cert.rootIdx with
  | none => false
  | some root => rawState35142Eq root.st initRawState35142 && Nat.ble 1 root.weight

theorem IE35142CanonCert.check_of_parts (cert : IE35142CanonCert)
    (hhdr : cert.headerOk = true)
    (htree : cert.tree.all cert.nodeOk = true) :
    cert.check = true := by
  unfold IE35142CanonCert.check IE35142CanonCert.headerOk IE35142CanonCert.nodeOk at *
  rw [hhdr, htree]
  rfl

private theorem distinctMoves_nodup_c35 :
    ∀ (es : List (Move25314 × BIdx)),
      distinctMoves es = true → (es.map Prod.fst).Nodup
  | [], _ => List.Pairwise.nil
  | (mv, _) :: rest, h => by
    simp only [distinctMoves, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, distinctMoves_nodup_c35 rest h.2⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨⟨mv2, idx2⟩, hmem, rfl⟩ := hm
    have hany : (rest.any fun x => mv2 == x.1) = true := by
      rw [List.any_eq_true]
      exact ⟨(mv2, idx2), hmem, beq_self_eq_true mv2⟩
    rw [hany] at h; simp at h

private def nodeWeightCanon35142 (tree : PTree IE35142Node) (idx : BIdx) : Nat :=
  match tree.get idx with
  | none => 0
  | some node => node.weight

private theorem sum_flatMap_canon_edges_35142 {tree : PTree IE35142Node} {K q p n : Nat}
    {st_u : RawState35142} :
    ∀ (es : List (Move25314 × BIdx)) (sumW : Nat),
      checkCanonEdgesSum35142 K tree st_u es = some sumW →
      (∀ dstIdx, tree.get dstIdx ≠ none →
        p ^ n * nodeWeightCanon35142 tree dstIdx ≤
        q ^ n * (((certPaths35142 tree n dstIdx).map fun pr => nodeWeightCanon35142 tree pr.2).sum)) →
      p ^ n * sumW ≤
      q ^ n * (((es.flatMap fun (mv, dstIdx) =>
        (certPaths35142 tree n dstIdx).map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map
          fun pr => nodeWeightCanon35142 tree pr.2).sum)
  | [], sumW, hc, _ => by
    simp only [checkCanonEdgesSum35142, Option.some.injEq] at hc; subst hc; simp
  | (mv, dstIdx) :: rest, sumW, hc, hih => by
    unfold checkCanonEdgesSum35142 at hc
    cases hget : tree.get dstIdx with
    | none => rw [hget] at hc; simp at hc
    | some dstNode =>
      rw [hget] at hc
      dsimp only at hc
      cases hcs : canonStep35142 K st_u mv with
      | none => rw [hcs] at hc; simp at hc
      | some opt =>
        rw [hcs] at hc
        cases opt with
        | none => simp at hc
        | some nxt =>
          dsimp only at hc
          split at hc
          · cases hrest : checkCanonEdgesSum35142 K tree st_u rest with
            | none => rw [hrest] at hc; simp at hc
            | some s_rest =>
              rw [hrest, Option.some.injEq] at hc; subst hc
              have hdst := hih dstIdx (by rw [hget]; simp)
              have hnw : nodeWeightCanon35142 tree dstIdx = dstNode.weight := by
                simp [nodeWeightCanon35142, hget]
              rw [hnw] at hdst
              have htl := sum_flatMap_canon_edges_35142 rest s_rest hrest hih
              have hmap_eq : ∀ (ps : List (List Move25314 × BIdx)),
                  ((ps.map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map
                    fun pr => nodeWeightCanon35142 tree pr.2) =
                  ps.map fun pr => nodeWeightCanon35142 tree pr.2 := by
                intro ps; induction ps with
                | nil => rfl
                | cons _ _ ihp => simp [ihp]
              let restSum := (((rest.flatMap fun (mv, dstIdx) =>
                (certPaths35142 tree n dstIdx).map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map
                  fun pr => nodeWeightCanon35142 tree pr.2).sum)
              change p ^ n * s_rest ≤ q ^ n * restSum at htl
              simp only [List.flatMap_cons, List.map_append, List.sum_append, hmap_eq, Nat.mul_add]
              change p ^ n * dstNode.weight + p ^ n * s_rest ≤
                q ^ n * (((certPaths35142 tree n dstIdx).map fun pr => nodeWeightCanon35142 tree pr.2).sum) +
                  q ^ n * restSum
              omega
          · simp at hc

private theorem certPathsCanon35142_spec {cert : IE35142CanonCert} (hchk : cert.check = true) :
    ∀ (n : Nat) (idx : BIdx) (node : IE35142Node),
      cert.tree.get idx = some node →
      ((certPaths35142 cert.tree n idx).map Prod.fst).Nodup ∧
      (∀ mvs endIdx, (mvs, endIdx) ∈ certPaths35142 cert.tree n idx →
        mvs.length = n ∧
        ∃ endNode, cert.tree.get endIdx = some endNode ∧
          1 ≤ endNode.st.m ∧ endNode.st.m ≤ cert.K ∧
          endNode.weight ≤ cert.maxWeight ∧
          canonRunPrefix35142 cert.K node.st mvs = some endNode.st) ∧
      cert.p ^ n * node.weight ≤
        cert.q ^ n * (((certPaths35142 cert.tree n idx).map fun pr =>
          nodeWeightCanon35142 cert.tree pr.2).sum) := by
  have hall_tree : cert.tree.all cert.nodeOk = true := by
    unfold IE35142CanonCert.check at hchk
    simp only [Bool.and_eq_true] at hchk
    exact hchk.2
  intro n
  induction n with
  | zero =>
    intro idx node hget
    have hpred := PTree.all_get hall_tree hget
    unfold IE35142CanonCert.nodeOk at hpred
    simp only [Bool.and_eq_true, Nat.ble_eq] at hpred
    obtain ⟨⟨⟨⟨⟨hm1, hmK⟩, _⟩, hw_max⟩, _⟩, _⟩ := hpred
    refine ⟨by simp [certPaths35142], ?_, by simp [certPaths35142, nodeWeightCanon35142, hget]⟩
    intro mvs endIdx hmem
    simp only [certPaths35142, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    exact ⟨rfl, node, hget, hm1, hmK, hw_max, rfl⟩
  | succ n' ih =>
    intro idx node hget
    have hpred := PTree.all_get hall_tree hget
    unfold IE35142CanonCert.nodeOk at hpred
    simp only [Bool.and_eq_true, Nat.ble_eq] at hpred
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hdist⟩, hsum_ok⟩ := hpred
    cases hces : checkCanonEdgesSum35142 cert.K cert.tree node.st node.edges with
    | none => rw [hces] at hsum_ok; simp at hsum_ok
    | some sumW =>
      rw [hces, Nat.ble_eq] at hsum_ok
      have hedge_valid : ∀ (es : List (Move25314 × BIdx)) (s : Nat),
          checkCanonEdgesSum35142 cert.K cert.tree node.st es = some s →
          ∀ mv dstIdx, (mv, dstIdx) ∈ es →
            ∃ dstNode, cert.tree.get dstIdx = some dstNode ∧
              canonStep35142 cert.K node.st mv = some (some dstNode.st) := by
        intro es
        induction es with
        | nil => intros _ _ _ _ hm; nomatch hm
        | cons e es' ihe =>
          rcases e with ⟨mv0, d0⟩
          intro s hc mv dstIdx hm
          unfold checkCanonEdgesSum35142 at hc
          cases hg0 : cert.tree.get d0 with
          | none => rw [hg0] at hc; simp at hc
          | some dn0 =>
            rw [hg0] at hc
            dsimp only at hc
            cases hcs0 : canonStep35142 cert.K node.st mv0 with
            | none => rw [hcs0] at hc; simp at hc
            | some opt0 =>
              rw [hcs0] at hc
              cases opt0 with
              | none => simp at hc
              | some nxt0 =>
                dsimp only at hc
                split at hc
                · next hst0 =>
                  rw [rawState35142Eq_iff] at hst0
                  subst hst0
                  cases hr0 : checkCanonEdgesSum35142 cert.K cert.tree node.st es' with
                  | none => rw [hr0] at hc; simp at hc
                  | some sr =>
                    rw [List.mem_cons, Prod.mk.injEq] at hm
                    rcases hm with ⟨rfl, rfl⟩ | hm'
                    · exact ⟨dn0, hg0, hcs0⟩
                    · exact ihe sr hr0 mv dstIdx hm'
                · simp at hc
      have hev := hedge_valid node.edges sumW hces
      refine ⟨?_, ?_, ?_⟩
      · simp only [certPaths35142, hget]
        have hnd_mvs := distinctMoves_nodup_c35 node.edges hdist
        have nodup_aux : ∀ (es : List (Move25314 × BIdx)),
            (es.map Prod.fst).Nodup →
            (∀ mv dstIdx, (mv, dstIdx) ∈ es → ∃ dn, cert.tree.get dstIdx = some dn) →
            ((es.flatMap fun (mv, dstIdx) =>
              (certPaths35142 cert.tree n' dstIdx).map fun (mvs, endIdx) =>
                (mv :: mvs, endIdx)).map Prod.fst).Nodup := by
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
          by simp [canonRunPrefix35142, hstep_mv, hrun_sub]⟩
      · simp only [certPaths35142, hget]
        have hsum_ih := sum_flatMap_canon_edges_35142 node.edges sumW hces (fun dstIdx hne => by
          cases hg : cert.tree.get dstIdx with
          | none => exact absurd hg hne
          | some dn => simpa [nodeWeightCanon35142, hg] using (ih dstIdx dn hg).2.2)
        let totalSum := (((node.edges.flatMap fun (mv, dstIdx) =>
          (certPaths35142 cert.tree n' dstIdx).map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map
            fun pr => nodeWeightCanon35142 cert.tree pr.2).sum)
        change cert.p ^ n' * sumW ≤ cert.q ^ n' * totalSum at hsum_ih
        change cert.p ^ (n' + 1) * node.weight ≤ cert.q ^ (n' + 1) * totalSum
        calc
          cert.p ^ (n' + 1) * node.weight
            = cert.p ^ n' * (cert.p * node.weight) := by rw [Nat.pow_succ, Nat.mul_assoc]
          _ ≤ cert.p ^ n' * (cert.q * sumW) := Nat.mul_le_mul_left (cert.p ^ n') hsum_ok
          _ = cert.q * (cert.p ^ n' * sumW) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (cert.p ^ n') cert.q, Nat.mul_assoc]
          _ ≤ cert.q * (cert.q ^ n' * totalSum) := Nat.mul_le_mul_left cert.q hsum_ih
          _ = cert.q ^ (n' + 1) * totalSum := by
              rw [← Nat.mul_assoc, Nat.mul_comm cert.q (cert.q ^ n'), ← Nat.pow_succ]

private theorem sum_le_length_mul_const_c35 :
    ∀ (xs : List Nat) (C : Nat), (∀ x ∈ xs, x ≤ C) → xs.sum ≤ xs.length * C
  | [], _, _ => by simp
  | x :: xs, C, h => by
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self
    have hxs := sum_le_length_mul_const_c35 xs C (fun z hz => h z (List.mem_cons_of_mem x hz))
    omega

/-- **All-`n` Exponential Lower Bound for `countAv31524` from `IE35142CanonCert`**:
If `cert.check = true`, then for every `n : Nat`,
`cert.p ^ n ≤ cert.q ^ n * (cert.maxWeight * cert.K * countAv31524 (n + cert.K))`. -/
theorem ie35142CanonCert_all_n (cert : IE35142CanonCert) (hchk : cert.check = true) (n : Nat) :
    cert.p ^ n ≤ cert.q ^ n * (cert.maxWeight * cert.K * countAv31524 (n + cert.K)) := by
  have hchk_u := hchk
  unfold IE35142CanonCert.check at hchk_u
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk_u
  obtain ⟨⟨⟨⟨⟨hK1, _⟩, _⟩, _⟩, hroot_ok⟩, _⟩ := hchk_u
  cases hroot : cert.tree.get cert.rootIdx with
  | none => rw [hroot] at hroot_ok; simp at hroot_ok
  | some root =>
    rw [hroot] at hroot_ok
    simp only [Bool.and_eq_true, rawState35142Eq_iff, Nat.ble_eq] at hroot_ok
    obtain ⟨hroot_st, hroot_w⟩ := hroot_ok
    obtain ⟨hnd_paths, hpath_spec, hcw⟩ := certPathsCanon35142_spec hchk n cert.rootIdx root hroot
    let paths := certPaths35142 cert.tree n cert.rootIdx
    have hsum_le : ((paths.map fun pr => nodeWeightCanon35142 cert.tree pr.2).sum) ≤
        paths.length * cert.maxWeight := by
      have hm_len : (paths.map fun pr => nodeWeightCanon35142 cert.tree pr.2).length = paths.length :=
        List.length_map _
      rw [← hm_len]
      apply sum_le_length_mul_const_c35
      intro w hw
      rw [List.mem_map] at hw
      obtain ⟨⟨mvs, endIdx⟩, hmem, rfl⟩ := hw
      obtain ⟨_, endNode, hg_end, _, _, hw_max, _⟩ := hpath_spec mvs endIdx hmem
      simpa [nodeWeightCanon35142, hg_end] using hw_max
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
    have hraw_of_canon : ∀ (mvs : List Move25314) (endSt : RawState35142),
        1 ≤ endSt.m →
        canonRunPrefix35142 cert.K initRawState35142 mvs = some endSt →
        rawAcceptsFrom35142 cert.K initRawState35142 (mvs ++ closeAllMoves endSt.m) = true := by
      intro mvs endSt hm_pos hrun
      have hacc_c := canonAccepts35142_of_canonRunPrefix mvs initRawState35142 endSt hm_pos hrun
      rw [← canon35142_init_eq] at hacc_c
      exact canonAccepts35142_imp_rawAccepts cert.K initRawState35142_wf _ hacc_c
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
        have hacc := hraw_of_canon mvs endNode.st hm1 hrun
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
          avoids35142_of_rawAccepts hK1 (hraw_of_canon mvs1 en1.st hm1_pos hrun1)
        obtain ⟨p2, hev2, _⟩ :=
          avoids35142_of_rawAccepts hK1 (hraw_of_canon mvs2 en2.st hm2_pos hrun2)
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
        ≤ cert.p ^ n * root.weight := by simpa using Nat.mul_le_mul_left (cert.p ^ n) hroot_w
      _ ≤ cert.q ^ n * ((paths.map fun pr => nodeWeightCanon35142 cert.tree pr.2).sum) := hcw
      _ ≤ cert.q ^ n * (paths.length * cert.maxWeight) := Nat.mul_le_mul_left (cert.q ^ n) hsum_le
      _ ≤ cert.q ^ n * (targetSpace.length * cert.maxWeight) :=
          Nat.mul_le_mul_left (cert.q ^ n) (Nat.mul_le_mul_right cert.maxWeight hpaths_le_target)
      _ ≤ cert.q ^ n * ((cert.K * countAv31524 (n + cert.K)) * cert.maxWeight) :=
          Nat.mul_le_mul_left (cert.q ^ n) (Nat.mul_le_mul_right cert.maxWeight htarget_len)
      _ = cert.q ^ n * (cert.maxWeight * cert.K * countAv31524 (n + cert.K)) := by
          have : (cert.K * countAv31524 (n + cert.K)) * cert.maxWeight =
              cert.maxWeight * cert.K * countAv31524 (n + cert.K) := by
            rw [Nat.mul_comm _ cert.maxWeight, Nat.mul_assoc]
          rw [this]

/-- **Asymptotic Rational Stanley–Wilf Lower Bound Theorem (`ie35142CanonCert_sound`)**:
If `cert.check = true` and `num / den < cert.p / cert.q` (`0 < den`, `num * cert.q < cert.p * den`),
there exists `N` such that `∀ n ≥ N, num ^ n ≤ den ^ n * countAv31524 n`. -/
theorem ie35142CanonCert_sound (cert : IE35142CanonCert) (hchk : cert.check = true)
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
    unfold IE35142CanonCert.check at hchk_u
    simp only [Bool.and_eq_true, Nat.ble_eq] at hchk_u
    have hp1 : 1 ≤ cert.p := hchk_u.1.1.1.1.2
    have hq1 : 1 ≤ cert.q := hchk_u.1.1.1.2
    have hmw1 : 1 ≤ cert.maxWeight := hchk_u.1.1.2
    have hK1 : 1 ≤ cert.K := hchk_u.1.1.1.1.1
    let C := cert.p ^ cert.K * cert.maxWeight * cert.K
    have hC_pos : 1 ≤ C := by
      have hpK : 1 ≤ cert.p ^ cert.K := Nat.one_le_pow cert.K cert.p hp1
      have h1 : 1 ≤ cert.p ^ cert.K * cert.maxWeight := by simpa using Nat.mul_le_mul hpK hmw1
      simpa [C] using Nat.mul_le_mul h1 hK1
    have hall_ge_K : ∀ n : Nat, cert.K ≤ n →
        cert.p ^ n ≤ C * (cert.q ^ n * countAv31524 n) := by
      intro n hnK
      have hcore := ie35142CanonCert_all_n cert hchk (n - cert.K)
      have hn_eq : n - cert.K + cert.K = n := by omega
      rw [hn_eq] at hcore
      have hq_mono : cert.q ^ (n - cert.K) ≤ cert.q ^ n := Nat.pow_le_pow_right hq1 (by omega)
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
    have hA_le_pd : (A + 1) ^ n ≤ (cert.p * den) ^ n := Nat.pow_le_pow_left hlt n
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
        _ ≤ (C * (cert.q ^ n * countAv31524 n)) * den ^ n := Nat.mul_le_mul_right (den ^ n) hcore_n
        _ = (C * cert.q ^ n) * (den ^ n * countAv31524 n) := by
            rw [← Nat.mul_assoc C (cert.q ^ n), Nat.mul_assoc (C * cert.q ^ n),
                Nat.mul_comm (countAv31524 n) (den ^ n)]
    have hpos_Cq : 0 < C * cert.q ^ n := by
      have hqn : 1 ≤ cert.q ^ n := Nat.one_le_pow n cert.q hq1
      have hm_pos : 1 ≤ C * cert.q ^ n := by simpa using Nat.mul_le_mul hC_pos hqn
      omega
    exact Nat.le_of_mul_le_mul_left h2 hpos_Cq

end Stats.Permutations
