import Stats.Permutations.Pattern25314.LowerBound

/-!
# Non-Monotone Dominance Canonicalization & `CANON`-Mode Engine for `Av(25314)`

This module formalizes in pure Lean 4 core (`Init`/`Std` only, zero Mathlib) **Theorem 4.2 (Part 1)**
and **Theorem 4.3 (`CANON` mode)** for `IE_K(25314)` (`OEIS A256195`):

1. **Dominance Canonicalizer (`canon25314`)**:
   Implements Rule 1 (leftward fixed-point closure of `md1`: if `d = md1[b] < ∞` and `md2[d] ≤ a < b`,
   tighten `md1[a] := min(md1[a], d)`) followed by Rule 2 (blocked-prefix advancement of `md2[d]`:
   increment `c := md2[d]` while `c < d` and `md1[c] ≤ d`, setting `md2[d] := ∞` if `c ≥ d`),
   matching `apply_dominance_canon` in `scripts/sw25314/ie25314_checker.cpp`.
2. **Disjunctive Simulation Preorder (`SimPreorder25314`) & Soundness (`canonAccepts25314_imp_rawAccepts`)**:
   Because Rule 2 *increases* (relaxes) `md2[d]` across slots `c` already guarded by `md1[c] ≤ d`,
   componentwise ordering fails. We formalize the disjunctive preorder `st ≼_{25314} st'` and prove
   via the Galois connection `mapDiv25314 op s d ≤ k ↔ d ≤ slotSrc25314 op s k` that:
   - `SimPreorder25314` is transitive (`SimPreorder25314_trans`),
   - `SimPreorder25314 (canon25314 st) st` holds on every well-formed state (`canon25314_le`),
   - `buildRawNext25314` preserves `SimPreorder25314` (`buildRawNext25314_sim`),
   and consequently `canonAcceptsFrom25314 K (canon25314 st) moves = true → rawAcceptsFrom K st moves = true`.
3. **Witnessed `CANON`-Mode Collatz–Wielandt Certificate Checker (`IE25314CanonCert`)**:
   Verifies `q * (A v)_u ≥ p * v_u` directly on the dominance-collapsed canonical state graph
   (reducing `K = 6` from `4,728` raw states to `1,566` canonical states and `K = 7` from `31,879`
   raw states to `7,096` canonical states) and establishes all-`n` and asymptotic lower bounds on `countAv25314`.
-/

namespace Stats.Permutations

/-! ### 1. Declarative Dominance Canonicalizer `canon25314` and `canonStep25314` -/

/-- Minimum of an initial value `init` and a `List Nat`. -/
def listMinWith (init : Nat) : List Nat → Nat
  | [] => init
  | x :: xs => Nat.min x (listMinWith init xs)

/-- Well-formedness invariants of a `RawState25314` (`1 ≤ m`, `m + 1 < INF25314`, array lengths,
and index bounds on `md2` and `md1`). -/
def WellFormed25314 (st : RawState25314) : Prop :=
  1 ≤ st.m ∧
  st.m + 1 < INF25314 ∧
  st.r1.length = st.m + 1 ∧
  st.md2.length = st.m + 1 ∧
  st.md1.length = st.m ∧
  st.md2.getD 0 INF25314 = INF25314 ∧
  st.md2.getD st.m INF25314 = INF25314 ∧
  (∀ d, 1 ≤ d → d < st.m →
    st.md2.getD d INF25314 < d ∨ st.md2.getD d INF25314 = INF25314) ∧
  (∀ a < st.m,
    (a < st.md1.getD a INF25314 ∧ st.md1.getD a INF25314 < st.m) ∨
    st.md1.getD a INF25314 = INF25314)

/-- Strict normal-form evaluator for `RawState25314` and `List Nat` so `decide +kernel` never
duplicates unreduced `foldl` / `map` thunks across `canonMd1Loop25314` and `advMd2Loop25314`. -/
private def forceBool25 {α : Type} (b : Bool) (k : Bool → α) : α :=
  match b with
  | true => k true
  | false => k false

private def forceSmallNat25 {α : Type} : Nat → (Nat → α) → α
  | 0, k => k 0
  | n + 1, k => forceSmallNat25 n (fun m => k (m + 1))

private def forceNat25 {α : Type} (n : Nat) (k : Nat → α) : α :=
  if Nat.beq n INF25314 then k INF25314 else forceSmallNat25 n k

private def forceList25 {β α : Type} (f : β → (β → α) → α) : List β → (List β → α) → α
  | [], k => k []
  | x :: xs, k => f x (fun x' => forceList25 f xs (fun xs' => k (x' :: xs')))

def forceState25314 {α : Type} (st : RawState25314) (k : RawState25314 → α) : α :=
  match st with
  | RawState25314.mk m r1 md2 md1 =>
    forceSmallNat25 m fun m' =>
      forceList25 forceBool25 r1 fun r1' =>
        forceList25 forceNat25 md2 fun md2' =>
          forceList25 forceNat25 md1 fun md1' =>
            k (RawState25314.mk m' r1' md2' md1')

private theorem forceBool25_eq {α : Type} (b : Bool) (k : Bool → α) :
    forceBool25 b k = k b := by
  cases b <;> rfl

private theorem forceSmallNat25_eq {α : Type} :
    ∀ (n : Nat) (k : Nat → α), forceSmallNat25 n k = k n
  | 0, _ => rfl
  | n + 1, k => by simp [forceSmallNat25, forceSmallNat25_eq]

private theorem forceNat25_eq {α : Type} (n : Nat) (k : Nat → α) :
    forceNat25 n k = k n := by
  unfold forceNat25
  by_cases h : Nat.beq n INF25314 = true
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    rw [Nat.beq_eq.mp h]
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
    exact forceSmallNat25_eq n k

private theorem forceList25_eq {β α : Type} (f : β → (β → α) → α)
    (hf : ∀ (x : β) (k : β → α), f x k = k x) :
    ∀ (xs : List β) (k : List β → α), forceList25 f xs k = k xs
  | [], _ => rfl
  | x :: xs, k => by simp [forceList25, hf, forceList25_eq f hf]

@[simp] theorem forceState25314_eq {α : Type} (st : RawState25314) (k : RawState25314 → α) :
    forceState25314 st k = k st := by
  cases st with
  | mk m r1 md2 md1 =>
    simp [forceState25314, forceSmallNat25_eq, forceList25_eq, forceBool25_eq, forceNat25_eq]

/-- Pure boolean equality on `List Nat` and `RawState25314` using kernel `Nat.beq` primitives. -/
private def listBoolEq25 : List Bool → List Bool → Bool
  | [], [] => true
  | a :: as, b :: bs => (a == b) && listBoolEq25 as bs
  | _, _ => false

private def listNatEq25 : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && listNatEq25 as bs
  | _, _ => false

def rawState25314Eq (a b : RawState25314) : Bool :=
  Nat.beq a.m b.m &&
  listBoolEq25 a.r1 b.r1 &&
  listNatEq25 a.md2 b.md2 &&
  listNatEq25 a.md1 b.md1

private theorem listBoolEq25_iff : ∀ {u v : List Bool}, listBoolEq25 u v = true ↔ u = v
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => by simp [listBoolEq25] at h, fun h => nomatch h⟩
  | _ :: _, [] => ⟨fun h => by simp [listBoolEq25] at h, fun h => nomatch h⟩
  | a :: as, b :: bs => by
    simp only [listBoolEq25, Bool.and_eq_true, beq_iff_eq, listBoolEq25_iff, List.cons.injEq]

private theorem listNatEq25_iff : ∀ {u v : List Nat}, listNatEq25 u v = true ↔ u = v
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => by simp [listNatEq25] at h, fun h => nomatch h⟩
  | _ :: _, [] => ⟨fun h => by simp [listNatEq25] at h, fun h => nomatch h⟩
  | a :: as, b :: bs => by
    simp only [listNatEq25, Bool.and_eq_true, Nat.beq_eq, listNatEq25_iff, List.cons.injEq]

theorem rawState25314Eq_iff {a b : RawState25314} : rawState25314Eq a b = true ↔ a = b := by
  cases a; cases b
  simp only [rawState25314Eq, Bool.and_eq_true, Nat.beq_eq, listBoolEq25_iff, listNatEq25_iff,
    RawState25314.mk.injEq]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
         fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

/-- Single parallel pass of Rule 1 (`md1` leftward slot-closure):
for each `a ∈ 0 .. m - 1`, `md1'[a] = min(md1[a], min_{a < b < m, md1[b] < ∞, md2[md1[b]] ≤ a} md1[b])`. -/
def canonMd1Pass25314 (m : Nat) (md2 md1 : List Nat) : List Nat :=
  (List.range m).map fun a =>
    listMinWith (md1.getD a INF25314)
      ((List.range' (a + 1) (m - (a + 1))).map fun b =>
        let d := md1.getD b INF25314
        if Nat.ble (d + 1) INF25314 && Nat.ble (md2.getD d INF25314) a then d else INF25314)

/-- Iterate `canonMd1Pass25314` up to `fuel` steps, forcing each pass to normal form and stopping at fixed point. -/
def canonMd1Loop25314 : Nat → Nat → List Nat → List Nat → List Nat
  | 0, _, _, md1 => md1
  | fuel + 1, m, md2, md1 =>
    forceList25 forceNat25 (canonMd1Pass25314 m md2 md1) fun nxt =>
      if listNatEq25 nxt md1 then md1 else canonMd1Loop25314 fuel m md2 nxt

/-- Rule 2 blocked-prefix scan on `c := md2[d]` for `1 ≤ d < m`:
advance `c` while `c < d` and `md1[c] ≤ d`, returning `c` if `c < d` else `INF25314`. -/
def advMd2Loop25314 : Nat → Nat → List Nat → Nat → Nat → Nat
  | 0, _, _, d, c => if Nat.ble (c + 1) d then c else INF25314
  | fuel + 1, m, md1, d, c =>
    if Nat.ble (c + 1) d && Nat.ble (c + 1) m && Nat.ble (md1.getD c INF25314) d then
      advMd2Loop25314 fuel m md1 d (c + 1)
    else if Nat.ble (c + 1) d then c else INF25314

/-- Online dominance canonicalizer `canon25314` matching `apply_dominance_canon` in `ie25314_checker.cpp`. -/
def canon25314 (st : RawState25314) : RawState25314 :=
  forceState25314 st fun st' =>
    let m := st'.m
    forceList25 forceNat25 (canonMd1Loop25314 (m + 1) m st'.md2 st'.md1) fun md1_star =>
      let md2_star := (List.range (m + 1)).map fun d =>
        if Nat.ble 1 d && Nat.ble (d + 1) m then
          advMd2Loop25314 d m md1_star d (st'.md2.getD d INF25314)
        else st'.md2.getD d INF25314
      { m := m, r1 := st'.r1, md2 := md2_star, md1 := md1_star }

@[simp] theorem canon25314_m (st : RawState25314) : (canon25314 st).m = st.m := by
  unfold canon25314
  rw [forceState25314_eq, forceList25_eq forceNat25 forceNat25_eq]

/-- Result of a single `IE_K^CANON(25314)` transition: applies `canon25314` to any open successor. -/
def canonStep25314 (K : Nat) (st : RawState25314) (mv : Move25314) :
    Option (Option RawState25314) :=
  match rawStep25314 K st mv with
  | none => none
  | some none => some none
  | some (some nxt) => some (some (canon25314 nxt))

/-- Execute a full move sequence `moves` in `IE_K^CANON(25314)` from `st`. -/
def canonAcceptsFrom25314 (K : Nat) : RawState25314 → List Move25314 → Bool
  | _, [] => false
  | st, [mv] => canonStep25314 K st mv == some none
  | st, mv :: mv2 :: rest =>
    match canonStep25314 K st mv with
    | some (some st') => canonAcceptsFrom25314 K st' (mv2 :: rest)
    | _ => false

/-- Execute a move prefix `pref` in `IE_K^CANON(25314)` starting from `st`. -/
def canonRunPrefix25314 (K : Nat) : RawState25314 → List Move25314 → Option RawState25314
  | st, [] => some st
  | st, mv :: rest =>
    match canonStep25314 K st mv with
    | some (some st') => canonRunPrefix25314 K st' rest
    | _ => none

/-! ### 2. Disjunctive Simulation Preorder `SimPreorder25314` & Helper Lemmas -/

/-- Disjunctive simulation preorder `st ≼_{25314} st'` (Theorem 4.2, Part 1):
`st` (`CANON`, more constrained) simulates inside `st'` (`RAW`, less constrained). -/
def SimPreorder25314 (st st' : RawState25314) : Prop :=
  st.m = st'.m ∧
  (∀ d ≤ st.m, st'.r1.getD d false = true → st.r1.getD d false = true) ∧
  (∀ a < st.m, st.md1.getD a INF25314 ≤ st'.md1.getD a INF25314) ∧
  (∀ d, 1 ≤ d → d < st.m → ∀ c < d,
    st'.md2.getD d INF25314 ≤ c →
    (st.md2.getD d INF25314 ≤ c ∨ st.md1.getD c INF25314 ≤ d))

theorem SimPreorder25314_refl (st : RawState25314) : SimPreorder25314 st st :=
  ⟨rfl, fun _ _ h => h, fun _ _ => Nat.le_refl _, fun _ _ _ _ _ h => Or.inl h⟩

theorem SimPreorder25314_trans {s1 s2 s3 : RawState25314}
    (h12 : SimPreorder25314 s1 s2) (h23 : SimPreorder25314 s2 s3) :
    SimPreorder25314 s1 s3 := by
  obtain ⟨hm12, hr12, hmd1_12, hmd2_12⟩ := h12
  obtain ⟨hm23, hr23, hmd1_23, hmd2_23⟩ := h23
  refine ⟨hm12.trans hm23, ?_, ?_, ?_⟩
  · intro d hd h3
    exact hr12 d hd (hr23 d (hm12 ▸ hd) h3)
  · intro a ha
    exact Nat.le_trans (hmd1_12 a ha) (hmd1_23 a (hm12 ▸ ha))
  · intro d hd1 hdm c hcd hc3
    rcases hmd2_23 d hd1 (hm12 ▸ hdm) c hcd hc3 with hc2 | hblk2
    · exact hmd2_12 d hd1 hdm c hcd hc2
    · have h1 := hmd1_12 c (by omega)
      exact Or.inr (Nat.le_trans h1 hblk2)

private theorem getD_map_range_c25 {α : Type} (n : Nat) (f : Nat → α) (i : Nat) (d : α)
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

private theorem getD_set_eq_c25 {α : Type} :
    ∀ (l : List α) (i : Nat) (v d : α), i < l.length → (l.set i v).getD i d = v
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, v, _, _ => rfl
  | _ :: xs, i + 1, v, d, h => getD_set_eq_c25 xs i v d (by simp at h; omega)

private theorem getD_set_ne_c25 {α : Type} :
    ∀ (l : List α) (i j : Nat) (v d : α), i ≠ j → (l.set i v).getD j d = l.getD j d
  | [], _, _, _, _, _ => rfl
  | _ :: _, 0, 0, _, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _, _ => rfl
  | _ :: xs, i + 1, j + 1, v, d, h => getD_set_ne_c25 xs i j v d (by omega)

private theorem getD_replicate_c25 {α : Type} :
    ∀ (n j : Nat) (v d : α), j < n → (List.replicate n v).getD j d = v
  | 0, _, _, _, h => by omega
  | _ + 1, 0, _, _, _ => rfl
  | n + 1, j + 1, v, d, h => getD_replicate_c25 n j v d (by omega)

private theorem listMinWith_le_init (init : Nat) :
    ∀ (l : List Nat), listMinWith init l ≤ init
  | [] => Nat.le_refl init
  | x :: xs => Nat.le_trans (Nat.min_le_right x _) (listMinWith_le_init init xs)

private theorem listMinWith_mem_or_init (init : Nat) :
    ∀ (l : List Nat), listMinWith init l = init ∨ listMinWith init l ∈ l
  | [] => Or.inl rfl
  | x :: xs => by
    dsimp only [listMinWith]
    have hmin : x.min (listMinWith init xs) = x ∨ x.min (listMinWith init xs) = listMinWith init xs := by
      unfold Nat.min; omega
    rcases hmin with heq | heq
    · rw [heq]; exact Or.inr List.mem_cons_self
    · rw [heq]
      rcases listMinWith_mem_or_init init xs with hi | hm
      · exact Or.inl hi
      · exact Or.inr (List.mem_cons_of_mem x hm)

/-! ### 3. Well-Formedness and `SimPreorder25314 (canon25314 st) st` -/

theorem initRawState25314_wf : WellFormed25314 initRawState25314 := by
  refine ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro d h1 h2; simp [initRawState25314] at h2; omega
  · intro a ha
    have ha0 : a = 0 := by simp [initRawState25314] at ha; omega
    subst ha0; exact Or.inr rfl

private theorem canonMd1Pass25314_spec {m : Nat} {md2 md1 : List Nat}
    (_hmd1_len : md1.length = m)
    (hmd1_wf : ∀ a < m, (a < md1.getD a INF25314 ∧ md1.getD a INF25314 < m) ∨
      md1.getD a INF25314 = INF25314) :
    let out := canonMd1Pass25314 m md2 md1
    out.length = m ∧
    (∀ a < m, out.getD a INF25314 ≤ md1.getD a INF25314) ∧
    (∀ a < m, (a < out.getD a INF25314 ∧ out.getD a INF25314 < m) ∨
      out.getD a INF25314 = INF25314) := by
  intro out
  refine ⟨by simp [out, canonMd1Pass25314], ?_, ?_⟩
  · intro a ha
    dsimp only [out, canonMd1Pass25314]
    rw [getD_map_range_c25 m _ a INF25314 ha]
    exact listMinWith_le_init _ _
  · intro a ha
    dsimp only [out, canonMd1Pass25314]
    rw [getD_map_range_c25 m _ a INF25314 ha]
    rcases listMinWith_mem_or_init (md1.getD a INF25314) _ with heq | hmem
    · rw [heq]; exact hmd1_wf a ha
    · rw [List.mem_map] at hmem
      obtain ⟨b, hb_mem, hval⟩ := hmem
      have hab : a + 1 ≤ b ∧ b < m := by
        rw [List.mem_range'] at hb_mem
        obtain ⟨k, hk_lt, rfl⟩ := hb_mem
        omega
      split at hval
      · next hcond =>
        have hd_inf : md1.getD b INF25314 < INF25314 := by
          have h1 := Nat.ble_eq.mp ((Bool.and_eq_true _ _).mp hcond).1
          omega
        rcases hmd1_wf b hab.2 with ⟨hbd, hdm⟩ | heq_inf
        · rw [← hval]
          exact Or.inl ⟨by omega, hdm⟩
        · omega
      · rw [← hval]; exact Or.inr rfl

private theorem canonMd1Loop25314_spec :
    ∀ (fuel m : Nat) (md2 md1 : List Nat),
      md1.length = m →
      (∀ a < m, (a < md1.getD a INF25314 ∧ md1.getD a INF25314 < m) ∨
        md1.getD a INF25314 = INF25314) →
      let out := canonMd1Loop25314 fuel m md2 md1
      out.length = m ∧
      (∀ a < m, out.getD a INF25314 ≤ md1.getD a INF25314) ∧
      (∀ a < m, (a < out.getD a INF25314 ∧ out.getD a INF25314 < m) ∨
        out.getD a INF25314 = INF25314)
  | 0, _, _, md1, hlen, hwf => ⟨hlen, fun _ _ => Nat.le_refl _, hwf⟩
  | fuel + 1, m, md2, md1, hlen, hwf => by
    unfold canonMd1Loop25314
    rw [forceList25_eq forceNat25 forceNat25_eq]
    split
    · exact ⟨hlen, fun _ _ => Nat.le_refl _, hwf⟩
    · obtain ⟨hlen1, hle1, hwf1⟩ := canonMd1Pass25314_spec hlen hwf (md2 := md2)
      obtain ⟨hlen2, hle2, hwf2⟩ := canonMd1Loop25314_spec fuel m md2
        (canonMd1Pass25314 m md2 md1) hlen1 hwf1
      exact ⟨hlen2, fun a ha => Nat.le_trans (hle2 a ha) (hle1 a ha), hwf2⟩

private theorem advMd2Loop25314_spec :
    ∀ (fuel m : Nat) (md1 : List Nat) (d c : Nat),
      d < m →
      (advMd2Loop25314 fuel m md1 d c < d ∨ advMd2Loop25314 fuel m md1 d c = INF25314) ∧
      (∀ c' < d, c ≤ c' →
        advMd2Loop25314 fuel m md1 d c ≤ c' ∨ md1.getD c' INF25314 ≤ d)
  | 0, _, _, d, c, _ => by
    unfold advMd2Loop25314
    refine ⟨?_, ?_⟩
    · split
      · next h => have := Nat.ble_eq.mp h; omega
      · exact Or.inr rfl
    · intro c' hc'_lt hcc'
      have hcd : Nat.ble (c + 1) d = true := Nat.ble_eq.mpr (by omega)
      rw [ite_eq_left_iff.mpr (fun hn => absurd hcd hn)]
      exact Or.inl hcc'
  | fuel + 1, m, md1, d, c, hdm => by
    unfold advMd2Loop25314
    by_cases hstep : (Nat.ble (c + 1) d && Nat.ble (c + 1) m && Nat.ble (md1.getD c INF25314) d) = true
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hstep hn)]
      have h12 := (Bool.and_eq_true _ _).mp hstep
      have hblk : md1.getD c INF25314 ≤ d := Nat.ble_eq.mp h12.2
      obtain ⟨hwf_sub, hdisj_sub⟩ := advMd2Loop25314_spec fuel m md1 d (c + 1) hdm
      refine ⟨hwf_sub, ?_⟩
      intro c' hc'_lt hcc'
      by_cases heq : c' = c
      · subst heq; exact Or.inr hblk
      · exact hdisj_sub c' hc'_lt (by omega)
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hstep)]
      refine ⟨?_, ?_⟩
      · split
        · next h => have := Nat.ble_eq.mp h; omega
        · exact Or.inr rfl
      · intro c' hc'_lt hcc'
        have hcd : Nat.ble (c + 1) d = true := Nat.ble_eq.mpr (by omega)
        rw [ite_eq_left_iff.mpr (fun hn => absurd hcd hn)]
        exact Or.inl hcc'

theorem canon25314_wf_and_le {st : RawState25314} (hwf : WellFormed25314 st) :
    WellFormed25314 (canon25314 st) ∧ SimPreorder25314 (canon25314 st) st := by
  obtain ⟨hm1, hminf, hr1_len, hmd2_len, hmd1_len, hmd2_0, hmd2_m, hmd2_wf, hmd1_wf⟩ := hwf
  obtain ⟨hmd1s_len, hmd1s_le, hmd1s_wf⟩ :=
    canonMd1Loop25314_spec (st.m + 1) st.m st.md2 st.md1 hmd1_len hmd1_wf
  have hcanon_eq : canon25314 st =
      let m := st.m
      let md1_star := canonMd1Loop25314 (m + 1) m st.md2 st.md1
      let md2_star := (List.range (m + 1)).map fun d =>
        if Nat.ble 1 d && Nat.ble (d + 1) m then
          advMd2Loop25314 d m md1_star d (st.md2.getD d INF25314)
        else st.md2.getD d INF25314
      { m := m, r1 := st.r1, md2 := md2_star, md1 := md1_star } := by
    unfold canon25314
    rw [forceState25314_eq, forceList25_eq forceNat25 forceNat25_eq]
  refine ⟨⟨by rw [canon25314_m]; exact hm1, by rw [canon25314_m]; exact hminf,
    by rw [hcanon_eq]; simpa using hr1_len,
    by rw [hcanon_eq]; simp,
    by rw [hcanon_eq]; exact hmd1s_len, ?_, ?_, ?_,
    fun a ha => by rw [canon25314_m] at ha; rw [hcanon_eq]; exact hmd1s_wf a ha⟩,
    ⟨canon25314_m st, fun d hd h => by rw [hcanon_eq]; exact h,
     fun a ha => by rw [canon25314_m] at ha; rw [hcanon_eq]; exact hmd1s_le a ha, ?_⟩⟩
  · rw [hcanon_eq]; dsimp only
    rw [getD_map_range_c25 (st.m + 1) _ 0 INF25314 (by omega)]
    simpa using hmd2_0
  · rw [canon25314_m, hcanon_eq]; dsimp only
    rw [getD_map_range_c25 (st.m + 1) _ st.m INF25314 (by omega)]
    have hnot : (Nat.ble 1 st.m && Nat.ble (st.m + 1) st.m) = false := by
      have h2 : Nat.ble (st.m + 1) st.m = false :=
        Bool.eq_false_iff.mpr fun h => by have := Nat.ble_eq.mp h; omega
      rw [h2]; simp
    rw [hnot]; simpa using hmd2_m
  · intro d hd1 hdm
    rw [canon25314_m] at hdm
    rw [hcanon_eq]; dsimp only
    rw [getD_map_range_c25 (st.m + 1) _ d INF25314 (by omega)]
    have htrue : (Nat.ble 1 d && Nat.ble (d + 1) st.m) = true :=
      Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr hd1, Nat.ble_eq.mpr hdm⟩
    simp only [htrue, ↓reduceIte]
    exact (advMd2Loop25314_spec d st.m _ d _ hdm).1
  · intro d hd1 hdm c hcd hle
    rw [canon25314_m] at hdm
    rw [hcanon_eq]; dsimp only
    rw [getD_map_range_c25 (st.m + 1) _ d INF25314 (by omega)]
    have htrue : (Nat.ble 1 d && Nat.ble (d + 1) st.m) = true :=
      Bool.and_eq_true_iff.mpr ⟨Nat.ble_eq.mpr hd1, Nat.ble_eq.mpr hdm⟩
    simp only [htrue, ↓reduceIte]
    exact (advMd2Loop25314_spec d st.m _ d _ hdm).2 c hcd hle

theorem canon25314_wf {st : RawState25314} (hwf : WellFormed25314 st) :
    WellFormed25314 (canon25314 st) :=
  (canon25314_wf_and_le hwf).1

theorem canon25314_le {st : RawState25314} (hwf : WellFormed25314 st) :
    SimPreorder25314 (canon25314 st) st :=
  (canon25314_wf_and_le hwf).2

/-! ### 4. Forward & Backward `foldl`/`chminList` Characterization of `buildRawNext25314` -/

private theorem chminList_length_c25 (l : List Nat) (idx val : Nat) :
    (chminList l idx val).length = l.length := by
  simp [chminList]

private theorem chminList_getD_le_orig_c25 (l : List Nat) (idx val j : Nat) :
    (chminList l idx val).getD j INF25314 ≤ l.getD j INF25314 := by
  unfold chminList
  by_cases h : idx = j
  · subst h
    by_cases hlt : idx < l.length
    · rw [getD_set_eq_c25 l idx _ INF25314 hlt]
      unfold Nat.min; omega
    · have hout : ∀ {α : Type} (u : List α) (k : Nat) (d : α), u.length ≤ k → u.getD k d = d := by
        intro _ u; induction u with
        | nil => intros; rfl
        | cons _ as ih => intro k d hk; cases k with
          | zero => simp at hk
          | succ k' => exact ih k' d (by simp at hk; omega)
      rw [hout (l.set idx _) idx INF25314 (by simp; omega), hout l idx INF25314 (by omega)]
      exact Nat.le_refl _
  · rw [getD_set_ne_c25 l idx j _ INF25314 h]
    exact Nat.le_refl _

private theorem chminList_getD_le_val_c25 {l : List Nat} {idx val : Nat} (hlt : idx < l.length) :
    (chminList l idx val).getD idx INF25314 ≤ val := by
  unfold chminList
  rw [getD_set_eq_c25 l idx _ INF25314 hlt]
  exact Nat.min_le_right _ _

private theorem chminList_lt_orig_imp {l : List Nat} {idx val j : Nat}
    (hlt : (chminList l idx val).getD j INF25314 < l.getD j INF25314) :
    idx = j ∧ (chminList l idx val).getD j INF25314 = val := by
  by_cases h : idx = j
  · subst h
    refine ⟨rfl, ?_⟩
    unfold chminList at hlt ⊢
    by_cases hlen : idx < l.length
    · rw [getD_set_eq_c25 l idx _ INF25314 hlen] at hlt ⊢
      unfold Nat.min at hlt ⊢
      omega
    · have hout : ∀ (u : List Nat) (k : Nat), u.length ≤ k → u.getD k INF25314 = INF25314 := by
        intro u; induction u with
        | nil => intros; rfl
        | cons _ as ih => intro k hk; cases k with
          | zero => simp at hk
          | succ k' => exact ih k' (by simp at hk; omega)
      rw [hout (l.set idx _) idx (by simp; omega), hout l idx (by omega)] at hlt
      omega
  · unfold chminList at hlt
    rw [getD_set_ne_c25 l idx j _ INF25314 h] at hlt
    omega

/-- Generic `foldl` witness lemma on non-increasing `List Nat` updates:
at any index `j`, the final value either equals `init[j]` or equals `(step acc x)[j] < acc[j]`
for some `x ∈ xs`. -/
private theorem foldl_nat_witness {α : Type} (xs : List α) (step : List Nat → α → List Nat)
    (N j : Nat)
    (hlen : ∀ acc x, acc.length = N → (step acc x).length = N)
    (hdec : ∀ acc x, acc.length = N → (step acc x).getD j INF25314 ≤ acc.getD j INF25314) :
    ∀ init, init.length = N →
      (xs.foldl step init).length = N ∧
      (xs.foldl step init).getD j INF25314 ≤ init.getD j INF25314 ∧
      (∀ x ∈ xs, ∀ B,
        (∀ acc, acc.length = N → (step acc x).getD j INF25314 ≤ B) →
        (xs.foldl step init).getD j INF25314 ≤ B) ∧
      ((xs.foldl step init).getD j INF25314 = init.getD j INF25314 ∨
       ∃ acc x, x ∈ xs ∧ acc.length = N ∧
         (xs.foldl step init).getD j INF25314 = (step acc x).getD j INF25314 ∧
         (step acc x).getD j INF25314 < acc.getD j INF25314) := by
  induction xs with
  | nil =>
    intro init hi
    exact ⟨hi, Nat.le_refl _, (fun _ hm => nomatch hm), Or.inl rfl⟩
  | cons x xs' ih =>
    intro init hi
    have h1 := hlen init x hi
    have hd1 := hdec init x hi
    obtain ⟨hl_f, hle_f, hub_f, hw_f⟩ := ih (step init x) h1
    refine ⟨hl_f, Nat.le_trans hle_f hd1, ?_, ?_⟩
    · intro y hy B hB
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact Nat.le_trans hle_f (hB init hi)
      · exact hub_f y hy' B hB
    · rcases hw_f with heq_s | ⟨acc, y, hy, hacc_len, heq_y, hlt_y⟩
      · by_cases heq_i : (step init x).getD j INF25314 = init.getD j INF25314
        · exact Or.inl (heq_s.trans heq_i)
        · exact Or.inr ⟨init, x, List.mem_cons_self, hi, heq_s, by omega⟩
      · exact Or.inr ⟨acc, y, List.mem_cons_of_mem x hy, hacc_len, heq_y, hlt_y⟩

private theorem nextSlotCount_spec_c25 {m m_new : Nat} {op : Op}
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

/-- Exact Galois connection (`mapDiv25314 op s d ≤ k ↔ d ≤ slotSrc25314 op s k`). -/
private theorem mapDiv_le_iff_le_slotSrc_c25 {op : Op} {s m m_new d k : Nat}
    (hsm : s < m) (hnext : nextSlotCount m op = some m_new)
    (hd : d ≤ m) (hk : k < m_new) :
    mapDiv25314 op s d ≤ k ↔ d ≤ slotSrc25314 op s k := by
  rcases nextSlotCount_spec_c25 hnext with
    ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [mapDiv25314, slotSrc25314] <;>
    repeat (first | split | omega)

private theorem mapDiv_mono_c25 {op : Op} {s d1 d2 : Nat} (hle : d1 ≤ d2) :
    mapDiv25314 op s d1 ≤ mapDiv25314 op s d2 := by
  cases op <;> simp only [mapDiv25314] <;> repeat (first | split | omega)

private theorem mapDiv_le_m_new_c25 {op : Op} {s m m_new d : Nat}
    (hsm : s < m) (hnext : nextSlotCount m op = some m_new) (hd : d ≤ m) :
    mapDiv25314 op s d ≤ m_new := by
  rcases nextSlotCount_spec_c25 hnext with
    ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [mapDiv25314] <;>
    repeat (first | split | omega)

private theorem slotSrc_lt_m_c25 {op : Op} {s m m_new na : Nat}
    (hsm : s < m) (hnext : nextSlotCount m op = some m_new) (hna : na < m_new) :
    slotSrc25314 op s na < m := by
  rcases nextSlotCount_spec_c25 hnext with
    ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [slotSrc25314] <;>
    repeat (first | split | omega)

private theorem lt_newDv_imp_slotSrc_eq {op : Op} {s na : Nat} (hlt : na < newDv25314 op s) :
    na ≤ s ∧ slotSrc25314 op s na = na := by
  constructor
  · cases op <;> simp only [newDv25314] at hlt <;> omega
  · cases op <;> simp only [newDv25314, slotSrc25314] at hlt ⊢ <;>
      repeat (first | split | omega)

private theorem propR1Md2_full_spec (op : Op) (s m_new : Nat) (st : RawState25314)
    (hmap_le : ∀ d ≤ st.m, mapDiv25314 op s d ≤ m_new) :
    let res := propR1Md2 op s m_new st
    res.1.length = m_new + 1 ∧
    res.2.length = m_new + 1 ∧
    (∀ nd ≤ m_new,
      res.1.getD nd false = true ↔
        ∃ d ≤ st.m, mapDiv25314 op s d = nd ∧ st.r1.getD d false = true) ∧
    (∀ nd ≤ m_new, ∀ d ≤ st.m,
      mapDiv25314 op s d = nd →
      st.md2.getD d INF25314 < INF25314 →
      mapDiv25314 op s (st.md2.getD d INF25314) < nd →
      res.2.getD nd INF25314 ≤ mapDiv25314 op s (st.md2.getD d INF25314)) ∧
    (∀ nd ≤ m_new, res.2.getD nd INF25314 < INF25314 →
      ∃ d ≤ st.m,
        mapDiv25314 op s d = nd ∧
        st.md2.getD d INF25314 < INF25314 ∧
        mapDiv25314 op s (st.md2.getD d INF25314) < nd ∧
        res.2.getD nd INF25314 = mapDiv25314 op s (st.md2.getD d INF25314)) := by
  let step1 (r1 : List Bool) (d : Nat) : List Bool :=
    if st.r1.getD d false then r1.set (mapDiv25314 op s d) true else r1
  let step2 (md2 : List Nat) (d : Nat) : List Nat :=
    let nd := mapDiv25314 op s d
    let od2 := st.md2.getD d INF25314
    if od2 < INF25314 then
      let nd2 := mapDiv25314 op s od2
      if nd2 < nd then chminList md2 nd nd2 else md2
    else md2
  have hsplit : ∀ (ds : List Nat) (a1 : List Bool) (a2 : List Nat),
      ds.foldl (fun (acc : List Bool × List Nat) d => (step1 acc.1 d, step2 acc.2 d)) (a1, a2) =
      (ds.foldl step1 a1, ds.foldl step2 a2) := by
    intro ds; induction ds with
    | nil => intros; rfl
    | cons d ds' ih => intros a1 a2; exact ih (step1 a1 d) (step2 a2 d)
  intro res
  have hres_eq : res = ((List.range (st.m + 1)).foldl step1 (List.replicate (m_new + 1) false),
      (List.range (st.m + 1)).foldl step2 (List.replicate (m_new + 1) INF25314)) :=
    hsplit _ _ _
  have hr1_aux : ∀ (ds : List Nat) (init : List Bool),
      (∀ d ∈ ds, d ≤ st.m) →
      init.length = m_new + 1 →
      (ds.foldl step1 init).length = m_new + 1 ∧
      ∀ nd ≤ m_new,
        (ds.foldl step1 init).getD nd false = true ↔
          (init.getD nd false = true ∨
           ∃ d ∈ ds, mapDiv25314 op s d = nd ∧ st.r1.getD d false = true) := by
    intro ds; induction ds with
    | nil =>
      intro init _ hlen
      refine ⟨hlen, fun nd _ => ?_⟩
      simp
    | cons d ds' ih =>
      intro init hds hlen
      have hd_le := hds d List.mem_cons_self
      have hmap_d := hmap_le d hd_le
      have hlen1 : (step1 init d).length = m_new + 1 := by
        dsimp only [step1]; split <;> simp [hlen]
      obtain ⟨hl_f, hiff_f⟩ := ih (step1 init d)
        (fun z hz => hds z (List.mem_cons_of_mem d hz)) hlen1
      refine ⟨hl_f, fun nd hnd => ?_⟩
      have hstep_iff : (step1 init d).getD nd false = true ↔
          (init.getD nd false = true ∨ (mapDiv25314 op s d = nd ∧ st.r1.getD d false = true)) := by
        dsimp only [step1]
        by_cases hrd : st.r1.getD d false = true
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hrd hn)]
          by_cases heq : mapDiv25314 op s d = nd
          · subst heq
            rw [getD_set_eq_c25 init _ true false (by omega)]
            exact ⟨fun _ => Or.inr ⟨rfl, hrd⟩, fun _ => rfl⟩
          · rw [getD_set_ne_c25 init _ nd true false heq]
            exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h2 => absurd h2.1 heq)⟩
        · have hrd_f : st.r1.getD d false = false := Bool.eq_false_iff.mpr hrd
          rw [hrd_f]
          simp only [Bool.false_eq_true, ↓reduceIte, and_false, or_false]
      exact (hiff_f nd hnd).trans ⟨fun h => by
        rcases h with h1 | ⟨x, hx, hmx, hrx⟩
        · rcases hstep_iff.mp h1 with hi | ⟨hmap, hrd⟩
          · exact Or.inl hi
          · exact Or.inr ⟨d, List.mem_cons_self, hmap, hrd⟩
        · exact Or.inr ⟨x, List.mem_cons_of_mem d hx, hmx, hrx⟩,
      fun h => by
        rcases h with hi | ⟨x, hx, hmx, hrx⟩
        · exact Or.inl (hstep_iff.mpr (Or.inl hi))
        · rw [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact Or.inl (hstep_iff.mpr (Or.inr ⟨hmx, hrx⟩))
          · exact Or.inr ⟨x, hx', hmx, hrx⟩⟩
  obtain ⟨hr1_len, hr1_iff⟩ := hr1_aux (List.range (st.m + 1))
    (List.replicate (m_new + 1) false)
    (fun d hd => by rw [List.mem_range] at hd; omega) (by simp)
  have hstep2_len : ∀ acc d, acc.length = m_new + 1 → (step2 acc d).length = m_new + 1 := by
    intro acc d hlen; dsimp only [step2]
    split
    · split <;> simp [chminList_length_c25, hlen]
    · exact hlen
  have hstep2_dec : ∀ j acc d, acc.length = m_new + 1 →
      (step2 acc d).getD j INF25314 ≤ acc.getD j INF25314 := by
    intro j acc d _; dsimp only [step2]
    split
    · split
      · exact chminList_getD_le_orig_c25 acc _ _ j
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  obtain ⟨hmd2_len, _, _, _⟩ := foldl_nat_witness (List.range (st.m + 1)) step2 (m_new + 1) 0
    hstep2_len (hstep2_dec 0) (List.replicate (m_new + 1) INF25314) (by simp)
  rw [hres_eq]
  refine ⟨hr1_len, hmd2_len, ?_, ?_, ?_⟩
  · intro nd hnd
    rw [hr1_iff nd hnd, getD_replicate_c25 (m_new + 1) nd false false (by omega)]
    simp only [Bool.false_eq_true, false_or, List.mem_range]
    exact ⟨fun ⟨d, hd, h1, h2⟩ => ⟨d, by omega, h1, h2⟩,
           fun ⟨d, hd, h1, h2⟩ => ⟨d, by omega, h1, h2⟩⟩
  · intro nd hnd d hd hmap_eq hod2_lt hnd2_lt
    obtain ⟨_, _, hub, _⟩ := foldl_nat_witness (List.range (st.m + 1)) step2 (m_new + 1) nd
      hstep2_len (hstep2_dec nd) (List.replicate (m_new + 1) INF25314) (by simp)
    refine hub d (List.mem_range.mpr (by omega)) (mapDiv25314 op s (st.md2.getD d INF25314)) ?_
    intro acc hacc_len
    dsimp only [step2]
    rw [hmap_eq, ite_eq_left_iff.mpr (fun hn => absurd hod2_lt hn),
        ite_eq_left_iff.mpr (fun hn => absurd hnd2_lt hn)]
    exact chminList_getD_le_val_c25 (by omega)
  · intro nd hnd hlt_inf
    dsimp only at hlt_inf
    obtain ⟨_, _, _, hw⟩ := foldl_nat_witness (List.range (st.m + 1)) step2 (m_new + 1) nd
      hstep2_len (hstep2_dec nd) (List.replicate (m_new + 1) INF25314) (by simp)
    rcases hw with heq_init | ⟨acc, d, hd_mem, _, heq_step, hlt_step⟩
    · rw [getD_replicate_c25 (m_new + 1) nd INF25314 INF25314 (by omega)] at heq_init
      rw [heq_init] at hlt_inf; omega
    · rw [List.mem_range] at hd_mem
      dsimp only [step2] at heq_step hlt_step
      split at hlt_step
      · next hod2_lt =>
        rw [ite_eq_left_iff.mpr (fun hn => absurd hod2_lt hn)] at heq_step
        split at hlt_step
        · next hnd2_lt =>
          rw [ite_eq_left_iff.mpr (fun hn => absurd hnd2_lt hn)] at heq_step
          obtain ⟨hmap_eq, hval_eq⟩ := chminList_lt_orig_imp hlt_step
          subst hmap_eq
          exact ⟨d, by omega, rfl, hod2_lt, hnd2_lt, heq_step.trans hval_eq⟩
        · omega
      · omega

private theorem propMd1_full_spec (op : Op) (s m_new : Nat) (st : RawState25314) :
    let res := propMd1 op s m_new st
    res.length = m_new ∧
    (∀ na < m_new,
      let oa := slotSrc25314 op s na
      let od1 := st.md1.getD oa INF25314
      od1 < INF25314 → na < mapDiv25314 op s od1 →
      res.getD na INF25314 ≤ mapDiv25314 op s od1) ∧
    (∀ na < m_new, res.getD na INF25314 < INF25314 →
      let oa := slotSrc25314 op s na
      let od1 := st.md1.getD oa INF25314
      od1 < INF25314 ∧ na < mapDiv25314 op s od1 ∧
      res.getD na INF25314 = mapDiv25314 op s od1) := by
  let step (acc : List Nat) (na : Nat) : List Nat :=
    let oa := slotSrc25314 op s na
    let od1 := st.md1.getD oa INF25314
    if od1 < INF25314 then
      let nd1 := mapDiv25314 op s od1
      if na < nd1 then chminList acc na nd1 else acc
    else acc
  have hstep_len : ∀ acc na, acc.length = m_new → (step acc na).length = m_new := by
    intro acc na hlen; dsimp only [step]
    split
    · split <;> simp [chminList_length_c25, hlen]
    · exact hlen
  have hstep_dec : ∀ j acc na, acc.length = m_new →
      (step acc na).getD j INF25314 ≤ acc.getD j INF25314 := by
    intro j acc na _; dsimp only [step]
    split
    · split
      · exact chminList_getD_le_orig_c25 acc _ _ j
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  intro res
  dsimp only [res, propMd1]
  obtain ⟨hlen, _, _, _⟩ := foldl_nat_witness (List.range m_new) step m_new 0
    hstep_len (hstep_dec 0) (List.replicate m_new INF25314) (by simp)
  refine ⟨hlen, ?_, ?_⟩
  · intro na hna hod1_lt hna_lt
    obtain ⟨_, _, hub, _⟩ := foldl_nat_witness (List.range m_new) step m_new na
      hstep_len (hstep_dec na) (List.replicate m_new INF25314) (by simp)
    refine hub na (List.mem_range.mpr hna) (mapDiv25314 op s (st.md1.getD (slotSrc25314 op s na) INF25314)) ?_
    intro acc hacc_len
    dsimp only [step]
    rw [ite_eq_left_iff.mpr (fun hn => absurd hod1_lt hn),
        ite_eq_left_iff.mpr (fun hn => absurd hna_lt hn)]
    exact chminList_getD_le_val_c25 (by omega)
  · intro na hna hlt_inf
    obtain ⟨_, _, _, hw⟩ := foldl_nat_witness (List.range m_new) step m_new na
      hstep_len (hstep_dec na) (List.replicate m_new INF25314) (by simp)
    rcases hw with heq_init | ⟨acc, idx, _, _, heq_step, hlt_step⟩
    · rw [getD_replicate_c25 m_new na INF25314 INF25314 hna] at heq_init
      rw [heq_init] at hlt_inf; omega
    · dsimp only [step] at heq_step hlt_step
      split at hlt_step
      · next hod1_lt =>
        rw [ite_eq_left_iff.mpr (fun hn => absurd hod1_lt hn)] at heq_step
        split at hlt_step
        · next hidx_lt =>
          rw [ite_eq_left_iff.mpr (fun hn => absurd hidx_lt hn)] at heq_step
          obtain ⟨hidx_eq, hval_eq⟩ := chminList_lt_orig_imp hlt_step
          subst hidx_eq
          exact ⟨hod1_lt, hidx_lt, heq_step.trans hval_eq⟩
        · omega
      · omega

private theorem range_chmin_spec (start cnt val : Nat) (N j : Nat)
    (hbound : start + cnt ≤ N) :
    let fn := fun (acc : List Nat) =>
      (List.range' start cnt).foldl (fun a na => chminList a na val) acc
    ∀ acc, acc.length = N →
      (fn acc).length = N ∧
      (fn acc).getD j INF25314 ≤ acc.getD j INF25314 ∧
      (start ≤ j → j < start + cnt → (fn acc).getD j INF25314 ≤ val) ∧
      ((fn acc).getD j INF25314 < acc.getD j INF25314 →
        start ≤ j ∧ j < start + cnt ∧ (fn acc).getD j INF25314 = val) := by
  let step (a : List Nat) (na : Nat) : List Nat := chminList a na val
  have hlen : ∀ a na, a.length = N → (step a na).length = N :=
    fun a na h => by simp [step, chminList_length_c25, h]
  have hdec : ∀ a na, a.length = N → (step a na).getD j INF25314 ≤ a.getD j INF25314 :=
    fun a na _ => chminList_getD_le_orig_c25 a na val j
  intro fn acc hacc
  dsimp only [fn]
  obtain ⟨hl, hle, hub, hw⟩ := foldl_nat_witness (List.range' start cnt) step N j hlen hdec acc hacc
  refine ⟨hl, hle, ?_, ?_⟩
  · intro hs1 hs2
    have hmem : j ∈ List.range' start cnt :=
      List.mem_range'.mpr ⟨j - start, by omega, by omega⟩
    exact hub j hmem val (fun a ha => chminList_getD_le_val_c25 (by omega))
  · intro hlt
    rcases hw with heq | ⟨a, na, hmem, _, heq_s, hlt_s⟩
    · rw [heq] at hlt; omega
    · obtain ⟨hna_eq, hval_eq⟩ := chminList_lt_orig_imp hlt_s
      subst hna_eq
      rw [List.mem_range'] at hmem
      obtain ⟨k, hk_lt, rfl⟩ := hmem
      exact ⟨by omega, by omega, heq_s.trans hval_eq⟩

private theorem updateNew25314_full_spec (op : Op) (s m_new : Nat) (st : RawState25314)
    (md2_p md1_p : List Nat)
    (hmd2_len : md2_p.length = m_new + 1)
    (hmd1_len : md1_p.length = m_new)
    (hdv_le : newDv25314 op s ≤ m_new)
    (hmap_le : ∀ d ≤ st.m, mapDiv25314 op s d ≤ m_new) :
    let res := updateNew25314 op s st md2_p md1_p
    let dv := newDv25314 op s
    res.1.length = m_new + 1 ∧
    res.2.length = m_new ∧
    (∀ nd ≤ m_new, res.1.getD nd INF25314 ≤ md2_p.getD nd INF25314) ∧
    (∀ na < m_new, res.2.getD na INF25314 ≤ md1_p.getD na INF25314) ∧
    (∀ od1, s + 1 ≤ od1 → od1 ≤ st.m →
      st.r1.getD od1 false = true → dv < mapDiv25314 op s od1 →
      res.1.getD (mapDiv25314 op s od1) INF25314 ≤ dv) ∧
    (∀ od1, s + 1 ≤ od1 → od1 ≤ st.m →
      st.md2.getD od1 INF25314 < INF25314 →
      ∀ na, mapDiv25314 op s (st.md2.getD od1 INF25314) ≤ na → na < dv →
        res.2.getD na INF25314 ≤ mapDiv25314 op s od1) ∧
    (∀ nd ≤ m_new, res.1.getD nd INF25314 < md2_p.getD nd INF25314 →
      ∃ od1, s + 1 ≤ od1 ∧ od1 ≤ st.m ∧
        mapDiv25314 op s od1 = nd ∧
        st.r1.getD od1 false = true ∧ dv < nd ∧
        res.1.getD nd INF25314 = dv) ∧
    (∀ na < m_new, res.2.getD na INF25314 < md1_p.getD na INF25314 →
      ∃ od1, s + 1 ≤ od1 ∧ od1 ≤ st.m ∧
        st.md2.getD od1 INF25314 < INF25314 ∧
        mapDiv25314 op s (st.md2.getD od1 INF25314) ≤ na ∧ na < dv ∧
        res.2.getD na INF25314 = mapDiv25314 op s od1) := by
  let dv := newDv25314 op s
  let stepA (a1 : List Nat) (od1 : Nat) : List Nat :=
    let nd1 := mapDiv25314 op s od1
    if st.r1.getD od1 false && decide (dv < nd1) then chminList a1 nd1 dv else a1
  let stepB (a2 : List Nat) (od1 : Nat) : List Nat :=
    let nd1 := mapDiv25314 op s od1
    let od2 := st.md2.getD od1 INF25314
    if od2 < INF25314 then
      let nd2 := mapDiv25314 op s od2
      if nd2 < dv then
        (List.range' nd2 (dv - nd2)).foldl (fun a_acc na => chminList a_acc na nd1) a2
      else a2
    else a2
  have hsplit : ∀ (ds : List Nat) (a1 a2 : List Nat),
      ds.foldl (fun (acc : List Nat × List Nat) od1 => (stepA acc.1 od1, stepB acc.2 od1)) (a1, a2) =
      (ds.foldl stepA a1, ds.foldl stepB a2) := by
    intro ds; induction ds with
    | nil => intros; rfl
    | cons d ds' ih => intros a1 a2; exact ih (stepA a1 d) (stepB a2 d)
  intro res
  have hres_eq : res = ((List.range' (s + 1) (st.m - s)).foldl stepA md2_p,
      (List.range' (s + 1) (st.m - s)).foldl stepB md1_p) :=
    hsplit _ _ _
  have hlenA : ∀ a od1, a.length = m_new + 1 → (stepA a od1).length = m_new + 1 := by
    intro a od1 h; dsimp only [stepA]; split <;> simp [chminList_length_c25, h]
  have hdecA : ∀ j a od1, a.length = m_new + 1 →
      (stepA a od1).getD j INF25314 ≤ a.getD j INF25314 := by
    intro j a od1 _; dsimp only [stepA]
    split
    · exact chminList_getD_le_orig_c25 a _ _ j
    · exact Nat.le_refl _
  have hlenB : ∀ a od1, a.length = m_new → (stepB a od1).length = m_new := by
    intro a od1 h; dsimp only [stepB]
    split
    · split
      · next hlt_dv =>
        exact (range_chmin_spec _ _ _ m_new 0 (by omega) a h).1
      · exact h
    · exact h
  have hdecB : ∀ j a od1, a.length = m_new →
      (stepB a od1).getD j INF25314 ≤ a.getD j INF25314 := by
    intro j a od1 h; dsimp only [stepB]
    split
    · split
      · next hlt_dv =>
        exact (range_chmin_spec _ _ _ m_new j (by omega) a h).2.1
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  obtain ⟨hlA, _, _, _⟩ := foldl_nat_witness (List.range' (s + 1) (st.m - s)) stepA (m_new + 1) 0
    hlenA (hdecA 0) md2_p hmd2_len
  obtain ⟨hlB, _, _, _⟩ := foldl_nat_witness (List.range' (s + 1) (st.m - s)) stepB m_new 0
    hlenB (hdecB 0) md1_p hmd1_len
  rw [hres_eq]
  refine ⟨hlA, hlB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro nd _
    exact (foldl_nat_witness _ stepA (m_new + 1) nd hlenA (hdecA nd) md2_p hmd2_len).2.1
  · intro na _
    exact (foldl_nat_witness _ stepB m_new na hlenB (hdecB na) md1_p hmd1_len).2.1
  · intro od1 hs1 hod1 hro hdv_lt
    obtain ⟨_, _, hub, _⟩ := foldl_nat_witness (List.range' (s + 1) (st.m - s)) stepA (m_new + 1)
      (mapDiv25314 op s od1) hlenA (hdecA _) md2_p hmd2_len
    have hmem : od1 ∈ List.range' (s + 1) (st.m - s) :=
      List.mem_range'.mpr ⟨od1 - (s + 1), by omega, by omega⟩
    have hnd1_le := hmap_le od1 hod1
    refine hub od1 hmem dv fun a ha => ?_
    dsimp only [stepA]
    have hc_true : (st.r1.getD od1 false && decide (dv < mapDiv25314 op s od1)) = true :=
      Bool.and_eq_true_iff.mpr ⟨hro, decide_eq_true hdv_lt⟩
    rw [ite_eq_left_iff.mpr (fun hn => absurd hc_true hn)]
    exact chminList_getD_le_val_c25 (by omega)
  · intro od1 hs1 hod1 hod2_lt na hnd2_le hna_dv
    have hna_m : na < m_new := Nat.lt_of_lt_of_le hna_dv hdv_le
    obtain ⟨_, _, hub, _⟩ := foldl_nat_witness (List.range' (s + 1) (st.m - s)) stepB m_new
      na hlenB (hdecB na) md1_p hmd1_len
    have hmem : od1 ∈ List.range' (s + 1) (st.m - s) :=
      List.mem_range'.mpr ⟨od1 - (s + 1), by omega, by omega⟩
    refine hub od1 hmem (mapDiv25314 op s od1) fun a ha => ?_
    dsimp only [stepB]
    have hlt_dv : mapDiv25314 op s (st.md2.getD od1 INF25314) < dv :=
      Nat.lt_of_le_of_lt hnd2_le hna_dv
    rw [ite_eq_left_iff.mpr (fun hn => absurd hod2_lt hn),
        ite_eq_left_iff.mpr (fun hn => absurd hlt_dv hn)]
    exact (range_chmin_spec _ _ _ m_new na (by omega) a ha).2.2.1 hnd2_le (by omega)
  · intro nd _ hlt
    dsimp only at hlt
    obtain ⟨_, _, _, hw⟩ := foldl_nat_witness (List.range' (s + 1) (st.m - s)) stepA (m_new + 1)
      nd hlenA (hdecA nd) md2_p hmd2_len
    rcases hw with heq | ⟨a, od1, hmem, _, heq_s, hlt_s⟩
    · rw [heq] at hlt; omega
    · rw [List.mem_range'] at hmem
      obtain ⟨k, hk_lt, rfl⟩ := hmem
      dsimp only [stepA] at heq_s hlt_s
      split at hlt_s
      · next hcond =>
        rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn)] at heq_s
        obtain ⟨hmap_eq, hval_eq⟩ := chminList_lt_orig_imp hlt_s
        have h12 := (Bool.and_eq_true _ _).mp hcond
        exact ⟨s + 1 + 1 * k, by omega, by omega, hmap_eq, h12.1,
          hmap_eq ▸ of_decide_eq_true h12.2, heq_s.trans hval_eq⟩
      · omega
  · intro na _ hlt
    dsimp only at hlt
    obtain ⟨_, _, _, hw⟩ := foldl_nat_witness (List.range' (s + 1) (st.m - s)) stepB m_new
      na hlenB (hdecB na) md1_p hmd1_len
    rcases hw with heq | ⟨a, od1, hmem, ha_len, heq_s, hlt_s⟩
    · rw [heq] at hlt; omega
    · rw [List.mem_range'] at hmem
      obtain ⟨k, hk_lt, rfl⟩ := hmem
      dsimp only [stepB] at heq_s hlt_s
      split at hlt_s
      · next hod2_lt =>
        rw [ite_eq_left_iff.mpr (fun hn => absurd hod2_lt hn)] at heq_s
        split at hlt_s
        · next hlt_dv =>
          rw [ite_eq_left_iff.mpr (fun hn => absurd hlt_dv hn)] at heq_s
          obtain ⟨hs1, hs2, hval_eq⟩ :=
            (range_chmin_spec _ _ _ m_new na (by omega) a ha_len).2.2.2 hlt_s
          exact ⟨s + 1 + 1 * k, by omega, by omega, hod2_lt, hs1, by omega, heq_s.trans hval_eq⟩
        · omega
      · omega

/-! ### 5. `buildRawNext25314` Preserves `WellFormed25314` and `SimPreorder25314` (Theorem 4.2 Part 1) -/

theorem buildRawNext25314_wf {op : Op} {s m_new : Nat} {st : RawState25314}
    (hsm : s < st.m) (hnext : nextSlotCount st.m op = some m_new)
    (hm1 : 1 ≤ m_new) (hminf : m_new + 1 < INF25314) :
    WellFormed25314 (buildRawNext25314 op s m_new st) := by
  have hmap_le : ∀ d ≤ st.m, mapDiv25314 op s d ≤ m_new :=
    fun d hd => mapDiv_le_m_new_c25 hsm hnext hd
  obtain ⟨hr1_len, _, _, _, _⟩ := propR1Md2_full_spec op s m_new st hmap_le
  refine ⟨hm1, hminf, ?_, by simp [buildRawNext25314], by simp [buildRawNext25314],
    ?_, ?_, ?_, ?_⟩
  · dsimp only [buildRawNext25314]
    split <;> simp [hr1_len]
  · dsimp only [buildRawNext25314]
    rw [getD_map_range_c25 (m_new + 1) _ 0 INF25314 (by omega)]
    simp
  · dsimp only [buildRawNext25314]
    rw [getD_map_range_c25 (m_new + 1) _ m_new INF25314 (by omega)]
    simp
  · intro d hd1 hdm
    simp only [buildRawNext25314_m] at hdm
    dsimp only [buildRawNext25314]
    rw [getD_map_range_c25 (m_new + 1) _ d INF25314 (by omega)]
    have hnot : (d == 0 || d == m_new) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨by omega, by omega⟩
    rw [hnot]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · next hlt => exact Or.inl hlt
    · exact Or.inr rfl
  · intro a ha
    dsimp only [buildRawNext25314]
    rw [getD_map_range_c25 m_new _ a INF25314 ha]
    split
    · next hcond =>
      have h12 := (Bool.and_eq_true _ _).mp hcond
      exact Or.inl ⟨of_decide_eq_true h12.1, of_decide_eq_true h12.2⟩
    · exact Or.inr rfl

set_option maxHeartbeats 600000 in
/-- Core Galois-connection simulation theorem (Theorem 4.2, Part 1):
`buildRawNext25314` preserves the disjunctive preorder `SimPreorder25314`. -/
theorem buildRawNext25314_sim {op : Op} {s m_new : Nat} {st st' : RawState25314}
    (hsim : SimPreorder25314 st st')
    (hwf : WellFormed25314 st) (hwf' : WellFormed25314 st')
    (hsm : s < st.m) (hnext : nextSlotCount st.m op = some m_new)
    (hm1 : 1 ≤ m_new) (hminf : m_new + 1 < INF25314) :
    SimPreorder25314 (buildRawNext25314 op s m_new st) (buildRawNext25314 op s m_new st') := by
  obtain ⟨hm_eq, hr_sim, hmd1_sim, hmd2_sim⟩ := hsim
  have hsm' : s < st'.m := hm_eq ▸ hsm
  have hnext' : nextSlotCount st'.m op = some m_new := hm_eq ▸ hnext
  have hmap_le : ∀ d ≤ st.m, mapDiv25314 op s d ≤ m_new :=
    fun d hd => mapDiv_le_m_new_c25 hsm hnext hd
  have hmap_le' : ∀ d ≤ st'.m, mapDiv25314 op s d ≤ m_new :=
    fun d hd => mapDiv_le_m_new_c25 hsm' hnext' hd
  have hdv_le : newDv25314 op s ≤ m_new := by
    rcases nextSlotCount_spec_c25 hnext with
      ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [newDv25314] <;> omega
  obtain ⟨hr1p_len, hmd2p_len, hr1p_iff, hmd2p_ub, _⟩ :=
    propR1Md2_full_spec op s m_new st hmap_le
  obtain ⟨hr1p'_len, hmd2p'_len, hr1p'_iff, _, hmd2p'_w⟩ :=
    propR1Md2_full_spec op s m_new st' hmap_le'
  obtain ⟨hmd1p_len, hmd1p_ub, _⟩ := propMd1_full_spec op s m_new st
  obtain ⟨hmd1p'_len, _, hmd1p'_w⟩ := propMd1_full_spec op s m_new st'
  obtain ⟨_, _, hmd2u_le_p, hmd1u_le_p, hmd2u_ub, hmd1u_ub, _, _⟩ :=
    updateNew25314_full_spec op s m_new st (propR1Md2 op s m_new st).2 (propMd1 op s m_new st)
      hmd2p_len hmd1p_len hdv_le hmap_le
  obtain ⟨_, _, _, _, _, _, hmd2u'_w, hmd1u'_w⟩ :=
    updateNew25314_full_spec op s m_new st' (propR1Md2 op s m_new st').2 (propMd1 op s m_new st')
      hmd2p'_len hmd1p'_len hdv_le hmap_le'
  refine ⟨rfl, ?_, ?_, ?_⟩
  · -- Condition (1): `r1` monotonicity
    intro nd hnd hr'
    simp only [buildRawNext25314_m] at hnd
    dsimp only [buildRawNext25314] at hr' ⊢
    by_cases hnd_m : nd = m_new
    · subst hnd_m
      have hlen_u' : (if 1 ≤ newDv25314 op s && newDv25314 op s + 1 ≤ nd then
          (propR1Md2 op s nd st').1.set (newDv25314 op s) true
        else (propR1Md2 op s nd st').1).length = nd + 1 := by split <;> simp [hr1p'_len]
      rw [getD_set_eq_c25 _ nd false false (by rw [List.length_set, hlen_u']; omega)] at hr'
      simp at hr'
    · rw [getD_set_ne_c25 _ m_new nd false false (Ne.symm hnd_m)] at hr' ⊢
      by_cases hnd_0 : nd = 0
      · subst hnd_0
        have hlen_u' : (if 1 ≤ newDv25314 op s && newDv25314 op s + 1 ≤ m_new then
            (propR1Md2 op s m_new st').1.set (newDv25314 op s) true
          else (propR1Md2 op s m_new st').1).length = m_new + 1 := by split <;> simp [hr1p'_len]
        rw [getD_set_eq_c25 _ 0 false false (by omega)] at hr'
        simp at hr'
      · rw [getD_set_ne_c25 _ 0 nd false false (Ne.symm hnd_0)] at hr' ⊢
        by_cases hdv_in : (1 ≤ newDv25314 op s && newDv25314 op s + 1 ≤ m_new) = true
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hdv_in hn)] at hr' ⊢
          by_cases hdv_eq : newDv25314 op s = nd
          · subst hdv_eq
            exact getD_set_eq_c25 _ _ true false (by omega)
          · rw [getD_set_ne_c25 _ _ nd true false hdv_eq] at hr' ⊢
            obtain ⟨d, hd_le, hmap_d, hrd'⟩ := (hr1p'_iff nd hnd).mp hr'
            exact (hr1p_iff nd hnd).mpr ⟨d, hm_eq ▸ hd_le, hmap_d, hr_sim d (hm_eq ▸ hd_le) hrd'⟩
        · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hdv_in)] at hr' ⊢
          obtain ⟨d, hd_le, hmap_d, hrd'⟩ := (hr1p'_iff nd hnd).mp hr'
          exact (hr1p_iff nd hnd).mpr ⟨d, hm_eq ▸ hd_le, hmap_d, hr_sim d (hm_eq ▸ hd_le) hrd'⟩
  · -- Condition (2): `nx.md1[na] ≤ nx'.md1[na]` for `na < m_new`
    intro na hna
    simp only [buildRawNext25314_m] at hna
    dsimp only [buildRawNext25314]
    rw [getD_map_range_c25 m_new _ na INF25314 hna, getD_map_range_c25 m_new _ na INF25314 hna]
    let u := (updateNew25314 op s st (propR1Md2 op s m_new st).2 (propMd1 op s m_new st)).2.getD na INF25314
    let u' := (updateNew25314 op s st' (propR1Md2 op s m_new st').2 (propMd1 op s m_new st')).2.getD na INF25314
    change (if decide (na < u) && decide (u < m_new) then u else INF25314) ≤
           (if decide (na < u') && decide (u' < m_new) then u' else INF25314)
    by_cases hok' : (decide (na < u') && decide (u' < m_new)) = true
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hok' hn)]
      have h12' := (Bool.and_eq_true _ _).mp hok'
      have hna_u' : na < u' := of_decide_eq_true h12'.1
      have hu'_m : u' < m_new := of_decide_eq_true h12'.2
      -- Suffices to show `na < u ∧ u ≤ u'`!
      suffices hgoal : u ≤ u' ∧ na < u by
        have hu_m : u < m_new := Nat.lt_of_le_of_lt hgoal.1 hu'_m
        have hok : (decide (na < u) && decide (u < m_new)) = true := by
          simp [decide_eq_true hgoal.2, decide_eq_true hu_m]
        rw [ite_eq_left_iff.mpr (fun hn => absurd hok hn)]
        exact hgoal.1
      have ⟨_, _, _, _, _, _, _, hmd1u_w_st⟩ :=
        updateNew25314_full_spec op s m_new st (propR1Md2 op s m_new st).2 (propMd1 op s m_new st)
          hmd2p_len hmd1p_len hdv_le hmap_le
      have ⟨_, _, hmd1p_w_st⟩ := propMd1_full_spec op s m_new st
      have hu_gt_na : u < INF25314 → na < u := by
        intro hu_inf
        by_cases hlt_p : u < (propMd1 op s m_new st).getD na INF25314
        · obtain ⟨od1, hs1, hod1, _, _, hna_dv, hu_eq⟩ := hmd1u_w_st na hna hlt_p
          obtain ⟨hna_s, hoa_eq⟩ := lt_newDv_imp_slotSrc_eq hna_dv
          have hoa_lt_od1 : slotSrc25314 op s na < od1 := by omega
          have hnot_le : ¬ (mapDiv25314 op s od1 ≤ na) := by
            rw [mapDiv_le_iff_le_slotSrc_c25 hsm hnext hod1 hna]; omega
          omega
        · have hp_inf : (propMd1 op s m_new st).getD na INF25314 < INF25314 := by omega
          obtain ⟨_, hna_nd1, hp_eq⟩ := hmd1p_w_st na hna hp_inf
          omega
      -- Now analyze whether `u'` came from Phase 3 or Phase 2 on `st'`:
      have hu_le_u' : u ≤ u' := by
        by_cases hlt_p' : u' < (propMd1 op s m_new st').getD na INF25314
        · -- Case 2b: Phase 3 on `st'`
          obtain ⟨od1, hs1, hod1', hod2'_inf, hnd2'_le, hna_dv, hu'_eq⟩ :=
            hmd1u'_w na hna hlt_p'
          have hod1 : od1 ≤ st.m := hm_eq ▸ hod1'
          have hod1_lt_m : od1 < st.m := by
            by_cases heq_m : od1 = st.m
            · have hm_inf : st'.md2.getD st'.m INF25314 = INF25314 := hwf'.2.2.2.2.2.2.1
              rw [← hm_eq, ← heq_m] at hm_inf
              omega
            · omega
          obtain ⟨hna_s, hoa_eq⟩ := lt_newDv_imp_slotSrc_eq hna_dv
          have hod2'_le_m : st'.md2.getD od1 INF25314 ≤ st'.m := by
            rcases hwf'.2.2.2.2.2.2.2.1 od1 (by omega) (hm_eq ▸ hod1_lt_m) with hlt | hinf <;> omega
          have hod2'_le_na : st'.md2.getD od1 INF25314 ≤ na := by
            have h := (mapDiv_le_iff_le_slotSrc_c25 hsm' hnext' hod2'_le_m hna).mp hnd2'_le
            rwa [hoa_eq] at h
          rcases hmd2_sim od1 (by omega) hod1_lt_m na (by omega) hod2'_le_na with hmd2_le | hmd1_le
          · -- Subcase (i): `st.md2[od1] ≤ na`
            have hod2_inf : st.md2.getD od1 INF25314 < INF25314 := by
              have := hwf.2.1; omega
            have hod2_le_m : st.md2.getD od1 INF25314 ≤ st.m := by omega
            have hnd2_le : mapDiv25314 op s (st.md2.getD od1 INF25314) ≤ na :=
              (mapDiv_le_iff_le_slotSrc_c25 hsm hnext hod2_le_m hna).mpr (by omega)
            have hstep := hmd1u_ub od1 hs1 hod1 hod2_inf na hnd2_le hna_dv
            dsimp only [u, u']; rw [hu'_eq]; exact hstep
          · -- Subcase (ii): `st.md1[na] ≤ od1 < st.m`
            have hod1_st_inf : st.md1.getD na INF25314 < INF25314 := by
              have := hwf.2.1; omega
            have hoa_lt_m : na < st.m := by omega
            have hna_lt_od1_st : na < st.md1.getD na INF25314 := by
              rcases hwf.2.2.2.2.2.2.2.2 na hoa_lt_m with ⟨hlt, _⟩ | hinf
              · exact hlt
              · omega
            have hod1_st_le_m : st.md1.getD na INF25314 ≤ st.m := by omega
            have hna_lt_map : na < mapDiv25314 op s (st.md1.getD na INF25314) := by
              have hiff := mapDiv_le_iff_le_slotSrc_c25 hsm hnext hod1_st_le_m hna
              rw [hoa_eq] at hiff; omega
            have hp_le := hmd1p_ub na hna (by rw [hoa_eq]; exact hod1_st_inf)
              (by rw [hoa_eq]; exact hna_lt_map)
            rw [hoa_eq] at hp_le
            have hmono := mapDiv_mono_c25 (op := op) (s := s) hmd1_le
            have hu_le_p := hmd1u_le_p na hna
            dsimp only [u, u']; rw [hu'_eq]
            exact Nat.le_trans hu_le_p (Nat.le_trans hp_le hmono)
        · -- Case 2a: Phase 2 on `st'`
          have hp'_eq : u' = (propMd1 op s m_new st').getD na INF25314 := by
            have ⟨_, _, _, hle_p', _, _, _, _⟩ :=
              updateNew25314_full_spec op s m_new st' (propR1Md2 op s m_new st').2
                (propMd1 op s m_new st') hmd2p'_len hmd1p'_len hdv_le hmap_le'
            have := hle_p' na hna; dsimp only [u'] at hlt_p' ⊢; omega
          have hp'_inf : (propMd1 op s m_new st').getD na INF25314 < INF25314 := by
            have := hminf; omega
          obtain ⟨hod1'_inf, _, hp'_val⟩ := hmd1p'_w na hna hp'_inf
          let oa := slotSrc25314 op s na
          have hoa_m : oa < st.m := slotSrc_lt_m_c25 hsm hnext hna
          have hod1_le_od1' : st.md1.getD oa INF25314 ≤ st'.md1.getD oa INF25314 :=
            hmd1_sim oa hoa_m
          have hod1'_lt_m : st'.md1.getD oa INF25314 < st'.m := by
            rcases hwf'.2.2.2.2.2.2.2.2 oa (hm_eq ▸ hoa_m) with ⟨_, hlt⟩ | hinf
            · exact hlt
            · dsimp only [oa] at hinf; omega
          have hod1_inf : st.md1.getD oa INF25314 < INF25314 := by
            have := hwf'.2.1; omega
          have hoa_lt_od1 : oa < st.md1.getD oa INF25314 := by
            rcases hwf.2.2.2.2.2.2.2.2 oa hoa_m with ⟨hlt, _⟩ | hinf
            · exact hlt
            · omega
          have hod1_le_m : st.md1.getD oa INF25314 ≤ st.m := by omega
          have hna_lt_map : na < mapDiv25314 op s (st.md1.getD oa INF25314) := by
            have hiff := mapDiv_le_iff_le_slotSrc_c25 hsm hnext hod1_le_m hna
            change _ ↔ _ ≤ oa at hiff; omega
          have hp_le := hmd1p_ub na hna hod1_inf hna_lt_map
          have hmono := mapDiv_mono_c25 (op := op) (s := s) hod1_le_od1'
          have hu_le_p := hmd1u_le_p na hna
          dsimp only [u]; rw [hp'_eq, hp'_val]
          exact Nat.le_trans hu_le_p (Nat.le_trans hp_le hmono)
      exact ⟨hu_le_u', hu_gt_na (by omega)⟩
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hok')]
      split
      · next hok =>
        have hu_m : u < m_new := of_decide_eq_true ((Bool.and_eq_true _ _).mp hok).2
        omega
      · exact Nat.le_refl INF25314
  · -- Condition (3): disjunctive `md2`/`md1` simulation at `1 ≤ nd < m_new`, `nc < nd`
    intro nd hnd1 hnd_m nc hnc_nd hle_nc'
    simp only [buildRawNext25314_m] at hnd_m
    have hnc_m : nc < m_new := Nat.lt_trans hnc_nd hnd_m
    -- Extract `v' := nx'.md2[nd] ≤ nc < nd < INF25314`:
    have hv'_lt_nd : (buildRawNext25314 op s m_new st').md2.getD nd INF25314 < nd :=
      Nat.lt_of_le_of_lt hle_nc' hnc_nd
    dsimp only [buildRawNext25314] at hv'_lt_nd hle_nc'
    rw [getD_map_range_c25 (m_new + 1) _ nd INF25314 (by omega)] at hv'_lt_nd hle_nc'
    have hnd_not_bnd : (nd == 0 || nd == m_new) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨by omega, by omega⟩
    rw [hnd_not_bnd] at hv'_lt_nd hle_nc'
    simp only [Bool.false_eq_true, ↓reduceIte] at hv'_lt_nd hle_nc'
    let v2 := (updateNew25314 op s st (propR1Md2 op s m_new st).2 (propMd1 op s m_new st)).1.getD nd INF25314
    let v2' := (updateNew25314 op s st' (propR1Md2 op s m_new st').2 (propMd1 op s m_new st')).1.getD nd INF25314
    have hv2'_lt_nd : v2' < nd := by
      split at hv'_lt_nd
      · exact hv'_lt_nd
      · omega
    have hv2'_le_nc : v2' ≤ nc := by
      rw [ite_eq_left_iff.mpr (fun hn => absurd hv2'_lt_nd hn)] at hle_nc'
      exact hle_nc'
    -- Helper: `v2 ≤ nc` implies `(buildRawNext25314 op s m_new st).md2[nd] ≤ nc`
    have hfinish_md2 : v2 ≤ nc → (buildRawNext25314 op s m_new st).md2.getD nd INF25314 ≤ nc := by
      intro hv2_le
      have hv2_lt : v2 < nd := Nat.lt_of_le_of_lt hv2_le hnc_nd
      dsimp only [buildRawNext25314]
      rw [getD_map_range_c25 (m_new + 1) _ nd INF25314 (by omega), hnd_not_bnd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change (if v2 < nd then v2 else INF25314) ≤ nc
      rw [ite_eq_left_iff.mpr (fun hn => absurd hv2_lt hn)]
      exact hv2_le
    -- Helper: `(updateNew ... st).2[nc] ≤ nd` implies `nx.md1[nc] ≤ nd`
    have ⟨_, _, _, _, _, _, _, hmd1u_w_st⟩ :=
      updateNew25314_full_spec op s m_new st (propR1Md2 op s m_new st).2 (propMd1 op s m_new st)
        hmd2p_len hmd1p_len hdv_le hmap_le
    have ⟨_, _, hmd1p_w_st⟩ := propMd1_full_spec op s m_new st
    have hfinish_md1 :
        (updateNew25314 op s st (propR1Md2 op s m_new st).2 (propMd1 op s m_new st)).2.getD nc INF25314 ≤ nd →
        (buildRawNext25314 op s m_new st).md1.getD nc INF25314 ≤ nd := by
      intro hu_le_nd
      let u_nc := (updateNew25314 op s st (propR1Md2 op s m_new st).2 (propMd1 op s m_new st)).2.getD nc INF25314
      have hu_m : u_nc < m_new := Nat.lt_of_le_of_lt hu_le_nd hnd_m
      have hu_inf : u_nc < INF25314 := by omega
      have hnc_lt_u : nc < u_nc := by
        by_cases hlt_p : u_nc < (propMd1 op s m_new st).getD nc INF25314
        · obtain ⟨od1, _, hod1, _, _, hnc_dv, hu_eq⟩ := hmd1u_w_st nc hnc_m hlt_p
          obtain ⟨_, hoa_eq⟩ := lt_newDv_imp_slotSrc_eq hnc_dv
          have hnot_le : ¬ (mapDiv25314 op s od1 ≤ nc) := by
            rw [mapDiv_le_iff_le_slotSrc_c25 hsm hnext hod1 hnc_m]; omega
          omega
        · have hp_inf : (propMd1 op s m_new st).getD nc INF25314 < INF25314 := by omega
          obtain ⟨_, hnc_nd1, _⟩ := hmd1p_w_st nc hnc_m hp_inf
          omega
      dsimp only [buildRawNext25314]
      rw [getD_map_range_c25 m_new _ nc INF25314 hnc_m]
      change (if decide (nc < u_nc) && decide (u_nc < m_new) then u_nc else INF25314) ≤ nd
      have hok : (decide (nc < u_nc) && decide (u_nc < m_new)) = true := by
        simp [decide_eq_true hnc_lt_u, decide_eq_true hu_m]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hok hn)]
      exact hu_le_nd
    -- Now split on whether `v2'` came from Phase 3 or Phase 1 on `st'`:
    by_cases hlt_p2' : v2' < (propR1Md2 op s m_new st').2.getD nd INF25314
    · -- Case 3a: Phase 3 on `st'` wrote `v2' = dv`
      obtain ⟨od1, hs1, hod1', hmap_od1, hr1_od1', hdv_lt_nd, hv2'_eq⟩ :=
        hmd2u'_w nd (by omega) hlt_p2'
      have hod1 : od1 ≤ st.m := hm_eq ▸ hod1'
      have hr1_od1 : st.r1.getD od1 false = true := hr_sim od1 hod1 hr1_od1'
      have hstep := hmd2u_ub od1 hs1 hod1 hr1_od1 (hmap_od1 ▸ hdv_lt_nd)
      rw [hmap_od1] at hstep
      exact Or.inl (hfinish_md2 (Nat.le_trans hstep (hv2'_eq ▸ hv2'_le_nc)))
    · -- Case 3b: Phase 1 on `st'` wrote `v2' = mapDiv op s (st'.md2[d])`
      have ⟨_, _, hle_p2', _, _, _, _, _⟩ :=
        updateNew25314_full_spec op s m_new st' (propR1Md2 op s m_new st').2
          (propMd1 op s m_new st') hmd2p'_len hmd1p'_len hdv_le hmap_le'
      have hp2'_eq : v2' = (propR1Md2 op s m_new st').2.getD nd INF25314 := by
        have := hle_p2' nd (by omega); dsimp only [v2'] at hlt_p2' ⊢; omega
      have hp2'_inf : (propR1Md2 op s m_new st').2.getD nd INF25314 < INF25314 := by
        have := hminf; omega
      obtain ⟨d, hd_le', hmap_d, hod2'_inf, _, hp2'_val⟩ :=
        hmd2p'_w nd (by omega) hp2'_inf
      have hd_le : d ≤ st.m := hm_eq ▸ hd_le'
      have hd1 : 1 ≤ d := by
        by_cases hd0 : d = 0
        · have h0 := hwf'.2.2.2.2.2.1; rw [hd0] at hod2'_inf; omega
        · omega
      have hdm : d < st.m := by
        by_cases hdm_eq : d = st.m
        · have hm := hwf'.2.2.2.2.2.2.1; rw [← hm_eq, ← hdm_eq] at hm; omega
        · omega
      let c := slotSrc25314 op s nc
      have hc_lt_d : c < d := by
        have hiff := mapDiv_le_iff_le_slotSrc_c25 hsm hnext hd_le hnc_m
        rw [hmap_d] at hiff
        change nd ≤ nc ↔ d ≤ c at hiff; omega
      have hod2'_le_m : st'.md2.getD d INF25314 ≤ st'.m := by
        rcases hwf'.2.2.2.2.2.2.2.1 d hd1 (hm_eq ▸ hdm) with hlt | hinf <;> omega
      have hod2'_le_c : st'.md2.getD d INF25314 ≤ c :=
        (mapDiv_le_iff_le_slotSrc_c25 hsm' hnext' hod2'_le_m hnc_m).mp
          (by rw [← hp2'_val, ← hp2'_eq]; exact hv2'_le_nc)
      rcases hmd2_sim d hd1 hdm c hc_lt_d hod2'_le_c with hmd2_le | hmd1_le
      · -- Subcase (i): `st.md2[d] ≤ c`
        have hod2_inf : st.md2.getD d INF25314 < INF25314 := by
          have := hwf.2.1; omega
        have hod2_le_m : st.md2.getD d INF25314 ≤ st.m := by omega
        have hnd2_le_nc : mapDiv25314 op s (st.md2.getD d INF25314) ≤ nc :=
          (mapDiv_le_iff_le_slotSrc_c25 hsm hnext hod2_le_m hnc_m).mpr hmd2_le
        have hp2_le := hmd2p_ub nd (by omega) d hd_le hmap_d hod2_inf
          (Nat.lt_of_le_of_lt hnd2_le_nc hnc_nd)
        have hv2_le_p2 := hmd2u_le_p nd (by omega)
        exact Or.inl (hfinish_md2 (Nat.le_trans hv2_le_p2 (Nat.le_trans hp2_le hnd2_le_nc)))
      · -- Subcase (ii): `st.md1[c] ≤ d < st.m`
        have hc_m : c < st.m := Nat.lt_trans hc_lt_d hdm
        have hod1_inf : st.md1.getD c INF25314 < INF25314 := by
          have := hwf.2.1; omega
        have hc_lt_od1 : c < st.md1.getD c INF25314 := by
          rcases hwf.2.2.2.2.2.2.2.2 c hc_m with ⟨hlt, _⟩ | hinf
          · exact hlt
          · omega
        have hod1_le_m : st.md1.getD c INF25314 ≤ st.m := by omega
        have hnc_lt_map : nc < mapDiv25314 op s (st.md1.getD c INF25314) := by
          have hiff := mapDiv_le_iff_le_slotSrc_c25 hsm hnext hod1_le_m hnc_m
          change _ ↔ _ ≤ c at hiff; omega
        have hp1_le := hmd1p_ub nc hnc_m hod1_inf hnc_lt_map
        have hmono := mapDiv_mono_c25 (op := op) (s := s) hmd1_le
        rw [hmap_d] at hmono
        have hu1_le_p1 := hmd1u_le_p nc hnc_m
        exact Or.inr (hfinish_md1 (Nat.le_trans hu1_le_p1 (Nat.le_trans hp1_le hmono)))

private theorem slotBlocked25314_sim {st st' : RawState25314} (hsim : SimPreorder25314 st st')
    {s : Nat} (hsm : s < st.m) (hblk : slotBlocked25314 st.md1 s = false) :
    slotBlocked25314 st'.md1 s = false := by
  refine Bool.eq_false_iff.mpr fun h' => ?_
  unfold slotBlocked25314 at hblk h'
  rw [List.any_eq_true] at h'
  obtain ⟨a, ha_mem, hle'⟩ := h'
  rw [List.mem_range] at ha_mem
  have hle'_n : st'.md1.getD a INF25314 ≤ s := of_decide_eq_true hle'
  have hle_n : st.md1.getD a INF25314 ≤ s :=
    Nat.le_trans (hsim.2.2.1 a (Nat.lt_trans ha_mem hsm)) hle'_n
  have h1 : ((List.range s).any fun a => decide (st.md1.getD a INF25314 ≤ s)) = true :=
    List.any_eq_true.mpr ⟨a, List.mem_range.mpr ha_mem, decide_eq_true hle_n⟩
  rw [h1] at hblk; simp at hblk

/-- Single-step simulation between `canonStep25314` and `rawStep25314` for `K + 1 < INF25314`. -/
theorem canonStep25314_sim_rawStep25314 {K : Nat} (hK : K + 1 < INF25314)
    {st st' : RawState25314} {mv : Move25314}
    (hsim : SimPreorder25314 st st')
    (hwf : WellFormed25314 st) (hwf' : WellFormed25314 st')
    (hmK : st.m ≤ K) :
    (canonStep25314 K st mv = some none → rawStep25314 K st' mv = some none) ∧
    (∀ st_nxt, canonStep25314 K st mv = some (some st_nxt) →
      ∃ st'_nxt, rawStep25314 K st' mv = some (some st'_nxt) ∧
        SimPreorder25314 st_nxt st'_nxt ∧
        WellFormed25314 st_nxt ∧ WellFormed25314 st'_nxt ∧ st_nxt.m ≤ K) := by
  rcases mv with ⟨s, op⟩
  have hm_eq : st.m = st'.m := hsim.1
  constructor
  · intro hdone
    unfold canonStep25314 at hdone
    cases hr : rawStep25314 K st (s, op) with
    | none => rw [hr] at hdone; simp at hdone
    | some opt =>
      rw [hr] at hdone
      cases opt with
      | some _ => simp at hdone
      | none =>
        unfold rawStep25314 at hr ⊢
        dsimp only at hr ⊢
        rw [← hm_eq]
        split at hr
        · simp at hr
        · next hsm =>
          have hsm_lt : s < st.m := Classical.byContradiction hsm
          split at hr
          · simp at hr
          · next hnb =>
            have hnb_f : slotBlocked25314 st.md1 s = false := Bool.eq_false_iff.mpr hnb
            have hnb'_f := slotBlocked25314_sim hsim hsm_lt hnb_f
            rw [ite_eq_right_iff.mpr (fun hp => absurd hp hsm), hnb'_f]
            simp only [Bool.false_eq_true, ↓reduceIte]
            split at hr
            · simp at hr
            · next hM =>
              rw [ite_eq_right_iff.mpr (fun hp => absurd hp hM)]
              split at hr
              · next hF => rw [ite_eq_left_iff.mpr (fun hn => absurd hF hn)]
              · cases hnext : nextSlotCount st.m op with
                | none => rw [hnext] at hr; simp at hr
                | some _ => rw [hnext] at hr; simp at hr
  · intro st_nxt hopen
    unfold canonStep25314 at hopen
    cases hr : rawStep25314 K st (s, op) with
    | none => rw [hr] at hopen; simp at hopen
    | some opt =>
      rw [hr] at hopen
      cases opt with
      | none => simp at hopen
      | some nx =>
        simp only [Option.some.injEq] at hopen
        subst hopen
        unfold rawStep25314 at hr ⊢
        dsimp only at hr ⊢
        rw [← hm_eq]
        split at hr
        · simp at hr
        · next hsm =>
          have hsm_lt : s < st.m := Classical.byContradiction hsm
          split at hr
          · simp at hr
          · next hnb =>
            have hnb_f : slotBlocked25314 st.md1 s = false := Bool.eq_false_iff.mpr hnb
            have hnb'_f := slotBlocked25314_sim hsim hsm_lt hnb_f
            rw [ite_eq_right_iff.mpr (fun hp => absurd hp hsm), hnb'_f]
            simp only [Bool.false_eq_true, ↓reduceIte]
            split at hr
            · simp at hr
            · next hM =>
              rw [ite_eq_right_iff.mpr (fun hp => absurd hp hM)]
              split at hr
              · simp at hr
              · next hF =>
                rw [ite_eq_right_iff.mpr (fun hp => absurd hp hF)]
                cases hnext : nextSlotCount st.m op with
                | none => rw [hnext] at hr; simp at hr
                | some m_new =>
                  rw [hnext] at hr
                  simp only [Option.some.injEq] at hr
                  subst hr
                  have hm_new_bounds : 1 ≤ m_new ∧ m_new ≤ K := by
                    rcases nextSlotCount_spec_c25 hnext with
                      ⟨rfl, _, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact ⟨by omega, by omega⟩
                    · exact ⟨hwf.1, hmK⟩
                    · exact ⟨hwf.1, hmK⟩
                    · have hnotM : ¬ (K < st.m + 1) := fun hlt =>
                        hM (by simp [decide_eq_true hlt])
                      exact ⟨by omega, by omega⟩
                  have hminf_new : m_new + 1 < INF25314 := by omega
                  have hwf_nx := buildRawNext25314_wf hsm_lt hnext hm_new_bounds.1 hminf_new
                  have hwf_nx' := buildRawNext25314_wf (hm_eq ▸ hsm_lt) (hm_eq ▸ hnext)
                    hm_new_bounds.1 hminf_new
                  have hsim_nx := buildRawNext25314_sim hsim hwf hwf' hsm_lt hnext
                    hm_new_bounds.1 hminf_new
                  exact ⟨buildRawNext25314 op s m_new st', rfl,
                    SimPreorder25314_trans (canon25314_le hwf_nx) hsim_nx,
                    canon25314_wf hwf_nx, hwf_nx', by simpa using hm_new_bounds.2⟩

/-- **Theorem 4.2 (Part 1, general start state)**:
Whenever `SimPreorder25314 st st'`, `WellFormed25314 st`, `WellFormed25314 st'`, and `st.m ≤ K`
(`K + 1 < INF25314`), every move sequence accepted from `st` in `CANON` mode is accepted from `st'`
in `RAW` mode. -/
theorem canonAcceptsFrom25314_imp_rawAcceptsFrom {K : Nat} (hK : K + 1 < INF25314) :
    ∀ (moves : List Move25314) {st st' : RawState25314},
      SimPreorder25314 st st' →
      WellFormed25314 st →
      WellFormed25314 st' →
      st.m ≤ K →
      canonAcceptsFrom25314 K st moves = true →
      rawAcceptsFrom K st' moves = true
  | [], _, _, _, _, _, _, h => by simp [canonAcceptsFrom25314] at h
  | [mv], _, _, hsim, hwf, hwf', hmK, h => by
    simp only [canonAcceptsFrom25314, beq_iff_eq] at h
    simp only [rawAcceptsFrom, beq_iff_eq]
    exact (canonStep25314_sim_rawStep25314 hK hsim hwf hwf' hmK).1 h
  | mv1 :: mv2 :: rest, _, _, hsim, hwf, hwf', hmK, h => by
    simp only [canonAcceptsFrom25314] at h
    cases hc : canonStep25314 K _ mv1 with
    | none => rw [hc] at h; simp at h
    | some opt =>
      rw [hc] at h
      cases opt with
      | none => simp at h
      | some st_nxt =>
        obtain ⟨st'_nxt, hr', hsim', hwf_n, hwf'_n, hmK'⟩ :=
          (canonStep25314_sim_rawStep25314 hK hsim hwf hwf' hmK).2 st_nxt hc
        simp only [rawAcceptsFrom, hr']
        exact canonAcceptsFrom25314_imp_rawAcceptsFrom hK (mv2 :: rest)
          hsim' hwf_n hwf'_n hmK' h

/-- **Theorem 4.2 (Part 1, `canonAccepts25314_imp_rawAccepts`)**:
`L(IE_K^CANON(25314), st) ⊆ L(IE_K^RAW(25314), st)` for every well-formed state `st` with `st.m ≤ K`
and `K + 1 < INF25314`. -/
theorem canonAccepts25314_imp_rawAccepts {K : Nat} (hK : K + 1 < INF25314)
    {st : RawState25314} (hwf : WellFormed25314 st) (hmK : st.m ≤ K)
    (moves : List Move25314)
    (hacc : canonAcceptsFrom25314 K (canon25314 st) moves = true) :
    rawAcceptsFrom K st moves = true :=
  canonAcceptsFrom25314_imp_rawAcceptsFrom hK moves
    (canon25314_le hwf) (canon25314_wf hwf) hwf (by simpa using hmK) hacc

theorem canon25314_init_eq : canon25314 initRawState25314 = initRawState25314 := by
  decide

/-- From any state `st` with `1 ≤ st.m`, `closeAllMoves st.m = (0, Op.F)^m` is accepted in `CANON` mode. -/
theorem canonAccepts25314_closeAllMoves (K : Nat) :
    ∀ (m : Nat) (st : RawState25314),
      1 ≤ m → st.m = m →
      canonAcceptsFrom25314 K st (closeAllMoves m) = true
  | 0, _, hm, _ => by omega
  | 1, st, _, hst_m => by
    have hblk : slotBlocked25314 st.md1 0 = false := rfl
    have hr : rawStep25314 K st (0, Op.F) = some none := by
      unfold rawStep25314
      simp [hst_m, hblk]
    simp [closeAllMoves, canonAcceptsFrom25314, canonStep25314, hr]
  | m0 + 2, st, _, hst_m => by
    have hblk : slotBlocked25314 st.md1 0 = false := rfl
    have hr : rawStep25314 K st (0, Op.F) =
        some (some (buildRawNext25314 Op.F 0 (m0 + 1) st)) := by
      unfold rawStep25314
      simp [hst_m, hblk, nextSlotCount]
    have hc : canonStep25314 K st (0, Op.F) =
        some (some (canon25314 (buildRawNext25314 Op.F 0 (m0 + 1) st))) := by
      simp [canonStep25314, hr]
    have hclose : closeAllMoves (m0 + 2) = (0, Op.F) :: closeAllMoves (m0 + 1) := rfl
    rw [hclose]
    have hclose1 : closeAllMoves (m0 + 1) = (0, Op.F) :: List.replicate m0 (0, Op.F) := rfl
    rw [hclose1]
    simp only [canonAcceptsFrom25314, hc]
    rw [← hclose1]
    exact canonAccepts25314_closeAllMoves K (m0 + 1)
      (canon25314 (buildRawNext25314 Op.F 0 (m0 + 1) st)) (by omega) (by simp)

theorem canonAccepts25314_of_canonRunPrefix {K : Nat} :
    ∀ (pref : List Move25314) (st st_end : RawState25314),
      1 ≤ st_end.m →
      canonRunPrefix25314 K st pref = some st_end →
      canonAcceptsFrom25314 K st (pref ++ closeAllMoves st_end.m) = true
  | [], st, st_end, hm_pos, hrun => by
    simp only [canonRunPrefix25314, Option.some.injEq] at hrun; subst hrun
    exact canonAccepts25314_closeAllMoves K st.m st hm_pos rfl
  | [mv], st, st_end, hm_pos, hrun => by
    simp only [canonRunPrefix25314] at hrun
    cases hstep : canonStep25314 K st mv with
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
          simp only [List.singleton_append, hclose, canonAcceptsFrom25314, hstep]
          simpa [← hclose, ← hm_eq] using canonAccepts25314_closeAllMoves K st'.m st' hm_pos rfl
  | mv1 :: mv2 :: rest, st, st_end, hm_pos, hrun => by
    simp only [canonRunPrefix25314] at hrun
    cases hstep : canonStep25314 K st mv1 with
    | none => rw [hstep] at hrun; simp at hrun
    | some opt =>
      cases opt with
      | none => rw [hstep] at hrun; simp at hrun
      | some st' =>
        rw [hstep] at hrun
        have ih := canonAccepts25314_of_canonRunPrefix (mv2 :: rest) st' st_end hm_pos hrun
        simp only [List.cons_append, canonAcceptsFrom25314, hstep]
        exact ih

/-! ### 6. Witnessed `CANON`-Mode Collatz–Wielandt Certificate (`IE25314CanonCert`) -/

/-- Kernel-verifiable `CANON`-mode Collatz–Wielandt certificate for `IE_K^CANON(25314)`. -/
structure IE25314CanonCert where
  K         : Nat
  p         : Nat
  q         : Nat
  maxWeight : Nat
  rootIdx   : BIdx
  tree      : PTree IE25314Node
  deriving DecidableEq, Repr

/-- Sum target weights along `edges`, verifying each transition under `canonStep25314`. -/
def checkCanonEdgesSum25314 (K : Nat) (tree : PTree IE25314Node) (st_u : RawState25314) :
    List (Move25314 × BIdx) → Option Nat
  | [] => some 0
  | (mv, dstIdx) :: rest =>
    match tree.get dstIdx with
    | none => none
    | some dstNode =>
      match canonStep25314 K st_u mv with
      | some (some nxt) =>
        if rawState25314Eq nxt dstNode.st then
          match checkCanonEdgesSum25314 K tree st_u rest with
          | none => none
          | some s => some (dstNode.weight + s)
        else none
      | _ => none

/-- Total boolean certificate verifier executed by `decide +kernel`. -/
def IE25314CanonCert.check (cert : IE25314CanonCert) : Bool :=
  Nat.ble 1 cert.K &&
  Nat.ble (cert.K + 2) INF25314 &&
  Nat.ble 1 cert.p &&
  Nat.ble 1 cert.q &&
  Nat.ble 1 cert.maxWeight &&
  (match cert.tree.get cert.rootIdx with
   | none => false
   | some root => rawState25314Eq root.st initRawState25314 && Nat.ble 1 root.weight) &&
  cert.tree.all fun node =>
    Nat.ble 1 node.st.m &&
    Nat.ble node.st.m cert.K &&
    Nat.ble 1 node.weight &&
    Nat.ble node.weight cert.maxWeight &&
    distinctMoves node.edges &&
    match checkCanonEdgesSum25314 cert.K cert.tree node.st node.edges with
    | none => false
    | some sumW => Nat.ble (cert.p * node.weight) (cert.q * sumW)

def IE25314CanonCert.nodeOk (cert : IE25314CanonCert) (node : IE25314Node) : Bool :=
  Nat.ble 1 node.st.m &&
  Nat.ble node.st.m cert.K &&
  Nat.ble 1 node.weight &&
  Nat.ble node.weight cert.maxWeight &&
  distinctMoves node.edges &&
  match checkCanonEdgesSum25314 cert.K cert.tree node.st node.edges with
  | none => false
  | some sumW => Nat.ble (cert.p * node.weight) (cert.q * sumW)

def IE25314CanonCert.headerOk (cert : IE25314CanonCert) : Bool :=
  Nat.ble 1 cert.K &&
  Nat.ble (cert.K + 2) INF25314 &&
  Nat.ble 1 cert.p &&
  Nat.ble 1 cert.q &&
  Nat.ble 1 cert.maxWeight &&
  match cert.tree.get cert.rootIdx with
  | none => false
  | some root => rawState25314Eq root.st initRawState25314 && Nat.ble 1 root.weight

theorem IE25314CanonCert.check_of_parts (cert : IE25314CanonCert)
    (hhdr : cert.headerOk = true)
    (htree : cert.tree.all cert.nodeOk = true) :
    cert.check = true := by
  unfold IE25314CanonCert.check IE25314CanonCert.headerOk IE25314CanonCert.nodeOk at *
  rw [hhdr, htree]
  rfl

private theorem distinctMoves_nodup_c25 :
    ∀ (es : List (Move25314 × BIdx)),
      distinctMoves es = true → (es.map Prod.fst).Nodup
  | [], _ => List.Pairwise.nil
  | (mv, _) :: rest, h => by
    simp only [distinctMoves, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, distinctMoves_nodup_c25 rest h.2⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨⟨mv2, idx2⟩, hmem, rfl⟩ := hm
    have hany : (rest.any fun x => mv2 == x.1) = true := by
      rw [List.any_eq_true]
      exact ⟨(mv2, idx2), hmem, beq_self_eq_true mv2⟩
    rw [hany] at h; simp at h

private def nodeWeightCanon25314 (tree : PTree IE25314Node) (idx : BIdx) : Nat :=
  match tree.get idx with
  | none => 0
  | some node => node.weight

private theorem sum_flatMap_canon_edges_25314 {tree : PTree IE25314Node} {K q p n : Nat}
    {st_u : RawState25314} :
    ∀ (es : List (Move25314 × BIdx)) (sumW : Nat),
      checkCanonEdgesSum25314 K tree st_u es = some sumW →
      (∀ dstIdx, tree.get dstIdx ≠ none →
        p ^ n * nodeWeightCanon25314 tree dstIdx ≤
        q ^ n * (((certPaths tree n dstIdx).map fun pr => nodeWeightCanon25314 tree pr.2).sum)) →
      p ^ n * sumW ≤
      q ^ n * (((es.flatMap fun (mv, dstIdx) =>
        (certPaths tree n dstIdx).map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map
          fun pr => nodeWeightCanon25314 tree pr.2).sum)
  | [], sumW, hc, _ => by
    simp only [checkCanonEdgesSum25314, Option.some.injEq] at hc; subst hc; simp
  | (mv, dstIdx) :: rest, sumW, hc, hih => by
    unfold checkCanonEdgesSum25314 at hc
    cases hget : tree.get dstIdx with
    | none => rw [hget] at hc; simp at hc
    | some dstNode =>
      rw [hget] at hc
      dsimp only at hc
      cases hcs : canonStep25314 K st_u mv with
      | none => rw [hcs] at hc; simp at hc
      | some opt =>
        rw [hcs] at hc
        cases opt with
        | none => simp at hc
        | some nxt =>
          dsimp only at hc
          split at hc
          · cases hrest : checkCanonEdgesSum25314 K tree st_u rest with
            | none => rw [hrest] at hc; simp at hc
            | some s_rest =>
              rw [hrest, Option.some.injEq] at hc; subst hc
              have hdst := hih dstIdx (by rw [hget]; simp)
              have hnw : nodeWeightCanon25314 tree dstIdx = dstNode.weight := by
                simp [nodeWeightCanon25314, hget]
              rw [hnw] at hdst
              have htl := sum_flatMap_canon_edges_25314 rest s_rest hrest hih
              have hmap_eq : ∀ (ps : List (List Move25314 × BIdx)),
                  ((ps.map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map
                    fun pr => nodeWeightCanon25314 tree pr.2) =
                  ps.map fun pr => nodeWeightCanon25314 tree pr.2 := by
                intro ps; induction ps with
                | nil => rfl
                | cons _ _ ihp => simp [ihp]
              let restSum := (((rest.flatMap fun (mv, dstIdx) =>
                (certPaths tree n dstIdx).map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map
                  fun pr => nodeWeightCanon25314 tree pr.2).sum)
              change p ^ n * s_rest ≤ q ^ n * restSum at htl
              simp only [List.flatMap_cons, List.map_append, List.sum_append, hmap_eq, Nat.mul_add]
              change p ^ n * dstNode.weight + p ^ n * s_rest ≤
                q ^ n * (((certPaths tree n dstIdx).map fun pr => nodeWeightCanon25314 tree pr.2).sum) +
                  q ^ n * restSum
              omega
          · simp at hc

private theorem certPathsCanon25314_spec {cert : IE25314CanonCert} (hchk : cert.check = true) :
    ∀ (n : Nat) (idx : BIdx) (node : IE25314Node),
      cert.tree.get idx = some node →
      ((certPaths cert.tree n idx).map Prod.fst).Nodup ∧
      (∀ mvs endIdx, (mvs, endIdx) ∈ certPaths cert.tree n idx →
        mvs.length = n ∧
        ∃ endNode, cert.tree.get endIdx = some endNode ∧
          1 ≤ endNode.st.m ∧ endNode.st.m ≤ cert.K ∧
          endNode.weight ≤ cert.maxWeight ∧
          canonRunPrefix25314 cert.K node.st mvs = some endNode.st) ∧
      cert.p ^ n * node.weight ≤
        cert.q ^ n * (((certPaths cert.tree n idx).map fun pr =>
          nodeWeightCanon25314 cert.tree pr.2).sum) := by
  have hall_tree : cert.tree.all cert.nodeOk = true := by
    unfold IE25314CanonCert.check at hchk
    simp only [Bool.and_eq_true] at hchk
    exact hchk.2
  intro n
  induction n with
  | zero =>
    intro idx node hget
    have hpred := PTree.all_get hall_tree hget
    unfold IE25314CanonCert.nodeOk at hpred
    simp only [Bool.and_eq_true, Nat.ble_eq] at hpred
    obtain ⟨⟨⟨⟨⟨hm1, hmK⟩, _⟩, hw_max⟩, _⟩, _⟩ := hpred
    refine ⟨by simp [certPaths], ?_, by simp [certPaths, nodeWeightCanon25314, hget]⟩
    intro mvs endIdx hmem
    simp only [certPaths, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    exact ⟨rfl, node, hget, hm1, hmK, hw_max, rfl⟩
  | succ n' ih =>
    intro idx node hget
    have hpred := PTree.all_get hall_tree hget
    unfold IE25314CanonCert.nodeOk at hpred
    simp only [Bool.and_eq_true, Nat.ble_eq] at hpred
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hdist⟩, hsum_ok⟩ := hpred
    cases hces : checkCanonEdgesSum25314 cert.K cert.tree node.st node.edges with
    | none => rw [hces] at hsum_ok; simp at hsum_ok
    | some sumW =>
      rw [hces, Nat.ble_eq] at hsum_ok
      have hedge_valid : ∀ (es : List (Move25314 × BIdx)) (s : Nat),
          checkCanonEdgesSum25314 cert.K cert.tree node.st es = some s →
          ∀ mv dstIdx, (mv, dstIdx) ∈ es →
            ∃ dstNode, cert.tree.get dstIdx = some dstNode ∧
              canonStep25314 cert.K node.st mv = some (some dstNode.st) := by
        intro es
        induction es with
        | nil => intros _ _ _ _ hm; nomatch hm
        | cons e es' ihe =>
          rcases e with ⟨mv0, d0⟩
          intro s hc mv dstIdx hm
          unfold checkCanonEdgesSum25314 at hc
          cases hg0 : cert.tree.get d0 with
          | none => rw [hg0] at hc; simp at hc
          | some dn0 =>
            rw [hg0] at hc
            dsimp only at hc
            cases hcs0 : canonStep25314 cert.K node.st mv0 with
            | none => rw [hcs0] at hc; simp at hc
            | some opt0 =>
              rw [hcs0] at hc
              cases opt0 with
              | none => simp at hc
              | some nxt0 =>
                dsimp only at hc
                split at hc
                · next hst0 =>
                  rw [rawState25314Eq_iff] at hst0
                  subst hst0
                  cases hr0 : checkCanonEdgesSum25314 cert.K cert.tree node.st es' with
                  | none => rw [hr0] at hc; simp at hc
                  | some sr =>
                    rw [List.mem_cons, Prod.mk.injEq] at hm
                    rcases hm with ⟨rfl, rfl⟩ | hm'
                    · exact ⟨dn0, hg0, hcs0⟩
                    · exact ihe sr hr0 mv dstIdx hm'
                · simp at hc
      have hev := hedge_valid node.edges sumW hces
      refine ⟨?_, ?_, ?_⟩
      · simp only [certPaths, hget]
        have hnd_mvs := distinctMoves_nodup_c25 node.edges hdist
        have nodup_aux : ∀ (es : List (Move25314 × BIdx)),
            (es.map Prod.fst).Nodup →
            (∀ mv dstIdx, (mv, dstIdx) ∈ es → ∃ dn, cert.tree.get dstIdx = some dn) →
            ((es.flatMap fun (mv, dstIdx) =>
              (certPaths cert.tree n' dstIdx).map fun (mvs, endIdx) =>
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
            have hhead_eq : (((certPaths cert.tree n' d0).map fun (mvs, endIdx) =>
                (mv0 :: mvs, endIdx)).map Prod.fst) =
                ((certPaths cert.tree n' d0).map Prod.fst).map (mv0 :: ·) := by
              induction (certPaths cert.tree n' d0) with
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
        simp only [certPaths, hget, List.mem_flatMap, List.mem_map] at hmem
        obtain ⟨⟨mv, dstIdx⟩, hm_edge, ⟨mvs', endIdx'⟩, hm_sub, heq⟩ := hmem
        injection heq with emvs eend; subst emvs eend
        obtain ⟨dstNode, hg_dst, hstep_mv⟩ := hev mv dstIdx hm_edge
        obtain ⟨hlen_sub, endNode, hg_end, hm1, hmK, hw_max, hrun_sub⟩ :=
          (ih dstIdx dstNode hg_dst).2.1 mvs' endIdx' hm_sub
        exact ⟨by simp [hlen_sub], endNode, hg_end, hm1, hmK, hw_max,
          by simp [canonRunPrefix25314, hstep_mv, hrun_sub]⟩
      · simp only [certPaths, hget]
        have hsum_ih := sum_flatMap_canon_edges_25314 node.edges sumW hces (fun dstIdx hne => by
          cases hg : cert.tree.get dstIdx with
          | none => exact absurd hg hne
          | some dn => simpa [nodeWeightCanon25314, hg] using (ih dstIdx dn hg).2.2)
        let totalSum := (((node.edges.flatMap fun (mv, dstIdx) =>
          (certPaths cert.tree n' dstIdx).map fun (mvs, endIdx) => (mv :: mvs, endIdx)).map
            fun pr => nodeWeightCanon25314 cert.tree pr.2).sum)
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

private theorem countAv25314_mono_c25 {m n : Nat} (hle : m ≤ n) :
    countAv25314 m ≤ countAv25314 n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  induction d with
  | zero => simp
  | succ d' ih =>
    have hstep := countAv25314_mul_le (m + d') 1
    rw [countAv25314_1, Nat.mul_one] at hstep
    exact Nat.le_trans (ih (by omega)) (by simpa [Nat.add_assoc] using hstep)

private theorem sum_le_length_mul_const_c25 :
    ∀ (xs : List Nat) (C : Nat), (∀ x ∈ xs, x ≤ C) → xs.sum ≤ xs.length * C
  | [], _, _ => by simp
  | x :: xs, C, h => by
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self
    have hxs := sum_le_length_mul_const_c25 xs C (fun z hz => h z (List.mem_cons_of_mem x hz))
    omega

/-- **All-`n` Exponential Lower Bound for `countAv25314` from `IE25314CanonCert`**:
If `cert.check = true`, then for every `n : Nat`,
`cert.p ^ n ≤ cert.q ^ n * (cert.maxWeight * cert.K * countAv25314 (n + cert.K))`. -/
theorem ie25314CanonCert_all_n (cert : IE25314CanonCert) (hchk : cert.check = true) (n : Nat) :
    cert.p ^ n ≤ cert.q ^ n * (cert.maxWeight * cert.K * countAv25314 (n + cert.K)) := by
  have hchk_u := hchk
  unfold IE25314CanonCert.check at hchk_u
  simp only [Bool.and_eq_true, Nat.ble_eq] at hchk_u
  obtain ⟨⟨⟨⟨⟨⟨hK1, hK_inf0⟩, _⟩, _⟩, _⟩, hroot_ok⟩, _⟩ := hchk_u
  have hK_inf : cert.K + 1 < INF25314 := by omega
  cases hroot : cert.tree.get cert.rootIdx with
  | none => rw [hroot] at hroot_ok; simp at hroot_ok
  | some root =>
    rw [hroot] at hroot_ok
    simp only [Bool.and_eq_true, rawState25314Eq_iff, Nat.ble_eq] at hroot_ok
    obtain ⟨hroot_st, hroot_w⟩ := hroot_ok
    obtain ⟨hnd_paths, hpath_spec, hcw⟩ := certPathsCanon25314_spec hchk n cert.rootIdx root hroot
    let paths := certPaths cert.tree n cert.rootIdx
    have hsum_le : ((paths.map fun pr => nodeWeightCanon25314 cert.tree pr.2).sum) ≤
        paths.length * cert.maxWeight := by
      have hm_len : (paths.map fun pr => nodeWeightCanon25314 cert.tree pr.2).length = paths.length :=
        List.length_map _
      rw [← hm_len]
      apply sum_le_length_mul_const_c25
      intro w hw
      rw [List.mem_map] at hw
      obtain ⟨⟨mvs, endIdx⟩, hmem, rfl⟩ := hw
      obtain ⟨_, endNode, hg_end, _, _, hw_max, _⟩ := hpath_spec mvs endIdx hmem
      simpa [nodeWeightCanon25314, hg_end] using hw_max
    let targetSpace : List (Nat × List Nat) :=
      (List.range' 1 cert.K).flatMap fun r =>
        (avoidsPerms25314 (n + r)).map fun perm => (r, perm)
    have htarget_len : targetSpace.length ≤ cert.K * countAv25314 (n + cert.K) := by
      have hf := flatMap_length_le (B := countAv25314 (n + cert.K)) (List.range' 1 cert.K)
        (fun r => (avoidsPerms25314 (n + r)).map fun perm => (r, perm))
        (fun r hr => by
          rw [List.length_map, List.mem_range'] at *
          exact countAv25314_mono_c25 (by omega))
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
    have hraw_of_canon : ∀ (mvs : List Move25314) (endSt : RawState25314),
        1 ≤ endSt.m →
        canonRunPrefix25314 cert.K initRawState25314 mvs = some endSt →
        rawAcceptsFrom cert.K initRawState25314 (mvs ++ closeAllMoves endSt.m) = true := by
      intro mvs endSt hm_pos hrun
      have hacc_c := canonAccepts25314_of_canonRunPrefix mvs initRawState25314 endSt hm_pos hrun
      rw [← canon25314_init_eq] at hacc_c
      exact canonAccepts25314_imp_rawAccepts hK_inf initRawState25314_wf hK1 _ hacc_c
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
          avoids25314_of_rawAccepts hK1 hK_inf (hraw_of_canon mvs1 en1.st hm1_pos hrun1)
        obtain ⟨p2, hev2, _⟩ :=
          avoids25314_of_rawAccepts hK1 hK_inf (hraw_of_canon mvs2 en2.st hm2_pos hrun2)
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
      _ ≤ cert.q ^ n * ((paths.map fun pr => nodeWeightCanon25314 cert.tree pr.2).sum) := hcw
      _ ≤ cert.q ^ n * (paths.length * cert.maxWeight) := Nat.mul_le_mul_left (cert.q ^ n) hsum_le
      _ ≤ cert.q ^ n * (targetSpace.length * cert.maxWeight) :=
          Nat.mul_le_mul_left (cert.q ^ n) (Nat.mul_le_mul_right cert.maxWeight hpaths_le_target)
      _ ≤ cert.q ^ n * ((cert.K * countAv25314 (n + cert.K)) * cert.maxWeight) :=
          Nat.mul_le_mul_left (cert.q ^ n) (Nat.mul_le_mul_right cert.maxWeight htarget_len)
      _ = cert.q ^ n * (cert.maxWeight * cert.K * countAv25314 (n + cert.K)) := by
          have : (cert.K * countAv25314 (n + cert.K)) * cert.maxWeight =
              cert.maxWeight * cert.K * countAv25314 (n + cert.K) := by
            rw [Nat.mul_comm _ cert.maxWeight, Nat.mul_assoc]
          rw [this]

/-- **Asymptotic Rational Stanley–Wilf Lower Bound Theorem (`ie25314CanonCert_sound`)**:
If `cert.check = true` and `num / den < cert.p / cert.q` (`0 < den`, `num * cert.q < cert.p * den`),
there exists `N` such that `∀ n ≥ N, num ^ n ≤ den ^ n * countAv25314 n`. -/
theorem ie25314CanonCert_sound (cert : IE25314CanonCert) (hchk : cert.check = true)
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
    unfold IE25314CanonCert.check at hchk_u
    simp only [Bool.and_eq_true, Nat.ble_eq] at hchk_u
    have hp1 : 1 ≤ cert.p := hchk_u.1.1.1.1.2
    have hq1 : 1 ≤ cert.q := hchk_u.1.1.1.2
    have hmw1 : 1 ≤ cert.maxWeight := hchk_u.1.1.2
    have hK1 : 1 ≤ cert.K := hchk_u.1.1.1.1.1.1
    let C := cert.p ^ cert.K * cert.maxWeight * cert.K
    have hC_pos : 1 ≤ C := by
      have hpK : 1 ≤ cert.p ^ cert.K := Nat.one_le_pow cert.K cert.p hp1
      have h1 : 1 ≤ cert.p ^ cert.K * cert.maxWeight := by simpa using Nat.mul_le_mul hpK hmw1
      simpa [C] using Nat.mul_le_mul h1 hK1
    have hall_ge_K : ∀ n : Nat, cert.K ≤ n →
        cert.p ^ n ≤ C * (cert.q ^ n * countAv25314 n) := by
      intro n hnK
      have hcore := ie25314CanonCert_all_n cert hchk (n - cert.K)
      have hn_eq : n - cert.K + cert.K = n := by omega
      rw [hn_eq] at hcore
      have hq_mono : cert.q ^ (n - cert.K) ≤ cert.q ^ n := Nat.pow_le_pow_right hq1 (by omega)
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
    have h2 : (C * cert.q ^ n) * num ^ n ≤ (C * cert.q ^ n) * (den ^ n * countAv25314 n) := by
      calc
        (C * cert.q ^ n) * num ^ n
          = C * num ^ n * cert.q ^ n := by
            rw [Nat.mul_assoc, Nat.mul_comm (cert.q ^ n) (num ^ n), ← Nat.mul_assoc]
        _ ≤ cert.p ^ n * den ^ n := h1
        _ ≤ (C * (cert.q ^ n * countAv25314 n)) * den ^ n := Nat.mul_le_mul_right (den ^ n) hcore_n
        _ = (C * cert.q ^ n) * (den ^ n * countAv25314 n) := by
            rw [← Nat.mul_assoc C (cert.q ^ n), Nat.mul_assoc (C * cert.q ^ n),
                Nat.mul_comm (countAv25314 n) (den ^ n)]
    have hpos_Cq : 0 < C * cert.q ^ n := by
      have hqn : 1 ≤ cert.q ^ n := Nat.one_le_pow n cert.q hq1
      have hm_pos : 1 ≤ C * cert.q ^ n := by simpa using Nat.mul_le_mul hC_pos hqn
      omega
    exact Nat.le_of_mul_le_mul_left h2 hpos_Cq

end Stats.Permutations
