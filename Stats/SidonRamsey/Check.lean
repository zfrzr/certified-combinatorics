import Stats.SidonRamsey.Statement

/-!
# Sidon–Ramsey numbers: the trace checker (computable part)

`check n k M refl data = true` is meant to certify `¬ HasSplit n k`; soundness is proved in
`Stats.SidonRamsey.Sound`. The checker follows the packing-tree argument of the paper
(full classes = Sidon `M`-subsets in key order, profiles of the slack `kM - n`, prunes P0/P2/P3/P4/P5,
clique enumeration, leaves decided by an exact search) and reads the tree from `data`, a decoded
`pack_v3 --trace` file. It trusts nothing in `data`: every record is re-verified, and a wrong record
only makes the checker return `false`.

Sets of points are bit masks (`Nat`, bit `x` = point `x`).
-/

namespace Stats.SidonRamsey

/-! ## Bit masks -/

/-- Universe of bit positions; all points are `< W`. -/
def W : Nat := 128
/-- The mask of the single point `x`. -/
def bit (x : Nat) : Nat := 1 <<< x
/-- The points of `S` below `W`, increasing. -/
def elems (S : Nat) : List Nat := (List.range W).filter S.testBit
def card (S : Nat) : Nat := (elems S).length
def disj (a b : Nat) : Bool := a &&& b == 0
/-- `a \ b`. -/
def sdiff (a b : Nat) : Nat := a ^^^ (a &&& b)
def ofList (l : List Nat) : Nat := l.foldr (fun x m => bit x ||| m) 0
/-- `{1, …, n}`. -/
def allMask (n : Nat) : Nat := ofList ((List.range n).map (· + 1))
def lowest (S : Nat) : Nat := (elems S).headD 0
def highest (S : Nat) : Nat := (elems S).getLastD 0
/-- `{n + 1 - x : x ∈ S}`. -/
def reflMask (n S : Nat) : Nat := ofList ((elems S).map (n + 1 - ·))

/-! ## Sidon sets by depth-first search -/

/-- Add the differences `p - c`, `c ∈ cur`, to the difference mask `D`. -/
def addDiffs (p : Nat) (cur : List Nat) (D : Nat) : Nat := cur.foldl (fun D c => D ||| bit (p - c)) D
/-- No difference `p - c`, `c ∈ cur`, is already in `D`. -/
def fresh (p : Nat) (cur : List Nat) (D : Nat) : Bool := cur.all (fun c => !D.testBit (p - c))

/-- `gl good f a t`: a lower bound for the sum of `t` distinct numbers `≥ a` that are all `good`
(the sum of the `t` smallest such numbers, while the fuel `f` lasts). -/
def gl (good : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, a, t => t * a
  | _ + 1, _, 0 => 0
  | f + 1, a, t + 1 => if good a then a + gl good f (a + 1) t else gl good f (a + 1) (t + 1)

/-- Lower bound for the sum of `t` distinct positive differences not in `D`. -/
def gapLB (D t : Nat) : Nat := gl (fun d => !D.testBit d) W 1 t

/-- All ways to extend `cur` (chosen points, decreasing, nonempty; `D` = mask of their differences) by `t`
more points of `pts` (increasing, all above `cur`, all `≤ maxPt`) to a Sidon set. `len = pts.length`.
Prunes: not enough points left; the `t` new gaps are distinct differences not in `D`, so the last point is
at least `head cur + gapLB D t`. -/
def enumS (maxPt : Nat) : (pts : List Nat) → (len t : Nat) → (cur : List Nat) → (D : Nat) →
    List (List Nat)
  | _, _, 0, cur, _ => [cur]
  | [], _, _ + 1, _, _ => []
  | p :: ps, len, t + 1, cur, D =>
    if len < t + 1 || cur.headD 0 + gapLB D (t + 1) > maxPt then [] else
    (if fresh p cur D then enumS maxPt ps (len - 1) t (p :: cur) (addDiffs p cur D) else []) ++
      enumS maxPt ps (len - 1) (t + 1) cur D

/-- All Sidon `t`-subsets of the mask `A` with least element `q` (`q ∈ A` assumed), as masks. -/
def sidonWithMin (A q t : Nat) : List Nat :=
  match t with
  | 0 => []
  | t + 1 =>
    let pts := (elems A).filter (q < ·)
    (enumS (highest A) pts pts.length t [q] 0).map ofList

/-- All Sidon `t`-subsets of `[n]` containing `1`, as masks. -/
def rulers (n t : Nat) : List Nat := sidonWithMin (allMask n) 1 t

/-- All Sidon `t`-subsets of `[n]`: the translates of `rulers n t`. -/
def sidonOfSize (n t : Nat) : List Nat :=
  (rulers n t).flatMap fun T => (List.range (n - highest T + 1)).map (T <<< ·)

/-! ## Leaves: can `R` be split into Sidon sets of the sizes `need`? -/

/-- `feas f R need = false` certifies that `R` has no split into Sidon sets of sizes `need` (all sizes
positive): the class containing `lowest R` is one of the Sidon sets listed by `sidonWithMin`.
Fuel `f ≥ need.length`; running out of fuel answers `true` ("not refuted"). -/
def feas : Nat → Nat → List Nat → Bool
  | _, R, [] => R == 0
  | 0, _, _ :: _ => true
  | f + 1, R, need@(_ :: _) =>
    if R == 0 then false else
    let q := lowest R
    need.eraseDups.any fun t => (sidonWithMin R q t).any fun X => feas f (sdiff R X) (need.erase t)

/-! ## Full classes -/

/-- A full class: mask, least and largest point. -/
structure FS where
  m : Nat
  lo : Nat
  hi : Nat
deriving Repr, DecidableEq

def FS.span (f : FS) : Nat := f.hi - f.lo
def toFS (S : Nat) : FS := ⟨S, lowest S, highest S⟩
/-- The key order `(span, mask)`. -/
def keyLt (a b : FS) : Bool := a.span < b.span || (a.span == b.span && a.m < b.m)
def keyLe (a b : Nat) : Bool :=
  let sa := highest a - lowest a; let sb := highest b - lowest b
  sa < sb || (sa == sb && a ≤ b)

/-- `lo`/`hi` are the least/largest points of `m`, inside `[1, n]`. -/
def fsOK (n : Nat) (f : FS) : Bool :=
  f.m.testBit f.lo && f.m.testBit f.hi && 1 ≤ f.lo && f.lo ≤ f.hi && f.hi ≤ n &&
    f.m >>> (f.hi + 1) == 0 && f.m % (2 ^ f.lo) == 0

def sortedKey : List FS → Bool
  | a :: b :: l => keyLt a b && sortedKey (b :: l)
  | _ => true

/-- Merge (fuel-bounded, structural; the result is always a permutation of `a ++ b`). -/
def mergeF {α} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, a@(_ :: _), [] => a
  | f + 1, x :: xs, y :: ys =>
    if le x y then x :: mergeF le f xs (y :: ys) else y :: mergeF le f (x :: xs) ys

/-- Merge sort (fuel = recursion depth; any result is a permutation, sortedness is checked separately). -/
def msortF {α} (le : α → α → Bool) : Nat → List α → List α
  | 0, l => l
  | f + 1, l =>
    match l with
    | [] => []
    | [x] => [x]
    | _ =>
      let h := l.length / 2
      mergeF le l.length (msortF le f (l.take h)) (msortF le f (l.drop h))

/-- All Sidon `M`-subsets of `[n]` in key order. -/
def fulls (n M : Nat) : List FS := ((msortF keyLe 64 (sidonOfSize n M))).map toFS

/-! ## Bounds at a packing node (layer-cake sums) -/

/-- `∑_{t < B} g t`. -/
def sumBelow : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | B + 1, g => sumBelow B g + g B

/-- Sum of the `r` smallest values `f w`, `w ∈ ws` (when `ws.length ≥ r`). -/
def lowSum {α} (B r : Nat) (f : α → Nat) (ws : List α) : Nat :=
  sumBelow B fun t => r - min r (ws.countP (fun w => f w ≤ t))
/-- Sum of the `r` largest values `f w`, `w ∈ ws` (when `ws.length ≥ r`, values `≤ B`). -/
def topSum {α} (B r : Nat) (f : α → Nat) (ws : List α) : Nat :=
  sumBelow B fun t => min r (ws.countP (fun w => t < f w))

def minMask (P : List FS) : Nat := P.foldr (fun c m => bit c.lo ||| m) 0
def maxMask (P : List FS) : Nat := P.foldr (fun c m => bit c.hi ||| m) 0
/-- For each minimum (first occurrence in list order), the span of its first candidate. -/
def leastSpans (P : List FS) : List (Nat × Nat) :=
  (P.foldl (fun (acc : Nat × List (Nat × Nat)) c =>
    if acc.1.testBit c.lo then acc else (acc.1 ||| bit c.lo, (c.lo, c.span) :: acc.2)) (0, [])).2

structure Bounds where
  nmin : Nat
  nmax : Nat
  bot : Nat
  top : Nat
  low : Nat

def bounds (n : Nat) (P : List FS) (r : Nat) : Bounds :=
  let mins := elems (minMask P); let maxs := elems (maxMask P)
  { nmin := mins.length, nmax := maxs.length,
    bot := lowSum (n + 1) r id mins, top := topSum (n + 1) r id maxs,
    low := lowSum (n + 1) r Prod.snd (leastSpans P) }

def Bounds.p2 (b : Bounds) (r : Nat) : Bool := b.nmin < r || b.nmax < r

/-! ## Trace records -/

inductive Rec where
  | leaf
  | p0
  | p2
  | p3
  | p4
  | p5 (cover : List Nat)
  | clique (budgeted : Bool)
  | br (kids : List Rec)
deriving Repr, Inhabited

/-- Per-profile data: `need` = sizes of the short classes (all positive), `NF0` full classes. -/
structure Ctx where
  n : Nat
  all : Nat
  need : List Nat
  sumT : Nat

def Ctx.leafNo (c : Ctx) (R : Nat) : Bool := !feas c.need.length R c.need

/-! ## Clique enumeration: all leaves below a node, every one refuted -/

/-- One level of the clique enumeration: choose the next set `x` from `P`; `sub Q left' R'` handles the
remaining `rem - 1` sets from `Q` (the later sets disjoint from `x` and short enough). -/
def cliqueIter (rem : Nat) (sub : List FS → Nat → Nat → Bool) (left R : Nat) : List FS → Bool
  | [] => true
  | x :: rest =>
    if x.span * rem > left then true else
    let lim := left - (rem - 1) * x.span
    let Q := (rest.takeWhile (·.span ≤ lim)).filter (fun y => disj x.m y.m)
    (Q.length < rem - 1 || sub Q (left - x.span) (sdiff R x.m)) && cliqueIter rem sub left R rest

/-- `rem` more sets from `P` (list order), span sum `≤ left`, points `R` left: every leaf refuted. -/
def cliqueOK (c : Ctx) : Nat → List FS → Nat → Nat → Bool
  | 0, _, _, _ => false
  | 1, P, _, R => P.all fun x => c.leafNo (sdiff R x.m)
  | rem + 2, P, left, R =>
    let go (left : Nat) : Bool :=
      cliqueIter (rem + 2) (fun Q l R' => cliqueOK c (rem + 1) Q l R') left R P
    if rem + 2 ≥ 3 then
      let b := bounds c.n P (rem + 2)
      if b.p2 (rem + 2) then true else
      let left := min left (b.top - b.bot)
      if b.low > left then true else go left
    else go left

/-! ## Packing nodes -/

/-- P5: `cover` (bit 7 = side) has fewer than `NF` vertices and covers every edge `(lo, hi)`. -/
def coverOK (P : List FS) (NF : Nat) (cover : List Nat) : Bool :=
  cover.length < NF && P.all fun x => cover.contains x.lo || cover.contains (x.hi + 128)

mutual
/-- The record `r` at the node with candidates `cand` (key order, disjoint from `U`), covered points `U`,
`NF` full classes still to choose: `true` certifies that the node has no completion. -/
def nodeOK (c : Ctx) (cand : List FS) (U NF : Nat) : Rec → Bool
  | .leaf => NF == 0 && c.leafNo (sdiff c.all U)
  | .p0 => 0 < NF && cand.length < NF
  | .p2 => 0 < NF && (bounds c.n cand NF).p2 NF
  | .p3 => 0 < NF && (let b := bounds c.n cand NF; !b.p2 NF && b.low > b.top - b.bot)
  | .p4 => 0 < NF && card (sdiff (sdiff c.all U) (cand.foldr (fun x m => x.m ||| m) 0)) > c.sumT
  | .p5 cover => 0 < NF && coverOK cand NF cover
  | .clique budgeted =>
    0 < NF &&
    (if budgeted then
      (let b := bounds c.n cand NF
       !b.p2 NF &&
       (let budget := b.top - b.bot
        match cand with
        | [] => true
        | x0 :: _ =>
          let list := cand.takeWhile fun y => x0.span * (NF - 1) + y.span ≤ budget
          list.length < NF || cliqueOK c NF list budget (sdiff c.all U)))
    else cand.length < NF || cliqueOK c NF cand (NF * c.n) (sdiff c.all U))
  | .br kids =>
    0 < NF && (let b := bounds c.n cand NF; !b.p2 NF && brOK c U NF (b.top - b.bot) cand kids)
/-- Children of a branch node: the candidates `x` with `NF * span x ≤ budget`, in order. -/
def brOK (c : Ctx) (U NF budget : Nat) : List FS → List Rec → Bool
  | [], [] => true
  | [], _ :: _ => false
  | x :: _, [] => NF * x.span > budget
  | x :: rest, r :: rs =>
    NF * x.span ≤ budget &&
      nodeOK c (rest.filter fun y => disj x.m y.m) (U ||| x.m) (NF - 1) r && brOK c U NF budget rest rs
end

/-! ## Profiles and the whole check -/

/-- Partitions of `s` into at most `k` parts, each `≤ mp`, nonincreasing; largest first part first. -/
def partitions : Nat → Nat → Nat → List (List Nat)
  | s, mp, k =>
    if s = 0 then [[]] else
    match k with
    | 0 => []
    | k + 1 => ((List.range (min s mp)).reverse.map (· + 1)).flatMap
        fun p => (partitions (s - p) p k).map (p :: ·)

/-- Root children (= tasks): candidates within the budget, with `S ≤ refl S` if `refl`. -/
def rootKids (n NF budget : Nat) (refl : Bool) : List FS → List (FS × List FS)
  | [] => []
  | x :: rest =>
    if NF * x.span > budget then [] else
    let tl := rootKids n NF budget refl rest
    if !refl || decide (x.m ≤ reflMask n x.m) then (x, rest) :: tl else tl

def profileOK (n k M : Nat) (refl : Bool) (fl : List FS) (p : List Nat) (root : Rec)
    (tasks : List Rec) : Bool :=
  let NF := k - p.length
  let need := (p.map (M - ·)).filter (0 < ·)
  let c : Ctx := ⟨n, allMask n, need, need.foldl (· + ·) 0⟩
  match root with
  | .br [] =>
    0 < NF && (let b := bounds n fl NF
      !b.p2 NF &&
      (let kids := rootKids n NF (b.top - b.bot) refl fl
       kids.length == tasks.length &&
       (kids.zip tasks).all fun ((x, rest), t) =>
         nodeOK c (rest.filter fun y => disj x.m y.m) x.m (NF - 1) t))
  | .br (_ :: _) => false
  | .clique _ => false
  | r => tasks.isEmpty && nodeOK c fl 0 NF r

/-- The whole check. `data`: for each profile, its root record and its task records (task order). -/
def check (n k M : Nat) (refl : Bool) (data : List (List Nat × Rec × List Rec)) : Bool :=
  n ≤ 126 && (rulers n (M + 1)).isEmpty &&
  (k * M < n ||
    (let fl := fulls n M
     sortedKey fl && fl.all (fsOK n) &&
     (partitions (k * M - n) M k).all fun p =>
       match data.find? (·.1 == p) with
       | some (_, root, tasks) => profileOK n k M refl fl p root tasks
       | none => false))

end Stats.SidonRamsey
