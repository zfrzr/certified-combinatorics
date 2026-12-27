/-!
# Sidon–Ramsey numbers: statement

Core Lean only. A set `P ⊆ ℕ` is *Sidon* if all pairwise sums `a + b` (with `a ≤ b` in `P`) are
distinct. `HasSplit n k` says that `[n] = {1, …, n}` can be split into `k` Sidon sets (empty classes
allowed): a colouring `col` of `[n]` by `k` colours whose colour classes are all Sidon.
The Sidon–Ramsey number `SR(k)` is the least `n` with `¬ HasSplit n k`.
-/

namespace Stats.SidonRamsey

/-- `P` is a Sidon set: `a + b = c + d` with `a, b, c, d ∈ P` forces `{a, b} = {c, d}`. -/
def IsSidon (P : Nat → Prop) : Prop :=
  ∀ a b c d, P a → P b → P c → P d → a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- `[n]` has a partition into `k` Sidon sets (empty classes allowed). -/
def HasSplit (n k : Nat) : Prop :=
  ∃ col : Nat → Nat, (∀ x, 1 ≤ x → x ≤ n → col x < k) ∧
    ∀ c, IsSidon (fun x => 1 ≤ x ∧ x ≤ n ∧ col x = c)

end Stats.SidonRamsey
