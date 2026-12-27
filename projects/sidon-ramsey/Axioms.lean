import Stats.SidonRamsey.Check
import Stats.SidonRamsey.Root
import Stats.SidonRamsey.Small
import Stats.SidonRamsey.Split121
import Stats.SidonRamsey.Split141
import Stats.SidonRamsey.Split142
import Stats.SidonRamsey.Split143
import Stats.SidonRamsey.Split144
import Stats.SidonRamsey.Split145
import Stats.SidonRamsey.Split165
import Stats.SidonRamsey.Split166
import Stats.SidonRamsey.Split167
import Stats.SidonRamsey.Rules.CostRule
import Stats.SidonRamsey.Rules.Limits
import Stats.SidonRamsey.Rules.Direct
import Stats.SidonRamsey.Rules.TwoClass
import Stats.SidonRamsey.Rules.SmallNode
import Stats.SidonRamsey.Rules.Endpoints
import Stats.SidonRamsey.Rules.Floor
import Stats.SidonRamsey.Rules.ShortestFirst

/-!
Every theorem below should depend only on Lean 4's three standard axioms
`[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `Lean.ofReduceBool`).

Run after `lake build SidonRamsey`:
  lake env lean projects/sidon-ramsey/Axioms.lean
-/

-- The checker is sound, and it accepts the certificates of [8] (k = 2) and [15] (k = 3).
#print axioms Stats.SidonRamsey.check_sound
#print axioms Stats.SidonRamsey.no_split_8_2
#print axioms Stats.SidonRamsey.no_split_15_3
-- Lower bounds: SR(10) >= 122 and SR(11) >= 142, ..., 146.
#print axioms Stats.SidonRamsey.hasSplit_121_10
#print axioms Stats.SidonRamsey.hasSplit_141_11
#print axioms Stats.SidonRamsey.hasSplit_142_11
#print axioms Stats.SidonRamsey.hasSplit_143_11
#print axioms Stats.SidonRamsey.hasSplit_144_11
#print axioms Stats.SidonRamsey.hasSplit_145_11
#print axioms Stats.SidonRamsey.hasSplit_165_12
#print axioms Stats.SidonRamsey.hasSplit_166_12
#print axioms Stats.SidonRamsey.hasSplit_167_12
-- The search rules of the paper, for every n.
#print axioms Stats.SidonRamsey.search_complete
#print axioms Stats.SidonRamsey.cost_rule
#print axioms Stats.SidonRamsey.exists_limits_iff
#print axioms Stats.SidonRamsey.greedyPick_total
#print axioms Stats.SidonRamsey.total_one_size
#print axioms Stats.SidonRamsey.total_two_sizes_first
#print axioms Stats.SidonRamsey.total_two_sizes_second
#print axioms Stats.SidonRamsey.isSidon_union_iff
#print axioms Stats.SidonRamsey.mem_direct
#print axioms Stats.SidonRamsey.assign_complete
#print axioms Stats.SidonRamsey.small_complete
#print axioms Stats.SidonRamsey.cost_rule_small
#print axioms Stats.SidonRamsey.endpoint_filter_sets
#print axioms Stats.SidonRamsey.Family.lookahead
#print axioms Stats.SidonRamsey.Family.held_shift
#print axioms Stats.SidonRamsey.Family.held_pair
#print axioms Stats.SidonRamsey.floorW_le
#print axioms Stats.SidonRamsey.not_isPart_of_lt_floor
#print axioms Stats.SidonRamsey.full_le_of_floor
#print axioms Stats.SidonRamsey.sf_iff
#print axioms Stats.SidonRamsey.sf_sidonSubs_iff
