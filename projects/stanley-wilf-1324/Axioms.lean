module

import Stats.Permutations.Pattern1324.Defs
import Stats.Permutations.Pattern1324.Staircase
import Stats.Permutations.Pattern1324.DominoInjection
import Stats.Permutations.Pattern1324.ShuffleAutomaton
import Stats.Permutations.Pattern1324.CertTrack1K4
import Stats.Permutations.Pattern1324.CertBudgetM2K3

/-!
Verify that the principal theorems depend only on Lean 4's three standard axioms
`[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `Lean.ofReduceBool`).

Run after `LEAN_NUM_THREADS=2 lake build StanleyWilf1324 StanleyWilf1324Certs`:
  LEAN_NUM_THREADS=2 lake env lean projects/stanley-wilf-1324/Axioms.lean
-/

open Stats.Permutations

-- Shared core permutation library (`Stats/Permutations/Basic.lean`)
#print axioms allPerms_nodup
#print axioms mem_allPerms_iff
#print axioms length_le_of_injOn
#print axioms isPerm_skewSum

-- Classical 1324-avoiding permutations (`Av(1324)`, Constant 30a): greedy staircase colouring,
-- M = 2 Budgeted-Extrema Shuffle Theorem, domino injection, and in-kernel Collatz-Wielandt certificates
#print axioms avoids1324B_eq_true_iff
#print axioms countAv1324_0
#print axioms countAv1324_1
#print axioms countAv1324_2
#print axioms countAv1324_3
#print axioms countAv1324_4
#print axioms countAv1324_5
#print axioms countAv1324_6
#print axioms countAv1324_mul_le
#print axioms greedyGrid_isStaircaseColoured
#print axioms budgetExtrema_theorem
#print axioms wordBudgetValidM2_valueWordM2
#print axioms threatAcceptsM2_valueWordM2
#print axioms threatAcceptsM2_greedyGrid
#print axioms encodeDomino_isDomino
#print axioms dominoBlueTapeM2_noB1B2
#print axioms dominoRedTapeM2_noR2R1
#print axioms encodeDomino_valChi_injective
#print axioms countAv1324_le_sum_domino_shufflesM2
#print axioms ShuffleCert1324.domino_shuffles_bound
#print axioms ShuffleCert1324.weighted_countAv1324_bound
#print axioms certTrack1K4_valid
#print axioms countAv1324_weighted_bound_Track1K4
#print axioms track1_cubic_neg_Track1K4
#print axioms certBudgetM2K3_valid
#print axioms countAv1324_weighted_bound_BudgetM2K3
