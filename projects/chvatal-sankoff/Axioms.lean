module

import Stats.Sequences.LCS.Defs
import Stats.Sequences.LCS.Basic
import Stats.Sequences.Sum
import Stats.Sequences.Expected
import Stats.Sequences.RowAutomaton.Sound
import Stats.Sequences.RowAutomaton.DiagLimit
import Stats.Sequences.RowAutomaton.Check
import Stats.Sequences.RowAutomaton.Fast
import Stats.Sequences.CornerAutomaton.Sound
import Stats.Sequences.CornerAutomaton.Fast
import Stats.Sequences.CornerAutomaton.Eager
import Stats.Sequences.CornerAutomaton.EagerFast
import Stats.Sequences.CornerAutomaton.KaryDiagLimit
import Stats.Sequences.CornerAutomaton.KarySound
import Stats.Sequences.CornerAutomaton.KaryFast
import Stats.Sequences.CornerAutomaton.C8
import Stats.Sequences.CornerAutomaton.E8
import Stats.Sequences.CornerAutomaton.K3W6
import Stats.Sequences.CornerAutomaton.K4W6
import Stats.Sequences.CornerAutomaton.C12
import Stats.Sequences.CornerAutomaton.E12

/-!
Verify that every main theorem depends only on Lean 4's three standard axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`).

Run after `lake build ChvatalSankoff ChvatalSankoffCerts`:
  lake env lean projects/chvatal-sankoff/Axioms.lean
-/

open Stats.Sequences

-- LCS & string-sum foundations
#print axioms length_le_lcs
#print axioms lcs_spec_exists
#print axioms lcs_comm
#print axioms lcs_append_append_ge
#print axioms lcs_change_one
#print axioms sumStr_append
#print axioms total_superadditive

-- Rational fourth-moment limit bridges
#print axioms diagTotal_fourth_bound
#print axioms asymptotic_total_lower_of_diag_bound
#print axioms diagTotalK_fourth_bound
#print axioms asymptotic_total_lower_of_diag_bound_k

-- Corner automaton soundness, symmetries, & kernel checkers
#print axioms CornerCert.lower
#print axioms CornerCert.asymptotic_total_lower
#print axioms cornerStep_of_zeroLead1s
#print axioms cornerCert_of_checkF
#print axioms start_of_cornerCheckF
#print axioms EagerCornerCert.toCornerCert
#print axioms EagerCornerCert.lower
#print axioms EagerCornerCert.asymptotic_total_lower
#print axioms eagerCornerStep_of_zeroLead1s
#print axioms eagerCornerCert_of_checkF
#print axioms KaryCornerCert.lower
#print axioms KaryCornerCert.asymptotic_total_lower
#print axioms karyCornerStep_perm
#print axioms karyCornerStep_swap
#print axioms karyCornerStep_of_zeroLead1s
#print axioms karyCornerCert_of_checkF
#print axioms start_of_karyCheckF

-- Single-step binary corner instances
#print axioms C8.lower_bound
#print axioms C8.asymptotic_lower
#print axioms C12.lower_bound
#print axioms C12.asymptotic_lower

-- Eager-contraction binary corner instances
#print axioms E8.lower_bound
#print axioms E8.asymptotic_lower
#print axioms E12.lower_bound
#print axioms E12.asymptotic_lower

-- k-ary corner instances (k = 3, 4)
#print axioms K3W6.lower_bound
#print axioms K3W6.asymptotic_lower
#print axioms K4W6.lower_bound
#print axioms K4W6.asymptotic_lower
