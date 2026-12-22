module

import Stats.Permutations.SimpleS5
import Stats.Permutations.Pattern25314.Defs
import Stats.Permutations.Pattern25314.LowerBound
import Stats.Permutations.Pattern25314.Canon
import Stats.Permutations.Pattern25314.CertK5
import Stats.Permutations.Pattern25314.CertCanonK6
import Stats.Permutations.Pattern31524.Defs
import Stats.Permutations.Pattern31524.LowerBound
import Stats.Permutations.Pattern31524.Canon
import Stats.Permutations.Pattern31524.CertK5
import Stats.Permutations.Pattern31524.CertCanonK6

/-!
Verify that every exported theorem depends only on Lean 4's three standard axioms
`[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `Lean.ofReduceBool`).

Run after `lake build Simple5`:
  lake env lean projects/stanley-wilf-25314-31524/Axioms.lean
-/

open Stats.Permutations

-- Shared core permutation library and supermultiplicative limit amplification (`Stats/Permutations/Basic.lean`)
#print axioms allPerms_nodup
#print axioms mem_allPerms_iff
#print axioms length_le_of_injOn
#print axioms two_mul_pow_le_succ_pow
#print axioms poly_le_pow2

-- Simple length-5 classification, D_4 symmetries, wreath-closure, and series inversion
#print axioms isSimplePerm5_iff
#print axioms simplePerms5_length
#print axioms countAv41352_eq_countAv25314
#print axioms countAv42513_eq_countAv31524
#print axioms countAv24153_eq_countAv31524
#print axioms avoids25314_inflate
#print axioms avoids31524_inflate
#print axioms polyCompCoeff_unique

-- Simple length-5 pattern 25314 (certified K=5 RAW and K=6 CANON lower bounds L(25314) > 9.522400593)
#print axioms avoids25314B_eq_true_iff
#print axioms countAv25314_0
#print axioms countAv25314_1
#print axioms countAv25314_2
#print axioms countAv25314_3
#print axioms countAv25314_4
#print axioms countAv25314_5
#print axioms countAv25314_6
#print axioms countAv25314_mul_le
#print axioms evalSlots_inj
#print axioms rawStep25314_preserves_simulates
#print axioms avoids25314_of_rawAccepts
#print axioms ie25314Cert_all_n
#print axioms ie25314Cert_sound
#print axioms cert25314_K5_valid
#print axioms countAv25314_all_n_K5
#print axioms stanleyWilf_25314_lower_K5
#print axioms stanleyWilf_25314_ge_8_843729552
#print axioms canonAccepts25314_imp_rawAccepts
#print axioms ie25314CanonCert_all_n
#print axioms ie25314CanonCert_sound
#print axioms cert25314_canon_K6_valid
#print axioms countAv25314_all_n_canon_K6
#print axioms stanleyWilf_25314_lower_canon_K6
#print axioms stanleyWilf_25314_ge_9_522400593

-- Simple length-5 pattern 31524 ~= 35142 (certified K=5 RAW and K=6 CANON lower bounds L(31524) > 9.911025335)
#print axioms avoids31524B_eq_true_iff
#print axioms countAv31524_0
#print axioms countAv31524_1
#print axioms countAv31524_2
#print axioms countAv31524_3
#print axioms countAv31524_4
#print axioms countAv31524_5
#print axioms countAv31524_6
#print axioms countAv31524_mul_le
#print axioms countAv31524_le_succ
#print axioms avoids35142B_eq_true_iff
#print axioms countAv35142_eq_countAv31524
#print axioms mapDiv_le_iff_le_slotSrc
#print axioms rawStep35142_preserves_simulates
#print axioms avoids35142_of_rawAccepts
#print axioms ie35142Cert_all_n
#print axioms ie35142Cert_sound
#print axioms cert31524_K5_valid
#print axioms countAv31524_all_n_K5
#print axioms stanleyWilf_31524_lower_K5
#print axioms stanleyWilf_31524_ge_9_174621554
#print axioms canonAccepts35142_imp_rawAccepts
#print axioms ie35142CanonCert_all_n
#print axioms ie35142CanonCert_sound
#print axioms cert31524_canon_K6_valid
#print axioms countAv31524_all_n_canon_K6
#print axioms stanleyWilf_31524_lower_canon_K6
#print axioms stanleyWilf_31524_ge_9_911025335
