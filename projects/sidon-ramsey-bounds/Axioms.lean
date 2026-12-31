import Stats.SidonRamsey.Window
import Stats.SidonRamsey.Split189
import Stats.SidonRamsey.Split218
import Stats.SidonRamsey.Split247
import Stats.SidonRamsey.Split276
import Stats.SidonRamsey.Split301
import Stats.SidonRamsey.Split334
import Stats.SidonRamsey.Split361
import Stats.SidonRamsey.Split423
import Stats.SidonRamsey.Split464

/-!
Every theorem below should depend only on Lean 4's three standard axioms
`[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `Lean.ofReduceBool`).

Run after `lake build SidonRamseyBounds`:
  lake env lean projects/sidon-ramsey-bounds/Axioms.lean
-/

-- Lower bounds: SR(13) >= 190, SR(14) >= 219, SR(15) >= 248, SR(16) >= 277, SR(17) >= 302, SR(18) >= 335, SR(19) >= 362,
-- SR(21) >= 424, SR(22) >= 465.
#print axioms Stats.SidonRamsey.hasSplit_189_13
#print axioms Stats.SidonRamsey.hasSplit_218_14
#print axioms Stats.SidonRamsey.hasSplit_247_15
#print axioms Stats.SidonRamsey.hasSplit_276_16
#print axioms Stats.SidonRamsey.hasSplit_301_17
#print axioms Stats.SidonRamsey.hasSplit_334_18
#print axioms Stats.SidonRamsey.hasSplit_361_19
#print axioms Stats.SidonRamsey.hasSplit_423_21
#print axioms Stats.SidonRamsey.hasSplit_464_22
-- The upper bounds of Agustin (doi 10.5281/zenodo.25168537): SR(13) <= 228, SR(14) <= 262, SR(15) <= 298, SR(17) <= 376, SR(20) <= 510.
#print axioms Stats.SidonRamsey.not_hasSplit_228_13
#print axioms Stats.SidonRamsey.not_hasSplit_262_14
#print axioms Stats.SidonRamsey.not_hasSplit_298_15
#print axioms Stats.SidonRamsey.not_hasSplit_376_17
#print axioms Stats.SidonRamsey.not_hasSplit_510_20
