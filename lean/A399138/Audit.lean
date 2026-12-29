-- Axiom audit for all core theorems, upper bounds, end-to-end proofs, and witnesses.
-- Zero `sorryAx` allowed anywhere. Pure-kernel modules (`Defs`, `SubsetCover`) must use
-- ONLY standard Lean 4 axioms (`propext`, `Quot.sound`, `Classical.choice`).

import A399138.Defs
import A399138.SubsetCover
import A399138.Witnesses
import A399138.PatternsN8N9

-- Pure standard axioms (NO Lean.ofReduceBool, NO sorryAx)
#print axioms A399138.lemma1_upper_bound
#print axioms A399138.lemma2_collinear_iff_ratio
#print axioms A399138.lemma2_affine_image_forbidden
#print axioms A399138.ub_n8
#print axioms A399138.ub_n9
#print axioms A399138.ub_n10
#print axioms A399138.ub_n11
#print axioms A399138.ub_n12

-- End-to-end n = 8, 9 bounds (uses native_decide for finite layer-tuple checks; ZERO sorryAx)
#print axioms A399138.a8_le_124_from_L8
#print axioms A399138.a9_le_157_from_L9

-- Witnesses and positive control (uses native_decide for O(k^2 log k) sort checks; ZERO sorryAx)
#print axioms A399138.witness12_valid
#print axioms A399138.witness16_valid
#print axioms A399138.sharp9_valid
#print axioms A399138.sharp12_valid
#print axioms A399138.existsPat0134_n9_pos_control
