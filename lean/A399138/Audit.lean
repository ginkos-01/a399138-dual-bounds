-- Axiom audit for all core theorems, upper bounds, end-to-end proofs, and witnesses.
-- Zero `sorryAx` allowed anywhere. Pure-kernel modules (`Defs`, `SubsetCover`, `ThreeAxis`)
-- must use ONLY standard Lean 4 axioms (`propext`, `Quot.sound`, `Classical.choice`).

import A399138.Defs
import A399138.SubsetCover
import A399138.ThreeAxis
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
#print axioms A399138.ub_n13
#print axioms A399138.b3_isometry_preserves_NoThreeInLine
#print axioms A399138.exists_full_slices_of_gt_n_2n_minus_1
#print axioms A399138.centrality_reduction
#print axioms A399138.directional_capacity_bound
#print axioms A399138.directional_reject_of_excess
#print axioms A399138.lfar_case_split_sound
#print axioms A399138.projection_sound_3d

-- End-to-end n = 8, 9 bounds (uses native_decide for finite layer-tuple checks; ZERO sorryAx)
#print axioms A399138.a8_le_124_from_L8
#print axioms A399138.a9_le_157_from_L9

-- Witnesses and positive control (length, bounds, ordering use kernel decide;
-- O(k^2 log k) pair-direction check uses native_decide; ZERO sorryAx)
#print axioms A399138.witness6_len
#print axioms A399138.witness6_valid
#print axioms A399138.witness7_len
#print axioms A399138.witness7_valid
#print axioms A399138.witness8_len
#print axioms A399138.witness8_valid
#print axioms A399138.witness9_len
#print axioms A399138.witness9_valid
#print axioms A399138.witness10_len
#print axioms A399138.witness10_valid
#print axioms A399138.witness11_len
#print axioms A399138.witness11_valid
#print axioms A399138.witness12_len
#print axioms A399138.witness12_valid
#print axioms A399138.witness13_len
#print axioms A399138.witness13_valid
#print axioms A399138.witness14_len
#print axioms A399138.witness14_valid
#print axioms A399138.witness15_len
#print axioms A399138.witness15_valid
#print axioms A399138.witness16_len
#print axioms A399138.witness16_valid
#print axioms A399138.sharp8_len
#print axioms A399138.sharp8_fullHeights
#print axioms A399138.sharp8_valid
#print axioms A399138.sharp9_len
#print axioms A399138.sharp9_fullHeights
#print axioms A399138.sharp9_valid
#print axioms A399138.sharp10_len
#print axioms A399138.sharp10_fullHeights
#print axioms A399138.sharp10_valid
#print axioms A399138.sharp11_len
#print axioms A399138.sharp11_fullHeights
#print axioms A399138.sharp11_valid
#print axioms A399138.sharp12_len
#print axioms A399138.sharp12_fullHeights
#print axioms A399138.sharp12_valid
#print axioms A399138.sharp13_len
#print axioms A399138.sharp13_fullHeights
#print axioms A399138.sharp13_valid
#print axioms A399138.existsPat0134_n9_pos_control
