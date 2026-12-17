module

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/

public import Solution

/-!
# Axiom audit of the whole `ErdosSzekeres33` library

Prints the axioms of every public `theorem` and `lemma` in the import closure of the
root module `ErdosSzekeres33` (`Defs`, `AX5Equiv`, `ConvexLayers`, `CupCapAndValtr`,
`ETVWitnesses`, `Census6`, and the four `Census6*` slice modules). Each line must report only a subset of
`[propext, Classical.choice, Quot.sound]`.
-/

-- `ErdosSzekeres33/AX5Equiv.lean` (47 public theorems/lemmas)
#print axioms ErdosSzekeres33.pd3_rot
#print axioms ErdosSzekeres33.pd3_swap23
#print axioms ErdosSzekeres33.pd3_swap12
#print axioms ErdosSzekeres33.IsAlternating.rot2
#print axioms ErdosSzekeres33.IsAlternating.swap12
#print axioms ErdosSzekeres33.IsAlternating.swap13
#print axioms ErdosSzekeres33.altOfOrdered_isAlternating
#print axioms ErdosSzekeres33.thm2_1_reduced_ax5_equiv_full
#print axioms ErdosSzekeres33.litOf_swap23
#print axioms ErdosSzekeres33.ax5Clause_rot
#print axioms ErdosSzekeres33.thm2_1_clause_set_eq
#print axioms ErdosSzekeres33.litVerts_litOf
#print axioms ErdosSzekeres33.litOf_inj_pos
#print axioms ErdosSzekeres33.ax5Clause_inj
#print axioms ErdosSzekeres33.card_fullTuples5
#print axioms ErdosSzekeres33.card_reducedTuples5_mul_three
#print axioms ErdosSzekeres33.thm2_1_clause_card_formula
#print axioms ErdosSzekeres33.thm2_1_clause_counts_n5_n6
#print axioms ErdosSzekeres33.cor1_3_w5_ax5_forces_7gon
#print axioms ErdosSzekeres33.mem_drop_finRange_iff
#print axioms ErdosSzekeres33.cor1_3_64_completions
#print axioms ErdosSzekeres33.cor1_3_geo4_z2_quad
#print axioms ErdosSzekeres33.censusN5_eq_filters
#print axioms ErdosSzekeres33.thm2_2_axiom_hierarchy_n5
#print axioms ErdosSzekeres33.hornerBit_lt
#print axioms ErdosSzekeres33.testBit_hornerBit_zero
#print axioms ErdosSzekeres33.testBit_hornerBit_succ
#print axioms ErdosSzekeres33.mask10Val_lt
#print axioms ErdosSzekeres33.signMap5OfMask_maskOfSignMap5
#print axioms ErdosSzekeres33.ordered4_eq_of_mem
#print axioms ErdosSzekeres33.checkNoConvex4On5_of_no4
#print axioms ErdosSzekeres33.thm2_2_es_geo4_4_le_5
#print axioms ErdosSzekeres33.thm2_2_es_ax5_4_le_5
#print axioms ErdosSzekeres33.bdySum_eq_zero_iff_convex
#print axioms ErdosSzekeres33.bsign_not
#print axioms ErdosSzekeres33.bdySum_swap12
#print axioms ErdosSzekeres33.bdySum_swap23
#print axioms ErdosSzekeres33.bdySum_swap34
#print axioms ErdosSzekeres33.bdySum_ne_zero_of_noConvex4
#print axioms ErdosSzekeres33.tournament8_has_tt4
#print axioms ErdosSzekeres33.thm2_2_es_tier0_4_upper
#print axioms ErdosSzekeres33.finset_card4_exists_lt
#print axioms ErdosSzekeres33.thm2_2_es_tier0_4_lower
#print axioms ErdosSzekeres33.finset_card5_exists_lt
#print axioms ErdosSzekeres33.satisfiesGeo4_of_check
#print axioms ErdosSzekeres33.noConvex5_of_check
#print axioms ErdosSzekeres33.thm2_3_es_geo4_5_ge_11

-- `ErdosSzekeres33/ConvexLayers.lean` (37 public theorems/lemmas)
#print axioms ErdosSzekeres33.orient2d_self_right
#print axioms ErdosSzekeres33.orient2d_self_left
#print axioms ErdosSzekeres33.orient2d_swap23
#print axioms ErdosSzekeres33.orient2d_swap12
#print axioms ErdosSzekeres33.orient2d_affine
#print axioms ErdosSzekeres33.mem_convexHull_finset_iff
#print axioms ErdosSzekeres33.orient2d_pos_of_mem_convexHull
#print axioms ErdosSzekeres33.orient2d_nonneg_of_mem_convexHull
#print axioms ErdosSzekeres33.orient2d_neg_of_mem_convexHull
#print axioms ErdosSzekeres33.outerLayer_subset
#print axioms ErdosSzekeres33.outerLayer_inConvexPosition
#print axioms ErdosSzekeres33.outerLayer_nonempty
#print axioms ErdosSzekeres33.mem_convexHull_erase_erase
#print axioms ErdosSzekeres33.convexHull_erase_eq_of_mem
#print axioms ErdosSzekeres33.convexHull_outerLayer_eq
#print axioms ErdosSzekeres33.card_outerLayer_ge_three
#print axioms ErdosSzekeres33.convexLayerSizes_sum
#print axioms ErdosSzekeres33.convexLayerSizes_valid
#print axioms ErdosSzekeres33.thm1_1_layer_bounds
#print axioms ErdosSzekeres33.genComps_nodup
#print axioms ErdosSzekeres33.mem_genComps_iff
#print axioms ErdosSzekeres33.genComps_length_eq_dpSigs
#print axioms ErdosSzekeres33.genComps_length_eq_dpNoSixTail
#print axioms ErdosSzekeres33.genComps_noInnerSix_length
#print axioms ErdosSzekeres33.genComps_withInnerSix_length
#print axioms ErdosSzekeres33.tailWeight_cons
#print axioms ErdosSzekeres33.genComps_tailWeight_sum
#print axioms ErdosSzekeres33.genComps_subcubes_sum
#print axioms ErdosSzekeres33.dpStep_getOr0
#print axioms ErdosSzekeres33.dpSigs_eq_dpIter
#print axioms ErdosSzekeres33.dpNoSixTail_eq_dpIter
#print axioms ErdosSzekeres33.dpSubcubeTail_eq_dpIter
#print axioms ErdosSzekeres33.countNoInnerSix_eq_fast
#print axioms ErdosSzekeres33.countSubcubes_eq_fast
#print axioms ErdosSzekeres33.thm1_1_census_33
#print axioms ErdosSzekeres33.thm1_2_supporting_chord
#print axioms ErdosSzekeres33.thm1_2_far_chain_visibility

-- `ErdosSzekeres33/CupCapAndValtr.lean` (22 public theorems/lemmas)
#print axioms ErdosSzekeres33.orient2d_eq_slope_diff
#print axioms ErdosSzekeres33.orient2d_pos_iff_slope_lt
#print axioms ErdosSzekeres33.orient2d_neg_iff_slope_gt
#print axioms ErdosSzekeres33.slope_mediant_bounds
#print axioms ErdosSzekeres33.list_x_strictMono
#print axioms ErdosSzekeres33.list_nodup_of_x_strictMono
#print axioms ErdosSzekeres33.isCup_slope_lt
#print axioms ErdosSzekeres33.isCap_slope_gt
#print axioms ErdosSzekeres33.isCup_orient_pos
#print axioms ErdosSzekeres33.isCap_orient_neg
#print axioms ErdosSzekeres33.isCup_inConvexPosition
#print axioms ErdosSzekeres33.isCap_inConvexPosition
#print axioms ErdosSzekeres33.erdos_szekeres_cup_cap
#print axioms ErdosSzekeres33.exists_slope_bound
#print axioms ErdosSzekeres33.exists_coord_bounds
#print axioms ErdosSzekeres33.erdos_szekeres_cup_cap_sharp
#print axioms ErdosSzekeres33.prong3_cup_cap_walls
#print axioms ErdosSzekeres33.centralProj_orient2d
#print axioms ErdosSzekeres33.centralProj_x_lt_iff
#print axioms ErdosSzekeres33.centralProj_inj_on_pos
#print axioms ErdosSzekeres33.valtrCluster_size_bound
#print axioms ErdosSzekeres33.thm1_4_strong_valtr_clusters

-- `ErdosSzekeres33/ETVWitnesses.lean` (9 public theorems/lemmas)
#print axioms ErdosSzekeres33.chord_height_diff
#print axioms ErdosSzekeres33.mem_convexHull_four_of_above_below
#print axioms ErdosSzekeres33.sortByX_mem
#print axioms ErdosSzekeres33.sortByX_length
#print axioms ErdosSzekeres33.sortByX_x_strictMono
#print axioms ErdosSzekeres33.convex_gon_cap_cup_decomp
#print axioms ErdosSzekeres33.etv_concave_glue
#print axioms ErdosSzekeres33.etv_lower_bound
#print axioms ErdosSzekeres33.prong3_etv_bounds

-- `ErdosSzekeres33/Census6.lean` (71 public theorems/lemmas)
#print axioms ErdosSzekeres33.signMap6OfMask_eq
#print axioms ErdosSzekeres33.signMap5OfMask_eq
#print axioms ErdosSzekeres33.signMap6OfMask_isAlternating
#print axioms ErdosSzekeres33.signMap5OfMask_isAlternating
#print axioms ErdosSzekeres33.signMap6OfMask_sorted
#print axioms ErdosSzekeres33.AgreeDistinct.symm
#print axioms ErdosSzekeres33.altOfOrdered_congr
#print axioms ErdosSzekeres33.altOfOrdered_self
#print axioms ErdosSzekeres33.cyc4Pattern_congr
#print axioms ErdosSzekeres33.geo4_iff_of_agree
#print axioms ErdosSzekeres33.ax5_of_agree
#print axioms ErdosSzekeres33.ax5_iff_of_agree
#print axioms ErdosSzekeres33.isRank3Signotope_iff
#print axioms ErdosSzekeres33.quads_of_agree
#print axioms ErdosSzekeres33.quads_iff_of_agree
#print axioms ErdosSzekeres33.exists_missing4
#print axioms ErdosSzekeres33.exists_missing5
#print axioms ErdosSzekeres33.forall_lt4_iff
#print axioms ErdosSzekeres33.forall_pd5_iff
#print axioms ErdosSzekeres33.geo4_iff_restrict
#print axioms ErdosSzekeres33.ax5_iff_restrict
#print axioms ErdosSzekeres33.quads_iff_restrict
#print axioms ErdosSzekeres33.idx_succAbove
#print axioms ErdosSzekeres33.tripleIdx5_lt
#print axioms ErdosSzekeres33.testBit_bitBlock
#print axioms ErdosSzekeres33.bitBlock_lt
#print axioms ErdosSzekeres33.rMask0_testBit
#print axioms ErdosSzekeres33.rMask1_testBit
#print axioms ErdosSzekeres33.rMask2_testBit
#print axioms ErdosSzekeres33.rMask3_testBit
#print axioms ErdosSzekeres33.rMask4_testBit
#print axioms ErdosSzekeres33.rMask5_testBit
#print axioms ErdosSzekeres33.restrictMask_testBit
#print axioms ErdosSzekeres33.rMask0_lt
#print axioms ErdosSzekeres33.rMask1_lt
#print axioms ErdosSzekeres33.rMask2_lt
#print axioms ErdosSzekeres33.rMask3_lt
#print axioms ErdosSzekeres33.rMask4_lt
#print axioms ErdosSzekeres33.rMask5_lt
#print axioms ErdosSzekeres33.restrictMask_lt
#print axioms ErdosSzekeres33.restrict_agree
#print axioms ErdosSzekeres33.tblGeo4_spec
#print axioms ErdosSzekeres33.tblAX5_spec
#print axioms ErdosSzekeres33.tblSig_spec
#print axioms ErdosSzekeres33.tblCC_eq
#print axioms ErdosSzekeres33.tblGeo4_testBit
#print axioms ErdosSzekeres33.tblAX5_testBit
#print axioms ErdosSzekeres33.tblSig_testBit
#print axioms ErdosSzekeres33.checkGeo4_eq_true_iff
#print axioms ErdosSzekeres33.checkSignotope5_eq_true_iff
#print axioms ErdosSzekeres33.checkAX5Reduced_eq_true_iff
#print axioms ErdosSzekeres33.ok6_iff
#print axioms ErdosSzekeres33.ok6_land
#print axioms ErdosSzekeres33.geo4_iff_ok6
#print axioms ErdosSzekeres33.ax5_iff_ok6
#print axioms ErdosSzekeres33.cc_iff_ok6
#print axioms ErdosSzekeres33.sig_iff_ok6
#print axioms ErdosSzekeres33.cntLo6_eq
#print axioms ErdosSzekeres33.rMask0_hi
#print axioms ErdosSzekeres33.cntHi6_eq
#print axioms ErdosSzekeres33.countMasks6_eq
#print axioms ErdosSzekeres33.cntHi6_split
#print axioms ErdosSzekeres33.cntHi6_ten
#print axioms ErdosSzekeres33.tripOf6_tripleIdx6
#print axioms ErdosSzekeres33.tripleIdx6_lt
#print axioms ErdosSzekeres33.tripleIdx6_tripOf6
#print axioms ErdosSzekeres33.testBit_hornerFrom
#print axioms ErdosSzekeres33.hornerFrom_lt
#print axioms ErdosSzekeres33.testBit_maskOfSignMap6
#print axioms ErdosSzekeres33.maskOfSignMap6_lt
#print axioms ErdosSzekeres33.prop16_signMap6OfMask_bijective

-- `ErdosSzekeres33/Census6Geo4.lean` (18 public theorems/lemmas)
#print axioms ErdosSzekeres33.census6Geo4_slice0
#print axioms ErdosSzekeres33.census6Geo4_slice1
#print axioms ErdosSzekeres33.census6Geo4_slice2
#print axioms ErdosSzekeres33.census6Geo4_slice3
#print axioms ErdosSzekeres33.census6Geo4_slice4
#print axioms ErdosSzekeres33.census6Geo4_slice5
#print axioms ErdosSzekeres33.census6Geo4_slice6
#print axioms ErdosSzekeres33.census6Geo4_slice7
#print axioms ErdosSzekeres33.census6Geo4_slice8
#print axioms ErdosSzekeres33.census6Geo4_slice9
#print axioms ErdosSzekeres33.census6Geo4_slice10
#print axioms ErdosSzekeres33.census6Geo4_slice11
#print axioms ErdosSzekeres33.census6Geo4_slice12
#print axioms ErdosSzekeres33.census6Geo4_slice13
#print axioms ErdosSzekeres33.census6Geo4_slice14
#print axioms ErdosSzekeres33.census6Geo4_slice15
#print axioms ErdosSzekeres33.census6Geo4_total
#print axioms ErdosSzekeres33.census6_geo4

-- `ErdosSzekeres33/Census6AX5.lean` (18 public theorems/lemmas)
#print axioms ErdosSzekeres33.census6AX5_slice0
#print axioms ErdosSzekeres33.census6AX5_slice1
#print axioms ErdosSzekeres33.census6AX5_slice2
#print axioms ErdosSzekeres33.census6AX5_slice3
#print axioms ErdosSzekeres33.census6AX5_slice4
#print axioms ErdosSzekeres33.census6AX5_slice5
#print axioms ErdosSzekeres33.census6AX5_slice6
#print axioms ErdosSzekeres33.census6AX5_slice7
#print axioms ErdosSzekeres33.census6AX5_slice8
#print axioms ErdosSzekeres33.census6AX5_slice9
#print axioms ErdosSzekeres33.census6AX5_slice10
#print axioms ErdosSzekeres33.census6AX5_slice11
#print axioms ErdosSzekeres33.census6AX5_slice12
#print axioms ErdosSzekeres33.census6AX5_slice13
#print axioms ErdosSzekeres33.census6AX5_slice14
#print axioms ErdosSzekeres33.census6AX5_slice15
#print axioms ErdosSzekeres33.census6AX5_total
#print axioms ErdosSzekeres33.census6_ax5

-- `ErdosSzekeres33/Census6CC.lean` (18 public theorems/lemmas)
#print axioms ErdosSzekeres33.census6CC_slice0
#print axioms ErdosSzekeres33.census6CC_slice1
#print axioms ErdosSzekeres33.census6CC_slice2
#print axioms ErdosSzekeres33.census6CC_slice3
#print axioms ErdosSzekeres33.census6CC_slice4
#print axioms ErdosSzekeres33.census6CC_slice5
#print axioms ErdosSzekeres33.census6CC_slice6
#print axioms ErdosSzekeres33.census6CC_slice7
#print axioms ErdosSzekeres33.census6CC_slice8
#print axioms ErdosSzekeres33.census6CC_slice9
#print axioms ErdosSzekeres33.census6CC_slice10
#print axioms ErdosSzekeres33.census6CC_slice11
#print axioms ErdosSzekeres33.census6CC_slice12
#print axioms ErdosSzekeres33.census6CC_slice13
#print axioms ErdosSzekeres33.census6CC_slice14
#print axioms ErdosSzekeres33.census6CC_slice15
#print axioms ErdosSzekeres33.census6CC_total
#print axioms ErdosSzekeres33.census6_cc

-- `ErdosSzekeres33/Census6Sig.lean` (18 public theorems/lemmas)
#print axioms ErdosSzekeres33.census6Sig_slice0
#print axioms ErdosSzekeres33.census6Sig_slice1
#print axioms ErdosSzekeres33.census6Sig_slice2
#print axioms ErdosSzekeres33.census6Sig_slice3
#print axioms ErdosSzekeres33.census6Sig_slice4
#print axioms ErdosSzekeres33.census6Sig_slice5
#print axioms ErdosSzekeres33.census6Sig_slice6
#print axioms ErdosSzekeres33.census6Sig_slice7
#print axioms ErdosSzekeres33.census6Sig_slice8
#print axioms ErdosSzekeres33.census6Sig_slice9
#print axioms ErdosSzekeres33.census6Sig_slice10
#print axioms ErdosSzekeres33.census6Sig_slice11
#print axioms ErdosSzekeres33.census6Sig_slice12
#print axioms ErdosSzekeres33.census6Sig_slice13
#print axioms ErdosSzekeres33.census6Sig_slice14
#print axioms ErdosSzekeres33.census6Sig_slice15
#print axioms ErdosSzekeres33.census6Sig_total
#print axioms ErdosSzekeres33.census6_sig
-- `ErdosSzekeres33.lean` combined wrapper theorems (4 public theorems)
#print axioms ErdosSzekeres33.thm2_1_clause_set_and_count
#print axioms ErdosSzekeres33.thm2_2_es_tier0_4_exact
#print axioms ErdosSzekeres33.prong3_cup_cap_and_etv_bounds
#print axioms ErdosSzekeres33.prop16_n6_axiom_census

-- `Solution.lean` compared theorems (17 public theorems)
#print axioms ErdosSzekeres33Challenge.thm1_1_layer_bounds
#print axioms ErdosSzekeres33Challenge.thm1_1_census_33
#print axioms ErdosSzekeres33Challenge.thm1_2_supporting_chord
#print axioms ErdosSzekeres33Challenge.thm1_2_far_chain_visibility
#print axioms ErdosSzekeres33Challenge.cor1_3_w5_ax5_forces_7gon
#print axioms ErdosSzekeres33Challenge.cor1_3_64_completions
#print axioms ErdosSzekeres33Challenge.thm1_4_strong_valtr_clusters
#print axioms ErdosSzekeres33Challenge.thm2_1_reduced_ax5_equiv_full
#print axioms ErdosSzekeres33Challenge.thm2_1_clause_set_and_count
#print axioms ErdosSzekeres33Challenge.thm2_2_axiom_hierarchy_n5
#print axioms ErdosSzekeres33Challenge.prop16_signMap6OfMask_bijective
#print axioms ErdosSzekeres33Challenge.prop16_n6_axiom_census
#print axioms ErdosSzekeres33Challenge.thm2_2_es_geo4_4_le_5
#print axioms ErdosSzekeres33Challenge.thm2_2_es_ax5_4_le_5
#print axioms ErdosSzekeres33Challenge.thm2_2_es_tier0_4_exact
#print axioms ErdosSzekeres33Challenge.thm2_3_es_geo4_5_ge_11
#print axioms ErdosSzekeres33Challenge.prong3_cup_cap_and_etv_bounds
