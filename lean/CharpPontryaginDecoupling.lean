module

public import CharpPontryaginDecoupling.CartierShear
public import CharpPontryaginDecoupling.Char2Quadrics
public import CharpPontryaginDecoupling.HasseWronskian
public import CharpPontryaginDecoupling.MomentAndCurveCollapse
public import CharpPontryaginDecoupling.ProjectionObstructions

/-!
# Root Export and Axiom Audit for `CharpPontryaginDecoupling`

Imports all five thematic modules and verifies via `#print axioms` that every flagship
exported theorem depends exclusively on the standard Lean 4 kernel axioms
`{propext, Classical.choice, Quot.sound}`.
-/

@[expose] public section

namespace CharpPontryaginDecoupling

-- Module 1: CartierShear (Theorem 1.1)
#print axioms frobPowHom_bijective
#print axioms frobInv_pow_eq
#print axioms pow_frobInv_eq
#print axioms trace_pow_prime_pow
#print axioms trace_frobInv_mul
#print axioms truncPoly_charP
#print axioms truncPoly_pow_prime_pow_coeff
#print axioms truncPolyResidueChar_mul_pow_eq_cartierShear
#print axioms dualCartierShear_mem_truncPolyIdeal
#print axioms dualCartierShear_valuation_bound
#print axioms finiteQuotient_nilpotent_add_bijective
#print axioms truncPoly_cartier_nilpotent_quotient_bijective
#print axioms truncPoly_cartier_weighted_quotient_bijective

-- Module 2: Char2Quadrics (Theorem 1.2)
#print axioms artinSchreierQuad_eq_zero_at_mod_t
#print axioms artinSchreierQuad_strict_anisotropy
#print axioms artinSchreierQuad_no_affine_line
#print axioms artinSchreierQuad_hessian_det_eq_one
#print axioms artinSchreierQuad_not_additive
#print axioms char2_quadExtOp_eq_comp_cartierShear
#print axioms char2_quadric_Lr_isometry
#print axioms char2_quadric_Lr_isometry_restrict
#print axioms char2_artinSchreier_paraboloid_Lr_isometry_saddle
#print axioms quadExtOp_splitSaddle_gFlat_eval
#print axioms quadExtOp_splitSaddle_gFlat_cap_eval
#print axioms char2_quadric_l2Lr_exact_blowup
#print axioms char2_artinSchreier_paraboloid_R_one_eighth
#print axioms char2_artinSchreier_paraboloid_smallcap_R_one_fourth
#print axioms char2_additive_paraboloid_R_one_fourth

-- Module 3: HasseWronskian (Theorem 1.3(c) algebraic & differential core)
#print axioms coeff_pow_prime_pow
#print axioms hasseDeriv_frobPow_eq_zero
#print axioms hasseWronskianMatrix_add_frobPerturb_eq
#print axioms hasseWronskian_add_frobPerturb_eq
#print axioms hasseDeriv_two_eq_zero_iff_frobModule
#print axioms add_pow_prime_succ
#print axioms hasseDeriv_X_pow_prime_succ_eq_zero
#print axioms gammaDP_hasseWronskian_eq_zero
#print axioms gammaDP_additive_poly_independent

-- Module 4: MomentAndCurveCollapse (Theorem 1.3(a), (b)(i), (c)(iii))
#print axioms two_mul_dRed_add_sKill_eq
#print axioms p_le_sKill
#print axioms momentCurve_global_cartier_reduction
#print axioms redMomentExtOp_cap_l_r_le
#print axioms momentCurve_all_p_le_d_l2Lr_collapse
#print axioms momentCurve_critical_collapse_p_le_d
#print axioms momentCurve_critical_sKill_collapse_p_le_d
#print axioms char2_plane_curve_reg_l2Lr_collapse
#print axioms char2_plane_curve_nongraph_nilpotent_l2Lr_collapse
#print axioms char2_frob_curve_s2_s4_l2Lr_collapse
#print axioms char2_frob_curve_s2_s4_l2L6_collapse
#print axioms gamma2p_all_basepoints_l2Lr_collapse
#print axioms char3_s_s4_all_basepoints_l2L6_collapse

-- Module 5: ProjectionObstructions (Theorem 1.4 finite-ring core & baselines)
#print axioms card_frobSubringFinset
#print axioms pow_char_mem_frobSubringFinset
#print axioms char2_line_proj_100pct_collapse
#print axioms char2_plane_proj_100pct_collapse
#print axioms charp_nonadditive_line_proj_100pct_collapse
#print axioms charp_nonadditive_plane_proj_100pct_collapse
#print axioms charp_frobModule_general_line_collapse
#print axioms subfield_cube_sharpness_lines_and_planes
#print axioms plancherel_3D
#print axioms parseval_3D
#print axioms high_low_3D_orthogonality
#print axioms elementary_baseline_strict_beat_planes
#print axioms elementary_baseline_strict_beat_lines
#print axioms elementary_baseline_strict_beat_lines_unconditional

end CharpPontryaginDecoupling
