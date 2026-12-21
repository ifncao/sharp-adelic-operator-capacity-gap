import SharpOperatorGap

-- 1. Main Theorems (Theorems A, B, B', Descent of (F), Global Nonnegativity & Invariance)
#print axioms SharpOperatorGap.sharp_operator_capacity_gap
#print axioms SharpOperatorGap.sharp_operator_capacity_gap_ext
#print axioms SharpOperatorGap.strictlyFull_sharp_gap
#print axioms SharpOperatorGap.dim2_strictlyFull_DB_ge_log_two
#print axioms SharpOperatorGap.satisfiesF_map_iff
#print axioms SharpOperatorGap.DB_nonneg
#print axioms SharpOperatorGap.DB_mul_mul
#print axioms SharpOperatorGap.DB_blockSplitMatrix_ge

-- 2. Sharp Witnesses (Exact Equalities for Theorems A, B', & C)
#print axioms SharpOperatorGap.sharpWitnessA_isFull
#print axioms SharpOperatorGap.sharpWitnessA_not_satisfiesF
#print axioms SharpOperatorGap.sharpWitnessA_DB_eq
#print axioms SharpOperatorGap.strictWitness2_isStrictlyFull
#print axioms SharpOperatorGap.strictWitness2_DB_eq_log_two
#print axioms SharpOperatorGap.skew3_isStrictlyFull
#print axioms SharpOperatorGap.skew3_singular_pencil
#print axioms SharpOperatorGap.skew3_qArch_eq
#print axioms SharpOperatorGap.skew3_qFin_eq
#print axioms SharpOperatorGap.skew3_DB_eq

-- 3. Local Normal Form, Base-Field Invariance, Direct-Sum Additivity, Bad-Prime Reduction, & Mai–Speicher Dichotomy
#print axioms SharpOperatorGap.qFin_eq_one_of_full_reduction
#print axioms SharpOperatorGap.exists_local_normal_form
#print axioms SharpOperatorGap.DB_map_eq
#print axioms SharpOperatorGap.DB_directSum_eq
#print axioms SharpOperatorGap.gurvitsOpCap_eq_qArch_pow
#print axioms SharpOperatorGap.mai_speicher_sharp_integer_capacity_gap
#print axioms SharpOperatorGap.bad_prime_reduction_rat

-- 4. Exact Families, R = D + 1 Strictly-Full Minimum, & Theorem E (Free-Lift Deficit)
#print axioms SharpOperatorGap.doubly_balanced_qArch_eq
#print axioms SharpOperatorGap.oddCycle_isStrictlyFull
#print axioms SharpOperatorGap.oddCycle_singular_pencil
#print axioms SharpOperatorGap.oddCycle_DB_eq
#print axioms SharpOperatorGap.goldenTriple_isFull
#print axioms SharpOperatorGap.goldenTriple_not_satisfiesF
#print axioms SharpOperatorGap.goldenTriple_DB_eq
#print axioms SharpOperatorGap.loopCycle_isStrictlyFull
#print axioms SharpOperatorGap.loopCycle_DB_eq
#print axioms SharpOperatorGap.simplexWitness_isStrictlyFull
#print axioms SharpOperatorGap.simplexWitness_DB_eq
#print axioms SharpOperatorGap.strictlyFull_rankSum_D_add_one_DB_ge
#print axioms SharpOperatorGap.free_lift_counterexample_1d
#print axioms SharpOperatorGap.free_lift_moment_bounds_corank
#print axioms SharpOperatorGap.balanced_corank_lt_half_dim
#print axioms SharpOperatorGap.free_lift_moment_bounds
#print axioms SharpOperatorGap.free_lift_universal_gap_discrete_corank
#print axioms SharpOperatorGap.free_lift_universal_gap_discrete
#print axioms SharpOperatorGap.large_skew_block_deficit_ge
#print axioms SharpOperatorGap.skew_pos_eigval_even_card
#print axioms SharpOperatorGap.odd_skew_projection_majorization_entropy
#print axioms SharpOperatorGap.dim3_balanced_singular_unitary_skew

-- 5. Theorem D (Pairwise & All-Vertices Newton-Polytope Bounds + 3x3 Obstruction)
#print axioms SharpOperatorGap.binary_pencil_subset_prod_le
#print axioms SharpOperatorGap.binary_pencil_subset_sum_sq_le
#print axioms SharpOperatorGap.det_pencil_vertex_prod_le
#print axioms SharpOperatorGap.det_pencil_vertex_sum_sq_le
#print axioms SharpOperatorGap.all_vertices_coeff_le_gram_at_most_two_partial
#print axioms SharpOperatorGap.all_vertices_sum_sq_le_dim_le_two
#print axioms SharpOperatorGap.all_vertices_dim3_layer_ineq
#print axioms SharpOperatorGap.all_vertices_sum_sq_le_dim3_squarefree
#print axioms SharpOperatorGap.all_vertices_sum_sq_le_dim3_m3
#print axioms SharpOperatorGap.all_vertices_coeffwise_obstruction_3x3

-- 6. Theorem C (End-to-End Exact Singular-Pencil Minimum = (3/2) log 2)
#print axioms SharpOperatorGap.sidon_no_four_cycle
#print axioms SharpOperatorGap.bipartite_forest_has_leaf
#print axioms SharpOperatorGap.bipartite_girth6_circulation_l1_ge_six
#print axioms SharpOperatorGap.singular_full_sum_rank_ge_dim_add_three
#print axioms SharpOperatorGap.exists_common_almost_full_perm_lift_nf
#print axioms SharpOperatorGap.DB_eqTuple_le
#print axioms SharpOperatorGap.DB_refine_le
#print axioms SharpOperatorGap.exists_girth6_of_singular
#print axioms SharpOperatorGap.DB_ge_three_halves_log_two_of_girth6
#print axioms SharpOperatorGap.singular_pencil_DB_ge_three_halves_log_two

-- 7. Two-Filtration Bound (D >= 3) & Exact D = 3 Strictly-Full Minimum = g(3)
#print axioms SharpOperatorGap.ky_fan_minor_sq_le_prod_top_eigs
#print axioms SharpOperatorGap.exists_generalized_bruhat_bases
#print axioms SharpOperatorGap.slice_bruhat_linearized_bound
#print axioms SharpOperatorGap.log_two_lt_L3_val
#print axioms SharpOperatorGap.two_filtration_comparison_bound
#print axioms SharpOperatorGap.strictlyFull_two_filtration_bound
#print axioms SharpOperatorGap.dim3_rankSum_ge6_DB_ge
#print axioms SharpOperatorGap.dim3_pattern_221_DB_ge
#print axioms SharpOperatorGap.dim3_pattern_2111_DB_ge
#print axioms SharpOperatorGap.rank1_entropy_DB_ge
#print axioms SharpOperatorGap.dim3_pattern_11111_DB_ge
#print axioms SharpOperatorGap.dim3_strictlyFull_DB_ge_g3

-- 8. Nuclear Gale Duality, Uniform-Rank Exact Minimum, & Sharp Asymptotic Growth (1/2) log(D+1) <= DB(M)
#print axioms SharpOperatorGap.strictlyFull_DB_ge_half_log_excess_add_one
#print axioms SharpOperatorGap.galeDual_nuclear_transfer
#print axioms SharpOperatorGap.strictlyFull_nuclear_deg_diff_ge_log_D_add_one
#print axioms SharpOperatorGap.strictlyFull_DB_ge_log_D_sub
#print axioms SharpOperatorGap.strictlyFull_uniform_rank_k_DB_ge
#print axioms SharpOperatorGap.compound_slope_le_secant
#print axioms SharpOperatorGap.exists_reg_minimizer
#print axioms SharpOperatorGap.strictlyFull_balanced_pair_ge_half_log_D_add_one
#print axioms SharpOperatorGap.strictlyFull_DB_ge_half_log_D_add_one
#print axioms SharpOperatorGap.strictlyFull_asymptotic_sharp_bounds
