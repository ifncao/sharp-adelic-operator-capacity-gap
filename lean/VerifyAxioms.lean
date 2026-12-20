import SharpOperatorGap

-- Main Theorems (Theorems A, B, B', Descent of (F), Global Nonnegativity & Invariance)
#print axioms SharpOperatorGap.sharp_operator_capacity_gap
#print axioms SharpOperatorGap.sharp_operator_capacity_gap_ext
#print axioms SharpOperatorGap.strictlyFull_sharp_gap
#print axioms SharpOperatorGap.dim2_strictlyFull_DB_ge_log_two
#print axioms SharpOperatorGap.satisfiesF_map_iff
#print axioms SharpOperatorGap.DB_nonneg
#print axioms SharpOperatorGap.DB_mul_mul
#print axioms SharpOperatorGap.DB_blockSplitMatrix_ge

-- Sharp Witnesses (Exact Equalities for Theorems A, B', & C)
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

-- Core Structural Lemmas of Proof 2, Theorems C & D, and Counterexample
#print axioms SharpOperatorGap.binary_pencil_subset_prod_le
#print axioms SharpOperatorGap.binary_pencil_subset_sum_sq_le
#print axioms SharpOperatorGap.sidon_no_four_cycle
#print axioms SharpOperatorGap.bipartite_forest_has_leaf
#print axioms SharpOperatorGap.bipartite_girth6_circulation_l1_ge_six
#print axioms SharpOperatorGap.free_lift_counterexample_1d
