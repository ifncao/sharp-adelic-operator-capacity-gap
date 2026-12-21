import Mathlib.Tactic
import SharpOperatorGap.RealInequalities
import SharpOperatorGap.Algebraic
import SharpOperatorGap.NonArchMetric
import SharpOperatorGap.ArchMetric
import SharpOperatorGap.AdelicBundle
import SharpOperatorGap.SlopeProof
import SharpOperatorGap.MainTheorem
import SharpOperatorGap.ExactFamilies
import SharpOperatorGap.TheoremC

/-!
# Two-Filtration Strictly-Full Bound (`L_3 > log 2`) and Exact Dimension-3 Minimum (`g(3)`)

This file formalizes the two-filtration strictly-full bound (`L_3 > log 2`) and the `D = 3`,
`R ≥ 6` case over EVERY number field `K`:

1. **Section 1 — Degree-Zero Normalization, Rectangular Cauchy–Binet, Ky Fan `k`-Minor Bound,
   and Generalized Bruhat Threshold-Minor Inequality**:
   - `DB_ge_of_degZero_energy_bound`: rescaling any balanced `AdelicPair` to `deg E = deg F = 0`
     reduces `DB(M) ≥ L` to `T(P₀, M) = ∑_{v|∞} n_v ∑_i ‖H_v M_i G_v‖_F^2 ≥ D exp(2 L / D)`.
   - `det_mul_rect_eq_sum_orderEmb`: general rectangular Cauchy–Binet over any `CommRing`.
   - `ky_fan_minor_sq_le_prod_top_eigs`: for any `B ∈ M_D(ℂ)`, any `k × k` minor satisfies
     `‖det(B_{R, C})‖^2 ≤ ∏_{r < k} λ_r(Bᴴ B)` (top `k` eigenvalues in decreasing order).
   - `slice_bruhat_linearized_bound`: generalized Bruhat simultaneously adapted bases `(Q_src, Q_tgt)`
     with local archimedean QR and non-archimedean max-pivot UT factorizations, threshold-minor
     unique pivot `I = H_τ`, and weighted tangent inequality, yielding for every finite-contractive
     slice `A` and any antitone pivot score assignment `(α_h, β_h)`:
     `∑_{v|∞} n_v ‖A_v‖_F^2 ≥ ∑_h e^{2(α_h - β_h)} (1 + 2 (c_h - α_h) + 2 (β_h - d_h))`.
   - `two_filtration_comparison_bound`: summing over all slices, eliminating the error terms via HN
     layer semistability, and applying 2D summation by parts gives the linearized comparison bound.

2. **Section 2 — Cumulative Strict-Fullness Bounds, 2D Summation by Parts, and `L_3 ≤ DB M`**:
   - `strictlyFull_two_filtration_bound`: for every `D ≥ 3` and strictly full `M : ι → M_D(K)`,
     `L3_val ≤ DB M`, where `L3_val = (1/2) * Real.log ((71 + 17 * Real.sqrt 17) / 32) > Real.log 2`,
     uniformly separating every strictly full tuple in dimension `D ≥ 3` above the `D = 2` minimum `log 2`.

3. **Section 3 — Dimension-3 Rank Sum `R ≥ 6` Bound (`dim3_rankSum_ge6_DB_ge`)**:
   - `R = 4` is proved in `ExactFamilies.strictlyFull_rankSum_D_add_one_DB_ge`.
   - `R ≥ 6` (`dim3_rankSum_ge6_DB_ge`): merged-plane threshold-minor + 2D adelic three-line excess
     (including the fourth line `ann(E_1)` when all three forms are nonzero on `E_1`), giving
     `DB ≥ g(3) = (1/2) log(27/4)`.
   - The three rank-5 patterns `(2, 2, 1)`, `(2, 1, 1, 1)`, `(1, 1, 1, 1, 1)` and final assembly
     `dim3_strictlyFull_DB_ge_g3` live in `Dim3ExactMin.lean`:
     * `(2, 2, 1)` (`dim3_pattern_221_DB_ge`): rational normal form + 3-line area bound (`DB ≥ (1/2) log(3√6)`).
     * `(2, 1, 1, 1)` (`dim3_pattern_2111_DB_ge`): normal form `(A, E_{11}, E_{22}, E_{33})`, Cases I–II (`> (1/2) log 7`).
     * `(1, 1, 1, 1, 1)` (`dim3_pattern_11111_DB_ge`): rank-1 Cauchy–Binet entropy + Gale duality (`≥ (1/2) log(3√6)`).
     * `dim3_strictlyFull_DB_ge_g3`: combines `R = 4`, `R ≥ 6`, and the three rank-5 patterns
       into `(1/2) * Real.log (27 / 4) ≤ DB M` for every strictly full `M : ι → M_3(K)` over EVERY
       number field `K`.
-/

namespace SharpOperatorGap

open Matrix Finset NumberField
open scoped ComplexOrder

/-! ## Section 1: Degree-Zero Normalization, Rectangular Cauchy–Binet, Ky Fan, and Generalized Bruhat -/

section DegreeZeroNorm

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

/-- Scalar multiple of an invertible complex matrix is invertible when the scalar is nonzero. -/
private lemma isUnit_det_smul_complex {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A.det)
    {c : ℂ} (hc : c ≠ 0) : IsUnit (c • A).det := by
  rw [Matrix.det_smul, Fintype.card_fin]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero n hc) hA.ne_zero)

/-- Rescale the archimedean frames of `P` by `G_v ↦ e^{-deg E / D} G_v` and
`H_v ↦ e^{deg F / D} H_v` so both `metricE` and `metricF` have degree `0`. -/
noncomputable def AdelicPair.normalizeDegZero (P : AdelicPair K D) : AdelicPair K D where
  archG := fun v => ((Real.exp (-deg P.metricE ⊤ / (D : ℝ)) : ℝ) : ℂ) • P.archG v
  archH := fun v => ((Real.exp (deg P.metricF ⊤ / (D : ℝ)) : ℝ) : ℂ) • P.archH v
  archG_unit := fun v => isUnit_det_smul_complex (P.archG_unit v)
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  archH_unit := fun v => isUnit_det_smul_complex (P.archH_unit v)
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  finSupp := P.finSupp
  finData := P.finData
  finData_none := P.finData_none

lemma AdelicPair.normalizeDegZero_degE (hD : 1 ≤ D) (P : AdelicPair K D) :
    deg P.normalizeDegZero.metricE ⊤ = 0 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := Real.exp (-deg P.metricE ⊤ / (D : ℝ))
  have hc_pos : 0 < c := Real.exp_pos _
  have hfin_eq : ∀ w : FinitePlace K,
      finLocalDetNorm P.normalizeDegZero.metricE w = finLocalDetNorm P.metricE w := fun _ => rfl
  have harch_eq : ∀ v : InfinitePlace K,
      ‖(P.normalizeDegZero.metricE.archMat v).det‖ = c⁻¹ ^ D * ‖(P.metricE.archMat v).det‖ := fun v => by
    change ‖((c : ℂ) • P.archG v)⁻¹.det‖ = c⁻¹ ^ D * ‖(P.archG v)⁻¹.det‖
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
      Matrix.det_smul, Fintype.card_fin, norm_inv, norm_inv, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le, mul_inv, inv_pow]
  have hdeg_P := deg_top P.metricE
  rw [deg_top]
  simp_rw [hfin_eq, harch_eq]
  have harch_sum :
      (∑ v : InfinitePlace K, -infWeight v * Real.log (c⁻¹ ^ D * ‖(P.metricE.archMat v).det‖)) =
      (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P.metricE.archMat v).det‖) - deg P.metricE ⊤ := by
    have hlog_c : Real.log (c⁻¹ ^ D) = deg P.metricE ⊤ := by
      rw [Real.log_pow, Real.log_inv]
      dsimp only [c]; rw [Real.log_exp]
      field_simp [hDpos.ne']
    have hterm : ∀ v : InfinitePlace K,
        -infWeight v * Real.log (c⁻¹ ^ D * ‖(P.metricE.archMat v).det‖) =
        -infWeight v * Real.log ‖(P.metricE.archMat v).det‖ - infWeight v * deg P.metricE ⊤ := fun v => by
      rw [Real.log_mul (pow_pos (inv_pos.mpr hc_pos) D).ne'
        (norm_pos_iff.mpr (P.metricE.archUnit v).ne_zero).ne', hlog_c]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
  rw [harch_sum]
  linarith

lemma AdelicPair.normalizeDegZero_degF (hD : 1 ≤ D) (P : AdelicPair K D) :
    deg P.normalizeDegZero.metricF ⊤ = 0 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := Real.exp (deg P.metricF ⊤ / (D : ℝ))
  have hc_pos : 0 < c := Real.exp_pos _
  have hfin_eq : ∀ w : FinitePlace K,
      finLocalDetNorm P.normalizeDegZero.metricF w = finLocalDetNorm P.metricF w := fun _ => rfl
  have harch_eq : ∀ v : InfinitePlace K,
      ‖(P.normalizeDegZero.metricF.archMat v).det‖ = c ^ D * ‖(P.metricF.archMat v).det‖ := fun v => by
    change ‖((c : ℂ) • P.archH v).det‖ = c ^ D * ‖(P.archH v).det‖
    rw [Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le]
  have hdeg_P := deg_top P.metricF
  rw [deg_top]
  simp_rw [hfin_eq, harch_eq]
  have harch_sum :
      (∑ v : InfinitePlace K, -infWeight v * Real.log (c ^ D * ‖(P.metricF.archMat v).det‖)) =
      (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P.metricF.archMat v).det‖) - deg P.metricF ⊤ := by
    have hlog_c : Real.log (c ^ D) = deg P.metricF ⊤ := by
      rw [Real.log_pow]; dsimp only [c]; rw [Real.log_exp]
      field_simp [hDpos.ne']
    have hterm : ∀ v : InfinitePlace K,
        -infWeight v * Real.log (c ^ D * ‖(P.metricF.archMat v).det‖) =
        -infWeight v * Real.log ‖(P.metricF.archMat v).det‖ - infWeight v * deg P.metricF ⊤ := fun v => by
      rw [Real.log_mul (pow_pos hc_pos D).ne'
        (norm_pos_iff.mpr (P.metricF.archUnit v).ne_zero).ne', hlog_c]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
  rw [harch_sum]
  linarith

lemma AdelicPair.normalizeDegZero_isFinContractive {ι : Type*} {M : ι → Matrix (Fin D) (Fin D) K}
    {P : AdelicPair K D} (hfin : P.IsFinContractive M) :
    P.normalizeDegZero.IsFinContractive M := hfin

lemma AdelicPair.normalizeDegZero_energy_le (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} {P : AdelicPair K D} (hvert : P.IsVertContractive M) :
    ∑ v : InfinitePlace K, infWeight v * ∑ i : ι, frobNormSq (P.normalizeDegZero.archOp v (M i)) ≤
      (D : ℝ) * Real.exp (2 * (deg P.metricF ⊤ - deg P.metricE ⊤) / (D : ℝ)) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := Real.exp ((deg P.metricF ⊤ - deg P.metricE ⊤) / (D : ℝ))
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_sq : c ^ 2 = Real.exp (2 * (deg P.metricF ⊤ - deg P.metricE ⊤) / (D : ℝ)) := by
    dsimp only [c]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hop : ∀ v i, P.normalizeDegZero.archOp v (M i) = (c : ℂ) • P.archOp v (M i) := fun v i => by
    have hgen : ∀ (a b : ℝ) (H A G : Matrix (Fin D) (Fin D) ℂ),
        ((a : ℂ) • H) * A * ((b : ℂ) • G) = (((a * b : ℝ) : ℂ)) • (H * A * G) := fun a b H A G => by
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
    have hc_ab : Real.exp (deg P.metricF ⊤ / (D : ℝ)) * Real.exp (-deg P.metricE ⊤ / (D : ℝ)) = c := by
      rw [← Real.exp_add]; dsimp only [c]; congr 1; ring
    exact (hgen _ _ (P.archH v) ((M i).map v.embedding) (P.archG v)).trans (by rw [hc_ab]; rfl)
  have hfrob : ∀ v i, frobNormSq (P.normalizeDegZero.archOp v (M i)) =
      c ^ 2 * frobNormSq (P.archOp v (M i)) := fun v i => by
    rw [hop v i]; unfold frobNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun col _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le]
  have hsum_le_D : ∀ v : InfinitePlace K, ∑ i : ι, frobNormSq (P.archOp v (M i)) ≤ (D : ℝ) := fun v => by
    have htr : ∑ i : ι, frobNormSq (P.archOp v (M i)) =
        ∑ k : Fin D, (star (Pi.single k (1 : ℂ)) ⬝ᵥ
          (∑ i : ι, (P.archOp v (M i))ᴴ * P.archOp v (M i)) *ᵥ Pi.single k (1 : ℂ)).re := by
      simp_rw [frobNormSq_eq_trace_re, ← Complex.re_sum, ← Matrix.trace_sum, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      simp only [Matrix.diag_apply, Matrix.mulVec_single_one, dotProduct, Pi.star_apply, Pi.single_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hr; simp [hr]
      · intro hm; exact absurd (Finset.mem_univ k) hm
    rw [htr]
    calc ∑ k : Fin D, (star (Pi.single k (1 : ℂ)) ⬝ᵥ
            (∑ i : ι, (P.archOp v (M i))ᴴ * P.archOp v (M i)) *ᵥ Pi.single k (1 : ℂ)).re
        ≤ ∑ k : Fin D, (star (Pi.single k (1 : ℂ)) ⬝ᵥ Pi.single k (1 : ℂ)).re :=
          Finset.sum_le_sum fun k _ => hvert v (Pi.single k 1)
      _ = (D : ℝ) := by
          have h1 : ∀ k : Fin D, (star (Pi.single k (1 : ℂ)) ⬝ᵥ Pi.single k (1 : ℂ)).re = 1 := fun k => by
            rw [re_dotProduct_star_self, Finset.sum_eq_single k]
            · simp
            · intro r _ hr; simp [Pi.single_apply, hr]
            · intro hm; exact absurd (Finset.mem_univ k) hm
          simp [h1]
  simp_rw [hfrob, ← Finset.mul_sum]
  calc ∑ v : InfinitePlace K, infWeight v * (c ^ 2 * ∑ i : ι, frobNormSq (P.archOp v (M i)))
      ≤ ∑ v : InfinitePlace K, infWeight v * (c ^ 2 * (D : ℝ)) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hsum_le_D v) (sq_nonneg c)) (infWeight_nonneg v)
    _ = (∑ v : InfinitePlace K, infWeight v) * (c ^ 2 * (D : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ = (D : ℝ) * Real.exp (2 * (deg P.metricF ⊤ - deg P.metricE ⊤) / (D : ℝ)) := by
        rw [sum_infWeight_eq_one, one_mul, hc_sq, mul_comm]

/-- **Master Degree-Zero Energy Reduction**: if every finite-contractive `AdelicPair` `P` with
`deg P.metricE ⊤ = 0` and `deg P.metricF ⊤ = 0` satisfies
`D * exp(2 * L / D) ≤ ∑_{v|∞} n_v ∑_i ‖H_v M_i G_v‖_F^2`, then `L ≤ DB M`! -/
theorem DB_ge_of_degZero_energy_bound (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M) {L : ℝ}
    (hbound : ∀ P : AdelicPair K D,
      P.IsFinContractive M → deg P.metricE ⊤ = 0 → deg P.metricF ⊤ = 0 →
      (D : ℝ) * Real.exp (2 * L / (D : ℝ)) ≤
        ∑ v : InfinitePlace K, infWeight v * ∑ i : ι, frobNormSq (P.archOp v (M i))) :
    L ≤ DB M := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  refine DB_ge_of_balanced_pair_bound hD hfull fun P hfin hvert _ => ?_
  have h1 := hbound P.normalizeDegZero (P.normalizeDegZero_isFinContractive hfin)
    (P.normalizeDegZero_degE hD) (P.normalizeDegZero_degF hD)
  have h2 := P.normalizeDegZero_energy_le hD hvert
  have h3 : (D : ℝ) * Real.exp (2 * L / (D : ℝ)) ≤
      (D : ℝ) * Real.exp (2 * (deg P.metricF ⊤ - deg P.metricE ⊤) / (D : ℝ)) := h1.trans h2
  have h4 := le_of_mul_le_mul_left h3 hDpos
  have h5 := Real.exp_le_exp.mp h4
  have h6 := (div_le_div_iff_of_pos_right hDpos).mp h5
  linarith

end DegreeZeroNorm

section CauchyBinetAndKyFan

/-- **Rectangular Cauchy–Binet formula** over any commutative ring `R`:
for `A : Matrix (Fin k) (Fin n) R` and `B : Matrix (Fin n) (Fin k) R`,
`det (A * B) = ∑_{I : Fin k ↪o Fin n} det (A.submatrix id I) * det (B.submatrix I id)`. -/
theorem det_mul_rect_eq_sum_orderEmb {R : Type*} [CommRing R] {k n : ℕ}
    (A : Matrix (Fin k) (Fin n) R) (B : Matrix (Fin n) (Fin k) R) :
    (A * B).det =
      ∑ I : Fin k ↪o Fin n, (A.submatrix id I).det * (B.submatrix I id).det := by
  classical
  -- Step 1: Expand `(A * B).det` over functions `f : Fin k → Fin n` via multilinearity in the rows!
  have hexp : (A * B).det = ∑ f : Fin k → Fin n, (∏ i : Fin k, A i (f i)) * (B.submatrix f id).det := by
    rw [Matrix.det_apply]
    have hswap : ∀ σ : Equiv.Perm (Fin k),
        ∏ i : Fin k, (A * B) (σ i) i =
          ∑ f : Fin k → Fin n, (∏ i : Fin k, A (σ i) (f i)) * ∏ i : Fin k, B (f i) i := fun σ => by
      simp_rw [Matrix.mul_apply]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => by rw [← Finset.prod_mul_distrib]
    simp_rw [hswap, Finset.smul_sum]
    rw [Finset.sum_comm]
    -- Reindex `(σ, f)` via `g := f ∘ σ⁻¹` (so `f i = g (σ i)`), factoring out `∏ i, A i (g i)`!
    have hreidx : ∀ σ : Equiv.Perm (Fin k),
        ∑ f : Fin k → Fin n, Equiv.Perm.sign σ • ((∏ i : Fin k, A (σ i) (f i)) * ∏ i : Fin k, B (f i) i) =
        ∑ g : Fin k → Fin n, (∏ i : Fin k, A i (g i)) * (Equiv.Perm.sign σ • ∏ i : Fin k, B (g (σ i)) i) := fun σ => by
      let eσ : (Fin k → Fin n) ≃ (Fin k → Fin n) :=
        { toFun := fun f => fun i => f (σ.symm i)
          invFun := fun g => fun i => g (σ i)
          left_inv := fun f => funext fun i => by simp
          right_inv := fun g => funext fun i => by simp }
      refine Fintype.sum_equiv eσ _ _ fun f => ?_
      have hA : ∏ i : Fin k, A (σ i) (f i) = ∏ i : Fin k, A i (eσ f i) :=
        Fintype.prod_equiv σ _ _ fun i => by simp [eσ]
      have hB : ∏ i : Fin k, B (f i) i = ∏ i : Fin k, B (eσ f (σ i)) i :=
        Finset.prod_congr rfl fun i _ => by simp [eσ]
      rw [hA, hB, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]; ring
    rw [Finset.sum_comm]
    simp_rw [hreidx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.mul_sum, Matrix.det_apply]
    rfl
  rw [hexp]
  -- Step 2: Non-injective `f` have two equal rows in `B.submatrix f id`, so `det = 0`!
  have hnoninj : ∀ f : Fin k → Fin n, ¬ Function.Injective f → (B.submatrix f id).det = 0 := fun f hni => by
    have hex : ∃ i j : Fin k, i ≠ j ∧ f i = f j := by
      by_contra h; push Not at h
      exact hni fun i j hij => by_contra fun hne => h i j hne hij
    obtain ⟨i, j, hij, hfij⟩ := hex
    exact Matrix.det_zero_of_row_eq hij (funext fun c => by simp [Matrix.submatrix_apply, hfij])
  -- Step 3: Group injective `f` by `(I, τ) : (Fin k ↪o Fin n) × Equiv.Perm (Fin k)` where `f = I ∘ τ`!
  let injSet : Finset (Fin k → Fin n) := Finset.univ.filter Function.Injective
  rw [← Finset.sum_subset (Finset.subset_univ injSet) (fun f _ hf => by
    have hni : ¬ Function.Injective f := fun hi => hf (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hi⟩)
    rw [hnoninj f hni, mul_zero])]
  let φ : (Fin k ↪o Fin n) × Equiv.Perm (Fin k) → (Fin k → Fin n) := fun p => p.1 ∘ p.2
  have hφ_mem : ∀ p, φ p ∈ injSet := fun p =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.injective.comp p.2.injective⟩
  have hφ_inj : Function.Injective φ := fun ⟨I1, τ1⟩ ⟨I2, τ2⟩ h => by
    have hrange : Set.range I1 = Set.range I2 := by
      ext y; constructor
      · rintro ⟨a, rfl⟩
        have h1 : I1 (τ1 (τ1.symm a)) = I2 (τ2 (τ1.symm a)) := congrFun h (τ1.symm a)
        rw [τ1.apply_symm_apply] at h1; exact ⟨τ2 (τ1.symm a), h1.symm⟩
      · rintro ⟨a, rfl⟩
        have h1 : I1 (τ1 (τ2.symm a)) = I2 (τ2 (τ2.symm a)) := congrFun h (τ2.symm a)
        rw [τ2.apply_symm_apply] at h1; exact ⟨τ1 (τ2.symm a), h1⟩
    have hI : I1 = I2 := by
      have hfin : Finset.image I1 Finset.univ = Finset.image I2 Finset.univ := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha⟩ => by have hmem : y ∈ Set.range I2 := hrange ▸ ⟨a, ha⟩; exact hmem,
          fun ⟨a, ha⟩ => by have hmem : y ∈ Set.range I1 := hrange.symm ▸ ⟨a, ha⟩; exact hmem⟩
      have hcard1 : (Finset.image I1 Finset.univ).card = k := by
        rw [Finset.card_image_of_injective _ I1.injective, Finset.card_univ, Fintype.card_fin]
      have h1 : I1 = (Finset.image I1 Finset.univ).orderEmbOfFin hcard1 :=
        Finset.orderEmbOfFin_unique' hcard1 (fun a => Finset.mem_image_of_mem I1 (Finset.mem_univ a))
      have h2 : I2 = (Finset.image I1 Finset.univ).orderEmbOfFin hcard1 :=
        Finset.orderEmbOfFin_unique' hcard1 (fun a => hfin ▸ Finset.mem_image_of_mem I2 (Finset.mem_univ a))
      exact h1.trans h2.symm
    subst hI
    have hτ : τ1 = τ2 := Equiv.ext fun a => I1.injective (congrFun h a)
    exact Prod.ext rfl hτ
  have hφ_surj : ∀ f ∈ injSet, ∃ p, φ p = f := fun f hf => by
    have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2
    let S : Finset (Fin n) := Finset.image f Finset.univ
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let I : Fin k ↪o Fin n := S.orderEmbOfFin hScard
    have hI_mem : ∀ a : Fin k, ∃ b : Fin k, I b = f a := fun a => by
      have hfa : f a ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ a)
      have hrg := Finset.range_orderEmbOfFin S hScard
      have : f a ∈ Set.range I := hrg.symm ▸ hfa
      exact this
    choose τfun hτfun using hI_mem
    have hτ_inj : Function.Injective τfun := fun a b h => hinj ((hτfun a).symm.trans (by rw [h]; exact hτfun b))
    let τ : Equiv.Perm (Fin k) := Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτ_inj)
    exact ⟨⟨I, τ⟩, funext fun a => hτfun a⟩
  have hbij : injSet = Finset.image φ Finset.univ := by
    ext f; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨hφ_surj f, fun ⟨p, hp⟩ => hp ▸ hφ_mem p⟩
  rw [hbij, Finset.sum_image (fun p1 _ p2 _ h => hφ_inj h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hterm : ∀ τ : Equiv.Perm (Fin k),
      (∏ i : Fin k, A i (I (τ i))) * (B.submatrix (I ∘ τ) id).det =
        (Equiv.Perm.sign τ • ∏ i : Fin k, A (τ.symm i) (I i)) * (B.submatrix I id).det := fun τ => by
    have hBsub : B.submatrix (I ∘ τ) id = (B.submatrix I id).submatrix τ id := rfl
    rw [hBsub, Matrix.det_permute]
    have hAprod : ∏ i : Fin k, A i (I (τ i)) = ∏ i : Fin k, A (τ.symm i) (I i) :=
      Fintype.prod_equiv τ _ _ fun i => by simp
    rw [hAprod, Units.smul_def, zsmul_eq_mul]; ring
  simp_rw [φ, Function.comp_apply, hterm]
  rw [← Finset.sum_mul]
  congr 1
  rw [Matrix.det_apply]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun τ => ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Matrix.submatrix_apply, id_eq]; rfl

/-- **Complex Gram Cauchy–Binet**: for any `A : Matrix (Fin n) (Fin k) ℂ`,
`gramDet A = ∑_{I : Fin k ↪o Fin n} ‖(A.submatrix I id).det‖ ^ 2`. -/
theorem gramDet_eq_sum_orderEmb_norm_sq {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℂ) :
    gramDet A = ∑ I : Fin k ↪o Fin n, ‖(A.submatrix I id).det‖ ^ 2 := by
  unfold gramDet
  rw [det_mul_rect_eq_sum_orderEmb Aᴴ A, Complex.re_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hH : Aᴴ.submatrix id I = (A.submatrix I id)ᴴ := rfl
  rw [hH, Matrix.det_conjTranspose, Complex.star_def, re_conj_mul_self]

/-- **Ky Fan `k`-minor SVD bound**: for any `B : Matrix (Fin D) (Fin D) ℂ`, let `lam` be the
eigenvalues of `Bᴴ * B` sorted in nonincreasing order (`lam 0 ≥ lam 1 ≥ ... ≥ lam (D-1) ≥ 0`).
Then for every `k ≤ D` and every `R, C : Fin k ↪ Fin D`,
`‖(B.submatrix R C).det‖ ^ 2 ≤ ∏ r : Fin k, lam ⟨r.1, lt_of_lt_of_le r.2 hk⟩`. -/
theorem ky_fan_minor_sq_le_prod_top_eigs {D k : ℕ} (hk : k ≤ D) (B : Matrix (Fin D) (Fin D) ℂ)
    (R C : Fin k ↪ Fin D) :
    let hpsd := Matrix.posSemidef_conjTranspose_mul_self B
    let σ : Equiv.Perm (Fin D) := Tuple.sort (fun r : Fin D => -hpsd.isHermitian.eigenvalues r)
    let lam : Fin D → ℝ := fun r => hpsd.isHermitian.eigenvalues (σ r)
    ‖(B.submatrix R C).det‖ ^ 2 ≤ ∏ r : Fin k, lam ⟨r.1, lt_of_lt_of_le r.2 hk⟩ := by
  classical
  intro hpsd σ lam
  have hlam_nn : ∀ r : Fin D, 0 ≤ lam r := fun r => hpsd.eigenvalues_nonneg (σ r)
  have hlam_anti : Antitone lam := fun a b hab => by
    have h := Tuple.monotone_sort (fun r : Fin D => -hpsd.isHermitian.eigenvalues r) hab
    change -hpsd.isHermitian.eigenvalues (σ a) ≤ -hpsd.isHermitian.eigenvalues (σ b) at h
    linarith
  -- Step 1: `‖(B.submatrix R C).det‖^2 ≤ gramDet (B.submatrix id C)` via Cauchy–Binet!
  let B_C : Matrix (Fin D) (Fin k) ℂ := B.submatrix id C
  have hminor_le_gram : ‖(B.submatrix R C).det‖ ^ 2 ≤ gramDet B_C := by
    let Rset : Finset (Fin D) := Finset.image R Finset.univ
    have hRcard : Rset.card = k := by
      rw [Finset.card_image_of_injective _ R.injective, Finset.card_univ, Fintype.card_fin]
    let I0 : Fin k ↪o Fin D := Rset.orderEmbOfFin hRcard
    have hI0_eq : ∃ τ : Equiv.Perm (Fin k), ∀ a : Fin k, R a = I0 (τ a) := by
      have hex : ∀ a : Fin k, ∃ b : Fin k, I0 b = R a := fun a => by
        have hmem : R a ∈ Rset := Finset.mem_image_of_mem R (Finset.mem_univ a)
        have hrg := Finset.range_orderEmbOfFin Rset hRcard
        have : R a ∈ Set.range I0 := by rw [hrg]; exact hmem
        exact this
      choose f hf using hex
      have hfinj : Function.Injective f := fun a b h => R.injective ((hf a).symm.trans (by rw [h]; exact hf b))
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), fun a => (hf a).symm⟩
    obtain ⟨τ, hτ⟩ := hI0_eq
    have hdet_eq : ‖(B.submatrix R C).det‖ ^ 2 = ‖(B_C.submatrix I0 id).det‖ ^ 2 := by
      have hsub : B.submatrix R C = (B_C.submatrix I0 id).submatrix τ id := by
        ext a b; simp [B_C, Matrix.submatrix_apply, hτ a]
      rw [hsub, Matrix.det_permute, norm_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    rw [hdet_eq, gramDet_eq_sum_orderEmb_norm_sq]
    exact Finset.single_le_sum (f := fun I : Fin k ↪o Fin D => ‖(B_C.submatrix I id).det‖ ^ 2) (fun I _ => sq_nonneg _) (Finset.mem_univ I0)
  -- Step 2: Write `Bᴴ * B = U * diag(lam) * Uᴴ` with unitary `U = U0.submatrix id σ`, and
  -- express `B_Cᴴ * B_C = Yᴴ * Y` where `Y = diag(√lam) * (Uᴴ * P_C)`!
  let U0 : Matrix (Fin D) (Fin D) ℂ := (hpsd.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  let U : Matrix (Fin D) (Fin D) ℂ := U0.submatrix id σ
  have hU0l : U0ᴴ * U0 = 1 := Unitary.coe_star_mul_self hpsd.isHermitian.eigenvectorUnitary
  have hU0r : U0 * U0ᴴ = 1 := Unitary.coe_mul_star_self hpsd.isHermitian.eigenvectorUnitary
  have hUl : Uᴴ * U = 1 := by
    ext p q; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.submatrix_apply, id_eq]
    have h := congrFun (congrFun hU0l (σ p)) (σ q)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, σ.injective.eq_iff] using h
  have hUr : U * Uᴴ = 1 := by
    ext p q; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.submatrix_apply, id_eq]
    rw [Fintype.sum_equiv σ _ (fun r => U0 p r * star (U0 q r)) (fun _ => rfl)]
    exact congrFun (congrFun hU0r p) q
  have hspec : Bᴴ * B = U * Matrix.diagonal (fun r => (lam r : ℂ)) * Uᴴ := by
    have h0 := spectral_theorem_eq hpsd.isHermitian
    rw [h0]
    ext p q
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, U, Matrix.submatrix_apply, id_eq,
      Matrix.conjTranspose_apply, lam, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
  let P_C : Matrix (Fin D) (Fin k) ℂ := Matrix.of fun p a => if p = C a then 1 else 0
  have hBC_eq : B_C = B * P_C := by
    ext p a; simp only [B_C, Matrix.submatrix_apply, id_eq, Matrix.mul_apply, P_C, Matrix.of_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hPC_orth : P_Cᴴ * P_C = 1 := by
    ext a b; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P_C, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (C b)]
    · by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab, C.injective.ne hab, C.injective.ne (Ne.symm hab)]
    · intro p _ hp; simp [hp]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  let Dsqrt : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal fun r => (Real.sqrt (lam r) : ℂ)
  have hDsqrt_herm : Dsqrtᴴ = Dsqrt := by
    ext p q; simp only [Matrix.conjTranspose_apply, Dsqrt, Matrix.diagonal_apply]
    by_cases h : p = q
    · subst h; simp
    · simp [h, Ne.symm h]
  have hDsqrt_sq : Dsqrtᴴ * Dsqrt = Matrix.diagonal (fun r => (lam r : ℂ)) := by
    rw [hDsqrt_herm, Matrix.diagonal_mul_diagonal]
    ext p q; simp only [Matrix.diagonal_apply]
    split_ifs with h
    · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nn p)]
    · rfl
  let Q : Matrix (Fin D) (Fin k) ℂ := Uᴴ * P_C
  let Y : Matrix (Fin D) (Fin k) ℂ := Dsqrt * Q
  have hgram_eq : gramDet B_C = gramDet Y := by
    unfold gramDet; congr 2
    rw [hBC_eq]
    calc (B * P_C)ᴴ * (B * P_C) = P_Cᴴ * (Bᴴ * B) * P_C := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = P_Cᴴ * (U * (Dsqrtᴴ * Dsqrt) * Uᴴ) * P_C := by rw [hspec, hDsqrt_sq]
      _ = (Dsqrt * (Uᴴ * P_C))ᴴ * (Dsqrt * (Uᴴ * P_C)) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hQ_gram : gramDet Q = 1 := by
    unfold gramDet
    have hQQ : Qᴴ * Q = 1 := by
      dsimp only [Q]
      calc (Uᴴ * P_C)ᴴ * (Uᴴ * P_C) = P_Cᴴ * (U * Uᴴ) * P_C := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by rw [hUr, Matrix.mul_one, hPC_orth]
    rw [hQQ, Matrix.det_one, Complex.one_re]
  -- Step 3: Expand `gramDet Y` by Cauchy–Binet and pull out `∏_{r < k} lam r`!
  refine hminor_le_gram.trans ?_
  rw [hgram_eq, gramDet_eq_sum_orderEmb_norm_sq]
  have hterm_le : ∀ I : Fin k ↪o Fin D,
      ‖(Y.submatrix I id).det‖ ^ 2 ≤
        (∏ r : Fin k, lam ⟨r.1, lt_of_lt_of_le r.2 hk⟩) * ‖(Q.submatrix I id).det‖ ^ 2 := fun I => by
    have hYsub : Y.submatrix I id = Matrix.diagonal (fun a : Fin k => (Real.sqrt (lam (I a)) : ℂ)) * Q.submatrix I id := by
      ext a b
      simp only [Y, Dsqrt, Matrix.submatrix_apply, id_eq, Matrix.diagonal_mul]
    rw [hYsub, Matrix.det_mul, Matrix.det_diagonal, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
    have hprod_eq : ∏ a : Fin k, ‖(Real.sqrt (lam (I a)) : ℂ)‖ ^ 2 = ∏ a : Fin k, lam (I a) :=
      Finset.prod_congr rfl fun a _ => by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hlam_nn _)]
    rw [hprod_eq]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine Finset.prod_le_prod₀ (fun a _ => hlam_nn (I a)) fun a _ => ?_
    -- Since `I : Fin k ↪o Fin D` is strictly monotone, `a.1 ≤ (I a).1`!
    have ha_le : (⟨a.1, lt_of_lt_of_le a.2 hk⟩ : Fin D) ≤ I a := by
      have hind : ∀ (m : ℕ) (hm : m < k), m ≤ (I ⟨m, hm⟩).1 := by
        intro m
        induction m with
        | zero => intro _; exact Nat.zero_le _
        | succ m' ih =>
          intro hm
          have hlt : I ⟨m', by omega⟩ < I ⟨m' + 1, hm⟩ := I.strictMono (show (⟨m', by omega⟩ : Fin k) < ⟨m' + 1, hm⟩ from Nat.lt_succ_self m')
          have h1 := ih (by omega)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 hlt)
      exact hind a.1 a.2
    exact hlam_anti ha_le
  calc ∑ I : Fin k ↪o Fin D, ‖(Y.submatrix I id).det‖ ^ 2
      ≤ ∑ I : Fin k ↪o Fin D, (∏ r : Fin k, lam ⟨r.1, lt_of_lt_of_le r.2 hk⟩) * ‖(Q.submatrix I id).det‖ ^ 2 :=
        Finset.sum_le_sum fun I _ => hterm_le I
    _ = (∏ r : Fin k, lam ⟨r.1, lt_of_lt_of_le r.2 hk⟩) * ∑ I : Fin k ↪o Fin D, ‖(Q.submatrix I id).det‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = ∏ r : Fin k, lam ⟨r.1, lt_of_lt_of_le r.2 hk⟩ := by
        rw [← gramDet_eq_sum_orderEmb_norm_sq, hQ_gram, mul_one]

end CauchyBinetAndKyFan

section GeneralizedBruhat

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

/-- Inverse of an invertible upper-triangular matrix is upper triangular, with inverted diagonal entries. -/
private lemma upperTriangular_inv {L : Type*} [Field L] {n : ℕ}
    {T : Matrix (Fin n) (Fin n) L} (hT : IsUnit T.det) (htri : T.BlockTriangular id) :
    T⁻¹.BlockTriangular id ∧ ∀ i : Fin n, T⁻¹ i i = (T i i)⁻¹ := by
  have hmul : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hT
  have hdiag_ne : ∀ i : Fin n, T i i ≠ 0 := fun i h0 => by
    have hdet := Matrix.det_of_upperTriangular htri
    exact hT.ne_zero (hdet.trans (Finset.prod_eq_zero (Finset.mem_univ i) h0))
  -- Prove `T⁻¹ p q = 0` for `q < p` by strong induction on `n - 1 - p.1`!
  have htri_inv : ∀ p q : Fin n, q < p → T⁻¹ p q = 0 := by
    intro p
    have hstrong : ∀ d : ℕ, ∀ p : Fin n, n - 1 - p.1 = d → ∀ q : Fin n, q < p → T⁻¹ p q = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro p hp q hqp
        have h := congrFun (congrFun hmul p) q
        rw [Matrix.mul_apply, Matrix.one_apply_ne (ne_of_gt hqp)] at h
        have hterm : ∀ r : Fin n, r ≠ p → T p r * T⁻¹ r q = 0 := fun r hr => by
          rcases lt_or_gt_of_ne hr with hlt | hgt
          · rw [htri hlt, zero_mul]
          · have hd_lt : n - 1 - r.1 < d := by have := r.2; omega
            rw [ih (n - 1 - r.1) hd_lt r rfl q (lt_trans hqp hgt), mul_zero]
        rw [Finset.sum_eq_single p (fun r _ hr => hterm r hr) (fun hm => absurd (Finset.mem_univ p) hm)] at h
        exact (mul_eq_zero.mp h).resolve_left (hdiag_ne p)
    exact hstrong (n - 1 - p.1) p rfl
  refine ⟨htri_inv, fun i => ?_⟩
  have h := congrFun (congrFun hmul i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have hterm : ∀ r : Fin n, r ≠ i → T i r * T⁻¹ r i = 0 := fun r hr => by
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · rw [htri hlt, zero_mul]
    · rw [htri_inv r i hgt, mul_zero]
  rw [Finset.sum_eq_single i (fun r _ hr => hterm r hr) (fun hm => absurd (Finset.mem_univ i) hm)] at h
  exact eq_inv_of_mul_eq_one_right h

/-- Every entry of the inverse of a unimodular integral matrix over a non-archimedean field has norm `≤ 1`. -/
private lemma inv_entries_le_one_of_unimodular {L : Type*} [Field L] {n : ℕ}
    {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {V : Matrix (Fin n) (Fin n) L} (hVle : ∀ p q, v (V p q) ≤ 1) (hVdet : v V.det = 1) :
    ∀ p q, v (V⁻¹ p q) ≤ 1 := by
  intro p q
  have hV_ne : V.det ≠ 0 := fun h0 => by rw [h0, map_zero] at hVdet; norm_num at hVdet
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', map_mul, map_inv₀,
    hVdet, inv_one, one_mul, Matrix.adjugate_apply]
  have hupdate : ∀ r c, v ((V.updateRow q (Pi.single p 1)) r c) ≤ 1 := fun r c => by
    by_cases hr : r = q
    · subst hr; rw [Matrix.updateRow_self]; by_cases hc : c = p <;> simp [Pi.single_apply, hc]
    · rw [Matrix.updateRow_ne hr]; exact hVle r c
  exact det_le_one_of_entries_le_one hv hupdate

/-- Left multiplication by an integral matrix `V` with `v (det V) = 1` preserves `extMaxNorm`. -/
private lemma extMaxNorm_mul_left_unimodular {L : Type*} [Field L] {n r : ℕ}
    {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {V : Matrix (Fin n) (Fin n) L} (hVle : ∀ p q, v (V p q) ≤ 1) (hVdet : v V.det = 1)
    (B : Matrix (Fin n) (Fin r) L) :
    extMaxNorm v (V * B) = extMaxNorm v B := by
  have hle : ∀ (U : Matrix (Fin n) (Fin n) L) (X : Matrix (Fin n) (Fin r) L),
      (∀ p q, v (U p q) ≤ 1) → extMaxNorm v (U * X) ≤ extMaxNorm v X := fun U X hU => by
    rw [extMaxNorm_le_iff v _ (extMaxNorm_nonneg v X)]
    intro I
    have hsub : (U * X).submatrix I id = U.submatrix I id * X := by ext a b; simp [Matrix.mul_apply]
    rw [hsub, det_mul_rect_eq_sum_orderEmb]
    by_cases hrn : r ≤ n
    · have hne : (Finset.univ : Finset (Fin r ↪o Fin n)).Nonempty :=
        ⟨⟨Fin.castLEEmb hrn, fun {_ _} => Iff.rfl⟩, Finset.mem_univ _⟩
      obtain ⟨J, _, hJ⟩ := hv.finset_image_add_of_nonempty
        (fun J : Fin r ↪o Fin n => ((U.submatrix I id).submatrix id J).det * (X.submatrix J id).det) hne
      refine hJ.trans ?_
      rw [map_mul]
      have hUdet : v ((U.submatrix I id).submatrix id J).det ≤ 1 :=
        det_le_one_of_entries_le_one hv fun a b => hU (I a) (J b)
      have hXdet : v (X.submatrix J id).det ≤ extMaxNorm v X := minor_le_extMaxNorm v X J.toEmbedding
      calc v ((U.submatrix I id).submatrix id J).det * v (X.submatrix J id).det
          ≤ 1 * extMaxNorm v X := mul_le_mul hUdet hXdet (v.nonneg _) zero_le_one
        _ = extMaxNorm v X := one_mul _
    · have hemp : IsEmpty (Fin r ↪o Fin n) := ⟨fun J => hrn (by
        have := Fintype.card_le_of_injective J J.injective; simpa using this)⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty, map_zero]
      exact extMaxNorm_nonneg v X
  have hV_unit : IsUnit V.det := isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, map_zero] at hVdet; norm_num at hVdet
  have hVinv_le := inv_entries_le_one_of_unimodular hv hVle hVdet
  apply le_antisymm (hle V B hVle)
  have hback : B = V⁻¹ * (V * B) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul V hV_unit, Matrix.one_mul]
  conv_lhs => rw [hback]
  exact hle V⁻¹ (V * B) hVinv_le

/-- For an upper-triangular matrix `T : n × n`, `extMaxNorm v (T.submatrix id (Fin.castLEEmb hk)) = ∏_{j < k} v (T j j)`. -/
private lemma extMaxNorm_upperTriangular_prefix {L : Type*} [Field L] {n k : ℕ} (hk : k ≤ n)
    {v : AbsoluteValue L ℝ} {T : Matrix (Fin n) (Fin n) L} (htri : T.BlockTriangular id) :
    extMaxNorm v (T.submatrix id (Fin.castLEEmb hk)) =
      ∏ j : Fin k, v (T ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
  let B := T.submatrix id (Fin.castLEEmb hk)
  let I0 : Fin k ↪ Fin n := Fin.castLEEmb hk
  have hI0_det : (B.submatrix I0 id).det =
      ∏ j : Fin k, T ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
    have htri' : (B.submatrix I0 id).BlockTriangular id := fun a b hab =>
      htri (show (⟨b.1, lt_of_lt_of_le b.2 hk⟩ : Fin n) < ⟨a.1, lt_of_lt_of_le a.2 hk⟩ from hab)
    rw [Matrix.det_of_upperTriangular htri']
    rfl
  apply le_antisymm
  · rw [extMaxNorm_le_iff v B (Finset.prod_nonneg fun _ _ => v.nonneg _)]
    intro I
    by_cases hbound : ∀ a : Fin k, (I a).1 < k
    · -- `I` is a permutation of `I0`!
      let σfun : Fin k → Fin k := fun a => ⟨(I a).1, hbound a⟩
      have hσ_inj : Function.Injective σfun := fun a b h =>
        I.injective (Fin.ext (by simpa [σfun] using congrArg Fin.val h))
      let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
      have hsub : B.submatrix I id = (B.submatrix I0 id).submatrix σ id := by
        ext a b; simp [B, I0, σ, σfun]
      rw [hsub, Matrix.det_permute, map_mul, hI0_det, map_prod]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    · push Not at hbound
      obtain ⟨a0, ha0⟩ := hbound
      have hrow0 : ∀ b : Fin k, (B.submatrix I id) a0 b = 0 := fun b =>
        htri (show (⟨b.1, lt_of_lt_of_le b.2 hk⟩ : Fin n) < I a0 from Nat.lt_of_lt_of_le b.2 ha0)
      rw [Matrix.det_eq_zero_of_row_eq_zero a0 hrow0, map_zero]
      exact Finset.prod_nonneg fun _ _ => v.nonneg _
  · rw [← map_prod, ← hI0_det]
    exact minor_le_extMaxNorm v B I0

/-- For an upper-triangular complex matrix `T : n × n`, `gramDet (T.submatrix id (Fin.castLEEmb hk)) = ∏_{j < k} ‖T j j‖^2`. -/
private lemma gramDet_upperTriangular_prefix {n k : ℕ} (hk : k ≤ n)
    {T : Matrix (Fin n) (Fin n) ℂ} (htri : T.BlockTriangular id) :
    gramDet (T.submatrix id (Fin.castLEEmb hk)) =
      ∏ j : Fin k, ‖T ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ⟨j.1, lt_of_lt_of_le j.2 hk⟩‖ ^ 2 := by
  let B := T.submatrix id (Fin.castLEEmb hk)
  let I0 : Fin k ↪o Fin n := ⟨Fin.castLEEmb hk, fun {_ _} => Iff.rfl⟩
  rw [gramDet_eq_sum_orderEmb_norm_sq]
  rw [Finset.sum_eq_single I0]
  · have htri' : (B.submatrix I0 id).BlockTriangular id := fun a b hab =>
      htri (show (⟨b.1, lt_of_lt_of_le b.2 hk⟩ : Fin n) < ⟨a.1, lt_of_lt_of_le a.2 hk⟩ from hab)
    rw [Matrix.det_of_upperTriangular htri', norm_prod, ← Finset.prod_pow]
    rfl
  · intro I _ hne
    have hex : ∃ a0 : Fin k, k ≤ (I a0).1 := by
      by_contra hall; push Not at hall
      apply hne
      ext a
      -- If `∀ a, (I a).1 < k` and `I` is strictly monotone, then `I a = ⟨a.1, _⟩`!
      have hind1 : ∀ (m : ℕ) (hm : m < k), m ≤ (I ⟨m, hm⟩).1 := by
        intro m; induction m with
        | zero => intro _; exact Nat.zero_le _
        | succ m' ih =>
          intro hm
          have hlt := I.strictMono (show (⟨m', by omega⟩ : Fin k) < ⟨m' + 1, hm⟩ from Nat.lt_succ_self m')
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
      have hind2 : ∀ (d : ℕ) (m : ℕ) (hm : m < k), k - 1 - m = d → (I ⟨m, hm⟩).1 ≤ m := by
        intro d; induction d with
        | zero => intro m hm h0; have := hall ⟨m, hm⟩; omega
        | succ d' ih =>
          intro m hm h0
          have hlt := I.strictMono (show (⟨m, hm⟩ : Fin k) < ⟨m + 1, by omega⟩ from Nat.lt_succ_self m)
          have h1 := ih (m + 1) (by omega) (by omega)
          exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt h1)
      have h1 := hind1 a.1 a.2
      have h2 := hind2 (k - 1 - a.1) a.1 a.2 rfl
      simp only [Fin.eta] at h1 h2
      change (I a).1 = a.1; omega
    obtain ⟨a0, ha0⟩ := hex
    have hrow0 : ∀ b : Fin k, (B.submatrix I id) a0 b = 0 := fun b =>
      htri (show (⟨b.1, lt_of_lt_of_le b.2 hk⟩ : Fin n) < I a0 from Nat.lt_of_lt_of_le b.2 ha0)
    rw [Matrix.det_eq_zero_of_row_eq_zero a0 hrow0, norm_zero, zero_pow (by norm_num)]
  · intro hm; exact absurd (Finset.mem_univ I0) hm

/-- **Prefix 1D Quotient Degree Formula from Local Upper-Triangularization**:
Given an `AdelicMetric E` and an invertible algebraic basis `Q ∈ GL_D(K)`, let
`T_inf v` (from `exists_arch_qr (E.archMat v * Q_v)`) and `T_fin w` (from `exists_nonarch_ut_left`)
be upper-triangular local matrices at every place. Then for every `c : Fin D`, letting
`U_k = span {cols < k of Q}`, we have
`deg E U_{c+1} - deg E U_c = -(∑_{v|∞} n_v log ‖T_inf v c c‖ + ∑ᶠ w, finWeight K * log |T_fin w c c|_w)`. -/
private lemma prefix_deg_step_eq_ut_diag (E : AdelicMetric K D) (Q : Matrix (Fin D) (Fin D) K)
    (hQ : IsUnit Q.det)
    (T_inf : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ)
    (U_inf : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ)
    (hUl : ∀ v, (U_inf v)ᴴ * U_inf v = 1)
    (hT_inf_tri : ∀ v, (T_inf v).BlockTriangular id)
    (hT_inf_eq : ∀ v, E.archMat v * Q.map v.embedding = U_inf v * T_inf v)
    (tfinDiag : FinitePlace K → Fin D → ℝ)
    (htfin_pos : ∀ w c, 0 < tfinDiag w c)
    (htfin_ext : ∀ (w : FinitePlace K) (k : ℕ) (hk : k ≤ D),
      finLocalExtNorm E w (Q.submatrix id (Fin.castLEEmb hk)) =
        ∏ j : Fin k, tfinDiag w ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
    (c : Fin D) :
    let U : ∀ k : ℕ, k ≤ D → Submodule K (Fin D → K) := fun k hk =>
      LinearMap.range (Matrix.toLin' (Q.submatrix id (Fin.castLEEmb hk)))
    (Function.support fun w : FinitePlace K => finWeight K * Real.log (tfinDiag w c)).Finite ∧
    deg E (U (c.1 + 1) (Nat.succ_le_of_lt c.2)) - deg E (U c.1 c.2.le) =
      -(∑ v : InfinitePlace K, infWeight v * Real.log ‖T_inf v c c‖) -
        ∑ᶠ w : FinitePlace K, finWeight K * Real.log (tfinDiag w c) := by
  classical
  intro U
  have hQ_inj : Function.Injective (Matrix.toLin' Q) := by
    intro x y hxy
    have h1 := congrArg (Q⁻¹ *ᵥ ·) hxy
    simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ] using h1
  have hpref_inj : ∀ (k : ℕ) (hk : k ≤ D), Function.Injective (Matrix.toLin' (Q.submatrix id (Fin.castLEEmb hk))) := by
    intro k hk x y hxy
    let x' : Fin D → K := fun j => if hj : j.1 < k then x ⟨j.1, hj⟩ else 0
    let y' : Fin D → K := fun j => if hj : j.1 < k then y ⟨j.1, hj⟩ else 0
    have hEq : Matrix.toLin' Q x' = Matrix.toLin' Q y' := by
      ext p; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      have hsum_eq : ∀ z : Fin k → K,
          ∑ j : Fin D, Q p j * (if hj : j.1 < k then z ⟨j.1, hj⟩ else 0) =
          ∑ j : Fin k, Q p ⟨j.1, lt_of_lt_of_le j.2 hk⟩ * z j := fun z => by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin D => j.1 < k)]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin D => ¬ j.1 < k),
            Q p j * (if hj : j.1 < k then z ⟨j.1, hj⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k))
          (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
          (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
      rw [hsum_eq x, hsum_eq y]
      exact congrFun hxy p
    have hxy' := hQ_inj hEq
    ext j
    have := congrFun hxy' ⟨j.1, lt_of_lt_of_le j.2 hk⟩
    simpa [x', y', j.2] using this
  let Q1 := Q.submatrix id (Fin.castLEEmb (Nat.succ_le_of_lt c.2))
  let Q0 := Q.submatrix id (Fin.castLEEmb c.2.le)
  have hdeg1 : deg E (U (c.1 + 1) (Nat.succ_le_of_lt c.2)) = degOfMat E Q1 :=
    deg_eq_of_basis E (hpref_inj _ _) rfl
  have hdeg0 : deg E (U c.1 c.2.le) = degOfMat E Q0 :=
    deg_eq_of_basis E (hpref_inj _ _) rfl
  -- Finite support of `tfinDiag w c` follows from finite support of `finLocalExtNorm E w Q1` and `Q0`!
  have hfin_ratio : ∀ w : FinitePlace K,
      finLocalExtNorm E w Q1 = finLocalExtNorm E w Q0 * tfinDiag w c := fun w => by
    rw [htfin_ext w (c.1 + 1) (Nat.succ_le_of_lt c.2), htfin_ext w c.1 c.2.le]
    rw [Fin.prod_univ_castSucc]; rfl
  have hfin_log_eq : ∀ w : FinitePlace K,
      -finWeight K * Real.log (finLocalExtNorm E w Q1) - (-finWeight K * Real.log (finLocalExtNorm E w Q0)) =
      -(finWeight K * Real.log (tfinDiag w c)) := fun w => by
    rw [hfin_ratio w, Real.log_mul (finLocalExtNorm_pos E w (hpref_inj _ _)).ne' (htfin_pos w c).ne']
    ring
  have hs1 := finWeight_log_finLocalExtNorm_finite_support E (hpref_inj (c.1 + 1) (Nat.succ_le_of_lt c.2))
  have hs0 := finWeight_log_finLocalExtNorm_finite_support E (hpref_inj c.1 c.2.le)
  have hsupp_c : (Function.support fun w : FinitePlace K => finWeight K * Real.log (tfinDiag w c)).Finite := by
    refine (hs1.union hs0).subset fun w hw => ?_
    by_contra hnot
    have hnot1 : w ∉ Function.support (fun w => -finWeight K * Real.log (finLocalExtNorm E w Q1)) :=
      fun h => hnot (Or.inl h)
    have hnot0 : w ∉ Function.support (fun w => -finWeight K * Real.log (finLocalExtNorm E w Q0)) :=
      fun h => hnot (Or.inr h)
    rw [Function.mem_support, not_not] at hnot1 hnot0
    have hsub := hfin_log_eq w
    rw [hnot1, hnot0, sub_self] at hsub
    exact hw (neg_eq_zero.mp hsub.symm)
  refine ⟨hsupp_c, ?_⟩
  rw [hdeg1, hdeg0]
  unfold degOfMat
  -- Archimedean difference:
  have harch_ratio : ∀ v : InfinitePlace K,
      archLocalGramDet E v Q1 = archLocalGramDet E v Q0 * ‖T_inf v c c‖ ^ 2 := fun v => by
    have hgram : ∀ (k : ℕ) (hk : k ≤ D),
        archLocalGramDet E v (Q.submatrix id (Fin.castLEEmb hk)) =
        ∏ j : Fin k, ‖T_inf v ⟨j.1, lt_of_lt_of_le j.2 hk⟩ ⟨j.1, lt_of_lt_of_le j.2 hk⟩‖ ^ 2 := fun k hk => by
      unfold archLocalGramDet
      have hmul_sub : E.archMat v * (Q.submatrix id (Fin.castLEEmb hk)).map v.embedding =
          U_inf v * (T_inf v).submatrix id (Fin.castLEEmb hk) := by
        have h1 : E.archMat v * (Q.submatrix id (Fin.castLEEmb hk)).map v.embedding =
            (E.archMat v * Q.map v.embedding).submatrix id (Fin.castLEEmb hk) := by
          ext p j; simp [Matrix.mul_apply]
        rw [h1, hT_inf_eq v]
        ext p j; simp [Matrix.mul_apply]
      rw [hmul_sub, gramDet_unitary_mul_left (hUl v), gramDet_upperTriangular_prefix hk (hT_inf_tri v)]
    rw [hgram (c.1 + 1) (Nat.succ_le_of_lt c.2), hgram c.1 c.2.le, Fin.prod_univ_castSucc]; rfl
  have hT_diag_pos : ∀ v : InfinitePlace K, 0 < ‖T_inf v c c‖ := fun v => by
    have h1 := harch_ratio v
    have hpos1 := archLocalGramDet_pos E v (hpref_inj (c.1 + 1) (Nat.succ_le_of_lt c.2))
    have hpos0 := archLocalGramDet_pos E v (hpref_inj c.1 c.2.le)
    rw [h1] at hpos1
    have hsq_pos : 0 < ‖T_inf v c c‖ ^ 2 := pos_of_mul_pos_right hpos1 hpos0.le
    exact norm_pos_iff.mpr fun h0 => by rw [h0, norm_zero, zero_pow (by norm_num)] at hsq_pos; exact lt_irrefl 0 hsq_pos
  have harch_diff :
      (∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v Q1)) -
      (∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v Q0)) =
      -(∑ v : InfinitePlace K, infWeight v * Real.log ‖T_inf v c c‖) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hQ0_pos : 0 < archLocalGramDet E v Q0 := archLocalGramDet_pos E v (hpref_inj c.1 c.2.le)
    rw [harch_ratio v, Real.log_mul hQ0_pos.ne' (pow_pos (hT_diag_pos v) 2).ne', Real.log_pow]
    push_cast; ring
  -- Non-archimedean difference:
  let S := (hs1.union hs0).toFinset
  have hsub1 : Function.support (fun w => -finWeight K * Real.log (finLocalExtNorm E w Q1)) ⊆ (S : Set (FinitePlace K)) :=
    fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inl hw)
  have hsub0 : Function.support (fun w => -finWeight K * Real.log (finLocalExtNorm E w Q0)) ⊆ (S : Set (FinitePlace K)) :=
    fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inr hw)
  have hsubc : Function.support (fun w => finWeight K * Real.log (tfinDiag w c)) ⊆ (S : Set (FinitePlace K)) :=
    fun w hw => Set.Finite.mem_toFinset _ |>.mpr (by
      by_contra hnot
      have h1 : -finWeight K * Real.log (finLocalExtNorm E w Q1) = 0 := by
        by_contra hne; exact hnot (Or.inl hne)
      have h0 : -finWeight K * Real.log (finLocalExtNorm E w Q0) = 0 := by
        by_contra hne; exact hnot (Or.inr hne)
      have := hfin_log_eq w; rw [h1, h0, sub_self] at this
      exact hw (neg_eq_zero.mp this.symm))
  have hfin_diff :
      (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm E w Q1)) -
      (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm E w Q0)) =
      -(∑ᶠ w : FinitePlace K, finWeight K * Real.log (tfinDiag w c)) := by
    rw [finsum_eq_sum_of_support_subset _ hsub1, finsum_eq_sum_of_support_subset _ hsub0,
      finsum_eq_sum_of_support_subset _ hsubc, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => hfin_log_eq w
  linarith

/-- **Generalized Bruhat Partial-Permutation Basis Construction** for a single slice `A : Mat_D(K)`
with respect to a source filtration `E_•` (length `p`) and target filtration `F_•` (length `q`):
produces invertible `Q_src, Q_tgt ∈ GL_D(K)` with monotone layer labels `isrc : Fin D → Fin p`,
`jtgt : Fin D → Fin q`, and `rk = A.rank` matched pivots `(d h, c h)` (`h : Fin rk`) such that:
1. `Q_src` is ordered by increasing `(isrc c, jtgt0 c)` (`jtgt0 = 0` for `ker A`, `j + 1` for target layer `j`),
   and its prefixes recover all `E_r` and intermediate subspaces `E_i + (E_{i+1} ∩ A⁻¹ F_s)`.
2. `Q_tgt` is ordered by increasing `(jtgt d, itgt d)` (`itgt = i` for matched `A(E_{i+1})`, `p` for unused),
   and its prefixes recover all `F_s` and intermediate subspaces `F_j + (F_{j+1} ∩ A(E_r))`.
3. `Q_tgt⁻¹ * A * Q_src` is the exact 0–1 partial permutation matrix with `1`s at `(d h, c h)`. -/
theorem exists_generalized_bruhat_bases {F : Type*} [Field F] {D p q : ℕ}
    (A : Matrix (Fin D) (Fin D) F)
    (E : Fin (p + 1) → Submodule F (Fin D → F))
    (hE0 : E 0 = ⊥) (hEtop : E ⟨p, Nat.lt_succ_self p⟩ = ⊤) (hEmono : Monotone E)
    (Fsub : Fin (q + 1) → Submodule F (Fin D → F))
    (hF0 : Fsub 0 = ⊥) (hFtop : Fsub ⟨q, Nat.lt_succ_self q⟩ = ⊤) (hFmono : Monotone Fsub) :
    ∃ (Q_src Q_tgt : Matrix (Fin D) (Fin D) F)
      (isrc : Fin D → Fin p) (jtgt0 : Fin D → Fin (q + 1))
      (jtgt : Fin D → Fin q) (itgt : Fin D → Fin (p + 1))
      (rk : ℕ) (cEmb dEmb : Fin rk ↪ Fin D),
      IsUnit Q_src.det ∧ IsUnit Q_tgt.det ∧
      Monotone isrc ∧ Monotone jtgt ∧
      (∀ c1 c2 : Fin D, isrc c1 = isrc c2 → c1 ≤ c2 → jtgt0 c1 ≤ jtgt0 c2) ∧
      (∀ d1 d2 : Fin D, jtgt d1 = jtgt d2 → d1 ≤ d2 → itgt d1 ≤ itgt d2) ∧
      (∀ r : Fin (p + 1), E r = Submodule.span F {v | ∃ c : Fin D, (isrc c).1 < r.1 ∧ v = fun u => Q_src u c}) ∧
      (∀ s : Fin (q + 1), Fsub s = Submodule.span F {v | ∃ d : Fin D, (jtgt d).1 < s.1 ∧ v = fun u => Q_tgt u d}) ∧
      (∀ r : Fin (p + 1), ∀ s : Fin (q + 1),
        (E r ⊓ Submodule.comap (Matrix.toLin' A) (Fsub s)) =
          Submodule.span F {v | ∃ c : Fin D, (isrc c).1 < r.1 ∧ (jtgt0 c).1 < s.1 + 1 ∧ v = fun u => Q_src u c}) ∧
      (∀ h : Fin rk, 0 < (jtgt0 (cEmb h)).1 ∧
        (jtgt (dEmb h)).1 + 1 = (jtgt0 (cEmb h)).1 ∧
        (itgt (dEmb h)).1 = (isrc (cEmb h)).1) ∧
      (∀ c : Fin D, (∃ h : Fin rk, cEmb h = c) ↔ 0 < (jtgt0 c).1) ∧
      (∀ d : Fin D, (∃ h : Fin rk, dEmb h = d) ↔ (itgt d).1 < p) ∧
      (∀ d c : Fin D, (Q_tgt⁻¹ * A * Q_src) d c = if ∃ h : Fin rk, dEmb h = d ∧ cEmb h = c then 1 else 0) := by
  classical
  -- Step 1: Build the inverse-image chain `E' : Fin (q + 2) → Submodule` (`E' 0 = ⊥`, `E' (s+1) = A⁻¹(Fsub s)`)!
  let E' : Fin (q + 2) → Submodule F (Fin D → F) := fun t =>
    Fin.cases ⊥ (fun s : Fin (q + 1) => Submodule.comap (Matrix.toLin' A) (Fsub s)) t
  have hE'0 : E' 0 = ⊥ := rfl
  have hE'top : E' ⟨q + 1, Nat.lt_succ_self (q + 1)⟩ = ⊤ := by
    change Submodule.comap (Matrix.toLin' A) (Fsub ⟨q, Nat.lt_succ_self q⟩) = ⊤
    rw [hFtop]; exact Submodule.comap_top (Matrix.toLin' A)
  have hE'mono : Monotone E' := fun a b hab => by
    cases a using Fin.cases with
    | zero => exact bot_le
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact absurd hab (not_le.mpr (Fin.succ_pos a'))
      | succ b' => exact Submodule.comap_mono (hFmono (Fin.succ_le_succ_iff.mp hab))
  -- Apply `exists_common_adapted_basis` to `(E, E')`!
  obtain ⟨Q0, ia0, ib0, hQ0_unit, hE_Q0, hE'_Q0⟩ :=
    exists_common_adapted_basis E E' hE0 hEtop hEmono hE'0 hE'top hE'mono
  -- Sort columns of `Q0` lexicographically by `(ia0 c, ib0 c)`!
  let keySrc : Fin D → ℕ := fun c => (ia0 c).1 * (q + 1) + (ib0 c).1
  let σSrc : Equiv.Perm (Fin D) := Tuple.sort keySrc
  let Q_src : Matrix (Fin D) (Fin D) F := Q0.submatrix id σSrc
  let isrc : Fin D → Fin p := fun c => ia0 (σSrc c)
  let jtgt0 : Fin D → Fin (q + 1) := fun c => ib0 (σSrc c)
  have hQsrc_unit : IsUnit Q_src.det := by
    dsimp only [Q_src]; rw [Matrix.det_permute']
    rcases Int.units_eq_one_or (Equiv.Perm.sign σSrc) with h | h <;> simp [h, hQ0_unit, hQ0_unit.ne_zero]
  have hkey_mono : Monotone (fun c => keySrc (σSrc c)) := Tuple.monotone_sort keySrc
  have hisrc_mono : Monotone isrc := fun c1 c2 h12 => by
    have hk := hkey_mono h12
    dsimp only [keySrc] at hk
    have hlt1 := (ib0 (σSrc c1)).2; have hlt2 := (ib0 (σSrc c2)).2
    change (ia0 (σSrc c1)).1 ≤ (ia0 (σSrc c2)).1
    by_contra hgt; push Not at hgt
    have hmul : ((ia0 (σSrc c2)).1 + 1) * (q + 1) ≤ (ia0 (σSrc c1)).1 * (q + 1) :=
      Nat.mul_le_mul_right (q + 1) hgt
    linarith
  have hjtgt0_mono : ∀ c1 c2 : Fin D, isrc c1 = isrc c2 → c1 ≤ c2 → jtgt0 c1 ≤ jtgt0 c2 := fun c1 c2 heq h12 => by
    have hk := hkey_mono h12
    dsimp only [keySrc] at hk
    have hval : (ia0 (σSrc c1)).1 = (ia0 (σSrc c2)).1 := congrArg Fin.val heq
    rw [hval] at hk
    exact Nat.le_of_add_le_add_left hk
  have hE_src : ∀ r : Fin (p + 1), E r = Submodule.span F {v | ∃ c : Fin D, (isrc c).1 < r.1 ∧ v = fun u => Q_src u c} := fun r => by
    rw [hE_Q0 r]; congr 1; ext v; simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨σSrc.symm c, by simpa [isrc] using hc, funext fun u => by simp [Q_src]⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨σSrc c, hc, rfl⟩
  have hE'_src : ∀ t : Fin (q + 2), E' t = Submodule.span F {v | ∃ c : Fin D, (jtgt0 c).1 < t.1 ∧ v = fun u => Q_src u c} := fun t => by
    rw [hE'_Q0 t]; congr 1; ext v; simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨σSrc.symm c, by simpa [jtgt0] using hc, funext fun u => by simp [Q_src]⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨σSrc c, hc, rfl⟩
  -- Intersection of coordinate spans of invertible `Q_src` equals span of intersection!
  have hQsrc_inj : Function.Injective (Matrix.toLin' Q_src) := by
    intro x y hxy
    have h1 := congrArg (Q_src⁻¹ *ᵥ ·) hxy
    simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q_src hQsrc_unit] using h1
  have hspan_coord : ∀ (P : Fin D → Prop) (x : Fin D → F),
      (Q_src *ᵥ x ∈ Submodule.span F {v | ∃ c : Fin D, P c ∧ v = fun u => Q_src u c}) ↔
        ∀ c : Fin D, ¬ P c → x c = 0 := fun P x => by
    constructor
    · intro hmem
      let S_sub : Submodule F (Fin D → F) :=
        { carrier := {y | ∀ c, ¬ P c → y c = 0}
          add_mem' := fun ha hb c hc => by simp [ha c hc, hb c hc]
          zero_mem' := fun _ _ => rfl
          smul_mem' := fun a _ hy c hc => by simp [hy c hc] }
      have hspan_le : Submodule.span F {v | ∃ c : Fin D, P c ∧ v = fun u => Q_src u c} ≤
          Submodule.map (Matrix.toLin' Q_src) S_sub := by
        rw [Submodule.span_le]
        rintro v ⟨c, hc, rfl⟩
        refine ⟨Pi.single c 1, fun c' hc' => ?_, ?_⟩
        · rw [Pi.single_apply, if_neg (fun (heq : c' = c) => hc' (heq ▸ hc))]
        · ext u; simp [Matrix.toLin'_apply, Matrix.mulVec_single_one]
      obtain ⟨y, hy, hyx⟩ := hspan_le hmem
      have hyeq : y = x := hQsrc_inj hyx
      exact hyeq ▸ hy
    · intro hsupp
      have hxeq : Q_src *ᵥ x = ∑ c : Fin D, x c • (fun u => Q_src u c) := by
        ext u; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      rw [hxeq]
      refine Submodule.sum_mem _ fun c _ => ?_
      by_cases hc : P c
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, rfl⟩)
      · rw [hsupp c hc, zero_smul]; exact Submodule.zero_mem _
  have hrect_src : ∀ (r : Fin (p + 1)) (s : Fin (q + 1)),
      E r ⊓ Submodule.comap (Matrix.toLin' A) (Fsub s) =
        Submodule.span F {v | ∃ c : Fin D, (isrc c).1 < r.1 ∧ (jtgt0 c).1 < s.1 + 1 ∧ v = fun u => Q_src u c} := fun r s => by
    have hs' : Submodule.comap (Matrix.toLin' A) (Fsub s) = E' s.succ := rfl
    have hset_eq : {v | ∃ c : Fin D, (isrc c).1 < r.1 ∧ (jtgt0 c).1 < s.1 + 1 ∧ v = fun u => Q_src u c} =
        {v | ∃ c : Fin D, ((isrc c).1 < r.1 ∧ (jtgt0 c).1 < s.1 + 1) ∧ v = fun u => Q_src u c} := by
      ext w; simp [and_assoc]
    rw [hs', hE_src r, hE'_src s.succ, hset_eq]
    ext v
    obtain ⟨x, rfl⟩ : ∃ x : Fin D → F, Q_src *ᵥ x = v :=
      ⟨Q_src⁻¹ *ᵥ v, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q_src hQsrc_unit, Matrix.one_mulVec]⟩
    simp only [Submodule.mem_inf, hspan_coord]
    constructor
    · rintro ⟨h1, h2⟩ c hc
      by_cases hr : (isrc c).1 < r.1
      · exact h2 c (fun hs => hc ⟨hr, hs⟩)
      · exact h1 c hr
    · intro h; exact ⟨fun c hr => h c (fun h' => hr h'.1), fun c hs => h c (fun h' => hs h'.2)⟩
  -- Step 2: Identify the non-kernel source columns `posSet := {c | 0 < (jtgt0 c).1}`, of cardinality `rk`!
  let posSet : Finset (Fin D) := Finset.univ.filter fun c => 0 < (jtgt0 c).1
  let rk := posSet.card
  let cEmb0 : Fin rk ↪o Fin D := posSet.orderEmbOfFin rfl
  -- For `c` with `jtgt0 c = 0`, `A *ᵥ (col c of Q_src) = 0`!
  have hker_col : ∀ c : Fin D, (jtgt0 c).1 = 0 → A *ᵥ (fun u => Q_src u c) = 0 := fun c hc0 => by
    have hmem : (fun u => Q_src u c) ∈ E' (⟨1, by omega⟩ : Fin (q + 2)) := by
      rw [hE'_src ⟨1, by omega⟩]; exact Submodule.subset_span ⟨c, by dsimp only; omega, rfl⟩
    have hF0_mem : A *ᵥ (fun u => Q_src u c) ∈ Fsub 0 := hmem
    rw [hF0, Submodule.mem_bot] at hF0_mem
    exact hF0_mem
  -- For each target layer `j : Fin q`, the vectors `{A(col c) | jtgt0 c = j + 1}` lie in `Fsub j.succ`
  -- and are linearly independent modulo `Fsub j.castSucc`!
  let imgVec : Fin D → (Fin D → F) := fun c => A *ᵥ (fun u => Q_src u c)
  -- `E' (s + 1) = A⁻¹(Fsub s)`, so `jtgt0 c = j + 1` means `col c ∈ E' (j + 2) = A⁻¹(Fsub (j + 1))`!
  have himg_layer : ∀ (j : Fin q) (c : Fin D), (jtgt0 c).1 = j.1 + 1 → imgVec c ∈ Fsub j.succ := fun j c hcj => by
    have hmem : (fun u => Q_src u c) ∈ E' j.succ.succ := by
      rw [hE'_src]; exact Submodule.subset_span ⟨c, by dsimp [Fin.succ]; omega, rfl⟩
    exact hmem
  -- Inside each target layer `j : Fin q`, let `L_j := Fsub j.castSucc ⊔ span {imgVec c | jtgt0 c = j + 1} ≤ Fsub j.succ`,
  -- and pick a complement `Rem_j` of `L_j` inside `Fsub j.succ`!
  let layerCols : Fin q → Finset (Fin D) := fun j => Finset.univ.filter fun c => (jtgt0 c).1 = j.1 + 1
  let Lsub : Fin q → Submodule F (Fin D → F) := fun j =>
    Fsub j.castSucc ⊔ Submodule.span F {v | ∃ c ∈ layerCols j, v = imgVec c}
  have hLsub_le : ∀ j : Fin q, Lsub j ≤ Fsub j.succ := fun j =>
    sup_le (hFmono (Fin.castSucc_le_succ j)) (Submodule.span_le.mpr fun v ⟨c, hc, hv⟩ =>
      hv ▸ himg_layer j c (Finset.mem_filter.mp hc).2)
  have hex_Rem : ∀ j : Fin q, ∃ R : Submodule F (Fin D → F),
      R ≤ Fsub j.succ ∧ Lsub j ⊓ R = ⊥ ∧ Lsub j ⊔ R = Fsub j.succ := fun j => by
    let L' : Submodule F (Fsub j.succ) := (Lsub j).comap (Fsub j.succ).subtype
    obtain ⟨R', hR'⟩ := Submodule.exists_isCompl L'
    refine ⟨R'.map (Fsub j.succ).subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
    · rw [eq_bot_iff]; intro v ⟨hvL, hvR⟩
      rcases hvR with ⟨⟨v, hvF⟩, hvR', rfl⟩
      have hmem : (⟨v, hvF⟩ : Fsub j.succ) ∈ L' ⊓ R' := ⟨hvL, hvR'⟩
      rw [hR'.inf_eq_bot, Submodule.mem_bot] at hmem
      rw [Submodule.mem_bot]; exact congrArg Subtype.val hmem
    · apply le_antisymm (sup_le (hLsub_le j) (Submodule.map_subtype_le _ _))
      intro v hvF
      have hmem : (⟨v, hvF⟩ : Fsub j.succ) ∈ L' ⊔ R' := by rw [hR'.sup_eq_top]; trivial
      obtain ⟨⟨x, hxF⟩, hxL, ⟨y, hyF⟩, hyR, hxy⟩ := Submodule.mem_sup.mp hmem
      have hv_eq : v = x + y := (congrArg Subtype.val hxy).symm
      rw [hv_eq]; exact Submodule.add_mem_sup hxL ⟨⟨y, hyF⟩, hyR, rfl⟩
  choose Rem hRem_le hRem_inf hRem_sup using hex_Rem
  -- Check linear independence of `{imgVec c | c ∈ layerCols j}` modulo `Fsub j.castSucc`, hence dim count!
  have hlayer_indep : ∀ (j : Fin q) (coeff : Fin D → F),
      (∑ c ∈ layerCols j, coeff c • imgVec c) ∈ Fsub j.castSucc →
        ∀ c ∈ layerCols j, coeff c = 0 := fun j coeff hmem => by
    let x : Fin D → F := fun c => if c ∈ layerCols j then coeff c else 0
    have hAx : A *ᵥ (Q_src *ᵥ x) = ∑ c ∈ layerCols j, coeff c • imgVec c := by
      have hQx : Q_src *ᵥ x = ∑ c ∈ layerCols j, coeff c • (fun u => Q_src u c) := by
        ext u; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x]
        rw [← Finset.sum_subset (Finset.subset_univ (layerCols j)) (fun c _ hc => by simp [hc])]
        refine Finset.sum_congr rfl fun c hc => by simp [hc, mul_comm]
      rw [hQx, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun c _ => by rw [Matrix.mulVec_smul]
    have hQx_in : Q_src *ᵥ x ∈ E' j.castSucc.succ := by
      change A *ᵥ (Q_src *ᵥ x) ∈ Fsub j.castSucc
      rwa [hAx]
    rw [hE'_src j.castSucc.succ, hspan_coord] at hQx_in
    intro c hc
    have hnot : ¬ (jtgt0 c).1 < (j.castSucc.succ).1 := by
      have h1 := (Finset.mem_filter.mp hc).2
      dsimp [Fin.castSucc, Fin.succ]; omega
    have hx0 := hQx_in c hnot
    simpa [x, hc] using hx0
  -- Dimension of `Fsub j.succ` minus `Fsub j.castSucc` equals `(layerCols j).card + finrank (Rem j)`!
  have hdim_layer : ∀ j : Fin q,
      Module.finrank F (Fsub j.castSucc) + (layerCols j).card + Module.finrank F (Rem j) =
        Module.finrank F (Fsub j.succ) := fun j => by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Lsub j) (Rem j)
    rw [hRem_sup j, hRem_inf j, finrank_bot, add_zero] at h1
    let S_j : Submodule F (Fin D → F) := Submodule.span F {v | ∃ c ∈ layerCols j, v = imgVec c}
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (Fsub j.castSucc) S_j
    have hinf_bot : Fsub j.castSucc ⊓ S_j = ⊥ := by
      rw [eq_bot_iff]; intro v ⟨hvF, hvS⟩
      rw [Submodule.mem_bot]
      have hspan_eq : S_j = Submodule.span F (Set.range (fun c : layerCols j => imgVec c.1)) := by
        dsimp only [S_j]; congr 1; ext w; simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists]
        exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩
      change v ∈ S_j at hvS
      rw [hspan_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hvS
      obtain ⟨g, rfl⟩ := hvS
      have hsum_eq : (g.sum fun (c : layerCols j) a => a • imgVec c.1) =
          ∑ c ∈ layerCols j, (if hc : c ∈ layerCols j then g ⟨c, hc⟩ else 0) • imgVec c := by
        rw [Finsupp.sum_fintype g (fun (c : layerCols j) a => a • imgVec c.1) (fun _ => zero_smul F _),
          ← Finset.sum_coe_sort (layerCols j)]
        refine Finset.sum_congr rfl fun c _ => by simp [c.2]
      rw [hsum_eq] at hvF ⊢
      exact Finset.sum_eq_zero fun c hc => by rw [hlayer_indep j _ hvF c hc, zero_smul]
    have hS_dim : Module.finrank F S_j = (layerCols j).card := by
      have hlin : LinearIndependent F (fun c : layerCols j => imgVec c.1) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg c
        have hsum_eq : ∑ x ∈ layerCols j, (if hx : x ∈ layerCols j then g ⟨x, hx⟩ else 0) • imgVec x = 0 := by
          rw [← Finset.sum_coe_sort (layerCols j)]
          simpa using hg
        have hmem0 : (∑ x ∈ layerCols j, (if hx : x ∈ layerCols j then g ⟨x, hx⟩ else 0) • imgVec x) ∈ Fsub j.castSucc := by
          rw [hsum_eq]; exact (Fsub j.castSucc).zero_mem
        have := hlayer_indep j _ hmem0 c.1 c.2
        simpa [c.2] using this
      have hspan_eq : S_j = Submodule.span F (Set.range (fun c : layerCols j => imgVec c.1)) := by
        dsimp only [S_j]; congr 1; ext w; simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists]
        exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩
      rw [hspan_eq, finrank_span_eq_card hlin, Fintype.card_coe]
    rw [hinf_bot, finrank_bot, add_zero, hS_dim] at h2
    change Module.finrank F (Lsub j) = Module.finrank F (Fsub j.castSucc) + (layerCols j).card at h2
    omega
  -- Sum over `j : Fin q` gives `∑ j, ((layerCols j).card + finrank (Rem j)) = D`!
  have hsum_tgt_dim : ∑ j : Fin q, ((layerCols j).card + Module.finrank F (Rem j)) = D := by
    have htele : ∀ (m : ℕ) (hm : m ≤ q),
        ∑ j ∈ Finset.univ.filter (fun j : Fin q => j.1 < m), ((layerCols j).card + Module.finrank F (Rem j)) =
          Module.finrank F (Fsub ⟨m, by omega⟩) := by
      intro m
      induction m with
      | zero =>
        intro _
        have h0 : Finset.univ.filter (fun j : Fin q => j.1 < 0) = ∅ := by ext j; simp
        rw [h0, Finset.sum_empty]
        change 0 = Module.finrank F (Fsub 0); rw [hF0, finrank_bot]
      | succ m' ih =>
        intro hm
        let j0 : Fin q := ⟨m', by omega⟩
        have hfilt : Finset.univ.filter (fun j : Fin q => j.1 < m' + 1) =
            insert j0 (Finset.univ.filter (fun j : Fin q => j.1 < m')) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j0]; omega
        have hnot : j0 ∉ Finset.univ.filter (fun j : Fin q => j.1 < m') := by simp [j0]
        rw [hfilt, Finset.sum_insert hnot, ih (by omega)]
        have := hdim_layer j0
        change Module.finrank F (Fsub ⟨m', by omega⟩) + (layerCols j0).card + Module.finrank F (Rem j0) =
          Module.finrank F (Fsub ⟨m' + 1, by omega⟩) at this
        omega
    have hfull := htele q le_rfl
    have hall : Finset.univ.filter (fun j : Fin q => j.1 < q) = Finset.univ := by ext j; simp [j.2]
    rw [hall, hFtop, finrank_top, Module.finrank_fin_fun] at hfull
    exact hfull
  -- Step 3: Build target basis index type `TIdx := Σ j : Fin q, (layerCols j) ⊕ Fin (finrank (Rem j))`
  -- and sort by `(j, itgt)`!
  let TIdx := Σ j : Fin q, (layerCols j) ⊕ Fin (Module.finrank F (Rem j))
  have hTcard : Fintype.card TIdx = D := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    exact hsum_tgt_dim
  let eT : Fin D ≃ TIdx := (Fintype.equivFinOfCardEq hTcard).symm
  let basRem : ∀ j : Fin q, Module.Basis (Fin (Module.finrank F (Rem j))) F (Rem j) :=
    fun j => Module.finBasis F (Rem j)
  let rawVec : TIdx → (Fin D → F) := fun ⟨j, s⟩ =>
    match s with
    | Sum.inl c => imgVec c.1
    | Sum.inr k => (basRem j k : Fin D → F)
  let rawJ : TIdx → Fin q := fun x => x.1
  let rawI : TIdx → Fin (p + 1) := fun ⟨_, s⟩ =>
    match s with
    | Sum.inl c => (isrc c.1).castSucc
    | Sum.inr _ => ⟨p, Nat.lt_succ_self p⟩
  let keyTgt : Fin D → ℕ := fun d => (rawJ (eT d)).1 * (p + 1) + (rawI (eT d)).1
  let σTgt : Equiv.Perm (Fin D) := Tuple.sort keyTgt
  let Q_tgt : Matrix (Fin D) (Fin D) F := Matrix.of fun u d => rawVec (eT (σTgt d)) u
  let jtgt : Fin D → Fin q := fun d => rawJ (eT (σTgt d))
  let itgt : Fin D → Fin (p + 1) := fun d => rawI (eT (σTgt d))
  have hkeyT_mono : Monotone (fun d => keyTgt (σTgt d)) := Tuple.monotone_sort keyTgt
  have hjtgt_mono : Monotone jtgt := fun d1 d2 h12 => by
    have hk := hkeyT_mono h12
    dsimp only [keyTgt] at hk
    have hlt1 := (rawI (eT (σTgt d1))).2; have hlt2 := (rawI (eT (σTgt d2))).2
    change (rawJ (eT (σTgt d1))).1 ≤ (rawJ (eT (σTgt d2))).1
    by_contra hgt; push Not at hgt
    have hmul : ((rawJ (eT (σTgt d2))).1 + 1) * (p + 1) ≤ (rawJ (eT (σTgt d1))).1 * (p + 1) :=
      Nat.mul_le_mul_right (p + 1) hgt
    linarith
  have hitgt_mono : ∀ d1 d2 : Fin D, jtgt d1 = jtgt d2 → d1 ≤ d2 → itgt d1 ≤ itgt d2 := fun d1 d2 heq h12 => by
    have hk := hkeyT_mono h12
    dsimp only [keyTgt] at hk
    have hval : (rawJ (eT (σTgt d1))).1 = (rawJ (eT (σTgt d2))).1 := congrArg Fin.val heq
    rw [hval] at hk
    exact Nat.le_of_add_le_add_left hk
  -- Prove `Fsub s = span {cols d of Q_tgt | (jtgt d).1 < s.1}` by induction on `s.1`!
  have hF_tgt : ∀ s : Fin (q + 1), Fsub s = Submodule.span F {v | ∃ d : Fin D, (jtgt d).1 < s.1 ∧ v = fun u => Q_tgt u d} := by
    intro s
    have hind : ∀ (m : ℕ) (hm : m ≤ q),
        Fsub ⟨m, by omega⟩ = Submodule.span F {v | ∃ d : Fin D, (jtgt d).1 < m ∧ v = fun u => Q_tgt u d} := by
      intro m
      induction m with
      | zero =>
        intro _
        change Fsub 0 = _
        rw [hF0]; symm; rw [Submodule.span_eq_bot]; rintro _ ⟨_, h, _⟩; exact absurd h (Nat.not_lt_zero _)
      | succ m' ih =>
        intro hm
        let j0 : Fin q := ⟨m', by omega⟩
        have hFstep : Fsub ⟨m' + 1, by omega⟩ = Lsub j0 ⊔ Rem j0 := (hRem_sup j0).symm
        rw [hFstep]
        dsimp only [Lsub]
        change (Fsub ⟨m', by omega⟩ ⊔ Submodule.span F {v | ∃ c ∈ layerCols j0, v = imgVec c}) ⊔ Rem j0 = _
        rw [ih (by omega)]
        have hRem_span : Rem j0 = Submodule.span F {v | ∃ k : Fin (Module.finrank F (Rem j0)), v = (basRem j0 k : Fin D → F)} := by
          have h1 := (basRem j0).span_eq
          have h2 : Submodule.map (Rem j0).subtype (Submodule.span F (Set.range (basRem j0))) = Rem j0 := by
            rw [h1, Submodule.map_top, Submodule.range_subtype]
          calc Rem j0 = Submodule.map (Rem j0).subtype (Submodule.span F (Set.range (basRem j0))) := h2.symm
            _ = Submodule.span F ((Rem j0).subtype '' Set.range (basRem j0)) := Submodule.map_span _ _
            _ = Submodule.span F {v | ∃ k : Fin (Module.finrank F (Rem j0)), v = (basRem j0 k : Fin D → F)} := by
                congr 1; ext v; simp only [Set.mem_image, Set.mem_range, Set.mem_setOf_eq]
                exact ⟨fun ⟨_, ⟨k, rfl⟩, h⟩ => ⟨k, h.symm⟩, fun ⟨k, h⟩ => ⟨basRem j0 k, ⟨k, rfl⟩, h.symm⟩⟩
        rw [hRem_span]
        apply le_antisymm
        · refine sup_le (sup_le ?_ ?_) ?_
          · rw [Submodule.span_le]; rintro v ⟨d, hd, rfl⟩
            exact Submodule.subset_span ⟨d, Nat.lt_succ_of_lt hd, rfl⟩
          · rw [Submodule.span_le]; rintro v ⟨c, hc, rfl⟩
            let d : Fin D := σTgt.symm (eT.symm ⟨j0, Sum.inl ⟨c, hc⟩⟩)
            refine Submodule.subset_span ⟨d, ?_, ?_⟩
            · simp [d, jtgt, rawJ, j0]
            · ext u; simp [Q_tgt, d, rawVec]
          · rw [Submodule.span_le]; rintro v ⟨k, rfl⟩
            let d : Fin D := σTgt.symm (eT.symm ⟨j0, Sum.inr k⟩)
            refine Submodule.subset_span ⟨d, ?_, ?_⟩
            · simp [d, jtgt, rawJ, j0]
            · ext u; simp [Q_tgt, d, rawVec]
        · rw [Submodule.span_le]; rintro v ⟨d, hd, rfl⟩
          by_cases hlt : (jtgt d).1 < m'
          · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨d, hlt, rfl⟩))
          · have heq : jtgt d = j0 := Fin.ext (by dsimp [j0]; omega)
            rcases htd : eT (σTgt d) with ⟨j, s⟩
            have hj : j = j0 := by simpa [jtgt, rawJ, htd] using heq
            subst hj
            cases s with
            | inl c =>
              refine Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨c.1, c.2, ?_⟩))
              ext u; simp [Q_tgt, htd, rawVec]
            | inr k =>
              refine Submodule.mem_sup_right (Submodule.subset_span ⟨k, ?_⟩)
              ext u; simp [Q_tgt, htd, rawVec]
    exact hind s.1 (by omega)
  -- Since the `D` columns of `Q_tgt` span `⊤ = Fsub ⟨q, _⟩`, `Q_tgt` is invertible!
  have hQtgt_surj : Function.Surjective (Matrix.toLin' Q_tgt) := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    have htop := hF_tgt ⟨q, Nat.lt_succ_self q⟩
    rw [hFtop] at htop; rw [htop, Submodule.span_le]
    rintro v ⟨d, _, rfl⟩
    exact ⟨Pi.single d 1, by ext u; simp [Matrix.toLin'_apply, Matrix.mulVec_single_one]⟩
  have hQtgt_unit : IsUnit Q_tgt.det := by
    have hbij : Function.Bijective (Matrix.toLin' Q_tgt) :=
      ⟨LinearMap.injective_iff_surjective.mpr hQtgt_surj, hQtgt_surj⟩
    let e := LinearEquiv.ofBijective (Matrix.toLin' Q_tgt) hbij
    have hinv : Q_tgt * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
      exact LinearMap.ext fun x => e.apply_symm_apply x
    have hdet := congrArg Matrix.det hinv
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_ne_zero.mpr fun h0 => zero_ne_one (by rwa [h0, zero_mul] at hdet)
  -- Step 4: Construct the matched pivot embeddings `cEmb, dEmb : Fin rk ↪ Fin D`!
  let dFun : Fin rk → Fin D := fun h =>
    let c := cEmb0 h
    have hcpos : 0 < (jtgt0 c).1 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem posSet rfl h)).2
    let j : Fin q := ⟨(jtgt0 c).1 - 1, by have := (jtgt0 c).2; omega⟩
    have hc_mem : c ∈ layerCols j := Finset.mem_filter.mpr ⟨Finset.mem_univ c, by dsimp [j]; omega⟩
    σTgt.symm (eT.symm ⟨j, Sum.inl ⟨c, hc_mem⟩⟩)
  have hdFun_inj : Function.Injective dFun := fun h1 h2 heq => by
    have heq' := eT.symm.injective (σTgt.symm.injective heq)
    have h2' : (cEmb0 h1 : Fin D) = cEmb0 h2 := by
      have h_eq : ∀ {j1 j2 : Fin q} {a1 : layerCols j1} {a2 : layerCols j2},
          (⟨j1, Sum.inl a1⟩ : TIdx) = ⟨j2, Sum.inl a2⟩ → a1.1 = a2.1 := by
        intro j1 j2 a1 a2 h; cases h; rfl
      exact h_eq heq'
    exact cEmb0.injective h2'
  let dEmb : Fin rk ↪ Fin D := ⟨dFun, hdFun_inj⟩
  -- Verify `Q_tgt⁻¹ * A * Q_src` is the exact 0-1 partial permutation matrix!
  have hAQ : ∀ c : Fin D, A *ᵥ (fun u => Q_src u c) =
      if hc : 0 < (jtgt0 c).1 then
        let j : Fin q := ⟨(jtgt0 c).1 - 1, by have := (jtgt0 c).2; omega⟩
        have hc_mem : c ∈ layerCols j := Finset.mem_filter.mpr ⟨Finset.mem_univ c, by dsimp [j]; omega⟩
        fun u => Q_tgt u (σTgt.symm (eT.symm ⟨j, Sum.inl ⟨c, hc_mem⟩⟩))
      else 0 := fun c => by
    split_ifs with hc
    · ext u; simp [Q_tgt, rawVec, imgVec]
    · exact hker_col c (by omega)
  have hcEmb_iff : ∀ c : Fin D, (∃ h : Fin rk, cEmb0.toEmbedding h = c) ↔ 0 < (jtgt0 c).1 := fun c => by
    constructor
    · rintro ⟨h, rfl⟩; exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem posSet rfl h)).2
    · intro hc
      have hmem : c ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
      have hrg := Finset.range_orderEmbOfFin posSet rfl
      have hmem' : c ∈ Set.range cEmb0 := hrg.symm ▸ hmem
      obtain ⟨h, hh⟩ := hmem'
      exact ⟨h, hh⟩
  have hdEmb_iff : ∀ d : Fin D, (∃ h : Fin rk, dEmb h = d) ↔ (itgt d).1 < p := fun d => by
    constructor
    · rintro ⟨h, rfl⟩
      simp only [dEmb, Function.Embedding.coeFn_mk, dFun, itgt, rawI, Equiv.apply_symm_apply]
      exact (isrc (cEmb0 h)).2
    · intro hlt
      rcases htd : eT (σTgt d) with ⟨j, s⟩
      cases s with
      | inr k =>
        simp only [itgt, htd, rawI] at hlt; exact absurd hlt (lt_irrefl p)
      | inl c =>
        have hcpos : 0 < (jtgt0 c.1).1 := by
          have := (Finset.mem_filter.mp c.2).2; omega
        obtain ⟨h, hh⟩ := (hcEmb_iff c.1).mpr hcpos
        refine ⟨h, ?_⟩
        apply σTgt.injective; apply eT.injective
        rw [htd]
        simp only [dEmb, Function.Embedding.coeFn_mk, dFun, Equiv.apply_symm_apply]
        have hjeq : (⟨(jtgt0 (cEmb0 h)).1 - 1, by have := (jtgt0 (cEmb0 h)).2; omega⟩ : Fin q) = j := by
          apply Fin.ext; dsimp; have := (Finset.mem_filter.mp c.2).2
          have hh' : cEmb0 h = c.1 := hh
          rw [hh']; omega
        have hceq : cEmb0 h = c.1 := hh
        have hsig : ∀ {j1 j2 : Fin q} {a1 : layerCols j1} {a2 : layerCols j2},
            j1 = j2 → a1.1 = a2.1 → (⟨j1, Sum.inl a1⟩ : TIdx) = ⟨j2, Sum.inl a2⟩ := by
          rintro j1 _ ⟨a1, ha1⟩ ⟨_, ha2⟩ rfl rfl; rfl
        exact hsig hjeq hceq
  have hpart_perm : ∀ d c : Fin D,
      (Q_tgt⁻¹ * A * Q_src) d c = if ∃ h : Fin rk, dEmb h = d ∧ cEmb0.toEmbedding h = c then 1 else 0 := by
    intro d c
    -- Compare `(Q_tgt * (Q_tgt⁻¹ * A * Q_src))` column `c` with `A *ᵥ col c of Q_src`!
    have hcol : (fun u => (Q_tgt⁻¹ * A * Q_src) u c) = Q_tgt⁻¹ *ᵥ (A *ᵥ (fun u => Q_src u c)) := by
      have h1 : (fun u => (Q_tgt⁻¹ * A * Q_src) u c) = (Q_tgt⁻¹ * A * Q_src) *ᵥ Pi.single c 1 := by
        ext u; simp [Matrix.mulVec_single_one]
      have h2 : (fun u => Q_src u c) = Q_src *ᵥ Pi.single c 1 := by
        ext u; simp [Matrix.mulVec_single_one]
      rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hval := congrFun hcol d
    rw [hval, hAQ c]
    by_cases hc : 0 < (jtgt0 c).1
    · rw [dif_pos hc]; dsimp only
      obtain ⟨h0, hh0⟩ := (hcEmb_iff c).mpr hc
      have hd0 : dEmb h0 = σTgt.symm (eT.symm ⟨⟨(jtgt0 c).1 - 1, by have := (jtgt0 c).2; omega⟩,
          Sum.inl ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, by dsimp; omega⟩⟩⟩) := by
        dsimp only [dEmb, Function.Embedding.coeFn_mk, dFun]
        have hh0' : cEmb0 h0 = c := hh0
        congr 2; exact Sigma.ext (Fin.ext (by dsimp; rw [hh0'])) (by cases hh0'; rfl)
      rw [← hd0]
      have hcol_d0 : (fun u => Q_tgt u (dEmb h0)) = Q_tgt *ᵥ Pi.single (dEmb h0) 1 := by
        ext u; simp [Matrix.mulVec_single_one]
      rw [hcol_d0, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q_tgt hQtgt_unit, Matrix.one_mulVec,
        Pi.single_apply]
      by_cases hdd : d = dEmb h0
      · subst hdd; rw [if_pos rfl, if_pos ⟨h0, rfl, hh0⟩]
      · rw [if_neg hdd, if_neg]
        rintro ⟨h1, hd1, hc1⟩
        have h10 : h1 = h0 := cEmb0.injective (hc1.trans hh0.symm)
        exact hdd (hd1.symm.trans (congrArg dEmb h10))
    · rw [dif_neg hc, Matrix.mulVec_zero, Pi.zero_apply, if_neg]
      rintro ⟨h1, _, hc1⟩
      exact hc ((hcEmb_iff c).mp ⟨h1, hc1⟩)
  exact ⟨Q_src, Q_tgt, isrc, jtgt0, jtgt, itgt, rk, cEmb0.toEmbedding, dEmb,
    hQsrc_unit, hQtgt_unit, hisrc_mono, hjtgt_mono, hjtgt0_mono, hitgt_mono,
    hE_src, hF_tgt, hrect_src, fun h => by
      have hcpos : 0 < (jtgt0 (cEmb0 h)).1 := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem posSet rfl h)).2
      refine ⟨hcpos, ?_, ?_⟩
      · simp only [dEmb, Function.Embedding.coeFn_mk, dFun, jtgt, rawJ, Equiv.apply_symm_apply]
        change ((jtgt0 (cEmb0 h)).1 - 1) + 1 = (jtgt0 (cEmb0 h)).1; omega
      · simp only [dEmb, Function.Embedding.coeFn_mk, dFun, itgt, rawI, Equiv.apply_symm_apply]; rfl,
    hcEmb_iff, hdEmb_iff, hpart_perm⟩

/-- **Threshold-Minor Identity for `T_F * P * T_E⁻¹`** over ANY field `L`:
if `T_F, T_E ∈ GL_D(L)` are upper triangular, `P d c = if ∃ h, dEmb h = d ∧ cEmb h = c then 1 else 0`
is a partial permutation matrix (`rk` pivots), `α_piv, β_piv : Fin rk → ℝ` satisfy
`cEmb h1 ≤ cEmb h2 → α_piv h2 ≤ α_piv h1` and `dEmb h1 ≤ dEmb h2 → β_piv h2 ≤ β_piv h1`,
and `S_H : Finset (Fin rk)` is a threshold set (`∀ h1 ∈ S_H, ∀ h2 ∉ S_H, α_piv h2 - β_piv h2 < α_piv h1 - β_piv h1`),
then letting `R = (S_H.image dEmb).orderEmbOfFin` and `C = (S_H.image cEmb).orderEmbOfFin`,
there is `ε ∈ {1, -1}` (a unit sign `±1`) such that
`((T_F * P * T_E⁻¹).submatrix R C).det = ε * ∏ h ∈ S_H, T_F (dEmb h) (dEmb h) * (T_E (cEmb h) (cEmb h))⁻¹`. -/
lemma threshold_minor_det_eq {L : Type*} [Field L] {D rk : ℕ}
    {T_F T_E P : Matrix (Fin D) (Fin D) L}
    (hTE_unit : IsUnit T_E.det) (hTF_tri : T_F.BlockTriangular id) (hTE_tri : T_E.BlockTriangular id)
    (cEmb dEmb : Fin rk ↪ Fin D)
    (hP : ∀ d c : Fin D, P d c = if ∃ h : Fin rk, dEmb h = d ∧ cEmb h = c then 1 else 0)
    (α_piv β_piv : Fin rk → ℝ)
    (hα_anti : ∀ h1 h2 : Fin rk, cEmb h1 ≤ cEmb h2 → α_piv h2 ≤ α_piv h1)
    (hβ_anti : ∀ h1 h2 : Fin rk, dEmb h1 ≤ dEmb h2 → β_piv h2 ≤ β_piv h1)
    (S_H : Finset (Fin rk))
    (hthresh : ∀ h1 ∈ S_H, ∀ h2 ∉ S_H, α_piv h2 - β_piv h2 < α_piv h1 - β_piv h1) :
    let k := S_H.card
    let R : Fin k ↪o Fin D := (S_H.image dEmb).orderEmbOfFin (Finset.card_image_of_injective S_H dEmb.injective)
    let C : Fin k ↪o Fin D := (S_H.image cEmb).orderEmbOfFin (Finset.card_image_of_injective S_H cEmb.injective)
    ∃ s : ℤˣ,
      ((T_F * P * T_E⁻¹).submatrix R C).det =
        (s : L) * ∏ h ∈ S_H, (T_F (dEmb h) (dEmb h) * (T_E (cEmb h) (cEmb h))⁻¹) := by
  classical
  intro k R C
  obtain ⟨hTEinv_tri, hTEinv_diag⟩ := upperTriangular_inv hTE_unit hTE_tri
  -- Step 1: Factor `(T_F * P * T_E⁻¹).submatrix R C = (T_F.submatrix R dEmb) * (T_E⁻¹.submatrix cEmb C)`!
  have hfac : (T_F * P * T_E⁻¹).submatrix R C =
      (T_F.submatrix R dEmb) * (T_E⁻¹.submatrix cEmb C) := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    have hinner : ∀ u : Fin D, (∑ v : Fin D, T_F (R a) v * P v u) * T_E⁻¹ u (C b) =
        ∑ h : Fin rk, if cEmb h = u then T_F (R a) (dEmb h) * T_E⁻¹ (cEmb h) (C b) else 0 := fun u => by
      by_cases hu : ∃ h : Fin rk, cEmb h = u
      · obtain ⟨h0, rfl⟩ := hu
        rw [Finset.sum_eq_single h0]
        · rw [if_pos rfl]
          congr 1
          rw [Finset.sum_eq_single (dEmb h0)]
          · rw [hP, if_pos ⟨h0, rfl, rfl⟩, mul_one]
          · intro v _ hv; rw [hP, if_neg]; · rw [mul_zero]
            rintro ⟨h1, rfl, hc1⟩; exact hv (congrArg dEmb (cEmb.injective hc1))
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro h1 _ hne; rw [if_neg (fun h => hne (cEmb.injective h))]
        · intro hm; exact absurd (Finset.mem_univ h0) hm
      · have h0 : ∀ v : Fin D, P v u = 0 := fun v => by
          rw [hP, if_neg]; rintro ⟨h, _, hc⟩; exact hu ⟨h, hc⟩
        simp_rw [h0, mul_zero, Finset.sum_const_zero, zero_mul]
        symm; exact Finset.sum_eq_zero fun h _ => by rw [if_neg (fun heq => hu ⟨h, heq⟩)]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => by simp
  rw [hfac, det_mul_rect_eq_sum_orderEmb]
  -- Step 2: Only `I0 := S_H.orderEmbOfFin rfl` can have a nonzero summand!
  let I0 : Fin k ↪o Fin rk := S_H.orderEmbOfFin rfl
  have hvanish : ∀ I : Fin k ↪o Fin rk, I ≠ I0 →
      ((T_F.submatrix R dEmb).submatrix id I).det * ((T_E⁻¹.submatrix cEmb C).submatrix I id).det = 0 := by
    intro I hIne
    by_contra hne0
    have hdetF_ne : ((T_F.submatrix R dEmb).submatrix id I).det ≠ 0 := left_ne_zero_of_mul hne0
    have hdetE_ne : ((T_E⁻¹.submatrix cEmb C).submatrix I id).det ≠ 0 := right_ne_zero_of_mul hne0
    -- From `hdetF_ne`, there exists `σ : Equiv.Perm (Fin k)` with `R (σ a) ≤ dEmb (I a)` for all `a`!
    have hexσ : ∃ σ : Equiv.Perm (Fin k), ∀ a : Fin k, R (σ a) ≤ dEmb (I a) := by
      rw [Matrix.det_apply] at hdetF_ne
      obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdetF_ne
      refine ⟨σ, fun a => ?_⟩
      have ha_ne : T_F (R (σ a)) (dEmb (I a)) ≠ 0 := fun h0 => hσ (by
        have hp : (∏ x : Fin k, ((T_F.submatrix R dEmb).submatrix id I) (σ x) x) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a) h0
        rw [hp, smul_zero])
      by_contra hgt; push Not at hgt; exact ha_ne (hTF_tri hgt)
    -- From `hdetE_ne`, there exists `τ : Equiv.Perm (Fin k)` with `cEmb (I (τ a)) ≤ C a` for all `a`!
    have hexτ : ∃ τ : Equiv.Perm (Fin k), ∀ a : Fin k, cEmb (I (τ a)) ≤ C a := by
      rw [Matrix.det_apply] at hdetE_ne
      obtain ⟨τ, _, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdetE_ne
      refine ⟨τ, fun a => ?_⟩
      have ha_ne : T_E⁻¹ (cEmb (I (τ a))) (C a) ≠ 0 := fun h0 => hτ (by
        have hp : (∏ x : Fin k, ((T_E⁻¹.submatrix cEmb C).submatrix I id) (τ x) x) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a) h0
        rw [hp, smul_zero])
      by_contra hgt; push Not at hgt; exact ha_ne (hTEinv_tri hgt)
    obtain ⟨σ, hσ⟩ := hexσ
    obtain ⟨τ, hτ⟩ := hexτ
    -- Relate `R` and `C` to `dEmb ∘ I0` and `cEmb ∘ I0` via permutations of `Fin k`!
    have hR_bij : ∃ πR : Equiv.Perm (Fin k), ∀ a : Fin k, R a = dEmb (I0 (πR a)) := by
      have hex : ∀ a : Fin k, ∃ b : Fin k, dEmb (I0 b) = R a := fun a => by
        have hmem : R a ∈ S_H.image dEmb := Finset.orderEmbOfFin_mem _ _ a
        obtain ⟨h, hhS, hhd⟩ := Finset.mem_image.mp hmem
        have hrg := Finset.range_orderEmbOfFin S_H rfl
        have hmemS : h ∈ Set.range I0 := by rw [hrg]; exact hhS
        obtain ⟨b, hb⟩ := hmemS
        exact ⟨b, hb.symm ▸ hhd⟩
      choose f hf using hex
      have hfinj : Function.Injective f := fun a b h =>
        R.injective ((hf a).symm.trans (by rw [h]; exact hf b))
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), fun a => (hf a).symm⟩
    have hC_bij : ∃ πC : Equiv.Perm (Fin k), ∀ a : Fin k, C a = cEmb (I0 (πC a)) := by
      have hex : ∀ a : Fin k, ∃ b : Fin k, cEmb (I0 b) = C a := fun a => by
        have hmem : C a ∈ S_H.image cEmb := Finset.orderEmbOfFin_mem _ _ a
        obtain ⟨h, hhS, hhc⟩ := Finset.mem_image.mp hmem
        have hrg := Finset.range_orderEmbOfFin S_H rfl
        have hmemS : h ∈ Set.range I0 := by rw [hrg]; exact hhS
        obtain ⟨b, hb⟩ := hmemS
        exact ⟨b, hb.symm ▸ hhc⟩
      choose f hf using hex
      have hfinj : Function.Injective f := fun a b h =>
        C.injective ((hf a).symm.trans (by rw [h]; exact hf b))
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), fun a => (hf a).symm⟩
    obtain ⟨πR, hπR⟩ := hR_bij
    obtain ⟨πC, hπC⟩ := hC_bij
    have hβ_sum : ∑ a : Fin k, β_piv (I a) ≤ ∑ a : Fin k, β_piv (I0 a) := by
      calc ∑ a : Fin k, β_piv (I a)
          ≤ ∑ a : Fin k, β_piv (I0 (πR (σ a))) :=
            Finset.sum_le_sum fun a _ => hβ_anti _ _ (hπR (σ a) ▸ hσ a)
        _ = ∑ a : Fin k, β_piv (I0 a) := Fintype.sum_equiv (σ.trans πR) _ _ fun _ => rfl
    have hα_sum : ∑ a : Fin k, α_piv (I0 a) ≤ ∑ a : Fin k, α_piv (I a) := by
      calc ∑ a : Fin k, α_piv (I0 a)
          = ∑ a : Fin k, α_piv (I0 (πC a)) := (Fintype.sum_equiv πC _ _ fun _ => rfl).symm
        _ ≤ ∑ a : Fin k, α_piv (I (τ a)) :=
            Finset.sum_le_sum fun a _ => hα_anti _ _ (hπC a ▸ hτ a)
        _ = ∑ a : Fin k, α_piv (I a) := Fintype.sum_equiv τ _ _ fun _ => rfl
    -- On the other hand, since `I ≠ I0`, `S_I := image I univ ≠ S_H` while `|S_I| = |S_H|`,
    -- so `∑_{h ∈ S_I} (α_piv h - β_piv h) < ∑_{h ∈ S_H} (α_piv h - β_piv h)`!
    let S_I : Finset (Fin rk) := Finset.image I Finset.univ
    have hSI_ne : S_I ≠ S_H := fun heq => by
      apply hIne
      have hcard : S_I.card = k := by rw [Finset.card_image_of_injective _ I.injective, Finset.card_univ, Fintype.card_fin]
      have h1 : I = S_I.orderEmbOfFin hcard :=
        Finset.orderEmbOfFin_unique' hcard (fun a => Finset.mem_image_of_mem I (Finset.mem_univ a))
      have h2 : I0 = S_I.orderEmbOfFin hcard :=
        Finset.orderEmbOfFin_unique' hcard (fun a => heq ▸ Finset.orderEmbOfFin_mem S_H rfl a)
      exact h1.trans h2.symm
    have hSI_card : S_I.card = S_H.card := by
      rw [Finset.card_image_of_injective _ I.injective, Finset.card_univ, Fintype.card_fin]
    have hdiff_ne : (S_I \ S_H).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hSI_ne (Finset.eq_of_subset_of_card_le hemp hSI_card.ge)
    have hdiff2_ne : (S_H \ S_I).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hSI_ne (Finset.eq_of_subset_of_card_le hemp hSI_card.le).symm
    have hcard_diffs : (S_I \ S_H).card = (S_H \ S_I).card := by
      have h1 := Finset.card_sdiff_add_card_inter S_I S_H
      have h2 := Finset.card_sdiff_add_card_inter S_H S_I
      rw [Finset.inter_comm] at h2; omega
    obtain ⟨h_out, hh_out⟩ := hdiff_ne
    obtain ⟨h_in, hh_in⟩ := hdiff2_ne
    -- Pick maximum of `θ` on `S_I \ S_H` and minimum of `θ` on `S_H \ S_I`:
    let θ : Fin rk → ℝ := fun h => α_piv h - β_piv h
    obtain ⟨hM, hhM_mem, hhM_max⟩ := (S_I \ S_H).exists_max_image θ ⟨h_out, hh_out⟩
    obtain ⟨hm, hhm_mem, hhm_min⟩ := (S_H \ S_I).exists_min_image θ ⟨h_in, hh_in⟩
    have hlt_Mm : θ hM < θ hm :=
      hthresh hm (Finset.mem_sdiff.mp hhm_mem).1 hM (Finset.mem_sdiff.mp hhM_mem).2
    have hsum_diff_lt : ∑ h ∈ S_I \ S_H, θ h < ∑ h ∈ S_H \ S_I, θ h := by
      have h1 : ∑ h ∈ S_I \ S_H, θ h ≤ ((S_I \ S_H).card : ℝ) * θ hM := by
        calc ∑ h ∈ S_I \ S_H, θ h ≤ ∑ _h ∈ S_I \ S_H, θ hM := Finset.sum_le_sum hhM_max
          _ = ((S_I \ S_H).card : ℝ) * θ hM := by simp
      have h2 : ((S_H \ S_I).card : ℝ) * θ hm ≤ ∑ h ∈ S_H \ S_I, θ h := by
        calc ((S_H \ S_I).card : ℝ) * θ hm = ∑ _h ∈ S_H \ S_I, θ hm := by simp
          _ ≤ ∑ h ∈ S_H \ S_I, θ h := Finset.sum_le_sum hhm_min
      have hpos_card : (0 : ℝ) < ((S_I \ S_H).card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨h_out, hh_out⟩)
      rw [← hcard_diffs] at h2
      nlinarith
    have hsum_SI : ∑ h ∈ S_I, θ h = ∑ a : Fin k, (α_piv (I a) - β_piv (I a)) := by
      dsimp only [S_I, θ]; exact Finset.sum_image (fun _ _ _ _ h => I.injective h)
    have hsum_SH : ∑ h ∈ S_H, θ h = ∑ a : Fin k, (α_piv (I0 a) - β_piv (I0 a)) := by
      have hrg : Finset.image I0 Finset.univ = S_H := by
        ext h; rw [Finset.mem_image]; simp only [Finset.mem_univ, true_and]
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S_H rfl]; rfl
      rw [← hrg]; dsimp only [θ]; exact Finset.sum_image (fun _ _ _ _ h => I0.injective h)
    have hsplit1 : ∑ h ∈ S_I, θ h = (∑ h ∈ S_I \ S_H, θ h) + ∑ h ∈ S_I ∩ S_H, θ h := by
      have hdisj : Disjoint (S_I \ S_H) (S_I ∩ S_H) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
      rw [← Finset.sum_union hdisj, Finset.sdiff_union_inter]
    have hsplit2 : ∑ h ∈ S_H, θ h = (∑ h ∈ S_H \ S_I, θ h) + ∑ h ∈ S_H ∩ S_I, θ h := by
      have hdisj : Disjoint (S_H \ S_I) (S_H ∩ S_I) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2
      rw [← Finset.sum_union hdisj, Finset.sdiff_union_inter]
    rw [Finset.inter_comm] at hsplit2
    have hlt_tot : ∑ a : Fin k, (α_piv (I a) - β_piv (I a)) < ∑ a : Fin k, (α_piv (I0 a) - β_piv (I0 a)) := by
      linarith
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hlt_tot
    linarith
  rw [Finset.sum_eq_single I0 (fun I _ hIne => hvanish I hIne) (fun hm => absurd (Finset.mem_univ I0) hm)]
  -- Step 3: Evaluate the unique `I0` term via upper-triangular principal submatrices!
  have hR_bij : ∃ πR : Equiv.Perm (Fin k), ∀ a : Fin k, dEmb (I0 a) = R (πR a) := by
    have hex : ∀ a : Fin k, ∃ b : Fin k, R b = dEmb (I0 a) := fun a => by
      have hmem : dEmb (I0 a) ∈ S_H.image dEmb :=
        Finset.mem_image_of_mem dEmb (Finset.orderEmbOfFin_mem S_H rfl a)
      have hrg := Finset.range_orderEmbOfFin (S_H.image dEmb) (Finset.card_image_of_injective S_H dEmb.injective)
      have : dEmb (I0 a) ∈ Set.range R := by rw [hrg]; exact hmem
      exact this
    choose f hf using hex
    have hfinj : Function.Injective f := fun a b h =>
      I0.injective (dEmb.injective ((hf a).symm.trans (by rw [h]; exact hf b)))
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), fun a => (hf a).symm⟩
  have hC_bij : ∃ πC : Equiv.Perm (Fin k), ∀ a : Fin k, cEmb (I0 a) = C (πC a) := by
    have hex : ∀ a : Fin k, ∃ b : Fin k, C b = cEmb (I0 a) := fun a => by
      have hmem : cEmb (I0 a) ∈ S_H.image cEmb :=
        Finset.mem_image_of_mem cEmb (Finset.orderEmbOfFin_mem S_H rfl a)
      have hrg := Finset.range_orderEmbOfFin (S_H.image cEmb) (Finset.card_image_of_injective S_H cEmb.injective)
      have : cEmb (I0 a) ∈ Set.range C := by rw [hrg]; exact hmem
      exact this
    choose f hf using hex
    have hfinj : Function.Injective f := fun a b h =>
      I0.injective (cEmb.injective ((hf a).symm.trans (by rw [h]; exact hf b)))
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), fun a => (hf a).symm⟩
  obtain ⟨πR, hπR⟩ := hR_bij
  obtain ⟨πC, hπC⟩ := hC_bij
  have hsubF : (T_F.submatrix R dEmb).submatrix id I0 = (T_F.submatrix R R).submatrix id πR := by
    ext a b; simp [Matrix.submatrix_apply, hπR b]
  have hsubE : (T_E⁻¹.submatrix cEmb C).submatrix I0 id = (T_E⁻¹.submatrix C C).submatrix πC id := by
    ext a b; simp [Matrix.submatrix_apply, hπC a]
  have htriF_sub : (T_F.submatrix R R).BlockTriangular id := fun a b hab => hTF_tri (R.strictMono hab)
  have htriE_sub : (T_E⁻¹.submatrix C C).BlockTriangular id := fun a b hab => hTEinv_tri (C.strictMono hab)
  rw [hsubF, hsubE, Matrix.det_permute', Matrix.det_permute,
    Matrix.det_of_upperTriangular htriF_sub, Matrix.det_of_upperTriangular htriE_sub]
  refine ⟨Equiv.Perm.sign πR * Equiv.Perm.sign πC, ?_⟩
  have hprodF : ∏ a : Fin k, T_F (R a) (R a) = ∏ h ∈ S_H, T_F (dEmb h) (dEmb h) := by
    have hrg : Finset.image I0 Finset.univ = S_H := by
      ext h; rw [Finset.mem_image]; simp only [Finset.mem_univ, true_and]
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S_H rfl]; rfl
    rw [← hrg, Finset.prod_image (fun _ _ _ _ h => I0.injective h)]
    exact (Fintype.prod_equiv πR (fun a => T_F (dEmb (I0 a)) (dEmb (I0 a))) (fun a => T_F (R a) (R a))
      fun a => by rw [hπR a]).symm
  have hprodE : ∏ a : Fin k, T_E⁻¹ (C a) (C a) = ∏ h ∈ S_H, (T_E (cEmb h) (cEmb h))⁻¹ := by
    have hrg : Finset.image I0 Finset.univ = S_H := by
      ext h; rw [Finset.mem_image]; simp only [Finset.mem_univ, true_and]
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S_H rfl]; rfl
    rw [← hrg, Finset.prod_image (fun _ _ _ _ h => I0.injective h)]
    simp_rw [hTEinv_diag]
    exact (Fintype.prod_equiv πC (fun a => (T_E (cEmb (I0 a)) (cEmb (I0 a)))⁻¹) (fun a => (T_E (C a) (C a))⁻¹)
      fun a => by rw [hπC a]).symm
  change ((Equiv.Perm.sign πR : ℤ) : L) * (∏ a : Fin k, T_F (R a) (R a)) *
      (((Equiv.Perm.sign πC : ℤ) : L) * ∏ a : Fin k, T_E⁻¹ (C a) (C a)) = _
  rw [hprodF, hprodE, Units.val_mul, Int.cast_mul, Finset.prod_mul_distrib]
  ring

set_option maxHeartbeats 1200000 in
/-- **Generalized Bruhat Linearized Energy Lower Bound for a Single Slice**:
Given a finite-contractive slice `A : Mat_D(K)` under `P : AdelicPair K D`, generalized Bruhat
bases `(Q_src, Q_tgt)` with `rk` pivots `(dEmb h, cEmb h)`, and pivot scores `(α_piv, β_piv)`
that are antitone in the column/row orders (`cEmb h1 ≤ cEmb h2 → α_piv h2 ≤ α_piv h1`,
`dEmb h1 ≤ dEmb h2 → β_piv h2 ≤ β_piv h1`), let `c_deg h` and `d_deg h` be the 1D flag-quotient
degrees of `cEmb h` in `P.metricE` and `dEmb h` in `P.metricF`. Then
`∑_{v|∞} n_v ‖P.archOp v A‖_F^2 ≥ ∑ h, exp(2 (α_piv h - β_piv h)) * (1 + 2 (c_deg h - α_piv h) + 2 (β_piv h - d_deg h))`. -/
theorem slice_bruhat_linearized_bound (P : AdelicPair K D) (A : Matrix (Fin D) (Fin D) K)
    (hfin : P.IsFinContractiveMat A)
    (Q_src Q_tgt : Matrix (Fin D) (Fin D) K)
    (hQsrc : IsUnit Q_src.det) (hQtgt : IsUnit Q_tgt.det)
    {rk : ℕ} (cEmb dEmb : Fin rk ↪ Fin D)
    (hP : ∀ d c : Fin D, (Q_tgt⁻¹ * A * Q_src) d c = if ∃ h : Fin rk, dEmb h = d ∧ cEmb h = c then 1 else 0)
    (α_piv β_piv : Fin rk → ℝ)
    (hα_anti : ∀ h1 h2 : Fin rk, cEmb h1 ≤ cEmb h2 → α_piv h2 ≤ α_piv h1)
    (hβ_anti : ∀ h1 h2 : Fin rk, dEmb h1 ≤ dEmb h2 → β_piv h2 ≤ β_piv h1) :
    let U_E : ∀ k : ℕ, k ≤ D → Submodule K (Fin D → K) := fun k hk =>
      LinearMap.range (Matrix.toLin' (Q_src.submatrix id (Fin.castLEEmb hk)))
    let U_F : ∀ k : ℕ, k ≤ D → Submodule K (Fin D → K) := fun k hk =>
      LinearMap.range (Matrix.toLin' (Q_tgt.submatrix id (Fin.castLEEmb hk)))
    let c_deg : Fin rk → ℝ := fun h =>
      deg P.metricE (U_E ((cEmb h).1 + 1) (Nat.succ_le_of_lt (cEmb h).2)) -
      deg P.metricE (U_E (cEmb h).1 (cEmb h).2.le)
    let d_deg : Fin rk → ℝ := fun h =>
      deg P.metricF (U_F ((dEmb h).1 + 1) (Nat.succ_le_of_lt (dEmb h).2)) -
      deg P.metricF (U_F (dEmb h).1 (dEmb h).2.le)
    ∑ h : Fin rk, Real.exp (2 * (α_piv h - β_piv h)) *
        (1 + 2 * (c_deg h - α_piv h) + 2 * (β_piv h - d_deg h)) ≤
      ∑ v : InfinitePlace K, infWeight v * frobNormSq (P.archOp v A) := by
  classical
  intro U_E U_F c_deg d_deg
  by_cases hrk0 : rk = 0
  · subst hrk0
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (infWeight_nonneg v) (frobNormSq_nonneg _)
  have hrk_le_D : rk ≤ D := by
    have := Fintype.card_le_of_injective cEmb cEmb.injective; simpa using this
  let Pmat : Matrix (Fin D) (Fin D) K := Q_tgt⁻¹ * A * Q_src
  -- Step 1: Archimedean QR at every infinite place `v` for `E.archMat v * Q_src` and `F.archMat v * Q_tgt`!
  have hqr_E : ∀ v : InfinitePlace K, ∃ U T : Matrix (Fin D) (Fin D) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ T.BlockTriangular id ∧ P.metricE.archMat v * Q_src.map v.embedding = U * T := fun v => by
    refine exists_arch_qr _ ?_
    rw [Matrix.det_mul, det_map_eq]
    exact (P.metricE.archUnit v).mul (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQsrc.ne_zero))
  have hqr_F : ∀ v : InfinitePlace K, ∃ U T : Matrix (Fin D) (Fin D) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ T.BlockTriangular id ∧ P.metricF.archMat v * Q_tgt.map v.embedding = U * T := fun v => by
    refine exists_arch_qr _ ?_
    rw [Matrix.det_mul, det_map_eq]
    exact (P.metricF.archUnit v).mul (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQtgt.ne_zero))
  choose UE_inf TE_inf hUEl hUEr hTE_inf_tri hTE_inf_eq using hqr_E
  choose UF_inf TF_inf hUFl hUFr hTF_inf_tri hTF_inf_eq using hqr_F
  have hTE_inf_unit : ∀ v, IsUnit (TE_inf v).det := fun v => by
    have h1 := congrArg Matrix.det (hTE_inf_eq v)
    rw [Matrix.det_mul, Matrix.det_mul, det_map_eq] at h1
    have hne : (UE_inf v).det * (TE_inf v).det ≠ 0 := h1 ▸ mul_ne_zero (P.metricE.archUnit v).ne_zero
      ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQsrc.ne_zero)
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hne)
  -- At each infinite place `v`, `B_v := TF_inf v * Pmat_v * (TE_inf v)⁻¹ = (UF_inf v)ᴴ * P.archOp v A * UE_inf v`!
  let B_inf : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ := fun v =>
    TF_inf v * Pmat.map v.embedding * (TE_inf v)⁻¹
  have hB_inf_eq : ∀ v : InfinitePlace K, B_inf v = (UF_inf v)ᴴ * P.archOp v A * UE_inf v := fun v => by
    have hTF_eq : TF_inf v = (UF_inf v)ᴴ * P.archH v * Q_tgt.map v.embedding := by
      calc TF_inf v = (UF_inf v)ᴴ * (UF_inf v * TF_inf v) := by rw [← Matrix.mul_assoc, hUFl v, Matrix.one_mul]
        _ = (UF_inf v)ᴴ * (P.archH v * Q_tgt.map v.embedding) := by rw [← hTF_inf_eq v]; rfl
        _ = (UF_inf v)ᴴ * P.archH v * Q_tgt.map v.embedding := by simp only [Matrix.mul_assoc]
    have hTE_inv : (TE_inf v)⁻¹ = (Q_src.map v.embedding)⁻¹ * P.archG v * UE_inf v := by
      have hQ_v : IsUnit (Q_src.map v.embedding).det := by
        rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQsrc.ne_zero)
      have hmul : TE_inf v * ((Q_src.map v.embedding)⁻¹ * P.archG v * UE_inf v) = 1 := by
        have hTE_eq : TE_inf v = (UE_inf v)ᴴ * (P.archG v)⁻¹ * Q_src.map v.embedding := by
          calc TE_inf v = (UE_inf v)ᴴ * (UE_inf v * TE_inf v) := by rw [← Matrix.mul_assoc, hUEl v, Matrix.one_mul]
            _ = (UE_inf v)ᴴ * ((P.archG v)⁻¹ * Q_src.map v.embedding) := by rw [← hTE_inf_eq v]; rfl
            _ = (UE_inf v)ᴴ * (P.archG v)⁻¹ * Q_src.map v.embedding := by simp only [Matrix.mul_assoc]
        rw [hTE_eq]
        calc (UE_inf v)ᴴ * (P.archG v)⁻¹ * Q_src.map v.embedding * ((Q_src.map v.embedding)⁻¹ * P.archG v * UE_inf v)
            = (UE_inf v)ᴴ * (P.archG v)⁻¹ * (Q_src.map v.embedding * (Q_src.map v.embedding)⁻¹) * P.archG v * UE_inf v := by
              simp only [Matrix.mul_assoc]
          _ = (UE_inf v)ᴴ * ((P.archG v)⁻¹ * P.archG v) * UE_inf v := by
              rw [Matrix.mul_nonsing_inv _ hQ_v, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [Matrix.nonsing_inv_mul _ (P.archG_unit v), Matrix.mul_one, hUEl v]
      calc (TE_inf v)⁻¹ = (TE_inf v)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (TE_inf v)⁻¹ * (TE_inf v * ((Q_src.map v.embedding)⁻¹ * P.archG v * UE_inf v)) := by rw [hmul]
        _ = (Q_src.map v.embedding)⁻¹ * P.archG v * UE_inf v := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hTE_inf_unit v), Matrix.one_mul]
    have hPmat_map : Q_tgt.map v.embedding * Pmat.map v.embedding * (Q_src.map v.embedding)⁻¹ = A.map v.embedding := by
      have hQ_v : IsUnit (Q_src.map v.embedding).det := by
        rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQsrc.ne_zero)
      have h1 : Q_tgt * Pmat = A * Q_src := by
        dsimp only [Pmat]; simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Q_tgt hQtgt, Matrix.one_mul]
      have h2 : Q_tgt.map v.embedding * Pmat.map v.embedding = A.map v.embedding * Q_src.map v.embedding := by
        rw [← Matrix.map_mul, ← Matrix.map_mul, h1]
      rw [h2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQ_v, Matrix.mul_one]
    dsimp only [B_inf, AdelicPair.archOp]
    rw [hTF_eq, hTE_inv]
    calc (UF_inf v)ᴴ * P.archH v * Q_tgt.map v.embedding * Pmat.map v.embedding *
          ((Q_src.map v.embedding)⁻¹ * P.archG v * UE_inf v)
        = (UF_inf v)ᴴ * P.archH v * (Q_tgt.map v.embedding * Pmat.map v.embedding * (Q_src.map v.embedding)⁻¹) *
          P.archG v * UE_inf v := by simp only [Matrix.mul_assoc]
      _ = (UF_inf v)ᴴ * (P.archH v * A.map v.embedding * P.archG v) * UE_inf v := by
          rw [hPmat_map]; simp only [Matrix.mul_assoc]
  -- Step 2: Non-archimedean upper-triangularization at every finite place `w`!
  have hfin_ut : ∀ w : FinitePlace K, ∃ (tE tF : Fin D → ℝ),
      (∀ c, 0 < tE c) ∧ (∀ d, 0 < tF d) ∧
      (∀ (k : ℕ) (hk : k ≤ D), finLocalExtNorm P.metricE w (Q_src.submatrix id (Fin.castLEEmb hk)) =
        ∏ j : Fin k, tE ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
      (∀ (k : ℕ) (hk : k ≤ D), finLocalExtNorm P.metricF w (Q_tgt.submatrix id (Fin.castLEEmb hk)) =
        ∏ j : Fin k, tF ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
      (∀ S_H : Finset (Fin rk),
        (∀ h1 ∈ S_H, ∀ h2 ∉ S_H, α_piv h2 - β_piv h2 < α_piv h1 - β_piv h1) →
        ∏ h ∈ S_H, (tF (dEmb h) / tE (cEmb h)) ≤ 1) := by
    intro w
    have hfw := hfin w
    -- Helper handling any non-archimedean extension `(L, v, emb, G, H)`!
    have hcore : ∀ (L : Type) [Field L] (emb : K →+* L) (v : AbsoluteValue L ℝ)
        (hv : IsNonarchimedean v) (G H : Matrix (Fin D) (Fin D) L)
        (hG : IsUnit G.det) (hH : IsUnit H.det)
        (hcontr : ∀ p q, v ((H * A.map emb * G) p q) ≤ 1),
        ∃ (tE tF : Fin D → ℝ),
          (∀ c, 0 < tE c) ∧ (∀ d, 0 < tF d) ∧
          (∀ (k : ℕ) (hk : k ≤ D), extMaxNorm v (G⁻¹ * (Q_src.submatrix id (Fin.castLEEmb hk)).map emb) =
            ∏ j : Fin k, tE ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
          (∀ (k : ℕ) (hk : k ≤ D), extMaxNorm v (H * (Q_tgt.submatrix id (Fin.castLEEmb hk)).map emb) =
            ∏ j : Fin k, tF ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
          (∀ S_H : Finset (Fin rk),
            (∀ h1 ∈ S_H, ∀ h2 ∉ S_H, α_piv h2 - β_piv h2 < α_piv h1 - β_piv h1) →
            ∏ h ∈ S_H, (tF (dEmb h) / tE (cEmb h)) ≤ 1) := by
      intro L _ emb v hv G H hG hH hcontr
      have hGinv_unit : IsUnit G⁻¹.det := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hG.ne_zero)
      have hQsrc_L : IsUnit (Q_src.map emb).det := by
        rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff emb emb.injective).mpr hQsrc.ne_zero)
      have hQtgt_L : IsUnit (Q_tgt.map emb).det := by
        rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff emb emb.injective).mpr hQtgt.ne_zero)
      obtain ⟨VE, TE, hVE_u, hVE_le, hVE_det, hTE_tri, hVE_eq⟩ :=
        exists_nonarch_ut_left hv (G⁻¹ * Q_src.map emb) (by rw [Matrix.det_mul]; exact hGinv_unit.mul hQsrc_L)
      obtain ⟨VF, TF, hVF_u, hVF_le, hVF_det, hTF_tri, hVF_eq⟩ :=
        exists_nonarch_ut_left hv (H * Q_tgt.map emb) (by rw [Matrix.det_mul]; exact hH.mul hQtgt_L)
      have hTE_u : IsUnit TE.det := by
        rw [← hVE_eq, Matrix.det_mul, Matrix.det_mul]; exact hVE_u.mul (hGinv_unit.mul hQsrc_L)
      have hTF_u : IsUnit TF.det := by
        rw [← hVF_eq, Matrix.det_mul, Matrix.det_mul]; exact hVF_u.mul (hH.mul hQtgt_L)
      have hTE_pos : ∀ c, 0 < v (TE c c) := fun c => v.pos fun h0 =>
        hTE_u.ne_zero ((Matrix.det_of_upperTriangular hTE_tri).trans (Finset.prod_eq_zero (Finset.mem_univ c) h0))
      have hTF_pos : ∀ d, 0 < v (TF d d) := fun d => v.pos fun h0 =>
        hTF_u.ne_zero ((Matrix.det_of_upperTriangular hTF_tri).trans (Finset.prod_eq_zero (Finset.mem_univ d) h0))
      refine ⟨fun c => v (TE c c), fun d => v (TF d d), hTE_pos, hTF_pos, ?_, ?_, ?_⟩
      · intro k hk
        rw [← extMaxNorm_mul_left_unimodular hv hVE_le hVE_det]
        have heq : VE * (G⁻¹ * (Q_src.submatrix id (Fin.castLEEmb hk)).map emb) =
            TE.submatrix id (Fin.castLEEmb hk) := by
          rw [← hVE_eq]; ext p j; simp [Matrix.mul_apply, Matrix.mul_assoc]
        rw [heq, extMaxNorm_upperTriangular_prefix hk hTE_tri]
      · intro k hk
        rw [← extMaxNorm_mul_left_unimodular hv hVF_le hVF_det]
        have heq : VF * (H * (Q_tgt.submatrix id (Fin.castLEEmb hk)).map emb) =
            TF.submatrix id (Fin.castLEEmb hk) := by
          rw [← hVF_eq]; ext p j; simp [Matrix.mul_apply, Matrix.mul_assoc]
        rw [heq, extMaxNorm_upperTriangular_prefix hk hTF_tri]
      · intro S_H hthresh
        have hP_L : ∀ d c : Fin D, (Pmat.map emb) d c = if ∃ h : Fin rk, dEmb h = d ∧ cEmb h = c then 1 else 0 := fun d c => by
          dsimp only [Pmat]; rw [Matrix.map_apply, hP d c]; split_ifs <;> simp
        obtain ⟨s, hs⟩ := threshold_minor_det_eq hTE_u hTF_tri hTE_tri cEmb dEmb hP_L α_piv β_piv hα_anti hβ_anti S_H hthresh
        -- Show `TF * Pmat_L * TE⁻¹ = VF * (H * A_L * G) * VE⁻¹`, hence all entries have `v ≤ 1`!
        have hB_eq : TF * Pmat.map emb * TE⁻¹ = VF * (H * A.map emb * G) * VE⁻¹ := by
          have hTE_inv : TE⁻¹ = (Q_src.map emb)⁻¹ * G * VE⁻¹ := by
            have hmul : TE * ((Q_src.map emb)⁻¹ * G * VE⁻¹) = 1 := by
              rw [← hVE_eq]
              calc VE * (G⁻¹ * Q_src.map emb) * ((Q_src.map emb)⁻¹ * G * VE⁻¹)
                  = VE * G⁻¹ * (Q_src.map emb * (Q_src.map emb)⁻¹) * G * VE⁻¹ := by simp only [Matrix.mul_assoc]
                _ = VE * (G⁻¹ * G) * VE⁻¹ := by rw [Matrix.mul_nonsing_inv _ hQsrc_L, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                _ = 1 := by rw [Matrix.nonsing_inv_mul G hG, Matrix.mul_one, Matrix.mul_nonsing_inv VE hVE_u]
            calc TE⁻¹ = TE⁻¹ * 1 := (Matrix.mul_one _).symm
              _ = TE⁻¹ * (TE * ((Q_src.map emb)⁻¹ * G * VE⁻¹)) := by rw [hmul]
              _ = (Q_src.map emb)⁻¹ * G * VE⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul TE hTE_u, Matrix.one_mul]
          have hPmat_L : Q_tgt.map emb * Pmat.map emb * (Q_src.map emb)⁻¹ = A.map emb := by
            have h1 : Q_tgt * Pmat = A * Q_src := by
              dsimp only [Pmat]; simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Q_tgt hQtgt, Matrix.one_mul]
            have h2 : Q_tgt.map emb * Pmat.map emb = A.map emb * Q_src.map emb := by
              rw [← Matrix.map_mul, ← Matrix.map_mul, h1]
            rw [h2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQsrc_L, Matrix.mul_one]
          rw [← hVF_eq, hTE_inv]
          calc VF * (H * Q_tgt.map emb) * Pmat.map emb * ((Q_src.map emb)⁻¹ * G * VE⁻¹)
              = VF * H * (Q_tgt.map emb * Pmat.map emb * (Q_src.map emb)⁻¹) * G * VE⁻¹ := by simp only [Matrix.mul_assoc]
            _ = VF * (H * A.map emb * G) * VE⁻¹ := by rw [hPmat_L]; simp only [Matrix.mul_assoc]
        have hB_le : ∀ p q, v ((TF * Pmat.map emb * TE⁻¹) p q) ≤ 1 := by
          rw [hB_eq]
          exact mul_entries_le_one hv (mul_entries_le_one hv hVF_le hcontr)
            (inv_entries_le_one_of_unimodular hv hVE_le hVE_det)
        let R := (S_H.image dEmb).orderEmbOfFin (Finset.card_image_of_injective S_H dEmb.injective)
        let C := (S_H.image cEmb).orderEmbOfFin (Finset.card_image_of_injective S_H cEmb.injective)
        have hdet_le1 := det_le_one_of_entries_le_one hv (A := (TF * Pmat.map emb * TE⁻¹).submatrix R C)
          (fun a b => hB_le (R a) (C b))
        rw [hs, map_mul, map_prod] at hdet_le1
        have hs1 : v (s : L) = 1 := by rcases Int.units_eq_one_or s with h | h <;> simp [h]
        rw [hs1, one_mul] at hdet_le1
        have hrew : (∏ h ∈ S_H, v (TF (dEmb h) (dEmb h) * (TE (cEmb h) (cEmb h))⁻¹)) =
            ∏ h ∈ S_H, (v (TF (dEmb h) (dEmb h)) / v (TE (cEmb h) (cEmb h))) :=
          Finset.prod_congr rfl fun h _ => by rw [map_mul, map_inv₀, div_eq_mul_inv]
        rwa [← hrew]
    cases hfd : P.finData w with
    | none =>
      rw [hfd] at hfw
      obtain ⟨tE, tF, hEpos, hFpos, hEext, hFext, hS⟩ :=
        hcore K (RingHom.id K) w.val (fun x y => FinitePlace.add_le w x y) 1 1
          (by simp) (by simp) (fun p q => by
            simp only [Matrix.one_mul, Matrix.mul_one, Matrix.map_apply, RingHom.id_apply]
            exact hfw p q)
      refine ⟨tE, tF, hEpos, hFpos, ?_, ?_, hS⟩
      · intro k hk
        unfold finLocalExtNorm AdelicPair.metricE; simp only [hfd, Option.map_none]
        have h := hEext k hk
        have h1 : (1 : Matrix (Fin D) (Fin D) K)⁻¹ = 1 := by
          rw [Matrix.inv_def, Matrix.adjugate_one, Matrix.det_one, Ring.inverse_one, one_smul]
        simpa [h1] using h
      · intro k hk
        unfold finLocalExtNorm AdelicPair.metricF; simp only [hfd, Option.map_none]
        simpa using hFext k hk
    | some d =>
      rcases d with ⟨e, G, H⟩
      rw [hfd] at hfw
      obtain ⟨tE, tF, hEpos, hFpos, hEext, hFext, hS⟩ :=
        hcore e.L e.emb e.absVal e.nonarch G.1 H.1 G.2 H.2 hfw
      refine ⟨tE, tF, hEpos, hFpos, ?_, ?_, hS⟩
      · intro k hk
        unfold finLocalExtNorm AdelicPair.metricE; simp only [hfd, Option.map_some]
        exact hEext k hk
      · intro k hk
        unfold finLocalExtNorm AdelicPair.metricF; simp only [hfd, Option.map_some]
        exact hFext k hk
  choose tE_fin tF_fin htE_pos htF_pos htE_ext htF_ext hfin_minor_le1 using hfin_ut
  -- Step 3: Connect `c_deg h` and `d_deg h` to the diagonal products of `(TE_inf, tE_fin)` and `(TF_inf, tF_fin)`!
  have hc_deg_eq : ∀ h : Fin rk,
      (Function.support fun w : FinitePlace K => finWeight K * Real.log (tE_fin w (cEmb h))).Finite ∧
      c_deg h = -(∑ v : InfinitePlace K, infWeight v * Real.log ‖TE_inf v (cEmb h) (cEmb h)‖) -
        ∑ᶠ w : FinitePlace K, finWeight K * Real.log (tE_fin w (cEmb h)) := fun h =>
    prefix_deg_step_eq_ut_diag P.metricE Q_src hQsrc TE_inf UE_inf hUEl hTE_inf_tri hTE_inf_eq tE_fin htE_pos htE_ext (cEmb h)
  have hd_deg_eq : ∀ h : Fin rk,
      (Function.support fun w : FinitePlace K => finWeight K * Real.log (tF_fin w (dEmb h))).Finite ∧
      d_deg h = -(∑ v : InfinitePlace K, infWeight v * Real.log ‖TF_inf v (dEmb h) (dEmb h)‖) -
        ∑ᶠ w : FinitePlace K, finWeight K * Real.log (tF_fin w (dEmb h)) := fun h =>
    prefix_deg_step_eq_ut_diag P.metricF Q_tgt hQtgt TF_inf UF_inf hUFl hTF_inf_tri hTF_inf_eq tF_fin htF_pos htF_ext (dEmb h)
  -- Step 4: For each infinite place `v`, let `lam v` be the decreasing eigenvalues of `(B_inf v)ᴴ * B_inf v`!
  let lam : InfinitePlace K → Fin D → ℝ := fun v r =>
    let hpsd := Matrix.posSemidef_conjTranspose_mul_self (B_inf v)
    hpsd.isHermitian.eigenvalues (Tuple.sort (fun i => -hpsd.isHermitian.eigenvalues i) r)
  have hlam_nn : ∀ v r, 0 ≤ lam v r := fun v r =>
    (Matrix.posSemidef_conjTranspose_mul_self (B_inf v)).eigenvalues_nonneg _
  have hlam_sum : ∀ v, ∑ r : Fin rk, lam v ⟨r.1, lt_of_lt_of_le r.2 hrk_le_D⟩ ≤ frobNormSq (P.archOp v A) := fun v => by
    have hfrob_B : frobNormSq (B_inf v) = frobNormSq (P.archOp v A) := by
      rw [hB_inf_eq v, frobNormSq_unitary_mul_right (hUEr v),
        frobNormSq_unitary_mul_left (by rw [Matrix.conjTranspose_conjTranspose]; exact hUFr v)]
    rw [← hfrob_B, frobNormSq_eq_trace_re]
    have htr : ((B_inf v)ᴴ * B_inf v).trace.re = ∑ r : Fin D, lam v r := by
      let hpsd := Matrix.posSemidef_conjTranspose_mul_self (B_inf v)
      have h1 := congrArg Complex.re hpsd.isHermitian.trace_eq_sum_eigenvalues
      rw [Complex.re_sum] at h1
      simpa [lam] using h1.trans (Fintype.sum_equiv (Tuple.sort (fun i => -hpsd.isHermitian.eigenvalues i)) _ _ fun _ => rfl).symm
    rw [htr]
    let emb : Fin rk ↪ Fin D := Fin.castLEEmb hrk_le_D
    calc ∑ r : Fin rk, lam v ⟨r.1, lt_of_lt_of_le r.2 hrk_le_D⟩
        = ∑ r ∈ Finset.image emb Finset.univ, lam v r :=
          (Finset.sum_image (fun _ _ _ _ h => emb.injective h)).symm
      _ ≤ ∑ r : Fin D, lam v r :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun r _ _ => hlam_nn v r)
  -- Every top `rk` eigenvalue `lam v r` (`r < rk`) is strictly positive (via `threshold_minor_det_eq` on `S_H = univ`)!
  have htop_pos : ∀ (v : InfinitePlace K) (r : Fin rk), 0 < lam v ⟨r.1, lt_of_lt_of_le r.2 hrk_le_D⟩ := fun v r => by
    have hP_v : ∀ d c : Fin D, (Pmat.map v.embedding) d c = if ∃ h : Fin rk, dEmb h = d ∧ cEmb h = c then 1 else 0 := fun d c => by
      dsimp only [Pmat]; rw [Matrix.map_apply, hP d c]; split_ifs <;> simp
    obtain ⟨s, hs⟩ := threshold_minor_det_eq (hTE_inf_unit v) (hTF_inf_tri v) (hTE_inf_tri v)
      cEmb dEmb hP_v α_piv β_piv hα_anti hβ_anti Finset.univ (fun _ _ _ h => absurd (Finset.mem_univ _) h)
    have hcard_u : (Finset.univ : Finset (Fin rk)).card = rk := by rw [Finset.card_univ, Fintype.card_fin]
    have hky := ky_fan_minor_sq_le_prod_top_eigs (hcard_u.le.trans hrk_le_D) (B_inf v)
      ((Finset.univ.image dEmb).orderEmbOfFin (Finset.card_image_of_injective _ dEmb.injective)).toEmbedding
      ((Finset.univ.image cEmb).orderEmbOfFin (Finset.card_image_of_injective _ cEmb.injective)).toEmbedding
    have hTF_u : IsUnit (TF_inf v).det := by
      have h1 := congrArg Matrix.det (hTF_inf_eq v)
      rw [Matrix.det_mul, Matrix.det_mul, det_map_eq] at h1
      have hne : (UF_inf v).det * (TF_inf v).det ≠ 0 := h1 ▸ mul_ne_zero (P.metricF.archUnit v).ne_zero
        ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQtgt.ne_zero)
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hne)
    have hTF_ne : ∀ d, TF_inf v d d ≠ 0 := fun d h0 =>
      hTF_u.ne_zero ((Matrix.det_of_upperTriangular (hTF_inf_tri v)).trans (Finset.prod_eq_zero (Finset.mem_univ d) h0))
    have hTE_ne : ∀ c, TE_inf v c c ≠ 0 := fun c h0 =>
      (hTE_inf_unit v).ne_zero ((Matrix.det_of_upperTriangular (hTE_inf_tri v)).trans (Finset.prod_eq_zero (Finset.mem_univ c) h0))
    have hdet_pos : 0 < ‖((B_inf v).submatrix
        ((Finset.univ.image dEmb).orderEmbOfFin (Finset.card_image_of_injective _ dEmb.injective)).toEmbedding
        ((Finset.univ.image cEmb).orderEmbOfFin (Finset.card_image_of_injective _ cEmb.injective)).toEmbedding).det‖ ^ 2 := by
      change 0 < ‖((TF_inf v * Pmat.map v.embedding * (TE_inf v)⁻¹).submatrix
        ((Finset.univ.image dEmb).orderEmbOfFin (Finset.card_image_of_injective _ dEmb.injective))
        ((Finset.univ.image cEmb).orderEmbOfFin (Finset.card_image_of_injective _ cEmb.injective))).det‖ ^ 2
      rw [hs, norm_mul, norm_prod]
      have hs1 : ‖(s : ℂ)‖ = 1 := by rcases Int.units_eq_one_or s with h | h <;> simp [h]
      rw [hs1, one_mul]
      exact pow_pos (Finset.prod_pos fun h _ => norm_pos_iff.mpr (mul_ne_zero (hTF_ne _) (inv_ne_zero (hTE_ne _)))) 2
    have hprod_pos : 0 < ∏ j : Fin rk, lam v ⟨j.1, lt_of_lt_of_le j.2 hrk_le_D⟩ := by
      have h1 : 0 < ∏ j : Fin (Finset.univ : Finset (Fin rk)).card, lam v ⟨j.1, lt_of_lt_of_le j.2 (hcard_u.le.trans hrk_le_D)⟩ :=
        lt_of_lt_of_le hdet_pos hky
      exact h1.trans_eq (Fintype.prod_equiv (finCongr hcard_u) _ _ fun _ => rfl)
    by_contra hle; push Not at hle
    have h0 : lam v ⟨r.1, lt_of_lt_of_le r.2 hrk_le_D⟩ = 0 := le_antisymm hle (hlam_nn v _)
    rw [Finset.prod_eq_zero (Finset.mem_univ r) h0] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  -- Step 5: Define `x_r := (1/2) * ∑_{v|∞} n_v log (lam v r)` (`r : Fin rk`) and prove the threshold partial sum bound:
  -- for every threshold set `S_H`, `∑ h ∈ S_H, (c_deg h - d_deg h) ≤ ∑_{r < |S_H|} x_r`!
  let x : Fin rk → ℝ := fun r => (1 / 2 : ℝ) * ∑ v : InfinitePlace K, infWeight v * Real.log (lam v ⟨r.1, lt_of_lt_of_le r.2 hrk_le_D⟩)
  have hthresh_cum : ∀ S_H : Finset (Fin rk),
      (∀ h1 ∈ S_H, ∀ h2 ∉ S_H, α_piv h2 - β_piv h2 < α_piv h1 - β_piv h1) →
      ∑ h ∈ S_H, (c_deg h - d_deg h) ≤
        ∑ r : Fin S_H.card, x ⟨r.1, lt_of_lt_of_le r.2 (by simpa using Finset.card_le_univ S_H)⟩ := by
    intro S_H hthresh
    have hcard_le : S_H.card ≤ rk := by simpa using Finset.card_le_univ S_H
    have hcard_leD : S_H.card ≤ D := hcard_le.trans hrk_le_D
    -- At every infinite place `v`: `∑ h ∈ S_H, (log ‖TF‖ - log ‖TE‖) ≤ (1/2) ∑_{r < |S_H|} log (lam v r)`!
    have harch_v : ∀ v : InfinitePlace K,
        ∑ h ∈ S_H, (Real.log ‖TF_inf v (dEmb h) (dEmb h)‖ - Real.log ‖TE_inf v (cEmb h) (cEmb h)‖) ≤
          (1 / 2 : ℝ) * ∑ r : Fin S_H.card, Real.log (lam v ⟨r.1, lt_of_lt_of_le r.2 hcard_leD⟩) := fun v => by
      have hP_v : ∀ d c : Fin D, (Pmat.map v.embedding) d c = if ∃ h : Fin rk, dEmb h = d ∧ cEmb h = c then 1 else 0 := fun d c => by
        dsimp only [Pmat]; rw [Matrix.map_apply, hP d c]; split_ifs <;> simp
      obtain ⟨s, hs⟩ := threshold_minor_det_eq (hTE_inf_unit v) (hTF_inf_tri v) (hTE_inf_tri v)
        cEmb dEmb hP_v α_piv β_piv hα_anti hβ_anti S_H hthresh
      have hky := ky_fan_minor_sq_le_prod_top_eigs hcard_leD (B_inf v)
        ((S_H.image dEmb).orderEmbOfFin (Finset.card_image_of_injective S_H dEmb.injective)).toEmbedding
        ((S_H.image cEmb).orderEmbOfFin (Finset.card_image_of_injective S_H cEmb.injective)).toEmbedding
      have hTF_u : IsUnit (TF_inf v).det := by
        have h1 := congrArg Matrix.det (hTF_inf_eq v)
        rw [Matrix.det_mul, Matrix.det_mul, det_map_eq] at h1
        have hne : (UF_inf v).det * (TF_inf v).det ≠ 0 := h1 ▸ mul_ne_zero (P.metricF.archUnit v).ne_zero
          ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQtgt.ne_zero)
        exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hne)
      have hTF_pos : ∀ h : Fin rk, 0 < ‖TF_inf v (dEmb h) (dEmb h)‖ := fun h => norm_pos_iff.mpr fun h0 =>
        hTF_u.ne_zero ((Matrix.det_of_upperTriangular (hTF_inf_tri v)).trans (Finset.prod_eq_zero (Finset.mem_univ _) h0))
      have hTE_pos : ∀ h : Fin rk, 0 < ‖TE_inf v (cEmb h) (cEmb h)‖ := fun h => norm_pos_iff.mpr fun h0 =>
        (hTE_inf_unit v).ne_zero ((Matrix.det_of_upperTriangular (hTE_inf_tri v)).trans (Finset.prod_eq_zero (Finset.mem_univ _) h0))
      have hdet_eq : ‖((B_inf v).submatrix
          ((S_H.image dEmb).orderEmbOfFin (Finset.card_image_of_injective S_H dEmb.injective)).toEmbedding
          ((S_H.image cEmb).orderEmbOfFin (Finset.card_image_of_injective S_H cEmb.injective)).toEmbedding).det‖ ^ 2 =
          (∏ h ∈ S_H, (‖TF_inf v (dEmb h) (dEmb h)‖ / ‖TE_inf v (cEmb h) (cEmb h)‖)) ^ 2 := by
        change ‖((TF_inf v * Pmat.map v.embedding * (TE_inf v)⁻¹).submatrix
          ((S_H.image dEmb).orderEmbOfFin (Finset.card_image_of_injective S_H dEmb.injective))
          ((S_H.image cEmb).orderEmbOfFin (Finset.card_image_of_injective S_H cEmb.injective))).det‖ ^ 2 = _
        rw [hs, norm_mul, norm_prod]
        have hs1 : ‖(s : ℂ)‖ = 1 := by rcases Int.units_eq_one_or s with h | h <;> simp [h]
        rw [hs1, one_mul]; congr 1
        exact Finset.prod_congr rfl fun h _ => by rw [norm_mul, norm_inv, div_eq_mul_inv]
      rw [hdet_eq] at hky
      have hlhs_pos : 0 < (∏ h ∈ S_H, (‖TF_inf v (dEmb h) (dEmb h)‖ / ‖TE_inf v (cEmb h) (cEmb h)‖)) ^ 2 :=
        pow_pos (Finset.prod_pos fun h _ => div_pos (hTF_pos h) (hTE_pos h)) 2
      have hlog := Real.log_le_log hlhs_pos hky
      rw [Real.log_pow, Real.log_prod (fun h _ => (div_pos (hTF_pos h) (hTE_pos h)).ne'),
        Real.log_prod (fun r _ => (htop_pos v ⟨r.1, lt_of_lt_of_le r.2 hcard_le⟩).ne')] at hlog
      have hsub_log : ∑ h ∈ S_H, Real.log (‖TF_inf v (dEmb h) (dEmb h)‖ / ‖TE_inf v (cEmb h) (cEmb h)‖) =
          ∑ h ∈ S_H, (Real.log ‖TF_inf v (dEmb h) (dEmb h)‖ - Real.log ‖TE_inf v (cEmb h) (cEmb h)‖) :=
        Finset.sum_congr rfl fun h _ => Real.log_div (hTF_pos h).ne' (hTE_pos h).ne'
      rw [hsub_log] at hlog; push_cast at hlog; linarith
    -- At every finite place `w`: `∑ h ∈ S_H, (log (tF_fin w) - log (tE_fin w)) ≤ 0`!
    have hfin_w : ∀ w : FinitePlace K,
        ∑ h ∈ S_H, (Real.log (tF_fin w (dEmb h)) - Real.log (tE_fin w (cEmb h))) ≤ 0 := fun w => by
      have hle := hfin_minor_le1 w S_H hthresh
      have hpos : 0 < ∏ h ∈ S_H, (tF_fin w (dEmb h) / tE_fin w (cEmb h)) :=
        Finset.prod_pos fun h _ => div_pos (htF_pos w _) (htE_pos w _)
      have hlog := Real.log_le_log hpos hle
      rw [Real.log_one, Real.log_prod (fun h _ => (div_pos (htF_pos w _) (htE_pos w _)).ne')] at hlog
      have hsub : ∑ h ∈ S_H, Real.log (tF_fin w (dEmb h) / tE_fin w (cEmb h)) =
          ∑ h ∈ S_H, (Real.log (tF_fin w (dEmb h)) - Real.log (tE_fin w (cEmb h))) :=
        Finset.sum_congr rfl fun h _ => Real.log_div (htF_pos w _).ne' (htE_pos w _).ne'
      linarith
    -- Assemble `∑ h ∈ S_H, (c_deg h - d_deg h)` across all infinite and finite places!
    have hcd_eq : ∑ h ∈ S_H, (c_deg h - d_deg h) =
        (∑ v : InfinitePlace K, infWeight v *
          ∑ h ∈ S_H, (Real.log ‖TF_inf v (dEmb h) (dEmb h)‖ - Real.log ‖TE_inf v (cEmb h) (cEmb h)‖)) +
        ∑ h ∈ S_H, ((∑ᶠ w : FinitePlace K, finWeight K * Real.log (tF_fin w (dEmb h))) -
          ∑ᶠ w : FinitePlace K, finWeight K * Real.log (tE_fin w (cEmb h))) := by
      have hterm : ∀ h ∈ S_H, c_deg h - d_deg h =
          (∑ v : InfinitePlace K, infWeight v * (Real.log ‖TF_inf v (dEmb h) (dEmb h)‖ - Real.log ‖TE_inf v (cEmb h) (cEmb h)‖)) +
          ((∑ᶠ w : FinitePlace K, finWeight K * Real.log (tF_fin w (dEmb h))) -
            ∑ᶠ w : FinitePlace K, finWeight K * Real.log (tE_fin w (cEmb h))) := fun h _ => by
        rw [(hc_deg_eq h).2, (hd_deg_eq h).2]
        have h1 : (∑ v : InfinitePlace K, infWeight v * (Real.log ‖TF_inf v (dEmb h) (dEmb h)‖ - Real.log ‖TE_inf v (cEmb h) (cEmb h)‖)) =
            (∑ v : InfinitePlace K, infWeight v * Real.log ‖TF_inf v (dEmb h) (dEmb h)‖) -
            ∑ v : InfinitePlace K, infWeight v * Real.log ‖TE_inf v (cEmb h) (cEmb h)‖ := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
    have hfin_tot : ∑ h ∈ S_H, ((∑ᶠ w : FinitePlace K, finWeight K * Real.log (tF_fin w (dEmb h))) -
        ∑ᶠ w : FinitePlace K, finWeight K * Real.log (tE_fin w (cEmb h))) ≤ 0 := by
      let Sfin : Finset (FinitePlace K) := S_H.biUnion fun h =>
        ((hd_deg_eq h).1.union (hc_deg_eq h).1).toFinset
      have hrew : ∀ h ∈ S_H,
          (∑ᶠ w : FinitePlace K, finWeight K * Real.log (tF_fin w (dEmb h))) -
            (∑ᶠ w : FinitePlace K, finWeight K * Real.log (tE_fin w (cEmb h))) =
          ∑ w ∈ Sfin, finWeight K * (Real.log (tF_fin w (dEmb h)) - Real.log (tE_fin w (cEmb h))) := fun h hh => by
        have hsubF : Function.support (fun w => finWeight K * Real.log (tF_fin w (dEmb h))) ⊆ (Sfin : Set (FinitePlace K)) :=
          fun w hw => Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨h, hh, Set.Finite.mem_toFinset _ |>.mpr (Or.inl hw)⟩)
        have hsubE : Function.support (fun w => finWeight K * Real.log (tE_fin w (cEmb h))) ⊆ (Sfin : Set (FinitePlace K)) :=
          fun w hw => Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨h, hh, Set.Finite.mem_toFinset _ |>.mpr (Or.inr hw)⟩)
        rw [finsum_eq_sum_of_support_subset _ hsubF, finsum_eq_sum_of_support_subset _ hsubE,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_nonpos fun w _ => ?_
      rw [← Finset.mul_sum]
      exact mul_nonpos_of_nonneg_of_nonpos (finWeight_nonneg K) (hfin_w w)
    have harch_tot :
        ∑ v : InfinitePlace K, infWeight v *
          ∑ h ∈ S_H, (Real.log ‖TF_inf v (dEmb h) (dEmb h)‖ - Real.log ‖TE_inf v (cEmb h) (cEmb h)‖) ≤
        ∑ r : Fin S_H.card, x ⟨r.1, lt_of_lt_of_le r.2 hcard_le⟩ := by
      have hx_sum : ∑ r : Fin S_H.card, x ⟨r.1, lt_of_lt_of_le r.2 hcard_le⟩ =
          ∑ v : InfinitePlace K, infWeight v *
            ((1 / 2 : ℝ) * ∑ r : Fin S_H.card, Real.log (lam v ⟨r.1, lt_of_lt_of_le r.2 hcard_leD⟩)) := by
        dsimp only [x]; rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [← Finset.mul_sum]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hx_sum]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (harch_v v) (infWeight_nonneg v)
    linarith
  -- Step 6: Sort pivots by decreasing `θ h = α_piv h - β_piv h`, sum by parts with `w_r = exp(2 θ_r)`,
  -- and combine with Jensen + tangent `exp(2 x_r) ≥ w_r (1 + 2 x_r - 2 θ_r)`!
  let θ : Fin rk → ℝ := fun h => α_piv h - β_piv h
  let σθ : Equiv.Perm (Fin rk) := Tuple.sort (fun h : Fin rk => -θ h)
  have hθ_anti : Antitone (fun r : Fin rk => θ (σθ r)) := fun a b hab => by
    have h := Tuple.monotone_sort (fun h : Fin rk => -θ h) hab
    change -θ (σθ a) ≤ -θ (σθ b) at h; linarith
  let w_wt : Fin rk → ℝ := fun r => Real.exp (2 * θ (σθ r))
  have hw_anti : Antitone w_wt := fun a b hab =>
    Real.exp_le_exp.mpr (by linarith [hθ_anti hab])
  -- Weighted sum inequality `∑ r, w_wt r * (c_deg (σθ r) - d_deg (σθ r)) ≤ ∑ r, w_wt r * x r`!
  have hsbp : ∑ r : Fin rk, w_wt r * (c_deg (σθ r) - d_deg (σθ r)) ≤ ∑ r : Fin rk, w_wt r * x r := by
    let δ : Fin rk → ℝ := fun r => x r - (c_deg (σθ r) - d_deg (σθ r))
    let partSum : ℕ → ℝ := fun m => ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m), δ r
    -- Summation by parts identity for `m ≤ rk`:
    have hid : ∀ m : ℕ, (hm : 1 ≤ m) → (hmrk : m ≤ rk) →
        ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m), w_wt r * δ r =
          w_wt ⟨m - 1, by omega⟩ * partSum m +
            ∑ j : Fin (m - 1),
              (w_wt ⟨j.1, by omega⟩ - w_wt ⟨j.1 + 1, by omega⟩) * partSum (j.1 + 1) := by
      intro m hm hmrk
      induction m with
      | zero => omega
      | succ m' ih =>
        by_cases hm' : m' = 0
        · subst hm'
          have hfilt : Finset.univ.filter (fun r : Fin rk => r.1 < 1) = {⟨0, by omega⟩} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
          rw [hfilt]; dsimp only [partSum]; rw [hfilt]; simp
        · have hfilt : Finset.univ.filter (fun r : Fin rk => r.1 < m' + 1) =
              insert ⟨m', by omega⟩ (Finset.univ.filter (fun r : Fin rk => r.1 < m')) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
          have hnot : (⟨m', by omega⟩ : Fin rk) ∉ Finset.univ.filter (fun r : Fin rk => r.1 < m') := by simp
          rw [hfilt, Finset.sum_insert hnot, ih (by omega) (by omega)]
          have hp_step : partSum (m' + 1) = δ ⟨m', by omega⟩ + partSum m' := by
            dsimp only [partSum]; rw [hfilt, Finset.sum_insert hnot]
          have hsplit_sum : (∑ j : Fin (m' + 1 - 1),
              (w_wt ⟨j.1, by omega⟩ - w_wt ⟨j.1 + 1, by omega⟩) * partSum (j.1 + 1)) =
              (∑ j : Fin (m' - 1), (w_wt ⟨j.1, by omega⟩ - w_wt ⟨j.1 + 1, by omega⟩) * partSum (j.1 + 1)) +
              (w_wt ⟨m' - 1, by omega⟩ - w_wt ⟨m', by omega⟩) * partSum m' := by
            have hcard : m' + 1 - 1 = (m' - 1) + 1 := by omega
            have hsum_eq : (∑ j : Fin (m' + 1 - 1),
                (w_wt ⟨j.1, by omega⟩ - w_wt ⟨j.1 + 1, by omega⟩) * partSum (j.1 + 1)) =
                ∑ j : Fin ((m' - 1) + 1),
                (w_wt ⟨j.1, by omega⟩ - w_wt ⟨j.1 + 1, by omega⟩) * partSum (j.1 + 1) :=
              Fintype.sum_equiv (finCongr hcard) _ _ (fun _ => rfl)
            rw [hsum_eq, Fin.sum_univ_castSucc]
            congr 1
            have hidx0 : (⟨(Fin.last (m' - 1)).1, by omega⟩ : Fin rk) = ⟨m' - 1, by omega⟩ := Fin.ext (by simp)
            have hidx : (⟨(Fin.last (m' - 1)).1 + 1, by omega⟩ : Fin rk) = ⟨m', by omega⟩ := Fin.ext (by simp; omega)
            have hp : partSum ((Fin.last (m' - 1)).1 + 1) = partSum m' := congrArg partSum (by simp; omega)
            rw [hidx0, hidx, hp]
          have hidx2 : (⟨m' + 1 - 1, by omega⟩ : Fin rk) = ⟨m', by omega⟩ := Fin.ext (Nat.add_sub_cancel m' 1)
          rw [hsplit_sum, hp_step, hidx2]; ring
    have hfull := hid rk (by omega) le_rfl
    have hall : Finset.univ.filter (fun r : Fin rk => r.1 < rk) = Finset.univ := by ext r; simp [r.2]
    rw [hall] at hfull
    -- Show `partSum rk ≥ 0` and `(w_wt j - w_wt (j+1)) * partSum (j+1) ≥ 0` for all `j < rk - 1`!
    have hpart_ge0 : ∀ m : ℕ, (hm : 1 ≤ m) → (hmrk : m ≤ rk) →
        (hm_jump : m = rk ∨ ∃ hlt : m < rk, θ (σθ ⟨m, hlt⟩) < θ (σθ ⟨m - 1, by omega⟩)) →
        0 ≤ partSum m := fun m hm hmrk hjump => by
      let S_H : Finset (Fin rk) := (Finset.univ.filter (fun r : Fin rk => r.1 < m)).image σθ
      have hSH_card : S_H.card = m := by
        rw [Finset.card_image_of_injective _ σθ.injective]
        have h1 : (Finset.univ.filter (fun r : Fin rk => r.1 < m)).card = m := by
          have heq : Finset.univ.filter (fun r : Fin rk => r.1 < m) =
              Finset.image (Fin.castLEEmb hmrk) Finset.univ := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h => ⟨⟨r.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
          rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hmrk).injective, Finset.card_univ, Fintype.card_fin]
        exact h1
      have hthresh : ∀ h1 ∈ S_H, ∀ h2 ∉ S_H, α_piv h2 - β_piv h2 < α_piv h1 - β_piv h1 := by
        intro h1 hh1 h2 hh2
        obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hh1
        have hr1_lt : r1.1 < m := (Finset.mem_filter.mp hr1).2
        let r2 := σθ.symm h2
        have hr2_ge : m ≤ r2.1 := by
          by_contra hlt; push Not at hlt
          exact hh2 (Finset.mem_image.mpr ⟨r2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, σθ.apply_symm_apply h2⟩)
        rcases hjump with rfl | ⟨hlt_m, hlt_jump⟩
        · exact absurd hr2_ge (not_le.mpr r2.2)
        · have hle1 : θ (σθ ⟨m - 1, by omega⟩) ≤ θ (σθ r1) := hθ_anti (show r1 ≤ ⟨m - 1, by omega⟩ from Nat.le_pred_of_lt hr1_lt)
          have hle2 : θ (σθ r2) ≤ θ (σθ ⟨m, hlt_m⟩) := hθ_anti (show ⟨m, hlt_m⟩ ≤ r2 from hr2_ge)
          have h2_eq : σθ r2 = h2 := σθ.apply_symm_apply h2
          rw [h2_eq] at hle2
          dsimp only [θ] at hle1 hle2 hlt_jump; linarith
      have hcum := hthresh_cum S_H hthresh
      have hLHS : ∑ h ∈ S_H, (c_deg h - d_deg h) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m), (c_deg (σθ r) - d_deg (σθ r)) :=
        Finset.sum_image (fun _ _ _ _ h => σθ.injective h)
      have hRHS : ∑ r : Fin S_H.card, x ⟨r.1, lt_of_lt_of_le r.2 (by simpa using Finset.card_le_univ S_H)⟩ =
          ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m), x r := by
        let e : Fin S_H.card ≃ {r : Fin rk // r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m)} :=
          { toFun := fun a => ⟨⟨a.1, by have := a.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := a.2; omega⟩⟩
            invFun := fun r => ⟨r.1.1, by have := (Finset.mem_filter.mp r.2).2; omega⟩
            left_inv := fun _ => Fin.ext rfl
            right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
        rw [← Finset.sum_coe_sort (Finset.univ.filter (fun r : Fin rk => r.1 < m))]
        exact Fintype.sum_equiv e _ _ fun _ => rfl
      rw [hLHS, hRHS] at hcum
      dsimp only [partSum, δ]
      rw [Finset.sum_sub_distrib]; linarith
    have hnonneg : 0 ≤ ∑ r : Fin rk, w_wt r * δ r := by
      rw [hfull]
      refine add_nonneg (mul_nonneg (Real.exp_pos _).le (hpart_ge0 rk (by omega) le_rfl (Or.inl rfl))) ?_
      refine Finset.sum_nonneg fun j _ => ?_
      by_cases heq : θ (σθ ⟨j.1 + 1, by omega⟩) = θ (σθ ⟨j.1, by omega⟩)
      · have hweq : w_wt ⟨j.1, by omega⟩ = w_wt ⟨j.1 + 1, by omega⟩ := by dsimp only [w_wt]; rw [heq]
        rw [hweq, sub_self, zero_mul]
      · have hlt_jump : θ (σθ ⟨j.1 + 1, by omega⟩) < θ (σθ ⟨j.1, by omega⟩) :=
          lt_of_le_of_ne (hθ_anti (show (⟨j.1, by omega⟩ : Fin rk) ≤ ⟨j.1 + 1, by omega⟩ from Nat.le_succ j.1)) heq
        have hw_ge : 0 ≤ w_wt ⟨j.1, by omega⟩ - w_wt ⟨j.1 + 1, by omega⟩ :=
          sub_nonneg.mpr (hw_anti (show (⟨j.1, by omega⟩ : Fin rk) ≤ ⟨j.1 + 1, by omega⟩ from Nat.le_succ j.1))
        exact mul_nonneg hw_ge (hpart_ge0 (j.1 + 1) (by omega) (by omega) (Or.inr ⟨by omega, hlt_jump⟩))
    have hrew : ∑ r : Fin rk, w_wt r * δ r =
        (∑ r : Fin rk, w_wt r * x r) - ∑ r : Fin rk, w_wt r * (c_deg (σθ r) - d_deg (σθ r)) := by
      simp_rw [δ, mul_sub, Finset.sum_sub_distrib]
    linarith
  -- Step 7: Jensen (`exp(2 x_r) ≤ ∑_v n_v lam v r`) + tangent (`w_r (1 + 2 x_r - 2 θ_r) ≤ exp(2 x_r)`)!
  have hjensen : ∀ r : Fin rk,
      Real.exp (2 * x r) ≤ ∑ v : InfinitePlace K, infWeight v * lam v ⟨r.1, lt_of_lt_of_le r.2 hrk_le_D⟩ := fun r => by
    have hlog := weighted_jensen_log Finset.univ infWeight (fun v => lam v ⟨r.1, lt_of_lt_of_le r.2 hrk_le_D⟩)
      (fun v _ => infWeight_nonneg v) (sum_infWeight_eq_one K) (fun v _ => htop_pos v r)
    have h2x : 2 * x r = ∑ v : InfinitePlace K, infWeight v * Real.log (lam v ⟨r.1, lt_of_lt_of_le r.2 hrk_le_D⟩) := by
      dsimp only [x]; ring
    rw [h2x]
    have hsum_pos : 0 < ∑ v : InfinitePlace K, infWeight v * lam v ⟨r.1, lt_of_lt_of_le r.2 hrk_le_D⟩ := by
      have h1 : 0 < (1 : ℝ) := one_pos
      rw [← sum_infWeight_eq_one K] at h1
      obtain ⟨v0, _, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
      exact Finset.sum_pos' (fun v _ => mul_nonneg (infWeight_nonneg v) (hlam_nn v _))
        ⟨v0, Finset.mem_univ v0, mul_pos (infWeight_pos v0) (htop_pos v0 r)⟩
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hsum_pos)
  have htan : ∀ r : Fin rk,
      w_wt r * (1 + 2 * x r - 2 * θ (σθ r)) ≤ Real.exp (2 * x r) := fun r => by
    have h1 := Real.add_one_le_exp (2 * x r - 2 * θ (σθ r))
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * θ (σθ r))).le
    dsimp only [w_wt]
    rw [← Real.exp_add] at hmul
    have harg : 2 * θ (σθ r) + (2 * x r - 2 * θ (σθ r)) = 2 * x r := by ring
    rw [harg] at hmul; linarith
  calc ∑ h : Fin rk, Real.exp (2 * (α_piv h - β_piv h)) *
          (1 + 2 * (c_deg h - α_piv h) + 2 * (β_piv h - d_deg h))
      = ∑ r : Fin rk, w_wt r * (1 + 2 * (c_deg (σθ r) - d_deg (σθ r)) - 2 * θ (σθ r)) :=
        (Fintype.sum_equiv σθ _ _ fun r => by dsimp only [w_wt, θ]; ring).symm
    _ ≤ ∑ r : Fin rk, w_wt r * (1 + 2 * x r - 2 * θ (σθ r)) := by
        have hdiff : (∑ r : Fin rk, w_wt r * (1 + 2 * x r - 2 * θ (σθ r))) -
            (∑ r : Fin rk, w_wt r * (1 + 2 * (c_deg (σθ r) - d_deg (σθ r)) - 2 * θ (σθ r))) =
            2 * ((∑ r : Fin rk, w_wt r * x r) - ∑ r : Fin rk, w_wt r * (c_deg (σθ r) - d_deg (σθ r))) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        linarith
    _ ≤ ∑ r : Fin rk, Real.exp (2 * x r) := Finset.sum_le_sum fun r _ => htan r
    _ ≤ ∑ r : Fin rk, ∑ v : InfinitePlace K, infWeight v * lam v ⟨r.1, lt_of_lt_of_le r.2 hrk_le_D⟩ :=
        Finset.sum_le_sum fun r _ => hjensen r
    _ = ∑ v : InfinitePlace K, infWeight v * ∑ r : Fin rk, lam v ⟨r.1, lt_of_lt_of_le r.2 hrk_le_D⟩ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ v : InfinitePlace K, infWeight v * frobNormSq (P.archOp v A) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hlam_sum v) (infWeight_nonneg v)

/-- **Semistability Elimination for Nondecreasing/Nondecreasing Weights** (Step E of §1.3):
In `slice_bruhat_linearized_bound` with actual HN filtrations `(hnE, hnF)`, the two weighted
error terms `∑ h, w_h (c_deg h - α_h)` and `∑ h, w_h (β_h - d_deg h)` are BOTH nonnegative! -/
lemma slice_hn_weighted_frob_bound (P : AdelicPair K D) (A : Matrix (Fin D) (Fin D) K)
    (hfin : P.IsFinContractiveMat A)
    (hnE : HNFiltration P.metricE) (hnF : HNFiltration P.metricF) :
    ∃ (f : Fin hnE.p → Fin hnF.p → ℕ),
      (∀ (r : Fin (hnE.p + 1)) (s : Fin (hnF.p + 1)),
        ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < r.1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), f i j =
        Module.finrank K (hnE.sub r) -
          Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub s))) ∧
      ∑ i : Fin hnE.p, ∑ j : Fin hnF.p, (f i j : ℝ) * Real.exp (2 * (hnE.slope_val i - hnF.slope_val j)) ≤
        ∑ v : InfinitePlace K, infWeight v * frobNormSq (P.archOp v A) := by
  classical
  obtain ⟨Q_src, Q_tgt, isrc, jtgt0, jtgt, itgt, rk, cEmb, dEmb, hQsrc, hQtgt,
    hisrc_mono, hjtgt_mono, hjtgt0_mono, hitgt_mono,
    hE_src, hF_tgt, hrect_src, hpiv_match, hcEmb_iff, hdEmb_iff, hP⟩ :=
    exists_generalized_bruhat_bases A hnE.sub hnE.bot_eq hnE.top_eq hnE.strictMono.monotone
      hnF.sub hnF.bot_eq hnF.top_eq hnF.strictMono.monotone
  let α_piv : Fin rk → ℝ := fun h => hnE.slope_val (isrc (cEmb h))
  let β_piv : Fin rk → ℝ := fun h => hnF.slope_val (jtgt (dEmb h))
  have hα_anti : ∀ h1 h2 : Fin rk, cEmb h1 ≤ cEmb h2 → α_piv h2 ≤ α_piv h1 := fun h1 h2 hle => by
    have hle' := hisrc_mono hle
    rcases eq_or_lt_of_le hle' with heq | hlt
    · simp [α_piv, heq]
    · exact (hnE.slope_antitone _ _ hlt).le
  have hβ_anti : ∀ h1 h2 : Fin rk, dEmb h1 ≤ dEmb h2 → β_piv h2 ≤ β_piv h1 := fun h1 h2 hle => by
    have hle' := hjtgt_mono hle
    rcases eq_or_lt_of_le hle' with heq | hlt
    · simp [β_piv, heq]
    · exact (hnF.slope_antitone _ _ hlt).le
  have hlin := slice_bruhat_linearized_bound P A hfin Q_src Q_tgt hQsrc hQtgt cEmb dEmb hP α_piv β_piv hα_anti hβ_anti
  dsimp only at hlin
  let U_E : ∀ k : ℕ, k ≤ D → Submodule K (Fin D → K) := fun k hk =>
    LinearMap.range (Matrix.toLin' (Q_src.submatrix id (Fin.castLEEmb hk)))
  let U_F : ∀ k : ℕ, k ≤ D → Submodule K (Fin D → K) := fun k hk =>
    LinearMap.range (Matrix.toLin' (Q_tgt.submatrix id (Fin.castLEEmb hk)))
  let c_deg : Fin rk → ℝ := fun h =>
    deg P.metricE (U_E ((cEmb h).1 + 1) (Nat.succ_le_of_lt (cEmb h).2)) -
    deg P.metricE (U_E (cEmb h).1 (cEmb h).2.le)
  let d_deg : Fin rk → ℝ := fun h =>
    deg P.metricF (U_F ((dEmb h).1 + 1) (Nat.succ_le_of_lt (dEmb h).2)) -
    deg P.metricF (U_F (dEmb h).1 (dEmb h).2.le)
  -- Helper: `finrank (U_E k hk) = k` and `U_E k hk = span {cols < k of Q_src}`!
  have hQsrc_inj : Function.Injective (Matrix.toLin' Q_src) := by
    intro x y hxy; have h1 := congrArg (Q_src⁻¹ *ᵥ ·) hxy
    simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q_src hQsrc] using h1
  have hQtgt_inj : Function.Injective (Matrix.toLin' Q_tgt) := by
    intro x y hxy; have h1 := congrArg (Q_tgt⁻¹ *ᵥ ·) hxy
    simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q_tgt hQtgt] using h1
  have hpref_props : ∀ (Q : Matrix (Fin D) (Fin D) K) (hQ : IsUnit Q.det) (k : ℕ) (hk : k ≤ D),
      LinearMap.range (Matrix.toLin' (Q.submatrix id (Fin.castLEEmb hk))) =
        Submodule.span K {v | ∃ c : Fin D, c.1 < k ∧ v = fun u => Q u c} ∧
      Module.finrank K (LinearMap.range (Matrix.toLin' (Q.submatrix id (Fin.castLEEmb hk)))) = k := by
    intro Q hQ k hk
    have hspan : LinearMap.range (Matrix.toLin' (Q.submatrix id (Fin.castLEEmb hk))) =
        Submodule.span K {v | ∃ c : Fin D, c.1 < k ∧ v = fun u => Q u c} := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        have hxeq : Q.submatrix id (Fin.castLEEmb hk) *ᵥ x =
            ∑ j : Fin k, x j • (fun u => Q u ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
          ext u; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.submatrix_apply, id_eq, Fin.castLEEmb_apply]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [Matrix.toLin'_apply, hxeq]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, j.2, rfl⟩)
      · rw [Submodule.span_le]; rintro v ⟨c, hc, rfl⟩
        exact ⟨Pi.single ⟨c.1, hc⟩ 1, by ext u; simp [Matrix.toLin'_apply, Matrix.mulVec_single_one]⟩
    refine ⟨hspan, ?_⟩
    have hinj : Function.Injective (Matrix.toLin' (Q.submatrix id (Fin.castLEEmb hk))) := by
      intro x y hxy
      let x' : Fin D → K := fun j => if hj : j.1 < k then x ⟨j.1, hj⟩ else 0
      let y' : Fin D → K := fun j => if hj : j.1 < k then y ⟨j.1, hj⟩ else 0
      have hEq : Q *ᵥ x' = Q *ᵥ y' := by
        ext u; simp only [Matrix.mulVec, dotProduct]
        have h1 : ∀ z : Fin k → K,
            ∑ j : Fin D, Q u j * (if hj : j.1 < k then z ⟨j.1, hj⟩ else 0) =
            ∑ j : Fin k, Q u ⟨j.1, lt_of_lt_of_le j.2 hk⟩ * z j := fun z => by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin D => j.1 < k)]
          have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin D => ¬ j.1 < k),
              Q u j * (if hj : j.1 < k then z ⟨j.1, hj⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k))
            (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
            (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
        rw [h1 x, h1 y]; exact congrFun hxy u
      have hxy' : x' = y' := by
        have h2 := congrArg (Q⁻¹ *ᵥ ·) hEq
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ] using h2
      ext j; have := congrFun hxy' ⟨j.1, lt_of_lt_of_le j.2 hk⟩; simpa [x', y', j.2] using this
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  -- Define multiplicity array `f i j := card {h : Fin rk | isrc (cEmb h) = i ∧ jtgt (dEmb h) = j}`!
  let f : Fin hnE.p → Fin hnF.p → ℕ := fun i j =>
    (Finset.univ.filter fun h : Fin rk => isrc (cEmb h) = i ∧ jtgt (dEmb h) = j).card
  -- Helper: cardinality of `{c : Fin D | P c}` equals `finrank (span {col c | P c})` for invertible `Q`!
  have hspan_card : ∀ (Q : Matrix (Fin D) (Fin D) K) (hQ : IsUnit Q.det) (S : Finset (Fin D)),
      Module.finrank K (Submodule.span K {v | ∃ c ∈ S, v = fun u => Q u c}) = S.card := by
    intro Q hQ S
    have hlin : LinearIndependent K (fun c : S => fun u => Q u c.1) := by
      rw [Fintype.linearIndependent_iff]; intro g hg c
      let x : Fin D → K := fun j => if hj : j ∈ S then g ⟨j, hj⟩ else 0
      have hQx : Q *ᵥ x = 0 := by
        ext u; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have h1 : ∑ j : Fin D, Q u j * x j = ∑ j ∈ S, Q u j * x j :=
          (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [x, hj]).symm
        rw [h1, ← Finset.sum_coe_sort S]
        have h2 := congrFun hg u
        simpa [Finset.sum_apply, x, mul_comm] using h2
      have hx0 : x = 0 := by
        have h2 := congrArg (Q⁻¹ *ᵥ ·) hQx
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ] using h2
      have := congrFun hx0 c.1; simpa [x, c.2] using this
    have heq : Submodule.span K {v | ∃ c ∈ S, v = fun u => Q u c} =
        Submodule.span K (Set.range (fun c : S => fun u => Q u c.1)) := by
      congr 1; ext v; simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists]
      exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩
    rw [heq, finrank_span_eq_card hlin, Fintype.card_coe]
  -- Step 1: Verify cumulative rank formula for `f`!
  have hcum_f : ∀ (r : Fin (hnE.p + 1)) (s : Fin (hnF.p + 1)),
      ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < r.1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), f i j =
      Module.finrank K (hnE.sub r) -
        Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub s)) := by
    intro r s
    have hdimE : Module.finrank K (hnE.sub r) =
        (Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1)).card := by
      have hsp : hnE.sub r = Submodule.span K {v | ∃ c ∈ Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1), v = fun u => Q_src u c} := by
        rw [hE_src r]; congr 1; ext v; simp
      rw [hsp, hspan_card Q_src hQsrc]
    have hdimRect : Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub s)) =
        (Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1 ∧ (jtgt0 c).1 < s.1 + 1)).card := by
      have hsp : (hnE.sub r ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub s)) =
          Submodule.span K {v | ∃ c ∈ Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1 ∧ (jtgt0 c).1 < s.1 + 1), v = fun u => Q_src u c} := by
        rw [hrect_src r s]; congr 1; ext v; simp [and_assoc]
      rw [hsp, hspan_card Q_src hQsrc]
    rw [hdimE, hdimRect]
    -- The LHS counts `h : Fin rk` with `(isrc (cEmb h)).1 < r.1 ∧ s.1 ≤ (jtgt (dEmb h)).1`,
    -- which bijects via `cEmb` onto `{c : Fin D | (isrc c).1 < r.1 ∧ s.1 + 1 ≤ (jtgt0 c).1}`!
    let Aset := Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1)
    let Bset := Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1 ∧ (jtgt0 c).1 < s.1 + 1)
    let Cset := Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1 ∧ s.1 + 1 ≤ (jtgt0 c).1)
    have hBsub : Bset ⊆ Aset := fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2.1⟩
    have hCeq : Aset \ Bset = Cset := by
      ext c; simp only [Aset, Bset, Cset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdiff_eq : Aset.card - Bset.card = Cset.card := by
      rw [← hCeq, Finset.card_sdiff_of_subset hBsub]
    rw [hdiff_eq]
    -- Count `Cset` via the fiberwise sum over `(i, j)`!
    let Hset := Finset.univ.filter (fun h : Fin rk => (isrc (cEmb h)).1 < r.1 ∧ s.1 ≤ (jtgt (dEmb h)).1)
    have hbij : Hset.image cEmb = Cset := by
      ext c; simp only [Hset, Cset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, ⟨hi, hj⟩, rfl⟩
        have hm := hpiv_match h; exact ⟨hi, by omega⟩
      · rintro ⟨hi, hj0⟩
        obtain ⟨h, rfl⟩ := (hcEmb_iff c).mpr (by omega)
        have hm := hpiv_match h; exact ⟨h, ⟨hi, by omega⟩, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ cEmb.injective]
    -- Decompose `Hset.card` over `(i, j)`!
    have hcard_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < r.1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), f i j = Hset.card := by
      simp_rw [f, Finset.card_eq_sum_ones, Finset.sum_filter]
      have hswap2 : ∑ i : Fin hnE.p, (if i.1 < r.1 then ∑ j : Fin hnF.p, (if s.1 ≤ j.1 then
          ∑ h : Fin rk, (if isrc (cEmb h) = i ∧ jtgt (dEmb h) = j then 1 else 0) else 0) else 0) =
          ∑ h : Fin rk, ∑ i : Fin hnE.p, ∑ j : Fin hnF.p,
            if i.1 < r.1 ∧ s.1 ≤ j.1 ∧ isrc (cEmb h) = i ∧ jtgt (dEmb h) = j then 1 else 0 := by
        -- Clean direct double-sum rewrite!
        have h1 : ∀ i : Fin hnE.p,
            (if i.1 < r.1 then ∑ j : Fin hnF.p, (if s.1 ≤ j.1 then
              ∑ h : Fin rk, (if isrc (cEmb h) = i ∧ jtgt (dEmb h) = j then 1 else 0) else 0) else 0) =
            ∑ h : Fin rk, ∑ j : Fin hnF.p,
              if i.1 < r.1 ∧ s.1 ≤ j.1 ∧ isrc (cEmb h) = i ∧ jtgt (dEmb h) = j then 1 else 0 := fun i => by
          by_cases hi : i.1 < r.1
          · rw [if_pos hi]
            have hpush : ∀ j : Fin hnF.p,
                (if s.1 ≤ j.1 then ∑ h : Fin rk, (if isrc (cEmb h) = i ∧ jtgt (dEmb h) = j then 1 else 0) else 0) =
                ∑ h : Fin rk, if i.1 < r.1 ∧ s.1 ≤ j.1 ∧ isrc (cEmb h) = i ∧ jtgt (dEmb h) = j then 1 else 0 := fun j => by
              by_cases hj : s.1 ≤ j.1 <;> simp [hi, hj]
            simp_rw [hpush]; exact Finset.sum_comm
          · rw [if_neg hi]; symm
            exact Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun j _ => by simp [hi]
        simp_rw [h1]; exact Finset.sum_comm
      rw [hswap2]
      dsimp only [Hset]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_eq_single (isrc (cEmb h))]
      · rw [Finset.sum_eq_single (jtgt (dEmb h))]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    exact hcard_sum
  -- Step 2: Source semistability ⇒ `0 ≤ ∑ h : Fin rk, exp(2 (α_piv h - β_piv h)) * (c_deg h - α_piv h)`!
  have hsrc_err : 0 ≤ ∑ h : Fin rk, Real.exp (2 * (α_piv h - β_piv h)) * (c_deg h - α_piv h) := by
    -- Partition `h : Fin rk` by `i = isrc (cEmb h)`!
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun h : Fin rk => isrc (cEmb h)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_nonneg fun i _ => ?_
    -- Inside fixed source layer `i`, let `a_i := hnE.slope_val i` and `k_lo := finrank (hnE.sub i.castSucc)`,
    -- `k_hi := finrank (hnE.sub i.succ)`. All `c` with `isrc c = i` occupy `[k_lo, k_hi)`!
    have hlayer_range : ∀ c : Fin D, isrc c = i ↔
        Module.finrank K (hnE.sub i.castSucc) ≤ c.1 ∧ c.1 < Module.finrank K (hnE.sub i.succ) := by
      have hcard_lt : ∀ r : Fin (hnE.p + 1), (Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1)).card =
          Module.finrank K (hnE.sub r) := fun r => by
        have hsp : hnE.sub r = Submodule.span K {v | ∃ c ∈ Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1), v = fun u => Q_src u c} := by
          rw [hE_src r]; congr 1; ext v; simp
        rw [hsp, hspan_card Q_src hQsrc]
      have hiff_lt : ∀ (r : Fin (hnE.p + 1)) (c : Fin D), (isrc c).1 < r.1 ↔ c.1 < Module.finrank K (hnE.sub r) := fun r c => by
        -- Because `isrc` is monotone, `{c | (isrc c).1 < r.1}` is a downward-closed interval `[0, M)`!
        let S := Finset.univ.filter (fun x : Fin D => (isrc x).1 < r.1)
        have hdown : ∀ x y : Fin D, y ∈ S → x ≤ y → x ∈ S := fun x y hy hxy =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_of_le_of_lt (hisrc_mono hxy) (Finset.mem_filter.mp hy).2⟩
        have hSeq : S = Finset.univ.filter (fun x : Fin D => x.1 < S.card) := by
          -- Every downward-closed subset `S ⊆ Fin D` equals `{x | x.1 < S.card}`!
          by_contra hne
          have hnot_sub : ¬ S ⊆ Finset.univ.filter (fun x : Fin D => x.1 < S.card) := fun hsub => by
            have hle : (Finset.univ.filter (fun x : Fin D => x.1 < S.card)).card ≤ S.card := by
              have hSc : S.card ≤ D := by simpa using Finset.card_le_univ S
              have heq : Finset.univ.filter (fun x : Fin D => x.1 < S.card) =
                  Finset.image (Fin.castLEEmb hSc) Finset.univ := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun h => ⟨⟨x.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
              rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hSc).injective, Finset.card_univ, Fintype.card_fin]
            exact hne (Finset.eq_of_subset_of_card_le hsub hle)
          rw [Finset.subset_iff] at hnot_sub; push Not at hnot_sub
          obtain ⟨y, hyS, hy_ge⟩ := hnot_sub
          have hy_ge' : S.card ≤ y.1 := by simpa using hy_ge
          have hsub_le : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) ⊆ S := fun x hx =>
            hdown x y hyS (Finset.mem_filter.mp hx).2
          have hcard_le := Finset.card_le_card hsub_le
          have hcard_y : (Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1)).card = y.1 + 1 := by
            have hy1 : y.1 + 1 ≤ D := y.2
            have heq : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) =
                Finset.image (Fin.castLEEmb hy1) Finset.univ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun h => ⟨⟨x.1, by omega⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact Nat.le_of_lt_succ a.2⟩
            rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hy1).injective, Finset.card_univ, Fintype.card_fin]
          omega
        rw [← hcard_lt r]
        have hmem := Finset.ext_iff.mp hSeq c
        simpa [S] using hmem
      intro c
      have h1 := hiff_lt i.castSucc c
      have h2 := hiff_lt i.succ c
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      constructor
      · intro heq; rw [heq] at h1 h2; omega
      · intro ⟨hlo, hhi⟩; exact Fin.ext (by omega)
    -- Also `hnE.sub r = U_E (finrank (hnE.sub r)) _`!
    have hE_eq_U : ∀ r : Fin (hnE.p + 1), hnE.sub r =
        U_E (Module.finrank K (hnE.sub r)) (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnE.sub r)) := fun r => by
      have hcard_lt : (Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1)).card = Module.finrank K (hnE.sub r) := by
        have hsp : hnE.sub r = Submodule.span K {v | ∃ c ∈ Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1), v = fun u => Q_src u c} := by
          rw [hE_src r]; congr 1; ext v; simp
        rw [hsp, hspan_card Q_src hQsrc]
      have hiff : ∀ c : Fin D, (isrc c).1 < r.1 ↔ c.1 < Module.finrank K (hnE.sub r) := fun c => by
        -- Same downward-closed characterization!
        have hle_tot : Module.finrank K (hnE.sub r) ≤ D := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnE.sub r)
        have hdown : ∀ x y : Fin D, (isrc y).1 < r.1 → x ≤ y → (isrc x).1 < r.1 := fun x y hy hxy =>
          lt_of_le_of_lt (hisrc_mono hxy) hy
        by_contra hne
        let S := Finset.univ.filter (fun x : Fin D => (isrc x).1 < r.1)
        have hSeq : S = Finset.univ.filter (fun x : Fin D => x.1 < S.card) := by
          by_contra hneS
          have hnot_sub : ¬ S ⊆ Finset.univ.filter (fun x : Fin D => x.1 < S.card) := fun hsub => by
            have hle : (Finset.univ.filter (fun x : Fin D => x.1 < S.card)).card ≤ S.card := by
              have hSc : S.card ≤ D := by simpa using Finset.card_le_univ S
              have heq : Finset.univ.filter (fun x : Fin D => x.1 < S.card) =
                  Finset.image (Fin.castLEEmb hSc) Finset.univ := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun h => ⟨⟨x.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
              rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hSc).injective, Finset.card_univ, Fintype.card_fin]
            exact hneS (Finset.eq_of_subset_of_card_le hsub hle)
          rw [Finset.subset_iff] at hnot_sub; push Not at hnot_sub
          obtain ⟨y, hyS, hy_ge⟩ := hnot_sub
          have hy_ge' : S.card ≤ y.1 := by simpa using hy_ge
          have hsub_le : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) ⊆ S := fun x hx =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hdown x y (Finset.mem_filter.mp hyS).2 (Finset.mem_filter.mp hx).2⟩
          have hcard_le := Finset.card_le_card hsub_le
          have hcard_y : (Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1)).card = y.1 + 1 := by
            have hy1 : y.1 + 1 ≤ D := y.2
            have heq : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) =
                Finset.image (Fin.castLEEmb hy1) Finset.univ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun h => ⟨⟨x.1, by omega⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact Nat.le_of_lt_succ a.2⟩
            rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hy1).injective, Finset.card_univ, Fintype.card_fin]
          omega
        have hmem := Finset.ext_iff.mp hSeq c
        rw [hcard_lt] at hmem; exact hne (by simpa [S] using hmem)
      conv_lhs => rw [hE_src r]
      conv_rhs => dsimp only [U_E]; rw [(hpref_props Q_src hQsrc _ _).1]
      congr 1; ext v; simp [hiff]
    -- Now partition the fiber `{h | isrc (cEmb h) = i}` by `c = cEmb h`: they form a terminal segment `[m_0, k_hi)`
    -- inside `[k_lo, k_hi)`, with NONDECREASING positive weights `w_c = exp(2 (hnE.slope_val i - hnF.slope_val (jtgt (dEmb h))))`!
    let k_lo := Module.finrank K (hnE.sub i.castSucc)
    let k_hi := Module.finrank K (hnE.sub i.succ)
    have hk_hi_le : k_hi ≤ D := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnE.sub i.succ)
    have hk_lo_lt : k_lo < k_hi := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (Fin.castSucc_lt_succ (i := i)))
    let fibI := Finset.univ.filter (fun h : Fin rk => isrc (cEmb h) = i)
    by_cases hfib_emp : fibI = ∅
    · change 0 ≤ ∑ h ∈ fibI, _; rw [hfib_emp, Finset.sum_empty]
    · -- Let `c0` be the minimal `cEmb h` in `fibI`; every `c ∈ [c0, k_hi)` has `0 < jtgt0 c` (by `hjtgt0_mono`)!
      have hfib_ne : fibI.Nonempty := Finset.nonempty_iff_ne_empty.mpr hfib_emp
      obtain ⟨h0, hh0_mem, hh0_min⟩ := fibI.exists_min_image cEmb hfib_ne
      let m0 : ℕ := (cEmb h0).1
      have hm0_ge : k_lo ≤ m0 := ((hlayer_range (cEmb h0)).mp (Finset.mem_filter.mp hh0_mem).2).1
      have hm0_lt : m0 < k_hi := ((hlayer_range (cEmb h0)).mp (Finset.mem_filter.mp hh0_mem).2).2
      -- Every `c : Fin D` with `m0 ≤ c.1 ∧ c.1 < k_hi` lies in `fibI.image cEmb`!
      have hterm_img : fibI.image cEmb = Finset.univ.filter (fun c : Fin D => m0 ≤ c.1 ∧ c.1 < k_hi) := by
        ext c; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, fibI]
        constructor
        · rintro ⟨h, hi, rfl⟩
          exact ⟨hh0_min h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩), ((hlayer_range _).mp hi).2⟩
        · rintro ⟨hge, hlt⟩
          have hic : isrc c = i := (hlayer_range c).mpr ⟨le_trans hm0_ge hge, hlt⟩
          have hpos : 0 < (jtgt0 c).1 := by
            have h0pos := (hpiv_match h0).1
            have hmono := hjtgt0_mono (cEmb h0) c ((Finset.mem_filter.mp hh0_mem).2.trans hic.symm) hge
            exact lt_of_lt_of_le h0pos hmono
          obtain ⟨h, rfl⟩ := (hcEmb_iff c).mpr hpos
          exact ⟨h, hic, rfl⟩
      -- Rewrite the fiber sum as a sum over `c ∈ [m0, k_hi)` of `W c * (δ_E c - a_i)` with `W` nondecreasing!
      let δE : Fin D → ℝ := fun c =>
        (deg P.metricE (U_E (c.1 + 1) (Nat.succ_le_of_lt c.2)) - deg P.metricE (U_E c.1 c.2.le)) - hnE.slope_val i
      -- For every `m ∈ [m0, k_hi]`, the terminal sum `∑_{m ≤ c < k_hi} δE c = (deg E (hnE.sub i.succ) - deg E (U_E m)) - a_i * (k_hi - m) ≥ 0`!
      have htail_ge0 : ∀ (m : ℕ) (hm_lo : k_lo ≤ m) (hm_hi : m ≤ k_hi),
          0 ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin D => m ≤ c.1 ∧ c.1 < k_hi), δE c := by
        intro m hm_lo hm_hi
        have htele : ∑ c ∈ Finset.univ.filter (fun c : Fin D => m ≤ c.1 ∧ c.1 < k_hi), δE c =
            (deg P.metricE (U_E k_hi hk_hi_le) - deg P.metricE (U_E m (hm_hi.trans hk_hi_le))) -
              hnE.slope_val i * ((k_hi : ℝ) - (m : ℝ)) := by
          have hind : ∀ d : ℕ, ∀ (m' : ℕ) (hm' : m' + d = k_hi),
              ∑ c ∈ Finset.univ.filter (fun c : Fin D => m' ≤ c.1 ∧ c.1 < k_hi), δE c =
                (deg P.metricE (U_E k_hi hk_hi_le) - deg P.metricE (U_E m' (by omega))) -
                  hnE.slope_val i * ((k_hi : ℝ) - (m' : ℝ)) := by
            intro d; induction d with
            | zero =>
              intro m' hm'
              have hm'eq : m' = k_hi := by omega
              subst hm'eq
              have hemp : Finset.univ.filter (fun c : Fin D => k_hi ≤ c.1 ∧ c.1 < k_hi) = ∅ := by
                ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
              rw [hemp, Finset.sum_empty]; ring
            | succ d' ih =>
              intro m' hm'
              let c0 : Fin D := ⟨m', by omega⟩
              have hfilt : Finset.univ.filter (fun c : Fin D => m' ≤ c.1 ∧ c.1 < k_hi) =
                  insert c0 (Finset.univ.filter (fun c : Fin D => m' + 1 ≤ c.1 ∧ c.1 < k_hi)) := by
                ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c0]; omega
              have hnot : c0 ∉ Finset.univ.filter (fun c : Fin D => m' + 1 ≤ c.1 ∧ c.1 < k_hi) := by simp [c0]
              rw [hfilt, Finset.sum_insert hnot, ih (m' + 1) (by omega)]
              dsimp only [δE, c0]; push_cast; ring
          exact hind (k_hi - m) m (by omega)
        rw [htele, ← hE_eq_U i.succ]
        have hlo_sub : hnE.sub i.castSucc ≤ U_E m (hm_hi.trans hk_hi_le) := by
          rw [hE_eq_U i.castSucc]; dsimp only [U_E]
          rw [(hpref_props Q_src hQsrc _ _).1, (hpref_props Q_src hQsrc _ _).1]
          exact Submodule.span_mono fun v ⟨c, hc, hv⟩ => ⟨c, lt_of_lt_of_le hc hm_lo, hv⟩
        have hhi_sub : U_E m (hm_hi.trans hk_hi_le) ≤ hnE.sub i.succ := by
          rw [hE_eq_U i.succ]; dsimp only [U_E]
          rw [(hpref_props Q_src hQsrc _ _).1, (hpref_props Q_src hQsrc _ _).1]
          exact Submodule.span_mono fun v ⟨c, hc, hv⟩ => ⟨c, lt_of_lt_of_le hc hm_hi, hv⟩
        have hsemi := hnE.layer_semistable i (U_E m (hm_hi.trans hk_hi_le)) hlo_sub hhi_sub
        rw [(hpref_props Q_src hQsrc m (hm_hi.trans hk_hi_le)).2] at hsemi
        dsimp only [k_hi] at hsemi ⊢
        linarith
      -- Define nondecreasing positive weights `W_c` on `c ∈ [m0, k_hi)`!
      let W : ℕ → ℝ := fun idx =>
        if h : idx < D then
          let c : Fin D := ⟨idx, h⟩
          if hpos : 0 < (jtgt0 c).1 then
            Real.exp (2 * (hnE.slope_val i - hnF.slope_val ⟨(jtgt0 c).1 - 1, by have := (jtgt0 c).2; omega⟩))
          else 0
        else 0
      have hW_pos : ∀ m : ℕ, m0 ≤ m → m < k_hi → 0 < W m := fun m hm1 hm2 => by
        have hmD : m < D := lt_of_lt_of_le hm2 hk_hi_le
        have hmem : (⟨m, hmD⟩ : Fin D) ∈ fibI.image cEmb := by rw [hterm_img]; simp [hm1, hm2]
        obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hmem
        have hpos : 0 < (jtgt0 ⟨m, hmD⟩).1 := hh ▸ (hpiv_match h).1
        dsimp only [W]; rw [dif_pos hmD, dif_pos hpos]; exact Real.exp_pos _
      have hW_mono : ∀ m1 m2 : ℕ, m0 ≤ m1 → m1 ≤ m2 → m2 < k_hi → W m1 ≤ W m2 := fun m1 m2 hm0 h12 hm2 => by
        have h1D : m1 < D := by omega
        have h2D : m2 < D := by omega
        have hc1 : isrc ⟨m1, h1D⟩ = i := (hlayer_range _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
        have hc2 : isrc ⟨m2, h2D⟩ = i := (hlayer_range _).mpr ⟨by dsimp only; omega, hm2⟩
        have hpos1 : 0 < (jtgt0 ⟨m1, h1D⟩).1 := by
          have hmem : (⟨m1, h1D⟩ : Fin D) ∈ fibI.image cEmb := by rw [hterm_img]; simp [hm0, show m1 < k_hi by omega]
          obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hmem; exact hh ▸ (hpiv_match h).1
        have hpos2 : 0 < (jtgt0 ⟨m2, h2D⟩).1 := by
          have hmem : (⟨m2, h2D⟩ : Fin D) ∈ fibI.image cEmb := by rw [hterm_img]; simp [show m0 ≤ m2 by omega, hm2]
          obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hmem; exact hh ▸ (hpiv_match h).1
        have hj_le : jtgt0 ⟨m1, h1D⟩ ≤ jtgt0 ⟨m2, h2D⟩ := hjtgt0_mono _ _ (hc1.trans hc2.symm) h12
        dsimp only [W]; rw [dif_pos h1D, dif_pos hpos1, dif_pos h2D, dif_pos hpos2]
        refine Real.exp_le_exp.mpr ?_
        have hjj : (⟨(jtgt0 ⟨m1, h1D⟩).1 - 1, by have := (jtgt0 ⟨m1, h1D⟩).2; omega⟩ : Fin hnF.p) ≤
            ⟨(jtgt0 ⟨m2, h2D⟩).1 - 1, by have := (jtgt0 ⟨m2, h2D⟩).2; omega⟩ := by
          show (jtgt0 ⟨m1, h1D⟩).1 - 1 ≤ (jtgt0 ⟨m2, h2D⟩).1 - 1; omega
        rcases eq_or_lt_of_le hjj with heq | hlt
        · rw [heq]
        · linarith [hnF.slope_antitone _ _ hlt]
      -- Rewrite the fiber sum as `∑ c ∈ [m0, k_hi), W c.1 * δE c` and sum by parts with terminal sums!
      have hfib_rew : ∑ h ∈ fibI, Real.exp (2 * (α_piv h - β_piv h)) * (c_deg h - α_piv h) =
          ∑ c ∈ Finset.univ.filter (fun c : Fin D => m0 ≤ c.1 ∧ c.1 < k_hi), W c.1 * δE c := by
        rw [← hterm_img, Finset.sum_image (fun _ _ _ _ h => cEmb.injective h)]
        refine Finset.sum_congr rfl fun h hh => ?_
        have hi : isrc (cEmb h) = i := (Finset.mem_filter.mp hh).2
        have hpm := hpiv_match h
        have hjeq : (⟨(jtgt0 (cEmb h)).1 - 1, by have := (jtgt0 (cEmb h)).2; omega⟩ : Fin hnF.p) = jtgt (dEmb h) :=
          Fin.ext (by dsimp; omega)
        dsimp only [W, α_piv, β_piv, δE, c_deg]
        rw [dif_pos (cEmb h).2]
        simp only [Fin.eta]
        rw [dif_pos hpm.1]
        simp only [hi, ← hjeq]
      rw [hfib_rew]
      -- Summation by parts for nondecreasing `W` and nonnegative terminal sums!
      have hsbp_tail : ∀ d : ℕ, ∀ m : ℕ, m + d = k_hi → m0 ≤ m → 1 ≤ d →
          0 ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin D => m ≤ c.1 ∧ c.1 < k_hi), W c.1 * δE c := by
        intro d
        -- Prove exact identity `∑_{m ≤ c < k_hi} W c * δE c = W m * Tail(m) + ∑_{m < r < k_hi} (W r - W (r-1)) * Tail(r)`!
        have hid : ∀ n : ℕ, ∀ m : ℕ, m + (n + 1) = k_hi →
            ∑ c ∈ Finset.univ.filter (fun c : Fin D => m ≤ c.1 ∧ c.1 < k_hi), W c.1 * δE c =
              W m * (∑ c ∈ Finset.univ.filter (fun c : Fin D => m ≤ c.1 ∧ c.1 < k_hi), δE c) +
              ∑ t ∈ Finset.range n,
                (W (m + t + 1) - W (m + t)) *
                  (∑ c ∈ Finset.univ.filter (fun c : Fin D => m + t + 1 ≤ c.1 ∧ c.1 < k_hi), δE c) := by
          intro n
          induction n with
          | zero =>
            intro m hm
            have hfilt : Finset.univ.filter (fun c : Fin D => m ≤ c.1 ∧ c.1 < k_hi) = {⟨m, by omega⟩} := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
            simp [hfilt]
          | succ n' ih =>
            intro m hm
            let c0 : Fin D := ⟨m, by omega⟩
            have hfilt : Finset.univ.filter (fun c : Fin D => m ≤ c.1 ∧ c.1 < k_hi) =
                insert c0 (Finset.univ.filter (fun c : Fin D => m + 1 ≤ c.1 ∧ c.1 < k_hi)) := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c0]; omega
            have hnot : c0 ∉ Finset.univ.filter (fun c : Fin D => m + 1 ≤ c.1 ∧ c.1 < k_hi) := by simp [c0]
            rw [hfilt, Finset.sum_insert hnot, Finset.sum_insert hnot, ih (m + 1) (by omega), Finset.sum_range_succ']
            have hshift : ∑ t ∈ Finset.range n',
                (W (m + (t + 1) + 1) - W (m + (t + 1))) *
                  (∑ c ∈ Finset.univ.filter (fun c : Fin D => m + (t + 1) + 1 ≤ c.1 ∧ c.1 < k_hi), δE c) =
                ∑ t ∈ Finset.range n',
                  (W (m + 1 + t + 1) - W (m + 1 + t)) *
                    (∑ c ∈ Finset.univ.filter (fun c : Fin D => m + 1 + t + 1 ≤ c.1 ∧ c.1 < k_hi), δE c) :=
              Finset.sum_congr rfl fun t _ => by
                have h1 : m + (t + 1) + 1 = m + 1 + t + 1 := by omega
                have h2 : m + (t + 1) = m + 1 + t := by omega
                rw [h1, h2]
            rw [hshift]; simp only [add_zero, c0]; ring
        intro m hm hm0 hd1
        have hid' := hid (d - 1) m (by omega)
        rw [hid']
        refine add_nonneg (mul_nonneg (hW_pos m hm0 (by omega)).le (htail_ge0 m (by omega) (by omega))) ?_
        refine Finset.sum_nonneg fun t ht => ?_
        have ht_lt : t < d - 1 := Finset.mem_range.mp ht
        exact mul_nonneg (sub_nonneg.mpr (hW_mono (m + t) (m + t + 1) (by omega) (by omega) (by omega)))
          (htail_ge0 (m + t + 1) (by omega) (by omega))
      exact hsbp_tail (k_hi - m0) m0 (by omega) le_rfl (by omega)
  -- Step 3: Target semistability ⇒ `0 ≤ ∑ h : Fin rk, exp(2 (α_piv h - β_piv h)) * (β_piv h - d_deg h)`!
  have htgt_err : 0 ≤ ∑ h : Fin rk, Real.exp (2 * (α_piv h - β_piv h)) * (β_piv h - d_deg h) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun h : Fin rk => jtgt (dEmb h)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_nonneg fun j _ => ?_
    have hlayer_range : ∀ d : Fin D, jtgt d = j ↔
        Module.finrank K (hnF.sub j.castSucc) ≤ d.1 ∧ d.1 < Module.finrank K (hnF.sub j.succ) := by
      have hcard_lt : ∀ s : Fin (hnF.p + 1), (Finset.univ.filter (fun d : Fin D => (jtgt d).1 < s.1)).card =
          Module.finrank K (hnF.sub s) := fun s => by
        have hsp : hnF.sub s = Submodule.span K {v | ∃ d ∈ Finset.univ.filter (fun d : Fin D => (jtgt d).1 < s.1), v = fun u => Q_tgt u d} := by
          rw [hF_tgt s]; congr 1; ext v; simp
        rw [hsp, hspan_card Q_tgt hQtgt]
      have hiff_lt : ∀ (s : Fin (hnF.p + 1)) (d : Fin D), (jtgt d).1 < s.1 ↔ d.1 < Module.finrank K (hnF.sub s) := fun s d => by
        let S := Finset.univ.filter (fun x : Fin D => (jtgt x).1 < s.1)
        have hdown : ∀ x y : Fin D, y ∈ S → x ≤ y → x ∈ S := fun x y hy hxy =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_of_le_of_lt (hjtgt_mono hxy) (Finset.mem_filter.mp hy).2⟩
        have hSeq : S = Finset.univ.filter (fun x : Fin D => x.1 < S.card) := by
          by_contra hne
          have hnot_sub : ¬ S ⊆ Finset.univ.filter (fun x : Fin D => x.1 < S.card) := fun hsub => by
            have hle : (Finset.univ.filter (fun x : Fin D => x.1 < S.card)).card ≤ S.card := by
              have hSc : S.card ≤ D := by simpa using Finset.card_le_univ S
              have heq : Finset.univ.filter (fun x : Fin D => x.1 < S.card) =
                  Finset.image (Fin.castLEEmb hSc) Finset.univ := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun h => ⟨⟨x.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
              rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hSc).injective, Finset.card_univ, Fintype.card_fin]
            exact hne (Finset.eq_of_subset_of_card_le hsub hle)
          rw [Finset.subset_iff] at hnot_sub; push Not at hnot_sub
          obtain ⟨y, hyS, hy_ge⟩ := hnot_sub
          have hy_ge' : S.card ≤ y.1 := by simpa using hy_ge
          have hsub_le : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) ⊆ S := fun x hx =>
            hdown x y hyS (Finset.mem_filter.mp hx).2
          have hcard_le := Finset.card_le_card hsub_le
          have hcard_y : (Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1)).card = y.1 + 1 := by
            have hy1 : y.1 + 1 ≤ D := y.2
            have heq : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) =
                Finset.image (Fin.castLEEmb hy1) Finset.univ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun h => ⟨⟨x.1, by omega⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact Nat.le_of_lt_succ a.2⟩
            rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hy1).injective, Finset.card_univ, Fintype.card_fin]
          omega
        rw [← hcard_lt s]; have hmem := Finset.ext_iff.mp hSeq d; simpa [S] using hmem
      intro d
      have h1 := hiff_lt j.castSucc d; have h2 := hiff_lt j.succ d
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      constructor
      · intro heq; rw [heq] at h1 h2; omega
      · intro ⟨hlo, hhi⟩; exact Fin.ext (by omega)
    have hF_eq_U : ∀ s : Fin (hnF.p + 1), hnF.sub s =
        U_F (Module.finrank K (hnF.sub s)) (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnF.sub s)) := fun s => by
      have hcard_lt : (Finset.univ.filter (fun d : Fin D => (jtgt d).1 < s.1)).card = Module.finrank K (hnF.sub s) := by
        have hsp : hnF.sub s = Submodule.span K {v | ∃ d ∈ Finset.univ.filter (fun d : Fin D => (jtgt d).1 < s.1), v = fun u => Q_tgt u d} := by
          rw [hF_tgt s]; congr 1; ext v; simp
        rw [hsp, hspan_card Q_tgt hQtgt]
      have hiff : ∀ d : Fin D, (jtgt d).1 < s.1 ↔ d.1 < Module.finrank K (hnF.sub s) := fun d => by
        let S := Finset.univ.filter (fun x : Fin D => (jtgt x).1 < s.1)
        have hdown : ∀ x y : Fin D, y ∈ S → x ≤ y → x ∈ S := fun x y hy hxy =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_of_le_of_lt (hjtgt_mono hxy) (Finset.mem_filter.mp hy).2⟩
        have hSeq : S = Finset.univ.filter (fun x : Fin D => x.1 < S.card) := by
          by_contra hne
          have hnot_sub : ¬ S ⊆ Finset.univ.filter (fun x : Fin D => x.1 < S.card) := fun hsub => by
            have hle : (Finset.univ.filter (fun x : Fin D => x.1 < S.card)).card ≤ S.card := by
              have hSc : S.card ≤ D := by simpa using Finset.card_le_univ S
              have heq : Finset.univ.filter (fun x : Fin D => x.1 < S.card) =
                  Finset.image (Fin.castLEEmb hSc) Finset.univ := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun h => ⟨⟨x.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
              rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hSc).injective, Finset.card_univ, Fintype.card_fin]
            exact hne (Finset.eq_of_subset_of_card_le hsub hle)
          rw [Finset.subset_iff] at hnot_sub; push Not at hnot_sub
          obtain ⟨y, hyS, hy_ge⟩ := hnot_sub
          have hy_ge' : S.card ≤ y.1 := by simpa using hy_ge
          have hsub_le : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) ⊆ S := fun x hx =>
            hdown x y hyS (Finset.mem_filter.mp hx).2
          have hcard_le := Finset.card_le_card hsub_le
          have hcard_y : (Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1)).card = y.1 + 1 := by
            have hy1 : y.1 + 1 ≤ D := y.2
            have heq : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) =
                Finset.image (Fin.castLEEmb hy1) Finset.univ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun h => ⟨⟨x.1, by omega⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact Nat.le_of_lt_succ a.2⟩
            rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hy1).injective, Finset.card_univ, Fintype.card_fin]
          omega
        rw [← hcard_lt]; have hmem := Finset.ext_iff.mp hSeq d; simpa [S] using hmem
      conv_lhs => rw [hF_tgt s]
      conv_rhs => dsimp only [U_F]; rw [(hpref_props Q_tgt hQtgt _ _).1]
      congr 1; ext v; simp [hiff]
    let k_lo := Module.finrank K (hnF.sub j.castSucc)
    let k_hi := Module.finrank K (hnF.sub j.succ)
    have hk_hi_le : k_hi ≤ D := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnF.sub j.succ)
    have hk_lo_lt : k_lo < k_hi := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (Fin.castSucc_lt_succ (i := j)))
    let fibJ := Finset.univ.filter (fun h : Fin rk => jtgt (dEmb h) = j)
    by_cases hfib_emp : fibJ = ∅
    · change 0 ≤ ∑ h ∈ fibJ, _; rw [hfib_emp, Finset.sum_empty]
    · have hfib_ne : fibJ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hfib_emp
      obtain ⟨h0, hh0_mem, hh0_max⟩ := fibJ.exists_max_image dEmb hfib_ne
      let m1 : ℕ := (dEmb h0).1 + 1
      have hm1_gt : k_lo < m1 := by
        have := ((hlayer_range (dEmb h0)).mp (Finset.mem_filter.mp hh0_mem).2).1; omega
      have hm1_le : m1 ≤ k_hi := ((hlayer_range (dEmb h0)).mp (Finset.mem_filter.mp hh0_mem).2).2
      -- `fibJ.image dEmb` is the INITIAL segment `[k_lo, m1)` of layer `j`!
      have hinit_img : fibJ.image dEmb = Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < m1) := by
        ext d; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, fibJ]
        constructor
        · rintro ⟨h, hj, rfl⟩
          have hle := hh0_max h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
          exact ⟨((hlayer_range _).mp hj).1, Nat.lt_succ_of_le hle⟩
        · rintro ⟨hge, hlt⟩
          have hjd : jtgt d = j := (hlayer_range d).mpr ⟨hge, lt_of_lt_of_le hlt hm1_le⟩
          have hit_lt : (itgt d).1 < hnE.p := by
            have h0lt := (hdEmb_iff (dEmb h0)).mp ⟨h0, rfl⟩
            have hmono := hitgt_mono d (dEmb h0) (hjd.trans (Finset.mem_filter.mp hh0_mem).2.symm) (Nat.le_of_lt_succ hlt)
            exact lt_of_le_of_lt hmono h0lt
          obtain ⟨h, rfl⟩ := (hdEmb_iff d).mpr hit_lt
          exact ⟨h, hjd, rfl⟩
      let δF : Fin D → ℝ := fun d =>
        hnF.slope_val j - (deg P.metricF (U_F (d.1 + 1) (Nat.succ_le_of_lt d.2)) - deg P.metricF (U_F d.1 d.2.le))
      -- Every initial sum `∑_{k_lo ≤ d < m} δF d = b_j * (m - k_lo) - (deg F (U_F m) - deg F (hnF.sub j.castSucc)) ≥ 0`!
      have hinit_ge0 : ∀ (m : ℕ) (hm_lo : k_lo ≤ m) (hm_hi : m ≤ k_hi),
          0 ≤ ∑ d ∈ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < m), δF d := by
        intro m hm_lo hm_hi
        have htele : ∑ d ∈ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < m), δF d =
            hnF.slope_val j * ((m : ℝ) - (k_lo : ℝ)) -
              (deg P.metricF (U_F m (hm_hi.trans hk_hi_le)) - deg P.metricF (U_F k_lo (by omega))) := by
          have hind : ∀ n : ℕ, ∀ (m' : ℕ) (hm' : k_lo + n = m') (hm'_hi : m' ≤ k_hi),
              ∑ d ∈ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < m'), δF d =
                hnF.slope_val j * ((m' : ℝ) - (k_lo : ℝ)) -
                  (deg P.metricF (U_F m' (hm'_hi.trans hk_hi_le)) - deg P.metricF (U_F k_lo (by omega))) := by
            intro n; induction n with
            | zero =>
              intro m' hm' _
              have hm'eq : m' = k_lo := by omega
              subst hm'eq
              have hemp : Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo) = ∅ := by
                ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
              rw [hemp, Finset.sum_empty]; ring
            | succ n' ih =>
              intro m' hm' hm'_hi
              let d0 : Fin D := ⟨k_lo + n', by omega⟩
              have hfilt : Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < m') =
                  insert d0 (Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + n')) := by
                ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, d0]; omega
              have hnot : d0 ∉ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + n') := by simp [d0]
              have hm'eq : m' = k_lo + n' + 1 := by omega
              rw [hfilt, Finset.sum_insert hnot, ih (k_lo + n') rfl (by omega)]
              have hUeq : U_F m' (hm'_hi.trans hk_hi_le) = U_F (d0.1 + 1) (Nat.succ_le_of_lt d0.2) := by
                congr 1
              rw [hUeq]; dsimp only [δF, d0]
              have hcast : (m' : ℝ) = ((k_lo + n' : ℕ) : ℝ) + 1 := by exact_mod_cast hm'eq
              rw [hcast]; ring
          exact hind (m - k_lo) m (by omega) hm_hi
        rw [htele, ← hF_eq_U j.castSucc]
        have hlo_sub : hnF.sub j.castSucc ≤ U_F m (hm_hi.trans hk_hi_le) := by
          rw [hF_eq_U j.castSucc]; dsimp only [U_F]
          rw [(hpref_props Q_tgt hQtgt _ _).1, (hpref_props Q_tgt hQtgt _ _).1]
          exact Submodule.span_mono fun v ⟨d, hd, hv⟩ => ⟨d, lt_of_lt_of_le hd hm_lo, hv⟩
        have hhi_sub : U_F m (hm_hi.trans hk_hi_le) ≤ hnF.sub j.succ := by
          rw [hF_eq_U j.succ]; dsimp only [U_F]
          rw [(hpref_props Q_tgt hQtgt _ _).1, (hpref_props Q_tgt hQtgt _ _).1]
          exact Submodule.span_mono fun v ⟨d, hd, hv⟩ => ⟨d, lt_of_lt_of_le hd hm_hi, hv⟩
        have hsemi := hnF.layer_semistable j (U_F m (hm_hi.trans hk_hi_le)) hlo_sub hhi_sub
        rw [(hpref_props Q_tgt hQtgt m (hm_hi.trans hk_hi_le)).2] at hsemi
        have htot_eq : deg P.metricF (hnF.sub j.succ) - deg P.metricF (hnF.sub j.castSucc) =
            hnF.slope_val j * ((k_hi : ℝ) - (k_lo : ℝ)) := by
          have hs := hnF.slope_eq j; unfold quotSlope at hs
          dsimp only [k_hi, k_lo]
          have hpos : (0 : ℝ) < (Module.finrank K (hnF.sub j.succ) : ℝ) - (Module.finrank K (hnF.sub j.castSucc) : ℝ) := by
            have : (Module.finrank K (hnF.sub j.castSucc) : ℝ) < (Module.finrank K (hnF.sub j.succ) : ℝ) := by exact_mod_cast hk_lo_lt
            linarith
          rw [hs]; field_simp [hpos.ne']
        dsimp only [k_hi, k_lo] at hsemi htot_eq ⊢
        linarith
      -- Nonincreasing positive weights `W d = exp(2 (hnE.slope_val (itgt d) - hnF.slope_val j))` on `[k_lo, m1)`!
      let W : ℕ → ℝ := fun idx =>
        if h : idx < D then
          let d : Fin D := ⟨idx, h⟩
          if hit : (itgt d).1 < hnE.p then
            Real.exp (2 * (hnE.slope_val ⟨(itgt d).1, hit⟩ - hnF.slope_val j))
          else 0
        else 0
      have hW_pos : ∀ m : ℕ, k_lo ≤ m → m < m1 → 0 < W m := fun m hm1 hm2 => by
        have hmD : m < D := by omega
        have hmem : (⟨m, hmD⟩ : Fin D) ∈ fibJ.image dEmb := by rw [hinit_img]; simp [hm1, hm2]
        obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hmem
        have hit : (itgt ⟨m, hmD⟩).1 < hnE.p := (hdEmb_iff _).mp ⟨h, hh⟩
        dsimp only [W]; rw [dif_pos hmD, dif_pos hit]; exact Real.exp_pos _
      have hW_anti : ∀ m1' m2' : ℕ, k_lo ≤ m1' → m1' ≤ m2' → m2' < m1 → W m2' ≤ W m1' := fun m1' m2' hlo h12 hhi => by
        have h1D : m1' < D := by omega
        have h2D : m2' < D := by omega
        have hd1 : jtgt ⟨m1', h1D⟩ = j := (hlayer_range _).mpr ⟨hlo, by dsimp only; omega⟩
        have hd2 : jtgt ⟨m2', h2D⟩ = j := (hlayer_range _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
        have hit1 : (itgt ⟨m1', h1D⟩).1 < hnE.p := by
          have hmem : (⟨m1', h1D⟩ : Fin D) ∈ fibJ.image dEmb := by rw [hinit_img]; simp [hlo, show m1' < m1 by omega]
          obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hmem; exact (hdEmb_iff _).mp ⟨h, hh⟩
        have hit2 : (itgt ⟨m2', h2D⟩).1 < hnE.p := by
          have hmem : (⟨m2', h2D⟩ : Fin D) ∈ fibJ.image dEmb := by rw [hinit_img]; simp [show k_lo ≤ m2' by omega, hhi]
          obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hmem; exact (hdEmb_iff _).mp ⟨h, hh⟩
        have hi_le : itgt ⟨m1', h1D⟩ ≤ itgt ⟨m2', h2D⟩ := hitgt_mono _ _ (hd1.trans hd2.symm) h12
        dsimp only [W]; rw [dif_pos h1D, dif_pos hit1, dif_pos h2D, dif_pos hit2]
        refine Real.exp_le_exp.mpr ?_
        have hii : (⟨(itgt ⟨m1', h1D⟩).1, hit1⟩ : Fin hnE.p) ≤ ⟨(itgt ⟨m2', h2D⟩).1, hit2⟩ := hi_le
        rcases eq_or_lt_of_le hii with heq | hlt
        · rw [heq]
        · linarith [hnE.slope_antitone _ _ hlt]
      have hfib_rew : ∑ h ∈ fibJ, Real.exp (2 * (α_piv h - β_piv h)) * (β_piv h - d_deg h) =
          ∑ d ∈ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < m1), W d.1 * δF d := by
        rw [← hinit_img, Finset.sum_image (fun _ _ _ _ h => dEmb.injective h)]
        refine Finset.sum_congr rfl fun h hh => ?_
        have hj : jtgt (dEmb h) = j := (Finset.mem_filter.mp hh).2
        have hit : (itgt (dEmb h)).1 < hnE.p := (hdEmb_iff _).mp ⟨h, rfl⟩
        have hieq : (⟨(itgt (dEmb h)).1, hit⟩ : Fin hnE.p) = isrc (cEmb h) := Fin.ext (hpiv_match h).2.2
        dsimp only [W, α_piv, β_piv, δF, d_deg]
        rw [dif_pos (dEmb h).2]
        simp only [Fin.eta]
        rw [dif_pos hit, hj, hieq]
      rw [hfib_rew]
      -- Summation by parts for nonincreasing `W` and nonnegative initial sums!
      have hid : ∀ n : ℕ, k_lo + n + 1 ≤ D →
          ∑ d ∈ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + n + 1), W d.1 * δF d =
            W (k_lo + n) * (∑ d ∈ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + n + 1), δF d) +
            ∑ t ∈ Finset.range n,
              (W (k_lo + t) - W (k_lo + t + 1)) *
                (∑ d ∈ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + t + 1), δF d) := by
        intro n
        induction n with
        | zero =>
          intro hn
          have hfilt : Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + 0 + 1) = {⟨k_lo, by omega⟩} := by
            ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
          rw [hfilt]; simp
        | succ n' ih =>
          intro hn
          let d0 : Fin D := ⟨k_lo + n' + 1, by omega⟩
          have hfilt : Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + (n' + 1) + 1) =
              insert d0 (Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + n' + 1)) := by
            ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, d0]; omega
          have hnot : d0 ∉ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + n' + 1) := by simp [d0]
          rw [hfilt, Finset.sum_insert hnot, Finset.sum_insert hnot, ih (by omega), Finset.sum_range_succ]
          have hidx : k_lo + (n' + 1) = k_lo + n' + 1 := by omega
          rw [hidx]; simp only [d0]; ring
      have hm1_eq : m1 = k_lo + (m1 - k_lo - 1) + 1 := by omega
      rw [hm1_eq, hid (m1 - k_lo - 1) (by omega)]
      refine add_nonneg (mul_nonneg (hW_pos (k_lo + (m1 - k_lo - 1)) (by omega) (by omega)).le
        (hinit_ge0 (k_lo + (m1 - k_lo - 1) + 1) (by omega) (by omega))) ?_
      refine Finset.sum_nonneg fun t ht => ?_
      have ht_lt : t < m1 - k_lo - 1 := Finset.mem_range.mp ht
      exact mul_nonneg (sub_nonneg.mpr (hW_anti (k_lo + t) (k_lo + t + 1) (by omega) (by omega) (by omega)))
        (hinit_ge0 (k_lo + t + 1) (by omega) (by omega))
  -- Step 4: Combine `hlin`, `hsrc_err`, `htgt_err`, and group `∑ h, exp(...)` by `(i, j)`!
  refine ⟨f, hcum_f, ?_⟩
  have hgroup : ∑ i : Fin hnE.p, ∑ j : Fin hnF.p, (f i j : ℝ) * Real.exp (2 * (hnE.slope_val i - hnF.slope_val j)) =
      ∑ h : Fin rk, Real.exp (2 * (α_piv h - β_piv h)) := by
    rw [← Fintype.sum_prod_type']
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun h : Fin rk => (isrc (cEmb h), jtgt (dEmb h)))
      (t := (Finset.univ : Finset (Fin hnE.p × Fin hnF.p))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
    have hfilt : Finset.univ.filter (fun h : Fin rk => (isrc (cEmb h), jtgt (dEmb h)) = (i, j)) =
        Finset.univ.filter (fun h : Fin rk => isrc (cEmb h) = i ∧ jtgt (dEmb h) = j) := by
      ext h; simp [Prod.ext_iff]
    rw [hfilt]
    have hconst : ∀ h ∈ Finset.univ.filter (fun h : Fin rk => isrc (cEmb h) = i ∧ jtgt (dEmb h) = j),
        Real.exp (2 * (α_piv h - β_piv h)) = Real.exp (2 * (hnE.slope_val i - hnF.slope_val j)) := fun h hh => by
      have ⟨hi, hj⟩ := (Finset.mem_filter.mp hh).2
      simp [α_piv, β_piv, hi, hj]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hexp_split : ∑ h : Fin rk, Real.exp (2 * (α_piv h - β_piv h)) *
        (1 + 2 * (c_deg h - α_piv h) + 2 * (β_piv h - d_deg h)) =
      (∑ h : Fin rk, Real.exp (2 * (α_piv h - β_piv h))) +
      2 * (∑ h : Fin rk, Real.exp (2 * (α_piv h - β_piv h)) * (c_deg h - α_piv h)) +
      2 * (∑ h : Fin rk, Real.exp (2 * (α_piv h - β_piv h)) * (β_piv h - d_deg h)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ => by ring
  linarith

/-- Squared singular values of `B : Matrix (Fin D) (Fin D) ℂ`, sorted in nonincreasing order
(`singValSq B 0 ≥ singValSq B 1 ≥ ... ≥ singValSq B (D - 1) ≥ 0`). -/
noncomputable def singValSq {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) (r : Fin D) : ℝ :=
  let hpsd := Matrix.posSemidef_conjTranspose_mul_self B
  hpsd.isHermitian.eigenvalues (Tuple.sort (fun i => -hpsd.isHermitian.eigenvalues i) r)

lemma singValSq_nonneg {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) (r : Fin D) :
    0 ≤ singValSq B r :=
  (Matrix.posSemidef_conjTranspose_mul_self B).eigenvalues_nonneg _

lemma singValSq_antitone {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) :
    Antitone (singValSq B) := fun a b hab => by
  let hpsd := Matrix.posSemidef_conjTranspose_mul_self B
  have h := Tuple.monotone_sort (fun i => -hpsd.isHermitian.eigenvalues i) hab
  change -hpsd.isHermitian.eigenvalues (Tuple.sort (fun i => -hpsd.isHermitian.eigenvalues i) a) ≤
    -hpsd.isHermitian.eigenvalues (Tuple.sort (fun i => -hpsd.isHermitian.eigenvalues i) b) at h
  unfold singValSq; linarith

lemma sum_singValSq_eq_frobNormSq {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) :
    ∑ r : Fin D, singValSq B r = frobNormSq B := by
  rw [frobNormSq_eq_trace_re]
  let hpsd := Matrix.posSemidef_conjTranspose_mul_self B
  have h1 := congrArg Complex.re hpsd.isHermitian.trace_eq_sum_eigenvalues
  rw [Complex.re_sum] at h1
  simpa [singValSq] using (Fintype.sum_equiv (Tuple.sort (fun i => -hpsd.isHermitian.eigenvalues i)) _ _
    fun _ => rfl).trans h1.symm

/-- Two antitone functions `f, g : Fin D → ℝ` with equal value multisets are equal. -/
lemma antitone_eq_of_multiset_eq {D : ℕ} {f g : Fin D → ℝ}
    (hf : Antitone f) (hg : Antitone g)
    (hm : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    f = g := by
  have hcard : ∀ x : ℝ, (Finset.univ.filter (fun i : Fin D => x ≤ f i)).card =
      (Finset.univ.filter (fun i : Fin D => x ≤ g i)).card := fun x => by
    have h1 : ∀ h : Fin D → ℝ, (Finset.univ.filter (fun i : Fin D => x ≤ h i)).card =
        (Multiset.filter (fun y : ℝ => x ≤ y) (Multiset.map h Finset.univ.val)).card := fun h => by
      rw [Multiset.filter_map, Multiset.card_map]; rfl
    rw [h1 f, h1 g, hm]
  have hle : ∀ (u v : Fin D → ℝ), Antitone u → Antitone v →
      (∀ x : ℝ, (Finset.univ.filter (fun i : Fin D => x ≤ u i)).card =
        (Finset.univ.filter (fun i : Fin D => x ≤ v i)).card) →
      ∀ r : Fin D, u r ≤ v r := by
    intro u v hu hv hc r
    by_contra hlt; push Not at hlt
    have hsub1 : Finset.univ.filter (fun i : Fin D => i.1 ≤ r.1) ⊆
        Finset.univ.filter (fun i : Fin D => u r ≤ u i) := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu (Finset.mem_filter.mp hi).2⟩
    have hsub2 : Finset.univ.filter (fun i : Fin D => u r ≤ v i) ⊆
        Finset.univ.filter (fun i : Fin D => i.1 < r.1) := fun i hi => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge; push Not at hge
      have h1 : v i ≤ v r := hv hge
      have h2 : u r ≤ v i := (Finset.mem_filter.mp hi).2
      linarith
    have hc1 : (Finset.univ.filter (fun i : Fin D => i.1 ≤ r.1)).card = r.1 + 1 := by
      have heq : Finset.univ.filter (fun i : Fin D => i.1 ≤ r.1) =
          Finset.image (Fin.castLEEmb r.2) Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨i.1, by omega⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact Nat.le_of_lt_succ a.2⟩
      rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb r.2).injective, Finset.card_univ, Fintype.card_fin]
    have hc2 : (Finset.univ.filter (fun i : Fin D => i.1 < r.1)).card = r.1 := by
      have heq : Finset.univ.filter (fun i : Fin D => i.1 < r.1) =
          Finset.image (Fin.castLEEmb r.2.le) Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨i.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
      rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb r.2.le).injective, Finset.card_univ, Fintype.card_fin]
    have hle1 := Finset.card_le_card hsub1
    have hle2 := Finset.card_le_card hsub2
    rw [hc1] at hle1; rw [hc2] at hle2; rw [hc (u r)] at hle1; omega
  exact funext fun r => le_antisymm (hle f g hf hg hcard r)
    (hle g f hg hf (fun x => (hcard x).symm) r)

lemma charpoly_hermitian_eq_prod {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ} (hH : H.IsHermitian) :
    H.charpoly = ∏ r : Fin D, (Polynomial.X - Polynomial.C (hH.eigenvalues r : ℂ)) := by
  let U : Matrix (Fin D) (Fin D) ℂ := (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec := spectral_theorem_eq hH
  have hcp : H.charpoly = (Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ))).charpoly := by
    conv_lhs => rw [hspec]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul]
  rw [hcp, Matrix.charpoly_diagonal]

lemma singValSq_eq_of_gram_charpoly_eq {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℂ}
    (hcp : (Aᴴ * A).charpoly = (Bᴴ * B).charpoly) :
    singValSq A = singValSq B := by
  apply antitone_eq_of_multiset_eq (singValSq_antitone A) (singValSq_antitone B)
  let h1 := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  let h2 := (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian
  rw [charpoly_hermitian_eq_prod h1, charpoly_hermitian_eq_prod h2] at hcp
  have hroots := congrArg Polynomial.roots hcp
  have hprod_roots : ∀ (f : Fin D → ℝ),
      (∏ r : Fin D, (Polynomial.X - Polynomial.C (f r : ℂ))).roots =
        Multiset.map (fun r => (f r : ℂ)) Finset.univ.val := fun f => by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun r _ => Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton _ _
  rw [hprod_roots, hprod_roots] at hroots
  have hreal : Multiset.map h1.eigenvalues Finset.univ.val = Multiset.map h2.eigenvalues Finset.univ.val := by
    have hre := congrArg (Multiset.map Complex.re) hroots
    simpa [Multiset.map_map, Function.comp_def] using hre
  have hperm : ∀ (f : Fin D → ℝ) (σ : Equiv.Perm (Fin D)),
      Multiset.map (fun r => f (σ r)) Finset.univ.val = Multiset.map f Finset.univ.val := fun f σ => by
    have h1' : Multiset.map (fun r => f (σ r)) Finset.univ.val =
        Multiset.map f (Multiset.map σ Finset.univ.val) := by rw [Multiset.map_map]; rfl
    rw [h1']
    congr 1
    have h2' : Finset.image σ Finset.univ = Finset.univ := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨σ.symm x, σ.apply_symm_apply x⟩
    have h3 : (Finset.image σ Finset.univ).val = Multiset.map σ Finset.univ.val :=
      Finset.image_val_of_injOn (fun _ _ _ _ h => σ.injective h)
    rw [← h3, h2']
  unfold singValSq
  rw [hperm h1.eigenvalues _, hperm h2.eigenvalues _]
  exact hreal

lemma singValSq_unitary_mul_left {D : ℕ} {U B : Matrix (Fin D) (Fin D) ℂ}
    (hUl : Uᴴ * U = 1) :
    singValSq (U * B) = singValSq B := by
  apply singValSq_eq_of_gram_charpoly_eq
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U B, hUl, Matrix.one_mul]

lemma singValSq_unitary_mul_right {D : ℕ} {B V : Matrix (Fin D) (Fin D) ℂ}
    (hVr : V * Vᴴ = 1) :
    singValSq (B * V) = singValSq B := by
  apply singValSq_eq_of_gram_charpoly_eq
  calc ((B * V)ᴴ * (B * V)).charpoly
      = ((Vᴴ * (Bᴴ * B)) * V).charpoly := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (V * (Vᴴ * (Bᴴ * B))).charpoly := Matrix.charpoly_mul_comm _ _
    _ = (Bᴴ * B).charpoly := by rw [← Matrix.mul_assoc, hVr, Matrix.one_mul]

set_option maxHeartbeats 1200000 in
/-- **Generalized Bruhat Threshold Partial-Sum Bound for a Single Slice**:
Under generalized Bruhat bases `(Q_src, Q_tgt)` for a finite-contractive slice `A`, the top `rk`
squared singular values of `P.archOp v A` are strictly positive at every infinite place `v`, and
for every upper threshold set `S_H ⊆ Fin rk` of `θ h = α_piv h - β_piv h`,
`∑ h ∈ S_H, (c_deg h - d_deg h) ≤ ∑_{r < |S_H|} (1/2) ∑_{v|∞} n_v log (singValSq (P.archOp v A) r)`. -/
theorem slice_bruhat_threshold_bound (P : AdelicPair K D) (A : Matrix (Fin D) (Fin D) K)
    (hfin : P.IsFinContractiveMat A)
    (Q_src Q_tgt : Matrix (Fin D) (Fin D) K)
    (hQsrc : IsUnit Q_src.det) (hQtgt : IsUnit Q_tgt.det)
    {rk : ℕ} (cEmb dEmb : Fin rk ↪ Fin D)
    (hP : ∀ d c : Fin D, (Q_tgt⁻¹ * A * Q_src) d c = if ∃ h : Fin rk, dEmb h = d ∧ cEmb h = c then 1 else 0)
    (α_piv β_piv : Fin rk → ℝ)
    (hα_anti : ∀ h1 h2 : Fin rk, cEmb h1 ≤ cEmb h2 → α_piv h2 ≤ α_piv h1)
    (hβ_anti : ∀ h1 h2 : Fin rk, dEmb h1 ≤ dEmb h2 → β_piv h2 ≤ β_piv h1) :
    let hrk_le_D : rk ≤ D := by have := Fintype.card_le_of_injective cEmb cEmb.injective; simpa using this
    let U_E : ∀ k : ℕ, k ≤ D → Submodule K (Fin D → K) := fun k hk =>
      LinearMap.range (Matrix.toLin' (Q_src.submatrix id (Fin.castLEEmb hk)))
    let U_F : ∀ k : ℕ, k ≤ D → Submodule K (Fin D → K) := fun k hk =>
      LinearMap.range (Matrix.toLin' (Q_tgt.submatrix id (Fin.castLEEmb hk)))
    let c_deg : Fin rk → ℝ := fun h =>
      deg P.metricE (U_E ((cEmb h).1 + 1) (Nat.succ_le_of_lt (cEmb h).2)) -
      deg P.metricE (U_E (cEmb h).1 (cEmb h).2.le)
    let d_deg : Fin rk → ℝ := fun h =>
      deg P.metricF (U_F ((dEmb h).1 + 1) (Nat.succ_le_of_lt (dEmb h).2)) -
      deg P.metricF (U_F (dEmb h).1 (dEmb h).2.le)
    let x : Fin rk → ℝ := fun r =>
      (1 / 2 : ℝ) * ∑ v : InfinitePlace K,
        infWeight v * Real.log (singValSq (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hrk_le_D⟩)
    (∀ (v : InfinitePlace K) (r : Fin rk), 0 < singValSq (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hrk_le_D⟩) ∧
    (∀ S_H : Finset (Fin rk),
      (∀ h1 ∈ S_H, ∀ h2 ∉ S_H, α_piv h2 - β_piv h2 < α_piv h1 - β_piv h1) →
      ∑ h ∈ S_H, (c_deg h - d_deg h) ≤
        ∑ r : Fin S_H.card, x ⟨r.1, lt_of_lt_of_le r.2 (by simpa using Finset.card_le_univ S_H)⟩) := by
  classical
  intro hrk_le_D U_E U_F c_deg d_deg x
  by_cases hrk0 : rk = 0
  · subst hrk0
    refine ⟨fun _ r => Fin.elim0 r, fun S_H _ => ?_⟩
    have hS : S_H = ∅ := Finset.eq_empty_of_isEmpty S_H
    subst hS
    rw [Finset.sum_empty]
    exact Finset.sum_nonneg fun r _ => Fin.elim0 (⟨r.1, by simpa using r.2⟩ : Fin 0)
  let Pmat : Matrix (Fin D) (Fin D) K := Q_tgt⁻¹ * A * Q_src
  have hqr_E : ∀ v : InfinitePlace K, ∃ U T : Matrix (Fin D) (Fin D) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ T.BlockTriangular id ∧ P.metricE.archMat v * Q_src.map v.embedding = U * T := fun v => by
    refine exists_arch_qr _ ?_
    rw [Matrix.det_mul, det_map_eq]
    exact (P.metricE.archUnit v).mul (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQsrc.ne_zero))
  have hqr_F : ∀ v : InfinitePlace K, ∃ U T : Matrix (Fin D) (Fin D) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ T.BlockTriangular id ∧ P.metricF.archMat v * Q_tgt.map v.embedding = U * T := fun v => by
    refine exists_arch_qr _ ?_
    rw [Matrix.det_mul, det_map_eq]
    exact (P.metricF.archUnit v).mul (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQtgt.ne_zero))
  choose UE_inf TE_inf hUEl hUEr hTE_inf_tri hTE_inf_eq using hqr_E
  choose UF_inf TF_inf hUFl hUFr hTF_inf_tri hTF_inf_eq using hqr_F
  have hTE_inf_unit : ∀ v, IsUnit (TE_inf v).det := fun v => by
    have h1 := congrArg Matrix.det (hTE_inf_eq v)
    rw [Matrix.det_mul, Matrix.det_mul, det_map_eq] at h1
    have hne : (UE_inf v).det * (TE_inf v).det ≠ 0 := h1 ▸ mul_ne_zero (P.metricE.archUnit v).ne_zero
      ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQsrc.ne_zero)
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hne)
  let B_inf : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ := fun v =>
    TF_inf v * Pmat.map v.embedding * (TE_inf v)⁻¹
  have hB_inf_eq : ∀ v : InfinitePlace K, B_inf v = (UF_inf v)ᴴ * P.archOp v A * UE_inf v := fun v => by
    have hTF_eq : TF_inf v = (UF_inf v)ᴴ * P.archH v * Q_tgt.map v.embedding := by
      calc TF_inf v = (UF_inf v)ᴴ * (UF_inf v * TF_inf v) := by rw [← Matrix.mul_assoc, hUFl v, Matrix.one_mul]
        _ = (UF_inf v)ᴴ * (P.archH v * Q_tgt.map v.embedding) := by rw [← hTF_inf_eq v]; rfl
        _ = (UF_inf v)ᴴ * P.archH v * Q_tgt.map v.embedding := by rw [Matrix.mul_assoc]
    have hQsrc_c : IsUnit (Q_src.map v.embedding).det := by
      rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQsrc.ne_zero)
    have hTE_inv : (TE_inf v)⁻¹ = (Q_src.map v.embedding)⁻¹ * P.archG v * UE_inf v := by
      have h1 : TE_inf v * ((Q_src.map v.embedding)⁻¹ * P.archG v * UE_inf v) = 1 := by
        have hTE_eq : TE_inf v = (UE_inf v)ᴴ * (P.archG v)⁻¹ * Q_src.map v.embedding := by
          calc TE_inf v = (UE_inf v)ᴴ * (UE_inf v * TE_inf v) := by rw [← Matrix.mul_assoc, hUEl v, Matrix.one_mul]
            _ = (UE_inf v)ᴴ * ((P.archG v)⁻¹ * Q_src.map v.embedding) := by rw [← hTE_inf_eq v]; rfl
            _ = (UE_inf v)ᴴ * (P.archG v)⁻¹ * Q_src.map v.embedding := by rw [Matrix.mul_assoc]
        rw [hTE_eq]
        calc (UE_inf v)ᴴ * (P.archG v)⁻¹ * Q_src.map v.embedding * ((Q_src.map v.embedding)⁻¹ * P.archG v * UE_inf v)
            = (UE_inf v)ᴴ * (P.archG v)⁻¹ * (Q_src.map v.embedding * (Q_src.map v.embedding)⁻¹) * P.archG v * UE_inf v := by
              simp only [Matrix.mul_assoc]
          _ = (UE_inf v)ᴴ * ((P.archG v)⁻¹ * P.archG v) * UE_inf v := by
              rw [Matrix.mul_nonsing_inv _ hQsrc_c, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [Matrix.nonsing_inv_mul _ (P.archG_unit v), Matrix.mul_one, hUEl v]
      calc (TE_inf v)⁻¹ = (TE_inf v)⁻¹ * (TE_inf v * ((Q_src.map v.embedding)⁻¹ * P.archG v * UE_inf v)) := by rw [h1, Matrix.mul_one]
        _ = (Q_src.map v.embedding)⁻¹ * P.archG v * UE_inf v := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hTE_inf_unit v), Matrix.one_mul]
    have hPmat_c : Q_tgt.map v.embedding * Pmat.map v.embedding * (Q_src.map v.embedding)⁻¹ = A.map v.embedding := by
      have h1 : Q_tgt * Pmat = A * Q_src := by
        dsimp only [Pmat]; simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Q_tgt hQtgt, Matrix.one_mul]
      have h2 : Q_tgt.map v.embedding * Pmat.map v.embedding = A.map v.embedding * Q_src.map v.embedding := by
        rw [← Matrix.map_mul, ← Matrix.map_mul, h1]
      rw [h2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQsrc_c, Matrix.mul_one]
    dsimp only [B_inf]
    rw [hTF_eq, hTE_inv]
    calc (UF_inf v)ᴴ * P.archH v * Q_tgt.map v.embedding * Pmat.map v.embedding * ((Q_src.map v.embedding)⁻¹ * P.archG v * UE_inf v)
        = (UF_inf v)ᴴ * P.archH v * (Q_tgt.map v.embedding * Pmat.map v.embedding * (Q_src.map v.embedding)⁻¹) * P.archG v * UE_inf v := by
          simp only [Matrix.mul_assoc]
      _ = (UF_inf v)ᴴ * P.archOp v A * UE_inf v := by rw [hPmat_c]; unfold AdelicPair.archOp; simp only [Matrix.mul_assoc]
  have hsing_eq : ∀ v : InfinitePlace K, singValSq (B_inf v) = singValSq (P.archOp v A) := fun v => by
    rw [hB_inf_eq v, singValSq_unitary_mul_right (hUEr v),
      singValSq_unitary_mul_left (by rw [Matrix.conjTranspose_conjTranspose]; exact hUFr v)]
  have hfin_ut : ∀ w : FinitePlace K,
      ∃ (tE tF : Fin D → ℝ),
        (∀ c, 0 < tE c) ∧ (∀ d, 0 < tF d) ∧
        (∀ (k : ℕ) (hk : k ≤ D), finLocalExtNorm P.metricE w (Q_src.submatrix id (Fin.castLEEmb hk)) =
          ∏ j : Fin k, tE ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
        (∀ (k : ℕ) (hk : k ≤ D), finLocalExtNorm P.metricF w (Q_tgt.submatrix id (Fin.castLEEmb hk)) =
          ∏ j : Fin k, tF ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
        (∀ S_H : Finset (Fin rk),
          (∀ h1 ∈ S_H, ∀ h2 ∉ S_H, α_piv h2 - β_piv h2 < α_piv h1 - β_piv h1) →
          ∏ h ∈ S_H, (tF (dEmb h) / tE (cEmb h)) ≤ 1) := by
    intro w
    have hfw := hfin w
    have hcore : ∀ (L : Type) [Field L] (emb : K →+* L) (v : AbsoluteValue L ℝ)
        (hv : IsNonarchimedean v) (G H : Matrix (Fin D) (Fin D) L)
        (hG : IsUnit G.det) (hH : IsUnit H.det)
        (hcontr : ∀ p q, v ((H * A.map emb * G) p q) ≤ 1),
        ∃ (tE tF : Fin D → ℝ),
          (∀ c, 0 < tE c) ∧ (∀ d, 0 < tF d) ∧
          (∀ (k : ℕ) (hk : k ≤ D), extMaxNorm v (G⁻¹ * (Q_src.submatrix id (Fin.castLEEmb hk)).map emb) =
            ∏ j : Fin k, tE ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
          (∀ (k : ℕ) (hk : k ≤ D), extMaxNorm v (H * (Q_tgt.submatrix id (Fin.castLEEmb hk)).map emb) =
            ∏ j : Fin k, tF ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ∧
          (∀ S_H : Finset (Fin rk),
            (∀ h1 ∈ S_H, ∀ h2 ∉ S_H, α_piv h2 - β_piv h2 < α_piv h1 - β_piv h1) →
            ∏ h ∈ S_H, (tF (dEmb h) / tE (cEmb h)) ≤ 1) := by
      intro L _ emb v hv G H hG hH hcontr
      have hQsrc_L : IsUnit (Q_src.map emb).det := by
        rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff emb emb.injective).mpr hQsrc.ne_zero)
      have hQtgt_L : IsUnit (Q_tgt.map emb).det := by
        rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff emb emb.injective).mpr hQtgt.ne_zero)
      have hGinv_u : IsUnit G⁻¹.det := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hG.ne_zero)
      obtain ⟨VE, TE, hVE_u, hVE_le, hVE_det, hTE_tri, hTE_eq⟩ :=
        exists_nonarch_ut_left hv (G⁻¹ * Q_src.map emb) (by rw [Matrix.det_mul]; exact hGinv_u.mul hQsrc_L)
      obtain ⟨VF, TF, hVF_u, hVF_le, hVF_det, hTF_tri, hTF_eq⟩ :=
        exists_nonarch_ut_left hv (H * Q_tgt.map emb) (by rw [Matrix.det_mul]; exact hH.mul hQtgt_L)
      have hTE_u : IsUnit TE.det := by
        have h1 := congrArg Matrix.det hTE_eq
        rw [Matrix.det_mul, Matrix.det_mul] at h1
        have hne : VE.det * (G⁻¹.det * (Q_src.map emb).det) ≠ 0 := mul_ne_zero hVE_u.ne_zero (mul_ne_zero hGinv_u.ne_zero hQsrc_L.ne_zero)
        exact isUnit_iff_ne_zero.mpr (h1 ▸ hne)
      have hTF_u : IsUnit TF.det := by
        have h1 := congrArg Matrix.det hTF_eq
        rw [Matrix.det_mul, Matrix.det_mul] at h1
        have hne : VF.det * (H.det * (Q_tgt.map emb).det) ≠ 0 := mul_ne_zero hVF_u.ne_zero (mul_ne_zero hH.ne_zero hQtgt_L.ne_zero)
        exact isUnit_iff_ne_zero.mpr (h1 ▸ hne)
      refine ⟨fun c => v (TE c c), fun d => v (TF d d), ?_, ?_, ?_, ?_, ?_⟩
      · intro c; refine v.pos fun h0 => hTE_u.ne_zero ((Matrix.det_of_upperTriangular hTE_tri).trans (Finset.prod_eq_zero (Finset.mem_univ c) h0))
      · intro d; refine v.pos fun h0 => hTF_u.ne_zero ((Matrix.det_of_upperTriangular hTF_tri).trans (Finset.prod_eq_zero (Finset.mem_univ d) h0))
      · intro k hk
        have hsub : G⁻¹ * (Q_src.submatrix id (Fin.castLEEmb hk)).map emb =
            (G⁻¹ * Q_src.map emb).submatrix id (Fin.castLEEmb hk) := by ext a b; simp [Matrix.mul_apply]
        rw [hsub, ← extMaxNorm_mul_left_unimodular hv hVE_le hVE_det]
        have hsub2 : VE * (G⁻¹ * Q_src.map emb).submatrix id (Fin.castLEEmb hk) =
            TE.submatrix id (Fin.castLEEmb hk) := by
          rw [← hTE_eq]; ext a b; simp [Matrix.mul_apply]
        rw [hsub2, extMaxNorm_upperTriangular_prefix hk hTE_tri]
      · intro k hk
        have hsub : H * (Q_tgt.submatrix id (Fin.castLEEmb hk)).map emb =
            (H * Q_tgt.map emb).submatrix id (Fin.castLEEmb hk) := by ext a b; simp [Matrix.mul_apply]
        rw [hsub, ← extMaxNorm_mul_left_unimodular hv hVF_le hVF_det]
        have hsub2 : VF * (H * Q_tgt.map emb).submatrix id (Fin.castLEEmb hk) =
            TF.submatrix id (Fin.castLEEmb hk) := by
          rw [← hTF_eq]; ext a b; simp [Matrix.mul_apply]
        rw [hsub2, extMaxNorm_upperTriangular_prefix hk hTF_tri]
      · intro S_H hthresh
        have hP_L : ∀ d c : Fin D, (Pmat.map emb) d c = if ∃ h : Fin rk, dEmb h = d ∧ cEmb h = c then 1 else 0 := fun d c => by
          dsimp only [Pmat]; rw [Matrix.map_apply, hP d c]; split_ifs <;> simp
        obtain ⟨s, hs⟩ := threshold_minor_det_eq hTE_u hTF_tri hTE_tri cEmb dEmb hP_L α_piv β_piv hα_anti hβ_anti S_H hthresh
        have hB_eq : TF * Pmat.map emb * TE⁻¹ = VF * (H * A.map emb * G) * VE⁻¹ := by
          have hTE_inv : TE⁻¹ = (Q_src.map emb)⁻¹ * G * VE⁻¹ := by
            have h1 : TE * ((Q_src.map emb)⁻¹ * G * VE⁻¹) = 1 := by
              rw [← hTE_eq]
              calc VE * (G⁻¹ * Q_src.map emb) * ((Q_src.map emb)⁻¹ * G * VE⁻¹)
                  = VE * G⁻¹ * (Q_src.map emb * (Q_src.map emb)⁻¹) * G * VE⁻¹ := by simp only [Matrix.mul_assoc]
                _ = VE * (G⁻¹ * G) * VE⁻¹ := by rw [Matrix.mul_nonsing_inv _ hQsrc_L, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                _ = 1 := by rw [Matrix.nonsing_inv_mul G hG, Matrix.mul_one, Matrix.mul_nonsing_inv VE hVE_u]
            calc TE⁻¹ = TE⁻¹ * (TE * ((Q_src.map emb)⁻¹ * G * VE⁻¹)) := by rw [h1, Matrix.mul_one]
              _ = (Q_src.map emb)⁻¹ * G * VE⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul TE hTE_u, Matrix.one_mul]
          have hPmat_L : Q_tgt.map emb * Pmat.map emb * (Q_src.map emb)⁻¹ = A.map emb := by
            have h1 : Q_tgt * Pmat = A * Q_src := by
              dsimp only [Pmat]; simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Q_tgt hQtgt, Matrix.one_mul]
            have h2 : Q_tgt.map emb * Pmat.map emb = A.map emb * Q_src.map emb := by
              rw [← Matrix.map_mul, ← Matrix.map_mul, h1]
            rw [h2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQsrc_L, Matrix.mul_one]
          rw [← hTF_eq, hTE_inv]
          calc VF * (H * Q_tgt.map emb) * Pmat.map emb * ((Q_src.map emb)⁻¹ * G * VE⁻¹)
              = VF * H * (Q_tgt.map emb * Pmat.map emb * (Q_src.map emb)⁻¹) * G * VE⁻¹ := by simp only [Matrix.mul_assoc]
            _ = VF * (H * A.map emb * G) * VE⁻¹ := by rw [hPmat_L]; simp only [Matrix.mul_assoc]
        have hB_le : ∀ p q, v ((TF * Pmat.map emb * TE⁻¹) p q) ≤ 1 := by
          rw [hB_eq]
          exact mul_entries_le_one hv (mul_entries_le_one hv hVF_le hcontr)
            (inv_entries_le_one_of_unimodular hv hVE_le hVE_det)
        let R := (S_H.image dEmb).orderEmbOfFin (Finset.card_image_of_injective S_H dEmb.injective)
        let C := (S_H.image cEmb).orderEmbOfFin (Finset.card_image_of_injective S_H cEmb.injective)
        have hdet_le1 := det_le_one_of_entries_le_one hv (A := (TF * Pmat.map emb * TE⁻¹).submatrix R C)
          (fun a b => hB_le (R a) (C b))
        rw [hs, map_mul, map_prod] at hdet_le1
        have hs1 : v (s : L) = 1 := by rcases Int.units_eq_one_or s with h | h <;> simp [h]
        rw [hs1, one_mul] at hdet_le1
        have hrew : (∏ h ∈ S_H, v (TF (dEmb h) (dEmb h) * (TE (cEmb h) (cEmb h))⁻¹)) =
            ∏ h ∈ S_H, (v (TF (dEmb h) (dEmb h)) / v (TE (cEmb h) (cEmb h))) :=
          Finset.prod_congr rfl fun h _ => by rw [map_mul, map_inv₀, div_eq_mul_inv]
        rwa [← hrew]
    cases hfd : P.finData w with
    | none =>
      rw [hfd] at hfw
      obtain ⟨tE, tF, hEpos, hFpos, hEext, hFext, hS⟩ :=
        hcore K (RingHom.id K) w.val (fun x y => FinitePlace.add_le w x y) 1 1
          (by simp) (by simp) (fun p q => by
            simp only [Matrix.one_mul, Matrix.mul_one, Matrix.map_apply, RingHom.id_apply]
            exact hfw p q)
      refine ⟨tE, tF, hEpos, hFpos, ?_, ?_, hS⟩
      · intro k hk
        unfold finLocalExtNorm AdelicPair.metricE; simp only [hfd, Option.map_none]
        have h := hEext k hk
        have h1 : (1 : Matrix (Fin D) (Fin D) K)⁻¹ = 1 := by
          rw [Matrix.inv_def, Matrix.adjugate_one, Matrix.det_one, Ring.inverse_one, one_smul]
        simpa [h1] using h
      · intro k hk
        unfold finLocalExtNorm AdelicPair.metricF; simp only [hfd, Option.map_none]
        simpa using hFext k hk
    | some d =>
      rcases d with ⟨e, G, H⟩
      rw [hfd] at hfw
      obtain ⟨tE, tF, hEpos, hFpos, hEext, hFext, hS⟩ :=
        hcore e.L e.emb e.absVal e.nonarch G.1 H.1 G.2 H.2 hfw
      refine ⟨tE, tF, hEpos, hFpos, ?_, ?_, hS⟩
      · intro k hk
        unfold finLocalExtNorm AdelicPair.metricE; simp only [hfd, Option.map_some]
        exact hEext k hk
      · intro k hk
        unfold finLocalExtNorm AdelicPair.metricF; simp only [hfd, Option.map_some]
        exact hFext k hk
  choose tE_fin tF_fin htE_pos htF_pos htE_ext htF_ext hfin_minor_le1 using hfin_ut
  have hc_deg_eq : ∀ h : Fin rk,
      (Function.support fun w : FinitePlace K => finWeight K * Real.log (tE_fin w (cEmb h))).Finite ∧
      c_deg h = -(∑ v : InfinitePlace K, infWeight v * Real.log ‖TE_inf v (cEmb h) (cEmb h)‖) -
        ∑ᶠ w : FinitePlace K, finWeight K * Real.log (tE_fin w (cEmb h)) := fun h =>
    prefix_deg_step_eq_ut_diag P.metricE Q_src hQsrc TE_inf UE_inf hUEl hTE_inf_tri hTE_inf_eq tE_fin htE_pos htE_ext (cEmb h)
  have hd_deg_eq : ∀ h : Fin rk,
      (Function.support fun w : FinitePlace K => finWeight K * Real.log (tF_fin w (dEmb h))).Finite ∧
      d_deg h = -(∑ v : InfinitePlace K, infWeight v * Real.log ‖TF_inf v (dEmb h) (dEmb h)‖) -
        ∑ᶠ w : FinitePlace K, finWeight K * Real.log (tF_fin w (dEmb h)) := fun h =>
    prefix_deg_step_eq_ut_diag P.metricF Q_tgt hQtgt TF_inf UF_inf hUFl hTF_inf_tri hTF_inf_eq tF_fin htF_pos htF_ext (dEmb h)
  have htop_pos : ∀ (v : InfinitePlace K) (r : Fin rk), 0 < singValSq (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hrk_le_D⟩ := fun v r => by
    rw [← hsing_eq v]
    have hP_v : ∀ d c : Fin D, (Pmat.map v.embedding) d c = if ∃ h : Fin rk, dEmb h = d ∧ cEmb h = c then 1 else 0 := fun d c => by
      dsimp only [Pmat]; rw [Matrix.map_apply, hP d c]; split_ifs <;> simp
    obtain ⟨s, hs⟩ := threshold_minor_det_eq (hTE_inf_unit v) (hTF_inf_tri v) (hTE_inf_tri v)
      cEmb dEmb hP_v α_piv β_piv hα_anti hβ_anti Finset.univ (fun _ _ _ h => absurd (Finset.mem_univ _) h)
    have hcard_u : (Finset.univ : Finset (Fin rk)).card = rk := by rw [Finset.card_univ, Fintype.card_fin]
    have hky := ky_fan_minor_sq_le_prod_top_eigs (hcard_u.le.trans hrk_le_D) (B_inf v)
      ((Finset.univ.image dEmb).orderEmbOfFin (Finset.card_image_of_injective _ dEmb.injective)).toEmbedding
      ((Finset.univ.image cEmb).orderEmbOfFin (Finset.card_image_of_injective _ cEmb.injective)).toEmbedding
    have hTF_u : IsUnit (TF_inf v).det := by
      have h1 := congrArg Matrix.det (hTF_inf_eq v)
      rw [Matrix.det_mul, Matrix.det_mul, det_map_eq] at h1
      have hne : (UF_inf v).det * (TF_inf v).det ≠ 0 := h1 ▸ mul_ne_zero (P.metricF.archUnit v).ne_zero
        ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQtgt.ne_zero)
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hne)
    have hTF_ne : ∀ d, TF_inf v d d ≠ 0 := fun d h0 =>
      hTF_u.ne_zero ((Matrix.det_of_upperTriangular (hTF_inf_tri v)).trans (Finset.prod_eq_zero (Finset.mem_univ d) h0))
    have hTE_ne : ∀ c, TE_inf v c c ≠ 0 := fun c h0 =>
      (hTE_inf_unit v).ne_zero ((Matrix.det_of_upperTriangular (hTE_inf_tri v)).trans (Finset.prod_eq_zero (Finset.mem_univ c) h0))
    have hdet_pos : 0 < ‖((B_inf v).submatrix
        ((Finset.univ.image dEmb).orderEmbOfFin (Finset.card_image_of_injective _ dEmb.injective)).toEmbedding
        ((Finset.univ.image cEmb).orderEmbOfFin (Finset.card_image_of_injective _ cEmb.injective)).toEmbedding).det‖ ^ 2 := by
      change 0 < ‖((TF_inf v * Pmat.map v.embedding * (TE_inf v)⁻¹).submatrix
        ((Finset.univ.image dEmb).orderEmbOfFin (Finset.card_image_of_injective _ dEmb.injective))
        ((Finset.univ.image cEmb).orderEmbOfFin (Finset.card_image_of_injective _ cEmb.injective))).det‖ ^ 2
      rw [hs, norm_mul, norm_prod]
      have hs1 : ‖(s : ℂ)‖ = 1 := by rcases Int.units_eq_one_or s with h | h <;> simp [h]
      rw [hs1, one_mul]
      exact pow_pos (Finset.prod_pos fun h _ => norm_pos_iff.mpr (mul_ne_zero (hTF_ne _) (inv_ne_zero (hTE_ne _)))) 2
    have hprod_pos : 0 < ∏ j : Fin rk, singValSq (B_inf v) ⟨j.1, lt_of_lt_of_le j.2 hrk_le_D⟩ := by
      have h1 : 0 < ∏ j : Fin (Finset.univ : Finset (Fin rk)).card, singValSq (B_inf v) ⟨j.1, lt_of_lt_of_le j.2 (hcard_u.le.trans hrk_le_D)⟩ :=
        lt_of_lt_of_le hdet_pos hky
      exact h1.trans_eq (Fintype.prod_equiv (finCongr hcard_u) _ _ fun _ => rfl)
    by_contra hle; push Not at hle
    have h0 : singValSq (B_inf v) ⟨r.1, lt_of_lt_of_le r.2 hrk_le_D⟩ = 0 := le_antisymm hle (singValSq_nonneg _ _)
    rw [Finset.prod_eq_zero (Finset.mem_univ r) h0] at hprod_pos
    exact lt_irrefl 0 hprod_pos
  refine ⟨htop_pos, fun S_H hthresh => ?_⟩
  have hcard_le : S_H.card ≤ rk := by simpa using Finset.card_le_univ S_H
  have hcard_leD : S_H.card ≤ D := hcard_le.trans hrk_le_D
  have harch_v : ∀ v : InfinitePlace K,
      ∑ h ∈ S_H, (Real.log ‖TF_inf v (dEmb h) (dEmb h)‖ - Real.log ‖TE_inf v (cEmb h) (cEmb h)‖) ≤
        (1 / 2 : ℝ) * ∑ r : Fin S_H.card, Real.log (singValSq (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hcard_leD⟩) := fun v => by
    rw [← hsing_eq v]
    have hP_v : ∀ d c : Fin D, (Pmat.map v.embedding) d c = if ∃ h : Fin rk, dEmb h = d ∧ cEmb h = c then 1 else 0 := fun d c => by
      dsimp only [Pmat]; rw [Matrix.map_apply, hP d c]; split_ifs <;> simp
    obtain ⟨s, hs⟩ := threshold_minor_det_eq (hTE_inf_unit v) (hTF_inf_tri v) (hTE_inf_tri v)
      cEmb dEmb hP_v α_piv β_piv hα_anti hβ_anti S_H hthresh
    have hky := ky_fan_minor_sq_le_prod_top_eigs hcard_leD (B_inf v)
      ((S_H.image dEmb).orderEmbOfFin (Finset.card_image_of_injective S_H dEmb.injective)).toEmbedding
      ((S_H.image cEmb).orderEmbOfFin (Finset.card_image_of_injective S_H cEmb.injective)).toEmbedding
    have hTF_u : IsUnit (TF_inf v).det := by
      have h1 := congrArg Matrix.det (hTF_inf_eq v)
      rw [Matrix.det_mul, Matrix.det_mul, det_map_eq] at h1
      have hne : (UF_inf v).det * (TF_inf v).det ≠ 0 := h1 ▸ mul_ne_zero (P.metricF.archUnit v).ne_zero
        ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQtgt.ne_zero)
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hne)
    have hTF_pos : ∀ h : Fin rk, 0 < ‖TF_inf v (dEmb h) (dEmb h)‖ := fun h => norm_pos_iff.mpr fun h0 =>
      hTF_u.ne_zero ((Matrix.det_of_upperTriangular (hTF_inf_tri v)).trans (Finset.prod_eq_zero (Finset.mem_univ _) h0))
    have hTE_pos : ∀ h : Fin rk, 0 < ‖TE_inf v (cEmb h) (cEmb h)‖ := fun h => norm_pos_iff.mpr fun h0 =>
      (hTE_inf_unit v).ne_zero ((Matrix.det_of_upperTriangular (hTE_inf_tri v)).trans (Finset.prod_eq_zero (Finset.mem_univ _) h0))
    have hdet_eq : ‖((B_inf v).submatrix
        ((S_H.image dEmb).orderEmbOfFin (Finset.card_image_of_injective S_H dEmb.injective)).toEmbedding
        ((S_H.image cEmb).orderEmbOfFin (Finset.card_image_of_injective S_H cEmb.injective)).toEmbedding).det‖ ^ 2 =
        (∏ h ∈ S_H, (‖TF_inf v (dEmb h) (dEmb h)‖ / ‖TE_inf v (cEmb h) (cEmb h)‖)) ^ 2 := by
      change ‖((TF_inf v * Pmat.map v.embedding * (TE_inf v)⁻¹).submatrix
        ((S_H.image dEmb).orderEmbOfFin (Finset.card_image_of_injective S_H dEmb.injective))
        ((S_H.image cEmb).orderEmbOfFin (Finset.card_image_of_injective S_H cEmb.injective))).det‖ ^ 2 = _
      rw [hs, norm_mul, norm_prod]
      have hs1 : ‖(s : ℂ)‖ = 1 := by rcases Int.units_eq_one_or s with h | h <;> simp [h]
      rw [hs1, one_mul]; congr 1
      exact Finset.prod_congr rfl fun h _ => by rw [norm_mul, norm_inv, div_eq_mul_inv]
    rw [hdet_eq] at hky
    have hky' : (∏ h ∈ S_H, (‖TF_inf v (dEmb h) (dEmb h)‖ / ‖TE_inf v (cEmb h) (cEmb h)‖)) ^ 2 ≤
        ∏ r : Fin S_H.card, singValSq (B_inf v) ⟨r.1, lt_of_lt_of_le r.2 hcard_leD⟩ := hky
    have hlhs_pos : 0 < (∏ h ∈ S_H, (‖TF_inf v (dEmb h) (dEmb h)‖ / ‖TE_inf v (cEmb h) (cEmb h)‖)) ^ 2 :=
      pow_pos (Finset.prod_pos fun h _ => div_pos (hTF_pos h) (hTE_pos h)) 2
    have hlog := Real.log_le_log hlhs_pos hky'
    have hpos_r : ∀ r : Fin S_H.card, singValSq (B_inf v) ⟨r.1, lt_of_lt_of_le r.2 hcard_leD⟩ ≠ 0 := fun r => by
      rw [hsing_eq v]; exact (htop_pos v ⟨r.1, lt_of_lt_of_le r.2 hcard_le⟩).ne'
    rw [Real.log_pow, Real.log_prod (fun h _ => (div_pos (hTF_pos h) (hTE_pos h)).ne'),
      Real.log_prod (fun r _ => hpos_r r)] at hlog
    have hsub_log : ∑ h ∈ S_H, Real.log (‖TF_inf v (dEmb h) (dEmb h)‖ / ‖TE_inf v (cEmb h) (cEmb h)‖) =
        ∑ h ∈ S_H, (Real.log ‖TF_inf v (dEmb h) (dEmb h)‖ - Real.log ‖TE_inf v (cEmb h) (cEmb h)‖) :=
      Finset.sum_congr rfl fun h _ => Real.log_div (hTF_pos h).ne' (hTE_pos h).ne'
    rw [hsub_log] at hlog; push_cast at hlog; linarith
  have hfin_w : ∀ w : FinitePlace K,
      ∑ h ∈ S_H, (Real.log (tF_fin w (dEmb h)) - Real.log (tE_fin w (cEmb h))) ≤ 0 := fun w => by
    have hle := hfin_minor_le1 w S_H hthresh
    have hpos : 0 < ∏ h ∈ S_H, (tF_fin w (dEmb h) / tE_fin w (cEmb h)) :=
      Finset.prod_pos fun h _ => div_pos (htF_pos w _) (htE_pos w _)
    have hlog := Real.log_le_log hpos hle
    rw [Real.log_one, Real.log_prod (fun h _ => (div_pos (htF_pos w _) (htE_pos w _)).ne')] at hlog
    have hsub : ∑ h ∈ S_H, Real.log (tF_fin w (dEmb h) / tE_fin w (cEmb h)) =
        ∑ h ∈ S_H, (Real.log (tF_fin w (dEmb h)) - Real.log (tE_fin w (cEmb h))) :=
      Finset.sum_congr rfl fun h _ => Real.log_div (htF_pos w _).ne' (htE_pos w _).ne'
    linarith
  have hcd_eq : ∑ h ∈ S_H, (c_deg h - d_deg h) =
      (∑ v : InfinitePlace K, infWeight v *
        ∑ h ∈ S_H, (Real.log ‖TF_inf v (dEmb h) (dEmb h)‖ - Real.log ‖TE_inf v (cEmb h) (cEmb h)‖)) +
      ∑ h ∈ S_H, ((∑ᶠ w : FinitePlace K, finWeight K * Real.log (tF_fin w (dEmb h))) -
        ∑ᶠ w : FinitePlace K, finWeight K * Real.log (tE_fin w (cEmb h))) := by
    have hterm : ∀ h ∈ S_H, c_deg h - d_deg h =
        (∑ v : InfinitePlace K, infWeight v * (Real.log ‖TF_inf v (dEmb h) (dEmb h)‖ - Real.log ‖TE_inf v (cEmb h) (cEmb h)‖)) +
        ((∑ᶠ w : FinitePlace K, finWeight K * Real.log (tF_fin w (dEmb h))) -
          ∑ᶠ w : FinitePlace K, finWeight K * Real.log (tE_fin w (cEmb h))) := fun h _ => by
      rw [(hc_deg_eq h).2, (hd_deg_eq h).2]
      have h1 : (∑ v : InfinitePlace K, infWeight v * (Real.log ‖TF_inf v (dEmb h) (dEmb h)‖ - Real.log ‖TE_inf v (cEmb h) (cEmb h)‖)) =
          (∑ v : InfinitePlace K, infWeight v * Real.log ‖TF_inf v (dEmb h) (dEmb h)‖) -
          ∑ v : InfinitePlace K, infWeight v * Real.log ‖TE_inf v (cEmb h) (cEmb h)‖ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
  have hfin_tot : ∑ h ∈ S_H, ((∑ᶠ w : FinitePlace K, finWeight K * Real.log (tF_fin w (dEmb h))) -
      ∑ᶠ w : FinitePlace K, finWeight K * Real.log (tE_fin w (cEmb h))) ≤ 0 := by
    let Sfin : Finset (FinitePlace K) := S_H.biUnion fun h =>
      ((hd_deg_eq h).1.union (hc_deg_eq h).1).toFinset
    have hrew : ∀ h ∈ S_H,
        (∑ᶠ w : FinitePlace K, finWeight K * Real.log (tF_fin w (dEmb h))) -
          (∑ᶠ w : FinitePlace K, finWeight K * Real.log (tE_fin w (cEmb h))) =
        ∑ w ∈ Sfin, finWeight K * (Real.log (tF_fin w (dEmb h)) - Real.log (tE_fin w (cEmb h))) := fun h hh => by
      have hsubF : Function.support (fun w => finWeight K * Real.log (tF_fin w (dEmb h))) ⊆ (Sfin : Set (FinitePlace K)) :=
        fun w hw => Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨h, hh, Set.Finite.mem_toFinset _ |>.mpr (Or.inl hw)⟩)
      have hsubE : Function.support (fun w => finWeight K * Real.log (tE_fin w (cEmb h))) ⊆ (Sfin : Set (FinitePlace K)) :=
        fun w hw => Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨h, hh, Set.Finite.mem_toFinset _ |>.mpr (Or.inr hw)⟩)
      rw [finsum_eq_sum_of_support_subset _ hsubF, finsum_eq_sum_of_support_subset _ hsubE,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_nonpos fun w _ => ?_
    rw [← Finset.mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (finWeight_nonneg K) (hfin_w w)
  have harch_tot :
      ∑ v : InfinitePlace K, infWeight v *
        ∑ h ∈ S_H, (Real.log ‖TF_inf v (dEmb h) (dEmb h)‖ - Real.log ‖TE_inf v (cEmb h) (cEmb h)‖) ≤
      ∑ r : Fin S_H.card, x ⟨r.1, lt_of_lt_of_le r.2 hcard_le⟩ := by
    have hx_sum : ∑ r : Fin S_H.card, x ⟨r.1, lt_of_lt_of_le r.2 hcard_le⟩ =
        ∑ v : InfinitePlace K, infWeight v *
          ((1 / 2 : ℝ) * ∑ r : Fin S_H.card, Real.log (singValSq (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hcard_leD⟩)) := by
      dsimp only [x]; rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [← Finset.mul_sum]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hx_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (harch_v v) (infWeight_nonneg v)
  linarith

/-- **Summation by Parts for Any Nonnegative Monotone Weight `Φ(θ)` on Threshold Partial Sums**:
Given `slice_bruhat_threshold_bound`, for any nonnegative monotone `Φ : ℝ → ℝ`,
`∑ r, Φ (θ (σθ r)) * (c_deg (σθ r) - d_deg (σθ r)) ≤ ∑ r, Φ (θ (σθ r)) * x r`. -/
theorem slice_bruhat_weighted_log_bound (P : AdelicPair K D) (A : Matrix (Fin D) (Fin D) K)
    (hfin : P.IsFinContractiveMat A)
    (Q_src Q_tgt : Matrix (Fin D) (Fin D) K)
    (hQsrc : IsUnit Q_src.det) (hQtgt : IsUnit Q_tgt.det)
    {rk : ℕ} (cEmb dEmb : Fin rk ↪ Fin D)
    (hP : ∀ d c : Fin D, (Q_tgt⁻¹ * A * Q_src) d c = if ∃ h : Fin rk, dEmb h = d ∧ cEmb h = c then 1 else 0)
    (α_piv β_piv : Fin rk → ℝ)
    (hα_anti : ∀ h1 h2 : Fin rk, cEmb h1 ≤ cEmb h2 → α_piv h2 ≤ α_piv h1)
    (hβ_anti : ∀ h1 h2 : Fin rk, dEmb h1 ≤ dEmb h2 → β_piv h2 ≤ β_piv h1)
    (Φ : ℝ → ℝ) (hΦ_nn : ∀ t, 0 ≤ Φ t) (hΦ_mono : Monotone Φ) :
    let hrk_le_D : rk ≤ D := by have := Fintype.card_le_of_injective cEmb cEmb.injective; simpa using this
    let U_E : ∀ k : ℕ, k ≤ D → Submodule K (Fin D → K) := fun k hk =>
      LinearMap.range (Matrix.toLin' (Q_src.submatrix id (Fin.castLEEmb hk)))
    let U_F : ∀ k : ℕ, k ≤ D → Submodule K (Fin D → K) := fun k hk =>
      LinearMap.range (Matrix.toLin' (Q_tgt.submatrix id (Fin.castLEEmb hk)))
    let c_deg : Fin rk → ℝ := fun h =>
      deg P.metricE (U_E ((cEmb h).1 + 1) (Nat.succ_le_of_lt (cEmb h).2)) -
      deg P.metricE (U_E (cEmb h).1 (cEmb h).2.le)
    let d_deg : Fin rk → ℝ := fun h =>
      deg P.metricF (U_F ((dEmb h).1 + 1) (Nat.succ_le_of_lt (dEmb h).2)) -
      deg P.metricF (U_F (dEmb h).1 (dEmb h).2.le)
    let θ : Fin rk → ℝ := fun h => α_piv h - β_piv h
    let σθ : Equiv.Perm (Fin rk) := Tuple.sort (fun h : Fin rk => -θ h)
    let x : Fin rk → ℝ := fun r =>
      (1 / 2 : ℝ) * ∑ v : InfinitePlace K,
        infWeight v * Real.log (singValSq (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hrk_le_D⟩)
    ∑ r : Fin rk, Φ (θ (σθ r)) * (c_deg (σθ r) - d_deg (σθ r)) ≤
      ∑ r : Fin rk, Φ (θ (σθ r)) * x r := by
  classical
  intro hrk_le_D U_E U_F c_deg d_deg θ σθ x
  by_cases hrk0 : rk = 0
  · subst hrk0; simp
  obtain ⟨_, hthresh_cum⟩ := slice_bruhat_threshold_bound P A hfin Q_src Q_tgt hQsrc hQtgt cEmb dEmb hP α_piv β_piv hα_anti hβ_anti
  have hθ_anti : Antitone (fun r : Fin rk => θ (σθ r)) := fun a b hab => by
    have h := Tuple.monotone_sort (fun h : Fin rk => -θ h) hab
    change -θ (σθ a) ≤ -θ (σθ b) at h; linarith
  let w_wt : Fin rk → ℝ := fun r => Φ (θ (σθ r))
  have hw_anti : Antitone w_wt := fun a b hab => hΦ_mono (hθ_anti hab)
  let δ : Fin rk → ℝ := fun r => x r - (c_deg (σθ r) - d_deg (σθ r))
  let partSum : ℕ → ℝ := fun m => ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m), δ r
  have hid : ∀ m : ℕ, (hm : 1 ≤ m) → (hmrk : m ≤ rk) →
      ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m), w_wt r * δ r =
        w_wt ⟨m - 1, by omega⟩ * partSum m +
          ∑ j : Fin (m - 1),
            (w_wt ⟨j.1, by omega⟩ - w_wt ⟨j.1 + 1, by omega⟩) * partSum (j.1 + 1) := by
    intro m hm hmrk
    induction m with
    | zero => omega
    | succ m' ih =>
      by_cases hm' : m' = 0
      · subst hm'
        have hfilt : Finset.univ.filter (fun r : Fin rk => r.1 < 1) = {⟨0, by omega⟩} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hfilt]; dsimp only [partSum]; rw [hfilt]; simp
      · have hfilt : Finset.univ.filter (fun r : Fin rk => r.1 < m' + 1) =
            insert ⟨m', by omega⟩ (Finset.univ.filter (fun r : Fin rk => r.1 < m')) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnot : (⟨m', by omega⟩ : Fin rk) ∉ Finset.univ.filter (fun r : Fin rk => r.1 < m') := by simp
        rw [hfilt, Finset.sum_insert hnot, ih (by omega) (by omega)]
        have hp_step : partSum (m' + 1) = δ ⟨m', by omega⟩ + partSum m' := by
          dsimp only [partSum]; rw [hfilt, Finset.sum_insert hnot]
        have hsplit_sum : (∑ j : Fin (m' + 1 - 1),
            (w_wt ⟨j.1, by omega⟩ - w_wt ⟨j.1 + 1, by omega⟩) * partSum (j.1 + 1)) =
            (∑ j : Fin (m' - 1), (w_wt ⟨j.1, by omega⟩ - w_wt ⟨j.1 + 1, by omega⟩) * partSum (j.1 + 1)) +
            (w_wt ⟨m' - 1, by omega⟩ - w_wt ⟨m', by omega⟩) * partSum m' := by
          have hcard : m' + 1 - 1 = (m' - 1) + 1 := by omega
          have hsum_eq : (∑ j : Fin (m' + 1 - 1),
              (w_wt ⟨j.1, by omega⟩ - w_wt ⟨j.1 + 1, by omega⟩) * partSum (j.1 + 1)) =
              ∑ j : Fin ((m' - 1) + 1),
              (w_wt ⟨j.1, by omega⟩ - w_wt ⟨j.1 + 1, by omega⟩) * partSum (j.1 + 1) :=
            Fintype.sum_equiv (finCongr hcard) _ _ (fun _ => rfl)
          rw [hsum_eq, Fin.sum_univ_castSucc]
          congr 1
          have hidx0 : (⟨(Fin.last (m' - 1)).1, by omega⟩ : Fin rk) = ⟨m' - 1, by omega⟩ := Fin.ext (by simp)
          have hidx : (⟨(Fin.last (m' - 1)).1 + 1, by omega⟩ : Fin rk) = ⟨m', by omega⟩ := Fin.ext (by simp; omega)
          have hp : partSum ((Fin.last (m' - 1)).1 + 1) = partSum m' := congrArg partSum (by simp; omega)
          rw [hidx0, hidx, hp]
        have hidx2 : (⟨m' + 1 - 1, by omega⟩ : Fin rk) = ⟨m', by omega⟩ := Fin.ext (Nat.add_sub_cancel m' 1)
        rw [hsplit_sum, hp_step, hidx2]; ring
  have hfull := hid rk (by omega) le_rfl
  have hall : Finset.univ.filter (fun r : Fin rk => r.1 < rk) = Finset.univ := by ext r; simp [r.2]
  rw [hall] at hfull
  have hpart_ge0 : ∀ m : ℕ, (hm : 1 ≤ m) → (hmrk : m ≤ rk) →
      (hm_jump : m = rk ∨ ∃ hlt : m < rk, θ (σθ ⟨m, hlt⟩) < θ (σθ ⟨m - 1, by omega⟩)) →
      0 ≤ partSum m := fun m hm hmrk hjump => by
    let S_H : Finset (Fin rk) := (Finset.univ.filter (fun r : Fin rk => r.1 < m)).image σθ
    have hSH_card : S_H.card = m := by
      rw [Finset.card_image_of_injective _ σθ.injective]
      have heq : Finset.univ.filter (fun r : Fin rk => r.1 < m) =
          Finset.image (Fin.castLEEmb hmrk) Finset.univ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨r.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
      rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hmrk).injective, Finset.card_univ, Fintype.card_fin]
    have hthresh : ∀ h1 ∈ S_H, ∀ h2 ∉ S_H, α_piv h2 - β_piv h2 < α_piv h1 - β_piv h1 := by
      intro h1 hh1 h2 hh2
      obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hh1
      have hr1_lt : r1.1 < m := (Finset.mem_filter.mp hr1).2
      let r2 := σθ.symm h2
      have hr2_ge : m ≤ r2.1 := by
        by_contra hlt; push Not at hlt
        exact hh2 (Finset.mem_image.mpr ⟨r2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, σθ.apply_symm_apply h2⟩)
      rcases hjump with rfl | ⟨hlt_m, hlt_jump⟩
      · exact absurd hr2_ge (not_le.mpr r2.2)
      · have hle1 : θ (σθ ⟨m - 1, by omega⟩) ≤ θ (σθ r1) := hθ_anti (show r1 ≤ ⟨m - 1, by omega⟩ from Nat.le_pred_of_lt hr1_lt)
        have hle2 : θ (σθ r2) ≤ θ (σθ ⟨m, hlt_m⟩) := hθ_anti (show ⟨m, hlt_m⟩ ≤ r2 from hr2_ge)
        have h2_eq : σθ r2 = h2 := σθ.apply_symm_apply h2
        rw [h2_eq] at hle2
        dsimp only [θ] at hle1 hle2 hlt_jump; linarith
    have hcum := hthresh_cum S_H hthresh
    have hLHS : ∑ h ∈ S_H, (c_deg h - d_deg h) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m), (c_deg (σθ r) - d_deg (σθ r)) :=
      Finset.sum_image (fun _ _ _ _ h => σθ.injective h)
    have hRHS : ∑ r : Fin S_H.card, x ⟨r.1, lt_of_lt_of_le r.2 (by simpa using Finset.card_le_univ S_H)⟩ =
        ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m), x r := by
      let e : Fin S_H.card ≃ {r : Fin rk // r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m)} :=
        { toFun := fun a => ⟨⟨a.1, by have := a.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := a.2; omega⟩⟩
          invFun := fun r => ⟨r.1.1, by have := (Finset.mem_filter.mp r.2).2; omega⟩
          left_inv := fun _ => Fin.ext rfl
          right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
      rw [← Finset.sum_coe_sort (Finset.univ.filter (fun r : Fin rk => r.1 < m))]
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hLHS, hRHS] at hcum
    dsimp only [partSum, δ]
    rw [Finset.sum_sub_distrib]; linarith
  have hnonneg : 0 ≤ ∑ r : Fin rk, w_wt r * δ r := by
    rw [hfull]
    refine add_nonneg (mul_nonneg (hΦ_nn _) (hpart_ge0 rk (by omega) le_rfl (Or.inl rfl))) ?_
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases heq : θ (σθ ⟨j.1 + 1, by omega⟩) = θ (σθ ⟨j.1, by omega⟩)
    · have hweq : w_wt ⟨j.1, by omega⟩ = w_wt ⟨j.1 + 1, by omega⟩ := by dsimp only [w_wt]; rw [heq]
      rw [hweq, sub_self, zero_mul]
    · have hlt_jump : θ (σθ ⟨j.1 + 1, by omega⟩) < θ (σθ ⟨j.1, by omega⟩) :=
        lt_of_le_of_ne (hθ_anti (show (⟨j.1, by omega⟩ : Fin rk) ≤ ⟨j.1 + 1, by omega⟩ from Nat.le_succ j.1)) heq
      have hw_ge : 0 ≤ w_wt ⟨j.1, by omega⟩ - w_wt ⟨j.1 + 1, by omega⟩ :=
        sub_nonneg.mpr (hw_anti (show (⟨j.1, by omega⟩ : Fin rk) ≤ ⟨j.1 + 1, by omega⟩ from Nat.le_succ j.1))
      exact mul_nonneg hw_ge (hpart_ge0 (j.1 + 1) (by omega) (by omega) (Or.inr ⟨by omega, hlt_jump⟩))
  have hrew : ∑ r : Fin rk, w_wt r * δ r =
      (∑ r : Fin rk, w_wt r * x r) - ∑ r : Fin rk, w_wt r * (c_deg (σθ r) - d_deg (σθ r)) := by
    simp_rw [δ, mul_sub, Finset.sum_sub_distrib]
  linarith

set_option maxHeartbeats 1200000 in
/-- **General Monotone-Weight HN Bruhat Log-Singular-Value Bound**:
For a single finite-contractive slice `A` and HN filtrations `(hnE, hnF)`, yields a generalized
Bruhat decomposition `(Q_src, Q_tgt, isrc, jtgt, rk, cEmb, dEmb)` together with:
1. the cumulative pivot count formula for `f i j`,
2. strict positivity of the top `rk` squared singular values `singValSq (P.archOp v A) r`, and
3. for EVERY nonnegative monotone weight `Φ : ℝ → ℝ`,
   `∑ r : Fin rk, Φ (θ (σθ r)) * θ (σθ r) ≤ ∑ r : Fin rk, Φ (θ (σθ r)) * x r`. -/
theorem slice_hn_bruhat_weighted_log_bound (P : AdelicPair K D) (A : Matrix (Fin D) (Fin D) K)
    (hfin : P.IsFinContractiveMat A)
    (hnE : HNFiltration P.metricE) (hnF : HNFiltration P.metricF) :
    ∃ (Q_src Q_tgt : Matrix (Fin D) (Fin D) K)
      (isrc : Fin D → Fin hnE.p) (jtgt : Fin D → Fin hnF.p)
      (rk : ℕ) (cEmb dEmb : Fin rk ↪ Fin D),
      IsUnit Q_src.det ∧ IsUnit Q_tgt.det ∧
      Monotone isrc ∧ Monotone jtgt ∧
      (∀ r : Fin (hnE.p + 1), hnE.sub r = Submodule.span K {v | ∃ c : Fin D, (isrc c).1 < r.1 ∧ v = fun u => Q_src u c}) ∧
      (∀ s : Fin (hnF.p + 1), hnF.sub s = Submodule.span K {v | ∃ d : Fin D, (jtgt d).1 < s.1 ∧ v = fun u => Q_tgt u d}) ∧
      (∀ d c : Fin D, (Q_tgt⁻¹ * A * Q_src) d c = if ∃ h : Fin rk, dEmb h = d ∧ cEmb h = c then 1 else 0) ∧
      (∀ (r : Fin (hnE.p + 1)) (s : Fin (hnF.p + 1)),
        ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < r.1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1),
            (Finset.univ.filter fun h : Fin rk => isrc (cEmb h) = i ∧ jtgt (dEmb h) = j).card =
        Module.finrank K (hnE.sub r) -
          Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub s))) ∧
      (∀ (v : InfinitePlace K) (r : Fin rk),
        0 < singValSq (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 (by have := Fintype.card_le_of_injective cEmb cEmb.injective; simpa using this)⟩) ∧
      (∀ (Φ : ℝ → ℝ), (∀ t, 0 ≤ Φ t) → Monotone Φ →
        let θ : Fin rk → ℝ := fun h => hnE.slope_val (isrc (cEmb h)) - hnF.slope_val (jtgt (dEmb h))
        let σθ : Equiv.Perm (Fin rk) := Tuple.sort (fun h : Fin rk => -θ h)
        let hrk : rk ≤ D := by have := Fintype.card_le_of_injective cEmb cEmb.injective; simpa using this
        let x : Fin rk → ℝ := fun r =>
          (1 / 2 : ℝ) * ∑ v : InfinitePlace K, infWeight v * Real.log (singValSq (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hrk⟩)
        ∑ r : Fin rk, Φ (θ (σθ r)) * θ (σθ r) ≤ ∑ r : Fin rk, Φ (θ (σθ r)) * x r) := by
  classical
  obtain ⟨Q_src, Q_tgt, isrc, jtgt0, jtgt, itgt, rk, cEmb, dEmb, hQsrc, hQtgt,
    hisrc_mono, hjtgt_mono, hjtgt0_mono, hitgt_mono,
    hE_src, hF_tgt, hrect_src, hpiv_match, hcEmb_iff, hdEmb_iff, hP⟩ :=
    exists_generalized_bruhat_bases A hnE.sub hnE.bot_eq hnE.top_eq hnE.strictMono.monotone
      hnF.sub hnF.bot_eq hnF.top_eq hnF.strictMono.monotone
  let α_piv : Fin rk → ℝ := fun h => hnE.slope_val (isrc (cEmb h))
  let β_piv : Fin rk → ℝ := fun h => hnF.slope_val (jtgt (dEmb h))
  have hα_anti : ∀ h1 h2 : Fin rk, cEmb h1 ≤ cEmb h2 → α_piv h2 ≤ α_piv h1 := fun h1 h2 hle => by
    have hle' := hisrc_mono hle
    rcases eq_or_lt_of_le hle' with heq | hlt
    · simp [α_piv, heq]
    · exact (hnE.slope_antitone _ _ hlt).le
  have hβ_anti : ∀ h1 h2 : Fin rk, dEmb h1 ≤ dEmb h2 → β_piv h2 ≤ β_piv h1 := fun h1 h2 hle => by
    have hle' := hjtgt_mono hle
    rcases eq_or_lt_of_le hle' with heq | hlt
    · simp [β_piv, heq]
    · exact (hnF.slope_antitone _ _ hlt).le
  obtain ⟨htop_pos, _⟩ := slice_bruhat_threshold_bound P A hfin Q_src Q_tgt hQsrc hQtgt cEmb dEmb hP α_piv β_piv hα_anti hβ_anti
  let U_E : ∀ k : ℕ, k ≤ D → Submodule K (Fin D → K) := fun k hk =>
    LinearMap.range (Matrix.toLin' (Q_src.submatrix id (Fin.castLEEmb hk)))
  let U_F : ∀ k : ℕ, k ≤ D → Submodule K (Fin D → K) := fun k hk =>
    LinearMap.range (Matrix.toLin' (Q_tgt.submatrix id (Fin.castLEEmb hk)))
  let c_deg : Fin rk → ℝ := fun h =>
    deg P.metricE (U_E ((cEmb h).1 + 1) (Nat.succ_le_of_lt (cEmb h).2)) -
    deg P.metricE (U_E (cEmb h).1 (cEmb h).2.le)
  let d_deg : Fin rk → ℝ := fun h =>
    deg P.metricF (U_F ((dEmb h).1 + 1) (Nat.succ_le_of_lt (dEmb h).2)) -
    deg P.metricF (U_F (dEmb h).1 (dEmb h).2.le)
  have hpref_props : ∀ (Q : Matrix (Fin D) (Fin D) K) (hQ : IsUnit Q.det) (k : ℕ) (hk : k ≤ D),
      LinearMap.range (Matrix.toLin' (Q.submatrix id (Fin.castLEEmb hk))) =
        Submodule.span K {v | ∃ c : Fin D, c.1 < k ∧ v = fun u => Q u c} ∧
      Module.finrank K (LinearMap.range (Matrix.toLin' (Q.submatrix id (Fin.castLEEmb hk)))) = k := by
    intro Q hQ k hk
    have hspan : LinearMap.range (Matrix.toLin' (Q.submatrix id (Fin.castLEEmb hk))) =
        Submodule.span K {v | ∃ c : Fin D, c.1 < k ∧ v = fun u => Q u c} := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        have hxeq : Q.submatrix id (Fin.castLEEmb hk) *ᵥ x =
            ∑ j : Fin k, x j • (fun u => Q u ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
          ext u; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.submatrix_apply, id_eq, Fin.castLEEmb_apply]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [Matrix.toLin'_apply, hxeq]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, j.2, rfl⟩)
      · rw [Submodule.span_le]; rintro v ⟨c, hc, rfl⟩
        exact ⟨Pi.single ⟨c.1, hc⟩ 1, by ext u; simp [Matrix.toLin'_apply, Matrix.mulVec_single_one]⟩
    refine ⟨hspan, ?_⟩
    have hinj : Function.Injective (Matrix.toLin' (Q.submatrix id (Fin.castLEEmb hk))) := by
      intro x y hxy
      let x' : Fin D → K := fun j => if hj : j.1 < k then x ⟨j.1, hj⟩ else 0
      let y' : Fin D → K := fun j => if hj : j.1 < k then y ⟨j.1, hj⟩ else 0
      have hEq : Q *ᵥ x' = Q *ᵥ y' := by
        ext u; simp only [Matrix.mulVec, dotProduct]
        have h1 : ∀ z : Fin k → K,
            ∑ j : Fin D, Q u j * (if hj : j.1 < k then z ⟨j.1, hj⟩ else 0) =
            ∑ j : Fin k, Q u ⟨j.1, lt_of_lt_of_le j.2 hk⟩ * z j := fun z => by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin D => j.1 < k)]
          have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin D => ¬ j.1 < k),
              Q u j * (if hj : j.1 < k then z ⟨j.1, hj⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k))
            (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
            (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
        rw [h1 x, h1 y]; exact congrFun hxy u
      have hxy' : x' = y' := by
        have h2 := congrArg (Q⁻¹ *ᵥ ·) hEq
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ] using h2
      ext j; have := congrFun hxy' ⟨j.1, lt_of_lt_of_le j.2 hk⟩; simpa [x', y', j.2] using this
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  let f : Fin hnE.p → Fin hnF.p → ℕ := fun i j =>
    (Finset.univ.filter fun h : Fin rk => isrc (cEmb h) = i ∧ jtgt (dEmb h) = j).card
  have hspan_card : ∀ (Q : Matrix (Fin D) (Fin D) K) (hQ : IsUnit Q.det) (S : Finset (Fin D)),
      Module.finrank K (Submodule.span K {v | ∃ c ∈ S, v = fun u => Q u c}) = S.card := by
    intro Q hQ S
    have hlin : LinearIndependent K (fun c : S => fun u => Q u c.1) := by
      rw [Fintype.linearIndependent_iff]; intro g hg c
      let x : Fin D → K := fun j => if hj : j ∈ S then g ⟨j, hj⟩ else 0
      have hQx : Q *ᵥ x = 0 := by
        ext u; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have h1 : ∑ j : Fin D, Q u j * x j = ∑ j ∈ S, Q u j * x j :=
          (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [x, hj]).symm
        rw [h1, ← Finset.sum_coe_sort S]
        have h2 := congrFun hg u
        simpa [Finset.sum_apply, x, mul_comm] using h2
      have hx0 : x = 0 := by
        have h2 := congrArg (Q⁻¹ *ᵥ ·) hQx
        simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ] using h2
      have := congrFun hx0 c.1; simpa [x, c.2] using this
    have heq : Submodule.span K {v | ∃ c ∈ S, v = fun u => Q u c} =
        Submodule.span K (Set.range (fun c : S => fun u => Q u c.1)) := by
      congr 1; ext v; simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists]
      exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩
    rw [heq, finrank_span_eq_card hlin, Fintype.card_coe]
  have hcum_f : ∀ (r : Fin (hnE.p + 1)) (s : Fin (hnF.p + 1)),
      ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < r.1),
        ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), f i j =
      Module.finrank K (hnE.sub r) -
        Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub s)) := by
    intro r s
    have hdimE : Module.finrank K (hnE.sub r) =
        (Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1)).card := by
      have hsp : hnE.sub r = Submodule.span K {v | ∃ c ∈ Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1), v = fun u => Q_src u c} := by
        rw [hE_src r]; congr 1; ext v; simp
      rw [hsp, hspan_card Q_src hQsrc]
    have hdimRect : Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub s)) =
        (Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1 ∧ (jtgt0 c).1 < s.1 + 1)).card := by
      have hsp : (hnE.sub r ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub s)) =
          Submodule.span K {v | ∃ c ∈ Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1 ∧ (jtgt0 c).1 < s.1 + 1), v = fun u => Q_src u c} := by
        rw [hrect_src r s]; congr 1; ext v; simp [and_assoc]
      rw [hsp, hspan_card Q_src hQsrc]
    rw [hdimE, hdimRect]
    let Aset := Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1)
    let Bset := Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1 ∧ (jtgt0 c).1 < s.1 + 1)
    let Cset := Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1 ∧ s.1 + 1 ≤ (jtgt0 c).1)
    have hBsub : Bset ⊆ Aset := fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2.1⟩
    have hCeq : Aset \ Bset = Cset := by
      ext c; simp only [Aset, Bset, Cset, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [← Finset.card_sdiff_of_subset hBsub, hCeq]
    let Hset := Finset.univ.filter (fun h : Fin rk => (isrc (cEmb h)).1 < r.1 ∧ s.1 ≤ (jtgt (dEmb h)).1)
    have hbij : Hset.image cEmb = Cset := by
      ext c; simp only [Hset, Cset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, ⟨hi, hj⟩, rfl⟩
        have hm := hpiv_match h; exact ⟨hi, by omega⟩
      · rintro ⟨hi, hj0⟩
        obtain ⟨h, rfl⟩ := (hcEmb_iff c).mpr (by omega)
        have hm := hpiv_match h; exact ⟨h, ⟨hi, by omega⟩, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ cEmb.injective]
    simp_rw [f, Finset.card_eq_sum_ones, Finset.sum_filter]
    have hswap2 : ∑ i : Fin hnE.p, (if i.1 < r.1 then ∑ j : Fin hnF.p, (if s.1 ≤ j.1 then
        ∑ h : Fin rk, (if isrc (cEmb h) = i ∧ jtgt (dEmb h) = j then 1 else 0) else 0) else 0) =
        ∑ h : Fin rk, ∑ i : Fin hnE.p, ∑ j : Fin hnF.p,
          if i.1 < r.1 ∧ s.1 ≤ j.1 ∧ isrc (cEmb h) = i ∧ jtgt (dEmb h) = j then 1 else 0 := by
      have h1 : ∀ i : Fin hnE.p,
          (if i.1 < r.1 then ∑ j : Fin hnF.p, (if s.1 ≤ j.1 then
            ∑ h : Fin rk, (if isrc (cEmb h) = i ∧ jtgt (dEmb h) = j then 1 else 0) else 0) else 0) =
          ∑ h : Fin rk, ∑ j : Fin hnF.p,
            if i.1 < r.1 ∧ s.1 ≤ j.1 ∧ isrc (cEmb h) = i ∧ jtgt (dEmb h) = j then 1 else 0 := fun i => by
        by_cases hi : i.1 < r.1
        · rw [if_pos hi]
          have hpush : ∀ j : Fin hnF.p,
              (if s.1 ≤ j.1 then ∑ h : Fin rk, (if isrc (cEmb h) = i ∧ jtgt (dEmb h) = j then 1 else 0) else 0) =
              ∑ h : Fin rk, if i.1 < r.1 ∧ s.1 ≤ j.1 ∧ isrc (cEmb h) = i ∧ jtgt (dEmb h) = j then 1 else 0 := fun j => by
            by_cases hj : s.1 ≤ j.1 <;> simp [hi, hj]
          simp_rw [hpush]; exact Finset.sum_comm
        · rw [if_neg hi]; symm
          exact Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun j _ => by simp [hi]
      simp_rw [h1]; exact Finset.sum_comm
    rw [hswap2]
    dsimp only [Hset]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single (isrc (cEmb h))]
    · rw [Finset.sum_eq_single (jtgt (dEmb h))]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  refine ⟨Q_src, Q_tgt, isrc, jtgt, rk, cEmb, dEmb, hQsrc, hQtgt, hisrc_mono, hjtgt_mono,
    hE_src, hF_tgt, hP, hcum_f, htop_pos, ?_⟩
  intro Φ hΦ_nn hΦ_mono θ σθ hrk x
  have hwt := slice_bruhat_weighted_log_bound P A hfin Q_src Q_tgt hQsrc hQtgt cEmb dEmb hP α_piv β_piv hα_anti hβ_anti Φ hΦ_nn hΦ_mono
  have hsrc_err : 0 ≤ ∑ h : Fin rk, Φ (α_piv h - β_piv h) * (c_deg h - α_piv h) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun h : Fin rk => isrc (cEmb h)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_nonneg fun i _ => ?_
    have hlayer_range : ∀ c : Fin D, isrc c = i ↔
        Module.finrank K (hnE.sub i.castSucc) ≤ c.1 ∧ c.1 < Module.finrank K (hnE.sub i.succ) := by
      have hcard_lt : ∀ r : Fin (hnE.p + 1), (Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1)).card =
          Module.finrank K (hnE.sub r) := fun r => by
        have hsp : hnE.sub r = Submodule.span K {v | ∃ c ∈ Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1), v = fun u => Q_src u c} := by
          rw [hE_src r]; congr 1; ext v; simp
        rw [hsp, hspan_card Q_src hQsrc]
      have hiff_lt : ∀ (r : Fin (hnE.p + 1)) (c : Fin D), (isrc c).1 < r.1 ↔ c.1 < Module.finrank K (hnE.sub r) := fun r c => by
        let S := Finset.univ.filter (fun x : Fin D => (isrc x).1 < r.1)
        have hdown : ∀ x y : Fin D, y ∈ S → x ≤ y → x ∈ S := fun x y hy hxy =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_of_le_of_lt (hisrc_mono hxy) (Finset.mem_filter.mp hy).2⟩
        have hSeq : S = Finset.univ.filter (fun x : Fin D => x.1 < S.card) := by
          by_contra hne
          have hnot_sub : ¬ S ⊆ Finset.univ.filter (fun x : Fin D => x.1 < S.card) := fun hsub => by
            have hle : (Finset.univ.filter (fun x : Fin D => x.1 < S.card)).card ≤ S.card := by
              have hSc : S.card ≤ D := by simpa using Finset.card_le_univ S
              have heq : Finset.univ.filter (fun x : Fin D => x.1 < S.card) =
                  Finset.image (Fin.castLEEmb hSc) Finset.univ := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun h => ⟨⟨x.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
              rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hSc).injective, Finset.card_univ, Fintype.card_fin]
            exact hne (Finset.eq_of_subset_of_card_le hsub hle)
          rw [Finset.subset_iff] at hnot_sub; push Not at hnot_sub
          obtain ⟨y, hyS, hy_ge⟩ := hnot_sub
          have hy_ge' : S.card ≤ y.1 := by simpa using hy_ge
          have hsub_le : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) ⊆ S := fun x hx =>
            hdown x y hyS (Finset.mem_filter.mp hx).2
          have hcard_le := Finset.card_le_card hsub_le
          have hcard_y : (Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1)).card = y.1 + 1 := by
            have hy1 : y.1 + 1 ≤ D := y.2
            have heq : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) =
                Finset.image (Fin.castLEEmb hy1) Finset.univ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun h => ⟨⟨x.1, by omega⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact Nat.le_of_lt_succ a.2⟩
            rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hy1).injective, Finset.card_univ, Fintype.card_fin]
          omega
        rw [← hcard_lt r]
        have hmem := Finset.ext_iff.mp hSeq c
        simpa [S] using hmem
      intro c
      have h1 := hiff_lt i.castSucc c
      have h2 := hiff_lt i.succ c
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      constructor
      · intro heq; rw [heq] at h1 h2; omega
      · intro ⟨hlo, hhi⟩; exact Fin.ext (by omega)
    have hE_eq_U : ∀ r : Fin (hnE.p + 1), hnE.sub r =
        U_E (Module.finrank K (hnE.sub r)) (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnE.sub r)) := fun r => by
      have hcard_lt : (Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1)).card = Module.finrank K (hnE.sub r) := by
        have hsp : hnE.sub r = Submodule.span K {v | ∃ c ∈ Finset.univ.filter (fun c : Fin D => (isrc c).1 < r.1), v = fun u => Q_src u c} := by
          rw [hE_src r]; congr 1; ext v; simp
        rw [hsp, hspan_card Q_src hQsrc]
      have hiff : ∀ c : Fin D, (isrc c).1 < r.1 ↔ c.1 < Module.finrank K (hnE.sub r) := fun c => by
        have hdown : ∀ x y : Fin D, (isrc y).1 < r.1 → x ≤ y → (isrc x).1 < r.1 := fun x y hy hxy =>
          lt_of_le_of_lt (hisrc_mono hxy) hy
        by_contra hne
        let S := Finset.univ.filter (fun x : Fin D => (isrc x).1 < r.1)
        have hSeq : S = Finset.univ.filter (fun x : Fin D => x.1 < S.card) := by
          by_contra hneS
          have hnot_sub : ¬ S ⊆ Finset.univ.filter (fun x : Fin D => x.1 < S.card) := fun hsub => by
            have hle : (Finset.univ.filter (fun x : Fin D => x.1 < S.card)).card ≤ S.card := by
              have hSc : S.card ≤ D := by simpa using Finset.card_le_univ S
              have heq : Finset.univ.filter (fun x : Fin D => x.1 < S.card) =
                  Finset.image (Fin.castLEEmb hSc) Finset.univ := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun h => ⟨⟨x.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
              rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hSc).injective, Finset.card_univ, Fintype.card_fin]
            exact hneS (Finset.eq_of_subset_of_card_le hsub hle)
          rw [Finset.subset_iff] at hnot_sub; push Not at hnot_sub
          obtain ⟨y, hyS, hy_ge⟩ := hnot_sub
          have hy_ge' : S.card ≤ y.1 := by simpa using hy_ge
          have hsub_le : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) ⊆ S := fun x hx =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hdown x y (Finset.mem_filter.mp hyS).2 (Finset.mem_filter.mp hx).2⟩
          have hcard_le := Finset.card_le_card hsub_le
          have hcard_y : (Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1)).card = y.1 + 1 := by
            have hy1 : y.1 + 1 ≤ D := y.2
            have heq : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) =
                Finset.image (Fin.castLEEmb hy1) Finset.univ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun h => ⟨⟨x.1, by omega⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact Nat.le_of_lt_succ a.2⟩
            rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hy1).injective, Finset.card_univ, Fintype.card_fin]
          omega
        have hmem := Finset.ext_iff.mp hSeq c
        rw [hcard_lt] at hmem; exact hne (by simpa [S] using hmem)
      conv_lhs => rw [hE_src r]
      conv_rhs => dsimp only [U_E]; rw [(hpref_props Q_src hQsrc _ _).1]
      congr 1; ext v; simp [hiff]
    let k_lo := Module.finrank K (hnE.sub i.castSucc)
    let k_hi := Module.finrank K (hnE.sub i.succ)
    have hk_hi_le : k_hi ≤ D := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnE.sub i.succ)
    have hk_lo_lt : k_lo < k_hi := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (Fin.castSucc_lt_succ (i := i)))
    let fibI := Finset.univ.filter (fun h : Fin rk => isrc (cEmb h) = i)
    by_cases hfib_emp : fibI = ∅
    · change 0 ≤ ∑ h ∈ fibI, _; rw [hfib_emp, Finset.sum_empty]
    · have hfib_ne : fibI.Nonempty := Finset.nonempty_iff_ne_empty.mpr hfib_emp
      obtain ⟨h0, hh0_mem, hh0_min⟩ := fibI.exists_min_image cEmb hfib_ne
      let m0 : ℕ := (cEmb h0).1
      have hm0_ge : k_lo ≤ m0 := ((hlayer_range (cEmb h0)).mp (Finset.mem_filter.mp hh0_mem).2).1
      have hm0_lt : m0 < k_hi := ((hlayer_range (cEmb h0)).mp (Finset.mem_filter.mp hh0_mem).2).2
      have hterm_img : fibI.image cEmb = Finset.univ.filter (fun c : Fin D => m0 ≤ c.1 ∧ c.1 < k_hi) := by
        ext c; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, fibI]
        constructor
        · rintro ⟨h, hi, rfl⟩
          exact ⟨hh0_min h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩), ((hlayer_range _).mp hi).2⟩
        · rintro ⟨hge, hlt⟩
          have hic : isrc c = i := (hlayer_range c).mpr ⟨le_trans hm0_ge hge, hlt⟩
          have hpos : 0 < (jtgt0 c).1 := by
            have h0pos := (hpiv_match h0).1
            have hmono := hjtgt0_mono (cEmb h0) c ((Finset.mem_filter.mp hh0_mem).2.trans hic.symm) hge
            exact lt_of_lt_of_le h0pos hmono
          obtain ⟨h, rfl⟩ := (hcEmb_iff c).mpr hpos
          exact ⟨h, hic, rfl⟩
      let δE : Fin D → ℝ := fun c =>
        (deg P.metricE (U_E (c.1 + 1) (Nat.succ_le_of_lt c.2)) - deg P.metricE (U_E c.1 c.2.le)) - hnE.slope_val i
      have htail_ge0 : ∀ (m : ℕ) (hm_lo : k_lo ≤ m) (hm_hi : m ≤ k_hi),
          0 ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin D => m ≤ c.1 ∧ c.1 < k_hi), δE c := by
        intro m hm_lo hm_hi
        have htele : ∑ c ∈ Finset.univ.filter (fun c : Fin D => m ≤ c.1 ∧ c.1 < k_hi), δE c =
            (deg P.metricE (U_E k_hi hk_hi_le) - deg P.metricE (U_E m (hm_hi.trans hk_hi_le))) -
              hnE.slope_val i * ((k_hi : ℝ) - (m : ℝ)) := by
          have hind : ∀ d : ℕ, ∀ (m' : ℕ) (hm' : m' + d = k_hi),
              ∑ c ∈ Finset.univ.filter (fun c : Fin D => m' ≤ c.1 ∧ c.1 < k_hi), δE c =
                (deg P.metricE (U_E k_hi hk_hi_le) - deg P.metricE (U_E m' (by omega))) -
                  hnE.slope_val i * ((k_hi : ℝ) - (m' : ℝ)) := by
            intro d; induction d with
            | zero =>
              intro m' hm'
              have hm'eq : m' = k_hi := by omega
              subst hm'eq
              have hemp : Finset.univ.filter (fun c : Fin D => k_hi ≤ c.1 ∧ c.1 < k_hi) = ∅ := by
                ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
              rw [hemp, Finset.sum_empty]; ring
            | succ d' ih =>
              intro m' hm'
              let c0 : Fin D := ⟨m', by omega⟩
              have hfilt : Finset.univ.filter (fun c : Fin D => m' ≤ c.1 ∧ c.1 < k_hi) =
                  insert c0 (Finset.univ.filter (fun c : Fin D => m' + 1 ≤ c.1 ∧ c.1 < k_hi)) := by
                ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c0]; omega
              have hnot : c0 ∉ Finset.univ.filter (fun c : Fin D => m' + 1 ≤ c.1 ∧ c.1 < k_hi) := by simp [c0]
              rw [hfilt, Finset.sum_insert hnot, ih (m' + 1) (by omega)]
              dsimp only [δE, c0]; push_cast; ring
          exact hind (k_hi - m) m (by omega)
        rw [htele, ← hE_eq_U i.succ]
        have hlo_sub : hnE.sub i.castSucc ≤ U_E m (hm_hi.trans hk_hi_le) := by
          rw [hE_eq_U i.castSucc]; dsimp only [U_E]
          rw [(hpref_props Q_src hQsrc _ _).1, (hpref_props Q_src hQsrc _ _).1]
          exact Submodule.span_mono fun v ⟨c, hc, hv⟩ => ⟨c, lt_of_lt_of_le hc hm_lo, hv⟩
        have hhi_sub : U_E m (hm_hi.trans hk_hi_le) ≤ hnE.sub i.succ := by
          rw [hE_eq_U i.succ]; dsimp only [U_E]
          rw [(hpref_props Q_src hQsrc _ _).1, (hpref_props Q_src hQsrc _ _).1]
          exact Submodule.span_mono fun v ⟨c, hc, hv⟩ => ⟨c, lt_of_lt_of_le hc hm_hi, hv⟩
        have hsemi := hnE.layer_semistable i (U_E m (hm_hi.trans hk_hi_le)) hlo_sub hhi_sub
        rw [(hpref_props Q_src hQsrc m (hm_hi.trans hk_hi_le)).2] at hsemi
        dsimp only [k_hi] at hsemi ⊢
        linarith
      let W : ℕ → ℝ := fun idx =>
        if h : idx < D then
          let c : Fin D := ⟨idx, h⟩
          if hpos : 0 < (jtgt0 c).1 then
            Φ (hnE.slope_val i - hnF.slope_val ⟨(jtgt0 c).1 - 1, by have := (jtgt0 c).2; omega⟩)
          else 0
        else 0
      have hW_nn : ∀ m : ℕ, m0 ≤ m → m < k_hi → 0 ≤ W m := fun m hm1 hm2 => by
        have hmD : m < D := lt_of_lt_of_le hm2 hk_hi_le
        have hmem : (⟨m, hmD⟩ : Fin D) ∈ fibI.image cEmb := by rw [hterm_img]; simp [hm1, hm2]
        obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hmem
        have hpos : 0 < (jtgt0 ⟨m, hmD⟩).1 := hh ▸ (hpiv_match h).1
        dsimp only [W]; rw [dif_pos hmD, dif_pos hpos]; exact hΦ_nn _
      have hW_mono : ∀ m1 m2 : ℕ, m0 ≤ m1 → m1 ≤ m2 → m2 < k_hi → W m1 ≤ W m2 := fun m1 m2 hm0 h12 hm2 => by
        have h1D : m1 < D := by omega
        have h2D : m2 < D := by omega
        have hc1 : isrc ⟨m1, h1D⟩ = i := (hlayer_range _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
        have hc2 : isrc ⟨m2, h2D⟩ = i := (hlayer_range _).mpr ⟨by dsimp only; omega, hm2⟩
        have hpos1 : 0 < (jtgt0 ⟨m1, h1D⟩).1 := by
          have hmem : (⟨m1, h1D⟩ : Fin D) ∈ fibI.image cEmb := by rw [hterm_img]; simp [hm0, show m1 < k_hi by omega]
          obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hmem; exact hh ▸ (hpiv_match h).1
        have hpos2 : 0 < (jtgt0 ⟨m2, h2D⟩).1 := by
          have hmem : (⟨m2, h2D⟩ : Fin D) ∈ fibI.image cEmb := by rw [hterm_img]; simp [show m0 ≤ m2 by omega, hm2]
          obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hmem; exact hh ▸ (hpiv_match h).1
        have hj_le : jtgt0 ⟨m1, h1D⟩ ≤ jtgt0 ⟨m2, h2D⟩ := hjtgt0_mono _ _ (hc1.trans hc2.symm) h12
        dsimp only [W]; rw [dif_pos h1D, dif_pos hpos1, dif_pos h2D, dif_pos hpos2]
        refine hΦ_mono ?_
        have hjj : (⟨(jtgt0 ⟨m1, h1D⟩).1 - 1, by have := (jtgt0 ⟨m1, h1D⟩).2; omega⟩ : Fin hnF.p) ≤
            ⟨(jtgt0 ⟨m2, h2D⟩).1 - 1, by have := (jtgt0 ⟨m2, h2D⟩).2; omega⟩ := by
          show (jtgt0 ⟨m1, h1D⟩).1 - 1 ≤ (jtgt0 ⟨m2, h2D⟩).1 - 1; omega
        rcases eq_or_lt_of_le hjj with heq | hlt
        · rw [heq]
        · linarith [hnF.slope_antitone _ _ hlt]
      have hfib_rew : ∑ h ∈ fibI, Φ (α_piv h - β_piv h) * (c_deg h - α_piv h) =
          ∑ c ∈ Finset.univ.filter (fun c : Fin D => m0 ≤ c.1 ∧ c.1 < k_hi), W c.1 * δE c := by
        rw [← hterm_img, Finset.sum_image (fun _ _ _ _ h => cEmb.injective h)]
        refine Finset.sum_congr rfl fun h hh => ?_
        have hi : isrc (cEmb h) = i := (Finset.mem_filter.mp hh).2
        have hpm := hpiv_match h
        have hjeq : (⟨(jtgt0 (cEmb h)).1 - 1, by have := (jtgt0 (cEmb h)).2; omega⟩ : Fin hnF.p) = jtgt (dEmb h) :=
          Fin.ext (by dsimp; omega)
        dsimp only [W, α_piv, β_piv, δE, c_deg]
        rw [dif_pos (cEmb h).2]
        simp only [Fin.eta]
        rw [dif_pos hpm.1]
        simp only [hi, ← hjeq]
      rw [hfib_rew]
      have hid : ∀ n : ℕ, ∀ m : ℕ, m + (n + 1) = k_hi →
          ∑ c ∈ Finset.univ.filter (fun c : Fin D => m ≤ c.1 ∧ c.1 < k_hi), W c.1 * δE c =
            W m * (∑ c ∈ Finset.univ.filter (fun c : Fin D => m ≤ c.1 ∧ c.1 < k_hi), δE c) +
            ∑ t ∈ Finset.range n,
              (W (m + t + 1) - W (m + t)) *
                (∑ c ∈ Finset.univ.filter (fun c : Fin D => m + t + 1 ≤ c.1 ∧ c.1 < k_hi), δE c) := by
        intro n
        induction n with
        | zero =>
          intro m hm
          have hfilt : Finset.univ.filter (fun c : Fin D => m ≤ c.1 ∧ c.1 < k_hi) = {⟨m, by omega⟩} := by
            ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
          simp [hfilt]
        | succ n' ih =>
          intro m hm
          let c0 : Fin D := ⟨m, by omega⟩
          have hfilt : Finset.univ.filter (fun c : Fin D => m ≤ c.1 ∧ c.1 < k_hi) =
              insert c0 (Finset.univ.filter (fun c : Fin D => m + 1 ≤ c.1 ∧ c.1 < k_hi)) := by
            ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, c0]; omega
          have hnot : c0 ∉ Finset.univ.filter (fun c : Fin D => m + 1 ≤ c.1 ∧ c.1 < k_hi) := by simp [c0]
          rw [hfilt, Finset.sum_insert hnot, Finset.sum_insert hnot, ih (m + 1) (by omega), Finset.sum_range_succ']
          have hshift : ∑ t ∈ Finset.range n',
              (W (m + (t + 1) + 1) - W (m + (t + 1))) *
                (∑ c ∈ Finset.univ.filter (fun c : Fin D => m + (t + 1) + 1 ≤ c.1 ∧ c.1 < k_hi), δE c) =
              ∑ t ∈ Finset.range n',
                (W (m + 1 + t + 1) - W (m + 1 + t)) *
                  (∑ c ∈ Finset.univ.filter (fun c : Fin D => m + 1 + t + 1 ≤ c.1 ∧ c.1 < k_hi), δE c) :=
            Finset.sum_congr rfl fun t _ => by
              have h1 : m + (t + 1) + 1 = m + 1 + t + 1 := by omega
              have h2 : m + (t + 1) = m + 1 + t := by omega
              rw [h1, h2]
          rw [hshift]; simp only [add_zero, c0]; ring
      rw [hid (k_hi - m0 - 1) m0 (by omega)]
      refine add_nonneg (mul_nonneg (hW_nn m0 le_rfl hm0_lt) (htail_ge0 m0 hm0_ge hm0_lt.le)) ?_
      refine Finset.sum_nonneg fun t ht => ?_
      have ht_lt : t < k_hi - m0 - 1 := Finset.mem_range.mp ht
      exact mul_nonneg (sub_nonneg.mpr (hW_mono (m0 + t) (m0 + t + 1) (by omega) (by omega) (by omega)))
        (htail_ge0 (m0 + t + 1) (by omega) (by omega))
  have htgt_err : 0 ≤ ∑ h : Fin rk, Φ (α_piv h - β_piv h) * (β_piv h - d_deg h) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun h : Fin rk => jtgt (dEmb h)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_nonneg fun j _ => ?_
    have hlayer_range : ∀ d : Fin D, jtgt d = j ↔
        Module.finrank K (hnF.sub j.castSucc) ≤ d.1 ∧ d.1 < Module.finrank K (hnF.sub j.succ) := by
      have hcard_lt : ∀ s : Fin (hnF.p + 1), (Finset.univ.filter (fun d : Fin D => (jtgt d).1 < s.1)).card =
          Module.finrank K (hnF.sub s) := fun s => by
        have hsp : hnF.sub s = Submodule.span K {v | ∃ d ∈ Finset.univ.filter (fun d : Fin D => (jtgt d).1 < s.1), v = fun u => Q_tgt u d} := by
          rw [hF_tgt s]; congr 1; ext v; simp
        rw [hsp, hspan_card Q_tgt hQtgt]
      have hiff_lt : ∀ (s : Fin (hnF.p + 1)) (d : Fin D), (jtgt d).1 < s.1 ↔ d.1 < Module.finrank K (hnF.sub s) := fun s d => by
        let S := Finset.univ.filter (fun x : Fin D => (jtgt x).1 < s.1)
        have hdown : ∀ x y : Fin D, y ∈ S → x ≤ y → x ∈ S := fun x y hy hxy =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_of_le_of_lt (hjtgt_mono hxy) (Finset.mem_filter.mp hy).2⟩
        have hSeq : S = Finset.univ.filter (fun x : Fin D => x.1 < S.card) := by
          by_contra hne
          have hnot_sub : ¬ S ⊆ Finset.univ.filter (fun x : Fin D => x.1 < S.card) := fun hsub => by
            have hle : (Finset.univ.filter (fun x : Fin D => x.1 < S.card)).card ≤ S.card := by
              have hSc : S.card ≤ D := by simpa using Finset.card_le_univ S
              have heq : Finset.univ.filter (fun x : Fin D => x.1 < S.card) =
                  Finset.image (Fin.castLEEmb hSc) Finset.univ := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun h => ⟨⟨x.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
              rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hSc).injective, Finset.card_univ, Fintype.card_fin]
            exact hne (Finset.eq_of_subset_of_card_le hsub hle)
          rw [Finset.subset_iff] at hnot_sub; push Not at hnot_sub
          obtain ⟨y, hyS, hy_ge⟩ := hnot_sub
          have hy_ge' : S.card ≤ y.1 := by simpa using hy_ge
          have hsub_le : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) ⊆ S := fun x hx =>
            hdown x y hyS (Finset.mem_filter.mp hx).2
          have hcard_le := Finset.card_le_card hsub_le
          have hcard_y : (Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1)).card = y.1 + 1 := by
            have hy1 : y.1 + 1 ≤ D := y.2
            have heq : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) =
                Finset.image (Fin.castLEEmb hy1) Finset.univ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun h => ⟨⟨x.1, by omega⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact Nat.le_of_lt_succ a.2⟩
            rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hy1).injective, Finset.card_univ, Fintype.card_fin]
          omega
        rw [← hcard_lt s]
        have hmem := Finset.ext_iff.mp hSeq d
        simpa [S] using hmem
      intro d
      have h1 := hiff_lt j.castSucc d
      have h2 := hiff_lt j.succ d
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      constructor
      · intro heq; rw [heq] at h1 h2; omega
      · intro ⟨hlo, hhi⟩; exact Fin.ext (by omega)
    have hF_eq_U : ∀ s : Fin (hnF.p + 1), hnF.sub s =
        U_F (Module.finrank K (hnF.sub s)) (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnF.sub s)) := fun s => by
      have hcard_lt : (Finset.univ.filter (fun d : Fin D => (jtgt d).1 < s.1)).card = Module.finrank K (hnF.sub s) := by
        have hsp : hnF.sub s = Submodule.span K {v | ∃ d ∈ Finset.univ.filter (fun d : Fin D => (jtgt d).1 < s.1), v = fun u => Q_tgt u d} := by
          rw [hF_tgt s]; congr 1; ext v; simp
        rw [hsp, hspan_card Q_tgt hQtgt]
      have hiff : ∀ d : Fin D, (jtgt d).1 < s.1 ↔ d.1 < Module.finrank K (hnF.sub s) := fun d => by
        let S := Finset.univ.filter (fun x : Fin D => (jtgt x).1 < s.1)
        have hdown : ∀ x y : Fin D, y ∈ S → x ≤ y → x ∈ S := fun x y hy hxy =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_of_le_of_lt (hjtgt_mono hxy) (Finset.mem_filter.mp hy).2⟩
        have hSeq : S = Finset.univ.filter (fun x : Fin D => x.1 < S.card) := by
          by_contra hne
          have hnot_sub : ¬ S ⊆ Finset.univ.filter (fun x : Fin D => x.1 < S.card) := fun hsub => by
            have hle : (Finset.univ.filter (fun x : Fin D => x.1 < S.card)).card ≤ S.card := by
              have hSc : S.card ≤ D := by simpa using Finset.card_le_univ S
              have heq : Finset.univ.filter (fun x : Fin D => x.1 < S.card) =
                  Finset.image (Fin.castLEEmb hSc) Finset.univ := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun h => ⟨⟨x.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
              rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hSc).injective, Finset.card_univ, Fintype.card_fin]
            exact hne (Finset.eq_of_subset_of_card_le hsub hle)
          rw [Finset.subset_iff] at hnot_sub; push Not at hnot_sub
          obtain ⟨y, hyS, hy_ge⟩ := hnot_sub
          have hy_ge' : S.card ≤ y.1 := by simpa using hy_ge
          have hsub_le : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) ⊆ S := fun x hx =>
            hdown x y hyS (Finset.mem_filter.mp hx).2
          have hcard_le := Finset.card_le_card hsub_le
          have hcard_y : (Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1)).card = y.1 + 1 := by
            have hy1 : y.1 + 1 ≤ D := y.2
            have heq : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) =
                Finset.image (Fin.castLEEmb hy1) Finset.univ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun h => ⟨⟨x.1, by omega⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact Nat.le_of_lt_succ a.2⟩
            rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hy1).injective, Finset.card_univ, Fintype.card_fin]
          omega
        rw [← hcard_lt]
        have hmem := Finset.ext_iff.mp hSeq d
        simpa [S] using hmem
      conv_lhs => rw [hF_tgt s]
      conv_rhs => dsimp only [U_F]; rw [(hpref_props Q_tgt hQtgt _ _).1]
      congr 1; ext v; simp [hiff]
    let k_lo := Module.finrank K (hnF.sub j.castSucc)
    let k_hi := Module.finrank K (hnF.sub j.succ)
    have hk_hi_le : k_hi ≤ D := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnF.sub j.succ)
    have hk_lo_lt : k_lo < k_hi := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (Fin.castSucc_lt_succ (i := j)))
    let fibJ := Finset.univ.filter (fun h : Fin rk => jtgt (dEmb h) = j)
    by_cases hfib_emp : fibJ = ∅
    · change 0 ≤ ∑ h ∈ fibJ, _; rw [hfib_emp, Finset.sum_empty]
    · have hfib_ne : fibJ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hfib_emp
      obtain ⟨h1, hh1_mem, hh1_max⟩ := fibJ.exists_max_image dEmb hfib_ne
      let m1 : ℕ := (dEmb h1).1 + 1
      have hm1_gt : k_lo < m1 := by
        have := ((hlayer_range (dEmb h1)).mp (Finset.mem_filter.mp hh1_mem).2).1; omega
      have hm1_le : m1 ≤ k_hi := by
        have := ((hlayer_range (dEmb h1)).mp (Finset.mem_filter.mp hh1_mem).2).2; omega
      have hinit_img : fibJ.image dEmb = Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < m1) := by
        ext d; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, fibJ]
        constructor
        · rintro ⟨h, hj, rfl⟩
          exact ⟨((hlayer_range _).mp hj).1, Nat.lt_succ_of_le (hh1_max h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))⟩
        · rintro ⟨hlo, hlt⟩
          have hjd : jtgt d = j := (hlayer_range d).mpr ⟨hlo, lt_of_lt_of_le hlt hm1_le⟩
          have hit_lt : (itgt d).1 < hnE.p := by
            have h1lt : (itgt (dEmb h1)).1 < hnE.p := (hdEmb_iff (dEmb h1)).mp ⟨h1, rfl⟩
            have hle : d ≤ dEmb h1 := Nat.le_of_lt_succ hlt
            have hmono := hitgt_mono d (dEmb h1) (hjd.trans (Finset.mem_filter.mp hh1_mem).2.symm) hle
            exact lt_of_le_of_lt hmono h1lt
          obtain ⟨h, rfl⟩ := (hdEmb_iff d).mpr hit_lt
          exact ⟨h, hjd, rfl⟩
      let δF : Fin D → ℝ := fun d =>
        hnF.slope_val j - (deg P.metricF (U_F (d.1 + 1) (Nat.succ_le_of_lt d.2)) - deg P.metricF (U_F d.1 d.2.le))
      have hinit_ge0 : ∀ (m : ℕ) (hm_lo : k_lo ≤ m) (hm_hi : m ≤ k_hi),
          0 ≤ ∑ d ∈ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < m), δF d := by
        intro m hm_lo hm_hi
        have htele : ∑ d ∈ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < m), δF d =
            hnF.slope_val j * ((m : ℝ) - (k_lo : ℝ)) -
              (deg P.metricF (U_F m (hm_hi.trans hk_hi_le)) - deg P.metricF (U_F k_lo (hk_lo_lt.le.trans hk_hi_le))) := by
          have hind : ∀ t : ℕ, ∀ (m' : ℕ) (hm' : k_lo + t = m') (hm'_hi : m' ≤ k_hi),
              ∑ d ∈ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < m'), δF d =
                hnF.slope_val j * ((m' : ℝ) - (k_lo : ℝ)) -
                  (deg P.metricF (U_F m' (hm'_hi.trans hk_hi_le)) - deg P.metricF (U_F k_lo (hk_lo_lt.le.trans hk_hi_le))) := by
            intro t; induction t with
            | zero =>
              intro m' hm' hm'_hi
              have heq : m' = k_lo := by omega
              subst heq
              have hemp : Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo) = ∅ := by
                ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
              rw [hemp, Finset.sum_empty]; ring
            | succ t' ih =>
              intro m' hm' hm'_hi
              let d0 : Fin D := ⟨k_lo + t', by omega⟩
              have hfilt : Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < m') =
                  insert d0 (Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + t')) := by
                ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, d0]; omega
              have hnot : d0 ∉ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + t') := by simp [d0]
              rw [hfilt, Finset.sum_insert hnot, ih (k_lo + t') rfl (by omega)]
              have hm'eq : d0.1 + 1 = m' := by dsimp only [d0]; omega
              have hU_eq : U_F (d0.1 + 1) (Nat.succ_le_of_lt d0.2) = U_F m' (hm'_hi.trans hk_hi_le) := by
                congr 1
              dsimp only [δF]; rw [hU_eq]
              have hcast : (m' : ℝ) = (k_lo : ℝ) + (t' : ℝ) + 1 := by exact_mod_cast hm'.symm
              have hcast2 : ((k_lo + t' : ℕ) : ℝ) = (k_lo : ℝ) + (t' : ℝ) := by push_cast; ring
              rw [hcast, hcast2]; ring
          exact hind (m - k_lo) m (by omega) hm_hi
        rw [htele, ← hF_eq_U j.castSucc]
        have hlo_sub : hnF.sub j.castSucc ≤ U_F m (hm_hi.trans hk_hi_le) := by
          rw [hF_eq_U j.castSucc]; dsimp only [U_F]
          rw [(hpref_props Q_tgt hQtgt _ _).1, (hpref_props Q_tgt hQtgt _ _).1]
          exact Submodule.span_mono fun v ⟨d, hd, hv⟩ => ⟨d, lt_of_lt_of_le hd hm_lo, hv⟩
        have hhi_sub : U_F m (hm_hi.trans hk_hi_le) ≤ hnF.sub j.succ := by
          rw [hF_eq_U j.succ]; dsimp only [U_F]
          rw [(hpref_props Q_tgt hQtgt _ _).1, (hpref_props Q_tgt hQtgt _ _).1]
          exact Submodule.span_mono fun v ⟨d, hd, hv⟩ => ⟨d, lt_of_lt_of_le hd hm_hi, hv⟩
        have hsemi := hnF.layer_semistable j (U_F m (hm_hi.trans hk_hi_le)) hlo_sub hhi_sub
        rw [(hpref_props Q_tgt hQtgt m (hm_hi.trans hk_hi_le)).2] at hsemi
        have htot_eq : deg P.metricF (hnF.sub j.succ) - deg P.metricF (hnF.sub j.castSucc) =
            hnF.slope_val j * ((k_hi : ℝ) - (k_lo : ℝ)) := by
          have hs := hnF.slope_eq j; unfold quotSlope at hs
          dsimp only [k_hi, k_lo]
          have hpos : (0 : ℝ) < (Module.finrank K (hnF.sub j.succ) : ℝ) - (Module.finrank K (hnF.sub j.castSucc) : ℝ) := by
            have : (Module.finrank K (hnF.sub j.castSucc) : ℝ) < (Module.finrank K (hnF.sub j.succ) : ℝ) := by exact_mod_cast hk_lo_lt
            linarith
          rw [hs]; field_simp [hpos.ne']
        dsimp only [k_hi, k_lo] at hsemi htot_eq ⊢
        linarith
      let W : ℕ → ℝ := fun idx =>
        if h : idx < D then
          let d : Fin D := ⟨idx, h⟩
          if hit : (itgt d).1 < hnE.p then
            Φ (hnE.slope_val ⟨(itgt d).1, hit⟩ - hnF.slope_val j)
          else 0
        else 0
      have hW_nn : ∀ m : ℕ, k_lo ≤ m → m < m1 → 0 ≤ W m := fun m hm1 hm2 => by
        have hmD : m < D := by omega
        have hmem : (⟨m, hmD⟩ : Fin D) ∈ fibJ.image dEmb := by rw [hinit_img]; simp [hm1, hm2]
        obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hmem
        have hit : (itgt ⟨m, hmD⟩).1 < hnE.p := (hdEmb_iff _).mp ⟨h, hh⟩
        dsimp only [W]; rw [dif_pos hmD, dif_pos hit]; exact hΦ_nn _
      have hW_anti : ∀ m1' m2' : ℕ, k_lo ≤ m1' → m1' ≤ m2' → m2' < m1 → W m2' ≤ W m1' := fun m1' m2' hlo h12 hhi => by
        have h1D : m1' < D := by omega
        have h2D : m2' < D := by omega
        have hd1 : jtgt ⟨m1', h1D⟩ = j := (hlayer_range _).mpr ⟨hlo, by dsimp only; omega⟩
        have hd2 : jtgt ⟨m2', h2D⟩ = j := (hlayer_range _).mpr ⟨by dsimp only; omega, by dsimp only; omega⟩
        have hit1 : (itgt ⟨m1', h1D⟩).1 < hnE.p := by
          have hmem : (⟨m1', h1D⟩ : Fin D) ∈ fibJ.image dEmb := by rw [hinit_img]; simp [hlo, show m1' < m1 by omega]
          obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hmem; exact (hdEmb_iff _).mp ⟨h, hh⟩
        have hit2 : (itgt ⟨m2', h2D⟩).1 < hnE.p := by
          have hmem : (⟨m2', h2D⟩ : Fin D) ∈ fibJ.image dEmb := by rw [hinit_img]; simp [show k_lo ≤ m2' by omega, hhi]
          obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hmem; exact (hdEmb_iff _).mp ⟨h, hh⟩
        have hi_le : itgt ⟨m1', h1D⟩ ≤ itgt ⟨m2', h2D⟩ := hitgt_mono _ _ (hd1.trans hd2.symm) h12
        dsimp only [W]; rw [dif_pos h1D, dif_pos hit1, dif_pos h2D, dif_pos hit2]
        refine hΦ_mono ?_
        have hii : (⟨(itgt ⟨m1', h1D⟩).1, hit1⟩ : Fin hnE.p) ≤ ⟨(itgt ⟨m2', h2D⟩).1, hit2⟩ := hi_le
        rcases eq_or_lt_of_le hii with heq | hlt
        · rw [heq]
        · linarith [hnE.slope_antitone _ _ hlt]
      have hfib_rew : ∑ h ∈ fibJ, Φ (α_piv h - β_piv h) * (β_piv h - d_deg h) =
          ∑ d ∈ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < m1), W d.1 * δF d := by
        rw [← hinit_img, Finset.sum_image (fun _ _ _ _ h => dEmb.injective h)]
        refine Finset.sum_congr rfl fun h hh => ?_
        have hj : jtgt (dEmb h) = j := (Finset.mem_filter.mp hh).2
        have hit : (itgt (dEmb h)).1 < hnE.p := (hdEmb_iff _).mp ⟨h, rfl⟩
        have hieq : (⟨(itgt (dEmb h)).1, hit⟩ : Fin hnE.p) = isrc (cEmb h) := Fin.ext (hpiv_match h).2.2
        dsimp only [W, α_piv, β_piv, δF, d_deg]
        rw [dif_pos (dEmb h).2]
        simp only [Fin.eta]
        rw [dif_pos hit, hj, hieq]
      rw [hfib_rew]
      have hid : ∀ n : ℕ, k_lo + n + 1 ≤ D →
          ∑ d ∈ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + n + 1), W d.1 * δF d =
            W (k_lo + n) * (∑ d ∈ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + n + 1), δF d) +
            ∑ t ∈ Finset.range n,
              (W (k_lo + t) - W (k_lo + t + 1)) *
                (∑ d ∈ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + t + 1), δF d) := by
        intro n
        induction n with
        | zero =>
          intro hn
          have hfilt : Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + 0 + 1) = {⟨k_lo, by omega⟩} := by
            ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
          rw [hfilt]; simp
        | succ n' ih =>
          intro hn
          let d0 : Fin D := ⟨k_lo + n' + 1, by omega⟩
          have hfilt : Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + (n' + 1) + 1) =
              insert d0 (Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + n' + 1)) := by
            ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, d0]; omega
          have hnot : d0 ∉ Finset.univ.filter (fun d : Fin D => k_lo ≤ d.1 ∧ d.1 < k_lo + n' + 1) := by simp [d0]
          rw [hfilt, Finset.sum_insert hnot, Finset.sum_insert hnot, ih (by omega), Finset.sum_range_succ]
          have hidx : k_lo + (n' + 1) = k_lo + n' + 1 := by omega
          rw [hidx]; simp only [d0]; ring
      have hm1_eq : m1 = k_lo + (m1 - k_lo - 1) + 1 := by omega
      rw [hm1_eq, hid (m1 - k_lo - 1) (by omega)]
      refine add_nonneg (mul_nonneg (hW_nn (k_lo + (m1 - k_lo - 1)) (by omega) (by omega))
        (hinit_ge0 (k_lo + (m1 - k_lo - 1) + 1) (by omega) (by omega))) ?_
      refine Finset.sum_nonneg fun t ht => ?_
      have ht_lt : t < m1 - k_lo - 1 := Finset.mem_range.mp ht
      exact mul_nonneg (sub_nonneg.mpr (hW_anti (k_lo + t) (k_lo + t + 1) (by omega) (by omega) (by omega)))
        (hinit_ge0 (k_lo + t + 1) (by omega) (by omega))
  have hreidx : ∑ r : Fin rk, Φ (θ (σθ r)) * ((c_deg (σθ r) - d_deg (σθ r)) - θ (σθ r)) =
      (∑ h : Fin rk, Φ (α_piv h - β_piv h) * (c_deg h - α_piv h)) +
      (∑ h : Fin rk, Φ (α_piv h - β_piv h) * (β_piv h - d_deg h)) := by
    rw [← Finset.sum_add_distrib]
    refine Fintype.sum_equiv σθ _ _ fun r => ?_
    dsimp only [θ, α_piv, β_piv]; ring
  have hdiff : ∑ r : Fin rk, Φ (θ (σθ r)) * (c_deg (σθ r) - d_deg (σθ r)) -
      ∑ r : Fin rk, Φ (θ (σθ r)) * θ (σθ r) =
      ∑ r : Fin rk, Φ (θ (σθ r)) * ((c_deg (σθ r) - d_deg (σθ r)) - θ (σθ r)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
  linarith

end GeneralizedBruhat

/-! ## Section 2: Cumulative Strict-Fullness Bounds, 2D Summation by Parts, and `L_3 ≤ DB M` -/

section TwoFiltrationBound

variable {K : Type} [Field K] [NumberField K]

/-- The exact two-filtration strictly-full constant in dimension `D = 3`:
`L_3 = (1 / 2) * log ((71 + 17 * √17) / 32) ≈ 0.741840948 > log 2 ≈ 0.693147180`. -/
noncomputable def L3_val : ℝ := (1 / 2 : ℝ) * Real.log ((71 + 17 * Real.sqrt 17) / 32)

/-- `Real.log 2 < L3_val` (since `71 + 17 * √17 > 128`, i.e., `17^3 = 4913 > 3249 = 57^2`). -/
theorem log_two_lt_L3_val : Real.log 2 < L3_val := by
  unfold L3_val
  have h17 : (57 : ℝ) < 17 * Real.sqrt 17 := by
    have hsq : (57 : ℝ) ^ 2 < (17 * Real.sqrt 17) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]; norm_num
    nlinarith [Real.sqrt_nonneg 17]
  have h4 : (4 : ℝ) < (71 + 17 * Real.sqrt 17) / 32 := by linarith
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 4) h4
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 from by norm_num, Real.log_pow]; push_cast; rfl
  linarith

/-- Exact 2D summation by parts identity for any array `f : Fin D → Fin D → ℝ` and weights
`x, y : Fin D → ℝ` (`C r s = ∑_{i < r, s ≤ j} f i j`). -/
private lemma sum_by_parts_2d {D : ℕ} (hD : 1 ≤ D) (f : Fin D → Fin D → ℝ) (x y : Fin D → ℝ) :
    let C : ℕ → ℕ → ℝ := fun r s =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin D => i.1 < r),
        ∑ j ∈ Finset.univ.filter (fun j : Fin D => s ≤ j.1), f i j
    ∑ i : Fin D, ∑ j : Fin D, f i j * (x i * y j) =
      x ⟨D - 1, by omega⟩ * y ⟨0, by omega⟩ * C D 0 +
      y ⟨0, by omega⟩ * ∑ r : Fin (D - 1), (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * C (r.1 + 1) 0 +
      x ⟨D - 1, by omega⟩ * ∑ s : Fin (D - 1), (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * C D (s.1 + 1) +
      ∑ r : Fin (D - 1), ∑ s : Fin (D - 1),
        (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * C (r.1 + 1) (s.1 + 1) := by
  intro C
  -- Express `x i = x (D-1) + ∑_{i ≤ r < D-1} (x r - x (r+1))` and `y j = y 0 + ∑_{0 ≤ s < j} (y (s+1) - y s)`!
  have hx_tele : ∀ i : Fin D, x i = x ⟨D - 1, by omega⟩ +
      ∑ r : Fin (D - 1), if i.1 < r.1 + 1 then (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) else 0 := by
    intro i
    have hind : ∀ d : ℕ, ∀ (k : ℕ) (hk : k + d = D - 1),
        x ⟨k, by omega⟩ = x ⟨D - 1, by omega⟩ +
          ∑ r : Fin (D - 1), if k < r.1 + 1 then (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) else 0 := by
      intro d; induction d with
      | zero =>
        intro k hk
        have hkeq : k = D - 1 := by omega
        subst hkeq
        have h0 : ∑ r : Fin (D - 1), (if D - 1 < r.1 + 1 then (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [if_neg]; omega
        rw [h0, add_zero]
      | succ d' ih =>
        intro k hk
        have h1 := ih (k + 1) (by omega)
        have hdiff : (∑ r : Fin (D - 1), if k < r.1 + 1 then (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) else 0) -
            (∑ r : Fin (D - 1), if k + 1 < r.1 + 1 then (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) else 0) =
            x ⟨k, by omega⟩ - x ⟨k + 1, by omega⟩ := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨k, by omega⟩ : Fin (D - 1))]
          · simp
          · intro r _ hne
            have hne' : r.1 ≠ k := fun h => hne (Fin.ext h)
            by_cases h1 : k < r.1 + 1
            · have h2 : k + 1 < r.1 + 1 := by omega
              simp [h1, h2]
            · have h2 : ¬ (k + 1 < r.1 + 1) := by omega
              simp [h1, h2]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        linarith
    exact hind (D - 1 - i.1) i.1 (by omega)
  have hy_tele : ∀ j : Fin D, y j = y ⟨0, by omega⟩ +
      ∑ s : Fin (D - 1), if s.1 + 1 ≤ j.1 then (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) else 0 := by
    intro j
    have hind : ∀ (k : ℕ) (hk : k < D),
        y ⟨k, hk⟩ = y ⟨0, by omega⟩ +
          ∑ s : Fin (D - 1), if s.1 + 1 ≤ k then (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) else 0 := by
      intro k; induction k with
      | zero =>
        intro _
        have h0 : ∑ s : Fin (D - 1), (if s.1 + 1 ≤ 0 then (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) else 0) = 0 :=
          Finset.sum_eq_zero fun s _ => by simp
        rw [h0, add_zero]
      | succ k' ih =>
        intro hk
        have h1 := ih (by omega)
        have hdiff : (∑ s : Fin (D - 1), if s.1 + 1 ≤ k' + 1 then (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) else 0) -
            (∑ s : Fin (D - 1), if s.1 + 1 ≤ k' then (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) else 0) =
            y ⟨k' + 1, hk⟩ - y ⟨k', by omega⟩ := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨k', by omega⟩ : Fin (D - 1))]
          · simp
          · intro s _ hne
            have hne' : s.1 ≠ k' := fun h => hne (Fin.ext h)
            by_cases h1 : s.1 + 1 ≤ k' + 1
            · have h2 : s.1 + 1 ≤ k' := by omega
              simp [h1, h2]
            · have h2 : ¬ (s.1 + 1 ≤ k') := by omega
              simp [h1, h2]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        linarith
    exact hind j.1 j.2
  -- Substitute `hx_tele` and `hy_tele` and interchange sums!
  have hexp : ∀ i j : Fin D, f i j * (x i * y j) =
      x ⟨D - 1, by omega⟩ * y ⟨0, by omega⟩ * f i j +
      y ⟨0, by omega⟩ * (∑ r : Fin (D - 1), if i.1 < r.1 + 1 then (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * f i j else 0) +
      x ⟨D - 1, by omega⟩ * (∑ s : Fin (D - 1), if s.1 + 1 ≤ j.1 then (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * f i j else 0) +
      ∑ r : Fin (D - 1), ∑ s : Fin (D - 1),
        if i.1 < r.1 + 1 ∧ s.1 + 1 ≤ j.1 then (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * f i j else 0 := fun i j => by
    conv_lhs => rw [hx_tele i, hy_tele j]
    have hmul : ∀ a b c d : ℝ, f i j * ((a + b) * (c + d)) =
        a * c * f i j + c * (b * f i j) + a * (d * f i j) + b * d * f i j := fun a b c d => by ring
    rw [hmul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_
    · congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
    · congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    · rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by
        by_cases hr : i.1 < r.1 + 1 <;> by_cases hs : s.1 + 1 ≤ j.1 <;> simp [hr, hs] <;> ring
  simp_rw [hexp, Finset.sum_add_distrib]
  -- Match each of the 4 sums to `C`!
  have hT1 : ∑ i : Fin D, ∑ j : Fin D, x ⟨D - 1, by omega⟩ * y ⟨0, by omega⟩ * f i j =
      x ⟨D - 1, by omega⟩ * y ⟨0, by omega⟩ * C D 0 := by
    have hall1 : Finset.univ.filter (fun i : Fin D => i.1 < D) = Finset.univ := by ext i; simp [i.2]
    have hall2 : Finset.univ.filter (fun j : Fin D => 0 ≤ j.1) = Finset.univ := by ext j; simp
    dsimp only [C]; rw [hall1, hall2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hT2 : ∑ i : Fin D, ∑ j : Fin D, y ⟨0, by omega⟩ *
        (∑ r : Fin (D - 1), if i.1 < r.1 + 1 then (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * f i j else 0) =
      y ⟨0, by omega⟩ * ∑ r : Fin (D - 1), (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * C (r.1 + 1) 0 := by
    simp_rw [← Finset.mul_sum]; congr 1
    calc ∑ i : Fin D, ∑ j : Fin D, ∑ r : Fin (D - 1),
            (if i.1 < r.1 + 1 then (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * f i j else 0)
        = ∑ i : Fin D, ∑ r : Fin (D - 1), ∑ j : Fin D,
            (if i.1 < r.1 + 1 then (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * f i j else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ r : Fin (D - 1), ∑ i : Fin D, ∑ j : Fin D,
            (if i.1 < r.1 + 1 then (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * f i j else 0) :=
          Finset.sum_comm
      _ = ∑ r : Fin (D - 1), (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * C (r.1 + 1) 0 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          have hall2 : Finset.univ.filter (fun j : Fin D => 0 ≤ j.1) = Finset.univ := by ext j; simp
          dsimp only [C]; rw [hall2, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hr : i.1 < r.1 + 1 <;> simp [hr, Finset.mul_sum]
  have hT3 : ∑ i : Fin D, ∑ j : Fin D, x ⟨D - 1, by omega⟩ *
        (∑ s : Fin (D - 1), if s.1 + 1 ≤ j.1 then (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * f i j else 0) =
      x ⟨D - 1, by omega⟩ * ∑ s : Fin (D - 1), (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * C D (s.1 + 1) := by
    simp_rw [← Finset.mul_sum]; congr 1
    calc ∑ i : Fin D, ∑ j : Fin D, ∑ s : Fin (D - 1),
            (if s.1 + 1 ≤ j.1 then (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * f i j else 0)
        = ∑ i : Fin D, ∑ s : Fin (D - 1), ∑ j : Fin D,
            (if s.1 + 1 ≤ j.1 then (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * f i j else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ s : Fin (D - 1), ∑ i : Fin D, ∑ j : Fin D,
            (if s.1 + 1 ≤ j.1 then (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * f i j else 0) :=
          Finset.sum_comm
      _ = ∑ s : Fin (D - 1), (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * C D (s.1 + 1) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hall1 : Finset.univ.filter (fun i : Fin D => i.1 < D) = Finset.univ := by ext i; simp [i.2]
          dsimp only [C]; rw [hall1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
  have hT4 : ∑ i : Fin D, ∑ j : Fin D, ∑ r : Fin (D - 1), ∑ s : Fin (D - 1),
        (if i.1 < r.1 + 1 ∧ s.1 + 1 ≤ j.1 then (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * f i j else 0) =
      ∑ r : Fin (D - 1), ∑ s : Fin (D - 1),
        (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * C (r.1 + 1) (s.1 + 1) := by
    have hstep1 : ∀ i : Fin D, ∑ j : Fin D, ∑ r : Fin (D - 1), ∑ s : Fin (D - 1),
        (if i.1 < r.1 + 1 ∧ s.1 + 1 ≤ j.1 then (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * f i j else 0) =
        ∑ r : Fin (D - 1), ∑ s : Fin (D - 1),
          if i.1 < r.1 + 1 then (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin D => s.1 + 1 ≤ j.1), f i j else 0 := fun i => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hr : i.1 < r.1 + 1
      · simp only [hr, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by by_cases hs : s.1 + 1 ≤ j.1 <;> simp [hs]
      · simp only [hr, false_and, ↓reduceIte, Finset.sum_const_zero]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [C]; rw [Finset.mul_sum, Finset.sum_filter]
  rw [hT1, hT2, hT3, hT4]

set_option maxHeartbeats 800000 in
/-- **Cumulative Strict-Fullness Comparison Bound** (Equation (2) of §1.2–1.5):
For any strictly full tuple `M : ι → Mat_D(K)` (`D ≥ 2`) with rank sum `R = ∑_i rank M_i ≥ D + 1`,
and any finite-contractive `AdelicPair` `P` with `deg P.metricE ⊤ = 0`, `deg P.metricF ⊤ = 0`,
there exist nonincreasing slope lists `a, b : Fin D → ℝ` with `∑ a = 0`, `∑ b = 0` such that
`∑_{i < D-1} exp(2 a_i - 2 b_{i+1}) + exp(2 a_0 - 2 b_0) + exp(2 a_{D-1} - 2 b_{D-1}) + (R - D - 1) * exp(2 a_{D-1} - 2 b_0) ≤ T(P, M)`! -/
theorem two_filtration_comparison_bound {D : ℕ} (hD : 2 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M)
    (P : AdelicPair K D) (hfin : P.IsFinContractive M)
    (hdegE : deg P.metricE ⊤ = 0) (hdegF : deg P.metricF ⊤ = 0) :
    let R : ℕ := ∑ i : ι, (M i).rank
    ∃ (a b : Fin D → ℝ),
      Antitone a ∧ Antitone b ∧
      ∑ i : Fin D, a i = 0 ∧ ∑ j : Fin D, b j = 0 ∧
      (∑ i : Fin (D - 1), Real.exp (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩)) +
        Real.exp (2 * a ⟨0, by omega⟩ - 2 * b ⟨0, by omega⟩) +
        Real.exp (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨D - 1, by omega⟩) +
        ((R - D - 1 : ℕ) : ℝ) * Real.exp (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨0, by omega⟩) ≤
      ∑ v : InfinitePlace K, infWeight v * ∑ i : ι, frobNormSq (P.archOp v (M i)) := by
  classical
  intro R
  obtain ⟨hnE⟩ := exists_hn_filtration (by omega : 1 ≤ D) P.metricE
  obtain ⟨hnF⟩ := exists_hn_filtration (by omega : 1 ≤ D) P.metricF
  -- Step 1: Apply `slice_hn_weighted_frob_bound` to each slice `M l`, and sum `f_l` over `l : ι`!
  have hslice : ∀ l : ι, ∃ f : Fin hnE.p → Fin hnF.p → ℕ,
      (∀ (r : Fin (hnE.p + 1)) (s : Fin (hnF.p + 1)),
        ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < r.1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), f i j =
        Module.finrank K (hnE.sub r) -
          Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s))) ∧
      ∑ i : Fin hnE.p, ∑ j : Fin hnF.p, (f i j : ℝ) * Real.exp (2 * (hnE.slope_val i - hnF.slope_val j)) ≤
        ∑ v : InfinitePlace K, infWeight v * frobNormSq (P.archOp v (M l)) :=
    fun l => slice_hn_weighted_frob_bound P (M l) (hfin l) hnE hnF
  choose f_sl hf_cum hf_bd using hslice
  let Ftot : Fin hnE.p → Fin hnF.p → ℕ := fun i j => ∑ l : ι, f_sl l i j
  have hT_ge_Ftot : ∑ i : Fin hnE.p, ∑ j : Fin hnF.p,
        (Ftot i j : ℝ) * Real.exp (2 * (hnE.slope_val i - hnF.slope_val j)) ≤
      ∑ v : InfinitePlace K, infWeight v * ∑ l : ι, frobNormSq (P.archOp v (M l)) := by
    calc ∑ i : Fin hnE.p, ∑ j : Fin hnF.p, (Ftot i j : ℝ) * Real.exp (2 * (hnE.slope_val i - hnF.slope_val j))
        = ∑ l : ι, ∑ i : Fin hnE.p, ∑ j : Fin hnF.p,
            (f_sl l i j : ℝ) * Real.exp (2 * (hnE.slope_val i - hnF.slope_val j)) := by
          simp_rw [Ftot, Nat.cast_sum, Finset.sum_mul]
          have hswap_j : ∀ i : Fin hnE.p,
              ∑ j : Fin hnF.p, ∑ l : ι, (f_sl l i j : ℝ) * Real.exp (2 * (hnE.slope_val i - hnF.slope_val j)) =
              ∑ l : ι, ∑ j : Fin hnF.p, (f_sl l i j : ℝ) * Real.exp (2 * (hnE.slope_val i - hnF.slope_val j)) :=
            fun _ => Finset.sum_comm
          simp_rw [hswap_j]
          exact Finset.sum_comm
      _ ≤ ∑ l : ι, ∑ v : InfinitePlace K, infWeight v * frobNormSq (P.archOp v (M l)) :=
          Finset.sum_le_sum fun l _ => hf_bd l
      _ = ∑ v : InfinitePlace K, infWeight v * ∑ l : ι, frobNormSq (P.archOp v (M l)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
  -- Step 2: Expand `hnE.slope_val` and `hnF.slope_val` to length-`D` repeated slope lists `a, b : Fin D → ℝ`!
  -- Map each coordinate `idx : Fin D` to the unique HN layer `layerE idx : Fin hnE.p` with
  -- `finrank (hnE.sub i.castSucc) ≤ idx < finrank (hnE.sub i.succ)`!
  have hex_layerE : ∀ k : Fin D, ∃ i : Fin hnE.p,
      Module.finrank K (hnE.sub i.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hnE.sub i.succ) := by
    intro k
    have htop : Module.finrank K (hnE.sub ⟨hnE.p, Nat.lt_succ_self hnE.p⟩) = D := by
      rw [hnE.top_eq, finrank_top, Module.finrank_fin_fun]
    have hbot : Module.finrank K (hnE.sub 0) = 0 := by rw [hnE.bot_eq, finrank_bot]
    have hind : ∀ m : ℕ, (hm : m ≤ hnE.p) → k.1 < Module.finrank K (hnE.sub ⟨m, by omega⟩) →
        ∃ i : Fin hnE.p, i.1 < m ∧
          Module.finrank K (hnE.sub i.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hnE.sub i.succ) := by
      intro m; induction m with
      | zero => intro _ hlt; change k.1 < Module.finrank K (hnE.sub 0) at hlt; omega
      | succ m' ih =>
        intro hm hlt
        by_cases hlt' : k.1 < Module.finrank K (hnE.sub ⟨m', by omega⟩)
        · obtain ⟨i, hi, h1, h2⟩ := ih (by omega) hlt'
          exact ⟨i, by omega, h1, h2⟩
        · exact ⟨⟨m', by omega⟩, Nat.lt_succ_self m', by change Module.finrank K (hnE.sub ⟨m', by omega⟩) ≤ k.1; omega, hlt⟩
    obtain ⟨i, _, h1, h2⟩ := hind hnE.p le_rfl (by omega)
    exact ⟨i, h1, h2⟩
  have hex_layerF : ∀ k : Fin D, ∃ j : Fin hnF.p,
      Module.finrank K (hnF.sub j.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hnF.sub j.succ) := by
    intro k
    have htop : Module.finrank K (hnF.sub ⟨hnF.p, Nat.lt_succ_self hnF.p⟩) = D := by
      rw [hnF.top_eq, finrank_top, Module.finrank_fin_fun]
    have hbot : Module.finrank K (hnF.sub 0) = 0 := by rw [hnF.bot_eq, finrank_bot]
    have hind : ∀ m : ℕ, (hm : m ≤ hnF.p) → k.1 < Module.finrank K (hnF.sub ⟨m, by omega⟩) →
        ∃ j : Fin hnF.p, j.1 < m ∧
          Module.finrank K (hnF.sub j.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hnF.sub j.succ) := by
      intro m; induction m with
      | zero => intro _ hlt; change k.1 < Module.finrank K (hnF.sub 0) at hlt; omega
      | succ m' ih =>
        intro hm hlt
        by_cases hlt' : k.1 < Module.finrank K (hnF.sub ⟨m', by omega⟩)
        · obtain ⟨j, hj, h1, h2⟩ := ih (by omega) hlt'
          exact ⟨j, by omega, h1, h2⟩
        · exact ⟨⟨m', by omega⟩, Nat.lt_succ_self m', by change Module.finrank K (hnF.sub ⟨m', by omega⟩) ≤ k.1; omega, hlt⟩
    obtain ⟨j, _, h1, h2⟩ := hind hnF.p le_rfl (by omega)
    exact ⟨j, h1, h2⟩
  choose layE hlayE_lo hlayE_hi using hex_layerE
  choose layF hlayF_lo hlayF_hi using hex_layerF
  have hlayE_mono : Monotone layE := fun k1 k2 h12 => by
    by_contra hgt; push Not at hgt
    have hle : Module.finrank K (hnE.sub (layE k2).succ) ≤ Module.finrank K (hnE.sub (layE k1).castSucc) :=
      Submodule.finrank_mono (hnE.strictMono.monotone (show (layE k2).succ ≤ (layE k1).castSucc from hgt))
    have := hlayE_lo k1; have := hlayE_hi k2; omega
  have hlayF_mono : Monotone layF := fun k1 k2 h12 => by
    by_contra hgt; push Not at hgt
    have hle : Module.finrank K (hnF.sub (layF k2).succ) ≤ Module.finrank K (hnF.sub (layF k1).castSucc) :=
      Submodule.finrank_mono (hnF.strictMono.monotone (show (layF k2).succ ≤ (layF k1).castSucc from hgt))
    have := hlayF_lo k1; have := hlayF_hi k2; omega
  let a : Fin D → ℝ := fun k => hnE.slope_val (layE k)
  let b : Fin D → ℝ := fun k => hnF.slope_val (layF k)
  have ha_anti : Antitone a := fun k1 k2 h12 => by
    rcases eq_or_lt_of_le (hlayE_mono h12) with heq | hlt
    · simp [a, heq]
    · exact (hnE.slope_antitone _ _ hlt).le
  have hb_anti : Antitone b := fun k1 k2 h12 => by
    rcases eq_or_lt_of_le (hlayF_mono h12) with heq | hlt
    · simp [b, heq]
    · exact (hnF.slope_antitone _ _ hlt).le
  -- Check `∑ a = deg E ⊤ = 0` and `∑ b = deg F ⊤ = 0`!
  have hsum_a : ∑ k : Fin D, a k = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := layE) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ i : Fin hnE.p, ∑ k ∈ Finset.univ.filter (fun k : Fin D => layE k = i), a k =
        deg P.metricE (hnE.sub i.succ) - deg P.metricE (hnE.sub i.castSucc) := fun i => by
      have hcard : (Finset.univ.filter (fun k : Fin D => layE k = i)).card =
          Module.finrank K (hnE.sub i.succ) - Module.finrank K (hnE.sub i.castSucc) := by
        have hfilt : Finset.univ.filter (fun k : Fin D => layE k = i) =
            Finset.univ.filter (fun k : Fin D => Module.finrank K (hnE.sub i.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hnE.sub i.succ)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; rw [← h]; exact ⟨hlayE_lo k, hlayE_hi k⟩
          · intro ⟨hlo, hhi⟩
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have h1 := Submodule.finrank_mono (hnE.strictMono.monotone (show (layE k).succ ≤ i.castSucc from hlt))
              have := hlayE_hi k; omega
            · have h1 := Submodule.finrank_mono (hnE.strictMono.monotone (show i.succ ≤ (layE k).castSucc from hgt))
              have := hlayE_lo k; omega
        rw [hfilt]
        have hhi_le : Module.finrank K (hnE.sub i.succ) ≤ D := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnE.sub i.succ)
        have hlo_le : Module.finrank K (hnE.sub i.castSucc) ≤ Module.finrank K (hnE.sub i.succ) :=
          Submodule.finrank_mono (hnE.strictMono.monotone (Fin.castSucc_le_succ i))
        let f_emb : Fin (Module.finrank K (hnE.sub i.succ) - Module.finrank K (hnE.sub i.castSucc)) ↪ Fin D :=
          ⟨fun t => ⟨Module.finrank K (hnE.sub i.castSucc) + t.1, by omega⟩, fun x y h => Fin.ext (by
            have h' := congrArg Fin.val h; dsimp at h'; omega)⟩
        have hf_val : ∀ t, (f_emb t).1 = Module.finrank K (hnE.sub i.castSucc) + t.1 := fun _ => rfl
        have himg : Finset.univ.filter (fun k : Fin D => Module.finrank K (hnE.sub i.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hnE.sub i.succ)) =
            Finset.image f_emb Finset.univ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro ⟨hlo, hhi⟩
            exact ⟨⟨k.1 - Module.finrank K (hnE.sub i.castSucc), by omega⟩, Fin.ext (by rw [hf_val]; dsimp; omega)⟩
          · rintro ⟨t, rfl⟩; rw [hf_val]; omega
        rw [himg, Finset.card_image_of_injective _ f_emb.injective, Finset.card_univ, Fintype.card_fin]
      have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin D => layE k = i), a k = hnE.slope_val i := fun k hk => by
        simp [a, (Finset.mem_filter.mp hk).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard]
      have hlt := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (Fin.castSucc_lt_succ (i := i)))
      have hdiff_pos : (0 : ℝ) < (Module.finrank K (hnE.sub i.succ) : ℝ) - (Module.finrank K (hnE.sub i.castSucc) : ℝ) := by
        have : (Module.finrank K (hnE.sub i.castSucc) : ℝ) < (Module.finrank K (hnE.sub i.succ) : ℝ) := by exact_mod_cast hlt
        linarith
      rw [Nat.cast_sub hlt.le, hnE.slope_eq i]; unfold quotSlope; field_simp [hdiff_pos.ne']
    rw [Finset.sum_congr rfl fun i _ => hfib i]
    have htele : ∀ m : ℕ, (hm : m ≤ hnE.p) →
        ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < m),
          (deg P.metricE (hnE.sub i.succ) - deg P.metricE (hnE.sub i.castSucc)) =
        deg P.metricE (hnE.sub ⟨m, by omega⟩) - deg P.metricE (hnE.sub 0) := by
      intro m; induction m with
      | zero => intro _; have h0 : Finset.univ.filter (fun i : Fin hnE.p => i.1 < 0) = ∅ := by ext i; simp
                rw [h0, Finset.sum_empty]; change 0 = deg P.metricE (hnE.sub 0) - deg P.metricE (hnE.sub 0); ring
      | succ m' ih =>
        intro hm
        let i0 : Fin hnE.p := ⟨m', by omega⟩
        have hfilt : Finset.univ.filter (fun i : Fin hnE.p => i.1 < m' + 1) =
            insert i0 (Finset.univ.filter (fun i : Fin hnE.p => i.1 < m')) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i0]; omega
        have hnot : i0 ∉ Finset.univ.filter (fun i : Fin hnE.p => i.1 < m') := by simp [i0]
        rw [hfilt, Finset.sum_insert hnot, ih (by omega)]
        have hs1 : i0.succ = ⟨m' + 1, by omega⟩ := Fin.ext rfl
        have hs2 : i0.castSucc = ⟨m', by omega⟩ := Fin.ext rfl
        rw [hs1, hs2]; ring
    have hfull := htele hnE.p le_rfl
    have hall : Finset.univ.filter (fun i : Fin hnE.p => i.1 < hnE.p) = Finset.univ := by ext i; simp [i.2]
    rw [hall, hnE.top_eq, hnE.bot_eq, hdegE, deg_bot, sub_zero] at hfull
    exact hfull
  have hsum_b : ∑ k : Fin D, b k = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := layF) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ j : Fin hnF.p, ∑ k ∈ Finset.univ.filter (fun k : Fin D => layF k = j), b k =
        deg P.metricF (hnF.sub j.succ) - deg P.metricF (hnF.sub j.castSucc) := fun j => by
      have hcard : (Finset.univ.filter (fun k : Fin D => layF k = j)).card =
          Module.finrank K (hnF.sub j.succ) - Module.finrank K (hnF.sub j.castSucc) := by
        have hfilt : Finset.univ.filter (fun k : Fin D => layF k = j) =
            Finset.univ.filter (fun k : Fin D => Module.finrank K (hnF.sub j.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hnF.sub j.succ)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; rw [← h]; exact ⟨hlayF_lo k, hlayF_hi k⟩
          · intro ⟨hlo, hhi⟩
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have h1 := Submodule.finrank_mono (hnF.strictMono.monotone (show (layF k).succ ≤ j.castSucc from hlt))
              have := hlayF_hi k; omega
            · have h1 := Submodule.finrank_mono (hnF.strictMono.monotone (show j.succ ≤ (layF k).castSucc from hgt))
              have := hlayF_lo k; omega
        rw [hfilt]
        have hhi_le : Module.finrank K (hnF.sub j.succ) ≤ D := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnF.sub j.succ)
        have hlo_le : Module.finrank K (hnF.sub j.castSucc) ≤ Module.finrank K (hnF.sub j.succ) :=
          Submodule.finrank_mono (hnF.strictMono.monotone (Fin.castSucc_le_succ j))
        let f_emb : Fin (Module.finrank K (hnF.sub j.succ) - Module.finrank K (hnF.sub j.castSucc)) ↪ Fin D :=
          ⟨fun t => ⟨Module.finrank K (hnF.sub j.castSucc) + t.1, by omega⟩, fun x y h => Fin.ext (by
            have h' := congrArg Fin.val h; dsimp at h'; omega)⟩
        have hf_val : ∀ t, (f_emb t).1 = Module.finrank K (hnF.sub j.castSucc) + t.1 := fun _ => rfl
        have himg : Finset.univ.filter (fun k : Fin D => Module.finrank K (hnF.sub j.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hnF.sub j.succ)) =
            Finset.image f_emb Finset.univ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro ⟨hlo, hhi⟩
            exact ⟨⟨k.1 - Module.finrank K (hnF.sub j.castSucc), by omega⟩, Fin.ext (by rw [hf_val]; dsimp; omega)⟩
          · rintro ⟨t, rfl⟩; rw [hf_val]; omega
        rw [himg, Finset.card_image_of_injective _ f_emb.injective, Finset.card_univ, Fintype.card_fin]
      have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin D => layF k = j), b k = hnF.slope_val j := fun k hk => by
        simp [b, (Finset.mem_filter.mp hk).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard]
      have hlt := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (Fin.castSucc_lt_succ (i := j)))
      have hdiff_pos : (0 : ℝ) < (Module.finrank K (hnF.sub j.succ) : ℝ) - (Module.finrank K (hnF.sub j.castSucc) : ℝ) := by
        have : (Module.finrank K (hnF.sub j.castSucc) : ℝ) < (Module.finrank K (hnF.sub j.succ) : ℝ) := by exact_mod_cast hlt
        linarith
      rw [Nat.cast_sub hlt.le, hnF.slope_eq j]; unfold quotSlope; field_simp [hdiff_pos.ne']
    rw [Finset.sum_congr rfl fun j _ => hfib j]
    have htele : ∀ m : ℕ, (hm : m ≤ hnF.p) →
        ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => j.1 < m),
          (deg P.metricF (hnF.sub j.succ) - deg P.metricF (hnF.sub j.castSucc)) =
        deg P.metricF (hnF.sub ⟨m, by omega⟩) - deg P.metricF (hnF.sub 0) := by
      intro m; induction m with
      | zero => intro _; have h0 : Finset.univ.filter (fun j : Fin hnF.p => j.1 < 0) = ∅ := by ext j; simp
                rw [h0, Finset.sum_empty]; change 0 = deg P.metricF (hnF.sub 0) - deg P.metricF (hnF.sub 0); ring
      | succ m' ih =>
        intro hm
        let j0 : Fin hnF.p := ⟨m', by omega⟩
        have hfilt : Finset.univ.filter (fun j : Fin hnF.p => j.1 < m' + 1) =
            insert j0 (Finset.univ.filter (fun j : Fin hnF.p => j.1 < m')) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j0]; omega
        have hnot : j0 ∉ Finset.univ.filter (fun j : Fin hnF.p => j.1 < m') := by simp [j0]
        rw [hfilt, Finset.sum_insert hnot, ih (by omega)]
        have hs1 : j0.succ = ⟨m' + 1, by omega⟩ := Fin.ext rfl
        have hs2 : j0.castSucc = ⟨m', by omega⟩ := Fin.ext rfl
        rw [hs1, hs2]; ring
    have hfull := htele hnF.p le_rfl
    have hall : Finset.univ.filter (fun j : Fin hnF.p => j.1 < hnF.p) = Finset.univ := by ext j; simp [j.2]
    rw [hall, hnF.top_eq, hnF.bot_eq, hdegF, deg_bot, sub_zero] at hfull
    exact hfull
  -- Step 3: Place `Ftot i j` at `(first coord of layer i, first coord of layer j)` in `Fin D × Fin D`,
  -- compare via `sum_by_parts_2d` against the canonical comparison array `f_cmp`!
  -- Specifically, put `f_act p q = Ftot i j` when `p = finrank (hnE.sub i.castSucc)` and `q = finrank (hnF.sub j.castSucc)`!
  let posE : Fin hnE.p → Fin D := fun i =>
    ⟨Module.finrank K (hnE.sub i.castSucc), lt_of_lt_of_le
      (Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (Fin.castSucc_lt_succ (i := i))))
      (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnE.sub i.succ))⟩
  let posF : Fin hnF.p → Fin D := fun j =>
    ⟨Module.finrank K (hnF.sub j.castSucc), lt_of_lt_of_le
      (Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (Fin.castSucc_lt_succ (i := j))))
      (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnF.sub j.succ))⟩
  have hposE_inj : Function.Injective posE := fun i1 i2 heq => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (show i1.castSucc < i2.castSucc from hlt))
      have hval := congrArg Fin.val heq; dsimp [posE] at hval; omega
    · have := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (show i2.castSucc < i1.castSucc from hgt))
      have hval := congrArg Fin.val heq; dsimp [posE] at hval; omega
  have hposF_inj : Function.Injective posF := fun j1 j2 heq => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (show j1.castSucc < j2.castSucc from hlt))
      have hval := congrArg Fin.val heq; dsimp [posF] at hval; omega
    · have := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (show j2.castSucc < j1.castSucc from hgt))
      have hval := congrArg Fin.val heq; dsimp [posF] at hval; omega
  have hlayE_pos : ∀ i : Fin hnE.p, layE (posE i) = i := fun i => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Submodule.finrank_mono (hnE.strictMono.monotone (show (layE (posE i)).succ ≤ i.castSucc from hlt))
      have h2 : Module.finrank K (hnE.sub i.castSucc) < Module.finrank K (hnE.sub (layE (posE i)).succ) := hlayE_hi (posE i)
      omega
    · have h1 := Submodule.finrank_mono (hnE.strictMono.monotone (show i.succ ≤ (layE (posE i)).castSucc from hgt))
      have h2 : Module.finrank K (hnE.sub (layE (posE i)).castSucc) ≤ Module.finrank K (hnE.sub i.castSucc) := hlayE_lo (posE i)
      have h3 := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (Fin.castSucc_lt_succ (i := i)))
      omega
  have hlayF_pos : ∀ j : Fin hnF.p, layF (posF j) = j := fun j => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := Submodule.finrank_mono (hnF.strictMono.monotone (show (layF (posF j)).succ ≤ j.castSucc from hlt))
      have h2 : Module.finrank K (hnF.sub j.castSucc) < Module.finrank K (hnF.sub (layF (posF j)).succ) := hlayF_hi (posF j)
      omega
    · have h1 := Submodule.finrank_mono (hnF.strictMono.monotone (show j.succ ≤ (layF (posF j)).castSucc from hgt))
      have h2 : Module.finrank K (hnF.sub (layF (posF j)).castSucc) ≤ Module.finrank K (hnF.sub j.castSucc) := hlayF_lo (posF j)
      have h3 := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (Fin.castSucc_lt_succ (i := j)))
      omega
  let f_act : Fin D → Fin D → ℝ := fun p q =>
    if hp : ∃ i : Fin hnE.p, posE i = p then
      if hq : ∃ j : Fin hnF.p, posF j = q then (Ftot hp.choose hq.choose : ℝ) else 0
    else 0
  let x : Fin D → ℝ := fun p => Real.exp (2 * a p)
  let y : Fin D → ℝ := fun q => Real.exp (-2 * b q)
  have hx_anti : Antitone x := fun p1 p2 h12 => Real.exp_le_exp.mpr (by linarith [ha_anti h12])
  have hy_mono : Monotone y := fun q1 q2 h12 => Real.exp_le_exp.mpr (by linarith [hb_anti h12])
  have hact_sum : ∑ p : Fin D, ∑ q : Fin D, f_act p q * (x p * y q) =
      ∑ i : Fin hnE.p, ∑ j : Fin hnF.p, (Ftot i j : ℝ) * Real.exp (2 * (hnE.slope_val i - hnF.slope_val j)) := by
    have hE_img : ∀ g : Fin D → ℝ, (∀ p, (¬ ∃ i, posE i = p) → g p = 0) →
        ∑ p : Fin D, g p = ∑ i : Fin hnE.p, g (posE i) := fun g hg => by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image posE)) (fun p _ hp => hg p (fun ⟨i, hi⟩ => hp (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)))]
      exact Finset.sum_image (fun _ _ _ _ h => hposE_inj h)
    have hF_img : ∀ g : Fin D → ℝ, (∀ q, (¬ ∃ j, posF j = q) → g q = 0) →
        ∑ q : Fin D, g q = ∑ j : Fin hnF.p, g (posF j) := fun g hg => by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image posF)) (fun q _ hq => hg q (fun ⟨j, hj⟩ => hq (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)))]
      exact Finset.sum_image (fun _ _ _ _ h => hposF_inj h)
    rw [hE_img _ fun p hp => Finset.sum_eq_zero fun q _ => by simp [f_act, hp]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hF_img _ fun q hq => by simp [f_act, hq]]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi : (⟨i, rfl⟩ : ∃ i', posE i' = posE i).choose = i := hposE_inj (⟨i, rfl⟩ : ∃ i', posE i' = posE i).choose_spec
    have hj : (⟨j, rfl⟩ : ∃ j', posF j' = posF j).choose = j := hposF_inj (⟨j, rfl⟩ : ∃ j', posF j' = posF j).choose_spec
    dsimp only [f_act, x, y, a, b]
    rw [dif_pos ⟨i, rfl⟩, dif_pos ⟨j, rfl⟩, hi, hj, hlayE_pos i, hlayF_pos j, ← Real.exp_add]
    congr 2; ring
  -- Define comparison array `f_cmp : Fin D → Fin D → ℝ`:
  -- mass 1 at `(k, k+1)` (`k < D-1`), 1 at `(0, 0)`, 1 at `(D-1, D-1)`, `(R - D - 1)` at `(D-1, 0)`!
  have hR_ge : D + 1 ≤ R := by
    -- Pick ANY `l` with `M l ≠ 0` (exists since `isFull` and `D ≥ 2`)!
    have hex_ne : ∃ l : ι, 0 < (M l).rank := by
      by_contra hall; push Not at hall
      have h0 : ∑ l : ι, (M l).rank = 0 := Finset.sum_eq_zero fun l _ => Nat.eq_zero_of_le_zero (hall l)
      have hge := sum_rank_ge_dim hstrict.1
      have hrew : ∑ l : ι, Module.finrank K (LinearMap.range (Matrix.toLin' (M l))) = ∑ l : ι, (M l).rank :=
        Finset.sum_congr rfl fun l _ => rfl
      omega
    obtain ⟨l0, hl0⟩ := hex_ne
    have hdel0 := (strictlyFull_deletion_ker_eq_bot hD hstrict l0).2
    have hadd := Finset.add_sum_erase Finset.univ (fun l : ι => (M l).rank) (Finset.mem_univ l0)
    dsimp only [R]; omega
  let f_cmp : Fin D → Fin D → ℝ := fun p q =>
    (if p.1 + 1 = q.1 then 1 else 0) +
    (if p.1 = 0 ∧ q.1 = 0 then 1 else 0) +
    (if p.1 = D - 1 ∧ q.1 = D - 1 then 1 else 0) +
    (if p.1 = D - 1 ∧ q.1 = 0 then ((R - D - 1 : ℕ) : ℝ) else 0)
  have hcmp_sum : ∑ p : Fin D, ∑ q : Fin D, f_cmp p q * (x p * y q) =
      (∑ i : Fin (D - 1), Real.exp (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩)) +
      Real.exp (2 * a ⟨0, by omega⟩ - 2 * b ⟨0, by omega⟩) +
      Real.exp (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨D - 1, by omega⟩) +
      ((R - D - 1 : ℕ) : ℝ) * Real.exp (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨0, by omega⟩) := by
    have hxy : ∀ p q : Fin D, x p * y q = Real.exp (2 * a p - 2 * b q) := fun p q => by
      dsimp only [x, y]; rw [← Real.exp_add]; congr 1; ring
    simp_rw [f_cmp, add_mul, Finset.sum_add_distrib, hxy]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
    -- Term 1: `∑_{p, q} (if p+1 = q then 1 else 0) * exp(...)`
    · have h1 : ∀ p : Fin D, ∑ q : Fin D, (if p.1 + 1 = q.1 then (1 : ℝ) else 0) * Real.exp (2 * a p - 2 * b q) =
          if hp : p.1 < D - 1 then Real.exp (2 * a p - 2 * b ⟨p.1 + 1, by omega⟩) else 0 := fun p => by
        by_cases hp : p.1 < D - 1
        · rw [dif_pos hp, Finset.sum_eq_single ⟨p.1 + 1, by omega⟩]
          · simp
          · intro q _ hne; rw [if_neg (fun h => hne (Fin.ext h.symm)), zero_mul]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [dif_neg hp]; refine Finset.sum_eq_zero fun q _ => ?_
          rw [if_neg (by omega), zero_mul]
      simp_rw [h1]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin D => p.1 < D - 1)]
      have h0 : ∑ p ∈ Finset.univ.filter (fun p : Fin D => ¬ p.1 < D - 1),
          (if hp : p.1 < D - 1 then Real.exp (2 * a p - 2 * b ⟨p.1 + 1, by omega⟩) else 0) = 0 :=
        Finset.sum_eq_zero fun p hp => dif_neg (Finset.mem_filter.mp hp).2
      rw [h0, add_zero]
      refine Finset.sum_bij (fun p hp => (⟨p.1, (Finset.mem_filter.mp hp).2⟩ : Fin (D - 1)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
        (fun p hp => by rw [dif_pos (Finset.mem_filter.mp hp).2])
    -- Term 2: `(0, 0)`
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin D)]
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin D)]
        · simp
        · intro q _ hne; rw [if_neg (fun h => hne (Fin.ext h.2)), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro p _ hne; exact Finset.sum_eq_zero fun q _ => by rw [if_neg (fun h => hne (Fin.ext h.1)), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    -- Term 3: `(D-1, D-1)`
    · rw [Finset.sum_eq_single (⟨D - 1, by omega⟩ : Fin D)]
      · rw [Finset.sum_eq_single (⟨D - 1, by omega⟩ : Fin D)]
        · simp
        · intro q _ hne; rw [if_neg (fun h => hne (Fin.ext h.2)), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro p _ hne; exact Finset.sum_eq_zero fun q _ => by rw [if_neg (fun h => hne (Fin.ext h.1)), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    -- Term 4: `(D-1, 0)`
    · rw [Finset.sum_eq_single (⟨D - 1, by omega⟩ : Fin D)]
      · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin D)]
        · simp
        · intro q _ hne; rw [if_neg (fun h => hne (Fin.ext h.2)), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro p _ hne; exact Finset.sum_eq_zero fun q _ => by rw [if_neg (fun h => hne (Fin.ext h.1)), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Step 4: Compare cumulative sums `C_cmp r s ≤ C_act r s` via `sum_by_parts_2d`!
  let C_act : ℕ → ℕ → ℝ := fun r s =>
    ∑ p ∈ Finset.univ.filter (fun p : Fin D => p.1 < r),
      ∑ q ∈ Finset.univ.filter (fun q : Fin D => s ≤ q.1), f_act p q
  let C_cmp : ℕ → ℕ → ℝ := fun r s =>
    ∑ p ∈ Finset.univ.filter (fun p : Fin D => p.1 < r),
      ∑ q ∈ Finset.univ.filter (fun q : Fin D => s ≤ q.1), f_cmp p q
  -- Compute `C_act r s` whenever `r` is an HN boundary of `hnE` and `s` is an HN boundary of `hnF`!
  have hC_act_at_bdry : ∀ (r_idx : Fin (hnE.p + 1)) (s_idx : Fin (hnF.p + 1)),
      C_act (Module.finrank K (hnE.sub r_idx)) (Module.finrank K (hnF.sub s_idx)) =
      ∑ l : ι, ((Module.finrank K (hnE.sub r_idx) -
        Module.finrank K ↥(hnE.sub r_idx ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s_idx)) : ℕ) : ℝ) := by
    intro r_idx s_idx
    have hE_filt : ∀ i : Fin hnE.p, (posE i).1 < Module.finrank K (hnE.sub r_idx) ↔ i.1 < r_idx.1 := fun i => by
      dsimp only [posE]; constructor
      · intro hlt; by_contra hge; push Not at hge
        have := Submodule.finrank_mono (hnE.strictMono.monotone (show r_idx ≤ i.castSucc from hge)); omega
      · intro hlt; exact Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (show i.castSucc < r_idx from hlt))
    have hF_filt : ∀ j : Fin hnF.p, Module.finrank K (hnF.sub s_idx) ≤ (posF j).1 ↔ s_idx.1 ≤ j.1 := fun j => by
      dsimp only [posF]; constructor
      · intro hle; by_contra hlt; push Not at hlt
        have := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (show j.castSucc < s_idx from hlt)); omega
      · intro hle; exact Submodule.finrank_mono (hnF.strictMono.monotone (show s_idx ≤ j.castSucc from hle))
    have hsum_eq : C_act (Module.finrank K (hnE.sub r_idx)) (Module.finrank K (hnF.sub s_idx)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < r_idx.1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s_idx.1 ≤ j.1), (Ftot i j : ℝ) := by
      dsimp only [C_act]
      have h1 : ∀ p : Fin D,
          ∑ q ∈ Finset.univ.filter (fun q : Fin D => Module.finrank K (hnF.sub s_idx) ≤ q.1), f_act p q =
          if hp : ∃ i : Fin hnE.p, posE i = p then
            ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s_idx.1 ≤ j.1), (Ftot hp.choose j : ℝ)
          else 0 := fun p => by
        by_cases hp : ∃ i : Fin hnE.p, posE i = p
        · rw [dif_pos hp]
          let S_q := (Finset.univ.filter (fun j : Fin hnF.p => s_idx.1 ≤ j.1)).image posF
          have hsub : S_q ⊆ Finset.univ.filter (fun q : Fin D => Module.finrank K (hnF.sub s_idx) ≤ q.1) := by
            intro q hq; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hF_filt j).mpr (Finset.mem_filter.mp hj).2⟩
          rw [← Finset.sum_subset hsub (fun q hq hnot => by
            dsimp only [f_act]; rw [dif_pos hp, dif_neg]
            rintro ⟨j, rfl⟩
            exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hF_filt j).mp (Finset.mem_filter.mp hq).2⟩, rfl⟩))]
          rw [Finset.sum_image (fun _ _ _ _ h => hposF_inj h)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : (⟨j, rfl⟩ : ∃ j', posF j' = posF j).choose = j := hposF_inj (⟨j, rfl⟩ : ∃ j', posF j' = posF j).choose_spec
          dsimp only [f_act]; rw [dif_pos hp, dif_pos ⟨j, rfl⟩, hj]
        · rw [dif_neg hp]; exact Finset.sum_eq_zero fun q _ => by simp [f_act, hp]
      simp_rw [h1]
      let S_p := (Finset.univ.filter (fun i : Fin hnE.p => i.1 < r_idx.1)).image posE
      have hsub : S_p ⊆ Finset.univ.filter (fun p : Fin D => p.1 < Module.finrank K (hnE.sub r_idx)) := by
        intro p hp; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hE_filt i).mpr (Finset.mem_filter.mp hi).2⟩
      rw [← Finset.sum_subset hsub (fun p hp hnot => by
        rw [dif_neg]; rintro ⟨i, rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hE_filt i).mp (Finset.mem_filter.mp hp).2⟩, rfl⟩))]
      rw [Finset.sum_image (fun _ _ _ _ h => hposE_inj h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (⟨i, rfl⟩ : ∃ i', posE i' = posE i).choose = i := hposE_inj (⟨i, rfl⟩ : ∃ i', posE i' = posE i).choose_spec
      rw [dif_pos ⟨i, rfl⟩, hi]
    rw [hsum_eq]
    simp_rw [Ftot, Nat.cast_sum]
    have hswap : ∀ i : Fin hnE.p,
        ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s_idx.1 ≤ j.1), ∑ l : ι, (f_sl l i j : ℝ) =
        ∑ l : ι, ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s_idx.1 ≤ j.1), (f_sl l i j : ℝ) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hnat := hf_cum l r_idx s_idx
    exact_mod_cast hnat
  -- Exact evaluation of `C_cmp r s` for `1 ≤ r ≤ D, 0 ≤ s < D`!
  have hC_cmp_eq : ∀ (r s : ℕ), 1 ≤ r → r ≤ D → s < D →
      C_cmp r s =
        if r = D ∧ s = 0 then (R : ℝ)
        else if s = 0 then ((r + 1 : ℕ) : ℝ)
        else if r = D then ((D - s + 1 : ℕ) : ℝ)
        else if s ≤ r then ((r - s + 1 : ℕ) : ℝ)
        else 0 := by
    intro r s hr1 hrD hsD
    dsimp only [C_cmp, f_cmp]
    simp_rw [Finset.sum_add_distrib]
    -- Count each of the 4 pieces!
    have hT1 : (∑ p ∈ Finset.univ.filter (fun p : Fin D => p.1 < r),
        ∑ q ∈ Finset.univ.filter (fun q : Fin D => s ≤ q.1), if p.1 + 1 = q.1 then (1 : ℝ) else 0) =
        if s = 0 then ((min r (D - 1) : ℕ) : ℝ)
        else if s ≤ r then ((min r (D - 1) - (s - 1) : ℕ) : ℝ) else 0 := by
      have hinner : ∀ p : Fin D, (∑ q ∈ Finset.univ.filter (fun q : Fin D => s ≤ q.1),
          if p.1 + 1 = q.1 then (1 : ℝ) else 0) = if s ≤ p.1 + 1 ∧ p.1 + 1 < D then 1 else 0 := fun p => by
        by_cases h : s ≤ p.1 + 1 ∧ p.1 + 1 < D
        · rw [if_pos h, Finset.sum_eq_single ⟨p.1 + 1, h.2⟩]
          · simp
          · intro q _ hne; rw [if_neg (fun heq => hne (Fin.ext heq.symm))]
          · intro hm; exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩)
        · rw [if_neg h]; refine Finset.sum_eq_zero fun q hq => ?_
          have hqs := (Finset.mem_filter.mp hq).2
          rw [if_neg]; intro heq; exact h ⟨heq ▸ hqs, heq ▸ q.2⟩
      simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((Finset.univ.filter (fun p : Fin D => p.1 < r)).filter (fun p : Fin D => s ≤ p.1 + 1 ∧ p.1 + 1 < D)).card =
          if s = 0 then min r (D - 1) else if s ≤ r then min r (D - 1) - (s - 1) else 0 := by
        split_ifs with hs0 hsr
        · subst hs0
          have heq : (Finset.univ.filter (fun p : Fin D => p.1 < r)).filter (fun p : Fin D => 0 ≤ p.1 + 1 ∧ p.1 + 1 < D) =
              Finset.image (Fin.castLEEmb (show min r (D - 1) ≤ D by omega)) Finset.univ := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro ⟨h1, _, h2⟩; exact ⟨⟨p.1, by omega⟩, Fin.ext rfl⟩
            · rintro ⟨a, rfl⟩; have := a.2; dsimp; omega
          rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb _).injective, Finset.card_univ, Fintype.card_fin]
        · let n := min r (D - 1) - (s - 1)
          let emb : Fin n ↪ Fin D := ⟨fun t => ⟨s - 1 + t.1, by omega⟩, fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
          have hemb_val : ∀ t, (emb t).1 = s - 1 + t.1 := fun _ => rfl
          have heq : (Finset.univ.filter (fun p : Fin D => p.1 < r)).filter (fun p : Fin D => s ≤ p.1 + 1 ∧ p.1 + 1 < D) =
              Finset.image emb Finset.univ := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro ⟨h1, h2, h3⟩; exact ⟨⟨p.1 - (s - 1), by omega⟩, Fin.ext (by rw [hemb_val]; dsimp; omega)⟩
            · rintro ⟨t, rfl⟩; rw [hemb_val]; have := t.2; omega
          rw [heq, Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; omega
      rw [hcard]; split_ifs <;> rfl
    have hT2 : (∑ p ∈ Finset.univ.filter (fun p : Fin D => p.1 < r),
        ∑ q ∈ Finset.univ.filter (fun q : Fin D => s ≤ q.1), if p.1 = 0 ∧ q.1 = 0 then (1 : ℝ) else 0) =
        if s = 0 then 1 else 0 := by
      split_ifs with hs0
      · subst hs0
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin D)]
        · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin D)]
          · simp
          · intro q _ hne; rw [if_neg (fun h => hne (Fin.ext h.2))]
          · intro hm; exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩)
        · intro p _ hne; exact Finset.sum_eq_zero fun q _ => if_neg (fun h => hne (Fin.ext h.1))
        · intro hm; exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      · exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q hq => by
          have := (Finset.mem_filter.mp hq).2; rw [if_neg]; omega
    have hT3 : (∑ p ∈ Finset.univ.filter (fun p : Fin D => p.1 < r),
        ∑ q ∈ Finset.univ.filter (fun q : Fin D => s ≤ q.1), if p.1 = D - 1 ∧ q.1 = D - 1 then (1 : ℝ) else 0) =
        if r = D then 1 else 0 := by
      split_ifs with hr
      · rw [hr]
        rw [Finset.sum_eq_single (⟨D - 1, by omega⟩ : Fin D)]
        · rw [Finset.sum_eq_single (⟨D - 1, by omega⟩ : Fin D)]
          · simp
          · intro q _ hne; rw [if_neg (fun h => hne (Fin.ext h.2))]
          · intro hm; exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
        · intro p _ hne; exact Finset.sum_eq_zero fun q _ => if_neg (fun h => hne (Fin.ext h.1))
        · intro hm; exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      · exact Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q _ => by
          have := (Finset.mem_filter.mp hp).2; rw [if_neg]; omega
    have hT4 : (∑ p ∈ Finset.univ.filter (fun p : Fin D => p.1 < r),
        ∑ q ∈ Finset.univ.filter (fun q : Fin D => s ≤ q.1), if p.1 = D - 1 ∧ q.1 = 0 then ((R - D - 1 : ℕ) : ℝ) else 0) =
        if r = D ∧ s = 0 then ((R - D - 1 : ℕ) : ℝ) else 0 := by
      split_ifs with hrs
      · rw [hrs.1, hrs.2]
        rw [Finset.sum_eq_single (⟨D - 1, by omega⟩ : Fin D)]
        · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin D)]
          · simp
          · intro q _ hne; rw [if_neg (fun h => hne (Fin.ext h.2))]
          · intro hm; exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩)
        · intro p _ hne; exact Finset.sum_eq_zero fun q _ => if_neg (fun h => hne (Fin.ext h.1))
        · intro hm; exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
      · exact Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun q hq => by
          have hp' := (Finset.mem_filter.mp hp).2; have hq' := (Finset.mem_filter.mp hq).2
          rw [if_neg]; intro ⟨h1, h2⟩; exact hrs ⟨by omega, by omega⟩
    rw [hT1, hT2, hT3, hT4]
    by_cases hr : r = D <;> by_cases hs : s = 0
    · rw [hr, hs]
      have hmin : min D (D - 1) = D - 1 := by omega
      simp only [hmin, ↓reduceIte, and_self]
      have hnat : D - 1 + 1 + 1 + (R - D - 1) = R := by omega
      exact_mod_cast hnat
    · rw [hr]
      have hmin : min D (D - 1) = D - 1 := by omega
      have hsr : s ≤ D := by omega
      simp only [hs, hsr, hmin, ↓reduceIte, and_false, add_zero]
      have hnat : D - 1 - (s - 1) + 1 = D - s + 1 := by omega
      exact_mod_cast hnat
    · rw [hs]
      have hmin : min r (D - 1) = r := by omega
      simp only [hr, hmin, ↓reduceIte, false_and, add_zero]
      exact_mod_cast (show r + 1 = r + 1 from rfl)
    · simp only [hr, hs, ↓reduceIte, false_and, add_zero]
      by_cases hsr : s ≤ r
      · rw [if_pos hsr, if_pos hsr]
        have hmin : min r (D - 1) = r := by omega
        have hnat : r - (s - 1) = r - s + 1 := by omega
        rw [hmin, hnat]
      · rw [if_neg hsr, if_neg hsr]
  -- Subadditivity of `U ↦ finrank (U ⊔ F_s) - finrank F_s`:
  have hsubadd_sup : ∀ (F0 : Submodule K (Fin D → K)) (U : ι → Submodule K (Fin D → K)),
      Module.finrank K ↥((⨆ l : ι, U l) ⊔ F0) - Module.finrank K F0 ≤
        ∑ l : ι, (Module.finrank K ↥(U l ⊔ F0) - Module.finrank K F0) := by
    intro F0 U
    have hind : ∀ S : Finset ι,
        Module.finrank K ↥((⨆ l ∈ S, U l) ⊔ F0) - Module.finrank K F0 ≤
          ∑ l ∈ S, (Module.finrank K ↥(U l ⊔ F0) - Module.finrank K F0) := fun S => by
      induction S using Finset.cons_induction with
      | empty =>
        have h0 : (⨆ l ∈ (∅ : Finset ι), U l) = ⊥ := by simp
        rw [h0, bot_sup_eq, Nat.sub_self, Finset.sum_empty]
      | cons l0 s hl0 ih =>
        rw [Finset.sum_cons, Finset.cons_eq_insert, Finset.iSup_insert]
        set A := U l0
        set B := ⨆ l ∈ s, U l
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ F0) (B ⊔ F0)
        have hsup_eq : (A ⊔ F0) ⊔ (B ⊔ F0) = (A ⊔ B) ⊔ F0 := by
          rw [sup_assoc, sup_left_comm F0 B F0, sup_idem, ← sup_assoc]
        have hF0_le : F0 ≤ (A ⊔ F0) ⊓ (B ⊔ F0) := le_inf le_sup_right le_sup_right
        have hF0_dim := Submodule.finrank_mono hF0_le
        have hA_dim := Submodule.finrank_mono (le_sup_right : F0 ≤ A ⊔ F0)
        have hB_dim := Submodule.finrank_mono (le_sup_right : F0 ≤ B ⊔ F0)
        rw [hsup_eq] at hmod; omega
    have hall : (⨆ l ∈ (Finset.univ : Finset ι), U l) = ⨆ l : ι, U l := by simp
    have h := hind Finset.univ
    rwa [hall] at h
  -- Strict-fullness lower bound `C_cmp r s ≤ C_act r s` at EVERY actual HN boundary pair!
  have hbdry_le : ∀ (r_idx : Fin (hnE.p + 1)) (s_idx : Fin (hnF.p + 1)),
      0 < r_idx.1 → s_idx.1 < hnF.p →
      C_cmp (Module.finrank K (hnE.sub r_idx)) (Module.finrank K (hnF.sub s_idx)) ≤
      C_act (Module.finrank K (hnE.sub r_idx)) (Module.finrank K (hnF.sub s_idx)) := by
    intro r_idx s_idx hr_pos hs_lt
    set r := Module.finrank K (hnE.sub r_idx)
    set s := Module.finrank K (hnF.sub s_idx)
    have hr1 : 1 ≤ r := by
      have h0 : (0 : Fin (hnE.p + 1)) < r_idx := hr_pos
      have := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono h0)
      rw [hnE.bot_eq, finrank_bot] at this; exact this
    have hrD : r ≤ D := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnE.sub r_idx)
    have hsD : s < D := by
      have hlt : s_idx < ⟨hnF.p, Nat.lt_succ_self hnF.p⟩ := hs_lt
      have := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono hlt)
      rwa [hnF.top_eq, finrank_top, Module.finrank_fin_fun] at this
    rw [hC_cmp_eq r s hr1 hrD hsD, hC_act_at_bdry r_idx s_idx]
    -- Helper: for each slice `l`, `finrank E_r - finrank (E_r ⊓ comap M_l F_s) = finrank (map M_l E_r ⊔ F_s) - finrank F_s`!
    have hslice_rk : ∀ l : ι,
        Module.finrank K (hnE.sub r_idx) -
          Module.finrank K ↥(hnE.sub r_idx ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s_idx)) =
        Module.finrank K ↥(Submodule.map (Matrix.toLin' (M l)) (hnE.sub r_idx) ⊔ hnF.sub s_idx) -
          Module.finrank K (hnF.sub s_idx) := fun l => by
      let φ : hnE.sub r_idx →ₗ[K] (Fin D → K) := (Matrix.toLin' (M l)).comp (hnE.sub r_idx).subtype
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hrg : LinearMap.range φ = Submodule.map (Matrix.toLin' (M l)) (hnE.sub r_idx) := by ext y; simp [φ]
      -- Also apply rank-nullity to `ψ : hnE.sub r_idx →ₗ[K] (K^D ⧸ hnF.sub s_idx)`!
      let π := Submodule.mkQ (hnF.sub s_idx)
      let ψ : hnE.sub r_idx →ₗ[K] ((Fin D → K) ⧸ hnF.sub s_idx) := π.comp φ
      have hrn2 := LinearMap.finrank_range_add_finrank_ker ψ
      have hker_eq : Module.finrank K (LinearMap.ker ψ) =
          Module.finrank K ↥(hnE.sub r_idx ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s_idx)) := by
        have hmap : (LinearMap.ker ψ).map (hnE.sub r_idx).subtype =
            hnE.sub r_idx ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s_idx) := by
          ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, ψ, φ, π, LinearMap.comp_apply,
            Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_inf,
            Submodule.mem_comap]
          exact ⟨fun ⟨⟨y, hy⟩, hmem, heq⟩ => heq ▸ ⟨hy, hmem⟩, fun ⟨hx, hmem⟩ => ⟨⟨x, hx⟩, hmem, rfl⟩⟩
        rw [← hmap]
        exact (Submodule.equivMapOfInjective _ Subtype.val_injective (LinearMap.ker ψ)).finrank_eq
      have hrg2 : Module.finrank K (LinearMap.range ψ) =
          Module.finrank K ↥(Submodule.map (Matrix.toLin' (M l)) (hnE.sub r_idx) ⊔ hnF.sub s_idx) -
            Module.finrank K (hnF.sub s_idx) := by
        let qmap : ↥(Submodule.map (Matrix.toLin' (M l)) (hnE.sub r_idx) ⊔ hnF.sub s_idx) →ₗ[K]
            ((Fin D → K) ⧸ hnF.sub s_idx) := π.comp (Submodule.subtype _)
        have hq_rg : LinearMap.range qmap = LinearMap.range ψ := by
          ext z; simp only [LinearMap.mem_range, qmap, ψ, φ, π, LinearMap.comp_apply, Submodule.coe_subtype]
          constructor
          · rintro ⟨⟨y, hy⟩, rfl⟩
            obtain ⟨a, ⟨x, hx, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
            exact ⟨⟨x, hx⟩, by rw [map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hb, add_zero]⟩
          · rintro ⟨⟨x, hx⟩, rfl⟩
            exact ⟨⟨Matrix.toLin' (M l) x, Submodule.mem_sup_left ⟨x, hx, rfl⟩⟩, rfl⟩
        have hq_ker : Module.finrank K (LinearMap.ker qmap) = Module.finrank K (hnF.sub s_idx) := by
          have hmap : (LinearMap.ker qmap).map (Submodule.subtype _) = hnF.sub s_idx := by
            ext y; simp only [Submodule.mem_map, LinearMap.mem_ker, qmap, π, LinearMap.comp_apply,
              Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact ⟨fun ⟨⟨z, _⟩, hz, heq⟩ => heq ▸ hz, fun hy => ⟨⟨y, Submodule.mem_sup_right hy⟩, hy, rfl⟩⟩
          calc Module.finrank K (LinearMap.ker qmap)
              = Module.finrank K ((LinearMap.ker qmap).map (Submodule.subtype _)) :=
                (Submodule.equivMapOfInjective (Submodule.subtype _) (Submodule.injective_subtype _) (LinearMap.ker qmap)).finrank_eq
            _ = Module.finrank K (hnF.sub s_idx) := by rw [hmap]
        have hrnq := LinearMap.finrank_range_add_finrank_ker qmap
        rw [hq_rg, hq_ker] at hrnq; omega
      rw [hker_eq, hrg2] at hrn2; omega
    by_cases hr_top : r = D
    · have hE_top : hnE.sub r_idx = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hr_top)
      by_cases hs0 : s = 0
      · have hF_bot : hnF.sub s_idx = ⊥ := Submodule.finrank_eq_zero.mp hs0
        rw [if_pos ⟨hr_top, hs0⟩]
        have hsum_R : ∑ l : ι, (Module.finrank K (hnE.sub r_idx) -
            Module.finrank K ↥(hnE.sub r_idx ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s_idx))) = R := by
          dsimp only [R]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hslice_rk l, hE_top, hF_bot, sup_bot_eq, finrank_bot, Nat.sub_zero, Submodule.map_top]; rfl
        exact_mod_cast hsum_R.ge
      · rw [if_neg (fun h => hs0 h.2), if_neg hs0, if_pos hr_top]
        -- Transpose strict fullness on `W := dotPerp (hnF.sub s_idx)`!
        let W := dotPerp (hnF.sub s_idx)
        have hW_dim : Module.finrank K W = D - s := by
          have := finrank_add_finrank_dotPerp (hnF.sub s_idx); dsimp only [s, W] at *; omega
        have hW_ne_bot : W ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hW_dim; omega
        have hW_ne_top : W ≠ ⊤ := fun h0 => by rw [h0, finrank_top, Module.finrank_fin_fun] at hW_dim; omega
        have hT_strict := (isStrictlyFull_transpose_of_isStrictlyFull hstrict).2 W hW_ne_bot hW_ne_top
        have hT_le := finrank_imageSpan_le_sum (fun l => (M l)ᵀ) W
        -- Show `finrank (map (M l)ᵀ W) = D - finrank (comap (M l) (hnF.sub s_idx))`!
        have hT_eq : ∀ l : ι, Module.finrank K (Submodule.map (Matrix.toLin' (M l)ᵀ) W) =
            Module.finrank K (hnE.sub r_idx) -
              Module.finrank K ↥(hnE.sub r_idx ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s_idx)) := fun l => by
          rw [hE_top, top_inf_eq, finrank_top, Module.finrank_fin_fun]
          have hperp : dotPerp (Submodule.map (Matrix.toLin' (M l)ᵀ) W) =
              Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s_idx) := by
            ext x; simp only [dotPerp, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
              Set.mem_setOf_eq, Submodule.mem_map, Submodule.mem_comap, Matrix.toLin'_apply]
            have htr_dot : ∀ u v : Fin D → K, (M l)ᵀ *ᵥ u ⬝ᵥ v = M l *ᵥ v ⬝ᵥ u := fun u v => by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
            have hpp_eq : dotPerp W = hnF.sub s_idx :=
              (Submodule.eq_of_le_of_finrank_eq (fun y hy w hw => by rw [dotProduct_comm]; exact hw y hy) (by
                have h1 := finrank_add_finrank_dotPerp (hnF.sub s_idx)
                have h2 := finrank_add_finrank_dotPerp W
                dsimp only [W] at h2 ⊢; omega)).symm
            constructor
            · intro hx
              have hpp : M l *ᵥ x ∈ dotPerp W := fun w hw => by
                have h1 := hx ((M l)ᵀ *ᵥ w) ⟨w, hw, rfl⟩
                rw [dotProduct_comm, htr_dot] at h1
                exact h1
              rwa [hpp_eq] at hpp
            · rintro hx _ ⟨w, hw, rfl⟩
              rw [dotProduct_comm, htr_dot, dotProduct_comm]
              exact hw (M l *ᵥ x) hx
          have hsum := finrank_add_finrank_dotPerp (Submodule.map (Matrix.toLin' (M l)ᵀ) W)
          rw [hperp] at hsum; omega
        have hnat : D - s + 1 ≤ ∑ l : ι, (Module.finrank K (hnE.sub r_idx) -
            Module.finrank K ↥(hnE.sub r_idx ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s_idx))) := by
          simp_rw [← hT_eq]; omega
        exact_mod_cast hnat
    · -- `0 < r < D`, so `hnE.sub r_idx ≠ ⊥, ⊤`, hence `r + 1 ≤ finrank (imageSpan M (hnE.sub r_idx))`!
      have hE_ne_bot : hnE.sub r_idx ≠ ⊥ := fun h0 => by
        have : r = 0 := by dsimp only [r]; rw [h0, finrank_bot]
        omega
      have hE_ne_top : hnE.sub r_idx ≠ ⊤ := fun h0 => by
        have : r = D := by dsimp only [r]; rw [h0, finrank_top, Module.finrank_fin_fun]
        exact hr_top this
      have hstr := hstrict.2 (hnE.sub r_idx) hE_ne_bot hE_ne_top
      have hsup_bd := hsubadd_sup (hnF.sub s_idx) (fun l => Submodule.map (Matrix.toLin' (M l)) (hnE.sub r_idx))
      have hdim_img : r + 1 ≤ Module.finrank K ↥(imageSpan M (hnE.sub r_idx) ⊔ hnF.sub s_idx) :=
        le_trans hstr (Submodule.finrank_mono le_sup_left)
      have hnat_tot : r + 1 - s ≤ ∑ l : ι, (Module.finrank K (hnE.sub r_idx) -
          Module.finrank K ↥(hnE.sub r_idx ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s_idx))) := by
        simp_rw [hslice_rk]
        change r + 1 - s ≤ _
        have h1 : r + 1 - s ≤ Module.finrank K ↥(imageSpan M (hnE.sub r_idx) ⊔ hnF.sub s_idx) - s :=
          Nat.sub_le_sub_right hdim_img s
        exact h1.trans hsup_bd
      by_cases hs0 : s = 0
      · rw [if_neg (fun h => hr_top h.1), if_pos hs0]
        have : r + 1 ≤ ∑ l : ι, (Module.finrank K (hnE.sub r_idx) -
            Module.finrank K ↥(hnE.sub r_idx ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s_idx))) := by omega
        exact_mod_cast this
      · rw [if_neg (fun h => hr_top h.1), if_neg hs0, if_neg hr_top]
        by_cases hsr : s ≤ r
        · rw [if_pos hsr]
          have : r - s + 1 ≤ ∑ l : ι, (Module.finrank K (hnE.sub r_idx) -
              Module.finrank K ↥(hnE.sub r_idx ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s_idx))) := by omega
          exact_mod_cast this
        · rw [if_neg hsr]
          exact Finset.sum_nonneg fun l _ => Nat.cast_nonneg _
  -- Helper: if `x r > x (r + 1)` (`r < D - 1`), then `r + 1 = finrank (hnE.sub r_idx)` for some `0 < r_idx`!
  have hjumpE : ∀ (r : ℕ) (hr : r < D - 1),
      x ⟨r, by omega⟩ ≠ x ⟨r + 1, by omega⟩ →
      ∃ r_idx : Fin (hnE.p + 1), 0 < r_idx.1 ∧ Module.finrank K (hnE.sub r_idx) = r + 1 := by
    intro r hr hne
    have hlay_ne : layE ⟨r, by omega⟩ ≠ layE ⟨r + 1, by omega⟩ := fun h => hne (by simp [x, a, h])
    have hlay_lt : layE ⟨r, by omega⟩ < layE ⟨r + 1, by omega⟩ :=
      lt_of_le_of_ne (hlayE_mono (show (⟨r, by omega⟩ : Fin D) ≤ ⟨r + 1, by omega⟩ from Nat.le_succ r)) hlay_ne
    refine ⟨(layE ⟨r + 1, by omega⟩).castSucc, ?_, ?_⟩
    · change 0 < (layE ⟨r + 1, by omega⟩).1; exact lt_of_le_of_lt (Nat.zero_le _) hlay_lt
    · have h1 := hlayE_lo ⟨r + 1, by omega⟩
      have h2 := hlayE_hi ⟨r, by omega⟩
      have h3 := Submodule.finrank_mono (hnE.strictMono.monotone (show (layE ⟨r, by omega⟩).succ ≤ (layE ⟨r + 1, by omega⟩).castSucc from hlay_lt))
      dsimp at h1 h2; omega
  have hjumpF : ∀ (s : ℕ) (hs : s < D - 1),
      y ⟨s + 1, by omega⟩ ≠ y ⟨s, by omega⟩ →
      ∃ s_idx : Fin (hnF.p + 1), s_idx.1 < hnF.p ∧ Module.finrank K (hnF.sub s_idx) = s + 1 := by
    intro s hs hne
    have hlay_ne : layF ⟨s, by omega⟩ ≠ layF ⟨s + 1, by omega⟩ := fun h => hne (by simp [y, b, h])
    have hlay_lt : layF ⟨s, by omega⟩ < layF ⟨s + 1, by omega⟩ :=
      lt_of_le_of_ne (hlayF_mono (show (⟨s, by omega⟩ : Fin D) ≤ ⟨s + 1, by omega⟩ from Nat.le_succ s)) hlay_ne
    refine ⟨(layF ⟨s + 1, by omega⟩).castSucc, (layF ⟨s + 1, by omega⟩).2, ?_⟩
    have h1 := hlayF_lo ⟨s + 1, by omega⟩
    have h2 := hlayF_hi ⟨s, by omega⟩
    have h3 := Submodule.finrank_mono (hnF.strictMono.monotone (show (layF ⟨s, by omega⟩).succ ≤ (layF ⟨s + 1, by omega⟩).castSucc from hlay_lt))
    dsimp at h1 h2; omega
  -- Apply `sum_by_parts_2d` to `f_cmp` and `f_act`, and compare term by term!
  have hcmp_le_act : ∑ p : Fin D, ∑ q : Fin D, f_cmp p q * (x p * y q) ≤
      ∑ p : Fin D, ∑ q : Fin D, f_act p q * (x p * y q) := by
    rw [sum_by_parts_2d (by omega) f_cmp x y, sum_by_parts_2d (by omega) f_act x y]
    change x ⟨D - 1, _⟩ * y ⟨0, _⟩ * C_cmp D 0 +
      y ⟨0, _⟩ * ∑ r : Fin (D - 1), (x ⟨r.1, _⟩ - x ⟨r.1 + 1, _⟩) * C_cmp (r.1 + 1) 0 +
      x ⟨D - 1, _⟩ * ∑ s : Fin (D - 1), (y ⟨s.1 + 1, _⟩ - y ⟨s.1, _⟩) * C_cmp D (s.1 + 1) +
      ∑ r : Fin (D - 1), ∑ s : Fin (D - 1),
        (x ⟨r.1, _⟩ - x ⟨r.1 + 1, _⟩) * (y ⟨s.1 + 1, _⟩ - y ⟨s.1, _⟩) * C_cmp (r.1 + 1) (s.1 + 1) ≤ _
    have hpE_pos : 0 < hnE.p := hnE.p_pos (by omega)
    have hpF_pos : 0 < hnF.p := hnF.p_pos (by omega)
    have htopE : Module.finrank K (hnE.sub ⟨hnE.p, Nat.lt_succ_self hnE.p⟩) = D := by
      rw [hnE.top_eq, finrank_top, Module.finrank_fin_fun]
    have hbotF : Module.finrank K (hnF.sub 0) = 0 := by rw [hnF.bot_eq, finrank_bot]
    have h1 : x ⟨D - 1, by omega⟩ * y ⟨0, by omega⟩ * C_cmp D 0 ≤
        x ⟨D - 1, by omega⟩ * y ⟨0, by omega⟩ * C_act D 0 := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      have h := hbdry_le ⟨hnE.p, Nat.lt_succ_self hnE.p⟩ 0 hpE_pos hpF_pos
      rwa [htopE, hbotF] at h
    have h2 : y ⟨0, by omega⟩ * ∑ r : Fin (D - 1), (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * C_cmp (r.1 + 1) 0 ≤
        y ⟨0, by omega⟩ * ∑ r : Fin (D - 1), (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * C_act (r.1 + 1) 0 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (Real.exp_pos _).le
      by_cases heq : x ⟨r.1, by omega⟩ = x ⟨r.1 + 1, by omega⟩
      · rw [heq, sub_self, zero_mul, zero_mul]
      · obtain ⟨r_idx, hr_pos, hr_dim⟩ := hjumpE r.1 r.2 heq
        have h := hbdry_le r_idx 0 hr_pos hpF_pos
        rw [hr_dim, hbotF] at h
        exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hx_anti (Nat.le_succ r.1)))
    have h3 : x ⟨D - 1, by omega⟩ * ∑ s : Fin (D - 1), (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * C_cmp D (s.1 + 1) ≤
        x ⟨D - 1, by omega⟩ * ∑ s : Fin (D - 1), (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * C_act D (s.1 + 1) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (Real.exp_pos _).le
      by_cases heq : y ⟨s.1 + 1, by omega⟩ = y ⟨s.1, by omega⟩
      · rw [heq, sub_self, zero_mul, zero_mul]
      · obtain ⟨s_idx, hs_lt, hs_dim⟩ := hjumpF s.1 s.2 heq
        have h := hbdry_le ⟨hnE.p, Nat.lt_succ_self hnE.p⟩ s_idx hpE_pos hs_lt
        rw [htopE, hs_dim] at h
        exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (hy_mono (Nat.le_succ s.1)))
    have h4 : ∑ r : Fin (D - 1), ∑ s : Fin (D - 1),
          (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * C_cmp (r.1 + 1) (s.1 + 1) ≤
        ∑ r : Fin (D - 1), ∑ s : Fin (D - 1),
          (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * C_act (r.1 + 1) (s.1 + 1) := by
      refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
      by_cases hxr : x ⟨r.1, by omega⟩ = x ⟨r.1 + 1, by omega⟩
      · rw [hxr, sub_self, zero_mul, zero_mul, zero_mul]
      · by_cases hys : y ⟨s.1 + 1, by omega⟩ = y ⟨s.1, by omega⟩
        · rw [hys, sub_self, mul_zero, zero_mul, zero_mul]
        · obtain ⟨r_idx, hr_pos, hr_dim⟩ := hjumpE r.1 r.2 hxr
          obtain ⟨s_idx, hs_lt, hs_dim⟩ := hjumpF s.1 s.2 hys
          have h := hbdry_le r_idx s_idx hr_pos hs_lt
          rw [hr_dim, hs_dim] at h
          exact mul_le_mul_of_nonneg_left h (mul_nonneg (sub_nonneg.mpr (hx_anti (Nat.le_succ r.1)))
            (sub_nonneg.mpr (hy_mono (Nat.le_succ s.1))))
    linarith
  exact ⟨a, b, ha_anti, hb_anti, hsum_a, hsum_b, by linarith⟩

/-- **Exact 1D Optimization at `D = 3`**: for all `s > 0`,
`(71 + 17 * √17) / 32 ≤ ((2 + 2 * s + s ^ 2) / 3) ^ 3 / s ^ 2`! -/
private lemma opt_dim3_s_bound {s : ℝ} (hs : 0 < s) :
    (71 + 17 * Real.sqrt 17) / 32 ≤ ((2 + 2 * s + s ^ 2) / 3) ^ 3 / s ^ 2 := by
  let f : ℝ → ℝ := fun t => (2 + 2 * t + t ^ 2) ^ 3 / (27 * t ^ 2)
  have hf_eq : ∀ t : ℝ, t ≠ 0 → ((2 + 2 * t + t ^ 2) / 3) ^ 3 / t ^ 2 = f t := fun t ht => by
    dsimp only [f]; field_simp [ht]; ring
  rw [hf_eq s hs.ne']
  let s0 : ℝ := (Real.sqrt 17 - 1) / 4
  have h17_gt1 : 1 < Real.sqrt 17 := by
    have : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs0_pos : 0 < s0 := by dsimp only [s0]; linarith
  have hs0_sq : 2 * s0 ^ 2 + s0 - 2 = 0 := by
    dsimp only [s0]
    have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    nlinarith
  -- Compute `f s0 = (71 + 17 * √17) / 32`!
  have hf_s0 : f s0 = (71 + 17 * Real.sqrt 17) / 32 := by
    dsimp only [f]
    have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have hden_ne : (27 : ℝ) * s0 ^ 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hden_ne (by norm_num : (32 : ℝ) ≠ 0)]
    dsimp only [s0]
    have h17_3 : Real.sqrt 17 ^ 3 = 17 * Real.sqrt 17 := by
      calc Real.sqrt 17 ^ 3 = Real.sqrt 17 ^ 2 * Real.sqrt 17 := by ring
        _ = 17 * Real.sqrt 17 := by rw [h17]
    have h17_4 : Real.sqrt 17 ^ 4 = 289 := by
      calc Real.sqrt 17 ^ 4 = (Real.sqrt 17 ^ 2) ^ 2 := by ring
        _ = 289 := by rw [h17]; norm_num
    have h17_5 : Real.sqrt 17 ^ 5 = 289 * Real.sqrt 17 := by
      calc Real.sqrt 17 ^ 5 = Real.sqrt 17 ^ 4 * Real.sqrt 17 := by ring
        _ = 289 * Real.sqrt 17 := by rw [h17_4]
    have h17_6 : Real.sqrt 17 ^ 6 = 4913 := by
      calc Real.sqrt 17 ^ 6 = (Real.sqrt 17 ^ 2) ^ 3 := by ring
        _ = 4913 := by rw [h17]; norm_num
    ring_nf
    rw [h17, h17_3, h17_4, h17_5, h17_6]
    ring
  -- Derivative `f'(t) = 2 * (2 + 2 t + t^2)^2 * (2 t^2 + t - 2) / (27 * t^3)`!
  have hf_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt f (2 * (2 + 2 * t + t ^ 2) ^ 2 * (2 * t ^ 2 + t - 2) / (27 * t ^ 3)) t := fun t ht => by
    have h1 : HasDerivAt (fun u : ℝ => 2 + 2 * u + u ^ 2) (2 + 2 * t) t := by
      have ha : HasDerivAt (fun u : ℝ => (2 : ℝ) + 2 * u) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_add (2 : ℝ)
      have hb : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact ha.add hb
    have hnum : HasDerivAt (fun u : ℝ => (2 + 2 * u + u ^ 2) ^ 3)
        (3 * (2 + 2 * t + t ^ 2) ^ 2 * (2 + 2 * t)) t := by
      have := h1.pow 3; convert this using 1
    have hden : HasDerivAt (fun u : ℝ => 27 * u ^ 2) (54 * t) t := by
      have := (hasDerivAt_pow 2 t).const_mul (27 : ℝ); convert this using 1; ring
    have hdiv := hnum.div hden (by positivity)
    convert hdiv using 1
    field_simp [ht.ne']; ring
  rw [← hf_s0]
  by_cases hle : s ≤ s0
  · have hanti : AntitoneOn f (Set.Ioc 0 s0) :=
      antitoneOn_of_deriv_nonpos (convex_Ioc 0 s0)
        (fun t ht => (hf_deriv t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => (hf_deriv t (by rw [interior_Ioc] at ht; exact ht.1)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ioc] at ht; have ht0 : 0 < t := ht.1
          rw [(hf_deriv t ht0).deriv]
          have hq : 2 * t ^ 2 + t - 2 ≤ 0 := by nlinarith [ht0, ht.2, hs0_sq]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hq) (by positivity))
    exact hanti ⟨hs, hle⟩ ⟨hs0_pos, le_rfl⟩ hle
  · push Not at hle
    have hmono : MonotoneOn f (Set.Ici s0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici s0)
        (fun t ht => (hf_deriv t (lt_of_lt_of_le hs0_pos (Set.mem_Ici.mp ht))).continuousAt.continuousWithinAt)
        (fun t ht => (hf_deriv t (by rw [interior_Ici] at ht; exact lt_trans hs0_pos (Set.mem_Ioi.mp ht))).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht; have ht' : s0 < t := Set.mem_Ioi.mp ht
          have ht0 : 0 < t := lt_trans hs0_pos ht'
          rw [(hf_deriv t ht0).deriv]
          have hq : 0 ≤ 2 * t ^ 2 + t - 2 := by nlinarith [ht', hs0_pos, hs0_sq]
          exact div_nonneg (mul_nonneg (by positivity) hq) (by positivity))
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hle.le) hle.le

/-- **Monotonicity in `D ≥ 3`**: for any `c > -1` and real `D ≥ 3`,
`(3 / 2) * log (1 + c / 3) ≤ (D / 2) * log (1 + c / D)`! -/
private lemma half_D_log_one_add_div_mono {c D : ℝ} (hc : -1 < c) (hD : 3 ≤ D) :
    (3 / 2 : ℝ) * Real.log (1 + c / 3) ≤ (D / 2) * Real.log (1 + c / D) := by
  let h : ℝ → ℝ := fun x => (x / 2) * Real.log (1 + c / x)
  have hh_deriv : ∀ x : ℝ, 3 ≤ x →
      HasDerivAt h ((1 / 2 : ℝ) * (Real.log (1 + c / x) - (c / x) / (1 + c / x))) x := fun x hx => by
    have hx_pos : 0 < x := by linarith
    have h1cx_pos : 0 < 1 + c / x := by
      have : -1 / x < c / x := div_lt_div_of_pos_right hc hx_pos
      have : -1 ≤ -1 / x := by rw [neg_div]; linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ x by linarith) hx_pos.le]
      linarith
    have hd1 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).div_const (2 : ℝ)
    have hd2 : HasDerivAt (fun u : ℝ => 1 + c / u) (-c / x ^ 2) x := by
      have hinv := (hasDerivAt_inv hx_pos.ne').const_mul c
      have hadd := hinv.const_add (1 : ℝ)
      convert hadd using 1; field_simp [hx_pos.ne']; ring
    have hdlog : HasDerivAt (fun u : ℝ => Real.log (1 + c / u)) ((-c / x ^ 2) / (1 + c / x)) x :=
      hd2.log h1cx_pos.ne'
    have hprod := hd1.mul hdlog
    convert hprod using 1
    field_simp [hx_pos.ne', h1cx_pos.ne']; ring
  have hmono : MonotoneOn h (Set.Ici (3 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 3)
      (fun x hx => (hh_deriv x (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hh_deriv x (by rw [interior_Ici] at hx; exact (Set.mem_Ioi.mp hx).le)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx; have hx' : 3 < x := Set.mem_Ioi.mp hx
        rw [(hh_deriv x hx'.le).deriv]
        have hx_pos : 0 < x := by linarith
        have h1cx_pos : 0 < 1 + c / x := by
          have : -1 / x < c / x := div_lt_div_of_pos_right hc hx_pos
          have : -1 ≤ -1 / x := by rw [neg_div]; linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ x by linarith) hx_pos.le]
          linarith
        have hu_pos : 0 < (1 + c / x)⁻¹ := inv_pos.mpr h1cx_pos
        have hlog := Real.log_le_sub_one_of_pos hu_pos
        rw [Real.log_inv] at hlog
        have hxc : x + c ≠ 0 := by linarith
        have hrew : (1 + c / x)⁻¹ - 1 = -((c / x) / (1 + c / x)) := by
          field_simp [h1cx_pos.ne', hx_pos.ne', hxc]; ring
        rw [hrew] at hlog
        linarith)
  exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hD) hD

/-- **Unconditional Two-Filtration Strictly-Full Lower Bound in All Dimensions `D ≥ 3`** (Theorem B''):
For EVERY number field `K`, EVERY dimension `D ≥ 3`, and EVERY strictly full tuple
`M : ι → Mat_D(K)`, we have `L3_val ≤ DB M`, where
`L3_val = (1/2) * Real.log ((71 + 17 * Real.sqrt 17) / 32) > Real.log 2`!
This uniformly separates every strictly full tuple in dimension `D ≥ 3` strictly above the
exact dimension-2 minimum `log 2`! -/
theorem strictlyFull_two_filtration_bound {D : ℕ} (hD : 3 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M) :
    L3_val ≤ DB M := by
  classical
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD1pos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let R : ℕ := ∑ i : ι, (M i).rank
  -- First note `D + 1 ≤ R` by `strictlyFull_deletion_ker_eq_bot`!
  have hR_ge : D + 1 ≤ R := by
    have hex_ne : ∃ l : ι, 0 < (M l).rank := by
      by_contra hall; push Not at hall
      have h0 : ∑ l : ι, (M l).rank = 0 := Finset.sum_eq_zero fun l _ => Nat.eq_zero_of_le_zero (hall l)
      have hge := sum_rank_ge_dim hstrict.1
      have hrew : ∑ l : ι, Module.finrank K (LinearMap.range (Matrix.toLin' (M l))) = ∑ l : ι, (M l).rank :=
        Finset.sum_congr rfl fun l _ => rfl
      omega
    obtain ⟨l0, hl0⟩ := hex_ne
    have hdel0 := (strictlyFull_deletion_ker_eq_bot (by omega) hstrict l0).2
    have hadd := Finset.add_sum_erase Finset.univ (fun l : ι => (M l).rank) (Finset.mem_univ l0)
    dsimp only [R]; omega
  by_cases hR1 : R = D + 1
  · -- Case 1: `R = D + 1` ⇒ `DB M ≥ gMin D ≥ L3_val`!
    have hg := strictlyFull_rankSum_D_add_one_DB_ge (by omega : 2 ≤ D) hstrict hR1
    refine le_trans ?_ hg
    -- Prove `L3_val ≤ gMin D` for all `D ≥ 3`!
    have hL3_lt5 : (71 + 17 * Real.sqrt 17) / 32 < 5 := by
      have h17 : 17 * Real.sqrt 17 < 72 := by
        have hsq : (17 * Real.sqrt 17) ^ 2 < 72 ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 17)]; norm_num
        nlinarith [Real.sqrt_nonneg 17]
      linarith
    by_cases hD3 : D = 3
    · subst hD3
      unfold L3_val gMin
      have h3 : Real.log 4 - (3 : ℝ) / 2 * Real.log (1 + 1 / (3 : ℝ)) =
          (1 / 2 : ℝ) * Real.log (27 / 4) := by
        have h43 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
        rw [h43, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
        have h27 : Real.log 27 = 3 * Real.log 3 := by
          rw [show (27 : ℝ) = 3 ^ 3 from by norm_num, Real.log_pow]; push_cast; rfl
        rw [h27]; ring
      push_cast; rw [h3]
      have hpos : (0 : ℝ) < (71 + 17 * Real.sqrt 17) / 32 := by positivity
      linarith [Real.log_le_log hpos (by linarith : (71 + 17 * Real.sqrt 17) / 32 ≤ 27 / 4)]
    · have hD4 : 4 ≤ D := by omega
      have hlt_half := semistable_bound_lt_half D (by omega)
      have hlog5 : Real.log 5 ≤ Real.log ((D : ℝ) + 1) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (show 5 ≤ D + 1 by omega))
      -- Show `L3_val ≤ log 5 - 1 / 2` (i.e. `(71 + 17 √17) / 32 ≤ 25 / e`)!
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h25e : (5 : ℝ) < 25 / Real.exp 1 := by
        rw [lt_div_iff₀ (Real.exp_pos 1)]; linarith
      have hlog_ineq : L3_val < Real.log 5 - 1 / 2 := by
        unfold L3_val
        have h1 := Real.log_lt_log (by positivity : (0 : ℝ) < (71 + 17 * Real.sqrt 17) / 32) (hL3_lt5.trans h25e)
        rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at h1
        have h25 : Real.log 25 = 2 * Real.log 5 := by
          rw [show (25 : ℝ) = 5 ^ 2 from by norm_num, Real.log_pow]; push_cast; rfl
        rw [h25] at h1; linarith
      unfold gMin; push_cast; linarith
  · -- Case 2: `R ≥ D + 2`, so `1 ≤ R - D - 1`!
    have hR2 : 1 ≤ R - D - 1 := by omega
    refine DB_ge_of_degZero_energy_bound (by omega) hstrict.1 fun P hfin hdegE hdegF => ?_
    obtain ⟨a, b, ha_anti, hb_anti, hsum_a, hsum_b, hcmp⟩ :=
      two_filtration_comparison_bound (by omega) hstrict P hfin hdegE hdegF
    -- Define `p = exp(2 a_{D-1} - 2 b_0)` and `t = (∏_{i < D-1} exp(2 a_i - 2 b_{i+1}))^{1/(D-1)}`!
    let p : ℝ := Real.exp (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨0, by omega⟩)
    let u : Fin (D - 1) → ℝ := fun i => 2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩
    let avg_u : ℝ := (∑ i : Fin (D - 1), u i) / ((D - 1 : ℕ) : ℝ)
    let t : ℝ := Real.exp avg_u
    have hp_pos : 0 < p := Real.exp_pos _
    have ht_pos : 0 < t := Real.exp_pos _
    -- Identity: `p * t^(D - 1) = 1` (since `2 a_{D-1} - 2 b_0 + ∑_{i < D-1} (2 a_i - 2 b_{i+1}) = 2 ∑ a - 2 ∑ b = 0`)!
    have hsum_u : (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨0, by omega⟩) + ∑ i : Fin (D - 1), u i = 0 := by
      have ha_sum : a ⟨D - 1, by omega⟩ + ∑ i : Fin (D - 1), a ⟨i.1, by omega⟩ = ∑ i : Fin D, a i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨D - 1, by omega⟩ : Fin D))]
        congr 1
        refine Finset.sum_bij (fun i _ => (⟨i.1, by omega⟩ : Fin D))
          (fun i _ => Finset.mem_erase.mpr ⟨fun h => by have h' := congrArg Fin.val h; dsimp at h'; omega, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun k hk => ⟨⟨k.1, by have hne := Finset.ne_of_mem_erase hk; have hk2 := k.2; have : k.1 ≠ D - 1 := fun h => hne (Fin.ext h); omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      have hb_sum : b ⟨0, by omega⟩ + ∑ i : Fin (D - 1), b ⟨i.1 + 1, by omega⟩ = ∑ j : Fin D, b j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin D))]
        congr 1
        refine Finset.sum_bij (fun i _ => (⟨i.1 + 1, by omega⟩ : Fin D))
          (fun i _ => Finset.mem_erase.mpr ⟨fun h => by have h' := congrArg Fin.val h; dsimp at h'; omega, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega))
          (fun k hk => ⟨⟨k.1 - 1, by have hne := Finset.ne_of_mem_erase hk; have hk2 := k.2; have : k.1 ≠ 0 := fun h => hne (Fin.ext h); omega⟩,
            Finset.mem_univ _, Fin.ext (by have hne := Finset.ne_of_mem_erase hk; have : k.1 ≠ 0 := fun h => hne (Fin.ext h); dsimp; omega)⟩)
          (fun _ _ => rfl)
      have hu_eq : ∑ i : Fin (D - 1), u i =
          2 * (∑ i : Fin (D - 1), a ⟨i.1, by omega⟩) - 2 * (∑ i : Fin (D - 1), b ⟨i.1 + 1, by omega⟩) := by
        dsimp only [u]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hu_eq]; linarith
    -- AM–GM: `(D - 1) * t ≤ ∑_{i < D-1} exp(u i)`!
    have hdiag_ge : ((D - 1 : ℕ) : ℝ) * t ≤
        ∑ i : Fin (D - 1), Real.exp (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩) := by
      have hterm : ∀ i : Fin (D - 1),
          t * (1 + (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩) - avg_u) ≤
            Real.exp (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩) := fun i => by
        have h1 := Real.add_one_le_exp ((2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩) - avg_u)
        have hmul := mul_le_mul_of_nonneg_left h1 ht_pos.le
        dsimp only [t] at hmul ⊢
        rw [← Real.exp_add] at hmul
        have harg : avg_u + ((2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩) - avg_u) =
            2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩ := by ring
        rw [harg] at hmul; linarith
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (D - 1)))) fun i _ => hterm i
      have hL : ∑ i : Fin (D - 1), t * (1 + (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩) - avg_u) =
          ((D - 1 : ℕ) : ℝ) * t := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hu_sum : ∑ i : Fin (D - 1), (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩) =
            ((D - 1 : ℕ) : ℝ) * avg_u := by
          dsimp only [avg_u, u]; rw [mul_div_cancel₀ _ hD1pos.ne']
        rw [hu_sum]; ring
      linarith
    -- Endpoint AM–GM: `2 * √(p * t) ≤ exp(2 a_0 - 2 b_0) + exp(2 a_{D-1} - 2 b_{D-1})`!
    have hend_ge : 2 * Real.sqrt (p * t) ≤
        Real.exp (2 * a ⟨0, by omega⟩ - 2 * b ⟨0, by omega⟩) +
        Real.exp (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨D - 1, by omega⟩) := by
      have hmax_ge : avg_u ≤ 2 * a ⟨0, by omega⟩ - 2 * b ⟨D - 1, by omega⟩ := by
        dsimp only [avg_u]
        rw [div_le_iff₀ hD1pos]
        calc ∑ i : Fin (D - 1), u i
            ≤ ∑ _i : Fin (D - 1), (2 * a ⟨0, by omega⟩ - 2 * b ⟨D - 1, by omega⟩) := by
              refine Finset.sum_le_sum fun i _ => ?_
              dsimp only [u]
              have h1 := ha_anti (show (⟨0, by omega⟩ : Fin D) ≤ ⟨i.1, by omega⟩ from Nat.zero_le i.1)
              have h2 := hb_anti (show (⟨i.1 + 1, by omega⟩ : Fin D) ≤ ⟨D - 1, by omega⟩ from show i.1 + 1 ≤ D - 1 by omega)
              linarith
          _ = (2 * a ⟨0, by omega⟩ - 2 * b ⟨D - 1, by omega⟩) * ((D - 1 : ℕ) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      have hprod_ge : p * t ≤ Real.exp (2 * a ⟨0, by omega⟩ - 2 * b ⟨0, by omega⟩) *
          Real.exp (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨D - 1, by omega⟩) := by
        dsimp only [p, t]; rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_; linarith
      have hrt := Real.sqrt_le_sqrt hprod_ge
      have ham := two_mul_le_add_sq (Real.sqrt (Real.exp (2 * a ⟨0, by omega⟩ - 2 * b ⟨0, by omega⟩)))
        (Real.sqrt (Real.exp (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨D - 1, by omega⟩)))
      rw [Real.sq_sqrt (Real.exp_pos _).le, Real.sq_sqrt (Real.exp_pos _).le,
        mul_assoc, ← Real.sqrt_mul (Real.exp_pos _).le] at ham
      linarith
    -- Put `s := √(p / t) > 0`; check `p ≤ t` (so `s ≤ 1`), `t = s^{-2/D}`, and `T ≥ t * (D - 1 + 2 s + s^2)`!
    let s : ℝ := Real.sqrt (p / t)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hp_pos ht_pos)
    have hs_sq : s ^ 2 = p / t := Real.sq_sqrt (div_nonneg hp_pos.le ht_pos.le)
    have hp_eq : p = s ^ 2 * t := by rw [hs_sq, div_mul_cancel₀ _ ht_pos.ne']
    have hsqrt_pt : Real.sqrt (p * t) = s * t := by
      rw [hp_eq, show s ^ 2 * t * t = (s * t) ^ 2 by ring, Real.sqrt_sq (mul_pos hs_pos ht_pos).le]
    have hp_le_t : p ≤ t := by
      dsimp only [p, t]; refine Real.exp_le_exp.mpr ?_
      dsimp only [avg_u]; rw [le_div_iff₀ hD1pos]
      calc (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨0, by omega⟩) * ((D - 1 : ℕ) : ℝ)
          = ∑ _i : Fin (D - 1), (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨0, by omega⟩) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ i : Fin (D - 1), u i := by
            refine Finset.sum_le_sum fun i _ => ?_
            dsimp only [u]
            have h1 := ha_anti (show (⟨i.1, by omega⟩ : Fin D) ≤ ⟨D - 1, by omega⟩ from show i.1 ≤ D - 1 by omega)
            have h2 := hb_anti (show (⟨0, by omega⟩ : Fin D) ≤ ⟨i.1 + 1, by omega⟩ from Nat.zero_le _)
            linarith
    have hlog_t : Real.log t = -(2 / (D : ℝ)) * Real.log s := by
      have hlog_p : Real.log p + ((D - 1 : ℕ) : ℝ) * Real.log t = 0 := by
        dsimp only [p, t]; rw [Real.log_exp, Real.log_exp]
        dsimp only [avg_u]; rw [mul_div_cancel₀ _ hD1pos.ne']; exact hsum_u
      have hlog_s : 2 * Real.log s = Real.log p - Real.log t := by
        have h1 := congrArg Real.log hs_sq
        rw [Real.log_pow, Real.log_div hp_pos.ne' ht_pos.ne'] at h1; push_cast at h1; exact h1
      have hD_cast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hD_cast] at hlog_p
      field_simp [hDpos.ne']; linarith
    -- Lower bound `T ≥ t * (D - 1 + 2 s + s^2) = D * t * (1 + (-1 + 2 s + s^2) / D)`!
    have hT_ge : t * (((D - 1 : ℕ) : ℝ) + 2 * s + s ^ 2) ≤
        ∑ v : InfinitePlace K, infWeight v * ∑ i : ι, frobNormSq (P.archOp v (M i)) := by
      have hR_term : p ≤ ((R - D - 1 : ℕ) : ℝ) * p := by
        have h1 : (1 : ℝ) ≤ ((R - D - 1 : ℕ) : ℝ) := by exact_mod_cast hR2
        nlinarith
      have h1 : ((D - 1 : ℕ) : ℝ) * t + 2 * Real.sqrt (p * t) + p ≤
          ∑ v : InfinitePlace K, infWeight v * ∑ i : ι, frobNormSq (P.archOp v (M i)) := by
        linarith
      rw [hsqrt_pt, hp_eq] at h1; linarith
    -- Take logs and apply `half_D_log_one_add_div_mono` + `opt_dim3_s_bound`!
    let c : ℝ := -1 + 2 * s + s ^ 2
    have hc_gt : -1 < c := by dsimp only [c]; nlinarith [hs_pos]
    have h1cD_pos : 0 < 1 + c / (D : ℝ) := by
      have : -1 / (D : ℝ) < c / (D : ℝ) := div_lt_div_of_pos_right hc_gt hDpos
      have : -1 ≤ -1 / (D : ℝ) := by rw [neg_div]; linarith [div_le_one_of_le₀ (show (1 : ℝ) ≤ (D : ℝ) by exact_mod_cast (by omega : 1 ≤ D)) hDpos.le]
      linarith
    have hfactor : t * (((D - 1 : ℕ) : ℝ) + 2 * s + s ^ 2) = (D : ℝ) * (t * (1 + c / (D : ℝ))) := by
      have hD_cast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [hD_cast]; dsimp only [c]; field_simp [hDpos.ne']; ring
    have hlog_ge : 2 * L3_val / (D : ℝ) ≤ Real.log (t * (1 + c / (D : ℝ))) := by
      rw [Real.log_mul ht_pos.ne' h1cD_pos.ne', hlog_t]
      have hmono := half_D_log_one_add_div_mono hc_gt (by exact_mod_cast hD : (3 : ℝ) ≤ (D : ℝ))
      have hopt := opt_dim3_s_bound hs_pos
      have h3_pos : 0 < 1 + c / 3 := by dsimp only [c]; nlinarith [hs_pos]
      have hopt_log : L3_val ≤ (3 / 2 : ℝ) * Real.log (1 + c / 3) - Real.log s := by
        unfold L3_val
        have hrew : ((2 + 2 * s + s ^ 2) / 3) ^ 3 / s ^ 2 = (1 + c / 3) ^ 3 / s ^ 2 := by
          dsimp only [c]; ring
        rw [hrew] at hopt
        have hlg := Real.log_le_log (by positivity : (0 : ℝ) < (71 + 17 * Real.sqrt 17) / 32) hopt
        rw [Real.log_div (pow_pos h3_pos 3).ne' (pow_pos hs_pos 2).ne', Real.log_pow, Real.log_pow] at hlg
        push_cast at hlg; linarith
      have hcomb : L3_val ≤ ((D : ℝ) / 2) * Real.log (1 + c / (D : ℝ)) - Real.log s := by linarith
      have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hDpos.le)
      have hR : 2 / (D : ℝ) * (((D : ℝ) / 2) * Real.log (1 + c / (D : ℝ)) - Real.log s) =
          -(2 / (D : ℝ)) * Real.log s + Real.log (1 + c / (D : ℝ)) := by field_simp [hDpos.ne']; ring
      have hL : 2 * L3_val / (D : ℝ) = 2 / (D : ℝ) * L3_val := by ring
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log (mul_pos ht_pos h1cD_pos)] at hexp
    have hmulD := mul_le_mul_of_nonneg_left hexp hDpos.le
    rw [← hfactor] at hmulD
    exact hmulD.trans hT_ge

end TwoFiltrationBound

/-! ## Section 3: Exact Dimension-3 Strictly-Full Minimum — `R ≥ 6` (`dim3_rankSum_ge6_DB_ge`) -/

section Dim3RankSumGe6

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 800000 in
/-- **Elementary 2D Adelic Three-Line Inequality** (Equation (5) of §2.2):
In a 2-dimensional subspace `U ≤ K^3` equipped with the restriction of `E : AdelicMetric K 3`,
any three pairwise distinct 1-dimensional subspaces `K_0, K_1, K_2 ≤ U` satisfy
`(3 / 2) * deg E U + (3 / 4) * Real.log (4 / 3) ≤ ∑ i : Fin 3, (deg E U - deg E (K_i))`. -/
lemma three_line_adelic_ineq (E : AdelicMetric K 3) (U : Submodule K (Fin 3 → K))
    (hUdim : Module.finrank K U = 2)
    (L : Fin 3 → Submodule K (Fin 3 → K))
    (hLle : ∀ i, L i ≤ U) (hLdim : ∀ i, Module.finrank K (L i) = 1)
    (hLdisj : ∀ i j : Fin 3, i ≠ j → L i ⊓ L j = ⊥) :
    (3 / 2 : ℝ) * deg E U + (3 / 4 : ℝ) * Real.log (4 / 3) ≤
      ∑ i : Fin 3, (deg E U - deg E (L i)) := by
  classical
  -- Express `U` via an injective `3 × 2` basis matrix `B_U`, and each `L i` via `v_i = B_U *ᵥ z_i` (`z_i ∈ K^2 \ {0}`)!
  let B_U : Matrix (Fin 3) (Fin 2) K := (basisMat U).submatrix id (finCongr hUdim.symm)
  have hBU_inj : Function.Injective (Matrix.toLin' B_U) := by
    intro x y hxy
    have h1 : Matrix.toLin' (basisMat U) (x ∘ finCongr hUdim) = Matrix.toLin' (basisMat U) (y ∘ finCongr hUdim) := by
      ext p; have hp := congrFun hxy p
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B_U, Matrix.submatrix_apply, id_eq] at hp ⊢
      rw [← Equiv.sum_comp (finCongr hUdim).symm, ← Equiv.sum_comp (finCongr hUdim).symm]
      simpa [Function.comp_apply] using hp
    have h2 := basisMat_injective U h1
    ext j; have := congrFun h2 ((finCongr hUdim).symm j); simpa using this
  have hBU_range : LinearMap.range (Matrix.toLin' B_U) = U := by
    rw [← basisMat_range U]; ext v; simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩; refine ⟨x ∘ finCongr hUdim, ?_⟩
      ext p; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B_U, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      rw [← Equiv.sum_comp (finCongr hUdim).symm]; exact Finset.sum_congr rfl fun _ _ => by simp
    · rintro ⟨x, rfl⟩; refine ⟨x ∘ (finCongr hUdim).symm, ?_⟩
      ext p; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B_U, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      rw [← Equiv.sum_comp (finCongr hUdim)]; exact Finset.sum_congr rfl fun _ _ => by simp
  have hex_z : ∀ i : Fin 3, ∃ z : Fin 2 → K, z ≠ 0 ∧
      Submodule.span K {B_U *ᵥ z} = L i := fun i => by
    have hne : L i ≠ ⊥ := fun h0 => by have hdi := hLdim i; rw [h0, finrank_bot] at hdi; norm_num at hdi
    obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hvU : v ∈ LinearMap.range (Matrix.toLin' B_U) := hBU_range.symm ▸ hLle i hvL
    obtain ⟨z, hz⟩ := hvU
    have hz' : B_U *ᵥ z = v := hz
    have hz0 : z ≠ 0 := fun h => hv0 (by rw [← hz', h, Matrix.mulVec_zero])
    refine ⟨z, hz0, Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hz'.symm ▸ hvL))) ?_⟩
    rw [finrank_span_singleton (hz'.symm ▸ hv0), hLdim i]
  choose z hz_ne hz_span using hex_z
  -- Define `1`-column basis matrices `M_i` of `L i`, and `2 × 2` pair determinants `d_{ij} ≠ 0`!
  let Mcol : Fin 3 → Matrix (Fin 3) (Fin 1) K := fun i => Matrix.of fun p _ => (B_U *ᵥ z i) p
  have hMcol_inj : ∀ i, Function.Injective (Matrix.toLin' (Mcol i)) := fun i x y hxy => by
    have hne : B_U *ᵥ z i ≠ 0 := fun h0 => hz_ne i (hBU_inj (by simpa [Matrix.toLin'_apply] using h0))
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
    have h1 := congrFun hxy p
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Mcol, Matrix.of_apply] at h1
    ext j; fin_cases j; exact mul_left_cancel₀ hp h1
  have hMcol_range : ∀ i, LinearMap.range (Matrix.toLin' (Mcol i)) = L i := fun i => by
    rw [← hz_span i]; apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have h1 : Mcol i *ᵥ x = x 0 • (B_U *ᵥ z i) := by ext p; simp [Matrix.mulVec, dotProduct, Mcol, mul_comm]
      rw [Matrix.toLin'_apply, h1]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨fun _ => 1, by ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Mcol]⟩
  let det2 : (Fin 2 → K) → (Fin 2 → K) → K := fun a b => a 0 * b 1 - a 1 * b 0
  have hdet_ne : ∀ i j : Fin 3, i ≠ j → det2 (z i) (z j) ≠ 0 := fun i j hij h0 => by
    have hlin : ∃ c : K, z i = c • z j := by
      by_cases hj0 : z j 0 ≠ 0
      · refine ⟨z i 0 / z j 0, funext fun r => ?_⟩
        fin_cases r
        · simp [div_mul_cancel₀ _ hj0]
        · dsimp only [det2] at h0; simp only [Pi.smul_apply, smul_eq_mul]
          change z i 1 = z i 0 / z j 0 * z j 1
          rw [div_mul_eq_mul_div, eq_div_iff hj0]; linear_combination -h0
      · push Not at hj0
        have hj1 : z j 1 ≠ 0 := fun h1 => hz_ne j (funext fun r => by fin_cases r <;> assumption)
        have hi0 : z i 0 = 0 := by dsimp only [det2] at h0; rw [hj0, mul_zero, sub_zero] at h0; exact (mul_eq_zero.mp h0).resolve_right hj1
        refine ⟨z i 1 / z j 1, funext fun r => ?_⟩
        fin_cases r
        · simp [hi0, hj0]
        · simp [div_mul_cancel₀ _ hj1]
    obtain ⟨c, hc⟩ := hlin
    have hmem : B_U *ᵥ z i ∈ L i ⊓ L j := by
      refine ⟨hz_span i ▸ Submodule.subset_span rfl, ?_⟩
      rw [hc, Matrix.mulVec_smul]; exact (L j).smul_mem c (hz_span j ▸ Submodule.subset_span rfl)
    rw [hLdisj i j hij, Submodule.mem_bot] at hmem
    exact hz_ne i (hBU_inj (by simpa [Matrix.toLin'_apply] using hmem))
  let Dprod : K := det2 (z 0) (z 1) * det2 (z 0) (z 2) * det2 (z 1) (z 2)
  have hDprod_ne : Dprod ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hdet_ne 0 1 (by decide)) (hdet_ne 0 2 (by decide))) (hdet_ne 1 2 (by decide))
  -- Step 1: Archimedean local bound at every infinite place `v`:
  -- `(4/3)^3 * (archLocalGramDet E v B_U)^3 * (v Dprod)^2 ≤ (∏ i, archLocalGramDet E v (Mcol i))^2`!
  have harch_v : ∀ v : InfinitePlace K,
      (4 / 3 : ℝ) ^ 3 * (archLocalGramDet E v B_U) ^ 3 * (v Dprod) ^ 2 ≤
        (∏ i : Fin 3, archLocalGramDet E v (Mcol i)) ^ 2 := by
    intro v
    have hBU_v_inj : Function.Injective (Matrix.toLin' (E.archMat v * B_U.map v.embedding)) := by
      intro x y hxy
      have h1 := congrArg ((E.archMat v)⁻¹ *ᵥ ·) hxy
      simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (E.archUnit v), Matrix.one_mul] at h1
      have h1' : Matrix.toLin' (B_U.map v.embedding) x = Matrix.toLin' (B_U.map v.embedding) y := h1
      exact injective_toLin_map v.embedding hBU_inj h1'
    obtain ⟨C, hC_u, hUC_orth, _, hC_norm⟩ := exists_orthonormal_basis_cols hBU_v_inj
    let W : Matrix (Fin 3) (Fin 2) ℂ := E.archMat v * B_U.map v.embedding * C
    let w : Fin 3 → (Fin 2 → ℂ) := fun i => C⁻¹ *ᵥ (fun r => v.embedding (z i r))
    have hMcol_eq : ∀ i, archLocalGramDet E v (Mcol i) = ‖w i 0‖ ^ 2 + ‖w i 1‖ ^ 2 := fun i => by
      have hvec : (E.archMat v * (Mcol i).map v.embedding) *ᵥ (fun _ : Fin 1 => (1 : ℂ)) = W *ᵥ w i := by
        ext p
        have h1 : (E.archMat v * (Mcol i).map v.embedding) *ᵥ (fun _ : Fin 1 => (1 : ℂ)) =
            (E.archMat v * B_U.map v.embedding) *ᵥ (fun r => v.embedding (z i r)) := by
          ext q; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.mul_apply, Matrix.map_apply,
            Mcol, Matrix.of_apply, mul_one, map_sum, map_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [congrFun h1 p]
        dsimp only [W, w]
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv C hC_u, Matrix.mul_one]
      have hgram_eq : archLocalGramDet E v (Mcol i) = (star (W *ᵥ w i) ⬝ᵥ (W *ᵥ w i)).re := by
        unfold archLocalGramDet gramDet
        rw [Matrix.det_fin_one, Matrix.mul_apply]
        have h1 : (E.archMat v * (Mcol i).map v.embedding)ᴴ 0 = star (W *ᵥ w i) := by
          ext p; have hp := congrFun hvec p
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, mul_one] at hp
          rw [Matrix.conjTranspose_apply, hp]; rfl
        have h2 : (fun p => (E.archMat v * (Mcol i).map v.embedding) p 0) = W *ᵥ w i := by
          ext p; have hp := congrFun hvec p
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_one, mul_one] using hp
        change (∑ p : Fin 3, (E.archMat v * (Mcol i).map v.embedding)ᴴ 0 p *
          (E.archMat v * (Mcol i).map v.embedding) p 0).re = _
        have h1p : ∀ p : Fin 3, (E.archMat v * (Mcol i).map v.embedding)ᴴ 0 p = star (W *ᵥ w i) p :=
          fun p => congrFun h1 p
        have h2p : ∀ p : Fin 3, (E.archMat v * (Mcol i).map v.embedding) p 0 = (W *ᵥ w i) p :=
          fun p => congrFun h2 p
        simp_rw [h1p, h2p]; rfl
      rw [hgram_eq, ← dotProduct_conjTranspose_mul_self, hUC_orth, Matrix.one_mulVec,
        re_dotProduct_star_self, Fin.sum_univ_two]
    have hw_pos : ∀ i, 0 < ‖w i 0‖ ^ 2 + ‖w i 1‖ ^ 2 := fun i => by
      rw [← hMcol_eq i]; exact archLocalGramDet_pos E v (hMcol_inj i)
    -- Normalized vectors `u_i = w_i / √(‖w_i 0‖^2 + ‖w_i 1‖^2)` in `ℂ^2`:
    let u : Fin 3 → (Fin 2 → ℂ) := fun i r => ((Real.sqrt (‖w i 0‖ ^ 2 + ‖w i 1‖ ^ 2))⁻¹ : ℂ) * w i r
    have hu_unit : ∀ i, ‖u i 0‖ ^ 2 + ‖u i 1‖ ^ 2 = 1 := fun i => by
      have hp := hw_pos i
      dsimp only [u]
      simp only [norm_mul, norm_inv, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hp.le, ← mul_add, inv_mul_cancel₀ hp.ne']
    -- Cauchy–Binet on `X : 2 × 3` (`X r i = u i r`): `det (X * Xᴴ) = ∑_{i < j} ‖det [u i, u j]‖^2 ≤ (3/2)^2 = 9/4`!
    let X : Matrix (Fin 2) (Fin 3) ℂ := Matrix.of fun r i => u i r
    have htrX : (X * Xᴴ).trace.re = 3 := by
      rw [Matrix.trace, Complex.re_sum, Fin.sum_univ_two]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, X, Matrix.of_apply,
        Fin.sum_univ_three, Complex.add_re]
      have hre : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
        rw [mul_comm, Complex.star_def, re_conj_mul_self]
      simp_rw [hre]; linarith [hu_unit 0, hu_unit 1, hu_unit 2]
    have hdetX_le : (X * Xᴴ).det.re ≤ 9 / 4 := by
      have hpsd : (X * Xᴴ).PosSemidef := by
        simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Xᴴ
      let e0 := hpsd.isHermitian.eigenvalues 0; let e1 := hpsd.isHermitian.eigenvalues 1
      have he0 : 0 ≤ e0 := hpsd.eigenvalues_nonneg 0; have he1 : 0 ≤ e1 := hpsd.eigenvalues_nonneg 1
      have hsum : e0 + e1 = 3 := by
        have h := congrArg Complex.re hpsd.isHermitian.trace_eq_sum_eigenvalues
        rw [htrX, Complex.re_sum, Fin.sum_univ_two] at h; simpa [e0, e1] using h.symm
      have hdet : (X * Xᴴ).det.re = e0 * e1 := by
        rw [hpsd.isHermitian.det_eq_prod_eigenvalues]
        change (∏ j : Fin 2, (hpsd.isHermitian.eigenvalues j : ℂ)).re = e0 * e1
        rw [re_prod_ofReal, Fin.prod_univ_two]
      rw [hdet]; nlinarith [sq_nonneg (e0 - e1)]
    let s01 : ℝ := ‖u 0 0 * u 1 1 - u 0 1 * u 1 0‖ ^ 2
    let s02 : ℝ := ‖u 0 0 * u 2 1 - u 0 1 * u 2 0‖ ^ 2
    let s12 : ℝ := ‖u 1 0 * u 2 1 - u 1 1 * u 2 0‖ ^ 2
    have hcb : s01 + s02 + s12 = (X * Xᴴ).det.re := by
      have h1 := gramDet_eq_sum_orderEmb_norm_sq Xᴴ
      have hdet_eq : gramDet Xᴴ = (X * Xᴴ).det.re := by
        unfold gramDet; rw [Matrix.conjTranspose_conjTranspose]
      rw [hdet_eq] at h1
      -- Expand `det (X * Xᴴ)` directly by `Matrix.det_fin_two` (Lagrange's identity, 3 lines)!
      rw [Matrix.det_fin_two]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, X, Matrix.of_apply, Fin.sum_univ_three]
      have hlag : ∀ a0 a1 a2 b0 b1 b2 : ℂ,
          (a0 * star a0 + a1 * star a1 + a2 * star a2) * (b0 * star b0 + b1 * star b1 + b2 * star b2) -
          (a0 * star b0 + a1 * star b1 + a2 * star b2) * (b0 * star a0 + b1 * star a1 + b2 * star a2) =
          (a0 * b1 - b0 * a1) * star (a0 * b1 - b0 * a1) +
          (a0 * b2 - b0 * a2) * star (a0 * b2 - b0 * a2) +
          (a1 * b2 - b1 * a2) * star (a1 * b2 - b1 * a2) := fun a0 a1 a2 b0 b1 b2 => by
        simp only [star_sub, star_mul']; ring
      rw [hlag (u 0 0) (u 1 0) (u 2 0) (u 0 1) (u 1 1) (u 2 1), Complex.add_re, Complex.add_re]
      have hre : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
        rw [mul_comm, Complex.star_def, re_conj_mul_self]
      rw [hre, hre, hre]
    -- 3-term AM–GM: `s01 * s02 * s12 ≤ ((s01 + s02 + s12) / 3)^3 ≤ (3 / 4)^3`!
    have hprod_le : s01 * s02 * s12 ≤ (3 / 4 : ℝ) ^ 3 := by
      have hsum_le : s01 + s02 + s12 ≤ 9 / 4 := by linarith
      have ham : s01 * s02 * s12 ≤ ((s01 + s02 + s12) / 3) ^ 3 := by
        have h1 : 0 ≤ (s01 + s02 + s12) ^ 3 - 27 * (s01 * s02 * s12) := by
          have ha : 0 ≤ s01 := sq_nonneg _; have hb : 0 ≤ s02 := sq_nonneg _; have hc : 0 ≤ s12 := sq_nonneg _
          have hid : (s01 + s02 + s12) ^ 3 - 27 * (s01 * s02 * s12) =
              (s01 + s02 + s12) * ((s01 - s02) ^ 2 + (s02 - s12) ^ 2 + (s12 - s01) ^ 2) / 2 +
              3 * (s01 * (s02 - s12) ^ 2 + s02 * (s12 - s01) ^ 2 + s12 * (s01 - s02) ^ 2) := by ring
          rw [hid]; positivity
        linarith
      exact ham.trans (pow_le_pow_left₀ (by positivity) (by linarith) 3)
    -- Express `s_{ij}` in terms of `archLocalGramDet E v B_U`, `v (det2 (z i) (z j))`, and `archLocalGramDet E v (Mcol _)`!
    have hs_eq : ∀ i j : Fin 3,
        ‖u i 0 * u j 1 - u i 1 * u j 0‖ ^ 2 * (archLocalGramDet E v (Mcol i) * archLocalGramDet E v (Mcol j)) =
          archLocalGramDet E v B_U * (v (det2 (z i) (z j))) ^ 2 := fun i j => by
      have hdet_w : w i 0 * w j 1 - w i 1 * w j 0 = C⁻¹.det * v.embedding (det2 (z i) (z j)) := by
        let Z : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r c => match c with
          | 0 => v.embedding (z i r) | 1 => v.embedding (z j r)
        have hmul : C⁻¹ * Z = Matrix.of fun r c => match c with | 0 => w i r | 1 => w j r := by
          ext r c; fin_cases c <;> simp [Matrix.mul_apply, w, Z, Matrix.mulVec, dotProduct]
        have hd := congrArg Matrix.det hmul
        rw [Matrix.det_mul] at hd
        have hZ : Z.det = v.embedding (det2 (z i) (z j)) := by
          rw [Matrix.det_fin_two]; simp [Z, det2, map_sub, map_mul]; ring
        have hW : (Matrix.of fun r c : Fin 2 => match c with | 0 => w i r | 1 => w j r).det =
            w i 0 * w j 1 - w i 1 * w j 0 := by
          rw [Matrix.det_fin_two]; simp; ring
        rw [hZ, hW] at hd; exact hd.symm
      have hu_det : u i 0 * u j 1 - u i 1 * u j 0 =
          ((Real.sqrt (‖w i 0‖ ^ 2 + ‖w i 1‖ ^ 2))⁻¹ * (Real.sqrt (‖w j 0‖ ^ 2 + ‖w j 1‖ ^ 2))⁻¹ : ℂ) *
            (w i 0 * w j 1 - w i 1 * w j 0) := by dsimp only [u]; push_cast; ring
      rw [hu_det, hdet_w, hMcol_eq i, hMcol_eq j, norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, inv_pow,
        Real.sq_sqrt (hw_pos i).le, Real.sq_sqrt (hw_pos j).le,
        Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, inv_pow, hC_norm, inv_inv,
        InfinitePlace.norm_embedding_eq]
      unfold archLocalGramDet
      field_simp [(hw_pos i).ne', (hw_pos j).ne']
    have h01 := hs_eq 0 1; have h02 := hs_eq 0 2; have h12 := hs_eq 1 2
    have hprod_id : (s01 * s02 * s12) * (∏ i : Fin 3, archLocalGramDet E v (Mcol i)) ^ 2 =
        (archLocalGramDet E v B_U) ^ 3 * (v Dprod) ^ 2 := by
      rw [Fin.prod_univ_three]
      have hDp : v Dprod = v (det2 (z 0) (z 1)) * v (det2 (z 0) (z 2)) * v (det2 (z 1) (z 2)) := by
        dsimp only [Dprod]; rw [map_mul, map_mul]
      rw [hDp]
      dsimp only [s01, s02, s12]
      calc ‖u 0 0 * u 1 1 - u 0 1 * u 1 0‖ ^ 2 * ‖u 0 0 * u 2 1 - u 0 1 * u 2 0‖ ^ 2 *
              ‖u 1 0 * u 2 1 - u 1 1 * u 2 0‖ ^ 2 *
              (archLocalGramDet E v (Mcol 0) * archLocalGramDet E v (Mcol 1) * archLocalGramDet E v (Mcol 2)) ^ 2
          = (‖u 0 0 * u 1 1 - u 0 1 * u 1 0‖ ^ 2 * (archLocalGramDet E v (Mcol 0) * archLocalGramDet E v (Mcol 1))) *
            (‖u 0 0 * u 2 1 - u 0 1 * u 2 0‖ ^ 2 * (archLocalGramDet E v (Mcol 0) * archLocalGramDet E v (Mcol 2))) *
            (‖u 1 0 * u 2 1 - u 1 1 * u 2 0‖ ^ 2 * (archLocalGramDet E v (Mcol 1) * archLocalGramDet E v (Mcol 2))) := by ring
        _ = (archLocalGramDet E v B_U * v (det2 (z 0) (z 1)) ^ 2) *
            (archLocalGramDet E v B_U * v (det2 (z 0) (z 2)) ^ 2) *
            (archLocalGramDet E v B_U * v (det2 (z 1) (z 2)) ^ 2) := by rw [h01, h02, h12]
        _ = _ := by ring
    have hmul := mul_le_mul_of_nonneg_right hprod_le (sq_nonneg (∏ i : Fin 3, archLocalGramDet E v (Mcol i)))
    rw [hprod_id] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ 3)
    have h43 : (4 / 3 : ℝ) ^ 3 * ((3 / 4 : ℝ) ^ 3 * (∏ i : Fin 3, archLocalGramDet E v (Mcol i)) ^ 2) =
        (∏ i : Fin 3, archLocalGramDet E v (Mcol i)) ^ 2 := by ring
    linarith
  -- Step 2: Non-archimedean local bound at every finite place `w`:
  -- `(finLocalExtNorm E w B_U)^3 * w Dprod ≤ (∏ i, finLocalExtNorm E w (Mcol i))^2`!
  have hfin_w : ∀ w : FinitePlace K,
      (finLocalExtNorm E w B_U) ^ 3 * w Dprod ≤ (∏ i : Fin 3, finLocalExtNorm E w (Mcol i)) ^ 2 := by
    intro w
    have hcore : ∀ (L : Type) [Field L] (emb : K →+* L) (v : AbsoluteValue L ℝ)
        (hv : IsNonarchimedean v) (A : Matrix (Fin 3) (Fin 3) L) (hA : IsUnit A.det),
        (extMaxNorm v (A * B_U.map emb)) ^ 3 * v (emb Dprod) ≤
          (∏ i : Fin 3, extMaxNorm v (A * (Mcol i).map emb)) ^ 2 := by
      intro L _ emb v hv A hA
      have hAB_pos : 0 < extMaxNorm v (A * B_U.map emb) := by
        have hinj : Function.Injective (Matrix.toLin' (A * B_U.map emb)) := by
          intro x y hxy; have h1 := congrArg (A⁻¹ *ᵥ ·) hxy
          simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
            Matrix.nonsing_inv_mul A hA, Matrix.one_mul] at h1
          exact injective_toLin_map emb hBU_inj h1
        exact (extMaxNorm_pos_of_injective v hinj).2
      obtain ⟨I0, C, hC_u, hBC_I0, _, hBC_le1⟩ := exists_max_pivot_basis (by omega : 2 ≤ 3) hAB_pos
      have hC_det : v C.det = (extMaxNorm v (A * B_U.map emb))⁻¹ := by
        have h1 := extMaxNorm_mul_right v (A * B_U.map emb) C
        -- From `extMaxNorm v (A * B_U * C) = 1`:
        have h2 : extMaxNorm v (A * B_U.map emb * C) = 1 := by
          apply le_antisymm (extMaxNorm_le_one_of_entries_le_one hv hBC_le1)
          have := minor_le_extMaxNorm v (A * B_U.map emb * C) I0
          rwa [hBC_I0, Matrix.det_one, map_one] at this
        rw [h2] at h1; exact eq_inv_of_mul_eq_one_right h1.symm
      let B' := A * B_U.map emb * C
      let wi : Fin 3 → (Fin 2 → L) := fun i => C⁻¹ *ᵥ (fun r => emb (z i r))
      have hnorm_ge : ∀ (i : Fin 3) (r : Fin 2), v (wi i r) ≤ extMaxNorm v (A * (Mcol i).map emb) := fun i r => by
        have hcol_eq : (A * (Mcol i).map emb) (I0 r) 0 = wi i r := by
          have h1 : ∀ p, (A * (Mcol i).map emb) p 0 = (B' *ᵥ wi i) p := fun p => by
            have h2 : (A * (Mcol i).map emb) p 0 = ((A * B_U.map emb) *ᵥ (fun q => emb (z i q))) p := by
              simp only [Matrix.mul_apply, Matrix.map_apply, Mcol, Matrix.of_apply, Matrix.mulVec, dotProduct,
                map_sum, map_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
            rw [h2]; dsimp only [B', wi]
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv C hC_u, Matrix.mul_one]
          rw [h1 (I0 r), Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          have h00 : B' (I0 r) 0 = (1 : Matrix (Fin 2) (Fin 2) L) r 0 := congrFun (congrFun hBC_I0 r) 0
          have h01 : B' (I0 r) 1 = (1 : Matrix (Fin 2) (Fin 2) L) r 1 := congrFun (congrFun hBC_I0 r) 1
          rw [h00, h01]; fin_cases r <;> simp [Matrix.one_apply]
        rw [← hcol_eq]
        let J : Fin 1 ↪ Fin 3 := ⟨fun _ => I0 r, fun a b _ => Subsingleton.elim a b⟩
        have hdet : ((A * (Mcol i).map emb).submatrix J id).det = (A * (Mcol i).map emb) (I0 r) 0 := by
          rw [Matrix.det_fin_one]; rfl
        rw [← hdet]; exact minor_le_extMaxNorm v _ J
      have hpair_le : ∀ i j : Fin 3,
          extMaxNorm v (A * B_U.map emb) * v (emb (det2 (z i) (z j))) ≤
            extMaxNorm v (A * (Mcol i).map emb) * extMaxNorm v (A * (Mcol j).map emb) := fun i j => by
        have hdet_w : wi i 0 * wi j 1 - wi i 1 * wi j 0 = C⁻¹.det * emb (det2 (z i) (z j)) := by
          let Z : Matrix (Fin 2) (Fin 2) L := Matrix.of fun r c => match c with
            | 0 => emb (z i r) | 1 => emb (z j r)
          have hmul : C⁻¹ * Z = Matrix.of fun r c => match c with | 0 => wi i r | 1 => wi j r := by
            ext r c; fin_cases c <;> simp [Matrix.mul_apply, wi, Z, Matrix.mulVec, dotProduct]
          have hd := congrArg Matrix.det hmul
          rw [Matrix.det_mul] at hd
          have hZ : Z.det = emb (det2 (z i) (z j)) := by
            rw [Matrix.det_fin_two]; simp [Z, det2, map_sub, map_mul]; ring
          have hW : (Matrix.of fun r c : Fin 2 => match c with | 0 => wi i r | 1 => wi j r).det =
              wi i 0 * wi j 1 - wi i 1 * wi j 0 := by
            rw [Matrix.det_fin_two]; simp; ring
          rw [hZ, hW] at hd; exact hd.symm
        have hLHS : extMaxNorm v (A * B_U.map emb) * v (emb (det2 (z i) (z j))) =
            v (wi i 0 * wi j 1 - wi i 1 * wi j 0) := by
          rw [hdet_w, map_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, hC_det, inv_inv]
        rw [hLHS, sub_eq_add_neg]
        refine (hv _ _).trans (max_le ?_ ?_)
        · rw [map_mul]; exact mul_le_mul (hnorm_ge i 0) (hnorm_ge j 1) (v.nonneg _) (extMaxNorm_nonneg v _)
        · rw [v.map_neg, map_mul]; exact mul_le_mul (hnorm_ge i 1) (hnorm_ge j 0) (v.nonneg _) (extMaxNorm_nonneg v _)
      have h01 := hpair_le 0 1; have h02 := hpair_le 0 2; have h12 := hpair_le 1 2
      have hnn01 : 0 ≤ extMaxNorm v (A * B_U.map emb) * v (emb (det2 (z 0) (z 1))) :=
        mul_nonneg (extMaxNorm_nonneg v _) (v.nonneg _)
      have hnn02 : 0 ≤ extMaxNorm v (A * B_U.map emb) * v (emb (det2 (z 0) (z 2))) :=
        mul_nonneg (extMaxNorm_nonneg v _) (v.nonneg _)
      have hnn12 : 0 ≤ extMaxNorm v (A * B_U.map emb) * v (emb (det2 (z 1) (z 2))) :=
        mul_nonneg (extMaxNorm_nonneg v _) (v.nonneg _)
      have hnnR01 : 0 ≤ extMaxNorm v (A * (Mcol 0).map emb) * extMaxNorm v (A * (Mcol 1).map emb) :=
        mul_nonneg (extMaxNorm_nonneg v _) (extMaxNorm_nonneg v _)
      have hnnR02 : 0 ≤ extMaxNorm v (A * (Mcol 0).map emb) * extMaxNorm v (A * (Mcol 2).map emb) :=
        mul_nonneg (extMaxNorm_nonneg v _) (extMaxNorm_nonneg v _)
      have hmul := mul_le_mul (mul_le_mul h01 h02 hnn02 hnnR01) h12 hnn12 (mul_nonneg hnnR01 hnnR02)
      rw [Fin.prod_univ_three]
      have hDp : v (emb Dprod) = v (emb (det2 (z 0) (z 1))) * v (emb (det2 (z 0) (z 2))) * v (emb (det2 (z 1) (z 2))) := by
        dsimp only [Dprod]; rw [map_mul, map_mul, map_mul, map_mul]
      rw [hDp]
      calc (extMaxNorm v (A * B_U.map emb)) ^ 3 * (v (emb (det2 (z 0) (z 1))) * v (emb (det2 (z 0) (z 2))) * v (emb (det2 (z 1) (z 2))))
          = (extMaxNorm v (A * B_U.map emb) * v (emb (det2 (z 0) (z 1)))) *
            (extMaxNorm v (A * B_U.map emb) * v (emb (det2 (z 0) (z 2)))) *
            (extMaxNorm v (A * B_U.map emb) * v (emb (det2 (z 1) (z 2)))) := by ring
        _ ≤ (extMaxNorm v (A * (Mcol 0).map emb) * extMaxNorm v (A * (Mcol 1).map emb)) *
            (extMaxNorm v (A * (Mcol 0).map emb) * extMaxNorm v (A * (Mcol 2).map emb)) *
            (extMaxNorm v (A * (Mcol 1).map emb) * extMaxNorm v (A * (Mcol 2).map emb)) := hmul
        _ = (extMaxNorm v (A * (Mcol 0).map emb) * extMaxNorm v (A * (Mcol 1).map emb) * extMaxNorm v (A * (Mcol 2).map emb)) ^ 2 := by ring
    unfold finLocalExtNorm
    cases hfd : E.finData w with
    | none =>
      have h := hcore K (RingHom.id K) w.val (fun x y => FinitePlace.add_le w x y) 1 (by simp)
      change (extMaxNorm w.val B_U) ^ 3 * w.val Dprod ≤ (∏ i : Fin 3, extMaxNorm w.val (Mcol i)) ^ 2
      simpa [Matrix.map_id] using h
    | some d =>
      rcases d with ⟨e, A, hA⟩
      have h := hcore e.L e.emb e.absVal e.nonarch A hA
      rwa [e.extends_v Dprod] at h
  -- Step 3: Take logs, sum over all places, and cancel `Dprod` via `log_product_formula hDprod_ne`!
  rw [deg_eq_of_basis E hBU_inj hBU_range]
  have hL_deg : ∀ i : Fin 3, deg E (L i) = degOfMat E (Mcol i) := fun i =>
    deg_eq_of_basis E (hMcol_inj i) (hMcol_range i)
  simp_rw [hL_deg]
  -- Rewrite goal: `∑ i, degOfMat E (Mcol i) ≤ (3 / 2) * degOfMat E B_U - (3 / 4) * log (4 / 3)`!
  suffices hgoal : ∑ i : Fin 3, degOfMat E (Mcol i) ≤ (3 / 2 : ℝ) * degOfMat E B_U - (3 / 4 : ℝ) * Real.log (4 / 3) by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; linarith
  unfold degOfMat
  rw [Finset.sum_add_distrib]
  -- Archimedean sum:
  have harch_sum :
      (∑ i : Fin 3, ∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v (Mcol i))) ≤
      (3 / 2 : ℝ) * (∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v B_U)) -
        (3 / 4 : ℝ) * Real.log (4 / 3) - (1 / 2 : ℝ) * ∑ v : InfinitePlace K, infWeight v * Real.log (v Dprod) := by
    rw [Finset.sum_comm]
    have hstep : ∀ v : InfinitePlace K,
        (∑ i : Fin 3, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v (Mcol i))) ≤
        (3 / 2 : ℝ) * (-(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v B_U)) -
          infWeight v * ((3 / 4 : ℝ) * Real.log (4 / 3)) - (1 / 2 : ℝ) * (infWeight v * Real.log (v Dprod)) := fun v => by
      have hUpos := archLocalGramDet_pos E v hBU_inj
      have hMpos : ∀ i, 0 < archLocalGramDet E v (Mcol i) := fun i => archLocalGramDet_pos E v (hMcol_inj i)
      have hDpos := infPlace_pos_of_ne_zero v hDprod_ne
      have hlog := Real.log_le_log (by positivity) (harch_v v)
      rw [Real.log_mul (by positivity) (pow_pos hDpos 2).ne', Real.log_mul (by positivity) (pow_pos hUpos 3).ne',
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_prod (fun i _ => (hMpos i).ne')] at hlog
      push_cast at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (infWeight_nonneg v))
      rw [← Finset.mul_sum]
      linarith
    have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (InfinitePlace K))) fun v _ => hstep v
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_infWeight_eq_one, one_mul] at htot
    simpa only [Finset.mul_sum] using htot
  -- Non-archimedean sum:
  have hfin_sum :
      (∑ i : Fin 3, ∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm E w (Mcol i))) ≤
      (3 / 2 : ℝ) * (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm E w B_U)) -
        (1 / 2 : ℝ) * ∑ᶠ w : FinitePlace K, finWeight K * Real.log (w Dprod) := by
    have hsU := finWeight_log_finLocalExtNorm_finite_support E hBU_inj
    have hsM : ∀ i : Fin 3, (Function.support fun w : FinitePlace K => -finWeight K * Real.log (finLocalExtNorm E w (Mcol i))).Finite :=
      fun i => finWeight_log_finLocalExtNorm_finite_support E (hMcol_inj i)
    have hsD : (Function.support fun w : FinitePlace K => finWeight K * Real.log (w Dprod)).Finite := by
      refine (FinitePlace.hasFiniteMulSupport hDprod_ne).subset fun w hw => ?_
      rw [Function.mem_support] at hw; exact fun h1 => hw (by dsimp only at h1; rw [h1, Real.log_one, mul_zero])
    let S := (hsU.union (hsD.union ((hsM 0).union ((hsM 1).union (hsM 2))))).toFinset
    have hsubU : Function.support (fun w => -finWeight K * Real.log (finLocalExtNorm E w B_U)) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inl hw)
    have hsubD : Function.support (fun w => finWeight K * Real.log (w Dprod)) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inr (Or.inl hw))
    have hsubM : ∀ i : Fin 3, Function.support (fun w => -finWeight K * Real.log (finLocalExtNorm E w (Mcol i))) ⊆ (S : Set (FinitePlace K)) :=
      fun i w hw => Set.Finite.mem_toFinset _ |>.mpr (by
        fin_cases i
        · exact Or.inr (Or.inr (Or.inl hw))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hw)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hw))))
    rw [finsum_eq_sum_of_support_subset _ hsubU, finsum_eq_sum_of_support_subset _ hsubD]
    have hrewM : ∑ i : Fin 3, ∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm E w (Mcol i)) =
        ∑ w ∈ S, ∑ i : Fin 3, -finWeight K * Real.log (finLocalExtNorm E w (Mcol i)) := by
      rw [Finset.sum_congr rfl fun i _ => finsum_eq_sum_of_support_subset _ (hsubM i), Finset.sum_comm]
    rw [hrewM, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hUpos := finLocalExtNorm_pos E w hBU_inj
    have hMpos : ∀ i, 0 < finLocalExtNorm E w (Mcol i) := fun i => finLocalExtNorm_pos E w (hMcol_inj i)
    have hDpos : 0 < w Dprod := FinitePlace.pos_iff.mpr hDprod_ne
    have hlog := Real.log_le_log (by positivity) (hfin_w w)
    rw [Real.log_mul (pow_pos hUpos 3).ne' hDpos.ne', Real.log_pow, Real.log_pow,
      Real.log_prod (fun i _ => (hMpos i).ne')] at hlog
    push_cast at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (finWeight_nonneg K))
    rw [← Finset.mul_sum]
    linarith
  have hpf := log_product_formula hDprod_ne
  linarith

/-- **2D Adelic Submodularity**: in a 2-dimensional subspace `U ≤ K^3`, any two distinct 1-dimensional
subspaces `L_1, L_2 ≤ U` satisfy `deg E L_1 + deg E L_2 ≤ deg E U`. -/
lemma deg_add_deg_le_plane (E : AdelicMetric K 3) (U : Submodule K (Fin 3 → K))
    (hUdim : Module.finrank K U = 2)
    (L1 L2 : Submodule K (Fin 3 → K))
    (h1le : L1 ≤ U) (h2le : L2 ≤ U)
    (h1dim : Module.finrank K L1 = 1) (h2dim : Module.finrank K L2 = 1)
    (hdisj : L1 ⊓ L2 = ⊥) :
    deg E L1 + deg E L2 ≤ deg E U := by
  classical
  -- Construct `B_1, B_2` (1 column each) whose concatenation `[B_1 | B_2]` is a basis of `U`,
  -- then apply `arch_submodular` + `nonarch_submodular` with empty `B_I` (or direct Hadamard)!
  let B1 : Matrix (Fin 3) (Fin 1) K := (basisMat L1).submatrix id (finCongr h1dim.symm)
  let B2 : Matrix (Fin 3) (Fin 1) K := (basisMat L2).submatrix id (finCongr h2dim.symm)
  have hB1_inj : Function.Injective (Matrix.toLin' B1) := by
    intro x y hxy; have h1 : Matrix.toLin' (basisMat L1) (x ∘ finCongr h1dim) = Matrix.toLin' (basisMat L1) (y ∘ finCongr h1dim) := by
      ext p; have hp := congrFun hxy p
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B1, Matrix.submatrix_apply, id_eq] at hp ⊢
      rw [← Equiv.sum_comp (finCongr h1dim).symm, ← Equiv.sum_comp (finCongr h1dim).symm]
      simpa [Function.comp_apply] using hp
    have h2 := basisMat_injective L1 h1
    ext j; have := congrFun h2 ((finCongr h1dim).symm j); simpa using this
  have hB2_inj : Function.Injective (Matrix.toLin' B2) := by
    intro x y hxy; have h1 : Matrix.toLin' (basisMat L2) (x ∘ finCongr h2dim) = Matrix.toLin' (basisMat L2) (y ∘ finCongr h2dim) := by
      ext p; have hp := congrFun hxy p
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B2, Matrix.submatrix_apply, id_eq] at hp ⊢
      rw [← Equiv.sum_comp (finCongr h2dim).symm, ← Equiv.sum_comp (finCongr h2dim).symm]
      simpa [Function.comp_apply] using hp
    have h2 := basisMat_injective L2 h1
    ext j; have := congrFun h2 ((finCongr h2dim).symm j); simpa using this
  have hB1_rg : LinearMap.range (Matrix.toLin' B1) = L1 := by
    rw [← basisMat_range L1]; ext v; simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩; refine ⟨x ∘ finCongr h1dim, ?_⟩
      ext p; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B1, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      rw [← Equiv.sum_comp (finCongr h1dim).symm]; exact Finset.sum_congr rfl fun _ _ => by simp
    · rintro ⟨x, rfl⟩; refine ⟨x ∘ (finCongr h1dim).symm, ?_⟩
      ext p; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B1, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      rw [← Equiv.sum_comp (finCongr h1dim)]; exact Finset.sum_congr rfl fun _ _ => by simp
  have hB2_rg : LinearMap.range (Matrix.toLin' B2) = L2 := by
    rw [← basisMat_range L2]; ext v; simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩; refine ⟨x ∘ finCongr h2dim, ?_⟩
      ext p; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B2, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      rw [← Equiv.sum_comp (finCongr h2dim).symm]; exact Finset.sum_congr rfl fun _ _ => by simp
    · rintro ⟨x, rfl⟩; refine ⟨x ∘ (finCongr h2dim).symm, ?_⟩
      ext p; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B2, Matrix.submatrix_apply, id_eq, Function.comp_apply]
      rw [← Equiv.sum_comp (finCongr h2dim)]; exact Finset.sum_congr rfl fun _ _ => by simp
  let B12 : Matrix (Fin 3) (Fin 2) K := concatCols B1 B2
  have hB12_0 : ∀ p : Fin 3, B12 p 0 = B1 p 0 := fun p => by
    change concatCols B1 B2 p (finSumFinEquiv (Sum.inl 0)) = B1 p 0; simp [concatCols]
  have hB12_1 : ∀ p : Fin 3, B12 p 1 = B2 p 0 := fun p => by
    change concatCols B1 B2 p (finSumFinEquiv (Sum.inr 0)) = B2 p 0; simp [concatCols]
  have hB12_inj : Function.Injective (Matrix.toLin' B12) := by
    intro x y hxy
    have h0 : B12 *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
    have hsplit : B1 *ᵥ (fun _ => (x - y) 0) + B2 *ᵥ (fun _ => (x - y) 1) = 0 := by
      ext p; have hp := congrFun h0 p
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hB12_0, hB12_1] using hp
    have hmem : B1 *ᵥ (fun _ => (x - y) 0) ∈ L1 ⊓ L2 := by
      have hm1 : B1 *ᵥ (fun _ => (x - y) 0) ∈ L1 := by
        rw [← hB1_rg]; exact ⟨fun _ => (x - y) 0, rfl⟩
      refine ⟨hm1, ?_⟩
      have hneg : B1 *ᵥ (fun _ => (x - y) 0) = -(B2 *ᵥ (fun _ => (x - y) 1)) := eq_neg_of_add_eq_zero_left hsplit
      rw [hneg]; refine L2.neg_mem ?_
      rw [← hB2_rg]; exact ⟨fun _ => (x - y) 1, rfl⟩
    rw [hdisj, Submodule.mem_bot] at hmem
    have hx0 : (x - y) 0 = 0 := congrFun (hB1_inj (show Matrix.toLin' B1 (fun _ => (x - y) 0) = Matrix.toLin' B1 0 by
      simpa [Matrix.toLin'_apply] using hmem)) 0
    have h2 : B2 *ᵥ (fun _ => (x - y) 1) = 0 := by rw [hmem, zero_add] at hsplit; exact hsplit
    have hx1 : (x - y) 1 = 0 := congrFun (hB2_inj (show Matrix.toLin' B2 (fun _ => (x - y) 1) = Matrix.toLin' B2 0 by
      simpa [Matrix.toLin'_apply] using h2)) 0
    ext j; fin_cases j
    · exact sub_eq_zero.mp hx0
    · exact sub_eq_zero.mp hx1
  have hB12_rg : LinearMap.range (Matrix.toLin' B12) = U := by
    have hle : LinearMap.range (Matrix.toLin' B12) ≤ U := by
      rintro _ ⟨x, rfl⟩
      have hsplit : Matrix.toLin' B12 x = B1 *ᵥ (fun _ => x 0) + B2 *ᵥ (fun _ => x 1) := by
        ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hB12_0, hB12_1]
      rw [hsplit]
      have hm1 : B1 *ᵥ (fun _ => x 0) ∈ L1 := by rw [← hB1_rg]; exact ⟨fun _ => x 0, rfl⟩
      have hm2 : B2 *ᵥ (fun _ => x 1) ∈ L2 := by rw [← hB2_rg]; exact ⟨fun _ => x 1, rfl⟩
      exact U.add_mem (h1le hm1) (h2le hm2)
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [LinearMap.finrank_range_of_inj hB12_inj, Module.finrank_fin_fun, hUdim]
  rw [deg_eq_of_basis E hB1_inj hB1_rg, deg_eq_of_basis E hB2_inj hB2_rg, deg_eq_of_basis E hB12_inj hB12_rg]
  unfold degOfMat
  -- At every infinite place: `gramDet [A B1 | A B2] ≤ gramDet (A B1) * gramDet (A B2)` (2×2 Cauchy-Schwarz)!
  have harch_v : ∀ v : InfinitePlace K,
      archLocalGramDet E v B12 ≤ archLocalGramDet E v B1 * archLocalGramDet E v B2 := fun v => by
    unfold archLocalGramDet gramDet
    let X1 := E.archMat v * B1.map v.embedding; let X2 := E.archMat v * B2.map v.embedding
    let X12 := E.archMat v * B12.map v.embedding
    have hX12 : X12 = concatCols X1 X2 := by
      ext p j; fin_cases j
      · change (E.archMat v * B12.map v.embedding) p 0 = concatCols X1 X2 p (finSumFinEquiv (Sum.inl 0))
        simp [X1, Matrix.mul_apply, hB12_0, concatCols]
      · change (E.archMat v * B12.map v.embedding) p 1 = concatCols X1 X2 p (finSumFinEquiv (Sum.inr 0))
        simp [X2, Matrix.mul_apply, hB12_1, concatCols]
    change (X12ᴴ * X12).det.re ≤ (X1ᴴ * X1).det.re * (X2ᴴ * X2).det.re
    rw [hX12, Matrix.det_fin_two, Matrix.det_fin_one, Matrix.det_fin_one]
    have h00 : ((concatCols X1 X2)ᴴ * concatCols X1 X2) 0 0 = (X1ᴴ * X1) 0 0 := by
      have h0 : ∀ p, concatCols X1 X2 p 0 = X1 p 0 := fun p => by
        change concatCols X1 X2 p (finSumFinEquiv (Sum.inl 0)) = _; simp [concatCols]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h0]
    have h11 : ((concatCols X1 X2)ᴴ * concatCols X1 X2) 1 1 = (X2ᴴ * X2) 0 0 := by
      have h1 : ∀ p, concatCols X1 X2 p 1 = X2 p 0 := fun p => by
        change concatCols X1 X2 p (finSumFinEquiv (Sum.inr 0)) = _; simp [concatCols]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h1]
    have h10 : ((concatCols X1 X2)ᴴ * concatCols X1 X2) 1 0 = star (((concatCols X1 X2)ᴴ * concatCols X1 X2) 0 1) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    rw [h00, h11, h10, Complex.sub_re]
    have him0 : ((X1ᴴ * X1) 0 0).im = 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.im_sum, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      exact Finset.sum_eq_zero fun x _ => by ring
    have hprod_re : ((X1ᴴ * X1) 0 0 * (X2ᴴ * X2) 0 0).re = ((X1ᴴ * X1) 0 0).re * ((X2ᴴ * X2) 0 0).re := by
      rw [Complex.mul_re, him0, zero_mul, sub_zero]
    have hsq_nn : 0 ≤ (((concatCols X1 X2)ᴴ * concatCols X1 X2) 0 1 * star (((concatCols X1 X2)ᴴ * concatCols X1 X2) 0 1)).re := by
      rw [mul_comm, Complex.star_def, re_conj_mul_self]; exact sq_nonneg _
    linarith
  -- At every finite place: `extMaxNorm [A B1 | A B2] ≤ extMaxNorm (A B1) * extMaxNorm (A B2)` (ultrametric 2×2)!
  have hfin_w : ∀ w : FinitePlace K,
      finLocalExtNorm E w B12 ≤ finLocalExtNorm E w B1 * finLocalExtNorm E w B2 := fun w => by
    have hcore : ∀ (L : Type) [Field L] (emb : K →+* L) (v : AbsoluteValue L ℝ)
        (hv : IsNonarchimedean v) (A : Matrix (Fin 3) (Fin 3) L),
        extMaxNorm v (A * B12.map emb) ≤ extMaxNorm v (A * B1.map emb) * extMaxNorm v (A * B2.map emb) := by
      intro L _ emb v hv A
      rw [extMaxNorm_le_iff v _ (mul_nonneg (extMaxNorm_nonneg v _) (extMaxNorm_nonneg v _))]
      intro I
      rw [Matrix.det_fin_two, sub_eq_add_neg]
      have hent1 : ∀ p : Fin 3, v ((A * B12.map emb) p 0) ≤ extMaxNorm v (A * B1.map emb) := fun p => by
        have heq : (A * B12.map emb) p 0 = (A * B1.map emb) p 0 := by
          simp [Matrix.mul_apply, hB12_0]
        rw [heq]
        let J : Fin 1 ↪ Fin 3 := ⟨fun _ => p, fun a b _ => Subsingleton.elim a b⟩
        have hdet : ((A * B1.map emb).submatrix J id).det = (A * B1.map emb) p 0 := by rw [Matrix.det_fin_one]; rfl
        rw [← hdet]; exact minor_le_extMaxNorm v _ J
      have hent2 : ∀ p : Fin 3, v ((A * B12.map emb) p 1) ≤ extMaxNorm v (A * B2.map emb) := fun p => by
        have heq : (A * B12.map emb) p 1 = (A * B2.map emb) p 0 := by
          simp [Matrix.mul_apply, hB12_1]
        rw [heq]
        let J : Fin 1 ↪ Fin 3 := ⟨fun _ => p, fun a b _ => Subsingleton.elim a b⟩
        have hdet : ((A * B2.map emb).submatrix J id).det = (A * B2.map emb) p 0 := by rw [Matrix.det_fin_one]; rfl
        rw [← hdet]; exact minor_le_extMaxNorm v _ J
      refine (hv _ _).trans (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_mul (hent1 (I 0)) (hent2 (I 1)) (v.nonneg _) (extMaxNorm_nonneg v _)
      · rw [v.map_neg, map_mul, mul_comm]; exact mul_le_mul (hent1 (I 1)) (hent2 (I 0)) (v.nonneg _) (extMaxNorm_nonneg v _)
    unfold finLocalExtNorm
    cases E.finData w with
    | none => simpa using hcore K (RingHom.id K) w.val (fun x y => FinitePlace.add_le w x y) 1
    | some d => rcases d with ⟨e, A, _⟩; exact hcore e.L e.emb e.absVal e.nonarch A
  have harch_tot :
      (∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v B1)) +
      (∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v B2)) ≤
      ∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v B12) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have hlog := Real.log_le_log (archLocalGramDet_pos E v hB12_inj) (harch_v v)
    rw [Real.log_mul (archLocalGramDet_pos E v hB1_inj).ne' (archLocalGramDet_pos E v hB2_inj).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (infWeight_nonneg v))
    linarith
  have hfin_tot :
      (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm E w B1)) +
      (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm E w B2)) ≤
      ∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm E w B12) := by
    have hs1 := finWeight_log_finLocalExtNorm_finite_support E hB1_inj
    have hs2 := finWeight_log_finLocalExtNorm_finite_support E hB2_inj
    have hs12 := finWeight_log_finLocalExtNorm_finite_support E hB12_inj
    let S := (hs1.union (hs2.union hs12)).toFinset
    have hsub1 : Function.support (fun w => -finWeight K * Real.log (finLocalExtNorm E w B1)) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inl hw)
    have hsub2 : Function.support (fun w => -finWeight K * Real.log (finLocalExtNorm E w B2)) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inr (Or.inl hw))
    have hsub12 : Function.support (fun w => -finWeight K * Real.log (finLocalExtNorm E w B12)) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inr (Or.inr hw))
    rw [finsum_eq_sum_of_support_subset _ hsub1, finsum_eq_sum_of_support_subset _ hsub2,
      finsum_eq_sum_of_support_subset _ hsub12, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have hlog := Real.log_le_log (finLocalExtNorm_pos E w hB12_inj) (hfin_w w)
    rw [Real.log_mul (finLocalExtNorm_pos E w hB1_inj).ne' (finLocalExtNorm_pos E w hB2_inj).ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (finWeight_nonneg K)
    linarith
  linarith

/-- Elementary real helper for §2.2 Subcase B: for every `u ≥ 1`,
`(4 / 3) * √u ≤ u + max 0 ((3 / 2) * log (4 / 3) - (1 / 2) * log u)`. -/
private lemma sqrt_u_excess_ineq {u : ℝ} (hu : 1 ≤ u) :
    (4 / 3 : ℝ) * Real.sqrt u ≤ u + max 0 ((3 / 2 : ℝ) * Real.log (4 / 3) - (1 / 2 : ℝ) * Real.log u) := by
  set z := Real.sqrt u
  have hz1 : 1 ≤ z := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu
  have hzu : z ^ 2 = u := Real.sq_sqrt (by linarith)
  have hlog_u : (1 / 2 : ℝ) * Real.log u = Real.log z := by
    rw [← hzu, Real.log_pow]; push_cast; ring
  rw [hlog_u, ← hzu]
  by_cases hz2 : 2 ≤ z
  · have hmax : 0 ≤ max 0 ((3 / 2 : ℝ) * Real.log (4 / 3) - Real.log z) := le_max_left _ _
    nlinarith
  · have hlog43 : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
      have hinv : Real.log (3 / 4) = -Real.log (4 / 3) := by
        rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, Real.log_inv]
      linarith
    have hlogz : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hmax : (3 / 2 : ℝ) * Real.log (4 / 3) - Real.log z ≤ max 0 ((3 / 2 : ℝ) * Real.log (4 / 3) - Real.log z) :=
      le_max_right _ _
    nlinarith [sq_nonneg (z - 7 / 6)]

/-- Helper: weighted AM–GM in log-free form for 6 positive reals with positive weights summing to 1. -/
private lemma weighted_am_gm_6 {a1 a2 a3 a4 a5 a6 w1 w2 w3 w4 w5 w6 : ℝ}
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4) (ha5 : 0 < a5) (ha6 : 0 < a6)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) (hw4 : 0 < w4) (hw5 : 0 < w5) (hw6 : 0 < w6)
    (hwsum : w1 + w2 + w3 + w4 + w5 + w6 = 1) :
    (a1 / w1) ^ w1 * (a2 / w2) ^ w2 * (a3 / w3) ^ w3 * (a4 / w4) ^ w4 * (a5 / w5) ^ w5 * (a6 / w6) ^ w6 ≤
      a1 + a2 + a3 + a4 + a5 + a6 := by
  let S := a1 + a2 + a3 + a4 + a5 + a6
  have hS : 0 < S := by dsimp only [S]; linarith
  -- Direct clean proof via `weighted_jensen_log` on `Fin 6`!
  let w : Fin 6 → ℝ := fun i => match i with | 0 => w1 | 1 => w2 | 2 => w3 | 3 => w4 | 4 => w5 | 5 => w6
  let x : Fin 6 → ℝ := fun i => match i with
    | 0 => a1 / w1 | 1 => a2 / w2 | 2 => a3 / w3 | 3 => a4 / w4 | 4 => a5 / w5 | 5 => a6 / w6
  have hj := weighted_jensen_log (Finset.univ : Finset (Fin 6)) w x
    (fun i _ => by fin_cases i <;> dsimp [w] <;> linarith)
    (by simp [Fin.sum_univ_six, w]; linarith)
    (fun i _ => by fin_cases i <;> dsimp [x] <;> positivity)
  have hL : ∑ i : Fin 6, w i * Real.log (x i) =
      Real.log ((a1 / w1) ^ w1 * (a2 / w2) ^ w2 * (a3 / w3) ^ w3 * (a4 / w4) ^ w4 * (a5 / w5) ^ w5 * (a6 / w6) ^ w6) := by
    simp only [Fin.sum_univ_six, w, x]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (div_pos ha1 hw1), Real.log_rpow (div_pos ha2 hw2), Real.log_rpow (div_pos ha3 hw3),
      Real.log_rpow (div_pos ha4 hw4), Real.log_rpow (div_pos ha5 hw5), Real.log_rpow (div_pos ha6 hw6)]
  have hR : ∑ i : Fin 6, w i * x i = a1 + a2 + a3 + a4 + a5 + a6 := by
    simp only [Fin.sum_univ_six, w, x]
    rw [mul_div_cancel₀ _ hw1.ne', mul_div_cancel₀ _ hw2.ne', mul_div_cancel₀ _ hw3.ne',
      mul_div_cancel₀ _ hw4.ne', mul_div_cancel₀ _ hw5.ne', mul_div_cancel₀ _ hw6.ne']
  rw [hL, hR] at hj
  have hexp := Real.exp_le_exp.mpr hj
  rwa [Real.exp_log (by positivity), Real.exp_log hS] at hexp

set_option maxHeartbeats 4000000 in
/-- **Dimension-3 Strictly-Full Bound for Rank Sum `R ≥ 6`**:
Over EVERY number field `K`, every strictly full tuple `M : ι → Mat_3(K)` with
`6 ≤ ∑ i, (M i).rank` satisfies `gMin 3 ≤ DB M` (where `gMin 3 = (1/2) * log (27 / 4)`). -/
theorem dim3_rankSum_ge6_DB_ge {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin 3) (Fin 3) K} (hstrict : IsStrictlyFull M)
    (hR6 : 6 ≤ ∑ i : ι, (M i).rank) :
    gMin 3 ≤ DB M := by
  classical
  have hg3_eq : gMin 3 = (1 / 2 : ℝ) * Real.log (27 / 4) := by
    unfold gMin; push_cast
    have h43 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
    rw [h43, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    have h27 : Real.log 27 = 3 * Real.log 3 := by
      rw [show (27 : ℝ) = 3 ^ 3 from by norm_num, Real.log_pow]; push_cast; rfl
    rw [h27]; ring
  rw [hg3_eq]
  refine DB_ge_of_degZero_energy_bound (by omega : 1 ≤ 3) hstrict.1 fun P hfin hdegE hdegF => ?_
  have hexp_target : (3 : ℝ) * Real.exp (2 * ((1 / 2 : ℝ) * Real.log (27 / 4)) / 3) =
      9 / (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    have harg : 2 * ((1 / 2 : ℝ) * Real.log (27 / 4)) / 3 = Real.log ((27 / 4 : ℝ) ^ ((1 : ℝ) / 3)) := by
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 27 / 4)]; ring
    rw [harg, Real.exp_log (Real.rpow_pos_of_pos (by norm_num) _)]
    have hpow : ((27 / 4 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 27 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have h2pow : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hcube : (3 * (27 / 4 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (9 / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
      rw [mul_pow, div_pow, hpow, h2pow]; norm_num
    exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp hcube
  push_cast; rw [hexp_target]
  -- Extract HN filtrations of `P.metricE` and `P.metricF`!
  obtain ⟨hnE⟩ := exists_hn_filtration (by omega : 1 ≤ 3) P.metricE
  obtain ⟨hnF⟩ := exists_hn_filtration (by omega : 1 ≤ 3) P.metricF
  have hpE_pos : 0 < hnE.p := hnE.p_pos (by omega : 1 ≤ 3)
  have : NeZero hnE.p := ⟨hpE_pos.ne'⟩
  have hpF_pos : 0 < hnF.p := hnF.p_pos (by omega : 1 ≤ 3)
  have : NeZero hnF.p := ⟨hpF_pos.ne'⟩
  -- Build length-3 repeated slope lists `a, b : Fin 3 → ℝ` (exact same helper as `two_filtration_comparison_bound`)!
  have hex_layerE : ∀ k : Fin 3, ∃ i : Fin hnE.p,
      Module.finrank K (hnE.sub i.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hnE.sub i.succ) := by
    intro k
    have htop : Module.finrank K (hnE.sub ⟨hnE.p, Nat.lt_succ_self hnE.p⟩) = 3 := by
      rw [hnE.top_eq, finrank_top, Module.finrank_fin_fun]
    have hbot : Module.finrank K (hnE.sub 0) = 0 := by rw [hnE.bot_eq, finrank_bot]
    have hind : ∀ m : ℕ, (hm : m ≤ hnE.p) → k.1 < Module.finrank K (hnE.sub ⟨m, by omega⟩) →
        ∃ i : Fin hnE.p, i.1 < m ∧
          Module.finrank K (hnE.sub i.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hnE.sub i.succ) := by
      intro m; induction m with
      | zero => intro _ hlt; change k.1 < Module.finrank K (hnE.sub 0) at hlt; omega
      | succ m' ih =>
        intro hm hlt
        by_cases hlt' : k.1 < Module.finrank K (hnE.sub ⟨m', by omega⟩)
        · obtain ⟨i, hi, h1, h2⟩ := ih (by omega) hlt'; exact ⟨i, by omega, h1, h2⟩
        · exact ⟨⟨m', by omega⟩, Nat.lt_succ_self m', by change Module.finrank K (hnE.sub ⟨m', by omega⟩) ≤ k.1; omega, hlt⟩
    obtain ⟨i, _, h1, h2⟩ := hind hnE.p le_rfl (by omega); exact ⟨i, h1, h2⟩
  have hex_layerF : ∀ k : Fin 3, ∃ j : Fin hnF.p,
      Module.finrank K (hnF.sub j.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hnF.sub j.succ) := by
    intro k
    have htop : Module.finrank K (hnF.sub ⟨hnF.p, Nat.lt_succ_self hnF.p⟩) = 3 := by
      rw [hnF.top_eq, finrank_top, Module.finrank_fin_fun]
    have hbot : Module.finrank K (hnF.sub 0) = 0 := by rw [hnF.bot_eq, finrank_bot]
    have hind : ∀ m : ℕ, (hm : m ≤ hnF.p) → k.1 < Module.finrank K (hnF.sub ⟨m, by omega⟩) →
        ∃ j : Fin hnF.p, j.1 < m ∧
          Module.finrank K (hnF.sub j.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hnF.sub j.succ) := by
      intro m; induction m with
      | zero => intro _ hlt; change k.1 < Module.finrank K (hnF.sub 0) at hlt; omega
      | succ m' ih =>
        intro hm hlt
        by_cases hlt' : k.1 < Module.finrank K (hnF.sub ⟨m', by omega⟩)
        · obtain ⟨j, hj, h1, h2⟩ := ih (by omega) hlt'; exact ⟨j, by omega, h1, h2⟩
        · exact ⟨⟨m', by omega⟩, Nat.lt_succ_self m', by change Module.finrank K (hnF.sub ⟨m', by omega⟩) ≤ k.1; omega, hlt⟩
    obtain ⟨j, _, h1, h2⟩ := hind hnF.p le_rfl (by omega); exact ⟨j, h1, h2⟩
  choose layE hlayE_lo hlayE_hi using hex_layerE
  choose layF hlayF_lo hlayF_hi using hex_layerF
  have hlayE_mono : Monotone layE := fun k1 k2 h12 => by
    by_contra hgt; push Not at hgt
    have := Submodule.finrank_mono (hnE.strictMono.monotone (show (layE k2).succ ≤ (layE k1).castSucc from hgt))
    have := hlayE_lo k1; have := hlayE_hi k2; omega
  have hlayF_mono : Monotone layF := fun k1 k2 h12 => by
    by_contra hgt; push Not at hgt
    have := Submodule.finrank_mono (hnF.strictMono.monotone (show (layF k2).succ ≤ (layF k1).castSucc from hgt))
    have := hlayF_lo k1; have := hlayF_hi k2; omega
  let a : Fin 3 → ℝ := fun k => hnE.slope_val (layE k)
  let b : Fin 3 → ℝ := fun k => hnF.slope_val (layF k)
  have ha_anti : Antitone a := fun k1 k2 h12 => by
    rcases eq_or_lt_of_le (hlayE_mono h12) with heq | hlt
    · simp [a, heq]
    · exact (hnE.slope_antitone _ _ hlt).le
  have hb_anti : Antitone b := fun k1 k2 h12 => by
    rcases eq_or_lt_of_le (hlayF_mono h12) with heq | hlt
    · simp [b, heq]
    · exact (hnF.slope_antitone _ _ hlt).le
  -- `a 0 + a 1 + a 2 = 0` and `b 0 + b 1 + b 2 = 0`:
  have hsum_a : a 0 + a 1 + a 2 = 0 := by
    -- Compute `deg E (hnE.sub last) - deg E (hnE.sub 0)` by telescoping `hnE.p` (`≤ 3`)!
    have hcard_lay : ∀ i : Fin hnE.p, (Finset.univ.filter (fun k : Fin 3 => layE k = i)).card =
        Module.finrank K (hnE.sub i.succ) - Module.finrank K (hnE.sub i.castSucc) := fun i => by
      have hfilt : Finset.univ.filter (fun k : Fin 3 => layE k = i) =
          Finset.univ.filter (fun k : Fin 3 => Module.finrank K (hnE.sub i.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hnE.sub i.succ)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; rw [← h]; exact ⟨hlayE_lo k, hlayE_hi k⟩
        · intro ⟨hlo, hhi⟩; by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := Submodule.finrank_mono (hnE.strictMono.monotone (show (layE k).succ ≤ i.castSucc from hlt))
            have := hlayE_hi k; omega
          · have := Submodule.finrank_mono (hnE.strictMono.monotone (show i.succ ≤ (layE k).castSucc from hgt))
            have := hlayE_lo k; omega
      rw [hfilt]
      have hhi_le : Module.finrank K (hnE.sub i.succ) ≤ 3 := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnE.sub i.succ)
      have hlo_le : Module.finrank K (hnE.sub i.castSucc) ≤ Module.finrank K (hnE.sub i.succ) :=
        Submodule.finrank_mono (hnE.strictMono.monotone (Fin.castSucc_le_succ i))
      let f_emb : Fin (Module.finrank K (hnE.sub i.succ) - Module.finrank K (hnE.sub i.castSucc)) ↪ Fin 3 :=
        ⟨fun t => ⟨Module.finrank K (hnE.sub i.castSucc) + t.1, by omega⟩, fun x y h => Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega)⟩
      have hf_val : ∀ t, (f_emb t).1 = Module.finrank K (hnE.sub i.castSucc) + t.1 := fun _ => rfl
      have himg : Finset.univ.filter (fun k : Fin 3 => Module.finrank K (hnE.sub i.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hnE.sub i.succ)) =
          Finset.image f_emb Finset.univ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨hlo, hhi⟩ => ⟨⟨k.1 - Module.finrank K (hnE.sub i.castSucc), by omega⟩, Fin.ext (by rw [hf_val]; dsimp; omega)⟩,
          fun ⟨t, ht⟩ => by rw [← ht, hf_val]; have := t.2; omega⟩
      rw [himg, Finset.card_image_of_injective _ f_emb.injective, Finset.card_univ, Fintype.card_fin]
    have hsum3 : ∑ k : Fin 3, a k = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := layE) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have hfib : ∀ i : Fin hnE.p, ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => layE k = i), a k =
          deg P.metricE (hnE.sub i.succ) - deg P.metricE (hnE.sub i.castSucc) := fun i => by
        have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin 3 => layE k = i), a k = hnE.slope_val i := fun k hk => by
          simp [a, (Finset.mem_filter.mp hk).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_lay i]
        have hlt := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (Fin.castSucc_lt_succ (i := i)))
        have hpos : (0 : ℝ) < (Module.finrank K (hnE.sub i.succ) : ℝ) - (Module.finrank K (hnE.sub i.castSucc) : ℝ) := by
          have : (Module.finrank K (hnE.sub i.castSucc) : ℝ) < (Module.finrank K (hnE.sub i.succ) : ℝ) := by exact_mod_cast hlt
          linarith
        rw [Nat.cast_sub hlt.le, hnE.slope_eq i]; unfold quotSlope; field_simp [hpos.ne']
      rw [Finset.sum_congr rfl fun i _ => hfib i]
      have htele : ∀ m : ℕ, (hm : m ≤ hnE.p) →
          ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < m), (deg P.metricE (hnE.sub i.succ) - deg P.metricE (hnE.sub i.castSucc)) =
          deg P.metricE (hnE.sub ⟨m, by omega⟩) - deg P.metricE (hnE.sub 0) := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m' ih =>
          intro hm; let i0 : Fin hnE.p := ⟨m', by omega⟩
          have hfilt : Finset.univ.filter (fun i : Fin hnE.p => i.1 < m' + 1) =
              insert i0 (Finset.univ.filter (fun i : Fin hnE.p => i.1 < m')) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i0]; omega
          rw [hfilt, Finset.sum_insert (by simp [i0]), ih (by omega)]
          have hs1 : i0.succ = ⟨m' + 1, by omega⟩ := Fin.ext rfl
          have hs2 : i0.castSucc = ⟨m', by omega⟩ := Fin.ext rfl
          rw [hs1, hs2]; ring
      have hfull := htele hnE.p le_rfl
      have hall : Finset.univ.filter (fun i : Fin hnE.p => i.1 < hnE.p) = Finset.univ := by ext i; simp [i.2]
      rw [hall, hnE.top_eq, hnE.bot_eq, hdegE, deg_bot, sub_zero] at hfull; exact hfull
    simpa [Fin.sum_univ_three] using hsum3
  have hsum_b : b 0 + b 1 + b 2 = 0 := by
    have hcard_lay : ∀ j : Fin hnF.p, (Finset.univ.filter (fun k : Fin 3 => layF k = j)).card =
        Module.finrank K (hnF.sub j.succ) - Module.finrank K (hnF.sub j.castSucc) := fun j => by
      have hfilt : Finset.univ.filter (fun k : Fin 3 => layF k = j) =
          Finset.univ.filter (fun k : Fin 3 => Module.finrank K (hnF.sub j.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hnF.sub j.succ)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; rw [← h]; exact ⟨hlayF_lo k, hlayF_hi k⟩
        · intro ⟨hlo, hhi⟩; by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := Submodule.finrank_mono (hnF.strictMono.monotone (show (layF k).succ ≤ j.castSucc from hlt))
            have := hlayF_hi k; omega
          · have := Submodule.finrank_mono (hnF.strictMono.monotone (show j.succ ≤ (layF k).castSucc from hgt))
            have := hlayF_lo k; omega
      rw [hfilt]
      have hhi_le : Module.finrank K (hnF.sub j.succ) ≤ 3 := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnF.sub j.succ)
      have hlo_le : Module.finrank K (hnF.sub j.castSucc) ≤ Module.finrank K (hnF.sub j.succ) :=
        Submodule.finrank_mono (hnF.strictMono.monotone (Fin.castSucc_le_succ j))
      let f_emb : Fin (Module.finrank K (hnF.sub j.succ) - Module.finrank K (hnF.sub j.castSucc)) ↪ Fin 3 :=
        ⟨fun t => ⟨Module.finrank K (hnF.sub j.castSucc) + t.1, by omega⟩, fun x y h => Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega)⟩
      have hf_val : ∀ t, (f_emb t).1 = Module.finrank K (hnF.sub j.castSucc) + t.1 := fun _ => rfl
      have himg : Finset.univ.filter (fun k : Fin 3 => Module.finrank K (hnF.sub j.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hnF.sub j.succ)) =
          Finset.image f_emb Finset.univ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨hlo, hhi⟩ => ⟨⟨k.1 - Module.finrank K (hnF.sub j.castSucc), by omega⟩, Fin.ext (by rw [hf_val]; dsimp; omega)⟩,
          fun ⟨t, ht⟩ => by rw [← ht, hf_val]; have := t.2; omega⟩
      rw [himg, Finset.card_image_of_injective _ f_emb.injective, Finset.card_univ, Fintype.card_fin]
    have hsum3 : ∑ k : Fin 3, b k = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := layF) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have hfib : ∀ j : Fin hnF.p, ∑ k ∈ Finset.univ.filter (fun k : Fin 3 => layF k = j), b k =
          deg P.metricF (hnF.sub j.succ) - deg P.metricF (hnF.sub j.castSucc) := fun j => by
        have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin 3 => layF k = j), b k = hnF.slope_val j := fun k hk => by
          simp [b, (Finset.mem_filter.mp hk).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_lay j]
        have hlt := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (Fin.castSucc_lt_succ (i := j)))
        have hpos : (0 : ℝ) < (Module.finrank K (hnF.sub j.succ) : ℝ) - (Module.finrank K (hnF.sub j.castSucc) : ℝ) := by
          have : (Module.finrank K (hnF.sub j.castSucc) : ℝ) < (Module.finrank K (hnF.sub j.succ) : ℝ) := by exact_mod_cast hlt
          linarith
        rw [Nat.cast_sub hlt.le, hnF.slope_eq j]; unfold quotSlope; field_simp [hpos.ne']
      rw [Finset.sum_congr rfl fun j _ => hfib j]
      have htele : ∀ m : ℕ, (hm : m ≤ hnF.p) →
          ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => j.1 < m), (deg P.metricF (hnF.sub j.succ) - deg P.metricF (hnF.sub j.castSucc)) =
          deg P.metricF (hnF.sub ⟨m, by omega⟩) - deg P.metricF (hnF.sub 0) := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m' ih =>
          intro hm; let j0 : Fin hnF.p := ⟨m', by omega⟩
          have hfilt : Finset.univ.filter (fun j : Fin hnF.p => j.1 < m' + 1) =
              insert j0 (Finset.univ.filter (fun j : Fin hnF.p => j.1 < m')) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j0]; omega
          rw [hfilt, Finset.sum_insert (by simp [j0]), ih (by omega)]
          have hs1 : j0.succ = ⟨m' + 1, by omega⟩ := Fin.ext rfl
          have hs2 : j0.castSucc = ⟨m', by omega⟩ := Fin.ext rfl
          rw [hs1, hs2]; ring
      have hfull := htele hnF.p le_rfl
      have hall : Finset.univ.filter (fun j : Fin hnF.p => j.1 < hnF.p) = Finset.univ := by ext j; simp [j.2]
      rw [hall, hnF.top_eq, hnF.bot_eq, hdegF, deg_bot, sub_zero] at hfull; exact hfull
    simpa [Fin.sum_univ_three] using hsum3
  -- Set `u, v, w, y ≥ 1` and `p = exp(2 a_2 - 2 b_0)`!
  let u : ℝ := Real.exp (2 * (a 0 - a 1))
  let v : ℝ := Real.exp (2 * (a 1 - a 2))
  let w : ℝ := Real.exp (2 * (b 1 - b 2))
  let y : ℝ := Real.exp (2 * (b 0 - b 1))
  let p : ℝ := Real.exp (2 * a 2 - 2 * b 0)
  have hu1 : 1 ≤ u := Real.one_le_exp (by linarith [ha_anti (by decide : (0 : Fin 3) ≤ 1)])
  have hv1 : 1 ≤ v := Real.one_le_exp (by linarith [ha_anti (by decide : (1 : Fin 3) ≤ 2)])
  have hw1 : 1 ≤ w := Real.one_le_exp (by linarith [hb_anti (by decide : (1 : Fin 3) ≤ 2)])
  have hy1 : 1 ≤ y := Real.one_le_exp (by linarith [hb_anti (by decide : (0 : Fin 3) ≤ 1)])
  have hp_pos : 0 < p := Real.exp_pos _
  have hp_id : p ^ 3 * u * v ^ 2 * w * y ^ 2 = 1 := by
    dsimp only [p, u, v, w, y]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have h0 : 3 * (2 * a 2 - 2 * b 0) + 2 * (a 0 - a 1) + 2 * (2 * (a 1 - a 2)) + 2 * (b 1 - b 2) + 2 * (2 * (b 0 - b 1)) = 0 := by linarith
    push_cast; rw [h0, Real.exp_zero]
  set T := ∑ v_inf : InfinitePlace K, infWeight v_inf * ∑ l : ι, frobNormSq (P.archOp v_inf (M l))
  -- Helper: if `p * (u * v + w * y + u * v * y + v * w * y + 1 + v) ≤ T`, then `9 / 2^(2/3) ≤ T`!
  have hcaseA : p * (u * v + w * y + u * v * y + v * w * y + 1 + v) ≤ T → 9 / (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ T := by
    intro hT
    have ham := weighted_am_gm_6 (a1 := u * v) (a2 := w * y) (a3 := u * v * y) (a4 := v * w * y) (a5 := 1) (a6 := v)
      (w1 := 1 / 9) (w2 := 2 / 9) (w3 := 2 / 9) (w4 := 2 / 9) (w5 := 1 / 9) (w6 := 1 / 9)
      (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by positivity)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    -- Compute the weighted geometric mean `≥ (9 / 2^(2/3)) * p⁻¹`!
    have hprod_ge : (9 / (2 : ℝ) ^ ((2 : ℝ) / 3)) * p⁻¹ ≤
        (u * v / (1 / 9)) ^ (1 / 9 : ℝ) * (w * y / (2 / 9)) ^ (2 / 9 : ℝ) *
        (u * v * y / (2 / 9)) ^ (2 / 9 : ℝ) * (v * w * y / (2 / 9)) ^ (2 / 9 : ℝ) *
        (1 / (1 / 9)) ^ (1 / 9 : ℝ) * (v / (1 / 9)) ^ (1 / 9 : ℝ) := by
      -- Take 9th powers on both sides!
      have hLHS_pos : 0 < (9 / (2 : ℝ) ^ ((2 : ℝ) / 3)) * p⁻¹ := by positivity
      have hRHS_pos : 0 < (u * v / (1 / 9)) ^ (1 / 9 : ℝ) * (w * y / (2 / 9)) ^ (2 / 9 : ℝ) *
          (u * v * y / (2 / 9)) ^ (2 / 9 : ℝ) * (v * w * y / (2 / 9)) ^ (2 / 9 : ℝ) *
          (1 / (1 / 9)) ^ (1 / 9 : ℝ) * (v / (1 / 9)) ^ (1 / 9 : ℝ) := by positivity
      refine le_of_pow_le_pow_left₀ (by norm_num : 9 ≠ 0) hRHS_pos.le ?_
      have hr9 : ∀ z : ℝ, 0 < z → (z ^ (1 / 9 : ℝ)) ^ (9 : ℕ) = z := fun z hz => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]; norm_num
      have hr29 : ∀ z : ℝ, 0 < z → (z ^ (2 / 9 : ℝ)) ^ (9 : ℕ) = z ^ 2 := fun z hz => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]; norm_num
      have h29 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (9 : ℕ) = 64 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [mul_pow, div_pow, h29, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        hr9 _ (by positivity), hr29 _ (by positivity), hr29 _ (by positivity),
        hr29 _ (by positivity), hr9 _ (by norm_num), hr9 _ (by positivity)]
      have hp9 : (p⁻¹) ^ 9 = u ^ 3 * v ^ 6 * w ^ 3 * y ^ 6 := by
        have h1 : (p ^ 3 * u * v ^ 2 * w * y ^ 2) ^ 3 = 1 := by rw [hp_id]; norm_num
        have hp9_eq : p ^ 9 * (u ^ 3 * v ^ 6 * w ^ 3 * y ^ 6) = 1 := by linear_combination h1
        rw [inv_pow]; exact (eq_inv_of_mul_eq_one_right hp9_eq).symm
      rw [hp9]
      have hw_ge : w ^ 3 ≤ w ^ 4 := by
        have hw3 : 0 ≤ w ^ 3 := pow_nonneg (by linarith) 3
        nlinarith [hw1]
      have hsimp : (u * v / (1 / 9)) * (w * y / (2 / 9)) ^ 2 * (u * v * y / (2 / 9)) ^ 2 *
          (v * w * y / (2 / 9)) ^ 2 * (1 / (1 / 9)) * (v / (1 / 9)) =
          (9 ^ 9 / 64 : ℝ) * (u ^ 3 * v ^ 6 * w ^ 4 * y ^ 6) := by ring
      rw [hsimp]
      have hnn : 0 ≤ (9 ^ 9 / 64 : ℝ) * (u ^ 3 * v ^ 6 * y ^ 6) := by positivity
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left (hprod_ge.trans ham) hp_pos.le
    have hcancel : p * (9 / (2 : ℝ) ^ ((2 : ℝ) / 3) * p⁻¹) = 9 / (2 : ℝ) ^ ((2 : ℝ) / 3) := by
      field_simp [hp_pos.ne']
    rw [hcancel] at hmul
    exact hmul.trans hT
  -- Helper: 2D summation-by-parts lower bound in `D = 3` for any array `f_act : Fin 3 → Fin 3 → ℝ`!
  let xVec : Fin 3 → ℝ := fun k => Real.exp (2 * a k)
  let yVec : Fin 3 → ℝ := fun k => Real.exp (-2 * b k)
  have hx_anti : Antitone xVec := fun k1 k2 h12 => Real.exp_le_exp.mpr (by linarith [ha_anti h12])
  have hy_mono : Monotone yVec := fun k1 k2 h12 => Real.exp_le_exp.mpr (by linarith [hb_anti h12])
  have hdim3_sbp : ∀ (f_act : Fin 3 → Fin 3 → ℝ) (extra20 : ℝ),
      let C_act : ℕ → ℕ → ℝ := fun r s =>
        ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.1 < r),
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => s ≤ j.1), f_act i j
      (6 ≤ C_act 3 0) →
      (a 0 ≠ a 1 → 2 ≤ C_act 1 0) →
      (a 1 ≠ a 2 → 3 + extra20 ≤ C_act 2 0) →
      (b 0 ≠ b 1 → 3 ≤ C_act 3 1) →
      (b 1 ≠ b 2 → 2 ≤ C_act 3 2) →
      (a 0 ≠ a 1 → b 0 ≠ b 1 → 1 ≤ C_act 1 1) →
      (a 0 ≠ a 1 → b 1 ≠ b 2 → 0 ≤ C_act 1 2) →
      (a 1 ≠ a 2 → b 0 ≠ b 1 → 2 ≤ C_act 2 1) →
      (a 1 ≠ a 2 → b 1 ≠ b 2 → 1 ≤ C_act 2 2) →
      p * (u * v + w * y + u * v * y + v * w * y + 2 + extra20 * (v - 1)) ≤
        ∑ i : Fin 3, ∑ j : Fin 3, f_act i j * (xVec i * yVec j) := by
    intro f_act extra20 C_act h30 h10 h20 h31 h32 h11 h12 h21 h22
    rw [sum_by_parts_2d (by omega : 1 ≤ 3) f_act xVec yVec]
    change xVec 2 * yVec 0 * C_act 3 0 +
      yVec 0 * ∑ r : Fin 2, (xVec ⟨r.1, by omega⟩ - xVec ⟨r.1 + 1, by omega⟩) * C_act (r.1 + 1) 0 +
      xVec 2 * ∑ s : Fin 2, (yVec ⟨s.1 + 1, by omega⟩ - yVec ⟨s.1, by omega⟩) * C_act 3 (s.1 + 1) +
      ∑ r : Fin 2, ∑ s : Fin 2,
        (xVec ⟨r.1, by omega⟩ - xVec ⟨r.1 + 1, by omega⟩) * (yVec ⟨s.1 + 1, by omega⟩ - yVec ⟨s.1, by omega⟩) * C_act (r.1 + 1) (s.1 + 1) ≥ _
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    change xVec 2 * yVec 0 * C_act 3 0 +
      yVec 0 * ((xVec 0 - xVec 1) * C_act 1 0 + (xVec 1 - xVec 2) * C_act 2 0) +
      xVec 2 * ((yVec 1 - yVec 0) * C_act 3 1 + (yVec 2 - yVec 1) * C_act 3 2) +
      (((xVec 0 - xVec 1) * (yVec 1 - yVec 0) * C_act 1 1 + (xVec 0 - xVec 1) * (yVec 2 - yVec 1) * C_act 1 2) +
       ((xVec 1 - xVec 2) * (yVec 1 - yVec 0) * C_act 2 1 + (xVec 1 - xVec 2) * (yVec 2 - yVec 1) * C_act 2 2)) ≥ _
    have hx01 : 0 ≤ xVec 0 - xVec 1 := sub_nonneg.mpr (hx_anti (by decide : (0 : Fin 3) ≤ 1))
    have hx12 : 0 ≤ xVec 1 - xVec 2 := sub_nonneg.mpr (hx_anti (by decide : (1 : Fin 3) ≤ 2))
    have hy10 : 0 ≤ yVec 1 - yVec 0 := sub_nonneg.mpr (hy_mono (by decide : (0 : Fin 3) ≤ 1))
    have hy21 : 0 ≤ yVec 2 - yVec 1 := sub_nonneg.mpr (hy_mono (by decide : (1 : Fin 3) ≤ 2))
    have h10' : (xVec 0 - xVec 1) * 2 ≤ (xVec 0 - xVec 1) * C_act 1 0 := by
      by_cases h : a 0 = a 1
      · have : xVec 0 = xVec 1 := by simp [xVec, h]
        rw [this, sub_self, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h10 h) hx01
    have h20' : (xVec 1 - xVec 2) * (3 + extra20) ≤ (xVec 1 - xVec 2) * C_act 2 0 := by
      by_cases h : a 1 = a 2
      · have : xVec 1 = xVec 2 := by simp [xVec, h]
        rw [this, sub_self, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h20 h) hx12
    have h31' : (yVec 1 - yVec 0) * 3 ≤ (yVec 1 - yVec 0) * C_act 3 1 := by
      by_cases h : b 0 = b 1
      · have : yVec 1 = yVec 0 := by simp [yVec, h]
        rw [this, sub_self, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h31 h) hy10
    have h32' : (yVec 2 - yVec 1) * 2 ≤ (yVec 2 - yVec 1) * C_act 3 2 := by
      by_cases h : b 1 = b 2
      · have : yVec 2 = yVec 1 := by simp [yVec, h]
        rw [this, sub_self, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h32 h) hy21
    have h11' : (xVec 0 - xVec 1) * (yVec 1 - yVec 0) * 1 ≤ (xVec 0 - xVec 1) * (yVec 1 - yVec 0) * C_act 1 1 := by
      by_cases ha : a 0 = a 1
      · have : xVec 0 = xVec 1 := by simp [xVec, ha]
        rw [this, sub_self, zero_mul, zero_mul, zero_mul]
      · by_cases hb : b 0 = b 1
        · have : yVec 1 = yVec 0 := by simp [yVec, hb]
          rw [this, sub_self, mul_zero, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (h11 ha hb) (mul_nonneg hx01 hy10)
    have h12' : 0 ≤ (xVec 0 - xVec 1) * (yVec 2 - yVec 1) * C_act 1 2 := by
      by_cases ha : a 0 = a 1
      · have : xVec 0 = xVec 1 := by simp [xVec, ha]
        rw [this, sub_self, zero_mul, zero_mul]
      · by_cases hb : b 1 = b 2
        · have : yVec 2 = yVec 1 := by simp [yVec, hb]
          rw [this, sub_self, mul_zero, zero_mul]
        · exact mul_nonneg (mul_nonneg hx01 hy21) (h12 ha hb)
    have h21' : (xVec 1 - xVec 2) * (yVec 1 - yVec 0) * 2 ≤ (xVec 1 - xVec 2) * (yVec 1 - yVec 0) * C_act 2 1 := by
      by_cases ha : a 1 = a 2
      · have : xVec 1 = xVec 2 := by simp [xVec, ha]
        rw [this, sub_self, zero_mul, zero_mul, zero_mul]
      · by_cases hb : b 0 = b 1
        · have : yVec 1 = yVec 0 := by simp [yVec, hb]
          rw [this, sub_self, mul_zero, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (h21 ha hb) (mul_nonneg hx12 hy10)
    have h22' : (xVec 1 - xVec 2) * (yVec 2 - yVec 1) * 1 ≤ (xVec 1 - xVec 2) * (yVec 2 - yVec 1) * C_act 2 2 := by
      by_cases ha : a 1 = a 2
      · have : xVec 1 = xVec 2 := by simp [xVec, ha]
        rw [this, sub_self, zero_mul, zero_mul, zero_mul]
      · by_cases hb : b 1 = b 2
        · have : yVec 2 = yVec 1 := by simp [yVec, hb]
          rw [this, sub_self, mul_zero, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (h22 ha hb) (mul_nonneg hx12 hy21)
    have hid_alg :
        xVec 2 * yVec 0 * 6 +
        yVec 0 * ((xVec 0 - xVec 1) * 2 + (xVec 1 - xVec 2) * (3 + extra20)) +
        xVec 2 * ((yVec 1 - yVec 0) * 3 + (yVec 2 - yVec 1) * 2) +
        (((xVec 0 - xVec 1) * (yVec 1 - yVec 0) * 1 + (xVec 0 - xVec 1) * (yVec 2 - yVec 1) * 0) +
          ((xVec 1 - xVec 2) * (yVec 1 - yVec 0) * 2 + (xVec 1 - xVec 2) * (yVec 2 - yVec 1) * 1)) =
        p * (u * v + w * y + u * v * y + v * w * y + 2 + extra20 * (v - 1)) := by
      have hx0 : xVec 0 = u * v * xVec 2 := by
        dsimp only [xVec, u, v]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hx1 : xVec 1 = v * xVec 2 := by
        dsimp only [xVec, v]; rw [← Real.exp_add]; congr 1; ring
      have hy1 : yVec 1 = y * yVec 0 := by
        dsimp only [yVec, y]; rw [← Real.exp_add]; congr 1; ring
      have hy2 : yVec 2 = w * y * yVec 0 := by
        dsimp only [yVec, w, y]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hp_eq : p = xVec 2 * yVec 0 := by
        dsimp only [p, xVec, yVec]; rw [← Real.exp_add]; congr 1; ring
      rw [hx0, hx1, hy1, hy2, hp_eq]; ring
    have hx2_pos : 0 < xVec 2 := Real.exp_pos _
    have hy0_pos : 0 < yVec 0 := Real.exp_pos _
    have h30' : xVec 2 * yVec 0 * 6 ≤ xVec 2 * yVec 0 * C_act 3 0 := mul_le_mul_of_nonneg_left h30 (mul_pos hx2_pos hy0_pos).le
    have hy0_le := mul_le_mul_of_nonneg_left (add_le_add h10' h20') hy0_pos.le
    have hx2_le := mul_le_mul_of_nonneg_left (add_le_add h31' h32') hx2_pos.le
    linarith
  -- Helper: standard strict-fullness cumulative rank inequalities for any HN boundaries!
  have hsubadd_sup : ∀ (F0 : Submodule K (Fin 3 → K)) (U : ι → Submodule K (Fin 3 → K)),
      Module.finrank K ↥((⨆ l : ι, U l) ⊔ F0) - Module.finrank K F0 ≤
        ∑ l : ι, (Module.finrank K ↥(U l ⊔ F0) - Module.finrank K F0) := by
    intro F0 U
    have hind : ∀ S : Finset ι,
        Module.finrank K ↥((⨆ l ∈ S, U l) ⊔ F0) - Module.finrank K F0 ≤
          ∑ l ∈ S, (Module.finrank K ↥(U l ⊔ F0) - Module.finrank K F0) := fun S => by
      induction S using Finset.cons_induction with
      | empty =>
        have h0 : (⨆ l ∈ (∅ : Finset ι), U l) = ⊥ := by simp
        rw [h0, bot_sup_eq, Nat.sub_self, Finset.sum_empty]
      | cons l0 s hl0 ih =>
        rw [Finset.sum_cons, Finset.cons_eq_insert, Finset.iSup_insert]
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq (U l0 ⊔ F0) ((⨆ l ∈ s, U l) ⊔ F0)
        have hsup_eq : (U l0 ⊔ F0) ⊔ ((⨆ l ∈ s, U l) ⊔ F0) = (U l0 ⊔ (⨆ l ∈ s, U l)) ⊔ F0 := by
          rw [sup_assoc, sup_left_comm F0 _ F0, sup_idem, ← sup_assoc]
        have hF0_dim := Submodule.finrank_mono (le_inf le_sup_right le_sup_right : F0 ≤ (U l0 ⊔ F0) ⊓ ((⨆ l ∈ s, U l) ⊔ F0))
        have hA_dim := Submodule.finrank_mono (le_sup_right : F0 ≤ U l0 ⊔ F0)
        have hB_dim := Submodule.finrank_mono (le_sup_right : F0 ≤ (⨆ l ∈ s, U l) ⊔ F0)
        rw [hsup_eq] at hmod; omega
    have hall : (⨆ l ∈ (Finset.univ : Finset ι), U l) = ⨆ l : ι, U l := by simp
    have h := hind Finset.univ; rwa [hall] at h
  have hslice_rk : ∀ (E0 F0 : Submodule K (Fin 3 → K)) (l : ι),
      Module.finrank K E0 - Module.finrank K ↥(E0 ⊓ Submodule.comap (Matrix.toLin' (M l)) F0) =
      Module.finrank K ↥(Submodule.map (Matrix.toLin' (M l)) E0 ⊔ F0) - Module.finrank K F0 := fun E0 F0 l => by
    let φ : E0 →ₗ[K] (Fin 3 → K) := (Matrix.toLin' (M l)).comp E0.subtype
    let π := Submodule.mkQ F0
    let ψ : E0 →ₗ[K] ((Fin 3 → K) ⧸ F0) := π.comp φ
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    have hker : Module.finrank K (LinearMap.ker ψ) = Module.finrank K ↥(E0 ⊓ Submodule.comap (Matrix.toLin' (M l)) F0) := by
      have hmap : (LinearMap.ker ψ).map E0.subtype = E0 ⊓ Submodule.comap (Matrix.toLin' (M l)) F0 := by
        ext z; simp only [Submodule.mem_map, LinearMap.mem_ker, ψ, φ, π, LinearMap.comp_apply,
          Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_inf, Submodule.mem_comap]
        exact ⟨fun ⟨⟨w, hw⟩, hm, heq⟩ => heq ▸ ⟨hw, hm⟩, fun ⟨hz, hm⟩ => ⟨⟨z, hz⟩, hm, rfl⟩⟩
      calc Module.finrank K (LinearMap.ker ψ)
          = Module.finrank K ((LinearMap.ker ψ).map E0.subtype) :=
            (Submodule.equivMapOfInjective E0.subtype (Submodule.injective_subtype _) (LinearMap.ker ψ)).finrank_eq
        _ = Module.finrank K ↥(E0 ⊓ Submodule.comap (Matrix.toLin' (M l)) F0) := by rw [hmap]
    have hrg : Module.finrank K (LinearMap.range ψ) = Module.finrank K ↥(Submodule.map (Matrix.toLin' (M l)) E0 ⊔ F0) - Module.finrank K F0 := by
      let qmap : ↥(Submodule.map (Matrix.toLin' (M l)) E0 ⊔ F0) →ₗ[K] ((Fin 3 → K) ⧸ F0) := π.comp (Submodule.subtype _)
      have hqrg : LinearMap.range qmap = LinearMap.range ψ := by
        ext z; simp only [LinearMap.mem_range, qmap, ψ, φ, π, LinearMap.comp_apply, Submodule.coe_subtype]
        constructor
        · rintro ⟨⟨y', hy'⟩, rfl⟩
          obtain ⟨a', ⟨z, hz, rfl⟩, b', hb', rfl⟩ := Submodule.mem_sup.mp hy'
          exact ⟨⟨z, hz⟩, by rw [map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hb', add_zero]⟩
        · rintro ⟨⟨z, hz⟩, rfl⟩
          exact ⟨⟨Matrix.toLin' (M l) z, Submodule.mem_sup_left ⟨z, hz, rfl⟩⟩, rfl⟩
      have hqker : Module.finrank K (LinearMap.ker qmap) = Module.finrank K F0 := by
        have hmap : (LinearMap.ker qmap).map (Submodule.subtype _) = F0 := by
          ext y'; simp only [Submodule.mem_map, LinearMap.mem_ker, qmap, π, LinearMap.comp_apply,
            Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨fun ⟨⟨z, _⟩, hz, heq⟩ => heq ▸ hz, fun hy' => ⟨⟨y', Submodule.mem_sup_right hy'⟩, hy', rfl⟩⟩
        calc Module.finrank K (LinearMap.ker qmap)
            = Module.finrank K ((LinearMap.ker qmap).map (Submodule.subtype _)) :=
              (Submodule.equivMapOfInjective (Submodule.subtype _) (Submodule.injective_subtype _) (LinearMap.ker qmap)).finrank_eq
          _ = Module.finrank K F0 := by rw [hmap]
      have hrnq := LinearMap.finrank_range_add_finrank_ker qmap
      rw [hqrg, hqker] at hrnq; omega
    rw [hker, hrg] at hrn; omega
  have hcum_strict : ∀ (E0 F0 : Submodule K (Fin 3 → K)),
      let r := Module.finrank K E0
      let s := Module.finrank K F0
      (0 < r ∧ r < 3 → r + 1 - s ≤ ∑ l : ι, (r - Module.finrank K ↥(E0 ⊓ Submodule.comap (Matrix.toLin' (M l)) F0))) ∧
      (r = 3 ∧ 0 < s ∧ s < 3 → 3 - s + 1 ≤ ∑ l : ι, (r - Module.finrank K ↥(E0 ⊓ Submodule.comap (Matrix.toLin' (M l)) F0))) ∧
      (r = 3 ∧ s = 0 → 6 ≤ ∑ l : ι, (r - Module.finrank K ↥(E0 ⊓ Submodule.comap (Matrix.toLin' (M l)) F0))) := by
    intro E0 F0 r s
    refine ⟨fun ⟨hr0, hr3⟩ => ?_, fun ⟨hr3, hs0, hs3⟩ => ?_, fun ⟨hr3, hs0⟩ => ?_⟩
    · have hne_bot : E0 ≠ ⊥ := fun h => by
        have hr0' : r = 0 := by dsimp only [r]; rw [h, finrank_bot]
        omega
      have hne_top : E0 ≠ ⊤ := fun h => by
        have hr3' : r = 3 := by dsimp only [r]; rw [h, finrank_top, Module.finrank_fin_fun]
        omega
      have hstr := hstrict.2 E0 hne_bot hne_top
      have hdim : r + 1 ≤ Module.finrank K ↥(imageSpan M E0 ⊔ F0) := le_trans hstr (Submodule.finrank_mono le_sup_left)
      dsimp only [r]; simp_rw [hslice_rk E0 F0]
      exact (Nat.sub_le_sub_right hdim s).trans (hsubadd_sup F0 fun l => Submodule.map (Matrix.toLin' (M l)) E0)
    · have hEtop : E0 = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hr3)
      let W := dotPerp F0
      have hWdim : Module.finrank K W = 3 - s := by have := finrank_add_finrank_dotPerp F0; dsimp only [W, s] at *; omega
      have hWbot : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at hWdim; omega
      have hWtop : W ≠ ⊤ := fun h => by rw [h, finrank_top, Module.finrank_fin_fun] at hWdim; omega
      have hT := (isStrictlyFull_transpose_of_isStrictlyFull hstrict).2 W hWbot hWtop
      have hTle := finrank_imageSpan_le_sum (fun l => (M l)ᵀ) W
      have hTeq : ∀ l : ι, Module.finrank K (Submodule.map (Matrix.toLin' (M l)ᵀ) W) =
          r - Module.finrank K ↥(E0 ⊓ Submodule.comap (Matrix.toLin' (M l)) F0) := fun l => by
        rw [hEtop, top_inf_eq]; dsimp only [r]; rw [hEtop, finrank_top, Module.finrank_fin_fun]
        have hperp : dotPerp (Submodule.map (Matrix.toLin' (M l)ᵀ) W) = Submodule.comap (Matrix.toLin' (M l)) F0 := by
          ext z; simp only [dotPerp, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
            Set.mem_setOf_eq, Submodule.mem_map, Submodule.mem_comap, Matrix.toLin'_apply]
          have htr_dot : ∀ u0 v0 : Fin 3 → K, (M l)ᵀ *ᵥ u0 ⬝ᵥ v0 = M l *ᵥ v0 ⬝ᵥ u0 := fun u0 v0 => by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          have hpp_eq : dotPerp W = F0 :=
            (Submodule.eq_of_le_of_finrank_eq (fun y0 hy0 w0 hw0 => by rw [dotProduct_comm]; exact hw0 y0 hy0) (by
              have h1 := finrank_add_finrank_dotPerp F0
              have h2 := finrank_add_finrank_dotPerp W
              dsimp only [W] at h2 ⊢; omega)).symm
          constructor
          · intro hz
            have hpp : M l *ᵥ z ∈ dotPerp W := fun w' hw' => by
              have h1 := hz ((M l)ᵀ *ᵥ w') ⟨w', hw', rfl⟩
              rwa [dotProduct_comm, htr_dot] at h1
            rwa [hpp_eq] at hpp
          · rintro hz _ ⟨w', hw', rfl⟩
            rw [dotProduct_comm, htr_dot, dotProduct_comm]
            exact hw' (M l *ᵥ z) hz
        have hsum := finrank_add_finrank_dotPerp (Submodule.map (Matrix.toLin' (M l)ᵀ) W)
        rw [hperp] at hsum; omega
      simp_rw [← hTeq]; omega
    · have hEtop : E0 = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hr3)
      have hFbot : F0 = ⊥ := Submodule.finrank_eq_zero.mp hs0
      have hsumR : ∑ l : ι, (r - Module.finrank K ↥(E0 ⊓ Submodule.comap (Matrix.toLin' (M l)) F0)) = ∑ l : ι, (M l).rank := by
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [r]; rw [hslice_rk E0 F0 l, hEtop, hFbot, sup_bot_eq, finrank_bot, Nat.sub_zero, Submodule.map_top]; rfl
      rw [hsumR]; exact hR6
  -- Jump helpers for `hnE` and `hnF` in `D = 3`:
  have hjumpE : ∀ (k : ℕ) (hk : k < 2), a ⟨k, by omega⟩ ≠ a ⟨k + 1, by omega⟩ →
      ∃ r_idx : Fin (hnE.p + 1), Module.finrank K (hnE.sub r_idx) = k + 1 := fun k hk hne => by
    have hlt : layE ⟨k, by omega⟩ < layE ⟨k + 1, by omega⟩ :=
      lt_of_le_of_ne (hlayE_mono (Nat.le_succ k)) (fun h => hne (by simp [a, h]))
    refine ⟨(layE ⟨k + 1, by omega⟩).castSucc, ?_⟩
    have h1 := hlayE_lo ⟨k + 1, by omega⟩; have h2 := hlayE_hi ⟨k, by omega⟩
    have h3 := Submodule.finrank_mono (hnE.strictMono.monotone (show (layE ⟨k, by omega⟩).succ ≤ (layE ⟨k + 1, by omega⟩).castSucc from hlt))
    dsimp at h1 h2; omega
  have hjumpF : ∀ (k : ℕ) (hk : k < 2), b ⟨k, by omega⟩ ≠ b ⟨k + 1, by omega⟩ →
      ∃ s_idx : Fin (hnF.p + 1), Module.finrank K (hnF.sub s_idx) = k + 1 := fun k hk hne => by
    have hlt : layF ⟨k, by omega⟩ < layF ⟨k + 1, by omega⟩ :=
      lt_of_le_of_ne (hlayF_mono (Nat.le_succ k)) (fun h => hne (by simp [b, h]))
    refine ⟨(layF ⟨k + 1, by omega⟩).castSucc, ?_⟩
    have h1 := hlayF_lo ⟨k + 1, by omega⟩; have h2 := hlayF_hi ⟨k, by omega⟩
    have h3 := Submodule.finrank_mono (hnF.strictMono.monotone (show (layF ⟨k, by omega⟩).succ ≤ (layF ⟨k + 1, by omega⟩).castSucc from hlt))
    dsimp at h1 h2; omega
  -- Check whether `a 1 = a 2` OR the 2D HN plane `U` has restricted rank sum `≥ 4`!
  by_cases hsubA : a 1 = a 2 ∨ ∃ U : Submodule K (Fin 3 → K),
      (∃ r_idx : Fin (hnE.p + 1), hnE.sub r_idx = U) ∧ Module.finrank K U = 2 ∧
      4 ≤ ∑ l : ι, Module.finrank K (Submodule.map (Matrix.toLin' (M l)) U)
  · -- **Subcase A**: standard `slice_hn_weighted_frob_bound` + `hdim3_sbp` + `hcaseA`!
    apply hcaseA
    have hslice : ∀ l : ι, ∃ f : Fin hnE.p → Fin hnF.p → ℕ,
        (∀ (r : Fin (hnE.p + 1)) (s : Fin (hnF.p + 1)),
          ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < r.1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), f i j =
          Module.finrank K (hnE.sub r) -
            Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s))) ∧
        ∑ i : Fin hnE.p, ∑ j : Fin hnF.p, (f i j : ℝ) * Real.exp (2 * (hnE.slope_val i - hnF.slope_val j)) ≤
          ∑ v_inf : InfinitePlace K, infWeight v_inf * frobNormSq (P.archOp v_inf (M l)) :=
      fun l => slice_hn_weighted_frob_bound P (M l) (hfin l) hnE hnF
    choose f_sl hf_cum hf_bd using hslice
    let Ftot : Fin hnE.p → Fin hnF.p → ℕ := fun i j => ∑ l : ι, f_sl l i j
    let posE : Fin hnE.p → Fin 3 := fun i =>
      ⟨Module.finrank K (hnE.sub i.castSucc), lt_of_lt_of_le
        (Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (Fin.castSucc_lt_succ (i := i))))
        (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnE.sub i.succ))⟩
    let posF : Fin hnF.p → Fin 3 := fun j =>
      ⟨Module.finrank K (hnF.sub j.castSucc), lt_of_lt_of_le
        (Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (Fin.castSucc_lt_succ (i := j))))
        (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnF.sub j.succ))⟩
    have hposE_inj : Function.Injective posE := fun i1 i2 heq => by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (show i1.castSucc < i2.castSucc from hlt))
        have hval := congrArg Fin.val heq; dsimp [posE] at hval; omega
      · have := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (show i2.castSucc < i1.castSucc from hgt))
        have hval := congrArg Fin.val heq; dsimp [posE] at hval; omega
    have hposF_inj : Function.Injective posF := fun j1 j2 heq => by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (show j1.castSucc < j2.castSucc from hlt))
        have hval := congrArg Fin.val heq; dsimp [posF] at hval; omega
      · have := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (show j2.castSucc < j1.castSucc from hgt))
        have hval := congrArg Fin.val heq; dsimp [posF] at hval; omega
    have hlayE_pos : ∀ i, layE (posE i) = i := fun i => by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := Submodule.finrank_mono (hnE.strictMono.monotone (show (layE (posE i)).succ ≤ i.castSucc from hlt))
        have h2 : Module.finrank K (hnE.sub i.castSucc) < Module.finrank K (hnE.sub (layE (posE i)).succ) := hlayE_hi (posE i)
        omega
      · have h1 := Submodule.finrank_mono (hnE.strictMono.monotone (show i.succ ≤ (layE (posE i)).castSucc from hgt))
        have h2 : Module.finrank K (hnE.sub (layE (posE i)).castSucc) ≤ Module.finrank K (hnE.sub i.castSucc) := hlayE_lo (posE i)
        have h3 := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (Fin.castSucc_lt_succ (i := i)))
        omega
    have hlayF_pos : ∀ j, layF (posF j) = j := fun j => by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := Submodule.finrank_mono (hnF.strictMono.monotone (show (layF (posF j)).succ ≤ j.castSucc from hlt))
        have h2 : Module.finrank K (hnF.sub j.castSucc) < Module.finrank K (hnF.sub (layF (posF j)).succ) := hlayF_hi (posF j)
        omega
      · have h1 := Submodule.finrank_mono (hnF.strictMono.monotone (show j.succ ≤ (layF (posF j)).castSucc from hgt))
        have h2 : Module.finrank K (hnF.sub (layF (posF j)).castSucc) ≤ Module.finrank K (hnF.sub j.castSucc) := hlayF_lo (posF j)
        have h3 := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (Fin.castSucc_lt_succ (i := j)))
        omega
    let f_act : Fin 3 → Fin 3 → ℝ := fun r c =>
      if hr : ∃ i, posE i = r then if hc : ∃ j, posF j = c then (Ftot hr.choose hc.choose : ℝ) else 0 else 0
    have hact_le_T : ∑ r : Fin 3, ∑ c : Fin 3, f_act r c * (xVec r * yVec c) ≤ T := by
      have hrew : ∑ r : Fin 3, ∑ c : Fin 3, f_act r c * (xVec r * yVec c) =
          ∑ i : Fin hnE.p, ∑ j : Fin hnF.p, (Ftot i j : ℝ) * Real.exp (2 * (hnE.slope_val i - hnF.slope_val j)) := by
        have hE_img : ∀ g : Fin 3 → ℝ, (∀ r, (¬ ∃ i, posE i = r) → g r = 0) → ∑ r : Fin 3, g r = ∑ i : Fin hnE.p, g (posE i) :=
          fun g hg => by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image posE))
              (fun r _ hr => hg r (fun ⟨i, hi⟩ => hr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)))]
            exact Finset.sum_image (fun _ _ _ _ h => hposE_inj h)
        have hF_img : ∀ g : Fin 3 → ℝ, (∀ c, (¬ ∃ j, posF j = c) → g c = 0) → ∑ c : Fin 3, g c = ∑ j : Fin hnF.p, g (posF j) :=
          fun g hg => by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image posF))
              (fun c _ hc => hg c (fun ⟨j, hj⟩ => hc (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)))]
            exact Finset.sum_image (fun _ _ _ _ h => hposF_inj h)
        rw [hE_img _ fun r hr => Finset.sum_eq_zero fun c _ => by simp [f_act, hr]]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hF_img _ fun c hc => by simp [f_act, hc]]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hi := hposE_inj (⟨i, rfl⟩ : ∃ i', posE i' = posE i).choose_spec
        have hj := hposF_inj (⟨j, rfl⟩ : ∃ j', posF j' = posF j).choose_spec
        dsimp only [f_act, xVec, yVec, a, b]
        rw [dif_pos ⟨i, rfl⟩, dif_pos ⟨j, rfl⟩, hi, hj, hlayE_pos i, hlayF_pos j, ← Real.exp_add]; congr 2; ring
      rw [hrew]
      calc ∑ i : Fin hnE.p, ∑ j : Fin hnF.p, (Ftot i j : ℝ) * Real.exp (2 * (hnE.slope_val i - hnF.slope_val j))
          = ∑ l : ι, ∑ i : Fin hnE.p, ∑ j : Fin hnF.p, (f_sl l i j : ℝ) * Real.exp (2 * (hnE.slope_val i - hnF.slope_val j)) := by
            simp_rw [Ftot, Nat.cast_sum, Finset.sum_mul]
            have hsw : ∀ i, ∑ j : Fin hnF.p, ∑ l : ι, (f_sl l i j : ℝ) * Real.exp (2 * (hnE.slope_val i - hnF.slope_val j)) =
                ∑ l : ι, ∑ j : Fin hnF.p, (f_sl l i j : ℝ) * Real.exp (2 * (hnE.slope_val i - hnF.slope_val j)) := fun _ => Finset.sum_comm
            simp_rw [hsw]; exact Finset.sum_comm
        _ ≤ ∑ l : ι, ∑ v_inf : InfinitePlace K, infWeight v_inf * frobNormSq (P.archOp v_inf (M l)) := Finset.sum_le_sum fun l _ => hf_bd l
        _ = T := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v_inf _ => (Finset.mul_sum _ _ _).symm
    have hC_bdry : ∀ (r_idx : Fin (hnE.p + 1)) (s_idx : Fin (hnF.p + 1)),
        ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.1 < Module.finrank K (hnE.sub r_idx)),
          ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => Module.finrank K (hnF.sub s_idx) ≤ j.1), f_act i j =
        ∑ l : ι, ((Module.finrank K (hnE.sub r_idx) -
          Module.finrank K ↥(hnE.sub r_idx ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s_idx)) : ℕ) : ℝ) := by
      intro r_idx s_idx
      have hEf : ∀ i : Fin hnE.p, (posE i).1 < Module.finrank K (hnE.sub r_idx) ↔ i.1 < r_idx.1 := fun i => by
        dsimp only [posE]; constructor
        · intro hlt; by_contra hge; push Not at hge
          have := Submodule.finrank_mono (hnE.strictMono.monotone (show r_idx ≤ i.castSucc from hge)); omega
        · intro hlt; exact Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (show i.castSucc < r_idx from hlt))
      have hFf : ∀ j : Fin hnF.p, Module.finrank K (hnF.sub s_idx) ≤ (posF j).1 ↔ s_idx.1 ≤ j.1 := fun j => by
        dsimp only [posF]; constructor
        · intro hle; by_contra hlt; push Not at hlt
          have := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (show j.castSucc < s_idx from hlt)); omega
        · intro hle; exact Submodule.finrank_mono (hnF.strictMono.monotone (show s_idx ≤ j.castSucc from hle))
      have h1 : ∀ r : Fin 3, ∑ c ∈ Finset.univ.filter (fun c : Fin 3 => Module.finrank K (hnF.sub s_idx) ≤ c.1), f_act r c =
          if hr : ∃ i, posE i = r then ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s_idx.1 ≤ j.1), (Ftot hr.choose j : ℝ) else 0 := fun r => by
        by_cases hr : ∃ i, posE i = r
        · rw [dif_pos hr]
          let Sq := (Finset.univ.filter (fun j : Fin hnF.p => s_idx.1 ≤ j.1)).image posF
          have hsub : Sq ⊆ Finset.univ.filter (fun c : Fin 3 => Module.finrank K (hnF.sub s_idx) ≤ c.1) := fun c hc => by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hFf j).mpr (Finset.mem_filter.mp hj).2⟩
          rw [← Finset.sum_subset hsub (fun c hc hnot => by
            dsimp only [f_act]; rw [dif_pos hr, dif_neg]; rintro ⟨j, rfl⟩
            exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hFf j).mp (Finset.mem_filter.mp hc).2⟩, rfl⟩))]
          rw [Finset.sum_image (fun _ _ _ _ h => hposF_inj h)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj := hposF_inj (⟨j, rfl⟩ : ∃ j', posF j' = posF j).choose_spec
          dsimp only [f_act]; rw [dif_pos hr, dif_pos ⟨j, rfl⟩, hj]
        · rw [dif_neg hr]; exact Finset.sum_eq_zero fun c _ => by simp [f_act, hr]
      simp_rw [h1]
      let Sp := (Finset.univ.filter (fun i : Fin hnE.p => i.1 < r_idx.1)).image posE
      have hsub : Sp ⊆ Finset.univ.filter (fun r : Fin 3 => r.1 < Module.finrank K (hnE.sub r_idx)) := fun r hr => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hEf i).mpr (Finset.mem_filter.mp hi).2⟩
      rw [← Finset.sum_subset hsub (fun r hr hnot => by
        rw [dif_neg]; rintro ⟨i, rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hEf i).mp (Finset.mem_filter.mp hr).2⟩, rfl⟩))]
      rw [Finset.sum_image (fun _ _ _ _ h => hposE_inj h)]
      have hsimp : ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < r_idx.1),
          (if hr : ∃ i', posE i' = posE i then ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s_idx.1 ≤ j.1), (Ftot hr.choose j : ℝ) else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < r_idx.1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s_idx.1 ≤ j.1), (Ftot i j : ℝ) :=
        Finset.sum_congr rfl fun i _ => by
          have hi := hposE_inj (⟨i, rfl⟩ : ∃ i', posE i' = posE i).choose_spec
          rw [dif_pos ⟨i, rfl⟩, hi]
      rw [hsimp]
      simp_rw [Ftot, Nat.cast_sum]
      have hsw : ∀ i, ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s_idx.1 ≤ j.1), ∑ l : ι, (f_sl l i j : ℝ) =
          ∑ l : ι, ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s_idx.1 ≤ j.1), (f_sl l i j : ℝ) := fun _ => Finset.sum_comm
      simp_rw [hsw]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => by exact_mod_cast hf_cum l r_idx s_idx
    have htopE : Module.finrank K (hnE.sub ⟨hnE.p, Nat.lt_succ_self hnE.p⟩) = 3 := by
      rw [hnE.top_eq, finrank_top, Module.finrank_fin_fun]
    have hbotF : Module.finrank K (hnF.sub 0) = 0 := by rw [hnF.bot_eq, finrank_bot]
    have hsbp := hdim3_sbp f_act 1
      (by dsimp only; have h := hC_bdry ⟨hnE.p, Nat.lt_succ_self hnE.p⟩ 0; rw [htopE, hbotF] at h; rw [h]
          have hc := (hcum_strict (hnE.sub ⟨hnE.p, Nat.lt_succ_self hnE.p⟩) (hnF.sub 0)).2.2 ⟨htopE, hbotF⟩
          rw [htopE] at hc; exact_mod_cast hc)
      (fun hne => by dsimp only; obtain ⟨r_idx, hr⟩ := hjumpE 0 (by omega) hne
                     have h := hC_bdry r_idx 0; rw [hr, hbotF] at h; rw [h]
                     have hc := (hcum_strict (hnE.sub r_idx) (hnF.sub 0)).1 ⟨by omega, by omega⟩
                     rw [hr, hbotF] at hc; exact_mod_cast hc)
      (fun hne => by dsimp only; rcases hsubA with heq | ⟨U, ⟨r0, hr0⟩, hUdim, hU4⟩
                     · exact absurd heq hne
                     · obtain ⟨r_idx, hr⟩ := hjumpE 1 (by omega) hne
                       have hreq : r_idx = r0 := by
                         by_contra hne_r; rcases lt_or_gt_of_ne hne_r with hlt | hgt
                         · have := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono hlt); rw [hr0] at this; omega
                         · have := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono hgt); rw [hr0] at this; omega
                       subst hreq
                       have h := hC_bdry r_idx 0; rw [hr0, hUdim, hbotF] at h; rw [h]
                       have heq4 : ∑ l : ι, (2 - Module.finrank K ↥(U ⊓ Submodule.comap (Matrix.toLin' (M l)) ⊥)) =
                           ∑ l : ι, Module.finrank K (Submodule.map (Matrix.toLin' (M l)) U) :=
                         Finset.sum_congr rfl fun l _ => by
                           rw [← hUdim, hslice_rk U ⊥ l, sup_bot_eq, finrank_bot, Nat.sub_zero]
                       have hF0 : hnF.sub 0 = ⊥ := hnF.bot_eq
                       rw [hF0]
                       have h4' : (4 : ℝ) ≤ ∑ l : ι, ((2 - Module.finrank K ↥(U ⊓ Submodule.comap (Matrix.toLin' (M l)) ⊥) : ℕ) : ℝ) := by
                         rw [← Nat.cast_sum, heq4]; exact_mod_cast hU4
                       linarith)
      (fun hne => by dsimp only; obtain ⟨s_idx, hs⟩ := hjumpF 0 (by omega) hne
                     have h := hC_bdry ⟨hnE.p, Nat.lt_succ_self hnE.p⟩ s_idx; rw [htopE, hs] at h; rw [h]
                     have hc := (hcum_strict (hnE.sub ⟨hnE.p, Nat.lt_succ_self hnE.p⟩) (hnF.sub s_idx)).2.1 ⟨htopE, by omega, by omega⟩
                     rw [htopE, hs] at hc; exact_mod_cast hc)
      (fun hne => by dsimp only; obtain ⟨s_idx, hs⟩ := hjumpF 1 (by omega) hne
                     have h := hC_bdry ⟨hnE.p, Nat.lt_succ_self hnE.p⟩ s_idx; rw [htopE, hs] at h; rw [h]
                     have hc := (hcum_strict (hnE.sub ⟨hnE.p, Nat.lt_succ_self hnE.p⟩) (hnF.sub s_idx)).2.1 ⟨htopE, by omega, by omega⟩
                     rw [htopE, hs] at hc; exact_mod_cast hc)
      (fun ha hb => by dsimp only; obtain ⟨r_idx, hr⟩ := hjumpE 0 (by omega) ha; obtain ⟨s_idx, hs⟩ := hjumpF 0 (by omega) hb
                       have h := hC_bdry r_idx s_idx; rw [hr, hs] at h; rw [h]
                       have hc := (hcum_strict (hnE.sub r_idx) (hnF.sub s_idx)).1 ⟨by omega, by omega⟩
                       rw [hr, hs] at hc; exact_mod_cast hc)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp [f_act]; split_ifs <;> positivity)
      (fun ha hb => by dsimp only; obtain ⟨r_idx, hr⟩ := hjumpE 1 (by omega) ha; obtain ⟨s_idx, hs⟩ := hjumpF 0 (by omega) hb
                       have h := hC_bdry r_idx s_idx; rw [hr, hs] at h; rw [h]
                       have hc := (hcum_strict (hnE.sub r_idx) (hnF.sub s_idx)).1 ⟨by omega, by omega⟩
                       rw [hr, hs] at hc; exact_mod_cast hc)
      (fun ha hb => by dsimp only; obtain ⟨r_idx, hr⟩ := hjumpE 1 (by omega) ha; obtain ⟨s_idx, hs⟩ := hjumpF 1 (by omega) hb
                       have h := hC_bdry r_idx s_idx; rw [hr, hs] at h; rw [h]
                       have hc := (hcum_strict (hnE.sub r_idx) (hnF.sub s_idx)).1 ⟨by omega, by omega⟩
                       rw [hr, hs] at hc; exact_mod_cast hc)
    have hsimp : p * (u * v + w * y + u * v * y + v * w * y + 2 + 1 * (v - 1)) =
        p * (u * v + w * y + u * v * y + v * w * y + 1 + v) := by ring
    linarith
  · -- **Subcase B**: `a 1 > a 2` (so `U := hnE.sub rU` is an actual 2D HN plane) AND `∑ l, rk(M_l|_U) = 3`!
    push Not at hsubA
    obtain ⟨ha12_ne, hU_lt4⟩ := hsubA
    obtain ⟨rU, hrU_dim⟩ := hjumpE 1 (by omega) ha12_ne
    let U := hnE.sub rU
    have hUdim : Module.finrank K U = 2 := hrU_dim
    have hU_rk_ge3 : 3 ≤ ∑ l : ι, Module.finrank K (Submodule.map (Matrix.toLin' (M l)) U) := by
      have hU_bot : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hUdim; omega
      have hU_top : U ≠ ⊤ := fun h => by rw [h, finrank_top, Module.finrank_fin_fun] at hUdim; omega
      have hstr := hstrict.2 U hU_bot hU_top
      have hle := finrank_imageSpan_le_sum M U
      omega
    have hU_rk_eq3 : ∑ l : ι, Module.finrank K (Submodule.map (Matrix.toLin' (M l)) U) = 3 := by
      have hlt := hU_lt4 U ⟨rU, rfl⟩ hUdim; omega
    -- Every slice `M l` has `finrank (map (M l) U) ≤ 1` (by deletion injectivity on `U`)!
    have hU_rk_le1 : ∀ l : ι, Module.finrank K (Submodule.map (Matrix.toLin' (M l)) U) ≤ 1 := fun l => by
      have hdel_ker : (⨅ j ∈ Finset.univ.erase l, LinearMap.ker ((Matrix.toLin' (M j)).comp U.subtype)) = ⊥ := by
        rw [eq_bot_iff]; rintro ⟨z, hzU⟩ hz
        rw [Submodule.mem_bot]; apply Subtype.ext
        refine (strictlyFull_deletion_ker_eq_bot (by omega : 2 ≤ 3) hstrict l).1 z fun j hj => ?_
        have hmem := (Submodule.mem_iInf _).mp hz j
        have hmem2 := (Submodule.mem_iInf _).mp hmem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        exact hmem2
      -- Rank-nullity on `Φ : U → Π j ≠ l, map (M j) U` gives `2 ≤ ∑_{j ≠ l} finrank (map (M j) U)`!
      let Φ : U →ₗ[K] ((j : {j : ι // j ≠ l}) → Submodule.map (Matrix.toLin' (M j.1)) U) :=
        LinearMap.pi fun j =>
          { toFun := fun z => ⟨M j.1 *ᵥ z.1, ⟨z.1, z.2, rfl⟩⟩
            map_add' := fun a b => Subtype.ext (Matrix.mulVec_add (M j.1) a.1 b.1)
            map_smul' := fun c a => Subtype.ext (by simpa using Matrix.mulVec_smul (M j.1) c a.1) }
      have hΦ_inj : Function.Injective Φ := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro z hz
        have hmem : z ∈ ⨅ j ∈ Finset.univ.erase l, LinearMap.ker ((Matrix.toLin' (M j)).comp U.subtype) := by
          rw [Submodule.mem_iInf]; intro j; rw [Submodule.mem_iInf]; intro hj
          have h0 := congrFun hz ⟨j, Finset.ne_of_mem_erase hj⟩
          exact congrArg Subtype.val h0
        rwa [hdel_ker] at hmem
      have hle_sum : Module.finrank K U ≤ ∑ j ∈ Finset.univ.erase l, Module.finrank K (Submodule.map (Matrix.toLin' (M j)) U) := by
        have h1 := LinearMap.finrank_le_finrank_of_injective hΦ_inj
        rw [Module.finrank_pi_fintype] at h1
        have h2 : ∑ j : {j : ι // j ≠ l}, Module.finrank K (Submodule.map (Matrix.toLin' (M j.1)) U) =
            ∑ j ∈ Finset.univ.erase l, Module.finrank K (Submodule.map (Matrix.toLin' (M j)) U) :=
          (Finset.sum_subtype (Finset.univ.erase l) (fun x => by simp)
            (fun j => Module.finrank K (Submodule.map (Matrix.toLin' (M j)) U))).symm
        rwa [h2] at h1
      have hadd := Finset.add_sum_erase Finset.univ (fun j => Module.finrank K (Submodule.map (Matrix.toLin' (M j)) U)) (Finset.mem_univ l)
      omega
    -- Exactly 3 active slices `actSet` have `finrank (map (M l) U) = 1`; all others vanish on `U`!
    let actSet : Finset ι := Finset.univ.filter fun l => Module.finrank K (Submodule.map (Matrix.toLin' (M l)) U) = 1
    have hact_card : actSet.card = 3 := by
      have h1 : ∑ l : ι, Module.finrank K (Submodule.map (Matrix.toLin' (M l)) U) = actSet.card := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => Module.finrank K (Submodule.map (Matrix.toLin' (M l)) U) = 1)]
        have h0 : ∑ l ∈ Finset.univ.filter (fun l => Module.finrank K (Submodule.map (Matrix.toLin' (M l)) U) ≠ 1),
            Module.finrank K (Submodule.map (Matrix.toLin' (M l)) U) = 0 :=
          Finset.sum_eq_zero fun l hl => by have := hU_rk_le1 l; have := (Finset.mem_filter.mp hl).2; omega
        rw [h0, add_zero, Finset.sum_congr rfl (fun l hl => (Finset.mem_filter.mp hl).2), Finset.sum_const, smul_eq_mul, mul_one]
      omega
    let eAct : Fin 3 ≃ actSet := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hact_card])).symm
    let actIdx : Fin 3 → ι := fun k => (eAct k).1
    have hactIdx_inj : Function.Injective actIdx := fun k1 k2 h => eAct.injective (Subtype.ext h)
    -- The 3 kernels `K_k := U ⊓ ker (M (actIdx k))` are 1-dimensional and pairwise distinct!
    let Ksub : Fin 3 → Submodule K (Fin 3 → K) := fun k => U ⊓ LinearMap.ker (Matrix.toLin' (M (actIdx k)))
    have hKsub_dim : ∀ k : Fin 3, Module.finrank K (Ksub k) = 1 := fun k => by
      have h1 := hslice_rk U ⊥ (actIdx k)
      rw [sup_bot_eq, finrank_bot, Nat.sub_zero] at h1
      have h2 : Module.finrank K (Submodule.map (Matrix.toLin' (M (actIdx k))) U) = 1 := (Finset.mem_filter.mp (eAct k).2).2
      have h3 : Submodule.comap (Matrix.toLin' (M (actIdx k))) ⊥ = LinearMap.ker (Matrix.toLin' (M (actIdx k))) := rfl
      have hle : Module.finrank K (Ksub k) ≤ 2 := hUdim ▸ Submodule.finrank_mono (inf_le_left : Ksub k ≤ U)
      dsimp only [Ksub] at hle ⊢
      rw [h3, hUdim, h2] at h1; omega
    have hKsub_disj : ∀ k1 k2 : Fin 3, k1 ≠ k2 → Ksub k1 ⊓ Ksub k2 = ⊥ := fun k1 k2 hne => by
      rw [eq_bot_iff]; intro z ⟨⟨hzU, hz1⟩, ⟨_, hz2⟩⟩
      rw [Submodule.mem_bot]
      -- Find the third index `k3 : Fin 3` (`k3 ≠ k1, k3 ≠ k2`), and delete `actIdx k3`!
      have hex3 : ∃ k3 : Fin 3, k3 ≠ k1 ∧ k3 ≠ k2 := by
        have h : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
        exact h k1 k2 hne
      obtain ⟨k3, hk31, hk32⟩ := hex3
      refine (strictlyFull_deletion_ker_eq_bot (by omega : 2 ≤ 3) hstrict (actIdx k3)).1 z fun j hj => ?_
      by_cases hj_act : j ∈ actSet
      · obtain ⟨k, hk⟩ := eAct.surjective ⟨j, hj_act⟩
        have hjk : j = actIdx k := (congrArg Subtype.val hk).symm
        rw [hjk] at hj ⊢
        have hkk3 : k ≠ k3 := fun h => hj (congrArg actIdx h)
        have hcases : k = k1 ∨ k = k2 := by
          have h3 : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ c → d = a ∨ d = b := by decide
          exact h3 k1 k2 k3 k hne hk31 hk32 hkk3
        rcases hcases with rfl | rfl
        · exact hz1
        · exact hz2
      · have hrk0 : Module.finrank K (Submodule.map (Matrix.toLin' (M j)) U) = 0 := by
          have := hU_rk_le1 j
          have hne1 : Module.finrank K (Submodule.map (Matrix.toLin' (M j)) U) ≠ 1 :=
            fun h => hj_act (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          omega
        have hbot : Submodule.map (Matrix.toLin' (M j)) U = ⊥ := Submodule.finrank_eq_zero.mp hrk0
        have hmem : Matrix.toLin' (M j) z ∈ Submodule.map (Matrix.toLin' (M j)) U := ⟨z, hzU, rfl⟩
        rwa [hbot, Submodule.mem_bot] at hmem
    -- Compute `deg E U = a 0 + a 1`!
    have hdegU : deg P.metricE U = a 0 + a 1 := by
      have htopE : Module.finrank K (hnE.sub ⟨hnE.p, Nat.lt_succ_self hnE.p⟩) = 3 := by
        rw [hnE.top_eq, finrank_top, Module.finrank_fin_fun]
      have hlast : rU.1 + 1 = hnE.p := by
        have hlt : rU < ⟨hnE.p, Nat.lt_succ_self hnE.p⟩ := by
          by_contra hge; push Not at hge
          have heq : rU = ⟨hnE.p, Nat.lt_succ_self hnE.p⟩ := le_antisymm (Fin.le_last rU) hge
          rw [heq] at hrU_dim; omega
        by_contra hne
        have hmid_lt : rU < ⟨rU.1 + 1, by omega⟩ := Nat.lt_succ_self _
        have hmid_lt2 : (⟨rU.1 + 1, by omega⟩ : Fin (hnE.p + 1)) < ⟨hnE.p, Nat.lt_succ_self hnE.p⟩ := by
          change rU.1 + 1 < hnE.p; omega
        have h1 := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono hmid_lt)
        have h2 := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono hmid_lt2)
        omega
      let lastI : Fin hnE.p := ⟨rU.1, by omega⟩
      have hlay2 : layE 2 = lastI := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := Submodule.finrank_mono (hnE.strictMono.monotone (show (layE 2).succ ≤ lastI.castSucc from hlt))
          have h2 := hlayE_hi 2; dsimp [lastI] at h1; omega
        · have hgt' : rU.1 + 1 ≤ (layE 2).1 := hgt; have h2 := (layE 2).2; omega
      have ha2_eq : a 2 = deg P.metricE ⊤ - deg P.metricE U := by
        have hs := hnE.slope_eq lastI; unfold quotSlope at hs
        have hsucc : hnE.sub lastI.succ = ⊤ := by
          have : lastI.succ = ⟨hnE.p, Nat.lt_succ_self hnE.p⟩ := Fin.ext (by dsimp [lastI]; omega)
          rw [this, hnE.top_eq]
        have hcast : hnE.sub lastI.castSucc = U := rfl
        rw [hsucc, hcast, finrank_top, Module.finrank_fin_fun, hrU_dim] at hs
        dsimp only [a]; rw [hlay2, hs]; norm_num
      linarith [hsum_a, hdegE]
    -- Merged-plane 2-step source filtration `E2 : 0 < U < ⊤`!
    let E2 : Fin 3 → Submodule K (Fin 3 → K) := fun r => match r with | 0 => ⊥ | 1 => U | 2 => ⊤
    have hE2_0 : E2 0 = ⊥ := rfl
    have hE2_top : E2 ⟨2, by omega⟩ = ⊤ := rfl
    have hE2_mono : Monotone E2 := fun r1 r2 h12 => by
      fin_cases r1 <;> fin_cases r2 <;> simp [E2] at h12 ⊢
    -- Helper: for any active slice `M (actIdx k)` (`k : Fin 3`), apply `slice_bruhat_linearized_bound` on `(E2, hnF)`!
    -- Assign score `α_k = a 0` if `a 0 ≠ a 1` and `E_1 ≠ Ksub k`, else `a 1` (for the unique pivot in `U`), and `a 2` for pivot outside `U`!
    let αU : Fin 3 → ℝ := fun k =>
      if h01 : a 0 ≠ a 1 then
        if Ksub k = hnE.sub (hjumpE 0 (by omega) h01).choose then a 1 else a 0
      else a 1
    let layU : Fin 3 → Fin 3 := fun k =>
      if h01 : a 0 ≠ a 1 then
        if Ksub k = hnE.sub (hjumpE 0 (by omega) h01).choose then 1 else 0
      else 1
    have hαU_eq : ∀ k, αU k = a (layU k) := fun k => by
      dsimp only [αU, layU]; split_ifs <;> rfl
    have hαU_ge_a1 : ∀ k, a 1 ≤ αU k := fun k => by
      dsimp only [αU]; split_ifs
      · exact le_rfl
      · exact ha_anti (by decide : (0 : Fin 3) ≤ 1)
      · exact le_rfl
    have hαU_gt_a2 : ∀ k, a 2 < αU k := fun k =>
      lt_of_lt_of_le (lt_of_le_of_ne (ha_anti (by decide : (1 : Fin 3) ≤ 2)) (Ne.symm ha12_ne)) (hαU_ge_a1 k)
    -- Excess `c_k - αU k ≥ 0` for each active slice `k : Fin 3`!
    let cU : Fin 3 → ℝ := fun k => deg P.metricE U - deg P.metricE (Ksub k)
    have hcU_ge_αU : ∀ k : Fin 3, αU k ≤ cU k := fun k => by
      dsimp only [αU, cU]
      by_cases h01 : a 0 ≠ a 1
      · rw [dif_pos h01]
        let r1 := (hjumpE 0 (by omega) h01).choose
        have hr1_dim : Module.finrank K (hnE.sub r1) = 1 := (hjumpE 0 (by omega) h01).choose_spec
        have hr1_le : hnE.sub r1 ≤ U := by
          refine hnE.strictMono.monotone ?_
          by_contra hgt; push Not at hgt
          have := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono hgt); omega
        have hdeg_r1 : deg P.metricE (hnE.sub r1) = a 0 := by
          have hr1_eq1 : r1 = ⟨1, by omega⟩ := by
            have h0lt : (0 : Fin (hnE.p + 1)) < r1 := by
              by_contra hle; push Not at hle
              have hr0 : r1 = 0 := le_antisymm hle (Fin.zero_le r1)
              rw [hr0, hnE.bot_eq, finrank_bot] at hr1_dim; omega
            by_contra hne
            have h1lt : (⟨1, by omega⟩ : Fin (hnE.p + 1)) < r1 := lt_of_le_of_ne (Nat.succ_le_of_lt h0lt) (Ne.symm hne)
            have h1 := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (show (0 : Fin (hnE.p + 1)) < ⟨1, by omega⟩ from Nat.zero_lt_one))
            have h2 := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono h1lt)
            rw [hnE.bot_eq, finrank_bot] at h1; omega
          let i0 : Fin hnE.p := ⟨0, by have := r1.2; omega⟩
          have hlay0 : layE 0 = i0 := by
            by_contra hne
            have hgt : i0 < layE 0 := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hne)
            have h1 := Submodule.finrank_mono (hnE.strictMono.monotone (show i0.succ ≤ (layE 0).castSucc from hgt))
            have h2 := hlayE_lo 0
            have h3 : i0.succ = r1 := by rw [hr1_eq1]; rfl
            rw [h3, hr1_dim] at h1; omega
          have hs := hnE.slope_eq i0; unfold quotSlope at hs
          have hsucc : hnE.sub i0.succ = hnE.sub r1 := by congr 1; rw [hr1_eq1]; rfl
          have hcast : hnE.sub i0.castSucc = ⊥ := hnE.bot_eq
          rw [hsucc, hcast, hr1_dim, finrank_bot, deg_bot, sub_zero, Nat.cast_one, Nat.cast_zero, sub_zero, div_one] at hs
          dsimp only [a]; rw [hlay0, hs]
        split_ifs with heq
        · rw [heq, hdegU, hdeg_r1]; linarith
        · have hdisj : Ksub k ⊓ hnE.sub r1 = ⊥ := by
            by_contra hne_bot
            have hpos : 0 < Module.finrank K ↥(Ksub k ⊓ hnE.sub r1) := by
              by_contra h0; exact hne_bot (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega)))
            have hK := hKsub_dim k
            have hle1 := Submodule.finrank_mono (inf_le_left : Ksub k ⊓ hnE.sub r1 ≤ Ksub k)
            have hle2 := Submodule.finrank_mono (inf_le_right : Ksub k ⊓ hnE.sub r1 ≤ hnE.sub r1)
            have heq1 : Ksub k ⊓ hnE.sub r1 = Ksub k := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
            have heq2 : Ksub k ⊓ hnE.sub r1 = hnE.sub r1 := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
            exact heq (heq1.symm.trans heq2)
          have hsubm := deg_add_deg_le_plane P.metricE U hUdim (Ksub k) (hnE.sub r1) inf_le_left hr1_le (hKsub_dim k) hr1_dim hdisj
          linarith
      · rw [dif_neg h01]; push Not at h01
        -- `a 0 = a 1`, so `U` is a single semistable HN layer (`hnE.sub 0 = ⊥`, `hnE.sub 1 = U`, slope `a 1`)!
        have hrU_eq1 : rU = ⟨1, by omega⟩ := by
          have h0lt : (0 : Fin (hnE.p + 1)) < rU := by
            by_contra hle; push Not at hle
            have hr0 : rU = 0 := le_antisymm hle (Fin.zero_le rU)
            rw [hr0, hnE.bot_eq, finrank_bot] at hrU_dim; omega
          by_contra hne
          have h1lt : (⟨1, by omega⟩ : Fin (hnE.p + 1)) < rU := lt_of_le_of_ne (Nat.succ_le_of_lt h0lt) (Ne.symm hne)
          have h1 := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (show (0 : Fin (hnE.p + 1)) < ⟨1, by omega⟩ from Nat.zero_lt_one))
          have h2 := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono h1lt)
          rw [hnE.bot_eq, finrank_bot] at h1
          -- Then `hnE.sub 1` has `finrank = 1`, forcing `layE 0 = 0 < 1 = layE 1`, hence `a 0 > a 1`, contradicting `h01`!
          have hdim1 : Module.finrank K (hnE.sub ⟨1, by omega⟩) = 1 := by omega
          have hl0 : layE 0 = ⟨0, by omega⟩ := by
            by_contra hne0; have hgt : (⟨0, by omega⟩ : Fin hnE.p) < layE 0 := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hne0)
            have := Submodule.finrank_mono (hnE.strictMono.monotone (show (⟨1, by omega⟩ : Fin (hnE.p + 1)) ≤ (layE 0).castSucc from hgt))
            have := hlayE_lo 0; omega
          have hl1 : (⟨0, by omega⟩ : Fin hnE.p) < layE 1 := by
            by_contra hle1; push Not at hle1
            have h0' : layE 1 = ⟨0, by omega⟩ := le_antisymm hle1 (Fin.zero_le _)
            have := hlayE_hi 1; rw [h0'] at this
            change 1 < Module.finrank K (hnE.sub ⟨1, by omega⟩) at this; omega
          have hlt_a := hnE.slope_antitone (layE 0) (layE 1) (hl0.symm ▸ hl1)
          exact absurd h01 (ne_of_gt hlt_a)
        let i0 : Fin hnE.p := ⟨0, by have := rU.2; omega⟩
        have hlay1 : layE 1 = i0 := by
          by_contra hne; have hgt : i0 < layE 1 := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hne)
          have hmono := Submodule.finrank_mono (hnE.strictMono.monotone (show i0.succ ≤ (layE 1).castSucc from hgt))
          have h1 : i0.succ = rU := by rw [hrU_eq1]; rfl
          have hlo := hlayE_lo 1; rw [h1, hrU_dim] at hmono; omega
        have hsemi := hnE.layer_semistable i0 (Ksub k) (by change hnE.sub 0 ≤ Ksub k; rw [hnE.bot_eq]; exact bot_le)
          (by have h1 : i0.succ = rU := by rw [hrU_eq1]; rfl
              rw [h1]; exact inf_le_left)
        have h1 : i0.succ = rU := by rw [hrU_eq1]; rfl
        rw [h1, hrU_dim, hKsub_dim k] at hsemi
        have hs_eq : hnE.slope_val i0 = a 1 := by dsimp only [a]; rw [hlay1]
        rw [hs_eq] at hsemi; push_cast at hsemi; linarith
    -- Prove the 3-line total excess lower bound:
    -- `max 0 ((3/4) * log (4/3) - (1/4) * log u) ≤ ∑ k : Fin 3, (cU k - αU k)`!
    have hexcess_sum : max 0 ((3 / 4 : ℝ) * Real.log (4 / 3) - (1 / 4 : ℝ) * Real.log u) ≤
        ∑ k : Fin 3, (cU k - αU k) := by
      have hnonneg : 0 ≤ ∑ k : Fin 3, (cU k - αU k) :=
        Finset.sum_nonneg fun k _ => sub_nonneg.mpr (hcU_ge_αU k)
      refine max_le hnonneg ?_
      have h3line := three_line_adelic_ineq P.metricE U hrU_dim Ksub (fun _ => inf_le_left) hKsub_dim hKsub_disj
      have hlog_u : (1 / 4 : ℝ) * Real.log u = (1 / 2 : ℝ) * (a 0 - a 1) := by dsimp only [u]; rw [Real.log_exp]; ring
      rw [hlog_u]
      by_cases h01 : a 0 = a 1
      · have hα_all : ∀ k, αU k = a 1 := fun k => by dsimp only [αU]; rw [dif_neg (not_not.mpr h01)]
        rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => hα_all k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; change _ ≤ (∑ k : Fin 3, (deg P.metricE U - deg P.metricE (Ksub k))) - 3 * a 1
        linarith [h3line, hdegU, h01]
      · let r1 := (hjumpE 0 (by omega) h01).choose
        have hr1_dim : Module.finrank K (hnE.sub r1) = 1 := (hjumpE 0 (by omega) h01).choose_spec
        have hr1_le : hnE.sub r1 ≤ U := by
          refine hnE.strictMono.monotone ?_
          by_contra hgt; push Not at hgt; have := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono hgt); omega
        have hdeg_r1 : deg P.metricE (hnE.sub r1) = a 0 := by
          have hr1_eq1 : r1 = ⟨1, by omega⟩ := by
            have h0lt : (0 : Fin (hnE.p + 1)) < r1 := by
              by_contra hle; push Not at hle
              have hr0 : r1 = 0 := le_antisymm hle (Fin.zero_le r1)
              rw [hr0, hnE.bot_eq, finrank_bot] at hr1_dim; omega
            by_contra hne
            have h1lt : (⟨1, by omega⟩ : Fin (hnE.p + 1)) < r1 := lt_of_le_of_ne (Nat.succ_le_of_lt h0lt) (Ne.symm hne)
            have h1 := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (show (0 : Fin (hnE.p + 1)) < ⟨1, by omega⟩ from Nat.zero_lt_one))
            have h2 := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono h1lt)
            rw [hnE.bot_eq, finrank_bot] at h1; omega
          let i0 : Fin hnE.p := ⟨0, by have := r1.2; omega⟩
          have hlay0 : layE 0 = i0 := by
            by_contra hne; have hgt : i0 < layE 0 := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hne)
            have h1 := Submodule.finrank_mono (hnE.strictMono.monotone (show i0.succ ≤ (layE 0).castSucc from hgt))
            have h3 : i0.succ = r1 := by rw [hr1_eq1]; rfl
            have := hlayE_lo 0; rw [h3, hr1_dim] at h1; omega
          have hs := hnE.slope_eq i0; unfold quotSlope at hs
          have hsucc : hnE.sub i0.succ = hnE.sub r1 := by congr 1; rw [hr1_eq1]; rfl
          have hcast : hnE.sub i0.castSucc = ⊥ := hnE.bot_eq
          rw [hsucc, hcast, hr1_dim, finrank_bot, deg_bot, sub_zero, Nat.cast_one, Nat.cast_zero, sub_zero, div_one] at hs
          dsimp only [a]; rw [hlay0, hs]
        by_cases hex_hit : ∃ k0 : Fin 3, Ksub k0 = hnE.sub r1
        · obtain ⟨k0, hk0⟩ := hex_hit
          have hsum_α : ∑ k : Fin 3, αU k = 2 * a 0 + a 1 := by
            have hval : ∀ k : Fin 3, αU k = if k = k0 then a 1 else a 0 := fun k => by
              dsimp only [αU]; rw [dif_pos h01]
              by_cases hk : k = k0
              · subst hk; rw [if_pos hk0, if_pos rfl]
              · rw [if_neg, if_neg hk]; intro heq
                have hbot := hKsub_disj k k0 hk
                rw [heq, hk0, inf_idem] at hbot
                rw [hbot, finrank_bot] at hr1_dim; omega
            rw [Finset.sum_congr rfl fun k _ => hval k, Fin.sum_univ_three]
            fin_cases k0 <;> simp <;> ring
          rw [Finset.sum_sub_distrib, hsum_α]
          change _ ≤ (∑ k : Fin 3, (deg P.metricE U - deg P.metricE (Ksub k))) - (2 * a 0 + a 1)
          linarith [h3line, hdegU]
        · push Not at hex_hit
          -- All 3 `Ksub k` are distinct from `hnE.sub r1`: apply `three_line_adelic_ineq` to the 3 triples `(E_1, K_i, K_j)`!
          have hdisj_r1 : ∀ k : Fin 3, Ksub k ⊓ hnE.sub r1 = ⊥ := fun k => by
            by_contra hne_bot
            have hpos : 0 < Module.finrank K ↥(Ksub k ⊓ hnE.sub r1) := by
              by_contra h0; exact hne_bot (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega)))
            have hK := hKsub_dim k
            have hle1 := Submodule.finrank_mono (inf_le_left : Ksub k ⊓ hnE.sub r1 ≤ Ksub k)
            have hle2 := Submodule.finrank_mono (inf_le_right : Ksub k ⊓ hnE.sub r1 ≤ hnE.sub r1)
            have heq1 : Ksub k ⊓ hnE.sub r1 = Ksub k := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
            have heq2 : Ksub k ⊓ hnE.sub r1 = hnE.sub r1 := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
            exact hex_hit k (heq1.symm.trans heq2)
          have htrip : ∀ k1 k2 : Fin 3, k1 ≠ k2 →
              (3 / 2 : ℝ) * deg P.metricE U + (3 / 4 : ℝ) * Real.log (4 / 3) ≤
                (deg P.metricE U - deg P.metricE (hnE.sub r1)) + cU k1 + cU k2 := fun k1 k2 hne => by
            let L3 : Fin 3 → Submodule K (Fin 3 → K) := fun t => match t with | 0 => hnE.sub r1 | 1 => Ksub k1 | 2 => Ksub k2
            have h := three_line_adelic_ineq P.metricE U hrU_dim L3
              (fun t => by fin_cases t; exact hr1_le; exact inf_le_left; exact inf_le_left)
              (fun t => by fin_cases t <;> simp [L3, hr1_dim, hKsub_dim])
              (fun t1 t2 ht => by
                fin_cases t1 <;> fin_cases t2 <;> simp [L3] at ht ⊢
                · rw [inf_comm]; exact hdisj_r1 k1
                · rw [inf_comm]; exact hdisj_r1 k2
                · exact hdisj_r1 k1
                · exact hKsub_disj k1 k2 hne
                · exact hdisj_r1 k2
                · exact hKsub_disj k2 k1 hne.symm)
            simp only [Fin.sum_univ_three, L3] at h
            dsimp only [cU]; linarith
          have ht01 := htrip 0 1 (by decide); have ht02 := htrip 0 2 (by decide); have ht12 := htrip 1 2 (by decide)
          have hsum_α : ∑ k : Fin 3, αU k = 3 * a 0 := by
            have hval : ∀ k, αU k = a 0 := fun k => by dsimp only [αU]; rw [dif_pos h01, if_neg (hex_hit k)]
            rw [Finset.sum_congr rfl fun k _ => hval k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; rfl
          rw [Finset.sum_sub_distrib, hsum_α, Fin.sum_univ_three]
          -- `2 * (cU 0 + cU 1 + cU 2 - 3 * a 0) ≥ 3 * ((3/4) log(4/3) - (1/2) (a 0 - a 1))`!
          have h2ge : 3 * ((3 / 4 : ℝ) * Real.log (4 / 3) - (1 / 2 : ℝ) * (a 0 - a 1)) ≤
              2 * ((cU 0 + cU 1 + cU 2) - 3 * a 0) := by linarith [ht01, ht02, ht12, hdegU, hdeg_r1]
          have hpos_rhs : 0 ≤ (cU 0 + cU 1 + cU 2) - 3 * a 0 := by
            rw [← hsum_α, ← Fin.sum_univ_three, ← Finset.sum_sub_distrib]; exact hnonneg
          linarith
    -- Now produce the per-slice arrays `g_sl l : Fin 3 → Fin 3 → ℕ` (with `posF` indexing target layers)
    -- and energy bounds: active slice `k` gets extra `2 * p * v * (cU k - αU k)`!
    have hact_bd : ∀ k : Fin 3, ∃ g : Fin 3 → Fin hnF.p → ℕ,
        (∀ (r : Fin 4) (s : Fin (hnF.p + 1)),
          let Esub : Submodule K (Fin 3 → K) :=
            if r.1 = 0 then ⊥
            else if r.1 = 1 then (if h01 : a 0 ≠ a 1 then hnE.sub (hjumpE 0 (by omega) h01).choose else ⊥)
            else if r.1 = 2 then U else ⊤
          (r.1 = 0 ∨ (r.1 = 1 ∧ a 0 ≠ a 1) ∨ r.1 = 2 ∨ r.1 = 3) →
          ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.1 < r.1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), g i j =
          Module.finrank K Esub -
            Module.finrank K ↥(Esub ⊓ Submodule.comap (Matrix.toLin' (M (actIdx k))) (hnF.sub s))) ∧
        (∑ i : Fin 3, ∑ j : Fin hnF.p, (g i j : ℝ) * Real.exp (2 * (a i - hnF.slope_val j))) +
          2 * p * v * (cU k - αU k) ≤
        ∑ v_inf : InfinitePlace K, infWeight v_inf * frobNormSq (P.archOp v_inf (M (actIdx k))) := by
      intro k
      let A := M (actIdx k)
      obtain ⟨Q_src, Q_tgt, isrc, jtgt0, jtgt, itgt, rk, cEmb, dEmb, hQsrc, hQtgt,
        hisrc_mono, hjtgt_mono, hjtgt0_mono, hitgt_mono,
        hE_src, hF_tgt, hrect_src, hpiv_match, hcEmb_iff, hdEmb_iff, hP⟩ :=
        exists_generalized_bruhat_bases A E2 hE2_0 hE2_top hE2_mono
          hnF.sub hnF.bot_eq hnF.top_eq hnF.strictMono.monotone
      -- Count pivots in `isrc = 0` (`U`): there is EXACTLY ONE pivot `hU` with `isrc (cEmb hU) = 0`,
      -- and its column is `cEmb hU = 1` (since `dim Ksub k = 1` comes first at col 0, and `dim U = 2`)!
      have hcard_U : (Finset.univ.filter fun c : Fin 3 => (isrc c).1 < 1).card = 2 := by
        have hlin : LinearIndependent K (fun c : Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1) => fun r => Q_src r c.1) := by
          rw [Fintype.linearIndependent_iff]; intro coef h0 c
          let z : Fin 3 → K := fun j => if hj : j ∈ Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1) then coef ⟨j, hj⟩ else 0
          have hQz : Q_src *ᵥ z = 0 := by
            ext r; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
            have h1 : ∑ j : Fin 3, Q_src r j * z j = ∑ j ∈ Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1), Q_src r j * z j :=
              (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by dsimp only [z]; rw [dif_neg hj, mul_zero]).symm
            rw [h1, ← Finset.sum_coe_sort]
            have hterm : ∀ x : {c // c ∈ Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1)},
                Q_src r x.1 * z x.1 = coef x * Q_src r x.1 := fun x => by dsimp only [z]; rw [dif_pos x.2, mul_comm]
            rw [Finset.sum_congr rfl fun x _ => hterm x]
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun h0 r
          have hz0 : z = 0 := by have := congrArg (Q_src⁻¹ *ᵥ ·) hQz; simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q_src hQsrc] using this
          have hc := congrFun hz0 c.1; dsimp only [z, Pi.zero_apply] at hc; rwa [dif_pos c.2] at hc
        have hE1 := hE_src 1
        have hsp : U = Submodule.span K (Set.range (fun c : Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1) => fun r => Q_src r c.1)) := by
          change E2 1 = _; rw [hE1]; congr 1; ext z; simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩, fun ⟨c, hc, h⟩ => ⟨c, hc, h.symm⟩⟩
        rw [hsp, finrank_span_eq_card hlin, Fintype.card_coe] at hUdim; exact hUdim
      have hisrc0 : isrc 0 = 0 ∧ isrc 1 = 0 ∧ isrc 2 = 1 := by
        have h1 : (Finset.univ.filter fun c : Fin 3 => (isrc c).1 < 1) = {0, 1} := by
          have hdown : ∀ c1 c2 : Fin 3, (isrc c2).1 < 1 → c1 ≤ c2 → (isrc c1).1 < 1 := fun c1 c2 h2 h12 =>
            lt_of_le_of_lt (hisrc_mono h12) h2
          by_cases h2 : (isrc 2).1 < 1
          · have hall : Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1) = Finset.univ := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact hdown c 2 h2 (by fin_cases c <;> decide)
            rw [hall, Finset.card_univ, Fintype.card_fin] at hcard_U; omega
          · have hsub : Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1) ⊆ ({0, 1} : Finset (Fin 3)) := fun c hc => by
              have hne2 : c ≠ 2 := fun h => h2 (h ▸ (Finset.mem_filter.mp hc).2)
              have h3 : ∀ x : Fin 3, x ≠ 2 → x ∈ ({0, 1} : Finset (Fin 3)) := by decide
              exact h3 c hne2
            exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_U]; decide)
        have h0' : (isrc 0).1 < 1 := (Finset.mem_filter.mp (show (0 : Fin 3) ∈ Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1) by rw [h1]; decide)).2
        have h1' : (isrc 1).1 < 1 := (Finset.mem_filter.mp (show (1 : Fin 3) ∈ Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1) by rw [h1]; decide)).2
        have h2' : ¬ (isrc 2).1 < 1 := fun h => by
          have hm : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ 2, h⟩
          simp at hm
        exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by have := (isrc 2).2; omega)⟩
      -- Also `dim (U ∩ ker A) = 1`, so `jtgt0 0 = 0` and `0 < jtgt0 1`!
      have hcard_K : (Finset.univ.filter fun c : Fin 3 => (isrc c).1 < 1 ∧ (jtgt0 c).1 < 1).card = 1 := by
        have hlin : LinearIndependent K (fun c : Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1 ∧ (jtgt0 c).1 < 1) => fun r => Q_src r c.1) := by
          rw [Fintype.linearIndependent_iff]; intro coef h0 c
          let z : Fin 3 → K := fun j => if hj : j ∈ Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1 ∧ (jtgt0 c).1 < 1) then coef ⟨j, hj⟩ else 0
          have hQz : Q_src *ᵥ z = 0 := by
            ext r; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
            have h1 : ∑ j : Fin 3, Q_src r j * z j = ∑ j ∈ Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1 ∧ (jtgt0 c).1 < 1), Q_src r j * z j :=
              (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by dsimp only [z]; rw [dif_neg hj, mul_zero]).symm
            rw [h1, ← Finset.sum_coe_sort]
            have hterm : ∀ x : {c // c ∈ Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1 ∧ (jtgt0 c).1 < 1)},
                Q_src r x.1 * z x.1 = coef x * Q_src r x.1 := fun x => by dsimp only [z]; rw [dif_pos x.2, mul_comm]
            rw [Finset.sum_congr rfl fun x _ => hterm x]
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun h0 r
          have hz0 : z = 0 := by have := congrArg (Q_src⁻¹ *ᵥ ·) hQz; simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q_src hQsrc] using this
          have hc := congrFun hz0 c.1; dsimp only [z, Pi.zero_apply] at hc; rwa [dif_pos c.2] at hc
        have hr := hrect_src 1 0
        have hKeq : E2 1 ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub 0) = Ksub k := by
          rw [hnF.bot_eq]; rfl
        rw [hKeq] at hr
        have hsp : Ksub k = Submodule.span K (Set.range (fun c : Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1 ∧ (jtgt0 c).1 < 1) => fun r => Q_src r c.1)) := by
          rw [hr]; congr 1; ext z; simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨c, h1, h2, h⟩ => ⟨c, ⟨h1, h2⟩, h.symm⟩, fun ⟨c, ⟨h1, h2⟩, h⟩ => ⟨c, h1, h2, h.symm⟩⟩
        have hdim := hKsub_dim k
        rw [hsp, finrank_span_eq_card hlin, Fintype.card_coe] at hdim; exact hdim
      have hjtgt0_01 : (jtgt0 0).1 = 0 ∧ 0 < (jtgt0 1).1 := by
        have h01_le := hjtgt0_mono 0 1 (hisrc0.1.trans hisrc0.2.1.symm) (by decide)
        by_cases h1 : (jtgt0 1).1 < 1
        · have h0 : (jtgt0 0).1 < 1 := lt_of_le_of_lt h01_le h1
          have hsub : ({0, 1} : Finset (Fin 3)) ⊆ Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1 ∧ (jtgt0 c).1 < 1) := by
            intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hisrc0.1]; exact ⟨Nat.zero_lt_one, h0⟩⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hisrc0.2.1]; exact ⟨Nat.zero_lt_one, h1⟩⟩
          have := Finset.card_le_card hsub; rw [hcard_K] at this; norm_num at this
        · have h0 : (jtgt0 0).1 < 1 := by
            by_contra h0'; push Not at h0'
            have hle01 : (jtgt0 0).1 ≤ (jtgt0 1).1 := h01_le
            have hemp : Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1 ∧ (jtgt0 c).1 < 1) = ∅ := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              fin_cases c
              · change ¬ ((isrc 0).1 < 1 ∧ (jtgt0 0).1 < 1); omega
              · change ¬ ((isrc 1).1 < 1 ∧ (jtgt0 1).1 < 1); omega
              · change ¬ ((isrc 2).1 < 1 ∧ (jtgt0 2).1 < 1); rw [hisrc0.2.2]; simp
            rw [hemp, Finset.card_empty] at hcard_K; omega
          exact ⟨by omega, by omega⟩
      obtain ⟨hU, hhU⟩ := (hcEmb_iff 1).mpr hjtgt0_01.2
      -- Every pivot `h : Fin rk` has either `cEmb h = 1` (i.e. `h = hU`) or `cEmb h = 2`!
      have hcEmb_cases : ∀ h : Fin rk, h = hU ∨ cEmb h = 2 := fun h => by
        have hpos := (hpiv_match h).1
        have hne0 : cEmb h ≠ 0 := fun h0 => by rw [h0] at hpos; omega
        match h' : cEmb h with
        | ⟨0, _⟩ => exact absurd h' hne0
        | ⟨1, _⟩ => left; exact cEmb.injective (h'.trans hhU.symm)
        | ⟨2, _⟩ => right; rfl
      -- Assign scores `α_piv h := if h = hU then αU k else a 2`, `β_piv h := hnF.slope_val (jtgt (dEmb h))`!
      let α_piv : Fin rk → ℝ := fun h => if h = hU then αU k else a 2
      let β_piv : Fin rk → ℝ := fun h => hnF.slope_val (jtgt (dEmb h))
      have hα_anti : ∀ h1 h2 : Fin rk, cEmb h1 ≤ cEmb h2 → α_piv h2 ≤ α_piv h1 := fun h1 h2 hle => by
        rcases hcEmb_cases h1 with rfl | h12 <;> rcases hcEmb_cases h2 with rfl | h22
        · exact le_rfl
        · dsimp only [α_piv]; rw [if_pos rfl, if_neg (fun h => by rw [h, hhU] at h22; exact absurd h22 (by decide))]
          exact (hαU_gt_a2 k).le
        · rw [h12, hhU] at hle; exact absurd hle (by decide)
        · dsimp only [α_piv]; rw [if_neg (fun h => by rw [h, hhU] at h22; exact absurd h22 (by decide)),
            if_neg (fun h => by rw [h, hhU] at h12; exact absurd h12 (by decide))]
      have hβ_anti : ∀ h1 h2 : Fin rk, dEmb h1 ≤ dEmb h2 → β_piv h2 ≤ β_piv h1 := fun h1 h2 hle => by
        rcases eq_or_lt_of_le (hjtgt_mono hle) with heq | hlt
        · simp [β_piv, heq]
        · exact (hnF.slope_antitone _ _ hlt).le
      have hlin := slice_bruhat_linearized_bound P A (hfin (actIdx k)) Q_src Q_tgt hQsrc hQtgt cEmb dEmb hP α_piv β_piv hα_anti hβ_anti
      dsimp only at hlin
      -- Check prefix subspaces of `Q_src`: `U_E 1 = Ksub k`, `U_E 2 = U`, `U_E 3 = ⊤`!
      let U_E : ∀ m : ℕ, m ≤ 3 → Submodule K (Fin 3 → K) := fun m hm =>
        LinearMap.range (Matrix.toLin' (Q_src.submatrix id (Fin.castLEEmb hm)))
      let U_F : ∀ m : ℕ, m ≤ 3 → Submodule K (Fin 3 → K) := fun m hm =>
        LinearMap.range (Matrix.toLin' (Q_tgt.submatrix id (Fin.castLEEmb hm)))
      have hpref_span : ∀ (Q : Matrix (Fin 3) (Fin 3) K) (m : ℕ) (hm : m ≤ 3),
          LinearMap.range (Matrix.toLin' (Q.submatrix id (Fin.castLEEmb hm))) =
            Submodule.span K {z | ∃ c : Fin 3, c.1 < m ∧ z = fun r => Q r c} := fun Q m hm => by
        apply le_antisymm
        · rintro _ ⟨z, rfl⟩
          have hzeq : Q.submatrix id (Fin.castLEEmb hm) *ᵥ z =
              ∑ j : Fin m, z j • (fun r => Q r ⟨j.1, lt_of_lt_of_le j.2 hm⟩) := by
            ext r; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]; rfl
          rw [Matrix.toLin'_apply, hzeq]
          exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, lt_of_lt_of_le j.2 hm⟩, j.2, rfl⟩)
        · rw [Submodule.span_le]; rintro z ⟨c, hc, rfl⟩
          exact ⟨Pi.single ⟨c.1, hc⟩ 1, by ext r; simp [Matrix.toLin'_apply]⟩
      have hUE1 : U_E 1 (by omega) = Ksub k := by
        have hr := hrect_src 1 0
        have hKeq : E2 1 ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub 0) = Ksub k := by rw [hnF.bot_eq]; rfl
        rw [hKeq] at hr; rw [hr]; dsimp only [U_E]; rw [hpref_span]; congr 1; ext z; simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨c, hc, rfl⟩; have hc0 : c = 0 := Fin.ext (by omega)
          subst hc0; exact ⟨0, by simp [hisrc0.1], by omega, rfl⟩
        · rintro ⟨c, hc1, hc2, rfl⟩
          have hc0 : c = 0 := by
            match c with
            | ⟨0, _⟩ => rfl
            | ⟨1, _⟩ => exfalso; change (jtgt0 1).1 < 0 + 1 at hc2; omega
            | ⟨2, _⟩ => exfalso; change (isrc 2).1 < 1 at hc1; rw [hisrc0.2.2] at hc1; simp at hc1
          subst hc0; exact ⟨0, by omega, rfl⟩
      have hUE2 : U_E 2 (by omega) = U := by
        have h1 := hE_src 1; change U = _ at h1; rw [h1]; dsimp only [U_E]; rw [hpref_span]; congr 1; ext z; simp only [Set.mem_setOf_eq]
        constructor
        · rintro ⟨c, hc, rfl⟩; refine ⟨c, ?_, rfl⟩; fin_cases c <;> simp [hisrc0.1, hisrc0.2.1] at hc ⊢
        · rintro ⟨c, hc, rfl⟩; refine ⟨c, ?_, rfl⟩; fin_cases c <;> simp [hisrc0.1, hisrc0.2.1, hisrc0.2.2] at hc ⊢
      have hUE3 : U_E 3 le_rfl = ⊤ := by
        have h1 := hE_src 2; rw [hE2_top] at h1; rw [h1]; dsimp only [U_E]; rw [hpref_span]; congr 1; ext z; simp only [Set.mem_setOf_eq]
        exact ⟨fun ⟨c, _, h⟩ => ⟨c, (isrc c).2, h⟩, fun ⟨c, _, h⟩ => ⟨c, c.2, h⟩⟩
      -- Evaluate `c_deg h - α_piv h` for `h = hU` (gives `cU k - αU k`) and `cEmb h = 2` (gives `0`)!
      let c_deg : Fin rk → ℝ := fun h =>
        deg P.metricE (U_E ((cEmb h).1 + 1) (Nat.succ_le_of_lt (cEmb h).2)) -
        deg P.metricE (U_E (cEmb h).1 (cEmb h).2.le)
      let d_deg : Fin rk → ℝ := fun h =>
        deg P.metricF (U_F ((dEmb h).1 + 1) (Nat.succ_le_of_lt (dEmb h).2)) -
        deg P.metricF (U_F (dEmb h).1 (dEmb h).2.le)
      have hcdeg_hU : c_deg hU - α_piv hU = cU k - αU k := by
        dsimp only [c_deg, α_piv, cU]
        rw [if_pos rfl]
        have h1 : U_E ((cEmb hU).1 + 1) (Nat.succ_le_of_lt (cEmb hU).2) = U := by
          have : (cEmb hU).1 + 1 = 2 := by rw [hhU]; rfl
          simpa [this] using hUE2
        have h2 : U_E (cEmb hU).1 (cEmb hU).2.le = Ksub k := by
          have : (cEmb hU).1 = 1 := by rw [hhU]; rfl
          simpa [this] using hUE1
        rw [h1, h2]
      have hcdeg_other : ∀ h : Fin rk, h ≠ hU → c_deg h - α_piv h = 0 := fun h hne => by
        have h2 := (hcEmb_cases h).resolve_left hne
        dsimp only [c_deg, α_piv]; rw [if_neg hne]
        have h3 : U_E ((cEmb h).1 + 1) (Nat.succ_le_of_lt (cEmb h).2) = ⊤ := by
          have : (cEmb h).1 + 1 = 3 := by rw [h2]; rfl
          simpa [this] using hUE3
        have h2' : U_E (cEmb h).1 (cEmb h).2.le = U := by
          have : (cEmb h).1 = 2 := by rw [h2]; rfl
          simpa [this] using hUE2
        rw [h3, h2', hdegE, hdegU]; linarith [hsum_a]
      -- Source error term `≥ p * v * (cU k - αU k)`!
      have hsrc_ge : p * v * (cU k - αU k) ≤
          ∑ h : Fin rk, Real.exp (2 * (α_piv h - β_piv h)) * (c_deg h - α_piv h) := by
        rw [Finset.sum_eq_single hU (fun h _ hne => by rw [hcdeg_other h hne, mul_zero]) (fun hm => absurd (Finset.mem_univ _) hm)]
        rw [hcdeg_hU]
        refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (hcU_ge_αU k))
        have hα : a 1 ≤ α_piv hU := by dsimp only [α_piv]; rw [if_pos rfl]; exact hαU_ge_a1 k
        have hβ : β_piv hU ≤ b 0 := by
          dsimp only [β_piv, b]
          have hle : layF 0 ≤ jtgt (dEmb hU) := by
            have h0 : layF 0 = ⟨0, hnF.p_pos (by omega)⟩ := by
              by_contra hne
              have hgt : (⟨0, hnF.p_pos (by omega)⟩ : Fin hnF.p) < layF 0 := lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hne)
              have h1 := Submodule.finrank_mono (hnF.strictMono.monotone (show (⟨1, by have := hnF.p_pos (by omega); omega⟩ : Fin (hnF.p + 1)) ≤ (layF 0).castSucc from hgt))
              have h2 := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (show (0 : Fin (hnF.p + 1)) < ⟨1, by have := hnF.p_pos (by omega); omega⟩ from Nat.zero_lt_one))
              have h3 := hlayF_lo 0; rw [hnF.bot_eq, finrank_bot] at h2; omega
            rw [h0]; exact Fin.zero_le _
          rcases eq_or_lt_of_le hle with heq | hlt
          · rw [heq]
          · exact (hnF.slope_antitone _ _ hlt).le
        have hpv : p * v = Real.exp (2 * (a 1 - b 0)) := by
          dsimp only [p, v]; rw [← Real.exp_add]; congr 1; ring
        rw [hpv]; exact Real.exp_le_exp.mpr (by linarith)
      -- Target error term `≥ 0` by `hnF.layer_semistable` (note `rk ≤ 2` so each target layer has `≤ 2` pivots)!
      have htgt_ge : 0 ≤ ∑ h : Fin rk, Real.exp (2 * (α_piv h - β_piv h)) * (β_piv h - d_deg h) := by
        -- Same fiberwise initial-segment semistability argument as `slice_hn_weighted_frob_bound`!
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun h : Fin rk => jtgt (dEmb h)) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_nonneg fun j _ => ?_
        -- Check `finrank (U_F m hm) = m` and `hnF.sub s = U_F (finrank (hnF.sub s))`!
        have hF_card : ∀ s : Fin (hnF.p + 1), (Finset.univ.filter (fun d : Fin 3 => (jtgt d).1 < s.1)).card =
            Module.finrank K (hnF.sub s) := fun s => by
          have hlin : LinearIndependent K (fun d : Finset.univ.filter (fun d : Fin 3 => (jtgt d).1 < s.1) => fun r => Q_tgt r d.1) := by
            rw [Fintype.linearIndependent_iff]; intro coef h0 d
            let z : Fin 3 → K := fun q => if hq : q ∈ Finset.univ.filter (fun d : Fin 3 => (jtgt d).1 < s.1) then coef ⟨q, hq⟩ else 0
            have hQz : Q_tgt *ᵥ z = 0 := by
              ext r; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
              have h1 : ∑ q : Fin 3, Q_tgt r q * z q = ∑ q ∈ Finset.univ.filter (fun d : Fin 3 => (jtgt d).1 < s.1), Q_tgt r q * z q :=
                (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => by dsimp only [z]; rw [dif_neg hq, mul_zero]).symm
              rw [h1, ← Finset.sum_coe_sort]
              have hterm : ∀ x : {d // d ∈ Finset.univ.filter (fun d : Fin 3 => (jtgt d).1 < s.1)},
                  Q_tgt r x.1 * z x.1 = coef x * Q_tgt r x.1 := fun x => by dsimp only [z]; rw [dif_pos x.2, mul_comm]
              rw [Finset.sum_congr rfl fun x _ => hterm x]
              simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun h0 r
            have hz0 : z = 0 := by have := congrArg (Q_tgt⁻¹ *ᵥ ·) hQz; simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q_tgt hQtgt] using this
            have hd := congrFun hz0 d.1; dsimp only [z, Pi.zero_apply] at hd; rwa [dif_pos d.2] at hd
          have hsp : hnF.sub s = Submodule.span K (Set.range (fun d : Finset.univ.filter (fun d : Fin 3 => (jtgt d).1 < s.1) => fun r => Q_tgt r d.1)) := by
            rw [hF_tgt s]; congr 1; ext z; simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨d, hd, h⟩ => ⟨d, hd, h.symm⟩, fun ⟨d, hd, h⟩ => ⟨d, hd, h.symm⟩⟩
          rw [hsp, finrank_span_eq_card hlin, Fintype.card_coe]
        have hF_iff : ∀ (s : Fin (hnF.p + 1)) (d : Fin 3), (jtgt d).1 < s.1 ↔ d.1 < Module.finrank K (hnF.sub s) := fun s d => by
          rw [← hF_card s]
          let S := Finset.univ.filter (fun x : Fin 3 => (jtgt x).1 < s.1)
          have hdown : ∀ x y : Fin 3, y ∈ S → x ≤ y → x ∈ S := fun x y hy hxy =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_of_le_of_lt (hjtgt_mono hxy) (Finset.mem_filter.mp hy).2⟩
          have hSeq : S = Finset.univ.filter (fun x : Fin 3 => x.1 < S.card) := by
            by_contra hne
            have hnot_sub : ¬ S ⊆ Finset.univ.filter (fun x : Fin 3 => x.1 < S.card) := fun hsub => by
              have hle : (Finset.univ.filter (fun x : Fin 3 => x.1 < S.card)).card ≤ S.card := by
                have hSc : S.card ≤ 3 := by simpa using Finset.card_le_univ S
                have heq : Finset.univ.filter (fun x : Fin 3 => x.1 < S.card) = Finset.image (Fin.castLEEmb hSc) Finset.univ := by
                  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                  exact ⟨fun h => ⟨⟨x.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
                rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hSc).injective, Finset.card_univ, Fintype.card_fin]
              exact hne (Finset.eq_of_subset_of_card_le hsub hle)
            rw [Finset.subset_iff] at hnot_sub; push Not at hnot_sub
            obtain ⟨y0, hyS, hy_ge⟩ := hnot_sub
            have hy_ge' : S.card ≤ y0.1 := by simpa using hy_ge
            have hsub_le : Finset.univ.filter (fun x : Fin 3 => x.1 ≤ y0.1) ⊆ S := fun x hx => hdown x y0 hyS (Finset.mem_filter.mp hx).2
            have hcard_le := Finset.card_le_card hsub_le
            have hcard_y : (Finset.univ.filter (fun x : Fin 3 => x.1 ≤ y0.1)).card = y0.1 + 1 := by
              fin_cases y0 <;> decide
            omega
          have hmem := Finset.ext_iff.mp hSeq d; simpa [S] using hmem
        have hF_eq_UF : ∀ s : Fin (hnF.p + 1), hnF.sub s =
            U_F (Module.finrank K (hnF.sub s)) (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnF.sub s)) := fun s => by
          conv_lhs => rw [hF_tgt s]
          dsimp only [U_F]; rw [hpref_span]; congr 1; ext z; simp [hF_iff s]
        have hUF_dim : ∀ (m : ℕ) (hm : m ≤ 3), Module.finrank K (U_F m hm) = m := fun m hm => by
          have hinj : Function.Injective (Matrix.toLin' (Q_tgt.submatrix id (Fin.castLEEmb hm))) := by
            intro x1 x2 hxy
            let x1' : Fin 3 → K := fun j => if hj : j.1 < m then x1 ⟨j.1, hj⟩ else 0
            let x2' : Fin 3 → K := fun j => if hj : j.1 < m then x2 ⟨j.1, hj⟩ else 0
            have hEq : Q_tgt *ᵥ x1' = Q_tgt *ᵥ x2' := by
              ext r; simp only [Matrix.mulVec, dotProduct]
              have h1 : ∀ z : Fin m → K, ∑ q : Fin 3, Q_tgt r q * (if hq : q.1 < m then z ⟨q.1, hq⟩ else 0) =
                  ∑ q : Fin m, Q_tgt r ⟨q.1, lt_of_lt_of_le q.2 hm⟩ * z q := fun z => by
                rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin 3 => q.1 < m)]
                have h0 : ∑ q ∈ Finset.univ.filter (fun q : Fin 3 => ¬ q.1 < m), Q_tgt r q * (if hq : q.1 < m then z ⟨q.1, hq⟩ else 0) = 0 :=
                  Finset.sum_eq_zero fun q hq => by simp [(Finset.mem_filter.mp hq).2]
                rw [h0, add_zero]
                refine Finset.sum_bij (fun q hq => (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : Fin m))
                  (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
                  (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
                  (fun q hq => by simp [(Finset.mem_filter.mp hq).2])
              rw [h1 x1, h1 x2]; exact congrFun hxy r
            have hxy' : x1' = x2' := by have := congrArg (Q_tgt⁻¹ *ᵥ ·) hEq; simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q_tgt hQtgt] using this
            ext q; have := congrFun hxy' ⟨q.1, lt_of_lt_of_le q.2 hm⟩; simpa [x1', x2', q.2] using this
          rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
        let k_lo := Module.finrank K (hnF.sub j.castSucc)
        let k_hi := Module.finrank K (hnF.sub j.succ)
        have hk_hi_le : k_hi ≤ 3 := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnF.sub j.succ)
        have hk_lo_lt : k_lo < k_hi := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (Fin.castSucc_lt_succ (i := j)))
        have hinit_ge0 : ∀ (m : ℕ) (hm_lo : k_lo ≤ m) (hm_hi : m ≤ k_hi),
            0 ≤ hnF.slope_val j * ((m : ℝ) - (k_lo : ℝ)) -
              (deg P.metricF (U_F m (hm_hi.trans hk_hi_le)) - deg P.metricF (U_F k_lo (by omega))) := fun m hm_lo hm_hi => by
          rw [← hF_eq_UF j.castSucc]
          have hlo_sub : hnF.sub j.castSucc ≤ U_F m (hm_hi.trans hk_hi_le) := by
            rw [hF_eq_UF j.castSucc]; dsimp only [U_F]; rw [hpref_span, hpref_span]; exact Submodule.span_mono fun _ ⟨d, hd, h⟩ => ⟨d, lt_of_lt_of_le hd hm_lo, h⟩
          have hhi_sub : U_F m (hm_hi.trans hk_hi_le) ≤ hnF.sub j.succ := by
            rw [hF_eq_UF j.succ]; dsimp only [U_F]; rw [hpref_span, hpref_span]; exact Submodule.span_mono fun _ ⟨d, hd, h⟩ => ⟨d, lt_of_lt_of_le hd hm_hi, h⟩
          have hsemi := hnF.layer_semistable j (U_F m (hm_hi.trans hk_hi_le)) hlo_sub hhi_sub
          rw [hUF_dim m (hm_hi.trans hk_hi_le)] at hsemi
          have htot : deg P.metricF (hnF.sub j.succ) - deg P.metricF (hnF.sub j.castSucc) =
              hnF.slope_val j * ((k_hi : ℝ) - (k_lo : ℝ)) := by
            have hs := hnF.slope_eq j; unfold quotSlope at hs
            have hpos : (0 : ℝ) < (k_hi : ℝ) - (k_lo : ℝ) := by
              have : (k_lo : ℝ) < (k_hi : ℝ) := by exact_mod_cast hk_lo_lt
              linarith
            dsimp only [k_hi, k_lo] at hpos ⊢
            rw [hs]; field_simp [hpos.ne']
          dsimp only [k_hi, k_lo] at hsemi htot ⊢; linarith
        -- Since `rk ≤ 2`, the fiber `fibJ := {h | jtgt (dEmb h) = j}` has cardinality 0, 1, or 2!
        let fibJ := Finset.univ.filter (fun h : Fin rk => jtgt (dEmb h) = j)
        have hfib_le2 : fibJ.card ≤ 2 := by
          have hrk_le2 : rk ≤ 2 := by
            have hsub : Finset.univ.image cEmb ⊆ ({1, 2} : Finset (Fin 3)) := fun c hc => by
              obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hc
              rcases hcEmb_cases h with rfl | h2
              · simp [hhU]
              · simp [h2]
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ cEmb.injective, Finset.card_univ, Fintype.card_fin] at h1
            exact h1.trans (by decide)
          exact (Finset.card_le_univ fibJ).trans (by simpa using hrk_le2)
        have hlayer_r : ∀ d : Fin 3, jtgt d = j ↔ k_lo ≤ d.1 ∧ d.1 < k_hi := fun d => by
          have h1 := hF_iff j.castSucc d; have h2 := hF_iff j.succ d
          simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
          constructor
          · intro heq; rw [heq] at h1 h2; omega
          · intro ⟨hlo, hhi⟩; exact Fin.ext (by omega)
        change 0 ≤ ∑ h ∈ fibJ, Real.exp (2 * (α_piv h - β_piv h)) * (β_piv h - d_deg h)
        by_cases h0 : fibJ.card = 0
        · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
        · by_cases h1 : fibJ.card = 1
          · obtain ⟨h1', hh1⟩ := Finset.card_eq_one.mp h1
            rw [hh1, Finset.sum_singleton]
            have hh1_mem : h1' ∈ fibJ := hh1.symm ▸ Finset.mem_singleton_self h1'
            have hj1 : jtgt (dEmb h1') = j := (Finset.mem_filter.mp hh1_mem).2
            -- `dEmb h1'` MUST be `k_lo` (the initial element of layer `j`)!
            have hd_eq : (dEmb h1').1 = k_lo := by
              have hge := ((hlayer_r (dEmb h1')).mp hj1).1
              by_contra hne
              have hlt : k_lo < (dEmb h1').1 := by omega
              let d0 : Fin 3 := ⟨k_lo, by omega⟩
              have hd0_j : jtgt d0 = j := (hlayer_r d0).mpr ⟨le_rfl, hk_lo_lt⟩
              have hit0 : (itgt d0).1 < 2 := lt_of_le_of_lt (hitgt_mono d0 (dEmb h1') (hd0_j.trans hj1.symm) hlt.le)
                ((hdEmb_iff (dEmb h1')).mp ⟨h1', rfl⟩)
              obtain ⟨h0', hh0'⟩ := (hdEmb_iff d0).mpr hit0
              have h0_in : h0' ∈ fibJ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh0'.symm ▸ hd0_j⟩
              rw [hh1, Finset.mem_singleton] at h0_in; subst h0_in
              have := congrArg Fin.val hh0'; dsimp [d0] at this; omega
            refine mul_nonneg (Real.exp_pos _).le ?_
            have hge := hinit_ge0 (k_lo + 1) (by omega) (by omega)
            have hU1 : U_F ((dEmb h1').1 + 1) (Nat.succ_le_of_lt (dEmb h1').2) = U_F (k_lo + 1) (by omega) := by congr 1; omega
            have hU0 : U_F (dEmb h1').1 (dEmb h1').2.le = U_F k_lo (by omega) := by congr 1
            dsimp only [β_piv, d_deg]; rw [hj1, hU1, hU0]; push_cast at hge; linarith
          · have h2 : fibJ.card = 2 := by omega
            -- Both `hU` and the unique other pivot `h2'` (`cEmb h2' = 2`) lie in `fibJ`, with `dEmb hU = k_lo`, `dEmb h2' = k_lo + 1`!
            obtain ⟨hA, hB, hAB_ne, hfib_eq⟩ := Finset.card_eq_two.mp h2
            -- WLOG `hA = hU` or `hB = hU`; let `h_lo, h_hi` be the pair ordered by `dEmb`!
            have hex_ord : ∃ h_lo h_hi : Fin rk, fibJ = {h_lo, h_hi} ∧ h_lo ≠ h_hi ∧
                (dEmb h_lo).1 = k_lo ∧ (dEmb h_hi).1 = k_lo + 1 ∧ α_piv h_hi ≤ α_piv h_lo := by
              have hA_in : hA ∈ fibJ := hfib_eq.symm ▸ Finset.mem_insert_self hA {hB}
              have hB_in : hB ∈ fibJ := hfib_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self hB)
              have hjA : jtgt (dEmb hA) = j := (Finset.mem_filter.mp hA_in).2
              have hjB : jtgt (dEmb hB) = j := (Finset.mem_filter.mp hB_in).2
              have hstep : ∀ (x1 x2 : Fin rk), fibJ = {x1, x2} → x1 ≠ x2 → dEmb x1 < dEmb x2 →
                  (dEmb x1).1 = k_lo ∧ (dEmb x2).1 = k_lo + 1 ∧ α_piv x2 ≤ α_piv x1 := fun x1 x2 hfx hne hlt => by
                have hx1 : jtgt (dEmb x1) = j := (Finset.mem_filter.mp (show x1 ∈ fibJ from hfx.symm ▸ Finset.mem_insert_self _ _)).2
                have hx2 : jtgt (dEmb x2) = j := (Finset.mem_filter.mp (show x2 ∈ fibJ from hfx.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
                have h1_ge := ((hlayer_r (dEmb x1)).mp hx1).1
                have h2_lt := ((hlayer_r (dEmb x2)).mp hx2).2
                have hd1 : (dEmb x1).1 = k_lo := by
                  by_contra hne1; let d0 : Fin 3 := ⟨k_lo, by omega⟩
                  have hd0_j : jtgt d0 = j := (hlayer_r d0).mpr ⟨le_rfl, hk_lo_lt⟩
                  have hit0 : (itgt d0).1 < 2 := lt_of_le_of_lt (hitgt_mono d0 (dEmb x1) (hd0_j.trans hx1.symm) (by omega))
                    ((hdEmb_iff (dEmb x1)).mp ⟨x1, rfl⟩)
                  obtain ⟨hx0, hhx0⟩ := (hdEmb_iff d0).mpr hit0
                  have h0_in : hx0 ∈ fibJ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhx0.symm ▸ hd0_j⟩
                  rw [hfx, Finset.mem_insert, Finset.mem_singleton] at h0_in
                  rcases h0_in with rfl | rfl <;> (have := congrArg Fin.val hhx0; dsimp [d0] at this; omega)
                have hd2 : (dEmb x2).1 = k_lo + 1 := by
                  by_contra hne2; let d1 : Fin 3 := ⟨k_lo + 1, by omega⟩
                  have hd1_j : jtgt d1 = j := (hlayer_r d1).mpr ⟨by omega, by omega⟩
                  have hit1 : (itgt d1).1 < 2 := lt_of_le_of_lt (hitgt_mono d1 (dEmb x2) (hd1_j.trans hx2.symm) (by omega))
                    ((hdEmb_iff (dEmb x2)).mp ⟨x2, rfl⟩)
                  obtain ⟨hx1', hhx1'⟩ := (hdEmb_iff d1).mpr hit1
                  have h1_in : hx1' ∈ fibJ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhx1'.symm ▸ hd1_j⟩
                  rw [hfx, Finset.mem_insert, Finset.mem_singleton] at h1_in
                  rcases h1_in with rfl | rfl <;> (have := congrArg Fin.val hhx1'; dsimp [d1] at this; omega)
                have hαle : α_piv x2 ≤ α_piv x1 := by
                  have hmono := hitgt_mono (dEmb x1) (dEmb x2) (hx1.trans hx2.symm) hlt.le
                  have hi1 := (hpiv_match x1).2.2; have hi2 := (hpiv_match x2).2.2
                  rcases hcEmb_cases x1 with rfl | hx1_2 <;> rcases hcEmb_cases x2 with rfl | hx2_2
                  · exact absurd rfl hne
                  · dsimp only [α_piv]; rw [if_pos rfl, if_neg hne.symm]; exact (hαU_gt_a2 k).le
                  · rw [hx1_2] at hi1; rw [hhU] at hi2; simp [hisrc0.2.1, hisrc0.2.2] at hi1 hi2; omega
                  · exact absurd (cEmb.injective (hx1_2.trans hx2_2.symm)) hne
                exact ⟨hd1, hd2, hαle⟩
              rcases lt_or_gt_of_ne (dEmb.injective.ne hAB_ne) with hlt | hgt
              · exact ⟨hA, hB, hfib_eq, hAB_ne, hstep hA hB hfib_eq hAB_ne hlt⟩
              · have hswap : fibJ = {hB, hA} := by rw [hfib_eq, Finset.pair_comm]
                exact ⟨hB, hA, hswap, hAB_ne.symm, hstep hB hA hswap hAB_ne.symm hgt⟩
            obtain ⟨h_lo, h_hi, hfeq, hne, hd_lo, hd_hi, hαle⟩ := hex_ord
            rw [hfeq, Finset.sum_pair hne]
            have hj_lo : jtgt (dEmb h_lo) = j := (Finset.mem_filter.mp (show h_lo ∈ fibJ from hfeq.symm ▸ Finset.mem_insert_self _ _)).2
            have hj_hi : jtgt (dEmb h_hi) = j := (Finset.mem_filter.mp (show h_hi ∈ fibJ from hfeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
            have hhi_lt : (dEmb h_hi).1 < k_hi := ((hlayer_r (dEmb h_hi)).mp hj_hi).2
            have h1_ge := hinit_ge0 (k_lo + 1) (by omega) (by omega)
            have h2_ge := hinit_ge0 (k_lo + 2) (by omega) (by omega)
            have hw_le : Real.exp (2 * (α_piv h_hi - β_piv h_hi)) ≤ Real.exp (2 * (α_piv h_lo - β_piv h_lo)) := by
              dsimp only [β_piv]; rw [hj_lo, hj_hi]; exact Real.exp_le_exp.mpr (by linarith)
            have hd1_eq : β_piv h_lo - d_deg h_lo = hnF.slope_val j - (deg P.metricF (U_F (k_lo + 1) (by omega)) - deg P.metricF (U_F k_lo (by omega))) := by
              dsimp only [β_piv, d_deg]; rw [hj_lo]
              have hu1 : U_F ((dEmb h_lo).1 + 1) (Nat.succ_le_of_lt (dEmb h_lo).2) = U_F (k_lo + 1) (by omega) := by congr 1; omega
              have hu0 : U_F (dEmb h_lo).1 (dEmb h_lo).2.le = U_F k_lo (by omega) := by congr 1
              rw [hu1, hu0]
            have hd2_eq : β_piv h_hi - d_deg h_hi = hnF.slope_val j - (deg P.metricF (U_F (k_lo + 2) (by omega)) - deg P.metricF (U_F (k_lo + 1) (by omega))) := by
              dsimp only [β_piv, d_deg]; rw [hj_hi]
              have hu2 : U_F ((dEmb h_hi).1 + 1) (Nat.succ_le_of_lt (dEmb h_hi).2) = U_F (k_lo + 2) (by omega) := by congr 1; omega
              have hu1 : U_F (dEmb h_hi).1 (dEmb h_hi).2.le = U_F (k_lo + 1) (by omega) := by congr 1
              rw [hu2, hu1]
            rw [hd1_eq, hd2_eq]
            push_cast at h1_ge h2_ge
            have h_lo_pos : 0 ≤ Real.exp (2 * (α_piv h_lo - β_piv h_lo)) - Real.exp (2 * (α_piv h_hi - β_piv h_hi)) :=
              sub_nonneg.mpr hw_le
            have h_hi_pos : 0 ≤ Real.exp (2 * (α_piv h_hi - β_piv h_hi)) := (Real.exp_pos _).le
            have h1_nonneg : 0 ≤ hnF.slope_val j - (deg P.metricF (U_F (k_lo + 1) (by omega)) - deg P.metricF (U_F k_lo (by omega))) := by linarith
            have h2_nonneg : 0 ≤ 2 * hnF.slope_val j - (deg P.metricF (U_F (k_lo + 2) (by omega)) - deg P.metricF (U_F k_lo (by omega))) := by linarith
            have hsplit : Real.exp (2 * (α_piv h_lo - β_piv h_lo)) *
                  (hnF.slope_val j - (deg P.metricF (U_F (k_lo + 1) (by omega)) - deg P.metricF (U_F k_lo (by omega)))) +
                Real.exp (2 * (α_piv h_hi - β_piv h_hi)) *
                  (hnF.slope_val j - (deg P.metricF (U_F (k_lo + 2) (by omega)) - deg P.metricF (U_F (k_lo + 1) (by omega)))) =
                (Real.exp (2 * (α_piv h_lo - β_piv h_lo)) - Real.exp (2 * (α_piv h_hi - β_piv h_hi))) *
                  (hnF.slope_val j - (deg P.metricF (U_F (k_lo + 1) (by omega)) - deg P.metricF (U_F k_lo (by omega)))) +
                Real.exp (2 * (α_piv h_hi - β_piv h_hi)) *
                  (2 * hnF.slope_val j - (deg P.metricF (U_F (k_lo + 2) (by omega)) - deg P.metricF (U_F k_lo (by omega)))) := by ring
            rw [hsplit]
            exact add_nonneg (mul_nonneg h_lo_pos h1_nonneg) (mul_nonneg h_hi_pos h2_nonneg)
      -- Build `g : Fin 3 → Fin hnF.p → ℕ` placing `hU` at `(layU k, jtgt (dEmb hU))` and any other pivot at `(2, jtgt (dEmb h))`!
      let rowOf : Fin rk → Fin 3 := fun h => if h = hU then layU k else 2
      let g : Fin 3 → Fin hnF.p → ℕ := fun i j =>
        (Finset.univ.filter fun h : Fin rk => rowOf h = i ∧ jtgt (dEmb h) = j).card
      refine ⟨g, ?_, ?_⟩
      · intro r s Esub hr_valid
        have hsum_g : ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.1 < r.1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), g i j =
            (Finset.univ.filter fun h : Fin rk => (rowOf h).1 < r.1 ∧ s.1 ≤ (jtgt (dEmb h)).1).card := by
          simp_rw [g, Finset.card_eq_sum_ones, Finset.sum_filter]
          have h1 : ∀ i : Fin 3, (if i.1 < r.1 then ∑ j : Fin hnF.p, (if s.1 ≤ j.1 then
              ∑ h : Fin rk, (if rowOf h = i ∧ jtgt (dEmb h) = j then 1 else 0) else 0) else 0) =
              ∑ h : Fin rk, ∑ j : Fin hnF.p, if i.1 < r.1 ∧ s.1 ≤ j.1 ∧ rowOf h = i ∧ jtgt (dEmb h) = j then 1 else 0 := fun i => by
            by_cases hi : i.1 < r.1
            · rw [if_pos hi]
              calc ∑ j : Fin hnF.p, (if s.1 ≤ j.1 then ∑ h : Fin rk, (if rowOf h = i ∧ jtgt (dEmb h) = j then 1 else 0) else 0)
                  = ∑ j : Fin hnF.p, ∑ h : Fin rk, if i.1 < r.1 ∧ s.1 ≤ j.1 ∧ rowOf h = i ∧ jtgt (dEmb h) = j then 1 else 0 :=
                    Finset.sum_congr rfl fun j _ => by by_cases hj : s.1 ≤ j.1 <;> simp [hi, hj]
                _ = _ := Finset.sum_comm
            · rw [if_neg hi]; symm; exact Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun j _ => by simp [hi]
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_eq_single (rowOf h)]
          · rw [Finset.sum_eq_single (jtgt (dEmb h))]
            · simp
            · intro j _ hj; simp [Ne.symm hj]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hsum_g]
        have hEsub_eq : ∀ S : Submodule K (Fin 3 → K), Esub = S →
            Module.finrank K Esub - Module.finrank K ↥(Esub ⊓ Submodule.comap (Matrix.toLin' (M (actIdx k))) (hnF.sub s)) =
            Module.finrank K S - Module.finrank K ↥(S ⊓ Submodule.comap (Matrix.toLin' (M (actIdx k))) (hnF.sub s)) := by
          rintro S hS; cases hS; rfl
        -- Verify the 4 valid cases of `r.1`: `0`, `1` (with `a 0 ≠ a 1`), `2`, `3`!
        rcases hr_valid with hr0 | ⟨hr1, h01⟩ | hr2 | hr3
        · have hemp : Finset.univ.filter (fun h : Fin rk => (rowOf h).1 < r.1 ∧ s.1 ≤ (jtgt (dEmb h)).1) = ∅ := by
            ext h; simp [hr0]
          rw [hemp, Finset.card_empty, hEsub_eq ⊥ (by dsimp only [Esub]; rw [if_pos hr0]), bot_inf_eq, finrank_bot]
        · -- `r = 1`, `Esub = E_1` (`dim = 1`): `rowOf h = 0 ↔ h = hU ∧ E_1 ≠ Ksub k`!
          rw [hEsub_eq (hnE.sub (hjumpE 0 (by omega) h01).choose) (by dsimp only [Esub]; rw [if_neg (by omega), if_pos hr1, dif_pos h01])]
          let E1 := hnE.sub (hjumpE 0 (by omega) h01).choose
          have hE1_dim : Module.finrank K E1 = 1 := (hjumpE 0 (by omega) h01).choose_spec
          have hE1_leU : E1 ≤ U := by
            refine hnE.strictMono.monotone ?_
            by_contra hgt; push Not at hgt
            have := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono hgt)
            have := (hjumpE 0 (by omega) h01).choose_spec; omega
          by_cases hhit : Ksub k = E1
          · have hker : E1 ≤ Submodule.comap (Matrix.toLin' A) (hnF.sub s) := by
              rw [← hhit]; intro z ⟨_, hz⟩; change Matrix.toLin' A z ∈ hnF.sub s
              rw [LinearMap.mem_ker.mp hz]; exact (hnF.sub s).zero_mem
            rw [inf_eq_left.mpr hker, Nat.sub_self]
            have hemp : Finset.univ.filter (fun h : Fin rk => (rowOf h).1 < r.1 ∧ s.1 ≤ (jtgt (dEmb h)).1) = ∅ := by
              ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              intro ⟨hlt, _⟩; dsimp only [rowOf] at hlt
              split_ifs at hlt with hh
              · dsimp only [layU] at hlt; rw [dif_pos h01, if_pos hhit] at hlt; omega
              · omega
            rw [hemp, Finset.card_empty]
          · -- `E1 ≰ Ksub k`, so `A(E1) = A(U)` (1-dimensional, spanned by `imgVec 1` = `col (dEmb hU)` of `Q_tgt`)!
            have hE1_im : Submodule.map (Matrix.toLin' A) E1 = Submodule.map (Matrix.toLin' A) U := by
              have hle := Submodule.map_mono (f := Matrix.toLin' A) hE1_leU
              refine Submodule.eq_of_le_of_finrank_eq hle ?_
              have hU1 : Module.finrank K (Submodule.map (Matrix.toLin' A) U) = 1 := (Finset.mem_filter.mp (eAct k).2).2
              rw [hU1]
              have hker0 : E1 ⊓ LinearMap.ker (Matrix.toLin' A) = ⊥ := by
                have h1 : E1 ⊓ LinearMap.ker (Matrix.toLin' A) = E1 ⊓ Ksub k := by
                  ext z; simp only [Submodule.mem_inf, Ksub]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hE1_leU h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
                rw [h1]; by_contra hne_bot
                have hpos : 0 < Module.finrank K ↥(E1 ⊓ Ksub k) := by
                  by_contra h0; exact hne_bot (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (by omega)))
                have hK := hKsub_dim k
                have hle1 := Submodule.finrank_mono (inf_le_left : E1 ⊓ Ksub k ≤ E1)
                have hle2 := Submodule.finrank_mono (inf_le_right : E1 ⊓ Ksub k ≤ Ksub k)
                have heq1 : E1 ⊓ Ksub k = E1 := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
                have heq2 : E1 ⊓ Ksub k = Ksub k := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
                exact hhit (heq2.symm.trans heq1)
              have hsk := hslice_rk E1 ⊥ (actIdx k)
              rw [sup_bot_eq, finrank_bot, Nat.sub_zero] at hsk
              change Module.finrank K E1 - Module.finrank K ↥(E1 ⊓ LinearMap.ker (Matrix.toLin' A)) = _ at hsk
              rw [hker0, finrank_bot, Nat.sub_zero, hE1_dim] at hsk; exact hsk.symm
            -- Therefore `E1 ∩ A⁻¹(F_s)` has dim `1` iff `A(U) ≤ F_s` iff `(jtgt (dEmb hU)).1 < s.1`!
            have hA_in : A *ᵥ (fun r => Q_src r 1) ∈ hnF.sub s ↔ (jtgt (dEmb hU)).1 < s.1 := by
              have hrect := hrect_src 1 s
              have hmem_iff : (fun r => Q_src r 1) ∈ U ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub s) ↔ (jtgt0 1).1 < s.1 + 1 := by
                change (fun r => Q_src r 1) ∈ E2 1 ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub s) ↔ _
                rw [hrect]
                constructor
                · intro hm
                  let S_sub : Submodule K (Fin 3 → K) :=
                    { carrier := {y' | ∀ c, ¬ ((isrc c).1 < 1 ∧ (jtgt0 c).1 < s.1 + 1) → y' c = 0}
                      add_mem' := fun ha hb c hc => by simp [ha c hc, hb c hc]
                      zero_mem' := fun _ _ => rfl
                      smul_mem' := fun a' _ hy' c hc => by simp [hy' c hc] }
                  have hspan_le : Submodule.span K {z | ∃ c : Fin 3, (isrc c).1 < 1 ∧ (jtgt0 c).1 < s.1 + 1 ∧ z = fun r => Q_src r c} ≤
                      Submodule.map (Matrix.toLin' Q_src) S_sub := by
                    rw [Submodule.span_le]; rintro _ ⟨c, hc1, hc2, rfl⟩
                    exact ⟨Pi.single c 1, fun c' hc' => by rw [Pi.single_apply, if_neg (fun (heq : c' = c) => hc' (heq ▸ ⟨hc1, hc2⟩))],
                      by ext r; simp [Matrix.toLin'_apply, Matrix.mulVec_single_one]⟩
                  obtain ⟨y', hy', hyQ⟩ := hspan_le hm
                  have h1 : Q_src *ᵥ y' = Q_src *ᵥ Pi.single 1 1 := by
                    rw [show Q_src *ᵥ y' = Matrix.toLin' Q_src y' from rfl, hyQ]
                    ext r; simp [Matrix.mulVec_single_one]
                  have hyeq : y' = Pi.single 1 1 := by
                    have hinv := congrArg (Q_src⁻¹ *ᵥ ·) h1
                    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q_src hQsrc, Matrix.one_mulVec] at hinv
                    exact hinv
                  by_contra hnot
                  have h0 := hy' 1 (fun h => hnot h.2)
                  rw [hyeq, Pi.single_eq_same] at h0; exact one_ne_zero h0
                · intro hlt; exact Submodule.subset_span ⟨1, by simp [hisrc0.2.1], hlt, rfl⟩
              have hpm := hpiv_match hU; rw [hhU] at hpm
              have h1U : (fun r => Q_src r 1) ∈ U := by
                have := hE_src 1; change U = _ at this; rw [this]
                exact Submodule.subset_span ⟨1, by simp [hisrc0.2.1], rfl⟩
              constructor
              · intro hAs; have h1 := hmem_iff.mp ⟨h1U, hAs⟩; omega
              · intro hlt; exact (hmem_iff.mpr (by omega)).2
            have hcol1_in : Submodule.map (Matrix.toLin' A) U = Submodule.span K {A *ᵥ (fun r => Q_src r 1)} := by
              have h1U : (fun r => Q_src r 1) ∈ U := by
                have := hE_src 1; change U = _ at this; rw [this]; exact Submodule.subset_span ⟨1, by simp [hisrc0.2.1], rfl⟩
              have hne : A *ᵥ (fun r => Q_src r 1) ≠ 0 := by
                intro h0
                have hmem : (fun r => Q_src r 1) ∈ U ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub 0) :=
                  ⟨h1U, by change Matrix.toLin' A (fun r => Q_src r 1) ∈ hnF.sub 0; rw [Matrix.toLin'_apply, h0]; exact (hnF.sub 0).zero_mem⟩
                have hr := hrect_src 1 0; change E2 1 ⊓ _ = _ at hr; rw [hr] at hmem
                let S_sub0 : Submodule K (Fin 3 → K) :=
                  { carrier := {y' | ∀ c, ¬ ((isrc c).1 < 1 ∧ (jtgt0 c).1 < 1) → y' c = 0}
                    add_mem' := fun ha hb c hc => by simp [ha c hc, hb c hc]
                    zero_mem' := fun _ _ => rfl
                    smul_mem' := fun a' _ hy' c hc => by simp [hy' c hc] }
                have hspan_le : Submodule.span K {z | ∃ c : Fin 3, (isrc c).1 < 1 ∧ (jtgt0 c).1 < 1 ∧ z = fun r => Q_src r c} ≤
                    Submodule.map (Matrix.toLin' Q_src) S_sub0 := by
                  rw [Submodule.span_le]; rintro _ ⟨c, hc1, hc2, rfl⟩
                  exact ⟨Pi.single c 1, fun c' hc' => by rw [Pi.single_apply, if_neg (fun (heq : c' = c) => hc' (heq ▸ ⟨hc1, hc2⟩))],
                    by ext r; simp [Matrix.mulVec_single_one]⟩
                obtain ⟨y', hy', hyQ⟩ := hspan_le hmem
                have h1 : Q_src *ᵥ y' = Q_src *ᵥ Pi.single 1 1 := by
                  rw [show Q_src *ᵥ y' = Matrix.toLin' Q_src y' from rfl, hyQ]; ext r; simp [Matrix.mulVec_single_one]
                have hyeq : y' = Pi.single 1 1 := by
                  have hinv := congrArg (Q_src⁻¹ *ᵥ ·) h1
                  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q_src hQsrc, Matrix.one_mulVec] at hinv
                  exact hinv
                have h0' := hy' 1 (fun h => by have := hjtgt0_01.2; omega)
                rw [hyeq, Pi.single_eq_same] at h0'; exact one_ne_zero h0'
              refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
                (show A *ᵥ (fun r => Q_src r 1) ∈ Submodule.map (Matrix.toLin' A) U from ⟨_, h1U, rfl⟩))) ?_).symm
              rw [finrank_span_singleton hne, (Finset.mem_filter.mp (eAct k).2).2]
            rw [hslice_rk E1 (hnF.sub s) (actIdx k), hE1_im, hcol1_in]
            by_cases hs_le : s.1 ≤ (jtgt (dEmb hU)).1
            · have hnot_mem : A *ᵥ (fun r => Q_src r 1) ∉ hnF.sub s := fun hm => by have := hA_in.mp hm; omega
              have hfilt : Finset.univ.filter (fun h : Fin rk => (rowOf h).1 < r.1 ∧ s.1 ≤ (jtgt (dEmb h)).1) = {hU} := by
                ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                constructor
                · intro ⟨hlt, _⟩; dsimp only [rowOf] at hlt; split_ifs at hlt with hh; exact hh; omega
                · rintro rfl; refine ⟨?_, hs_le⟩; dsimp only [rowOf, layU]; rw [if_pos rfl, dif_pos h01, if_neg hhit]; omega
              rw [hfilt, Finset.card_singleton]
              have hmod := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {A *ᵥ (fun r => Q_src r 1)}) (hnF.sub s)
              have hinf : Submodule.span K {A *ᵥ (fun r => Q_src r 1)} ⊓ hnF.sub s = ⊥ := by
                rw [eq_bot_iff]; intro z ⟨hz1, hz2⟩
                rcases Submodule.mem_span_singleton.mp hz1 with ⟨c, rfl⟩
                rw [Submodule.mem_bot]; by_cases hc : c = 0
                · rw [hc, zero_smul]
                · exfalso; exact hnot_mem (by simpa [inv_smul_smul₀ hc] using (hnF.sub s).smul_mem c⁻¹ hz2)
              have hne : A *ᵥ (fun r => Q_src r 1) ≠ 0 := fun h0 => hnot_mem (h0 ▸ (hnF.sub s).zero_mem)
              rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne] at hmod; omega
            · have hmem : A *ᵥ (fun r => Q_src r 1) ∈ hnF.sub s := hA_in.mpr (by omega)
              have hsup : Submodule.span K {A *ᵥ (fun r => Q_src r 1)} ⊔ hnF.sub s = hnF.sub s :=
                sup_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
              rw [hsup, Nat.sub_self]
              have hemp : Finset.univ.filter (fun h : Fin rk => (rowOf h).1 < r.1 ∧ s.1 ≤ (jtgt (dEmb h)).1) = ∅ := by
                ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                intro ⟨hlt, hs'⟩; dsimp only [rowOf] at hlt; split_ifs at hlt with hh
                · subst hh; exact hs_le hs'
                · omega
              rw [hemp, Finset.card_empty]
        · -- `r = 2`, `Esub = U`: `rowOf h < 2 ↔ h = hU`!
          rw [hEsub_eq U (by dsimp only [Esub]; rw [if_neg (by omega), if_neg (by omega), if_pos hr2])]
          have hrow_iff : ∀ h : Fin rk, (rowOf h).1 < 2 ↔ h = hU := fun h => by
            dsimp only [rowOf]; split_ifs with hh
            · simp only [hh, iff_true]; dsimp only [layU]; split_ifs <;> decide
            · simp [hh]
          have hfilt : Finset.univ.filter (fun h : Fin rk => (rowOf h).1 < r.1 ∧ s.1 ≤ (jtgt (dEmb h)).1) =
              Finset.univ.filter (fun h : Fin rk => h = hU ∧ s.1 ≤ (jtgt (dEmb h)).1) := by
            ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr2, hrow_iff]
          rw [hfilt]
          -- Same cardinality count as `hcum_f` on `E2 1 = U`!
          have hrect := hrect_src 1 s
          have hcard_rect : Module.finrank K ↥(U ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub s)) =
              (Finset.univ.filter fun c : Fin 3 => (isrc c).1 < 1 ∧ (jtgt0 c).1 < s.1 + 1).card := by
            change Module.finrank K ↥(E2 1 ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub s)) = _
            rw [hrect]
            have hlin : LinearIndependent K (fun c : Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1 ∧ (jtgt0 c).1 < s.1 + 1) => fun r => Q_src r c.1) := by
              rw [Fintype.linearIndependent_iff]; intro coef h0 c
              let z : Fin 3 → K := fun j => if hj : j ∈ Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1 ∧ (jtgt0 c).1 < s.1 + 1) then coef ⟨j, hj⟩ else 0
              have hQz : Q_src *ᵥ z = 0 := by
                ext r; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
                have h1 : ∑ j : Fin 3, Q_src r j * z j = ∑ j ∈ Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1 ∧ (jtgt0 c).1 < s.1 + 1), Q_src r j * z j :=
                  (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by dsimp only [z]; rw [dif_neg hj, mul_zero]).symm
                rw [h1, ← Finset.sum_coe_sort]
                have hterm : ∀ x : {c // c ∈ Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1 ∧ (jtgt0 c).1 < s.1 + 1)},
                    Q_src r x.1 * z x.1 = coef x * Q_src r x.1 := fun x => by dsimp only [z]; rw [dif_pos x.2, mul_comm]
                rw [Finset.sum_congr rfl fun x _ => hterm x]
                simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun h0 r
              have hz0 : z = 0 := by have := congrArg (Q_src⁻¹ *ᵥ ·) hQz; simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q_src hQsrc] using this
              have hc := congrFun hz0 c.1; dsimp only [z, Pi.zero_apply] at hc; rwa [dif_pos c.2] at hc
            have hsp : Submodule.span K {v | ∃ c : Fin 3, (isrc c).1 < 1 ∧ (jtgt0 c).1 < s.1 + 1 ∧ v = fun u => Q_src u c} =
                Submodule.span K (Set.range (fun c : Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1 ∧ (jtgt0 c).1 < s.1 + 1) => fun r => Q_src r c.1)) := by
              congr 1; ext z; simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨c, h1, h2, h⟩ => ⟨c, ⟨h1, h2⟩, h.symm⟩, fun ⟨c, ⟨h1, h2⟩, h⟩ => ⟨c, h1, h2, h.symm⟩⟩
            change Module.finrank K ↥(Submodule.span K {v | ∃ c : Fin 3, (isrc c).1 < 1 ∧ (jtgt0 c).1 < s.1 + 1 ∧ v = fun u => Q_src u c}) = _
            rw [hsp, finrank_span_eq_card hlin, Fintype.card_coe]
          rw [hrU_dim, hcard_rect]
          have hpm := hpiv_match hU; rw [hhU] at hpm
          by_cases hs_le : s.1 ≤ (jtgt (dEmb hU)).1
          · have h1 : Finset.univ.filter (fun h : Fin rk => h = hU ∧ s.1 ≤ (jtgt (dEmb h)).1) = {hU} := by
              ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun h' => h'.1, fun h' => ⟨h', h' ▸ hs_le⟩⟩
            have h2 : Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1 ∧ (jtgt0 c).1 < s.1 + 1) = {0} := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              match c with
              | ⟨0, _⟩ => change ((isrc 0).1 < 1 ∧ (jtgt0 0).1 < s.1 + 1) ↔ (0 : Fin 3) = 0; rw [hisrc0.1]; simp; omega
              | ⟨1, _⟩ => change ((isrc 1).1 < 1 ∧ (jtgt0 1).1 < s.1 + 1) ↔ (1 : Fin 3) = 0; rw [hisrc0.2.1]; simp; omega
              | ⟨2, _⟩ => change ((isrc 2).1 < 1 ∧ (jtgt0 2).1 < s.1 + 1) ↔ (2 : Fin 3) = 0; rw [hisrc0.2.2]; simp
            rw [h1, h2, Finset.card_singleton, Finset.card_singleton]
          · have h1 : Finset.univ.filter (fun h : Fin rk => h = hU ∧ s.1 ≤ (jtgt (dEmb h)).1) = ∅ := by
              ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rintro ⟨rfl, h'⟩; exact hs_le h'
            have h2 : Finset.univ.filter (fun c : Fin 3 => (isrc c).1 < 1 ∧ (jtgt0 c).1 < s.1 + 1) = {0, 1} := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
              match c with
              | ⟨0, _⟩ => change ((isrc 0).1 < 1 ∧ (jtgt0 0).1 < s.1 + 1) ↔ (0 : Fin 3) = 0 ∨ (0 : Fin 3) = 1; rw [hisrc0.1]; simp; omega
              | ⟨1, _⟩ => change ((isrc 1).1 < 1 ∧ (jtgt0 1).1 < s.1 + 1) ↔ (1 : Fin 3) = 0 ∨ (1 : Fin 3) = 1; rw [hisrc0.2.1]; simp; omega
              | ⟨2, _⟩ => change ((isrc 2).1 < 1 ∧ (jtgt0 2).1 < s.1 + 1) ↔ (2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1; rw [hisrc0.2.2]; simp
            rw [h1, h2, Finset.card_empty]; decide
        · -- `r = 3`, `Esub = ⊤`: every `h : Fin rk` has `(rowOf h).1 < 3`!
          rw [hEsub_eq ⊤ (by dsimp only [Esub]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])]
          have hcard_rect : Module.finrank K ↥((⊤ : Submodule K (Fin 3 → K)) ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub s)) =
              (Finset.univ.filter fun c : Fin 3 => (jtgt0 c).1 < s.1 + 1).card := by
            have hr := hrect_src 2 s; rw [hE2_top] at hr; rw [hr]
            have hlin : LinearIndependent K (fun c : Finset.univ.filter (fun c : Fin 3 => (jtgt0 c).1 < s.1 + 1) => fun r => Q_src r c.1) := by
              rw [Fintype.linearIndependent_iff]; intro coef h0 c
              let z : Fin 3 → K := fun j => if hj : j ∈ Finset.univ.filter (fun c : Fin 3 => (jtgt0 c).1 < s.1 + 1) then coef ⟨j, hj⟩ else 0
              have hQz : Q_src *ᵥ z = 0 := by
                ext r; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
                have h1 : ∑ j : Fin 3, Q_src r j * z j = ∑ j ∈ Finset.univ.filter (fun c : Fin 3 => (jtgt0 c).1 < s.1 + 1), Q_src r j * z j :=
                  (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by dsimp only [z]; rw [dif_neg hj, mul_zero]).symm
                rw [h1, ← Finset.sum_coe_sort]
                have hterm : ∀ x : {c // c ∈ Finset.univ.filter (fun c : Fin 3 => (jtgt0 c).1 < s.1 + 1)},
                    Q_src r x.1 * z x.1 = coef x * Q_src r x.1 := fun x => by dsimp only [z]; rw [dif_pos x.2, mul_comm]
                rw [Finset.sum_congr rfl fun x _ => hterm x]
                simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun h0 r
              have hz0 : z = 0 := by have := congrArg (Q_src⁻¹ *ᵥ ·) hQz; simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q_src hQsrc] using this
              have hc := congrFun hz0 c.1; dsimp only [z, Pi.zero_apply] at hc; rwa [dif_pos c.2] at hc
            have hsp : Submodule.span K {v | ∃ c : Fin 3, (isrc c).1 < 2 ∧ (jtgt0 c).1 < s.1 + 1 ∧ v = fun u => Q_src u c} =
                Submodule.span K (Set.range (fun c : Finset.univ.filter (fun c : Fin 3 => (jtgt0 c).1 < s.1 + 1) => fun r => Q_src r c.1)) := by
              congr 1; ext z; simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨c, _, h2, h⟩ => ⟨c, h2, h.symm⟩, fun ⟨c, h2, h⟩ => ⟨c, (isrc c).2, h2, h.symm⟩⟩
            change Module.finrank K ↥(Submodule.span K {v | ∃ c : Fin 3, (isrc c).1 < 2 ∧ (jtgt0 c).1 < s.1 + 1 ∧ v = fun u => Q_src u c}) = _
            rw [hsp, finrank_span_eq_card hlin, Fintype.card_coe]
          rw [finrank_top, Module.finrank_fin_fun, hcard_rect]
          have hbij : (Finset.univ.filter fun h : Fin rk => (rowOf h).1 < r.1 ∧ s.1 ≤ (jtgt (dEmb h)).1).image cEmb =
              Finset.univ.filter fun c : Fin 3 => s.1 + 1 ≤ (jtgt0 c).1 := by
            ext c; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hr3]
            constructor
            · rintro ⟨h, ⟨_, hs⟩, rfl⟩; have := hpiv_match h; omega
            · intro hge; obtain ⟨h, rfl⟩ := (hcEmb_iff c).mpr (by omega)
              have := hpiv_match h; exact ⟨h, ⟨(rowOf h).2, by omega⟩, rfl⟩
          rw [← Finset.card_image_of_injective _ cEmb.injective, hbij]
          have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3))) (p := fun c : Fin 3 => (jtgt0 c).1 < s.1 + 1)
          have hnot : Finset.univ.filter (fun c : Fin 3 => ¬ (jtgt0 c).1 < s.1 + 1) =
              Finset.univ.filter (fun c : Fin 3 => s.1 + 1 ≤ (jtgt0 c).1) := by ext c; simp
          rw [hnot, Finset.card_univ, Fintype.card_fin] at hpart; omega
      · -- Combine `hlin`, `hsrc_ge`, `htgt_ge`!
        have hgroup : ∑ i : Fin 3, ∑ j : Fin hnF.p, (g i j : ℝ) * Real.exp (2 * (a i - hnF.slope_val j)) =
            ∑ h : Fin rk, Real.exp (2 * (α_piv h - β_piv h)) := by
          rw [← Fintype.sum_prod_type']
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun h : Fin rk => (rowOf h, jtgt (dEmb h)))
            (t := (Finset.univ : Finset (Fin 3 × Fin hnF.p))) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
          have hfilt : Finset.univ.filter (fun h : Fin rk => (rowOf h, jtgt (dEmb h)) = (i, j)) =
              Finset.univ.filter (fun h : Fin rk => rowOf h = i ∧ jtgt (dEmb h) = j) := by ext h; simp [Prod.ext_iff]
          rw [hfilt]
          have hconst : ∀ h ∈ Finset.univ.filter (fun h : Fin rk => rowOf h = i ∧ jtgt (dEmb h) = j),
              Real.exp (2 * (α_piv h - β_piv h)) = Real.exp (2 * (a i - hnF.slope_val j)) := fun h hh => by
            have ⟨hi, hj⟩ := (Finset.mem_filter.mp hh).2
            have hα : α_piv h = a i := by
              rw [← hi]; dsimp only [α_piv, rowOf]; split_ifs with h1; exact hαU_eq k; rfl
            simp [β_piv, hα, hj]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hexp_split : ∑ h : Fin rk, Real.exp (2 * (α_piv h - β_piv h)) *
              (1 + 2 * (c_deg h - α_piv h) + 2 * (β_piv h - d_deg h)) =
            (∑ h : Fin rk, Real.exp (2 * (α_piv h - β_piv h))) +
            2 * (∑ h : Fin rk, Real.exp (2 * (α_piv h - β_piv h)) * (c_deg h - α_piv h)) +
            2 * (∑ h : Fin rk, Real.exp (2 * (α_piv h - β_piv h)) * (β_piv h - d_deg h)) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun h _ => by ring
        linarith
    choose g_act hg_cum hg_bd using hact_bd
    -- For every inactive slice `l ∉ actSet`: use `slice_hn_weighted_frob_bound` (notice every pivot has source layer `2`, since `M l (U) = 0`)!
    have hinact_bd : ∀ l : ι, l ∉ actSet → ∃ g : Fin 3 → Fin hnF.p → ℕ,
        (∀ (r : Fin 4) (s : Fin (hnF.p + 1)),
          let Esub : Submodule K (Fin 3 → K) :=
            if r.1 = 0 then ⊥
            else if r.1 = 1 then (if h01 : a 0 ≠ a 1 then hnE.sub (hjumpE 0 (by omega) h01).choose else ⊥)
            else if r.1 = 2 then U else ⊤
          (r.1 = 0 ∨ (r.1 = 1 ∧ a 0 ≠ a 1) ∨ r.1 = 2 ∨ r.1 = 3) →
          ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.1 < r.1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), g i j =
          Module.finrank K Esub -
            Module.finrank K ↥(Esub ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s))) ∧
        ∑ i : Fin 3, ∑ j : Fin hnF.p, (g i j : ℝ) * Real.exp (2 * (a i - hnF.slope_val j)) ≤
          ∑ v_inf : InfinitePlace K, infWeight v_inf * frobNormSq (P.archOp v_inf (M l)) := by
      intro l hl_not
      have hU0 : Submodule.map (Matrix.toLin' (M l)) U = ⊥ := by
        have hle := hU_rk_le1 l
        have hne1 : Module.finrank K (Submodule.map (Matrix.toLin' (M l)) U) ≠ 1 :=
          fun h => hl_not (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
        exact Submodule.finrank_eq_zero.mp (by omega)
      obtain ⟨f, hf_c, hf_b⟩ := slice_hn_weighted_frob_bound P (M l) (hfin l) hnE hnF
      let lastI : Fin hnE.p := layE 2
      have hlay2_top : ∀ i : Fin hnE.p, i.1 < rU.1 → ∀ j : Fin hnF.p, f i j = 0 := by
        have hsum0 := hf_c rU 0
        rw [hnF.bot_eq] at hsum0
        have hU_ker : U ≤ Submodule.comap (Matrix.toLin' (M l)) ⊥ := fun z hz => by
          change M l *ᵥ z ∈ (⊥ : Submodule K (Fin 3 → K))
          rw [← hU0]; exact ⟨z, hz, rfl⟩
        rw [inf_eq_left.mpr hU_ker, Nat.sub_self] at hsum0
        intro i hi j
        have h1 := (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        exact (Finset.sum_eq_zero_iff.mp h1) j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.zero_le _⟩)
      have hrU_eq_last : rU.1 + 1 = hnE.p := by
        have htopE : Module.finrank K (hnE.sub ⟨hnE.p, Nat.lt_succ_self hnE.p⟩) = 3 := by
          rw [hnE.top_eq, finrank_top, Module.finrank_fin_fun]
        have hlt : rU < ⟨hnE.p, Nat.lt_succ_self hnE.p⟩ := by
          by_contra hge; push Not at hge
          have heq : rU = ⟨hnE.p, Nat.lt_succ_self hnE.p⟩ := le_antisymm (Fin.le_last rU) hge
          rw [heq] at hrU_dim; omega
        by_contra hne
        have h1 := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (show rU < ⟨rU.1 + 1, by omega⟩ from Nat.lt_succ_self _))
        have h2 := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (show (⟨rU.1 + 1, by omega⟩ : Fin (hnE.p + 1)) < ⟨hnE.p, Nat.lt_succ_self hnE.p⟩ from by change rU.1 + 1 < hnE.p; omega))
        omega
      have hlay2_eq : lastI = ⟨rU.1, by omega⟩ := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := Submodule.finrank_mono (hnE.strictMono.monotone (show lastI.succ ≤ rU from hlt))
          have h2 := hlayE_hi 2; dsimp only [lastI] at h1; omega
        · have h1 : rU.1 + 1 ≤ lastI.1 := hgt; have h2 := lastI.2; omega
      let g : Fin 3 → Fin hnF.p → ℕ := fun i j => if i = 2 then f lastI j else 0
      refine ⟨g, ?_, ?_⟩
      · intro r s Esub hr_valid
        have hEsub_eq : ∀ S : Submodule K (Fin 3 → K), Esub = S →
            Module.finrank K Esub - Module.finrank K ↥(Esub ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s)) =
            Module.finrank K S - Module.finrank K ↥(S ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s)) := by
          rintro S hS; cases hS; rfl
        rcases hr_valid with hr0 | ⟨hr1, h01⟩ | hr2 | hr3
        · have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.1 < r.1),
              ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), g i j = 0 :=
            Finset.sum_eq_zero fun i hi => by have := (Finset.mem_filter.mp hi).2; omega
          rw [h0, hEsub_eq ⊥ (by dsimp only [Esub]; rw [if_pos hr0]), bot_inf_eq, finrank_bot]
        · have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.1 < r.1),
              ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), g i j = 0 :=
            Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
              have := (Finset.mem_filter.mp hi).2; dsimp only [g]; rw [if_neg (by intro h; rw [h] at this; omega)]
          rw [h0, hEsub_eq (hnE.sub (hjumpE 0 (by omega) h01).choose) (by dsimp only [Esub]; rw [if_neg (by omega), if_pos hr1, dif_pos h01])]
          let E1 := hnE.sub (hjumpE 0 (by omega) h01).choose
          have hE1_leU : E1 ≤ U := by
            refine hnE.strictMono.monotone ?_
            by_contra hgt; push Not at hgt
            have := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono hgt)
            have := (hjumpE 0 (by omega) h01).choose_spec; omega
          have hker : E1 ≤ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s) := fun z hz => by
            change M l *ᵥ z ∈ hnF.sub s
            have h0' : M l *ᵥ z = 0 := (Submodule.mem_bot K).mp (hU0 ▸ ⟨z, hE1_leU hz, rfl⟩)
            rw [h0']; exact (hnF.sub s).zero_mem
          rw [inf_eq_left.mpr hker, Nat.sub_self]
        · have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.1 < r.1),
              ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), g i j = 0 :=
            Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j _ => by
              have := (Finset.mem_filter.mp hi).2; dsimp only [g]; rw [if_neg (by intro h; rw [h] at this; omega)]
          rw [h0, hEsub_eq U (by dsimp only [Esub]; rw [if_neg (by omega), if_neg (by omega), if_pos hr2])]
          have hker : U ≤ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s) := fun z hz => by
            change M l *ᵥ z ∈ hnF.sub s
            have h0' : M l *ᵥ z = 0 := (Submodule.mem_bot K).mp (hU0 ▸ ⟨z, hz, rfl⟩)
            rw [h0']; exact (hnF.sub s).zero_mem
          rw [inf_eq_left.mpr hker, Nat.sub_self]
        · rw [hEsub_eq ⊤ (by dsimp only [Esub]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])]
          have htop_c := hf_c ⟨hnE.p, Nat.lt_succ_self hnE.p⟩ s
          rw [hnE.top_eq] at htop_c
          rw [← htop_c]
          have hL : ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.1 < r.1),
              ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), g i j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), f lastI j := by
            rw [Finset.sum_eq_single (2 : Fin 3)]
            · simp [g]
            · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [g, hi]
            · intro hm; exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          have hR : ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < hnE.p),
              ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), f i j =
              ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), f lastI j := by
            rw [Finset.sum_eq_single lastI]
            · intro i _ hi
              have hilt : i.1 < rU.1 := by
                have := i.2; have hne : i.1 ≠ rU.1 := fun h => hi (Fin.ext (by rw [hlay2_eq]; exact h)); omega
              exact Finset.sum_eq_zero fun j _ => hlay2_top i hilt j
            · intro hm; exfalso; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastI.2⟩)
          rw [hL, hR]
      · refine le_trans ?_ hf_b
        have hL : ∑ i : Fin 3, ∑ j : Fin hnF.p, (g i j : ℝ) * Real.exp (2 * (a i - hnF.slope_val j)) =
            ∑ j : Fin hnF.p, (f lastI j : ℝ) * Real.exp (2 * (hnE.slope_val lastI - hnF.slope_val j)) := by
          rw [Finset.sum_eq_single (2 : Fin 3)]
          · simp [g, a, lastI]
          · intro i _ hi; exact Finset.sum_eq_zero fun j _ => by simp [g, hi]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hL]
        exact Finset.single_le_sum
          (f := fun i : Fin hnE.p => ∑ j : Fin hnF.p, (f i j : ℝ) * Real.exp (2 * (hnE.slope_val i - hnF.slope_val j)))
          (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
          (Finset.mem_univ lastI)
    -- Combine active + inactive slices into a single `3 × 3` array `G_act` with total extra `2 * p * v * ∑ (cU k - αU k)`!
    let g_all : ι → Fin 3 → Fin hnF.p → ℕ := fun l =>
      if hl : l ∈ actSet then g_act (eAct.symm ⟨l, hl⟩) else (hinact_bd l hl).choose
    let Gtot : Fin 3 → Fin hnF.p → ℕ := fun i j => ∑ l : ι, g_all l i j
    let posF : Fin hnF.p → Fin 3 := fun j =>
      ⟨Module.finrank K (hnF.sub j.castSucc), lt_of_lt_of_le
        (Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (Fin.castSucc_lt_succ (i := j))))
        (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnF.sub j.succ))⟩
    have hposF_inj : Function.Injective posF := fun j1 j2 heq => by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (show j1.castSucc < j2.castSucc from hlt))
        have hval := congrArg Fin.val heq; dsimp [posF] at hval; omega
      · have := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (show j2.castSucc < j1.castSucc from hgt))
        have hval := congrArg Fin.val heq; dsimp [posF] at hval; omega
    have hlayF_pos : ∀ j, layF (posF j) = j := fun j => by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := Submodule.finrank_mono (hnF.strictMono.monotone (show (layF (posF j)).succ ≤ j.castSucc from hlt))
        have h2 := hlayF_hi (posF j); dsimp only [posF] at h1 h2; omega
      · have h1 := Submodule.finrank_mono (hnF.strictMono.monotone (show j.succ ≤ (layF (posF j)).castSucc from hgt))
        have h2 : Module.finrank K (hnF.sub (layF (posF j)).castSucc) ≤ Module.finrank K (hnF.sub j.castSucc) := hlayF_lo (posF j)
        have h3 := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (Fin.castSucc_lt_succ (i := j)))
        omega
    let f_act : Fin 3 → Fin 3 → ℝ := fun i c =>
      if hc : ∃ j, posF j = c then (Gtot i hc.choose : ℝ) else 0
    have hG_plus_exc_le_T : (∑ i : Fin 3, ∑ c : Fin 3, f_act i c * (xVec i * yVec c)) +
        2 * p * v * ∑ k : Fin 3, (cU k - αU k) ≤ T := by
      have hF_img : ∀ hfn : Fin 3 → ℝ, (∀ c, (¬ ∃ j, posF j = c) → hfn c = 0) → ∑ c : Fin 3, hfn c = ∑ j : Fin hnF.p, hfn (posF j) :=
        fun hfn h0 => by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image posF))
            (fun c _ hc => h0 c (fun ⟨j, hj⟩ => hc (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)))]
          exact Finset.sum_image (fun _ _ _ _ h => hposF_inj h)
      have hact_rew : ∑ i : Fin 3, ∑ c : Fin 3, f_act i c * (xVec i * yVec c) =
          ∑ l : ι, ∑ i : Fin 3, ∑ j : Fin hnF.p, (g_all l i j : ℝ) * Real.exp (2 * (a i - hnF.slope_val j)) := by
        have h1 : ∀ i : Fin 3, ∑ c : Fin 3, f_act i c * (xVec i * yVec c) =
            ∑ j : Fin hnF.p, (Gtot i j : ℝ) * Real.exp (2 * (a i - hnF.slope_val j)) := fun i => by
          rw [hF_img _ fun c hc => by simp [f_act, hc]]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj := hposF_inj (⟨j, rfl⟩ : ∃ j', posF j' = posF j).choose_spec
          dsimp only [f_act, xVec, yVec, b]; rw [dif_pos ⟨j, rfl⟩, hj, hlayF_pos j, ← Real.exp_add]; congr 2; ring
        simp_rw [h1, Gtot, Nat.cast_sum, Finset.sum_mul]
        have hsw : ∀ i, ∑ j : Fin hnF.p, ∑ l : ι, (g_all l i j : ℝ) * Real.exp (2 * (a i - hnF.slope_val j)) =
            ∑ l : ι, ∑ j : Fin hnF.p, (g_all l i j : ℝ) * Real.exp (2 * (a i - hnF.slope_val j)) := fun _ => Finset.sum_comm
        simp_rw [hsw]; exact Finset.sum_comm
      rw [hact_rew, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ actSet)]
      have hact_f : Finset.univ.filter (· ∈ actSet) = actSet := by ext l; simp
      rw [hact_f]
      have hsum_act : (∑ l ∈ actSet, ∑ i : Fin 3, ∑ j : Fin hnF.p, (g_all l i j : ℝ) * Real.exp (2 * (a i - hnF.slope_val j))) +
          2 * p * v * ∑ k : Fin 3, (cU k - αU k) ≤
          ∑ l ∈ actSet, ∑ v_inf : InfinitePlace K, infWeight v_inf * frobNormSq (P.archOp v_inf (M l)) := by
        rw [← Finset.sum_coe_sort actSet, ← Finset.sum_coe_sort actSet]
        rw [← eAct.sum_comp (fun x : actSet => ∑ i : Fin 3, ∑ j : Fin hnF.p, (g_all x.1 i j : ℝ) * Real.exp (2 * (a i - hnF.slope_val j)))]
        rw [← eAct.sum_comp (fun x : actSet => ∑ v_inf : InfinitePlace K, infWeight v_inf * frobNormSq (P.archOp v_inf (M x.1)))]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        have hg_eq : g_all (eAct k).1 = g_act k := by dsimp only [g_all]; rw [dif_pos (eAct k).2]; simp
        rw [hg_eq]; exact hg_bd k
      have hsum_inact : ∑ l ∈ Finset.univ.filter (· ∉ actSet),
            ∑ i : Fin 3, ∑ j : Fin hnF.p, (g_all l i j : ℝ) * Real.exp (2 * (a i - hnF.slope_val j)) ≤
          ∑ l ∈ Finset.univ.filter (· ∉ actSet),
            ∑ v_inf : InfinitePlace K, infWeight v_inf * frobNormSq (P.archOp v_inf (M l)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hnot : l ∉ actSet := (Finset.mem_filter.mp hl).2
        have hg_eq : g_all l = (hinact_bd l hnot).choose := by dsimp only [g_all]; rw [dif_neg hnot]
        rw [hg_eq]; exact (hinact_bd l hnot).choose_spec.2
      have hT_split : (∑ l ∈ actSet, ∑ v_inf : InfinitePlace K, infWeight v_inf * frobNormSq (P.archOp v_inf (M l))) +
          (∑ l ∈ Finset.univ.filter (· ∉ actSet), ∑ v_inf : InfinitePlace K, infWeight v_inf * frobNormSq (P.archOp v_inf (M l))) = T := by
        conv_lhs => arg 1; rw [← hact_f]
        rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_comm]
        exact Finset.sum_congr rfl fun v_inf _ => (Finset.mul_sum _ _ _).symm
      linarith
    -- Check `C_act` of `f_act` at valid boundaries and invoke `hdim3_sbp f_act 0`!
    have hC_bdry : ∀ (r : Fin 4) (s_idx : Fin (hnF.p + 1)),
        let Esub : Submodule K (Fin 3 → K) :=
          if r.1 = 0 then ⊥
          else if r.1 = 1 then (if h01 : a 0 ≠ a 1 then hnE.sub (hjumpE 0 (by omega) h01).choose else ⊥)
          else if r.1 = 2 then U else ⊤
        (r.1 = 0 ∨ (r.1 = 1 ∧ a 0 ≠ a 1) ∨ r.1 = 2 ∨ r.1 = 3) →
        ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => i.1 < r.1),
          ∑ c ∈ Finset.univ.filter (fun c : Fin 3 => Module.finrank K (hnF.sub s_idx) ≤ c.1), f_act i c =
        ∑ l : ι, ((Module.finrank K Esub -
          Module.finrank K ↥(Esub ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s_idx)) : ℕ) : ℝ) := by
      intro r s_idx Esub hr_valid
      have hFf : ∀ j : Fin hnF.p, Module.finrank K (hnF.sub s_idx) ≤ (posF j).1 ↔ s_idx.1 ≤ j.1 := fun j => by
        dsimp only [posF]; constructor
        · intro hle; by_contra hlt; push Not at hlt
          have := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (show j.castSucc < s_idx from hlt)); omega
        · intro hle; exact Submodule.finrank_mono (hnF.strictMono.monotone (show s_idx ≤ j.castSucc from hle))
      have h1 : ∀ i : Fin 3, ∑ c ∈ Finset.univ.filter (fun c : Fin 3 => Module.finrank K (hnF.sub s_idx) ≤ c.1), f_act i c =
          ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s_idx.1 ≤ j.1), (Gtot i j : ℝ) := fun i => by
        let Sq := (Finset.univ.filter (fun j : Fin hnF.p => s_idx.1 ≤ j.1)).image posF
        have hsub : Sq ⊆ Finset.univ.filter (fun c : Fin 3 => Module.finrank K (hnF.sub s_idx) ≤ c.1) := fun c hc => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hFf j).mpr (Finset.mem_filter.mp hj).2⟩
        rw [← Finset.sum_subset hsub (fun c hc hnot => by
          dsimp only [f_act]; rw [dif_neg]; rintro ⟨j, rfl⟩
          exact hnot (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hFf j).mp (Finset.mem_filter.mp hc).2⟩, rfl⟩))]
        rw [Finset.sum_image (fun _ _ _ _ h => hposF_inj h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj := hposF_inj (⟨j, rfl⟩ : ∃ j', posF j' = posF j).choose_spec
        dsimp only [f_act]; rw [dif_pos ⟨j, rfl⟩, hj]
      simp_rw [h1, Gtot, Nat.cast_sum]
      have hsw : ∀ i, ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s_idx.1 ≤ j.1), ∑ l : ι, (g_all l i j : ℝ) =
          ∑ l : ι, ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s_idx.1 ≤ j.1), (g_all l i j : ℝ) := fun _ => Finset.sum_comm
      simp_rw [hsw]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [g_all]
      by_cases hl : l ∈ actSet
      · rw [dif_pos hl]
        have heq := hg_cum (eAct.symm ⟨l, hl⟩) r s_idx hr_valid
        have hl_eq : actIdx (eAct.symm ⟨l, hl⟩) = l := congrArg Subtype.val (eAct.apply_symm_apply ⟨l, hl⟩)
        rw [hl_eq] at heq; exact_mod_cast heq
      · rw [dif_neg hl]
        exact_mod_cast (hinact_bd l hl).choose_spec.1 r s_idx hr_valid
    have hbotF : Module.finrank K (hnF.sub 0) = 0 := by rw [hnF.bot_eq, finrank_bot]
    have htop3 : Module.finrank K (⊤ : Submodule K (Fin 3 → K)) = 3 := by rw [finrank_top, Module.finrank_fin_fun]
    have hEsub_sum : ∀ (E1 E2 : Submodule K (Fin 3 → K)) (s_idx : Fin (hnF.p + 1)), E1 = E2 →
        (∑ l : ι, ((Module.finrank K E1 - Module.finrank K ↥(E1 ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s_idx)) : ℕ) : ℝ)) =
        (∑ l : ι, ((Module.finrank K E2 - Module.finrank K ↥(E2 ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s_idx)) : ℕ) : ℝ)) := by
      rintro E1 E2 s_idx rfl; rfl
    have hsbp := hdim3_sbp f_act 0
      (by dsimp only; have h := hC_bdry 3 0 (Or.inr (Or.inr (Or.inr rfl)))
          rw [hEsub_sum _ ⊤ 0 (by simp), hbotF] at h
          change ∑ i with i.1 < 3, ∑ c with 0 ≤ c.1, f_act i c = _ at h; rw [h]
          have hc := (hcum_strict ⊤ (hnF.sub 0)).2.2 ⟨htop3, hbotF⟩; exact_mod_cast hc)
      (fun hne => by dsimp only; have h := hC_bdry 1 0 (Or.inr (Or.inl ⟨rfl, hne⟩))
                     rw [hEsub_sum _ (hnE.sub (hjumpE 0 (by omega) hne).choose) 0 (by simp [hne]), hbotF] at h
                     change ∑ i with i.1 < 1, ∑ c with 0 ≤ c.1, f_act i c = _ at h; rw [h]
                     have hr1 := (hjumpE 0 (by omega) hne).choose_spec
                     have hc := (hcum_strict (hnE.sub (hjumpE 0 (by omega) hne).choose) (hnF.sub 0)).1 ⟨by omega, by omega⟩
                     have hlhs : Module.finrank K (hnE.sub (hjumpE 0 (by omega) hne).choose) + 1 - Module.finrank K (hnF.sub 0) = 2 := by omega
                     rw [hlhs] at hc; exact_mod_cast hc)
      (fun _ => by dsimp only; have h := hC_bdry 2 0 (Or.inr (Or.inr (Or.inl rfl)))
                   rw [hEsub_sum _ U 0 (by simp), hbotF] at h
                   change ∑ i with i.1 < 2, ∑ c with 0 ≤ c.1, f_act i c = _ at h; rw [h, add_zero]
                   have hc := (hcum_strict U (hnF.sub 0)).1 ⟨by omega, by omega⟩
                   have hlhs : Module.finrank K U + 1 - Module.finrank K (hnF.sub 0) = 3 := by omega
                   rw [hlhs] at hc; exact_mod_cast hc)
      (fun hne => by dsimp only; obtain ⟨s_idx, hs⟩ := hjumpF 0 (by omega) hne
                     have h := hC_bdry 3 s_idx (Or.inr (Or.inr (Or.inr rfl)))
                     rw [hEsub_sum _ ⊤ s_idx (by simp), hs] at h
                     change ∑ i with i.1 < 3, ∑ c with 1 ≤ c.1, f_act i c = _ at h; rw [h]
                     have hc := (hcum_strict ⊤ (hnF.sub s_idx)).2.1 ⟨htop3, by omega, by omega⟩
                     have hlhs : 3 - Module.finrank K (hnF.sub s_idx) + 1 = 3 := by omega
                     rw [hlhs] at hc; exact_mod_cast hc)
      (fun hne => by dsimp only; obtain ⟨s_idx, hs⟩ := hjumpF 1 (by omega) hne
                     have h := hC_bdry 3 s_idx (Or.inr (Or.inr (Or.inr rfl)))
                     rw [hEsub_sum _ ⊤ s_idx (by simp), hs] at h
                     change ∑ i with i.1 < 3, ∑ c with 2 ≤ c.1, f_act i c = _ at h; rw [h]
                     have hc := (hcum_strict ⊤ (hnF.sub s_idx)).2.1 ⟨htop3, by omega, by omega⟩
                     have hlhs : 3 - Module.finrank K (hnF.sub s_idx) + 1 = 2 := by omega
                     rw [hlhs] at hc; exact_mod_cast hc)
      (fun ha hb => by dsimp only; obtain ⟨s_idx, hs⟩ := hjumpF 0 (by omega) hb
                       have h := hC_bdry 1 s_idx (Or.inr (Or.inl ⟨rfl, ha⟩))
                       rw [hEsub_sum _ (hnE.sub (hjumpE 0 (by omega) ha).choose) s_idx (by simp [ha]), hs] at h
                       change ∑ i with i.1 < 1, ∑ c with 1 ≤ c.1, f_act i c = _ at h; rw [h]
                       have hr1 := (hjumpE 0 (by omega) ha).choose_spec
                       have hc := (hcum_strict (hnE.sub (hjumpE 0 (by omega) ha).choose) (hnF.sub s_idx)).1 ⟨by omega, by omega⟩
                       have hlhs : Module.finrank K (hnE.sub (hjumpE 0 (by omega) ha).choose) + 1 - Module.finrank K (hnF.sub s_idx) = 1 := by omega
                       rw [hlhs] at hc; exact_mod_cast hc)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by dsimp [f_act]; split_ifs <;> positivity)
      (fun _ hb => by dsimp only; obtain ⟨s_idx, hs⟩ := hjumpF 0 (by omega) hb
                      have h := hC_bdry 2 s_idx (Or.inr (Or.inr (Or.inl rfl)))
                      rw [hEsub_sum _ U s_idx (by simp), hs] at h
                      change ∑ i with i.1 < 2, ∑ c with 1 ≤ c.1, f_act i c = _ at h; rw [h]
                      have hc := (hcum_strict U (hnF.sub s_idx)).1 ⟨by omega, by omega⟩
                      have hlhs : Module.finrank K U + 1 - Module.finrank K (hnF.sub s_idx) = 2 := by omega
                      rw [hlhs] at hc; exact_mod_cast hc)
      (fun _ hb => by dsimp only; obtain ⟨s_idx, hs⟩ := hjumpF 1 (by omega) hb
                      have h := hC_bdry 2 s_idx (Or.inr (Or.inr (Or.inl rfl)))
                      rw [hEsub_sum _ U s_idx (by simp), hs] at h
                      change ∑ i with i.1 < 2, ∑ c with 2 ≤ c.1, f_act i c = _ at h; rw [h]
                      have hc := (hcum_strict U (hnF.sub s_idx)).1 ⟨by omega, by omega⟩
                      have hlhs : Module.finrank K U + 1 - Module.finrank K (hnF.sub s_idx) = 1 := by omega
                      rw [hlhs] at hc; exact_mod_cast hc)
    -- Combine `hsbp`, `hG_plus_exc_le_T`, `hexcess_sum`, and `sqrt_u_excess_ineq hu1`!
    have hT_ge : p * ((4 / 3 : ℝ) * Real.sqrt u * v + w * y + u * v * y + v * w * y + 1 + 1) ≤ T := by
      have hsq := sqrt_u_excess_ineq hu1
      have h2max : 2 * max 0 ((3 / 4 : ℝ) * Real.log (4 / 3) - (1 / 4 : ℝ) * Real.log u) =
          max 0 ((3 / 2 : ℝ) * Real.log (4 / 3) - (1 / 2 : ℝ) * Real.log u) := by
        rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; congr 1 <;> ring
      have hmul_exc := mul_le_mul_of_nonneg_left hexcess_sum (by positivity : (0 : ℝ) ≤ 2 * p * v)
      have hmul_exc' : p * v * max 0 ((3 / 2 : ℝ) * Real.log (4 / 3) - (1 / 2 : ℝ) * Real.log u) ≤
          2 * p * v * ∑ k : Fin 3, (cU k - αU k) := by
        rw [← h2max]; linarith
      have hmul_sq := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ p * v)
      linarith
    -- Weighted AM–GM with weights `(2, 2, 3, 3, 1, 1) / 12` gives `T ≥ 3 * (64 / 9)^(1/3) > 9 / 2^(2/3)`!
    have ham := weighted_am_gm_6
      (a1 := (4 / 3 : ℝ) * Real.sqrt u * v) (a2 := w * y) (a3 := u * v * y) (a4 := v * w * y) (a5 := 1) (a6 := 1)
      (w1 := 1 / 6) (w2 := 1 / 6) (w3 := 1 / 4) (w4 := 1 / 4) (w5 := 1 / 12) (w6 := 1 / 12)
      (by positivity) (by positivity) (by positivity) (by positivity) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hprod_ge : (9 / (2 : ℝ) ^ ((2 : ℝ) / 3)) * p⁻¹ ≤
        ((4 / 3 : ℝ) * Real.sqrt u * v / (1 / 6)) ^ (1 / 6 : ℝ) *
        (w * y / (1 / 6)) ^ (1 / 6 : ℝ) *
        (u * v * y / (1 / 4)) ^ (1 / 4 : ℝ) *
        (v * w * y / (1 / 4)) ^ (1 / 4 : ℝ) *
        (1 / (1 / 12)) ^ (1 / 12 : ℝ) *
        (1 / (1 / 12)) ^ (1 / 12 : ℝ) := by
      -- Compare 12th powers!
      refine le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (by positivity) ?_
      have hr6 : ∀ z : ℝ, 0 < z → (z ^ (1 / 6 : ℝ)) ^ (12 : ℕ) = z ^ 2 := fun z hz => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]; norm_num
      have hr4 : ∀ z : ℝ, 0 < z → (z ^ (1 / 4 : ℝ)) ^ (12 : ℕ) = z ^ 3 := fun z hz => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]; norm_num
      have hr12 : ∀ z : ℝ, 0 < z → (z ^ (1 / 12 : ℝ)) ^ (12 : ℕ) = z := fun z hz => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]; norm_num
      have h2_12 : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (12 : ℕ) = 256 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [mul_pow, div_pow, h2_12, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        hr6 _ (by positivity), hr6 _ (by positivity), hr4 _ (by positivity),
        hr4 _ (by positivity), hr12 _ (by norm_num)]
      have hsqrt_u : Real.sqrt u ^ 2 = u := Real.sq_sqrt (by linarith)
      have hp12 : (p⁻¹) ^ 12 = u ^ 4 * v ^ 8 * w ^ 4 * y ^ 8 := by
        have h1 : (p ^ 3 * u * v ^ 2 * w * y ^ 2) ^ 4 = 1 := by rw [hp_id]; norm_num
        have hp12_eq : p ^ 12 * (u ^ 4 * v ^ 8 * w ^ 4 * y ^ 8) = 1 := by linear_combination h1
        rw [inv_pow]; exact (eq_inv_of_mul_eq_one_right hp12_eq).symm
      rw [hp12]
      have hRHS_eq : ((4 / 3 : ℝ) * Real.sqrt u * v / (1 / 6)) ^ 2 *
          (w * y / (1 / 6)) ^ 2 * (u * v * y / (1 / 4)) ^ 3 * (v * w * y / (1 / 4)) ^ 3 *
          (1 / (1 / 12)) * (1 / (1 / 12)) =
          (8 ^ 2 * 6 ^ 2 * 4 ^ 3 * 4 ^ 3 * 12 * 12 : ℝ) * (u ^ 4 * v ^ 8 * w ^ 5 * y ^ 8) := by
        have hsq1 : ((4 / 3 : ℝ) * Real.sqrt u * v / (1 / 6)) ^ 2 = 64 * u * v ^ 2 := by
          have : (4 / 3 : ℝ) * Real.sqrt u * v / (1 / 6) = 8 * Real.sqrt u * v := by ring
          rw [this, mul_pow, mul_pow, hsqrt_u]; ring
        rw [hsq1]; ring
      rw [hRHS_eq]
      have hw_ge : w ^ 4 ≤ w ^ 5 := by
        have hw4 : 0 ≤ w ^ 4 := pow_nonneg (by linarith) 4
        have h1 := mul_le_mul_of_nonneg_left hw1 hw4
        simpa [pow_succ] using h1
      have hconst_le : (9 : ℝ) ^ 12 / 256 ≤ 8 ^ 2 * 6 ^ 2 * 4 ^ 3 * 4 ^ 3 * 12 * 12 := by norm_num
      have hpos_m : 0 ≤ u ^ 4 * v ^ 8 * y ^ 8 := by positivity
      calc (9 : ℝ) ^ 12 / 256 * (u ^ 4 * v ^ 8 * w ^ 4 * y ^ 8)
          ≤ (8 ^ 2 * 6 ^ 2 * 4 ^ 3 * 4 ^ 3 * 12 * 12 : ℝ) * (u ^ 4 * v ^ 8 * w ^ 4 * y ^ 8) :=
            mul_le_mul_of_nonneg_right hconst_le (by positivity)
        _ ≤ (8 ^ 2 * 6 ^ 2 * 4 ^ 3 * 4 ^ 3 * 12 * 12 : ℝ) * (u ^ 4 * v ^ 8 * w ^ 5 * y ^ 8) := by
            have h1 := mul_le_mul_of_nonneg_left hw_ge (show (0 : ℝ) ≤ (8 ^ 2 * 6 ^ 2 * 4 ^ 3 * 4 ^ 3 * 12 * 12 : ℝ) * (u ^ 4 * v ^ 8 * y ^ 8) by positivity)
            linarith
    have hmul := mul_le_mul_of_nonneg_left (hprod_ge.trans ham) hp_pos.le
    have hcancel : p * (9 / (2 : ℝ) ^ ((2 : ℝ) / 3) * p⁻¹) = 9 / (2 : ℝ) ^ ((2 : ℝ) / 3) := by
      field_simp [hp_pos.ne']
    rw [hcancel] at hmul
    exact hmul.trans hT_ge

end Dim3RankSumGe6

end SharpOperatorGap
