import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import SharpOperatorGap.RealInequalities
import SharpOperatorGap.Algebraic
import SharpOperatorGap.NonArchMetric
import SharpOperatorGap.ArchMetric
import SharpOperatorGap.AdelicBundle
import SharpOperatorGap.SlopeProof
import SharpOperatorGap.MainTheorem
import SharpOperatorGap.WitnessesAndBonus
import SharpOperatorGap.LocalNormalForm

/-!
# Exact Families, All-Dimension `R = D + 1` Minimum, and Free-Lift Deficit Bounds

This file formalizes:
1. **Doubly-balanced archimedean capacity lemma** (`doubly_balanced_frob_lower_bound`,
   `doubly_balanced_qArch_eq`): if `∑ B_iᴴ B_i = ∑ B_i B_iᴴ = c I_D` (`c > 0`), then `q_v = √c`.
2. **Exact families (Proposition `prop:exact-families`)** over every number field `K`:
   - Odd skew cycles `oddCycle k` (`d = 2k + 1 ≥ 3`): strictly full, identically singular pencil,
     `qArch = √2`, `qFin = 1` (via the `2d × 2d` unimodular blow-up `B_d` with `det B_d = -1`),
     and `DB = (d / 2) * log 2`;
   - Golden-ratio triple `goldenTriple`: single-monomial determinant `z_0^3`, `¬ SatisfiesF`,
     `qFin = 1`, and `DB = (5 / 2) * log ((1 + √5) / 2)` (`exp(2 DB) = φ^5`);
   - Loop-augmented odd skew cycles `loopCycle k`: strictly full, single-monomial determinant
     `z_0 ∏ z_{2r}^2`, `qFin = 1`, and `exp(2 DB) = (1 + u)^d / (1 - u)` where `u^{k+1} + u = 1`.
3. **Exact `R = D + 1` strictly-full minimum in ALL dimensions `D ≥ 2`**:
   `simplexWitness D = (E_{11}, ..., E_{DD}, J_D)` achieves `DB = gMin D := log (D+1) - (D/2) log (1 + 1/D)`,
   and every strictly full `M` with `∑ rank (M i) = D + 1` satisfies `gMin D ≤ DB M`.
4. **Free-lift deficit bounds (Theorem E)**:
   - Universal moment & tangent-at-1 lower bound: `Q ≥ D / (D - 1)`, `M3 ≤ Q`,
     `y - log (1 + y) ≥ (1 - log 2) y^2 + (2 log 2 - 3/2) y^2 (y - 1)`, giving the universal
     deficit gap `(1 - log 2) * D / (D - 1)` for every balanced singular tuple in `D ≥ 2`;
   - Exact closed-form deficit `δ_N = log N - 2 (N - 1) log (1 - 1 / N) ≥ 3 log 2` for `N ≥ 2`;
   - Odd-dimensional rank-2 projection covering majorization `∑_{j < k+1} p_j ≤ k` and entropy
     lower bound `2 ∑ -(1 - p_j) log (1 - p_j) ≥ 3 log 2`;
   - Unitary skew-reduction for balanced full singular `3 × 3` tuples.
-/

namespace SharpOperatorGap

open Matrix Finset NumberField
open scoped ComplexOrder

/-! ## Section 1: Doubly-Balanced Archimedean Capacity Lemma -/

section DoublyBalanced

/-- **Doubly-balanced Frobenius lower bound**: if `B : ι → Mat_D(ℂ)` (`1 ≤ D`) satisfies
`∑_i B_iᴴ B_i = c I_D` and `∑_i B_i B_iᴴ = c I_D` (`c > 0`), then for all invertible
`H, G ∈ GL_D(ℂ)`, `c * D * ‖det(HG)‖^(2/D) ≤ ∑_i ‖H B_i G‖_F^2`. -/
theorem doubly_balanced_frob_lower_bound {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    (B : ι → Matrix (Fin D) (Fin D) ℂ) {c : ℝ} (hc : 0 < c)
    (hL : ∑ i : ι, (B i)ᴴ * B i = ((c : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)))
    (hR : ∑ i : ι, B i * (B i)ᴴ = ((c : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)))
    {H G : Matrix (Fin D) (Fin D) ℂ} (hH : IsUnit H.det) (hG : IsUnit G.det) :
    c * (D : ℝ) * ‖H.det * G.det‖ ^ ((2 : ℝ) / (D : ℝ)) ≤
      ∑ i : ι, frobNormSq (H * B i * G) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  let A : Matrix (Fin D) (Fin D) ℂ := Hᴴ * H
  let C : Matrix (Fin D) (Fin D) ℂ := G * Gᴴ
  have hA_pd : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_conjTranspose_mul_self H, fun x hx => ?_⟩
    have hHx : H *ᵥ x ≠ 0 := fun h0 => hx (by
      calc x = (H⁻¹ * H) *ᵥ x := by rw [Matrix.nonsing_inv_mul H hH, Matrix.one_mulVec]
        _ = H⁻¹ *ᵥ (H *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero])
    rw [dotProduct_conjTranspose_mul_self, dotProduct_star_self_eq_sum_sq]
    norm_cast
    obtain ⟨r, hr⟩ : ∃ r, (H *ᵥ x) r ≠ 0 := by
      by_contra hall; push Not at hall; exact hHx (by ext r; exact hall r)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨r, Finset.mem_univ r, sq_pos_of_pos (norm_pos_iff.mpr hr)⟩
  have hC_pd : C.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_mul_conjTranspose_self G, fun x hx => ?_⟩
    have hGx : Gᴴ *ᵥ x ≠ 0 := fun h0 => hx (by
      have hGu : IsUnit Gᴴ.det := by
        rw [Matrix.det_conjTranspose, isUnit_iff_ne_zero]
        exact (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hG.ne_zero
      calc x = (Gᴴ⁻¹ * Gᴴ) *ᵥ x := by rw [Matrix.nonsing_inv_mul Gᴴ hGu, Matrix.one_mulVec]
        _ = Gᴴ⁻¹ *ᵥ (Gᴴ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero])
    rw [dotProduct_mul_conjTranspose_self, dotProduct_star_self_eq_sum_sq]
    norm_cast
    obtain ⟨r, hr⟩ : ∃ r, (Gᴴ *ᵥ x) r ≠ 0 := by
      by_contra hall; push Not at hall; exact hGx (by ext r; exact hall r)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨r, Finset.mem_univ r, sq_pos_of_pos (norm_pos_iff.mpr hr)⟩
  obtain ⟨U, hU_def⟩ : ∃ U : Matrix (Fin D) (Fin D) ℂ,
      U = (hA_pd.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) := ⟨_, rfl⟩
  obtain ⟨V, hV_def⟩ : ∃ V : Matrix (Fin D) (Fin D) ℂ,
      V = (hC_pd.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) := ⟨_, rfl⟩
  obtain ⟨lam, hlam_def⟩ : ∃ lam : Fin D → ℝ, lam = hA_pd.isHermitian.eigenvalues := ⟨_, rfl⟩
  obtain ⟨mu, hmu_def⟩ : ∃ mu : Fin D → ℝ, mu = hC_pd.isHermitian.eigenvalues := ⟨_, rfl⟩
  have hlam_pos : ∀ r : Fin D, 0 < lam r := fun r => hlam_def ▸ hA_pd.eigenvalues_pos r
  have hmu_pos : ∀ s : Fin D, 0 < mu s := fun s => hmu_def ▸ hC_pd.eigenvalues_pos s
  have hU_l : Uᴴ * U = 1 := hU_def ▸ Unitary.coe_star_mul_self hA_pd.isHermitian.eigenvectorUnitary
  have hU_r : U * Uᴴ = 1 := hU_def ▸ Unitary.coe_mul_star_self hA_pd.isHermitian.eigenvectorUnitary
  have hV_l : Vᴴ * V = 1 := hV_def ▸ Unitary.coe_star_mul_self hC_pd.isHermitian.eigenvectorUnitary
  have hV_r : V * Vᴴ = 1 := hV_def ▸ Unitary.coe_mul_star_self hC_pd.isHermitian.eigenvectorUnitary
  have hA_sp : A = U * Matrix.diagonal (fun r => (lam r : ℂ)) * Uᴴ := by
    rw [hU_def, hlam_def]; exact spectral_theorem_eq hA_pd.isHermitian
  have hC_sp : C = V * Matrix.diagonal (fun s => (mu s : ℂ)) * Vᴴ := by
    rw [hV_def, hmu_def]; exact spectral_theorem_eq hC_pd.isHermitian
  have hA_det_eig : A.det = ∏ r : Fin D, (lam r : ℂ) := by
    rw [hlam_def]; exact hA_pd.isHermitian.det_eq_prod_eigenvalues
  have hC_det_eig : C.det = ∏ s : Fin D, (mu s : ℂ) := by
    rw [hmu_def]; exact hC_pd.isHermitian.det_eq_prod_eigenvalues
  let B' : ι → Matrix (Fin D) (Fin D) ℂ := fun i => Uᴴ * B i * V
  let W : Fin D × Fin D → ℝ := fun rs => (1 / c) * ∑ i : ι, ‖B' i rs.1 rs.2‖ ^ 2
  have hW_nn : ∀ rs, 0 ≤ W rs := fun rs =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hW_row : ∀ r : Fin D, ∑ s : Fin D, W (r, s) = 1 := by
    intro r
    have h1 : (∑ i : ι, B' i * (B' i)ᴴ) = (c : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      have hterm : ∀ i, B' i * (B' i)ᴴ = Uᴴ * (B i * (B i)ᴴ) * U := fun i => by
        dsimp only [B']
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc V Vᴴ, hV_r, Matrix.one_mul, ← Matrix.mul_assoc (B i),
          ← Matrix.mul_assoc Uᴴ]
      simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum, hR]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_l]
    have hdiag := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => (M r r).re) h1
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re] at hdiag
    have hrew : ((∑ i : ι, ∑ s : Fin D, B' i r s * star (B' i r s)).re) =
        ∑ s : Fin D, ∑ i : ι, ‖B' i r s‖ ^ 2 := by
      rw [Finset.sum_comm, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hrew] at hdiag
    dsimp only [W]
    rw [← Finset.mul_sum, hdiag, one_div, inv_mul_cancel₀ hc.ne']
  have hW_col : ∀ s : Fin D, ∑ r : Fin D, W (r, s) = 1 := by
    intro s
    have h1 : (∑ i : ι, (B' i)ᴴ * B' i) = (c : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      have hterm : ∀ i, (B' i)ᴴ * B' i = Vᴴ * ((B i)ᴴ * B i) * V := fun i => by
        dsimp only [B']
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
          ← Matrix.mul_assoc U Uᴴ, hU_r, Matrix.one_mul, ← Matrix.mul_assoc (B i)ᴴ,
          ← Matrix.mul_assoc Vᴴ]
      simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum, hL]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV_l]
    have hdiag := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => (M s s).re) h1
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_re] at hdiag
    have hrew : ((∑ i : ι, ∑ r : Fin D, star (B' i r s) * B' i r s).re) =
        ∑ r : Fin D, ∑ i : ι, ‖B' i r s‖ ^ 2 := by
      rw [Finset.sum_comm, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hrew] at hdiag
    dsimp only [W]
    rw [← Finset.mul_sum, hdiag, one_div, inv_mul_cancel₀ hc.ne']
  -- Compute `∑ i, frobNormSq (H * B i * G) = c * ∑ r, ∑ s, W (r, s) * (lam r * mu s)`!
  have hfrob_eq : ∑ i : ι, frobNormSq (H * B i * G) =
      c * ∑ rs : Fin D × Fin D, W rs * (lam rs.1 * mu rs.2) := by
    have hterm : ∀ i : ι, frobNormSq (H * B i * G) =
        ∑ r : Fin D, ∑ s : Fin D, ‖B' i r s‖ ^ 2 * (lam r * mu s) := by
      intro i
      rw [frobNormSq_eq_trace_re]
      have htr : ((H * B i * G)ᴴ * (H * B i * G)).trace =
          (Matrix.diagonal (fun r : Fin D => (lam r : ℂ)) * B' i *
            Matrix.diagonal (fun s : Fin D => (mu s : ℂ)) * (B' i)ᴴ).trace := by
        have hstep1 : (H * B i * G)ᴴ * (H * B i * G) = Gᴴ * ((B i)ᴴ * A * B i * G) := by
          dsimp only [A]
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
        have hstep2 : ((B i)ᴴ * A * B i * G) * Gᴴ = (B i)ᴴ * (A * B i * C) := by
          dsimp only [C]; simp only [Matrix.mul_assoc]
        have hstep3 : A * B i * C * (B i)ᴴ =
            U * (Matrix.diagonal (fun r => (lam r : ℂ)) * B' i *
              Matrix.diagonal (fun s => (mu s : ℂ)) * (B' i)ᴴ * Uᴴ) := by
          have hB'H : (B' i)ᴴ = Vᴴ * (B i)ᴴ * U := by
            dsimp only [B']
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [hA_sp, hC_sp, hB'H]
          dsimp only [B']
          simp only [Matrix.mul_assoc]
          rw [hU_r, Matrix.mul_one]
        calc ((H * B i * G)ᴴ * (H * B i * G)).trace
            = (Gᴴ * ((B i)ᴴ * A * B i * G)).trace := by rw [hstep1]
          _ = (((B i)ᴴ * A * B i * G) * Gᴴ).trace := Matrix.trace_mul_comm _ _
          _ = ((B i)ᴴ * (A * B i * C)).trace := by rw [hstep2]
          _ = (A * B i * C * (B i)ᴴ).trace := Matrix.trace_mul_comm _ _
          _ = (U * (Matrix.diagonal (fun r => (lam r : ℂ)) * B' i *
                Matrix.diagonal (fun s => (mu s : ℂ)) * (B' i)ᴴ * Uᴴ)).trace := by rw [hstep3]
          _ = ((Matrix.diagonal (fun r => (lam r : ℂ)) * B' i *
                Matrix.diagonal (fun s => (mu s : ℂ)) * (B' i)ᴴ) * (Uᴴ * U)).trace := by
                rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
          _ = _ := by rw [hU_l, Matrix.mul_one]
      rw [htr, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
      have h1 : (lam r : ℂ) * B' i r s * (mu s : ℂ) * star (B' i r s) =
          ((‖B' i r s‖ ^ 2 * (lam r * mu s) : ℝ) : ℂ) := by
        have h2 : (lam r : ℂ) * B' i r s * (mu s : ℂ) * star (B' i r s) =
            ((starRingEnd ℂ) (B' i r s) * B' i r s) * ((lam r : ℂ) * (mu s : ℂ)) := by
          rw [Complex.star_def]; ring
        rw [h2, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      rw [h1, Complex.ofReal_re]
    simp_rw [hterm]
    rw [Fintype.sum_prod_type]
    simp only [W, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    field_simp [hc.ne']
  -- Apply `weighted_jensen_log` with weights `W rs / D`!
  have hwt_sum : ∑ rs : Fin D × Fin D, W rs / (D : ℝ) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_div]
    have htot : ∑ r : Fin D, ∑ s : Fin D, W (r, s) = (D : ℝ) := by
      simp_rw [hW_row, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [htot, div_self hD_pos.ne']
  have hj := weighted_jensen_log Finset.univ (fun rs : Fin D × Fin D => W rs / (D : ℝ))
    (fun rs : Fin D × Fin D => lam rs.1 * mu rs.2)
    (fun rs _ => div_nonneg (hW_nn rs) hD_pos.le) hwt_sum
    (fun rs _ => mul_pos (hlam_pos rs.1) (hmu_pos rs.2))
  have hLHS_eq : ∑ rs : Fin D × Fin D, (W rs / (D : ℝ)) * Real.log (lam rs.1 * mu rs.2) =
      (2 / (D : ℝ)) * Real.log ‖H.det * G.det‖ := by
    have hsplit : ∑ rs : Fin D × Fin D, (W rs / (D : ℝ)) * Real.log (lam rs.1 * mu rs.2) =
        (1 / (D : ℝ)) * (∑ r : Fin D, Real.log (lam r)) + (1 / (D : ℝ)) * (∑ s : Fin D, Real.log (mu s)) := by
      have h1 : ∀ rs : Fin D × Fin D, (W rs / (D : ℝ)) * Real.log (lam rs.1 * mu rs.2) =
          (1 / (D : ℝ)) * (W rs * Real.log (lam rs.1)) + (1 / (D : ℝ)) * (W rs * Real.log (mu rs.2)) := fun rs => by
        rw [Real.log_mul (hlam_pos rs.1).ne' (hmu_pos rs.2).ne']; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · rw [Fintype.sum_prod_type]
        congr 1; refine Finset.sum_congr rfl fun r _ => by dsimp only; rw [← Finset.sum_mul, hW_row r, one_mul]
      · rw [Fintype.sum_prod_type, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun s _ => by dsimp only; rw [← Finset.sum_mul, hW_col s, one_mul]
    have hprod_lam : ∏ r : Fin D, lam r = ‖H.det‖ ^ 2 := by
      have h1 : A.det.re = ∏ r : Fin D, lam r := by rw [hA_det_eig, re_prod_ofReal]
      have h2 : A.det = ((‖H.det‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [A]; rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [← h1, h2, Complex.ofReal_re]
    have hprod_mu : ∏ s : Fin D, mu s = ‖G.det‖ ^ 2 := by
      have h1 : C.det.re = ∏ s : Fin D, mu s := by rw [hC_det_eig, re_prod_ofReal]
      have h2 : C.det = ((‖G.det‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [C]; rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]
      rw [← h1, h2, Complex.ofReal_re]
    have hH_pos : 0 < ‖H.det‖ := norm_pos_iff.mpr hH.ne_zero
    have hG_pos : 0 < ‖G.det‖ := norm_pos_iff.mpr hG.ne_zero
    have hlog_lam : ∑ r : Fin D, Real.log (lam r) = 2 * Real.log ‖H.det‖ := by
      rw [← Real.log_prod fun r _ => (hlam_pos r).ne', hprod_lam, Real.log_pow]; push_cast; ring
    have hlog_mu : ∑ s : Fin D, Real.log (mu s) = 2 * Real.log ‖G.det‖ := by
      rw [← Real.log_prod fun s _ => (hmu_pos s).ne', hprod_mu, Real.log_pow]; push_cast; ring
    rw [hsplit, hlog_lam, hlog_mu, norm_mul, Real.log_mul hH_pos.ne' hG_pos.ne']; ring
  have hRHS_eq : ∑ rs : Fin D × Fin D, (W rs / (D : ℝ)) * (lam rs.1 * mu rs.2) =
      (∑ i : ι, frobNormSq (H * B i * G)) / (c * (D : ℝ)) := by
    rw [hfrob_eq]
    have hpull : ∑ rs : Fin D × Fin D, (W rs / (D : ℝ)) * (lam rs.1 * mu rs.2) =
        (∑ rs : Fin D × Fin D, W rs * (lam rs.1 * mu rs.2)) / (D : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun rs _ => by ring
    rw [hpull, mul_div_mul_left _ _ hc.ne']
  rw [hLHS_eq, hRHS_eq] at hj
  have hHG_pos : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
  have hsum_pos : 0 < ∑ i : ι, frobNormSq (H * B i * G) := by
    have hpos_div : 0 < (∑ i : ι, frobNormSq (H * B i * G)) / (c * (D : ℝ)) := by
      rw [← hRHS_eq]
      by_contra hle; push Not at hle
      have h0 : ∑ rs : Fin D × Fin D, (W rs / (D : ℝ)) * (lam rs.1 * mu rs.2) = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun rs _ => mul_nonneg (div_nonneg (hW_nn rs) hD_pos.le)
          (mul_pos (hlam_pos rs.1) (hmu_pos rs.2)).le)
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun rs _ =>
        mul_nonneg (div_nonneg (hW_nn rs) hD_pos.le) (mul_pos (hlam_pos rs.1) (hmu_pos rs.2)).le).mp h0
      have hW0 : ∑ rs : Fin D × Fin D, W rs / (D : ℝ) = 0 := Finset.sum_eq_zero fun rs _ =>
        (mul_eq_zero.mp (hall0 rs (Finset.mem_univ rs))).resolve_right (mul_pos (hlam_pos rs.1) (hmu_pos rs.2)).ne'
      linarith
    exact (div_pos_iff_of_pos_right (mul_pos hc hD_pos)).mp hpos_div
  have hexp := Real.exp_le_exp.mpr hj
  rw [Real.exp_log (div_pos hsum_pos (mul_pos hc hD_pos)),
    ← Real.log_rpow hHG_pos, Real.exp_log (Real.rpow_pos_of_pos hHG_pos _)] at hexp
  exact (le_div_iff₀ (mul_pos hc hD_pos)).mp hexp |>.trans_eq' (by ring)

/-- **Exact archimedean capacity of doubly balanced tuples**:
if `∑ (M_i)_vᴴ (M_i)_v = ∑ (M_i)_v (M_i)_vᴴ = c I_D` (`c > 0`), then `qArch v M = √c`. -/
theorem doubly_balanced_qArch_eq {K : Type} [Field K] [NumberField K]
    {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    (v : InfinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K) {c : ℝ} (hc : 0 < c)
    (hL : ∑ i : ι, ((M i).map v.embedding)ᴴ * (M i).map v.embedding =
      ((c : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)))
    (hR : ∑ i : ι, (M i).map v.embedding * ((M i).map v.embedding)ᴴ =
      ((c : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ))) :
    qArch v M = Real.sqrt c := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  apply le_antisymm
  · have h1 := qArch_le v M (H := 1) (G := 1)
      (by rw [Matrix.det_one]; exact isUnit_one) (by rw [Matrix.det_one]; exact isUnit_one)
    refine h1.trans_eq ?_
    unfold archObj
    have hfrob : ∑ i : ι, frobNormSq ((1 : Matrix (Fin D) (Fin D) ℂ) * (M i).map v.embedding * 1) = c * (D : ℝ) := by
      simp_rw [Matrix.one_mul, Matrix.mul_one, frobNormSq_eq_trace_re]
      rw [← Complex.re_sum, ← Matrix.trace_sum, hL, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      simp [mul_comm]
    rw [hfrob, mul_div_cancel_right₀ _ hD_pos.ne', Matrix.det_one, mul_one, norm_one, Real.one_rpow, mul_one]
  · refine (le_qArch_iff v M (Real.sqrt c)).mpr fun H G hH hG => ?_
    unfold archObj
    have hlb := doubly_balanced_frob_lower_bound hD (fun i => (M i).map v.embedding) hc hL hR hH hG
    have hHG_pos : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
    have hdiv : c * ‖H.det * G.det‖ ^ ((2 : ℝ) / (D : ℝ)) ≤
        (∑ i : ι, frobNormSq (H * (M i).map v.embedding * G)) / (D : ℝ) := by
      rw [le_div_iff₀ hD_pos]; linarith
    have hrt := Real.sqrt_le_sqrt hdiv
    rw [Real.sqrt_mul hc.le, Real.sqrt_eq_rpow (‖H.det * G.det‖ ^ ((2 : ℝ) / (D : ℝ))),
      ← Real.rpow_mul hHG_pos.le] at hrt
    have hmul := mul_le_mul_of_nonneg_right hrt (Real.rpow_nonneg hHG_pos.le (-(1 : ℝ) / (D : ℝ)))
    have hcancel : ‖H.det * G.det‖ ^ ((2 : ℝ) / (D : ℝ) * (1 / 2)) *
        ‖H.det * G.det‖ ^ (-(1 : ℝ) / (D : ℝ)) = 1 := by
      rw [← Real.rpow_add hHG_pos]
      have : (2 : ℝ) / (D : ℝ) * (1 / 2) + -(1 : ℝ) / (D : ℝ) = 0 := by ring
      rw [this, Real.rpow_zero]
    rwa [mul_assoc, hcancel, mul_one] at hmul

end DoublyBalanced

/-! ## Section 2: Odd Skew Cycles `C_d`, Golden-Ratio Triple `G_3`, and Loop-Augmented Cycles `M^{(d)}` -/

section ExactFamilies

/-- Helper: strict fullness descends from any field extension `f : F →+* E`. -/
lemma isStrictlyFull_of_isStrictlyFull_map {F E : Type*} [Field F] [Field E] (f : F →+* E)
    {D : ℕ} {ι : Type*} [Fintype ι] {M : ι → Matrix (Fin D) (Fin D) F}
    (hstrict : IsStrictlyFull (fun i => (M i).map f)) :
    IsStrictlyFull M := by
  classical
  have hfull : IsFull M := isFull_of_isFull_map f hstrict.1
  refine ⟨hfull, fun U hU0 hUtop => ?_⟩
  obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, r = Module.finrank F U := ⟨_, rfl⟩
  have hr_pos : 0 < r := hr_eq.symm ▸ Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hU0)
  have hr_lt : r < D := by
    have hle : r ≤ D := by rw [hr_eq]; simpa using Submodule.finrank_le U
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact absurd (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, Fintype.card_fin, ← hr_eq]; exact heq)) hUtop
    · exact hlt
  obtain ⟨B, hB_range, hB_inj⟩ : ∃ B : Matrix (Fin D) (Fin r) F,
      LinearMap.range (Matrix.toLin' B) = U ∧ Function.Injective (Matrix.toLin' B) := by
    let bU := (Module.finBasis F U).reindex (finCongr hr_eq.symm)
    let B₀ : Matrix (Fin D) (Fin r) F := Matrix.of fun p j => (bU j : Fin D → F) p
    refine ⟨B₀, ?_, ?_⟩
    · apply le_antisymm
      · rintro _ ⟨c, rfl⟩
        have hmem : Matrix.toLin' B₀ c = ∑ j : Fin r, c j • (bU j : Fin D → F) := by
          ext p; rw [Matrix.toLin'_apply]
          simp [B₀, Matrix.mulVec, dotProduct, mul_comm]
        rw [hmem]
        exact Submodule.sum_mem U fun j _ => U.smul_mem _ (bU j).2
      · intro u hu
        refine ⟨bU.repr ⟨u, hu⟩, ?_⟩
        ext p
        have hsr : (∑ j : Fin r, (bU.repr ⟨u, hu⟩) j • (bU j : Fin D → F)) p = u p := by
          have h := congrArg (fun z : U => (z : Fin D → F) p) (bU.sum_repr ⟨u, hu⟩)
          rwa [Submodule.coe_sum] at h
        rw [← hsr, Matrix.toLin'_apply]
        simp only [B₀, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hy
      have h0 : ∑ j : Fin r, y j • (bU j : U) = 0 := by
        apply Subtype.ext; ext p
        have hp := congrFun hy p
        simpa [B₀, Matrix.mulVec, dotProduct, mul_comm] using hp
      exact funext (Fintype.linearIndependent_iff.mp bU.linearIndependent y h0)
  obtain ⟨UE, hUE_def⟩ : ∃ UE : Submodule E (Fin D → E), UE = LinearMap.range (Matrix.toLin' (B.map f)) := ⟨_, rfl⟩
  have hBE_inj : Function.Injective (Matrix.toLin' (B.map f)) := by
    -- Left inverse of `B` over `F` maps via `f` to a left inverse of `B.map f`!
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' B)
      (LinearMap.ker_eq_bot.mpr hB_inj)
    let P : Matrix (Fin r) (Fin D) F := LinearMap.toMatrix' g
    have hPB : P * B = 1 := by
      ext i j
      have h1 := congrFun (LinearMap.congr_fun hg (Pi.single j (1 : F))) i
      have hg_mat : g (B *ᵥ Pi.single j 1) = P *ᵥ (B *ᵥ Pi.single j 1) :=
        (LinearMap.congr_fun (Matrix.toLin'_toMatrix' g) _).symm
      rw [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply, hg_mat,
        Matrix.mulVec_mulVec] at h1
      have hcol : ((P * B) *ᵥ Pi.single j (1 : F)) i = (P * B) i j := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol, Pi.single_apply] at h1
      simpa [Matrix.one_apply, eq_comm] using h1
    have hPBE : P.map f * B.map f = 1 := by
      rw [← Matrix.map_mul, hPB, Matrix.map_one f (map_zero f) (map_one f)]
    intro x y hxy
    have h1 := congrArg (P.map f *ᵥ ·) hxy
    change P.map f *ᵥ (B.map f *ᵥ x) = P.map f *ᵥ (B.map f *ᵥ y) at h1
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPBE, Matrix.one_mulVec, Matrix.one_mulVec] at h1
  have hUE_dim : Module.finrank E UE = r := by
    rw [hUE_def]; exact (LinearMap.finrank_range_of_inj hBE_inj).trans (by simp)
  have hUE_ne0 : UE ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hUE_dim; omega
  have hUE_netop : UE ≠ ⊤ := fun htop => by
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hUE_dim; omega
  have hltE := hstrict.2 UE hUE_ne0 hUE_netop
  rw [hUE_dim] at hltE
  -- Compare `imageSpan (M.map f) UE` with `imageSpan M U` via a stacked matrix `S`!
  obtain ⟨S, hS_def⟩ : ∃ S : Matrix (Fin D) (ι × Fin r) F, S = fun p ij => (M ij.1 * B) p ij.2 := ⟨_, rfl⟩
  have hW_eq : imageSpan M U = LinearMap.range (Matrix.toLin' S) := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      rintro y ⟨u, hu, rfl⟩
      rw [← hB_range] at hu
      rcases hu with ⟨c, rfl⟩
      refine ⟨fun ij => if ij.1 = i then c ij.2 else 0, ?_⟩
      ext p
      rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hS_def]
        simp only [↓reduceIte, Matrix.mulVec, dotProduct, Matrix.mul_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      · intro i' _ hi'; exact Finset.sum_eq_zero fun j _ => by simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    · rintro y ⟨z, rfl⟩
      have hdecomp : S *ᵥ z = ∑ i : ι, M i *ᵥ (B *ᵥ fun j => z (i, j)) := by
        ext p
        rw [hS_def]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
          Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      change S *ᵥ z ∈ imageSpan M U
      rw [hdecomp]
      refine Submodule.sum_mem _ fun i _ => le_iSup (fun j => Submodule.map (Matrix.toLin' (M j)) U) i ?_
      refine ⟨B *ᵥ (fun j => z (i, j)), ?_, rfl⟩
      rw [← hB_range]
      exact ⟨fun j => z (i, j), rfl⟩
  let eIdx : Fin (Fintype.card (ι × Fin r)) ≃ (ι × Fin r) := (Fintype.equivFin (ι × Fin r)).symm
  let S' : Matrix (Fin D) (Fin (Fintype.card (ι × Fin r))) F := S.submatrix id eIdx
  have hS'_rank : S'.rank = Module.finrank F (imageSpan M U) := by
    have hr : LinearMap.range S'.mulVecLin = LinearMap.range (Matrix.toLin' S) := by
      ext v; constructor
      · rintro ⟨x, rfl⟩
        refine ⟨x ∘ eIdx.symm, ?_⟩
        ext p; simp only [S', Matrix.mulVecLin_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Matrix.submatrix_apply, id_eq]
        rw [← eIdx.sum_comp]; simp
      · rintro ⟨x, rfl⟩
        refine ⟨x ∘ eIdx, ?_⟩
        ext p; simp only [S', Matrix.mulVecLin_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          Matrix.submatrix_apply, id_eq]
        rw [← eIdx.sum_comp]; simp
    change Module.finrank F (LinearMap.range S'.mulVecLin) = _
    rw [hr, hW_eq]
  have himE_le : imageSpan (fun i => (M i).map f) UE ≤ LinearMap.range (S'.map f).mulVecLin := by
    rw [hUE_def]
    refine iSup_le fun i => ?_
    rintro y ⟨u, ⟨c, rfl⟩, rfl⟩
    refine ⟨fun t => if (eIdx t).1 = i then c (eIdx t).2 else 0, ?_⟩
    ext p
    simp only [Matrix.mulVecLin_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      S', Matrix.submatrix_apply, id_eq]
    rw [eIdx.sum_comp (fun ik => f (S p ik) * (if ik.1 = i then c ik.2 else 0))]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      have hSmap : ∀ j : Fin r, f (S p (i, j)) = ∑ k : Fin D, f (M i p k) * f (B k j) := fun j => by
        rw [hS_def]; dsimp only; rw [Matrix.mul_apply, map_sum]
        exact Finset.sum_congr rfl fun k _ => map_mul f _ _
      simp_rw [hSmap, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    · intro i' _ hi'; exact Finset.sum_eq_zero fun j _ => by simp [hi']
    · intro h; exact absurd (Finset.mem_univ i) h
  have h2 : Module.finrank E (imageSpan (fun i => (M i).map f) UE) ≤ (S'.map f).rank :=
    Submodule.finrank_mono himE_le
  rw [rank_map_eq_of_ringHom f S', hS'_rank] at h2
  rw [← hr_eq]
  exact lt_of_lt_of_le hltE h2

/-- Cyclic predecessor-successor helper on `Fin (2k + 1)`. -/
private lemma fin_pred_next (k : ℕ) (r : Fin (2 * k + 1)) :
    (⟨(((r.1 + 2 * k) % (2 * k + 1)) + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = r := by
  ext
  dsimp only
  rw [Nat.mod_add_mod, show r.1 + 2 * k + 1 = r.1 + (2 * k + 1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt r.2]

private lemma fin_next_pred (k : ℕ) (r : Fin (2 * k + 1)) :
    (⟨(((r.1 + 1) % (2 * k + 1)) + 2 * k) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = r := by
  ext
  dsimp only
  rw [Nat.mod_add_mod, show r.1 + 1 + 2 * k = r.1 + (2 * k + 1) by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt r.2]

/-- Odd skew cycle `C_d` (`d = 2k + 1`, `j : Fin (2k + 1)`):
`S_j = E_{j, j+1} - E_{j+1, j}` with indices modulo `2k + 1`. -/
def oddCycle {R : Type*} [Ring R] (k : ℕ) :
    Fin (2 * k + 1) → Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) R :=
  fun j =>
    let j1 : Fin (2 * k + 1) := ⟨(j.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    Matrix.single j j1 1 - Matrix.single j1 j 1

lemma oddCycle_transpose {R : Type*} [Ring R] (k : ℕ) (j : Fin (2 * k + 1)) :
    (oddCycle (R := R) k j)ᵀ = -oddCycle (R := R) k j := by
  ext r c
  let j1 : Fin (2 * k + 1) := ⟨(j.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  simp only [oddCycle, Matrix.transpose_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.single, Matrix.of_apply]
  change (if j = c ∧ j1 = r then (1 : R) else 0) - (if j1 = c ∧ j = r then 1 else 0) =
    -((if j = r ∧ j1 = c then 1 else 0) - (if j1 = r ∧ j = c then 1 else 0))
  by_cases h1 : j = r <;> by_cases h2 : j1 = c <;> by_cases h3 : j = c <;> by_cases h4 : j1 = r <;>
    simp [h1, h2, h3, h4, eq_comm]

/-- Every odd skew cycle `C_{2k+1}` has identically singular determinant pencil over any
commutative ring with `2` a non-zero-divisor (in particular any characteristic-0 field or `ℤ`). -/
theorem oddCycle_singular_pencil {F : Type*} [Field F] [CharZero F] (k : ℕ)
    (z : Fin (2 * k + 1) → F) :
    (∑ j : Fin (2 * k + 1), z j • oddCycle (R := F) k j).det = 0 := by
  let A := ∑ j : Fin (2 * k + 1), z j • oddCycle (R := F) k j
  have hskew : Aᵀ = -A := by
    dsimp only [A]
    rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.transpose_smul, oddCycle_transpose, smul_neg]
  have hdet := congrArg Matrix.det hskew
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin] at hdet
  have hodd : (-1 : F) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hodd, neg_one_mul] at hdet
  have h2 : (2 : F) * A.det = 0 := by linear_combination hdet
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Explicit diagonal formula for `S_jᴴ * S_j` and `S_j * S_jᴴ` on `oddCycle k` (`k ≥ 1`). -/
lemma oddCycle_sq_diag (k : ℕ) (hk : 1 ≤ k) (j : Fin (2 * k + 1)) :
    let j1 : Fin (2 * k + 1) := ⟨(j.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    (oddCycle (R := ℂ) k j)ᴴ * oddCycle (R := ℂ) k j =
      Matrix.diagonal (fun r => if r = j ∨ r = j1 then (1 : ℂ) else 0) ∧
    oddCycle (R := ℂ) k j * (oddCycle (R := ℂ) k j)ᴴ =
      Matrix.diagonal (fun r => if r = j ∨ r = j1 then (1 : ℂ) else 0) := by
  intro j1
  have hne : j ≠ j1 := by
    intro h
    have hval := congrArg Fin.val h
    dsimp only [j1] at hval
    have : (j.1 + 1) % (2 * k + 1) ≠ j.1 := by
      by_cases hlast : j.1 + 1 < 2 * k + 1
      · rw [Nat.mod_eq_of_lt hlast]; omega
      · have hj : j.1 = 2 * k := by omega
        rw [hj, Nat.mod_self]; omega
    exact this hval.symm
  have hH : (oddCycle (R := ℂ) k j)ᴴ = -oddCycle (R := ℂ) k j := by
    ext r c
    simp only [oddCycle, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.neg_apply,
      Matrix.single, Matrix.of_apply, star_sub]
    change star (if j = c ∧ j1 = r then (1 : ℂ) else 0) - star (if j1 = c ∧ j = r then 1 else 0) =
      -((if j = r ∧ j1 = c then 1 else 0) - (if j1 = r ∧ j = c then 1 else 0))
    by_cases h1 : j = r <;> by_cases h2 : j1 = c <;> by_cases h3 : j = c <;> by_cases h4 : j1 = r <;>
      simp [h1, h2, h3, h4, eq_comm]
  have hprod : (-oddCycle (R := ℂ) k j) * oddCycle (R := ℂ) k j =
      Matrix.diagonal (fun r => if r = j ∨ r = j1 then (1 : ℂ) else 0) := by
    ext r c
    rw [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    have hterm : ∀ x : Fin (2 * k + 1), oddCycle (R := ℂ) k j r x * oddCycle (R := ℂ) k j x c =
        if r = j ∧ x = j1 ∧ c = j then -1
        else if r = j1 ∧ x = j ∧ c = j1 then -1
        else 0 := fun x => by
      simp only [oddCycle, Matrix.sub_apply, Matrix.single, Matrix.of_apply]
      change ((if j = r ∧ j1 = x then (1 : ℂ) else 0) - (if j1 = r ∧ j = x then 1 else 0)) *
          ((if j = x ∧ j1 = c then 1 else 0) - (if j1 = x ∧ j = c then 1 else 0)) = _
      by_cases h1 : r = j <;> by_cases h2 : x = j1 <;> by_cases h3 : r = j1 <;>
        by_cases h4 : x = j <;> by_cases h5 : c = j <;> by_cases h6 : c = j1 <;>
        simp [h1, h2, h3, h4, h5, h6, hne, hne.symm, eq_comm (a := j), eq_comm (a := j1)]
    simp_rw [hterm]
    by_cases hrj : r = j
    · rw [hrj, Finset.sum_eq_single j1]
      · by_cases hjc : j = c <;> simp [hjc, hne, hne.symm, eq_comm (a := c)]
      · intro x _ hx; simp [hx, hne]
      · intro h; exact absurd (Finset.mem_univ j1) h
    · by_cases hrj1 : r = j1
      · rw [hrj1, Finset.sum_eq_single j]
        · by_cases hj1c : j1 = c <;> simp [hj1c, hne, hne.symm, eq_comm (a := c)]
        · intro x _ hx; simp [hx, hne.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      · have h0 : ∑ x : Fin (2 * k + 1), (if r = j ∧ x = j1 ∧ c = j then (-1 : ℂ)
            else if r = j1 ∧ x = j ∧ c = j1 then -1 else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [hrj, hrj1]
        rw [h0, neg_zero]
        by_cases hrc : r = c
        · subst hrc; simp [hrj, hrj1]
        · simp [hrc]
  refine ⟨by rw [hH]; exact hprod, by rw [hH, Matrix.mul_neg, ← Matrix.neg_mul]; exact hprod⟩

lemma oddCycle_doubly_balanced (k : ℕ) (hk : 1 ≤ k) :
    (∑ j : Fin (2 * k + 1), (oddCycle (R := ℂ) k j)ᴴ * oddCycle (R := ℂ) k j =
      ((2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ)) ∧
    (∑ j : Fin (2 * k + 1), oddCycle (R := ℂ) k j * (oddCycle (R := ℂ) k j)ᴴ =
      ((2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ)) := by
  have h1 : ∀ r : Fin (2 * k + 1),
      ∑ j : Fin (2 * k + 1),
        (if r = j ∨ r = ⟨(j.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ then (1 : ℂ) else 0) = 2 := by
    intro r
    let rprev : Fin (2 * k + 1) := ⟨(r.1 + 2 * k) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
    have hr_ne : r ≠ rprev := by
      intro h
      have hval := congrArg Fin.val h
      dsimp only [rprev] at hval
      have : (r.1 + 2 * k) % (2 * k + 1) ≠ r.1 := by
        by_cases hr0 : r.1 = 0
        · rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · have h1 : r.1 + 2 * k = (2 * k + 1) + (r.1 - 1) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      exact this hval.symm
    have hiff : ∀ j : Fin (2 * k + 1),
        (r = j ∨ r = ⟨(j.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩) ↔ j = r ∨ j = rprev := by
      intro j
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · right; ext; dsimp only [rprev]
          have hval := congrArg Fin.val h; dsimp at hval
          by_cases hlt : j.1 + 1 < 2 * k + 1
          · rw [Nat.mod_eq_of_lt hlt] at hval
            have h2 : r.1 + 2 * k = (2 * k + 1) + j.1 := by omega
            rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · have hj : j.1 = 2 * k := by omega
            rw [hj, Nat.mod_self] at hval
            rw [hval, zero_add, Nat.mod_eq_of_lt (by omega), hj]
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · right; exact (fin_pred_next k r).symm
    simp_rw [hiff]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    have hfilt : Finset.univ.filter (fun j : Fin (2 * k + 1) => j = r ∨ j = rprev) = {r, rprev} := by
      ext j; simp
    rw [hfilt, Finset.card_pair hr_ne]; norm_num
  have hL : ∑ j : Fin (2 * k + 1), (oddCycle (R := ℂ) k j)ᴴ * oddCycle (R := ℂ) k j =
      ((2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ) := by
    have hsq : ∀ j, (oddCycle (R := ℂ) k j)ᴴ * oddCycle (R := ℂ) k j =
        Matrix.diagonal (fun r => if r = j ∨ r = ⟨(j.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ then (1 : ℂ) else 0) :=
      fun j => (oddCycle_sq_diag k hk j).1
    simp_rw [hsq]
    ext r c
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hrc : r = c
    · subst hrc; simp only [↓reduceIte, mul_one]; exact h1 r
    · simp [hrc]
  have hR : ∑ j : Fin (2 * k + 1), oddCycle (R := ℂ) k j * (oddCycle (R := ℂ) k j)ᴴ =
      ((2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ) := by
    have hsq : ∀ j, oddCycle (R := ℂ) k j * (oddCycle (R := ℂ) k j)ᴴ =
        (oddCycle (R := ℂ) k j)ᴴ * oddCycle (R := ℂ) k j := fun j =>
      (oddCycle_sq_diag k hk j).2.trans (oddCycle_sq_diag k hk j).1.symm
    simp_rw [hsq]; exact hL
  exact ⟨hL, hR⟩

/-- Exact archimedean capacity `qArch v (oddCycle k) = √2` for every odd `d = 2k + 1 ≥ 3`. -/
theorem oddCycle_qArch_eq {K : Type} [Field K] [NumberField K] (k : ℕ) (hk : 1 ≤ k)
    (v : InfinitePlace K) :
    qArch v (oddCycle (R := K) k) = Real.sqrt 2 := by
  have hmap : ∀ j, (oddCycle (R := K) k j).map v.embedding = oddCycle (R := ℂ) k j := fun j => by
    ext r c
    simp only [oddCycle, Matrix.map_apply, Matrix.sub_apply, Matrix.single, Matrix.of_apply, map_sub]
    split_ifs <;> simp
  have ⟨hL, hR⟩ := oddCycle_doubly_balanced k hk
  refine doubly_balanced_qArch_eq (by omega) v (oddCycle (R := K) k) two_pos ?_ ?_
  · simp_rw [hmap]; exact hL
  · simp_rw [hmap]; exact hR

/-- Helper: every subspace `U ≤ ℂ^d` admits an orthogonal projection matrix `P ∈ Mat_d(ℂ)`. -/
lemma exists_orthProj_of_submodule {d : ℕ} (U : Submodule ℂ (Fin d → ℂ)) :
    ∃ P : Matrix (Fin d) (Fin d) ℂ,
      Pᴴ = P ∧ P * P = P ∧ P.trace = (Module.finrank ℂ U : ℂ) ∧
      (∀ x : Fin d → ℂ, P *ᵥ x ∈ U) ∧ (∀ u ∈ U, P *ᵥ u = u) := by
  set r := Module.finrank ℂ U
  let bU := Module.finBasis ℂ U
  let B_U : Matrix (Fin d) (Fin r) ℂ := fun p a => (bU a : Fin d → ℂ) p
  have hBU_inj : Function.Injective (Matrix.toLin' B_U) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy; rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hy
    have h0 : ∑ a : Fin r, y a • (bU a : U) = 0 := by
      apply Subtype.ext; ext p
      have hp := congrFun hy p; simpa [B_U, Matrix.mulVec, dotProduct, mul_comm] using hp
    exact funext (Fintype.linearIndependent_iff.mp bU.linearIndependent y h0)
  obtain ⟨C_U, hCU_u, hQU_orth, _, _⟩ := exists_orthonormal_basis_cols hBU_inj
  let Q_U := B_U * C_U
  let P_U : Matrix (Fin d) (Fin d) ℂ := Q_U * Q_Uᴴ
  refine ⟨P_U, ?_, ?_, ?_, ?_, ?_⟩
  · simp [P_U, Matrix.conjTranspose_mul]
  · dsimp only [P_U]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q_Uᴴ Q_U, hQU_orth, Matrix.one_mul]
  · dsimp only [P_U]; rw [Matrix.trace_mul_comm, hQU_orth, Matrix.trace_one, Fintype.card_fin]
  · intro x
    have h1 : P_U *ᵥ x = B_U *ᵥ (C_U *ᵥ (Q_Uᴴ *ᵥ x)) := by
      dsimp only [P_U, Q_U]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [h1]
    have h2 : B_U *ᵥ (C_U *ᵥ (Q_Uᴴ *ᵥ x)) = ∑ a : Fin r, (C_U *ᵥ (Q_Uᴴ *ᵥ x)) a • (bU a : Fin d → ℂ) := by
      ext p; simp [B_U, Matrix.mulVec, dotProduct, mul_comm]
    rw [h2]; exact Submodule.sum_mem U fun a _ => U.smul_mem _ (bU a).2
  · intro u hu
    let c : Fin r → ℂ := bU.repr ⟨u, hu⟩
    have hu_eq : B_U *ᵥ c = u := by
      ext p
      have hsr : (∑ a : Fin r, c a • (bU a : Fin d → ℂ)) p = u p := by
        have h := congrArg (fun z : U => (z : Fin d → ℂ) p) (bU.sum_repr ⟨u, hu⟩)
        rwa [Submodule.coe_sum] at h
      rw [← hsr]
      simp only [B_U, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    let c' : Fin r → ℂ := C_U⁻¹ *ᵥ c
    have hu_Q : Q_U *ᵥ c' = u := by
      dsimp only [Q_U, c']
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv C_U hCU_u, Matrix.mul_one, hu_eq]
    calc P_U *ᵥ u = (Q_U * Q_Uᴴ) *ᵥ (Q_U *ᵥ c') := by rw [← hu_Q]
      _ = Q_U *ᵥ (Q_Uᴴ *ᵥ (Q_U *ᵥ c')) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Q_U *ᵥ ((Q_Uᴴ * Q_U) *ᵥ c') := by rw [Matrix.mulVec_mulVec c' Q_Uᴴ Q_U]
      _ = Q_U *ᵥ c' := by rw [hQU_orth, Matrix.one_mulVec]
      _ = u := hu_Q

/-- Every odd skew cycle `C_{2k+1}` (`k ≥ 1`) is strictly full over `ℂ` (hence over every number field `K`). -/
theorem oddCycle_isStrictlyFull_complex (k : ℕ) (hk : 1 ≤ k) :
    IsStrictlyFull (oddCycle (R := ℂ) k) := by
  classical
  let d := 2 * k + 1
  have ⟨hL, hR⟩ := oddCycle_doubly_balanced k hk
  have hdim_le : ∀ U : Submodule ℂ (Fin d → ℂ),
      Module.finrank ℂ U ≤ Module.finrank ℂ (imageSpan (oddCycle (R := ℂ) k) U) ∧
      (Module.finrank ℂ U = Module.finrank ℂ (imageSpan (oddCycle (R := ℂ) k) U) →
        ∀ j : Fin d, ∀ u ∈ U, (oddCycle (R := ℂ) k j)ᴴ *ᵥ (oddCycle (R := ℂ) k j *ᵥ u) ∈ U) := by
    intro U
    let W := imageSpan (oddCycle (R := ℂ) k) U
    set r := Module.finrank ℂ U
    set s := Module.finrank ℂ W
    obtain ⟨P_U, hPU_H, hPU_idem, hPU_tr, hPU_mem, hPU_fix⟩ := exists_orthProj_of_submodule U
    obtain ⟨P_W, hPW_H, hPW_idem, hPW_tr, _, hPW_fix⟩ := exists_orthProj_of_submodule W
    have hPWS_eq : ∀ j : Fin d, P_W * oddCycle (R := ℂ) k j * P_U = oddCycle (R := ℂ) k j * P_U := by
      intro j
      ext p c
      have hcol : ∀ M : Matrix (Fin d) (Fin d) ℂ, (M *ᵥ Pi.single c (1 : ℂ)) p = M p c := fun M => by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hcol (P_W * oddCycle (R := ℂ) k j * P_U), ← hcol (oddCycle (R := ℂ) k j * P_U)]
      have hvec : (P_W * oddCycle (R := ℂ) k j * P_U) *ᵥ Pi.single c (1 : ℂ) =
          (oddCycle (R := ℂ) k j * P_U) *ᵥ Pi.single c 1 := by
        calc (P_W * oddCycle (R := ℂ) k j * P_U) *ᵥ Pi.single c (1 : ℂ)
            = P_W *ᵥ (oddCycle (R := ℂ) k j *ᵥ (P_U *ᵥ Pi.single c 1)) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = oddCycle (R := ℂ) k j *ᵥ (P_U *ᵥ Pi.single c 1) :=
                hPW_fix _ (le_iSup (fun l => U.map (Matrix.toLin' (oddCycle (R := ℂ) k l))) j
                  ⟨P_U *ᵥ Pi.single c 1, hPU_mem _, rfl⟩)
          _ = (oddCycle (R := ℂ) k j * P_U) *ᵥ Pi.single c 1 := Matrix.mulVec_mulVec _ _ _
      exact congrFun hvec p
    -- Compute `∑ j, frobNormSq (S_j * P_U) = 2r`, `∑ j, frobNormSq (P_W * S_j) = 2s`, and Pythagorean split!
    have hsum_U : ∑ j : Fin d, frobNormSq (oddCycle (R := ℂ) k j * P_U) = 2 * (r : ℝ) := by
      simp_rw [frobNormSq_eq_trace_re]
      rw [← Complex.re_sum, ← Matrix.trace_sum]
      have h1 : ∑ j : Fin d, (oddCycle (R := ℂ) k j * P_U)ᴴ * (oddCycle (R := ℂ) k j * P_U) =
          P_U * (((2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) * P_U := by
        have hterm : ∀ j, (oddCycle (R := ℂ) k j * P_U)ᴴ * (oddCycle (R := ℂ) k j * P_U) =
            P_U * ((oddCycle (R := ℂ) k j)ᴴ * oddCycle (R := ℂ) k j) * P_U := fun j => by
          rw [Matrix.conjTranspose_mul, hPU_H]; simp only [Matrix.mul_assoc]
        simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum]
        rw [hL]
      rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPU_idem, Matrix.trace_smul, hPU_tr]
      simp [r]
    have hsum_W : ∑ j : Fin d, frobNormSq (P_W * oddCycle (R := ℂ) k j) = 2 * (s : ℝ) := by
      simp_rw [frobNormSq_eq_trace_mul_conjTranspose_re]
      rw [← Complex.re_sum, ← Matrix.trace_sum]
      have h1 : ∑ j : Fin d, (P_W * oddCycle (R := ℂ) k j) * (P_W * oddCycle (R := ℂ) k j)ᴴ =
          P_W * (((2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) * P_W := by
        have hterm : ∀ j, (P_W * oddCycle (R := ℂ) k j) * (P_W * oddCycle (R := ℂ) k j)ᴴ =
            P_W * (oddCycle (R := ℂ) k j * (oddCycle (R := ℂ) k j)ᴴ) * P_W := fun j => by
          rw [Matrix.conjTranspose_mul, hPW_H]; simp only [Matrix.mul_assoc]
        simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum]
        rw [hR]
      rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPW_idem, Matrix.trace_smul, hPW_tr]
      simp [s]
    have hpyth : ∀ j : Fin d, frobNormSq (P_W * oddCycle (R := ℂ) k j) =
        frobNormSq (oddCycle (R := ℂ) k j * P_U) +
        frobNormSq (P_W * oddCycle (R := ℂ) k j * (1 - P_U)) := by
      intro j
      rw [← hPWS_eq j]
      simp_rw [frobNormSq_eq_trace_re]
      have hdecomp : P_W * oddCycle (R := ℂ) k j =
          P_W * oddCycle (R := ℂ) k j * P_U + P_W * oddCycle (R := ℂ) k j * (1 - P_U) := by
        rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
      let X := P_W * oddCycle (R := ℂ) k j
      have hcross1 : (X * P_U)ᴴ * (X * (1 - P_U)) = P_U * (Xᴴ * X) * (1 - P_U) := by
        rw [Matrix.conjTranspose_mul, hPU_H]; simp only [Matrix.mul_assoc]
      have hcross2 : (X * (1 - P_U))ᴴ * (X * P_U) = (1 - P_U) * (Xᴴ * X) * P_U := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPU_H]
        simp only [Matrix.mul_assoc]
      have htr_c1 : ((X * P_U)ᴴ * (X * (1 - P_U))).trace = 0 := by
        rw [hcross1, Matrix.trace_mul_comm, ← Matrix.mul_assoc (1 - P_U) P_U,
          Matrix.sub_mul, Matrix.one_mul, hPU_idem, sub_self, Matrix.zero_mul, Matrix.trace_zero]
      have htr_c2 : ((X * (1 - P_U))ᴴ * (X * P_U)).trace = 0 := by
        rw [hcross2, Matrix.trace_mul_comm, ← Matrix.mul_assoc P_U (1 - P_U),
          Matrix.mul_sub, Matrix.mul_one, hPU_idem, sub_self, Matrix.zero_mul, Matrix.trace_zero]
      have hfull_tr : (Xᴴ * X).trace =
          ((X * P_U)ᴴ * (X * P_U)).trace + ((X * (1 - P_U))ᴴ * (X * (1 - P_U))).trace := by
        conv_lhs => rw [show X = X * P_U + X * (1 - P_U) from hdecomp]
        rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr_c1, htr_c2]
        ring
      change (Xᴴ * X).trace.re = ((X * P_U)ᴴ * (X * P_U)).trace.re + ((X * (1 - P_U))ᴴ * (X * (1 - P_U))).trace.re
      rw [hfull_tr, Complex.add_re]
    have hdiff_sum : ∑ j : Fin d, frobNormSq (P_W * oddCycle (R := ℂ) k j * (1 - P_U)) = 2 * ((s : ℝ) - (r : ℝ)) := by
      have h1 : ∑ j : Fin d, frobNormSq (P_W * oddCycle (R := ℂ) k j) =
          ∑ j : Fin d, (frobNormSq (oddCycle (R := ℂ) k j * P_U) +
            frobNormSq (P_W * oddCycle (R := ℂ) k j * (1 - P_U))) :=
        Finset.sum_congr rfl fun j _ => hpyth j
      rw [Finset.sum_add_distrib, hsum_W, hsum_U] at h1
      linarith
    have hrs : r ≤ s := by
      have hnn : 0 ≤ ∑ j : Fin d, frobNormSq (P_W * oddCycle (R := ℂ) k j * (1 - P_U)) :=
        Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _
      have hle_R : (r : ℝ) ≤ (s : ℝ) := by linarith
      exact_mod_cast hle_R
    refine ⟨hrs, fun heq j u hu => ?_⟩
    have hsum0 : ∑ l : Fin d, frobNormSq (P_W * oddCycle (R := ℂ) k l * (1 - P_U)) = 0 := by
      rw [hdiff_sum, heq, sub_self, mul_zero]
    have hfrob0 : frobNormSq (P_W * oddCycle (R := ℂ) k j * (1 - P_U)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ => frobNormSq_nonneg _).mp hsum0 j (Finset.mem_univ j)
    have hmat0 : P_W * oddCycle (R := ℂ) k j * (1 - P_U) = 0 := by
      ext p q
      unfold frobNormSq at hfrob0
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ =>
        Finset.sum_nonneg fun c' _ => sq_nonneg _).mp hfrob0 p (Finset.mem_univ p)
      have hq0 := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ => sq_nonneg _).mp hp0 q (Finset.mem_univ q)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hq0)
    have hadj : (1 - P_U) * (oddCycle (R := ℂ) k j)ᴴ * P_W = 0 := by
      have := congrArg Matrix.conjTranspose hmat0
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, hPU_H, hPW_H, Matrix.conjTranspose_zero] at this
      rwa [← Matrix.mul_assoc] at this
    have hSu_W : oddCycle (R := ℂ) k j *ᵥ u ∈ W :=
      le_iSup (fun l => U.map (Matrix.toLin' (oddCycle (R := ℂ) k l))) j ⟨u, hu, rfl⟩
    have hfix : P_U *ᵥ ((oddCycle (R := ℂ) k j)ᴴ *ᵥ (oddCycle (R := ℂ) k j *ᵥ u)) =
        (oddCycle (R := ℂ) k j)ᴴ *ᵥ (oddCycle (R := ℂ) k j *ᵥ u) := by
      have h0 : ((1 - P_U) * (oddCycle (R := ℂ) k j)ᴴ * P_W) *ᵥ (oddCycle (R := ℂ) k j *ᵥ u) = 0 := by
        rw [hadj, Matrix.zero_mulVec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPW_fix _ hSu_W, Matrix.sub_mulVec,
        Matrix.one_mulVec, sub_eq_zero] at h0
      exact h0.symm
    rw [← hfix]
    exact hPU_mem _
  refine ⟨fun U => (hdim_le U).1, fun U hU0 hUtop => ?_⟩
  by_contra hnotlt
  have hle : Module.finrank ℂ U ≤ Module.finrank ℂ (imageSpan (oddCycle (R := ℂ) k) U) := (hdim_le U).1
  have heq : Module.finrank ℂ U = Module.finrank ℂ (imageSpan (oddCycle (R := ℂ) k) U) := by omega
  have hinv := (hdim_le U).2 heq
  -- Recover coordinate projections `E_{rr}` via adjacent products `(S_{r-1}ᴴ S_{r-1}) * (S_rᴴ S_r) = E_{rr}`!
  have hcoord : ∀ r : Fin d, ∀ u ∈ U, Pi.single r (u r) ∈ U := by
    intro r u hu
    let rprev : Fin d := ⟨(r.1 + 2 * k) % d, Nat.mod_lt _ (by omega)⟩
    have hstep1 : (oddCycle (R := ℂ) k r)ᴴ *ᵥ (oddCycle (R := ℂ) k r *ᵥ u) ∈ U := hinv r u hu
    have hstep2 : (oddCycle (R := ℂ) k rprev)ᴴ *ᵥ (oddCycle (R := ℂ) k rprev *ᵥ
        ((oddCycle (R := ℂ) k r)ᴴ *ᵥ (oddCycle (R := ℂ) k r *ᵥ u))) ∈ U := hinv rprev _ hstep1
    have hvec_eq : (oddCycle (R := ℂ) k rprev)ᴴ *ᵥ (oddCycle (R := ℂ) k rprev *ᵥ
        ((oddCycle (R := ℂ) k r)ᴴ *ᵥ (oddCycle (R := ℂ) k r *ᵥ u))) = Pi.single r (u r) := by
      have hcomb : (oddCycle (R := ℂ) k rprev)ᴴ *ᵥ (oddCycle (R := ℂ) k rprev *ᵥ
          ((oddCycle (R := ℂ) k r)ᴴ *ᵥ (oddCycle (R := ℂ) k r *ᵥ u))) =
          (((oddCycle (R := ℂ) k rprev)ᴴ * oddCycle (R := ℂ) k rprev) *
            ((oddCycle (R := ℂ) k r)ᴴ * oddCycle (R := ℂ) k r)) *ᵥ u := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hcomb, (oddCycle_sq_diag k hk rprev).1, (oddCycle_sq_diag k hk r).1, Matrix.diagonal_mul_diagonal]
      ext p
      rw [Matrix.mulVec_diagonal, Pi.single_apply]
      have hnext_prev : (⟨(rprev.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = r :=
        fin_pred_next k r
      rw [hnext_prev]
      by_cases hpr : p = r
      · subst hpr; simp
      · have hne_other : ¬ (p = rprev ∧ p = ⟨(r.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩) := by
          rintro ⟨h1, h2⟩
          have hv := congrArg Fin.val (h1.symm.trans h2)
          dsimp only [rprev, d] at hv
          have hmod : (r.1 + 2 * k) % (2 * k + 1) = (r.1 + 1) % (2 * k + 1) := hv
          by_cases hr0 : r.1 = 0
          · rw [hr0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · by_cases hrlast : r.1 = 2 * k
            · rw [hrlast] at hmod
              have hA : (2 * k + 2 * k) % (2 * k + 1) = 2 * k - 1 := by
                have : 2 * k + 2 * k = (2 * k + 1) + (2 * k - 1) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hA, Nat.mod_self] at hmod; omega
            · have hA : (r.1 + 2 * k) % (2 * k + 1) = r.1 - 1 := by
                have : r.1 + 2 * k = (2 * k + 1) + (r.1 - 1) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hA, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        simp only [hpr, Ne.symm hpr, or_false, false_or, ↓reduceIte]
        by_cases h1 : p = rprev <;> by_cases h2 : p = ⟨(r.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
        · exact absurd ⟨h1, h2⟩ hne_other
        · rw [if_pos h1, if_neg h2]; simp
        · rw [if_neg h1, if_pos h2]; simp
        · rw [if_neg h1, if_neg h2]; simp
    rwa [← hvec_eq]
  -- Pick `r₀` with `e_{r₀} ∈ U` (since `U ≠ ⊥`), and show `e_{r₀ + 2m} ∈ U` for all `m`!
  -- Wait: first show `e_r ∈ U → e_{r+2} ∈ U`? Wait: we know `dim W = dim U` and `W` is also coordinate!
  let I : Finset (Fin d) := Finset.univ.filter fun r => Pi.single r (1 : ℂ) ∈ U
  have hU_span : ∀ x : Fin d → ℂ, x ∈ U ↔ ∀ r, r ∉ I → x r = 0 := by
    intro x
    constructor
    · intro hx r hr
      by_contra hxr
      have h1 : Pi.single r (x r) ∈ U := hcoord r x hx
      have h2 : (x r)⁻¹ • Pi.single r (x r) ∈ U := U.smul_mem _ h1
      have h3 : (x r)⁻¹ • Pi.single r (x r) = Pi.single r (1 : ℂ) := by
        ext p; simp [Pi.single_apply]; split_ifs; exact inv_mul_cancel₀ hxr; rfl
      rw [h3] at h2
      exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h2⟩)
    · intro h0
      have hdecomp : x = ∑ r ∈ I, x r • Pi.single r (1 : ℂ) := by
        ext p
        rw [Finset.sum_apply]
        by_cases hp : p ∈ I
        · rw [Finset.sum_eq_single p]
          · simp
          · intro r _ hr; simp [Pi.single_apply, Ne.symm hr]
          · intro h; exact absurd hp h
        · rw [h0 p hp]
          exact (Finset.sum_eq_zero fun r hr => by simp [Pi.single_apply, (ne_of_mem_of_not_mem hr hp).symm]).symm
      rw [hdecomp]
      exact Submodule.sum_mem U fun r hr => U.smul_mem _ (Finset.mem_filter.mp hr).2
  let N_I : Finset (Fin d) := Finset.univ.filter fun s =>
    (⟨(s.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) ∈ I ∨
    (⟨(s.1 + 2 * k) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) ∈ I
  have hNI_sub : ∀ s ∈ N_I, Pi.single s (1 : ℂ) ∈ imageSpan (oddCycle (R := ℂ) k) U := by
    intro s hs
    rcases (Finset.mem_filter.mp hs).2 with hnext | hprev
    · let s1 : Fin d := ⟨(s.1 + 1) % d, Nat.mod_lt _ (by omega)⟩
      have h1 : oddCycle (R := ℂ) k s *ᵥ Pi.single s1 (1 : ℂ) ∈ imageSpan (oddCycle (R := ℂ) k) U :=
        le_iSup (fun j => U.map (Matrix.toLin' (oddCycle (R := ℂ) k j))) s
          ⟨Pi.single s1 1, (Finset.mem_filter.mp hnext).2, rfl⟩
      have hvec : oddCycle (R := ℂ) k s *ᵥ Pi.single s1 (1 : ℂ) = Pi.single s (1 : ℂ) := by
        ext p
        have hne : s ≠ s1 := by
          intro h; have hv := congrArg Fin.val h; dsimp only [s1, d] at hv
          by_cases hlt : s.1 + 1 < 2 * k + 1
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have hs2 : s.1 = 2 * k := by omega
            rw [hs2, Nat.mod_self] at hv; omega
        rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.single_apply]
        simp only [oddCycle, Matrix.col_apply, Matrix.sub_apply, Matrix.single, Matrix.of_apply]
        have hs1_eq : (⟨(s.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = s1 := rfl
        rw [hs1_eq]
        by_cases hps : p = s
        · subst hps; simp [hne, hne.symm]
        · simp [hps, hne, hne.symm, eq_comm (a := s)]
      rwa [hvec] at h1
    · let sp : Fin d := ⟨(s.1 + 2 * k) % d, Nat.mod_lt _ (by omega)⟩
      have h1 : oddCycle (R := ℂ) k sp *ᵥ Pi.single sp (1 : ℂ) ∈ imageSpan (oddCycle (R := ℂ) k) U :=
        le_iSup (fun j => U.map (Matrix.toLin' (oddCycle (R := ℂ) k j))) sp
          ⟨Pi.single sp 1, (Finset.mem_filter.mp hprev).2, rfl⟩
      have hnext_sp : (⟨(sp.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 1)) = s :=
        fin_pred_next k s
      have hvec : oddCycle (R := ℂ) k sp *ᵥ Pi.single sp (1 : ℂ) = -Pi.single s (1 : ℂ) := by
        ext p
        have hne : sp ≠ s := by
          intro h; rw [h] at hnext_sp
          have hv := congrArg Fin.val hnext_sp; dsimp at hv
          by_cases hlt : s.1 + 1 < 2 * k + 1
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have hs2 : s.1 = 2 * k := by omega
            rw [hs2, Nat.mod_self] at hv; omega
        rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.neg_apply, Pi.single_apply]
        simp only [oddCycle, Matrix.col_apply, Matrix.sub_apply, Matrix.single, Matrix.of_apply]
        rw [hnext_sp]
        by_cases hps : p = s
        · subst hps; simp [hne, hne.symm]
        · simp [hps, hne, hne.symm, eq_comm (a := s)]
      rw [hvec] at h1
      simpa using Submodule.neg_mem _ h1
  have hdimU : Module.finrank ℂ U = I.card := by
    let e : (I → ℂ) ≃ₗ[ℂ] U :=
      { toFun := fun f => ⟨∑ r : I, f r • Pi.single r.1 (1 : ℂ),
          Submodule.sum_mem U fun r _ => U.smul_mem _ (Finset.mem_filter.mp r.2).2⟩
        invFun := fun u r => u.1 r.1
        map_add' := fun f g => Subtype.ext (by ext p; simp [Finset.sum_add_distrib, add_smul])
        map_smul' := fun c f => Subtype.ext (by ext p; simp [Finset.smul_sum, mul_smul])
        left_inv := fun f => by
          ext r; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hr'; simp [Pi.single_apply, Subtype.coe_ne_coe.mpr hr'.symm]
          · intro h; exact absurd (Finset.mem_univ r) h
        right_inv := fun u => Subtype.ext (by
          ext p
          change (∑ r : I, u.1 r.1 • Pi.single r.1 (1 : ℂ)) p = u.1 p
          rw [Finset.sum_apply]
          by_cases hp : p ∈ I
          · rw [Finset.sum_eq_single ⟨p, hp⟩]
            · simp
            · intro r' _ hr'
              have hne : r'.1 ≠ p := fun h => hr' (Subtype.ext h)
              simp [Pi.single_apply, hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [(hU_span u.1).mp u.2 p hp]
            exact Finset.sum_eq_zero fun (r' : I) _ => by
              have hne : r'.1 ≠ p := fun h => hp (h ▸ r'.2)
              simp only [Pi.smul_apply, Pi.single_apply, if_neg hne.symm, smul_zero]) }
    rw [← LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_coe]
  have hNI_card_le : N_I.card ≤ I.card := by
    obtain ⟨J, hJ_def⟩ : ∃ J : Finset (Fin d), J = N_I := ⟨_, rfl⟩
    have hli : LinearIndependent ℂ (fun s : J => (Pi.single s.1 (1 : ℂ) : Fin d → ℂ)) :=
      Fintype.linearIndependent_iff.mpr fun g hg s => by
        have h1 := congrFun hg s.1
        rw [Finset.sum_apply, Finset.sum_eq_single s] at h1
        · simp only [Pi.smul_apply, Pi.single_apply, ↓reduceIte, smul_eq_mul, mul_one, Pi.zero_apply] at h1
          exact h1
        · intro s' _ hs'
          have hne : s'.1 ≠ s.1 := fun h => hs' (Subtype.ext h)
          simp only [Pi.smul_apply, Pi.single_apply, if_neg hne.symm, smul_zero]
        · intro h; exact absurd (Finset.mem_univ s) h
    have hle_sp : Submodule.span ℂ (Set.range fun s : J => Pi.single s.1 (1 : ℂ)) ≤
        imageSpan (oddCycle (R := ℂ) k) U := by
      rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩; exact hNI_sub s.1 (hJ_def ▸ s.2)
    have h1 := Submodule.finrank_mono hle_sp
    rw [finrank_span_eq_card hli, Fintype.card_coe, hJ_def, ← heq, hdimU] at h1
    exact h1
  -- Shift bijection `sh r = (r + 1) % d`: `I.image sh ⊆ N_I` and `I.image sh⁻¹ ⊆ N_I`!
  let sh : Equiv.Perm (Fin d) :=
    { toFun := fun r => ⟨(r.1 + 1) % d, Nat.mod_lt _ (by omega)⟩
      invFun := fun r => ⟨(r.1 + 2 * k) % d, Nat.mod_lt _ (by omega)⟩
      left_inv := fun r => fin_next_pred k r
      right_inv := fun r => fin_pred_next k r }
  have hsub1 : I.image sh ⊆ N_I := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩
    have : (⟨((sh r).1 + 2 * k) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = r := sh.left_inv r
    rwa [this]
  have hsub2 : I.image sh.symm ⊆ N_I := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩
    have : (⟨((sh.symm r).1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = r := sh.right_inv r
    rwa [this]
  have heq1 : I.image sh = N_I :=
    Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_image_of_injective _ sh.injective]; exact hNI_card_le)
  have heq2 : I.image sh.symm = N_I :=
    Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_image_of_injective _ sh.symm.injective]; exact hNI_card_le)
  have hstep2 : ∀ r ∈ I, sh (sh r) ∈ I := by
    intro r hr
    have hmem : sh r ∈ I.image sh.symm := by rw [heq2, ← heq1]; exact Finset.mem_image_of_mem sh hr
    rcases Finset.mem_image.mp hmem with ⟨r', hr', hrr'⟩
    have : r' = sh (sh r) := by rw [← hrr', Equiv.apply_symm_apply]
    rwa [← this]
  -- Since `U ≠ ⊥`, `I` is nonempty; stepping by `sh^2` hits every element of `Fin (2k + 1)` (`sh^(2*(k+1)) = sh`)!
  have hI_ne : I.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    apply hU0; ext x
    simp only [Submodule.mem_bot, hU_span, h0, Finset.notMem_empty, not_false_eq_true, true_implies]
    exact ⟨fun h => funext h, fun h r => by rw [h]; rfl⟩
  obtain ⟨r₀, hr₀⟩ := hI_ne
  have hiter : ∀ m : ℕ, (sh ^ (2 * m)) r₀ ∈ I := by
    intro m
    induction m with
    | zero => simpa using hr₀
    | succ m ih =>
      have : (sh ^ (2 * (m + 1))) r₀ = sh (sh ((sh ^ (2 * m)) r₀)) := by
        rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add, pow_two]; rfl
      rw [this]; exact hstep2 _ ih
  -- Since `sh^(2k+1) = 1`, `sh^(2*(k+1)) = sh`, so `sh^t r₀ = sh^(2*(k+1)*t) r₀ ∈ I` for all `t`!
  have hsh_pow : ∀ (t : ℕ) (r : Fin d), (sh ^ t) r = ⟨(r.1 + t) % d, Nat.mod_lt _ (by omega)⟩ := by
    intro t
    induction t with
    | zero => intro r; ext; simp [Nat.mod_eq_of_lt r.2]
    | succ t ih =>
      intro r
      have h1 : (sh ^ (t + 1)) r = sh ((sh ^ t) r) := by rw [pow_succ']; rfl
      rw [h1, ih r]; ext
      change ((r.1 + t) % d + 1) % d = (r.1 + (t + 1)) % d
      rw [Nat.mod_add_mod, add_assoc]
  have hall : ∀ r : Fin d, r ∈ I := by
    intro r
    let t : ℕ := (r.1 + d - r₀.1) % d
    have hm : (sh ^ (2 * ((k + 1) * t))) r₀ = r := by
      rw [hsh_pow]; ext; dsimp only
      have h2k : 2 * ((k + 1) * t) = d * t + t := by dsimp only [d]; ring
      rw [h2k, show r₀.1 + (d * t + t) = d * t + (r₀.1 + t) by ring, Nat.mul_add_mod]
      dsimp only [t]
      rw [Nat.add_mod_mod, show r₀.1 + (r.1 + d - r₀.1) = d + r.1 by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt r.2]
    rw [← hm]; exact hiter ((k + 1) * t)
  apply hUtop
  rw [Submodule.eq_top_iff']
  intro x
  rw [hU_span]
  intro r hr; exact absurd (hall r) hr

/-- Every odd skew cycle `C_{2k+1}` (`k ≥ 1`) is strictly full over EVERY number field `K`. -/
theorem oddCycle_isStrictlyFull {K : Type} [Field K] [NumberField K] (k : ℕ) (hk : 1 ≤ k) :
    IsStrictlyFull (oddCycle (R := K) k) := by
  let v : InfinitePlace K := Classical.arbitrary (InfinitePlace K)
  refine isStrictlyFull_of_isStrictlyFull_map v.embedding ?_
  have hmap : (fun j => (oddCycle (R := K) k j).map v.embedding) = oddCycle (R := ℂ) k := by
    funext j; ext r c
    simp only [oddCycle, Matrix.map_apply, Matrix.sub_apply, Matrix.single, Matrix.of_apply, map_sub]
    split_ifs <;> simp
  rw [hmap]
  exact oddCycle_isStrictlyFull_complex k hk

/-- Explicit `2d × 2d` integer blow-up `B_k` of `oddCycle k` (`k ≥ 1`):
`S_0 ⊗ [[1,1],[0,1]] + S_1 ⊗ [[1,0],[1,1]] + ∑_{j ≥ 2} S_j ⊗ I_2`. -/
def oddCycleBlowup (k : ℕ) : Matrix (Fin (2 * k + 1) × Fin 2) (Fin (2 * k + 1) × Fin 2) ℤ :=
  fun r c =>
    ∑ j : Fin (2 * k + 1),
      oddCycle (R := ℤ) k j r.1 c.1 *
        (if j.1 = 0 then (Matrix.of ![![(1 : ℤ), 1], ![0, 1]]) r.2 c.2
         else if j.1 = 1 then (Matrix.of ![![(1 : ℤ), 0], ![1, 1]]) r.2 c.2
         else (1 : Matrix (Fin 2) (Fin 2) ℤ) r.2 c.2)

set_option maxHeartbeats 800000 in
/-- **Unimodular determinant of `oddCycleBlowup k`**: `det (oddCycleBlowup k) = -1` for every `k ≥ 1`,
proved by block Schur-complement induction reducing `k + 1` to `k`! -/
theorem oddCycleBlowup_det (k : ℕ) (hk : 1 ≤ k) : (oddCycleBlowup k).det = -1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    -- `k = 1` (`6 × 6` matrix over `ℤ`): certify via explicit unimodular LU factorization `E * (P * B) = U`!
    let e6 : Fin 6 ≃ Fin 3 × Fin 2 :=
      { toFun := fun i => (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ two_pos⟩)
        invFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨a, b⟩ => by fin_cases a <;> fin_cases b <;> rfl }
    let B6 : Matrix (Fin 6) (Fin 6) ℤ := (oddCycleBlowup 1).submatrix e6 e6
    have hB6_det : B6.det = (oddCycleBlowup 1).det := Matrix.det_submatrix_equiv_self e6 (oddCycleBlowup 1)
    let σ : Equiv.Perm (Fin 6) :=
      Equiv.swap (0 : Fin 6) 2 * Equiv.swap (1 : Fin 6) 3
    have hσ_sign : (Equiv.Perm.sign σ : ℤ) = 1 := by decide
    let PB : Matrix (Fin 6) (Fin 6) ℤ := B6.submatrix σ id
    have hPB_det : PB.det = B6.det := by
      simp [PB, Matrix.det_permute, hσ_sign]
    let E6 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
      ![![1, 0, 0, 0, 0, 0],
        ![0, 1, 0, 0, 0, 0],
        ![0, 0, 1, 0, 0, 0],
        ![0, 0, 0, 1, 0, 0],
        ![1, -1, 1, -1, 1, 0],
        ![0, 1, 1, 0, 0, 1]]
    let U6 : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
      ![![-1, -1, 0, 0, 1, 0],
        ![0, -1, 0, 0, 1, 1],
        ![0, 0, 1, 1, -1, 0],
        ![0, 0, 0, 1, 0, -1],
        ![0, 0, 0, 0, -1, 0],
        ![0, 0, 0, 0, 0, 1]]
    have hE6_det : E6.det = 1 := by
      have htri : E6ᵀ.BlockTriangular id := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [E6]
      rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular htri]; decide
    have hU6_det : U6.det = -1 := by
      have htri : U6.BlockTriangular id := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [U6]
      rw [Matrix.det_of_upperTriangular htri]; decide
    have hmul6 : E6 * PB = U6 := by
      ext r c; fin_cases r <;> fin_cases c <;> decide
    have hdet6 := congrArg Matrix.det hmul6
    rw [Matrix.det_mul, hE6_det, one_mul, hPB_det, hB6_det, hU6_det] at hdet6
    exact hdet6
  | succ k hk ih =>
    -- Split `Fin (2(k+1)+1) × Fin 2` into `Fin (2k+1) × Fin 2` (top-left) and `Fin 2 × Fin 2` (bottom-right: rows `2k+1, 2k+2`)!
    let d₁ := 2 * k + 1
    let d₂ := 2 * (k + 1) + 1
    let e : (Fin d₁ × Fin 2) ⊕ (Fin 2 × Fin 2) ≃ Fin d₂ × Fin 2 :=
      (Equiv.sumProdDistrib (Fin d₁) (Fin 2) (Fin 2)).symm.trans
        (Equiv.prodCongr (finSumFinEquiv.trans (finCongr (by omega))) (Equiv.refl (Fin 2)))
    let M := (oddCycleBlowup (k + 1)).submatrix e e
    -- Write `M` as `Matrix.fromBlocks A B C D`!
    let A : Matrix (Fin d₁ × Fin 2) (Fin d₁ × Fin 2) ℤ := M.submatrix Sum.inl Sum.inl
    let B : Matrix (Fin d₁ × Fin 2) (Fin 2 × Fin 2) ℤ := M.submatrix Sum.inl Sum.inr
    let C : Matrix (Fin 2 × Fin 2) (Fin d₁ × Fin 2) ℤ := M.submatrix Sum.inr Sum.inl
    let Dmat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := M.submatrix Sum.inr Sum.inr
    have hM_blocks : M = Matrix.fromBlocks A B C Dmat := by
      ext x y; cases x <;> cases y <;> rfl
    -- Compute `Dmat` = `[[0, I_2], [-I_2, 0]]`, so `Dmat⁻¹ = -Dmat` and `Dmat.det = 1`!
    let Dinv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ := -Dmat
    have hD_ent : ∀ (p q : Fin 2 × Fin 2), Dmat p q =
        if p.1 = 0 ∧ q.1 = 1 ∧ p.2 = q.2 then 1
        else if p.1 = 1 ∧ q.1 = 0 ∧ p.2 = q.2 then -1
        else 0 := by
      intro ⟨p1, p2⟩ ⟨q1, q2⟩
      change oddCycleBlowup (k + 1) (⟨d₁ + p1.1, by omega⟩, p2) (⟨d₁ + q1.1, by omega⟩, q2) = _
      unfold oddCycleBlowup
      let jpiv : Fin (2 * (k + 1) + 1) := ⟨d₁, by omega⟩
      rw [Finset.sum_eq_single jpiv]
      · have hj0 : jpiv.1 ≠ 0 := by dsimp [jpiv, d₁]; omega
        have hj1 : jpiv.1 ≠ 1 := by dsimp [jpiv, d₁]; omega
        simp only [hj0, hj1, ↓reduceIte, Matrix.one_apply]
        have hmod : (jpiv.1 + 1) % (2 * (k + 1) + 1) = d₁ + 1 := by
          dsimp [jpiv, d₁]; exact Nat.mod_eq_of_lt (by omega)
        have hS_piv : oddCycle (R := ℤ) (k + 1) jpiv ⟨d₁ + p1.1, by omega⟩ ⟨d₁ + q1.1, by omega⟩ =
            if p1 = 0 ∧ q1 = 1 then 1 else if p1 = 1 ∧ q1 = 0 then -1 else 0 := by
          simp only [oddCycle, Matrix.sub_apply, Matrix.single, Matrix.of_apply]
          have h1 : (jpiv = ⟨d₁ + p1.1, by omega⟩ ∧
              (⟨(jpiv.1 + 1) % (2 * (k + 1) + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (k + 1) + 1)) =
              ⟨d₁ + q1.1, by omega⟩) ↔ (p1 = 0 ∧ q1 = 1) := by
            constructor
            · rintro ⟨ha, hb⟩
              have hva := congrArg Fin.val ha; have hvb := congrArg Fin.val hb; dsimp [jpiv] at hva hvb
              rw [hmod] at hvb; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · rintro ⟨rfl, rfl⟩
              exact ⟨Fin.ext (by dsimp [jpiv]), Fin.ext (by dsimp; exact hmod)⟩
          have h2 : ((⟨(jpiv.1 + 1) % (2 * (k + 1) + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (k + 1) + 1)) =
              ⟨d₁ + p1.1, by omega⟩ ∧ jpiv = ⟨d₁ + q1.1, by omega⟩) ↔ (p1 = 1 ∧ q1 = 0) := by
            constructor
            · rintro ⟨ha, hb⟩
              have hva := congrArg Fin.val ha; have hvb := congrArg Fin.val hb; dsimp [jpiv] at hva hvb
              rw [hmod] at hva; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · rintro ⟨rfl, rfl⟩
              exact ⟨Fin.ext (by dsimp; exact hmod), Fin.ext (by dsimp [jpiv])⟩
          rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
          fin_cases p1 <;> fin_cases q1 <;> simp
        rw [hS_piv]
        fin_cases p1 <;> fin_cases q1 <;> fin_cases p2 <;> fin_cases q2 <;> simp
      · intro j _ hj
        -- No other `j` connects two indices in `{2k+1, 2k+2}`!
        suffices h0 : oddCycle (R := ℤ) (k + 1) j ⟨d₁ + p1.1, by omega⟩ ⟨d₁ + q1.1, by omega⟩ = 0 by
          rw [h0, zero_mul]
        simp only [oddCycle, Matrix.sub_apply, Matrix.single, Matrix.of_apply]
        have hne1 : ¬ (j = ⟨d₁ + p1.1, by omega⟩ ∧
            (⟨(j.1 + 1) % (2 * (k + 1) + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (k + 1) + 1)) =
            ⟨d₁ + q1.1, by omega⟩) := by
          rintro ⟨h1, h2⟩
          have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp at hv1 hv2
          by_cases hlast : j.1 = 2 * k + 2
          · rw [hlast, show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega, Nat.mod_self] at hv2; dsimp [d₁] at hv2; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv2
            exact hj (Fin.ext (by dsimp [jpiv, d₁] at *; omega))
        have hne2 : ¬ ((⟨(j.1 + 1) % (2 * (k + 1) + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * (k + 1) + 1)) =
            ⟨d₁ + p1.1, by omega⟩ ∧ j = ⟨d₁ + q1.1, by omega⟩) := by
          rintro ⟨h1, h2⟩
          have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp at hv1 hv2
          by_cases hlast : j.1 = 2 * k + 2
          · rw [hlast, show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega, Nat.mod_self] at hv1; dsimp [d₁] at hv1; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hv1
            exact hj (Fin.ext (by dsimp [jpiv, d₁] at *; omega))
        rw [if_neg hne1, if_neg hne2, sub_self]
      · intro h; exact absurd (Finset.mem_univ jpiv) h
    have hD_mul : Dmat * Dinv = 1 := by
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Dinv, Matrix.neg_apply, hD_ent]
      fin_cases p1 <;> fin_cases q1 <;> fin_cases p2 <;> fin_cases q2 <;> decide
    have hD_det : Dmat.det = 1 := by
      have hD_explicit : Dmat = Matrix.of fun p q : Fin 2 × Fin 2 =>
          if p.1 = 0 ∧ q.1 = 1 ∧ p.2 = q.2 then (1 : ℤ)
          else if p.1 = 1 ∧ q.1 = 0 ∧ p.2 = q.2 then -1 else 0 := by
        ext p q; exact hD_ent p q
      rw [hD_explicit]; decide
    -- Compute Schur complement `A - B * Dinv * C = oddCycleBlowup k`!!
    have hSchur : A - B * Dinv * C = oddCycleBlowup k := by
      -- First compute `B` and `C` explicitly!
      have hB_ent : ∀ (p : Fin d₁ × Fin 2) (q : Fin 2 × Fin 2), B p q =
          if p.1.1 = 2 * k ∧ q.1 = 0 ∧ p.2 = q.2 then 1
          else if p.1.1 = 0 ∧ q.1 = 1 ∧ p.2 = q.2 then -1
          else 0 := by
        intro ⟨p1, p2⟩ ⟨q1, q2⟩
        change oddCycleBlowup (k + 1) (⟨p1.1, by omega⟩, p2) (⟨d₁ + q1.1, by omega⟩, q2) = _
        unfold oddCycleBlowup
        have hterm : ∀ j : Fin d₂,
            oddCycle (R := ℤ) (k + 1) j ⟨p1.1, by omega⟩ ⟨d₁ + q1.1, by omega⟩ *
              (if j.1 = 0 then (Matrix.of ![![(1 : ℤ), 1], ![0, 1]]) p2 q2
               else if j.1 = 1 then (Matrix.of ![![(1 : ℤ), 0], ![1, 1]]) p2 q2
               else (1 : Matrix (Fin 2) (Fin 2) ℤ) p2 q2) =
            if j.1 = 2 * k ∧ p1.1 = 2 * k ∧ q1 = 0 ∧ p2 = q2 then 1
            else if j.1 = 2 * k + 2 ∧ p1.1 = 0 ∧ q1 = 1 ∧ p2 = q2 then -1
            else 0 := fun j => by
          simp only [oddCycle, Matrix.sub_apply, Matrix.single, Matrix.of_apply]
          by_cases hjA : j.1 = 2 * k
          · have hj0 : j.1 ≠ 0 := by omega
            have hj1 : j.1 ≠ 1 := by omega
            have hj_neB : j.1 ≠ 2 * k + 2 := by omega
            rw [if_neg hj0, if_neg hj1, Matrix.one_apply]
            have hmod : (j.1 + 1) % (2 * (k + 1) + 1) = d₁ := by dsimp [d₁]; rw [hjA, Nat.mod_eq_of_lt (by omega)]
            have hne_rev : ¬ ((⟨(j.1 + 1) % (2 * (k + 1) + 1), Nat.mod_lt _ (by omega)⟩ : Fin d₂) = ⟨p1.1, by omega⟩ ∧
                j = (⟨d₁ + q1.1, by omega⟩ : Fin d₂)) := by
              rintro ⟨h1, _⟩; have hv := congrArg Fin.val h1; dsimp at hv; rw [hmod] at hv; dsimp [d₁] at hv; omega
            have heq1 : (j = (⟨p1.1, by omega⟩ : Fin d₂) ∧
                (⟨(j.1 + 1) % (2 * (k + 1) + 1), Nat.mod_lt _ (by omega)⟩ : Fin d₂) = ⟨d₁ + q1.1, by omega⟩) ↔
                (p1.1 = 2 * k ∧ q1 = 0) := by
              constructor
              · rintro ⟨h1, h2⟩
                have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp at hv1 hv2
                rw [hmod] at hv2; exact ⟨by omega, Fin.ext (by dsimp [d₁] at hv2; omega)⟩
              · rintro ⟨hp, hq⟩
                exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; rw [hmod, hq]; simp)⟩
            rw [if_neg hne_rev, sub_zero]
            by_cases hpq : p1.1 = 2 * k ∧ q1 = 0
            · rw [if_pos (heq1.mpr hpq)]; simp only [hjA, hj_neB, hpq, true_and, false_and, ↓reduceIte]
              by_cases h2 : p2 = q2 <;> simp [h2]
            · rw [if_neg (mt heq1.mp hpq)]; simp only [hjA, hj_neB, hpq, false_and, ↓reduceIte, zero_mul]
              have hnot : ¬ (p1.1 = 2 * k ∧ q1 = 0 ∧ p2 = q2) := fun h => hpq ⟨h.1, h.2.1⟩
              simp [hnot]
          · by_cases hjB : j.1 = 2 * k + 2
            · have hj0 : j.1 ≠ 0 := by omega
              have hj1 : j.1 ≠ 1 := by omega
              rw [if_neg hj0, if_neg hj1, Matrix.one_apply]
              have hmod : (j.1 + 1) % (2 * (k + 1) + 1) = 0 := by
                rw [hjB, show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega, Nat.mod_self]
              have hne_fwd : ¬ (j = (⟨p1.1, by omega⟩ : Fin d₂) ∧
                  (⟨(j.1 + 1) % (2 * (k + 1) + 1), Nat.mod_lt _ (by omega)⟩ : Fin d₂) = ⟨d₁ + q1.1, by omega⟩) := by
                rintro ⟨h1, _⟩; have hv := congrArg Fin.val h1; dsimp at hv; omega
              have heq2 : ((⟨(j.1 + 1) % (2 * (k + 1) + 1), Nat.mod_lt _ (by omega)⟩ : Fin d₂) = ⟨p1.1, by omega⟩ ∧
                  j = (⟨d₁ + q1.1, by omega⟩ : Fin d₂)) ↔ (p1.1 = 0 ∧ q1 = 1) := by
                constructor
                · rintro ⟨h1, h2⟩
                  have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp at hv1 hv2
                  rw [hmod] at hv1; exact ⟨hv1.symm, Fin.ext (by dsimp [d₁] at hv2; omega)⟩
                · rintro ⟨hp, hq⟩
                  exact ⟨Fin.ext (by dsimp; rw [hmod, hp]), Fin.ext (by dsimp [d₁]; rw [hq]; dsimp; omega)⟩
              rw [if_neg hne_fwd, zero_sub]
              by_cases hpq : p1.1 = 0 ∧ q1 = 1
              · rw [if_pos (heq2.mpr hpq)]; simp only [hjA, hjB, hpq, true_and, false_and, ↓reduceIte]
                by_cases h2 : p2 = q2 <;> simp [h2]
              · rw [if_neg (mt heq2.mp hpq), neg_zero, zero_mul]
                have hnot : ¬ (j.1 = 2 * k + 2 ∧ p1.1 = 0 ∧ q1 = 1 ∧ p2 = q2) := fun h => hpq ⟨h.2.1, h.2.2.1⟩
                have hnotA : ¬ (j.1 = 2 * k ∧ p1.1 = 2 * k ∧ q1 = 0 ∧ p2 = q2) := fun h => hjA h.1
                rw [if_neg hnotA, if_neg hnot]
            · have hne1 : ¬ (j = (⟨p1.1, by omega⟩ : Fin d₂) ∧
                  (⟨(j.1 + 1) % (2 * (k + 1) + 1), Nat.mod_lt _ (by omega)⟩ : Fin d₂) = ⟨d₁ + q1.1, by omega⟩) := by
                rintro ⟨h1, h2⟩
                have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp at hv1 hv2
                rw [Nat.mod_eq_of_lt (by omega)] at hv2; dsimp [d₁] at hv2; omega
              have hne2 : ¬ ((⟨(j.1 + 1) % (2 * (k + 1) + 1), Nat.mod_lt _ (by omega)⟩ : Fin d₂) = ⟨p1.1, by omega⟩ ∧
                  j = (⟨d₁ + q1.1, by omega⟩ : Fin d₂)) := by
                rintro ⟨h1, h2⟩
                have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp at hv1 hv2
                rw [Nat.mod_eq_of_lt (by omega)] at hv1; dsimp [d₁] at hv2; omega
              rw [if_neg hne1, if_neg hne2, sub_self, zero_mul]
              simp [hjA, hjB]
        simp_rw [hterm]
        by_cases h1 : p1.1 = 2 * k ∧ q1 = 0 ∧ p2 = q2
        · rw [Finset.sum_eq_single (⟨2 * k, by omega⟩ : Fin d₂)]
          · simp [h1, show 2 * k ≠ 2 * k + 2 by omega]
          · intro j _ hj; have hne : j.1 ≠ 2 * k := fun h => hj (Fin.ext h)
            simp [hne, h1.1, show 2 * k ≠ 0 by omega]
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases h2 : p1.1 = 0 ∧ q1 = 1 ∧ p2 = q2
          · rw [Finset.sum_eq_single (⟨2 * k + 2, by omega⟩ : Fin d₂)]
            · simp [h1, h2, show 2 * k + 2 ≠ 2 * k by omega]
            · intro j _ hj; have hne : j.1 ≠ 2 * k + 2 := fun h => hj (Fin.ext h)
              simp [hne, h2.1, show 0 ≠ 2 * k by omega]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [h1, h2, ↓reduceIte]
            exact Finset.sum_eq_zero fun j _ => by simp [h1, h2]
      have hC_ent : ∀ (p : Fin 2 × Fin 2) (q : Fin d₁ × Fin 2), C p q = -B q p := by
        intro ⟨p1, p2⟩ ⟨q1, q2⟩
        -- Since `S_j` is skew and `j ≥ 2` uses symmetric `I_2` (while `B` only uses `j = 2k, 2k+2 ≥ 2`)!
        change oddCycleBlowup (k + 1) (⟨d₁ + p1.1, by omega⟩, p2) (⟨q1.1, by omega⟩, q2) = -B (q1, q2) (p1, p2)
        have hskew_B : oddCycleBlowup (k + 1) (⟨d₁ + p1.1, by omega⟩, p2) (⟨q1.1, by omega⟩, q2) =
            -oddCycleBlowup (k + 1) (⟨q1.1, by omega⟩, q2) (⟨d₁ + p1.1, by omega⟩, p2) := by
          unfold oddCycleBlowup
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hS : oddCycle (R := ℤ) (k + 1) j ⟨d₁ + p1.1, by omega⟩ ⟨q1.1, by omega⟩ =
              -oddCycle (R := ℤ) (k + 1) j ⟨q1.1, by omega⟩ ⟨d₁ + p1.1, by omega⟩ := by
            have := congrFun (congrFun (oddCycle_transpose (R := ℤ) (k + 1) j) ⟨q1.1, by omega⟩) ⟨d₁ + p1.1, by omega⟩
            simpa using this
          rw [hS, neg_mul]
          by_cases hj : j.1 = 0 ∨ j.1 = 1
          · -- For `j = 0, 1`, `oddCycle (k+1) j` is 0 between `{0..2k}` and `{2k+1, 2k+2}` since `k ≥ 1` (`2k ≥ 2`)!
            have h0 : oddCycle (R := ℤ) (k + 1) j ⟨q1.1, by omega⟩ ⟨d₁ + p1.1, by omega⟩ = 0 := by
              simp only [oddCycle, Matrix.sub_apply, Matrix.single, Matrix.of_apply]
              have hmod : (j.1 + 1) % (2 * (k + 1) + 1) = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
              have hne1 : ¬ (j = (⟨q1.1, by omega⟩ : Fin d₂) ∧
                  (⟨(j.1 + 1) % (2 * (k + 1) + 1), Nat.mod_lt _ (by omega)⟩ : Fin d₂) = ⟨d₁ + p1.1, by omega⟩) := by
                rintro ⟨_, h2⟩; have hv2 := congrArg Fin.val h2; dsimp at hv2; rw [hmod] at hv2; dsimp [d₁] at hv2; omega
              have hne2 : ¬ ((⟨(j.1 + 1) % (2 * (k + 1) + 1), Nat.mod_lt _ (by omega)⟩ : Fin d₂) = ⟨q1.1, by omega⟩ ∧
                  j = (⟨d₁ + p1.1, by omega⟩ : Fin d₂)) := by
                rintro ⟨_, h2⟩; have hv2 := congrArg Fin.val h2; dsimp at hv2; dsimp [d₁] at hv2; omega
              rw [if_neg hne1, if_neg hne2, sub_self]
            rw [h0, zero_mul, zero_mul, neg_zero]
          · push Not at hj
            simp only [hj.1, hj.2, ↓reduceIte, Matrix.one_apply, eq_comm (a := p2)]
        exact hskew_B
      -- Compute `(B * Dinv)` then `(B * Dinv * C)` directly with zero `fin_cases`!
      have hBD : ∀ (p : Fin d₁ × Fin 2) (r : Fin 2 × Fin 2), (B * Dinv) p r =
          if p.1.1 = 2 * k ∧ r.1 = 1 ∧ p.2 = r.2 then -1
          else if p.1.1 = 0 ∧ r.1 = 0 ∧ p.2 = r.2 then -1
          else 0 := by
        intro ⟨p1, p2⟩ ⟨r1, r2⟩
        rw [Matrix.mul_apply]
        by_cases hp2k : p1.1 = 2 * k
        · have hp0 : p1.1 ≠ 0 := by omega
          rw [Finset.sum_eq_single ((0, p2) : Fin 2 × Fin 2)]
          · rw [hB_ent]; dsimp only [Dinv]; rw [Matrix.neg_apply, hD_ent]
            simp only [hp2k, hp0, true_and, false_and, ↓reduceIte, one_mul]
            by_cases hr : r1 = 1 ∧ p2 = r2
            · rcases hr with ⟨rfl, rfl⟩; simp
            · have h2k0 : 2 * k ≠ 0 := by omega
              simp [hr, h2k0]
          · intro ⟨x1, x2⟩ _ hx
            rw [hB_ent]
            have h1 : ¬ (p1.1 = 2 * k ∧ x1 = 0 ∧ p2 = x2) := fun h => hx (Prod.ext h.2.1 h.2.2.symm)
            rw [if_neg h1, if_neg (fun h => hp0 h.1), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases hp0 : p1.1 = 0
          · rw [Finset.sum_eq_single ((1, p2) : Fin 2 × Fin 2)]
            · rw [hB_ent]; dsimp only [Dinv]; rw [Matrix.neg_apply, hD_ent]
              simp only [hp2k, hp0, true_and, false_and, ↓reduceIte]
              by_cases hr : r1 = 0 ∧ p2 = r2
              · rcases hr with ⟨rfl, rfl⟩; simp
              · have h02k : 0 ≠ 2 * k := by omega
                simp [hr, h02k]
            · intro ⟨x1, x2⟩ _ hx
              rw [hB_ent]
              have h2 : ¬ (p1.1 = 0 ∧ x1 = 1 ∧ p2 = x2) := fun h => hx (Prod.ext h.2.1 h.2.2.symm)
              rw [if_neg (fun h => hp2k h.1), if_neg h2, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hp2k, hp0, false_and, ↓reduceIte]
            exact Finset.sum_eq_zero fun x _ => by rw [hB_ent]; simp [hp2k, hp0]
      have hBDC : ∀ (p q : Fin d₁ × Fin 2), (B * Dinv * C) p q =
          if p.1.1 = 2 * k ∧ q.1.1 = 0 ∧ p.2 = q.2 then -1
          else if p.1.1 = 0 ∧ q.1.1 = 2 * k ∧ p.2 = q.2 then 1
          else 0 := by
        intro ⟨p1, p2⟩ ⟨q1, q2⟩
        rw [Matrix.mul_apply]
        by_cases hp2k : p1.1 = 2 * k
        · have hp0 : p1.1 ≠ 0 := by omega
          rw [Finset.sum_eq_single ((1, p2) : Fin 2 × Fin 2)]
          · rw [hBD, hC_ent, hB_ent]
            simp only [hp2k, hp0, true_and, false_and, ↓reduceIte]
            have h2k0 : 2 * k ≠ 0 := by omega
            by_cases hq : q1.1 = 0 ∧ p2 = q2
            · rcases hq with ⟨hq1, rfl⟩
              rw [if_neg (fun h => by simp at h), if_pos ⟨hq1, rfl⟩, if_pos ⟨hq1, rfl⟩]; norm_num
            · have hq' : ¬ (q1.1 = 0 ∧ q2 = p2) := fun h => hq ⟨h.1, h.2.symm⟩
              rw [if_neg (fun h => by simp at h), if_neg hq', if_neg hq, if_neg (fun h => h2k0 h.1)]; norm_num
          · intro ⟨r1, r2⟩ _ hr
            rw [hBD]
            have h1 : ¬ (p1.1 = 2 * k ∧ r1 = 1 ∧ p2 = r2) := fun h => hr (Prod.ext h.2.1 h.2.2.symm)
            rw [if_neg h1, if_neg (fun h => hp0 h.1), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases hp0 : p1.1 = 0
          · rw [Finset.sum_eq_single ((0, p2) : Fin 2 × Fin 2)]
            · rw [hBD, hC_ent, hB_ent]
              simp only [hp2k, hp0, true_and, false_and, ↓reduceIte]
              have h02k : 0 ≠ 2 * k := by omega
              by_cases hq : q1.1 = 2 * k ∧ p2 = q2
              · rcases hq with ⟨hq1, rfl⟩
                rw [if_neg (fun h => h02k h.1), if_pos ⟨hq1, rfl⟩, if_neg (fun h => h02k h.1), if_pos ⟨hq1, rfl⟩]; norm_num
              · have hq' : ¬ (q1.1 = 2 * k ∧ q2 = p2) := fun h => hq ⟨h.1, h.2.symm⟩
                rw [if_neg (fun h => h02k h.1), if_neg hq', if_neg (fun h => by simp at h),
                  if_neg (fun h => h02k h.1), if_neg hq]; norm_num
            · intro ⟨r1, r2⟩ _ hr
              rw [hBD]
              have h2 : ¬ (p1.1 = 0 ∧ r1 = 0 ∧ p2 = r2) := fun h => hr (Prod.ext h.2.1 h.2.2.symm)
              rw [if_neg (fun h => hp2k h.1), if_neg h2, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hp2k, hp0, false_and, ↓reduceIte]
            exact Finset.sum_eq_zero fun r _ => by rw [hBD]; simp [hp2k, hp0]
      -- Now compare `A p q - (B * Dinv * C) p q` with `oddCycleBlowup k p q`!
      ext ⟨p1, p2⟩ ⟨q1, q2⟩
      rw [Matrix.sub_apply, hBDC]
      change oddCycleBlowup (k + 1) (⟨p1.1, by omega⟩, p2) (⟨q1.1, by omega⟩, q2) - _ =
        oddCycleBlowup k (p1, p2) (q1, q2)
      unfold oddCycleBlowup
      -- On `j < 2k`, the `k + 1` and `k` summands agree identically!
      -- On `j = 2k`: in `k + 1`, `S_{2k}` connects `2k ↔ 2k+1` (0 on `p1, q1 < 2k+1`), while in `k`, `S_{2k}` connects `2k ↔ 0`!
      -- On `j = 2k+1, 2k+2`: in `k + 1`, both are 0 on `p1, q1 < 2k+1`!
      have hsum_k1 : ∑ j : Fin (2 * (k + 1) + 1),
          oddCycle (R := ℤ) (k + 1) j ⟨p1.1, by omega⟩ ⟨q1.1, by omega⟩ *
            (if j.1 = 0 then (Matrix.of ![![(1 : ℤ), 1], ![0, 1]]) p2 q2
             else if j.1 = 1 then (Matrix.of ![![(1 : ℤ), 0], ![1, 1]]) p2 q2
             else (1 : Matrix (Fin 2) (Fin 2) ℤ) p2 q2) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * k + 1) => j.1 < 2 * k),
            oddCycle (R := ℤ) k j p1 q1 *
              (if j.1 = 0 then (Matrix.of ![![(1 : ℤ), 1], ![0, 1]]) p2 q2
               else if j.1 = 1 then (Matrix.of ![![(1 : ℤ), 0], ![1, 1]]) p2 q2
               else (1 : Matrix (Fin 2) (Fin 2) ℤ) p2 q2) := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun j : Fin d₂ => j.1 < 2 * k) Finset.univ)]
        · refine Finset.sum_nbij (fun j : Fin d₂ => if h : j.1 < 2 * k then (⟨j.1, by omega⟩ : Fin d₁) else ⟨0, by omega⟩)
            ?_ ?_ ?_ ?_
          · intro j hj; have hlt := (Finset.mem_filter.mp hj).2; simp [hlt]
          · intro j₁ hj₁ j₂ hj₂ heq
            have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
            simp only [h1, h2, ↓reduceDIte] at heq
            exact Fin.ext (congrArg (Fin.val : Fin d₁ → ℕ) heq)
          · intro j hj
            have hlt := (Finset.mem_filter.mp hj).2
            refine ⟨⟨j.1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩), ?_⟩
            simp [hlt]
          · intro j hj
            have hlt := (Finset.mem_filter.mp hj).2
            simp only [hlt, ↓reduceDIte]
            congr 1
            simp only [oddCycle, Matrix.sub_apply, Matrix.single, Matrix.of_apply]
            have hm1 : (j.1 + 1) % (2 * (k + 1) + 1) = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have hm2 : (j.1 + 1) % (2 * k + 1) = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have hiff1 : (j = (⟨p1.1, by omega⟩ : Fin d₂) ∧
                (⟨(j.1 + 1) % (2 * (k + 1) + 1), Nat.mod_lt _ (by omega)⟩ : Fin d₂) = ⟨q1.1, by omega⟩) ↔
                ((⟨j.1, by omega⟩ : Fin d₁) = p1 ∧
                  (⟨(j.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin d₁) = q1) := by
              simp [Fin.ext_iff, hm1, hm2]
            have hiff2 : ((⟨(j.1 + 1) % (2 * (k + 1) + 1), Nat.mod_lt _ (by omega)⟩ : Fin d₂) = ⟨p1.1, by omega⟩ ∧
                j = (⟨q1.1, by omega⟩ : Fin d₂)) ↔
                ((⟨(j.1 + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin d₁) = p1 ∧
                  (⟨j.1, by omega⟩ : Fin d₁) = q1) := by
              simp [Fin.ext_iff, hm1, hm2]
            simp only [hiff1, hiff2]
        · intro j _ hj
          have hge : 2 * k ≤ j.1 := not_lt.mp (by simpa using hj)
          suffices h0 : oddCycle (R := ℤ) (k + 1) j ⟨p1.1, by omega⟩ ⟨q1.1, by omega⟩ = 0 by rw [h0, zero_mul]
          simp only [oddCycle, Matrix.sub_apply, Matrix.single, Matrix.of_apply]
          have hne1 : ¬ (j = (⟨p1.1, by omega⟩ : Fin d₂) ∧
              (⟨(j.1 + 1) % (2 * (k + 1) + 1), Nat.mod_lt _ (by omega)⟩ : Fin d₂) = ⟨q1.1, by omega⟩) := by
            rintro ⟨h1, h2⟩
            have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp at hv1 hv2
            by_cases hlast : j.1 = 2 * k + 2
            · omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
          have hne2 : ¬ ((⟨(j.1 + 1) % (2 * (k + 1) + 1), Nat.mod_lt _ (by omega)⟩ : Fin d₂) = ⟨p1.1, by omega⟩ ∧
              j = (⟨q1.1, by omega⟩ : Fin d₂)) := by
            rintro ⟨h1, h2⟩
            have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp at hv1 hv2
            by_cases hlast : j.1 = 2 * k + 2
            · omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hv1; omega
          rw [if_neg hne1, if_neg hne2, sub_self]
      rw [hsum_k1]
      -- On the RHS, split `Fin (2k + 1)` into `j < 2k` and `j = 2k`!
      have hrhs_split : ∑ j : Fin (2 * k + 1),
          oddCycle (R := ℤ) k j p1 q1 *
            (if j.1 = 0 then (Matrix.of ![![(1 : ℤ), 1], ![0, 1]]) p2 q2
             else if j.1 = 1 then (Matrix.of ![![(1 : ℤ), 0], ![1, 1]]) p2 q2
             else (1 : Matrix (Fin 2) (Fin 2) ℤ) p2 q2) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * k + 1) => j.1 < 2 * k),
            oddCycle (R := ℤ) k j p1 q1 *
              (if j.1 = 0 then (Matrix.of ![![(1 : ℤ), 1], ![0, 1]]) p2 q2
               else if j.1 = 1 then (Matrix.of ![![(1 : ℤ), 0], ![1, 1]]) p2 q2
               else (1 : Matrix (Fin 2) (Fin 2) ℤ) p2 q2)) +
          oddCycle (R := ℤ) k ⟨2 * k, by omega⟩ p1 q1 * (1 : Matrix (Fin 2) (Fin 2) ℤ) p2 q2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * k + 1) => j.1 < 2 * k)]
        congr 1
        have hfilt : Finset.univ.filter (fun j : Fin (2 * k + 1) => ¬ j.1 < 2 * k) = {⟨2 * k, by omega⟩} := by
          ext j; simp [Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_singleton]
        have hne0 : (2 * k : ℕ) ≠ 0 := by omega
        have hne1 : (2 * k : ℕ) ≠ 1 := by omega
        simp [hne0, hne1]
      rw [hrhs_split]
      suffices hlast_eq : -(if p1.1 = 2 * k ∧ q1.1 = 0 ∧ p2 = q2 then (-1 : ℤ)
          else if p1.1 = 0 ∧ q1.1 = 2 * k ∧ p2 = q2 then 1 else 0) =
          oddCycle (R := ℤ) k ⟨2 * k, by omega⟩ p1 q1 * (1 : Matrix (Fin 2) (Fin 2) ℤ) p2 q2 by
        linarith
      have hSlast : oddCycle (R := ℤ) k ⟨2 * k, by omega⟩ p1 q1 =
          if p1.1 = 2 * k ∧ q1.1 = 0 then 1 else if p1.1 = 0 ∧ q1.1 = 2 * k then -1 else 0 := by
        simp only [oddCycle, Matrix.sub_apply, Matrix.single, Matrix.of_apply]
        have hmod0 : (2 * k + 1) % (2 * k + 1) = 0 := Nat.mod_self _
        have hiff1 : ((⟨2 * k, by omega⟩ : Fin d₁) = p1 ∧
            (⟨(2 * k + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin d₁) = q1) ↔
            (p1.1 = 2 * k ∧ q1.1 = 0) := by
          constructor
          · rintro ⟨ha, hb⟩; exact ⟨(congrArg Fin.val ha).symm, by rw [← congrArg Fin.val hb]; exact hmod0⟩
          · rintro ⟨ha, hb⟩; exact ⟨Fin.ext ha.symm, Fin.ext (by dsimp; rw [hmod0, hb])⟩
        have hiff2 : ((⟨(2 * k + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩ : Fin d₁) = p1 ∧
            (⟨2 * k, by omega⟩ : Fin d₁) = q1) ↔
            (p1.1 = 0 ∧ q1.1 = 2 * k) := by
          constructor
          · rintro ⟨ha, hb⟩; exact ⟨by rw [← congrArg Fin.val ha]; exact hmod0, (congrArg Fin.val hb).symm⟩
          · rintro ⟨ha, hb⟩; exact ⟨Fin.ext (by dsimp; rw [hmod0, ha]), Fin.ext hb.symm⟩
        simp only [hiff1, hiff2]
        by_cases h1 : p1.1 = 2 * k ∧ q1.1 = 0
        · have h2 : ¬ (p1.1 = 0 ∧ q1.1 = 2 * k) := by omega
          rw [if_pos h1, if_neg h2, if_pos h1, sub_zero]
        · by_cases h2 : p1.1 = 0 ∧ q1.1 = 2 * k
          · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, zero_sub]
          · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, sub_self]
      rw [hSlast, Matrix.one_apply]
      by_cases h1 : p1.1 = 2 * k ∧ q1.1 = 0
      · have h2 : ¬ (p1.1 = 0 ∧ q1.1 = 2 * k) := by omega
        by_cases hpq : p2 = q2
        · rw [if_pos ⟨h1.1, h1.2, hpq⟩, if_pos h1, if_pos hpq]; norm_num
        · rw [if_neg (fun h => hpq h.2.2), if_neg (fun h => h2 ⟨h.1, h.2.1⟩), if_pos h1, if_neg hpq]; norm_num
      · by_cases h2 : p1.1 = 0 ∧ q1.1 = 2 * k
        · by_cases hpq : p2 = q2
          · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_pos ⟨h2.1, h2.2, hpq⟩, if_neg h1, if_pos h2, if_pos hpq]; norm_num
          · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg (fun h => hpq h.2.2), if_neg h1, if_pos h2, if_neg hpq]; norm_num
        · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg (fun h => h2 ⟨h.1, h.2.1⟩), if_neg h1, if_neg h2]; norm_num
    have hdet_eq : (oddCycleBlowup (k + 1)).det = (Matrix.fromBlocks A B C Dmat).det := by
      rw [← hM_blocks]
      exact (Matrix.det_submatrix_equiv_self e (oddCycleBlowup (k + 1))).symm
    obtain ⟨A', hA'⟩ : ∃ A', A' = A := ⟨_, rfl⟩
    obtain ⟨B', hB'⟩ : ∃ B', B' = B := ⟨_, rfl⟩
    obtain ⟨C', hC'⟩ : ∃ C', C' = C := ⟨_, rfl⟩
    obtain ⟨D', hD'⟩ : ∃ D', D' = Dmat := ⟨_, rfl⟩
    obtain ⟨Di', hDi'⟩ : ∃ Di', Di' = Dinv := ⟨_, rfl⟩
    have hD_mul' : Dinv * Dmat = 1 := by
      dsimp only [Dinv]; rw [Matrix.neg_mul, ← Matrix.mul_neg]; exact hD_mul
    have hfac : Matrix.fromBlocks (1 : Matrix (Fin d₁ × Fin 2) (Fin d₁ × Fin 2) ℤ) (-B' * Di') 0 1 *
        Matrix.fromBlocks A' B' C' D' =
        Matrix.fromBlocks (A' - B' * Di' * C') 0 C' D' := by
      rw [Matrix.fromBlocks_multiply]
      congr 1
      · simp [sub_eq_add_neg, Matrix.neg_mul, Matrix.mul_assoc]
      · rw [Matrix.one_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc, hDi', hD', hD_mul', Matrix.mul_one, add_neg_cancel]
      · simp
      · simp
    have hdt := congrArg Matrix.det hfac
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one, one_mul,
      Matrix.det_fromBlocks_zero₁₂] at hdt
    rw [hdet_eq, ← hA', ← hB', ← hC', ← hD', hdt, hA', hB', hC', hD', hDi', hD_det, mul_one, hSchur, ih]

/-- Exact non-archimedean local capacity `qFin w (oddCycle k) = 1` at every finite place `w`! -/
theorem oddCycle_qFin_eq {K : Type} [Field K] [NumberField K] (k : ℕ) (hk : 1 ≤ k)
    (w : FinitePlace K) :
    qFin w (oddCycle (R := K) k) = 1 := by
  let d := 2 * k + 1
  have hnotbad : w ∉ badEntryPlaces (oddCycle (R := K) k) := by
    intro hmem
    unfold badEntryPlaces at hmem
    rw [Set.Finite.mem_toFinset] at hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨p, hp⟩
    rcases Set.mem_iUnion.mp hp with ⟨q, hgt⟩
    change 1 < w (oddCycle (R := K) k i p q) at hgt
    simp only [oddCycle, Matrix.sub_apply, Matrix.single, Matrix.of_apply] at hgt
    split_ifs at hgt <;> simp at hgt <;> linarith
  refine le_antisymm (qFin_le_one_of_not_mem_badEntryPlaces _ hnotbad) ?_
  -- Lower bound: lift `oddCycleBlowup k` via `qFin_eq_one_of_full_reduction`? Even faster: direct `det_le_pow_of_entries_le_fintype`!
  refine (le_qFin_iff w (oddCycle (R := K) k) 1).mpr fun e H G hH hG => ?_
  let U : Fin d → Matrix (Fin 2) (Fin 2) e.L := fun j =>
    if j.1 = 0 then Matrix.of ![![1, 1], ![0, 1]]
    else if j.1 = 1 then Matrix.of ![![1, 0], ![1, 1]]
    else 1
  let B : Matrix (Fin d × Fin 2) (Fin d × Fin 2) e.L := (oddCycleBlowup k).map (Int.castRingHom e.L)
  let H2 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) e.L := Matrix.kroneckerMap (· * ·) H (1 : Matrix (Fin 2) (Fin 2) e.L)
  let G2 : Matrix (Fin d × Fin 2) (Fin d × Fin 2) e.L := Matrix.kroneckerMap (· * ·) G (1 : Matrix (Fin 2) (Fin 2) e.L)
  have hB_det : e.absVal B.det = 1 := by
    have h1 : B.det = ((oddCycleBlowup k).det : e.L) := (RingHom.map_det (Int.castRingHom e.L) (oddCycleBlowup k)).symm
    rw [h1, oddCycleBlowup_det k hk, Int.cast_neg, Int.cast_one, e.absVal.map_neg, map_one]
  have hH2_det : H2.det = H.det ^ 2 := by
    dsimp only [H2]; rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one, Fintype.card_fin]
  have hG2_det : G2.det = G.det ^ 2 := by
    dsimp only [G2]; rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one, Fintype.card_fin]
  have hB_eq : B = ∑ j : Fin d, Matrix.kroneckerMap (· * ·) ((oddCycle (R := K) k j).map e.emb) (U j) := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    simp only [B, oddCycleBlowup, Matrix.map_apply, map_sum, map_mul, Matrix.sum_apply,
      Matrix.kroneckerMap_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    · simp only [oddCycle, Matrix.sub_apply, Matrix.single, Matrix.of_apply, map_sub]
      split_ifs <;> simp
    · dsimp only [U]
      by_cases h0 : j.1 = 0
      · simp only [h0, ↓reduceIte]; fin_cases r2 <;> fin_cases c2 <;> simp
      · by_cases h1 : j.1 = 1
        · simp only [h0, h1, ↓reduceIte]; fin_cases r2 <;> fin_cases c2 <;> simp
        · simp only [h0, h1, ↓reduceIte, Matrix.one_apply]; split_ifs <;> simp
  have hHBG : H2 * B * G2 =
      ∑ j : Fin d, Matrix.kroneckerMap (· * ·) (H * (oddCycle (R := K) k j).map e.emb * G) (U j) := by
    rw [hB_eq, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [H2, G2]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  let T := tupleMaxEntry e.absVal (fun j => H * (oddCycle (R := K) k j).map e.emb * G)
  have hT_nn : 0 ≤ T := tupleMaxEntry_nonneg _ _
  have hent_le : ∀ r c : Fin d × Fin 2, e.absVal ((H2 * B * G2) r c) ≤ T := by
    intro ⟨r1, r2⟩ ⟨c1, c2⟩
    rw [hHBG, Matrix.sum_apply]
    obtain ⟨j₀, _, hj₀⟩ := (show IsNonarchimedean e.absVal from e.nonarch).finset_image_add_of_nonempty
      (fun j : Fin d => (Matrix.kroneckerMap (· * ·) (H * (oddCycle (R := K) k j).map e.emb * G) (U j)) (r1, r2) (c1, c2))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    refine hj₀.trans ?_
    rw [Matrix.kroneckerMap_apply, map_mul]
    have hU_le1 : e.absVal (U j₀ r2 c2) ≤ 1 := by
      dsimp only [U]
      split_ifs <;> fin_cases r2 <;> fin_cases c2 <;> simp
    calc e.absVal ((H * (oddCycle (R := K) k j₀).map e.emb * G) r1 c1) * e.absVal (U j₀ r2 c2)
        ≤ T * 1 := mul_le_mul (entry_le_tupleMaxEntry e.absVal _ j₀ r1 c1) hU_le1 (e.absVal.nonneg _) hT_nn
      _ = T := mul_one T
  have hdet_le := det_le_pow_of_entries_le_fintype (v := e.absVal) e.nonarch hT_nn hent_le
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Matrix.det_mul, Matrix.det_mul, hH2_det, hG2_det, map_mul, map_mul, hB_det, mul_one,
    ← map_mul, ← mul_pow, map_pow] at hdet_le
  unfold finObj
  change 1 ≤ T * (e.absVal (H.det * G.det)) ^ (-(1 : ℝ) / (d : ℝ))
  have hHG_pos : 0 < e.absVal (H.det * G.det) := e.absVal.pos (mul_ne_zero hH.ne_zero hG.ne_zero)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2d_ne : d * 2 ≠ 0 := by omega
  have hpow_le : (e.absVal (H.det * G.det)) ^ ((1 : ℝ) / (d : ℝ)) ≤ T := by
    have h1 : ((e.absVal (H.det * G.det)) ^ ((1 : ℝ) / (d : ℝ))) ^ (d * 2) = e.absVal (H.det * G.det) ^ 2 := by
      rw [← Real.rpow_natCast _ (d * 2), ← Real.rpow_mul hHG_pos.le]
      have : (1 : ℝ) / (d : ℝ) * ((d * 2 : ℕ) : ℝ) = (2 : ℕ) := by push_cast; field_simp [hd_pos.ne']
      rw [this, Real.rpow_natCast]
    exact le_of_pow_le_pow_left₀ h2d_ne hT_nn (h1.trans_le hdet_le)
  have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hHG_pos.le (-(1 : ℝ) / (d : ℝ)))
  have hcancel : (e.absVal (H.det * G.det)) ^ ((1 : ℝ) / (d : ℝ)) *
      (e.absVal (H.det * G.det)) ^ (-(1 : ℝ) / (d : ℝ)) = 1 := by
    rw [← Real.rpow_add hHG_pos]; ring_nf; exact Real.rpow_zero _
  rwa [hcancel] at hmul

/-- **Exact global height of odd skew cycles `C_{2k+1}` (`k ≥ 1`)** over EVERY number field `K`:
`DB (oddCycle k) = ((2k + 1) / 2) * log 2`! -/
theorem oddCycle_DB_eq {K : Type} [Field K] [NumberField K] (k : ℕ) (hk : 1 ≤ k) :
    DB (oddCycle (R := K) k) = (((2 * k + 1 : ℕ) : ℝ) / 2) * Real.log 2 := by
  unfold DB
  simp_rw [oddCycle_qArch_eq k hk, oddCycle_qFin_eq k hk, Real.log_one, mul_zero, tsum_zero, add_zero]
  rw [← Finset.sum_mul, sum_infWeight_eq_one, one_mul, Real.log_sqrt zero_le_two]
  ring

/-- The golden-ratio triple `G_3 = (I_3, E_{01} + E_{12}, E_{10} - E_{21})`. -/
def goldenTriple {R : Type*} [Ring R] : Fin 3 → Matrix (Fin 3) (Fin 3) R
  | 0 => 1
  | 1 => Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
  | 2 => Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, -1, 0]]

theorem goldenTriple_det_pencil {R : Type*} [CommRing R] (z : Fin 3 → R) :
    (∑ i : Fin 3, z i • goldenTriple (R := R) i).det = (z 0) ^ 3 := by
  rw [Matrix.det_fin_three]
  simp [Fin.sum_univ_three, goldenTriple, Matrix.one_apply]
  ring

theorem goldenTriple_isFull {F : Type*} [Field F] : IsFull (goldenTriple (R := F)) := by
  intro U
  have hle : U ≤ imageSpan (goldenTriple (R := F)) U := by
    calc U = Submodule.map (Matrix.toLin' (1 : Matrix (Fin 3) (Fin 3) F)) U := by
            ext v; simp [Matrix.toLin'_apply]
      _ ≤ imageSpan (goldenTriple (R := F)) U :=
            le_iSup (fun i => U.map (Matrix.toLin' (goldenTriple (R := F) i))) (0 : Fin 3)
  exact Submodule.finrank_mono hle

theorem goldenTriple_not_satisfiesF {F : Type*} [Field F] : ¬ SatisfiesF (goldenTriple (R := F)) := by
  rintro ⟨P, Q, hP, hQ, htri, hdiag⟩
  let A := P * goldenTriple (R := F) 0 * Q
  let B := P * goldenTriple (R := F) 1 * Q
  let C := P * goldenTriple (R := F) 2 * Q
  have hA_eq : A = P * Q := by simp [A, goldenTriple]
  have hA_u : IsUnit A.det := by rw [hA_eq, Matrix.det_mul]; exact hP.mul hQ
  have hA_diag : ∀ r : Fin 3, A r r ≠ 0 := by
    have hprod : (∏ r : Fin 3, A r r) ≠ 0 := by rw [← det_of_isUpperTri (htri 0)]; exact hA_u.ne_zero
    exact fun r => (Finset.prod_ne_zero_iff.mp hprod) r (Finset.mem_univ r)
  have hB_diag : ∀ r : Fin 3, B r r = 0 := fun r => by
    obtain ⟨i₀, _, hi₀⟩ := hdiag r
    have h0 := hi₀ 0 (hA_diag r)
    by_contra hne
    have h1 := hi₀ 1 hne
    exact absurd (h0.trans h1.symm) (by decide)
  have hC_diag : ∀ r : Fin 3, C r r = 0 := fun r => by
    obtain ⟨i₀, _, hi₀⟩ := hdiag r
    have h0 := hi₀ 0 (hA_diag r)
    by_contra hne
    have h2 := hi₀ 2 hne
    exact absurd (h0.trans h2.symm) (by decide)
  have hAinv_tri : IsUpperTri A⁻¹ := isUpperTri_nonsing_inv (htri 0) hA_u
  have hAinvB_tri : IsUpperTri (A⁻¹ * B) := isUpperTri_mul hAinv_tri (htri 1)
  have hAinvC_tri : IsUpperTri (A⁻¹ * C) := isUpperTri_mul hAinv_tri (htri 2)
  let X : Matrix (Fin 3) (Fin 3) F := (A⁻¹ * B) * (A⁻¹ * C)
  have hX_tri : IsUpperTri X := isUpperTri_mul hAinvB_tri hAinvC_tri
  have hX_diag : ∀ r : Fin 3, X r r = 0 := fun r => by
    dsimp only [X]
    rw [mul_diag_of_isUpperTri hAinvB_tri hAinvC_tri r, mul_diag_of_isUpperTri hAinv_tri (htri 1) r]
    change A⁻¹ r r * B r r * (A⁻¹ * C) r r = 0
    rw [hB_diag r, mul_zero, zero_mul]
  have hconj : X = Q⁻¹ * (goldenTriple (R := F) 1 * goldenTriple (R := F) 2) * Q := by
    have hAinv : A⁻¹ = Q⁻¹ * P⁻¹ := by rw [hA_eq, Matrix.mul_inv_rev]
    dsimp only [X, B, C]
    rw [hAinv]
    calc (Q⁻¹ * P⁻¹) * (P * goldenTriple 1 * Q) * ((Q⁻¹ * P⁻¹) * (P * goldenTriple 2 * Q))
        = Q⁻¹ * (P⁻¹ * P) * goldenTriple 1 * (Q * Q⁻¹) * (P⁻¹ * P) * goldenTriple 2 * Q := by
            simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * (goldenTriple 1 * goldenTriple 2) * Q := by
            rw [Matrix.nonsing_inv_mul P hP, Matrix.mul_nonsing_inv Q hQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  -- `X^3 = 0` for EVERY strictly upper triangular `3 × 3` matrix (in ALL characteristics!), while `(M_1 M_2)^3 = diag(1, -1, 0) ≠ 0`!
  have hX3 : X * X * X = 0 := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_three]
    have h00 := hX_diag 0; have h11 := hX_diag 1; have h22 := hX_diag 2
    have h10 := hX_tri 1 0 (by decide); have h20 := hX_tri 2 0 (by decide); have h21 := hX_tri 2 1 (by decide)
    fin_cases r <;> fin_cases c <;> simp [h00, h11, h22, h10, h20, h21]
  have hM3_ne : (goldenTriple (R := F) 1 * goldenTriple (R := F) 2) *
      (goldenTriple (R := F) 1 * goldenTriple (R := F) 2) *
      (goldenTriple (R := F) 1 * goldenTriple (R := F) 2) ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, goldenTriple] at h00
  have hconj3 : Q⁻¹ * ((goldenTriple (R := F) 1 * goldenTriple (R := F) 2) *
      (goldenTriple (R := F) 1 * goldenTriple (R := F) 2) *
      (goldenTriple (R := F) 1 * goldenTriple (R := F) 2)) * Q = 0 := by
    rw [← hX3, hconj]
    calc Q⁻¹ * (goldenTriple 1 * goldenTriple 2 * (goldenTriple 1 * goldenTriple 2) *
          (goldenTriple 1 * goldenTriple 2)) * Q
        = Q⁻¹ * (goldenTriple 1 * goldenTriple 2) * (Q * Q⁻¹) * (goldenTriple 1 * goldenTriple 2) *
          (Q * Q⁻¹) * (goldenTriple 1 * goldenTriple 2) * Q := by
            rw [Matrix.mul_nonsing_inv Q hQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  apply hM3_ne
  let M3 := (goldenTriple (R := F) 1 * goldenTriple (R := F) 2) *
      (goldenTriple (R := F) 1 * goldenTriple (R := F) 2) *
      (goldenTriple (R := F) 1 * goldenTriple (R := F) 2)
  calc M3 = (Q * Q⁻¹) * M3 * (Q * Q⁻¹) := by
            rw [Matrix.mul_nonsing_inv Q hQ, Matrix.one_mul, Matrix.mul_one]
    _ = Q * (Q⁻¹ * M3 * Q) * Q⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hconj3, Matrix.mul_zero, Matrix.zero_mul]

/-- **Exact global height of the golden-ratio triple `G_3`** over EVERY number field `K`:
`DB goldenTriple = (5 / 2) * log ((1 + √5) / 2)` (`exp (2 * DB) = φ^5`)! -/
theorem goldenTriple_DB_eq {K : Type} [Field K] [NumberField K] :
    DB (goldenTriple (R := K)) = (5 / 2 : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφ_pos : 0 < φ := by positivity
  have hφ_sq : φ ^ 2 = φ + 1 := by
    dsimp only [φ]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hφ_inv1 : φ⁻¹ + φ⁻¹ ^ 2 = 1 := by
    field_simp [hφ_pos.ne']; linarith
  have hφ_inv2 : φ⁻¹ ^ 3 + 2 * φ⁻¹ ^ 2 = 1 := by
    have h1 : φ ^ 3 = 2 * φ + 1 := by nlinarith
    field_simp [hφ_pos.ne']; linarith
  -- Finite places: `qFin w = 1` (integral + `M 0 = I_3` has `det = 1`)!
  have hqFin : ∀ w : FinitePlace K, qFin w (goldenTriple (R := K)) = 1 := by
    intro w
    have hnotbad : w ∉ badEntryPlaces (goldenTriple (R := K)) := by
      intro hmem
      unfold badEntryPlaces at hmem; rw [Set.Finite.mem_toFinset] at hmem
      rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp hi with ⟨p, hp⟩
      rcases Set.mem_iUnion.mp hp with ⟨q, hgt⟩
      change 1 < w (goldenTriple (R := K) i p q) at hgt
      fin_cases i <;> fin_cases p <;> fin_cases q <;> simp [goldenTriple] at hgt <;> linarith
    refine le_antisymm (qFin_le_one_of_not_mem_badEntryPlaces _ hnotbad) ?_
    refine (le_qFin_iff w (goldenTriple (R := K)) 1).mpr fun e H G hH hG => ?_
    let T := tupleMaxEntry e.absVal (fun i => H * (goldenTriple (R := K) i).map e.emb * G)
    have hT_nn : 0 ≤ T := tupleMaxEntry_nonneg _ _
    have h0_eq : H * (goldenTriple (R := K) 0).map e.emb * G = H * G := by
      have : (goldenTriple (R := K) 0).map e.emb = 1 := by ext p q; simp [goldenTriple, Matrix.one_apply]
      rw [this, Matrix.mul_one]
    have hdet_le : e.absVal (H.det * G.det) ≤ T ^ 3 := by
      rw [← Matrix.det_mul, ← h0_eq]
      have h1 := det_le_pow_of_entries_le_fintype (v := e.absVal) e.nonarch
        hT_nn (fun r c => entry_le_tupleMaxEntry e.absVal (fun i => H * (goldenTriple (R := K) i).map e.emb * G) 0 r c)
      simpa using h1
    unfold finObj
    change 1 ≤ T * e.absVal (H.det * G.det) ^ (-(1 : ℝ) / ((3 : ℕ) : ℝ))
    have hHG_pos : 0 < e.absVal (H.det * G.det) := e.absVal.pos (mul_ne_zero hH.ne_zero hG.ne_zero)
    have hpow_le : e.absVal (H.det * G.det) ^ ((1 : ℝ) / 3) ≤ T := by
      have h1 : (e.absVal (H.det * G.det) ^ ((1 : ℝ) / 3)) ^ 3 = e.absVal (H.det * G.det) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hHG_pos.le]; norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hT_nn (h1.trans_le hdet_le)
    have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hHG_pos.le (-(1 : ℝ) / (3 : ℕ)))
    have hcancel : e.absVal (H.det * G.det) ^ ((1 : ℝ) / 3) * e.absVal (H.det * G.det) ^ (-(1 : ℝ) / (3 : ℕ)) = 1 := by
      rw [← Real.rpow_add hHG_pos]; norm_num
    rwa [hcancel] at hmul
  -- Infinite places: `qArch v = φ^(5/6)` via `H₀ = G₀ = diag(φ^{-1/4}, φ^{-3/4}, φ^{-1/4})` + `doubly_balanced_frob_lower_bound`!
  have hqArch : ∀ v : InfinitePlace K, qArch v (goldenTriple (R := K)) = φ ^ ((5 : ℝ) / 6) := by
    intro v
    let a : ℝ := φ ^ (-(1 : ℝ) / 4)
    let b : ℝ := φ ^ (-(3 : ℝ) / 4)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hφ_pos _
    have hb_pos : 0 < b := Real.rpow_pos_of_pos hφ_pos _
    have ha4 : a ^ 4 = φ⁻¹ := by
      dsimp only [a]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hφ_pos.le]; norm_num; exact Real.rpow_neg_one φ
    have hb4 : b ^ 4 = φ⁻¹ ^ 3 := by
      dsimp only [b]; rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hφ_pos.le]
      have : -(3 : ℝ) / 4 * (4 : ℕ) = -((3 : ℕ) : ℝ) := by norm_num
      rw [this, Real.rpow_neg hφ_pos.le, Real.rpow_natCast, inv_pow]
    have ha2b2 : a ^ 2 * b ^ 2 = φ⁻¹ ^ 2 := by
      dsimp only [a, b]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hφ_pos.le,
        ← Real.rpow_mul hφ_pos.le, ← Real.rpow_add hφ_pos]
      have : -(1 : ℝ) / 4 * (2 : ℕ) + -(3 : ℝ) / 4 * (2 : ℕ) = -(2 : ℝ) := by norm_num
      rw [this, Real.rpow_neg hφ_pos.le, Real.rpow_two, inv_pow]
    let H₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(a : ℂ), (b : ℂ), (a : ℂ)]
    have hH₀_u : IsUnit H₀.det := by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      exact isUnit_iff_ne_zero.mpr (by simp [ha_pos.ne', hb_pos.ne'])
    have hH₀_det : ‖H₀.det * H₀.det‖ = φ ^ (-(5 : ℝ) / 2) := by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      repeat rw [norm_mul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.norm_real, Real.norm_of_nonneg ha_pos.le, Real.norm_of_nonneg hb_pos.le]
      dsimp only [a, b]
      repeat rw [← Real.rpow_add hφ_pos]
      congr 1; norm_num
    let B : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun i => H₀ * (goldenTriple (R := K) i).map v.embedding * H₀
    have hmap : ∀ i, (goldenTriple (R := K) i).map v.embedding = goldenTriple (R := ℂ) i := fun i => by
      fin_cases i <;> (ext r c; fin_cases r <;> fin_cases c <;> simp [goldenTriple])
    have hB0 : B 0 = Matrix.of ![![((a ^ 2 : ℝ) : ℂ), 0, 0], ![0, ((b ^ 2 : ℝ) : ℂ), 0], ![0, 0, ((a ^ 2 : ℝ) : ℂ)]] := by
      ext r c; dsimp only [B]; rw [hmap 0]
      fin_cases r <;> fin_cases c <;>
        (simp [H₀, goldenTriple, Matrix.mul_apply, Fin.sum_univ_three]; try push_cast; try ring)
    have hB1 : B 1 = Matrix.of ![![0, ((a * b : ℝ) : ℂ), 0], ![0, 0, ((a * b : ℝ) : ℂ)], ![0, 0, 0]] := by
      ext r c; dsimp only [B]; rw [hmap 1]
      fin_cases r <;> fin_cases c <;>
        (simp [H₀, goldenTriple, Matrix.mul_apply, Fin.sum_univ_three]; try push_cast; try ring)
    have hB2 : B 2 = Matrix.of ![![0, 0, 0], ![((a * b : ℝ) : ℂ), 0, 0], ![0, -((a * b : ℝ) : ℂ), 0]] := by
      ext r c; dsimp only [B]; rw [hmap 2]
      fin_cases r <;> fin_cases c <;>
        (simp [H₀, goldenTriple, Matrix.mul_apply, Fin.sum_univ_three]; try push_cast; try ring)
    have hd0 : a ^ 2 * a ^ 2 + a * b * (a * b) = 1 := by
      rw [show a ^ 2 * a ^ 2 = a ^ 4 by ring, show a * b * (a * b) = a ^ 2 * b ^ 2 by ring, ha4, ha2b2, hφ_inv1]
    have hd1 : b ^ 2 * b ^ 2 + a * b * (a * b) + a * b * (a * b) = 1 := by
      rw [show b ^ 2 * b ^ 2 = b ^ 4 by ring, show a * b * (a * b) = a ^ 2 * b ^ 2 by ring, hb4, ha2b2]
      linarith [hφ_inv2]
    have hBL : ∑ i : Fin 3, (B i)ᴴ * B i = ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      rw [Fin.sum_univ_three, hB0, hB1, hB2]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.smul_apply, Fin.sum_univ_three, Complex.star_def,
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add, hd0, hd1]
    have hBR : ∑ i : Fin 3, B i * (B i)ᴴ = ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      rw [Fin.sum_univ_three, hB0, hB1, hB2]
      ext r c
      fin_cases r <;> fin_cases c <;>
        simp [Matrix.add_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
          Matrix.of_apply, Matrix.smul_apply, Fin.sum_univ_three, Complex.star_def,
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add, hd0, hd1]
    apply le_antisymm
    · have h1 := qArch_le v (goldenTriple (R := K)) hH₀_u hH₀_u
      refine h1.trans_eq ?_
      unfold archObj
      have hfrob : ∑ i : Fin 3, frobNormSq (B i) = 3 := by
        simp_rw [frobNormSq_eq_trace_re]
        rw [← Complex.re_sum, ← Matrix.trace_sum, hBL]
        simp [Matrix.trace_one]
      change Real.sqrt ((∑ i : Fin 3, frobNormSq (B i)) / ((3 : ℕ) : ℝ)) *
        ‖H₀.det * H₀.det‖ ^ (-(1 : ℝ) / ((3 : ℕ) : ℝ)) = φ ^ ((5 : ℝ) / 6)
      rw [hfrob, hH₀_det, ← Real.rpow_mul hφ_pos.le]
      norm_num
    · refine (le_qArch_iff v (goldenTriple (R := K)) _).mpr fun H G hH hG => ?_
      let H' := H * H₀⁻¹
      let G' := H₀⁻¹ * G
      have hH₀inv_u : IsUnit H₀⁻¹.det := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact isUnit_iff_ne_zero.mpr (inv_ne_zero hH₀_u.ne_zero)
      have hH'_u : IsUnit H'.det := by rw [Matrix.det_mul]; exact hH.mul hH₀inv_u
      have hG'_u : IsUnit G'.det := by rw [Matrix.det_mul]; exact hH₀inv_u.mul hG
      have hrew : ∀ i, H * (goldenTriple (R := K) i).map v.embedding * G = H' * B i * G' := fun i => by
        dsimp only [H', G', B]
        calc H * (goldenTriple i).map v.embedding * G
            = H * (H₀⁻¹ * H₀) * (goldenTriple i).map v.embedding * (H₀ * H₀⁻¹) * G := by
                rw [Matrix.nonsing_inv_mul H₀ hH₀_u, Matrix.mul_nonsing_inv H₀ hH₀_u]; simp only [Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      have hlb := doubly_balanced_frob_lower_bound (by omega : 1 ≤ 3) B one_pos hBL hBR hH'_u hG'_u
      simp_rw [← hrew] at hlb
      have hdet_rel : ‖H'.det * G'.det‖ = ‖H.det * G.det‖ * φ ^ ((5 : ℝ) / 2) := by
        have h1 : H'.det * G'.det = (H.det * G.det) * (H₀.det * H₀.det)⁻¹ := by
          dsimp only [H', G']
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; ring
        rw [h1, norm_mul, norm_inv, hH₀_det, ← Real.rpow_neg hφ_pos.le]
        congr 1; ring
      unfold archObj
      have hHG_pos : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
      have hdiv : ‖H'.det * G'.det‖ ^ ((2 : ℝ) / 3) ≤
          (∑ i : Fin 3, frobNormSq (H * (goldenTriple (R := K) i).map v.embedding * G)) / ((3 : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < ((3 : ℕ) : ℝ))]; push_cast at hlb ⊢; linarith
      have hrt := Real.sqrt_le_sqrt hdiv
      rw [hdet_rel, Real.mul_rpow hHG_pos.le (Real.rpow_pos_of_pos hφ_pos _).le,
        ← Real.rpow_mul hφ_pos.le, Real.sqrt_mul (Real.rpow_nonneg hHG_pos.le _),
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hHG_pos.le, ← Real.rpow_mul hφ_pos.le] at hrt
      have hmul := mul_le_mul_of_nonneg_right hrt (Real.rpow_nonneg hHG_pos.le (-(1 : ℝ) / ((3 : ℕ) : ℝ)))
      have hcancel : ‖H.det * G.det‖ ^ ((2 : ℝ) / 3 * (1 / 2)) *
          ‖H.det * G.det‖ ^ (-(1 : ℝ) / ((3 : ℕ) : ℝ)) = 1 := by
        rw [← Real.rpow_add hHG_pos]; norm_num
      have hphi_exp : (5 : ℝ) / 2 * ((2 : ℝ) / 3) * (1 / 2) = (5 : ℝ) / 6 := by norm_num
      rw [hphi_exp] at hmul
      calc φ ^ ((5 : ℝ) / 6) = 1 * φ ^ ((5 : ℝ) / 6) := (one_mul _).symm
        _ = (‖H.det * G.det‖ ^ ((2 : ℝ) / 3 * (1 / 2)) * φ ^ ((5 : ℝ) / 6)) *
              ‖H.det * G.det‖ ^ (-(1 : ℝ) / ((3 : ℕ) : ℝ)) := by
            rw [mul_right_comm, hcancel]
        _ ≤ _ := hmul
  unfold DB
  simp_rw [hqArch, hqFin, Real.log_one, mul_zero, tsum_zero, add_zero, Real.log_rpow hφ_pos]
  rw [← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
  push_cast; ring

/-- Loop-augmented odd skew cycle `M^{(2k+1)} = (E_{00}, S_0, ..., S_{2k})`. -/
def loopCycle {R : Type*} [Ring R] (k : ℕ) :
    Fin (2 * k + 2) → Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) R :=
  fun i =>
    if h : i.1 = 0 then Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1
    else oddCycle (R := R) k ⟨i.1 - 1, by omega⟩

theorem loopCycle_isStrictlyFull {K : Type} [Field K] [NumberField K] (k : ℕ) (hk : 1 ≤ k) :
    IsStrictlyFull (loopCycle (R := K) k) := by
  have hodd := oddCycle_isStrictlyFull (K := K) k hk
  have hmono : ∀ U : Submodule K (Fin (2 * k + 1) → K),
      imageSpan (oddCycle (R := K) k) U ≤ imageSpan (loopCycle (R := K) k) U := by
    intro U
    refine iSup_le fun j => ?_
    have heq : loopCycle (R := K) k ⟨j.1 + 1, by omega⟩ = oddCycle (R := K) k j := by
      simp [loopCycle]
    rw [← heq]
    exact le_iSup (fun i => U.map (Matrix.toLin' (loopCycle (R := K) k i))) ⟨j.1 + 1, by omega⟩
  exact ⟨fun U => (hodd.1 U).trans (Submodule.finrank_mono (hmono U)),
    fun U hU0 hUtop => lt_of_lt_of_le (hodd.2 U hU0 hUtop) (Submodule.finrank_mono (hmono U))⟩

/-- Exact non-archimedean local capacity `qFin w (loopCycle k) = 1` at every finite place `w`,
certified by the orthogonal signed permutation matrix `A = E_{00} + ∑_{r < k} S_{2r+1}` (`A Aᵀ = I`). -/
theorem loopCycle_qFin_eq {K : Type} [Field K] [NumberField K] (k : ℕ) (hk : 1 ≤ k)
    (w : FinitePlace K) :
    qFin w (loopCycle (R := K) k) = 1 := by
  let d := 2 * k + 1
  have hnotbad : w ∉ badEntryPlaces (loopCycle (R := K) k) := by
    intro hmem
    unfold badEntryPlaces at hmem; rw [Set.Finite.mem_toFinset] at hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨p, hp⟩
    rcases Set.mem_iUnion.mp hp with ⟨q, hgt⟩
    change 1 < w (loopCycle (R := K) k i p q) at hgt
    dsimp only [loopCycle] at hgt
    split_ifs at hgt
    · simp only [Matrix.single, Matrix.of_apply] at hgt
      split_ifs at hgt <;> simp at hgt <;> linarith
    · simp only [oddCycle, Matrix.sub_apply, Matrix.single, Matrix.of_apply] at hgt
      split_ifs at hgt <;> simp at hgt <;> linarith
  refine le_antisymm (qFin_le_one_of_not_mem_badEntryPlaces _ hnotbad) ?_
  refine (le_qFin_iff w (loopCycle (R := K) k) 1).mpr fun e H G hH hG => ?_
  -- Take `A_Z = E_{00} + ∑_{r < k} S_{2r+1} ∈ Mat_d(ℤ)`!
  let A_Z : Matrix (Fin d) (Fin d) ℤ :=
    loopCycle (R := ℤ) k ⟨0, by omega⟩ + ∑ r : Fin k, loopCycle (R := ℤ) k ⟨2 * r.1 + 2, by omega⟩
  have hA_ent : ∀ p q : Fin d, A_Z p q =
      if p.1 = 0 ∧ q.1 = 0 then 1
      else if p.1 % 2 = 1 ∧ q.1 = p.1 + 1 then 1
      else if p.1 ≠ 0 ∧ p.1 % 2 = 0 ∧ p.1 = q.1 + 1 then -1
      else 0 := by
    intro p q
    dsimp only [A_Z]
    rw [Matrix.add_apply, Matrix.sum_apply]
    have h0 : loopCycle (R := ℤ) k ⟨0, by omega⟩ p q = if p.1 = 0 ∧ q.1 = 0 then 1 else 0 := by
      simp only [loopCycle, ↓reduceDIte, Matrix.single, Matrix.of_apply, Fin.ext_iff]
      by_cases hp : p.1 = 0 <;> by_cases hq : q.1 = 0 <;> simp [hp, hq, eq_comm]
    have hterm : ∀ r : Fin k, loopCycle (R := ℤ) k ⟨2 * r.1 + 2, by omega⟩ p q =
        if p.1 = 2 * r.1 + 1 ∧ q.1 = 2 * r.1 + 2 then 1
        else if p.1 = 2 * r.1 + 2 ∧ q.1 = 2 * r.1 + 1 then -1
        else 0 := fun r => by
      have hne0 : 2 * r.1 + 2 ≠ 0 := by omega
      simp only [loopCycle, hne0, ↓reduceDIte, oddCycle, Matrix.sub_apply, Matrix.single, Matrix.of_apply, Fin.ext_iff]
      have hmod : (2 * r.1 + 2 - 1 + 1) % (2 * k + 1) = 2 * r.1 + 2 := Nat.mod_eq_of_lt (by omega)
      have hsub : 2 * r.1 + 2 - 1 = 2 * r.1 + 1 := by omega
      rw [hmod, hsub]
      by_cases h1 : p.1 = 2 * r.1 + 1 ∧ q.1 = 2 * r.1 + 2
      · rcases h1 with ⟨hp, hq⟩
        have hne : 2 * r.1 + 1 ≠ 2 * r.1 + 2 := by omega
        simp [hp, hq, hne, hne.symm]
      · by_cases h2 : p.1 = 2 * r.1 + 2 ∧ q.1 = 2 * r.1 + 1
        · rcases h2 with ⟨hp, hq⟩
          have hne : 2 * r.1 + 1 ≠ 2 * r.1 + 2 := by omega
          simp [hp, hq, hne, hne.symm]
        · have h1' : ¬ (2 * r.1 + 1 = p.1 ∧ 2 * r.1 + 2 = q.1) := fun h => h1 ⟨h.1.symm, h.2.symm⟩
          have h2' : ¬ (2 * r.1 + 2 = p.1 ∧ 2 * r.1 + 1 = q.1) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
          simp [h1, h2, h1', h2']
    rw [h0]; simp_rw [hterm]
    by_cases hp0 : p.1 = 0
    · have hsum0 : ∑ r : Fin k, (if p.1 = 2 * r.1 + 1 ∧ q.1 = 2 * r.1 + 2 then (1 : ℤ)
          else if p.1 = 2 * r.1 + 2 ∧ q.1 = 2 * r.1 + 1 then -1 else 0) = 0 :=
        Finset.sum_eq_zero fun r _ => by simp [show p.1 ≠ 2 * r.1 + 1 by omega, show p.1 ≠ 2 * r.1 + 2 by omega]
      rw [hsum0, add_zero]
      by_cases hq0 : q.1 = 0 <;> simp [hp0, hq0]
    · simp only [hp0, false_and, ↓reduceIte, zero_add]
      by_cases hodd : p.1 % 2 = 1
      · let r₀ : Fin k := ⟨(p.1 - 1) / 2, by omega⟩
        have hr₀ : 2 * r₀.1 + 1 = p.1 := by dsimp [r₀]; omega
        rw [Finset.sum_eq_single r₀]
        · rw [hr₀, show p.1 + 1 = 2 * r₀.1 + 2 by omega]
          have hne : p.1 ≠ 2 * r₀.1 + 2 := by omega
          by_cases hq : q.1 = 2 * r₀.1 + 2 <;> simp [hodd, hq, hne]
        · intro r _ hr
          have hne1 : p.1 ≠ 2 * r.1 + 1 := fun h => hr (Fin.ext (by dsimp [r₀]; omega))
          have hne2 : p.1 ≠ 2 * r.1 + 2 := by omega
          simp [hne1, hne2]
        · intro h; exact absurd (Finset.mem_univ r₀) h
      · have heven : p.1 % 2 = 0 := by omega
        let r₀ : Fin k := ⟨(p.1 - 2) / 2, by omega⟩
        have hr₀ : 2 * r₀.1 + 2 = p.1 := by dsimp [r₀]; omega
        rw [Finset.sum_eq_single r₀]
        · rw [hr₀]
          have hne : p.1 ≠ 2 * r₀.1 + 1 := by omega
          have hiff : p.1 = q.1 + 1 ↔ q.1 = 2 * r₀.1 + 1 := by omega
          have hR1 : ¬ (p.1 = 0 ∧ q.1 = 0) := fun h => hp0 h.1
          have hR2 : ¬ (p.1 % 2 = 1 ∧ q.1 = p.1 + 1) := fun h => hodd h.1
          have hL1 : ¬ (p.1 = 2 * r₀.1 + 1 ∧ q.1 = p.1) := fun h => hne h.1
          by_cases hq : q.1 = 2 * r₀.1 + 1
          · rw [if_neg hL1, if_pos ⟨rfl, hq⟩, if_neg hR2, if_pos ⟨hp0, heven, hiff.mpr hq⟩]
          · have hL2 : ¬ (p.1 = p.1 ∧ q.1 = 2 * r₀.1 + 1) := fun h => hq h.2
            have hR3 : ¬ (p.1 ≠ 0 ∧ p.1 % 2 = 0 ∧ p.1 = q.1 + 1) := fun h => hq (hiff.mp h.2.2)
            rw [if_neg hL1, if_neg hL2, if_neg hR2, if_neg hR3]
        · intro r _ hr
          have hne1 : p.1 ≠ 2 * r.1 + 1 := by omega
          have hne2 : p.1 ≠ 2 * r.1 + 2 := fun h => hr (Fin.ext (by dsimp [r₀]; omega))
          simp [hne1, hne2]
        · intro h; exact absurd (Finset.mem_univ r₀) h
  have hA_orth : A_Z * A_Zᵀ = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.transpose_apply, hA_ent]
    by_cases hp0 : p.1 = 0
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
      · by_cases hq0 : q.1 = 0
        · have hpq : p = q := Fin.ext (by omega)
          simp [hq0, hpq]
        · have hpq : p ≠ q := fun h => hq0 (by rw [← h]; exact hp0)
          have hR2 : ¬ (q.1 % 2 = 1 ∧ 0 = q.1 + 1) := fun h => by omega
          have hR3 : ¬ (q.1 ≠ 0 ∧ q.1 % 2 = 0 ∧ q.1 = 0 + 1) := fun h => by omega
          rw [if_pos ⟨hp0, rfl⟩, if_neg (fun h => hq0 h.1), if_neg hR2, if_neg hR3, mul_zero, if_neg hpq]
      · intro x _ hx; have hx0 : x.1 ≠ 0 := fun h => hx (Fin.ext h); simp [hp0, hx0]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hodd : p.1 % 2 = 1
      · let x₀ : Fin d := ⟨p.1 + 1, by omega⟩
        rw [Finset.sum_eq_single x₀]
        · by_cases hpq : p = q
          · subst hpq; simp [hp0, hodd, x₀]
          · have hne1 : ¬ (q.1 = 0 ∧ x₀.1 = 0) := by dsimp [x₀]; omega
            have hne2 : ¬ (q.1 % 2 = 1 ∧ x₀.1 = q.1 + 1) := by dsimp [x₀]; intro h; exact hpq (Fin.ext (by omega))
            have hne3 : ¬ (q.1 ≠ 0 ∧ q.1 % 2 = 0 ∧ q.1 = x₀.1 + 1) := by dsimp [x₀]; omega
            have h_rhs : (if q.1 = 0 ∧ x₀.1 = 0 then (1 : ℤ)
                else if q.1 % 2 = 1 ∧ x₀.1 = q.1 + 1 then 1
                else if q.1 ≠ 0 ∧ q.1 % 2 = 0 ∧ q.1 = x₀.1 + 1 then -1 else 0) = 0 := by
              rw [if_neg hne1, if_neg hne2, if_neg hne3]
            rw [h_rhs, mul_zero, if_neg hpq]
        · intro x _ hx; have hne : x.1 ≠ p.1 + 1 := fun h => hx (Fin.ext h); simp [hp0, hodd, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have heven : p.1 % 2 = 0 := by omega
        let x₀ : Fin d := ⟨p.1 - 1, by omega⟩
        have hx₀_add : x₀.1 + 1 = p.1 := by dsimp [x₀]; omega
        rw [Finset.sum_eq_single x₀]
        · by_cases hpq : p = q
          · subst hpq
            have h_val : (if p.1 = 0 ∧ x₀.1 = 0 then (1 : ℤ)
                else if p.1 % 2 = 1 ∧ x₀.1 = p.1 + 1 then 1
                else if p.1 ≠ 0 ∧ p.1 % 2 = 0 ∧ p.1 = x₀.1 + 1 then -1 else 0) = -1 := by
              rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hp0, heven, hx₀_add.symm⟩]
            rw [h_val]; simp
          · have hne1 : ¬ (q.1 = 0 ∧ x₀.1 = 0) := by dsimp [x₀]; intro ⟨hq0, hx0⟩; omega
            have hne2 : ¬ (q.1 % 2 = 1 ∧ x₀.1 = q.1 + 1) := by dsimp [x₀]; omega
            have hne3 : ¬ (q.1 ≠ 0 ∧ q.1 % 2 = 0 ∧ q.1 = x₀.1 + 1) := by
              dsimp [x₀]; intro h; exact hpq (Fin.ext (by omega))
            have h_rhs : (if q.1 = 0 ∧ x₀.1 = 0 then (1 : ℤ)
                else if q.1 % 2 = 1 ∧ x₀.1 = q.1 + 1 then 1
                else if q.1 ≠ 0 ∧ q.1 % 2 = 0 ∧ q.1 = x₀.1 + 1 then -1 else 0) = 0 := by
              rw [if_neg hne1, if_neg hne2, if_neg hne3]
            rw [h_rhs, mul_zero, if_neg hpq]
        · intro x _ hx; have hne : p.1 ≠ x.1 + 1 := fun h => hx (Fin.ext (by dsimp [x₀]; omega)); simp [hp0, heven, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hA_det_sq : A_Z.det * A_Z.det = 1 := by
    have h1 := congrArg Matrix.det hA_orth
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  have hA_det_unit : A_Z.det = 1 ∨ A_Z.det = -1 :=
    (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hA_det_sq).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  let A_L : Matrix (Fin d) (Fin d) e.L := A_Z.map (Int.castRingHom e.L)
  have hAL_det : e.absVal A_L.det = 1 := by
    have h1 : A_L.det = (A_Z.det : e.L) := (RingHom.map_det (Int.castRingHom e.L) A_Z).symm
    rw [h1]
    rcases hA_det_unit with h | h
    · rw [h, Int.cast_one, map_one]
    · rw [h, Int.cast_neg, Int.cast_one, e.absVal.map_neg, map_one]
  have hAL_sum : H * A_L * G =
      H * (loopCycle (R := K) k ⟨0, by omega⟩).map e.emb * G +
      ∑ r : Fin k, H * (loopCycle (R := K) k ⟨2 * r.1 + 2, by omega⟩).map e.emb * G := by
    have hA_map : A_L = (loopCycle (R := K) k ⟨0, by omega⟩).map e.emb +
        ∑ r : Fin k, (loopCycle (R := K) k ⟨2 * r.1 + 2, by omega⟩).map e.emb := by
      ext p q
      simp only [A_L, A_Z, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply, map_add, map_sum]
      congr 1
      · simp only [loopCycle, ↓reduceDIte, Matrix.single, Matrix.of_apply]
        by_cases h : p.1 = 0 ∧ q.1 = 0
        · have hp0 : (⟨0, by omega⟩ : Fin (2 * k + 1)) = p := Fin.ext h.1.symm
          have hq0 : (⟨0, by omega⟩ : Fin (2 * k + 1)) = q := Fin.ext h.2.symm
          simp [hp0, hq0]
        · have h' : ¬ ((⟨0, by omega⟩ : Fin (2 * k + 1)) = p ∧ (⟨0, by omega⟩ : Fin (2 * k + 1)) = q) := by
            rintro ⟨h1, h2⟩; exact h ⟨(congrArg Fin.val h1).symm, (congrArg Fin.val h2).symm⟩
          rw [if_neg h', if_neg h', map_zero, map_zero]
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hne0 : 2 * r.1 + 2 ≠ 0 := by omega
        simp only [loopCycle, hne0, ↓reduceDIte, oddCycle, Matrix.sub_apply, Matrix.single, Matrix.of_apply, map_sub]
        split_ifs <;> simp
    rw [hA_map, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
  let M_L : Fin (2 * k + 2) → Matrix (Fin d) (Fin d) e.L :=
    fun i => H * (loopCycle (R := K) k i).map e.emb * G
  obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = tupleMaxEntry e.absVal M_L := ⟨_, rfl⟩
  have hT_nn : 0 ≤ T := hT_def ▸ tupleMaxEntry_nonneg _ _
  have hent_le : ∀ p q : Fin d, e.absVal ((H * A_L * G) p q) ≤ T := by
    intro p q
    rw [hAL_sum, Matrix.add_apply, Matrix.sum_apply, hT_def]
    refine (e.nonarch _ _).trans (max_le (entry_le_tupleMaxEntry e.absVal M_L ⟨0, by omega⟩ p q) ?_)
    obtain ⟨r₀, _, hr₀⟩ := (show IsNonarchimedean e.absVal from e.nonarch).finset_image_add_of_nonempty
      (fun r : Fin k => M_L ⟨2 * r.1 + 2, by omega⟩ p q)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact hr₀.trans (entry_le_tupleMaxEntry e.absVal M_L ⟨2 * r₀.1 + 2, by omega⟩ p q)
  have hdet_le := det_le_pow_of_entries_le_fintype (v := e.absVal) e.nonarch hT_nn hent_le
  rw [Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, map_mul, map_mul, hAL_det, mul_one, ← map_mul] at hdet_le
  unfold finObj
  change 1 ≤ tupleMaxEntry e.absVal M_L * e.absVal (H.det * G.det) ^ (-(1 : ℝ) / (d : ℝ))
  rw [← hT_def]
  have hHG_pos : 0 < e.absVal (H.det * G.det) := e.absVal.pos (mul_ne_zero hH.ne_zero hG.ne_zero)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow_le : e.absVal (H.det * G.det) ^ ((1 : ℝ) / (d : ℝ)) ≤ T := by
    have h1 : (e.absVal (H.det * G.det) ^ ((1 : ℝ) / (d : ℝ))) ^ d = e.absVal (H.det * G.det) := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hHG_pos.le, one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    exact le_of_pow_le_pow_left₀ (by omega : d ≠ 0) hT_nn (h1.trans_le hdet_le)
  have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hHG_pos.le (-(1 : ℝ) / (d : ℝ)))
  have hcancel : e.absVal (H.det * G.det) ^ ((1 : ℝ) / (d : ℝ)) *
      e.absVal (H.det * G.det) ^ (-(1 : ℝ) / (d : ℝ)) = 1 := by
    rw [← Real.rpow_add hHG_pos]; ring_nf; exact Real.rpow_zero _
  rwa [hcancel] at hmul

/-- **Exact global height of loop-augmented odd skew cycles `M^{(2k+1)}`** (`k ≥ 1`) over EVERY
number field `K`: for the unique root `u ∈ (0, 1)` of `u^(k+1) + u = 1`,
`Real.exp (2 * DB (loopCycle k)) = (1 + u)^(2k + 1) / (1 - u)`! -/
theorem loopCycle_DB_eq {K : Type} [Field K] [NumberField K] (k : ℕ) (hk : 1 ≤ k) :
    ∃! u : ℝ, 0 < u ∧ u < 1 ∧ u ^ (k + 1) + u = 1 ∧
      Real.exp (2 * DB (loopCycle (R := K) k)) = (1 + u) ^ (2 * k + 1) / (1 - u) := by
  let d := 2 * k + 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Existence and uniqueness of `u ∈ (0, 1)` solving `u^(k+1) + u = 1` via IVT + strict monotonicity!
  let f : ℝ → ℝ := fun x => x ^ (k + 1) + x
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := ((continuous_pow (k + 1)).add continuous_id).continuousOn
  have hf_iv := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf_cont
  have h1_mem : (1 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
    simp only [f, zero_pow (by omega : k + 1 ≠ 0), zero_add, one_pow, Set.mem_Icc]; norm_num
  obtain ⟨u, ⟨hu0, hu1⟩, hfu⟩ := hf_iv h1_mem
  have hu_pos : 0 < u := by
    by_contra hle; have h0 : u = 0 := le_antisymm (not_lt.mp hle) hu0
    simp [f, h0, zero_pow (by omega : k + 1 ≠ 0)] at hfu
  have hu_lt1 : u < 1 := by
    by_contra hge; have h1 : u = 1 := le_antisymm hu1 (not_lt.mp hge)
    simp [f, h1] at hfu
  have hu_eq : u ^ (k + 1) + u = 1 := hfu
  -- Compute `qArch v (loopCycle k) = ((1 + u)^d / (1 - u))^(1 / (2d))` via `doubly_balanced_frob_lower_bound`!
  have h1mu_pos : 0 < 1 - u := by linarith
  have h1pu_pos : 0 < 1 + u := by linarith
  have hu_k1 : u ^ (k + 1) = 1 - u := by linarith
  let x0 : ℝ := Real.sqrt ((1 - u) / (1 + u))
  have hx0_pos : 0 < x0 := Real.sqrt_pos.mpr (div_pos h1mu_pos h1pu_pos)
  have hx0_sq : x0 ^ 2 = (1 - u) / (1 + u) := Real.sq_sqrt (div_nonneg h1mu_pos.le h1pu_pos.le)
  let x : Fin d → ℝ := fun j =>
    if j.1 = 0 then x0
    else if j.1 % 2 = 1 then u ^ ((j.1 + 1) / 2) / ((1 + u) * x0)
    else u⁻¹ ^ (j.1 / 2) * x0
  have hx_pos : ∀ j : Fin d, 0 < x j := fun j => by
    dsimp only [x]; split_ifs <;> positivity
  have hx_adj : ∀ j : Fin d,
      let j1 : Fin d := ⟨(j.1 + 1) % d, Nat.mod_lt _ (by omega)⟩
      x j * x j1 = if j.1 % 2 = 0 then u / (1 + u) else 1 / (1 + u) := by
    intro j j1
    dsimp only [x]
    by_cases hj0 : j.1 = 0
    · have hj1 : j1.1 = 1 := by dsimp only [j1, d]; rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hj1, hj0]
      simp only [↓reduceIte, Nat.zero_mod, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) % 2 = 1 by omega]
      norm_num
      field_simp [h1pu_pos.ne', hx0_pos.ne']
    · by_cases hjlast : j.1 = 2 * k
      · have hj1 : j1.1 = 0 := by dsimp only [j1, d]; rw [hjlast, Nat.mod_self]
        have hmod2 : j.1 % 2 = 0 := by omega
        have hnotodd : j.1 % 2 ≠ 1 := by omega
        have hdiv2 : j.1 / 2 = k := by omega
        rw [hj1, hdiv2]
        simp only [hj0, hnotodd, hmod2, Nat.zero_ne_one, ↓reduceIte]
        have hmul : u⁻¹ ^ k * x0 * x0 = u⁻¹ ^ k * ((1 - u) / (1 + u)) := by
          rw [mul_assoc, ← sq, hx0_sq]
        rw [hmul, ← hu_k1, pow_succ', inv_pow]
        field_simp [(pow_pos hu_pos k).ne', h1pu_pos.ne']
      · have hj1 : j1.1 = j.1 + 1 := by dsimp only [j1, d]; exact Nat.mod_eq_of_lt (by omega)
        have hj1_ne0 : j.1 + 1 ≠ 0 := by omega
        rw [hj1]
        by_cases hodd : j.1 % 2 = 1
        · have hj1_even : (j.1 + 1) % 2 ≠ 1 := by omega
          have hnot0 : j.1 % 2 ≠ 0 := by omega
          simp only [hj0, hj1_ne0, hnot0, hodd, hj1_even, Nat.one_ne_zero, ↓reduceIte]
          rw [inv_pow]
          field_simp [(pow_pos hu_pos ((j.1 + 1) / 2)).ne', h1pu_pos.ne', hx0_pos.ne']
        · have heven : j.1 % 2 = 0 := by omega
          have hj1_odd : (j.1 + 1) % 2 = 1 := by omega
          have hdiv_eq : (j.1 + 1 + 1) / 2 = j.1 / 2 + 1 := by omega
          simp only [hj0, hj1_ne0, hodd, heven, hj1_odd, hdiv_eq, Nat.zero_ne_one, ↓reduceIte]
          rw [inv_pow, pow_succ]
          field_simp [(pow_pos hu_pos (j.1 / 2)).ne', h1pu_pos.ne', hx0_pos.ne']
  have hprod_x : ∏ j : Fin d, x j = Real.sqrt ((1 - u) / (1 + u) ^ d) := by
    -- Pair `(2r+1, 2r+2)` for `r < k`, each product equals `1 / (1 + u)`!
    have hsplit : ∏ j : Fin d, x j = x ⟨0, by omega⟩ * ∏ r : Fin k, (x ⟨2 * r.1 + 1, by omega⟩ * x ⟨2 * r.1 + 2, by omega⟩) := by
      let eP : Unit ⊕ (Fin k × Fin 2) ≃ Fin d :=
        { toFun := fun s => match s with
            | Sum.inl () => ⟨0, by omega⟩
            | Sum.inr (r, b) => ⟨2 * r.1 + 1 + b.1, by omega⟩
          invFun := fun j =>
            if h : j.1 = 0 then Sum.inl ()
            else Sum.inr (⟨(j.1 - 1) / 2, by omega⟩, ⟨(j.1 - 1) % 2, Nat.mod_lt _ two_pos⟩)
          left_inv := fun s => by
            rcases s with ⟨⟩ | ⟨r, b⟩
            · simp
            · fin_cases b <;> simp [Fin.ext_iff] <;> omega
          right_inv := fun j => by
            by_cases h : j.1 = 0
            · simp [h, Fin.ext_iff]
            · simp [h, Fin.ext_iff]; omega }
      rw [← eP.prod_comp, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_prod_type]
      congr 1
      refine Finset.prod_congr rfl fun r _ => by rw [Fin.prod_univ_two]; rfl
    rw [hsplit]
    have hpair : ∀ r : Fin k, x ⟨2 * r.1 + 1, by omega⟩ * x ⟨2 * r.1 + 2, by omega⟩ = 1 / (1 + u) := fun r => by
      have hadj := hx_adj ⟨2 * r.1 + 1, by omega⟩
      have hmod : (2 * r.1 + 1 + 1) % d = 2 * r.1 + 2 := Nat.mod_eq_of_lt (by omega)
      have hodd : (2 * r.1 + 1) % 2 = 1 := by omega
      have hidx : (⟨(2 * r.1 + 1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨2 * r.1 + 2, by omega⟩ := Fin.ext hmod
      rw [hidx] at hadj
      simpa [hodd] using hadj
    simp_rw [hpair, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hx0_eq : x ⟨0, by omega⟩ = x0 := by simp [x]
    rw [hx0_eq]
    have hpos_lhs : 0 ≤ x0 * (1 / (1 + u)) ^ k := by positivity
    rw [← Real.sqrt_sq hpos_lhs]
    congr 1
    rw [mul_pow, hx0_sq, one_div, inv_pow, inv_pow, ← pow_mul]
    field_simp [h1pu_pos.ne']
    dsimp only [d]; ring
  have hqArch : ∀ v : InfinitePlace K,
      qArch v (loopCycle (R := K) k) = ((1 + u) ^ d / (1 - u)) ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
    intro v
    let H₀ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun j => ((Real.sqrt (x j) : ℝ) : ℂ)
    have hH₀_u : IsUnit H₀.det := by
      rw [Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ =>
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hx_pos j)).ne')
    have hH₀_det : ‖H₀.det * H₀.det‖ = Real.sqrt ((1 - u) / (1 + u) ^ d) := by
      rw [Matrix.det_diagonal, norm_mul, norm_prod, ← sq, ← Finset.prod_pow]
      have hterm : ∀ j : Fin d, ‖((Real.sqrt (x j) : ℝ) : ℂ)‖ ^ 2 = x j := fun j => by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hx_pos j).le]
      simp_rw [hterm]
      exact hprod_x
    let B : Fin (2 * k + 2) → Matrix (Fin d) (Fin d) ℂ := fun i => H₀ * (loopCycle (R := K) k i).map v.embedding * H₀
    -- Show `∑ B_iᴴ B_i = ∑ B_i B_iᴴ = I_d`!
    have hB_diag : ∀ p q : Fin d,
        (∑ i : Fin (2 * k + 2), (B i)ᴴ * B i) p q = (1 : Matrix (Fin d) (Fin d) ℂ) p q ∧
        (∑ i : Fin (2 * k + 2), B i * (B i)ᴴ) p q = (1 : Matrix (Fin d) (Fin d) ℂ) p q := by
      intro p q
      -- For `i = 0`, `B 0 = x 0 • E_{00}` (`(B 0)ᴴ B 0 = B 0 (B 0)ᴴ = x 0^2 E_{00}`).
      -- For `i = j + 1`, `B (j+1) = √(x j x_{j+1}) S_j`, so `(B (j+1))ᴴ B (j+1) = B (j+1) (B (j+1))ᴴ = (x j x_{j+1})(E_{jj} + E_{j+1,j+1})`!
      have hmap_loop : ∀ i : Fin (2 * k + 2),
          (loopCycle (R := K) k i).map v.embedding = loopCycle (R := ℂ) k i := fun i => by
        ext r c
        dsimp only [loopCycle, Matrix.map_apply]
        split_ifs
        · simp only [Matrix.single, Matrix.of_apply]; split_ifs <;> simp
        · simp only [oddCycle, Matrix.sub_apply, Matrix.single, Matrix.of_apply, map_sub]
          split_ifs <;> simp
      have hB0 : B ⟨0, by omega⟩ = ((x ⟨0, by omega⟩ : ℝ) : ℂ) • Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 := by
        ext r c
        have h0eq : B ⟨0, by omega⟩ = H₀ * loopCycle (R := ℂ) k ⟨0, by omega⟩ * H₀ := by
          dsimp only [B]; rw [hmap_loop]
        rw [h0eq]
        simp only [H₀, loopCycle, Matrix.diagonal_mul, Matrix.mul_diagonal,
          Matrix.single, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ↓reduceDIte]
        by_cases hrc : r.1 = 0 ∧ c.1 = 0
        · have hr0 : r = (⟨0, by omega⟩ : Fin d) := Fin.ext hrc.1
          have hc0 : c = (⟨0, by omega⟩ : Fin d) := Fin.ext hrc.2
          rw [hr0, hc0]
          simp only [and_self, ↓reduceIte, mul_one]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hx_pos _).le]
        · have hne1 : ¬ ((⟨0, by omega⟩ : Fin (2 * k + 1)) = r ∧ (⟨0, by omega⟩ : Fin (2 * k + 1)) = c) := by
            rintro ⟨h1, h2⟩; exact hrc ⟨(congrArg Fin.val h1).symm, (congrArg Fin.val h2).symm⟩
          rw [if_neg hne1]; simp
      have hBj : ∀ j : Fin d,
          B ⟨j.1 + 1, by omega⟩ =
            ((Real.sqrt (x j * x ⟨(j.1 + 1) % d, Nat.mod_lt _ (by omega)⟩) : ℝ) : ℂ) • oddCycle (R := ℂ) k j := by
        intro j
        let j1 : Fin d := ⟨(j.1 + 1) % d, Nat.mod_lt _ (by omega)⟩
        have hjeq : B ⟨j.1 + 1, by omega⟩ = H₀ * loopCycle (R := ℂ) k ⟨j.1 + 1, by omega⟩ * H₀ := by
          dsimp only [B]; rw [hmap_loop]
        rw [hjeq]
        ext r c
        have hne0 : j.1 + 1 ≠ 0 := by omega
        simp only [H₀, loopCycle, hne0, ↓reduceDIte, Nat.add_sub_cancel, oddCycle,
          Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.sub_apply,
          Matrix.single, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        have hrt : ((Real.sqrt (x j) : ℝ) : ℂ) * ((Real.sqrt (x j1) : ℝ) : ℂ) =
            ((Real.sqrt (x j * x j1) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Real.sqrt_mul (hx_pos j).le]
        change ((Real.sqrt (x r) : ℝ) : ℂ) * ((if j = r ∧ j1 = c then (1 : ℂ) else 0) -
              (if j1 = r ∧ j = c then 1 else 0)) * ((Real.sqrt (x c) : ℝ) : ℂ) =
            ((Real.sqrt (x j * x j1) : ℝ) : ℂ) * ((if j = r ∧ j1 = c then 1 else 0) -
              (if j1 = r ∧ j = c then 1 else 0))
        by_cases h1 : j = r ∧ j1 = c
        · rcases h1 with ⟨rfl, rfl⟩
          have h2 : ¬ (j1 = j ∧ j = j1) := by
            rintro ⟨heq, _⟩; have hv := congrArg Fin.val heq; dsimp only [j1, d] at hv
            by_cases hlt : j.1 + 1 < 2 * k + 1
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · have hr2 : j.1 = 2 * k := by omega
              rw [hr2, Nat.mod_self] at hv; omega
          simp only [and_self, ↓reduceIte, h2, sub_zero, mul_one, hrt]
        · by_cases h2 : j1 = r ∧ j = c
          · rcases h2 with ⟨rfl, rfl⟩
            simp only [h1, and_self, ↓reduceIte, zero_sub, mul_neg, mul_one, neg_mul]
            rw [mul_comm ((Real.sqrt (x j1) : ℝ) : ℂ), hrt]
          · simp [h1, h2]
      have hsum_eq : ∑ i : Fin (2 * k + 2), (B i)ᴴ * B i = (1 : Matrix (Fin d) (Fin d) ℂ) ∧
          ∑ i : Fin (2 * k + 2), B i * (B i)ᴴ = (1 : Matrix (Fin d) (Fin d) ℂ) := by
        have hsplit : ∀ f : Fin (2 * k + 2) → Matrix (Fin d) (Fin d) ℂ,
            ∑ i : Fin (2 * k + 2), f i = f ⟨0, by omega⟩ + ∑ j : Fin d, f ⟨j.1 + 1, by omega⟩ := fun f =>
          Fin.sum_univ_succ f
        have hB0_sq : (B ⟨0, by omega⟩)ᴴ * B ⟨0, by omega⟩ =
            Matrix.diagonal (fun r : Fin d => if r.1 = 0 then ((x0 ^ 2 : ℝ) : ℂ) else 0) := by
          rw [hB0, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          ext r c
          simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single,
            Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
          have hx0e : x ⟨0, by omega⟩ = x0 := by simp [x]
          rw [hx0e, ← Complex.ofReal_mul, ← sq]
          by_cases hr0 : (⟨0, by omega⟩ : Fin d) = r
          · rw [← hr0, Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
            · by_cases hc0 : (⟨0, by omega⟩ : Fin d) = c
              · rw [← hc0]; simp
              · simp [hc0]
            · intro y _ hy
              have hy' : (⟨0, by omega⟩ : Fin d) ≠ y := fun h => hy h.symm
              rw [if_neg (fun h => hy' h.1), if_neg (fun h => hy' h.1)]; simp
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hr0' : r.1 ≠ 0 := fun h => hr0 (Fin.ext h.symm)
            have h0 : ∑ y : Fin d, (starRingEnd ℂ) (if (⟨0, by omega⟩ : Fin d) = y ∧ (⟨0, by omega⟩ : Fin d) = r then (1 : ℂ) else 0) *
                (if (⟨0, by omega⟩ : Fin d) = y ∧ (⟨0, by omega⟩ : Fin d) = c then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun y _ => by rw [if_neg (fun h => hr0 h.2)]; simp
            rw [h0, mul_zero]
            by_cases hrc : r = c
            · subst hrc; rw [if_pos rfl, if_neg hr0']
            · rw [if_neg hrc]
        have hB0_sqR : B ⟨0, by omega⟩ * (B ⟨0, by omega⟩)ᴴ = (B ⟨0, by omega⟩)ᴴ * B ⟨0, by omega⟩ := by
          have hH : (B ⟨0, by omega⟩)ᴴ = B ⟨0, by omega⟩ := by
            rw [hB0]; ext r c
            simp only [Matrix.conjTranspose_smul, Matrix.smul_apply, Matrix.conjTranspose_apply,
              Matrix.single, Matrix.of_apply, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
            by_cases h1 : (⟨0, by omega⟩ : Fin d) = r
            · by_cases h2 : (⟨0, by omega⟩ : Fin d) = c
              · rw [if_pos ⟨h2, h1⟩, if_pos ⟨h1, h2⟩]; simp
              · rw [if_neg (fun h => h2 h.1), if_neg (fun h => h2 h.2)]; simp
            · rw [if_neg (fun h => h1 h.2), if_neg (fun h => h1 h.1)]; simp
          rw [hH]
        have hBj_sq : ∀ j : Fin d,
            let j1 : Fin d := ⟨(j.1 + 1) % d, Nat.mod_lt _ (by omega)⟩
            (B ⟨j.1 + 1, by omega⟩)ᴴ * B ⟨j.1 + 1, by omega⟩ =
              Matrix.diagonal (fun r : Fin d => if r = j ∨ r = j1 then ((x j * x j1 : ℝ) : ℂ) else 0) ∧
            B ⟨j.1 + 1, by omega⟩ * (B ⟨j.1 + 1, by omega⟩)ᴴ =
              Matrix.diagonal (fun r : Fin d => if r = j ∨ r = j1 then ((x j * x j1 : ℝ) : ℂ) else 0) := by
          intro j j1
          rw [hBj j, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            Matrix.mul_smul, Matrix.smul_mul, smul_smul]
          have hsc : star ((Real.sqrt (x j * x j1) : ℝ) : ℂ) * ((Real.sqrt (x j * x j1) : ℝ) : ℂ) =
              ((x j * x j1 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt (mul_pos (hx_pos j) (hx_pos j1)).le]
          refine ⟨?_, ?_⟩
          · rw [hsc, (oddCycle_sq_diag k hk j).1]
            ext r c; simp [Matrix.smul_apply, Matrix.diagonal_apply]; split_ifs <;> simp
          · rw [hsc, (oddCycle_sq_diag k hk j).2]
            ext r c; simp [Matrix.smul_apply, Matrix.diagonal_apply]; split_ifs <;> simp
        have hL_eq : ∑ i : Fin (2 * k + 2), (B i)ᴴ * B i = (1 : Matrix (Fin d) (Fin d) ℂ) := by
          rw [hsplit, hB0_sq]
          simp_rw [fun j => (hBj_sq j).1]
          ext r c
          simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
          by_cases hrc : r = c
          · subst hrc
            simp only [↓reduceIte]
            let rprev : Fin d := ⟨(r.1 + 2 * k) % d, Nat.mod_lt _ (by omega)⟩
            have hr_ne : r ≠ rprev := by
              intro h; have hv := congrArg Fin.val h; dsimp only [rprev, d] at hv
              by_cases hr0 : r.1 = 0
              · rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
              · have h1 : r.1 + 2 * k = (2 * k + 1) + (r.1 - 1) := by omega
                rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv; omega
            have hnext_prev : (⟨(rprev.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = r :=
              fin_pred_next k r
            have hsum_two : ∑ j : Fin d,
                (if r = j ∨ r = ⟨(j.1 + 1) % d, Nat.mod_lt _ (by omega)⟩
                 then ((x j * x ⟨(j.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : ℝ) : ℂ) else 0) =
                ((x r * x ⟨(r.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ + x rprev * x r : ℝ) : ℂ) := by
              rw [← Finset.sum_subset (Finset.subset_univ ({r, rprev} : Finset (Fin d)))]
              · rw [Finset.sum_pair hr_ne]
                simp [hnext_prev, Complex.ofReal_add]
              · intro j _ hj
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                have hne2 : r ≠ ⟨(j.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ := by
                  intro h; apply hj.2; ext; dsimp only [rprev, d]
                  have hv := congrArg Fin.val h; dsimp at hv
                  by_cases hlt : j.1 + 1 < 2 * k + 1
                  · rw [Nat.mod_eq_of_lt hlt] at hv
                    have h1 : r.1 + 2 * k = (2 * k + 1) + j.1 := by omega
                    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                  · have hj2 : j.1 = 2 * k := by omega
                    rw [hj2, Nat.mod_self] at hv; rw [hv, zero_add, Nat.mod_eq_of_lt (by omega), hj2]
                simp [Ne.symm hj.1, hne2]
            rw [hsum_two]
            have hadj1 := hx_adj r
            have hadj2 := hx_adj rprev
            rw [hnext_prev] at hadj2
            by_cases hr0 : r.1 = 0
            · have hrprev_val : rprev.1 = 2 * k := by dsimp [rprev, d]; rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega)]
              have hrp_even : rprev.1 % 2 = 0 := by omega
              rw [hadj1, hadj2]
              simp only [hr0, hrp_even, Nat.zero_mod, ↓reduceIte, ← Complex.ofReal_add, hx0_sq]
              norm_cast; field_simp [h1pu_pos.ne']; ring
            · simp only [hr0, ↓reduceIte, zero_add]
              rw [hadj1, hadj2]
              have hrprev_val : rprev.1 = r.1 - 1 := by
                dsimp [rprev, d]; have h1 : r.1 + 2 * k = (2 * k + 1) + (r.1 - 1) := by omega
                rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              by_cases hodd : r.1 % 2 = 1
              · have heven : rprev.1 % 2 = 0 := by omega
                have hnot0 : r.1 % 2 ≠ 0 := by omega
                simp only [hnot0, heven, ↓reduceIte]
                norm_cast; field_simp [h1pu_pos.ne']
              · have heven : r.1 % 2 = 0 := by omega
                have hnot0' : rprev.1 % 2 ≠ 0 := by omega
                simp only [heven, hnot0', ↓reduceIte]
                norm_cast; field_simp [h1pu_pos.ne']; ring
          · simp [hrc]
        have hR_eq : ∑ i : Fin (2 * k + 2), B i * (B i)ᴴ = (1 : Matrix (Fin d) (Fin d) ℂ) := by
          rw [hsplit, hB0_sqR]
          have hrew : ∀ j : Fin d, B ⟨j.1 + 1, by omega⟩ * (B ⟨j.1 + 1, by omega⟩)ᴴ =
              (B ⟨j.1 + 1, by omega⟩)ᴴ * B ⟨j.1 + 1, by omega⟩ := fun j =>
            (hBj_sq j).2.trans (hBj_sq j).1.symm
          simp_rw [hrew]
          rw [← hsplit (fun i => (B i)ᴴ * B i)]
          exact hL_eq
        exact ⟨hL_eq, hR_eq⟩
      exact ⟨congrFun (congrFun hsum_eq.1 p) q, congrFun (congrFun hsum_eq.2 p) q⟩
    have hBL : ∑ i : Fin (2 * k + 2), (B i)ᴴ * B i = ((1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext p q; simpa using (hB_diag p q).1
    have hBR : ∑ i : Fin (2 * k + 2), B i * (B i)ᴴ = ((1 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext p q; simpa using (hB_diag p q).2
    have hval_pos : 0 < (1 + u) ^ d / (1 - u) := div_pos (pow_pos h1pu_pos d) h1mu_pos
    apply le_antisymm
    · have h1 := qArch_le v (loopCycle (R := K) k) hH₀_u hH₀_u
      refine h1.trans_eq ?_
      unfold archObj
      have hfrob : ∑ i : Fin (2 * k + 2), frobNormSq (B i) = (d : ℝ) := by
        simp_rw [frobNormSq_eq_trace_re]
        rw [← Complex.re_sum, ← Matrix.trace_sum, hBL]
        simp [Matrix.trace_one, Fintype.card_fin]
      change Real.sqrt ((∑ i : Fin (2 * k + 2), frobNormSq (B i)) / (d : ℝ)) *
        ‖H₀.det * H₀.det‖ ^ (-(1 : ℝ) / (d : ℝ)) = _
      rw [hfrob, div_self hd_pos.ne', Real.sqrt_one, one_mul, hH₀_det, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (div_nonneg h1mu_pos.le (pow_pos h1pu_pos d).le),
        show (1 - u) / (1 + u) ^ d = ((1 + u) ^ d / (1 - u))⁻¹ by rw [inv_div],
        Real.inv_rpow hval_pos.le, ← Real.rpow_neg hval_pos.le]
      congr 1; ring
    · refine (le_qArch_iff v (loopCycle (R := K) k) _).mpr fun H G hH hG => ?_
      let H' := H * H₀⁻¹
      let G' := H₀⁻¹ * G
      have hH₀inv_u : IsUnit H₀⁻¹.det := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact isUnit_iff_ne_zero.mpr (inv_ne_zero hH₀_u.ne_zero)
      have hH'_u : IsUnit H'.det := by rw [Matrix.det_mul]; exact hH.mul hH₀inv_u
      have hG'_u : IsUnit G'.det := by rw [Matrix.det_mul]; exact hH₀inv_u.mul hG
      have hrew : ∀ i, H * (loopCycle (R := K) k i).map v.embedding * G = H' * B i * G' := fun i => by
        dsimp only [H', G', B]
        calc H * (loopCycle k i).map v.embedding * G
            = H * (H₀⁻¹ * H₀) * (loopCycle k i).map v.embedding * (H₀ * H₀⁻¹) * G := by
                rw [Matrix.nonsing_inv_mul H₀ hH₀_u, Matrix.mul_nonsing_inv H₀ hH₀_u]; simp only [Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      have hlb := doubly_balanced_frob_lower_bound (by omega : 1 ≤ d) B one_pos hBL hBR hH'_u hG'_u
      simp_rw [← hrew] at hlb
      have hHG_pos : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
      have hdet_rel : ‖H'.det * G'.det‖ = ‖H.det * G.det‖ * ((1 + u) ^ d / (1 - u)) ^ ((1 : ℝ) / 2) := by
        have h1 : H'.det * G'.det = (H.det * G.det) * (H₀.det * H₀.det)⁻¹ := by
          dsimp only [H', G']
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; ring
        rw [h1, norm_mul, norm_inv, hH₀_det, Real.sqrt_eq_rpow, ← Real.inv_rpow (div_nonneg h1mu_pos.le (pow_pos h1pu_pos d).le), inv_div]
      unfold archObj
      have hdiv : ‖H'.det * G'.det‖ ^ ((2 : ℝ) / (d : ℝ)) ≤
          (∑ i : Fin (2 * k + 2), frobNormSq (H * (loopCycle (R := K) k i).map v.embedding * G)) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]; linarith
      have hrt := Real.sqrt_le_sqrt hdiv
      rw [hdet_rel, Real.mul_rpow hHG_pos.le (Real.rpow_pos_of_pos hval_pos _).le,
        ← Real.rpow_mul hval_pos.le, Real.sqrt_mul (Real.rpow_nonneg hHG_pos.le _),
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hHG_pos.le, ← Real.rpow_mul hval_pos.le] at hrt
      have hmul := mul_le_mul_of_nonneg_right hrt (Real.rpow_nonneg hHG_pos.le (-(1 : ℝ) / (d : ℝ)))
      have hcancel : ‖H.det * G.det‖ ^ ((2 : ℝ) / (d : ℝ) * (1 / 2)) *
          ‖H.det * G.det‖ ^ (-(1 : ℝ) / (d : ℝ)) = 1 := by
        rw [← Real.rpow_add hHG_pos]; ring_nf; exact Real.rpow_zero _
      have hexp : (1 : ℝ) / 2 * ((2 : ℝ) / (d : ℝ)) * (1 / 2) = (1 : ℝ) / (2 * (d : ℝ)) := by
        field_simp [hd_pos.ne']
      rw [hexp] at hmul
      calc ((1 + u) ^ d / (1 - u)) ^ ((1 : ℝ) / (2 * (d : ℝ)))
          = 1 * ((1 + u) ^ d / (1 - u)) ^ ((1 : ℝ) / (2 * (d : ℝ))) := (one_mul _).symm
        _ = (‖H.det * G.det‖ ^ ((2 : ℝ) / (d : ℝ) * (1 / 2)) *
              ((1 + u) ^ d / (1 - u)) ^ ((1 : ℝ) / (2 * (d : ℝ)))) *
              ‖H.det * G.det‖ ^ (-(1 : ℝ) / (d : ℝ)) := by rw [mul_right_comm, hcancel]
        _ ≤ _ := hmul
  have hDB_exp : Real.exp (2 * DB (loopCycle (R := K) k)) = (1 + u) ^ d / (1 - u) := by
    have hval_pos : 0 < (1 + u) ^ d / (1 - u) := div_pos (pow_pos h1pu_pos d) h1mu_pos
    have hDB_eq : DB (loopCycle (R := K) k) = (1 / 2 : ℝ) * Real.log ((1 + u) ^ d / (1 - u)) := by
      unfold DB
      simp_rw [hqArch, loopCycle_qFin_eq k hk, Real.log_one, mul_zero, tsum_zero, add_zero,
        Real.log_rpow hval_pos]
      rw [← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
      field_simp [hd_pos.ne']; ring
    rw [hDB_eq, show 2 * ((1 / 2 : ℝ) * Real.log ((1 + u) ^ d / (1 - u))) = Real.log ((1 + u) ^ d / (1 - u)) by ring,
      Real.exp_log hval_pos]
  refine ⟨u, ⟨hu_pos, hu_lt1, hu_eq, hDB_exp⟩, fun u' ⟨hu'_pos, _, hu'_eq, _⟩ => ?_⟩
  rcases lt_trichotomy u' u with hlt | heq | hgt
  · have hpow : u' ^ (k + 1) < u ^ (k + 1) := pow_lt_pow_left₀ hlt hu'_pos.le (by omega)
    linarith
  · exact heq
  · have hpow : u ^ (k + 1) < u' ^ (k + 1) := pow_lt_pow_left₀ hgt hu_pos.le (by omega)
    linarith

end ExactFamilies

/-! ## Section 3: Exact `R = D + 1` Strictly-Full Minimum in ALL Dimensions `D ≥ 2` -/

section RankSumDAddOne

/-- The exact `R = D + 1` strictly-full minimum constant:
`gMin D = log (D + 1) - (D / 2) * log (1 + 1 / D)`. -/
noncomputable def gMin (D : ℕ) : ℝ :=
  Real.log ((D + 1 : ℕ) : ℝ) - ((D : ℝ) / 2) * Real.log (1 + 1 / (D : ℝ))

/-- The simplex witness in dimension `D`: `(E_{00}, ..., E_{D-1,D-1}, J_D)`. -/
def simplexWitness {R : Type*} [Ring R] (D : ℕ) :
    Fin (D + 1) → Matrix (Fin D) (Fin D) R :=
  fun i =>
    if h : i.1 < D then Matrix.single ⟨i.1, h⟩ ⟨i.1, h⟩ 1
    else Matrix.of fun _ _ => 1

/-- `simplexWitness D` is strictly full over EVERY field `F` for every `D ≥ 2`. -/
theorem simplexWitness_isStrictlyFull {F : Type*} [Field F] {D : ℕ} (hD : 2 ≤ D) :
    IsStrictlyFull (simplexWitness (R := F) D) := by
  classical
  have hmem_coord : ∀ (U : Submodule F (Fin D → F)) (r : Fin D),
      (∃ u ∈ U, u r ≠ 0) → Pi.single r (1 : F) ∈ imageSpan (simplexWitness (R := F) D) U := by
    rintro U r ⟨u, hu, hur⟩
    have h1 : simplexWitness (R := F) D ⟨r.1, by omega⟩ *ᵥ u ∈ imageSpan (simplexWitness (R := F) D) U :=
      le_iSup (fun i => U.map (Matrix.toLin' (simplexWitness (R := F) D i))) ⟨r.1, by omega⟩ ⟨u, hu, rfl⟩
    have hvec : simplexWitness (R := F) D ⟨r.1, by omega⟩ *ᵥ u = u r • Pi.single r (1 : F) := by
      ext p
      simp only [simplexWitness, r.2, ↓reduceDIte, Matrix.mulVec, dotProduct, Matrix.single,
        Matrix.of_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases hpr : p = r
      · subst hpr
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hq; simp [Ne.symm hq]
        · intro h; exact absurd (Finset.mem_univ p) h
      · rw [if_neg hpr, mul_zero]
        exact Finset.sum_eq_zero fun q _ => by rw [if_neg (fun h => hpr h.1.symm), zero_mul]
    rw [hvec] at h1
    have h2 := Submodule.smul_mem _ (u r)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hur, one_smul] at h2
  have hfull : IsFull (simplexWitness (R := F) D) := by
    intro U
    let I : Finset (Fin D) := Finset.univ.filter fun r => ∃ u ∈ U, u r ≠ 0
    have hU_le : U ≤ Submodule.span F (Set.range fun r : I => Pi.single r.1 (1 : F)) := by
      intro u hu
      have hdecomp : u = ∑ r : I, u r.1 • Pi.single r.1 (1 : F) := by
        ext p; rw [Finset.sum_apply]
        by_cases hp : p ∈ I
        · rw [Finset.sum_eq_single ⟨p, hp⟩]
          · simp
          · intro r _ hr
            have hne : p ≠ r.1 := fun h => hr (Subtype.ext h.symm)
            simp [Pi.single_apply, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hup : u p = 0 := by
            by_contra hne; exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, u, hu, hne⟩)
          rw [hup]
          exact (Finset.sum_eq_zero fun r _ => by
            simp [Pi.single_apply, (ne_of_mem_of_not_mem r.2 hp).symm]).symm
      rw [hdecomp]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hsp_le : Submodule.span F (Set.range fun r : I => Pi.single r.1 (1 : F)) ≤
        imageSpan (simplexWitness (R := F) D) U := by
      rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
      exact hmem_coord U r.1 (Finset.mem_filter.mp r.2).2
    exact Submodule.finrank_mono (hU_le.trans hsp_le)
  refine ⟨hfull, fun U hU0 hUtop => ?_⟩
  let I : Finset (Fin D) := Finset.univ.filter fun r => ∃ u ∈ U, u r ≠ 0
  let S : Submodule F (Fin D → F) := Submodule.span F (Set.range fun r : I => Pi.single r.1 (1 : F))
  have hU_le_S : U ≤ S := by
    intro u hu
    have hdecomp : u = ∑ r : I, u r.1 • Pi.single r.1 (1 : F) := by
      ext p; rw [Finset.sum_apply]
      by_cases hp : p ∈ I
      · rw [Finset.sum_eq_single ⟨p, hp⟩]
        · simp
        · intro r _ hr
          have hne : p ≠ r.1 := fun h => hr (Subtype.ext h.symm)
          simp [Pi.single_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hup : u p = 0 := by
          by_contra hne; exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, u, hu, hne⟩)
        rw [hup]
        exact (Finset.sum_eq_zero fun r _ => by
          simp [Pi.single_apply, (ne_of_mem_of_not_mem r.2 hp).symm]).symm
    rw [hdecomp]
    exact Submodule.sum_mem S fun r _ => S.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
  have hS_le_im : S ≤ imageSpan (simplexWitness (R := F) D) U := by
    rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
    exact hmem_coord U r.1 (Finset.mem_filter.mp r.2).2
  rcases lt_or_eq_of_le (Submodule.finrank_mono hU_le_S) with hlt | heq
  · exact lt_of_lt_of_le hlt (Submodule.finrank_mono hS_le_im)
  · have hUS : U = S := Submodule.eq_of_le_of_finrank_eq hU_le_S heq
    have hI_ne : I.Nonempty := by
      obtain ⟨u, hu, hune⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
      obtain ⟨r, hr⟩ : ∃ r, u r ≠ 0 := by
        by_contra hall; push Not at hall; exact hune (funext hall)
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, u, hu, hr⟩⟩
    have hI_not_all : ∃ r₁ : Fin D, r₁ ∉ I := by
      by_contra hall; push Not at hall
      apply hUtop; rw [hUS, Submodule.eq_top_iff']; intro x
      have hdecomp : x = ∑ r : I, x r.1 • Pi.single r.1 (1 : F) := by
        ext p; rw [Finset.sum_apply, Finset.sum_eq_single ⟨p, hall p⟩]
        · simp
        · intro r _ hr
          have hne : p ≠ r.1 := fun h => hr (Subtype.ext h.symm)
          simp [Pi.single_apply, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdecomp]; exact Submodule.sum_mem S fun r _ => S.smul_mem _ (Submodule.subset_span ⟨r, rfl⟩)
    obtain ⟨r₀, hr₀⟩ := hI_ne
    obtain ⟨r₁, hr₁⟩ := hI_not_all
    have her₀ : Pi.single r₀ (1 : F) ∈ U := by
      rw [hUS]; exact Submodule.subset_span ⟨⟨r₀, hr₀⟩, rfl⟩
    have hones_mem : (fun _ : Fin D => (1 : F)) ∈ imageSpan (simplexWitness (R := F) D) U := by
      have h1 : simplexWitness (R := F) D ⟨D, by omega⟩ *ᵥ Pi.single r₀ (1 : F) ∈
          imageSpan (simplexWitness (R := F) D) U :=
        le_iSup (fun i => U.map (Matrix.toLin' (simplexWitness (R := F) D i))) ⟨D, by omega⟩ ⟨_, her₀, rfl⟩
      have hvec : simplexWitness (R := F) D ⟨D, by omega⟩ *ᵥ Pi.single r₀ (1 : F) = fun _ => 1 := by
        ext p; simp [simplexWitness, Matrix.mulVec_single]
      rwa [hvec] at h1
    have hones_not : (fun _ : Fin D => (1 : F)) ∉ S := by
      intro hmem
      have hzero : ∀ v ∈ S, v r₁ = 0 := by
        intro v hv
        refine Submodule.span_induction (fun y hy => ?_) (by simp)
          (fun x y _ _ hx hy => by simp [hx, hy]) (fun c x _ hx => by simp [hx]) hv
        rcases hy with ⟨r, rfl⟩
        exact Pi.single_eq_of_ne (ne_of_mem_of_not_mem r.2 hr₁).symm 1
      have := hzero _ hmem
      exact one_ne_zero this
    have hlt_sub : S < imageSpan (simplexWitness (R := F) D) U :=
      lt_of_le_of_ne hS_le_im fun heq' => hones_not (heq'.symm ▸ hones_mem)
    rw [heq]
    exact Submodule.finrank_lt_finrank_of_lt hlt_sub

/-- **Exact global height of `simplexWitness D`** (`D ≥ 2`) over EVERY number field `K`:
`DB (simplexWitness D) = gMin D = log (D + 1) - (D / 2) * log (1 + 1 / D)`. -/
theorem simplexWitness_DB_eq {K : Type} [Field K] [NumberField K] {D : ℕ} (hD : 2 ≤ D) :
    DB (simplexWitness (R := K) D) = gMin D := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD1_pos : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Finite places: `qFin w = 1` (integral + `∑_{r < D} E_{rr} = I_D`)!
  have hqFin : ∀ w : FinitePlace K, qFin w (simplexWitness (R := K) D) = 1 := by
    intro w
    have hnotbad : w ∉ badEntryPlaces (simplexWitness (R := K) D) := by
      intro hmem
      unfold badEntryPlaces at hmem; rw [Set.Finite.mem_toFinset] at hmem
      rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp hi with ⟨p, hp⟩
      rcases Set.mem_iUnion.mp hp with ⟨q, hgt⟩
      change 1 < w (simplexWitness (R := K) D i p q) at hgt
      dsimp only [simplexWitness] at hgt
      split_ifs at hgt
      · simp only [Matrix.single, Matrix.of_apply] at hgt; split_ifs at hgt <;> (simp at hgt; try norm_num at hgt)
      · simp at hgt; try norm_num at hgt
    refine le_antisymm (qFin_le_one_of_not_mem_badEntryPlaces _ hnotbad) ?_
    refine (le_qFin_iff w (simplexWitness (R := K) D) 1).mpr fun e H G hH hG => ?_
    have hsum_id : ∑ r : Fin D, (simplexWitness (R := K) D ⟨r.1, by omega⟩).map e.emb = 1 := by
      ext p q
      simp only [Matrix.sum_apply, Matrix.map_apply, simplexWitness, Matrix.one_apply]
      have hterm : ∀ r : Fin D,
          (if h : r.1 < D then Matrix.single (⟨r.1, h⟩ : Fin D) ⟨r.1, h⟩ (1 : K) else Matrix.of fun _ _ => 1) p q =
          if p = r ∧ q = r then 1 else 0 := fun r => by
        simp [r.2, Matrix.single, Matrix.of_apply, Fin.ext_iff, eq_comm]
      simp_rw [hterm]
      rw [Finset.sum_eq_single p]
      · by_cases hpq : p = q <;> simp [hpq, Ne.symm]
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ p) h
    have hHG_eq : H * G = ∑ r : Fin D, H * (simplexWitness (R := K) D ⟨r.1, by omega⟩).map e.emb * G := by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsum_id, Matrix.mul_one]
    let M_L : Fin (D + 1) → Matrix (Fin D) (Fin D) e.L :=
      fun i => H * (simplexWitness (R := K) D i).map e.emb * G
    obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = tupleMaxEntry e.absVal M_L := ⟨_, rfl⟩
    have hT_nn : 0 ≤ T := hT_def ▸ tupleMaxEntry_nonneg _ _
    have hent_le : ∀ p q : Fin D, e.absVal ((H * G) p q) ≤ T := fun p q => by
      rw [hHG_eq, Matrix.sum_apply, hT_def]
      obtain ⟨r₀, _, hr₀⟩ := (show IsNonarchimedean e.absVal from e.nonarch).finset_image_add_of_nonempty
        (fun r : Fin D => M_L ⟨r.1, by omega⟩ p q)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      exact hr₀.trans (entry_le_tupleMaxEntry e.absVal M_L ⟨r₀.1, by omega⟩ p q)
    have hdet_le := det_le_pow_of_entries_le_fintype (v := e.absVal) e.nonarch hT_nn hent_le
    rw [Fintype.card_fin, Matrix.det_mul] at hdet_le
    unfold finObj
    change 1 ≤ tupleMaxEntry e.absVal M_L * e.absVal (H.det * G.det) ^ (-(1 : ℝ) / (D : ℝ))
    rw [← hT_def]
    have hHG_pos : 0 < e.absVal (H.det * G.det) := e.absVal.pos (mul_ne_zero hH.ne_zero hG.ne_zero)
    have hpow_le : e.absVal (H.det * G.det) ^ ((1 : ℝ) / (D : ℝ)) ≤ T := by
      have h1 : (e.absVal (H.det * G.det) ^ ((1 : ℝ) / (D : ℝ))) ^ D = e.absVal (H.det * G.det) := by
        rw [← Real.rpow_natCast _ D, ← Real.rpow_mul hHG_pos.le, one_div_mul_cancel hD_pos.ne', Real.rpow_one]
      exact le_of_pow_le_pow_left₀ (by omega : D ≠ 0) hT_nn (h1.trans_le hdet_le)
    have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hHG_pos.le (-(1 : ℝ) / (D : ℝ)))
    have hcancel : e.absVal (H.det * G.det) ^ ((1 : ℝ) / (D : ℝ)) *
        e.absVal (H.det * G.det) ^ (-(1 : ℝ) / (D : ℝ)) = 1 := by
      rw [← Real.rpow_add hHG_pos]; ring_nf; exact Real.rpow_zero _
    rwa [hcancel] at hmul
  -- Infinite places: explicit `H₀ = G₀ = I - α • J_D` with `α = (1 - (√(D+1))⁻¹) / D`!
  have hqArch : ∀ v : InfinitePlace K,
      qArch v (simplexWitness (R := K) D) =
        Real.sqrt ((D : ℝ) / ((D + 1 : ℕ) : ℝ)) * (((D + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / (D : ℝ)) := by
    intro v
    let s : ℝ := Real.sqrt ((D + 1 : ℕ) : ℝ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hD1_pos
    have hs_sq : s ^ 2 = (D : ℝ) + 1 := by
      dsimp only [s]; rw [Real.sq_sqrt hD1_pos.le]; push_cast; rfl
    let α : ℝ := (1 - s⁻¹) / (D : ℝ)
    let J : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun _ _ => (1 : ℂ)
    let H₀ : Matrix (Fin D) (Fin D) ℂ := 1 - (α : ℂ) • J
    have hJ_sq : J * J = ((D : ℝ) : ℂ) • J := by
      ext r c; simp [J, Matrix.mul_apply]
    have hH₀_sq : H₀ * H₀ = 1 - (((D + 1 : ℕ) : ℝ)⁻¹ : ℂ) • J := by
      dsimp only [H₀]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        smul_smul, hJ_sq, smul_smul]
      have hcoeff : (2 * α - α * α * (D : ℝ)) = ((D + 1 : ℕ) : ℝ)⁻¹ := by
        dsimp only [α]
        have h1 : 1 - (s⁻¹) ^ 2 = (D : ℝ) / ((D + 1 : ℕ) : ℝ) := by
          rw [inv_pow, hs_sq]; push_cast; field_simp [(by linarith : (D : ℝ) + 1 ≠ 0)]; ring
        have h2 : 2 * ((1 - s⁻¹) / (D : ℝ)) - ((1 - s⁻¹) / (D : ℝ)) * ((1 - s⁻¹) / (D : ℝ)) * (D : ℝ) =
            (1 - (s⁻¹) ^ 2) / (D : ℝ) := by
          field_simp [hD_pos.ne']; ring
        rw [h2, h1]; field_simp [hD_pos.ne', hD1_pos.ne']
      ext r c
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, J, Matrix.of_apply, mul_one]
      have hcoeff_C : (2 * (α : ℂ) - (α : ℂ) * (α : ℂ) * ((D : ℝ) : ℂ)) = (((D + 1 : ℕ) : ℝ)⁻¹ : ℂ) := by
        exact_mod_cast hcoeff
      linear_combination -hcoeff_C
    -- Wait: `(1 + J) * (1 - ((D+1)⁻¹) • J) = 1`, so `(H₀ * H₀) * (1 + J) = 1`!
    have hH₀_inv : (H₀ * H₀) * (1 + J) = 1 := by
      rw [hH₀_sq, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.smul_mul, hJ_sq, smul_smul]
      have hc : (((D + 1 : ℕ) : ℝ)⁻¹ : ℂ) * (1 + ((D : ℝ) : ℂ)) = 1 := by
        have : (1 : ℂ) + ((D : ℝ) : ℂ) = (((D + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
        rw [this, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hD1_pos.ne')]
      ext r c
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, J, Matrix.of_apply,
        smul_eq_mul, mul_one]
      linear_combination -hc
    have hH₀_H : H₀ᴴ = H₀ := by
      ext r c
      simp [H₀, J, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def, eq_comm]
    -- Compute `det (1 + J) = D + 1` via explicit unit lower-triangular `L, R` (`L * (1 + J) * R` is upper triangular with diagonal `(D + 1, 1, ..., 1)`)!
    have hdet_1J : (1 + J).det = (((D + 1 : ℕ) : ℝ) : ℂ) := by
      let L : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun r c =>
        if r = c then 1 else if r.1 ≠ 0 ∧ c.1 = 0 then -1 else 0
      let R : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun r c =>
        if r = c then 1 else if r.1 ≠ 0 ∧ c.1 = 0 then 1 else 0
      have hL_det : L.det = 1 := by
        rw [← Matrix.det_transpose]
        have htri : IsUpperTri Lᵀ := by
          intro r c hcr
          simp only [L, Matrix.transpose_apply, Matrix.of_apply]
          have hne : c ≠ r := ne_of_lt hcr
          have hnot : ¬ (c.1 ≠ 0 ∧ r.1 = 0) := by
            have : c.1 < r.1 := hcr; omega
          simp [hne, hnot]
        rw [det_of_isUpperTri htri]
        exact Finset.prod_eq_one fun r _ => by simp [L]
      have hR_det : R.det = 1 := by
        rw [← Matrix.det_transpose]
        have htri : IsUpperTri Rᵀ := by
          intro r c hcr
          simp only [R, Matrix.transpose_apply, Matrix.of_apply]
          have hne : c ≠ r := ne_of_lt hcr
          have hnot : ¬ (c.1 ≠ 0 ∧ r.1 = 0) := by
            have : c.1 < r.1 := hcr; omega
          simp [hne, hnot]
        rw [det_of_isUpperTri htri]
        exact Finset.prod_eq_one fun r _ => by simp [R]
      let M₁ := L * (1 + J)
      have hM₁ : ∀ r c : Fin D, M₁ r c =
          if r.1 = 0 then (if c.1 = 0 then 2 else 1)
          else (if c = r then 1 else if c.1 = 0 then -1 else 0) := by
        intro r c
        dsimp only [M₁]; rw [Matrix.mul_apply]
        by_cases hr0 : r.1 = 0
        · rw [Finset.sum_eq_single r]
          · simp [L, J, Matrix.one_apply, hr0, Fin.ext_iff, eq_comm]
            by_cases hc0 : c.1 = 0 <;> simp [hc0] <;> ring
          · intro x _ hx; simp [L, hr0, Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ r) h
        · let z0 : Fin D := ⟨0, by omega⟩
          have hrz : r ≠ z0 := fun h => hr0 (by rw [h])
          rw [← Finset.sum_subset (Finset.subset_univ ({r, z0} : Finset (Fin D)))]
          · rw [Finset.sum_pair hrz]
            simp only [L, J, z0, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, hr0,
              ↓reduceIte, hrz, ne_eq, not_false_eq_true, and_self, one_mul, neg_one_mul]
            by_cases hcr : r = c
            · subst hcr
              have hz_ne : z0 ≠ r := hrz.symm
              rw [if_pos rfl, if_neg hz_ne, if_pos rfl]; ring
            · by_cases hc0 : c.1 = 0
              · have hcz : z0 = c := Fin.ext hc0.symm
                rw [if_neg hcr, if_pos hcz, if_neg (Ne.symm hcr), if_pos hc0]; ring
              · have hcz : z0 ≠ c := fun h => hc0 (by rw [← h])
                rw [if_neg hcr, if_neg hcz, if_neg (Ne.symm hcr), if_neg hc0]; ring
          · intro x _ hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            have hx0 : x.1 ≠ 0 := fun h => hx.2 (Fin.ext h)
            have hrx : r ≠ x := fun h => hx.1 h.symm
            dsimp only [L, Matrix.of_apply]
            rw [if_neg hrx, if_neg (fun h => hx0 h.2), zero_mul]
      let M₂ := M₁ * R
      have hM₂ : ∀ r c : Fin D, M₂ r c =
          if r.1 = 0 then (if c.1 = 0 then (((D + 1 : ℕ) : ℝ) : ℂ) else 1)
          else (if c = r then 1 else 0) := by
        intro r c
        dsimp only [M₂]; rw [Matrix.mul_apply]
        by_cases hc0 : c.1 = 0
        · have hRcol : ∀ x : Fin D, R x c = 1 := fun x => by
            dsimp only [R, Matrix.of_apply]
            by_cases hxc : x = c
            · simp [hxc]
            · have hx0 : x.1 ≠ 0 := fun h => hxc (Fin.ext (by omega))
              simp [hxc, hx0, hc0]
          simp_rw [hRcol, mul_one, hM₁]
          by_cases hr0 : r.1 = 0
          · simp only [hr0, ↓reduceIte]
            let z0 : Fin D := ⟨0, by omega⟩
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
            simp only [z0, ↓reduceIte]
            have her : ∑ x ∈ Finset.univ.erase z0, (if x.1 = 0 then (2 : ℂ) else 1) = ((D - 1 : ℕ) : ℂ) := by
              have h1 : ∑ x ∈ Finset.univ.erase z0, (if x.1 = 0 then (2 : ℂ) else 1) =
                  ∑ _ ∈ Finset.univ.erase z0, (1 : ℂ) :=
                Finset.sum_congr rfl fun x hx => if_neg (fun h0 => (Finset.mem_erase.mp hx).1 (Fin.ext h0))
              rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ z0),
                Finset.card_univ, Fintype.card_fin]
            rw [her, if_pos hc0]
            have hD1 : ((D - 1 : ℕ) : ℂ) + 1 = (D : ℂ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ D)
            show (2 : ℂ) + ((D - 1 : ℕ) : ℂ) = (((D + 1 : ℕ) : ℝ) : ℂ)
            push_cast; linear_combination hD1
          · simp only [hr0, ↓reduceIte]
            have hcr : c ≠ r := fun h => hr0 (by rw [← h]; exact hc0)
            simp only [hcr, ↓reduceIte]
            let z0 : Fin D := ⟨0, by omega⟩
            have hrz : r ≠ z0 := fun h => hr0 (by rw [h])
            rw [← Finset.sum_subset (Finset.subset_univ ({r, z0} : Finset (Fin D)))]
            · rw [Finset.sum_pair hrz]; simp [hrz.symm, z0]
            · intro x _ hx
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              have hx0 : x.1 ≠ 0 := fun h => hx.2 (Fin.ext h)
              simp [hx.1, hx0]
        · rw [Finset.sum_eq_single c]
          · simp only [R, Matrix.of_apply, ↓reduceIte, mul_one, hM₁, hc0]
          · intro x _ hx; simp [R, hc0, hx]
          · intro h; exact absurd (Finset.mem_univ c) h
      have hM₂_tri : IsUpperTri M₂ := by
        intro r c hcr
        rw [hM₂]
        have hr0 : r.1 ≠ 0 := by have : c.1 < r.1 := hcr; omega
        have hne : c ≠ r := ne_of_lt hcr
        simp [hr0, hne]
      have hM₂_det : M₂.det = (((D + 1 : ℕ) : ℝ) : ℂ) := by
        rw [det_of_isUpperTri hM₂_tri]
        let z0 : Fin D := ⟨0, by omega⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z0)]
        have hz : M₂ z0 z0 = (((D + 1 : ℕ) : ℝ) : ℂ) := by rw [hM₂]; simp [z0]
        have her : ∏ r ∈ Finset.univ.erase z0, M₂ r r = 1 :=
          Finset.prod_eq_one fun r hr => by
            have hr0 : r.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hr).1 (Fin.ext h0)
            rw [hM₂]; simp [hr0]
        rw [hz, her, mul_one]
      have hdet_mul : M₂.det = L.det * (1 + J).det * R.det := by
        dsimp only [M₂, M₁]; rw [Matrix.det_mul, Matrix.det_mul]
      rw [hL_det, hR_det, one_mul, mul_one] at hdet_mul
      exact hdet_mul.symm.trans hM₂_det
    have hH₀_det_sq : H₀.det * H₀.det = ((((D + 1 : ℕ) : ℝ) : ℂ))⁻¹ := by
      have h1 := congrArg Matrix.det hH₀_inv
      rw [Matrix.det_mul, Matrix.det_mul, hdet_1J, Matrix.det_one] at h1
      have hne : ((((D + 1 : ℕ) : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hD1_pos.ne'
      exact mul_right_cancel₀ hne (h1.trans (inv_mul_cancel₀ hne).symm)
    have hH₀_u : IsUnit H₀.det := by
      have h1 : H₀.det * H₀.det ≠ 0 := by rw [hH₀_det_sq]; exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hD1_pos.ne')
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul h1)
    have hH₀_norm : ‖H₀.det * H₀.det‖ = (((D + 1 : ℕ) : ℝ))⁻¹ := by
      rw [hH₀_det_sq, norm_inv, Complex.norm_real, Real.norm_of_nonneg hD1_pos.le]
    let B : Fin (D + 1) → Matrix (Fin D) (Fin D) ℂ := fun i => H₀ * (simplexWitness (R := K) D i).map v.embedding * H₀
    have hB_bal : (∑ i : Fin (D + 1), (B i)ᴴ * B i = (((D : ℝ) / ((D + 1 : ℕ) : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) ∧
        (∑ i : Fin (D + 1), B i * (B i)ᴴ = (((D : ℝ) / ((D + 1 : ℕ) : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ)) := by
      -- Notice every `simplexWitness D i` is symmetric real, so `(B i)ᴴ = B i`!
      have hBi_H : ∀ i : Fin (D + 1), (B i)ᴴ = B i := fun i => by
        have hMi : ((simplexWitness (R := K) D i).map v.embedding)ᴴ = (simplexWitness (R := K) D i).map v.embedding := by
          ext r c; dsimp only [simplexWitness]
          split_ifs with h
          · simp [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply, and_comm]
          · simp [Matrix.conjTranspose_apply]
        dsimp only [B]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH₀_H, hMi, Matrix.mul_assoc]
      -- Compute `∑ i, (B i) * (B i) = H₀ * (∑ i, M_i * H₀^2 * M_i) * H₀`!
      -- For `i = r < D`: `E_{rr} * H₀^2 * E_{rr} = (H₀^2)_{rr} E_{rr} = (D / (D + 1)) E_{rr}`!
      -- For `i = D`: `J * H₀^2 * J = J * (1 - (D+1)⁻¹ J) * J = (D / (D + 1)) J`!
      -- Sum = `(D / (D + 1)) (I + J)`! Multiplying on left & right by `H₀` gives `(D / (D + 1)) * (H₀ * (I + J) * H₀) = (D / (D + 1)) I`!!
      have hmid : ∑ i : Fin (D + 1),
          (simplexWitness (R := K) D i).map v.embedding * (H₀ * H₀) * (simplexWitness (R := K) D i).map v.embedding =
          (((D : ℝ) / ((D + 1 : ℕ) : ℝ) : ℝ) : ℂ) • (1 + J) := by
        rw [Fin.sum_univ_castSucc]
        have hlast : (simplexWitness (R := K) D (Fin.last D)).map v.embedding * (H₀ * H₀) *
            (simplexWitness (R := K) D (Fin.last D)).map v.embedding =
            (((D : ℝ) / ((D + 1 : ℕ) : ℝ) : ℝ) : ℂ) • J := by
          have hJ_eq : (simplexWitness (R := K) D (Fin.last D)).map v.embedding = J := by
            ext r c; simp [simplexWitness, J]
          rw [hJ_eq, hH₀_sq, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hJ_sq,
            Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, hJ_sq, smul_smul, smul_smul]
          ext r c
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, J, Matrix.of_apply, mul_one]
          have h1 : (D : ℝ) - ((D + 1 : ℕ) : ℝ)⁻¹ * (D : ℝ) * (D : ℝ) = (D : ℝ) / ((D + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [(by linarith : (D : ℝ) + 1 ≠ 0)]; ring
          exact_mod_cast h1
        have hdiag : ∑ r : Fin D,
            (simplexWitness (R := K) D r.castSucc).map v.embedding * (H₀ * H₀) *
              (simplexWitness (R := K) D r.castSucc).map v.embedding =
            (((D : ℝ) / ((D + 1 : ℕ) : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
          have hterm : ∀ r : Fin D,
              (simplexWitness (R := K) D r.castSucc).map v.embedding * (H₀ * H₀) *
                (simplexWitness (R := K) D r.castSucc).map v.embedding =
              (((D : ℝ) / ((D + 1 : ℕ) : ℝ) : ℝ) : ℂ) • Matrix.single r r (1 : ℂ) := by
            intro r
            have hEr : (simplexWitness (R := K) D r.castSucc).map v.embedding = Matrix.single r r (1 : ℂ) := by
              ext p q; simp [simplexWitness, r.2, Matrix.single, Matrix.of_apply]
            rw [hEr, hH₀_sq]
            ext p q
            simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
              Matrix.single, Matrix.of_apply, J, smul_eq_mul, mul_one]
            by_cases hpr : p = r
            · subst hpr
              rw [Finset.sum_eq_single p]
              · simp only [↓reduceIte]
                rw [Finset.sum_eq_single p]
                · by_cases hpq : p = q
                  · subst hpq
                    simp only [and_self, ↓reduceIte, one_mul, mul_one]
                    have h1 : (1 : ℝ) - ((D + 1 : ℕ) : ℝ)⁻¹ = (D : ℝ) / ((D + 1 : ℕ) : ℝ) := by
                      push_cast; field_simp [(by linarith : (D : ℝ) + 1 ≠ 0)]; ring
                    exact_mod_cast h1
                  · simp [hpq, Ne.symm hpq]
                · intro x _ hx; rw [if_neg (fun h => hx h.2.symm), zero_mul]
                · intro h; exact absurd (Finset.mem_univ p) h
              · intro y _ hy; rw [if_neg (fun h => hy h.1.symm), mul_zero]
              · intro h; exact absurd (Finset.mem_univ p) h
            · rw [if_neg (fun h => hpr h.1.symm), mul_zero]
              exact Finset.sum_eq_zero fun y _ => by
                rw [Finset.sum_eq_zero fun x _ => by rw [if_neg (fun h => hpr h.1.symm), zero_mul], zero_mul]
          simp_rw [hterm]
          ext p q
          simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply,
            Matrix.one_apply, smul_eq_mul, mul_one]
          rw [Finset.sum_eq_single p]
          · by_cases hpq : p = q <;> simp [hpq, eq_comm]
          · intro r _ hr; rw [if_neg (fun h => hr h.1), mul_zero]
          · intro h; exact absurd (Finset.mem_univ p) h
        rw [hdiag, hlast, ← smul_add]
      have hcomm : H₀ * (1 + J) = (1 + J) * H₀ := by
        dsimp only [H₀]
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul]
      have hBB : ∑ i : Fin (D + 1), B i * B i =
          (((D : ℝ) / ((D + 1 : ℕ) : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
        have hterm : ∀ i, B i * B i = H₀ * ((simplexWitness (R := K) D i).map v.embedding * (H₀ * H₀) *
            (simplexWitness (R := K) D i).map v.embedding) * H₀ := fun i => by
          dsimp only [B]; simp only [Matrix.mul_assoc]
        simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum, hmid, Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        calc H₀ * (1 + J) * H₀ = H₀ * (H₀ * (1 + J)) := by rw [Matrix.mul_assoc, hcomm]
          _ = (H₀ * H₀) * (1 + J) := (Matrix.mul_assoc _ _ _).symm
          _ = 1 := hH₀_inv
      refine ⟨?_, ?_⟩
      · simp_rw [hBi_H]; exact hBB
      · simp_rw [hBi_H]; exact hBB
    have hc_pos : 0 < (D : ℝ) / ((D + 1 : ℕ) : ℝ) := div_pos hD_pos hD1_pos
    apply le_antisymm
    · have h1 := qArch_le v (simplexWitness (R := K) D) hH₀_u hH₀_u
      refine h1.trans_eq ?_
      unfold archObj
      have hfrob : ∑ i : Fin (D + 1), frobNormSq (B i) = (D : ℝ) * ((D : ℝ) / ((D + 1 : ℕ) : ℝ)) := by
        simp_rw [frobNormSq_eq_trace_re]
        rw [← Complex.re_sum, ← Matrix.trace_sum, hB_bal.1, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
        simp only [smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      change Real.sqrt ((∑ i : Fin (D + 1), frobNormSq (B i)) / (D : ℝ)) *
        ‖H₀.det * H₀.det‖ ^ (-(1 : ℝ) / (D : ℝ)) = _
      rw [hfrob, mul_div_cancel_left₀ _ hD_pos.ne', hH₀_norm,
        Real.inv_rpow hD1_pos.le, neg_div, Real.rpow_neg hD1_pos.le, inv_inv]
    · refine (le_qArch_iff v (simplexWitness (R := K) D) _).mpr fun H G hH hG => ?_
      let H' := H * H₀⁻¹
      let G' := H₀⁻¹ * G
      have hH₀inv_u : IsUnit H₀⁻¹.det := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact isUnit_iff_ne_zero.mpr (inv_ne_zero hH₀_u.ne_zero)
      have hH'_u : IsUnit H'.det := by rw [Matrix.det_mul]; exact hH.mul hH₀inv_u
      have hG'_u : IsUnit G'.det := by rw [Matrix.det_mul]; exact hH₀inv_u.mul hG
      have hrew : ∀ i, H * (simplexWitness (R := K) D i).map v.embedding * G = H' * B i * G' := fun i => by
        dsimp only [H', G', B]
        calc H * (simplexWitness D i).map v.embedding * G
            = H * (H₀⁻¹ * H₀) * (simplexWitness D i).map v.embedding * (H₀ * H₀⁻¹) * G := by
                rw [Matrix.nonsing_inv_mul H₀ hH₀_u, Matrix.mul_nonsing_inv H₀ hH₀_u]; simp only [Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      have hlb := doubly_balanced_frob_lower_bound (by omega : 1 ≤ D) B hc_pos hB_bal.1 hB_bal.2 hH'_u hG'_u
      simp_rw [← hrew] at hlb
      have hHG_pos : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
      have hdet_rel : ‖H'.det * G'.det‖ = ‖H.det * G.det‖ * ((D + 1 : ℕ) : ℝ) := by
        have h1 : H'.det * G'.det = (H.det * G.det) * (H₀.det * H₀.det)⁻¹ := by
          dsimp only [H', G']
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; ring
        rw [h1, norm_mul, norm_inv, hH₀_norm, inv_inv]
      unfold archObj
      have hdiv : ((D : ℝ) / ((D + 1 : ℕ) : ℝ)) * ‖H'.det * G'.det‖ ^ ((2 : ℝ) / (D : ℝ)) ≤
          (∑ i : Fin (D + 1), frobNormSq (H * (simplexWitness (R := K) D i).map v.embedding * G)) / (D : ℝ) := by
        rw [le_div_iff₀ hD_pos]; linarith
      have hrt := Real.sqrt_le_sqrt hdiv
      rw [hdet_rel, Real.mul_rpow hHG_pos.le hD1_pos.le,
        Real.sqrt_mul hc_pos.le, Real.sqrt_mul (Real.rpow_nonneg hHG_pos.le _),
        Real.sqrt_eq_rpow (‖H.det * G.det‖ ^ _), Real.sqrt_eq_rpow (((D + 1 : ℕ) : ℝ) ^ _),
        ← Real.rpow_mul hHG_pos.le, ← Real.rpow_mul hD1_pos.le] at hrt
      have hmul := mul_le_mul_of_nonneg_right hrt (Real.rpow_nonneg hHG_pos.le (-(1 : ℝ) / (D : ℝ)))
      have hcancel : ‖H.det * G.det‖ ^ ((2 : ℝ) / (D : ℝ) * (1 / 2)) *
          ‖H.det * G.det‖ ^ (-(1 : ℝ) / (D : ℝ)) = 1 := by
        rw [← Real.rpow_add hHG_pos]; ring_nf; exact Real.rpow_zero _
      have hexp : (2 : ℝ) / (D : ℝ) * (1 / 2) = (1 : ℝ) / (D : ℝ) := by ring
      rw [hexp] at hmul
      calc Real.sqrt ((D : ℝ) / ((D + 1 : ℕ) : ℝ)) * ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ))
          = Real.sqrt ((D : ℝ) / ((D + 1 : ℕ) : ℝ)) *
              (1 * ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ))) := by rw [one_mul]
        _ = Real.sqrt ((D : ℝ) / ((D + 1 : ℕ) : ℝ)) *
              (‖H.det * G.det‖ ^ ((1 : ℝ) / (D : ℝ)) * ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ))) *
              ‖H.det * G.det‖ ^ (-(1 : ℝ) / (D : ℝ)) := by
              have hcancel' : ‖H.det * G.det‖ ^ ((1 : ℝ) / (D : ℝ)) *
                  ‖H.det * G.det‖ ^ (-(1 : ℝ) / (D : ℝ)) = 1 := by
                rw [← Real.rpow_add hHG_pos]; ring_nf; exact Real.rpow_zero _
              calc Real.sqrt ((D : ℝ) / ((D + 1 : ℕ) : ℝ)) * (1 * ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)))
                  = Real.sqrt ((D : ℝ) / ((D + 1 : ℕ) : ℝ)) *
                      ((‖H.det * G.det‖ ^ ((1 : ℝ) / (D : ℝ)) * ‖H.det * G.det‖ ^ (-(1 : ℝ) / (D : ℝ))) *
                        ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ))) := by rw [hcancel']
                _ = _ := by ring
        _ ≤ _ := hmul
  unfold DB gMin
  simp_rw [hqArch, hqFin, Real.log_one, mul_zero, tsum_zero, add_zero]
  rw [← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
  rw [Real.log_mul (Real.sqrt_pos.mpr (div_pos hD_pos hD1_pos)).ne' (Real.rpow_pos_of_pos hD1_pos _).ne',
    Real.log_sqrt (div_nonneg hD_pos.le hD1_pos.le), Real.log_rpow hD1_pos,
    Real.log_div hD_pos.ne' hD1_pos.ne']
  have h1D : 1 + 1 / (D : ℝ) = ((D + 1 : ℕ) : ℝ) / (D : ℝ) := by push_cast; field_simp [hD_pos.ne']
  rw [h1D, Real.log_div hD1_pos.ne' hD_pos.ne']
  field_simp [hD_pos.ne']; ring

/-- **Elementary `D × (D + 1)` Cauchy–Binet identity**:
for any `D × (D + 1)` complex matrix `A`,
`(A * Aᴴ).det.re = ∑ k : Fin (D + 1), ‖(A.submatrix id k.succAbove).det‖ ^ 2`. -/
lemma cauchy_binet_succ {D : ℕ} (A : Matrix (Fin D) (Fin (D + 1)) ℂ) :
    (A * Aᴴ).det.re = ∑ k : Fin (D + 1), ‖(A.submatrix id k.succAbove).det‖ ^ 2 := by
  let w : Fin (D + 1) → ℂ := fun k => (-1 : ℂ) ^ k.1 * (A.submatrix id k.succAbove).det
  let S : ℝ := ∑ k : Fin (D + 1), ‖(A.submatrix id k.succAbove).det‖ ^ 2
  have hAw : A *ᵥ w = 0 := by
    ext p
    -- Expand the `(D + 1) × (D + 1)` matrix with row `0` = `A p` and rows `1..D` = `A` along row `0`!
    let M : Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ := fun r c =>
      Fin.cases (A p c) (fun r' => A r' c) r
    have hdet0 : M.det = 0 := by
      refine Matrix.det_zero_of_row_eq (i := 0) (j := p.succ) (Fin.succ_ne_zero p).symm ?_
      ext c; simp [M]
    have hexp := Matrix.det_succ_row_zero M
    rw [hdet0] at hexp
    have hsum_eq : (A *ᵥ w) p =
        ∑ k : Fin (D + 1), (-1 : ℂ) ^ k.1 * M 0 k * (M.submatrix Fin.succ k.succAbove).det := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : M.submatrix Fin.succ k.succAbove = A.submatrix id k.succAbove := rfl
      rw [hsub]; dsimp only [w, M]; simp only [Fin.cases_zero]; ring
    exact hsum_eq.trans hexp.symm
  let Mext : Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ := fun r c =>
    Fin.cases (star (w c)) (fun r' => A r' c) r
  have hMext_det : Mext.det = (S : ℂ) := by
    rw [Matrix.det_succ_row_zero]
    dsimp only [S]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : Mext.submatrix Fin.succ k.succAbove = A.submatrix id k.succAbove := rfl
    rw [hsub]
    dsimp only [Mext, w]
    simp only [Fin.cases_zero, star_mul', Complex.star_def, map_pow, map_neg, map_one]
    have hsign : (-1 : ℂ) ^ k.1 * (-1 : ℂ) ^ k.1 = 1 := by rw [← mul_pow]; norm_num
    have hrearr : (-1 : ℂ) ^ k.1 * ((-1 : ℂ) ^ k.1 * (starRingEnd ℂ) (A.submatrix id k.succAbove).det) *
        (A.submatrix id k.succAbove).det =
        ((-1 : ℂ) ^ k.1 * (-1 : ℂ) ^ k.1) *
          ((starRingEnd ℂ) (A.submatrix id k.succAbove).det * (A.submatrix id k.succAbove).det) := by ring
    rw [hrearr, hsign, one_mul, Complex.conj_mul']
  have hMext_gram : Mext * Mextᴴ = Matrix.of fun r c : Fin (D + 1) =>
      Fin.cases
        (Fin.cases (S : ℂ) (fun _ => 0) c)
        (fun r' => Fin.cases 0 (fun c' => (A * Aᴴ) r' c') c) r := by
    ext r c
    rw [Matrix.mul_apply, Matrix.of_apply]
    refine Fin.cases ?_ (fun r' => ?_) r
    · refine Fin.cases ?_ (fun c' => ?_) c
      · simp only [Fin.cases_zero]
        dsimp only [S]; push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.conjTranspose_apply]; dsimp only [Mext, w]
        simp only [Fin.cases_zero, star_star]
        have h1 : star ((-1 : ℂ) ^ k.1 * (A.submatrix id k.succAbove).det) *
            ((-1 : ℂ) ^ k.1 * (A.submatrix id k.succAbove).det) =
            ((-1 : ℂ) ^ k.1 * (-1 : ℂ) ^ k.1) *
              ((starRingEnd ℂ) (A.submatrix id k.succAbove).det * (A.submatrix id k.succAbove).det) := by
          simp only [star_mul', Complex.star_def, map_pow, map_neg, map_one]; ring
        rw [h1, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, Complex.conj_mul']
      · simp only [Fin.cases_zero, Fin.cases_succ]
        have hconj := congrArg (starRingEnd ℂ) (congrFun hAw c')
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, map_sum, map_mul, map_zero] at hconj
        rw [← hconj]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.conjTranspose_apply]; dsimp only [Mext]
        simp only [Fin.cases_zero, Fin.cases_succ, Complex.star_def, mul_comm]
    · refine Fin.cases ?_ (fun c' => ?_) c
      · simp only [Fin.cases_zero, Fin.cases_succ]
        have h1 := congrFun hAw r'
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.conjTranspose_apply]; dsimp only [Mext]
        simp only [Fin.cases_zero, Fin.cases_succ, star_star]
      · simp only [Fin.cases_succ, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]; dsimp only [Mext]
        simp only [Fin.cases_succ]
  have hgram_det : (Mext * Mextᴴ).det = (S : ℂ) * (A * Aᴴ).det := by
    rw [hMext_gram, Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (0 : Fin (D + 1))]
    · simp only [pow_zero, one_mul, Matrix.of_apply, Fin.cases_zero]
      congr 1
      have hsub : (Matrix.of fun r c : Fin (D + 1) =>
          Fin.cases (Fin.cases (S : ℂ) (fun _ => 0) c)
            (fun r' => Fin.cases 0 (fun c' => (A * Aᴴ) r' c') c) r).submatrix Fin.succ Fin.succ = A * Aᴴ := by
        ext r c; simp
      simpa using congrArg Matrix.det hsub
    · intro k _ hk
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.mpr hk
      simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hLHS_det : (Mext * Mextᴴ).det = ((S ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, hMext_det, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← sq]
  have hS_eq : S ^ 2 = S * (A * Aᴴ).det.re := by
    have hre := congrArg Complex.re (hLHS_det.symm.trans hgram_det)
    simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact hre
  by_cases hS0 : S = 0
  · -- If `S = 0`, all `D × D` minors of `A` vanish, so `rank A < D`, hence `A * Aᴴ` is singular and `det (A * Aᴴ) = 0`!
    change (A * Aᴴ).det.re = S
    rw [hS0]
    have hall0 : ∀ k : Fin (D + 1), (A.submatrix id k.succAbove).det = 0 := fun k => by
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hS0 k (Finset.mem_univ k)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
    -- `Aᵀ` is not injective (otherwise `exists_nonzero_minor_of_injective` gives a nonzero `D × D` minor)!
    have hnotinj : ¬ Function.Injective (Matrix.toLin' Aᵀ) := by
      intro hinj
      let trivVal : AbsoluteValue ℂ ℝ :=
        { toFun := fun x => if x = 0 then 0 else 1
          map_mul' := fun x y => by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
          nonneg' := fun x => by split_ifs <;> norm_num
          eq_zero' := fun x => by by_cases hx : x = 0 <;> simp [hx]
          add_le' := fun x y => by
            by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hxy : x + y = 0 <;> simp [hx, hy, hxy] }
      have ⟨hr', hpos⟩ := extMaxNorm_pos_of_injective trivVal hinj
      obtain ⟨I, hI⟩ := exists_eq_extMaxNorm hr' trivVal Aᵀ
      -- `I : Fin D ↪ Fin (D + 1)` misses some `k : Fin (D + 1)`!
      have hmiss : ∃ k : Fin (D + 1), k ∉ Finset.univ.image I := by
        by_contra hall; push Not at hall
        have hcard := Finset.card_le_card (show (Finset.univ : Finset (Fin (D + 1))) ⊆ Finset.univ.image I from
          fun k _ => hall k)
        rw [Finset.card_image_of_injective _ I.injective, Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin] at hcard
        omega
      obtain ⟨k, hk⟩ := hmiss
      -- Then `I` is a permutation of `k.succAbove`, so `(Aᵀ.submatrix I id).det = ± (A.submatrix id k.succAbove).det = 0`!
      have him_eq : Finset.univ.image I = Finset.univ.erase k := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.mpr ⟨fun hxk => hk (hxk ▸ hx), Finset.mem_univ x⟩) ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_image_of_injective _ I.injective,
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]; omega
      let eI : Fin D ≃ { x : Fin (D + 1) // x ∈ Finset.univ.erase k } :=
        Equiv.ofBijective (fun j => ⟨I j, him_eq ▸ Finset.mem_image_of_mem I (Finset.mem_univ j)⟩)
          ⟨fun j₁ j₂ h => I.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
            rw [← him_eq] at hx
            rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩⟩
      let ek : Fin D ≃ { x : Fin (D + 1) // x ∈ Finset.univ.erase k } :=
        Equiv.ofBijective (fun j => ⟨k.succAbove j, Finset.mem_erase.mpr ⟨Fin.succAbove_ne k j, Finset.mem_univ _⟩⟩)
          ⟨fun j₁ j₂ h => Fin.succAbove_right_injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
            have hne : x ≠ k := (Finset.mem_erase.mp hx).1
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨j, rfl⟩⟩
      let σ : Equiv.Perm (Fin D) := eI.trans ek.symm
      have hI_eq : ∀ j : Fin D, I j = k.succAbove (σ j) := fun j => by
        have h1 : ek (σ j) = eI j := ek.apply_symm_apply (eI j)
        exact (congrArg Subtype.val h1).symm
      have hsub_eq : Aᵀ.submatrix I id = (A.submatrix id k.succAbove)ᵀ.submatrix σ id := by
        ext r c; simp [hI_eq]
      have hdet0 : (Aᵀ.submatrix I id).det = 0 := by
        rw [hsub_eq, Matrix.det_permute, Matrix.det_transpose, hall0 k, mul_zero]
      rw [hdet0, map_zero] at hI; linarith
    have hker : ∃ x : Fin D → ℂ, x ≠ 0 ∧ Aᵀ *ᵥ x = 0 := by
      by_contra hall; push Not at hall
      apply hnotinj
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      by_contra hne
      exact hall x hne (by simpa [Matrix.toLin'_apply] using hx)
    obtain ⟨x, hx_ne, hAx⟩ := hker
    have hAH : Aᴴ *ᵥ star x = 0 := by
      ext j
      have h1 := congrArg (starRingEnd ℂ) (congrFun hAx j)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, map_sum,
        map_mul, map_zero] at h1
      simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def] using h1
    have hAAH : (A * Aᴴ) *ᵥ star x = 0 := by
      rw [← Matrix.mulVec_mulVec, hAH, Matrix.mulVec_zero]
    have hdet0 : (A * Aᴴ).det = 0 := by
      by_contra hne
      have hu : IsUnit (A * Aᴴ).det := isUnit_iff_ne_zero.mpr hne
      have hx0 : star x = 0 := by
        calc star x = ((A * Aᴴ)⁻¹ * (A * Aᴴ)) *ᵥ star x := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
          _ = (A * Aᴴ)⁻¹ *ᵥ ((A * Aᴴ) *ᵥ star x) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hAAH, Matrix.mulVec_zero]
      exact hx_ne (by simpa using congrArg star hx0)
    rw [hdet0, Complex.zero_re]
  · exact mul_left_cancel₀ hS0 (by linarith)

/-- Deletion rank-sum inequality for strictly full tuples (`D ≥ 2`):
deleting any single label `i₀` still leaves `∑_{i ≠ i₀} rank (M i) ≥ D` and trivial joint kernel. -/
lemma strictlyFull_deletion_ker_eq_bot {F : Type*} [Field F] {D : ℕ} (hD : 2 ≤ D)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Matrix (Fin D) (Fin D) F}
    (hstrict : IsStrictlyFull M) (i₀ : ι) :
    (∀ x : Fin D → F, (∀ i : ι, i ≠ i₀ → M i *ᵥ x = 0) → x = 0) ∧
    D ≤ ∑ i ∈ Finset.univ.erase i₀, (M i).rank := by
  have hker : ∀ x : Fin D → F, (∀ i : ι, i ≠ i₀ → M i *ᵥ x = 0) → x = 0 := by
    intro x hx
    by_contra hx0
    let L : Submodule F (Fin D → F) := Submodule.span F {x}
    have hL_dim : Module.finrank F L = 1 := finrank_span_singleton hx0
    have hL_ne0 : L ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hL_dim; omega
    have hL_netop : L ≠ ⊤ := fun htop => by
      rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hL_dim; omega
    have him_le : imageSpan M L ≤ Submodule.span F {M i₀ *ᵥ x} := by
      refine iSup_le fun i => ?_
      rintro y ⟨z, hz, rfl⟩
      rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
      by_cases hi : i = i₀
      · subst hi
        change M i *ᵥ (c • x) ∈ Submodule.span F {M i *ᵥ x}
        rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
      · change M i *ᵥ (c • x) ∈ Submodule.span F {M i₀ *ᵥ x}
        rw [Matrix.mulVec_smul, hx i hi, smul_zero]; exact Submodule.zero_mem _
    have hsp_le1 : Module.finrank F (Submodule.span F {M i₀ *ᵥ x}) ≤ 1 := by
      by_cases h0 : M i₀ *ᵥ x = 0
      · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton h0]
    have hdim_le : Module.finrank F (imageSpan M L) ≤ 1 :=
      (Submodule.finrank_mono him_le).trans hsp_le1
    have hlt := hstrict.2 L hL_ne0 hL_netop
    omega
  refine ⟨hker, ?_⟩
  let S : (Fin D → F) →ₗ[F] (Finset.univ.erase i₀ → (Fin D → F)) :=
    { toFun := fun x i => M i.1 *ᵥ x
      map_add' := fun x y => funext fun i => Matrix.mulVec_add _ _ _
      map_smul' := fun c x => funext fun i => Matrix.mulVec_smul _ _ _ }
  have hS_inj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx; rw [LinearMap.mem_ker] at hx
    exact hker x fun i hi => congrFun hx ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
  have hrange_le : LinearMap.range S ≤
      Submodule.pi Set.univ fun i : Finset.univ.erase i₀ => LinearMap.range (Matrix.toLin' (M i.1)) := by
    rintro y ⟨x, rfl⟩ i _
    exact ⟨x, rfl⟩
  have h1 : D = Module.finrank F (LinearMap.range S) := by
    rw [LinearMap.finrank_range_of_inj hS_inj, Module.finrank_pi, Fintype.card_fin]
  have h2 : Module.finrank F (Submodule.pi Set.univ fun i : Finset.univ.erase i₀ =>
      LinearMap.range (Matrix.toLin' (M i.1))) = ∑ i ∈ Finset.univ.erase i₀, (M i).rank := by
    let ePi : (Submodule.pi Set.univ fun i : Finset.univ.erase i₀ => LinearMap.range (Matrix.toLin' (M i.1))) ≃ₗ[F]
        (∀ i : Finset.univ.erase i₀, LinearMap.range (Matrix.toLin' (M i.1))) :=
      { toFun := fun y i => ⟨y.1 i, y.2 i trivial⟩
        invFun := fun y => ⟨fun i => (y i).1, fun i _ => (y i).2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [LinearEquiv.finrank_eq ePi, Module.finrank_pi_fintype]
    trans ∑ i : Finset.univ.erase i₀, (M i.1).rank
    · refine Finset.sum_congr rfl fun i _ => rfl
    · exact Finset.sum_coe_sort (Finset.univ.erase i₀) (fun i => (M i).rank)
  calc D = Module.finrank F (LinearMap.range S) := h1
    _ ≤ Module.finrank F (Submodule.pi Set.univ fun i : Finset.univ.erase i₀ =>
          LinearMap.range (Matrix.toLin' (M i.1))) := Submodule.finrank_mono hrange_le
    _ = ∑ i ∈ Finset.univ.erase i₀, (M i).rank := h2

/-- Every rank-1 matrix over a field factors as `u ⊗ v` (`X p q = u p * v q`). -/
lemma exists_rank_one_factor {F : Type*} [Field F] {D : ℕ} {X : Matrix (Fin D) (Fin D) F}
    (hrk : X.rank = 1) :
    ∃ u v : Fin D → F, ∀ p q : Fin D, X p q = u p * v q := by
  have hne : ∃ q₀ : Fin D, X *ᵥ Pi.single q₀ 1 ≠ 0 := by
    by_contra hall; push Not at hall
    have hX0 : X = 0 := by
      ext p q; have := congrFun (hall q) p; simpa [Matrix.mulVec_single] using this
    rw [hX0, Matrix.rank_zero] at hrk; omega
  obtain ⟨q₀, hq₀⟩ := hne
  let u : Fin D → F := fun p => X p q₀
  have hu_ne : u ≠ 0 := fun h0 => hq₀ (by ext p; simpa [u, Matrix.mulVec_single] using congrFun h0 p)
  have hu_in : u ∈ LinearMap.range (Matrix.toLin' X) := ⟨Pi.single q₀ 1, by ext p; simp [u, Matrix.mulVec_single]⟩
  have hsp_eq : Submodule.span F {u} = LinearMap.range (Matrix.toLin' X) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_in)) ?_
    rw [finrank_span_singleton hu_ne]; exact hrk.symm
  have hcol : ∀ q : Fin D, ∃ c : F, (fun p => X p q) = c • u := fun q => by
    have hmem : (fun p => X p q) ∈ Submodule.span F {u} := by
      rw [hsp_eq]; exact ⟨Pi.single q 1, by ext p; simp [Matrix.mulVec_single]⟩
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  choose v hv using hcol
  exact ⟨u, v, fun p q => by have := congrFun (hv q) p; simpa [mul_comm] using this⟩

/-- **Exact `R = D + 1` Strictly-Full Minimum in ALL Dimensions `D ≥ 2`** (Theorem B'):
Over EVERY number field `K` and in EVERY dimension `D ≥ 2`, every strictly full tuple
`M : ι → Mat_D(K)` with total rank sum `∑ i, (M i).rank = D + 1` satisfies
`gMin D ≤ DB M`, attained by `simplexWitness D`! -/
theorem strictlyFull_rankSum_D_add_one_DB_ge {K : Type} [Field K] [NumberField K]
    {D : ℕ} (hD : 2 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M)
    (hrk : ∑ i : ι, (M i).rank = D + 1) :
    gMin D ≤ DB M := by
  classical
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD1_pos : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Every slice has rank ≤ 1, so there are exactly `D + 1` nonzero slices of rank 1!
  have hrk_le1 : ∀ i : ι, (M i).rank ≤ 1 := fun i => by
    have hdel := (strictlyFull_deletion_ker_eq_bot hD hstrict i).2
    have hadd := Finset.add_sum_erase Finset.univ (fun j => (M j).rank) (Finset.mem_univ i)
    omega
  let S : Finset ι := Finset.univ.filter fun i => M i ≠ 0
  have hrk_eq1 : ∀ i ∈ S, (M i).rank = 1 := fun i hi => by
    have hne : M i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hpos : 0 < (M i).rank := by
      by_contra h0
      have hr0 : (M i).rank = 0 := by omega
      apply hne; ext p q
      have hbot : LinearMap.range (Matrix.toLin' (M i)) = ⊥ :=
        Submodule.finrank_eq_zero.mp hr0
      have hmem : (M i *ᵥ Pi.single q 1) ∈ LinearMap.range (Matrix.toLin' (M i)) := ⟨Pi.single q 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      simpa [Matrix.mulVec_single] using congrFun hmem p
    have hle := hrk_le1 i; omega
  have hS_card : S.card = D + 1 := by
    have hsum_S : ∑ i : ι, (M i).rank = ∑ i ∈ S, (M i).rank := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun i => M i ≠ 0) Finset.univ)]
      intro i _ hi
      have h0 : M i = 0 := by by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      rw [h0, Matrix.rank_zero]
    rw [hsum_S, Finset.sum_congr rfl hrk_eq1, Finset.sum_const, smul_eq_mul, mul_one] at hrk
    exact hrk
  let eS : Fin (D + 1) ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
  let idx : Fin (D + 1) → ι := fun j => (eS j).1
  have hidx_inj : Function.Injective idx := fun j₁ j₂ h => eS.injective (Subtype.ext h)
  let N : Fin (D + 1) → Matrix (Fin D) (Fin D) K := fun j => M (idx j)
  have hN_rk1 : ∀ j : Fin (D + 1), (N j).rank = 1 := fun j => hrk_eq1 (idx j) (eS j).2
  have hfac : ∀ j : Fin (D + 1), ∃ u rowv : Fin D → K, ∀ p q : Fin D, N j p q = u p * rowv q :=
    fun j => exists_rank_one_factor (hN_rk1 j)
  choose u rowv huv using hfac
  -- Step 2: Every `D` of the `u_j` are independent, and every `D` of the `rowv_j` are independent!
  let Uk : Fin (D + 1) → Matrix (Fin D) (Fin D) K := fun k p r => u (k.succAbove r) p
  let Vk : Fin (D + 1) → Matrix (Fin D) (Fin D) K := fun k r q => rowv (k.succAbove r) q
  let ck : Fin (D + 1) → K := fun k => (Uk k).det * (Vk k).det
  have hsum_k : ∀ k : Fin (D + 1), ∑ r : Fin D, N (k.succAbove r) = Uk k * Vk k := fun k => by
    ext p q
    simp only [Matrix.sum_apply, Matrix.mul_apply, Uk, Vk]
    exact Finset.sum_congr rfl fun r _ => huv (k.succAbove r) p q
  have hVk_det : ∀ k : Fin (D + 1), (Vk k).det ≠ 0 := by
    intro k h0
    -- Pick nonzero `x ∈ ker (Vk k)`!
    have hnotinj : ¬ Function.Injective (Matrix.toLin' (Vk k)) := fun hinj => by
      have hu : IsUnit (Vk k).det := by
        have hsurj := LinearMap.injective_iff_surjective.mp hinj
        let eL := LinearEquiv.ofBijective (Matrix.toLin' (Vk k)) ⟨hinj, hsurj⟩
        let P := LinearMap.toMatrix' eL.symm.toLinearMap
        have hmul : P * Vk k = 1 := by
          ext p q
          have h1 := congrFun (eL.symm_apply_apply (Pi.single q (1 : K) : Fin D → K)) p
          have h2 : eL.symm (Vk k *ᵥ (Pi.single q (1 : K) : Fin D → K)) =
              P *ᵥ (Vk k *ᵥ (Pi.single q (1 : K) : Fin D → K)) :=
            (LinearMap.congr_fun (Matrix.toLin'_toMatrix' eL.symm.toLinearMap) _).symm
          change (eL.symm (Vk k *ᵥ (Pi.single q (1 : K) : Fin D → K))) p = (Pi.single q (1 : K) : Fin D → K) p at h1
          rw [h2, Matrix.mulVec_mulVec] at h1
          have hcol : ((P * Vk k) *ᵥ (Pi.single q (1 : K) : Fin D → K)) p = (P * Vk k) p q := by
            simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          rw [hcol, Pi.single_apply] at h1
          simpa [Matrix.one_apply, eq_comm] using h1
        exact isUnit_iff_exists_inv.mpr ⟨P.det, by rw [mul_comm, ← Matrix.det_mul, hmul, Matrix.det_one]⟩
      exact hu.ne_zero h0
    have hker : ∃ x : Fin D → K, x ≠ 0 ∧ Vk k *ᵥ x = 0 := by
      by_contra hall; push Not at hall
      apply hnotinj; rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx; by_contra hne; exact hall x hne (by simpa [Matrix.toLin'_apply] using hx)
    obtain ⟨x, hx_ne, hVx⟩ := hker
    have hM0 : ∀ i : ι, i ≠ idx k → M i *ᵥ x = 0 := by
      intro i hi
      by_cases hiS : i ∈ S
      · obtain ⟨j, hj⟩ := eS.surjective ⟨i, hiS⟩
        have hjk : j ≠ k := fun h => hi (by rw [← h]; exact congrArg Subtype.val hj.symm)
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjk
        have hMi : M i = N (k.succAbove r) := congrArg M (congrArg Subtype.val hj.symm)
        rw [hMi]; ext p
        have hdot : ∑ q : Fin D, rowv (k.succAbove r) q * x q = 0 := congrFun hVx r
        simp only [Matrix.mulVec, dotProduct, huv, mul_assoc, ← Finset.mul_sum, hdot, mul_zero, Pi.zero_apply]
      · have h0 : M i = 0 := by by_contra hne; exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        rw [h0, Matrix.zero_mulVec]
    exact hx_ne ((strictlyFull_deletion_ker_eq_bot hD hstrict (idx k)).1 x hM0)
  have hUk_det : ∀ k : Fin (D + 1), (Uk k).det ≠ 0 := by
    intro k h0
    have hstrictT := isStrictlyFull_transpose_of_isStrictlyFull hstrict
    have hnotinj : ¬ Function.Injective (Matrix.toLin' (Uk k)ᵀ) := fun hinj => by
      have hu : IsUnit (Uk k)ᵀ.det := by
        have hsurj := LinearMap.injective_iff_surjective.mp hinj
        let eL := LinearEquiv.ofBijective (Matrix.toLin' (Uk k)ᵀ) ⟨hinj, hsurj⟩
        let P := LinearMap.toMatrix' eL.symm.toLinearMap
        have hmul : P * (Uk k)ᵀ = 1 := by
          ext p q
          have h1 := congrFun (eL.symm_apply_apply (Pi.single q (1 : K) : Fin D → K)) p
          have h2 : eL.symm ((Uk k)ᵀ *ᵥ (Pi.single q (1 : K) : Fin D → K)) =
              P *ᵥ ((Uk k)ᵀ *ᵥ (Pi.single q (1 : K) : Fin D → K)) :=
            (LinearMap.congr_fun (Matrix.toLin'_toMatrix' eL.symm.toLinearMap) _).symm
          change (eL.symm ((Uk k)ᵀ *ᵥ (Pi.single q (1 : K) : Fin D → K))) p = (Pi.single q (1 : K) : Fin D → K) p at h1
          rw [h2, Matrix.mulVec_mulVec] at h1
          have hcol : ((P * (Uk k)ᵀ) *ᵥ (Pi.single q (1 : K) : Fin D → K)) p = (P * (Uk k)ᵀ) p q := by
            simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          rw [hcol, Pi.single_apply] at h1
          simpa [Matrix.one_apply, eq_comm] using h1
        exact isUnit_iff_exists_inv.mpr ⟨P.det, by rw [mul_comm, ← Matrix.det_mul, hmul, Matrix.det_one]⟩
      rw [Matrix.det_transpose] at hu; exact hu.ne_zero h0
    have hker : ∃ x : Fin D → K, x ≠ 0 ∧ (Uk k)ᵀ *ᵥ x = 0 := by
      by_contra hall; push Not at hall
      apply hnotinj; rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx; by_contra hne; exact hall x hne (by simpa [Matrix.toLin'_apply] using hx)
    obtain ⟨x, hx_ne, hUx⟩ := hker
    have hMT0 : ∀ i : ι, i ≠ idx k → (M i)ᵀ *ᵥ x = 0 := by
      intro i hi
      by_cases hiS : i ∈ S
      · obtain ⟨j, hj⟩ := eS.surjective ⟨i, hiS⟩
        have hjk : j ≠ k := fun h => hi (by rw [← h]; exact congrArg Subtype.val hj.symm)
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjk
        have hMi : M i = N (k.succAbove r) := congrArg M (congrArg Subtype.val hj.symm)
        rw [hMi]; ext q
        have hdot : ∑ p : Fin D, u (k.succAbove r) p * x p = 0 := congrFun hUx r
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, huv]
        have hrew : ∑ p : Fin D, u (k.succAbove r) p * rowv (k.succAbove r) q * x p =
            rowv (k.succAbove r) q * ∑ p : Fin D, u (k.succAbove r) p * x p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        rw [hrew, hdot, mul_zero]; rfl
      · have h0 : M i = 0 := by by_contra hne; exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        rw [h0, Matrix.transpose_zero, Matrix.zero_mulVec]
    exact hx_ne ((strictlyFull_deletion_ker_eq_bot hD hstrictT (idx k)).1 x hMT0)
  have hck_ne : ∀ k : Fin (D + 1), ck k ≠ 0 := fun k => mul_ne_zero (hUk_det k) (hVk_det k)
  let Cprod : K := ∏ k : Fin (D + 1), ck k
  have hC_ne : Cprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hck_ne k
  -- Step 3: Finite-place lower bound: `(w Cprod)^(1 / (D * (D + 1))) ≤ qFin w M`!
  have hfin_lb : ∀ w : FinitePlace K, (w Cprod) ^ ((1 : ℝ) / ((D : ℝ) * ((D + 1 : ℕ) : ℝ))) ≤ qFin w M := by
    intro w
    have hck_lb : ∀ k : Fin (D + 1), (w (ck k)) ^ ((1 : ℝ) / (D : ℝ)) ≤ qFin w M := by
      intro k
      refine (le_qFin_iff w M _).mpr fun e H G hH hG => ?_
      let T := tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G)
      have hT_nn : 0 ≤ T := tupleMaxEntry_nonneg _ _
      have hsum_mat : ∑ r : Fin D, H * (N (k.succAbove r)).map e.emb * G =
          (H * (Uk k).map e.emb) * ((Vk k).map e.emb * G) := by
        rw [← Matrix.sum_mul, ← Matrix.mul_sum]
        have hm : ∑ r : Fin D, (N (k.succAbove r)).map e.emb = (Uk k).map e.emb * (Vk k).map e.emb := by
          rw [← Matrix.map_mul, ← hsum_k k]
          ext p q; simp [Matrix.sum_apply, Matrix.map_apply]
        rw [hm]; simp only [Matrix.mul_assoc]
      have hent_le : ∀ p q : Fin D, e.absVal (((H * (Uk k).map e.emb) * ((Vk k).map e.emb * G)) p q) ≤ T := by
        intro p q; rw [← hsum_mat, Matrix.sum_apply]
        obtain ⟨r₀, _, hr₀⟩ := (show IsNonarchimedean e.absVal from e.nonarch).finset_image_add_of_nonempty
          (fun r : Fin D => (H * (N (k.succAbove r)).map e.emb * G) p q)
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        exact hr₀.trans (entry_le_tupleMaxEntry e.absVal _ (idx (k.succAbove r₀)) p q)
      have hdet_le := det_le_pow_of_entries_le_fintype (v := e.absVal) e.nonarch hT_nn hent_le
      rw [Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_map_eq, det_map_eq] at hdet_le
      have hrearr : H.det * e.emb (Uk k).det * (e.emb (Vk k).det * G.det) = (H.det * G.det) * e.emb (ck k) := by
        dsimp only [ck]; rw [map_mul]; ring
      rw [hrearr, map_mul, e.extends_v] at hdet_le
      have hHG_pos : 0 < e.absVal (H.det * G.det) := e.absVal.pos (mul_ne_zero hH.ne_zero hG.ne_zero)
      have hck_pos : 0 < w (ck k) := FinitePlace.pos_iff.mpr (hck_ne k)
      have hpow_le : (e.absVal (H.det * G.det) * w (ck k)) ^ ((1 : ℝ) / (D : ℝ)) ≤ T := by
        have h1 : ((e.absVal (H.det * G.det) * w (ck k)) ^ ((1 : ℝ) / (D : ℝ))) ^ D =
            e.absVal (H.det * G.det) * w (ck k) := by
          rw [← Real.rpow_natCast _ D, ← Real.rpow_mul (mul_pos hHG_pos hck_pos).le,
            one_div_mul_cancel hD_pos.ne', Real.rpow_one]
        exact le_of_pow_le_pow_left₀ (by omega : D ≠ 0) hT_nn (h1.trans_le hdet_le)
      rw [Real.mul_rpow hHG_pos.le hck_pos.le] at hpow_le
      unfold finObj
      have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hHG_pos.le (-(1 : ℝ) / (D : ℝ)))
      have hcancel : e.absVal (H.det * G.det) ^ ((1 : ℝ) / (D : ℝ)) *
          e.absVal (H.det * G.det) ^ (-(1 : ℝ) / (D : ℝ)) = 1 := by
        rw [← Real.rpow_add hHG_pos]; ring_nf; exact Real.rpow_zero _
      calc w (ck k) ^ ((1 : ℝ) / (D : ℝ))
          = 1 * w (ck k) ^ ((1 : ℝ) / (D : ℝ)) := (one_mul _).symm
        _ = (e.absVal (H.det * G.det) ^ ((1 : ℝ) / (D : ℝ)) * w (ck k) ^ ((1 : ℝ) / (D : ℝ))) *
              e.absVal (H.det * G.det) ^ (-(1 : ℝ) / (D : ℝ)) := by rw [mul_right_comm, hcancel]
        _ ≤ _ := hmul
    have hprod_le : ∏ k : Fin (D + 1), (w (ck k)) ^ ((1 : ℝ) / (D : ℝ)) ≤ (qFin w M) ^ (D + 1) := by
      calc ∏ k : Fin (D + 1), (w (ck k)) ^ ((1 : ℝ) / (D : ℝ))
          ≤ ∏ _ : Fin (D + 1), qFin w M :=
              Finset.prod_le_prod₀ (fun k _ => Real.rpow_nonneg (FinitePlace.pos_iff.mpr (hck_ne k)).le _)
                (fun k _ => hck_lb k)
        _ = (qFin w M) ^ (D + 1) := by simp
    have hprod_rpow : ∀ (s : Finset (Fin (D + 1))) (f : Fin (D + 1) → ℝ) (p : ℝ),
        (∀ k ∈ s, 0 ≤ f k) → (∏ k ∈ s, f k) ^ p = ∏ k ∈ s, (f k) ^ p := by
      intro s f p hf
      induction s using Finset.cons_induction with
      | empty => simp [Real.one_rpow]
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, Real.mul_rpow (hf a (Finset.mem_cons_self a s))
          (Finset.prod_nonneg fun k hk => hf k (Finset.mem_cons_of_mem hk)),
          ih fun k hk => hf k (Finset.mem_cons_of_mem hk)]
    rw [← hprod_rpow Finset.univ (fun k => w (ck k)) _ (fun k _ => (FinitePlace.pos_iff.mpr (hck_ne k)).le),
      ← map_prod] at hprod_le
    have hC_pos : 0 < w Cprod := FinitePlace.pos_iff.mpr hC_ne
    have hq_pos : 0 < qFin w M := qFin_pos (by omega) hstrict.1 w
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg hC_pos.le _) hprod_le (by positivity : (0 : ℝ) ≤ 1 / ((D + 1 : ℕ) : ℝ))
    rw [← Real.rpow_mul hC_pos.le, ← Real.rpow_natCast (qFin w M) (D + 1), ← Real.rpow_mul hq_pos.le,
      mul_one_div_cancel hD1_pos.ne', Real.rpow_one] at hr
    have hexp : (1 : ℝ) / (D : ℝ) * (1 / ((D + 1 : ℕ) : ℝ)) = 1 / ((D : ℝ) * ((D + 1 : ℕ) : ℝ)) := by ring
    rwa [hexp] at hr
  -- Step 4: Infinite-place lower bound via `cauchy_binet_succ` + Cauchy–Schwarz + `posDef_det_re_le_trace_div_pow` + AM–GM!
  have harch_lb : ∀ v : InfinitePlace K,
      ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * ((D : ℝ) / ((D + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) *
        (v Cprod) ^ ((1 : ℝ) / ((D : ℝ) * ((D + 1 : ℕ) : ℝ))) ≤ qArch v M := by
    intro v
    refine (le_qArch_iff v M _).mpr fun H G hH hG => ?_
    let u' : Fin (D + 1) → Fin D → ℂ := fun j => H *ᵥ (fun p => v.embedding (u j p))
    let v' : Fin (D + 1) → Fin D → ℂ := fun j => Gᵀ *ᵥ (fun q => v.embedding (rowv j q))
    have hHNG : ∀ j : Fin (D + 1), ∀ p q : Fin D,
        (H * (N j).map v.embedding * G) p q = u' j p * v' j q := fun j p q => by
      simp only [Matrix.mul_apply, Matrix.map_apply, huv, map_mul, u', v', Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      calc ∑ x : Fin D, (∑ y : Fin D, H p y * (v.embedding (u j y) * v.embedding (rowv j x))) * G x q
          = ∑ x : Fin D, (∑ y : Fin D, H p y * v.embedding (u j y)) * (G x q * v.embedding (rowv j x)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => by ring
        _ = (∑ y : Fin D, H p y * v.embedding (u j y)) * ∑ x : Fin D, G x q * v.embedding (rowv j x) := by
              rw [← Finset.mul_sum]
    have hun_pos : ∀ j : Fin (D + 1), 0 < Real.sqrt (∑ p : Fin D, ‖u' j p‖ ^ 2) := by
      intro j
      apply Real.sqrt_pos.mpr
      by_contra hle; push Not at hle
      have h0 : ∀ p, u' j p = 0 := fun p => by
        have hsum0 : ∑ p' : Fin D, ‖u' j p'‖ ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 p (Finset.mem_univ p)))
      -- Pick `k ≠ j`, then `u' j` is a column of `H * (Uk k)_v`, contradicting invertibility!
      let k : Fin (D + 1) := ⟨(j.1 + 1) % (D + 1), Nat.mod_lt _ (by omega)⟩
      have hjk : j ≠ k := by
        intro h; have hv := congrArg Fin.val h; dsimp only [k] at hv
        by_cases hlt : j.1 + 1 < D + 1
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have hj : j.1 = D := by omega
          rw [hj, Nat.mod_self] at hv; omega
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hjk
      have hcol0 : (H * (Uk k).map v.embedding) *ᵥ (Pi.single r (1 : ℂ) : Fin D → ℂ) = 0 := by
        ext p
        have hcol : ((H * (Uk k).map v.embedding) *ᵥ (Pi.single r (1 : ℂ) : Fin D → ℂ)) p =
            (H * (Uk k).map v.embedding) p r := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hcol]
        have heq : (H * (Uk k).map v.embedding) p r = u' j p := by
          rw [Matrix.mul_apply]
          simp only [Matrix.map_apply]
          dsimp only [Uk, u', Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun x _ => by rw [hr]
        rw [heq, h0 p]; rfl
      have hdet_ne : (H * (Uk k).map v.embedding).det ≠ 0 := by
        rw [Matrix.det_mul, det_map_eq]
        exact mul_ne_zero hH.ne_zero ((map_ne_zero_iff v.embedding v.embedding.injective).mpr (hUk_det k))
      have h1 : (Pi.single r (1 : ℂ) : Fin D → ℂ) = 0 := by
        calc (Pi.single r (1 : ℂ) : Fin D → ℂ) =
              ((H * (Uk k).map v.embedding)⁻¹ * (H * (Uk k).map v.embedding)) *ᵥ (Pi.single r (1 : ℂ) : Fin D → ℂ) := by
              rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.one_mulVec]
          _ = (H * (Uk k).map v.embedding)⁻¹ *ᵥ ((H * (Uk k).map v.embedding) *ᵥ (Pi.single r (1 : ℂ) : Fin D → ℂ)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hcol0, Matrix.mulVec_zero]
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h1 r)
    have hvn_pos : ∀ j : Fin (D + 1), 0 < Real.sqrt (∑ q : Fin D, ‖v' j q‖ ^ 2) := by
      intro j
      apply Real.sqrt_pos.mpr
      by_contra hle; push Not at hle
      have h0 : ∀ q, v' j q = 0 := fun q => by
        have hsum0 : ∑ q' : Fin D, ‖v' j q'‖ ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 q (Finset.mem_univ q)))
      let k : Fin (D + 1) := ⟨(j.1 + 1) % (D + 1), Nat.mod_lt _ (by omega)⟩
      have hjk : j ≠ k := by
        intro h; have hv := congrArg Fin.val h; dsimp only [k] at hv
        by_cases hlt : j.1 + 1 < D + 1
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have hj : j.1 = D := by omega
          rw [hj, Nat.mod_self] at hv; omega
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hjk
      have hcol0 : ((Vk k).map v.embedding * G)ᵀ *ᵥ (Pi.single r (1 : ℂ) : Fin D → ℂ) = 0 := by
        ext q
        have hcol : (((Vk k).map v.embedding * G)ᵀ *ᵥ (Pi.single r (1 : ℂ) : Fin D → ℂ)) q =
            ((Vk k).map v.embedding * G) r q := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.transpose_apply]
        rw [hcol]
        have heq : ((Vk k).map v.embedding * G) r q = v' j q := by
          rw [Matrix.mul_apply]
          simp only [Matrix.map_apply]
          dsimp only [Vk, v', Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          exact Finset.sum_congr rfl fun x _ => by rw [hr, mul_comm]
        rw [heq, h0 q]; rfl
      have hdet_ne : ((Vk k).map v.embedding * G)ᵀ.det ≠ 0 := by
        rw [Matrix.det_transpose, Matrix.det_mul, det_map_eq]
        exact mul_ne_zero ((map_ne_zero_iff v.embedding v.embedding.injective).mpr (hVk_det k)) hG.ne_zero
      have h1 : (Pi.single r (1 : ℂ) : Fin D → ℂ) = 0 := by
        calc (Pi.single r (1 : ℂ) : Fin D → ℂ) =
              (((Vk k).map v.embedding * G)ᵀ⁻¹ * ((Vk k).map v.embedding * G)ᵀ) *ᵥ (Pi.single r (1 : ℂ) : Fin D → ℂ) := by
              rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne), Matrix.one_mulVec]
          _ = ((Vk k).map v.embedding * G)ᵀ⁻¹ *ᵥ (((Vk k).map v.embedding * G)ᵀ *ᵥ (Pi.single r (1 : ℂ) : Fin D → ℂ)) :=
              (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hcol0, Matrix.mulVec_zero]
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h1 r)
    -- Balance `a_j, b_j` with `‖a_j‖^2 = ‖b_j‖^2 = t_j = √(frobNormSq (H * (N j)_v * G))`!
    let un : Fin (D + 1) → ℝ := fun j => Real.sqrt (∑ p : Fin D, ‖u' j p‖ ^ 2)
    let vn : Fin (D + 1) → ℝ := fun j => Real.sqrt (∑ q : Fin D, ‖v' j q‖ ^ 2)
    let t : Fin (D + 1) → ℝ := fun j => un j * vn j
    have ht_pos : ∀ j, 0 < t j := fun j => mul_pos (hun_pos j) (hvn_pos j)
    have ht_sq : ∀ j, t j ^ 2 = frobNormSq (H * (N j).map v.embedding * G) := fun j => by
      dsimp only [t, un, vn, frobNormSq]
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hHNG j p q, norm_mul, mul_pow]
    let A : Matrix (Fin D) (Fin (D + 1)) ℂ := fun p j => ((Real.sqrt (vn j / un j) : ℝ) : ℂ) * u' j p
    let B : Matrix (Fin D) (Fin (D + 1)) ℂ := fun q j => ((Real.sqrt (un j / vn j) : ℝ) : ℂ) * v' j q
    have hdet_prod_k : ∀ k : Fin (D + 1),
        ‖(A.submatrix id k.succAbove).det‖ * ‖(B.submatrix id k.succAbove).det‖ =
          ‖H.det * G.det‖ * v (ck k) := by
      intro k
      let scA : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal fun r => ((Real.sqrt (vn (k.succAbove r) / un (k.succAbove r)) : ℝ) : ℂ)
      let scB : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal fun r => ((Real.sqrt (un (k.succAbove r) / vn (k.succAbove r)) : ℝ) : ℂ)
      have hA_sub : A.submatrix id k.succAbove = (H * (Uk k).map v.embedding) * scA := by
        ext p r
        dsimp only [scA]
        rw [Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.mul_apply]
        simp only [Matrix.map_apply, id_eq]
        dsimp only [A, Uk, u', Matrix.mulVec, dotProduct]
        rw [mul_comm]
      have hB_sub : B.submatrix id k.succAbove = ((Vk k).map v.embedding * G)ᵀ * scB := by
        ext q r
        dsimp only [scB]
        rw [Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.mul_apply]
        simp only [Matrix.map_apply, id_eq]
        dsimp only [B, Vk, v', Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [mul_comm]
        exact congrArg (fun s => s * ((Real.sqrt (un (k.succAbove r) / vn (k.succAbove r)) : ℝ) : ℂ))
          (Finset.sum_congr rfl fun x _ => mul_comm _ _)
      have hsc_det : scA.det * scB.det = 1 := by
        rw [Matrix.det_diagonal, Matrix.det_diagonal, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun r _ => ?_
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg (hvn_pos (k.succAbove r)).le (hun_pos (k.succAbove r)).le)]
        have h1 : vn (k.succAbove r) / un (k.succAbove r) * (un (k.succAbove r) / vn (k.succAbove r)) = 1 := by
          rw [div_mul_div_comm, mul_comm (vn (k.succAbove r)),
            div_self (mul_ne_zero (hun_pos (k.succAbove r)).ne' (hvn_pos (k.succAbove r)).ne')]
        rw [h1, Real.sqrt_one, Complex.ofReal_one]
      rw [hA_sub, hB_sub, ← norm_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_transpose, Matrix.det_mul, det_map_eq, det_map_eq]
      have hrearr : H.det * v.embedding (Uk k).det * scA.det * (v.embedding (Vk k).det * G.det * scB.det) =
          (H.det * G.det) * v.embedding (ck k) * (scA.det * scB.det) := by
        dsimp only [ck]; rw [map_mul]; ring
      rw [hrearr, hsc_det, mul_one, norm_mul, InfinitePlace.norm_embedding_eq]
    -- `A * Aᴴ` and `B * Bᴴ` are `PosDef` with traces equal to `∑ j, t j`!
    have hAA_pd : (A * Aᴴ).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_mul_conjTranspose_self A, fun x hx => ?_⟩
      have hAx : Aᴴ *ᵥ x ≠ 0 := fun h0 => hx (by
        let A0 := A.submatrix id (0 : Fin (D + 1)).succAbove
        have hA0_ne : A0.det ≠ 0 := by
          have h1 := hdet_prod_k 0
          intro hdet0; rw [hdet0, norm_zero, zero_mul] at h1
          have hpos : 0 < ‖H.det * G.det‖ * v (ck 0) :=
            mul_pos (norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)) (infPlace_pos_of_ne_zero v (hck_ne 0))
          linarith
        have hA0x : A0ᴴ *ᵥ x = 0 := by ext r; exact congrFun h0 ((0 : Fin (D + 1)).succAbove r)
        have hu : IsUnit A0ᴴ.det := by
          rw [Matrix.det_conjTranspose, isUnit_iff_ne_zero]
          exact (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hA0_ne
        calc x = (A0ᴴ⁻¹ * A0ᴴ) *ᵥ x := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
          _ = A0ᴴ⁻¹ *ᵥ (A0ᴴ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hA0x, Matrix.mulVec_zero])
      rw [dotProduct_mul_conjTranspose_self, dotProduct_star_self_eq_sum_sq]
      norm_cast
      obtain ⟨j, hj⟩ : ∃ j, (Aᴴ *ᵥ x) j ≠ 0 := by by_contra h; push Not at h; exact hAx (funext h)
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_pos (norm_pos_iff.mpr hj)⟩
    have hBB_pd : (B * Bᴴ).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_mul_conjTranspose_self B, fun x hx => ?_⟩
      have hBx : Bᴴ *ᵥ x ≠ 0 := fun h0 => hx (by
        let B0 := B.submatrix id (0 : Fin (D + 1)).succAbove
        have hB0_ne : B0.det ≠ 0 := by
          have h1 := hdet_prod_k 0
          intro hdet0; rw [hdet0, norm_zero, mul_zero] at h1
          have hpos : 0 < ‖H.det * G.det‖ * v (ck 0) :=
            mul_pos (norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)) (infPlace_pos_of_ne_zero v (hck_ne 0))
          linarith
        have hB0x : B0ᴴ *ᵥ x = 0 := by ext r; exact congrFun h0 ((0 : Fin (D + 1)).succAbove r)
        have hu : IsUnit B0ᴴ.det := by
          rw [Matrix.det_conjTranspose, isUnit_iff_ne_zero]
          exact (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hB0_ne
        calc x = (B0ᴴ⁻¹ * B0ᴴ) *ᵥ x := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
          _ = B0ᴴ⁻¹ *ᵥ (B0ᴴ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hB0x, Matrix.mulVec_zero])
      rw [dotProduct_mul_conjTranspose_self, dotProduct_star_self_eq_sum_sq]
      norm_cast
      obtain ⟨j, hj⟩ : ∃ j, (Bᴴ *ᵥ x) j ≠ 0 := by by_contra h; push Not at h; exact hBx (funext h)
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ j, sq_pos_of_pos (norm_pos_iff.mpr hj)⟩
    have htrA : (A * Aᴴ).trace.re = ∑ j : Fin (D + 1), t j := by
      rw [← frobNormSq_eq_trace_mul_conjTranspose_re, frobNormSq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : ∀ p : Fin D, ‖A p j‖ ^ 2 = (vn j / un j) * ‖u' j p‖ ^ 2 := fun p => by
        dsimp only [A]
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (div_nonneg (hvn_pos j).le (hun_pos j).le)]
      simp_rw [hterm, ← Finset.mul_sum]
      have hsq : ∑ p : Fin D, ‖u' j p‖ ^ 2 = un j ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      rw [hsq]; dsimp only [t]; field_simp [(hun_pos j).ne']
    have htrB : (B * Bᴴ).trace.re = ∑ j : Fin (D + 1), t j := by
      rw [← frobNormSq_eq_trace_mul_conjTranspose_re, frobNormSq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : ∀ q : Fin D, ‖B q j‖ ^ 2 = (un j / vn j) * ‖v' j q‖ ^ 2 := fun q => by
        dsimp only [B]
        rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (div_nonneg (hun_pos j).le (hvn_pos j).le)]
      simp_rw [hterm, ← Finset.mul_sum]
      have hsq : ∑ q : Fin D, ‖v' j q‖ ^ 2 = vn j ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      rw [hsq]; dsimp only [t]; field_simp [(hvn_pos j).ne']
    -- Cauchy–Schwarz + `cauchy_binet_succ` + `posDef_det_re_le_trace_div_pow`:
    -- `∑ k, ‖H.det * G.det‖ * v (ck k) ≤ ((∑ j, t j) / D) ^ D`!
    have hsum_ck_le : ∑ k : Fin (D + 1), ‖H.det * G.det‖ * v (ck k) ≤ ((∑ j : Fin (D + 1), t j) / (D : ℝ)) ^ D := by
      have hcs : (∑ k : Fin (D + 1), ‖(A.submatrix id k.succAbove).det‖ * ‖(B.submatrix id k.succAbove).det‖) ^ 2 ≤
          (∑ k : Fin (D + 1), ‖(A.submatrix id k.succAbove).det‖ ^ 2) *
          (∑ k : Fin (D + 1), ‖(B.submatrix id k.succAbove).det‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      rw [← cauchy_binet_succ A, ← cauchy_binet_succ B] at hcs
      have hdA := posDef_det_re_le_trace_div_pow (by omega) hAA_pd
      have hdB := posDef_det_re_le_trace_div_pow (by omega) hBB_pd
      rw [htrA] at hdA; rw [htrB] at hdB
      have hnnA : 0 ≤ (A * Aᴴ).det.re := by rw [cauchy_binet_succ]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnnB : 0 ≤ (B * Bᴴ).det.re := by rw [cauchy_binet_succ]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq_le : (∑ k : Fin (D + 1), ‖H.det * G.det‖ * v (ck k)) ^ 2 ≤ (((∑ j : Fin (D + 1), t j) / (D : ℝ)) ^ D) ^ 2 := by
        simp_rw [← hdet_prod_k]
        calc (∑ k : Fin (D + 1), ‖(A.submatrix id k.succAbove).det‖ * ‖(B.submatrix id k.succAbove).det‖) ^ 2
            ≤ (A * Aᴴ).det.re * (B * Bᴴ).det.re := hcs
          _ ≤ ((∑ j : Fin (D + 1), t j) / (D : ℝ)) ^ D * ((∑ j : Fin (D + 1), t j) / (D : ℝ)) ^ D :=
                mul_le_mul hdA hdB hnnB (pow_nonneg (div_nonneg (Finset.sum_nonneg fun j _ => (ht_pos j).le) hD_pos.le) D)
          _ = (((∑ j : Fin (D + 1), t j) / (D : ℝ)) ^ D) ^ 2 := (sq _).symm
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
        (pow_nonneg (div_nonneg (Finset.sum_nonneg fun j _ => (ht_pos j).le) hD_pos.le) D) hsq_le
    -- AM–GM over the `D + 1` terms `‖H.det * G.det‖ * v (ck k)` AND Cauchy–Schwarz `∑ t j ≤ √((D+1) ∑ t j^2)`!
    have hHG_pos : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
    have hC_pos : 0 < v Cprod := infPlace_pos_of_ne_zero v hC_ne
    have hsum_t_pos : 0 < ∑ j : Fin (D + 1), t j := Finset.sum_pos (fun j _ => ht_pos j) ⟨0, Finset.mem_univ 0⟩
    have hterm_pos : ∀ k : Fin (D + 1), 0 < ‖H.det * G.det‖ * v (ck k) :=
      fun k => mul_pos hHG_pos (infPlace_pos_of_ne_zero v (hck_ne k))
    have hprod_le_sum : ((D + 1 : ℕ) : ℝ) * (‖H.det * G.det‖ * (v Cprod) ^ ((1 : ℝ) / ((D + 1 : ℕ) : ℝ))) ≤
        ((∑ j : Fin (D + 1), t j) / (D : ℝ)) ^ D := by
      set L := ∑ k : Fin (D + 1), ‖H.det * G.det‖ * v (ck k)
      have hL_pos : 0 < L := Finset.sum_pos (fun k _ => hterm_pos k) ⟨0, Finset.mem_univ 0⟩
      have ham := am_gm_log_sum Finset.univ ⟨0, Finset.mem_univ 0⟩
        (fun k => ‖H.det * G.det‖ * v (ck k)) (fun k _ => hterm_pos k) hL_pos le_rfl
      rw [Finset.card_univ, Fintype.card_fin] at ham
      have hlog_prod : ∑ k : Fin (D + 1), Real.log (‖H.det * G.det‖ * v (ck k)) =
          ((D + 1 : ℕ) : ℝ) * Real.log ‖H.det * G.det‖ + Real.log (v Cprod) := by
        rw [← Real.log_prod fun k _ => (hterm_pos k).ne', Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ← map_prod,
          Real.log_mul (pow_pos hHG_pos _).ne' hC_pos.ne', Real.log_pow]
      rw [hlog_prod, Real.log_div hD1_pos.ne' hL_pos.ne'] at ham
      have hlog_le : Real.log (((D + 1 : ℕ) : ℝ) * (‖H.det * G.det‖ * (v Cprod) ^ ((1 : ℝ) / ((D + 1 : ℕ) : ℝ)))) ≤ Real.log L := by
        rw [Real.log_mul hD1_pos.ne' (mul_pos hHG_pos (Real.rpow_pos_of_pos hC_pos _)).ne',
          Real.log_mul hHG_pos.ne' (Real.rpow_pos_of_pos hC_pos _).ne', Real.log_rpow hC_pos]
        have h1 : (((D + 1 : ℕ) : ℝ) / 2) * (Real.log ((D + 1 : ℕ) : ℝ) - Real.log L) ≤
            -(1 / 2) * (((D + 1 : ℕ) : ℝ) * Real.log ‖H.det * G.det‖ + Real.log (v Cprod)) := ham
        have h2 : Real.log ((D + 1 : ℕ) : ℝ) - Real.log L ≤
            -(Real.log ‖H.det * G.det‖ + (1 / ((D + 1 : ℕ) : ℝ)) * Real.log (v Cprod)) := by
          have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / ((D + 1 : ℕ) : ℝ))
          have hA : 2 / ((D + 1 : ℕ) : ℝ) * ((((D + 1 : ℕ) : ℝ) / 2) * (Real.log ((D + 1 : ℕ) : ℝ) - Real.log L)) =
              Real.log ((D + 1 : ℕ) : ℝ) - Real.log L := by field_simp [hD1_pos.ne']
          have hB : 2 / ((D + 1 : ℕ) : ℝ) * (-(1 / 2) * (((D + 1 : ℕ) : ℝ) * Real.log ‖H.det * G.det‖ + Real.log (v Cprod))) =
              -(Real.log ‖H.det * G.det‖ + (1 / ((D + 1 : ℕ) : ℝ)) * Real.log (v Cprod)) := by field_simp [hD1_pos.ne']
          linarith
        linarith
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log (mul_pos hD1_pos (mul_pos hHG_pos (Real.rpow_pos_of_pos hC_pos _))),
        Real.exp_log hL_pos] at hexp
      exact hexp.trans hsum_ck_le
    -- Bound `(∑ j, t j) ^ 2 ≤ (D + 1) * ∑ i : ι, frobNormSq (H * (M i)_v * G)`!
    have hcs_t : (∑ j : Fin (D + 1), t j) ^ 2 ≤
        ((D + 1 : ℕ) : ℝ) * ∑ i : ι, frobNormSq (H * (M i).map v.embedding * G) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (D + 1))) (fun _ => (1 : ℝ)) t
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hD1_pos.le)
      simp_rw [ht_sq]
      calc ∑ j : Fin (D + 1), frobNormSq (H * (M (idx j)).map v.embedding * G)
          = ∑ i ∈ S, frobNormSq (H * (M i).map v.embedding * G) := by
              rw [← Finset.sum_coe_sort S (fun i => frobNormSq (H * (M i).map v.embedding * G))]
              exact eS.sum_comp (fun i : S => frobNormSq (H * (M i.1).map v.embedding * G))
        _ ≤ ∑ i : ι, frobNormSq (H * (M i).map v.embedding * G) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => frobNormSq_nonneg _
    set H0 := (∑ i : ι, frobNormSq (H * (M i).map v.embedding * G)) / (D : ℝ)
    have hH0_pos : 0 < H0 := by
      have h1 : 0 < ((D + 1 : ℕ) : ℝ) * ∑ i : ι, frobNormSq (H * (M i).map v.embedding * G) :=
        lt_of_lt_of_le (sq_pos_of_pos hsum_t_pos) hcs_t
      have hsum_pos : 0 < ∑ i : ι, frobNormSq (H * (M i).map v.embedding * G) := by nlinarith
      exact div_pos hsum_pos hD_pos
    have hdiv_t : (∑ j : Fin (D + 1), t j) / (D : ℝ) ≤ Real.sqrt (((D + 1 : ℕ) : ℝ) / (D : ℝ) * H0) := by
      have hsq : ((∑ j : Fin (D + 1), t j) / (D : ℝ)) ^ 2 ≤ ((D + 1 : ℕ) : ℝ) / (D : ℝ) * H0 := by
        dsimp only [H0]; rw [div_pow, div_mul_div_comm, ← sq]
        exact div_le_div_of_nonneg_right hcs_t (sq_nonneg (D : ℝ))
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Real.sqrt_nonneg _)
        (hsq.trans_eq (Real.sq_sqrt (by positivity)).symm)
    have hchain := hprod_le_sum.trans (pow_le_pow_left₀ (div_nonneg hsum_t_pos.le hD_pos.le) hdiv_t D)
    -- Take `D`-th roots and divide by `‖H.det * G.det‖^(1/D)`!
    have hroot := Real.rpow_le_rpow (by positivity) hchain (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (D : ℝ))
    rw [← Real.rpow_natCast (Real.sqrt _) D, ← Real.rpow_mul (Real.sqrt_nonneg _),
      mul_one_div_cancel hD_pos.ne', Real.rpow_one, Real.sqrt_mul (div_nonneg hD1_pos.le hD_pos.le),
      Real.mul_rpow hD1_pos.le (by positivity), Real.mul_rpow hHG_pos.le (Real.rpow_nonneg hC_pos.le _),
      ← Real.rpow_mul hC_pos.le] at hroot
    have hexpC : (1 : ℝ) / ((D + 1 : ℕ) : ℝ) * (1 / (D : ℝ)) = 1 / ((D : ℝ) * ((D + 1 : ℕ) : ℝ)) := by ring
    rw [hexpC] at hroot
    -- Divide by `√((D+1)/D)` and multiply by `‖H.det * G.det‖^(-1/D)`!
    have hrt_pos : 0 < Real.sqrt (((D + 1 : ℕ) : ℝ) / (D : ℝ)) := Real.sqrt_pos.mpr (div_pos hD1_pos hD_pos)
    have hrt_inv : (Real.sqrt (((D + 1 : ℕ) : ℝ) / (D : ℝ)))⁻¹ = ((D : ℝ) / ((D + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_inv, inv_div, Real.sqrt_eq_rpow]
    unfold archObj
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hroot (inv_nonneg.mpr hrt_pos.le))
      (Real.rpow_nonneg hHG_pos.le (-(1 : ℝ) / (D : ℝ)))
    have hRHS_simp : (Real.sqrt (((D + 1 : ℕ) : ℝ) / (D : ℝ)))⁻¹ *
        (Real.sqrt (((D + 1 : ℕ) : ℝ) / (D : ℝ)) * Real.sqrt H0) *
        ‖H.det * G.det‖ ^ (-(1 : ℝ) / (D : ℝ)) =
        Real.sqrt H0 * ‖H.det * G.det‖ ^ (-(1 : ℝ) / (D : ℝ)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hrt_pos.ne', one_mul]
    have hcancel : ‖H.det * G.det‖ ^ ((1 : ℝ) / (D : ℝ)) *
        ‖H.det * G.det‖ ^ (-(1 : ℝ) / (D : ℝ)) = 1 := by
      rw [← Real.rpow_add hHG_pos]; ring_nf; exact Real.rpow_zero _
    have hLHS_simp : (Real.sqrt (((D + 1 : ℕ) : ℝ) / (D : ℝ)))⁻¹ *
        (((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * (‖H.det * G.det‖ ^ ((1 : ℝ) / (D : ℝ)) *
          v Cprod ^ ((1 : ℝ) / ((D : ℝ) * ((D + 1 : ℕ) : ℝ))))) *
        ‖H.det * G.det‖ ^ (-(1 : ℝ) / (D : ℝ)) =
        ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * ((D : ℝ) / ((D + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) *
          v Cprod ^ ((1 : ℝ) / ((D : ℝ) * ((D + 1 : ℕ) : ℝ))) := by
      rw [hrt_inv]
      calc ((D : ℝ) / ((D + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) *
            (((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * (‖H.det * G.det‖ ^ ((1 : ℝ) / (D : ℝ)) *
              v Cprod ^ ((1 : ℝ) / ((D : ℝ) * ((D + 1 : ℕ) : ℝ))))) *
            ‖H.det * G.det‖ ^ (-(1 : ℝ) / (D : ℝ))
          = ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * ((D : ℝ) / ((D + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) *
              v Cprod ^ ((1 : ℝ) / ((D : ℝ) * ((D + 1 : ℕ) : ℝ))) *
              (‖H.det * G.det‖ ^ ((1 : ℝ) / (D : ℝ)) * ‖H.det * G.det‖ ^ (-(1 : ℝ) / (D : ℝ))) := by ring
        _ = _ := by rw [hcancel, mul_one]
    rw [hLHS_simp, hRHS_simp] at hmul
    exact hmul
  -- Step 5: Combine all infinite and finite places via `log_product_formula hC_ne`!
  have harch_sum : gMin D / (D : ℝ) +
      (1 / ((D : ℝ) * ((D + 1 : ℕ) : ℝ))) * ∑ v : InfinitePlace K, infWeight v * Real.log (v Cprod) ≤
      ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M) := by
    have hconst : Real.log (((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * ((D : ℝ) / ((D + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2)) =
        gMin D / (D : ℝ) := by
      unfold gMin
      rw [Real.log_mul (Real.rpow_pos_of_pos hD1_pos _).ne' (Real.rpow_pos_of_pos (div_pos hD_pos hD1_pos) _).ne',
        Real.log_rpow hD1_pos, Real.log_rpow (div_pos hD_pos hD1_pos), Real.log_div hD_pos.ne' hD1_pos.ne']
      have h1D : 1 + 1 / (D : ℝ) = ((D + 1 : ℕ) : ℝ) / (D : ℝ) := by push_cast; field_simp [hD_pos.ne']
      rw [h1D, Real.log_div hD1_pos.ne' hD_pos.ne']
      field_simp [hD_pos.ne']; ring
    have hterm : ∀ v : InfinitePlace K,
        infWeight v * (gMin D / (D : ℝ)) +
          infWeight v * ((1 / ((D : ℝ) * ((D + 1 : ℕ) : ℝ))) * Real.log (v Cprod)) ≤
        infWeight v * Real.log (qArch v M) := fun v => by
      have hpos : 0 < ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * ((D : ℝ) / ((D + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) *
          (v Cprod) ^ ((1 : ℝ) / ((D : ℝ) * ((D + 1 : ℕ) : ℝ))) :=
        mul_pos (mul_pos (Real.rpow_pos_of_pos hD1_pos _) (Real.rpow_pos_of_pos (div_pos hD_pos hD1_pos) _))
          (Real.rpow_pos_of_pos (infPlace_pos_of_ne_zero v hC_ne) _)
      have hlog := Real.log_le_log hpos (harch_lb v)
      rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos hD1_pos _) (Real.rpow_pos_of_pos (div_pos hD_pos hD1_pos) _)).ne'
        (Real.rpow_pos_of_pos (infPlace_pos_of_ne_zero v hC_ne) _).ne', hconst,
        Real.log_rpow (infPlace_pos_of_ne_zero v hC_ne)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (infWeight_nonneg v)
      linarith
    have htot := Finset.sum_le_sum (s := (Finset.univ : Finset (InfinitePlace K))) fun v _ => hterm v
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_infWeight_eq_one, one_mul] at htot
    rw [Finset.mul_sum]
    have hpull : ∑ v : InfinitePlace K, infWeight v * ((1 / ((D : ℝ) * ((D + 1 : ℕ) : ℝ))) * Real.log (v Cprod)) =
        ∑ v : InfinitePlace K, (1 / ((D : ℝ) * ((D + 1 : ℕ) : ℝ))) * (infWeight v * Real.log (v Cprod)) :=
      Finset.sum_congr rfl fun v _ => by ring
    linarith
  have hfin_supp : (Function.support fun w : FinitePlace K => finWeight K * Real.log (w Cprod)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hC_ne).subset fun w hw => ?_
    rw [Function.mem_support] at hw
    exact fun h1 => hw (by dsimp only at h1; rw [h1, Real.log_one, mul_zero])
  have hsum_c : Summable (fun w : FinitePlace K =>
      (1 / ((D : ℝ) * ((D + 1 : ℕ) : ℝ))) * (finWeight K * Real.log (w Cprod))) := by
    refine (summable_of_ne_finset_zero (s := hfin_supp.toFinset) fun w hw => ?_).mul_left _
    by_contra hne; exact hw (hfin_supp.mem_toFinset.mpr hne)
  have hfin_sum : (1 / ((D : ℝ) * ((D + 1 : ℕ) : ℝ))) * ∑ᶠ w : FinitePlace K, finWeight K * Real.log (w Cprod) ≤
      ∑' w : FinitePlace K, finWeight K * Real.log (qFin w M) := by
    have hle := hsum_c.tsum_le_tsum (fun w => by
      have hpos : 0 < w Cprod := FinitePlace.pos_iff.mpr hC_ne
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hpos _) (hfin_lb w)
      rw [Real.log_rpow hpos] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (finWeight_nonneg K)
      linarith) (summable_finWeight_log_qFin (by omega) hstrict.1)
    rwa [tsum_mul_left, tsum_eq_finsum hfin_supp] at hle
  have hpf := log_product_formula hC_ne
  have hcancel_pf : (1 / ((D : ℝ) * ((D + 1 : ℕ) : ℝ))) * ∑ v : InfinitePlace K, infWeight v * Real.log (v Cprod) +
      (1 / ((D : ℝ) * ((D + 1 : ℕ) : ℝ))) * ∑ᶠ w : FinitePlace K, finWeight K * Real.log (w Cprod) = 0 := by
    rw [← mul_add, hpf, mul_zero]
  unfold DB
  have hsum_ge : gMin D / (D : ℝ) ≤ (∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
      ∑' w : FinitePlace K, finWeight K * Real.log (qFin w M) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_ge hD_pos.le
  rwa [mul_div_cancel₀ _ hD_pos.ne'] at hmul

end RankSumDAddOne

/-!
## Section 4: Free-Lift Deficit Bounds (Theorem E)

We formalize:
1. `tangent_at_one_log_ineq`: for all `y > -1`,
   `(1 - log 2) y^2 + (2 log 2 - 3/2) y^2 (y - 1) ≤ y - log(1 + y)`.
2. `free_lift_moment_bounds` & `free_lift_universal_gap_discrete`: for every balanced complex tuple
   `B : Fin m → M_D(ℂ)` (`D ≥ 2`) with identically singular commuting pencil, the centered free
   moments `Q = D - ∑ Tr(A_i^2)` and `M₃ = ∑_{i,j,k distinct} Tr(A_i A_j A_k)` satisfy
   `Q ≥ D / (D - 1)` and `M₃ ≤ Q`, yielding the universal positive gap
   `(1 - log 2) * D / (D - 1)` for every spectral distribution matching these moments.
3. `large_skew_block_deficit_ge`: the closed-form deficit `δ_N = log N - 2 (N - 1) log (1 - 1/N)`
   satisfies `δ_N ≥ 3 log 2` for all `N ≥ 2` (with equality at `N = 2`), ruling out the candidate
   large-skew-block shrinking sequence.
4. `skew_pos_eigval_even_card` & `odd_skew_projection_majorization_entropy`: every positive
   eigenvalue of `B Bᴴ` for skew `B` has even multiplicity, and every rank-2 projection resolution
   of `I_{2k+1}` satisfies `2 ∑ (-(1 - p_j) log (1 - p_j)) ≥ 3 log 2`.
5. `dim3_balanced_singular_unitary_skew`: every balanced full singular `3 × 3` complex tuple is
   right-unitarily equivalent to a skew-symmetric tuple (reducing it to the sharp `3 log 2` bound).
-/

section FreeLiftDeficit

open scoped ComplexOrder

private lemma exists_spectral_decomp {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} (hH : S.IsHermitian) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (ev : Fin n → ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ S = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
  refine ⟨(hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ), hH.eigenvalues, ?_, ?_,
    spectral_theorem_eq hH⟩
  · exact Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  · exact Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2

private lemma re_dotProduct_star_self_gen {α : Type*} [Fintype α] (v : α → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : α, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, re_conj_mul_self]

/-- Elementary tangent inequality at `y = 1` for `f(y) = (y - log (1 + y)) / y^2`:
for every `y > -1`,
`(1 - Real.log 2) * y ^ 2 + (2 * Real.log 2 - 3 / 2) * y ^ 2 * (y - 1) ≤ y - Real.log (1 + y)`. -/
theorem tangent_at_one_log_ineq {y : ℝ} (hy : -1 < y) :
    (1 - Real.log 2) * y ^ 2 + (2 * Real.log 2 - 3 / 2) * y ^ 2 * (y - 1) ≤
      y - Real.log (1 + y) := by
  let c1 : ℝ := 1 - Real.log 2
  let c2 : ℝ := 2 * Real.log 2 - 3 / 2
  let g : ℝ → ℝ := fun x => (x - Real.log (1 + x)) - (c1 * x ^ 2 + c2 * x ^ 2 * (x - 1))
  let A : ℝ := 9 / 2 - 6 * Real.log 2
  let B : ℝ := 6 * Real.log 2 - 4
  have hlog_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  let y0 : ℝ := B / A
  have hy0_pos : 0 < y0 := div_pos hB_pos hA_pos
  have hy0_lt1 : y0 < 1 := by
    dsimp only [y0]; rw [div_lt_one hA_pos]; dsimp only [A, B]; linarith
  have hg_deriv : ∀ x : ℝ, -1 < x →
      HasDerivAt g (x * (x - 1) * (A * x - B) / (1 + x)) x := fun x hx => by
    have h1x : 1 + x ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun t : ℝ => t - Real.log (1 + t)) (1 - 1 / (1 + x)) x := by
      have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
        have hadd : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 x := by
          simpa using (hasDerivAt_id x).const_add (1 : ℝ)
        exact hadd.log h1x
      exact (hasDerivAt_id x).sub hlog
    have hd2 : HasDerivAt (fun t : ℝ => c1 * t ^ 2 + c2 * t ^ 2 * (t - 1))
        (3 * c2 * x ^ 2 + 2 * (c1 - c2) * x) x := by
      have hrew : (fun t : ℝ => c1 * t ^ 2 + c2 * t ^ 2 * (t - 1)) =
          (fun t : ℝ => c2 * t ^ 3 + (c1 - c2) * t ^ 2) := funext fun t => by ring
      rw [hrew]
      have h3 : HasDerivAt (fun t : ℝ => c2 * t ^ 3) (c2 * (3 * x ^ 2)) x :=
        ((hasDerivAt_pow 3 x).const_mul c2)
      have h2 : HasDerivAt (fun t : ℝ => (c1 - c2) * t ^ 2) ((c1 - c2) * (2 * x)) x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul (c1 - c2))
      convert h3.add h2 using 1; ring
    convert hd1.sub hd2 using 1
    dsimp only [c1, c2, A, B]
    field_simp [h1x]
    ring
  have hg_cont : ContinuousOn g (Set.Ioi (-1)) := fun x hx =>
    (hg_deriv x hx).continuousAt.continuousWithinAt
  have hg0 : g 0 = 0 := by dsimp only [g]; simp
  have hg1 : g 1 = 0 := by dsimp only [g, c1, c2]; norm_num
  have hgoal : 0 ≤ g y := by
    by_cases h1 : y ≤ 0
    · -- Antitone on `Ioc (-1) 0`, so `g y ≥ g 0 = 0`!
      have hanti : AntitoneOn g (Set.Ioc (-1) 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ioc (-1) 0)
          (hg_cont.mono fun x hx => hx.1)
          (fun x hx => (hg_deriv x (by rw [interior_Ioc] at hx; exact hx.1)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Ioc] at hx
            rw [(hg_deriv x hx.1).deriv]
            have hx1 : 0 < 1 + x := by linarith [hx.1]
            have hnum : x * (x - 1) * (A * x - B) ≤ 0 := by
              have hprod : 0 < x * (x - 1) := mul_pos_of_neg_of_neg hx.2 (by linarith [hx.2])
              have hlin : A * x - B < 0 := by nlinarith [hx.2]
              exact (mul_neg_of_pos_of_neg hprod hlin).le
            exact div_nonpos_of_nonpos_of_nonneg hnum hx1.le)
      rw [← hg0]
      exact hanti ⟨hy, h1⟩ ⟨by norm_num, le_rfl⟩ h1
    · push Not at h1
      by_cases h2 : y ≤ y0
      · -- Monotone on `Icc 0 y0`, so `g y ≥ g 0 = 0`!
        have hmono : MonotoneOn g (Set.Icc 0 y0) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 y0)
            (hg_cont.mono fun x hx => Set.mem_Ioi.mpr (by linarith [hx.1]))
            (fun x hx => (hg_deriv x (by rw [interior_Icc] at hx; linarith [hx.1])).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              rw [interior_Icc] at hx
              rw [(hg_deriv x (by linarith [hx.1])).deriv]
              have hx1 : 0 < 1 + x := by linarith [hx.1]
              have hlin : A * x - B ≤ 0 := by
                have hlt : x < B / A := hx.2
                have := (lt_div_iff₀ hA_pos).mp hlt
                linarith
              have hprod : 0 ≤ (x - 1) * (A * x - B) :=
                mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.2, hy0_lt1]) hlin
              exact div_nonneg (by rw [mul_assoc]; exact mul_nonneg hx.1.le hprod) hx1.le)
        rw [← hg0]
        exact hmono ⟨le_rfl, hy0_pos.le⟩ ⟨h1.le, h2⟩ h1.le
      · push Not at h2
        by_cases h3 : y ≤ 1
        · -- Antitone on `Icc y0 1`, so `g y ≥ g 1 = 0`!
          have hanti : AntitoneOn g (Set.Icc y0 1) :=
            antitoneOn_of_deriv_nonpos (convex_Icc y0 1)
              (hg_cont.mono fun x hx => Set.mem_Ioi.mpr (by linarith [hx.1, hy0_pos]))
              (fun x hx => (hg_deriv x (by rw [interior_Icc] at hx; linarith [hx.1, hy0_pos])).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                rw [interior_Icc] at hx
                rw [(hg_deriv x (by linarith [hx.1, hy0_pos])).deriv]
                have hx1 : 0 < 1 + x := by linarith [hx.1, hy0_pos]
                have hlin : 0 ≤ A * x - B := by
                  have hgt : B / A < x := hx.1
                  have := (div_lt_iff₀ hA_pos).mp hgt
                  linarith
                have hnum : x * (x - 1) * (A * x - B) ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1, hy0_pos]) (by linarith [hx.2])) hlin
                exact div_nonpos_of_nonpos_of_nonneg hnum hx1.le)
          rw [← hg1]
          exact hanti ⟨h2.le, h3⟩ ⟨hy0_lt1.le, le_rfl⟩ h3
        · push Not at h3
          -- Monotone on `Ici 1`, so `g y ≥ g 1 = 0`!
          have hmono : MonotoneOn g (Set.Ici 1) :=
            monotoneOn_of_deriv_nonneg (convex_Ici 1)
              (hg_cont.mono fun x hx => Set.mem_Ioi.mpr (by have hx' : (1 : ℝ) ≤ x := Set.mem_Ici.mp hx; linarith))
              (fun x hx => (hg_deriv x (by rw [interior_Ici] at hx; have hx' : (1 : ℝ) < x := Set.mem_Ioi.mp hx; linarith)).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                rw [interior_Ici] at hx; have hx' : (1 : ℝ) < x := Set.mem_Ioi.mp hx
                rw [(hg_deriv x (by linarith)).deriv]
                have hx1 : 0 < 1 + x := by linarith
                have hlin : 0 ≤ A * x - B := by
                  have hgt : B / A < x := hy0_lt1.trans hx'
                  have := (div_lt_iff₀ hA_pos).mp hgt
                  linarith
                exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hlin) hx1.le)
          rw [← hg1]
          exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h3.le) h3.le
  dsimp only [g, c1, c2] at hgoal
  linarith

/-- Primitive cube root of unity `ω = -1/2 + i √3 / 2`. -/
private noncomputable def omega3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

private lemma omega3_pow_three : omega3 ^ 3 = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3c : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3]
  apply Complex.ext
  · simp [omega3, pow_succ]; ring_nf; nlinarith [h3]
  · simp [omega3, pow_succ]; ring_nf; linarith [h3c]

private lemma omega3_sum_zero : (1 : ℂ) + omega3 + omega3 ^ 2 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega3, sq]; ring_nf; nlinarith [h3]
  · simp [omega3, sq]; ring

private lemma omega3_star : star omega3 = omega3 ^ 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega3, sq]; ring_nf; nlinarith [h3]
  · simp [omega3, sq]; ring

private lemma omega3_mul_star : star omega3 * omega3 = 1 := by
  rw [omega3_star, ← pow_succ, omega3_pow_three]

/-- Sum of `ω^{k * a}` over `a : Fin 3` vanishes whenever `3 ∤ k`. -/
private lemma sum_omega3_zpow_eq_zero {k : ℤ} (hk : ¬ (3 : ℤ) ∣ k) :
    ∑ a : Fin 3, omega3 ^ ((k * (a.1 : ℤ)) % 3).toNat = 0 := by
  rw [Fin.sum_univ_three]
  have hrem : k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hrem with h1 | h2
  · have ha0 : ((k * (0 : ℤ)) % 3).toNat = 0 := by omega
    have ha1 : ((k * (1 : ℤ)) % 3).toNat = 1 := by omega
    have ha2 : ((k * (2 : ℤ)) % 3).toNat = 2 := by omega
    change omega3 ^ ((k * (0 : ℤ)) % 3).toNat + omega3 ^ ((k * (1 : ℤ)) % 3).toNat +
        omega3 ^ ((k * (2 : ℤ)) % 3).toNat = 0
    rw [ha0, ha1, ha2, pow_zero, pow_one]; exact omega3_sum_zero
  · have ha0 : ((k * (0 : ℤ)) % 3).toNat = 0 := by omega
    have ha1 : ((k * (1 : ℤ)) % 3).toNat = 2 := by omega
    have ha2 : ((k * (2 : ℤ)) % 3).toNat = 1 := by omega
    change omega3 ^ ((k * (0 : ℤ)) % 3).toNat + omega3 ^ ((k * (1 : ℤ)) % 3).toNat +
        omega3 ^ ((k * (2 : ℤ)) % 3).toNat = 0
    rw [ha0, ha1, ha2, pow_zero, pow_one]
    linear_combination omega3_sum_zero

set_option maxHeartbeats 1200000 in
/-- **Corank-sensitive centered free-moment bounds**: for any doubly balanced complex tuple
`B : Fin m → M_D(ℂ)` (`D ≥ 2`) whose commuting specializations all have rank at most `D - r`
(`1 ≤ r < D`), setting `A_i = B_i B_iᴴ`, `Q = D - ∑ Tr(A_i^2)`, and
`M₃ = ∑_{i,j,k distinct} Tr(A_i A_j A_k)`:
1. `Q = ∑_{i ≠ j} frobNormSq (B_iᴴ * B_j)` and `(D * r : ℝ) / ((D : ℝ) - r) ≤ Q`,
2. `M₃ = D - 3 ∑ Tr(A_i^2) + 2 ∑ Tr(A_i^3)` and `M₃ ≤ Q`. -/
theorem free_lift_moment_bounds_corank {D m r : ℕ} (hD : 2 ≤ D) (hr1 : 1 ≤ r) (hrD : r < D)
    (B : Fin m → Matrix (Fin D) (Fin D) ℂ)
    (hbalL : ∑ i : Fin m, (B i)ᴴ * B i = 1)
    (hbalR : ∑ i : Fin m, B i * (B i)ᴴ = 1)
    (hrank : ∀ z : Fin m → ℂ, (∑ i : Fin m, z i • B i).rank ≤ D - r) :
    let A : Fin m → Matrix (Fin D) (Fin D) ℂ := fun i => B i * (B i)ᴴ
    let Q : ℝ := (D : ℝ) - ∑ i : Fin m, (A i * A i).trace.re
    let M3 : ℝ := ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
      (A i * A j * A k).trace.re
    Q = ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, frobNormSq ((B i)ᴴ * B j) ∧
    ((D : ℝ) * (r : ℝ)) / ((D : ℝ) - (r : ℝ)) ≤ Q ∧
    M3 = (D : ℝ) - 3 * ∑ i : Fin m, (A i * A i).trace.re +
      2 * ∑ i : Fin m, (A i * A i * A i).trace.re ∧
    M3 ≤ Q := by
  intro A Q M3
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDmr_pos : (0 : ℝ) < (D : ℝ) - (r : ℝ) := by
    have : (r : ℝ) < (D : ℝ) := by exact_mod_cast hrD
    linarith
  -- Part 1a: `Q = ∑_{i ≠ j} frobNormSq (B_iᴴ * B_j)`.
  have hQ_eq : Q = ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, frobNormSq ((B i)ᴴ * B j) := by
    have hpair : ∀ i j : Fin m, frobNormSq ((B i)ᴴ * B j) = (A i * A j).trace.re := fun i j => by
      rw [frobNormSq_eq_trace_re, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have htr : ((B j)ᴴ * B i * ((B i)ᴴ * B j)).trace = (A i * A j).trace := by
        calc ((B j)ᴴ * B i * ((B i)ᴴ * B j)).trace
            = ((B j)ᴴ * (B i * (B i)ᴴ * B j)).trace := by simp only [Matrix.mul_assoc]
          _ = (B i * (B i)ᴴ * B j * (B j)ᴴ).trace := Matrix.trace_mul_comm _ _
          _ = (A i * A j).trace := by dsimp only [A]; simp only [Matrix.mul_assoc]
      rw [htr]
    have htot : ∑ i : Fin m, ∑ j : Fin m, (A i * A j).trace.re = (D : ℝ) := by
      have h1 : (∑ i : Fin m, ∑ j : Fin m, (A i * A j).trace.re) =
          ((∑ i : Fin m, A i) * (∑ j : Fin m, A j)).trace.re := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      rw [h1, hbalR, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]
      simp
    simp_rw [hpair]
    have hsplit : ∑ i : Fin m, ∑ j : Fin m, (A i * A j).trace.re =
        (∑ i : Fin m, (A i * A i).trace.re) +
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (A i * A j).trace.re := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (Finset.add_sum_erase Finset.univ (fun j => (A i * A j).trace.re) (Finset.mem_univ i)).symm
    dsimp only [Q]; linarith
  -- Part 1b: Average over `g : Fin m → Fin 3` (`z_i = ω^{g_i}`) to prove `Q ≥ D * r / (D - r)`!
  have hQ_ge : ((D : ℝ) * (r : ℝ)) / ((D : ℝ) - (r : ℝ)) ≤ Q := by
    let z : (Fin m → Fin 3) → Fin m → ℂ := fun g i => omega3 ^ (g i).1
    let C : (Fin m → Fin 3) → Matrix (Fin D) (Fin D) ℂ := fun g => ∑ i : Fin m, z g i • B i
    let H : (Fin m → Fin 3) → Matrix (Fin D) (Fin D) ℂ := fun g => (C g)ᴴ * C g
    have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    -- Pointwise trace-squared bound: since `rank (C g) ≤ D - r`, `H g` has at most `D - r` nonzero
    -- eigenvalues, so `Tr((H g)^2) ≥ (Tr (H g))^2 / (D - r)`!
    have hpt_cs : ∀ g : Fin m → Fin 3,
        ((H g).trace.re) ^ 2 / ((D : ℝ) - (r : ℝ)) ≤ ((H g) * (H g)).trace.re := fun g => by
      have hHerm : (H g).IsHermitian := by
        dsimp only [H]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      obtain ⟨U, ev, hUl, hUr, hspec⟩ := exists_spectral_decomp hHerm
      have hUp_eq : ∀ p : Fin D, H g *ᵥ (fun a => U a p) = (ev p : ℂ) • (fun a => U a p) := fun p => by
        ext a
        have h1 : H g * U = U * Matrix.diagonal (fun q => (ev q : ℂ)) := by
          calc H g * U = U * Matrix.diagonal (fun q => (ev q : ℂ)) * Uᴴ * U := by rw [hspec]
            _ = U * Matrix.diagonal (fun q => (ev q : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
            _ = U * Matrix.diagonal (fun q => (ev q : ℂ)) := by rw [hUl, Matrix.mul_one]
        have hmul := congrFun (congrFun h1 a) p
        rw [Matrix.mul_diagonal] at hmul
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hmul
      have hU_ortho : ∀ p q : Fin D, star (fun a => U a p) ⬝ᵥ (fun a => U a q) = if p = q then 1 else 0 := fun p q => by
        have := congrFun (congrFun hUl p) q
        simpa [Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Matrix.one_apply] using this
      let S_nz : Finset (Fin D) := Finset.univ.filter fun p => ev p ≠ 0
      have hS_card_le : S_nz.card ≤ D - r := by
        have hH_rk : (H g).rank ≤ D - r := by
          have h1 : (H g).rank ≤ (C g).rank := by
            unfold Matrix.rank
            dsimp only [H]
            rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
            exact Submodule.finrank_map_le _ _
          exact h1.trans (hrank (z g))
        let fcol : S_nz → LinearMap.range (Matrix.mulVecLin (H g)) := fun p =>
          ⟨fun a => U a p.1, ⟨((ev p.1 : ℂ)⁻¹) • (fun a => U a p.1), by
            change H g *ᵥ (((ev p.1 : ℂ)⁻¹) • (fun a => U a p.1)) = fun a => U a p.1
            rw [Matrix.mulVec_smul, hUp_eq p.1, smul_smul,
              inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp p.2).2), one_smul]⟩⟩
        have hli : LinearIndependent ℂ fcol := by
          rw [Fintype.linearIndependent_iff]
          intro c hc p
          have hvec : (∑ q : S_nz, c q • (fun a => U a q.1)) = 0 := by
            have := congrArg Subtype.val hc
            simpa [fcol, Submodule.coe_sum, Submodule.coe_smul] using this
          have hdot : star (fun a => U a p.1) ⬝ᵥ (∑ q : S_nz, c q • (fun a => U a q.1)) = 0 := by
            rw [hvec, dotProduct_zero]
          rw [dotProduct_sum] at hdot
          have hterm : ∀ q : S_nz, star (fun a => U a p.1) ⬝ᵥ (c q • (fun a => U a q.1)) =
              if q = p then c p else 0 := fun q => by
            rw [dotProduct_smul, smul_eq_mul, hU_ortho p.1 q.1]
            by_cases hqp : q = p
            · subst hqp; simp
            · have hne : p.1 ≠ q.1 := fun h => hqp (Subtype.ext h.symm)
              simp [hqp, hne]
          simp_rw [hterm] at hdot
          simpa using hdot
        have hle_fin := hli.fintype_card_le_finrank
        rw [Fintype.card_coe] at hle_fin
        exact hle_fin.trans hH_rk
      have htr1 : (H g).trace.re = ∑ p ∈ S_nz, ev p := by
        have h1 : (H g).trace = ∑ p : Fin D, (ev p : ℂ) := by
          rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul, Matrix.trace_diagonal]
        rw [h1, Complex.re_sum]
        simp_rw [Complex.ofReal_re]
        exact (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => by
          simpa [S_nz] using hp).symm
      have htr2 : ((H g) * (H g)).trace.re = ∑ p ∈ S_nz, (ev p) ^ 2 := by
        have hsq : H g * H g = U * Matrix.diagonal (fun p => ((ev p ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          have hdiag_mul : Matrix.diagonal (fun p => (ev p : ℂ)) * Matrix.diagonal (fun p => (ev p : ℂ)) =
              Matrix.diagonal (fun p => ((ev p ^ 2 : ℝ) : ℂ)) := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; funext p; push_cast; ring
          calc H g * H g
              = (U * Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ) *
                (U * Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ) := by rw [hspec]
            _ = U * Matrix.diagonal (fun p => (ev p : ℂ)) * (Uᴴ * U) *
                Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
            _ = U * (Matrix.diagonal (fun p => (ev p : ℂ)) * Matrix.diagonal (fun p => (ev p : ℂ))) * Uᴴ := by
                  rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = U * Matrix.diagonal (fun p => ((ev p ^ 2 : ℝ) : ℂ)) * Uᴴ := by rw [hdiag_mul]
        have h1 : (H g * H g).trace = ∑ p : Fin D, ((ev p ^ 2 : ℝ) : ℂ) := by
          rw [hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul, Matrix.trace_diagonal]
        rw [h1, Complex.re_sum]
        simp_rw [Complex.ofReal_re]
        exact (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => by
          have hev0 : ev p = 0 := by simpa [S_nz] using hp
          simp [hev0]).symm
      rw [htr1, htr2, div_le_iff₀ hDmr_pos]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_nz (fun p => ev p) (fun _ => (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
      have hcard_le_r : (S_nz.card : ℝ) ≤ (D : ℝ) - (r : ℝ) := by
        have h1 : (S_nz.card : ℝ) ≤ ((D - r : ℕ) : ℝ) := by exact_mod_cast hS_card_le
        rwa [Nat.cast_sub (by omega)] at h1
      have hsq_nn : 0 ≤ ∑ p ∈ S_nz, (ev p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact hcs.trans (mul_le_mul_of_nonneg_left hcard_le_r hsq_nn)
    -- Helper: average of `star (z g i) * z g j` over `g : Fin m → Fin 3` equals `3^m` if `i = j`, else `0`!
    have havg2 : ∀ i j : Fin m, ∑ g : Fin m → Fin 3, star (z g i) * z g j =
        if i = j then ((3 : ℂ) ^ m) else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        have h1 : ∀ g : Fin m → Fin 3, star (z g i) * z g i = 1 := fun g => by
          dsimp only [z]
          rw [star_pow, ← mul_pow, omega3_mul_star, one_pow]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_pow]; norm_num
      · rw [if_neg hij]
        let e : (Fin 3 × ({k : Fin m // k ≠ j} → Fin 3)) ≃ (Fin m → Fin 3) :=
          { toFun := fun p k => if h : k = j then p.1 else p.2 ⟨k, h⟩
            invFun := fun g => (g j, fun k => g k.1)
            left_inv := fun ⟨a, rest⟩ => Prod.ext (by simp) (funext fun ⟨k, hk⟩ => by simp [hk])
            right_inv := fun g => funext fun k => by by_cases h : k = j <;> simp [h] }
        rw [← e.sum_comp, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun rest _ => ?_
        have hterm : ∀ a : Fin 3, star (z (e (a, rest)) i) * z (e (a, rest)) j =
            star (omega3 ^ (rest ⟨i, hij⟩).1) * omega3 ^ a.1 := fun a => by
          dsimp only [z]
          have hei : e (a, rest) i = rest ⟨i, hij⟩ := by simp [e, hij]
          have hej : e (a, rest) j = a := by simp [e]
          rw [hei, hej]
        simp_rw [hterm, ← Finset.mul_sum]
        have hs0 : ∑ a : Fin 3, omega3 ^ a.1 = 0 := by
          rw [Fin.sum_univ_three]; simpa using omega3_sum_zero
        rw [hs0, mul_zero]
    -- Helper: for `i ≠ j` and `k ≠ l`, average of `(star (z g i) * z g j) * (star (z g k) * z g l)`
    -- over `g : Fin m → Fin 3` equals `3^m` if `k = j ∧ l = i`, else `0`!
    have havg4 : ∀ i j k l : Fin m, i ≠ j → k ≠ l →
        ∑ g : Fin m → Fin 3, (star (z g i) * z g j) * (star (z g k) * z g l) =
          if k = j ∧ l = i then ((3 : ℂ) ^ m) else 0 := by
      intro i j k l hij hkl
      by_cases hmatch : k = j ∧ l = i
      · rcases hmatch with ⟨hkj, hli⟩
        rw [hkj, hli, if_pos ⟨rfl, rfl⟩]
        have h1 : ∀ g : Fin m → Fin 3, (star (z g i) * z g j) * (star (z g j) * z g i) = 1 := fun g => by
          have hs : ∀ p : Fin m, star (z g p) * z g p = 1 := fun p => by
            dsimp only [z]; rw [star_pow, ← mul_pow, omega3_mul_star, one_pow]
          calc (star (z g i) * z g j) * (star (z g j) * z g i)
              = (star (z g i) * z g i) * (star (z g j) * z g j) := by ring
            _ = 1 := by rw [hs i, hs j, mul_one]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_pow]; norm_num
      · rw [if_neg hmatch]
        -- Compute the integer exponent vector `v t = (t = j) + (t = l) - (t = i) - (t = k)`!
        let v : Fin m → ℤ := fun t =>
          (if t = j then 1 else 0) + (if t = l then 1 else 0) -
            (if t = i then 1 else 0) - (if t = k then 1 else 0)
        have hv_ne : ∃ t : Fin m, ¬ (3 : ℤ) ∣ v t := by
          have hv_rng : ∀ t : Fin m, -2 ≤ v t ∧ v t ≤ 2 := fun t => by
            dsimp only [v]; split_ifs <;> omega
          suffices ∃ t : Fin m, v t ≠ 0 by
            obtain ⟨t, ht⟩ := this
            exact ⟨t, fun hd => by have := hv_rng t; obtain ⟨c, hc⟩ := hd; omega⟩
          by_contra hall; push Not at hall
          have hvi := hall i
          dsimp only [v] at hvi
          have hli : l = i := by
            by_contra hne
            have : (if i = j then (1 : ℤ) else 0) = 0 := if_neg hij
            have : (if i = l then (1 : ℤ) else 0) = 0 := if_neg (Ne.symm hne)
            have : (if i = i then (1 : ℤ) else 0) = 1 := if_pos rfl
            split_ifs at hvi <;> omega
          subst hli
          have hvj := hall j
          dsimp only [v] at hvj
          have hkj : k = j := by
            by_contra hne
            split_ifs at hvj <;> omega
          exact hmatch ⟨hkj, rfl⟩
        obtain ⟨t₀, ht₀⟩ := hv_ne
        -- Express each summand via `omega3 ^ ((∑ t, v t * (g t).1) % 3).toNat` and sum over `g t₀ : Fin 3`!
        have hpow_z : ∀ (g : Fin m → Fin 3),
            (star (z g i) * z g j) * (star (z g k) * z g l) =
              ∏ t : Fin m, omega3 ^ ((v t * ((g t).1 : ℤ)) % 3).toNat := fun g => by
          have hmod : ∀ n : ℕ, omega3 ^ n = omega3 ^ (n % 3) := fun n => by
            conv_lhs => rw [← Nat.div_add_mod n 3]
            rw [pow_add, pow_mul, omega3_pow_three, one_pow, one_mul]
          have hst : ∀ a : Fin 3, star (omega3 ^ a.1) = omega3 ^ (2 * a.1) := fun a => by
            rw [star_pow, omega3_star, ← pow_mul]
          dsimp only [z]
          rw [hst (g i), hst (g k)]
          have hLHS : omega3 ^ (2 * (g i).1) * omega3 ^ (g j).1 * (omega3 ^ (2 * (g k).1) * omega3 ^ (g l).1) =
              omega3 ^ (2 * (g i).1 + (g j).1 + 2 * (g k).1 + (g l).1) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
          rw [hLHS, Finset.prod_pow_eq_pow_sum, hmod, hmod (∑ t : Fin m, _)]
          congr 1
          have hsum_mod : (∑ t : Fin m, ((v t * ((g t).1 : ℤ)) % 3).toNat : ℤ) ≡
              (2 * (g i).1 + (g j).1 + 2 * (g k).1 + (g l).1 : ℕ) [ZMOD 3] := by
            have hterm_mod : ∀ t : Fin m, (((v t * ((g t).1 : ℤ)) % 3).toNat : ℤ) ≡
                v t * ((g t).1 : ℤ) [ZMOD 3] := fun t => by
              rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
              exact Int.mod_modEq _ _
            have h1 : (∑ t : Fin m, (((v t * ((g t).1 : ℤ)) % 3).toNat : ℤ)) ≡
                ∑ t : Fin m, v t * ((g t).1 : ℤ) [ZMOD 3] := by
              have hgen : ∀ s : Finset (Fin m),
                  (∑ t ∈ s, (((v t * ((g t).1 : ℤ)) % 3).toNat : ℤ)) ≡
                    ∑ t ∈ s, v t * ((g t).1 : ℤ) [ZMOD 3] := fun s => by
                induction s using Finset.cons_induction with
                | empty => simp [Int.ModEq.rfl]
                | cons a s ha ih =>
                  rw [Finset.sum_cons, Finset.sum_cons]
                  exact (hterm_mod a).add ih
              exact hgen Finset.univ
            have h2 : ∑ t : Fin m, v t * ((g t).1 : ℤ) =
                ((g j).1 : ℤ) + ((g l).1 : ℤ) - ((g i).1 : ℤ) - ((g k).1 : ℤ) := by
              dsimp only [v]
              simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
                ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
              simp
            rw [h2] at h1
            have h1' : (↑(∑ t : Fin m, ((v t * ((g t).1 : ℤ)) % 3).toNat) : ℤ) ≡
                ((g j).1 : ℤ) + ((g l).1 : ℤ) - ((g i).1 : ℤ) - ((g k).1 : ℤ) [ZMOD 3] := by
              rw [Nat.cast_sum]; exact h1
            have h1'' : ((g j).1 : ℤ) + ((g l).1 : ℤ) - ((g i).1 : ℤ) - ((g k).1 : ℤ) ≡
                (2 * (g i).1 + (g j).1 + 2 * (g k).1 + (g l).1 : ℕ) [ZMOD 3] := by
              rw [Int.modEq_iff_dvd]
              refine ⟨((g i).1 : ℤ) + ((g k).1 : ℤ), ?_⟩
              push_cast; ring
            simpa [Nat.cast_sum] using h1'.trans h1''
          have h3 : (((∑ t : Fin m, ((v t * ((g t).1 : ℤ)) % 3).toNat) % 3 : ℕ) : ℤ) =
              (((2 * (g i).1 + (g j).1 + 2 * (g k).1 + (g l).1) % 3 : ℕ) : ℤ) := by
            push_cast
            exact hsum_mod
          exact_mod_cast h3.symm
        simp_rw [hpow_z]
        let e : (Fin 3 × ({k : Fin m // k ≠ t₀} → Fin 3)) ≃ (Fin m → Fin 3) :=
          { toFun := fun p k => if h : k = t₀ then p.1 else p.2 ⟨k, h⟩
            invFun := fun g => (g t₀, fun k => g k.1)
            left_inv := fun ⟨a, rest⟩ => Prod.ext (by simp) (funext fun ⟨k, hk⟩ => by simp [hk])
            right_inv := fun g => funext fun k => by by_cases h : k = t₀ <;> simp [h] }
        rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_eq_zero fun rest _ => ?_
        have hfact : ∀ a : Fin 3, ∏ t : Fin m, omega3 ^ ((v t * ((e (a, rest) t).1 : ℤ)) % 3).toNat =
            (∏ t ∈ Finset.univ.erase t₀, omega3 ^ ((v t * ((e (a, rest) t).1 : ℤ)) % 3).toNat) *
              omega3 ^ ((v t₀ * (a.1 : ℤ)) % 3).toNat := fun a => by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀), mul_comm]
          congr 2; simp [e]
        have hindep : ∀ a : Fin 3, ∏ t ∈ Finset.univ.erase t₀,
            omega3 ^ ((v t * ((e (a, rest) t).1 : ℤ)) % 3).toNat =
            ∏ t ∈ Finset.univ.erase t₀,
              omega3 ^ ((v t * ((if h : t = t₀ then (0 : Fin 3) else rest ⟨t, h⟩).1 : ℤ)) % 3).toNat := fun a =>
          Finset.prod_congr rfl fun t ht => by
            have hne : t ≠ t₀ := Finset.ne_of_mem_erase ht
            simp [e, hne]
        simp_rw [hfact, hindep, ← Finset.mul_sum, sum_omega3_zpow_eq_zero ht₀, mul_zero]
    -- Compute `∑ g, Tr(H g)` = `3^m * D`!
    have hsum_tr1 : ∑ g : Fin m → Fin 3, (H g).trace.re = (3 : ℝ) ^ m * (D : ℝ) := by
      have hexp : ∀ g : Fin m → Fin 3, (H g).trace =
          ∑ i : Fin m, ∑ j : Fin m, (star (z g i) * z g j) * ((B i)ᴴ * B j).trace := fun g => by
        dsimp only [H, C]
        rw [Matrix.conjTranspose_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [← Complex.re_sum]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have h1 : ∑ i : Fin m, ∑ g : Fin m → Fin 3, ∑ j : Fin m,
          (star (z g i) * z g j) * ((B i)ᴴ * B j).trace =
          (3 : ℂ) ^ m * (D : ℂ) := by
        have hinner : ∀ i : Fin m, ∑ g : Fin m → Fin 3, ∑ j : Fin m,
            (star (z g i) * z g j) * ((B i)ᴴ * B j).trace =
            (3 : ℂ) ^ m * ((B i)ᴴ * B i).trace := fun i => by
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul, havg2]
          simp [Finset.sum_ite_eq']
        simp_rw [hinner, ← Finset.mul_sum, ← Matrix.trace_sum, hbalL, Matrix.trace_one, Fintype.card_fin]
      rw [h1]
      have hre : ((3 : ℂ) ^ m * (D : ℂ)).re = (3 : ℝ) ^ m * (D : ℝ) := by
        have hcast : (3 : ℂ) ^ m * (D : ℂ) = Complex.ofReal ((3 : ℝ) ^ m * (D : ℝ)) := by
          push_cast; rfl
        rw [hcast, Complex.ofReal_re]
      exact hre
    -- Compute `∑ g, Tr((H g - 1)^2)` = `3^m * Q`!
    have hsum_diff : ∑ g : Fin m → Fin 3, ((H g - 1) * (H g - 1)).trace.re = (3 : ℝ) ^ m * Q := by
      have hY : ∀ g : Fin m → Fin 3, H g - 1 =
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (star (z g i) * z g j) • ((B i)ᴴ * B j) := fun g => by
        have hdiag : ∀ i : Fin m, (star (z g i) * z g i) • ((B i)ᴴ * B i) = (B i)ᴴ * B i := fun i => by
          have h1 : star (z g i) * z g i = 1 := by
            dsimp only [z]; rw [star_pow, ← mul_pow, omega3_mul_star, one_pow]
          rw [h1, one_smul]
        have hexpH : H g = ∑ i : Fin m, ∑ j : Fin m, (star (z g i) * z g j) • ((B i)ᴴ * B j) := by
          dsimp only [H, C]
          rw [Matrix.conjTranspose_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hsplit : H g = (∑ i : Fin m, (B i)ᴴ * B i) +
            ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (star (z g i) * z g j) • ((B i)ᴴ * B j) := by
          rw [hexpH, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hdiag i]
          exact (Finset.add_sum_erase Finset.univ (fun j => (star (z g i) * z g j) • ((B i)ᴴ * B j))
            (Finset.mem_univ i)).symm
        rw [hsplit, hbalL, add_sub_cancel_left]
      have hexp2 : ∀ g : Fin m → Fin 3, ((H g - 1) * (H g - 1)).trace =
          ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k,
            ((star (z g i) * z g j) * (star (z g k) * z g l)) * ((B i)ᴴ * B j * ((B k)ᴴ * B l)).trace := fun g => by
        rw [hY g, Finset.sum_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Matrix.trace_smul, smul_eq_mul]
      rw [← Complex.re_sum]
      simp_rw [hexp2]
      -- Swap `g` inside all four sums!
      rw [Finset.sum_comm]
      have hinner1 : ∀ i : Fin m, ∑ g : Fin m → Fin 3, ∑ j ∈ Finset.univ.erase i,
          ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k,
            ((star (z g i) * z g j) * (star (z g k) * z g l)) * ((B i)ᴴ * B j * ((B k)ᴴ * B l)).trace =
          (3 : ℂ) ^ m * ∑ j ∈ Finset.univ.erase i, ((B i)ᴴ * B j * ((B j)ᴴ * B i)).trace := fun i => by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_comm]
          rw [Finset.sum_eq_single i]
          · rw [← Finset.sum_mul, havg4 i j j i hij hij.symm, if_pos ⟨rfl, rfl⟩]
          · intro l hl hli
            have hjl : j ≠ l := (Finset.ne_of_mem_erase hl).symm
            rw [← Finset.sum_mul, havg4 i j j l hij hjl, if_neg (fun h => hli h.2), zero_mul]
          · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) hnot
        · intro k _ hkj
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun l hl => ?_
          have hkl : k ≠ l := (Finset.ne_of_mem_erase hl).symm
          rw [← Finset.sum_mul, havg4 i j k l hij hkl, if_neg (fun h => hkj h.1), zero_mul]
        · intro h; exact absurd (Finset.mem_univ j) h
      simp_rw [hinner1, ← Finset.mul_sum]
      have hcast3 : (3 : ℂ) ^ m = Complex.ofReal ((3 : ℝ) ^ m) := by push_cast; rfl
      rw [hcast3, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      rw [hQ_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frobNormSq_eq_trace_re, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
    -- Relate `Tr((H g - 1)^2) = Tr((H g)^2) - 2 Tr(H g) + D`, sum over `g`, and apply Cauchy–Schwarz!
    have hsum_tr2 : ∑ g : Fin m → Fin 3, ((H g) * (H g)).trace.re = (3 : ℝ) ^ m * (Q + (D : ℝ)) := by
      have hid : ∀ g : Fin m → Fin 3, ((H g - 1) * (H g - 1)).trace.re =
          ((H g) * (H g)).trace.re - 2 * (H g).trace.re + (D : ℝ) := fun g => by
        have h1 : (H g - 1) * (H g - 1) = H g * H g - (2 : ℂ) • H g + 1 := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.one_mul, two_smul]; abel
        rw [h1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
        simp [smul_eq_mul]
      have hs := Finset.sum_congr rfl fun g (_ : g ∈ Finset.univ) => hid g
      rw [hsum_diff] at hs
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_tr1,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow] at hs
      norm_num at hs
      linarith
    have hcs_g := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Fin 3))
      (fun g => (H g).trace.re) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at hcs_g
    norm_num at hcs_g
    rw [hsum_tr1] at hcs_g
    have hsum_pt : (∑ g : Fin m → Fin 3, ((H g).trace.re) ^ 2) / ((D : ℝ) - (r : ℝ)) ≤ (3 : ℝ) ^ m * (Q + (D : ℝ)) := by
      rw [← hsum_tr2, Finset.sum_div]
      exact Finset.sum_le_sum fun g _ => hpt_cs g
    have hsq_le : ((3 : ℝ) ^ m * (D : ℝ)) ^ 2 ≤ (3 : ℝ) ^ m * (Q + (D : ℝ)) * ((D : ℝ) - (r : ℝ)) * (3 : ℝ) ^ m := by
      have h1 := (div_le_iff₀ hDmr_pos).mp hsum_pt
      nlinarith [hcs_g, h3m_pos]
    have hcancel : (D : ℝ) ^ 2 ≤ (Q + (D : ℝ)) * ((D : ℝ) - (r : ℝ)) := by
      have hpos : (0 : ℝ) < ((3 : ℝ) ^ m) ^ 2 := pow_pos h3m_pos 2
      nlinarith [hsq_le, hpos]
    rw [div_le_iff₀ hDmr_pos]
    nlinarith [hcancel]
  -- Part 2a: Exact third-moment inclusion-exclusion identity!
  have hM3_eq : M3 = (D : ℝ) - 3 * ∑ i : Fin m, (A i * A i).trace.re +
      2 * ∑ i : Fin m, (A i * A i * A i).trace.re := by
    have htot3 : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (A i * A j * A k).trace.re = (D : ℝ) := by
      have h1 : (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (A i * A j * A k).trace.re) =
          ((∑ i : Fin m, A i) * (∑ j : Fin m, A j) * (∑ k : Fin m, A k)).trace.re := by
        have hm : (∑ i : Fin m, A i) * (∑ j : Fin m, A j) * (∑ k : Fin m, A k) =
            ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, A i * A j * A k := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => arg 1; rw [Finset.mul_sum]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        rw [hm]; simp_rw [Matrix.trace_sum, Complex.re_sum]
      rw [h1, hbalR, Matrix.one_mul, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]; simp
    have hpair_sum : ∀ i : Fin m, ∑ j : Fin m, (A i * A i * A j).trace.re = (A i * A i).trace.re := fun i => by
      have h1 : ∑ j : Fin m, (A i * A i * A j).trace.re = (A i * A i * ∑ j : Fin m, A j).trace.re := by
        rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      rw [h1, hbalR, Matrix.mul_one]
    have hcyc1 : ∀ i j : Fin m, (A i * A j * A i).trace.re = (A i * A i * A j).trace.re := fun i j =>
      congrArg Complex.re (by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc])
    have hcyc2 : ∀ i j : Fin m, (A j * A i * A i).trace.re = (A i * A i * A j).trace.re := fun i j =>
      congrArg Complex.re (by rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc])
    -- Expand `htot3` by separating `j = i`, then `k = i` and `k = j`!
    have hexpand : ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (A i * A j * A k).trace.re =
        (∑ i : Fin m, (A i * A i).trace.re) +
        (∑ i : Fin m, ((A i * A i).trace.re - (A i * A i * A i).trace.re)) +
        (∑ i : Fin m, ((A i * A i).trace.re - (A i * A i * A i).trace.re)) + M3 := by
      have h1 : ∀ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (A i * A j * A k).trace.re =
          (A i * A i).trace.re +
          ∑ j ∈ Finset.univ.erase i, (A i * A i * A j).trace.re +
          ∑ j ∈ Finset.univ.erase i, (A j * A j * A i).trace.re +
          ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, (A i * A j * A k).trace.re := fun i => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hpair_sum i]
        have h2 : ∀ j ∈ Finset.univ.erase i, ∑ k : Fin m, (A i * A j * A k).trace.re =
            (A i * A i * A j).trace.re + (A j * A j * A i).trace.re +
              ∑ k ∈ (Finset.univ.erase i).erase j, (A i * A j * A k).trace.re := fun j hj => by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hcyc1 i j]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj), Finset.mem_univ j⟩)]
          have hji : (A i * A j * A j).trace.re = (A j * A j * A i).trace.re := by
            congr 1; rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
          rw [hji]; ring
        rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
      simp_rw [h1, Finset.sum_add_distrib]
      have hS1 : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (A i * A i * A j).trace.re =
          ∑ i : Fin m, ((A i * A i).trace.re - (A i * A i * A i).trace.re) :=
        Finset.sum_congr rfl fun i _ => by
          have := Finset.add_sum_erase (Finset.univ) (fun j => (A i * A i * A j).trace.re) (Finset.mem_univ i)
          rw [hpair_sum i] at this; linarith
      have hS2 : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (A j * A j * A i).trace.re =
          ∑ i : Fin m, ((A i * A i).trace.re - (A i * A i * A i).trace.re) := by
        have hswap : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (A j * A j * A i).trace.re =
            ∑ j : Fin m, ∑ i ∈ Finset.univ.erase j, (A j * A j * A i).trace.re := by
          have hfe : ∀ a : Fin m, Finset.univ.erase a = Finset.univ.filter (fun b : Fin m => b ≠ a) :=
            fun a => by ext b; simp [Finset.mem_erase]
          simp_rw [hfe, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          by_cases h : i = j
          · simp [h]
          · simp [h, Ne.symm h]
        rw [hswap]; exact hS1
      rw [hS1, hS2]
    simp_rw [Finset.sum_sub_distrib] at hexpand
    linarith
  -- Part 2b: `M₃ ≤ Q`, i.e., `Tr(A_i^3) ≤ Tr(A_i^2)` since `0 ≤ A_i ≤ 1`!
  have hM3_le : M3 ≤ Q := by
    have htr_le : ∀ i : Fin m, (A i * A i * A i).trace.re ≤ (A i * A i).trace.re := fun i => by
      have hHerm : (A i).IsHermitian := by
        dsimp only [A]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      obtain ⟨U, ev, hUl, hUr, hspec⟩ := exists_spectral_decomp hHerm
      have hev_rng : ∀ p : Fin D, 0 ≤ ev p ∧ ev p ≤ 1 := fun p => by
        let u : Fin D → ℂ := fun r => U r p
        have hun : (star u ⬝ᵥ u) = 1 := by
          have := congrFun (congrFun hUl p) p
          simpa [u, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Matrix.one_apply] using this
        have hUp : A i *ᵥ u = (ev p : ℂ) • u := by
          ext r
          have h1 : A i * U = U * Matrix.diagonal (fun q => (ev q : ℂ)) := by
            calc A i * U = U * Matrix.diagonal (fun q => (ev q : ℂ)) * Uᴴ * U := by rw [hspec]
              _ = U * Matrix.diagonal (fun q => (ev q : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
              _ = U * Matrix.diagonal (fun q => (ev q : ℂ)) := by rw [hUl, Matrix.mul_one]
          have hmul := congrFun (congrFun h1 r) p
          rw [Matrix.mul_diagonal] at hmul
          simpa [u, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hmul
        have hev_eq : ev p = (star u ⬝ᵥ A i *ᵥ u).re := by
          rw [hUp, dotProduct_smul, hun, smul_eq_mul, mul_one, Complex.ofReal_re]
        have hnn : ∀ j : Fin m, 0 ≤ (star u ⬝ᵥ A j *ᵥ u).re := fun j => by
          dsimp only [A]
          rw [dotProduct_mul_conjTranspose_self, re_dotProduct_star_self]
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsum1 : ∑ j : Fin m, (star u ⬝ᵥ A j *ᵥ u).re = 1 := by
          rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, hbalR, Matrix.one_mulVec, hun, Complex.one_re]
        refine ⟨hev_eq ▸ hnn i, ?_⟩
        rw [hev_eq, ← hsum1]
        exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
      have htr2 : (A i * A i).trace.re = ∑ p : Fin D, ev p ^ 2 := by
        have hsq : A i * A i = U * Matrix.diagonal (fun p => ((ev p ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          calc A i * A i
              = U * Matrix.diagonal (fun p => (ev p : ℂ)) * (Uᴴ * U) *
                Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ := by rw [hspec]; simp only [Matrix.mul_assoc]
            _ = U * (Matrix.diagonal (fun p => (ev p : ℂ)) * Matrix.diagonal (fun p => (ev p : ℂ))) * Uᴴ := by
                  rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = U * Matrix.diagonal (fun p => ((ev p ^ 2 : ℝ) : ℂ)) * Uᴴ := by
                  rw [Matrix.diagonal_mul_diagonal]; congr 2; funext p; push_cast; ring
        rw [hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
        simp_rw [Complex.ofReal_re]
      have htr3 : (A i * A i * A i).trace.re = ∑ p : Fin D, ev p ^ 3 := by
        have hcb : A i * A i * A i = U * Matrix.diagonal (fun p => ((ev p ^ 3 : ℝ) : ℂ)) * Uᴴ := by
          have hsq : A i * A i = U * Matrix.diagonal (fun p => ((ev p ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            calc A i * A i
                = U * Matrix.diagonal (fun p => (ev p : ℂ)) * (Uᴴ * U) *
                  Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ := by rw [hspec]; simp only [Matrix.mul_assoc]
              _ = U * (Matrix.diagonal (fun p => (ev p : ℂ)) * Matrix.diagonal (fun p => (ev p : ℂ))) * Uᴴ := by
                    rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = U * Matrix.diagonal (fun p => ((ev p ^ 2 : ℝ) : ℂ)) * Uᴴ := by
                    rw [Matrix.diagonal_mul_diagonal]; congr 2; funext p; push_cast; ring
          calc A i * A i * A i
              = U * Matrix.diagonal (fun p => ((ev p ^ 2 : ℝ) : ℂ)) * (Uᴴ * U) *
                Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ := by rw [hsq, hspec]; simp only [Matrix.mul_assoc]
            _ = U * (Matrix.diagonal (fun p => ((ev p ^ 2 : ℝ) : ℂ)) * Matrix.diagonal (fun p => (ev p : ℂ))) * Uᴴ := by
                  rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = U * Matrix.diagonal (fun p => ((ev p ^ 3 : ℝ) : ℂ)) * Uᴴ := by
                  rw [Matrix.diagonal_mul_diagonal]; congr 2; funext p; push_cast; ring
        rw [hcb, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
        simp_rw [Complex.ofReal_re]
      rw [htr2, htr3]
      exact Finset.sum_le_sum fun p _ => by
        rcases hev_rng p with ⟨h0, h1⟩
        nlinarith [sq_nonneg (ev p)]
    have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htr_le i
    dsimp only [Q]
    linarith
  exact ⟨hQ_eq, hQ_ge, hM3_eq, hM3_le⟩

/-- **Corank obstruction for doubly balanced tuples (`2 * r < D`)**:
for any doubly balanced tuple `B : Fin m → M_D(ℂ)` (`D ≥ 2`) whose commuting specializations all
have rank at most `D - r` (`1 ≤ r < D`), the strict bound `Q < D` together with `Q ≥ D * r / (D - r)`
forces `2 * r < D`. -/
theorem balanced_corank_lt_half_dim {D m r : ℕ} (hD : 2 ≤ D) (hr1 : 1 ≤ r) (hrD : r < D)
    (B : Fin m → Matrix (Fin D) (Fin D) ℂ)
    (hbalL : ∑ i : Fin m, (B i)ᴴ * B i = 1)
    (hbalR : ∑ i : Fin m, B i * (B i)ᴴ = 1)
    (hrank : ∀ z : Fin m → ℂ, (∑ i : Fin m, z i • B i).rank ≤ D - r) :
    2 * r < D := by
  obtain ⟨_, hQ_ge, _, _⟩ := free_lift_moment_bounds_corank hD hr1 hrD B hbalL hbalR hrank
  let A : Fin m → Matrix (Fin D) (Fin D) ℂ := fun i => B i * (B i)ᴴ
  have htr_frob : ∀ i : Fin m, (A i * A i).trace.re = frobNormSq (A i) := fun i => by
    rw [frobNormSq_eq_trace_re]
    have hAh : (A i)ᴴ = A i := by
      dsimp only [A]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [hAh]
  have hsum_pos : 0 < ∑ i : Fin m, (A i * A i).trace.re := by
    have hnn : ∀ i : Fin m, 0 ≤ (A i * A i).trace.re := fun i => by
      rw [htr_frob i]; exact frobNormSq_nonneg _
    by_contra hle; push Not at hle
    have h0 : ∑ i : Fin m, (A i * A i).trace.re = 0 := le_antisymm hle (Finset.sum_nonneg fun i _ => hnn i)
    have hall0 : ∀ i : Fin m, A i = 0 := fun i => by
      have hi0 : frobNormSq (A i) = 0 := by
        rw [← htr_frob i]
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp h0 i (Finset.mem_univ i)
      ext p q
      have hsq0 : ‖A i p q‖ ^ 2 = 0 := by
        have h1 : ∑ a : Fin D, ∑ b : Fin D, ‖A i a b‖ ^ 2 = 0 := hi0
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ‖A i a b‖)).mp h1 p (Finset.mem_univ p)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg ‖A i p b‖)).mp h2 q (Finset.mem_univ q)
      simpa using sq_eq_zero_iff.mp hsq0
    have h10 : (1 : Matrix (Fin D) (Fin D) ℂ) = 0 := by
      rw [← hbalR]; exact Finset.sum_eq_zero fun i _ => hall0 i
    have h00 := congrFun (congrFun h10 ⟨0, by omega⟩) ⟨0, by omega⟩
    simp at h00
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDmr_pos : (0 : ℝ) < (D : ℝ) - (r : ℝ) := by
    have : (r : ℝ) < (D : ℝ) := by exact_mod_cast hrD
    linarith
  have hlt : ((D : ℝ) * (r : ℝ)) / ((D : ℝ) - (r : ℝ)) < (D : ℝ) := lt_of_le_of_lt hQ_ge (by linarith)
  have hmul := (div_lt_iff₀ hDmr_pos).mp hlt
  have h2r : (2 * r : ℝ) < (D : ℝ) := by nlinarith
  exact_mod_cast h2r

private lemma rank_le_sub_one_of_det_eq_zero {D : ℕ} {M : Matrix (Fin D) (Fin D) ℂ}
    (hdet : M.det = 0) : M.rank ≤ D - 1 := by
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hker_pos : 1 ≤ Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin M)) := by
    by_contra hlt
    have h0 : Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin M)) = 0 := by omega
    have hbot : LinearMap.ker (Matrix.mulVecLin M) = ⊥ := Submodule.finrank_eq_zero.mp h0
    exact hv_ne (by simpa [hbot] using (show v ∈ LinearMap.ker (Matrix.mulVecLin M) from hv0))
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
  rw [Module.finrank_fin_fun] at hrn
  change Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin M)) ≤ D - 1
  omega

/-- Centered free-moment bounds for any balanced complex tuple `B : Fin m → M_D(ℂ)` (`D ≥ 2`) with
identically singular commuting pencil (`∀ z, det (∑ z_i B_i) = 0`): specialization of
`free_lift_moment_bounds_corank` to `r = 1`. -/
theorem free_lift_moment_bounds {D m : ℕ} (hD : 2 ≤ D)
    (B : Fin m → Matrix (Fin D) (Fin D) ℂ)
    (hbalL : ∑ i : Fin m, (B i)ᴴ * B i = 1)
    (hbalR : ∑ i : Fin m, B i * (B i)ᴴ = 1)
    (hsing : ∀ z : Fin m → ℂ, (∑ i : Fin m, z i • B i).det = 0) :
    let A : Fin m → Matrix (Fin D) (Fin D) ℂ := fun i => B i * (B i)ᴴ
    let Q : ℝ := (D : ℝ) - ∑ i : Fin m, (A i * A i).trace.re
    let M3 : ℝ := ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
      (A i * A j * A k).trace.re
    Q = ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, frobNormSq ((B i)ᴴ * B j) ∧
    (D : ℝ) / ((D : ℝ) - 1) ≤ Q ∧
    M3 = (D : ℝ) - 3 * ∑ i : Fin m, (A i * A i).trace.re +
      2 * ∑ i : Fin m, (A i * A i * A i).trace.re ∧
    M3 ≤ Q := by
  simpa using free_lift_moment_bounds_corank hD le_rfl (by omega) B hbalL hbalR
    (fun z => rank_le_sub_one_of_det_eq_zero (hsing z))

/-- **Corank-sensitive universal positive free-lift gap (spectral-moment form)**:
for any doubly balanced complex tuple `B : Fin m → M_D(ℂ)` (`D ≥ 2`) whose commuting specializations
all have rank at most `D - r` (`1 ≤ r < D`) and ANY discrete nonnegative spectral distribution
`(w, y)` on `(-1, ∞)` matching the first three centered moments `(0, Q, M₃)` of `Y = T^* T - I`,
`∑ w_j (-log(1 + y_j)) ≥ (1 - log 2) * (D * r) / (D - r)`. -/
theorem free_lift_universal_gap_discrete_corank {D m r K : ℕ} (hD : 2 ≤ D) (hr1 : 1 ≤ r) (hrD : r < D)
    (B : Fin m → Matrix (Fin D) (Fin D) ℂ)
    (hbalL : ∑ i : Fin m, (B i)ᴴ * B i = 1)
    (hbalR : ∑ i : Fin m, B i * (B i)ᴴ = 1)
    (hrank : ∀ z : Fin m → ℂ, (∑ i : Fin m, z i • B i).rank ≤ D - r)
    (w y : Fin K → ℝ) (hw : ∀ j, 0 ≤ w j) (hy : ∀ j, -1 < y j)
    (hm1 : ∑ j : Fin K, w j * y j = 0)
    (hm2 : ∑ j : Fin K, w j * y j ^ 2 = (D : ℝ) - ∑ i : Fin m, (B i * (B i)ᴴ * (B i * (B i)ᴴ)).trace.re)
    (hm3 : ∑ j : Fin K, w j * y j ^ 3 =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        (B i * (B i)ᴴ * (B j * (B j)ᴴ) * (B k * (B k)ᴴ)).trace.re) :
    (1 - Real.log 2) * (((D : ℝ) * (r : ℝ)) / ((D : ℝ) - (r : ℝ))) ≤
      ∑ j : Fin K, w j * (-Real.log (1 + y j)) := by
  obtain ⟨_, hQ_ge, _, hM3_le⟩ := free_lift_moment_bounds_corank hD hr1 hrD B hbalL hbalR hrank
  have hlog_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have h1mlog_pos : 0 < 1 - Real.log 2 := by linarith
  have hc2_neg : 2 * Real.log 2 - 3 / 2 < 0 := by linarith
  have hpt : ∀ j : Fin K,
      w j * ((1 - Real.log 2) * y j ^ 2 + (2 * Real.log 2 - 3 / 2) * y j ^ 2 * (y j - 1)) ≤
      w j * (y j - Real.log (1 + y j)) := fun j =>
    mul_le_mul_of_nonneg_left (tangent_at_one_log_ineq (hy j)) (hw j)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) fun j _ => hpt j
  have hLHS : ∑ j : Fin K, w j * ((1 - Real.log 2) * y j ^ 2 + (2 * Real.log 2 - 3 / 2) * y j ^ 2 * (y j - 1)) =
      (1 - Real.log 2) * (∑ j : Fin K, w j * y j ^ 2) +
      (2 * Real.log 2 - 3 / 2) * ((∑ j : Fin K, w j * y j ^ 3) - (∑ j : Fin K, w j * y j ^ 2)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hRHS : ∑ j : Fin K, w j * (y j - Real.log (1 + y j)) =
      (∑ j : Fin K, w j * y j) + ∑ j : Fin K, w j * (-Real.log (1 + y j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hLHS, hRHS, hm1, zero_add, hm2, hm3] at hsum
  have hterm2 : 0 ≤ (2 * Real.log 2 - 3 / 2) *
      ((∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          (B i * (B i)ᴴ * (B j * (B j)ᴴ) * (B k * (B k)ᴴ)).trace.re) -
        ((D : ℝ) - ∑ i : Fin m, (B i * (B i)ᴴ * (B i * (B i)ᴴ)).trace.re)) :=
    mul_nonneg_of_nonpos_of_nonpos hc2_neg.le (by linarith [hM3_le])
  have hterm1 : (1 - Real.log 2) * (((D : ℝ) * (r : ℝ)) / ((D : ℝ) - (r : ℝ))) ≤
      (1 - Real.log 2) * ((D : ℝ) - ∑ i : Fin m, (B i * (B i)ᴴ * (B i * (B i)ᴴ)).trace.re) :=
    mul_le_mul_of_nonneg_left hQ_ge h1mlog_pos.le
  linarith

/-- **Universal positive free-lift gap (spectral-moment form)**:
for any balanced singular complex tuple `B : Fin m → M_D(ℂ)` (`D ≥ 2`) and ANY discrete nonnegative
spectral distribution `(w, y)` on `(-1, ∞)` matching the first three centered moments
`(0, Q, M₃)` of `Y = T^* T - I`,
`∑ w_j (-log(1 + y_j)) ≥ (1 - log 2) * D / (D - 1) > 1 - log 2`. -/
theorem free_lift_universal_gap_discrete {D m K : ℕ} (hD : 2 ≤ D)
    (B : Fin m → Matrix (Fin D) (Fin D) ℂ)
    (hbalL : ∑ i : Fin m, (B i)ᴴ * B i = 1)
    (hbalR : ∑ i : Fin m, B i * (B i)ᴴ = 1)
    (hsing : ∀ z : Fin m → ℂ, (∑ i : Fin m, z i • B i).det = 0)
    (w y : Fin K → ℝ) (hw : ∀ j, 0 ≤ w j) (hy : ∀ j, -1 < y j)
    (hm1 : ∑ j : Fin K, w j * y j = 0)
    (hm2 : ∑ j : Fin K, w j * y j ^ 2 = (D : ℝ) - ∑ i : Fin m, (B i * (B i)ᴴ * (B i * (B i)ᴴ)).trace.re)
    (hm3 : ∑ j : Fin K, w j * y j ^ 3 =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        (B i * (B i)ᴴ * (B j * (B j)ᴴ) * (B k * (B k)ᴴ)).trace.re) :
    (1 - Real.log 2) * ((D : ℝ) / ((D : ℝ) - 1)) ≤ ∑ j : Fin K, w j * (-Real.log (1 + y j)) := by
  simpa using free_lift_universal_gap_discrete_corank hD le_rfl (by omega) B hbalL hbalR
    (fun z => rank_le_sub_one_of_det_eq_zero (hsing z)) w y hw hy hm1 hm2 hm3

/-- **Large skew-block deficit formula**: for every `N ≥ 2`,
`δ_N = log N - 2 (N - 1) log (1 - 1 / N) ≥ 3 log 2` (with equality at `N = 2`). -/
theorem large_skew_block_deficit_ge {N : ℕ} (hN : 2 ≤ N) :
    3 * Real.log 2 ≤ Real.log (N : ℝ) - 2 * ((N : ℝ) - 1) * Real.log (1 - 1 / (N : ℝ)) := by
  let δ : ℝ → ℝ := fun x => Real.log x - 2 * (x - 1) * Real.log (1 - 1 / x)
  have hδ_deriv : ∀ x : ℝ, 1 < x → HasDerivAt δ (-1 / x - 2 * Real.log (1 - 1 / x)) x := fun x hx => by
    have hx_ne : x ≠ 0 := by linarith
    have h1x_pos : 0 < 1 - 1 / x := by rw [sub_pos, div_lt_one (by linarith)]; exact hx
    have hd1 : HasDerivAt Real.log (1 / x) x := by simpa [one_div] using Real.hasDerivAt_log hx_ne
    have hsub : HasDerivAt (fun t : ℝ => 1 - 1 / t) (1 / x ^ 2) x := by
      simpa [one_div] using (hasDerivAt_inv hx_ne).const_sub (1 : ℝ)
    have hlog2 : HasDerivAt (fun t : ℝ => Real.log (1 - 1 / t)) ((1 / x ^ 2) / (1 - 1 / x)) x :=
      hsub.log h1x_pos.ne'
    have hlin : HasDerivAt (fun t : ℝ => 2 * (t - 1)) 2 x := by
      simpa using ((hasDerivAt_id x).sub_const (1 : ℝ)).const_mul (2 : ℝ)
    have hprod := hlin.mul hlog2
    convert hd1.sub hprod using 1
    field_simp [hx_ne, h1x_pos.ne']
    ring
  have hmono : MonotoneOn δ (Set.Ici 2) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 2)
      (fun x hx => (hδ_deriv x (by have hx' : (2 : ℝ) ≤ x := Set.mem_Ici.mp hx; linarith)).continuousAt.continuousWithinAt)
      (fun x hx => (hδ_deriv x (by rw [interior_Ici] at hx; have hx' : (2 : ℝ) < x := Set.mem_Ioi.mp hx; linarith)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ici] at hx; have hx' : (2 : ℝ) < x := Set.mem_Ioi.mp hx
        rw [(hδ_deriv x (by linarith)).deriv]
        have h1x_pos : 0 < 1 - 1 / x := by rw [sub_pos, div_lt_one (by linarith)]; linarith
        have hlog_le : Real.log (1 - 1 / x) ≤ -(1 / x) := by
          have := Real.log_le_sub_one_of_pos h1x_pos
          linarith
        have hx_pos : 0 < 1 / x := div_pos one_pos (by linarith)
        have hneg : -1 / x = -(1 / x) := neg_div x 1
        linarith)
  have hδ2 : δ 2 = 3 * Real.log 2 := by
    dsimp only [δ]
    have hhalf : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
    rw [hhalf, Real.log_inv]; ring
  rw [← hδ2]
  exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by exact_mod_cast hN)) (by exact_mod_cast hN)

/-- Every positive eigenvalue `p > 0` of `B * Bᴴ` for a complex skew-symmetric matrix `Bᵀ = -B`
has even geometric multiplicity (via the conjugate-linear anti-involution `J(x) = (1/√p) B (star x)`). -/
theorem skew_pos_eigval_even_card {D : ℕ} {B : Matrix (Fin D) (Fin D) ℂ}
    (hskew : Bᵀ = -B) {p : ℝ} (hp : 0 < p) :
    Even (Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (B * Bᴴ - (p : ℂ) • 1)))) := by
  let E : Submodule ℂ (Fin D → ℂ) := LinearMap.ker (Matrix.toLin' (B * Bᴴ - (p : ℂ) • 1))
  have hBconj : B.map (starRingEnd ℂ) = -Bᴴ := by
    ext r c; simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.conjTranspose_apply]
    have := congrFun (congrFun hskew c) r
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    rw [this, map_neg]; rfl
  have hBB_conj : (B * Bᴴ).map (starRingEnd ℂ) = Bᴴ * B := by
    have h1 : Bᴴ.map (starRingEnd ℂ) = -B := by
      ext r c; simp only [Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.neg_apply]
      have := congrFun (congrFun hskew r) c
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
    rw [Matrix.map_mul, hBconj, h1, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  let J : (Fin D → ℂ) → (Fin D → ℂ) := fun x => ((Real.sqrt p)⁻¹ : ℂ) • (B *ᵥ star x)
  have hJ_mem : ∀ x ∈ E, J x ∈ E := fun x hx => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hx ⊢
    dsimp only [J]
    rw [Matrix.mulVec_smul, smul_comm]
    congr 1
    have hst : (Bᴴ * B) *ᵥ star x = star ((B * Bᴴ) *ᵥ x) := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', mul_comm,
        ← hBB_conj, Matrix.map_apply, Complex.star_def]
    calc (B * Bᴴ) *ᵥ (B *ᵥ star x)
        = B *ᵥ ((Bᴴ * B) *ᵥ star x) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = B *ᵥ star ((B * Bᴴ) *ᵥ x) := by rw [hst]
      _ = B *ᵥ star ((p : ℂ) • x) := by rw [hx]
      _ = (p : ℂ) • (B *ᵥ star x) := by
            rw [star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul]
  have hJ_sq : ∀ x ∈ E, J (J x) = -x := fun x hx => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hx
    dsimp only [J]
    rw [star_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal, Matrix.mulVec_smul, smul_smul]
    have hmul_c : ((Real.sqrt p)⁻¹ : ℂ) * ((Real.sqrt p)⁻¹ : ℂ) = (p : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hp.le]
    have hst : star (B *ᵥ star x) = (-Bᴴ) *ᵥ x := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul',
        ← hBconj, Matrix.map_apply, Complex.star_def, Complex.conj_conj, mul_comm]
    rw [hmul_c, hst, Matrix.mulVec_mulVec, Matrix.mul_neg, Matrix.neg_mulVec, hx,
      smul_neg, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'), one_smul]
  have hJ_inner : ∀ x ∈ E, ∀ y ∈ E, star (J x) ⬝ᵥ J y = star y ⬝ᵥ x := fun x hx y hy => by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hy
    dsimp only [J]
    rw [star_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hmul_c : ((Real.sqrt p)⁻¹ : ℂ) * star ((Real.sqrt p)⁻¹ : ℂ) = (p : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hp.le]
    rw [hmul_c]
    have hst : star (B *ᵥ star x) = (-Bᴴ) *ᵥ x := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul',
        ← hBconj, Matrix.map_apply, Complex.star_def, Complex.conj_conj, mul_comm]
    have hdot : ((-Bᴴ) *ᵥ x) ⬝ᵥ (B *ᵥ star y) = (p : ℂ) * (star y ⬝ᵥ x) := by
      have h1 : ((-Bᴴ) *ᵥ x) ⬝ᵥ (B *ᵥ star y) = x ⬝ᵥ ((Bᴴ * B) *ᵥ star y) := by
        calc ((-Bᴴ) *ᵥ x) ⬝ᵥ (B *ᵥ star y)
            = (B *ᵥ star y) ⬝ᵥ ((-Bᴴ) *ᵥ x) := dotProduct_comm _ _
          _ = ((B *ᵥ star y) ᵥ* (-Bᴴ)) ⬝ᵥ x := Matrix.dotProduct_mulVec _ _ _
          _ = x ⬝ᵥ ((-Bᴴ)ᵀ *ᵥ (B *ᵥ star y)) := by rw [dotProduct_comm, Matrix.mulVec_transpose]
          _ = x ⬝ᵥ (((-Bᴴ)ᵀ * B) *ᵥ star y) := by rw [Matrix.mulVec_mulVec]
          _ = x ⬝ᵥ ((Bᴴ * B) *ᵥ star y) := by
                have heq : (-Bᴴ)ᵀ * B = Bᴴ * B := by
                  congr 1; ext r c
                  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.conjTranspose_apply]
                  have h2 := congrFun (congrFun hskew c) r
                  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h2
                  rw [h2, star_neg, neg_neg]
                rw [heq]
      have h2 : (Bᴴ * B) *ᵥ star y = (p : ℂ) • star y := by
        have hst2 : (Bᴴ * B) *ᵥ star y = star ((B * Bᴴ) *ᵥ y) := by
          ext r
          simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', mul_comm,
            ← hBB_conj, Matrix.map_apply, Complex.star_def]
        rw [hst2, hy, star_smul, Complex.star_def, Complex.conj_ofReal]
      rw [h1, h2, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    rw [hst, hdot, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne'), one_mul]
  -- Strong induction on `n = finrank ℂ V` for any `J`-invariant subspace `V ≤ E`!
  suffices hgen : ∀ n : ℕ, ∀ V : Submodule ℂ (Fin D → ℂ),
      V ≤ E → (∀ x ∈ V, J x ∈ V) → Module.finrank ℂ V = n → Even n by
    exact hgen (Module.finrank ℂ E) E le_rfl hJ_mem rfl
  intro n
  refine Nat.strongRecOn n fun n ih => ?_
  · intro V hVE hJV hdim
    by_cases hn0 : n = 0
    · rw [hn0]; exact Even.zero
    · have hV_ne : V ≠ ⊥ := fun h0 => hn0 (by rw [← hdim, h0, finrank_bot])
      obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne
      have hJvV : J v ∈ V := hJV v hvV
      have hv_norm : (star v ⬝ᵥ v).re > 0 := by
        rw [re_dotProduct_star_self]
        obtain ⟨r, hr⟩ := Function.ne_iff.mp hv0
        exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨r, Finset.mem_univ r, sq_pos_of_pos (norm_pos_iff.mpr hr)⟩
      have hv_orth_Jv : star v ⬝ᵥ J v = 0 := by
        have h1 := hJ_inner (J v) (hVE hJvV) v (hVE hvV)
        rw [hJ_sq v (hVE hvV), star_neg, neg_dotProduct] at h1
        have h4 : (2 : ℂ) * (star v ⬝ᵥ J v) = 0 := by linear_combination -h1
        exact (mul_eq_zero.mp h4).resolve_left two_ne_zero
      let W : Submodule ℂ (Fin D → ℂ) :=
        { carrier := {w | w ∈ V ∧ star v ⬝ᵥ w = 0 ∧ star (J v) ⬝ᵥ w = 0}
          add_mem' := fun ha hb => ⟨V.add_mem ha.1 hb.1,
            by rw [dotProduct_add, ha.2.1, hb.2.1, add_zero],
            by rw [dotProduct_add, ha.2.2, hb.2.2, add_zero]⟩
          zero_mem' := ⟨V.zero_mem, dotProduct_zero _, dotProduct_zero _⟩
          smul_mem' := fun c _ ha => ⟨V.smul_mem c ha.1,
            by rw [dotProduct_smul, ha.2.1, smul_zero],
            by rw [dotProduct_smul, ha.2.2, smul_zero]⟩ }
      have hJW : ∀ w ∈ W, J w ∈ W := fun w hw => by
        refine ⟨hJV w hw.1, ?_, ?_⟩
        · have h1 := hJ_inner (J v) (hVE hJvV) w (hVE hw.1)
          rw [hJ_sq v (hVE hvV), star_neg, neg_dotProduct] at h1
          have h2 : star w ⬝ᵥ J v = 0 := by
            have := congrArg star hw.2.2
            simpa [dotProduct, map_sum, map_mul, mul_comm] using this
          rw [h2] at h1; exact neg_eq_zero.mp h1
        · rw [hJ_inner v (hVE hvV) w (hVE hw.1)]
          have := congrArg star hw.2.1
          simpa [dotProduct, map_sum, map_mul, mul_comm] using this
      -- Define the surjective linear map `φ : V →ₗ[ℂ] (Fin 2 → ℂ)` with `ker φ = W`!
      let φ : V →ₗ[ℂ] (Fin 2 → ℂ) :=
        { toFun := fun x => ![star v ⬝ᵥ x.1, star (J v) ⬝ᵥ x.1]
          map_add' := fun x y => by ext i; fin_cases i <;> simp [dotProduct_add]
          map_smul' := fun c x => by ext i; fin_cases i <;> simp [dotProduct_smul] }
      have hφ_surj : LinearMap.range φ = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro y
        have hvv_ne : star v ⬝ᵥ v ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hv_norm; linarith
        have hJvJv : star (J v) ⬝ᵥ J v = star v ⬝ᵥ v := hJ_inner v (hVE hvV) v (hVE hvV)
        have hJv_orth_v : star (J v) ⬝ᵥ v = 0 := by
          have := congrArg star hv_orth_Jv
          simpa [dotProduct, map_sum, map_mul, mul_comm] using this
        refine ⟨⟨(y 0 / (star v ⬝ᵥ v)) • v + (y 1 / (star v ⬝ᵥ v)) • J v,
          V.add_mem (V.smul_mem _ hvV) (V.smul_mem _ hJvV)⟩, ?_⟩
        ext i; fin_cases i
        · simp [φ, dotProduct_add, dotProduct_smul, hv_orth_Jv, div_mul_cancel₀ _ hvv_ne]
        · simp [φ, dotProduct_add, dotProduct_smul, hJv_orth_v, hJvJv, div_mul_cancel₀ _ hvv_ne]
      have hker_dim : Module.finrank ℂ (LinearMap.ker φ) = Module.finrank ℂ W := by
        let e : LinearMap.ker φ ≃ₗ[ℂ] W :=
          { toFun := fun ⟨⟨x, hxV⟩, hker⟩ => ⟨x, hxV,
              by simpa [φ] using congrFun hker 0, by simpa [φ] using congrFun hker 1⟩
            invFun := fun ⟨x, hxV, h0, h1⟩ => ⟨⟨x, hxV⟩, by
              rw [LinearMap.mem_ker]; ext i; fin_cases i <;> simp [φ, h0, h1]⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact LinearEquiv.finrank_eq e
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rw [hφ_surj, finrank_top, Module.finrank_fin_fun, hker_dim, hdim] at hrn
      have hW_lt : Module.finrank ℂ W < n := by omega
      have hW_even := ih (Module.finrank ℂ W) hW_lt W (fun _ hw => hVE hw.1) hJW rfl
      have hn_eq : n = Module.finrank ℂ W + 2 := by omega
      rw [hn_eq]
      exact hW_even.add even_two

/-- Elementary concave lower bound for `g(p) = -(1 - p) log (1 - p)` on `[0, 1]`:
`Real.log 2 * min p (1 - p) ≤ -(1 - p) * Real.log (1 - p)` (with `0 * log 0 = 0`). -/
private lemma binary_entropy_ge_log2_min {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.log 2 * min p (1 - p) ≤ -(1 - p) * Real.log (1 - p) := by
  by_cases hhalf : p ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    -- On `[0, 1/2]`, `f(x) = -(1 - x) log (1 - x) - x log 2` is concave with `f(0) = f(1/2) = 0`!
    let f : ℝ → ℝ := fun x => -(1 - x) * Real.log (1 - x) - x * Real.log 2
    have hf_deriv : ∀ x : ℝ, x < 1 → HasDerivAt f (Real.log (1 - x) + 1 - Real.log 2) x := fun x hx => by
      have h1x : 1 - x ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun t : ℝ => -(1 - t)) 1 x := by
        have h := ((hasDerivAt_id x).const_sub (1 : ℝ)).neg
        have heq : -(-(1 : ℝ)) = 1 := by ring
        rwa [heq] at h
      have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x :=
        ((hasDerivAt_id x).const_sub (1 : ℝ)).log h1x
      have hprod := hd1.mul hd2
      have hlin : HasDerivAt (fun t : ℝ => t * Real.log 2) (Real.log 2) x := by
        simpa using (hasDerivAt_id x).mul_const (Real.log 2)
      convert hprod.sub hlin using 1
      field_simp [h1x]
    -- `f'(x) = 0` at `x0 = 1 - 2 / e ∈ (0, 1/2)`; `f` increases on `[0, x0]` and decreases on `[x0, 1/2]`!
    let x0 : ℝ := 1 - 2 * Real.exp (-1)
    have hexp_bound : 2 * Real.exp (-1) < 1 := by
      have h2e : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      rw [Real.exp_neg]
      calc 2 * (Real.exp 1)⁻¹ < Real.exp 1 * (Real.exp 1)⁻¹ :=
            mul_lt_mul_of_pos_right h2e (inv_pos.mpr (Real.exp_pos 1))
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos 1).ne'
    have hexp_gt_half : (1 / 2 : ℝ) < 2 * Real.exp (-1) := by
      have hlt : Real.exp 1 < 4 := by
        have h2 : Real.log 2 > 0.6931471803 := Real.log_two_gt_d9
        have h4 : (1 : ℝ) < Real.log 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 from by norm_num, Real.log_pow]; push_cast; linarith
        exact (Real.exp_lt_exp.mpr h4).trans_eq (Real.exp_log (by norm_num))
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have hmul := mul_lt_mul_of_pos_left (inv_strictAnti₀ hpos hlt) (by norm_num : (0 : ℝ) < 2)
      linarith
    have hx0_pos : 0 < x0 := by dsimp only [x0]; linarith
    have hx0_lt : x0 < 1 / 2 := by dsimp only [x0]; linarith
    have hf0 : f 0 = 0 := by dsimp only [f]; simp
    have hf_half : f (1 / 2) = 0 := by
      dsimp only [f]
      rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ from by norm_num, Real.log_inv]; ring
    have hf_nonneg : 0 ≤ f p := by
      by_cases hpx : p ≤ x0
      · have hmono : MonotoneOn f (Set.Icc 0 x0) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 x0)
            (fun x hx => (hf_deriv x (by linarith [hx.2, hx0_lt])).continuousAt.continuousWithinAt)
            (fun x hx => (hf_deriv x (by rw [interior_Icc] at hx; linarith [hx.2, hx0_lt])).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              rw [interior_Icc] at hx
              rw [(hf_deriv x (by linarith [hx.2, hx0_lt])).deriv]
              have hle : 2 * Real.exp (-1) ≤ 1 - x := by dsimp only [x0] at hx; linarith [hx.2]
              have hlog := Real.log_le_log (by positivity) hle
              rw [Real.log_mul two_ne_zero (Real.exp_pos (-1)).ne', Real.log_exp] at hlog
              linarith)
        rw [← hf0]; exact hmono ⟨le_rfl, hx0_pos.le⟩ ⟨hp0, hpx⟩ hp0
      · push Not at hpx
        have hanti : AntitoneOn f (Set.Icc x0 (1 / 2)) :=
          antitoneOn_of_deriv_nonpos (convex_Icc x0 (1 / 2))
            (fun x hx => (hf_deriv x (by linarith [hx.2])).continuousAt.continuousWithinAt)
            (fun x hx => (hf_deriv x (by rw [interior_Icc] at hx; linarith [hx.2])).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              rw [interior_Icc] at hx
              rw [(hf_deriv x (by linarith [hx.2])).deriv]
              have hle : 1 - x ≤ 2 * Real.exp (-1) := by dsimp only [x0] at hx; linarith [hx.1]
              have hlog := Real.log_le_log (by linarith [hx.2]) hle
              rw [Real.log_mul two_ne_zero (Real.exp_pos (-1)).ne', Real.log_exp] at hlog
              linarith)
        rw [← hf_half]; exact hanti ⟨hpx.le, hhalf⟩ ⟨hx0_lt.le, le_rfl⟩ hhalf
    dsimp only [f] at hf_nonneg; linarith
  · push Not at hhalf
    rw [min_eq_right (by linarith)]
    by_cases hp1' : p = 1
    · subst hp1'; simp
    · have h1p_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 hp1']
      have hlog_le : Real.log (1 - p) ≤ -Real.log 2 := by
        rw [← Real.log_inv]
        exact Real.log_le_log h1p_pos (by linarith)
      nlinarith [h1p_pos, hlog_le]

/-- **Sharp `3 log 2` entropy bound for odd-dimensional rank-two projection resolutions of `I_{2k+1}`**:
if `D = 2 * k + 1` (`k ≥ 1`), `E_j` are rank-two orthogonal projections on `ℂ^D`
(`E_jᴴ = E_j`, `E_j * E_j = E_j`, `(E_j).trace = 2`), `p_j ∈ [0, 1]`, and `∑ j, (p_j : ℂ) • E_j = 1`,
then `3 * Real.log 2 ≤ 2 * ∑ j, (-(1 - p_j) * Real.log (1 - p_j))`. -/
theorem odd_skew_projection_majorization_entropy {k n : ℕ} (hk : 1 ≤ k)
    (p : Fin n → ℝ) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (E : Fin n → Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ)
    (hHerm : ∀ j, (E j).IsHermitian)
    (hIdem : ∀ j, E j * E j = E j)
    (hTr : ∀ j, (E j).trace = 2)
    (hSum : ∑ j : Fin n, (p j : ℂ) • E j = 1) :
    3 * Real.log 2 ≤ 2 * ∑ j : Fin n, (-(1 - p j) * Real.log (1 - p j)) := by
  classical
  -- Step 1: Total weight `∑ j, p j = k + 1 / 2`.
  have hsum_p : ∑ j : Fin n, p j = (k : ℝ) + 1 / 2 := by
    have htr := congrArg Matrix.trace hSum
    rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at htr
    simp_rw [Matrix.trace_smul, smul_eq_mul, hTr, ← Finset.sum_mul] at htr
    have hre := congrArg Complex.re htr
    rw [Complex.mul_re, Complex.re_sum] at hre
    simp_rw [Complex.ofReal_re] at hre
    have him : (2 : ℂ).im = 0 := rfl
    have hre2 : (2 : ℂ).re = 2 := rfl
    rw [him, hre2, mul_zero, sub_zero] at hre
    simp at hre
    linarith
  -- Step 2: For ANY subset `S` of size `k`, `∑ j ∈ S, p j ≤ k - 1 / 2`!
  have htop_k : ∀ S : Finset (Fin n), S.card = k → ∑ j ∈ S, p j ≤ (k : ℝ) - 1 / 2 := by
    intro S hScard
    -- Each `range (toLin' (E j))` has `finrank ℂ = 2`!
    have hdim_E : ∀ j : Fin n, Module.finrank ℂ (LinearMap.range (Matrix.toLin' (E j))) = 2 := fun j => by
      obtain ⟨U, ev, hUl, hUr, hspec⟩ := exists_spectral_decomp (hHerm j)
      have hev01 : ∀ r : Fin (2 * k + 1), ev r = 0 ∨ ev r = 1 := fun r => by
        have hid := hIdem j
        have hdiag_sq : Matrix.diagonal (fun q => (ev q : ℂ)) * Matrix.diagonal (fun q => (ev q : ℂ)) =
            Matrix.diagonal (fun q => (ev q : ℂ)) := by
          have h1 : Uᴴ * (E j * E j) * U = Uᴴ * E j * U := by rw [hid]
          have h2 : Uᴴ * E j * U = Matrix.diagonal (fun q => (ev q : ℂ)) := by
            calc Uᴴ * E j * U
                = (Uᴴ * U) * Matrix.diagonal (fun q => (ev q : ℂ)) * (Uᴴ * U) := by
                    rw [hspec]; simp only [Matrix.mul_assoc]
              _ = Matrix.diagonal (fun q => (ev q : ℂ)) := by rw [hUl, Matrix.one_mul, Matrix.mul_one]
          have h3 : Uᴴ * (E j * E j) * U =
              Matrix.diagonal (fun q => (ev q : ℂ)) * Matrix.diagonal (fun q => (ev q : ℂ)) := by
            calc Uᴴ * (E j * E j) * U
                = (Uᴴ * E j * U) * (Uᴴ * E j * U) := by
                    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
              _ = Matrix.diagonal (fun q => (ev q : ℂ)) * Matrix.diagonal (fun q => (ev q : ℂ)) := by rw [h2]
          rw [← h3, h1, h2]
        have hr := congrFun (congrFun hdiag_sq r) r
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hr
        have hr' : ev r * ev r = ev r := by exact_mod_cast hr
        rcases mul_eq_zero.mp (show ev r * (ev r - 1) = 0 by linarith) with h0 | h1
        · left; exact h0
        · right; linarith
      let ones : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun r => ev r = 1)
      have hcard_ones : ones.card = 2 := by
        have htr := hTr j
        rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul, Matrix.trace_diagonal] at htr
        have hsum_ev : ∑ r : Fin (2 * k + 1), ev r = 2 := by
          have hre := congrArg Complex.re htr; rw [Complex.re_sum] at hre; simpa using hre
        have h1 : ∑ r : Fin (2 * k + 1), ev r = (ones.card : ℝ) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => ev r = 1)]
          have hA : ∑ r ∈ ones, ev r = (ones.card : ℝ) := by
            rw [Finset.sum_congr rfl fun r hr => (Finset.mem_filter.mp hr).2, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hB : ∑ r ∈ Finset.univ.filter (fun r => ev r ≠ 1), ev r = 0 :=
            Finset.sum_eq_zero fun r hr => (hev01 r).resolve_right (Finset.mem_filter.mp hr).2
          dsimp only [ones]; rw [hA, hB, add_zero]
        exact_mod_cast (h1.symm.trans hsum_ev)
      -- `finrank (range (toLin' (E j))) = finrank (range (toLin' (diagonal ev))) = ones.card = 2`!
      have hU_unit : IsUnit U.det := isUnit_iff_ne_zero.mpr fun h0 => by
        have h1 := congrArg Matrix.det hUl
        rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1; exact one_ne_zero h1.symm
      have hUh_unit : IsUnit Uᴴ.det := isUnit_iff_ne_zero.mpr fun h0 => by
        have h1 := congrArg Matrix.det hUr
        rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1; exact one_ne_zero h1.symm
      have hr1 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (E j))) =
          Module.finrank ℂ (LinearMap.range (Matrix.toLin' (Matrix.diagonal (fun r => (ev r : ℂ))))) := by
        rw [hspec]
        have hmul_r : ∀ (A B : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ), IsUnit B.det →
            LinearMap.range (Matrix.toLin' (A * B)) = LinearMap.range (Matrix.toLin' A) := fun A B hB => by
          ext y; simp only [LinearMap.mem_range, Matrix.toLin'_apply]
          constructor
          · rintro ⟨x, rfl⟩; exact ⟨B *ᵥ x, by rw [Matrix.mulVec_mulVec]⟩
          · rintro ⟨x, rfl⟩; exact ⟨B⁻¹ *ᵥ x, by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB, Matrix.mul_one]⟩
        rw [hmul_r _ _ hUh_unit]
        have hL_inj : Function.Injective (Matrix.toLin' U) := by
          intro x y hxy
          have h1 := congrArg (Uᴴ *ᵥ ·) hxy
          simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hUl] using h1
        have hrange_eq : LinearMap.range (Matrix.toLin' (U * Matrix.diagonal (fun r => (ev r : ℂ)))) =
            Submodule.map (Matrix.toLin' U) (LinearMap.range (Matrix.toLin' (Matrix.diagonal (fun r => (ev r : ℂ))))) := by
          rw [Matrix.toLin'_mul, LinearMap.range_comp]
        rw [hrange_eq, (Submodule.equivMapOfInjective (Matrix.toLin' U) hL_inj _).finrank_eq.symm]
      rw [hr1]
      -- `range (diagonal ev) ≃ₗ (ones → ℂ)`!
      let eR : LinearMap.range (Matrix.toLin' (Matrix.diagonal (fun r => (ev r : ℂ)))) ≃ₗ[ℂ] (ones → ℂ) :=
        { toFun := fun ⟨y, _⟩ r => y r.1
          invFun := fun f => ⟨fun r => if hr : r ∈ ones then f ⟨r, hr⟩ else 0,
            ⟨fun r => if hr : r ∈ ones then f ⟨r, hr⟩ else 0, by
              ext r; simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
              by_cases hr : r ∈ ones
              · have hev1 : ev r = 1 := (Finset.mem_filter.mp hr).2
                simp [hr, hev1]
              · simp [hr]⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun ⟨y, hy⟩ => by
            obtain ⟨x, rfl⟩ := hy
            ext r; simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
            by_cases hr : r ∈ ones
            · simp [hr]
            · have hev0 : ev r = 0 := (hev01 r).resolve_right (by simpa [ones] using hr)
              simp [hr, hev0]
          right_inv := fun f => by ext ⟨r, hr⟩; simp [hr] }
      exact (LinearEquiv.finrank_eq eR).trans (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard_ones])
    -- The supremum `W = ⨆ j ∈ S, range (E j)` has `finrank W ≤ 2 * k < 2 * k + 1`!
    let W : Submodule ℂ (Fin (2 * k + 1) → ℂ) := ⨆ j ∈ S, LinearMap.range (Matrix.toLin' (E j))
    have hW_dim : Module.finrank ℂ W ≤ 2 * k := by
      have hgen : ∀ (T : Finset (Fin n)),
          Module.finrank ℂ (↥(⨆ j ∈ T, LinearMap.range (Matrix.toLin' (E j)) :
            Submodule ℂ (Fin (2 * k + 1) → ℂ))) ≤ 2 * T.card := by
        intro T
        induction T using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.card_cons]
          have hsup : (⨆ j ∈ Finset.cons a s ha, LinearMap.range (Matrix.toLin' (E j))) =
              LinearMap.range (Matrix.toLin' (E a)) ⊔ (⨆ j ∈ s, LinearMap.range (Matrix.toLin' (E j))) := by
            rw [Finset.cons_eq_insert, Finset.iSup_insert]
          rw [hsup]
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (Matrix.toLin' (E a)))
            (⨆ j ∈ s, LinearMap.range (Matrix.toLin' (E j)))
          have h2 := hdim_E a
          omega
      simpa [W, hScard] using hgen S
    -- Directly construct nonzero vector `u0` with `∀ w ∈ W, star w ⬝ᵥ u0 = 0`!
    let r := Module.finrank ℂ W
    let bW := Module.finBasis ℂ W
    let BmatW : Matrix (Fin (2 * k + 1)) (Fin r) ℂ := Matrix.of fun p c => (bW c : Fin (2 * k + 1) → ℂ) p
    have hBmatW_range : LinearMap.range (Matrix.toLin' BmatW) = W := by
      apply le_antisymm
      · rintro y ⟨c, rfl⟩
        have hdecomp : Matrix.toLin' BmatW c = ∑ j : Fin r, c j • (bW j : Fin (2 * k + 1) → ℂ) := by
          ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, BmatW, mul_comm]
        rw [hdecomp]
        exact Submodule.sum_mem W fun j _ => W.smul_mem (c j) (bW j).2
      · intro w hw
        refine ⟨fun j => bW.repr ⟨w, hw⟩ j, ?_⟩
        ext p
        have hsum := bW.sum_repr ⟨w, hw⟩
        have hval := congrArg (fun x : W => (x : Fin (2 * k + 1) → ℂ) p) hsum
        simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul] at hval
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, BmatW, mul_comm] using hval
    let M : Matrix (Fin r) (Fin (2 * k + 1)) ℂ := BmatWᴴ
    have hker_ne : LinearMap.ker (Matrix.toLin' M) ≠ ⊥ := by
      intro hbot
      have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' M)
      rw [hbot, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
      have hle : Module.finrank ℂ (LinearMap.range (Matrix.toLin' M)) ≤ r := by
        simpa using Submodule.finrank_le (LinearMap.range (Matrix.toLin' M))
      omega
    obtain ⟨u0, hu0_ker, hu0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hu0_orth : ∀ w ∈ W, star w ⬝ᵥ u0 = 0 := fun w hw => by
      rw [← hBmatW_range] at hw
      obtain ⟨c, rfl⟩ := hw
      have hM0 : BmatWᴴ *ᵥ u0 = 0 := hu0_ker
      calc star (Matrix.toLin' BmatW c) ⬝ᵥ u0
          = star c ⬝ᵥ (BmatWᴴ *ᵥ u0) := by
              rw [Matrix.toLin'_apply]
              simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
                Complex.star_def, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = 0 := by rw [hM0, dotProduct_zero]
    have hu0_norm_pos : 0 < (star u0 ⬝ᵥ u0).re := by
      rw [re_dotProduct_star_self]
      obtain ⟨q, hq⟩ := Function.ne_iff.mp hu0_ne
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨q, Finset.mem_univ q, sq_pos_of_pos (norm_pos_iff.mpr hq)⟩
    have hEu_zero : ∀ j ∈ S, E j *ᵥ u0 = 0 := fun j hj => by
      have hmem : E j *ᵥ u0 ∈ W :=
        Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨u0, rfl⟩)
      have h0 := hu0_orth (E j *ᵥ u0) hmem
      have hnorm0 : (star (E j *ᵥ u0) ⬝ᵥ (E j *ᵥ u0)).re = 0 := by
        have hsym : star (E j *ᵥ u0) ⬝ᵥ u0 = star u0 ⬝ᵥ ((E j)ᴴ *ᵥ u0) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
            Complex.star_def, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        have heq : star (E j *ᵥ u0) ⬝ᵥ (E j *ᵥ u0) = star (E j *ᵥ u0) ⬝ᵥ u0 := by
          calc star (E j *ᵥ u0) ⬝ᵥ (E j *ᵥ u0)
              = star u0 ⬝ᵥ (((E j)ᴴ * E j) *ᵥ u0) := by rw [← dotProduct_conjTranspose_mul_self]
            _ = star u0 ⬝ᵥ (E j *ᵥ u0) := by rw [(hHerm j).eq, hIdem j]
            _ = star (E j *ᵥ u0) ⬝ᵥ u0 := by rw [hsym, (hHerm j).eq]
        rw [heq, h0, Complex.zero_re]
      rw [re_dotProduct_star_self] at hnorm0
      ext q
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hnorm0 q (Finset.mem_univ q)))
    -- Every `E j` is a projection so `0 ≤ Re ⟨u0, E j u0⟩ ≤ Re ⟨u0, u0⟩`!
    have hEj_le : ∀ j : Fin n, (star u0 ⬝ᵥ E j *ᵥ u0).re ≤ (star u0 ⬝ᵥ u0).re := fun j => by
      have hdiff : (star u0 ⬝ᵥ u0).re - (star u0 ⬝ᵥ E j *ᵥ u0).re =
          (star ((1 - E j) *ᵥ u0) ⬝ᵥ ((1 - E j) *ᵥ u0)).re := by
        have h1 : (1 - E j)ᴴ * (1 - E j) = 1 - E j := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (hHerm j).eq, Matrix.sub_mul,
            Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hIdem j]
          abel
        rw [← dotProduct_conjTranspose_mul_self, h1, Matrix.sub_mulVec, Matrix.one_mulVec,
          dotProduct_sub, Complex.sub_re]
      have hnn : 0 ≤ (star ((1 - E j) *ᵥ u0) ⬝ᵥ ((1 - E j) *ᵥ u0)).re := by
        rw [re_dotProduct_star_self]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hsum_u0 : (star u0 ⬝ᵥ u0).re = ∑ j : Fin n, p j * (star u0 ⬝ᵥ E j *ᵥ u0).re := by
      have h1 := congrArg (fun M : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ => (star u0 ⬝ᵥ M *ᵥ u0).re) hSum
      rw [Matrix.one_mulVec, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have htail : (star u0 ⬝ᵥ u0).re ≤ (∑ j ∈ Sᶜ, p j) * (star u0 ⬝ᵥ u0).re := by
      have hS0 : ∑ j ∈ S, p j * (star u0 ⬝ᵥ E j *ᵥ u0).re = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [hEu_zero j hj, dotProduct_zero, Complex.zero_re, mul_zero]
      calc (star u0 ⬝ᵥ u0).re
          = ∑ j : Fin n, p j * (star u0 ⬝ᵥ E j *ᵥ u0).re := hsum_u0
        _ = ∑ j ∈ S, p j * (star u0 ⬝ᵥ E j *ᵥ u0).re + ∑ j ∈ Sᶜ, p j * (star u0 ⬝ᵥ E j *ᵥ u0).re :=
              (Finset.sum_add_sum_compl S _).symm
        _ = ∑ j ∈ Sᶜ, p j * (star u0 ⬝ᵥ E j *ᵥ u0).re := by rw [hS0, zero_add]
        _ ≤ ∑ j ∈ Sᶜ, p j * (star u0 ⬝ᵥ u0).re :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hEj_le j) (hp0 j)
        _ = (∑ j ∈ Sᶜ, p j) * (star u0 ⬝ᵥ u0).re := (Finset.sum_mul _ _ _).symm
    have hcomp_ge1 : 1 ≤ ∑ j ∈ Sᶜ, p j := by nlinarith [htail, hu0_norm_pos]
    have hsplit_p : ∑ j ∈ S, p j + ∑ j ∈ Sᶜ, p j = (k : ℝ) + 1 / 2 := by
      rw [Finset.sum_add_sum_compl, hsum_p]
    linarith
  -- Step 3: For ANY subset `S` of size `k + 1`, `∑ j ∈ S, p j ≤ k` (via `V Vᴴ ≤ I` and unit `a ∈ ker V`)!
  have htop_k1 : ∀ S : Finset (Fin n), S.card = k + 1 → ∑ j ∈ S, p j ≤ (k : ℝ) := by
    intro S hScard
    -- For each `j ∈ S`, extract two orthonormal vectors `v0 j, v1 j` spanning `E j` (`E j = v0 v0ᴴ + v1 v1ᴴ`)!
    have hex_onb : ∀ j : Fin n, ∃ (v : Fin 2 → Fin (2 * k + 1) → ℂ),
        (∀ a b : Fin 2, star (v a) ⬝ᵥ v b = if a = b then 1 else 0) ∧
        ∀ x : Fin (2 * k + 1) → ℂ, E j *ᵥ x = ∑ a : Fin 2, (star (v a) ⬝ᵥ x) • v a := fun j => by
      obtain ⟨U, ev, hUl, hUr, hspec⟩ := exists_spectral_decomp (hHerm j)
      have hev01 : ∀ r : Fin (2 * k + 1), ev r = 0 ∨ ev r = 1 := fun r => by
        have h2 : Uᴴ * E j * U = Matrix.diagonal (fun q => (ev q : ℂ)) := by
          calc Uᴴ * E j * U = (Uᴴ * U) * Matrix.diagonal (fun q => (ev q : ℂ)) * (Uᴴ * U) := by
                rw [hspec]; simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal (fun q => (ev q : ℂ)) := by rw [hUl, Matrix.one_mul, Matrix.mul_one]
        have hdiag_sq : Matrix.diagonal (fun q => (ev q : ℂ)) * Matrix.diagonal (fun q => (ev q : ℂ)) =
            Matrix.diagonal (fun q => (ev q : ℂ)) := by
          calc Matrix.diagonal (fun q => (ev q : ℂ)) * Matrix.diagonal (fun q => (ev q : ℂ))
              = (Uᴴ * E j * U) * (Uᴴ * E j * U) := by rw [h2]
            _ = Uᴴ * E j * (U * Uᴴ) * E j * U := by simp only [Matrix.mul_assoc]
            _ = Uᴴ * (E j * E j) * U := by rw [hUr, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal (fun q => (ev q : ℂ)) := by rw [hIdem j, h2]
        have hr := congrFun (congrFun hdiag_sq r) r
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hr
        have hr' : ev r * ev r = ev r := by exact_mod_cast hr
        rcases mul_eq_zero.mp (show ev r * (ev r - 1) = 0 by linarith) with h0 | h1
        · left; exact h0
        · right; linarith
      let ones : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun r => ev r = 1)
      have hcard_ones : ones.card = 2 := by
        have htr := hTr j
        rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul, Matrix.trace_diagonal] at htr
        have hsum_ev : ∑ r : Fin (2 * k + 1), ev r = 2 := by
          have hre := congrArg Complex.re htr; rw [Complex.re_sum] at hre; simpa using hre
        have h1 : ∑ r : Fin (2 * k + 1), ev r = (ones.card : ℝ) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => ev r = 1)]
          have hA : ∑ r ∈ ones, ev r = (ones.card : ℝ) := by
            rw [Finset.sum_congr rfl fun r hr => (Finset.mem_filter.mp hr).2, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hB : ∑ r ∈ Finset.univ.filter (fun r => ev r ≠ 1), ev r = 0 :=
            Finset.sum_eq_zero fun r hr => (hev01 r).resolve_right (Finset.mem_filter.mp hr).2
          dsimp only [ones]; rw [hA, hB, add_zero]
        exact_mod_cast (h1.symm.trans hsum_ev)
      obtain ⟨e2⟩ := Fintype.truncEquivFinOfCardEq (show Fintype.card ones = 2 by rw [Fintype.card_coe, hcard_ones])
      let v : Fin 2 → Fin (2 * k + 1) → ℂ := fun a r => U r (e2.symm a).1
      refine ⟨v, fun a b => ?_, fun x => ?_⟩
      · have h := congrFun (congrFun hUl (e2.symm a).1) (e2.symm b).1
        simpa [v, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Matrix.one_apply,
          Subtype.ext_iff, Equiv.apply_eq_iff_eq] using h
      · ext r
        rw [hspec]
        have hLHS_r : ((U * Matrix.diagonal (fun q => (ev q : ℂ)) * Uᴴ) *ᵥ x) r =
            ∑ q : Fin (2 * k + 1), (∑ c : Fin (2 * k + 1), U r c * (ev c : ℂ) * star (U q c)) * x q := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun q _ => ?_
          congr 1
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
        rw [hLHS_r]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hrew : ∑ q : Fin (2 * k + 1), (∑ c : Fin (2 * k + 1), U r c * (ev c : ℂ) * star (U q c)) * x q =
            ∑ c : Fin (2 * k + 1), (ev c : ℂ) * (∑ q : Fin (2 * k + 1), star (U q c) * x q) * U r c := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => by ring
        rw [hrew]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c => ev c = 1)]
        have hB : ∑ c ∈ Finset.univ.filter (fun c => ev c ≠ 1),
            (ev c : ℂ) * (∑ q : Fin (2 * k + 1), star (U q c) * x q) * U r c = 0 :=
          Finset.sum_eq_zero fun c hc => by
            have h0 : ev c = 0 := (hev01 c).resolve_right (Finset.mem_filter.mp hc).2
            simp [h0]
        rw [hB, add_zero]
        have hA : ∑ c ∈ ones, (ev c : ℂ) * (∑ q : Fin (2 * k + 1), star (U q c) * x q) * U r c =
            ∑ c : ones, (∑ q : Fin (2 * k + 1), star (U q c.1) * x q) * U r c.1 := by
          rw [← Finset.sum_coe_sort ones]
          refine Finset.sum_congr rfl fun c _ => by
            have h1 : ev c.1 = 1 := (Finset.mem_filter.mp c.2).2
            simp [h1]
        change (∑ c ∈ ones, (ev c : ℂ) * (∑ q : Fin (2 * k + 1), star (U q c) * x q) * U r c) = _
        rw [hA, ← e2.symm.sum_comp]
        refine Finset.sum_congr rfl fun a _ => by simp [v, dotProduct, Pi.star_apply]
    choose v hv_onb hv_proj using hex_onb
    -- Assemble `V : Matrix (Fin (2k+1)) (S × Fin 2) ℂ` with column `(j, a)` = `√(p j) • v j a`!
    let V : Matrix (Fin (2 * k + 1)) (S × Fin 2) ℂ :=
      Matrix.of fun r ja => ((Real.sqrt (p ja.1.1) : ℝ) : ℂ) * v ja.1.1 ja.2 r
    -- Check `V * Vᴴ = ∑ j ∈ S, (p j : ℂ) • E j`, hence `⟨y, V Vᴴ y⟩ ≤ ⟨y, y⟩`!
    have hVVh_le : ∀ y : Fin (2 * k + 1) → ℂ, (star (Vᴴ *ᵥ y) ⬝ᵥ (Vᴴ *ᵥ y)).re ≤ (star y ⬝ᵥ y).re := fun y => by
      have heq : (star (Vᴴ *ᵥ y) ⬝ᵥ (Vᴴ *ᵥ y)).re = ∑ j ∈ S, p j * (star y ⬝ᵥ E j *ᵥ y).re := by
        have h1' : star (Vᴴ *ᵥ y) ⬝ᵥ (Vᴴ *ᵥ y) =
            ∑ j ∈ S, ((p j : ℝ) : ℂ) * (star y ⬝ᵥ E j *ᵥ y) := by
          have h2 : star (Vᴴ *ᵥ y) ⬝ᵥ (Vᴴ *ᵥ y) = ∑ ja : S × Fin 2, star ((Vᴴ *ᵥ y) ja) * (Vᴴ *ᵥ y) ja := rfl
          rw [h2, Fintype.sum_prod_type, ← Finset.sum_attach S]
          change ∑ j ∈ S.attach, ∑ a : Fin 2, star ((Vᴴ *ᵥ y) (j, a)) * (Vᴴ *ᵥ y) (j, a) =
            ∑ j ∈ S.attach, ((p j.1 : ℝ) : ℂ) * (star y ⬝ᵥ E j.1 *ᵥ y)
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hv_proj j.1 y, dotProduct_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hval : (Vᴴ *ᵥ y) (j, a) = ((Real.sqrt (p j.1) : ℝ) : ℂ) * (star (v j.1 a) ⬝ᵥ y) := by
            simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, V, Matrix.of_apply,
              Pi.star_apply, map_mul, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [hval, star_mul', Complex.star_def, Complex.conj_ofReal, dotProduct_smul, smul_eq_mul]
          have hsq : ((Real.sqrt (p j.1) : ℝ) : ℂ) * ((Real.sqrt (p j.1) : ℝ) : ℂ) = (p j.1 : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp0 j.1)]
          have hconj_dot : star (star (v j.1 a) ⬝ᵥ y) = star y ⬝ᵥ v j.1 a := by
            simp only [dotProduct, Pi.star_apply, map_sum, map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
          calc ((Real.sqrt (p j.1) : ℝ) : ℂ) * star (star (v j.1 a) ⬝ᵥ y) *
                (((Real.sqrt (p j.1) : ℝ) : ℂ) * (star (v j.1 a) ⬝ᵥ y))
              = (((Real.sqrt (p j.1) : ℝ) : ℂ) * ((Real.sqrt (p j.1) : ℝ) : ℂ)) *
                ((star (v j.1 a) ⬝ᵥ y) * star (star (v j.1 a) ⬝ᵥ y)) := by ring
            _ = (p j.1 : ℂ) * ((star (v j.1 a) ⬝ᵥ y) * (star y ⬝ᵥ v j.1 a)) := by rw [hsq, hconj_dot]
        rw [h1', Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _
      rw [heq]
      have htot := congrArg (fun M : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℂ => (star y ⬝ᵥ M *ᵥ y).re) hSum
      rw [Matrix.one_mulVec, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum] at htot
      rw [← htot]
      have hnn : ∀ j : Fin n, 0 ≤ p j * (star y ⬝ᵥ E j *ᵥ y).re := fun j => by
        refine mul_nonneg (hp0 j) ?_
        have h2 : (star y ⬝ᵥ E j *ᵥ y).re = (star (E j *ᵥ y) ⬝ᵥ (E j *ᵥ y)).re := by
          rw [← dotProduct_conjTranspose_mul_self, (hHerm j).eq, hIdem j]
        rw [h2, re_dotProduct_star_self]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hrew_tot : ∑ j : Fin n, (star y ⬝ᵥ ((p j : ℂ) • E j) *ᵥ y).re =
          ∑ j : Fin n, p j * (star y ⬝ᵥ E j *ᵥ y).re :=
        Finset.sum_congr rfl fun j _ => by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      rw [hrew_tot]
      exact Finset.sum_le_univ_sum_of_nonneg hnn
    -- Deduce `‖V *ᵥ x‖^2 ≤ ‖x‖^2` for every `x : S × Fin 2 → ℂ` by Cauchy–Schwarz!
    have hV_contr : ∀ x : S × Fin 2 → ℂ, (star (V *ᵥ x) ⬝ᵥ (V *ᵥ x)).re ≤ (star x ⬝ᵥ x).re := fun x => by
      set y := V *ᵥ x
      have hy_nn : 0 ≤ (star y ⬝ᵥ y).re := by
        rw [re_dotProduct_star_self]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hx_nn : 0 ≤ (star x ⬝ᵥ x).re := by
        rw [re_dotProduct_star_self_gen]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      by_cases hy0 : (star y ⬝ᵥ y).re = 0
      · linarith
      · have hy_pos : 0 < (star y ⬝ᵥ y).re := lt_of_le_of_ne hy_nn (Ne.symm hy0)
        have hdot_eq : star y ⬝ᵥ y = star (Vᴴ *ᵥ y) ⬝ᵥ x := by
          calc star y ⬝ᵥ y = star y ⬝ᵥ (V *ᵥ x) := rfl
            _ = ∑ r : Fin (2 * k + 1), ∑ ja : S × Fin 2, star (y r) * (V r ja * x ja) := by
                  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
            _ = ∑ ja : S × Fin 2, ∑ r : Fin (2 * k + 1), star (star (V r ja) * y r) * x ja := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun ja _ => Finset.sum_congr rfl fun r _ => by
                    simp only [Complex.star_def, map_mul, Complex.conj_conj]; ring
            _ = star (Vᴴ *ᵥ y) ⬝ᵥ x := by
                  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
                    Complex.star_def, map_sum, Finset.sum_mul]
        have hcs : ((star y ⬝ᵥ y).re) ^ 2 ≤ (star (Vᴴ *ᵥ y) ⬝ᵥ (Vᴴ *ᵥ y)).re * (star x ⬝ᵥ x).re := by
          have h1 : (star y ⬝ᵥ y).re ≤ ‖star (Vᴴ *ᵥ y) ⬝ᵥ x‖ := by
            rw [hdot_eq]; exact Complex.re_le_norm _
          have h2 : ‖star (Vᴴ *ᵥ y) ⬝ᵥ x‖ ^ 2 ≤ (star (Vᴴ *ᵥ y) ⬝ᵥ (Vᴴ *ᵥ y)).re * (star x ⬝ᵥ x).re := by
            have htri : ‖star (Vᴴ *ᵥ y) ⬝ᵥ x‖ ≤ ∑ ja : S × Fin 2, ‖(Vᴴ *ᵥ y) ja‖ * ‖x ja‖ := by
              calc ‖∑ ja : S × Fin 2, star ((Vᴴ *ᵥ y) ja) * x ja‖
                  ≤ ∑ ja : S × Fin 2, ‖star ((Vᴴ *ᵥ y) ja) * x ja‖ := norm_sum_le _ _
                _ = ∑ ja : S × Fin 2, ‖(Vᴴ *ᵥ y) ja‖ * ‖x ja‖ :=
                      Finset.sum_congr rfl fun ja _ => by rw [norm_mul, norm_star]
            have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
              (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ja => ‖(Vᴴ *ᵥ y) ja‖) (fun ja => ‖x ja‖))
            rwa [← re_dotProduct_star_self_gen, ← re_dotProduct_star_self_gen] at hsq
          exact (pow_le_pow_left₀ hy_nn h1 2).trans h2
        have h3 := hcs.trans (mul_le_mul_of_nonneg_right (hVVh_le y) hx_nn)
        nlinarith [hy_pos, h3]
    -- Since `|S × Fin 2| = 2(k + 1) > 2k + 1`, `ker (toLin' V) ≠ ⊥`; pick `a ≠ 0` with `V *ᵥ a = 0`!
    have hkerV_ne : LinearMap.ker (Matrix.toLin' V) ≠ ⊥ := by
      intro hbot
      have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' V)
      rw [hbot, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
        Fintype.card_coe, Fintype.card_fin, hScard] at hrn
      have hle : Module.finrank ℂ (LinearMap.range (Matrix.toLin' V)) ≤ 2 * k + 1 := by
        simpa using Submodule.finrank_le (LinearMap.range (Matrix.toLin' V))
      omega
    obtain ⟨a, ha_ker, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerV_ne
    have hVa : V *ᵥ a = 0 := ha_ker
    have ha_norm_pos : 0 < (star a ⬝ᵥ a).re := by
      rw [re_dotProduct_star_self_gen]
      obtain ⟨ja, hja⟩ := Function.ne_iff.mp ha_ne
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨ja, Finset.mem_univ ja, sq_pos_of_pos (norm_pos_iff.mpr hja)⟩
    -- For each `j ∈ S`, let `z` be `a` restricted to block `j`; by PSD Cauchy–Schwarz for `I - Vᴴ V`,
    -- `‖a_j‖^2 ≤ (1 - p j) * ‖a‖^2`!
    have hblock_le : ∀ j : S,
        (∑ b : Fin 2, ‖a (j, b)‖ ^ 2) ≤ (1 - p j.1) * (star a ⬝ᵥ a).re := fun j => by
      let z : S × Fin 2 → ℂ := fun jb => if jb.1 = j then a jb else 0
      set nj : ℝ := ∑ b : Fin 2, ‖a (j, b)‖ ^ 2
      have hnj_nn : 0 ≤ nj := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hz_norm : (star z ⬝ᵥ z).re = nj := by
        rw [re_dotProduct_star_self_gen, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun b _ => by simp [z]
        · intro j' _ hj'; exact Finset.sum_eq_zero fun b _ => by simp [z, hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      have hza_dot : (star z ⬝ᵥ a).re = nj := by
        rw [dotProduct, Complex.re_sum, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun b _ => by
            change (star (if j = j then a (j, b) else 0) * a (j, b)).re = ‖a (j, b)‖ ^ 2
            rw [if_pos rfl, Complex.star_def, re_conj_mul_self]
        · intro j' _ hj'; exact Finset.sum_eq_zero fun b _ => by simp [z, hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      have hVz_norm : (star (V *ᵥ z) ⬝ᵥ (V *ᵥ z)).re = p j.1 * nj := by
        have hVz_eq : V *ᵥ z = ∑ b : Fin 2, (((Real.sqrt (p j.1) : ℝ) : ℂ) * a (j, b)) • v j.1 b := by
          ext r
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single j]
          · refine Finset.sum_congr rfl fun b _ => by simp [V, z]; ring
          · intro j' _ hj'; exact Finset.sum_eq_zero fun b _ => by simp [z, hj']
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hVz_eq, dotProduct_sum]
        have h1 : ∑ b : Fin 2, star (∑ b' : Fin 2, (((Real.sqrt (p j.1) : ℝ) : ℂ) * a (j, b')) • v j.1 b') ⬝ᵥ
            ((((Real.sqrt (p j.1) : ℝ) : ℂ) * a (j, b)) • v j.1 b) =
            (p j.1 : ℂ) * ∑ b : Fin 2, star (a (j, b)) * a (j, b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [star_sum, sum_dotProduct, Finset.sum_eq_single b]
          · rw [star_smul, smul_dotProduct, dotProduct_smul, hv_onb j.1 b b, if_pos rfl,
              smul_eq_mul, smul_eq_mul, mul_one, star_mul', Complex.star_def, Complex.conj_ofReal]
            have hsq : ((Real.sqrt (p j.1) : ℝ) : ℂ) * ((Real.sqrt (p j.1) : ℝ) : ℂ) = (p j.1 : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp0 j.1)]
            calc ((Real.sqrt (p j.1) : ℝ) : ℂ) * star (a (j, b)) *
                  (((Real.sqrt (p j.1) : ℝ) : ℂ) * a (j, b))
                = (((Real.sqrt (p j.1) : ℝ) : ℂ) * ((Real.sqrt (p j.1) : ℝ) : ℂ)) *
                  (star (a (j, b)) * a (j, b)) := by ring
              _ = (p j.1 : ℂ) * (star (a (j, b)) * a (j, b)) := by rw [hsq]
          · intro b' _ hb'
            rw [star_smul, smul_dotProduct, dotProduct_smul, hv_onb j.1 b' b, if_neg hb',
              smul_zero, smul_zero]
          · intro h; exact absurd (Finset.mem_univ b) h
        rw [h1, Complex.re_ofReal_mul, Complex.re_sum]
        congr 1; refine Finset.sum_congr rfl fun b _ => by rw [Complex.star_def, re_conj_mul_self]
      -- Quadratic discriminant of `0 ≤ ⟨z - t a, (I - Vᴴ V)(z - t a)⟩` for real `t`!
      have hquad : ∀ t : ℝ, 0 ≤ (1 - p j.1) * nj - 2 * t * nj + t ^ 2 * (star a ⬝ᵥ a).re := fun t => by
        let w : S × Fin 2 → ℂ := z - (t : ℂ) • a
        have hVw : V *ᵥ w = V *ᵥ z := by
          dsimp only [w]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hVa, smul_zero, sub_zero]
        have hnonneg : 0 ≤ (star w ⬝ᵥ w).re - (star (V *ᵥ w) ⬝ᵥ (V *ᵥ w)).re := sub_nonneg.mpr (hV_contr w)
        have hww : (star w ⬝ᵥ w).re = nj - 2 * t * nj + t ^ 2 * (star a ⬝ᵥ a).re := by
          dsimp only [w]
          rw [star_sub, star_smul, Complex.star_def, Complex.conj_ofReal, sub_dotProduct,
            dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_dotProduct,
            dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            Complex.sub_re, Complex.sub_re, Complex.sub_re, hz_norm,
            Complex.re_ofReal_mul, hza_dot, Complex.re_ofReal_mul,
            show (star a ⬝ᵥ z).re = (star z ⬝ᵥ a).re from by
              have hc : star (star z ⬝ᵥ a) = star a ⬝ᵥ z := by
                simp only [dotProduct, Pi.star_apply, map_sum, map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
              rw [← hc, Complex.star_def, Complex.conj_re],
            hza_dot, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
          ring
        rw [hww, hVw, hVz_norm] at hnonneg
        linarith
      -- Plug in `t = nj / (star a ⬝ᵥ a).re`!
      have hspec_t := hquad (nj / (star a ⬝ᵥ a).re)
      by_cases hnj0 : nj = 0
      · rw [hnj0]; exact mul_nonneg (by linarith [hp1 j.1]) ha_norm_pos.le
      · have hnj_pos : 0 < nj := lt_of_le_of_ne hnj_nn (Ne.symm hnj0)
        have h1 : (nj / (star a ⬝ᵥ a).re) ^ 2 * (star a ⬝ᵥ a).re = nj ^ 2 / (star a ⬝ᵥ a).re := by
          field_simp [ha_norm_pos.ne']
        have h2 : 2 * (nj / (star a ⬝ᵥ a).re) * nj = 2 * (nj ^ 2 / (star a ⬝ᵥ a).re) := by ring
        rw [h1, h2] at hspec_t
        have h3 : nj ^ 2 / (star a ⬝ᵥ a).re ≤ (1 - p j.1) * nj := by linarith
        have h4 := (div_le_iff₀ ha_norm_pos).mp h3
        nlinarith [hnj_pos, h4]
    have hsum_blk := Finset.sum_le_sum (s := (Finset.univ : Finset S)) fun j _ => hblock_le j
    have hLHS_blk : ∑ j : S, ∑ b : Fin 2, ‖a (j, b)‖ ^ 2 = (star a ⬝ᵥ a).re := by
      rw [re_dotProduct_star_self_gen, Fintype.sum_prod_type]
    have hRHS_blk : ∑ j : S, (1 - p j.1) * (star a ⬝ᵥ a).re =
        (((k : ℝ) + 1) - ∑ j ∈ S, p j) * (star a ⬝ᵥ a).re := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, hScard, nsmul_eq_mul, mul_one, Finset.sum_coe_sort S]
      push_cast; ring
    rw [hLHS_blk, hRHS_blk] at hsum_blk
    nlinarith [ha_norm_pos, hsum_blk]
  -- Step 4: Combine `binary_entropy_ge_log2_min` with the 4-case check on `S := {j | 1 / 2 ≤ p j}`!
  let S : Finset (Fin n) := Finset.univ.filter (fun j => (1 / 2 : ℝ) ≤ p j)
  have hmin_sum : ∑ j : Fin n, min (p j) (1 - p j) =
      (S.card : ℝ) + ((k : ℝ) + 1 / 2) - 2 * ∑ j ∈ S, p j := by
    rw [← Finset.sum_add_sum_compl S]
    have h1 : ∑ j ∈ S, min (p j) (1 - p j) = (S.card : ℝ) - ∑ j ∈ S, p j := by
      have hterm : ∀ j ∈ S, min (p j) (1 - p j) = 1 - p j := fun j hj =>
        min_eq_right (by linarith [(Finset.mem_filter.mp hj).2])
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ j ∈ Sᶜ, min (p j) (1 - p j) = ((k : ℝ) + 1 / 2) - ∑ j ∈ S, p j := by
      have hterm : ∀ j ∈ Sᶜ, min (p j) (1 - p j) = p j := fun j hj => by
        have hnot : ¬ (1 / 2 : ℝ) ≤ p j := by simpa [S] using hj
        exact min_eq_left (by linarith)
      rw [Finset.sum_congr rfl hterm]
      have := Finset.sum_add_sum_compl S p
      linarith [hsum_p]
    rw [h1, h2]; ring
  have hmin_ge : (3 / 2 : ℝ) ≤ ∑ j : Fin n, min (p j) (1 - p j) := by
    rw [hmin_sum]
    by_cases hc1 : S.card ≤ k - 1
    · have hle : ∑ j ∈ S, p j ≤ (S.card : ℝ) := by
        calc ∑ j ∈ S, p j ≤ ∑ _j ∈ S, (1 : ℝ) := Finset.sum_le_sum fun j _ => hp1 j
          _ = (S.card : ℝ) := by simp
      have hcr : (S.card : ℝ) ≤ (k : ℝ) - 1 := by
        have hnat : S.card + 1 ≤ k := by omega
        have hreal : (S.card : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
        linarith
      linarith
    · by_cases hc2 : S.card = k
      · have hle := htop_k S hc2
        rw [hc2]; linarith
      · by_cases hc3 : S.card = k + 1
        · have hle := htop_k1 S hc3
          rw [hc3]; push_cast; linarith
        · have hc4 : k + 2 ≤ S.card := by omega
          have hle : ∑ j ∈ S, p j ≤ (k : ℝ) + 1 / 2 := by
            rw [← hsum_p]; exact Finset.sum_le_univ_sum_of_nonneg hp0
          have hcr : (k : ℝ) + 2 ≤ (S.card : ℝ) := by exact_mod_cast hc4
          linarith
  have hent := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun j _ =>
    binary_entropy_ge_log2_min (hp0 j) (hp1 j)
  rw [← Finset.mul_sum] at hent
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith [hmin_ge, hent, hlog2_nn]

set_option maxHeartbeats 800000 in
/-- Every full, identically singular `3 × 3` complex matrix tuple is strictly full. -/
private lemma dim3_singular_isStrictlyFull {m : ℕ}
    (B : Fin m → Matrix (Fin 3) (Fin 3) ℂ)
    (hfull : IsFull B)
    (hsing : ∀ z : Fin m → ℂ, (∑ i : Fin m, z i • B i).det = 0) :
    IsStrictlyFull B := by
  classical
  refine ⟨hfull, fun U hU_bot hU_top => ?_⟩
  by_contra hle; push Not at hle
  have htight : Module.finrank ℂ (imageSpan B U) = Module.finrank ℂ U := by
    have := hfull U; omega
  obtain ⟨D₁, D₂, hDsum, hD₁, hD₂, P, Q, A1, Cblk, A2, hP, hQ, hblock, hA1_full, hA2_full⟩ :=
    block_upper_triangular_of_tight hfull U hU_bot hU_top htight
  have hex_nonsing_le2 : ∀ {d : ℕ} (hd : d = 1 ∨ d = 2) (C : Fin m → Matrix (Fin d) (Fin d) ℂ),
      IsFull C → ∃ z : Fin m → ℂ, (∑ i : Fin m, z i • C i).det ≠ 0 := by
    intro d hd C hCfull
    rcases hd with rfl | rfl
    · have hne : ∃ i : Fin m, C i 0 0 ≠ 0 := by
        by_contra hall; push Not at hall
        have hbot : imageSpan C ⊤ = ⊥ :=
          le_bot_iff.mp (iSup_le fun i => by
            rintro y ⟨x, _, rfl⟩; rw [Submodule.mem_bot]
            ext p; fin_cases p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hall i])
        have := hCfull ⊤
        rw [hbot, finrank_bot, finrank_top, Module.finrank_fin_fun] at this; omega
      obtain ⟨i0, hi0⟩ := hne
      refine ⟨Pi.single i0 1, ?_⟩
      rw [Finset.sum_eq_single i0 (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i0) h)]
      simp [Matrix.det_fin_one, hi0]
    · by_contra hall; push Not at hall
      have hne0 : ∃ i0 : Fin m, C i0 ≠ 0 := by
        by_contra h0; push Not at h0
        have hbot : imageSpan C ⊤ = ⊥ :=
          le_bot_iff.mp (iSup_le fun i => by
            rintro y ⟨x, _, rfl⟩; rw [Submodule.mem_bot, h0 i]; simp)
        have := hCfull ⊤
        rw [hbot, finrank_bot, finrank_top, Module.finrank_fin_fun] at this; omega
      obtain ⟨i0, hi0⟩ := hne0
      have hdet_i0 : (C i0).det = 0 := by
        have := hall (Pi.single i0 1)
        rwa [Finset.sum_eq_single i0 (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i0) h),
          Pi.single_eq_same, one_smul] at this
      have hker_ne : LinearMap.ker (Matrix.toLin' (C i0)) ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective (Matrix.toLin' (C i0)) := LinearMap.ker_eq_bot.mp hbot
        have hunit : IsUnit (C i0).det := by
          have hsurj : Function.Surjective (Matrix.toLin' (C i0)) :=
            LinearMap.injective_iff_surjective.mp hinj
          obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hsurj)
          have hmul : C i0 * LinearMap.toMatrix' g = 1 := by
            apply Matrix.toLin'.injective
            rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact hg
          have hd1 := congrArg Matrix.det hmul
          rw [Matrix.det_mul, Matrix.det_one] at hd1
          exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hd1)
        exact hunit.ne_zero hdet_i0
      obtain ⟨k0, hk0_mem, hk0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hex_v0 : ∃ v0 : Fin 2 → ℂ, C i0 *ᵥ v0 ≠ 0 := by
        by_contra h0; push Not at h0
        apply hi0; ext r c
        have := congrFun (h0 (Pi.single c 1)) r
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] using this
      obtain ⟨v0, hv0⟩ := hex_v0
      let w0 : Fin 2 → ℂ := C i0 *ᵥ v0
      obtain ⟨w1, hw1_ind⟩ : ∃ w1 : Fin 2 → ℂ, (Matrix.of ![w0, w1])ᵀ.det ≠ 0 := by
        by_cases h0 : w0 0 ≠ 0
        · refine ⟨![0, 1], ?_⟩; simp [Matrix.det_fin_two, h0]
        · push Not at h0
          have h1 : w0 1 ≠ 0 := fun h1 => hv0 (by ext r; fin_cases r <;> simp [w0, h0, h1])
          refine ⟨![1, 0], ?_⟩; simp [Matrix.det_fin_two, h1]
      let S : Matrix (Fin 2) (Fin 2) ℂ := (Matrix.of ![v0, k0])ᵀ
      have hS_det : S.det ≠ 0 := by
        intro h0
        have hdep : ∃ c : ℂ, v0 = c • k0 := by
          have hdet2 : v0 0 * k0 1 - v0 1 * k0 0 = 0 := by
            rw [Matrix.det_fin_two] at h0
            simpa [S, mul_comm] using h0
          by_cases hk00 : k0 0 ≠ 0
          · refine ⟨v0 0 / k0 0, ?_⟩
            ext r; fin_cases r
            · simp [div_mul_cancel₀ _ hk00]
            · change v0 1 = (v0 0 / k0 0) * k0 1
              field_simp [hk00]; linear_combination -hdet2
          · push Not at hk00
            have hk01 : k0 1 ≠ 0 := fun h1 => hk0_ne (by ext r; fin_cases r <;> simp [hk00, h1])
            refine ⟨v0 1 / k0 1, ?_⟩
            ext r; fin_cases r
            · change v0 0 = (v0 1 / k0 1) * k0 0
              rw [hk00, mul_zero]
              have hv0k1 : v0 0 * k0 1 = 0 := by rw [hk00, mul_zero, sub_zero] at hdet2; exact hdet2
              exact (mul_eq_zero.mp hv0k1).resolve_right hk01
            · change v0 1 = (v0 1 / k0 1) * k0 1
              rw [div_mul_cancel₀ _ hk01]
        obtain ⟨c, rfl⟩ := hdep
        have hCk : C i0 *ᵥ k0 = 0 := hk0_mem
        have : C i0 *ᵥ (c • k0) = 0 := by rw [Matrix.mulVec_smul, hCk, smul_zero]
        exact hv0 this
      let T : Matrix (Fin 2) (Fin 2) ℂ := (Matrix.of ![w0, w1])ᵀ
      have hT_unit : IsUnit T.det := isUnit_iff_ne_zero.mpr hw1_ind
      have hTinv_unit : IsUnit T⁻¹.det := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact isUnit_iff_ne_zero.mpr (inv_ne_zero hT_unit.ne_zero)
      have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_det
      let Dmat : Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun j => T⁻¹ * C j * S
      let E00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 0]]
      have hDi0 : Dmat i0 = E00 := by
        have hTmul : T * Dmat i0 = T * E00 := by
          dsimp only [Dmat]
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv T hT_unit, Matrix.one_mul]
          ext r c; fin_cases c
          · change (C i0 * S) r 0 = (T * E00) r 0
            have h0 : (C i0 * S) r 0 = w0 r := by
              simp [S, w0, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            rw [h0]
            simp [T, E00, Matrix.mul_apply, Fin.sum_univ_two]
          · change (C i0 * S) r 1 = (T * E00) r 1
            have hCk : C i0 *ᵥ k0 = 0 := hk0_mem
            have h1 : (C i0 * S) r 1 = (C i0 *ᵥ k0) r := by
              simp [S, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            rw [h1, hCk]; simp [T, E00, Matrix.mul_apply, Fin.sum_univ_two]
        calc Dmat i0
            = (T⁻¹ * T) * Dmat i0 := by rw [Matrix.nonsing_inv_mul T hT_unit, Matrix.one_mul]
          _ = T⁻¹ * (T * Dmat i0) := by rw [Matrix.mul_assoc]
          _ = T⁻¹ * (T * E00) := by rw [hTmul]
          _ = (T⁻¹ * T) * E00 := by rw [← Matrix.mul_assoc]
          _ = E00 := by rw [Matrix.nonsing_inv_mul T hT_unit, Matrix.one_mul]
      have hD_sing : ∀ z : Fin m → ℂ, (∑ j : Fin m, z j • Dmat j).det = 0 := fun z => by
        have h1 : ∑ j : Fin m, z j • Dmat j = T⁻¹ * (∑ j : Fin m, z j • C j) * S := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by simp [Dmat, Matrix.mul_smul, Matrix.smul_mul]
        rw [h1, Matrix.det_mul, Matrix.det_mul, hall z, mul_zero, zero_mul]
      have hD11 : ∀ j : Fin m, Dmat j 1 1 = 0 := fun j => by
        have hd_t : ∀ t : ℂ, (Dmat j + t • Dmat i0).det = 0 := fun t => by
          let f : Fin m → ℂ := fun l => (if l = j then 1 else 0) + t * (if l = i0 then 1 else 0)
          have hsum_f : ∑ l : Fin m, f l • Dmat l = Dmat j + t • Dmat i0 := by
            dsimp only [f]
            simp_rw [add_smul, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ j) h)]; simp
            · rw [Finset.sum_eq_single i0 (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ i0) h)]; simp
          rw [← hsum_f]; exact hD_sing f
        have hd0 := hd_t 0
        have hd1 := hd_t 1
        simp only [zero_smul, add_zero, one_smul, Matrix.det_fin_two, Matrix.add_apply, hDi0, E00,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hd0 hd1
        linear_combination hd1 - hd0
      have hD01_or_10 : (∀ j : Fin m, Dmat j 0 1 = 0) ∨ (∀ j : Fin m, Dmat j 1 0 = 0) := by
        by_contra hnot; push Not at hnot
        rcases hnot with ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩
        have hd_comb : ∀ t : ℂ, (Dmat j1 + t • Dmat j2).det = 0 := fun t => by
          let f : Fin m → ℂ := fun l => (if l = j1 then 1 else 0) + t * (if l = j2 then 1 else 0)
          have h1 : ∑ l : Fin m, f l • Dmat l = Dmat j1 + t • Dmat j2 := by
            dsimp only [f]
            simp_rw [add_smul, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_eq_single j1 (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ j1) h)]; simp
            · rw [Finset.sum_eq_single j2 (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ j2) h)]; simp
          rw [← h1]; exact hD_sing f
        have h10_j1 : Dmat j1 1 0 = 0 := by
          have h0 := hd_comb 0; simp [Matrix.det_fin_two, hD11 j1] at h0
          rcases h0 with h | h
          · exact absurd h hj1
          · exact h
        have h01_j2 : Dmat j2 0 1 = 0 := by
          have h0 := hD_sing (Pi.single j2 1)
          rw [Finset.sum_eq_single j2 (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ j2) h)] at h0
          simp [Matrix.det_fin_two, hD11 j2] at h0
          rcases h0 with h | h
          · exact h
          · exact absurd h hj2
        have h1 := hd_comb 1
        simp [Matrix.det_fin_two, hD11 j1, hD11 j2, h10_j1, h01_j2] at h1
        rcases h1 with h | h
        · exact hj1 h
        · exact hj2 h
      have hDfull : IsFull Dmat := isFull_mul_mul hTinv_unit hS_unit hCfull
      rcases hD01_or_10 with hcol | hrow
      · let U1 := Submodule.span ℂ {(Pi.single (1 : Fin 2) (1 : ℂ) : Fin 2 → ℂ)}
        have hdimU : Module.finrank ℂ U1 = 1 :=
          finrank_span_singleton (fun h0 => (one_ne_zero (α := ℂ)) (by simpa using congrFun h0 (1 : Fin 2)))
        have him0 : imageSpan Dmat U1 = ⊥ :=
          le_bot_iff.mp (iSup_le fun j => by
            rintro y ⟨x, hx, rfl⟩; rw [Submodule.mem_bot]
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
            ext r; fin_cases r
            · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcol j]
            · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hD11 j])
        have := hDfull U1; rw [him0, finrank_bot, hdimU] at this; omega
      · let V1 := Submodule.span ℂ {(Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ)}
        have hdimV : Module.finrank ℂ V1 = 1 :=
          finrank_span_singleton (fun h0 => (one_ne_zero (α := ℂ)) (by simpa using congrFun h0 (0 : Fin 2)))
        have him_le : imageSpan Dmat ⊤ ≤ V1 := by
          refine iSup_le fun j => ?_
          rintro y ⟨x, _, rfl⟩
          refine Submodule.mem_span_singleton.mpr ⟨(Dmat j *ᵥ x) 0, ?_⟩
          ext r; fin_cases r
          · simp [Matrix.toLin'_apply]
          · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow j, hD11 j]
        have := hDfull ⊤
        have hle := Submodule.finrank_mono him_le
        rw [hdimV] at hle
        rw [finrank_top, Module.finrank_fin_fun] at this; omega
  obtain ⟨z1, hz1⟩ := hex_nonsing_le2 (by omega) A1 hA1_full
  obtain ⟨z2, hz2⟩ := hex_nonsing_le2 (by omega) A2 hA2_full
  let p1 : Polynomial ℂ := (∑ i : Fin m, (Polynomial.C (z1 i) + Polynomial.C (z2 i) * Polynomial.X) •
    (A1 i).map Polynomial.C).det
  let p2 : Polynomial ℂ := (∑ i : Fin m, (Polynomial.C (z1 i) + Polynomial.C (z2 i) * Polynomial.X) •
    (A2 i).map Polynomial.C).det
  have hp1_eval : ∀ t : ℂ, p1.eval t = (∑ i : Fin m, (z1 i + t * z2 i) • A1 i).det := fun t => by
    have hmat : (Polynomial.evalRingHom t).mapMatrix
        (∑ i : Fin m, (Polynomial.C (z1 i) + Polynomial.C (z2 i) * Polynomial.X) • (A1 i).map Polynomial.C) =
        ∑ i : Fin m, (z1 i + t * z2 i) • A1 i := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
        map_sum, map_mul, map_add, smul_eq_mul]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun i _ => by ring
    dsimp only [p1]; rw [← Polynomial.coe_evalRingHom, RingHom.map_det, hmat]
  have hp2_eval : ∀ t : ℂ, p2.eval t = (∑ i : Fin m, (z1 i + t * z2 i) • A2 i).det := fun t => by
    have hmat : (Polynomial.evalRingHom t).mapMatrix
        (∑ i : Fin m, (Polynomial.C (z1 i) + Polynomial.C (z2 i) * Polynomial.X) • (A2 i).map Polynomial.C) =
        ∑ i : Fin m, (z1 i + t * z2 i) • A2 i := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
        map_sum, map_mul, map_add, smul_eq_mul]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun i _ => by ring
    dsimp only [p2]; rw [← Polynomial.coe_evalRingHom, RingHom.map_det, hmat]
  have hp1_ne : p1 ≠ 0 := fun h0 => hz1 (by
    have := congrArg (Polynomial.eval 0) h0; rw [hp1_eval 0] at this; simpa using this)
  have hp2_ne : p2 ≠ 0 := fun h0 => by
    let q2 : Polynomial ℂ := (∑ i : Fin m, (Polynomial.C (z2 i) + Polynomial.C (z1 i) * Polynomial.X) •
      (A2 i).map Polynomial.C).det
    have hq2_eval : ∀ s : ℂ, q2.eval s = (∑ i : Fin m, (z2 i + s * z1 i) • A2 i).det := fun s => by
      have hmat : (Polynomial.evalRingHom s).mapMatrix
          (∑ i : Fin m, (Polynomial.C (z2 i) + Polynomial.C (z1 i) * Polynomial.X) • (A2 i).map Polynomial.C) =
          ∑ i : Fin m, (z2 i + s * z1 i) • A2 i := by
        ext a b
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
          map_sum, map_mul, map_add, smul_eq_mul]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
        refine Finset.sum_congr rfl fun i _ => by ring
      dsimp only [q2]; rw [← Polynomial.coe_evalRingHom, RingHom.map_det, hmat]
    have hq2_zero_ne : ∀ s : ℂ, s ≠ 0 → q2.eval s = 0 := fun s hs => by
      rw [hq2_eval s]
      have hrew : ∑ i : Fin m, (z2 i + s * z1 i) • A2 i =
          s • ∑ i : Fin m, (z1 i + s⁻¹ * z2 i) • A2 i := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by
          rw [smul_smul]; congr 1; field_simp [hs]; ring
      rw [hrew, Matrix.det_smul, ← hp2_eval s⁻¹, h0, Polynomial.eval_zero, mul_zero]
    have hq2_eq0 : q2 = 0 := by
      by_contra hne
      have hinf : Set.Infinite {s : ℂ | q2.eval s = 0} :=
        ((Set.infinite_univ (α := ℂ)).sdiff (Set.finite_singleton (0 : ℂ))).mono
          (fun s (hs : s ∈ Set.univ \ {(0 : ℂ)}) => hq2_zero_ne s (by simpa using hs.2))
      have hfin : {s : ℂ | q2.eval s = 0}.Finite :=
        (q2.roots.toFinset.finite_toSet).subset fun s hs => by
          simpa [Polynomial.mem_roots hne, Polynomial.IsRoot] using hs
      exact hinf hfin
    exact hz2 (by have := congrArg (Polynomial.eval 0) hq2_eq0; rw [hq2_eval 0] at this; simpa using this)
  have hprod_ne : p1 * p2 ≠ 0 := mul_ne_zero hp1_ne hp2_ne
  have hex_t : ∃ t : ℂ, (p1 * p2).eval t ≠ 0 := by
    by_contra hall; push Not at hall
    exact hprod_ne (Polynomial.funext fun t => by rw [hall t, Polynomial.eval_zero])
  obtain ⟨t0, ht0⟩ := hex_t
  rw [Polynomial.eval_mul, hp1_eval t0, hp2_eval t0] at ht0
  let z0 : Fin m → ℂ := fun i => z1 i + t0 * z2 i
  have hM'_det : (∑ i : Fin m, z0 i • (P * B i * Q)).det =
      (∑ i : Fin m, z0 i • A1 i).det * (∑ i : Fin m, z0 i • A2 i).det := by
    have hsum_blk : ∑ i : Fin m, z0 i • (P * B i * Q) =
        blockSplitMatrix hDsum (∑ i : Fin m, z0 i • A1 i)
          (∑ i : Fin m, z0 i • Cblk i) (∑ i : Fin m, z0 i • A2 i) := by
      ext p q
      simp only [hblock, Matrix.sum_apply, Matrix.smul_apply]
      obtain ⟨sp, rfl⟩ := (blockSplitEquiv hDsum).surjective p
      obtain ⟨sq, rfl⟩ := (blockSplitEquiv hDsum).surjective q
      cases sp <;> cases sq <;> simp [blockSplitMatrix, Matrix.sum_apply, Matrix.smul_apply]
    rw [hsum_blk, blockSplitMatrix_det]
  have hM'_det0 : (∑ i : Fin m, z0 i • (P * B i * Q)).det = 0 := by
    have h1 : ∑ i : Fin m, z0 i • (P * B i * Q) = P * (∑ i : Fin m, z0 i • B i) * Q := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, Matrix.det_mul, Matrix.det_mul, hsing z0, mul_zero, zero_mul]
  exact ht0 (hM'_det.symm.trans hM'_det0)

set_option maxHeartbeats 800000 in
/-- Algebraic skew-reduction helper for `3 × 3` full identically singular complex tuples:
there exists an invertible matrix `H ∈ GL_3(ℂ)` such that `(B i * H)ᵀ = -(B i * H)` for all `i`. -/
private lemma dim3_singular_exists_skew_right_equiv {m : ℕ}
    (B : Fin m → Matrix (Fin 3) (Fin 3) ℂ)
    (hfull : IsFull B)
    (hsing : ∀ z : Fin m → ℂ, (∑ i : Fin m, z i • B i).det = 0)
    (hstrict : IsStrictlyFull B) :
    ∃ H : Matrix (Fin 3) (Fin 3) ℂ, IsUnit H.det ∧ ∀ i : Fin m, (B i * H)ᵀ = -(B i * H) := by
  classical
    -- First show there exists a linear combination `A0 = ∑ c i • B i` of rank 2!
    have hex_rk2 : ∃ c : Fin m → ℂ, Module.finrank ℂ (LinearMap.range (Matrix.toLin' (∑ i : Fin m, c i • B i))) = 2 := by
      by_contra hno
      -- If every linear combination has rank ≤ 1 (since det = 0 ⇒ rank ≤ 2, and ≠ 2 ⇒ rank ≤ 1):
      have hrk_le1 : ∀ z : Fin m → ℂ,
          Module.finrank ℂ (LinearMap.range (Matrix.toLin' (∑ i : Fin m, z i • B i))) ≤ 1 := fun z => by
        have hlt3 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (∑ i : Fin m, z i • B i))) < 3 := by
          by_contra hge; push Not at hge
          have htop : LinearMap.range (Matrix.toLin' (∑ i : Fin m, z i • B i)) = ⊤ := by
            have hle3 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (∑ i : Fin m, z i • B i))) ≤
                Module.finrank ℂ (Fin 3 → ℂ) := Submodule.finrank_le _
            rw [Module.finrank_fin_fun] at hle3
            exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
          have hsurj : Function.Surjective (Matrix.toLin' (∑ i : Fin m, z i • B i)) :=
            LinearMap.range_eq_top.mp htop
          obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ htop
          have hmul : (∑ i : Fin m, z i • B i) * LinearMap.toMatrix' g = 1 := by
            apply Matrix.toLin'.injective
            rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact hg
          have h1 := congrArg Matrix.det hmul
          rw [Matrix.det_mul, hsing z, zero_mul, Matrix.det_one] at h1; exact zero_ne_one h1
        have hne2 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (∑ i : Fin m, z i • B i))) ≠ 2 :=
          fun h2 => hno ⟨z, h2⟩
        omega
      -- Pick `i0` with `B i0 ≠ 0`, so `rank (B i0) = 1`, `B i0 = u0 v0ᵀ` (nonzero `u0, v0`).
      -- For every `j`, `B i0 + B j` has rank ≤ 1, so either `range (B j) ≤ span {u0}` or `ker (B i0) ≤ ker (B j)`!
      -- If all `j` have `range (B j) ≤ span {u0}`, then `dim (jointImage B ⊤) ≤ 1`, contradicting `hfull ⊤`!
      -- Otherwise pick `j1` with `range (B j1) ≰ span {u0}` (so `ker (B i0) ≤ ker (B j1)`), and show EVERY `j`
      -- satisfies `ker (B i0) ≤ ker (B j)` (otherwise `B j1 + B j` has rank 2!), giving a 2D common kernel!
      have hne0 : ∃ i0 : Fin m, B i0 ≠ 0 := by
        by_contra h0; push Not at h0
        have hbot : imageSpan B ⊤ = ⊥ :=
          le_bot_iff.mp (iSup_le fun i => by
            rintro y ⟨x, _, rfl⟩; rw [Submodule.mem_bot, h0 i]; simp)
        have := hfull ⊤; rw [hbot, finrank_bot, finrank_top, Module.finrank_fin_fun] at this; omega
      obtain ⟨i0, hi0⟩ := hne0
      have hrk_one : ∀ i : Fin m, Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i))) ≤ 1 := fun i => by
        have := hrk_le1 (Pi.single i 1)
        rwa [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i) h),
          Pi.single_eq_same, one_smul] at this
      have hrk_sum : ∀ i j : Fin m, Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i + B j))) ≤ 1 := fun i j => by
        let f : Fin m → ℂ := fun l => (if l = i then 1 else 0) + (if l = j then 1 else 0)
        have := hrk_le1 f
        have hsum_ij : ∑ l : Fin m, f l • B l = B i + B j := by
          dsimp only [f]
          simp_rw [add_smul, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ i) h)]; simp
          · rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ j) h)]; simp
        rwa [hsum_ij] at this
      -- Helper: if `rank X ≤ 1`, `rank Y ≤ 1`, `rank (X + Y) ≤ 1`, and `X ≠ 0`, `Y ≠ 0`, then
      -- `range X = range Y ∨ ker X = ker Y`!
      have hpair_rk1 : ∀ (X Y : Matrix (Fin 3) (Fin 3) ℂ),
          Module.finrank ℂ (LinearMap.range (Matrix.toLin' X)) = 1 →
          Module.finrank ℂ (LinearMap.range (Matrix.toLin' Y)) = 1 →
          Module.finrank ℂ (LinearMap.range (Matrix.toLin' (X + Y))) ≤ 1 →
          LinearMap.range (Matrix.toLin' X) = LinearMap.range (Matrix.toLin' Y) ∨
            LinearMap.ker (Matrix.toLin' X) = LinearMap.ker (Matrix.toLin' Y) := by
        intro X Y hX hY hXY
        by_contra hnot; push Not at hnot
        rcases hnot with ⟨hr_ne, hk_ne⟩
        have hkx : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' X)) = 2 := by
          have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' X); rw [hX, Module.finrank_fin_fun] at this; omega
        have hky : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' Y)) = 2 := by
          have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' Y); rw [hY, Module.finrank_fin_fun] at this; omega
        have hex1 : ∃ x1, x1 ∈ LinearMap.ker (Matrix.toLin' Y) ∧ x1 ∉ LinearMap.ker (Matrix.toLin' X) := by
          by_contra h0; push Not at h0
          have hle : LinearMap.ker (Matrix.toLin' Y) ≤ LinearMap.ker (Matrix.toLin' X) := fun x hx => h0 x hx
          exact hk_ne (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
        have hex2 : ∃ x2, x2 ∈ LinearMap.ker (Matrix.toLin' X) ∧ x2 ∉ LinearMap.ker (Matrix.toLin' Y) := by
          by_contra h0; push Not at h0
          have hle : LinearMap.ker (Matrix.toLin' X) ≤ LinearMap.ker (Matrix.toLin' Y) := fun x hx => h0 x hx
          exact hk_ne (Submodule.eq_of_le_of_finrank_eq hle (by omega))
        obtain ⟨x1, hx1Y, hx1X⟩ := hex1
        obtain ⟨x2, hx2X, hx2Y⟩ := hex2
        have hy1 : (X + Y) *ᵥ x1 = X *ᵥ x1 := by
          rw [Matrix.add_mulVec, show Y *ᵥ x1 = 0 from hx1Y, add_zero]
        have hy2 : (X + Y) *ᵥ x2 = Y *ᵥ x2 := by
          rw [Matrix.add_mulVec, show X *ᵥ x2 = 0 from hx2X, zero_add]
        have hX1_ne : X *ᵥ x1 ≠ 0 := hx1X
        have hY2_ne : Y *ᵥ x2 ≠ 0 := hx2Y
        have hrX_eq : LinearMap.range (Matrix.toLin' X) = Submodule.span ℂ {X *ᵥ x1} :=
          (Submodule.eq_of_le_of_finrank_eq
            ((Submodule.span_singleton_le_iff_mem (X *ᵥ x1) (LinearMap.range (Matrix.toLin' X))).mpr ⟨x1, rfl⟩)
            (by rw [finrank_span_singleton hX1_ne, hX])).symm
        have hrY_eq : LinearMap.range (Matrix.toLin' Y) = Submodule.span ℂ {Y *ᵥ x2} :=
          (Submodule.eq_of_le_of_finrank_eq
            ((Submodule.span_singleton_le_iff_mem (Y *ᵥ x2) (LinearMap.range (Matrix.toLin' Y))).mpr ⟨x2, rfl⟩)
            (by rw [finrank_span_singleton hY2_ne, hY])).symm
        have hsub1 : Submodule.span ℂ {X *ᵥ x1} ≤ LinearMap.range (Matrix.toLin' (X + Y)) :=
          (Submodule.span_singleton_le_iff_mem (X *ᵥ x1) (LinearMap.range (Matrix.toLin' (X + Y)))).mpr ⟨x1, hy1⟩
        have hsub2 : Submodule.span ℂ {Y *ᵥ x2} ≤ LinearMap.range (Matrix.toLin' (X + Y)) :=
          (Submodule.span_singleton_le_iff_mem (Y *ᵥ x2) (LinearMap.range (Matrix.toLin' (X + Y)))).mpr ⟨x2, hy2⟩
        have hdimXY : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (X + Y))) = 1 :=
          le_antisymm hXY (by have := Submodule.finrank_mono hsub1; rw [finrank_span_singleton hX1_ne] at this; exact this)
        have heq1 := Submodule.eq_of_le_of_finrank_eq hsub1 (by rw [finrank_span_singleton hX1_ne, hdimXY])
        have heq2 := Submodule.eq_of_le_of_finrank_eq hsub2 (by rw [finrank_span_singleton hY2_ne, hdimXY])
        exact hr_ne (hrX_eq.trans (heq1.trans (heq2.symm.trans hrY_eq.symm)))
      have hrk_i0 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i0))) = 1 := by
        have hpos : 0 < Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i0))) := by
          refine Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr ?_)
          rw [ne_eq, LinearMap.range_eq_bot]
          intro h0; apply hi0; ext r c
          have := congrFun (congrFun (congrArg DFunLike.coe h0) (Pi.single c 1)) r
          simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply] using this
        have := hrk_one i0; omega
      by_cases hall_r : ∀ j : Fin m, LinearMap.range (Matrix.toLin' (B j)) ≤ LinearMap.range (Matrix.toLin' (B i0))
      · have hle : imageSpan B ⊤ ≤ LinearMap.range (Matrix.toLin' (B i0)) :=
          iSup_le fun j => (Submodule.map_mono le_top).trans (by simpa using hall_r j)
        have h1 := hfull ⊤
        have hdim := Submodule.finrank_mono hle
        rw [hrk_i0] at hdim
        rw [finrank_top, Module.finrank_fin_fun] at h1
        omega
      · push Not at hall_r
        obtain ⟨j1, hj1⟩ := hall_r
        have hj1_ne : B j1 ≠ 0 := fun h0 => hj1 (by rw [h0]; simp)
        have hrk_j1 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B j1))) = 1 := by
          have hpos : 0 < Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B j1))) := by
            refine Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr ?_)
            rw [ne_eq, LinearMap.range_eq_bot]
            intro h0; apply hj1_ne; ext r c
            have := congrFun (congrFun (congrArg DFunLike.coe h0) (Pi.single c 1)) r
            simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply] using this
          have := hrk_one j1; omega
        have hker_eq1 : LinearMap.ker (Matrix.toLin' (B i0)) = LinearMap.ker (Matrix.toLin' (B j1)) :=
          (hpair_rk1 (B i0) (B j1) hrk_i0 hrk_j1 (hrk_sum i0 j1)).resolve_left (fun h => hj1 h.ge)
        have hall_k : ∀ j : Fin m, LinearMap.ker (Matrix.toLin' (B i0)) ≤ LinearMap.ker (Matrix.toLin' (B j)) := by
          intro j
          by_cases hBj0 : B j = 0
          · rw [hBj0]; simp
          · have hrk_j : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B j))) = 1 := by
              have hpos : 0 < Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B j))) := by
                refine Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr ?_)
                rw [ne_eq, LinearMap.range_eq_bot]
                intro h0; apply hBj0; ext r c
                have := congrFun (congrFun (congrArg DFunLike.coe h0) (Pi.single c 1)) r
                simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply] using this
              have := hrk_one j; omega
            rcases hpair_rk1 (B i0) (B j) hrk_i0 hrk_j (hrk_sum i0 j) with hr_eq | hk_eq
            · have hr_ne : LinearMap.range (Matrix.toLin' (B j1)) ≠ LinearMap.range (Matrix.toLin' (B j)) :=
                fun h => hj1 (h.trans hr_eq.symm).le
              have hk2 := (hpair_rk1 (B j1) (B j) hrk_j1 hrk_j (hrk_sum j1 j)).resolve_left hr_ne
              exact (hker_eq1.trans hk2).le
            · exact hk_eq.le
        have hker_dim : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (B i0))) = 2 := by
          have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (B i0))
          rw [hrk_i0, Module.finrank_fin_fun] at this; omega
        have him0 : imageSpan B (LinearMap.ker (Matrix.toLin' (B i0))) = ⊥ :=
          le_bot_iff.mp (iSup_le fun j => by
            rintro y ⟨x, hx, rfl⟩; rw [Submodule.mem_bot]; exact hall_k j hx)
        have := hfull (LinearMap.ker (Matrix.toLin' (B i0)))
        rw [him0, finrank_bot, hker_dim] at this; omega
    obtain ⟨c0, hc0_rk⟩ := hex_rk2
    let A0 : Matrix (Fin 3) (Fin 3) ℂ := ∑ i : Fin m, c0 i • B i
    -- Reduce `A0` to `diag(1, 1, 0)` via invertible `P1, Q1`: `P1 * A0 * Q1 = diag(1, 1, 0)`!
    have hkerA0_dim : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' A0)) = 1 := by
      have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A0)
      rw [hc0_rk, Module.finrank_fin_fun] at this; omega
    obtain ⟨K0_compl, hK0_compl⟩ := Submodule.exists_isCompl (LinearMap.ker (Matrix.toLin' A0))
    have hK0_dim : Module.finrank ℂ K0_compl = 2 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (Matrix.toLin' A0)) K0_compl
      rw [hK0_compl.sup_eq_top, hK0_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun, hkerA0_dim] at this; omega
    let bS0 := (Module.finBasis ℂ K0_compl).reindex (finCongr hK0_dim)
    let bSk := (Module.finBasis ℂ (LinearMap.ker (Matrix.toLin' A0))).reindex (finCongr hkerA0_dim)
    let q0 : Fin 3 → ℂ := (bS0 0).1
    let q1 : Fin 3 → ℂ := (bS0 1).1
    let q2 : Fin 3 → ℂ := (bSk 0).1
    let Q1 : Matrix (Fin 3) (Fin 3) ℂ := (Matrix.of ![q0, q1, q2])ᵀ
    have hQ1_inj : Function.Injective (Matrix.toLin' Q1) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have hsum : x 0 • q0 + x 1 • q1 + x 2 • q2 = 0 := by
        ext r; have := congrFun hx r
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Q1, mul_comm] using this
      have h1 : x 0 • q0 + x 1 • q1 ∈ K0_compl := K0_compl.add_mem (K0_compl.smul_mem _ (bS0 0).2) (K0_compl.smul_mem _ (bS0 1).2)
      have h2 : x 2 • q2 ∈ LinearMap.ker (Matrix.toLin' A0) := (LinearMap.ker _).smul_mem _ (bSk 0).2
      have hbot : x 2 • q2 = 0 := (Submodule.mem_bot ℂ).mp (hK0_compl.inf_eq_bot ▸ ⟨h2, by
        have : x 2 • q2 = -(x 0 • q0 + x 1 • q1) := eq_neg_of_add_eq_zero_right hsum
        rw [this]; exact K0_compl.neg_mem h1⟩)
      have hx2 : x 2 = 0 := by
        have hq2_ne : (bSk 0 : LinearMap.ker (Matrix.toLin' A0)) ≠ 0 := bSk.ne_zero 0
        have : x 2 • bSk 0 = 0 := Subtype.ext hbot
        exact (smul_eq_zero.mp this).resolve_right hq2_ne
      rw [hx2, zero_smul, add_zero] at hsum
      have hcomb : x 0 • bS0 0 + x 1 • bS0 1 = 0 := Subtype.ext hsum
      have hlin := Fintype.linearIndependent_iff.mp bS0.linearIndependent ![x 0, x 1]
        (by simpa [Fin.sum_univ_two] using hcomb)
      ext j; fin_cases j
      · exact hlin 0
      · exact hlin 1
      · exact hx2
    have hQ1_unit : IsUnit Q1.det := by
      have hsurj : Function.Surjective (Matrix.toLin' Q1) := LinearMap.injective_iff_surjective.mp hQ1_inj
      obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hsurj)
      have hmul : Q1 * LinearMap.toMatrix' g = 1 := by
        apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact hg
      have hd1 := congrArg Matrix.det hmul; rw [Matrix.det_mul, Matrix.det_one] at hd1
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hd1)
    let p0 : Fin 3 → ℂ := A0 *ᵥ q0
    let p1 : Fin 3 → ℂ := A0 *ᵥ q1
    obtain ⟨R0_compl, hR0_compl⟩ := Submodule.exists_isCompl (LinearMap.range (Matrix.toLin' A0))
    have hR0_dim : Module.finrank ℂ R0_compl = 1 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (Matrix.toLin' A0)) R0_compl
      rw [hR0_compl.sup_eq_top, hR0_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun, hc0_rk] at this; omega
    let bR := (Module.finBasis ℂ R0_compl).reindex (finCongr hR0_dim)
    let p2 : Fin 3 → ℂ := (bR 0).1
    let P1inv : Matrix (Fin 3) (Fin 3) ℂ := (Matrix.of ![p0, p1, p2])ᵀ
    have hP1inv_inj : Function.Injective (Matrix.toLin' P1inv) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have hsum : x 0 • p0 + x 1 • p1 + x 2 • p2 = 0 := by
        ext r; have := congrFun hx r
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, P1inv, mul_comm] using this
      have h1 : x 0 • p0 + x 1 • p1 ∈ LinearMap.range (Matrix.toLin' A0) :=
        ⟨x 0 • q0 + x 1 • q1, by simp [Matrix.toLin'_apply, Matrix.mulVec_add, Matrix.mulVec_smul, p0, p1]⟩
      have h2 : x 2 • p2 ∈ R0_compl := R0_compl.smul_mem _ (bR 0).2
      have hbot : x 2 • p2 = 0 := (Submodule.mem_bot ℂ).mp (hR0_compl.inf_eq_bot ▸ ⟨by
        have : x 2 • p2 = -(x 0 • p0 + x 1 • p1) := eq_neg_of_add_eq_zero_right hsum
        rw [this]; exact (LinearMap.range _).neg_mem h1, h2⟩)
      have hx2 : x 2 = 0 := (smul_eq_zero.mp (show x 2 • bR 0 = 0 from Subtype.ext hbot)).resolve_right (bR.ne_zero 0)
      rw [hx2, zero_smul, add_zero] at hsum
      have hker : x 0 • q0 + x 1 • q1 ∈ LinearMap.ker (Matrix.toLin' A0) := by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; exact hsum
      have hK_mem : x 0 • q0 + x 1 • q1 ∈ K0_compl :=
        K0_compl.add_mem (K0_compl.smul_mem _ (bS0 0).2) (K0_compl.smul_mem _ (bS0 1).2)
      have hq01 : x 0 • q0 + x 1 • q1 = 0 :=
        (Submodule.mem_bot ℂ).mp (hK0_compl.inf_eq_bot ▸ ⟨hker, hK_mem⟩)
      have hlin := Fintype.linearIndependent_iff.mp bS0.linearIndependent ![x 0, x 1]
        (by simpa [Fin.sum_univ_two] using (Subtype.ext hq01 : x 0 • bS0 0 + x 1 • bS0 1 = 0))
      ext j; fin_cases j
      · exact hlin 0
      · exact hlin 1
      · exact hx2
    have hP1inv_unit : IsUnit P1inv.det := by
      have hsurj : Function.Surjective (Matrix.toLin' P1inv) := LinearMap.injective_iff_surjective.mp hP1inv_inj
      obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hsurj)
      have hmul : P1inv * LinearMap.toMatrix' g = 1 := by
        apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact hg
      have hd1 := congrArg Matrix.det hmul; rw [Matrix.det_mul, Matrix.det_one] at hd1
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hd1)
    let P1 : Matrix (Fin 3) (Fin 3) ℂ := P1inv⁻¹
    have hP1_unit : IsUnit P1.det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hP1inv_unit.ne_zero)
    let B1 : Fin m → Matrix (Fin 3) (Fin 3) ℂ := fun i => P1 * B i * Q1
    have hA1_diag : ∑ i : Fin m, c0 i • B1 i = Matrix.diagonal ![1, 1, 0] := by
      have hsum : ∑ i : Fin m, c0 i • B1 i = P1 * A0 * Q1 := by
        dsimp only [A0, B1]; rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mul_smul, Matrix.smul_mul]
      rw [hsum]
      let D110 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, 0]
      have hP1mul : P1inv * (P1 * A0 * Q1) = P1inv * D110 := by
        dsimp only [P1]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P1inv hP1inv_unit, Matrix.one_mul]
        ext r c; fin_cases c
        · change (A0 * Q1) r 0 = (P1inv * D110) r 0
          have h0 : (A0 * Q1) r 0 = p0 r := by
            simp [Q1, p0, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [h0]; simp [P1inv, D110, Matrix.mul_diagonal]
        · change (A0 * Q1) r 1 = (P1inv * D110) r 1
          have h1 : (A0 * Q1) r 1 = p1 r := by
            simp [Q1, p1, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [h1]; simp [P1inv, D110, Matrix.mul_diagonal]
        · change (A0 * Q1) r 2 = (P1inv * D110) r 2
          have hq20 : A0 *ᵥ q2 = 0 := (bSk 0).2
          have hcol : (A0 * Q1) r 2 = (A0 *ᵥ q2) r := by
            simp [Q1, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [hcol, hq20]; simp [D110, Matrix.mul_diagonal]
      calc P1 * A0 * Q1
          = (P1inv⁻¹ * P1inv) * (P1 * A0 * Q1) := by
              rw [Matrix.nonsing_inv_mul P1inv hP1inv_unit, Matrix.one_mul]
        _ = P1inv⁻¹ * (P1inv * (P1 * A0 * Q1)) := by rw [Matrix.mul_assoc]
        _ = P1inv⁻¹ * (P1inv * D110) := by rw [hP1mul]
        _ = (P1inv⁻¹ * P1inv) * D110 := by rw [← Matrix.mul_assoc]
        _ = D110 := by rw [Matrix.nonsing_inv_mul P1inv hP1inv_unit, Matrix.one_mul]
    have hB1_strict : IsStrictlyFull B1 := by
      refine ⟨isFull_mul_mul hP1_unit hQ1_unit hstrict.1, fun U hU0 hUtop => ?_⟩
      have hP1_inj : Function.Injective (Matrix.toLin' P1) := fun x y hxy => by
        have := congrArg (P1⁻¹ *ᵥ ·) hxy
        simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P1 hP1_unit] using this
      let U' := Submodule.map (Matrix.toLin' Q1) U
      have hQ1_dim : Module.finrank ℂ U' = Module.finrank ℂ U :=
        (Submodule.equivMapOfInjective (Matrix.toLin' Q1) hQ1_inj U).finrank_eq.symm
      have hU'0 : U' ≠ ⊥ := fun h => hU0 (by
        have hpos : 0 < Module.finrank ℂ U := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hU0)
        rw [h, finrank_bot] at hQ1_dim; omega)
      have hU'top : U' ≠ ⊤ := fun h => hUtop (Submodule.eq_top_of_finrank_eq (by
        rw [← hQ1_dim, h, finrank_top]))
      have him_eq : imageSpan B1 U = Submodule.map (Matrix.toLin' P1) (imageSpan B U') := by
        dsimp only [imageSpan, B1, U']
        rw [Submodule.map_iSup]
        refine iSup_congr fun i => ?_
        rw [Matrix.toLin'_mul, Matrix.toLin'_mul, ← Submodule.map_comp, ← Submodule.map_comp]
      rw [him_eq, (Submodule.equivMapOfInjective (Matrix.toLin' P1) hP1_inj _).finrank_eq.symm, ← hQ1_dim]
      exact hstrict.2 U' hU'0 hU'top
    have hB1_sing : ∀ z : Fin m → ℂ, (∑ i : Fin m, z i • B1 i).det = 0 := fun z => by
      have h1 : ∑ i : Fin m, z i • B1 i = P1 * (∑ i : Fin m, z i • B i) * Q1 := by
        dsimp only [B1]; rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mul_smul, Matrix.smul_mul]
      rw [h1, Matrix.det_mul, Matrix.det_mul, hsing z, mul_zero, zero_mul]
    -- Every `X` in `span(B1)` has `X 2 2 = 0` and `X 0 2 * X 2 0 + X 1 2 * X 2 1 = 0`!
    have hX_rels : ∀ z : Fin m → ℂ,
        let X := ∑ i : Fin m, z i • B1 i
        X 2 2 = 0 ∧ X 0 2 * X 2 0 + X 1 2 * X 2 1 = 0 := fun z => by
      intro X
      have hdet_t : ∀ t : ℂ, (X + t • Matrix.diagonal ![1, 1, 0]).det = 0 := fun t => by
        rw [← hA1_diag]
        have h1 : X + t • ∑ i : Fin m, c0 i • B1 i = ∑ i : Fin m, (z i + t * c0 i) • B1 i := by
          dsimp only [X]; rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [add_smul, smul_smul]
        rw [h1]; exact hB1_sing _
      -- Evaluate at `t = 0, 1, -1` to extract `[t^2]` and `[t^1]`!
      have hd0 := hdet_t 0
      have hd1 := hdet_t 1
      have hdm := hdet_t (-1)
      simp only [zero_smul, add_zero, one_smul, neg_smul, Matrix.det_fin_three,
        Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.diagonal_apply] at hd0 hd1 hdm
      norm_num at hd0 hd1 hdm
      have h22 : X 2 2 = 0 := by linear_combination (hd1 + hdm - 2 * hd0) / 2
      have hcross : X 0 2 * X 2 0 + X 1 2 * X 2 1 = 0 := by
        -- With `X 2 2 = 0`, `hd1 - hd0 = -(X 0 2 * X 2 0 + X 1 2 * X 2 1)`!
        rw [h22] at hd0 hd1; linear_combination -(hd1 - hd0)
      exact ⟨h22, hcross⟩
    -- By strict fullness of `B1` on `span {e_2}`, `{(X 0 2, X 1 2)}` spans `ℂ^2`!
    have hex_col_basis : ∃ z1 z2 : Fin m → ℂ,
        let X1 := ∑ i : Fin m, z1 i • B1 i
        let X2 := ∑ i : Fin m, z2 i • B1 i
        X1 0 2 * X2 1 2 - X1 1 2 * X2 0 2 ≠ 0 := by
      let U2 := Submodule.span ℂ {(Pi.single (2 : Fin 3) (1 : ℂ) : Fin 3 → ℂ)}
      have hU2_dim : Module.finrank ℂ U2 = 1 :=
        finrank_span_singleton (fun h0 => (one_ne_zero (α := ℂ)) (by simpa using congrFun h0 (2 : Fin 3)))
      have him_gt1 : 1 < Module.finrank ℂ (imageSpan B1 U2) := by
        rw [← hU2_dim]
        exact hB1_strict.2 U2 (fun h => by rw [h, finrank_bot] at hU2_dim; omega)
          (fun h => by rw [h, finrank_top, Module.finrank_fin_fun] at hU2_dim; omega)
      by_contra hall; push Not at hall
      have hall_i : ∀ i j : Fin m, B1 i 0 2 * B1 j 1 2 - B1 i 1 2 * B1 j 0 2 = 0 := fun i j => by
        have h := hall (Pi.single i 1) (Pi.single j 1)
        dsimp only at h
        rw [not_not] at h
        have hi_eq : ∑ l : Fin m, (Pi.single i (1 : ℂ) : Fin m → ℂ) l • B1 l = B1 i := by
          rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (fun hm => absurd (Finset.mem_univ i) hm)]
          simp
        have hj_eq : ∑ l : Fin m, (Pi.single j (1 : ℂ) : Fin m → ℂ) l • B1 l = B1 j := by
          rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (fun hm => absurd (Finset.mem_univ j) hm)]
          simp
        rwa [hi_eq, hj_eq] at h
      have h22_i : ∀ i : Fin m, B1 i 2 2 = 0 := fun i => by
        have h := (hX_rels (Pi.single i 1)).1
        rwa [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ i) h),
          Pi.single_eq_same, one_smul] at h
      by_cases hzero : ∀ i : Fin m, B1 i *ᵥ (Pi.single 2 1) = 0
      · have hbot : imageSpan B1 U2 = ⊥ :=
          le_bot_iff.mp (iSup_le fun i => by
            rintro y ⟨x, hx, rfl⟩; rw [Submodule.mem_bot]
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
            rw [Matrix.toLin'_apply, Matrix.mulVec_smul, hzero i, smul_zero])
        rw [hbot, finrank_bot] at him_gt1; omega
      · push Not at hzero; obtain ⟨i0, hi0⟩ := hzero
        have hle : imageSpan B1 U2 ≤ Submodule.span ℂ {B1 i0 *ᵥ (Pi.single 2 1)} := by
          refine iSup_le fun j => ?_
          rintro y ⟨x, hx, rfl⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          have hv : ∀ k : Fin m, B1 k *ᵥ (Pi.single 2 1) = ![B1 k 0 2, B1 k 1 2, 0] := fun k => by
            ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h22_i k]
          have hprop : ∃ μ : ℂ, B1 j *ᵥ (Pi.single 2 1) = μ • (B1 i0 *ᵥ (Pi.single 2 1)) := by
            rw [hv j, hv i0]
            have hdet := hall_i i0 j
            by_cases h0 : B1 i0 0 2 ≠ 0
            · refine ⟨B1 j 0 2 / B1 i0 0 2, ?_⟩
              ext r; fin_cases r
              · change B1 j 0 2 = (B1 j 0 2 / B1 i0 0 2) * B1 i0 0 2
                rw [div_mul_cancel₀ _ h0]
              · change B1 j 1 2 = (B1 j 0 2 / B1 i0 0 2) * B1 i0 1 2
                field_simp [h0]; linear_combination hdet
              · change (0 : ℂ) = (B1 j 0 2 / B1 i0 0 2) * 0; ring
            · push Not at h0
              have h1 : B1 i0 1 2 ≠ 0 := fun h1 => hi0 (by rw [hv i0]; ext r; fin_cases r <;> simp [h0, h1])
              refine ⟨B1 j 1 2 / B1 i0 1 2, ?_⟩
              ext r; fin_cases r
              · change B1 j 0 2 = (B1 j 1 2 / B1 i0 1 2) * B1 i0 0 2
                rw [h0, mul_zero]
                have hdet0 : -(B1 i0 1 2 * B1 j 0 2) = 0 := by rw [h0, zero_mul, zero_sub] at hdet; exact hdet
                exact (mul_eq_zero.mp (neg_eq_zero.mp hdet0)).resolve_left h1
              · change B1 j 1 2 = (B1 j 1 2 / B1 i0 1 2) * B1 i0 1 2
                rw [div_mul_cancel₀ _ h1]
              · change (0 : ℂ) = (B1 j 1 2 / B1 i0 1 2) * 0; ring
          obtain ⟨μ, hμ⟩ := hprop
          rw [Matrix.toLin'_apply, Matrix.mulVec_smul, hμ, smul_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        have hdim := Submodule.finrank_mono hle
        rw [finrank_span_singleton hi0] at hdim; omega
    obtain ⟨z1, z2, hcol_det⟩ := hex_col_basis
    let X1 : Matrix (Fin 3) (Fin 3) ℂ := ∑ i : Fin m, z1 i • B1 i
    let X2 : Matrix (Fin 3) (Fin 3) ℂ := ∑ i : Fin m, z2 i • B1 i
    -- Conjugate by `Cmat = [[X1 0 2, X2 0 2, 0], [X1 1 2, X2 1 2, 0], [0, 0, 1]]` to fix `diag(1, 1, 0)` and
    -- send `c(X1) = (1, 0)`, `c(X2) = (0, 1)`!
    let Cmat : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![X1 0 2, X2 0 2, 0], ![X1 1 2, X2 1 2, 0], ![0, 0, 1]]
    have hCmat_det : Cmat.det = X1 0 2 * X2 1 2 - X1 1 2 * X2 0 2 := by
      simp [Cmat, Matrix.det_fin_three]; ring
    have hCmat_unit : IsUnit Cmat.det := isUnit_iff_ne_zero.mpr (hCmat_det ▸ hcol_det)
    let B2 : Fin m → Matrix (Fin 3) (Fin 3) ℂ := fun i => Cmat⁻¹ * B1 i * Cmat
    have hB2_diag : ∑ i : Fin m, c0 i • B2 i = Matrix.diagonal ![1, 1, 0] := by
      have h1 : ∑ i : Fin m, c0 i • B2 i = Cmat⁻¹ * (∑ i : Fin m, c0 i • B1 i) * Cmat := by
        dsimp only [B2]; rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mul_smul, Matrix.smul_mul]
      rw [h1, hA1_diag]
      have hCmul : Cmat * (Cmat⁻¹ * Matrix.diagonal ![1, 1, 0] * Cmat) = Cmat * Matrix.diagonal ![1, 1, 0] := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Cmat hCmat_unit, Matrix.one_mul]
        ext r c; fin_cases r <;> fin_cases c <;> simp [Cmat, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
      calc Cmat⁻¹ * Matrix.diagonal ![1, 1, 0] * Cmat
          = (Cmat⁻¹ * Cmat) * (Cmat⁻¹ * Matrix.diagonal ![1, 1, 0] * Cmat) := by
              rw [Matrix.nonsing_inv_mul Cmat hCmat_unit, Matrix.one_mul]
        _ = Cmat⁻¹ * (Cmat * (Cmat⁻¹ * Matrix.diagonal ![1, 1, 0] * Cmat)) := by rw [Matrix.mul_assoc]
        _ = Cmat⁻¹ * (Cmat * Matrix.diagonal ![1, 1, 0]) := by rw [hCmul]
        _ = (Cmat⁻¹ * Cmat) * Matrix.diagonal ![1, 1, 0] := by rw [← Matrix.mul_assoc]
        _ = Matrix.diagonal ![1, 1, 0] := by rw [Matrix.nonsing_inv_mul Cmat hCmat_unit, Matrix.one_mul]
    let Y1 : Matrix (Fin 3) (Fin 3) ℂ := ∑ i : Fin m, z1 i • B2 i
    let Y2 : Matrix (Fin 3) (Fin 3) ℂ := ∑ i : Fin m, z2 i • B2 i
    have hY1_col : Y1 0 2 = 1 ∧ Y1 1 2 = 0 ∧ Y1 2 2 = 0 := by
      have h1 : Cmat * Y1 = X1 * Cmat := by
        have hY : Y1 = Cmat⁻¹ * X1 * Cmat := by
          dsimp only [Y1, X1, B2]; rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mul_smul, Matrix.smul_mul]
        rw [hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Cmat hCmat_unit, Matrix.one_mul]
      have hcol2 : Cmat *ᵥ (fun r => Y1 r 2) = fun r => X1 r 2 := by
        ext r
        have h := congrFun (congrFun h1 r) 2
        simpa [Cmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
      have hX1_22 : X1 2 2 = 0 := (hX_rels z1).1
      have heq : (fun r => Y1 r 2) = ![1, 0, 0] := by
        have hC_e0 : Cmat *ᵥ ![1, 0, 0] = fun r => X1 r 2 := by
          ext r; fin_cases r <;> simp [Cmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hX1_22]
        have hinj : Function.Injective (Matrix.toLin' Cmat) := by
          intro x y hxy; have := congrArg (Cmat⁻¹ *ᵥ ·) hxy
          simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Cmat hCmat_unit] using this
        exact hinj (by simpa [Matrix.toLin'_apply] using hcol2.trans hC_e0.symm)
      exact ⟨congrFun heq 0, congrFun heq 1, congrFun heq 2⟩
    have hY2_col : Y2 0 2 = 0 ∧ Y2 1 2 = 1 ∧ Y2 2 2 = 0 := by
      have h1 : Cmat * Y2 = X2 * Cmat := by
        have hY : Y2 = Cmat⁻¹ * X2 * Cmat := by
          dsimp only [Y2, X2, B2]; rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mul_smul, Matrix.smul_mul]
        rw [hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Cmat hCmat_unit, Matrix.one_mul]
      have hcol2 : Cmat *ᵥ (fun r => Y2 r 2) = fun r => X2 r 2 := by
        ext r; have h := congrFun (congrFun h1 r) 2
        simpa [Cmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
      have hX2_22 : X2 2 2 = 0 := (hX_rels z2).1
      have heq : (fun r => Y2 r 2) = ![0, 1, 0] := by
        have hC_e1 : Cmat *ᵥ ![0, 1, 0] = fun r => X2 r 2 := by
          ext r; fin_cases r <;> simp [Cmat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hX2_22]
        have hinj : Function.Injective (Matrix.toLin' Cmat) := by
          intro x y hxy; have := congrArg (Cmat⁻¹ *ᵥ ·) hxy
          simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Cmat hCmat_unit] using this
        exact hinj (by simpa [Matrix.toLin'_apply] using hcol2.trans hC_e1.symm)
      exact ⟨congrFun heq 0, congrFun heq 1, congrFun heq 2⟩
    -- Every `Z = ∑ z i • B2 i` satisfies `Z 2 2 = 0` and `Z 0 2 * Z 2 0 + Z 1 2 * Z 2 1 = 0`!
    have hB2_sing : ∀ z : Fin m → ℂ, (∑ i : Fin m, z i • B2 i).det = 0 := fun z => by
      have h1 : ∑ i : Fin m, z i • B2 i = Cmat⁻¹ * (∑ i : Fin m, z i • B1 i) * Cmat := by
        dsimp only [B2]; rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by simp [Matrix.mul_smul, Matrix.smul_mul]
      rw [h1, Matrix.det_mul, Matrix.det_mul, hB1_sing z, mul_zero, zero_mul]
    have hZ_rels : ∀ z : Fin m → ℂ,
        let Z := ∑ i : Fin m, z i • B2 i
        Z 2 2 = 0 ∧ Z 0 2 * Z 2 0 + Z 1 2 * Z 2 1 = 0 := fun z => by
      intro Z
      have hdet_t : ∀ t : ℂ, (Z + t • Matrix.diagonal ![1, 1, 0]).det = 0 := fun t => by
        rw [← hB2_diag]
        have h1 : Z + t • ∑ i : Fin m, c0 i • B2 i = ∑ i : Fin m, (z i + t * c0 i) • B2 i := by
          dsimp only [Z]; rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [add_smul, smul_smul]
        rw [h1]; exact hB2_sing _
      have hd0 := hdet_t 0; have hd1 := hdet_t 1; have hdm := hdet_t (-1)
      simp only [zero_smul, add_zero, one_smul, neg_smul, Matrix.det_fin_three,
        Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.diagonal_apply] at hd0 hd1 hdm
      norm_num at hd0 hd1 hdm
      have h22 : Z 2 2 = 0 := by linear_combination (hd1 + hdm - 2 * hd0) / 2
      have hcross : Z 0 2 * Z 2 0 + Z 1 2 * Z 2 1 = 0 := by
        rw [h22] at hd0 hd1; linear_combination -(hd1 - hd0)
      exact ⟨h22, hcross⟩
    -- Polarize `Z 0 2 * Z 2 0 + Z 1 2 * Z 2 1 = 0` against `Y1` and `Y2`:
    have hY1_20 : Y1 2 0 = 0 := by
      have h := (hZ_rels z1).2
      change Y1 0 2 * Y1 2 0 + Y1 1 2 * Y1 2 1 = 0 at h
      rw [hY1_col.1, hY1_col.2.1] at h; simpa using h
    have hY2_21 : Y2 2 1 = 0 := by
      have h := (hZ_rels z2).2
      change Y2 0 2 * Y2 2 0 + Y2 1 2 * Y2 2 1 = 0 at h
      rw [hY2_col.1, hY2_col.2.1] at h; simpa using h
    have hY12_row : Y1 2 1 + Y2 2 0 = 0 := by
      have h := (hZ_rels (z1 + z2)).2
      have hsum : ∑ i : Fin m, (z1 + z2) i • B2 i = Y1 + Y2 := by
        dsimp only [Y1, Y2]; simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [hsum] at h
      simp only [Matrix.add_apply, hY1_col.1, hY1_col.2.1, hY2_col.1, hY2_col.2.1, hY1_20, hY2_21] at h
      linear_combination h
    -- For every `z`, `Z 2 0 = -Y1 2 1 * Z 1 2` and `Z 2 1 = Y1 2 1 * Z 0 2`!
    have hrow_of_col : ∀ z : Fin m → ℂ,
        let Z := ∑ i : Fin m, z i • B2 i
        Z 2 0 = -(Y1 2 1) * Z 1 2 ∧ Z 2 1 = (Y1 2 1) * Z 0 2 := fun z => by
      intro Z
      have h1 := (hZ_rels (z + z1)).2
      have hs1 : ∑ i : Fin m, (z + z1) i • B2 i = Z + Y1 := by
        dsimp only [Z, Y1]; simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [hs1] at h1
      have hz0 := (hZ_rels z).2
      simp only [Matrix.add_apply, hY1_col.1, hY1_col.2.1, hY1_20] at h1
      have hr0 : Z 2 0 = -(Y1 2 1) * Z 1 2 := by linear_combination h1 - hz0
      have h2 := (hZ_rels (z + z2)).2
      have hs2 : ∑ i : Fin m, (z + z2) i • B2 i = Z + Y2 := by
        dsimp only [Z, Y2]; simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [hs2] at h2
      simp only [Matrix.add_apply, hY2_col.1, hY2_col.2.1, hY2_21] at h2
      have hr1 : Z 2 1 = (Y1 2 1) * Z 0 2 := by linear_combination h2 - hz0 - Z 0 2 * hY12_row
      exact ⟨hr0, hr1⟩
    -- `Y1 2 1 ≠ 0` by fullness of `B2` (otherwise row 2 of every `B2 i` is zero)!
    have hα_ne : Y1 2 1 ≠ 0 := by
      intro h0
      have hCmat_inv_unit : IsUnit Cmat⁻¹.det := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact isUnit_iff_ne_zero.mpr (inv_ne_zero hCmat_unit.ne_zero)
      have hB2_full : IsFull B2 := isFull_mul_mul hCmat_inv_unit hCmat_unit hB1_strict.1
      have hrow2_0 : ∀ i : Fin m, ∀ c : Fin 3, B2 i 2 c = 0 := fun i c => by
        have hsum_i : ∑ l : Fin m, (Pi.single i (1 : ℂ) : Fin m → ℂ) l • B2 l = B2 i := by
          rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ i) h)]
          simp
        have hr := hrow_of_col (Pi.single i 1)
        have h22 := (hZ_rels (Pi.single i 1)).1
        dsimp only at hr h22
        simp only [hsum_i, h0, neg_zero, zero_mul] at hr
        rw [hsum_i] at h22
        match c with
        | 0 => exact hr.1
        | 1 => exact hr.2
        | 2 => exact h22
      have him_le : imageSpan B2 ⊤ ≤ Submodule.span ℂ {(Pi.single 0 (1 : ℂ) : Fin 3 → ℂ), (Pi.single 1 1)} := by
        refine iSup_le fun i => ?_
        rintro y ⟨x, _, rfl⟩
        have hy2 : (B2 i *ᵥ x) 2 = 0 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hrow2_0 i]
        have hdecomp : B2 i *ᵥ x = (B2 i *ᵥ x) 0 • Pi.single 0 1 + (B2 i *ᵥ x) 1 • Pi.single 1 1 := by
          ext r; fin_cases r <;> simp [hy2]
        rw [Matrix.toLin'_apply, hdecomp]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hdim_le : Module.finrank ℂ (Submodule.span ℂ {(Pi.single (0 : Fin 3) (1 : ℂ) : Fin 3 → ℂ), (Pi.single 1 1)}) ≤ 2 := by
        refine (finrank_span_le_card _).trans ?_
        have hcard : ({(Pi.single (0 : Fin 3) (1 : ℂ) : Fin 3 → ℂ), (Pi.single 1 1)} : Set (Fin 3 → ℂ)).toFinset.card ≤ 2 := by
          rw [Set.toFinset_insert, Set.toFinset_singleton]
          exact (Finset.card_insert_le _ _).trans (by simp)
        exact_mod_cast hcard
      have := hB2_full ⊤
      have h1 := Submodule.finrank_mono him_le
      rw [finrank_top, Module.finrank_fin_fun] at this; omega
    -- Scale row 2 by `α⁻¹` (`Dα = diag(1, 1, α⁻¹)`) and right-multiply by `J2 = [[0, 1, 0], [-1, 0, 0], [0, 0, 1]]`!
    -- Set `W(z) = Dα * (∑ z i • B2 i) * J2`: then row 2 and col 2 of `W(z)` are ALWAYS skew-symmetric!
    let α := Y1 2 1
    let Dα : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, α⁻¹]
    let J2 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]]
    have hDα_unit : IsUnit Dα.det := by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp [α, hα_ne]
    have hJ2_unit : IsUnit J2.det := by
      have : J2.det = 1 := by simp [J2, Matrix.det_fin_three]
      rw [this]; exact isUnit_one
    let W : (Fin m → ℂ) → Matrix (Fin 3) (Fin 3) ℂ := fun z => Dα * (∑ i : Fin m, z i • B2 i) * J2
    have hW_add : ∀ a b : Fin m → ℂ, W (a + b) = W a + W b := fun a b => by
      dsimp only [W]
      have hs : ∑ i : Fin m, (a + b) i • B2 i = (∑ i : Fin m, a i • B2 i) + ∑ i : Fin m, b i • B2 i := by
        simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      rw [hs, Matrix.mul_add, Matrix.add_mul]
    have hW_smul : ∀ (c : ℂ) (a : Fin m → ℂ), W (c • a) = c • W a := fun c a => by
      dsimp only [W]
      have hs : ∑ i : Fin m, (c • a) i • B2 i = c • ∑ i : Fin m, a i • B2 i := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [smul_smul]
      rw [hs, Matrix.mul_smul, Matrix.smul_mul]
    have hW_det0 : ∀ z : Fin m → ℂ, (W z).det = 0 := fun z => by
      dsimp only [W]; rw [Matrix.det_mul, Matrix.det_mul, hB2_sing z, mul_zero, zero_mul]
    -- Explicit skew border of `W z` (`W z 2 2 = 0`, `W z 2 0 = -W z 0 2`, `W z 2 1 = -W z 1 2`)!
    have hW_border : ∀ z : Fin m → ℂ,
        W z 2 2 = 0 ∧ W z 2 0 = -W z 0 2 ∧ W z 2 1 = -W z 1 2 := fun z => by
      have hr := hrow_of_col z
      have h22 := (hZ_rels z).1
      set Z : Matrix (Fin 3) (Fin 3) ℂ := ∑ i : Fin m, z i • B2 i
      have hW_eq : W z = Dα * Z * J2 := rfl
      rw [hW_eq]
      refine ⟨?_, ?_, ?_⟩
      · simp [Dα, J2, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three, h22]
      · simp [Dα, J2, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three, hr.2, α,
          inv_mul_cancel_left₀ hα_ne]
      · simp [Dα, J2, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three, hr.1, α,
          inv_mul_cancel_left₀ hα_ne]
    -- Determinant formula: for every `z`, `W z 1 1 * u^2 - (W z 0 1 + W z 1 0) * u * v + W z 0 0 * v^2 = 0`!
    have hW_cubic : ∀ z : Fin m → ℂ,
        W z 1 1 * (W z 0 2) ^ 2 - (W z 0 1 + W z 1 0) * (W z 0 2) * (W z 1 2) +
          W z 0 0 * (W z 1 2) ^ 2 = 0 := fun z => by
      have hd := hW_det0 z
      have hb := hW_border z
      rw [Matrix.det_fin_three, hb.1, hb.2.1, hb.2.2] at hd
      linear_combination hd
    have hW1_uv : W z1 0 2 = 1 ∧ W z1 1 2 = 0 := by
      constructor <;> simp [W, Dα, J2, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three,
        show ∑ i : Fin m, z1 i • B2 i = Y1 from rfl, hY1_col.1, hY1_col.2.1]
    have hW2_uv : W z2 0 2 = 0 ∧ W z2 1 2 = 1 := by
      constructor <;> simp [W, Dα, J2, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three,
        show ∑ i : Fin m, z2 i • B2 i = Y2 from rfl, hY2_col.1, hY2_col.2.1]
    have hW1_11 : W z1 1 1 = 0 := by
      have h := hW_cubic z1; rw [hW1_uv.1, hW1_uv.2] at h; simpa using h
    have hW2_00 : W z2 0 0 = 0 := by
      have h := hW_cubic z2; rw [hW2_uv.1, hW2_uv.2] at h; simpa using h
    -- Evaluate `hW_cubic (z1 + t • z2)` at `t = 1` and `t = -1` to get `(q+r)(W1) = s(W2)` and `(q+r)(W2) = p(W1)`!
    have hW12_ids : W z1 0 1 + W z1 1 0 = W z2 1 1 ∧ W z2 0 1 + W z2 1 0 = W z1 0 0 := by
      have hc : ∀ t : ℂ, t * (W z2 1 1 - (W z1 0 1 + W z1 1 0)) +
          t ^ 2 * (W z1 0 0 - (W z2 0 1 + W z2 1 0)) = 0 := fun t => by
        have h := hW_cubic (z1 + t • z2)
        rw [hW_add, hW_smul] at h
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          hW1_uv.1, hW1_uv.2, hW2_uv.1, hW2_uv.2, hW1_11, hW2_00] at h
        linear_combination h
      have h1 := hc 1; have hm := hc (-1)
      constructor
      · linear_combination -(h1 - hm) / 2
      · linear_combination -(h1 + hm) / 2
    -- Set `S := [[1, 0, 0], [0, 1, 0], [-W z1 0 0, -W z2 1 1, 1]]`: prove `(W z * S)ᵀ = -(W z * S)` for ALL `z`!
    let p00 := W z1 0 0
    let s11 := W z2 1 1
    let Smat : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-p00, -s11, 1]]
    have hSmat_unit : IsUnit Smat.det := by
      have : Smat.det = 1 := by simp [Smat, Matrix.det_fin_three]
      rw [this]; exact isUnit_one
    have hWS_skew : ∀ z : Fin m → ℂ, (W z * Smat)ᵀ = -(W z * Smat) := by
      intro z
      -- Decompose `z = u • z1 + v • z2 + z0` where `W z0 0 2 = 0` and `W z0 1 2 = 0`!
      let u := W z 0 2
      let v := W z 1 2
      let z0 : Fin m → ℂ := z - u • z1 - v • z2
      have hz0_uv : W z0 0 2 = 0 ∧ W z0 1 2 = 0 := by
        have hW0 : W z0 = W z - u • W z1 - v • W z2 := by
          have : z0 = z + (-u) • z1 + (-v) • z2 := by ext i; simp [z0]; ring
          rw [this, hW_add, hW_add, hW_smul, hW_smul]
          ext r c; simp; ring
        rw [hW0]
        exact ⟨by simp [u, hW1_uv.1, hW2_uv.1], by simp [v, hW1_uv.2, hW2_uv.2]⟩
      -- Show `W z0` is ALREADY skew-symmetric using `hW_cubic (z0 + a • z1 + b • z2)`!
      have hW0_top : W z0 1 1 = 0 ∧ W z0 0 0 = 0 ∧ W z0 0 1 + W z0 1 0 = 0 := by
        have hcub : ∀ a b : ℂ, W z0 1 1 * a ^ 2 - (W z0 0 1 + W z0 1 0) * a * b + W z0 0 0 * b ^ 2 = 0 := fun a b => by
          have h := hW_cubic (z0 + a • z1 + b • z2)
          rw [hW_add, hW_add, hW_smul, hW_smul] at h
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
            hz0_uv.1, hz0_uv.2, hW1_uv.1, hW1_uv.2, hW2_uv.1, hW2_uv.2, hW1_11, hW2_00] at h
          linear_combination h + a ^ 2 * b * hW12_ids.1 + a * b ^ 2 * hW12_ids.2
        have h10 := hcub 1 0
        have h01 := hcub 0 1
        have h11 := hcub 1 1
        refine ⟨by simpa using h10, by simpa using h01, ?_⟩
        linear_combination -(h11 - h10 - h01)
      have hW0_skew : (W z0 * Smat)ᵀ = -(W z0 * Smat) := by
        have hb := hW_border z0
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [Smat, Matrix.mul_apply, Fin.sum_univ_three, hb.1, hb.2.1, hb.2.2,
            hz0_uv.1, hz0_uv.2, hW0_top.1, hW0_top.2.1]
        · linear_combination hW0_top.2.2
        · linear_combination hW0_top.2.2
      have hW1_skew : (W z1 * Smat)ᵀ = -(W z1 * Smat) := by
        have hb := hW_border z1
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [Smat, Matrix.mul_apply, Fin.sum_univ_three, hb.1, hb.2.1, hb.2.2,
            hW1_uv.1, hW1_uv.2, hW1_11, p00, s11]
        · linear_combination hW12_ids.1
        · linear_combination hW12_ids.1
      have hW2_skew : (W z2 * Smat)ᵀ = -(W z2 * Smat) := by
        have hb := hW_border z2
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [Smat, Matrix.mul_apply, Fin.sum_univ_three, hb.1, hb.2.1, hb.2.2,
            hW2_uv.1, hW2_uv.2, hW2_00, p00, s11]
        · linear_combination hW12_ids.2
        · linear_combination hW12_ids.2
      have hz_eq : W z * Smat = W z0 * Smat + u • (W z1 * Smat) + v • (W z2 * Smat) := by
        have hz : z = z0 + u • z1 + v • z2 := by ext i; simp [z0]; ring
        rw [hz, hW_add, hW_add, hW_smul, hW_smul, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
      rw [hz_eq, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        hW0_skew, hW1_skew, hW2_skew]
      simp [smul_neg]; abel
    -- Unpack `W (Pi.single i 1) * Smat = L * B i * R` with invertible `L, R`, then set `H := R * L⁻¹ᵀ`!
    let L : Matrix (Fin 3) (Fin 3) ℂ := Dα * Cmat⁻¹ * P1
    let R : Matrix (Fin 3) (Fin 3) ℂ := Q1 * Cmat * J2 * Smat
    have hCmat_inv_unit' : IsUnit Cmat⁻¹.det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hCmat_unit.ne_zero)
    have hL_unit : IsUnit L.det := by
      dsimp only [L]; rw [Matrix.det_mul, Matrix.det_mul]
      exact (hDα_unit.mul hCmat_inv_unit').mul hP1_unit
    have hL_inv_unit : IsUnit L⁻¹.det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hL_unit.ne_zero)
    have hR_unit : IsUnit R.det := by
      dsimp only [R]; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
      exact ((hQ1_unit.mul hCmat_unit).mul hJ2_unit).mul hSmat_unit
    let H : Matrix (Fin 3) (Fin 3) ℂ := R * L⁻¹ᵀ
    have hH_unit : IsUnit H.det := by
      dsimp only [H]; rw [Matrix.det_mul, Matrix.det_transpose]
      exact hR_unit.mul hL_inv_unit
    refine ⟨H, hH_unit, fun i => ?_⟩
    have hLi : W (Pi.single i 1) * Smat = L * B i * R := by
      dsimp only [W, B2, B1, L, R]
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ i) h),
        Pi.single_eq_same, one_smul]
      simp only [Matrix.mul_assoc]
    have hsk := hWS_skew (Pi.single i 1)
    rw [hLi] at hsk
    have hBH : B i * H = L⁻¹ * (L * B i * R) * L⁻¹ᵀ := by
      dsimp only [H]
      calc B i * (R * L⁻¹ᵀ)
          = (L⁻¹ * L) * B i * R * L⁻¹ᵀ := by rw [Matrix.nonsing_inv_mul L hL_unit, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = L⁻¹ * (L * B i * R) * L⁻¹ᵀ := by simp only [Matrix.mul_assoc]
    rw [hBH, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsk,
      Matrix.neg_mul, Matrix.mul_neg]
    simp only [Matrix.mul_assoc]

private lemma star_dotProduct_mulVec_conjTranspose (A : Matrix (Fin 3) (Fin 3) ℂ) (x v : Fin 3 → ℂ) :
    star x ⬝ᵥ (A *ᵥ v) = star (Aᴴ *ᵥ x) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, Complex.star_def,
    map_sum, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

set_option maxHeartbeats 800000 in
/-- **Dimension-three balanced singular unitary skew-reduction**:
every balanced (`∑ B_iᴴ B_i = 1`, `∑ B_i B_iᴴ = 1`), full, identically singular complex `3 × 3`
tuple `B : Fin m → M_3(ℂ)` is right-unitarily equivalent to a skew-symmetric tuple:
there exists a unitary matrix `V` (`Vᴴ * V = 1`, `V * Vᴴ = 1`) such that `(B i * V)ᵀ = -(B i * V)`
for every `i : Fin m`. -/
theorem dim3_balanced_singular_unitary_skew {m : ℕ}
    (B : Fin m → Matrix (Fin 3) (Fin 3) ℂ)
    (hbalL : ∑ i : Fin m, (B i)ᴴ * B i = 1)
    (hbalR : ∑ i : Fin m, B i * (B i)ᴴ = 1)
    (hfull : IsFull B)
    (hsing : ∀ z : Fin m → ℂ, (∑ i : Fin m, z i • B i).det = 0) :
    ∃ V : Matrix (Fin 3) (Fin 3) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ∀ i : Fin m, (B i * V)ᵀ = -(B i * V) := by
  classical
  have hstrict : IsStrictlyFull B := dim3_singular_isStrictlyFull B hfull hsing
  -- Step 3: Use balancing + strict fullness of `Bᴴ` to prove `H * Hᴴ = λ • 1`, so `V := (1/√λ) • H` is unitary!
  obtain ⟨H, hH_unit, hH_skew⟩ := dim3_singular_exists_skew_right_equiv B hfull hsing hstrict
  let M : Matrix (Fin 3) (Fin 3) ℂ := H * Hᴴ
  let N : Matrix (Fin 3) (Fin 3) ℂ := (Hᴴ * H)ᵀ
  have hM_herm : M.IsHermitian := by
    dsimp only [M]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hM_bal : ∑ i : Fin m, B i * M * (B i)ᴴ = N := by
    have hterm : ∀ i : Fin m, B i * M * (B i)ᴴ = Hᵀ * ((B i)ᴴ * B i)ᵀ * (Hᴴ)ᵀ := fun i => by
      have h1 : (B i * H) * (B i * H)ᴴ = B i * M * (B i)ᴴ := by
        dsimp only [M]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      have h2 : (B i * H) * (B i * H)ᴴ = (-(B i * H)ᵀ) * (-(B i * H)ᵀ)ᴴ := by rw [hH_skew i, neg_neg]
      rw [← h1, h2, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        Matrix.transpose_mul, Matrix.conjTranspose_mul, Matrix.transpose_mul]
      have hconj_T : ∀ A : Matrix (Fin 3) (Fin 3) ℂ, (Aᵀ)ᴴ = (Aᴴ)ᵀ := fun A => by
        ext r c; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [hconj_T (B i), hconj_T H, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (B i)ᵀ ((B i)ᴴ)ᵀ,
        ← Matrix.transpose_mul]
    simp_rw [hterm]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.transpose_sum, hbalL, Matrix.transpose_one,
      Matrix.mul_one, ← Matrix.transpose_mul]
  -- Spectral theorem for `M`: pick maximal eigenvalue `λ > 0` of `M`!
  obtain ⟨U, ev, hUl, hUr, hspec⟩ := exists_spectral_decomp hM_herm
  obtain ⟨pmax, _, hmax⟩ := Finset.univ.exists_max_image ev Finset.univ_nonempty
  set lam : ℝ := ev pmax
  have hM_pos : ∀ x : Fin 3 → ℂ, x ≠ 0 → 0 < (star x ⬝ᵥ M *ᵥ x).re := fun x hx => by
    dsimp only [M]
    rw [dotProduct_mul_conjTranspose_self, re_dotProduct_star_self]
    have hHx_ne : Hᴴ *ᵥ x ≠ 0 := by
      intro h0
      have hH_h : IsUnit Hᴴ.det := by
        rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (by simp [hH_unit.ne_zero])
      have h1 := congrArg (Hᴴ⁻¹ *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Hᴴ hH_h, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact hx h1
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hHx_ne
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨r, Finset.mem_univ r, sq_pos_of_pos (norm_pos_iff.mpr hr)⟩
  have hlam_pos : 0 < lam := by
    let u : Fin 3 → ℂ := fun r => U r pmax
    have hun : star u ⬝ᵥ u = 1 := by
      have := congrFun (congrFun hUl pmax) pmax
      simpa [u, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    have hu_ne : u ≠ 0 := fun h0 => by rw [h0, dotProduct_zero] at hun; exact zero_ne_one hun
    have hMu : M *ᵥ u = (lam : ℂ) • u := by
      ext r
      have h1 : M * U = U * Matrix.diagonal (fun q => (ev q : ℂ)) := by
        calc M * U = U * Matrix.diagonal (fun q => (ev q : ℂ)) * (Uᴴ * U) := by rw [hspec]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun q => (ev q : ℂ)) := by rw [hUl, Matrix.mul_one]
      have h2 := congrFun (congrFun h1 r) pmax
      rw [Matrix.mul_diagonal] at h2
      simpa [u, lam, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h2
    have heq : (star u ⬝ᵥ M *ᵥ u).re = lam := by
      rw [hMu, dotProduct_smul, hun, smul_eq_mul, mul_one, Complex.ofReal_re]
    rw [← heq]; exact hM_pos u hu_ne
  -- Show `lam • 1 - M` is PSD, and its kernel is `E_src := ker ((lam : ℂ) • 1 - M)`!
  have hdiff_M : (lam : ℂ) • 1 - M = U * Matrix.diagonal (fun q => ((lam - ev q : ℝ) : ℂ)) * Uᴴ := by
    rw [hspec]
    calc (lam : ℂ) • 1 - U * Matrix.diagonal (fun q => (ev q : ℂ)) * Uᴴ
        = U * ((lam : ℂ) • 1 - Matrix.diagonal (fun q => (ev q : ℂ))) * Uᴴ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUr]
      _ = U * Matrix.diagonal (fun q => ((lam - ev q : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext r c; by_cases h : r = c <;> simp [h]
  have hquad_M : ∀ x : Fin 3 → ℂ,
      (star x ⬝ᵥ ((lam : ℂ) • 1 - M) *ᵥ x).re = ∑ q : Fin 3, (lam - ev q) * ‖(Uᴴ *ᵥ x) q‖ ^ 2 := fun x => by
    rw [hdiff_M]
    set y := Uᴴ *ᵥ x
    have h1 : (U * Matrix.diagonal (fun q => ((lam - ev q : ℝ) : ℂ)) * Uᴴ) *ᵥ x =
        U *ᵥ (Matrix.diagonal (fun q => ((lam - ev q : ℝ) : ℂ)) *ᵥ y) := by
      dsimp only [y]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [h1, star_dotProduct_mulVec_conjTranspose U x]
    change (star y ⬝ᵥ Matrix.diagonal (fun q => ((lam - ev q : ℝ) : ℂ)) *ᵥ y).re = _
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mulVec_diagonal, Pi.star_apply, mul_left_comm, Complex.re_ofReal_mul,
      Complex.star_def, re_conj_mul_self]
  have hlamM_psd : ∀ x : Fin 3 → ℂ, 0 ≤ (star x ⬝ᵥ ((lam : ℂ) • 1 - M) *ᵥ x).re := fun x => by
    rw [hquad_M]
    exact Finset.sum_nonneg fun q _ => mul_nonneg (sub_nonneg.mpr (hmax q (Finset.mem_univ q))) (sq_nonneg _)
  have hlamM_ker_of_zero : ∀ x : Fin 3 → ℂ,
      (star x ⬝ᵥ ((lam : ℂ) • 1 - M) *ᵥ x).re = 0 → ((lam : ℂ) • 1 - M) *ᵥ x = 0 := fun x hx0 => by
    rw [hquad_M] at hx0
    set y := Uᴴ *ᵥ x
    have hterm0 : ∀ q : Fin 3, (lam - ev q) * ‖y q‖ ^ 2 = 0 := fun q =>
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        mul_nonneg (sub_nonneg.mpr (hmax r (Finset.mem_univ r))) (sq_nonneg _)).mp hx0 q (Finset.mem_univ q)
    have hdiag0 : Matrix.diagonal (fun q => ((lam - ev q : ℝ) : ℂ)) *ᵥ y = 0 := by
      ext q; rw [Matrix.mulVec_diagonal]
      rcases mul_eq_zero.mp (hterm0 q) with hl | hyq
      · simp [hl]
      · simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hyq)]
    rw [hdiff_M, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change U *ᵥ (Matrix.diagonal (fun q => ((lam - ev q : ℝ) : ℂ)) *ᵥ y) = 0
    rw [hdiag0, Matrix.mulVec_zero]
  -- `E_tgt := ker (lam • 1 - N)` maps into `E_src := ker (lam • 1 - M)` under EVERY `(B i)ᴴ`!
  let E_src : Submodule ℂ (Fin 3 → ℂ) := LinearMap.ker (Matrix.toLin' ((lam : ℂ) • 1 - M))
  let E_tgt : Submodule ℂ (Fin 3 → ℂ) := LinearMap.ker (Matrix.toLin' ((lam : ℂ) • 1 - N))
  have hmaps : ∀ i : Fin m, Submodule.map (Matrix.toLin' (B i)ᴴ) E_tgt ≤ E_src := by
    intro i; rintro _ ⟨y, hy, rfl⟩
    have hbal_diff : ∑ j : Fin m, B j * ((lam : ℂ) • 1 - M) * (B j)ᴴ = (lam : ℂ) • 1 - N := by
      simp_rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hbalR, hM_bal]
    have hsum0 : ∑ j : Fin m, (star ((B j)ᴴ *ᵥ y) ⬝ᵥ ((lam : ℂ) • 1 - M) *ᵥ ((B j)ᴴ *ᵥ y)).re = 0 := by
      have h1 : ∑ j : Fin m, (star ((B j)ᴴ *ᵥ y) ⬝ᵥ ((lam : ℂ) • 1 - M) *ᵥ ((B j)ᴴ *ᵥ y)).re =
          (star y ⬝ᵥ ((lam : ℂ) • 1 - N) *ᵥ y).re := by
        rw [← hbal_diff, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact congrArg Complex.re (by
          rw [← star_dotProduct_mulVec_conjTranspose (B j) y, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc])
      rw [h1, show ((lam : ℂ) • 1 - N) *ᵥ y = 0 from hy, dotProduct_zero, Complex.zero_re]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hlamM_psd ((B j)ᴴ *ᵥ y)).mp hsum0 i (Finset.mem_univ i)
    exact hlamM_ker_of_zero _ hi0
  -- Compare `finrank E_tgt = finrank E_src`:
  -- First, `Hᴴ *ᵥ ·` gives `E_src ≃ₗ[ℂ] ker (lam • 1 - Hᴴ * H)` (since `H` is invertible and `M = H * Hᴴ`);
  -- Second, `N = (Hᴴ * H)ᵀ` has the same `finrank ker` as `Hᴴ * H` (via spectral decomposition & complex conjugation)!
  have hdim_eq : Module.finrank ℂ E_tgt = Module.finrank ℂ E_src := by
    let E_mid : Submodule ℂ (Fin 3 → ℂ) := LinearMap.ker (Matrix.toLin' ((lam : ℂ) • 1 - Hᴴ * H))
    have hH_h : IsUnit Hᴴ.det := by
      rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (by simp [hH_unit.ne_zero])
    let eMid : E_src ≃ₗ[ℂ] E_mid :=
      { toFun := fun ⟨x, hx⟩ => ⟨Hᴴ *ᵥ x, by
          rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
          have hcomm : ((lam : ℂ) • 1 - Hᴴ * H) * Hᴴ = Hᴴ * ((lam : ℂ) • 1 - M) := by
            dsimp only [M]
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
          rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]⟩
        invFun := fun ⟨y, hy⟩ => ⟨Hᴴ⁻¹ *ᵥ y, by
          rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hy ⊢
          have hcomm : ((lam : ℂ) • 1 - M) * Hᴴ⁻¹ = Hᴴ⁻¹ * ((lam : ℂ) • 1 - Hᴴ * H) := by
            have h1 : Hᴴ * ((lam : ℂ) • 1 - M) = ((lam : ℂ) • 1 - Hᴴ * H) * Hᴴ := by
              dsimp only [M]
              rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
            calc ((lam : ℂ) • 1 - M) * Hᴴ⁻¹
                = (Hᴴ⁻¹ * Hᴴ) * (((lam : ℂ) • 1 - M) * Hᴴ⁻¹) := by
                    rw [Matrix.nonsing_inv_mul Hᴴ hH_h, Matrix.one_mul]
              _ = Hᴴ⁻¹ * ((Hᴴ * ((lam : ℂ) • 1 - M)) * Hᴴ⁻¹) := by simp only [Matrix.mul_assoc]
              _ = Hᴴ⁻¹ * ((((lam : ℂ) • 1 - Hᴴ * H) * Hᴴ) * Hᴴ⁻¹) := by rw [h1]
              _ = Hᴴ⁻¹ * (((lam : ℂ) • 1 - Hᴴ * H) * (Hᴴ * Hᴴ⁻¹)) := by simp only [Matrix.mul_assoc]
              _ = Hᴴ⁻¹ * ((lam : ℂ) • 1 - Hᴴ * H) := by rw [Matrix.mul_nonsing_inv Hᴴ hH_h, Matrix.mul_one]
          rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]⟩
        map_add' := fun ⟨x, _⟩ ⟨y, _⟩ => Subtype.ext (by
          change Hᴴ *ᵥ (x + y) = Hᴴ *ᵥ x + Hᴴ *ᵥ y
          exact Matrix.mulVec_add Hᴴ x y)
        map_smul' := fun c ⟨x, _⟩ => Subtype.ext (by
          change Hᴴ *ᵥ (c • x) = c • (Hᴴ *ᵥ x)
          exact Matrix.mulVec_smul Hᴴ c x)
        left_inv := fun ⟨x, _⟩ => Subtype.ext (by
          change Hᴴ⁻¹ *ᵥ (Hᴴ *ᵥ x) = x
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Hᴴ hH_h, Matrix.one_mulVec])
        right_inv := fun ⟨y, _⟩ => Subtype.ext (by
          change Hᴴ *ᵥ (Hᴴ⁻¹ *ᵥ y) = y
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Hᴴ hH_h, Matrix.one_mulVec]) }
    have hHhH_herm : (Hᴴ * H).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    obtain ⟨U2, ev2, hU2l, hU2r, hspec2⟩ := exists_spectral_decomp hHhH_herm
    have hNT : N = (Hᴴ * H).map (starRingEnd ℂ) := by
      ext r c
      have h := congrFun (congrFun hHhH_herm.eq c) r
      simp only [N, Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply, Complex.star_def] at h ⊢
      exact h.symm
    have hMid_spec : (lam : ℂ) • 1 - Hᴴ * H = U2 * Matrix.diagonal (fun q => ((lam - ev2 q : ℝ) : ℂ)) * U2ᴴ := by
      rw [hspec2]
      calc (lam : ℂ) • 1 - U2 * Matrix.diagonal (fun q => (ev2 q : ℂ)) * U2ᴴ
          = U2 * ((lam : ℂ) • 1 - Matrix.diagonal (fun q => (ev2 q : ℂ))) * U2ᴴ := by
              rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU2r]
        _ = U2 * Matrix.diagonal (fun q => ((lam - ev2 q : ℝ) : ℂ)) * U2ᴴ := by
              congr 2; ext r c; by_cases h : r = c <;> simp [h]
    have hN_spec : (lam : ℂ) • 1 - N =
        U2.map (starRingEnd ℂ) * Matrix.diagonal (fun q => ((lam - ev2 q : ℝ) : ℂ)) * (U2.map (starRingEnd ℂ))ᴴ := by
      have h2 : ((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Hᴴ * H).map (starRingEnd ℂ) =
          (U2 * Matrix.diagonal (fun q => ((lam - ev2 q : ℝ) : ℂ)) * U2ᴴ).map (starRingEnd ℂ) :=
        congrArg (fun X => X.map (starRingEnd ℂ)) hMid_spec
      have hsub : ((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Hᴴ * H).map (starRingEnd ℂ) =
          ((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).map (starRingEnd ℂ) - (Hᴴ * H).map (starRingEnd ℂ) := by
        ext r c; simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
      rw [hsub] at h2
      conv_rhs at h2 => rw [Matrix.map_mul, Matrix.map_mul]
      have hLHS : ((lam : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).map (starRingEnd ℂ) - (Hᴴ * H).map (starRingEnd ℂ) =
          (lam : ℂ) • 1 - N := by
        rw [hNT]; congr 1; ext r c; by_cases h : r = c <;> simp [h]
      have hdiag : (Matrix.diagonal (fun q => ((lam - ev2 q : ℝ) : ℂ))).map (starRingEnd ℂ) =
          Matrix.diagonal (fun q => ((lam - ev2 q : ℝ) : ℂ)) := by
        ext r c; by_cases h : r = c <;> simp [h]
      have hUh : U2ᴴ.map (starRingEnd ℂ) = (U2.map (starRingEnd ℂ))ᴴ := by
        ext r c; simp [Matrix.conjTranspose_apply]
      rw [hLHS, hdiag, hUh] at h2
      exact h2
    have hdiag_dim : ∀ (W : Matrix (Fin 3) (Fin 3) ℂ), Wᴴ * W = 1 → W * Wᴴ = 1 →
        Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (W * Matrix.diagonal (fun q => ((lam - ev2 q : ℝ) : ℂ)) * Wᴴ))) =
        Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Matrix.diagonal (fun q => ((lam - ev2 q : ℝ) : ℂ))))) := by
      intro W hWl hWr
      let Dmat : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun q => ((lam - ev2 q : ℝ) : ℂ))
      let eK : LinearMap.ker (Matrix.toLin' (W * Dmat * Wᴴ)) ≃ₗ[ℂ]
          LinearMap.ker (Matrix.toLin' Dmat) :=
        { toFun := fun ⟨x, hx⟩ => ⟨Wᴴ *ᵥ x, by
            rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
            have h1 := congrArg (Wᴴ *ᵥ ·) hx
            rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWl, Matrix.one_mul,
              ← Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h1
            exact h1⟩
          invFun := fun ⟨y, hy⟩ => ⟨W *ᵥ y, by
            rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hy ⊢
            calc (W * Dmat * Wᴴ) *ᵥ (W *ᵥ y)
                = (W * Dmat) *ᵥ ((Wᴴ * W) *ᵥ y) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
              _ = W *ᵥ (Dmat *ᵥ y) := by rw [hWl, Matrix.one_mulVec, Matrix.mulVec_mulVec]
              _ = 0 := by rw [hy, Matrix.mulVec_zero]⟩
          map_add' := fun ⟨x, _⟩ ⟨y, _⟩ => Subtype.ext (by
            change Wᴴ *ᵥ (x + y) = Wᴴ *ᵥ x + Wᴴ *ᵥ y; exact Matrix.mulVec_add Wᴴ x y)
          map_smul' := fun c ⟨x, _⟩ => Subtype.ext (by
            change Wᴴ *ᵥ (c • x) = c • (Wᴴ *ᵥ x); exact Matrix.mulVec_smul Wᴴ c x)
          left_inv := fun ⟨x, _⟩ => Subtype.ext (by
            change W *ᵥ (Wᴴ *ᵥ x) = x; rw [Matrix.mulVec_mulVec, hWr, Matrix.one_mulVec])
          right_inv := fun ⟨y, _⟩ => Subtype.ext (by
            change Wᴴ *ᵥ (W *ᵥ y) = y; rw [Matrix.mulVec_mulVec, hWl, Matrix.one_mulVec]) }
      exact LinearEquiv.finrank_eq eK
    have hone_map : (1 : Matrix (Fin 3) (Fin 3) ℂ).map (starRingEnd ℂ) = 1 := by
      ext r c; by_cases h : r = c <;> simp [Matrix.one_apply, h]
    have hUcl : (U2.map (starRingEnd ℂ))ᴴ * U2.map (starRingEnd ℂ) = 1 := by
      have h := congrArg (Matrix.map · (starRingEnd ℂ)) hU2l
      rw [Matrix.map_mul, hone_map] at h
      have hUh : U2ᴴ.map (starRingEnd ℂ) = (U2.map (starRingEnd ℂ))ᴴ := by ext r c; simp [Matrix.conjTranspose_apply]
      rwa [hUh] at h
    have hUcr : U2.map (starRingEnd ℂ) * (U2.map (starRingEnd ℂ))ᴴ = 1 := by
      have h := congrArg (Matrix.map · (starRingEnd ℂ)) hU2r
      rw [Matrix.map_mul, hone_map] at h
      have hUh : U2ᴴ.map (starRingEnd ℂ) = (U2.map (starRingEnd ℂ))ᴴ := by ext r c; simp [Matrix.conjTranspose_apply]
      rwa [hUh] at h
    rw [eMid.finrank_eq]
    have h1 : Module.finrank ℂ E_tgt = Module.finrank ℂ (LinearMap.ker (Matrix.toLin'
        (U2.map (starRingEnd ℂ) * Matrix.diagonal (fun q => ((lam - ev2 q : ℝ) : ℂ)) * (U2.map (starRingEnd ℂ))ᴴ))) :=
      congrArg (fun X => Module.finrank ℂ (LinearMap.ker (Matrix.toLin' X))) hN_spec
    have h2 : Module.finrank ℂ E_mid = Module.finrank ℂ (LinearMap.ker (Matrix.toLin'
        (U2 * Matrix.diagonal (fun q => ((lam - ev2 q : ℝ) : ℂ)) * U2ᴴ))) :=
      congrArg (fun X => Module.finrank ℂ (LinearMap.ker (Matrix.toLin' X))) hMid_spec
    rw [h1, h2, hdiag_dim _ hUcl hUcr, hdiag_dim _ hU2l hU2r]
  -- `Bᴴ` is strictly full (via `isStrictlyFull_of_isStrictlyFull_map` under complex conjugation)!
  have hBh_strict : IsStrictlyFull (fun i => (B i)ᴴ) := by
    apply isStrictlyFull_of_isStrictlyFull_map (starRingEnd ℂ)
    have heq : (fun i => ((B i)ᴴ).map (starRingEnd ℂ)) = (fun i => (B i)ᵀ) := funext fun i => by
      ext r c; simp [Matrix.conjTranspose_apply]
    rw [heq]
    exact isStrictlyFull_transpose_of_isStrictlyFull hstrict
  -- Since `E_tgt ≠ ⊥` and `imageSpan Bᴴ E_tgt ≤ E_src` has `dim ≤ dim E_src = dim E_tgt`, strict fullness forces `E_tgt = ⊤`!
  have hEsrc_ne : E_src ≠ ⊥ := by
    let u : Fin 3 → ℂ := fun r => U r pmax
    have hun : star u ⬝ᵥ u = 1 := by
      have := congrFun (congrFun hUl pmax) pmax
      simpa [u, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    have hu_ne : u ≠ 0 := fun h0 => by rw [h0, dotProduct_zero] at hun; exact zero_ne_one hun
    have hu_mem : u ∈ E_src := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
      ext r
      have h1 : M * U = U * Matrix.diagonal (fun q => (ev q : ℂ)) := by
        calc M * U = U * Matrix.diagonal (fun q => (ev q : ℂ)) * (Uᴴ * U) := by rw [hspec]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun q => (ev q : ℂ)) := by rw [hUl, Matrix.mul_one]
      have h2 := congrFun (congrFun h1 r) pmax
      rw [Matrix.mul_diagonal] at h2
      simpa [u, lam, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h2.symm
    intro hbot; exact hu_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ hu_mem))
  have hEtgt_ne : E_tgt ≠ ⊥ := fun h0 => by
    have hpos : 0 < Module.finrank ℂ E_src :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hEsrc_ne)
    rw [h0, finrank_bot] at hdim_eq; omega
  have hEtgt_top : E_tgt = ⊤ := by
    by_contra hntop
    have hlt := hBh_strict.2 E_tgt hEtgt_ne hntop
    have hle : imageSpan (fun i => (B i)ᴴ) E_tgt ≤ E_src := iSup_le hmaps
    have hdim_le := Submodule.finrank_mono hle
    omega
  have hEsrc_top : E_src = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [← hdim_eq, hEtgt_top, finrank_top, Module.finrank_fin_fun])
  have hM_scalar : M = (lam : ℂ) • 1 := by
    have h0 : (lam : ℂ) • 1 - M = 0 := by
      ext r c
      have hm : Pi.single c (1 : ℂ) ∈ E_src := hEsrc_top ▸ Submodule.mem_top
      have h1 := congrFun hm r
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using h1
    exact (sub_eq_zero.mp h0).symm
  -- Finally, `V := ((Real.sqrt lam)⁻¹ : ℂ) • H` is unitary and `B i * V` is skew-symmetric!
  let V : Matrix (Fin 3) (Fin 3) ℂ := (((Real.sqrt lam)⁻¹ : ℝ) : ℂ) • H
  have hVVh : V * Vᴴ = 1 := by
    dsimp only [V]
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, show H * Hᴴ = M from rfl,
      hM_scalar, smul_smul]
    have hc : (((Real.sqrt lam)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt lam)⁻¹ : ℝ) : ℂ) * (lam : ℂ) = 1 := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← mul_inv, Real.mul_self_sqrt hlam_pos.le, inv_mul_cancel₀ hlam_pos.ne', Complex.ofReal_one]
    rw [hc, one_smul]
  have hVhV : Vᴴ * V = 1 := by
    have hV_unit : IsUnit V.det := isUnit_iff_ne_zero.mpr fun h0 => by
      have h1 := congrArg Matrix.det hVVh
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1; exact zero_ne_one h1
    calc Vᴴ * V = (V⁻¹ * V) * Vᴴ * V := by rw [Matrix.nonsing_inv_mul V hV_unit, Matrix.one_mul]
      _ = (V⁻¹ * (V * Vᴴ)) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVVh, Matrix.mul_one, Matrix.nonsing_inv_mul V hV_unit]
  refine ⟨V, hVhV, hVVh, fun i => ?_⟩
  dsimp only [V]
  rw [Matrix.mul_smul, Matrix.transpose_smul, hH_skew i, smul_neg]

end FreeLiftDeficit

end SharpOperatorGap
