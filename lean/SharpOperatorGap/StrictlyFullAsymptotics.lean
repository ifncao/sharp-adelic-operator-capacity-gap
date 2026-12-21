import Mathlib.Tactic
import SharpOperatorGap.NuclearGaleDuality

/-!
# Sharp Logarithmic Growth of the Strictly-Full Adelic Capacity Minimum (`DB(M) ≥ (1/2) log(D + 1)`)

This module proves the unconditional sharp logarithmic lower bound for every strictly full tuple
`M : ι → Mat_D(K)` over an arbitrary number field `K` (`D ≥ 2`), completing the asymptotic
characterization `Θ(log D)` of `μ_sf(D)`:

1. **Section 1 — Spectral Hermitian Exponential & Polar Decomposition**:
   - `expHerm H hH t := U * diag(exp(t * λ_i)) * Uᴴ`, functoriality, uniqueness for any unitary
     diagonalization (`expHerm_eq_of_unitary_diag`), entrywise & trace derivatives at `0`,
     and polar decomposition `H = expHerm X hX (-1) * U` with `tr X = 0` for `‖H.det‖ = 1`.
2. **Section 2 — Compound Matrices, Midpoint Convexity, and Smooth Top-Minor Envelope**:
   - `opNormSq` on arbitrary finite index types, submultiplicativity, Hermitian midpoint convexity
     `(opNormSq C)^2 ≤ opNormSq (R * C * S) * opNormSq (R⁻¹ * C * S⁻¹)`.
   - `compoundMat h A`, Cauchy–Binet multiplicativity (`compoundMat_mul`), exact singular-value
     product formula `opNormSq (compoundMat h M) = ∏_{r < h} singValSq M r`, and partial-permutation
     upper bound.
   - `compound_slope_le_secant`: for any `1 ≤ h ≤ D` with `0 < singVal M (h-1)`, any Hermitian
     `A, B`, and any `T > 0`,
     `∑_{r < h} ((Vᴴ A V)_{rr} - (Uᴴ B U)_{rr}).re ≤ ((1/2) log opNormSq (∧^h (e^{-TB} M e^{TA})) - ∑_{r < h} log σ_r) / T`.
3. **Section 3 — Log-Tikhonov Regularized Nuclear Minimizer & First-Order Variations**:
   - Compactness of sublevel sets of `regObj M η H G` on `{‖H.det‖ = 1} × {‖G.det‖ = 1}`
     (using `frobNormSq H.adjugate = frobNormSq H⁻¹` for global continuity!).
   - Smooth Cauchy–Schwarz upper envelope touching `nucNorm` at `t = 0`, giving:
     - **Variation 1 (Polar Frobenius Bridge)**: `0 ≤ ∑_i ∑_r p_{i,r} ((U_iᴴ X U_i)_{rr} + (V_iᴴ Y V_i)_{rr}).re`
       with zero `η`-error.
     - **Variation 2 (`η`-Approximate Nuclear Balance)**: for every traceless Hermitian `Z` with
       `|λ_Z| ≤ M_op`, `|∑_i ∑_r p_{i,r} (U_iᴴ Z U_i)_{rr}.re| ≤ 2 * η * M_op` (and right analogue).
4. **Section 4 — Canonical HN Slope Operators, Entropy Inequality, and Main Theorems**:
   - `exists_canonical_hn_op`: canonical traceless Hermitian HN slope operator `A_hn` independent
     of the Bruhat basis (via block-diagonal unitaries commuting with block-scalar HN slopes).
   - `partial_sum_le_of_threshold_and_antitone` (concavity of partial sums on flat `θ`-blocks),
     `abel_sum_le_of_partial_sum_le`, and `chebyshev_log_sum_le`.
   - `strictlyFull_balanced_pair_ge_half_log_D_add_one`: combining Variations 1 & 2 and sending
     `η → 0⁺` yields `(1/2) log(D + 1) ≤ deg F - deg E` for every balanced pair `P`.
   - `strictlyFull_DB_ge_half_log_D_add_one`: `(1/2) * Real.log (D + 1) ≤ DB M`.
   - `strictlyFull_asymptotic_sharp_bounds`: unified max of all three bounds
     `(1/2) log(D + 1)`, `(1/2) log(k + 1)`, and `log(D + 1) - (D/2) log(1 + k/D)`.
-/

namespace SharpOperatorGap

open Matrix Finset NumberField
open scoped ComplexOrder

/-! ### Section 1: Spectral Hermitian Exponential & Polar Decomposition -/

section SpectralExp

/-- Spectral Hermitian exponential `exp(t * H) = U * diag(exp(t * λ_i)) * Uᴴ`. -/
noncomputable def expHerm {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian) (t : ℝ) :
    Matrix (Fin D) (Fin D) ℂ :=
  (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *
    Matrix.diagonal (fun i => (Real.exp (t * hH.eigenvalues i) : ℂ)) *
    (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)ᴴ

lemma expHerm_zero {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian) :
    expHerm H hH 0 = 1 := by
  unfold expHerm
  have hd : Matrix.diagonal (fun i : Fin D => (Real.exp (0 * hH.eigenvalues i) : ℂ)) = 1 := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [hd, Matrix.mul_one]
  exact Unitary.coe_mul_star_self hH.eigenvectorUnitary

lemma expHerm_add {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian) (s t : ℝ) :
    expHerm H hH (s + t) = expHerm H hH s * expHerm H hH t := by
  unfold expHerm
  let U : Matrix (Fin D) (Fin D) ℂ := (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hd : Matrix.diagonal (fun i : Fin D => (Real.exp ((s + t) * hH.eigenvalues i) : ℂ)) =
      Matrix.diagonal (fun i : Fin D => (Real.exp (s * hH.eigenvalues i) : ℂ)) *
      Matrix.diagonal (fun i : Fin D => (Real.exp (t * hH.eigenvalues i) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [add_mul, Real.exp_add, Complex.ofReal_mul]
  change U * _ * Uᴴ = (U * _ * Uᴴ) * (U * _ * Uᴴ)
  rw [hd]
  calc U * (Matrix.diagonal (fun i => (Real.exp (s * hH.eigenvalues i) : ℂ)) *
        Matrix.diagonal (fun i => (Real.exp (t * hH.eigenvalues i) : ℂ))) * Uᴴ
      = U * Matrix.diagonal (fun i => (Real.exp (s * hH.eigenvalues i) : ℂ)) * (Uᴴ * U) *
        Matrix.diagonal (fun i => (Real.exp (t * hH.eigenvalues i) : ℂ)) * Uᴴ := by
          rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (U * Matrix.diagonal (fun i => (Real.exp (s * hH.eigenvalues i) : ℂ)) * Uᴴ) *
        (U * Matrix.diagonal (fun i => (Real.exp (t * hH.eigenvalues i) : ℂ)) * Uᴴ) := by
          simp only [Matrix.mul_assoc]

lemma expHerm_herm {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian) (t : ℝ) :
    (expHerm H hH t).IsHermitian := by
  unfold expHerm Matrix.IsHermitian
  have hd : (Matrix.diagonal (fun i : Fin D => (Real.exp (t * hH.eigenvalues i) : ℂ)))ᴴ =
      Matrix.diagonal (fun i : Fin D => (Real.exp (t * hH.eigenvalues i) : ℂ)) := by
    ext i j; by_cases hij : i = j
    · subst hij; rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Complex.star_def, Complex.conj_ofReal]
    · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hd, Matrix.mul_assoc]

lemma expHerm_eq_of_unitary_diag {D : ℕ} {H W : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) (d : Fin D → ℝ)
    (hWl : Wᴴ * W = 1) (hWr : W * Wᴴ = 1)
    (hdiag : H = W * Matrix.diagonal (fun i => (d i : ℂ)) * Wᴴ) (t : ℝ) :
    expHerm H hH t = W * Matrix.diagonal (fun i => (Real.exp (t * d i) : ℂ)) * Wᴴ := by
  unfold expHerm
  let U : Matrix (Fin D) (Fin D) ℂ := (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUr : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := spectral_theorem_eq hH
  let Q : Matrix (Fin D) (Fin D) ℂ := Wᴴ * U
  have hcomm : Q * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) =
      Matrix.diagonal (fun i => (d i : ℂ)) * Q := by
    have h1 : Wᴴ * H * U = Wᴴ * (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) * U := by
      rw [← hspec]
    have h2 : Wᴴ * H * U = Wᴴ * (W * Matrix.diagonal (fun i => (d i : ℂ)) * Wᴴ) * U := by
      rw [← hdiag]
    have h1' : Wᴴ * H * U = Q * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
      rw [h1]; dsimp only [Q]
      calc Wᴴ * (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) * U
          = (Wᴴ * U) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = (Wᴴ * U) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by rw [hUl, Matrix.mul_one]
    have h2' : Wᴴ * H * U = Matrix.diagonal (fun i => (d i : ℂ)) * Q := by
      rw [h2]; dsimp only [Q]
      calc Wᴴ * (W * Matrix.diagonal (fun i => (d i : ℂ)) * Wᴴ) * U
          = (Wᴴ * W) * Matrix.diagonal (fun i => (d i : ℂ)) * (Wᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (d i : ℂ)) * (Wᴴ * U) := by rw [hWl, Matrix.one_mul]
    rw [← h1', h2']
  have hcomm_exp : Q * Matrix.diagonal (fun i => (Real.exp (t * hH.eigenvalues i) : ℂ)) =
      Matrix.diagonal (fun i => (Real.exp (t * d i) : ℂ)) * Q := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hij := congrFun (congrFun hcomm i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
    by_cases hQ : Q i j = 0
    · simp [hQ]
    · have hdeq : (hH.eigenvalues j : ℂ) = (d i : ℂ) := by
        have hsub : Q i j * ((hH.eigenvalues j : ℂ) - (d i : ℂ)) = 0 := by linear_combination hij
        exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hQ)
      have hreal : hH.eigenvalues j = d i := Complex.ofReal_injective hdeq
      rw [hreal, mul_comm]
  calc U * Matrix.diagonal (fun i => (Real.exp (t * hH.eigenvalues i) : ℂ)) * Uᴴ
      = W * (Q * Matrix.diagonal (fun i => (Real.exp (t * hH.eigenvalues i) : ℂ))) * Uᴴ := by
        dsimp only [Q]; simp only [← Matrix.mul_assoc, hWr, Matrix.one_mul]
    _ = W * (Matrix.diagonal (fun i => (Real.exp (t * d i) : ℂ)) * Q) * Uᴴ := by rw [hcomm_exp]
    _ = W * Matrix.diagonal (fun i => (Real.exp (t * d i) : ℂ)) * (Wᴴ * (U * Uᴴ)) := by
        dsimp only [Q]; simp only [Matrix.mul_assoc]
    _ = W * Matrix.diagonal (fun i => (Real.exp (t * d i) : ℂ)) * Wᴴ := by rw [hUr, Matrix.mul_one]

lemma hermitian_trace_re_eq_sum_eigs {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ} (hH : H.IsHermitian) :
    H.trace.re = ∑ i : Fin D, hH.eigenvalues i := by
  let U : Matrix (Fin D) (Fin D) ℂ := (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have htr : H.trace = (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))).trace := by
    conv_lhs => rw [spectral_theorem_eq hH]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul]
  rw [htr, Matrix.trace_diagonal, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _

lemma expHerm_det {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian) (t : ℝ) :
    (expHerm H hH t).det = (Real.exp (t * H.trace.re) : ℂ) := by
  unfold expHerm
  let U : Matrix (Fin D) (Fin D) ℂ := (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  have hUr : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUdet : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hUr, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hrearr : U.det * (∏ i : Fin D, (Real.exp (t * hH.eigenvalues i) : ℂ)) * Uᴴ.det =
      (U.det * Uᴴ.det) * ∏ i : Fin D, (Real.exp (t * hH.eigenvalues i) : ℂ) := by ring
  rw [hrearr, hUdet, one_mul, ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum,
    hermitian_trace_re_eq_sum_eigs hH]

lemma expHerm_isUnit {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian) (t : ℝ) :
    IsUnit (expHerm H hH t).det := by
  rw [expHerm_det]
  exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

lemma expHerm_inv {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian) (t : ℝ) :
    (expHerm H hH t)⁻¹ = expHerm H hH (-t) := by
  have hmul : expHerm H hH t * expHerm H hH (-t) = 1 := by
    rw [← expHerm_add, add_neg_cancel, expHerm_zero]
  calc (expHerm H hH t)⁻¹
      = (expHerm H hH t)⁻¹ * (expHerm H hH t * expHerm H hH (-t)) := by rw [hmul, Matrix.mul_one]
    _ = expHerm H hH (-t) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (expHerm_isUnit H hH t), Matrix.one_mul]

lemma expHerm_norm_det_eq_one_of_trace_zero {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ}
    (hH : H.IsHermitian) (htr : H.trace.re = 0) (t : ℝ) :
    ‖(expHerm H hH t).det‖ = 1 := by
  rw [expHerm_det, htr, mul_zero, Real.exp_zero, Complex.ofReal_one, norm_one]

lemma hasDerivAt_expHerm_apply {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian)
    (c : ℝ) (p q : Fin D) :
    HasDerivAt (fun t : ℝ => expHerm H hH (c * t) p q) ((c : ℂ) * H p q) 0 := by
  let U : Matrix (Fin D) (Fin D) ℂ := (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  have hfun : (fun t : ℝ => expHerm H hH (c * t) p q) =
      fun t : ℝ => ∑ k : Fin D, (U p k * Uᴴ k q) * (Real.exp ((c * hH.eigenvalues k) * t) : ℂ) := by
    funext t; unfold expHerm
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal]
    dsimp only [U]
    rw [show c * t * hH.eigenvalues k = c * hH.eigenvalues k * t by ring]
    ring
  have hval : (c : ℂ) * H p q = ∑ k : Fin D, (U p k * Uᴴ k q) * ((c * hH.eigenvalues k : ℝ) : ℂ) := by
    conv_lhs => rw [spectral_theorem_eq hH]
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Complex.ofReal_mul]
    dsimp only [U]; ring
  rw [hfun, hval]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hre : HasDerivAt (fun t : ℝ => Real.exp ((c * hH.eigenvalues k) * t)) (c * hH.eigenvalues k) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => (c * hH.eigenvalues k) * t) (c * hH.eigenvalues k) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c * hH.eigenvalues k)
    simpa [mul_zero, Real.exp_zero] using hlin.exp
  have hc : HasDerivAt (fun t : ℝ => (Real.exp ((c * hH.eigenvalues k) * t) : ℂ))
      ((c * hH.eigenvalues k : ℝ) : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hre
  simpa using hc.const_mul (U p k * Uᴴ k q)

lemma hasDerivAt_trace_expHerm_mul_re {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian)
    (M : Matrix (Fin D) (Fin D) ℂ) (c : ℝ) :
    HasDerivAt (fun t : ℝ => (expHerm H hH (c * t) * M).trace.re) (c * (H * M).trace.re) 0 := by
  have hfun : (fun t : ℝ => (expHerm H hH (c * t) * M).trace.re) =
      fun t : ℝ => ∑ p : Fin D, ∑ q : Fin D, (expHerm H hH (c * t) p q * M q p).re := by
    funext t; simp [Matrix.trace, Matrix.mul_apply, Complex.re_sum]
  have hval : c * (H * M).trace.re = ∑ p : Fin D, ∑ q : Fin D, (((c : ℂ) * H p q) * M q p).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hmul : (c : ℂ) * H p q * M q p = (c : ℂ) * (H p q * M q p) := by ring
    rw [hmul, Complex.re_ofReal_mul]
  rw [hfun, hval]
  refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ?_
  have h1 := (hasDerivAt_expHerm_apply H hH c p q).mul_const (M q p)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1

lemma abs_trace_herm_mul_gram_le {D : ℕ} {Z : Matrix (Fin D) (Fin D) ℂ} (hZ : Z.IsHermitian)
    {M_op : ℝ} (hM : ∀ i : Fin D, |hZ.eigenvalues i| ≤ M_op) (A : Matrix (Fin D) (Fin D) ℂ) :
    |(Z * (A * Aᴴ)).trace.re| ≤ M_op * frobNormSq A := by
  let U : Matrix (Fin D) (Fin D) ℂ := (hZ.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hZ.eigenvectorUnitary
  let B : Matrix (Fin D) (Fin D) ℂ := Uᴴ * A
  have htr : (Z * (A * Aᴴ)).trace.re = ∑ i : Fin D, hZ.eigenvalues i * ∑ j : Fin D, ‖B i j‖ ^ 2 := by
    have h1 : (Z * (A * Aᴴ)).trace = (Matrix.diagonal (fun i => (hZ.eigenvalues i : ℂ)) * (B * Bᴴ)).trace := by
      conv_lhs => rw [spectral_theorem_eq hZ]
      change (U * Matrix.diagonal (fun i => (hZ.eigenvalues i : ℂ)) * Uᴴ * (A * Aᴴ)).trace = _
      calc (U * Matrix.diagonal (fun i => (hZ.eigenvalues i : ℂ)) * Uᴴ * (A * Aᴴ)).trace
          = (U * (Matrix.diagonal (fun i => (hZ.eigenvalues i : ℂ)) * Uᴴ * (A * Aᴴ))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (hZ.eigenvalues i : ℂ)) * Uᴴ * (A * Aᴴ) * U).trace :=
            Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun i => (hZ.eigenvalues i : ℂ)) * (B * Bᴴ)).trace := by
            dsimp only [B]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h1, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, re_conj_mul_self]
  rw [htr]
  calc |∑ i : Fin D, hZ.eigenvalues i * ∑ j : Fin D, ‖B i j‖ ^ 2|
      ≤ ∑ i : Fin D, |hZ.eigenvalues i * ∑ j : Fin D, ‖B i j‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin D, |hZ.eigenvalues i| * ∑ j : Fin D, ‖B i j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul]; congr 1; exact abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ ∑ i : Fin D, M_op * ∑ j : Fin D, ‖B i j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hM i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = M_op * frobNormSq B := by rw [← Finset.mul_sum]; rfl
    _ = M_op * frobNormSq A := by rw [frobNormSq_unitary_mul_left (by rw [Matrix.conjTranspose_conjTranspose]; exact Unitary.coe_mul_star_self hZ.eigenvectorUnitary)]

/-- Polar decomposition of any `H ∈ SL±_D(ℂ)` (`‖H.det‖ = 1`) into `H = exp(-X) * U` with
`X` traceless Hermitian, `U` unitary, and explicit radial Frobenius-regularization formula. -/
lemma exists_left_polar_expHerm {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ} (hdet : ‖H.det‖ = 1) :
    ∃ (X U : Matrix (Fin D) (Fin D) ℂ) (hX : X.IsHermitian),
      X.trace.re = 0 ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ H = expHerm X hX (-1) * U ∧
      ∃ d : Fin D → ℝ, ∀ t : ℝ,
        frobNormSq (expHerm X hX t * H) + frobNormSq (expHerm X hX t * H)⁻¹ =
          ∑ i : Fin D, (Real.exp (2 * (t - 1) * d i) + Real.exp (-2 * (t - 1) * d i)) := by
  have hHu : IsUnit H.det := isUnit_iff_ne_zero.mpr (by intro h0; rw [h0, norm_zero] at hdet; norm_num at hdet)
  have hH_inj : Function.Injective (Matrix.toLin' Hᴴ) := by
    have hH'u : IsUnit Hᴴ.det := by rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hHu.ne_zero)
    intro x y hxy; have h := congrArg (Hᴴ⁻¹ *ᵥ ·) hxy
    simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH'u] using h
  have hS_pd : (H * Hᴴ).PosDef := by
    simpa [Matrix.conjTranspose_conjTranspose] using posDef_conjTranspose_mul_self_of_injective hH_inj
  let hSh := hS_pd.isHermitian
  let W : Matrix (Fin D) (Fin D) ℂ := (hSh.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  have hWl : Wᴴ * W = 1 := Unitary.coe_star_mul_self hSh.eigenvectorUnitary
  have hWr : W * Wᴴ = 1 := Unitary.coe_mul_star_self hSh.eigenvectorUnitary
  let μ : Fin D → ℝ := hSh.eigenvalues
  have hμ_pos : ∀ i, 0 < μ i := hS_pd.eigenvalues_pos
  have hprod_μ : ∏ i : Fin D, μ i = 1 := by
    have h1 : (H * Hᴴ).det.re = ∏ i : Fin D, μ i := by
      rw [hSh.det_eq_prod_eigenvalues]; exact re_prod_ofReal μ
    have h2 : (H * Hᴴ).det.re = ‖H.det‖ ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_conjTranspose, mul_comm, Complex.star_def, re_conj_mul_self]
    rw [← h1, h2, hdet, one_pow]
  let d : Fin D → ℝ := fun i => -(1 / 2 : ℝ) * Real.log (μ i)
  have hd_sum : ∑ i : Fin D, d i = 0 := by
    dsimp only [d]; rw [← Finset.mul_sum, ← Real.log_prod fun i _ => (hμ_pos i).ne', hprod_μ, Real.log_one, mul_zero]
  let X : Matrix (Fin D) (Fin D) ℂ := W * Matrix.diagonal (fun i => (d i : ℂ)) * Wᴴ
  have hX : X.IsHermitian := by
    unfold Matrix.IsHermitian; dsimp only [X]
    have hdH : (Matrix.diagonal (fun i : Fin D => (d i : ℂ)))ᴴ = Matrix.diagonal (fun i => (d i : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Complex.star_def, Complex.conj_ofReal]
      · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdH, Matrix.mul_assoc]
  have hX_tr : X.trace.re = 0 := by
    have h1 : X.trace = (Matrix.diagonal (fun i => (d i : ℂ))).trace := by
      dsimp only [X]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWl, Matrix.one_mul]
    rw [h1, Matrix.trace_diagonal, Complex.re_sum]
    simpa only [Complex.ofReal_re] using hd_sum
  have hexpX : ∀ t : ℝ, expHerm X hX t = W * Matrix.diagonal (fun i => (Real.exp (t * d i) : ℂ)) * Wᴴ :=
    expHerm_eq_of_unitary_diag hX d hWl hWr rfl
  let U : Matrix (Fin D) (Fin D) ℂ := expHerm X hX 1 * H
  have hUr : U * Uᴴ = 1 := by
    dsimp only [U]
    have hspec : H * Hᴴ = W * Matrix.diagonal (fun i => (μ i : ℂ)) * Wᴴ := spectral_theorem_eq hSh
    have h1 : (expHerm X hX 1)ᴴ = expHerm X hX 1 := expHerm_herm X hX 1
    rw [Matrix.conjTranspose_mul, h1, ← Matrix.mul_assoc, Matrix.mul_assoc (expHerm X hX 1) H Hᴴ,
      hexpX 1, hspec]
    have hdiag_mul : Matrix.diagonal (fun i : Fin D => (Real.exp (1 * d i) : ℂ)) *
        Matrix.diagonal (fun i : Fin D => (μ i : ℂ)) *
        Matrix.diagonal (fun i : Fin D => (Real.exp (1 * d i) : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have hreal : Real.exp (1 * d i) * μ i * Real.exp (1 * d i) = 1 := by
          dsimp only [d]
          calc Real.exp (1 * (-(1 / 2) * Real.log (μ i))) * μ i * Real.exp (1 * (-(1 / 2) * Real.log (μ i)))
              = Real.exp (-(Real.log (μ i))) * μ i := by
                rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
            _ = (μ i)⁻¹ * μ i := by rw [Real.exp_neg, Real.exp_log (hμ_pos i)]
            _ = 1 := inv_mul_cancel₀ (hμ_pos i).ne'
        exact_mod_cast hreal
      · simp [hij]
    calc W * Matrix.diagonal (fun i => (Real.exp (1 * d i) : ℂ)) * Wᴴ *
          (W * Matrix.diagonal (fun i => (μ i : ℂ)) * Wᴴ) *
          (W * Matrix.diagonal (fun i => (Real.exp (1 * d i) : ℂ)) * Wᴴ)
        = W * (Matrix.diagonal (fun i => (Real.exp (1 * d i) : ℂ)) * (Wᴴ * W) *
            Matrix.diagonal (fun i => (μ i : ℂ)) * (Wᴴ * W) *
            Matrix.diagonal (fun i => (Real.exp (1 * d i) : ℂ))) * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * 1 * Wᴴ := by rw [hWl, Matrix.mul_one, Matrix.mul_one, hdiag_mul]
      _ = 1 := by rw [Matrix.mul_one, hWr]
  have hUl : Uᴴ * U = 1 := by
    have hUu : IsUnit U.det := by
      dsimp only [U]; rw [Matrix.det_mul]; exact (expHerm_isUnit X hX 1).mul hHu
    have hUinv : Uᴴ = U⁻¹ := by
      calc Uᴴ = U⁻¹ * (U * Uᴴ) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul U hUu, Matrix.one_mul]
        _ = U⁻¹ := by rw [hUr, Matrix.mul_one]
    rw [hUinv, Matrix.nonsing_inv_mul U hUu]
  have hH_eq : H = expHerm X hX (-1) * U := by
    dsimp only [U]; rw [← Matrix.mul_assoc, ← expHerm_add, neg_add_cancel, expHerm_zero, Matrix.one_mul]
  refine ⟨X, U, hX, hX_tr, hUl, hUr, hH_eq, d, fun t => ?_⟩
  have ht_eq : expHerm X hX t * H = expHerm X hX (t - 1) * U := by
    rw [hH_eq, ← Matrix.mul_assoc, ← expHerm_add, sub_eq_add_neg]
  have ht_inv : (expHerm X hX t * H)⁻¹ = Uᴴ * expHerm X hX (-(t - 1)) := by
    have hu : IsUnit (expHerm X hX t * H).det := by
      rw [Matrix.det_mul]; exact (expHerm_isUnit X hX t).mul hHu
    have hmul : (expHerm X hX t * H) * (Uᴴ * expHerm X hX (-(t - 1))) = 1 := by
      rw [ht_eq]
      calc expHerm X hX (t - 1) * U * (Uᴴ * expHerm X hX (-(t - 1)))
          = expHerm X hX (t - 1) * (U * Uᴴ) * expHerm X hX (-(t - 1)) := by simp only [Matrix.mul_assoc]
        _ = expHerm X hX (t - 1) * expHerm X hX (-(t - 1)) := by rw [hUr, Matrix.mul_one]
        _ = 1 := by rw [← expHerm_add, add_neg_cancel, expHerm_zero]
    calc (expHerm X hX t * H)⁻¹
        = (expHerm X hX t * H)⁻¹ * ((expHerm X hX t * H) * (Uᴴ * expHerm X hX (-(t - 1)))) := by rw [hmul, Matrix.mul_one]
      _ = Uᴴ * expHerm X hX (-(t - 1)) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hfrob_exp : ∀ s : ℝ, frobNormSq (expHerm X hX s) = ∑ i : Fin D, Real.exp (2 * s * d i) := fun s => by
    rw [hexpX s, frobNormSq_unitary_mul_right (by rw [Matrix.conjTranspose_conjTranspose]; exact hWl),
      frobNormSq_unitary_mul_left hWl]
    unfold frobNormSq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.diagonal_apply_eq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_nat_mul]; congr 1; ring
    · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  rw [ht_inv, ht_eq, frobNormSq_unitary_mul_right hUr,
    frobNormSq_unitary_mul_left (by rw [Matrix.conjTranspose_conjTranspose]; exact hUr),
    hfrob_exp (t - 1), hfrob_exp (-(t - 1)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by congr 2; ring

/-- Right polar decomposition of `G` with `‖G.det‖ = 1` via transpose/adjoint duality. -/
lemma exists_right_polar_expHerm {D : ℕ} {G : Matrix (Fin D) (Fin D) ℂ} (hdet : ‖G.det‖ = 1) :
    ∃ (Y V : Matrix (Fin D) (Fin D) ℂ) (hY : Y.IsHermitian),
      Y.trace.re = 0 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ G = V * expHerm Y hY (-1) ∧
      ∃ d : Fin D → ℝ, ∀ t : ℝ,
        frobNormSq (G * expHerm Y hY t) + frobNormSq (G * expHerm Y hY t)⁻¹ =
          ∑ i : Fin D, (Real.exp (2 * (t - 1) * d i) + Real.exp (-2 * (t - 1) * d i)) := by
  have hdet' : ‖Gᴴ.det‖ = 1 := by rw [Matrix.det_conjTranspose, Complex.star_def, Complex.norm_conj, hdet]
  obtain ⟨Y, U, hY, hYtr, hUl, hUr, hGH, d, hfrob⟩ := exists_left_polar_expHerm hdet'
  refine ⟨Y, Uᴴ, hY, hYtr, by rw [Matrix.conjTranspose_conjTranspose]; exact hUr,
    by rw [Matrix.conjTranspose_conjTranspose]; exact hUl, ?_, d, fun t => ?_⟩
  · have h := congrArg Matrix.conjTranspose hGH
    rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, expHerm_herm Y hY (-1)] at h
    exact h
  · have h1 : (G * expHerm Y hY t)ᴴ = expHerm Y hY t * Gᴴ := by
      rw [Matrix.conjTranspose_mul, expHerm_herm Y hY t]
    have hG_u : IsUnit G.det := isUnit_iff_ne_zero.mpr (by intro h0; rw [h0, norm_zero] at hdet; norm_num at hdet)
    have hGu : IsUnit (G * expHerm Y hY t).det := by
      rw [Matrix.det_mul]; exact hG_u.mul (expHerm_isUnit Y hY t)
    have h2 : ((G * expHerm Y hY t)⁻¹)ᴴ = (expHerm Y hY t * Gᴴ)⁻¹ := by
      have hmul : (expHerm Y hY t * Gᴴ) * ((G * expHerm Y hY t)⁻¹)ᴴ = 1 := by
        rw [← h1, ← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ hGu, Matrix.conjTranspose_one]
      have hu' : IsUnit (expHerm Y hY t * Gᴴ).det := by
        rw [← h1, Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hGu.ne_zero)
      calc ((G * expHerm Y hY t)⁻¹)ᴴ
          = (expHerm Y hY t * Gᴴ)⁻¹ * ((expHerm Y hY t * Gᴴ) * ((G * expHerm Y hY t)⁻¹)ᴴ) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu', Matrix.one_mul]
        _ = (expHerm Y hY t * Gᴴ)⁻¹ := by rw [hmul, Matrix.mul_one]
    rw [← frobNormSq_conjTranspose (G * expHerm Y hY t), h1,
      ← frobNormSq_conjTranspose (G * expHerm Y hY t)⁻¹, h2]
    exact hfrob t

lemma hasDerivAt_polar_reg_nonpos {D : ℕ} (d : Fin D → ℝ) :
    ∃ r : ℝ, r ≤ 0 ∧
      HasDerivAt (fun t : ℝ => ∑ i : Fin D, (Real.exp (2 * (t - 1) * d i) + Real.exp (-2 * (t - 1) * d i))) r 0 := by
  refine ⟨∑ i : Fin D, 2 * d i * (Real.exp (-2 * d i) - Real.exp (2 * d i)), ?_, ?_⟩
  · refine Finset.sum_nonpos fun i _ => ?_
    by_cases hdi : 0 ≤ d i
    · have hexp : Real.exp (-2 * d i) ≤ Real.exp (2 * d i) := Real.exp_le_exp.mpr (by linarith)
      nlinarith
    · push Not at hdi
      have hexp : Real.exp (2 * d i) ≤ Real.exp (-2 * d i) := Real.exp_le_exp.mpr (by linarith)
      nlinarith
  · refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (2 * (t - 1) * d i)) (Real.exp (-2 * d i) * (2 * d i)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => 2 * (t - 1) * d i) (2 * d i) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).sub_const (1 : ℝ)).const_mul (2 : ℝ)
        simpa [mul_comm] using this.mul_const (d i)
      simpa [zero_sub, mul_neg, mul_one, neg_mul] using hlin.exp
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-2 * (t - 1) * d i)) (Real.exp (2 * d i) * (-2 * d i)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => -2 * (t - 1) * d i) (-2 * d i) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).sub_const (1 : ℝ)).const_mul (-2 : ℝ)
        simpa [mul_comm] using this.mul_const (d i)
      simpa [zero_sub, mul_neg, mul_one, neg_mul, neg_neg] using hlin.exp
    convert h1.add h2 using 1; ring

end SpectralExp

/-! ### Section 2: Operator Norm `opNormSq`, Compound Matrices, Midpoint Convexity, and Smooth Envelope -/

section CompoundConvexity

/-- Computable `DecidableEq` on strictly increasing embeddings `Fin h ↪o Fin D`. -/
instance instDecidableEqOrderEmbeddingFin {h D : ℕ} : DecidableEq (Fin h ↪o Fin D) :=
  fun f g => decidable_of_iff (∀ i : Fin h, f i = g i) ⟨DFunLike.ext f g, fun h i => by rw [h]⟩

/-- Canonical prefix order embedding `Fin h ↪o Fin D` for `h ≤ D`. -/
def finCastLEOrderEmb {h D : ℕ} (hh : h ≤ D) : Fin h ↪o Fin D where
  toFun := Fin.castLE hh
  inj' := Fin.castLE_injective hh
  map_rel_iff' := Iff.rfl

private lemma star_mulVec_dotProduct_mulVec {α : Type*} [Fintype α]
    (A B : Matrix α α ℂ) (v w : α → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (B *ᵥ w) = star v ⬝ᵥ (Aᴴ * B) *ᵥ w := by
  calc star (A *ᵥ v) ⬝ᵥ (B *ᵥ w)
      = ∑ k : α, ∑ i : α, ∑ j : α, star (v i) * (star (A k i) * B k j * w j) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : α, ∑ k : α, ∑ j : α, star (v i) * (star (A k i) * B k j * w j) := Finset.sum_comm
    _ = ∑ i : α, ∑ j : α, ∑ k : α, star (v i) * (star (A k i) * B k j * w j) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = star v ⬝ᵥ (Aᴴ * B) *ᵥ w := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, Finset.sum_mul, Finset.mul_sum]

/-- Squared operator norm `λ_max(Cᴴ * C)` on any finite square complex matrix. -/
noncomputable def opNormSq {α : Type*} [Fintype α] [DecidableEq α] (C : Matrix α α ℂ) : ℝ := by
  classical
  exact if h : Nonempty α then
    Finset.univ.sup' Finset.univ_nonempty (fun i : α => (posSemidef_conjTranspose_mul_self C).isHermitian.eigenvalues i)
  else 0

lemma opNormSq_nonneg {α : Type*} [Fintype α] [DecidableEq α] (C : Matrix α α ℂ) :
    0 ≤ opNormSq C := by
  classical
  unfold opNormSq; split_ifs with h
  · obtain ⟨i0⟩ := h
    exact le_trans ((posSemidef_conjTranspose_mul_self C).eigenvalues_nonneg i0)
      (Finset.le_sup' (fun i : α => (posSemidef_conjTranspose_mul_self C).isHermitian.eigenvalues i) (Finset.mem_univ i0))
  · exact le_rfl

lemma opNormSq_quad_le {α : Type*} [Fintype α] [DecidableEq α] (C : Matrix α α ℂ) (v : α → ℂ) :
    (star (C *ᵥ v) ⬝ᵥ (C *ᵥ v)).re ≤ opNormSq C * (star v ⬝ᵥ v).re := by
  classical
  by_cases hne : Nonempty α
  · have hpsd := posSemidef_conjTranspose_mul_self C
    let hH := hpsd.isHermitian
    let U : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ)
    have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hUr : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hspec : Cᴴ * C = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
      have h := hH.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at h
    let w : α → ℂ := Uᴴ *ᵥ v
    have hLHS : (star (C *ᵥ v) ⬝ᵥ (C *ᵥ v)).re = ∑ i : α, hH.eigenvalues i * ‖w i‖ ^ 2 := by
      have hq : star (C *ᵥ v) ⬝ᵥ (C *ᵥ v) =
          star w ⬝ᵥ Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *ᵥ w := by
        rw [star_mulVec_dotProduct_mulVec]
        conv_lhs => rw [hspec]
        dsimp only [w]
        calc star v ⬝ᵥ (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) *ᵥ v
            = star v ⬝ᵥ ((Uᴴ)ᴴ * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ)) *ᵥ v := by
              rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          _ = star (Uᴴ *ᵥ v) ⬝ᵥ (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) *ᵥ v :=
              (star_mulVec_dotProduct_mulVec _ _ _ _).symm
          _ = star (Uᴴ *ᵥ v) ⬝ᵥ Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *ᵥ (Uᴴ *ᵥ v) := by
              rw [Matrix.mulVec_mulVec]
      rw [hq, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
      have hmul : starRingEnd ℂ (w i) * ((hH.eigenvalues i : ℂ) * w i) =
          (hH.eigenvalues i : ℂ) * (starRingEnd ℂ (w i) * w i) := by ring
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, re_conj_mul_self]
    have hRHS : (star v ⬝ᵥ v).re = ∑ i : α, ‖w i‖ ^ 2 := by
      have h1 : star w ⬝ᵥ w = star v ⬝ᵥ v := by
        dsimp only [w]
        rw [star_mulVec_dotProduct_mulVec, Matrix.conjTranspose_conjTranspose, hUr, Matrix.one_mulVec]
      rw [← h1, dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.star_apply, Complex.star_def, re_conj_mul_self]
    rw [hLHS, hRHS, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    unfold opNormSq; rw [dif_pos hne]
    exact Finset.le_sup' (fun j : α => hH.eigenvalues j) (Finset.mem_univ i)
  · haveI : IsEmpty α := not_nonempty_iff.mp hne
    simp [dotProduct]

lemma exists_top_eigvec_opNormSq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (C : Matrix α α ℂ) :
    ∃ v : α → ℂ, v ≠ 0 ∧ (Cᴴ * C) *ᵥ v = (opNormSq C : ℂ) • v := by
  classical
  have hpsd := posSemidef_conjTranspose_mul_self C
  let hH := hpsd.isHermitian
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset α).Nonempty)
    (fun i : α => hH.eigenvalues i)
  have hop : opNormSq C = hH.eigenvalues i0 := by unfold opNormSq; rw [dif_pos (inferInstance : Nonempty α)]; exact hi0
  let U : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ)
  have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : Cᴴ * C = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hH.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at h
  let v : α → ℂ := U *ᵥ Pi.single i0 1
  have hv_ne : v ≠ 0 := fun h0 => by
    have h1 := congrArg (Uᴴ *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, hUl, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    have h2 := congrFun h1 i0; simp at h2
  refine ⟨v, hv_ne, ?_⟩
  have hd : Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *ᵥ Pi.single i0 1 =
      (hH.eigenvalues i0 : ℂ) • Pi.single i0 1 := by
    ext i; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with hi
    · subst hi; ring
    · simp
  rw [hspec, hop]; dsimp only [v]
  calc (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) *ᵥ (U *ᵥ Pi.single i0 1)
      = (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U)) *ᵥ Pi.single i0 1 := by
        rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
    _ = U *ᵥ (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *ᵥ Pi.single i0 1) := by
        rw [hUl, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    _ = (hH.eigenvalues i0 : ℂ) • (U *ᵥ Pi.single i0 1) := by rw [hd, Matrix.mulVec_smul]

lemma opNormSq_mul_le {α : Type*} [Fintype α] [DecidableEq α] (A B : Matrix α α ℂ) :
    opNormSq (A * B) ≤ opNormSq A * opNormSq B := by
  classical
  by_cases hne : Nonempty α
  · haveI : Nonempty α := hne
    obtain ⟨v, hv_ne, hv_eig⟩ := exists_top_eigvec_opNormSq (A * B)
    have hnorm_pos : 0 < (star v ⬝ᵥ v).re := by
      rw [dotProduct, Complex.re_sum]
      obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by by_contra h; push Not at h; exact hv_ne (funext h)
      refine Finset.sum_pos' (fun i _ => ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
      · rw [Pi.star_apply, Complex.star_def, re_conj_mul_self]; exact sq_nonneg _
      · rw [Pi.star_apply, Complex.star_def, re_conj_mul_self]; exact sq_pos_of_pos (norm_pos_iff.mpr hi0)
    have hLHS : (star ((A * B) *ᵥ v) ⬝ᵥ ((A * B) *ᵥ v)).re = opNormSq (A * B) * (star v ⬝ᵥ v).re := by
      rw [star_mulVec_dotProduct_mulVec, hv_eig, dotProduct_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h1 := opNormSq_quad_le A (B *ᵥ v)
    have h2 := opNormSq_quad_le B v
    rw [Matrix.mulVec_mulVec, hLHS] at h1
    have htot := h1.trans (mul_le_mul_of_nonneg_left h2 (opNormSq_nonneg A))
    rw [← mul_assoc] at htot
    exact le_of_mul_le_mul_right htot hnorm_pos
  · unfold opNormSq; simp [hne]

lemma opNormSq_le_frobNormSq {α : Type*} [Fintype α] [DecidableEq α] (C : Matrix α α ℂ) :
    opNormSq C ≤ ∑ i : α, ∑ j : α, ‖C i j‖ ^ 2 := by
  classical
  by_cases hne : Nonempty α
  · haveI : Nonempty α := hne
    have hpsd := posSemidef_conjTranspose_mul_self C
    let hH := hpsd.isHermitian
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset α).Nonempty)
      (fun i : α => hH.eigenvalues i)
    have hop : opNormSq C = hH.eigenvalues i0 := by unfold opNormSq; rw [dif_pos (inferInstance : Nonempty α)]; exact hi0
    have htr : ∑ i : α, hH.eigenvalues i = ∑ i : α, ∑ j : α, ‖C i j‖ ^ 2 := by
      let U : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ)
      have hspec : Cᴴ * C = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
        have h := hH.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at h
      have h1 : (Cᴴ * C).trace = (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))).trace := by
        have hUl : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
        conv_lhs => rw [hspec]
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul]
      have h2 : (Cᴴ * C).trace.re = ∑ i : α, hH.eigenvalues i := by
        rw [h1, Matrix.trace_diagonal, Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
      rw [← h2, Matrix.trace, Complex.re_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ((Cᴴ * C) j j).re = ∑ i : α, ‖C i j‖ ^ 2
      rw [Matrix.mul_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.conjTranspose_apply, Complex.star_def, re_conj_mul_self]
    rw [hop, ← htr]
    exact Finset.single_le_sum (fun i _ => hpsd.eigenvalues_nonneg i) (Finset.mem_univ i0)
  · unfold opNormSq; rw [dif_neg hne]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma opNormSq_eq_of_gram_eq {α : Type*} [Fintype α] [DecidableEq α] {A B : Matrix α α ℂ}
    (h : Aᴴ * A = Bᴴ * B) : opNormSq A = opNormSq B := by
  classical
  by_cases hne : Nonempty α
  · haveI : Nonempty α := hne
    have hle : ∀ X Y : Matrix α α ℂ, Xᴴ * X = Yᴴ * Y → opNormSq X ≤ opNormSq Y := fun X Y hXY => by
      obtain ⟨v, hv_ne, hv_eig⟩ := exists_top_eigvec_opNormSq X
      have hpos : 0 < (star v ⬝ᵥ v).re := by
        rw [dotProduct, Complex.re_sum]
        obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by by_contra hh; push Not at hh; exact hv_ne (funext hh)
        refine Finset.sum_pos' (fun i _ => ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
        · rw [Pi.star_apply, Complex.star_def, re_conj_mul_self]; exact sq_nonneg _
        · rw [Pi.star_apply, Complex.star_def, re_conj_mul_self]; exact sq_pos_of_pos (norm_pos_iff.mpr hi0)
      have hq : (star (Y *ᵥ v) ⬝ᵥ (Y *ᵥ v)).re = opNormSq X * (star v ⬝ᵥ v).re := by
        rw [star_mulVec_dotProduct_mulVec, ← hXY, hv_eig, dotProduct_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hquad := opNormSq_quad_le Y v
      rw [hq] at hquad
      exact le_of_mul_le_mul_right hquad hpos
    exact le_antisymm (hle A B h) (hle B A h.symm)
  · unfold opNormSq; simp [hne]

lemma opNormSq_unitary_mul_left {α : Type*} [Fintype α] [DecidableEq α] {U C : Matrix α α ℂ}
    (hUl : Uᴴ * U = 1) : opNormSq (U * C) = opNormSq C :=
  opNormSq_eq_of_gram_eq (by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUl, Matrix.one_mul])

lemma opNormSq_unitary_mul_right {α : Type*} [Fintype α] [DecidableEq α] {C V : Matrix α α ℂ}
    (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1) : opNormSq (C * V) = opNormSq C := by
  classical
  have h1 : opNormSq (C * V) ≤ opNormSq C * opNormSq V := opNormSq_mul_le C V
  have h2 : opNormSq C = opNormSq ((C * V) * Vᴴ) := by rw [Matrix.mul_assoc, hVr, Matrix.mul_one]
  have h3 : opNormSq ((C * V) * Vᴴ) ≤ opNormSq (C * V) * opNormSq Vᴴ := opNormSq_mul_le (C * V) Vᴴ
  have hV1 : opNormSq V ≤ 1 := by
    by_cases hne : Nonempty α
    · haveI : Nonempty α := hne
      obtain ⟨v, hv_ne, hv_eig⟩ := exists_top_eigvec_opNormSq V
      rw [hVl, Matrix.one_mulVec] at hv_eig
      obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by by_contra h; push Not at h; exact hv_ne (funext h)
      have h0 := congrFun hv_eig i0
      rw [Pi.smul_apply, smul_eq_mul] at h0
      have hc : (opNormSq V : ℂ) = 1 := mul_right_cancel₀ hi0 (by rw [one_mul]; exact h0.symm)
      have hr : opNormSq V = 1 := Complex.ofReal_injective hc
      exact hr.le
    · unfold opNormSq; simp [hne]
  have hVH1 : opNormSq Vᴴ ≤ 1 := by
    by_cases hne : Nonempty α
    · haveI : Nonempty α := hne
      obtain ⟨v, hv_ne, hv_eig⟩ := exists_top_eigvec_opNormSq Vᴴ
      rw [Matrix.conjTranspose_conjTranspose, hVr, Matrix.one_mulVec] at hv_eig
      obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by by_contra h; push Not at h; exact hv_ne (funext h)
      have h0 := congrFun hv_eig i0
      rw [Pi.smul_apply, smul_eq_mul] at h0
      have hc : (opNormSq Vᴴ : ℂ) = 1 := mul_right_cancel₀ hi0 (by rw [one_mul]; exact h0.symm)
      have hr : opNormSq Vᴴ = 1 := Complex.ofReal_injective hc
      exact hr.le
    · unfold opNormSq; simp [hne]
  have ha : opNormSq (C * V) ≤ opNormSq C := h1.trans (by nlinarith [opNormSq_nonneg C])
  have hb : opNormSq C ≤ opNormSq (C * V) := by rw [h2]; exact h3.trans (by nlinarith [opNormSq_nonneg (C * V)])
  exact le_antisymm ha hb

lemma opNormSq_diag_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (d : α → ℂ) :
    opNormSq (Matrix.diagonal d) = Finset.univ.sup' Finset.univ_nonempty (fun i : α => ‖d i‖ ^ 2) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : α => ‖d i‖ ^ 2)
  apply le_antisymm
  · obtain ⟨v, hv_ne, hv_eig⟩ := exists_top_eigvec_opNormSq (Matrix.diagonal d)
    obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by by_contra h; push Not at h; exact hv_ne (funext h)
    have h0 := congrFun hv_eig i0
    have hdH : (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun i => star (d i)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
    rw [hdH, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal,
      Pi.smul_apply, smul_eq_mul] at h0
    have hmul : (star (d i0) * d i0) = (opNormSq (Matrix.diagonal d) : ℂ) :=
      mul_right_cancel₀ hi0 (by simpa [mul_assoc] using h0)
    have hre := congrArg Complex.re hmul
    rw [Complex.star_def, re_conj_mul_self, Complex.ofReal_re] at hre
    rw [← hre]
    exact Finset.le_sup' (fun i : α => ‖d i‖ ^ 2) (Finset.mem_univ i0)
  · refine Finset.sup'_le _ _ fun i _ => ?_
    have hq := opNormSq_quad_le (Matrix.diagonal d) (Pi.single i 1)
    have hL : (star (Matrix.diagonal d *ᵥ Pi.single i 1) ⬝ᵥ (Matrix.diagonal d *ᵥ Pi.single i 1)).re = ‖d i‖ ^ 2 := by
      have hmv : Matrix.diagonal d *ᵥ Pi.single i 1 = Pi.single i (d i) := by
        ext j; by_cases hij : j = i
        · subst hij; simp [Matrix.mulVec_diagonal, Pi.single_apply]
        · simp [Matrix.mulVec_diagonal, Pi.single_apply, hij]
      rw [hmv, dotProduct, Complex.re_sum, Finset.sum_eq_single i]
      · rw [Pi.star_apply, Pi.single_eq_same, Complex.star_def, re_conj_mul_self]
      · intro j _ hj; simp [Pi.single_apply, hj]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hR : (star (Pi.single i (1 : ℂ)) ⬝ᵥ Pi.single i (1 : ℂ)).re = 1 := by
      rw [dotProduct, Complex.re_sum, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_apply, hj]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hL, hR, mul_one] at hq
    exact hq

lemma norm_apply_sq_le_opNormSq {α : Type*} [Fintype α] [DecidableEq α] (C : Matrix α α ℂ) (i j : α) :
    ‖C i j‖ ^ 2 ≤ opNormSq C := by
  have hq := opNormSq_quad_le C (Pi.single j 1)
  have hR : (star (Pi.single j (1 : ℂ)) ⬝ᵥ Pi.single j (1 : ℂ)).re = 1 := by
    rw [dotProduct, Complex.re_sum, Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_apply, hk]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  have hL : ‖C i j‖ ^ 2 ≤ (star (C *ᵥ Pi.single j 1) ⬝ᵥ (C *ᵥ Pi.single j 1)).re := by
    rw [dotProduct, Complex.re_sum]
    have hterm : (star (C *ᵥ Pi.single j 1) i * (C *ᵥ Pi.single j 1) i).re = ‖C i j‖ ^ 2 := by
      rw [Pi.star_apply, Matrix.mulVec_single_one, Complex.star_def, re_conj_mul_self]; rfl
    rw [← hterm]
    exact Finset.single_le_sum (f := fun k : α => (star (C *ᵥ Pi.single j 1) k * (C *ᵥ Pi.single j 1) k).re)
      (fun k _ => by rw [Pi.star_apply, Complex.star_def, re_conj_mul_self]; exact sq_nonneg _)
      (Finset.mem_univ i)
  rw [hR, mul_one] at hq
  exact hL.trans hq

/-- **Hermitian Midpoint Convexity for Squared Operator Norm**:
For any `C` and invertible Hermitian `R, S`, `(opNormSq C)^2 ≤ opNormSq (R * C * S) * opNormSq (R⁻¹ * C * S⁻¹)`. -/
lemma opNormSq_sq_le_mul {α : Type*} [Fintype α] [DecidableEq α]
    (C R S : Matrix α α ℂ) (hRh : Rᴴ = R) (hSh : Sᴴ = S) (hRu : IsUnit R.det) (hSu : IsUnit S.det) :
    (opNormSq C) ^ 2 ≤ opNormSq (R * C * S) * opNormSq (R⁻¹ * C * S⁻¹) := by
  classical
  by_cases hne : Nonempty α
  · haveI : Nonempty α := hne
    obtain ⟨v, hv_ne, hv_eig⟩ := exists_top_eigvec_opNormSq C
    let P := R * C * S
    let Q := R⁻¹ * C * S⁻¹
    let w : α → ℂ := S⁻¹ *ᵥ v
    have hw_ne : w ≠ 0 := fun h0 => hv_ne (by
      have h1 := congrArg (S *ᵥ ·) h0
      rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hSu, Matrix.one_mulVec, Matrix.mulVec_zero] at h1)
    have hRinvH : (R⁻¹)ᴴ = R⁻¹ := by
      have hmul : R * (R⁻¹)ᴴ = 1 := by
        calc R * (R⁻¹)ᴴ = Rᴴ * (R⁻¹)ᴴ := by rw [hRh]
          _ = (R⁻¹ * R)ᴴ := (Matrix.conjTranspose_mul _ _).symm
          _ = 1 := by rw [Matrix.nonsing_inv_mul R hRu, Matrix.conjTranspose_one]
      calc (R⁻¹)ᴴ = R⁻¹ * (R * (R⁻¹)ᴴ) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul R hRu, Matrix.one_mul]
        _ = R⁻¹ := by rw [hmul, Matrix.mul_one]
    have hSinvH : (S⁻¹)ᴴ = S⁻¹ := by
      have hmul : S * (S⁻¹)ᴴ = 1 := by
        calc S * (S⁻¹)ᴴ = Sᴴ * (S⁻¹)ᴴ := by rw [hSh]
          _ = (S⁻¹ * S)ᴴ := (Matrix.conjTranspose_mul _ _).symm
          _ = 1 := by rw [Matrix.nonsing_inv_mul S hSu, Matrix.conjTranspose_one]
      calc (S⁻¹)ᴴ = S⁻¹ * (S * (S⁻¹)ᴴ) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hSu, Matrix.one_mul]
        _ = S⁻¹ := by rw [hmul, Matrix.mul_one]
    have hQPw : (Qᴴ * P) *ᵥ w = (opNormSq C : ℂ) • w := by
      have hQP : Qᴴ * P = S⁻¹ * (Cᴴ * C) * S := by
        dsimp only [Q, P]
        calc (R⁻¹ * C * S⁻¹)ᴴ * (R * C * S)
            = S⁻¹ * Cᴴ * (R⁻¹ * R) * C * S := by
              simp only [Matrix.conjTranspose_mul, hRinvH, hSinvH, Matrix.mul_assoc]
          _ = S⁻¹ * (Cᴴ * C) * S := by rw [Matrix.nonsing_inv_mul R hRu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hQP]; dsimp only [w]
      calc (S⁻¹ * (Cᴴ * C) * S) *ᵥ (S⁻¹ *ᵥ v)
          = (S⁻¹ * (Cᴴ * C) * (S * S⁻¹)) *ᵥ v := by rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
        _ = S⁻¹ *ᵥ ((Cᴴ * C) *ᵥ v) := by rw [Matrix.mul_nonsing_inv S hSu, Matrix.mul_one, ← Matrix.mulVec_mulVec]
        _ = (opNormSq C : ℂ) • (S⁻¹ *ᵥ v) := by rw [hv_eig, Matrix.mulVec_smul]
    have hw_sq_pos : 0 < (star w ⬝ᵥ w).re := by
      rw [dotProduct, Complex.re_sum]
      obtain ⟨i0, hi0⟩ : ∃ i0, w i0 ≠ 0 := by by_contra h; push Not at h; exact hw_ne (funext h)
      refine Finset.sum_pos' (fun i _ => ?_) ⟨i0, Finset.mem_univ i0, ?_⟩
      · rw [Pi.star_apply, Complex.star_def, re_conj_mul_self]; exact sq_nonneg _
      · rw [Pi.star_apply, Complex.star_def, re_conj_mul_self]; exact sq_pos_of_pos (norm_pos_iff.mpr hi0)
    have hdot_eq : (star (Q *ᵥ w) ⬝ᵥ (P *ᵥ w)).re = opNormSq C * (star w ⬝ᵥ w).re := by
      rw [star_mulVec_dotProduct_mulVec, hQPw, dotProduct_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    -- Cauchy–Schwarz on `(Q *ᵥ w)` and `(P *ᵥ w)`!
    have hcs : ((star (Q *ᵥ w) ⬝ᵥ (P *ᵥ w)).re) ^ 2 ≤
        (star (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w)).re * (star (P *ᵥ w) ⬝ᵥ (P *ᵥ w)).re := by
      have h1 : (star (Q *ᵥ w) ⬝ᵥ (P *ᵥ w)).re ≤ ∑ i : α, ‖(Q *ᵥ w) i‖ * ‖(P *ᵥ w) i‖ := by
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        calc (star ((Q *ᵥ w) i) * (P *ᵥ w) i).re
            ≤ ‖star ((Q *ᵥ w) i) * (P *ᵥ w) i‖ := Complex.re_le_norm _
          _ = ‖(Q *ᵥ w) i‖ * ‖(P *ᵥ w) i‖ := by rw [norm_mul, Complex.star_def, Complex.norm_conj]
      have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i : α => ‖(Q *ᵥ w) i‖) (fun i : α => ‖(P *ᵥ w) i‖)
      have hQ_eq : ∑ i : α, ‖(Q *ᵥ w) i‖ ^ 2 = (star (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w)).re := by
        rw [dotProduct, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.star_apply, Complex.star_def, re_conj_mul_self]
      have hP_eq : ∑ i : α, ‖(P *ᵥ w) i‖ ^ 2 = (star (P *ᵥ w) ⬝ᵥ (P *ᵥ w)).re := by
        rw [dotProduct, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.star_apply, Complex.star_def, re_conj_mul_self]
      have hnn_L : 0 ≤ (star (Q *ᵥ w) ⬝ᵥ (P *ᵥ w)).re := by
        rw [hdot_eq]; exact mul_nonneg (opNormSq_nonneg C) hw_sq_pos.le
      have hle_sqrt : (star (Q *ᵥ w) ⬝ᵥ (P *ᵥ w)).re ≤
          Real.sqrt ((star (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w)).re) * Real.sqrt ((star (P *ᵥ w) ⬝ᵥ (P *ᵥ w)).re) := by
        rw [← hQ_eq, ← hP_eq]; exact h1.trans h2
      have hsq := pow_le_pow_left₀ hnn_L hle_sqrt 2
      rw [mul_pow, Real.sq_sqrt (by rw [← hQ_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (by rw [← hP_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
      exact hsq
    have hqQ := opNormSq_quad_le Q w
    have hqP := opNormSq_quad_le P w
    have hqQ_nn : 0 ≤ (star (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w)).re := by
      rw [dotProduct, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => by rw [Pi.star_apply, Complex.star_def, re_conj_mul_self]; exact sq_nonneg _
    have hprod_le : (opNormSq C) ^ 2 * ((star w ⬝ᵥ w).re) ^ 2 ≤
        (opNormSq P * opNormSq Q) * ((star w ⬝ᵥ w).re) ^ 2 := by
      have hstep := hcs.trans (mul_le_mul hqQ hqP (by
        rw [dotProduct, Complex.re_sum]
        exact Finset.sum_nonneg fun i _ => by rw [Pi.star_apply, Complex.star_def, re_conj_mul_self]; exact sq_nonneg _)
        (mul_nonneg (opNormSq_nonneg Q) hw_sq_pos.le))
      rw [hdot_eq, mul_pow] at hstep
      linarith
    exact le_of_mul_le_mul_right hprod_le (sq_pos_of_pos hw_sq_pos)
  · unfold opNormSq; simp [hne]

/-- `h`-th compound matrix `(∧^h A)_{I, J} = det(A_{I, J})` indexed by strictly increasing embeddings. -/
noncomputable def compoundMat {D : ℕ} (h : ℕ) (A : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin h ↪o Fin D) (Fin h ↪o Fin D) ℂ :=
  Matrix.of fun I J => (A.submatrix I J).det

lemma compoundMat_one {D h : ℕ} : compoundMat h (1 : Matrix (Fin D) (Fin D) ℂ) = 1 := by
  ext I J; simp only [compoundMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hIJ : I = J
  · subst hIJ
    have hsub : (1 : Matrix (Fin D) (Fin D) ℂ).submatrix I I = 1 := by
      ext a b; simp [Matrix.one_apply, I.injective.eq_iff]
    rw [if_pos rfl, hsub, Matrix.det_one]
  · rw [if_neg hIJ]
    -- Since `I ≠ J` are strictly increasing with same cardinality, there is some `a` with `I a ∉ range J`!
    have hne_set : Finset.image I Finset.univ ≠ Finset.image J Finset.univ := fun heq => by
      have hI : I = (Finset.image I Finset.univ).orderEmbOfFin (by rw [Finset.card_image_of_injective _ I.injective]; simp) := by
        apply DFunLike.ext; intro a
        have := Finset.orderEmbOfFin_unique (s := Finset.image I Finset.univ)
          (by rw [Finset.card_image_of_injective _ I.injective]; simp)
          (fun x => Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩) I.strictMono
        exact congrFun this a
      have hJ : J = (Finset.image J Finset.univ).orderEmbOfFin (by rw [Finset.card_image_of_injective _ J.injective]; simp) := by
        apply DFunLike.ext; intro a
        have := Finset.orderEmbOfFin_unique (s := Finset.image J Finset.univ)
          (by rw [Finset.card_image_of_injective _ J.injective]; simp)
          (fun x => Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩) J.strictMono
        exact congrFun this a
      apply hIJ
      rw [hI, hJ]; congr 1
    have hnot_sub : ¬ Finset.image I Finset.univ ⊆ Finset.image J Finset.univ := fun hsub => by
      have hcard : (Finset.image J Finset.univ).card ≤ (Finset.image I Finset.univ).card := by
        rw [Finset.card_image_of_injective _ I.injective, Finset.card_image_of_injective _ J.injective]
      exact hne_set (Finset.eq_of_subset_of_card_le hsub hcard)
    rw [Finset.subset_iff] at hnot_sub; push Not at hnot_sub
    obtain ⟨x, hxI, hxJ⟩ := hnot_sub
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxI
    exact Matrix.det_eq_zero_of_row_eq_zero a fun b => by
      simp only [Matrix.submatrix_apply, Matrix.one_apply_ne (fun h => hxJ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, h.symm⟩))]

lemma compoundMat_mul {D h : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    compoundMat h (A * B) = compoundMat h A * compoundMat h B := by
  ext I J
  simp only [compoundMat, Matrix.of_apply, Matrix.mul_apply]
  have hsub : (A * B).submatrix I J = A.submatrix I id * B.submatrix id J := by
    ext a b; simp [Matrix.mul_apply]
  rw [hsub, det_mul_rect_eq_sum_orderEmb]
  exact Finset.sum_congr rfl fun K _ => rfl

lemma compoundMat_conjTranspose {D h : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    (compoundMat h A)ᴴ = compoundMat h Aᴴ := by
  ext I J
  simp only [compoundMat, Matrix.conjTranspose_apply, Matrix.of_apply, ← Matrix.det_conjTranspose]
  rfl

lemma compoundMat_isUnit {D h : ℕ} {A : Matrix (Fin D) (Fin D) ℂ} (hA : IsUnit A.det) :
    IsUnit (compoundMat h A).det ∧ (compoundMat h A)⁻¹ = compoundMat h A⁻¹ := by
  have hmul : compoundMat h A * compoundMat h A⁻¹ = 1 := by
    rw [← compoundMat_mul, Matrix.mul_nonsing_inv A hA, compoundMat_one]
  have hu : IsUnit (compoundMat h A).det := by
    have h1 := congrArg Matrix.det hmul; rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h1)
  refine ⟨hu, ?_⟩
  calc (compoundMat h A)⁻¹ = (compoundMat h A)⁻¹ * (compoundMat h A * compoundMat h A⁻¹) := by rw [hmul, Matrix.mul_one]
    _ = compoundMat h A⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

lemma compoundMat_diagonal {D h : ℕ} (d : Fin D → ℂ) :
    compoundMat h (Matrix.diagonal d) = Matrix.diagonal (fun I : Fin h ↪o Fin D => ∏ r : Fin h, d (I r)) := by
  ext I J
  by_cases hIJ : I = J
  · subst hIJ
    simp only [compoundMat, Matrix.of_apply, Matrix.diagonal_apply_eq]
    have hsub : (Matrix.diagonal d).submatrix I I = Matrix.diagonal (fun r : Fin h => d (I r)) := by
      ext a b; simp [Matrix.diagonal_apply, I.injective.eq_iff]
    rw [hsub, Matrix.det_diagonal]
  · simp only [compoundMat, Matrix.of_apply, Matrix.diagonal_apply_ne _ hIJ]
    have h1 : Matrix.diagonal d = Matrix.diagonal d * 1 := (Matrix.mul_one _).symm
    have hne_set : Finset.image I Finset.univ ≠ Finset.image J Finset.univ := fun heq => by
      have hI : I = (Finset.image I Finset.univ).orderEmbOfFin (by rw [Finset.card_image_of_injective _ I.injective]; simp) := by
        apply DFunLike.ext; intro a
        have := Finset.orderEmbOfFin_unique (s := Finset.image I Finset.univ)
          (by rw [Finset.card_image_of_injective _ I.injective]; simp)
          (fun x => Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩) I.strictMono
        exact congrFun this a
      have hJ : J = (Finset.image J Finset.univ).orderEmbOfFin (by rw [Finset.card_image_of_injective _ J.injective]; simp) := by
        apply DFunLike.ext; intro a
        have := Finset.orderEmbOfFin_unique (s := Finset.image J Finset.univ)
          (by rw [Finset.card_image_of_injective _ J.injective]; simp)
          (fun x => Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩) J.strictMono
        exact congrFun this a
      apply hIJ; rw [hI, hJ]; congr 1
    have hnot_sub : ¬ Finset.image I Finset.univ ⊆ Finset.image J Finset.univ := fun hsub => by
      have hcard : (Finset.image J Finset.univ).card ≤ (Finset.image I Finset.univ).card := by
        rw [Finset.card_image_of_injective _ I.injective, Finset.card_image_of_injective _ J.injective]
      exact hne_set (Finset.eq_of_subset_of_card_le hsub hcard)
    rw [Finset.subset_iff] at hnot_sub; push Not at hnot_sub
    obtain ⟨x, hxI, hxJ⟩ := hnot_sub
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxI
    exact Matrix.det_eq_zero_of_row_eq_zero a fun b => by
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ (fun h => hxJ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, h.symm⟩))]

lemma orderEmb_ge_self {h D : ℕ} (I : Fin h ↪o Fin D) (r : Fin h) : r.1 ≤ (I r).1 := by
  have hind : ∀ k : ℕ, (hk : k < h) → k ≤ (I ⟨k, hk⟩).1 := by
    intro k; induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k' ih =>
      intro hk
      have h1 := ih (by omega)
      have hlt : (I ⟨k', by omega⟩).1 < (I ⟨k' + 1, hk⟩).1 :=
        I.strictMono (show (⟨k', by omega⟩ : Fin h) < ⟨k' + 1, hk⟩ from Nat.lt_succ_self k')
      omega
  exact hind r.1 r.2

lemma opNormSq_compoundMat_eq_prod_singValSq {D h : ℕ} (hh : h ≤ D) (M : Matrix (Fin D) (Fin D) ℂ) :
    opNormSq (compoundMat h M) = ∏ r : Fin h, singValSq M ⟨r.1, lt_of_lt_of_le r.2 hh⟩ := by
  obtain ⟨U, V, hUl, hUr, hVl, hVr, hSVD⟩ := exists_svd M
  haveI : Nonempty (Fin h ↪o Fin D) := ⟨finCastLEOrderEmb hh⟩
  have hUc : (compoundMat h U)ᴴ * compoundMat h U = 1 := by
    rw [compoundMat_conjTranspose, ← compoundMat_mul, hUl, compoundMat_one]
  have hVc1 : (compoundMat h Vᴴ)ᴴ * compoundMat h Vᴴ = 1 := by
    rw [compoundMat_conjTranspose, Matrix.conjTranspose_conjTranspose, ← compoundMat_mul, hVr, compoundMat_one]
  have hVc2 : compoundMat h Vᴴ * (compoundMat h Vᴴ)ᴴ = 1 := by
    rw [compoundMat_conjTranspose, Matrix.conjTranspose_conjTranspose, ← compoundMat_mul, hVl, compoundMat_one]
  conv_lhs => rw [hSVD]
  rw [compoundMat_mul, compoundMat_mul, opNormSq_unitary_mul_right hVc1 hVc2,
    opNormSq_unitary_mul_left hUc, compoundMat_diagonal, opNormSq_diag_eq]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun I _ => ?_
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun r _ => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (singVal_nonneg M _), singVal_sq]
    exact singValSq_antitone M (orderEmb_ge_self I r)
  · have hle := Finset.le_sup' (fun I : Fin h ↪o Fin D => ‖∏ r : Fin h, (singVal M (I r) : ℂ)‖ ^ 2)
      (Finset.mem_univ (finCastLEOrderEmb hh))
    refine le_trans ?_ hle
    rw [norm_prod, ← Finset.prod_pow]
    refine le_of_eq (Finset.prod_congr rfl fun r _ => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (singVal_nonneg M _), singVal_sq]; rfl

/-- Upper bound on `opNormSq (compoundMat h P)` for a weighted partial permutation matrix `P`. -/
lemma opNormSq_compoundMat_partial_perm_le {D rk h : ℕ} (hh : h ≤ rk) (hrk : rk ≤ D)
    (cEmb dEmb : Fin rk ↪ Fin D) (w : Fin rk → ℝ) (hw : ∀ r, 0 ≤ w r)
    (P : Matrix (Fin D) (Fin D) ℂ)
    (hP : ∀ d c : Fin D, P d c = if hex : ∃ r : Fin rk, dEmb r = d ∧ cEmb r = c then (w hex.choose : ℂ) else 0) :
    let σw : Equiv.Perm (Fin rk) := Tuple.sort (fun r => -w r)
    opNormSq (compoundMat h P) ≤ ∏ r : Fin h, (w (σw ⟨r.1, lt_of_lt_of_le r.2 hh⟩)) ^ 2 := by
  classical
  intro σw
  have hhD : h ≤ D := hh.trans hrk
  haveI : Nonempty (Fin h ↪o Fin D) := ⟨finCastLEOrderEmb hhD⟩
  -- `Pᴴ * P` is diagonal with `(cEmb r, cEmb r)` entry `w r ^ 2`!
  let diagP : Fin D → ℂ := fun c => if hex : ∃ r : Fin rk, cEmb r = c then ((w hex.choose) ^ 2 : ℂ) else 0
  have hgram : Pᴴ * P = Matrix.diagonal diagP := by
    ext c1 c2
    rw [Matrix.mul_apply]
    by_cases hc : c1 = c2
    · subst hc
      rw [Matrix.diagonal_apply_eq]; dsimp only [diagP]
      by_cases hex : ∃ r : Fin rk, cEmb r = c1
      · rw [dif_pos hex]
        let r0 := hex.choose
        have hr0 : cEmb r0 = c1 := hex.choose_spec
        rw [Finset.sum_eq_single (dEmb r0)]
        · have hex' : ∃ r : Fin rk, dEmb r = dEmb r0 ∧ cEmb r = c1 := ⟨r0, rfl, hr0⟩
          have hch : hex'.choose = r0 := dEmb.injective hex'.choose_spec.1
          rw [Matrix.conjTranspose_apply, hP, dif_pos hex', hch]
          simp only [Complex.star_def, Complex.conj_ofReal, pow_two]; rfl
        · intro d _ hd
          have hnot : ¬ ∃ r : Fin rk, dEmb r = d ∧ cEmb r = c1 := by
            rintro ⟨r, h1, h2⟩
            have hr : r = r0 := cEmb.injective (h2.trans hr0.symm)
            exact hd (by rw [← h1, hr])
          rw [Matrix.conjTranspose_apply, hP, dif_neg hnot]; simp
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [dif_neg hex]
        refine Finset.sum_eq_zero fun d _ => ?_
        have hnot : ¬ ∃ r : Fin rk, dEmb r = d ∧ cEmb r = c1 := fun ⟨r, _, h2⟩ => hex ⟨r, h2⟩
        rw [Matrix.conjTranspose_apply, hP, dif_neg hnot]; simp
    · rw [Matrix.diagonal_apply_ne _ hc]
      refine Finset.sum_eq_zero fun d _ => ?_
      by_cases hex1 : ∃ r : Fin rk, dEmb r = d ∧ cEmb r = c1
      · obtain ⟨r1, h1d, h1c⟩ := hex1
        have hnot2 : ¬ ∃ r : Fin rk, dEmb r = d ∧ cEmb r = c2 := by
          rintro ⟨r2, h2d, h2c⟩
          have hr : r1 = r2 := dEmb.injective (h1d.trans h2d.symm)
          exact hc (h1c.symm.trans (by rw [hr, h2c]))
        rw [Matrix.conjTranspose_apply, hP d c2, dif_neg hnot2, mul_zero]
      · rw [Matrix.conjTranspose_apply, hP d c1, dif_neg hex1]; simp
  -- Thus `(compoundMat h P)ᴴ * compoundMat h P = compoundMat h (diag diagP) = diag (∏ a, diagP (I a))`!
  let diagSqrt : Fin D → ℂ := fun c => if hex : ∃ r : Fin rk, cEmb r = c then (w hex.choose : ℂ) else 0
  have hgram_c : (compoundMat h P)ᴴ * compoundMat h P =
      (compoundMat h (Matrix.diagonal diagSqrt))ᴴ * compoundMat h (Matrix.diagonal diagSqrt) := by
    rw [compoundMat_conjTranspose, ← compoundMat_mul, hgram,
      compoundMat_conjTranspose, ← compoundMat_mul]
    have hdH : (Matrix.diagonal diagSqrt)ᴴ = Matrix.diagonal (fun c => star (diagSqrt c)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
    congr 1; rw [hdH, Matrix.diagonal_mul_diagonal]
    congr 1; funext c; dsimp only [diagP, diagSqrt]
    split_ifs with hex
    · simp [Complex.star_def, Complex.conj_ofReal, pow_two]
    · simp
  rw [opNormSq_eq_of_gram_eq hgram_c, compoundMat_diagonal, opNormSq_diag_eq]
  refine Finset.sup'_le _ _ fun I _ => ?_
  by_cases hall : ∀ a : Fin h, ∃ r : Fin rk, cEmb r = I a
  · choose rFun hrFun using hall
    have hr_inj : Function.Injective rFun := fun a b hab =>
      I.injective ((hrFun a).symm.trans ((congrArg cEmb hab).trans (hrFun b)))
    let S : Finset (Fin rk) := Finset.univ.image (fun a : Fin h => σw.symm (rFun a))
    have hScard : S.card = h := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ (show Function.Injective (fun a => σw.symm (rFun a)) from σw.symm.injective.comp hr_inj),
        Finset.card_univ, Fintype.card_fin]
    let qEmb : Fin h ↪o Fin rk := S.orderEmbOfFin hScard
    have hw_anti : Antitone (fun j : Fin rk => w (σw j)) := fun a b hab => by
      have hle : -w (σw a) ≤ -w (σw b) := Tuple.monotone_sort (fun r => -w r) hab
      linarith
    have hprod_eq : ‖∏ a : Fin h, diagSqrt (I a)‖ ^ 2 = ∏ a : Fin h, (w (σw (qEmb a))) ^ 2 := by
      rw [norm_prod, ← Finset.prod_pow]
      have h1 : ∀ a : Fin h, ‖diagSqrt (I a)‖ ^ 2 = (w (rFun a)) ^ 2 := fun a => by
        have hex_a : ∃ r : Fin rk, cEmb r = I a := ⟨rFun a, hrFun a⟩
        dsimp only [diagSqrt]; rw [dif_pos hex_a]
        have hch : hex_a.choose = rFun a := cEmb.injective (hex_a.choose_spec.trans (hrFun a).symm)
        rw [hch, Complex.norm_real, Real.norm_of_nonneg (hw _)]
      simp_rw [h1]
      have hbij : ∏ a : Fin h, (w (rFun a)) ^ 2 = ∏ j ∈ S, (w (σw j)) ^ 2 := by
        dsimp only [S]
        rw [Finset.prod_image (fun x _ y _ hxy => hr_inj (σw.symm.injective hxy))]
        exact Finset.prod_congr rfl fun a _ => by rw [Equiv.apply_symm_apply]
      rw [hbij]
      have hq_img : Finset.univ.image qEmb = S := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S hScard, Set.mem_range]
      rw [← hq_img, Finset.prod_image (fun x _ y _ hxy => qEmb.injective hxy)]
    rw [hprod_eq]
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun a _ => ?_
    have hle : w (σw (qEmb a)) ≤ w (σw ⟨a.1, lt_of_lt_of_le a.2 hh⟩) :=
      hw_anti (orderEmb_ge_self qEmb a)
    exact pow_le_pow_left₀ (hw _) hle 2
  · push Not at hall
    obtain ⟨a0, ha0⟩ := hall
    have h0 : ∏ a : Fin h, diagSqrt (I a) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a0) (by dsimp only [diagSqrt]; rw [dif_neg (fun ⟨r, hr⟩ => ha0 r hr)])
    rw [h0, norm_zero, zero_pow (by norm_num)]
    exact Finset.prod_nonneg fun _ _ => sq_nonneg _

/-- Elementary product rule for `Finset.prod` of complex-valued functions of a real variable. -/
private lemma hasDerivAt_finset_prod {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℝ → ℂ) (f' : α → ℂ) (t0 : ℝ) (hf : ∀ a ∈ s, HasDerivAt (f a) (f' a) t0) :
    HasDerivAt (fun t => ∏ a ∈ s, f a t) (∑ a ∈ s, f' a * ∏ b ∈ s.erase a, f b t0) t0 := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 := ih fun a ha => hf a (Finset.mem_insert_of_mem ha)
    have hmul := h1.mul h2
    have hfun : (fun t => ∏ a ∈ insert x s, f a t) = fun t => f x t * ∏ a ∈ s, f a t := by
      funext t; exact Finset.prod_insert hx
    rw [hfun]
    convert hmul using 1
    rw [Finset.sum_insert hx, Finset.erase_insert hx, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have hne : x ≠ a := fun h => hx (h ▸ ha)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun hm => hx (Finset.mem_of_mem_erase hm))]
    ring

/-- Derivative of `t ↦ (ψ t).det` at `0` when `ψ 0 = 1` equals `∑ a, ψ'(0) a a`. -/
lemma hasDerivAt_det_at_one {h : ℕ} (ψ : ℝ → Matrix (Fin h) (Fin h) ℂ) (dψ : Matrix (Fin h) (Fin h) ℂ)
    (h0 : ψ 0 = 1) (hd : ∀ a b : Fin h, HasDerivAt (fun t => ψ t a b) (dψ a b) 0) :
    HasDerivAt (fun t => (ψ t).det) (∑ a : Fin h, dψ a a) 0 := by
  classical
  have hfun : (fun t => (ψ t).det) = fun t => ∑ σ : Equiv.Perm (Fin h),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a : Fin h, ψ t (σ a) a := by
    funext t; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  have hterm : ∀ σ : Equiv.Perm (Fin h),
      HasDerivAt (fun t => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a : Fin h, ψ t (σ a) a)
        (if σ = 1 then ∑ a : Fin h, dψ a a else 0) 0 := fun σ => by
    have hprod := hasDerivAt_finset_prod Finset.univ (fun a t => ψ t (σ a) a) (fun a => dψ (σ a) a) 0
      (fun a _ => hd (σ a) a)
    have hmul := hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)
    convert hmul using 1
    by_cases hσ : σ = 1
    · subst hσ
      simp only [↓reduceIte, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hp1 : ∏ b ∈ Finset.univ.erase a, ψ 0 b b = 1 :=
        Finset.prod_eq_one fun b _ => by rw [h0, Matrix.one_apply_eq]
      rw [hp1, mul_one]
    · rw [if_neg hσ]
      -- Since `σ ≠ 1`, there are at least TWO indices `a1 ≠ a2` with `σ a1 ≠ a1` and `σ a2 ≠ a2`!
      have hex1 : ∃ a1 : Fin h, σ a1 ≠ a1 := by
        by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
      obtain ⟨a1, ha1⟩ := hex1
      have ha2 : σ (σ a1) ≠ σ a1 := fun h => ha1 (σ.injective h)
      have hsum0 : ∑ a : Fin h, dψ (σ a) a * ∏ b ∈ Finset.univ.erase a, ψ 0 (σ b) b = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hex_b : ∃ b ∈ Finset.univ.erase a, σ b ≠ b := by
          by_cases ha : a = a1
          · exact ⟨σ a1, Finset.mem_erase.mpr ⟨by rw [ha]; exact ha1, Finset.mem_univ _⟩, ha2⟩
          · exact ⟨a1, Finset.mem_erase.mpr ⟨Ne.symm ha, Finset.mem_univ _⟩, ha1⟩
        obtain ⟨b, hb_mem, hb_ne⟩ := hex_b
        have hp0 : ∏ x ∈ Finset.univ.erase a, ψ 0 (σ x) x = 0 :=
          Finset.prod_eq_zero hb_mem (by rw [h0, Matrix.one_apply_ne hb_ne])
        rw [hp0, mul_zero]
      rw [hsum0, mul_zero]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun σ _ => hterm σ
  have hsum_val : (∑ σ : Equiv.Perm (Fin h), if σ = 1 then ∑ a : Fin h, dψ a a else 0) = ∑ a : Fin h, dψ a a := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ 1)]
  rwa [hsum_val] at hsum

private lemma dyadic_secant_le {f : ℝ → ℝ} (hmid : ∀ s t, f ((s + t) / 2) ≤ (f s + f t) / 2)
    {T : ℝ} (hT : 0 < T) :
    ∀ n : ℕ, (f (T / (2 : ℝ) ^ n) - f 0) / (T / (2 : ℝ) ^ n) ≤ (f T - f 0) / T := by
  intro n; induction n with
  | zero => simp
  | succ n' ih =>
    have hm := hmid 0 (T / (2 : ℝ) ^ n')
    have harg : (0 + T / (2 : ℝ) ^ n') / 2 = T / (2 : ℝ) ^ (n' + 1) := by rw [pow_succ]; ring
    rw [harg] at hm
    have hpos_n : 0 < T / (2 : ℝ) ^ (n' + 1) := by positivity
    have hstep : (f (T / (2 : ℝ) ^ (n' + 1)) - f 0) / (T / (2 : ℝ) ^ (n' + 1)) ≤
        (f (T / (2 : ℝ) ^ n') - f 0) / (T / (2 : ℝ) ^ n') := by
      have h2 : T / (2 : ℝ) ^ n' = 2 * (T / (2 : ℝ) ^ (n' + 1)) := by rw [pow_succ]; ring
      rw [div_le_div_iff₀ hpos_n (by positivity)]
      have h1 : 2 * (f (T / (2 : ℝ) ^ (n' + 1)) - f 0) ≤ f (T / (2 : ℝ) ^ n') - f 0 := by
        linarith only [hm]
      calc (f (T / (2 : ℝ) ^ (n' + 1)) - f 0) * (T / (2 : ℝ) ^ n')
          = (2 * (f (T / (2 : ℝ) ^ (n' + 1)) - f 0)) * (T / (2 : ℝ) ^ (n' + 1)) := by rw [h2]; ring
        _ ≤ (f (T / (2 : ℝ) ^ n') - f 0) * (T / (2 : ℝ) ^ (n' + 1)) :=
            mul_le_mul_of_nonneg_right h1 hpos_n.le
    exact hstep.trans ih

set_option maxHeartbeats 1200000 in
/-- **Master Compound Convexity + Smooth Top-Minor Envelope Inequality**:
For `1 ≤ h ≤ D`, `M = U * diag(singVal M) * Vᴴ` with `0 < singVal M (h-1)`, any Hermitian `A, B`,
and any `T > 0`:
`∑_{r < h} ((Vᴴ A V)_{rr} - (Uᴴ B U)_{rr}).re ≤ ((1/2) log opNormSq (∧^h (e^{-TB} M e^{TA})) - ∑_{r < h} log σ_r) / T`. -/
theorem compound_slope_le_secant {D h : ℕ} (hh1 : 1 ≤ h) (hhD : h ≤ D)
    {M U V A B : Matrix (Fin D) (Fin D) ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (hSVD : M = U * Matrix.diagonal (fun r => (singVal M r : ℂ)) * Vᴴ)
    (hpos : 0 < singVal M ⟨h - 1, by omega⟩)
    (hA : A.IsHermitian) (hB : B.IsHermitian) {T : ℝ} (hT : 0 < T) :
    ∑ r : Fin h, ((Vᴴ * A * V) ⟨r.1, lt_of_lt_of_le r.2 hhD⟩ ⟨r.1, lt_of_lt_of_le r.2 hhD⟩ -
        (Uᴴ * B * U) ⟨r.1, lt_of_lt_of_le r.2 hhD⟩ ⟨r.1, lt_of_lt_of_le r.2 hhD⟩).re ≤
      ((1 / 2 : ℝ) * Real.log (opNormSq (compoundMat h (expHerm B hB (-T) * M * expHerm A hA T))) -
        ∑ r : Fin h, Real.log (singVal M ⟨r.1, lt_of_lt_of_le r.2 hhD⟩)) / T := by
  haveI : Nonempty (Fin h ↪o Fin D) := ⟨finCastLEOrderEmb hhD⟩
  let M_t : ℝ → Matrix (Fin D) (Fin D) ℂ := fun t => expHerm B hB (-t) * M * expHerm A hA t
  let f : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log (opNormSq (compoundMat h (M_t t)))
  have hσ_pos : ∀ r : Fin h, 0 < singVal M ⟨r.1, lt_of_lt_of_le r.2 hhD⟩ := fun r =>
    lt_of_lt_of_le hpos (singVal_antitone M (show (⟨r.1, lt_of_lt_of_le r.2 hhD⟩ : Fin D) ≤ ⟨h - 1, by omega⟩ by
      change r.1 ≤ h - 1; omega))
  -- Strict positivity of `opNormSq (compoundMat h (M_t t))` for all `t`!
  have hop_pos : ∀ t : ℝ, 0 < opNormSq (compoundMat h (M_t t)) := fun t => by
    have h0 : 0 < opNormSq (compoundMat h M) := by
      rw [opNormSq_compoundMat_eq_prod_singValSq hhD]
      exact Finset.prod_pos fun r _ => by rw [← singVal_sq]; exact sq_pos_of_pos (hσ_pos r)
    have hfac : M = expHerm B hB t * M_t t * expHerm A hA (-t) := by
      dsimp only [M_t]
      calc M = (expHerm B hB t * expHerm B hB (-t)) * M * (expHerm A hA t * expHerm A hA (-t)) := by
            rw [← expHerm_add, add_neg_cancel, expHerm_zero, ← expHerm_add, add_neg_cancel, expHerm_zero,
              Matrix.one_mul, Matrix.mul_one]
        _ = expHerm B hB t * (expHerm B hB (-t) * M * expHerm A hA t) * expHerm A hA (-t) := by
            simp only [Matrix.mul_assoc]
    have hle : opNormSq (compoundMat h M) ≤
        opNormSq (compoundMat h (expHerm B hB t)) * opNormSq (compoundMat h (M_t t)) *
          opNormSq (compoundMat h (expHerm A hA (-t))) := by
      conv_lhs => rw [hfac]
      rw [compoundMat_mul, compoundMat_mul]
      exact (opNormSq_mul_le _ _).trans (mul_le_mul_of_nonneg_right (opNormSq_mul_le _ _) (opNormSq_nonneg _))
    by_contra hnp; push Not at hnp
    have h0' : opNormSq (compoundMat h (M_t t)) = 0 := le_antisymm hnp (opNormSq_nonneg _)
    rw [h0', mul_zero, zero_mul] at hle
    linarith
  -- Midpoint convexity: `f ((s + t)/2) ≤ (f s + f t) / 2`!
  have hmid : ∀ s t : ℝ, f ((s + t) / 2) ≤ (f s + f t) / 2 := fun s t => by
    let m := (s + t) / 2
    let δ := (t - s) / 2
    let C := compoundMat h (M_t m)
    let R := compoundMat h (expHerm B hB (-δ))
    let S := compoundMat h (expHerm A hA δ)
    have hRh : Rᴴ = R := by dsimp only [R]; rw [compoundMat_conjTranspose]; exact congrArg (compoundMat h) (expHerm_herm B hB (-δ)).eq
    have hSh : Sᴴ = S := by dsimp only [S]; rw [compoundMat_conjTranspose]; exact congrArg (compoundMat h) (expHerm_herm A hA δ).eq
    obtain ⟨hRu, hRinv⟩ := compoundMat_isUnit (h := h) (expHerm_isUnit B hB (-δ))
    obtain ⟨hSu, hSinv⟩ := compoundMat_isUnit (h := h) (expHerm_isUnit A hA δ)
    have h1 : R * C * S = compoundMat h (M_t t) := by
      dsimp only [R, C, S, M_t]
      rw [← compoundMat_mul, ← compoundMat_mul]; refine congrArg (compoundMat h) ?_
      calc expHerm B hB (-δ) * (expHerm B hB (-m) * M * expHerm A hA m) * expHerm A hA δ
          = (expHerm B hB (-δ) * expHerm B hB (-m)) * M * (expHerm A hA m * expHerm A hA δ) := by simp only [Matrix.mul_assoc]
        _ = expHerm B hB (-t) * M * expHerm A hA t := by
            rw [← expHerm_add, ← expHerm_add, show -δ + -m = -t by dsimp only [m, δ]; ring,
              show m + δ = t by dsimp only [m, δ]; ring]
    have h2 : R⁻¹ * C * S⁻¹ = compoundMat h (M_t s) := by
      dsimp only [R, C, S, M_t]
      rw [hRinv, hSinv, expHerm_inv, expHerm_inv, neg_neg, ← compoundMat_mul, ← compoundMat_mul]
      refine congrArg (compoundMat h) ?_
      calc expHerm B hB δ * (expHerm B hB (-m) * M * expHerm A hA m) * expHerm A hA (-δ)
          = (expHerm B hB δ * expHerm B hB (-m)) * M * (expHerm A hA m * expHerm A hA (-δ)) := by simp only [Matrix.mul_assoc]
        _ = expHerm B hB (-s) * M * expHerm A hA s := by
            rw [← expHerm_add, ← expHerm_add, show δ + -m = -s by dsimp only [m, δ]; ring,
              show m + -δ = s by dsimp only [m, δ]; ring]
    have hsq := opNormSq_sq_le_mul C R S hRh hSh hRu hSu
    rw [h1, h2] at hsq
    have hlog := Real.log_le_log (sq_pos_of_pos (hop_pos m)) hsq
    rw [Real.log_pow, Real.log_mul (hop_pos t).ne' (hop_pos s).ne'] at hlog
    push_cast at hlog
    dsimp only [f, C, m] at hlog ⊢; linarith only [hlog]
  -- Iterated midpoint inequality: `(f (T / 2^n) - f 0) / (T / 2^n) ≤ (f T - f 0) / T`!
  have hdyad : ∀ n : ℕ, (f (T / (2 : ℝ) ^ n) - f 0) / (T / (2 : ℝ) ^ n) ≤ (f T - f 0) / T :=
    dyadic_secant_le hmid hT
  -- Smooth top-minor lower envelope `g(t) := (1/2) * log (Complex.normSq (φ t).det)`!
  let I0 : Fin h ↪o Fin D := finCastLEOrderEmb hhD
  have hσ_I0 : ∀ r : Fin h, 0 < singVal M (I0 r) := hσ_pos
  let ψ : ℝ → Matrix (Fin h) (Fin h) ℂ := fun t =>
    Matrix.diagonal (fun r : Fin h => ((singVal M (I0 r))⁻¹ : ℂ)) *
      (Uᴴ * M_t t * V).submatrix I0 I0
  let g : ℝ → ℝ := fun t =>
    (∑ r : Fin h, Real.log (singVal M (I0 r))) + (1 / 2 : ℝ) * Real.log (Complex.normSq (ψ t).det)
  have hf0 : f 0 = ∑ r : Fin h, Real.log (singVal M (I0 r)) := by
    dsimp only [f, M_t]
    rw [neg_zero, expHerm_zero, expHerm_zero, Matrix.one_mul, Matrix.mul_one,
      opNormSq_compoundMat_eq_prod_singValSq hhD,
      Real.log_prod fun r _ => by rw [← singVal_sq]; exact (sq_pos_of_pos (hσ_pos r)).ne']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← singVal_sq, Real.log_pow]; push_cast
    change (1 / 2 : ℝ) * (2 * Real.log (singVal M (I0 r))) = Real.log (singVal M (I0 r)); ring
  have hψ0 : ψ 0 = 1 := by
    have hUMV : Uᴴ * M * V = Matrix.diagonal (fun r => (singVal M r : ℂ)) := by
      calc Uᴴ * M * V
          = Uᴴ * (U * Matrix.diagonal (fun r => (singVal M r : ℂ)) * Vᴴ) * V := by conv_lhs => rw [hSVD]
        _ = (Uᴴ * U) * Matrix.diagonal (fun r => (singVal M r : ℂ)) * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun r => (singVal M r : ℂ)) := by rw [hUl, hVl, Matrix.one_mul, Matrix.mul_one]
    ext a b; dsimp only [ψ, M_t]
    rw [neg_zero, expHerm_zero, expHerm_zero, Matrix.one_mul, Matrix.mul_one,
      hUMV, Matrix.diagonal_mul, Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl, if_pos rfl]
      have hne : (singVal M (I0 a) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ_I0 a).ne'
      field_simp [hne]
    · have hne : I0 a ≠ I0 b := fun h => hab (I0.injective h)
      simp [hab, hne]
  have hg0 : g 0 = f 0 := by
    dsimp only [g]; rw [hψ0, Matrix.det_one, Complex.normSq_one, Real.log_one, mul_zero, add_zero, hf0]
  have hg_le_f : ∀ t : ℝ, (ψ t).det ≠ 0 → g t ≤ f t := fun t hdet_ne => by
    have hdet_eq : (∏ r : Fin h, (singVal M (I0 r) : ℂ)) * (ψ t).det =
        ((Uᴴ * M_t t * V).submatrix I0 I0).det := by
      dsimp only [ψ]; rw [Matrix.det_mul, Matrix.det_diagonal, ← mul_assoc, ← Finset.prod_mul_distrib]
      have hp1 : ∏ r : Fin h, (singVal M (I0 r) : ℂ) * ((singVal M (I0 r))⁻¹ : ℂ) = 1 :=
        Finset.prod_eq_one fun r _ => by
          have hne : (singVal M (I0 r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ_I0 r).ne'
          exact mul_inv_cancel₀ hne
      rw [hp1, one_mul]
    have hnorm_le : ‖((Uᴴ * M_t t * V).submatrix I0 I0).det‖ ^ 2 ≤ opNormSq (compoundMat h (M_t t)) := by
      have h1 : ‖(compoundMat h (Uᴴ * M_t t * V)) I0 I0‖ ^ 2 ≤ opNormSq (compoundMat h (Uᴴ * M_t t * V)) :=
        norm_apply_sq_le_opNormSq _ I0 I0
      have hUc : (compoundMat h Uᴴ)ᴴ * compoundMat h Uᴴ = 1 := by
        rw [compoundMat_conjTranspose, Matrix.conjTranspose_conjTranspose, ← compoundMat_mul, hUr, compoundMat_one]
      have hVc1 : (compoundMat h V)ᴴ * compoundMat h V = 1 := by
        rw [compoundMat_conjTranspose, ← compoundMat_mul, hVl, compoundMat_one]
      have hVc2 : compoundMat h V * (compoundMat h V)ᴴ = 1 := by
        rw [compoundMat_conjTranspose, ← compoundMat_mul, hVr, compoundMat_one]
      have hop_eq : opNormSq (compoundMat h (Uᴴ * M_t t * V)) = opNormSq (compoundMat h (M_t t)) := by
        rw [compoundMat_mul, compoundMat_mul, opNormSq_unitary_mul_right hVc1 hVc2, opNormSq_unitary_mul_left hUc]
      rw [hop_eq] at h1
      exact h1
    have hnsq_pos : 0 < (∏ r : Fin h, (singVal M (I0 r)) ^ 2) * Complex.normSq (ψ t).det :=
      mul_pos (Finset.prod_pos fun r _ => sq_pos_of_pos (hσ_I0 r)) (Complex.normSq_pos.mpr hdet_ne)
    have hprod_eq : ‖((Uᴴ * M_t t * V).submatrix I0 I0).det‖ ^ 2 =
        (∏ r : Fin h, (singVal M (I0 r)) ^ 2) * Complex.normSq (ψ t).det := by
      rw [← hdet_eq, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow, Complex.sq_norm]
      congr 1; refine Finset.prod_congr rfl fun r _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (hσ_I0 r).le]
    rw [hprod_eq] at hnorm_le
    have hlog := Real.log_le_log hnsq_pos hnorm_le
    rw [Real.log_mul (Finset.prod_pos fun r _ => sq_pos_of_pos (hσ_I0 r)).ne' (Complex.normSq_pos.mpr hdet_ne).ne',
      Real.log_prod fun r _ => (sq_pos_of_pos (hσ_I0 r)).ne'] at hlog
    have hsum2 : (1 / 2 : ℝ) * ∑ r : Fin h, Real.log ((singVal M (I0 r)) ^ 2) =
        ∑ r : Fin h, Real.log (singVal M (I0 r)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by rw [Real.log_pow]; push_cast; ring
    dsimp only [g, f]; linarith only [hlog, hsum2]
  -- Compute `HasDerivAt g (∑ r, ((Vᴴ A V)_{rr} - (Uᴴ B U)_{rr}).re) 0`!
  let dM : Matrix (Fin D) (Fin D) ℂ := -B * M + M * A
  have hdM : ∀ p q : Fin D, HasDerivAt (fun t => M_t t p q) (dM p q) 0 := fun p q => by
    have hfun : (fun t => M_t t p q) = fun t => ∑ k : Fin D, ∑ l : Fin D,
        expHerm B hB ((-1 : ℝ) * t) p k * M k l * expHerm A hA ((1 : ℝ) * t) l q := by
      funext t; dsimp only [M_t]; simp only [Matrix.mul_apply, Finset.sum_mul, neg_one_mul, one_mul]
      exact Finset.sum_comm
    have hval : dM p q = ∑ k : Fin D, ∑ l : Fin D,
        (((-1 : ℝ) : ℂ) * B p k * M k l * (1 : Matrix (Fin D) (Fin D) ℂ) l q +
          (1 : Matrix (Fin D) (Fin D) ℂ) p k * M k l * (((1 : ℝ) : ℂ) * A l q)) := by
      dsimp only [dM]; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply,
        Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, one_mul, Finset.sum_add_distrib]
      congr 1
      · simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · rw [Finset.sum_comm]
        simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hfun, hval]
    refine HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => ?_
    have h1 := (hasDerivAt_expHerm_apply B hB (-1) p k).mul_const (M k l)
    have h2 := hasDerivAt_expHerm_apply A hA 1 l q
    have hprod := h1.fun_mul h2
    simpa [mul_zero, expHerm_zero] using hprod
  let dψ : Matrix (Fin h) (Fin h) ℂ :=
    Matrix.diagonal (fun r : Fin h => ((singVal M (I0 r))⁻¹ : ℂ)) * (Uᴴ * dM * V).submatrix I0 I0
  have hdψ : ∀ a b : Fin h, HasDerivAt (fun t => ψ t a b) (dψ a b) 0 := fun a b => by
    have hfun : (fun t => ψ t a b) = fun t => ((singVal M (I0 a))⁻¹ : ℂ) *
        ∑ p : Fin D, ∑ q : Fin D, Uᴴ (I0 a) p * M_t t p q * V q (I0 b) := by
      funext t; dsimp only [ψ]; rw [Matrix.diagonal_mul, Matrix.submatrix_apply]
      congr 1; simp only [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm
    have hval : dψ a b = ((singVal M (I0 a))⁻¹ : ℂ) *
        ∑ p : Fin D, ∑ q : Fin D, Uᴴ (I0 a) p * dM p q * V q (I0 b) := by
      dsimp only [dψ]; rw [Matrix.diagonal_mul, Matrix.submatrix_apply]
      congr 1; simp only [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm
    rw [hfun, hval]
    refine (HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ?_).const_mul _
    exact ((hdM p q).const_mul (Uᴴ (I0 a) p)).mul_const (V q (I0 b))
  have hdet_deriv : HasDerivAt (fun t => (ψ t).det) (∑ a : Fin h, dψ a a) 0 :=
    hasDerivAt_det_at_one ψ dψ hψ0 hdψ
  have hdψ_diag : ∀ a : Fin h, dψ a a = (Vᴴ * A * V) (I0 a) (I0 a) - (Uᴴ * B * U) (I0 a) (I0 a) := fun a => by
    dsimp only [dψ, dM]
    rw [Matrix.diagonal_mul, Matrix.submatrix_apply]
    have h1 : Uᴴ * (-B * M + M * A) * V =
        -(Uᴴ * B * U) * Matrix.diagonal (fun r => (singVal M r : ℂ)) +
          Matrix.diagonal (fun r => (singVal M r : ℂ)) * (Vᴴ * A * V) := by
      calc Uᴴ * (-B * M + M * A) * V
          = Uᴴ * (-B * (U * Matrix.diagonal (fun r => (singVal M r : ℂ)) * Vᴴ) +
              (U * Matrix.diagonal (fun r => (singVal M r : ℂ)) * Vᴴ) * A) * V := by conv_lhs => rw [hSVD]
        _ = -(Uᴴ * B * U) * Matrix.diagonal (fun r => (singVal M r : ℂ)) * (Vᴴ * V) +
              (Uᴴ * U) * Matrix.diagonal (fun r => (singVal M r : ℂ)) * (Vᴴ * A * V) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(Uᴴ * B * U) * Matrix.diagonal (fun r => (singVal M r : ℂ)) +
              Matrix.diagonal (fun r => (singVal M r : ℂ)) * (Vᴴ * A * V) := by
            rw [hUl, hVl, Matrix.one_mul, Matrix.mul_one]
    rw [h1, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
    have hne : (singVal M (I0 a) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ_I0 a).ne'
    field_simp [hne]; ring
  have hg_deriv : HasDerivAt g
      (∑ r : Fin h, ((Vᴴ * A * V) (I0 r) (I0 r) - (Uᴴ * B * U) (I0 r) (I0 r)).re) 0 := by
    let z : ℂ := ∑ a : Fin h, dψ a a
    have hre : HasDerivAt (fun t => ((ψ t).det).re) z.re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hdet_deriv
    have him : HasDerivAt (fun t => ((ψ t).det).im) z.im 0 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hdet_deriv
    have hnsq_fun : (fun t => Complex.normSq (ψ t).det) =
        fun t => ((ψ t).det).re * ((ψ t).det).re + ((ψ t).det).im * ((ψ t).det).im := by
      funext t; rw [Complex.normSq_apply]
    have hnsq_deriv : HasDerivAt (fun t => Complex.normSq (ψ t).det) (2 * z.re) 0 := by
      rw [hnsq_fun]
      have h1 := (hre.mul hre).add (him.mul him)
      convert h1 using 1; rw [hψ0, Matrix.det_one]; simp; ring
    have hlog_deriv : HasDerivAt (fun t => Real.log (Complex.normSq (ψ t).det)) (2 * z.re) 0 := by
      have h1 := hnsq_deriv.log (by rw [hψ0, Matrix.det_one, Complex.normSq_one]; exact one_ne_zero)
      simpa [hψ0, Matrix.det_one, Complex.normSq_one] using h1
    have hfull := (hlog_deriv.const_mul (1 / 2 : ℝ)).const_add (∑ r : Fin h, Real.log (singVal M (I0 r)))
    convert hfull using 1
    dsimp only [z]; rw [Complex.re_sum]
    have : (1 / 2 : ℝ) * (2 * ∑ a : Fin h, (dψ a a).re) = ∑ a : Fin h, (dψ a a).re := by ring
    rw [this]; exact Finset.sum_congr rfl fun a _ => by rw [hdψ_diag a]
  -- Pass to the limit along `t_n = T / 2^n → 0⁺`!
  have hcont_det : ContinuousAt (fun t => (ψ t).det) 0 := hdet_deriv.continuousAt
  have hev_ne : ∀ᶠ t in nhds (0 : ℝ), (ψ t).det ≠ 0 :=
    hcont_det.eventually_ne (by rw [hψ0, Matrix.det_one]; exact one_ne_zero)
  have ht_tend : Filter.Tendsto (fun n : ℕ => T / (2 : ℝ) ^ n) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n => by show 0 < T / (2 : ℝ) ^ n; positivity⟩
    have hpow : Filter.Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul := hpow.const_mul T
    simp only [mul_zero] at hmul
    convert hmul using 1; funext n; rw [one_div, inv_pow, div_eq_mul_inv]
  have hslope_tend := hg_deriv.tendsto_slope_zero_right.comp ht_tend
  have hslope_eq : ((fun t : ℝ => t⁻¹ • (g (0 + t) - g 0)) ∘ fun n : ℕ => T / (2 : ℝ) ^ n) =
      fun n : ℕ => (g (T / (2 : ℝ) ^ n) - g 0) / (T / (2 : ℝ) ^ n) := by
    funext n; simp [Function.comp_def, smul_eq_mul, div_eq_inv_mul]
  rw [hslope_eq] at hslope_tend
  have hev_le : ∀ᶠ n : ℕ in Filter.atTop,
      (g (T / (2 : ℝ) ^ n) - g 0) / (T / (2 : ℝ) ^ n) ≤ (f T - f 0) / T := by
    have hev_det : ∀ᶠ n : ℕ in Filter.atTop, (ψ (T / (2 : ℝ) ^ n)).det ≠ 0 :=
      (tendsto_nhdsWithin_iff.mp ht_tend).1.eventually hev_ne
    refine hev_det.mono fun n hn => ?_
    have hle1 : (g (T / (2 : ℝ) ^ n) - g 0) / (T / (2 : ℝ) ^ n) ≤
        (f (T / (2 : ℝ) ^ n) - f 0) / (T / (2 : ℝ) ^ n) := by
      rw [hg0]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (hg_le_f _ hn) _) (by positivity)
    exact hle1.trans (hdyad n)
  have hlim := le_of_tendsto hslope_tend hev_le
  rw [hf0] at hlim
  dsimp only [f, M_t, I0, finCastLEOrderEmb] at hlim
  exact hlim

end CompoundConvexity

/-! ### Section 3: Log-Tikhonov Regularized Nuclear Minimizer & First-Order Variations -/

section LogTikhonov

/-- Globally continuous log-Tikhonov regularized nuclear objective using `adjugate`
(equal to `frobNormSq H⁻¹` whenever `‖H.det‖ = 1`!). -/
noncomputable def regObj {D : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) ℂ) (η : ℝ)
    (H G : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  (∑ i : ι, nucNorm (H * M i * G)) +
    η * Real.log (1 + frobNormSq H + frobNormSq H.adjugate) +
    η * Real.log (1 + frobNormSq G + frobNormSq G.adjugate)

lemma frobNormSq_adjugate_eq_inv {D : ℕ} {H : Matrix (Fin D) (Fin D) ℂ} (hdet : ‖H.det‖ = 1) :
    frobNormSq H.adjugate = frobNormSq H⁻¹ := by
  have hHu : IsUnit H.det := isUnit_iff_ne_zero.mpr (by intro h0; rw [h0, norm_zero] at hdet; norm_num at hdet)
  have hsc : (↑hHu.unit⁻¹ : ℂ) = (H.det)⁻¹ := by
    apply mul_left_cancel₀ hHu.ne_zero
    rw [mul_inv_cancel₀ hHu.ne_zero]
    have h1 : (hHu.unit : ℂ) * (↑hHu.unit⁻¹ : ℂ) = 1 := by exact_mod_cast hHu.unit.mul_inv
    rwa [IsUnit.unit_spec] at h1
  have hinv : H⁻¹ = (H.det)⁻¹ • H.adjugate := by
    rw [Matrix.nonsing_inv_apply H hHu, hsc]
  rw [hinv]; unfold frobNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hdet, inv_one, one_mul]

private lemma continuous_finset_sum' {X α R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [AddCommMonoid R] [ContinuousAdd R] (s : Finset α) (f : α → X → R)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x => ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x :=
      funext fun x => Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_prod' {X α R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [CommMonoid R] [ContinuousMul R] (s : Finset α) (f : α → X → R)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun x => ∏ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∏ b ∈ insert a s, f b x) = fun x => f a x * ∏ b ∈ s, f b x :=
      funext fun x => Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_matrix_det {D : ℕ} : Continuous (fun A : Matrix (Fin D) (Fin D) ℂ => A.det) := by
  classical
  have hfun : (fun A : Matrix (Fin D) (Fin D) ℂ => A.det) =
      fun A => ∑ σ : Equiv.Perm (Fin D), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin D, A (σ i) i := by
    funext A; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by rw [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  refine continuous_finset_sum' _ _ fun σ _ => continuous_const.mul (continuous_finset_prod' _ _ fun i _ => ?_)
  exact (continuous_apply i).comp (continuous_apply (σ i))

lemma continuous_frobNormSq {D : ℕ} : Continuous (fun A : Matrix (Fin D) (Fin D) ℂ => frobNormSq A) := by
  unfold frobNormSq
  refine continuous_finset_sum' _ _ fun i _ => continuous_finset_sum' _ _ fun j _ => ?_
  exact ((continuous_apply j).comp (continuous_apply i)).norm.pow 2

lemma continuous_adjugate_mat {D : ℕ} : Continuous (fun A : Matrix (Fin D) (Fin D) ℂ => A.adjugate) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hfun : (fun A : Matrix (Fin D) (Fin D) ℂ => A.adjugate i j) =
      fun A => (A.updateRow j (Pi.single i 1)).det := by
    funext A; exact Matrix.adjugate_apply A i j
  rw [hfun]
  refine continuous_matrix_det.comp ?_
  refine continuous_pi fun r => continuous_pi fun c => ?_
  by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]; exact continuous_const
  · simp only [Matrix.updateRow_ne hr]; exact (continuous_apply c).comp (continuous_apply r)

lemma continuous_regObj {D : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) ℂ) (η : ℝ) :
    Continuous (fun p : Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ => regObj M η p.1 p.2) := by
  have hmat_entry : ∀ i j : Fin D, Continuous (fun A : Matrix (Fin D) (Fin D) ℂ => A i j) :=
    fun i j => (continuous_apply j).comp (continuous_apply i)
  have hmat_mul : Continuous (fun q : Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ => q.1 * q.2) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.mul_apply]
    refine continuous_finset_sum' _ _ fun k _ => ?_
    exact ((hmat_entry i k).comp continuous_fst).mul ((hmat_entry k j).comp continuous_snd)
  have h1 : Continuous (fun p : Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ => ∑ i : ι, nucNorm (p.1 * M i * p.2)) := by
    refine continuous_finset_sum' _ _ fun i _ => continuous_nucNorm.comp ?_
    have hL : Continuous (fun p : Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ => p.1 * M i) :=
      hmat_mul.comp (continuous_fst.prodMk continuous_const)
    exact hmat_mul.comp (hL.prodMk continuous_snd)
  have hreg : Continuous (fun A : Matrix (Fin D) (Fin D) ℂ => η * Real.log (1 + frobNormSq A + frobNormSq A.adjugate)) :=
    continuous_const.mul ((continuous_const.add continuous_frobNormSq |>.add (continuous_frobNormSq.comp continuous_adjugate_mat)).log
      fun A => by change 1 + frobNormSq A + frobNormSq A.adjugate ≠ 0; linarith [frobNormSq_nonneg A, frobNormSq_nonneg A.adjugate])
  exact (h1.add (hreg.comp continuous_fst)).add (hreg.comp continuous_snd)

/-- Existence of a global minimizer `(H, G)` of `regObj M η` on `{‖H.det‖ = 1} × {‖G.det‖ = 1}`. -/
theorem exists_reg_minimizer {D : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) ℂ) {η : ℝ} (hη : 0 < η) :
    ∃ H G : Matrix (Fin D) (Fin D) ℂ, ‖H.det‖ = 1 ∧ ‖G.det‖ = 1 ∧
      ∀ H' G' : Matrix (Fin D) (Fin D) ℂ, ‖H'.det‖ = 1 → ‖G'.det‖ = 1 →
        regObj M η H G ≤ regObj M η H' G' := by
  let C0 : ℝ := regObj M η 1 1
  let R : ℝ := Real.sqrt (Real.exp (C0 / η))
  let S : Set (Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ) :=
    {p | ‖p.1.det‖ = 1 ∧ ‖p.2.det‖ = 1 ∧ regObj M η p.1 p.2 ≤ C0}
  have h11_mem : ((1 : Matrix (Fin D) (Fin D) ℂ), (1 : Matrix (Fin D) (Fin D) ℂ)) ∈ S :=
    ⟨by simp, by simp, le_rfl⟩
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {p : Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ | ‖p.1.det‖ = 1} :=
      isClosed_eq (continuous_matrix_det.comp continuous_fst).norm continuous_const
    have h2 : IsClosed {p : Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ | ‖p.2.det‖ = 1} :=
      isClosed_eq (continuous_matrix_det.comp continuous_snd).norm continuous_const
    have h3 : IsClosed {p : Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ | regObj M η p.1 p.2 ≤ C0} :=
      isClosed_le (continuous_regObj M η) continuous_const
    exact h1.inter (h2.inter h3)
  let box : Set (Matrix (Fin D) (Fin D) ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) R
  have hbox_cpt : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 R
  have hS_sub : S ⊆ box ×ˢ box := by
    rintro ⟨H, G⟩ ⟨_, _, hle⟩
    have hbound : ∀ A : Matrix (Fin D) (Fin D) ℂ,
        η * Real.log (1 + frobNormSq A + frobNormSq A.adjugate) ≤ C0 → A ∈ box := fun A hA => by
      have hlog : Real.log (1 + frobNormSq A + frobNormSq A.adjugate) ≤ C0 / η :=
        (le_div_iff₀' hη).mpr hA
      have hexp : 1 + frobNormSq A + frobNormSq A.adjugate ≤ Real.exp (C0 / η) := by
        calc 1 + frobNormSq A + frobNormSq A.adjugate
            = Real.exp (Real.log (1 + frobNormSq A + frobNormSq A.adjugate)) :=
              (Real.exp_log (by linarith [frobNormSq_nonneg A, frobNormSq_nonneg A.adjugate])).symm
          _ ≤ Real.exp (C0 / η) := Real.exp_le_exp.mpr hlog
      intro i _ j _
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖A i j‖ ^ 2 ≤ Real.exp (C0 / η) := by
        have h1 : ‖A i j‖ ^ 2 ≤ frobNormSq A := by
          unfold frobNormSq
          have hrow : ‖A i j‖ ^ 2 ≤ ∑ l : Fin D, ‖A i l‖ ^ 2 :=
            Finset.single_le_sum (f := fun l : Fin D => ‖A i l‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
          have htot : ∑ l : Fin D, ‖A i l‖ ^ 2 ≤ ∑ k : Fin D, ∑ l : Fin D, ‖A k l‖ ^ 2 :=
            Finset.single_le_sum (f := fun k : Fin D => ∑ l : Fin D, ‖A k l‖ ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
          exact hrow.trans htot
        linarith [frobNormSq_nonneg A.adjugate]
      exact (Real.le_sqrt_of_sq_le hsq)
    have hnn_nuc : 0 ≤ ∑ i : ι, nucNorm (H * M i * G) := Finset.sum_nonneg fun _ _ => nucNorm_nonneg _
    have hnn_H : 0 ≤ η * Real.log (1 + frobNormSq H + frobNormSq H.adjugate) :=
      mul_nonneg hη.le (Real.log_nonneg (by linarith [frobNormSq_nonneg H, frobNormSq_nonneg H.adjugate]))
    have hnn_G : 0 ≤ η * Real.log (1 + frobNormSq G + frobNormSq G.adjugate) :=
      mul_nonneg hη.le (Real.log_nonneg (by linarith [frobNormSq_nonneg G, frobNormSq_nonneg G.adjugate]))
    dsimp only [regObj] at hle
    exact ⟨hbound H (by linarith), hbound G (by linarith)⟩
  have hS_cpt : IsCompact S := (hbox_cpt.prod hbox_cpt).of_isClosed_subset hS_closed hS_sub
  obtain ⟨⟨H, G⟩, ⟨hH, hG, hle0⟩, hmin⟩ :=
    hS_cpt.exists_isMinOn ⟨(1, 1), h11_mem⟩ (continuous_regObj M η).continuousOn
  refine ⟨H, G, hH, hG, fun H' G' hH' hG' => ?_⟩
  by_cases hc : regObj M η H' G' ≤ C0
  · exact isMinOn_iff.mp hmin (H', G') ⟨hH', hG', hc⟩
  · push Not at hc; exact hle0.trans hc.le

/-- Smooth Cauchy–Schwarz upper envelope for `nucNorm (exp(t X) * B * exp(t Y))` touching at `t = 0`. -/
lemma nucNorm_expHerm_upper_env {D : ℕ} {B U V X Y : Matrix (Fin D) (Fin D) ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (hSVD : B = U * Matrix.diagonal (fun r => (singVal B r : ℂ)) * Vᴴ)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (t : ℝ) :
    let P_L : Matrix (Fin D) (Fin D) ℂ := U * Matrix.diagonal (fun r => (singVal B r : ℂ)) * Uᴴ
    let P_R : Matrix (Fin D) (Fin D) ℂ := V * Matrix.diagonal (fun r => (singVal B r : ℂ)) * Vᴴ
    nucNorm (expHerm X hX t * B * expHerm Y hY t) ≤
      (1 / 2 : ℝ) * (expHerm X hX (2 * t) * P_L).trace.re +
      (1 / 2 : ℝ) * (expHerm Y hY (2 * t) * P_R).trace.re := by
  intro P_L P_R
  let Ds : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal (fun r => (Real.sqrt (singVal B r) : ℂ))
  have hDs_sq : Ds * Ds = Matrix.diagonal (fun r => (singVal B r : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext r
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (singVal_nonneg B r)]
  have hDs_H : Dsᴴ = Ds := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Ds, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Complex.star_def, Complex.conj_ofReal]
    · simp [Ds, Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
  let A_f : Matrix (Fin D) (Fin D) ℂ := expHerm X hX t * U * Ds
  let B_f : Matrix (Fin D) (Fin D) ℂ := Ds * Vᴴ * expHerm Y hY t
  have hfac : expHerm X hX t * B * expHerm Y hY t = A_f * B_f := by
    dsimp only [A_f, B_f]; rw [hSVD]
    calc expHerm X hX t * (U * Matrix.diagonal (fun r => (singVal B r : ℂ)) * Vᴴ) * expHerm Y hY t
        = expHerm X hX t * U * (Ds * Ds) * Vᴴ * expHerm Y hY t := by rw [hDs_sq]; simp only [Matrix.mul_assoc]
      _ = (expHerm X hX t * U * Ds) * (Ds * Vᴴ * expHerm Y hY t) := by simp only [Matrix.mul_assoc]
  have hcs := nucNorm_mul_le_frob A_f B_f
  have hamgm : Real.sqrt (frobNormSq A_f) * Real.sqrt (frobNormSq B_f) ≤
      (1 / 2 : ℝ) * frobNormSq A_f + (1 / 2 : ℝ) * frobNormSq B_f := by
    have hsq : 0 ≤ (Real.sqrt (frobNormSq A_f) - Real.sqrt (frobNormSq B_f)) ^ 2 := sq_nonneg _
    have ha := Real.sq_sqrt (frobNormSq_nonneg A_f)
    have hb := Real.sq_sqrt (frobNormSq_nonneg B_f)
    nlinarith
  have htrA : frobNormSq A_f = (expHerm X hX (2 * t) * P_L).trace.re := by
    rw [frobNormSq_eq_trace_mul_conjTranspose_re]
    refine congrArg Complex.re ?_
    dsimp only [A_f, P_L]
    have h2t : expHerm X hX t * expHerm X hX t = expHerm X hX (2 * t) := by
      rw [← expHerm_add]; congr 1; ring
    calc (expHerm X hX t * U * Ds * (expHerm X hX t * U * Ds)ᴴ).trace
        = (expHerm X hX t * U * (Ds * Ds) * Uᴴ * expHerm X hX t).trace := by
          simp only [Matrix.conjTranspose_mul, hDs_H, (expHerm_herm X hX t).eq, Matrix.mul_assoc]
      _ = (expHerm X hX t * P_L * expHerm X hX t).trace := by rw [hDs_sq]; simp only [P_L, Matrix.mul_assoc]
      _ = ((expHerm X hX t * expHerm X hX t) * P_L).trace := by
          rw [Matrix.trace_mul_comm (expHerm X hX t * P_L), Matrix.mul_assoc]
      _ = (expHerm X hX (2 * t) * P_L).trace := by rw [h2t]
  have htrB : frobNormSq B_f = (expHerm Y hY (2 * t) * P_R).trace.re := by
    rw [frobNormSq_eq_trace_re]
    refine congrArg Complex.re ?_
    dsimp only [B_f, P_R]
    have h2t : expHerm Y hY t * expHerm Y hY t = expHerm Y hY (2 * t) := by
      rw [← expHerm_add]; congr 1; ring
    calc ((Ds * Vᴴ * expHerm Y hY t)ᴴ * (Ds * Vᴴ * expHerm Y hY t)).trace
        = (expHerm Y hY t * V * (Ds * Ds) * Vᴴ * expHerm Y hY t).trace := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDs_H,
            (expHerm_herm Y hY t).eq, Matrix.mul_assoc]
      _ = (expHerm Y hY t * P_R * expHerm Y hY t).trace := by rw [hDs_sq]; simp only [P_R, Matrix.mul_assoc]
      _ = ((expHerm Y hY t * expHerm Y hY t) * P_R).trace := by
          rw [Matrix.trace_mul_comm (expHerm Y hY t * P_R), Matrix.mul_assoc]
      _ = (expHerm Y hY (2 * t) * P_R).trace := by rw [h2t]
  rw [hfac, ← htrA, ← htrB]
  exact hcs.trans hamgm

/-- **Variation 1 (Polar Frobenius Bridge, zero `η`-error)**:
At any minimizer `(H, G)` of `regObj M η`, with polar decompositions `H = exp(-X) U_1`, `G = U_2 exp(-Y)`,
and SVDs `H * M i * G = U_i * diag(p_i) * V_iᴴ`, we have
`0 ≤ ∑_i ∑_r p_{i,r} ((U_iᴴ X U_i)_{rr} + (V_iᴴ Y V_i)_{rr}).re`. -/
lemma reg_minimizer_polar_var {D : ℕ} {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) ℂ} {η : ℝ} (hη : 0 < η)
    {H G : Matrix (Fin D) (Fin D) ℂ} (hH : ‖H.det‖ = 1) (hG : ‖G.det‖ = 1)
    (hmin : ∀ H' G', ‖H'.det‖ = 1 → ‖G'.det‖ = 1 → regObj M η H G ≤ regObj M η H' G')
    {X Y : Matrix (Fin D) (Fin D) ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hXtr : X.trace.re = 0) (hYtr : Y.trace.re = 0)
    (dX dY : Fin D → ℝ)
    (hfrobX : ∀ t : ℝ, frobNormSq (expHerm X hX t * H) + frobNormSq (expHerm X hX t * H)⁻¹ =
      ∑ k : Fin D, (Real.exp (2 * (t - 1) * dX k) + Real.exp (-2 * (t - 1) * dX k)))
    (hfrobY : ∀ t : ℝ, frobNormSq (G * expHerm Y hY t) + frobNormSq (G * expHerm Y hY t)⁻¹ =
      ∑ k : Fin D, (Real.exp (2 * (t - 1) * dY k) + Real.exp (-2 * (t - 1) * dY k)))
    (Ui Vi : ι → Matrix (Fin D) (Fin D) ℂ)
    (hUil : ∀ i, (Ui i)ᴴ * Ui i = 1) (hUir : ∀ i, Ui i * (Ui i)ᴴ = 1)
    (hVil : ∀ i, (Vi i)ᴴ * Vi i = 1) (hVir : ∀ i, Vi i * (Vi i)ᴴ = 1)
    (hSVD : ∀ i, H * M i * G = Ui i * Matrix.diagonal (fun r => (singVal (H * M i * G) r : ℂ)) * (Vi i)ᴴ) :
    0 ≤ ∑ i : ι, ∑ r : Fin D, singVal (H * M i * G) r *
      (((Ui i)ᴴ * X * Ui i) r r + ((Vi i)ᴴ * Y * Vi i) r r).re := by
  let P_L : ι → Matrix (Fin D) (Fin D) ℂ := fun i =>
    Ui i * Matrix.diagonal (fun r => (singVal (H * M i * G) r : ℂ)) * (Ui i)ᴴ
  let P_R : ι → Matrix (Fin D) (Fin D) ℂ := fun i =>
    Vi i * Matrix.diagonal (fun r => (singVal (H * M i * G) r : ℂ)) * (Vi i)ᴴ
  let regX : ℝ → ℝ := fun t => ∑ k : Fin D, (Real.exp (2 * (t - 1) * dX k) + Real.exp (-2 * (t - 1) * dX k))
  let regY : ℝ → ℝ := fun t => ∑ k : Fin D, (Real.exp (2 * (t - 1) * dY k) + Real.exp (-2 * (t - 1) * dY k))
  let Ψ_env : ℝ → ℝ := fun t =>
    (∑ i : ι, ((1 / 2 : ℝ) * (expHerm X hX (2 * t) * P_L i).trace.re +
      (1 / 2 : ℝ) * (expHerm Y hY (2 * t) * P_R i).trace.re)) +
    η * Real.log (1 + regX t) + η * Real.log (1 + regY t)
  have hdet_t : ∀ t : ℝ, ‖(expHerm X hX t * H).det‖ = 1 ∧ ‖(G * expHerm Y hY t).det‖ = 1 := fun t => by
    constructor
    · rw [Matrix.det_mul, norm_mul, expHerm_norm_det_eq_one_of_trace_zero hX hXtr t, hH, one_mul]
    · rw [Matrix.det_mul, norm_mul, hG, expHerm_norm_det_eq_one_of_trace_zero hY hYtr t, one_mul]
  have hΨ0 : Ψ_env 0 = regObj M η H G := by
    dsimp only [Ψ_env, regObj]
    have htr0 : ∀ i : ι, (1 / 2 : ℝ) * (expHerm X hX (2 * 0) * P_L i).trace.re +
        (1 / 2 : ℝ) * (expHerm Y hY (2 * 0) * P_R i).trace.re = nucNorm (H * M i * G) := fun i => by
      rw [mul_zero, expHerm_zero, expHerm_zero, Matrix.one_mul, Matrix.one_mul]
      have hL : (P_L i).trace.re = nucNorm (H * M i * G) := by
        dsimp only [P_L]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUil i, Matrix.one_mul,
          Matrix.trace_diagonal, Complex.re_sum]
        unfold nucNorm; exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
      have hR : (P_R i).trace.re = nucNorm (H * M i * G) := by
        dsimp only [P_R]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVil i, Matrix.one_mul,
          Matrix.trace_diagonal, Complex.re_sum]
        unfold nucNorm; exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
      rw [hL, hR]; ring
    have hX0 : 1 + regX 0 = 1 + frobNormSq H + frobNormSq H.adjugate := by
      have h := hfrobX 0; rw [expHerm_zero, Matrix.one_mul, ← frobNormSq_adjugate_eq_inv hH] at h
      dsimp only [regX]; linarith
    have hY0 : 1 + regY 0 = 1 + frobNormSq G + frobNormSq G.adjugate := by
      have h := hfrobY 0; rw [expHerm_zero, Matrix.mul_one, ← frobNormSq_adjugate_eq_inv hG] at h
      dsimp only [regY]; linarith
    simp_rw [htr0, hX0, hY0]
  have hmin_env : IsLocalMin Ψ_env 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    rw [hΨ0]
    have h1 := hmin (expHerm X hX t * H) (G * expHerm Y hY t) (hdet_t t).1 (hdet_t t).2
    refine h1.trans ?_
    dsimp only [regObj, Ψ_env]
    have hnuc_le : ∑ i : ι, nucNorm ((expHerm X hX t * H) * M i * (G * expHerm Y hY t)) ≤
        ∑ i : ι, ((1 / 2 : ℝ) * (expHerm X hX (2 * t) * P_L i).trace.re +
          (1 / 2 : ℝ) * (expHerm Y hY (2 * t) * P_R i).trace.re) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have heq : (expHerm X hX t * H) * M i * (G * expHerm Y hY t) =
          expHerm X hX t * (H * M i * G) * expHerm Y hY t := by simp only [Matrix.mul_assoc]
      rw [heq]
      exact nucNorm_expHerm_upper_env (hUil i) (hUir i) (hVil i) (hVir i) (hSVD i) hX hY t
    have hXt : 1 + frobNormSq (expHerm X hX t * H) + frobNormSq (expHerm X hX t * H).adjugate = 1 + regX t := by
      rw [frobNormSq_adjugate_eq_inv (hdet_t t).1]; dsimp only [regX]; linarith [hfrobX t]
    have hYt : 1 + frobNormSq (G * expHerm Y hY t) + frobNormSq (G * expHerm Y hY t).adjugate = 1 + regY t := by
      rw [frobNormSq_adjugate_eq_inv (hdet_t t).2]; dsimp only [regY]; linarith [hfrobY t]
    rw [hXt, hYt]; linarith
  -- Compute derivative of `Ψ_env` at `0`!
  obtain ⟨rX, hrX_np, hrX_d⟩ := hasDerivAt_polar_reg_nonpos dX
  obtain ⟨rY, hrY_np, hrY_d⟩ := hasDerivAt_polar_reg_nonpos dY
  have h1pX_pos : 0 < 1 + regX 0 := by
    change 0 < 1 + ∑ k : Fin D, (Real.exp (2 * (0 - 1) * dX k) + Real.exp (-2 * (0 - 1) * dX k))
    rw [← hfrobX 0]; linarith [frobNormSq_nonneg (expHerm X hX 0 * H), frobNormSq_nonneg (expHerm X hX 0 * H)⁻¹]
  have h1pY_pos : 0 < 1 + regY 0 := by
    change 0 < 1 + ∑ k : Fin D, (Real.exp (2 * (0 - 1) * dY k) + Real.exp (-2 * (0 - 1) * dY k))
    rw [← hfrobY 0]; linarith [frobNormSq_nonneg (G * expHerm Y hY 0), frobNormSq_nonneg (G * expHerm Y hY 0)⁻¹]
  have hlogX_d : HasDerivAt (fun t => η * Real.log (1 + regX t)) (η * (rX / (1 + regX 0))) 0 :=
    ((hrX_d.const_add 1).log h1pX_pos.ne').const_mul η
  have hlogY_d : HasDerivAt (fun t => η * Real.log (1 + regY t)) (η * (rY / (1 + regY 0))) 0 :=
    ((hrY_d.const_add 1).log h1pY_pos.ne').const_mul η
  have hnuc_d : HasDerivAt
      (fun t => ∑ i : ι, ((1 / 2 : ℝ) * (expHerm X hX (2 * t) * P_L i).trace.re +
        (1 / 2 : ℝ) * (expHerm Y hY (2 * t) * P_R i).trace.re))
      (∑ i : ι, ((X * P_L i).trace.re + (Y * P_R i).trace.re)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 := (hasDerivAt_trace_expHerm_mul_re X hX (P_L i) 2).const_mul (1 / 2 : ℝ)
    have h2 := (hasDerivAt_trace_expHerm_mul_re Y hY (P_R i) 2).const_mul (1 / 2 : ℝ)
    convert h1.add h2 using 1; ring
  have hΨ_d0 := hmin_env.hasDerivAt_eq_zero ((hnuc_d.add hlogX_d).add hlogY_d)
  have hXpen_np : η * (rX / (1 + regX 0)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη.le (div_nonpos_of_nonpos_of_nonneg hrX_np h1pX_pos.le)
  have hYpen_np : η * (rY / (1 + regY 0)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη.le (div_nonpos_of_nonpos_of_nonneg hrY_np h1pY_pos.le)
  have hsum_nn : 0 ≤ ∑ i : ι, ((X * P_L i).trace.re + (Y * P_R i).trace.re) := by linarith
  refine hsum_nn.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  have hL : (X * P_L i).trace.re = ∑ r : Fin D, singVal (H * M i * G) r * (((Ui i)ᴴ * X * Ui i) r r).re := by
    have h1 : (X * P_L i).trace = (((Ui i)ᴴ * X * Ui i) * Matrix.diagonal (fun r => (singVal (H * M i * G) r : ℂ))).trace := by
      dsimp only [P_L]; rw [← Matrix.mul_assoc X, Matrix.trace_mul_comm _ (Ui i)ᴴ]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
  have hR : (Y * P_R i).trace.re = ∑ r : Fin D, singVal (H * M i * G) r * (((Vi i)ᴴ * Y * Vi i) r r).re := by
    have h1 : (Y * P_R i).trace = (((Vi i)ᴴ * Y * Vi i) * Matrix.diagonal (fun r => (singVal (H * M i * G) r : ℂ))).trace := by
      dsimp only [P_R]; rw [← Matrix.mul_assoc Y, Matrix.trace_mul_comm _ (Vi i)ᴴ]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
  rw [hL, hR, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by rw [Complex.add_re]; ring

/-- **Variation 2 Left (`η`-Approximate Left Nuclear Balance)**:
For any traceless Hermitian `Z` with `∀ k, |λ_Z k| ≤ M_op`:
`|∑_i ∑_r p_{i,r} ((U_iᴴ * Z * U_i) r r).re| ≤ 2 * η * M_op`. -/
lemma reg_minimizer_balance_left {D : ℕ} {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) ℂ} {η : ℝ} (hη : 0 < η)
    {H G : Matrix (Fin D) (Fin D) ℂ} (hH : ‖H.det‖ = 1) (hG : ‖G.det‖ = 1)
    (hmin : ∀ H' G', ‖H'.det‖ = 1 → ‖G'.det‖ = 1 → regObj M η H G ≤ regObj M η H' G')
    {Z : Matrix (Fin D) (Fin D) ℂ} (hZ : Z.IsHermitian) (hZtr : Z.trace.re = 0)
    {M_op : ℝ} (hM_nn : 0 ≤ M_op) (hM_op : ∀ k : Fin D, |hZ.eigenvalues k| ≤ M_op)
    (Ui Vi : ι → Matrix (Fin D) (Fin D) ℂ)
    (hUil : ∀ i, (Ui i)ᴴ * Ui i = 1) (hUir : ∀ i, Ui i * (Ui i)ᴴ = 1)
    (hVil : ∀ i, (Vi i)ᴴ * Vi i = 1) (hVir : ∀ i, Vi i * (Vi i)ᴴ = 1)
    (hSVD : ∀ i, H * M i * G = Ui i * Matrix.diagonal (fun r => (singVal (H * M i * G) r : ℂ)) * (Vi i)ᴴ) :
    |∑ i : ι, ∑ r : Fin D, singVal (H * M i * G) r * (((Ui i)ᴴ * Z * Ui i) r r).re| ≤ 2 * η * M_op := by
  have hHu : IsUnit H.det := isUnit_iff_ne_zero.mpr (by intro h0; rw [h0, norm_zero] at hH; norm_num at hH)
  let P_L : ι → Matrix (Fin D) (Fin D) ℂ := fun i =>
    Ui i * Matrix.diagonal (fun r => (singVal (H * M i * G) r : ℂ)) * (Ui i)ᴴ
  let P_R : ι → Matrix (Fin D) (Fin D) ℂ := fun i =>
    Vi i * Matrix.diagonal (fun r => (singVal (H * M i * G) r : ℂ)) * (Vi i)ᴴ
  have h0Z : (0 : Matrix (Fin D) (Fin D) ℂ).IsHermitian := by simp [Matrix.IsHermitian]
  let a : ℝ → ℝ := fun t => (expHerm Z hZ (2 * t) * (H * Hᴴ)).trace.re
  let b : ℝ → ℝ := fun t => (expHerm Z hZ (-2 * t) * (H⁻¹ᴴ * H⁻¹)).trace.re
  let Ψ_env : ℝ → ℝ := fun t =>
    (∑ i : ι, ((1 / 2 : ℝ) * (expHerm Z hZ (2 * t) * P_L i).trace.re +
      (1 / 2 : ℝ) * (P_R i).trace.re)) +
    η * Real.log (1 + a t + b t) + η * Real.log (1 + frobNormSq G + frobNormSq G.adjugate)
  have hdet_t : ∀ t : ℝ, ‖(expHerm Z hZ t * H).det‖ = 1 := fun t => by
    rw [Matrix.det_mul, norm_mul, expHerm_norm_det_eq_one_of_trace_zero hZ hZtr t, hH, one_mul]
  have ha_eq : ∀ t : ℝ, a t = frobNormSq (expHerm Z hZ t * H) := fun t => by
    rw [frobNormSq_eq_trace_mul_conjTranspose_re]; dsimp only [a]; refine congrArg Complex.re ?_
    have h2t : expHerm Z hZ t * expHerm Z hZ t = expHerm Z hZ (2 * t) := by rw [← expHerm_add]; congr 1; ring
    calc (expHerm Z hZ (2 * t) * (H * Hᴴ)).trace
        = ((expHerm Z hZ t * expHerm Z hZ t) * (H * Hᴴ)).trace := by rw [h2t]
      _ = (expHerm Z hZ t * (H * Hᴴ) * expHerm Z hZ t).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm (expHerm Z hZ t), ← Matrix.mul_assoc]
      _ = (expHerm Z hZ t * H * (expHerm Z hZ t * H)ᴴ).trace := by
          simp only [Matrix.conjTranspose_mul, (expHerm_herm Z hZ t).eq, Matrix.mul_assoc]
  have hb_eq : ∀ t : ℝ, b t = frobNormSq (expHerm Z hZ t * H)⁻¹ := fun t => by
    rw [frobNormSq_eq_trace_re]; dsimp only [b]; refine congrArg Complex.re ?_
    have hinv_t : (expHerm Z hZ t * H)⁻¹ = H⁻¹ * expHerm Z hZ (-t) := by
      have hu : IsUnit (expHerm Z hZ t * H).det := by rw [Matrix.det_mul]; exact (expHerm_isUnit Z hZ t).mul hHu
      have hmul : (expHerm Z hZ t * H) * (H⁻¹ * expHerm Z hZ (-t)) = 1 := by
        calc (expHerm Z hZ t * H) * (H⁻¹ * expHerm Z hZ (-t))
            = expHerm Z hZ t * (H * H⁻¹) * expHerm Z hZ (-t) := by simp only [Matrix.mul_assoc]
          _ = expHerm Z hZ t * expHerm Z hZ (-t) := by rw [Matrix.mul_nonsing_inv H hHu, Matrix.mul_one]
          _ = 1 := by rw [← expHerm_add, add_neg_cancel, expHerm_zero]
      calc (expHerm Z hZ t * H)⁻¹ = (expHerm Z hZ t * H)⁻¹ * ((expHerm Z hZ t * H) * (H⁻¹ * expHerm Z hZ (-t))) := by rw [hmul, Matrix.mul_one]
        _ = H⁻¹ * expHerm Z hZ (-t) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    have hm2t : expHerm Z hZ (-t) * expHerm Z hZ (-t) = expHerm Z hZ (-2 * t) := by rw [← expHerm_add]; congr 1; ring
    rw [hinv_t]
    calc (expHerm Z hZ (-2 * t) * (H⁻¹ᴴ * H⁻¹)).trace
        = ((expHerm Z hZ (-t) * expHerm Z hZ (-t)) * (H⁻¹ᴴ * H⁻¹)).trace := by rw [hm2t]
      _ = (expHerm Z hZ (-t) * (H⁻¹ᴴ * H⁻¹) * expHerm Z hZ (-t)).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm (expHerm Z hZ (-t)), ← Matrix.mul_assoc]
      _ = ((H⁻¹ * expHerm Z hZ (-t))ᴴ * (H⁻¹ * expHerm Z hZ (-t))).trace := by
          simp only [Matrix.conjTranspose_mul, (expHerm_herm Z hZ (-t)).eq, Matrix.mul_assoc]
  have hΨ0 : Ψ_env 0 = regObj M η H G := by
    dsimp only [Ψ_env, regObj]
    have htr0 : ∀ i : ι, (1 / 2 : ℝ) * (expHerm Z hZ (2 * 0) * P_L i).trace.re +
        (1 / 2 : ℝ) * (P_R i).trace.re = nucNorm (H * M i * G) := fun i => by
      rw [mul_zero, expHerm_zero, Matrix.one_mul]
      have hL : (P_L i).trace.re = nucNorm (H * M i * G) := by
        dsimp only [P_L]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUil i, Matrix.one_mul,
          Matrix.trace_diagonal, Complex.re_sum]; unfold nucNorm; exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
      have hR : (P_R i).trace.re = nucNorm (H * M i * G) := by
        dsimp only [P_R]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVil i, Matrix.one_mul,
          Matrix.trace_diagonal, Complex.re_sum]; unfold nucNorm; exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
      rw [hL, hR]; ring
    have ha0 : a 0 = frobNormSq H := by rw [ha_eq 0, expHerm_zero, Matrix.one_mul]
    have hb0 : b 0 = frobNormSq H.adjugate := by rw [hb_eq 0, expHerm_zero, Matrix.one_mul, frobNormSq_adjugate_eq_inv hH]
    simp_rw [htr0, ha0, hb0]
  have hmin_env : IsLocalMin Ψ_env 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    rw [hΨ0]
    have h1 := hmin (expHerm Z hZ t * H) G (hdet_t t) hG
    refine h1.trans ?_
    dsimp only [regObj, Ψ_env]
    have hnuc_le : ∑ i : ι, nucNorm ((expHerm Z hZ t * H) * M i * G) ≤
        ∑ i : ι, ((1 / 2 : ℝ) * (expHerm Z hZ (2 * t) * P_L i).trace.re + (1 / 2 : ℝ) * (P_R i).trace.re) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have heq : (expHerm Z hZ t * H) * M i * G = expHerm Z hZ t * (H * M i * G) * expHerm 0 h0Z t := by
        have h0e : expHerm (0 : Matrix (Fin D) (Fin D) ℂ) h0Z t = 1 := by
          have h := expHerm_eq_of_unitary_diag (W := 1) h0Z (fun _ => 0) (by simp) (by simp) (by simp) t
          simpa using h
        rw [h0e, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have h0e2 : expHerm (0 : Matrix (Fin D) (Fin D) ℂ) h0Z (2 * t) = 1 := by
        have h := expHerm_eq_of_unitary_diag (W := 1) h0Z (fun _ => 0) (by simp) (by simp) (by simp) (2 * t)
        simpa using h
      rw [heq]
      have hup := nucNorm_expHerm_upper_env (hUil i) (hUir i) (hVil i) (hVir i) (hSVD i) hZ h0Z t
      simpa only [h0e2, Matrix.one_mul] using hup
    rw [← ha_eq t, frobNormSq_adjugate_eq_inv (hdet_t t), ← hb_eq t]
    linarith
  have ha_d := hasDerivAt_trace_expHerm_mul_re Z hZ (H * Hᴴ) 2
  have hb_d := hasDerivAt_trace_expHerm_mul_re Z hZ (H⁻¹ᴴ * H⁻¹) (-2)
  have hden_pos : 0 < 1 + a 0 + b 0 := by
    rw [ha_eq 0, hb_eq 0]; linarith [frobNormSq_nonneg (expHerm Z hZ 0 * H), frobNormSq_nonneg (expHerm Z hZ 0 * H)⁻¹]
  have hlog_d : HasDerivAt (fun t => η * Real.log (1 + a t + b t))
      (η * ((2 * (Z * (H * Hᴴ)).trace.re + -2 * (Z * (H⁻¹ᴴ * H⁻¹)).trace.re) / (1 + a 0 + b 0))) 0 :=
    (((ha_d.const_add 1).add hb_d).log hden_pos.ne').const_mul η
  have hnuc_d : HasDerivAt
      (fun t => ∑ i : ι, ((1 / 2 : ℝ) * (expHerm Z hZ (2 * t) * P_L i).trace.re + (1 / 2 : ℝ) * (P_R i).trace.re))
      (∑ i : ι, (Z * P_L i).trace.re) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 := ((hasDerivAt_trace_expHerm_mul_re Z hZ (P_L i) 2).const_mul (1 / 2 : ℝ)).add_const ((1 / 2 : ℝ) * (P_R i).trace.re)
    convert h1 using 1; ring
  have hΨ_d0 := hmin_env.hasDerivAt_eq_zero ((hnuc_d.add hlog_d).add_const _)
  have hsum_eq : ∑ i : ι, ∑ r : Fin D, singVal (H * M i * G) r * (((Ui i)ᴴ * Z * Ui i) r r).re =
      ∑ i : ι, (Z * P_L i).trace.re := Finset.sum_congr rfl fun i _ => by
    have h1 : (Z * P_L i).trace = (((Ui i)ᴴ * Z * Ui i) * Matrix.diagonal (fun r => (singVal (H * M i * G) r : ℂ))).trace := by
      dsimp only [P_L]; rw [← Matrix.mul_assoc Z, Matrix.trace_mul_comm _ (Ui i)ᴴ]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
  rw [hsum_eq]
  have hneg : ∑ i : ι, (Z * P_L i).trace.re =
      -(η * ((2 * (Z * (H * Hᴴ)).trace.re + -2 * (Z * (H⁻¹ᴴ * H⁻¹)).trace.re) / (1 + a 0 + b 0))) := by linarith
  rw [hneg, abs_neg, abs_mul, abs_of_pos hη, abs_div, abs_of_pos hden_pos]
  have hbd1 : |(Z * (H * Hᴴ)).trace.re| ≤ M_op * frobNormSq H := abs_trace_herm_mul_gram_le hZ hM_op H
  have hbd2 : |(Z * (H⁻¹ᴴ * H⁻¹)).trace.re| ≤ M_op * frobNormSq H⁻¹ := by
    have h := abs_trace_herm_mul_gram_le hZ hM_op H⁻¹ᴴ
    rwa [Matrix.conjTranspose_conjTranspose, frobNormSq_conjTranspose] at h
  have ha0 : a 0 = frobNormSq H := by rw [ha_eq 0, expHerm_zero, Matrix.one_mul]
  have hb0 : b 0 = frobNormSq H⁻¹ := by rw [hb_eq 0, expHerm_zero, Matrix.one_mul]
  have hnum : |2 * (Z * (H * Hᴴ)).trace.re + -2 * (Z * (H⁻¹ᴴ * H⁻¹)).trace.re| ≤
      2 * M_op * (1 + a 0 + b 0) := by
    have htri := abs_add_le (2 * (Z * (H * Hᴴ)).trace.re) (-2 * (Z * (H⁻¹ᴴ * H⁻¹)).trace.re)
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    rw [ha0, hb0]; nlinarith
  have hdiv : |2 * (Z * (H * Hᴴ)).trace.re + -2 * (Z * (H⁻¹ᴴ * H⁻¹)).trace.re| / (1 + a 0 + b 0) ≤ 2 * M_op :=
    (div_le_iff₀ hden_pos).mpr hnum
  have hmul := mul_le_mul_of_nonneg_left hdiv hη.le
  linarith

private lemma singValSq_conjTranspose {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) :
    singValSq Bᴴ = singValSq B := by
  obtain ⟨U, V, hUl, hUr, hVl, hVr, hSVD⟩ := exists_svd B
  have hSVD_H : Bᴴ = V * Matrix.diagonal (fun r => (singVal B r : ℂ)) * Uᴴ := by
    have h := congrArg Matrix.conjTranspose hSVD
    have hdH : (Matrix.diagonal (fun r => (singVal B r : ℂ)))ᴴ =
        Matrix.diagonal (fun r => (singVal B r : ℂ)) := by
      ext p q; by_cases hpq : p = q
      · subst hpq; rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Complex.star_def, Complex.conj_ofReal]
      · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hpq, Ne.symm hpq]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdH,
      ← Matrix.mul_assoc] at h
    exact h
  funext r
  conv_lhs => rw [hSVD_H, singValSq_unitary_mul_right (by rw [Matrix.conjTranspose_conjTranspose]; exact hUl),
    singValSq_unitary_mul_left hVl]
  conv_rhs => rw [hSVD, singValSq_unitary_mul_right (by rw [Matrix.conjTranspose_conjTranspose]; exact hVl),
    singValSq_unitary_mul_left hUl]

private lemma nucNorm_conjTranspose {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) :
    nucNorm Bᴴ = nucNorm B := by
  unfold nucNorm singVal; rw [singValSq_conjTranspose]

/-- **Variation 2 Right (`η`-Approximate Right Nuclear Balance)**:
For any traceless Hermitian `Z` with `∀ k, |λ_Z k| ≤ M_op`:
`|∑_i ∑_r p_{i,r} ((V_iᴴ * Z * V_i) r r).re| ≤ 2 * η * M_op`. -/
lemma reg_minimizer_balance_right {D : ℕ} {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) ℂ} {η : ℝ} (hη : 0 < η)
    {H G : Matrix (Fin D) (Fin D) ℂ} (hH : ‖H.det‖ = 1) (hG : ‖G.det‖ = 1)
    (hmin : ∀ H' G', ‖H'.det‖ = 1 → ‖G'.det‖ = 1 → regObj M η H G ≤ regObj M η H' G')
    {Z : Matrix (Fin D) (Fin D) ℂ} (hZ : Z.IsHermitian) (hZtr : Z.trace.re = 0)
    {M_op : ℝ} (hM_nn : 0 ≤ M_op) (hM_op : ∀ k : Fin D, |hZ.eigenvalues k| ≤ M_op)
    (Ui Vi : ι → Matrix (Fin D) (Fin D) ℂ)
    (hUil : ∀ i, (Ui i)ᴴ * Ui i = 1) (hUir : ∀ i, Ui i * (Ui i)ᴴ = 1)
    (hVil : ∀ i, (Vi i)ᴴ * Vi i = 1) (hVir : ∀ i, Vi i * (Vi i)ᴴ = 1)
    (hSVD : ∀ i, H * M i * G = Ui i * Matrix.diagonal (fun r => (singVal (H * M i * G) r : ℂ)) * (Vi i)ᴴ) :
    |∑ i : ι, ∑ r : Fin D, singVal (H * M i * G) r * (((Vi i)ᴴ * Z * Vi i) r r).re| ≤ 2 * η * M_op := by
  -- Apply `reg_minimizer_balance_left` to the adjoint tuple `Mᴴ` at `(Gᴴ, Hᴴ)`!
  have hreg_adj : ∀ A B : Matrix (Fin D) (Fin D) ℂ, regObj (fun i => (M i)ᴴ) η Bᴴ Aᴴ = regObj M η A B := fun A B => by
    unfold regObj
    have h1 : ∀ i : ι, nucNorm (Bᴴ * (M i)ᴴ * Aᴴ) = nucNorm (A * M i * B) := fun i => by
      have heq : Bᴴ * (M i)ᴴ * Aᴴ = (A * M i * B)ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [heq]; exact nucNorm_conjTranspose _
    have hadj : ∀ X : Matrix (Fin D) (Fin D) ℂ, frobNormSq (Xᴴ).adjugate = frobNormSq X.adjugate := fun X => by
      rw [← Matrix.adjugate_conjTranspose, frobNormSq_conjTranspose]
    simp_rw [h1, frobNormSq_conjTranspose, hadj]; ring
  have hmin_adj : ∀ H' G', ‖H'.det‖ = 1 → ‖G'.det‖ = 1 →
      regObj (fun i => (M i)ᴴ) η Gᴴ Hᴴ ≤ regObj (fun i => (M i)ᴴ) η H' G' := fun H' G' hH' hG' => by
    have h1 : H' = (H'ᴴ)ᴴ := (Matrix.conjTranspose_conjTranspose H').symm
    have h2 : G' = (G'ᴴ)ᴴ := (Matrix.conjTranspose_conjTranspose G').symm
    rw [h1, h2, hreg_adj, hreg_adj]
    exact hmin G'ᴴ H'ᴴ (by rw [Matrix.det_conjTranspose, Complex.star_def, Complex.norm_conj]; exact hG')
      (by rw [Matrix.det_conjTranspose, Complex.star_def, Complex.norm_conj]; exact hH')
  have hSVD_adj : ∀ i : ι, Gᴴ * (M i)ᴴ * Hᴴ =
      Vi i * Matrix.diagonal (fun r => (singVal (Gᴴ * (M i)ᴴ * Hᴴ) r : ℂ)) * (Ui i)ᴴ := fun i => by
    have heq : Gᴴ * (M i)ᴴ * Hᴴ = (H * M i * G)ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hsing : ∀ r, singVal (Gᴴ * (M i)ᴴ * Hᴴ) r = singVal (H * M i * G) r := fun r => by
      rw [heq]; exact congrArg Real.sqrt (congrFun (singValSq_conjTranspose (H * M i * G)) r)
    simp_rw [hsing]
    have h := congrArg Matrix.conjTranspose (hSVD i)
    have hdH : (Matrix.diagonal (fun r => (singVal (H * M i * G) r : ℂ)))ᴴ =
        Matrix.diagonal (fun r => (singVal (H * M i * G) r : ℂ)) := by
      ext p q; by_cases hpq : p = q
      · subst hpq; rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Complex.star_def, Complex.conj_ofReal]
      · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hpq, Ne.symm hpq]
    rw [← heq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdH] at h
    simpa only [Matrix.mul_assoc] using h
  have hres := reg_minimizer_balance_left hη
    (by rw [Matrix.det_conjTranspose, Complex.star_def, Complex.norm_conj]; exact hG)
    (by rw [Matrix.det_conjTranspose, Complex.star_def, Complex.norm_conj]; exact hH)
    hmin_adj hZ hZtr hM_nn hM_op Vi Ui hVil hVir hUil hUir hSVD_adj
  have hsing : ∀ i r, singVal (Gᴴ * (M i)ᴴ * Hᴴ) r = singVal (H * M i * G) r := fun i r => by
    have heq : Gᴴ * (M i)ᴴ * Hᴴ = (H * M i * G)ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [heq]; exact congrArg Real.sqrt (congrFun (singValSq_conjTranspose (H * M i * G)) r)
  simpa only [hsing] using hres

end LogTikhonov

/-! ### Section 4: Canonical HN Slope Operators, Partial-Sum Concavity, Entropy Inequality, and Main Theorems -/

section MainAsymptotics

variable {K : Type} [Field K] [NumberField K]

private lemma blockTriangular_inv_of_isUnit {D : ℕ} {T : Matrix (Fin D) (Fin D) ℂ}
    (hT : T.BlockTriangular id) (hTu : IsUnit T.det) : T⁻¹.BlockTriangular id := by
  have hdiag_ne : ∀ i : Fin D, T i i ≠ 0 := by
    have hdet : T.det = ∏ k : Fin D, T k k := Matrix.det_of_isUpperTriangular hT
    intro i hi
    exact hTu.ne_zero (hdet ▸ Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hind : ∀ d : ℕ, ∀ i j : Fin D, D - 1 - i.1 ≤ d → j.1 < i.1 → T⁻¹ i j = 0 := by
    intro d; induction d with
    | zero =>
      intro i j hdi hji
      have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv T hTu) i) j
      rw [Matrix.mul_apply, Matrix.one_apply_ne (show i ≠ j from fun h => by omega)] at hmul
      have hsum : ∑ k : Fin D, T i k * T⁻¹ k j = T i i * T⁻¹ i j := by
        rw [Finset.sum_eq_single i]
        · intro k _ hki
          have hlt : k.1 < i.1 := by omega
          rw [hT (show id k < id i from hlt), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rw [hsum] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (hdiag_ne i)
    | succ d' ih =>
      intro i j hdi hji
      have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv T hTu) i) j
      rw [Matrix.mul_apply, Matrix.one_apply_ne (show i ≠ j from fun h => by omega)] at hmul
      have hsum : ∑ k : Fin D, T i k * T⁻¹ k j = T i i * T⁻¹ i j := by
        rw [Finset.sum_eq_single i]
        · intro k _ hki
          rcases lt_or_gt_of_ne (show k.1 ≠ i.1 from fun h => hki (Fin.ext h)) with hlt | hgt
          · rw [hT (show id k < id i from hlt), zero_mul]
          · rw [ih k j (by omega) (by omega), mul_zero]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rw [hsum] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (hdiag_ne i)
  intro i j hlt
  exact hind (D - 1 - i.1) i j le_rfl hlt

/-- **Canonical HN Slope Operator**:
For any `E : AdelicMetric K D`, `hnE : HNFiltration E`, and `v : InfinitePlace K`, constructs a
Hermitian matrix `A_hn` independent of the HN-adapted basis `Q` (via block-diagonal unitaries
commuting with block-scalar HN slopes). -/
lemma exists_canonical_hn_op {D : ℕ} (hD : 1 ≤ D) (E : AdelicMetric K D)
    (hnE : HNFiltration E) (v : InfinitePlace K) :
    ∃ (A_hn : Matrix (Fin D) (Fin D) ℂ) (hA : A_hn.IsHermitian),
      (deg E ⊤ = 0 → A_hn.trace.re = 0) ∧
      (∀ k : Fin D, ∃ i : Fin hnE.p, hA.eigenvalues k = hnE.slope_val i) ∧
      (∀ (Q : Matrix (Fin D) (Fin D) K) (isrc : Fin D → Fin hnE.p)
        (U T : Matrix (Fin D) (Fin D) ℂ),
        IsUnit Q.det → Monotone isrc →
        (∀ r : Fin (hnE.p + 1), hnE.sub r = Submodule.span K {w | ∃ c : Fin D, (isrc c).1 < r.1 ∧ w = fun u => Q u c}) →
        Uᴴ * U = 1 → U * Uᴴ = 1 → T.BlockTriangular id →
        E.archMat v * Q.map v.embedding = U * T →
        Uᴴ * A_hn * U = Matrix.diagonal (fun c => (hnE.slope_val (isrc c) : ℂ))) := by
  classical
  -- Build one reference adapted basis `Q0` via `exists_generalized_bruhat_bases 0`!
  obtain ⟨Q0, _, isrc0, _, _, _, _, _, _, hQ0_u, _, hisrc0_mono, _, _, _, hE_Q0, _, _, _, _, _, _⟩ :=
    exists_generalized_bruhat_bases (0 : Matrix (Fin D) (Fin D) K)
      hnE.sub hnE.bot_eq hnE.top_eq hnE.strictMono.monotone
      hnE.sub hnE.bot_eq hnE.top_eq hnE.strictMono.monotone
  have hQ0_v : IsUnit (E.archMat v * Q0.map v.embedding).det := by
    rw [Matrix.det_mul, det_map_eq]
    exact (E.archUnit v).mul (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQ0_u.ne_zero))
  obtain ⟨U0, T0, hU0l, hU0r, hT0_tri, hQR0⟩ := exists_arch_qr (E.archMat v * Q0.map v.embedding) hQ0_v
  let d0 : Fin D → ℝ := fun c => hnE.slope_val (isrc0 c)
  let A_hn : Matrix (Fin D) (Fin D) ℂ := U0 * Matrix.diagonal (fun c => (d0 c : ℂ)) * U0ᴴ
  have hA : A_hn.IsHermitian := by
    unfold Matrix.IsHermitian; dsimp only [A_hn]
    have hdH : (Matrix.diagonal (fun c : Fin D => (d0 c : ℂ)))ᴴ = Matrix.diagonal (fun c => (d0 c : ℂ)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, Complex.star_def, Complex.conj_ofReal]
      · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdH, Matrix.mul_assoc]
  -- Helper: any adapted `(Q, isrc)` has `(isrc c).1 < r.1 ↔ c.1 < finrank (hnE.sub r)`!
  have hcard_layer : ∀ (Q : Matrix (Fin D) (Fin D) K) (isrc : Fin D → Fin hnE.p),
      IsUnit Q.det → Monotone isrc →
      (∀ r : Fin (hnE.p + 1), hnE.sub r = Submodule.span K {w | ∃ c : Fin D, (isrc c).1 < r.1 ∧ w = fun u => Q u c}) →
      ∀ (r : Fin (hnE.p + 1)) (c : Fin D), (isrc c).1 < r.1 ↔ c.1 < Module.finrank K (hnE.sub r) := by
    intro Q isrc hQu hisrc_m hEQ r c
    let S := Finset.univ.filter (fun x : Fin D => (isrc x).1 < r.1)
    have hcard : S.card = Module.finrank K (hnE.sub r) := by
      have hlin : LinearIndependent K (fun x : S => fun u => Q u x.1) := by
        rw [Fintype.linearIndependent_iff]; intro g hg x
        let z : Fin D → K := fun j => if hj : j ∈ S then g ⟨j, hj⟩ else 0
        have hQz : Q *ᵥ z = 0 := by
          ext u; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
          have h1 : ∑ j : Fin D, Q u j * z j = ∑ j ∈ S, Q u j * z j :=
            (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => by simp [z, hj]).symm
          rw [h1, ← Finset.sum_coe_sort S]
          simpa [Finset.sum_apply, z, mul_comm] using congrFun hg u
        have hz0 : z = 0 := by have h := congrArg (Q⁻¹ *ᵥ ·) hQz; simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQu] using h
        have := congrFun hz0 x.1; simpa [z, x.2] using this
      have hsp : hnE.sub r = Submodule.span K (Set.range (fun x : S => fun u => Q u x.1)) := by
        rw [hEQ r]; congr 1; ext w; simp only [Set.mem_setOf_eq, Set.mem_range, Subtype.exists, S,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩
      rw [hsp, finrank_span_eq_card hlin, Fintype.card_coe]
    have hSeq : S = Finset.univ.filter (fun x : Fin D => x.1 < S.card) := by
      by_contra hne
      have hnot_sub : ¬ S ⊆ Finset.univ.filter (fun x : Fin D => x.1 < S.card) := fun hsub => by
        have hle : (Finset.univ.filter (fun x : Fin D => x.1 < S.card)).card ≤ S.card := by
          have hSc : S.card ≤ D := by simpa using Finset.card_le_univ S
          have heq : Finset.univ.filter (fun x : Fin D => x.1 < S.card) = Finset.image (Fin.castLEEmb hSc) Finset.univ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h => ⟨⟨x.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
          rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hSc).injective, Finset.card_univ, Fintype.card_fin]
        exact hne (Finset.eq_of_subset_of_card_le hsub hle)
      rw [Finset.subset_iff] at hnot_sub; push Not at hnot_sub
      obtain ⟨y, hyS, hy_ge⟩ := hnot_sub
      have hy_ge' : S.card ≤ y.1 := by simpa using hy_ge
      have hsub_le : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) ⊆ S := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_of_le_of_lt (hisrc_m (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hyS).2⟩
      have hcard_le := Finset.card_le_card hsub_le
      have hcard_y : (Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1)).card = y.1 + 1 := by
        have hy1 : y.1 + 1 ≤ D := y.2
        have heq : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) = Finset.image (Fin.castLEEmb hy1) Finset.univ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨⟨x.1, by omega⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact Nat.le_of_lt_succ a.2⟩
        rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hy1).injective, Finset.card_univ, Fintype.card_fin]
      omega
    rw [← hcard]; have hm := Finset.ext_iff.mp hSeq c; simpa [S] using hm
  refine ⟨A_hn, hA, ?_, ?_, ?_⟩
  · -- Trace zero when `deg E ⊤ = 0`!
    intro hdeg0
    have htr : A_hn.trace.re = ∑ c : Fin D, d0 c := by
      have h1 : A_hn.trace = (Matrix.diagonal (fun c => (d0 c : ℂ))).trace := by
        dsimp only [A_hn]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU0l, Matrix.one_mul]
      rw [h1, Matrix.trace_diagonal, Complex.re_sum]
      exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
    rw [htr]
    rw [← Finset.sum_fiberwise_of_maps_to (g := isrc0) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ i : Fin hnE.p, ∑ c ∈ Finset.univ.filter (fun c : Fin D => isrc0 c = i), d0 c =
        deg E (hnE.sub i.succ) - deg E (hnE.sub i.castSucc) := fun i => by
      have hconst : ∀ c ∈ Finset.univ.filter (fun c : Fin D => isrc0 c = i), d0 c = hnE.slope_val i :=
        fun c hc => by dsimp only [d0]; rw [(Finset.mem_filter.mp hc).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun c : Fin D => isrc0 c = i)).card =
          Module.finrank K (hnE.sub i.succ) - Module.finrank K (hnE.sub i.castSucc) := by
        have h1 := hcard_layer Q0 isrc0 hQ0_u hisrc0_mono hE_Q0 i.castSucc
        have h2 := hcard_layer Q0 isrc0 hQ0_u hisrc0_mono hE_Q0 i.succ
        have heq : Finset.univ.filter (fun c : Fin D => isrc0 c = i) =
            Finset.univ.filter (fun c : Fin D => c.1 < Module.finrank K (hnE.sub i.succ)) \
            Finset.univ.filter (fun c : Fin D => c.1 < Module.finrank K (hnE.sub i.castSucc)) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          rw [← h1 c, ← h2 c]; simp only [Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]; omega
        rw [heq]
        have hlo_lt : Module.finrank K (hnE.sub i.castSucc) < Module.finrank K (hnE.sub i.succ) :=
          Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (Fin.castSucc_lt_succ (i := i)))
        have hhi_le : Module.finrank K (hnE.sub i.succ) ≤ D := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnE.sub i.succ)
        have hsub : Finset.univ.filter (fun c : Fin D => c.1 < Module.finrank K (hnE.sub i.castSucc)) ⊆
            Finset.univ.filter (fun c : Fin D => c.1 < Module.finrank K (hnE.sub i.succ)) := fun c hc =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hc).2 hlo_lt⟩
        have hc_lt : ∀ m ≤ D, (Finset.univ.filter (fun c : Fin D => c.1 < m)).card = m := fun m hm => by
          have h' : Finset.univ.filter (fun c : Fin D => c.1 < m) = Finset.image (Fin.castLEEmb hm) Finset.univ := by
            ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h => ⟨⟨c.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
          rw [h', Finset.card_image_of_injective _ (Fin.castLEEmb hm).injective, Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_sdiff_of_subset hsub, hc_lt _ hhi_le, hc_lt _ (hlo_lt.le.trans hhi_le)]
      rw [hcard]
      have hlo_lt : Module.finrank K (hnE.sub i.castSucc) < Module.finrank K (hnE.sub i.succ) :=
        Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (Fin.castSucc_lt_succ (i := i)))
      rw [Nat.cast_sub hlo_lt.le, hnE.slope_eq i]; unfold quotSlope
      have hpos : (0 : ℝ) < (Module.finrank K (hnE.sub i.succ) : ℝ) - (Module.finrank K (hnE.sub i.castSucc) : ℝ) := by
        have : (Module.finrank K (hnE.sub i.castSucc) : ℝ) < (Module.finrank K (hnE.sub i.succ) : ℝ) := by exact_mod_cast hlo_lt
        linarith
      field_simp [hpos.ne']
    rw [Finset.sum_congr rfl fun i _ => hfib i]
    -- Telescope `∑ i, (deg (sub i.succ) - deg (sub i.castSucc)) = deg ⊤ - deg ⊥ = 0`!
    have htele : ∀ n (g : Fin (n + 1) → ℝ), ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0 := by
      intro n; induction n with
      | zero => intro g; simp
      | succ n' ih =>
        intro g; rw [Fin.sum_univ_castSucc]
        have hcast : ∀ i : Fin n', i.castSucc.succ = i.succ.castSucc := fun _ => Fin.ext rfl
        simp_rw [hcast]; rw [ih (fun j => g j.castSucc)]
        have h2 : (Fin.last (n' + 1)) = (Fin.last n').succ := rfl
        have h3 : (0 : Fin (n' + 1)).castSucc = (0 : Fin (n' + 2)) := rfl
        rw [h2, ← h3]; ring
    rw [htele hnE.p (fun r => deg E (hnE.sub r))]
    change deg E (hnE.sub ⟨hnE.p, Nat.lt_succ_self hnE.p⟩) - deg E (hnE.sub 0) = 0
    rw [hnE.top_eq, hnE.bot_eq, deg_bot, hdeg0, sub_zero]
  · -- Every eigenvalue of `A_hn` is one of `hnE.slope_val i`!
    intro k
    have hchar : A_hn.charpoly = (Matrix.diagonal (fun c => (d0 c : ℂ))).charpoly := by
      dsimp only [A_hn]
      have h1 : (U0 * Matrix.diagonal (fun c => (d0 c : ℂ)) * U0ᴴ).charpoly =
          (U0ᴴ * (U0 * Matrix.diagonal (fun c => (d0 c : ℂ)))).charpoly := Matrix.charpoly_mul_comm _ _
      rw [h1, ← Matrix.mul_assoc, hU0l, Matrix.one_mul]
    have hroot : Polynomial.IsRoot A_hn.charpoly (hA.eigenvalues k : ℂ) := by
      rw [Matrix.IsHermitian.charpoly_eq hA, Polynomial.IsRoot.def, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.IsRoot.def, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at hroot
    obtain ⟨c, _, hc⟩ := hroot
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hc
    exact ⟨isrc0 c, Complex.ofReal_injective hc⟩
  · -- Canonicality: `Uᴴ * A_hn * U = diag(hnE.slope_val (isrc c))` for ANY adapted QR!
    intro Q isrc U T hQu hisrc_m hEQ hUl hUr hT_tri hQR
    -- First: `isrc = isrc0` because both are determined by `finrank (hnE.sub r)`!
    have hisrc_eq : isrc = isrc0 := funext fun c => by
      have h1 := hcard_layer Q isrc hQu hisrc_m hEQ
      have h0 := hcard_layer Q0 isrc0 hQ0_u hisrc0_mono hE_Q0
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : (isrc c).1 < (isrc0 c).castSucc.1 := hlt
        have hc := (h1 (isrc0 c).castSucc c).mp hlt'
        have h0' := (h0 (isrc0 c).castSucc c).mpr hc
        exact lt_irrefl _ h0'
      · have hlt' : (isrc0 c).1 < (isrc c).castSucc.1 := hgt
        have hc := (h0 (isrc c).castSucc c).mp hlt'
        have h1' := (h1 (isrc c).castSucc c).mpr hc
        exact lt_irrefl _ h1'
    subst hisrc_eq
    -- Next: `R := Q0⁻¹ * Q` is block-upper-triangular (`isrc c < isrc p → R p c = 0`)!
    have hR_tri : ∀ p c : Fin D, isrc c < isrc p → (Q0⁻¹ * Q) p c = 0 := fun p c hlt => by
      let r : Fin (hnE.p + 1) := (isrc c).succ
      have hcol_mem : (fun u => Q u c) ∈ hnE.sub r := by
        rw [hEQ r]; exact Submodule.subset_span ⟨c, Nat.lt_succ_self _, rfl⟩
      rw [hE_Q0 r] at hcol_mem
      -- Expand in columns of `Q0`!
      have hspan_coord : ∀ x : Fin D → K,
          (Q0 *ᵥ x ∈ Submodule.span K {w | ∃ j : Fin D, (isrc j).1 < r.1 ∧ w = fun u => Q0 u j}) →
          ∀ j : Fin D, ¬ (isrc j).1 < r.1 → x j = 0 := fun x hx => by
        let Ssub : Submodule K (Fin D → K) :=
          { carrier := {y | ∀ j, ¬ (isrc j).1 < r.1 → y j = 0}
            add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
            zero_mem' := fun _ _ => rfl
            smul_mem' := fun a _ hy j hj => by simp [hy j hj] }
        have hle : Submodule.span K {w | ∃ j : Fin D, (isrc j).1 < r.1 ∧ w = fun u => Q0 u j} ≤
            Submodule.map (Matrix.toLin' Q0) Ssub := by
          rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
          refine ⟨Pi.single j 1, fun j' hj' => ?_, ?_⟩
          · rw [Pi.single_apply, if_neg (fun heq : j' = j => hj' (heq ▸ hj))]
          · ext u; simp [Matrix.toLin'_apply, Matrix.mulVec_single_one]
        obtain ⟨y, hy, hyx⟩ := hle hx
        have hyeq : y = x := by
          have h1 := congrArg (Q0⁻¹ *ᵥ ·) hyx
          simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q0 hQ0_u] using h1
        exact hyeq ▸ hy
      have hx_eq : Q0 *ᵥ (fun j => (Q0⁻¹ * Q) j c) = (fun u => Q u c) := by
        ext u
        have h1 := congrFun (congrFun (show Q0 * (Q0⁻¹ * Q) = Q by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Q0 hQ0_u, Matrix.one_mul]) u) c
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h1
      rw [← hx_eq] at hcol_mem
      exact hspan_coord _ hcol_mem p (by dsimp only [r, Fin.succ]; change ¬ (isrc p).1 < (isrc c).1 + 1; have : (isrc c).1 < (isrc p).1 := hlt; omega)
    -- Now `W := U0ᴴ * U = T0 * (Q0⁻¹ * Q)_v * T⁻¹` is unitary AND block-upper-triangular (`isrc c < isrc p → W p c = 0`)!
    have hT0_u : IsUnit T0.det := by
      have h1 : (U0 * T0).det ≠ 0 := by rw [← hQR0]; exact hQ0_v.ne_zero
      rw [Matrix.det_mul] at h1
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h1)
    have hQ_v : IsUnit (E.archMat v * Q.map v.embedding).det := by
      rw [Matrix.det_mul, det_map_eq]
      exact (E.archUnit v).mul (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQu.ne_zero))
    have hT_u : IsUnit T.det := by
      have h1 : (U * T).det ≠ 0 := by rw [← hQR]; exact hQ_v.ne_zero
      rw [Matrix.det_mul] at h1
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h1)
    let W : Matrix (Fin D) (Fin D) ℂ := U0ᴴ * U
    have hWl : Wᴴ * W = 1 := by
      dsimp only [W]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U0, hU0r, Matrix.one_mul, hUl]
    have hWr : W * Wᴴ = 1 := by
      dsimp only [W]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U, hUr, Matrix.one_mul, hU0l]
    have hW_fac : W = T0 * (Q0⁻¹ * Q).map v.embedding * T⁻¹ := by
      have hT0_eq : T0 = U0ᴴ * (E.archMat v * Q0.map v.embedding) := by
        rw [hQR0, ← Matrix.mul_assoc, hU0l, Matrix.one_mul]
      have hU_eq : U = E.archMat v * Q.map v.embedding * T⁻¹ := by
        rw [hQR, Matrix.mul_assoc, Matrix.mul_nonsing_inv T hT_u, Matrix.mul_one]
      have hQ0inv : (Q0⁻¹ * Q).map v.embedding = (Q0.map v.embedding)⁻¹ * Q.map v.embedding := by
        rw [Matrix.map_mul]; congr 1
        have hQ0v_u : IsUnit (Q0.map v.embedding).det := by
          rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQ0_u.ne_zero)
        have hmul : Q0.map v.embedding * Q0⁻¹.map v.embedding = 1 := by
          rw [← Matrix.map_mul, Matrix.mul_nonsing_inv Q0 hQ0_u, Matrix.map_one v.embedding (map_zero _) (map_one _)]
        calc Q0⁻¹.map v.embedding = (Q0.map v.embedding)⁻¹ * (Q0.map v.embedding * Q0⁻¹.map v.embedding) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQ0v_u, Matrix.one_mul]
          _ = (Q0.map v.embedding)⁻¹ := by rw [hmul, Matrix.mul_one]
      have hQ0v_u : IsUnit (Q0.map v.embedding).det := by
        rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQ0_u.ne_zero)
      dsimp only [W]; rw [hT0_eq, hQ0inv, hU_eq]
      calc U0ᴴ * (E.archMat v * Q.map v.embedding * T⁻¹)
          = U0ᴴ * (E.archMat v * ((Q0.map v.embedding * (Q0.map v.embedding)⁻¹) * Q.map v.embedding) * T⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hQ0v_u, Matrix.one_mul]
        _ = U0ᴴ * (E.archMat v * Q0.map v.embedding) * ((Q0.map v.embedding)⁻¹ * Q.map v.embedding) * T⁻¹ := by
            simp only [Matrix.mul_assoc]
    have hTinv_tri : T⁻¹.BlockTriangular id := blockTriangular_inv_of_isUnit hT_tri hT_u
    have hW_blk_tri : ∀ p c : Fin D, isrc c < isrc p → W p c = 0 := fun p c hlt => by
      rw [hW_fac, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkc : k ≤ c
      · have hlt_pk : isrc k < isrc p := lt_of_le_of_lt (hisrc_m hkc) hlt
        have h1 : (T0 * (Q0⁻¹ * Q).map v.embedding) p k = 0 := by
          rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hjp : p ≤ j
          · have hlt_jk : isrc k < isrc j := lt_of_lt_of_le hlt_pk (hisrc_m hjp)
            rw [Matrix.map_apply, hR_tri j k hlt_jk, map_zero, mul_zero]
          · push Not at hjp; rw [hT0_tri hjp, zero_mul]
        rw [h1, zero_mul]
      · push Not at hkc; rw [hTinv_tri hkc, mul_zero]
    -- A unitary block-upper-triangular matrix is block-diagonal (`isrc p ≠ isrc c → W p c = 0`)!
    have hW_blk_diag : ∀ p c : Fin D, isrc p ≠ isrc c → W p c = 0 := by
      -- Prove by strong induction on `i : Fin hnE.p` that for all `c` with `isrc c = i` and `isrc p < i`, `W p c = 0`!
      have h_upper : ∀ m : ℕ, ∀ p c : Fin D, (isrc p).1 < m → (isrc p).1 < (isrc c).1 → W p c = 0 := by
        intro m; induction m with
        | zero => intro _ _ hp; omega
        | succ m' ih =>
          intro p c hp hpc
          by_cases hp' : (isrc p).1 < m'
          · exact ih p c hp' hpc
          · have hpm : (isrc p).1 = m' := by omega
            -- Sum `‖W p c‖^2` over `isrc p = m'` and `isrc c = m'`:
            -- Every column `c` with `isrc c = m'` has `W q c = 0` for `isrc q > m'` (by `hW_blk_tri`)
            -- and `W q c = 0` for `isrc q < m'` (by `ih`!). So `∑_{isrc q = m'} ‖W q c‖^2 = 1`!
            -- Summing over `c` with `isrc c = m'` gives `∑_{isrc q = m'} ∑_{isrc c = m'} ‖W q c‖^2 = |{isrc = m'}|`.
            -- Meanwhile every row `q` with `isrc q = m'` has `∑_c ‖W q c‖^2 = 1`, so summing over `isrc q = m'` gives `|{isrc = m'}|`.
            -- Subtracting forces `∑_{isrc q = m'} ∑_{isrc c ≠ m'} ‖W q c‖^2 = 0`!
            let B : Finset (Fin D) := Finset.univ.filter fun x => (isrc x).1 = m'
            have hcol_sum : ∀ x ∈ B, ∑ q ∈ B, ‖W q x‖ ^ 2 = 1 := fun x hx => by
              have hx_m : (isrc x).1 = m' := (Finset.mem_filter.mp hx).2
              have h1 := congrArg Complex.re (congrFun (congrFun hWl x) x)
              rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at h1
              have h1' : ∑ q : Fin D, ‖W q x‖ ^ 2 = 1 := by
                simpa only [Matrix.conjTranspose_apply, Complex.star_def, re_conj_mul_self] using h1
              rw [← h1']
              refine Finset.sum_subset (Finset.subset_univ B) fun q _ hq => ?_
              have hq_ne : (isrc q).1 ≠ m' := fun hm => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
              rcases lt_or_gt_of_ne hq_ne with hlt | hgt
              · rw [ih q x hlt (by omega), norm_zero, zero_pow (by norm_num)]
              · rw [hW_blk_tri q x (show isrc x < isrc q from by change (isrc x).1 < (isrc q).1; omega), norm_zero, zero_pow (by norm_num)]
            have hrow_sum : ∀ q ∈ B, ∑ x : Fin D, ‖W q x‖ ^ 2 = 1 := fun q _ => by
              have h1 := congrArg Complex.re (congrFun (congrFun hWr q) q)
              rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at h1
              refine (Finset.sum_congr rfl fun x _ => ?_).trans h1
              rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, re_conj_mul_self]
            have htot_eq : ∑ q ∈ B, ∑ x ∈ B, ‖W q x‖ ^ 2 = ∑ q ∈ B, ∑ x : Fin D, ‖W q x‖ ^ 2 := by
              rw [Finset.sum_comm]
              calc ∑ x ∈ B, ∑ q ∈ B, ‖W q x‖ ^ 2 = ∑ _x ∈ B, (1 : ℝ) := Finset.sum_congr rfl hcol_sum
                _ = ∑ q ∈ B, (1 : ℝ) := rfl
                _ = ∑ q ∈ B, ∑ x : Fin D, ‖W q x‖ ^ 2 := (Finset.sum_congr rfl hrow_sum).symm
            have hdiff0 : ∑ q ∈ B, ∑ x ∈ Finset.univ \ B, ‖W q x‖ ^ 2 = 0 := by
              have hsplit : ∀ q ∈ B, ∑ x : Fin D, ‖W q x‖ ^ 2 = (∑ x ∈ B, ‖W q x‖ ^ 2) + ∑ x ∈ Finset.univ \ B, ‖W q x‖ ^ 2 := fun q _ =>
                (Finset.sum_add_sum_compl B (fun x => ‖W q x‖ ^ 2)).symm
              have htot2 : ∑ q ∈ B, ∑ x : Fin D, ‖W q x‖ ^ 2 =
                  (∑ q ∈ B, ∑ x ∈ B, ‖W q x‖ ^ 2) + ∑ q ∈ B, ∑ x ∈ Finset.univ \ B, ‖W q x‖ ^ 2 := by
                rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsplit
              linarith
            have hpB : p ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpm⟩
            have hcnotB : c ∈ Finset.univ \ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => by
              have := (Finset.mem_filter.mp hm).2; omega⟩
            have hsq0 : ‖W p c‖ ^ 2 = 0 := by
              have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hdiff0 p hpB
              exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1 c hcnotB
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      intro p c hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h_upper hnE.p p c (isrc p).2 hlt
      · exact hW_blk_tri p c hgt
    -- Since `W` is block-diagonal, `Wᴴ * diag(d0) * W = diag(d0)`!
    have hW_comm : Matrix.diagonal (fun c => (d0 c : ℂ)) * W = W * Matrix.diagonal (fun c => (d0 c : ℂ)) := by
      ext p c; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases heq : isrc p = isrc c
      · dsimp only [d0]; rw [heq, mul_comm]
      · rw [hW_blk_diag p c heq, mul_zero, zero_mul]
    dsimp only [A_hn]
    calc Uᴴ * (U0 * Matrix.diagonal (fun c => (d0 c : ℂ)) * U0ᴴ) * U
        = Wᴴ * (Matrix.diagonal (fun c => (d0 c : ℂ)) * W) := by
          dsimp only [W]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Wᴴ * W) * Matrix.diagonal (fun c => (d0 c : ℂ)) := by rw [hW_comm, ← Matrix.mul_assoc]
      _ = Matrix.diagonal (fun c => (d0 c : ℂ)) := by rw [hWl, Matrix.one_mul]

/-- **Partial-Sum Concavity on Flat `θ`-Blocks**:
If `θ, x : Fin rk → ℝ` are antitone and `∑ r < m, θ r ≤ ∑ r < m, x r` at every jump boundary
(`m = 0`, `m = rk`, or `θ (m-1) > θ m`), then `∑ r < h, θ r ≤ ∑ r < h, x r` for ALL `h ≤ rk`. -/
lemma partial_sum_le_of_threshold_and_antitone {rk : ℕ} {θ x : Fin rk → ℝ}
    (hθ : Antitone θ) (hx : Antitone x)
    (hbdry : ∀ m : ℕ, (hm : m ≤ rk) →
      (m = 0 ∨ m = rk ∨ ∃ (h1 : m - 1 < rk) (h2 : m < rk), θ ⟨m, h2⟩ < θ ⟨m - 1, h1⟩) →
      ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m), θ r ≤
      ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m), x r) :
    ∀ h : ℕ, h ≤ rk →
      ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < h), θ r ≤
      ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < h), x r := by
  intro h hh
  by_cases h0 : h = 0
  · subst h0; simp
  by_cases hrk : h = rk
  · exact hbdry h hh (Or.inr (Or.inl hrk))
  -- Find maximal flat interval `[m1, m2)` containing `h - 1` and `h`:
  let c : ℝ := θ ⟨h - 1, by omega⟩
  let m1 : ℕ := (Finset.univ.filter (fun r : Fin rk => c < θ r)).card
  let m2 : ℕ := (Finset.univ.filter (fun r : Fin rk => c ≤ θ r)).card
  have hpref_card : ∀ (P : Fin rk → Prop) [DecidablePred P],
      (∀ r1 r2 : Fin rk, r1 ≤ r2 → P r2 → P r1) →
      ∀ r : Fin rk, P r ↔ r.1 < (Finset.univ.filter P).card := fun P _ hdown r => by
    let S := Finset.univ.filter P
    have hSeq : S = Finset.univ.filter (fun y : Fin rk => y.1 < S.card) := by
      by_contra hne
      have hnot : ¬ S ⊆ Finset.univ.filter (fun y : Fin rk => y.1 < S.card) := fun hsub => by
        have hSc : S.card ≤ rk := by simpa using Finset.card_le_univ S
        have hle : (Finset.univ.filter (fun y : Fin rk => y.1 < S.card)).card ≤ S.card := by
          have heq : Finset.univ.filter (fun y : Fin rk => y.1 < S.card) = Finset.image (Fin.castLEEmb hSc) Finset.univ := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h => ⟨⟨y.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
          rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hSc).injective, Finset.card_univ, Fintype.card_fin]
        exact hne (Finset.eq_of_subset_of_card_le hsub hle)
      rw [Finset.subset_iff] at hnot; push Not at hnot
      obtain ⟨y, hyS, hy_ge⟩ := hnot
      have hy_ge' : S.card ≤ y.1 := by simpa using hy_ge
      have hsub_le : Finset.univ.filter (fun z : Fin rk => z.1 ≤ y.1) ⊆ S := fun z hz =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, hdown z y (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hyS).2⟩
      have hcard_le := Finset.card_le_card hsub_le
      have hcard_y : (Finset.univ.filter (fun z : Fin rk => z.1 ≤ y.1)).card = y.1 + 1 := by
        have hy1 : y.1 + 1 ≤ rk := y.2
        have heq : Finset.univ.filter (fun z : Fin rk => z.1 ≤ y.1) = Finset.image (Fin.castLEEmb hy1) Finset.univ := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨⟨z.1, by omega⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact Nat.le_of_lt_succ a.2⟩
        rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hy1).injective, Finset.card_univ, Fintype.card_fin]
      omega
    have hm := Finset.ext_iff.mp hSeq r; simpa [S] using hm
  have hm1_iff : ∀ r : Fin rk, c < θ r ↔ r.1 < m1 :=
    hpref_card (fun r => c < θ r) (fun r1 r2 h12 hr2 => lt_of_lt_of_le hr2 (hθ h12))
  have hm2_iff : ∀ r : Fin rk, c ≤ θ r ↔ r.1 < m2 :=
    hpref_card (fun r => c ≤ θ r) (fun r1 r2 h12 hr2 => le_trans hr2 (hθ h12))
  have hm1_le : m1 ≤ h - 1 := by
    by_contra hgt; push Not at hgt
    have := (hm1_iff ⟨h - 1, by omega⟩).mpr hgt; exact lt_irrefl c this
  have hh_le_m2 : h ≤ m2 := by
    have := (hm2_iff ⟨h - 1, by omega⟩).mp le_rfl; dsimp only at this; omega
  have hm2_le_rk : m2 ≤ rk := by simpa using Finset.card_le_univ (Finset.univ.filter (fun r : Fin rk => c ≤ θ r))
  have hm1_bd : ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m1), θ r ≤
      ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m1), x r := by
    refine hbdry m1 (by omega) ?_
    by_cases hm10 : m1 = 0
    · exact Or.inl hm10
    · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
      have hlt1 : c < θ ⟨m1 - 1, by omega⟩ := (hm1_iff ⟨m1 - 1, by omega⟩).mpr (by dsimp; omega)
      have hle2 : ¬ c < θ ⟨m1, by omega⟩ := fun hlt => by have := (hm1_iff ⟨m1, by omega⟩).mp hlt; dsimp at this; omega
      linarith
  have hm2_bd : ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m2), θ r ≤
      ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m2), x r := by
    refine hbdry m2 hm2_le_rk ?_
    by_cases hm2rk : m2 = rk
    · exact Or.inr (Or.inl hm2rk)
    · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
      have hle1 : c ≤ θ ⟨m2 - 1, by omega⟩ := (hm2_iff ⟨m2 - 1, by omega⟩).mpr (by dsimp; omega)
      have hlt2 : ¬ c ≤ θ ⟨m2, by omega⟩ := fun hle => by have := (hm2_iff ⟨m2, by omega⟩).mp hle; dsimp at this; omega
      linarith
  -- Every `r` with `m1 ≤ r < m2` has `θ r = c`!
  have hflat : ∀ r : Fin rk, m1 ≤ r.1 → r.1 < m2 → θ r = c := fun r h1 h2 => by
    have hle : c ≤ θ r := (hm2_iff r).mpr h2
    have hnot : ¬ c < θ r := fun hlt => absurd ((hm1_iff r).mp hlt) (not_lt.mpr h1)
    linarith
  -- Split `∑_{< h} = ∑_{< m1} + ∑_{m1 ≤ r < h}` and `∑_{< m2} = ∑_{< h} + ∑_{h ≤ r < m2}`!
  let S1 := Finset.univ.filter (fun r : Fin rk => m1 ≤ r.1 ∧ r.1 < h)
  let S2 := Finset.univ.filter (fun r : Fin rk => h ≤ r.1 ∧ r.1 < m2)
  have hcard_int : ∀ a b : ℕ, a ≤ b → b ≤ rk → (Finset.univ.filter (fun r : Fin rk => a ≤ r.1 ∧ r.1 < b)).card = b - a := fun a b hab hbrk => by
    have hsub : Finset.univ.filter (fun r : Fin rk => r.1 < a) ⊆ Finset.univ.filter (fun r : Fin rk => r.1 < b) :=
      fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hr).2 hab⟩
    have hsdiff : Finset.univ.filter (fun r : Fin rk => r.1 < b) \ Finset.univ.filter (fun r : Fin rk => r.1 < a) =
        Finset.univ.filter (fun r : Fin rk => a ≤ r.1 ∧ r.1 < b) := by
      ext r; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hc : ∀ m ≤ rk, (Finset.univ.filter (fun r : Fin rk => r.1 < m)).card = m := fun m hm => by
      have heq : Finset.univ.filter (fun r : Fin rk => r.1 < m) = Finset.image (Fin.castLEEmb hm) Finset.univ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨r.1, h⟩, Fin.ext rfl⟩, fun ⟨u, hu⟩ => hu ▸ u.2⟩
      rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hm).injective, Finset.card_univ, Fintype.card_fin]
    rw [← hsdiff, Finset.card_sdiff_of_subset hsub, hc b hbrk, hc a (hab.trans hbrk)]
  have hS1_card : S1.card = h - m1 := hcard_int m1 h (by omega) hh
  have hS2_card : S2.card = m2 - h := hcard_int h m2 hh_le_m2 hm2_le_rk
  have hsplit : ∀ (g : Fin rk → ℝ) (a b : ℕ), a ≤ b →
      ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < b), g r =
        (∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < a), g r) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin rk => a ≤ r.1 ∧ r.1 < b), g r := fun g a b hab => by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
    congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
  -- Compare `S1` and `S2` averages of `x` (by antitone `x`, every `x` in `S1` is `≥ x ⟨h, _⟩ ≥` every `x` in `S2`!)
  have havg : ((m2 - h : ℕ) : ℝ) * (∑ r ∈ S1, x r) ≥ ((h - m1 : ℕ) : ℝ) * (∑ r ∈ S2, x r) := by
    let pivot : ℝ := x ⟨h, by omega⟩
    have h1 : ((h - m1 : ℕ) : ℝ) * pivot ≤ ∑ r ∈ S1, x r := by
      have := Finset.sum_le_sum (s := S1) (f := fun _ => pivot) (g := x) fun r hr =>
        hx (show r ≤ ⟨h, by omega⟩ from (Finset.mem_filter.mp hr).2.2.le)
      simpa [hS1_card] using this
    have h2 : ∑ r ∈ S2, x r ≤ ((m2 - h : ℕ) : ℝ) * pivot := by
      have := Finset.sum_le_sum (s := S2) (f := x) (g := fun _ => pivot) fun r hr =>
        hx (show (⟨h, by omega⟩ : Fin rk) ≤ r from (Finset.mem_filter.mp hr).2.1)
      simpa [hS2_card] using this
    nlinarith [Nat.cast_nonneg (α := ℝ) (m2 - h), Nat.cast_nonneg (α := ℝ) (h - m1)]
  have hθS1 : ∑ r ∈ S1, θ r = ((h - m1 : ℕ) : ℝ) * c := by
    have := Finset.sum_congr (s₁ := S1) rfl fun r hr => hflat r (Finset.mem_filter.mp hr).2.1 (lt_of_lt_of_le (Finset.mem_filter.mp hr).2.2 hh_le_m2)
    simpa [hS1_card] using this
  have hθS2 : ∑ r ∈ S2, θ r = ((m2 - h : ℕ) : ℝ) * c := by
    have := Finset.sum_congr (s₁ := S2) rfl fun r hr => hflat r (by have := (Finset.mem_filter.mp hr).2.1; omega) (Finset.mem_filter.mp hr).2.2
    simpa [hS2_card] using this
  have hA1 := hsplit θ m1 h (by omega)
  have hA2 := hsplit θ h m2 hh_le_m2
  have hB1 := hsplit x m1 h (by omega)
  have hB2 := hsplit x h m2 hh_le_m2
  -- Multiply `(A(h) - B(h))` by `(m2 - m1) = (m2 - h) + (h - m1) > 0`:
  -- `(m2 - h) (A(h) - B(h)) + (h - m1) (A(h) - B(h)) ≤ (m2 - h) (A(m1) - B(m1)) + (h - m1) (A(m2) - B(m2)) ≤ 0`!
  have hpos_len : (0 : ℝ) < ((m2 - h : ℕ) : ℝ) + ((h - m1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((h - m1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [Nat.cast_nonneg (α := ℝ) (m2 - h)]
  have hcomb : (((m2 - h : ℕ) : ℝ) + ((h - m1 : ℕ) : ℝ)) *
      ((∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < h), θ r) -
       (∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < h), x r)) ≤ 0 := by
    have hid : (((m2 - h : ℕ) : ℝ) + ((h - m1 : ℕ) : ℝ)) *
        ((∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < h), θ r) -
         (∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < h), x r)) =
        ((m2 - h : ℕ) : ℝ) *
          ((∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m1), θ r) -
           (∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m1), x r)) +
        ((h - m1 : ℕ) : ℝ) *
          ((∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m2), θ r) -
           (∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m2), x r)) +
        (((h - m1 : ℕ) : ℝ) * (∑ r ∈ S2, x r) - ((m2 - h : ℕ) : ℝ) * (∑ r ∈ S1, x r)) := by
      dsimp only [S1, S2] at hθS1 hθS2 ⊢
      rw [hA2, hB2, hA1, hB1, hθS1, hθS2]; ring
    rw [hid]
    have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (m2 - h)) (sub_nonpos.mpr hm1_bd)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (h - m1)) (sub_nonpos.mpr hm2_bd)
    linarith
  nlinarith

/-- **Abel Summation Comparison**: if `p ≥ 0` is antitone and every partial sum of `a` is `≤` that of `b`,
then `∑ r, p r * a r ≤ ∑ r, p r * b r`. -/
lemma abel_sum_le_of_partial_sum_le {rk : ℕ} {p a b : Fin rk → ℝ}
    (hp_nn : ∀ r, 0 ≤ p r) (hp_anti : Antitone p)
    (hpart : ∀ h : ℕ, h ≤ rk →
      ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < h), a r ≤
      ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < h), b r) :
    ∑ r : Fin rk, p r * a r ≤ ∑ r : Fin rk, p r * b r := by
  by_cases hrk0 : rk = 0
  · subst hrk0; simp
  have htele : ∀ g : Fin rk → ℝ, ∑ r : Fin rk, p r * g r =
      p ⟨rk - 1, by omega⟩ * (∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < rk), g r) +
      ∑ k : Fin (rk - 1), (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) *
        ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < k.1 + 1), g r := fun g => by
    have hp_exp : ∀ r : Fin rk, p r = p ⟨rk - 1, by omega⟩ +
        ∑ k : Fin (rk - 1), if r.1 < k.1 + 1 then p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩ else 0 := fun r => by
      have hind : ∀ d (m : ℕ) (hm : m + d = rk - 1),
          p ⟨m, by omega⟩ = p ⟨rk - 1, by omega⟩ +
            ∑ k : Fin (rk - 1), if m < k.1 + 1 then p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩ else 0 := by
        intro d; induction d with
        | zero =>
          intro m hm; have hmeq : m = rk - 1 := by omega
          rw [Finset.sum_eq_zero fun k _ => by rw [if_neg]; omega, add_zero]
          congr 1; exact Fin.ext hmeq
        | succ d' ih =>
          intro m hm
          have h1 := ih (m + 1) (by omega)
          have hdiff : (∑ k : Fin (rk - 1), if m < k.1 + 1 then p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩ else 0) -
              (∑ k : Fin (rk - 1), if m + 1 < k.1 + 1 then p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩ else 0) =
              p ⟨m, by omega⟩ - p ⟨m + 1, by omega⟩ := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨m, by omega⟩ : Fin (rk - 1))]
            · simp
            · intro k _ hne; have hne' : k.1 ≠ m := fun h => hne (Fin.ext h)
              by_cases hlt : m < k.1 + 1
              · have hlt2 : m + 1 < k.1 + 1 := by omega
                simp [hlt, hlt2]
              · have hlt2 : ¬ m + 1 < k.1 + 1 := by omega
                simp [hlt, hlt2]
            · intro hm'; exact absurd (Finset.mem_univ _) hm'
          linarith
      exact hind (rk - 1 - r.1) r.1 (by omega)
    calc ∑ r : Fin rk, p r * g r
        = ∑ r : Fin rk, (p ⟨rk - 1, by omega⟩ * g r +
            ∑ k : Fin (rk - 1), (if r.1 < k.1 + 1 then p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩ else 0) * g r) :=
          Finset.sum_congr rfl fun r _ => by conv_lhs => rw [hp_exp r]; rw [add_mul, Finset.sum_mul]
      _ = p ⟨rk - 1, by omega⟩ * (∑ r : Fin rk, g r) +
            ∑ k : Fin (rk - 1), (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) *
              ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < k.1 + 1), g r := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      _ = _ := by
          have hall : Finset.univ.filter (fun r : Fin rk => r.1 < rk) = Finset.univ := by ext r; simp [r.2]
          rw [hall]
  rw [htele a, htele b]
  refine add_le_add
    (mul_le_mul_of_nonneg_left (hpart rk le_rfl) (hp_nn _))
    (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpart (k.1 + 1) (by omega))
      (sub_nonneg.mpr (hp_anti (show (⟨k.1, by omega⟩ : Fin rk) ≤ ⟨k.1 + 1, by omega⟩ from Nat.le_succ _))))

/-- **Chebyshev Sum Inequality for `p ↦ log p + c`**:
`(∑ w_v p_v) * (∑ w_v (log p_v + c)) ≤ ∑ w_v p_v (log p_v + c)` whenever `w_v ≥ 0`, `∑ w_v = 1`, `p_v > 0`. -/
lemma chebyshev_log_sum_le {α : Type*} [Fintype α] (w p : α → ℝ) (c : ℝ)
    (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v : α, w v = 1) (hp : ∀ v, 0 < p v) :
    (∑ v : α, w v * p v) * (∑ v : α, w v * (Real.log (p v) + c)) ≤
      ∑ v : α, w v * p v * (Real.log (p v) + c) := by
  have hnn : 0 ≤ ∑ v : α, ∑ u : α, w v * w u * ((p v - p u) * ((Real.log (p v) + c) - (Real.log (p u) + c))) := by
    refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ =>
      mul_nonneg (mul_nonneg (hw v) (hw u)) ?_
    by_cases hle : p u ≤ p v
    · exact mul_nonneg (by linarith) (by linarith [Real.log_le_log (hp u) hle])
    · push Not at hle
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [Real.log_le_log (hp v) hle.le])
  have hexp : ∑ v : α, ∑ u : α, w v * w u * ((p v - p u) * ((Real.log (p v) + c) - (Real.log (p u) + c))) =
      2 * (∑ v : α, w v * p v * (Real.log (p v) + c)) -
      2 * ((∑ v : α, w v * p v) * (∑ u : α, w u * (Real.log (p u) + c))) := by
    have h1 : ∀ v u : α, w v * w u * ((p v - p u) * ((Real.log (p v) + c) - (Real.log (p u) + c))) =
        (w v * p v * (Real.log (p v) + c)) * w u + w v * (w u * p u * (Real.log (p u) + c)) -
        (w v * p v) * (w u * (Real.log (p u) + c)) - (w v * (Real.log (p v) + c)) * (w u * p u) := fun v u => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw1]
    ring
  linarith

set_option maxHeartbeats 3000000 in
/-- **Sharp Logarithmic Lower Bound for Every Balanced Adelic Pair (`deg F - deg E ≥ (1/2) log(D + 1)`)**:
For every number field `K`, dimension `D ≥ 2`, strictly full `M : ι → Mat_D(K)`, and every
finite-, vertically-, and horizontally-contractive `AdelicPair` `P`:
`(1 / 2) * Real.log (D + 1) ≤ deg P.metricF ⊤ - deg P.metricE ⊤`. -/
theorem strictlyFull_balanced_pair_ge_half_log_D_add_one {D : ℕ} (hD : 2 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M)
    (P : AdelicPair K D) (hfin : P.IsFinContractive M)
    (hvert : P.IsVertContractive M) (hhoriz : P.IsHorizContractive M) :
    (1 / 2 : ℝ) * Real.log ((D + 1 : ℕ) : ℝ) ≤ deg P.metricF ⊤ - deg P.metricE ⊤ := by
  classical
  have hD1 : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  let xF : ℝ := deg P.metricF ⊤ - deg P.metricE ⊤
  let R : ℕ := ∑ i : ι, (M i).rank
  have hR_ge : D + 1 ≤ R := sum_rank_ge_dim_add_one hstrict hD
  have hrk_le : ∀ i : ι, (M i).rank ≤ D := fun i => by
    change Module.finrank K (LinearMap.range (Matrix.mulVecLin (M i))) ≤ D
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin (M i)))
  -- Total squared Frobenius norm at each infinite place `v` is `≤ D`!
  have hfrob_le_D : ∀ v : InfinitePlace K, ∑ i : ι, frobNormSq (P.archOp v (M i)) ≤ (D : ℝ) := fun v => by
    have htr : ∑ i : ι, frobNormSq (P.archOp v (M i)) =
        ∑ p : Fin D, (star (Pi.single p (1 : ℂ)) ⬝ᵥ
          (∑ i : ι, (P.archOp v (M i))ᴴ * P.archOp v (M i)) *ᵥ Pi.single p 1).re := by
      simp_rw [frobNormSq_eq_trace_re, Matrix.trace, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; simp [dotProduct, Matrix.mulVec_single_one, Pi.single_apply]
    rw [htr]
    calc ∑ p : Fin D, (star (Pi.single p (1 : ℂ)) ⬝ᵥ
            (∑ i : ι, (P.archOp v (M i))ᴴ * P.archOp v (M i)) *ᵥ Pi.single p 1).re
        ≤ ∑ p : Fin D, (star (Pi.single p (1 : ℂ)) ⬝ᵥ Pi.single p (1 : ℂ)).re :=
          Finset.sum_le_sum fun p _ => hvert v (Pi.single p 1)
      _ = (D : ℝ) := by
          have h1 : ∀ p : Fin D, (star (Pi.single p (1 : ℂ)) ⬝ᵥ Pi.single p (1 : ℂ)).re = 1 := fun p => by
            rw [dotProduct, Complex.re_sum, Finset.sum_eq_single p]
            · simp
            · intro q _ hq; simp [Pi.single_apply, hq]
            · intro hm; exact absurd (Finset.mem_univ p) hm
          simp [h1]
  -- Rank of `H * P.archOp v (M i) * G` equals `(M i).rank` for any invertible `H, G`!
  have hrank_arch : ∀ (v : InfinitePlace K) (H G : Matrix (Fin D) (Fin D) ℂ),
      IsUnit H.det → IsUnit G.det → ∀ i : ι, (H * P.archOp v (M i) * G).rank = (M i).rank := by
    intro v H G hH hG i
    have h1 : H * P.archOp v (M i) * G = (H * P.archH v) * (M i).map v.embedding * (P.archG v * G) := by
      unfold AdelicPair.archOp; simp only [Matrix.mul_assoc]
    have hL : IsUnit (H * P.archH v).det := by rw [Matrix.det_mul]; exact hH.mul (P.archH_unit v)
    have hR : IsUnit (P.archG v * G).det := by rw [Matrix.det_mul]; exact (P.archG_unit v).mul hG
    -- Rank preserved by invertible left/right multiplication and field embedding `v.embedding`!
    have hmul_rk : ∀ {U A V : Matrix (Fin D) (Fin D) ℂ},
        IsUnit U.det → IsUnit V.det → (U * A * V).rank = A.rank := fun {U A V} hU hV => by
      change Module.finrank ℂ (LinearMap.range (Matrix.toLin' (U * A * V))) = Module.finrank ℂ (LinearMap.range (Matrix.toLin' A))
      have hsurj : Function.Surjective (Matrix.toLin' V) := fun y =>
        ⟨V⁻¹ *ᵥ y, by rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV, Matrix.one_mulVec]⟩
      have hinj : Function.Injective (Matrix.toLin' U) := fun x y hxy => by
        have h := congrArg (U⁻¹ *ᵥ ·) hxy; simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U hU] using h
      rw [Matrix.toLin'_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj),
        Matrix.toLin'_mul, LinearMap.range_comp]
      exact finrank_map_eq_of_inj hinj _
    rw [h1, hmul_rk hL hR]
    -- `((M i).map v.embedding).rank = (M i).rank` via `exists_full_rank_factorization`!
    obtain ⟨B, A, hBA, hBinj, hAsurj⟩ := exists_full_rank_factorization (M i)
    have hB_v : Function.Injective (Matrix.toLin' (B.map v.embedding)) := injective_toLin_map v.embedding hBinj
    have hA_v : Function.Surjective (Matrix.toLin' (A.map v.embedding)) := by
      obtain ⟨AR_lin, hAR⟩ := LinearMap.exists_rightInverse_of_surjective (Matrix.toLin' A) (LinearMap.range_eq_top.mpr hAsurj)
      let AR := LinearMap.toMatrix' AR_lin
      have hAR1 : A * AR = 1 := Matrix.toLin'.injective (by rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hAR, Matrix.toLin'_one])
      have hARv : A.map v.embedding * AR.map v.embedding = 1 := by
        rw [← Matrix.map_mul, hAR1, Matrix.map_one v.embedding (map_zero _) (map_one _)]
      intro y; refine ⟨AR.map v.embedding *ᵥ y, ?_⟩
      rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hARv, Matrix.one_mulVec]
    change Module.finrank ℂ (LinearMap.range (Matrix.toLin' ((M i).map v.embedding))) = (M i).rank
    conv_lhs => rw [hBA]
    rw [Matrix.map_mul, Matrix.toLin'_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hA_v),
      LinearMap.finrank_range_of_inj hB_v, Module.finrank_fin_fun]
  -- Uniform upper bound `U0` on `μ_{η, v}` for ALL `η ∈ (0, 1)`!
  let U0 : ℝ := Real.sqrt ((R : ℝ) * (D : ℝ)) + 2 * Real.log (1 + 2 * (D : ℝ))
  have hU0_pos : 0 < U0 := by
    have h1 : 0 < Real.sqrt ((R : ℝ) * (D : ℝ)) := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) hDpos)
    have h2 : 0 ≤ 2 * Real.log (1 + 2 * (D : ℝ)) := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    linarith
  have hreg11_le : ∀ (v : InfinitePlace K) (η : ℝ), 0 < η → η ≤ 1 →
      regObj (fun i => P.archOp v (M i)) η 1 1 ≤ U0 := fun v η hη hη1 => by
    dsimp only [regObj, U0]
    have hf1 : frobNormSq (1 : Matrix (Fin D) (Fin D) ℂ) = (D : ℝ) := by
      calc frobNormSq (1 : Matrix (Fin D) (Fin D) ℂ)
          = ∑ _i : Fin D, (1 : ℝ) := Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
            · intro hm; exact absurd (Finset.mem_univ i) hm
        _ = (D : ℝ) := by simp
    have hadj1 : (1 : Matrix (Fin D) (Fin D) ℂ).adjugate = 1 := Matrix.adjugate_one
    rw [hadj1, hf1]
    have hnuc11 : ∑ i : ι, nucNorm (1 * P.archOp v (M i) * 1) ≤ Real.sqrt ((R : ℝ) * (D : ℝ)) := by
      simp_rw [Matrix.one_mul, Matrix.mul_one]
      have h1 : ∑ i : ι, nucNorm (P.archOp v (M i)) ≤
          ∑ i : ι, Real.sqrt ((P.archOp v (M i)).rank : ℝ) * Real.sqrt (frobNormSq (P.archOp v (M i))) :=
        Finset.sum_le_sum fun i _ => nucNorm_le_sqrt_rank_frob _
      refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _).trans ?_)
      have hrk : ∀ i : ι, (P.archOp v (M i)).rank = (M i).rank := fun i => by
        have h := hrank_arch v 1 1 (by simp) (by simp) i; simpa using h
      simp_rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _), hrk, ← Nat.cast_sum]
      rw [← Real.sqrt_mul (Nat.cast_nonneg R)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hfrob_le_D v) (Nat.cast_nonneg R))
    have hlog_nn : 0 ≤ Real.log (1 + (D : ℝ) + (D : ℝ)) := Real.log_nonneg (by linarith)
    have h2 : η * Real.log (1 + (D : ℝ) + (D : ℝ)) + η * Real.log (1 + (D : ℝ) + (D : ℝ)) ≤
        2 * Real.log (1 + 2 * (D : ℝ)) := by
      have heq : 1 + (D : ℝ) + (D : ℝ) = 1 + 2 * (D : ℝ) := by ring
      rw [heq] at hlog_nn ⊢; nlinarith
    linarith
  -- Uniform lower bound `c_min > 0` on `μ_{η, v}`, uniform upper bound `X_max` on `x_{P_tilde}`,
  -- and uniform slope bound `M_op` independent of `η ∈ (0, 1)`!
  have hinf_ne : (Finset.univ : Finset (InfinitePlace K)).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h1 := sum_infWeight_eq_one K; rw [hemp, Finset.sum_empty] at h1; norm_num at h1
  let n_min : ℝ := Finset.univ.inf' hinf_ne (fun v : InfinitePlace K => infWeight v)
  have hn_min_pos : 0 < n_min := by
    obtain ⟨v0, _, hv0⟩ := Finset.exists_mem_eq_inf' hinf_ne (fun v : InfinitePlace K => infWeight v)
    rw [show n_min = infWeight v0 from hv0]; exact infWeight_pos v0
  let logU_pos : ℝ := max 0 (Real.log (U0 / (D : ℝ)))
  let c_min : ℝ := (D : ℝ) * Real.exp ((Real.log ((D + 1 : ℕ) : ℝ) - xF - (D : ℝ) * logU_pos) / ((D : ℝ) * n_min))
  have hc_min_pos : 0 < c_min := mul_pos hDpos (Real.exp_pos _)
  let X_max : ℝ := xF + (D : ℝ) * Real.log (U0 / (D : ℝ))
  let M_op : ℝ := max 0 ((D : ℝ) * Real.log (D : ℝ) + X_max)
  have hM_op_nn : 0 ≤ M_op := le_max_left _ _
  let C_err : ℝ := 4 * (D : ℝ) * M_op / c_min
  -- Core `η`-step: for EVERY `η ∈ (0, 1]`, `(1/2) * log (D + 1) ≤ xF + (1/2) * C_err * η`!
  have hstep_eta : ∀ η : ℝ, 0 < η → η ≤ 1 →
      (1 / 2 : ℝ) * Real.log ((D + 1 : ℕ) : ℝ) ≤ xF + (1 / 2 : ℝ) * C_err * η := by
    intro η hη hη1
    -- Step 1: Pick a regularized minimizer `(H_v, G_v)` at every infinite place `v`!
    have hex_min : ∀ v : InfinitePlace K,
        ∃ H G : Matrix (Fin D) (Fin D) ℂ, ‖H.det‖ = 1 ∧ ‖G.det‖ = 1 ∧
          ∀ H' G', ‖H'.det‖ = 1 → ‖G'.det‖ = 1 →
            regObj (fun i => P.archOp v (M i)) η H G ≤ regObj (fun i => P.archOp v (M i)) η H' G' :=
      fun v => exists_reg_minimizer (fun i => P.archOp v (M i)) hη
    choose H_v G_v hH_det hG_det hmin_v using hex_min
    have hH_u : ∀ v, IsUnit (H_v v).det := fun v =>
      isUnit_iff_ne_zero.mpr (fun h0 => by have := hH_det v; rw [h0, norm_zero] at this; norm_num at this)
    have hG_u : ∀ v, IsUnit (G_v v).det := fun v =>
      isUnit_iff_ne_zero.mpr (fun h0 => by have := hG_det v; rw [h0, norm_zero] at this; norm_num at this)
    let M'_v : InfinitePlace K → ι → Matrix (Fin D) (Fin D) ℂ := fun v i => H_v v * P.archOp v (M i) * G_v v
    let μ_v : InfinitePlace K → ℝ := fun v => ∑ i : ι, nucNorm (M'_v v i)
    -- `0 < μ_v v ≤ U0` at every `v`!
    have hμ_pos : ∀ v : InfinitePlace K, 0 < μ_v v := fun v => by
      have hex_nz : ∃ i : ι, 0 < (M i).rank := by
        by_contra hall; push Not at hall
        have h0 : R = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
        omega
      obtain ⟨i0, hi0⟩ := hex_nz
      have hrk0 : (M'_v v i0).rank = (M i0).rank := hrank_arch v (H_v v) (G_v v) (hH_u v) (hG_u v) i0
      have hcard : (Finset.univ.filter (fun r : Fin D => 0 < singVal (M'_v v i0) r)).card = (M i0).rank := by
        rw [card_pos_singVal_eq_rank, hrk0]
      have hne : (Finset.univ.filter (fun r : Fin D => 0 < singVal (M'_v v i0) r)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨r0, hr0⟩ := hne
      have hpos_i0 : 0 < nucNorm (M'_v v i0) :=
        Finset.sum_pos' (fun r _ => singVal_nonneg _ r) ⟨r0, Finset.mem_univ r0, (Finset.mem_filter.mp hr0).2⟩
      exact Finset.sum_pos' (fun i _ => nucNorm_nonneg _) ⟨i0, Finset.mem_univ i0, hpos_i0⟩
    have hμ_le_U0 : ∀ v : InfinitePlace K, μ_v v ≤ U0 := fun v => by
      have h1 := (hmin_v v 1 1 (by simp) (by simp)).trans (hreg11_le v η hη hη1)
      have hnn1 : 0 ≤ η * Real.log (1 + frobNormSq (H_v v) + frobNormSq (H_v v).adjugate) :=
        mul_nonneg hη.le (Real.log_nonneg (by linarith [frobNormSq_nonneg (H_v v), frobNormSq_nonneg (H_v v).adjugate]))
      have hnn2 : 0 ≤ η * Real.log (1 + frobNormSq (G_v v) + frobNormSq (G_v v).adjugate) :=
        mul_nonneg hη.le (Real.log_nonneg (by linarith [frobNormSq_nonneg (G_v v), frobNormSq_nonneg (G_v v).adjugate]))
      dsimp only [regObj, μ_v, M'_v] at h1 ⊢; linarith
    -- Step 2: Rescaled nuclear pair `P_tilde` with `∑_i nucNorm (P_tilde.archOp v (M i)) = D`!
    let sc : InfinitePlace K → ℝ := fun v => Real.sqrt ((D : ℝ) / μ_v v)
    have hsc_pos : ∀ v, 0 < sc v := fun v => Real.sqrt_pos.mpr (div_pos hDpos (hμ_pos v))
    let P_tilde : AdelicPair K D :=
      { archG := fun v => ((sc v : ℂ)) • (P.archG v * G_v v)
        archH := fun v => ((sc v : ℂ)) • (H_v v * P.archH v)
        archG_unit := fun v => by
          rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul]
          exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero D (Complex.ofReal_ne_zero.mpr (hsc_pos v).ne'))
            (mul_ne_zero (P.archG_unit v).ne_zero (hG_u v).ne_zero))
        archH_unit := fun v => by
          rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul]
          exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero D (Complex.ofReal_ne_zero.mpr (hsc_pos v).ne'))
            (mul_ne_zero (hH_u v).ne_zero (P.archH_unit v).ne_zero))
        finSupp := P.finSupp
        finData := P.finData
        finData_none := P.finData_none }
    have hPtilde_fin : P_tilde.IsFinContractive M := hfin
    have hPtilde_op : ∀ v i, P_tilde.archOp v (M i) = (((D : ℝ) / μ_v v : ℝ) : ℂ) • M'_v v i := fun v i => by
      dsimp only [P_tilde, M'_v, AdelicPair.archOp]
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (div_pos hDpos (hμ_pos v)).le]
      simp only [Matrix.mul_assoc]
    have hPtilde_sing : ∀ v i r, singVal (P_tilde.archOp v (M i)) r = ((D : ℝ) / μ_v v) * singVal (M'_v v i) r := fun v i r => by
      rw [hPtilde_op v i, singVal_smul, Complex.norm_real, Real.norm_of_nonneg (div_pos hDpos (hμ_pos v)).le]
    have hPtilde_nuc : ∀ v : InfinitePlace K, ∑ i : ι, nucNorm (P_tilde.archOp v (M i)) = (D : ℝ) := fun v => by
      have h1 : ∀ i, nucNorm (P_tilde.archOp v (M i)) = ((D : ℝ) / μ_v v) * nucNorm (M'_v v i) := fun i => by
        rw [hPtilde_op v i, nucNorm_smul, Complex.norm_real, Real.norm_of_nonneg (div_pos hDpos (hμ_pos v)).le]
      simp_rw [h1, ← Finset.mul_sum]; change ((D : ℝ) / μ_v v) * μ_v v = (D : ℝ)
      field_simp [(hμ_pos v).ne']
    let xT : ℝ := deg P_tilde.metricF ⊤ - deg P_tilde.metricE ⊤
    have hxT_eq : xT = xF + (D : ℝ) * ∑ v : InfinitePlace K, infWeight v * Real.log (μ_v v / (D : ℝ)) := by
      dsimp only [xT, xF]; rw [P_tilde.deg_diff_eq, P.deg_diff_eq, Finset.mul_sum]
      have harch : (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P_tilde.archH v).det * (P_tilde.archG v).det‖) =
          (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P.archH v).det * (P.archG v).det‖) +
          ∑ v : InfinitePlace K, (D : ℝ) * (infWeight v * Real.log (μ_v v / (D : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hdet_eq : ‖(P_tilde.archH v).det * (P_tilde.archG v).det‖ =
            ((D : ℝ) / μ_v v) ^ D * ‖(P.archH v).det * (P.archG v).det‖ := by
          dsimp only [P_tilde]
          rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul]
          have hrearr : ((sc v : ℂ) ^ D * ((H_v v).det * (P.archH v).det)) *
              ((sc v : ℂ) ^ D * ((P.archG v).det * (G_v v).det)) =
              (((sc v : ℂ) * (sc v : ℂ)) ^ D) * (((H_v v).det * (G_v v).det) * ((P.archH v).det * (P.archG v).det)) := by
            rw [mul_pow]; ring
          rw [hrearr, norm_mul, norm_mul, norm_mul, hH_det v, hG_det v, mul_one, one_mul,
            norm_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (div_pos hDpos (hμ_pos v)).le,
            Complex.norm_real, Real.norm_of_nonneg (div_pos hDpos (hμ_pos v)).le]
        rw [hdet_eq, Real.log_mul (pow_pos (div_pos hDpos (hμ_pos v)) D).ne'
          (norm_pos_iff.mpr (mul_ne_zero (P.archH_unit v).ne_zero (P.archG_unit v).ne_zero)).ne',
          Real.log_pow, show (D : ℝ) / μ_v v = (μ_v v / (D : ℝ))⁻¹ by field_simp [hDpos.ne', (hμ_pos v).ne'],
          Real.log_inv]
        ring
      rw [harch]; change _ + _ = _; ring
    -- Apply `strictlyFull_nuclear_deg_diff_ge_log_D_add_one` to `P_tilde`!
    have hxT_ge_log : Real.log ((D + 1 : ℕ) : ℝ) ≤ xT :=
      strictlyFull_nuclear_deg_diff_ge_log_D_add_one hD hstrict P_tilde hPtilde_fin fun v => (hPtilde_nuc v).le
    -- Deduce uniform bounds `c_min ≤ μ_v v` and `xT ≤ X_max`!
    have hxT_le_Xmax : xT ≤ X_max := by
      rw [hxT_eq]; dsimp only [X_max]
      have hsum : ∑ v : InfinitePlace K, infWeight v * Real.log (μ_v v / (D : ℝ)) ≤ Real.log (U0 / (D : ℝ)) := by
        calc ∑ v : InfinitePlace K, infWeight v * Real.log (μ_v v / (D : ℝ))
            ≤ ∑ v : InfinitePlace K, infWeight v * Real.log (U0 / (D : ℝ)) :=
              Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
                (Real.log_le_log (div_pos (hμ_pos v) hDpos) (div_le_div_of_nonneg_right (hμ_le_U0 v) hDpos.le))
                (infWeight_nonneg v)
          _ = Real.log (U0 / (D : ℝ)) := by rw [← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
      nlinarith
    have hμ_ge_cmin : ∀ v0 : InfinitePlace K, c_min ≤ μ_v v0 := fun v0 => by
      have h1 : Real.log ((D + 1 : ℕ) : ℝ) - xF ≤ (D : ℝ) * ∑ v : InfinitePlace K, infWeight v * Real.log (μ_v v / (D : ℝ)) := by
        linarith [hxT_eq, hxT_ge_log]
      have hsplit : ∑ v : InfinitePlace K, infWeight v * Real.log (μ_v v / (D : ℝ)) =
          infWeight v0 * Real.log (μ_v v0 / (D : ℝ)) +
          ∑ v ∈ Finset.univ.erase v0, infWeight v * Real.log (μ_v v / (D : ℝ)) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ v0)).symm
      have hrest : ∑ v ∈ Finset.univ.erase v0, infWeight v * Real.log (μ_v v / (D : ℝ)) ≤ logU_pos := by
        have hle_each : ∀ v ∈ Finset.univ.erase v0, infWeight v * Real.log (μ_v v / (D : ℝ)) ≤ infWeight v * logU_pos := fun v _ =>
          mul_le_mul_of_nonneg_left ((Real.log_le_log (div_pos (hμ_pos v) hDpos)
            (div_le_div_of_nonneg_right (hμ_le_U0 v) hDpos.le)).trans (le_max_right _ _)) (infWeight_nonneg v)
        calc ∑ v ∈ Finset.univ.erase v0, infWeight v * Real.log (μ_v v / (D : ℝ))
            ≤ ∑ v ∈ Finset.univ.erase v0, infWeight v * logU_pos := Finset.sum_le_sum hle_each
          _ ≤ ∑ v : InfinitePlace K, infWeight v * logU_pos :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun v _ _ =>
                mul_nonneg (infWeight_nonneg v) (le_max_left _ _)
          _ = logU_pos := by rw [← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
      have hv0_log : (Real.log ((D + 1 : ℕ) : ℝ) - xF - (D : ℝ) * logU_pos) ≤
          (D : ℝ) * infWeight v0 * Real.log (μ_v v0 / (D : ℝ)) := by nlinarith
      by_cases hneg : Real.log (μ_v v0 / (D : ℝ)) ≤ 0
      · have hnv0_ge : n_min ≤ infWeight v0 := Finset.inf'_le _ (Finset.mem_univ v0)
        have hDnv : (D : ℝ) * n_min ≤ (D : ℝ) * infWeight v0 := mul_le_mul_of_nonneg_left hnv0_ge hDpos.le
        have hmul : (D : ℝ) * infWeight v0 * Real.log (μ_v v0 / (D : ℝ)) ≤ (D : ℝ) * n_min * Real.log (μ_v v0 / (D : ℝ)) := by
          nlinarith
        have hdiv : (Real.log ((D + 1 : ℕ) : ℝ) - xF - (D : ℝ) * logU_pos) / ((D : ℝ) * n_min) ≤ Real.log (μ_v v0 / (D : ℝ)) :=
          (div_le_iff₀ (mul_pos hDpos hn_min_pos)).mpr (by linarith)
        have hexp := Real.exp_le_exp.mpr hdiv
        rw [Real.exp_log (div_pos (hμ_pos v0) hDpos)] at hexp
        have hm := mul_le_mul_of_nonneg_left hexp hDpos.le
        dsimp only [c_min]; rwa [mul_div_cancel₀ _ hDpos.ne'] at hm
      · push Not at hneg
        have hD_le : (D : ℝ) ≤ μ_v v0 := by
          have := Real.exp_le_exp.mpr hneg.le
          rw [Real.exp_zero, Real.exp_log (div_pos (hμ_pos v0) hDpos)] at this
          exact (one_le_div hDpos).mp this
        -- Also `c_min ≤ D` since `log(D+1) - xF - D * logU_pos ≤ 0`? Wait: handle both signs cleanly!
        have h1_le : c_min ≤ μ_v v0 := by
          by_cases hnum : Real.log ((D + 1 : ℕ) : ℝ) - xF - (D : ℝ) * logU_pos ≤ 0
          · have hexp_le : Real.exp ((Real.log ((D + 1 : ℕ) : ℝ) - xF - (D : ℝ) * logU_pos) / ((D : ℝ) * n_min)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hnum (mul_pos hDpos hn_min_pos).le)
            calc c_min ≤ (D : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp_le hDpos.le
              _ = (D : ℝ) := mul_one _
              _ ≤ μ_v v0 := hD_le
          · push Not at hnum
            -- Impossible since `log(D+1) ≤ xT ≤ xF + D * log(U0/D) ≤ xF + D * logU_pos`!
            have : xT ≤ xF + (D : ℝ) * logU_pos := by
              have : Real.log (U0 / (D : ℝ)) ≤ logU_pos := le_max_right _ _
              dsimp only [X_max] at hxT_le_Xmax; nlinarith
            linarith
        exact h1_le
    -- Pick SVDs of `M'_v v i` at every `(v, i)`!
    have hex_svd : ∀ (v : InfinitePlace K) (i : ι), ∃ U V : Matrix (Fin D) (Fin D) ℂ,
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
        M'_v v i = U * Matrix.diagonal (fun r => (singVal (M'_v v i) r : ℂ)) * Vᴴ :=
      fun v i => exists_svd (M'_v v i)
    choose Ui Vi hUil hUir hVil hVir hSVD_M' using hex_svd
    -- Note `singVal (M'_v v i) r > 0` iff `r.1 < (M i).rank`!
    have hsing_pos_iff : ∀ (v : InfinitePlace K) (i : ι) (r : Fin D),
        0 < singVal (M'_v v i) r ↔ r.1 < (M i).rank := fun v i r => by
      have hcard : (Finset.univ.filter (fun k : Fin D => 0 < singVal (M'_v v i) k)).card = (M i).rank := by
        rw [card_pos_singVal_eq_rank, hrank_arch v (H_v v) (G_v v) (hH_u v) (hG_u v) i]
      let S := Finset.univ.filter (fun k : Fin D => 0 < singVal (M'_v v i) k)
      have hSeq : S = Finset.univ.filter (fun k : Fin D => k.1 < S.card) := by
        by_contra hne
        have hnot : ¬ S ⊆ Finset.univ.filter (fun k : Fin D => k.1 < S.card) := fun hsub => by
          have hSc : S.card ≤ D := by simpa using Finset.card_le_univ S
          have hle : (Finset.univ.filter (fun k : Fin D => k.1 < S.card)).card ≤ S.card := by
            have heq : Finset.univ.filter (fun k : Fin D => k.1 < S.card) = Finset.image (Fin.castLEEmb hSc) Finset.univ := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun h => ⟨⟨k.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
            rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hSc).injective, Finset.card_univ, Fintype.card_fin]
          exact hne (Finset.eq_of_subset_of_card_le hsub hle)
        rw [Finset.subset_iff] at hnot; push Not at hnot
        obtain ⟨y, hyS, hy_ge⟩ := hnot
        have hy_ge' : S.card ≤ y.1 := by simpa using hy_ge
        have hsub_le : Finset.univ.filter (fun k : Fin D => k.1 ≤ y.1) ⊆ S := fun k hk =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_lt_of_le (Finset.mem_filter.mp hyS).2 (singVal_antitone _ (Finset.mem_filter.mp hk).2)⟩
        have hcard_le := Finset.card_le_card hsub_le
        have hcard_y : (Finset.univ.filter (fun k : Fin D => k.1 ≤ y.1)).card = y.1 + 1 := by
          have hy1 : y.1 + 1 ≤ D := y.2
          have heq : Finset.univ.filter (fun k : Fin D => k.1 ≤ y.1) = Finset.image (Fin.castLEEmb hy1) Finset.univ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h => ⟨⟨k.1, by omega⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact Nat.le_of_lt_succ a.2⟩
          rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hy1).injective, Finset.card_univ, Fintype.card_fin]
        omega
      rw [← hcard]; have hm := Finset.ext_iff.mp hSeq r; simpa [S] using hm
    have hsing0_pos_iff : ∀ (v : InfinitePlace K) (i : ι) (r : Fin D),
        0 < singVal (P.archOp v (M i)) r ↔ r.1 < (M i).rank := fun v i r => by
      have hcard : (Finset.univ.filter (fun k : Fin D => 0 < singVal (P.archOp v (M i)) k)).card = (M i).rank := by
        rw [card_pos_singVal_eq_rank]
        have h := hrank_arch v 1 1 (by simp) (by simp) i; simpa using h
      let S := Finset.univ.filter (fun k : Fin D => 0 < singVal (P.archOp v (M i)) k)
      have hSeq : S = Finset.univ.filter (fun k : Fin D => k.1 < S.card) := by
        by_contra hne
        have hnot : ¬ S ⊆ Finset.univ.filter (fun k : Fin D => k.1 < S.card) := fun hsub => by
          have hSc : S.card ≤ D := by simpa using Finset.card_le_univ S
          have hle : (Finset.univ.filter (fun k : Fin D => k.1 < S.card)).card ≤ S.card := by
            have heq : Finset.univ.filter (fun k : Fin D => k.1 < S.card) = Finset.image (Fin.castLEEmb hSc) Finset.univ := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              exact ⟨fun h => ⟨⟨k.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
            rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hSc).injective, Finset.card_univ, Fintype.card_fin]
          exact hne (Finset.eq_of_subset_of_card_le hsub hle)
        rw [Finset.subset_iff] at hnot; push Not at hnot
        obtain ⟨y, hyS, hy_ge⟩ := hnot
        have hy_ge' : S.card ≤ y.1 := by simpa using hy_ge
        have hsub_le : Finset.univ.filter (fun k : Fin D => k.1 ≤ y.1) ⊆ S := fun k hk =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_lt_of_le (Finset.mem_filter.mp hyS).2 (singVal_antitone _ (Finset.mem_filter.mp hk).2)⟩
        have hcard_le := Finset.card_le_card hsub_le
        have hcard_y : (Finset.univ.filter (fun k : Fin D => k.1 ≤ y.1)).card = y.1 + 1 := by
          have hy1 : y.1 + 1 ≤ D := y.2
          have heq : Finset.univ.filter (fun k : Fin D => k.1 ≤ y.1) = Finset.image (Fin.castLEEmb hy1) Finset.univ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h => ⟨⟨k.1, by omega⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact Nat.le_of_lt_succ a.2⟩
          rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hy1).injective, Finset.card_univ, Fintype.card_fin]
        omega
      rw [← hcard]; have hm := Finset.ext_iff.mp hSeq r; simpa [S] using hm
    -- Define the scaled nuclear entropy `H_ent v := -∑ i, ∑ r < rank (M i), p_tilde log p_tilde`!
    let pT : InfinitePlace K → ι → Fin D → ℝ := fun v i r => singVal (P_tilde.archOp v (M i)) r
    let negH : InfinitePlace K → ℝ := fun v =>
      ∑ i : ι, ∑ r : Fin (M i).rank,
        pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_le i)⟩ *
        Real.log (pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_le i)⟩)
    -- **Step 3 (Variation 1 — Exact Frobenius Bridge)**: `xT + (1/2) * ∑_v n_v * negH v ≤ xF`!
    have hvar1 : xT + (1 / 2 : ℝ) * ∑ v : InfinitePlace K, infWeight v * negH v ≤ xF := by
      -- Prove pointwise at every infinite place `v`: `D * log (μ_v v / D) + (1/2) * negH v ≤ 0`!
      have hloc : ∀ v : InfinitePlace K, (D : ℝ) * Real.log (μ_v v / (D : ℝ)) + (1 / 2 : ℝ) * negH v ≤ 0 := fun v => by
        obtain ⟨X, U1, hX, hXtr, hU1l, hU1r, hH_pol, dX, hfrobX⟩ := exists_left_polar_expHerm (hH_det v)
        obtain ⟨Y, U2, hY, hYtr, hU2l, hU2r, hG_pol, dY, hfrobY⟩ := exists_right_polar_expHerm (hG_det v)
        have hpol_var := reg_minimizer_polar_var hη (hH_det v) (hG_det v) (hmin_v v) hX hY hXtr hYtr
          dX dY hfrobX hfrobY (Ui v) (Vi v) (hUil v) (hUir v) (hVil v) (hVir v) (hSVD_M' v)
        -- For every slice `i`, apply `compound_slope_le_secant` with `B = -X`, `A = Y`, `T = 1` + Abel summation!
        have hslice_log : ∀ i : ι,
            ∑ r : Fin D, singVal (M'_v v i) r * (((Ui v i)ᴴ * X * Ui v i) r r + ((Vi v i)ᴴ * Y * Vi v i) r r).re ≤
            ∑ r : Fin (M i).rank,
              singVal (M'_v v i) ⟨r.1, lt_of_lt_of_le r.2 (hrk_le i)⟩ *
              (Real.log (singVal (P.archOp v (M i)) ⟨r.1, lt_of_lt_of_le r.2 (hrk_le i)⟩) -
               Real.log (singVal (M'_v v i) ⟨r.1, lt_of_lt_of_le r.2 (hrk_le i)⟩)) := fun i => by
          have hrkD : (M i).rank ≤ D := hrk_le i
          -- Truncate LHS sum over `Fin D` to `Fin (M i).rank` since `singVal = 0` for `r ≥ rank (M i)`!
          have htrunc : ∑ r : Fin D, singVal (M'_v v i) r * (((Ui v i)ᴴ * X * Ui v i) r r + ((Vi v i)ᴴ * Y * Vi v i) r r).re =
              ∑ r : Fin (M i).rank, singVal (M'_v v i) ⟨r.1, lt_of_lt_of_le r.2 hrkD⟩ *
                (((Ui v i)ᴴ * X * Ui v i) ⟨r.1, lt_of_lt_of_le r.2 hrkD⟩ ⟨r.1, lt_of_lt_of_le r.2 hrkD⟩ +
                 ((Vi v i)ᴴ * Y * Vi v i) ⟨r.1, lt_of_lt_of_le r.2 hrkD⟩ ⟨r.1, lt_of_lt_of_le r.2 hrkD⟩).re := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin D => r.1 < (M i).rank)]
            have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin D => ¬ r.1 < (M i).rank),
                singVal (M'_v v i) r * (((Ui v i)ᴴ * X * Ui v i) r r + ((Vi v i)ᴴ * Y * Vi v i) r r).re = 0 :=
              Finset.sum_eq_zero fun r hr => by
                have hs0 : singVal (M'_v v i) r = 0 :=
                  le_antisymm (not_lt.mp (fun h => (Finset.mem_filter.mp hr).2 ((hsing_pos_iff v i r).mp h))) (singVal_nonneg _ _)
                rw [hs0, zero_mul]
            rw [h0, add_zero]
            exact Finset.sum_bij (fun r hr => (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin (M i).rank))
              (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 hrkD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
              (fun _ _ => rfl)
          rw [htrunc]
          refine abel_sum_le_of_partial_sum_le
            (fun r => singVal_nonneg _ _)
            (fun r1 r2 h12 => singVal_antitone _ h12)
            fun h hh => ?_
          by_cases hh0 : h = 0
          · subst hh0; simp
          have hh1 : 1 ≤ h := by omega
          have hhD : h ≤ D := hh.trans hrkD
          have hpos_h : 0 < singVal (M'_v v i) ⟨h - 1, by omega⟩ := (hsing_pos_iff v i ⟨h - 1, by omega⟩).mpr (by dsimp; omega)
          have hnegX : (-X).IsHermitian := by unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_neg, hX]
          have hcmp := compound_slope_le_secant hh1 hhD (hUil v i) (hUir v i) (hVil v i) (hVir v i)
            (hSVD_M' v i) hpos_h hY hnegX one_pos
          -- Evaluate `expHerm (-X) hnegX (-1) * M'_v v i * expHerm Y hY 1 = U1 * P.archOp v (M i) * U2`!
          have hexp_negX : expHerm (-X) hnegX (-1) = expHerm X hX 1 := by
            let U_x : Matrix (Fin D) (Fin D) ℂ := (hX.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
            have hdiag : -X = U_x * Matrix.diagonal (fun k => (-hX.eigenvalues k : ℂ)) * U_xᴴ := by
              conv_lhs => rw [spectral_theorem_eq hX]
              rw [← Matrix.neg_mul, ← Matrix.mul_neg]; congr 2; ext a b; by_cases hab : a = b
              · subst hab; simp [Matrix.diagonal_apply]
              · simp [Matrix.diagonal_apply, hab]
            have h1 := expHerm_eq_of_unitary_diag hnegX (fun k => -hX.eigenvalues k)
              (Unitary.coe_star_mul_self hX.eigenvectorUnitary) (Unitary.coe_mul_star_self hX.eigenvectorUnitary) hdiag (-1)
            rw [h1]; unfold expHerm; congr 2; ext a b; by_cases hab : a = b
            · subst hab; simp [Matrix.diagonal_apply]
            · simp [Matrix.diagonal_apply, hab]
          have hmat_t1 : expHerm (-X) hnegX (-1) * M'_v v i * expHerm Y hY 1 = U1 * P.archOp v (M i) * U2 := by
            rw [hexp_negX]; dsimp only [M'_v]; rw [hH_pol, hG_pol]
            calc expHerm X hX 1 * (expHerm X hX (-1) * U1 * P.archOp v (M i) * (U2 * expHerm Y hY (-1))) * expHerm Y hY 1
                = (expHerm X hX 1 * expHerm X hX (-1)) * U1 * P.archOp v (M i) * U2 * (expHerm Y hY (-1) * expHerm Y hY 1) := by
                  simp only [Matrix.mul_assoc]
              _ = U1 * P.archOp v (M i) * U2 := by
                  rw [← expHerm_add, ← expHerm_add, add_neg_cancel, neg_add_cancel, expHerm_zero, expHerm_zero,
                    Matrix.one_mul, Matrix.mul_one]
          have hop_t1 : (1 / 2 : ℝ) * Real.log (opNormSq (compoundMat h (expHerm (-X) hnegX (-1) * M'_v v i * expHerm Y hY 1))) =
              ∑ r : Fin h, Real.log (singVal (P.archOp v (M i)) ⟨r.1, lt_of_lt_of_le r.2 hhD⟩) := by
            rw [hmat_t1, opNormSq_compoundMat_eq_prod_singValSq hhD]
            have hsing_u : ∀ r : Fin D, singValSq (U1 * P.archOp v (M i) * U2) r = singValSq (P.archOp v (M i)) r := fun r => by
              rw [singValSq_unitary_mul_right hU2r, singValSq_unitary_mul_left hU1l]
            simp_rw [hsing_u, ← singVal_sq]
            rw [Real.log_prod fun r _ => (sq_pos_of_pos ((hsing0_pos_iff v i _).mpr (by dsimp; omega))).ne', Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [Real.log_pow]; push_cast; ring
          rw [hop_t1, div_one] at hcmp
          have hL_rew : ∑ r ∈ Finset.univ.filter (fun r : Fin (M i).rank => r.1 < h),
                (((Ui v i)ᴴ * X * Ui v i) ⟨r.1, lt_of_lt_of_le r.2 hrkD⟩ ⟨r.1, lt_of_lt_of_le r.2 hrkD⟩ +
                 ((Vi v i)ᴴ * Y * Vi v i) ⟨r.1, lt_of_lt_of_le r.2 hrkD⟩ ⟨r.1, lt_of_lt_of_le r.2 hrkD⟩).re =
              ∑ r : Fin h, (((Vi v i)ᴴ * Y * Vi v i) ⟨r.1, lt_of_lt_of_le r.2 hhD⟩ ⟨r.1, lt_of_lt_of_le r.2 hhD⟩ -
                ((Ui v i)ᴴ * (-X) * Ui v i) ⟨r.1, lt_of_lt_of_le r.2 hhD⟩ ⟨r.1, lt_of_lt_of_le r.2 hhD⟩).re := by
            refine Finset.sum_bij (fun r hr => (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin h))
              (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 hh⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
              fun r _ => by
                rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, sub_neg_eq_add, add_comm]
          have hR_rew : ∑ r ∈ Finset.univ.filter (fun r : Fin (M i).rank => r.1 < h),
                (Real.log (singVal (P.archOp v (M i)) ⟨r.1, lt_of_lt_of_le r.2 hrkD⟩) -
                 Real.log (singVal (M'_v v i) ⟨r.1, lt_of_lt_of_le r.2 hrkD⟩)) =
              (∑ r : Fin h, Real.log (singVal (P.archOp v (M i)) ⟨r.1, lt_of_lt_of_le r.2 hhD⟩)) -
              (∑ r : Fin h, Real.log (singVal (M'_v v i) ⟨r.1, lt_of_lt_of_le r.2 hhD⟩)) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_bij (fun r hr => (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin h))
              (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 hh⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
              (fun _ _ => rfl)
          rw [hL_rew, hR_rew]; exact hcmp
        -- Sum over `i : ι` and apply weighted Jensen to `(s_{i,r}^2 / p_{i,r})` with weights `p_{i,r} / μ_v v`!
        let Idx := Σ i : ι, Fin (M i).rank
        let hrk_i : ∀ i : ι, (M i).rank ≤ D := hrk_le
        let p_idx : Idx → ℝ := fun ⟨i, r⟩ => singVal (M'_v v i) ⟨r.1, lt_of_lt_of_le r.2 (hrk_i i)⟩
        let s_idx : Idx → ℝ := fun ⟨i, r⟩ => singVal (P.archOp v (M i)) ⟨r.1, lt_of_lt_of_le r.2 (hrk_i i)⟩
        have hp_pos : ∀ q : Idx, 0 < p_idx q := fun ⟨i, r⟩ => (hsing_pos_iff v i _).mpr r.2
        have hs_pos : ∀ q : Idx, 0 < s_idx q := fun ⟨i, r⟩ => (hsing0_pos_iff v i _).mpr r.2
        have hp_sum : ∑ q : Idx, p_idx q = μ_v v := by
          rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ => ?_
          unfold nucNorm
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin D => r.1 < (M i).rank)]
          have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin D => ¬ r.1 < (M i).rank), singVal (M'_v v i) r = 0 :=
            Finset.sum_eq_zero fun r hr => le_antisymm (not_lt.mp fun h => (Finset.mem_filter.mp hr).2 ((hsing_pos_iff v i r).mp h)) (singVal_nonneg _ _)
          rw [h0, add_zero]
          exact (Finset.sum_bij (fun r hr => (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin (M i).rank))
            (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 (hrk_i i)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
            (fun _ _ => rfl)).symm
        have hs_sq_sum : ∑ q : Idx, (s_idx q) ^ 2 ≤ (D : ℝ) := by
          rw [Fintype.sum_sigma]
          refine (Finset.sum_le_sum fun i _ => ?_).trans (hfrob_le_D v)
          rw [← sum_singVal_sq_eq_frobNormSq]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin D => r.1 < (M i).rank)]
          have hnn : 0 ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin D => ¬ r.1 < (M i).rank), (singVal (P.archOp v (M i)) r) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have heq : ∑ r : Fin (M i).rank, (s_idx ⟨i, r⟩) ^ 2 =
              ∑ r ∈ Finset.univ.filter (fun r : Fin D => r.1 < (M i).rank), (singVal (P.archOp v (M i)) r) ^ 2 :=
            (Finset.sum_bij (fun r hr => (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin (M i).rank))
              (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 (hrk_i i)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
              (fun _ _ => rfl)).symm
          linarith
        have htot_nonneg : 0 ≤ ∑ q : Idx, p_idx q * (Real.log (s_idx q) - Real.log (p_idx q)) := by
          rw [Fintype.sum_sigma]
          exact hpol_var.trans (Finset.sum_le_sum fun i _ => hslice_log i)
        -- Weighted Jensen on `z_q = s_idx q ^ 2 / p_idx q` with weights `w_q = p_idx q / μ_v v`!
        have hj := weighted_jensen_log (Finset.univ : Finset Idx)
          (fun q => p_idx q / μ_v v) (fun q => (s_idx q) ^ 2 / p_idx q)
          (fun q _ => div_nonneg (hp_pos q).le (hμ_pos v).le)
          (by rw [← Finset.sum_div, hp_sum, div_self (hμ_pos v).ne'])
          (fun q _ => div_pos (sq_pos_of_pos (hs_pos q)) (hp_pos q))
        have hj_rhs : ∑ q : Idx, (p_idx q / μ_v v) * ((s_idx q) ^ 2 / p_idx q) ≤ (D : ℝ) / μ_v v := by
          have h1 : ∀ q : Idx, (p_idx q / μ_v v) * ((s_idx q) ^ 2 / p_idx q) = (s_idx q) ^ 2 / μ_v v := fun q => by
            field_simp [(hp_pos q).ne', (hμ_pos v).ne']
          simp_rw [h1, ← Finset.sum_div]
          exact div_le_div_of_nonneg_right hs_sq_sum (hμ_pos v).le
        have hsum_z_pos : 0 < ∑ q : Idx, (p_idx q / μ_v v) * ((s_idx q) ^ 2 / p_idx q) := by
          have h1 : ∀ q : Idx, (p_idx q / μ_v v) * ((s_idx q) ^ 2 / p_idx q) = (s_idx q) ^ 2 / μ_v v := fun q => by
            field_simp [(hp_pos q).ne', (hμ_pos v).ne']
          simp_rw [h1]
          have hex : ∃ q : Idx, True := by
            have hex_nz : ∃ i : ι, 0 < (M i).rank := by
              by_contra hall; push Not at hall
              have : R = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i); omega
            obtain ⟨i0, hi0⟩ := hex_nz; exact ⟨⟨i0, ⟨0, hi0⟩⟩, trivial⟩
          obtain ⟨q0, _⟩ := hex
          exact Finset.sum_pos' (fun q _ => div_nonneg (sq_nonneg _) (hμ_pos v).le)
            ⟨q0, Finset.mem_univ q0, div_pos (sq_pos_of_pos (hs_pos q0)) (hμ_pos v)⟩
        have hj_bound : ∑ q : Idx, (p_idx q / μ_v v) * Real.log ((s_idx q) ^ 2 / p_idx q) ≤ Real.log ((D : ℝ) / μ_v v) :=
          hj.trans (Real.log_le_log hsum_z_pos hj_rhs)
        have hsplit_log : ∑ q : Idx, (p_idx q / μ_v v) * Real.log ((s_idx q) ^ 2 / p_idx q) =
            (2 / μ_v v) * (∑ q : Idx, p_idx q * (Real.log (s_idx q) - Real.log (p_idx q))) +
            ∑ q : Idx, (p_idx q / μ_v v) * Real.log (p_idx q) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Real.log_div (sq_pos_of_pos (hs_pos q)).ne' (hp_pos q).ne', Real.log_pow]; push_cast; ring
        have hp_log_le : ∑ q : Idx, (p_idx q / μ_v v) * Real.log (p_idx q) ≤ Real.log ((D : ℝ) / μ_v v) := by
          have hnn := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hμ_pos v).le) htot_nonneg
          linarith
        -- Convert `p_idx` to `pT = (D / μ_v v) * p_idx`!
        have hnegH_eq : negH v = (D : ℝ) * ((∑ q : Idx, (p_idx q / μ_v v) * Real.log (p_idx q)) + Real.log ((D : ℝ) / μ_v v)) := by
          dsimp only [negH]
          rw [← Fintype.sum_sigma (fun q : Idx => pT v q.1 ⟨q.2.1, lt_of_lt_of_le q.2.2 (hrk_i q.1)⟩ *
            Real.log (pT v q.1 ⟨q.2.1, lt_of_lt_of_le q.2.2 (hrk_i q.1)⟩))]
          have hterm : ∀ q : Idx,
              pT v q.1 ⟨q.2.1, lt_of_lt_of_le q.2.2 (hrk_i q.1)⟩ *
                Real.log (pT v q.1 ⟨q.2.1, lt_of_lt_of_le q.2.2 (hrk_i q.1)⟩) =
              (D : ℝ) * ((p_idx q / μ_v v) * Real.log (p_idx q) + (p_idx q / μ_v v) * Real.log ((D : ℝ) / μ_v v)) := fun ⟨i, r⟩ => by
            have heq : pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_i i)⟩ = ((D : ℝ) / μ_v v) * p_idx ⟨i, r⟩ := hPtilde_sing v i _
            rw [heq, Real.log_mul (div_pos hDpos (hμ_pos v)).ne' (hp_pos ⟨i, r⟩).ne']
            ring
          calc ∑ q : Idx, pT v q.1 ⟨q.2.1, lt_of_lt_of_le q.2.2 (hrk_i q.1)⟩ *
                  Real.log (pT v q.1 ⟨q.2.1, lt_of_lt_of_le q.2.2 (hrk_i q.1)⟩)
              = ∑ q : Idx, (D : ℝ) * ((p_idx q / μ_v v) * Real.log (p_idx q) +
                  (p_idx q / μ_v v) * Real.log ((D : ℝ) / μ_v v)) := Finset.sum_congr rfl fun q _ => hterm q
            _ = (D : ℝ) * ((∑ q : Idx, (p_idx q / μ_v v) * Real.log (p_idx q)) +
                  (∑ q : Idx, p_idx q / μ_v v) * Real.log ((D : ℝ) / μ_v v)) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
            _ = (D : ℝ) * ((∑ q : Idx, (p_idx q / μ_v v) * Real.log (p_idx q)) + Real.log ((D : ℝ) / μ_v v)) := by
                rw [← Finset.sum_div, hp_sum, div_self (hμ_pos v).ne', one_mul]
        have hlog_inv : Real.log ((D : ℝ) / μ_v v) = -Real.log (μ_v v / (D : ℝ)) := by
          rw [show (D : ℝ) / μ_v v = (μ_v v / (D : ℝ))⁻¹ by field_simp [hDpos.ne', (hμ_pos v).ne'], Real.log_inv]
        rw [hnegH_eq]
        nlinarith [hlog_inv]
      rw [hxT_eq, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      have hsum_np : ∑ v : InfinitePlace K,
          ((D : ℝ) * (infWeight v * Real.log (μ_v v / (D : ℝ))) + (1 / 2 : ℝ) * (infWeight v * negH v)) ≤ 0 := by
        refine Finset.sum_nonpos fun v _ => ?_
        have h1 := mul_nonpos_of_nonneg_of_nonpos (infWeight_nonneg v) (hloc v)
        linarith
      linarith
    -- **Step 4 (Variation 2 — Entropy Bound)**: `0 ≤ xT + ∑_v n_v * negH v + C_err * η`!
    have hvar2 : -(C_err * η) ≤ xT + ∑ v : InfinitePlace K, infWeight v * negH v := by
      let P0 := P_tilde.normalizeDegZero
      have hE0 := P_tilde.normalizeDegZero_degE hD1
      have hF0 := P_tilde.normalizeDegZero_degF hD1
      have hfin0 := P_tilde.normalizeDegZero_isFinContractive hPtilde_fin
      have hen0 : ∑ v : InfinitePlace K, infWeight v * ∑ i : ι, nucNorm (P0.archOp v (M i)) ≤
          (D : ℝ) * Real.exp (X_max / (D : ℝ)) := by
        have h1 := P_tilde.normalizeDegZero_nuc_energy_le hD1 fun v => (hPtilde_nuc v).le
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hxT_le_Xmax hDpos.le)) hDpos.le)
      obtain ⟨hnE⟩ := exists_hn_filtration hD1 P0.metricE
      obtain ⟨hnF⟩ := exists_hn_filtration hD1 P0.metricF
      obtain ⟨hslE, hslF⟩ := hn_slopes_abs_le_of_nuclear hD hstrict P0 hfin0 hE0 hF0 hnE hnF hen0
      -- Build canonical HN slope operators `A_hn v` and `B_hn v` at every infinite place `v`!
      have hex_A : ∀ v : InfinitePlace K, ∃ (A_hn : Matrix (Fin D) (Fin D) ℂ) (hA : A_hn.IsHermitian),
          A_hn.trace.re = 0 ∧ (∀ k : Fin D, |hA.eigenvalues k| ≤ M_op) ∧
          (∀ (Q : Matrix (Fin D) (Fin D) K) (isrc : Fin D → Fin hnE.p) (U T : Matrix (Fin D) (Fin D) ℂ),
            IsUnit Q.det → Monotone isrc →
            (∀ r : Fin (hnE.p + 1), hnE.sub r = Submodule.span K {w | ∃ c : Fin D, (isrc c).1 < r.1 ∧ w = fun u => Q u c}) →
            Uᴴ * U = 1 → U * Uᴴ = 1 → T.BlockTriangular id →
            P0.metricE.archMat v * Q.map v.embedding = U * T →
            Uᴴ * A_hn * U = Matrix.diagonal (fun c => (hnE.slope_val (isrc c) : ℂ))) := fun v => by
        obtain ⟨A, hA, htr, heig, hcan⟩ := exists_canonical_hn_op hD1 P0.metricE hnE v
        refine ⟨A, hA, htr hE0, fun k => ?_, hcan⟩
        obtain ⟨i, hi⟩ := heig k; rw [hi]; exact (hslE i).trans (le_max_right _ _)
      have hex_B : ∀ v : InfinitePlace K, ∃ (B_hn : Matrix (Fin D) (Fin D) ℂ) (hB : B_hn.IsHermitian),
          B_hn.trace.re = 0 ∧ (∀ k : Fin D, |hB.eigenvalues k| ≤ M_op) ∧
          (∀ (Q : Matrix (Fin D) (Fin D) K) (jtgt : Fin D → Fin hnF.p) (U T : Matrix (Fin D) (Fin D) ℂ),
            IsUnit Q.det → Monotone jtgt →
            (∀ s : Fin (hnF.p + 1), hnF.sub s = Submodule.span K {w | ∃ d : Fin D, (jtgt d).1 < s.1 ∧ w = fun u => Q u d}) →
            Uᴴ * U = 1 → U * Uᴴ = 1 → T.BlockTriangular id →
            P0.metricF.archMat v * Q.map v.embedding = U * T →
            Uᴴ * B_hn * U = Matrix.diagonal (fun d => (hnF.slope_val (jtgt d) : ℂ))) := fun v => by
        obtain ⟨B, hB, htr, heig, hcan⟩ := exists_canonical_hn_op hD1 P0.metricF hnF v
        refine ⟨B, hB, htr hF0, fun k => ?_, hcan⟩
        obtain ⟨j, hj⟩ := heig k; rw [hj]; exact (hslF j).trans (le_max_right _ _)
      choose A_hn hA_herm hA_tr hA_bd hA_can using hex_A
      choose B_hn hB_herm hB_tr hB_bd hB_can using hex_B
      -- Notice `P0.archOp v (M i) = exp(xT / D) • P_tilde.archOp v (M i)`!
      have hP0_op : ∀ v i, P0.archOp v (M i) = (Real.exp (xT / (D : ℝ)) : ℂ) • P_tilde.archOp v (M i) := fun v i => by
        have hgen : ∀ (a b : ℝ) (H A G : Matrix (Fin D) (Fin D) ℂ),
            ((a : ℂ) • H) * A * ((b : ℂ) • G) = (((a * b : ℝ) : ℂ)) • (H * A * G) := fun a b H A G => by
          rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
        have hc_ab : Real.exp (deg P_tilde.metricF ⊤ / (D : ℝ)) * Real.exp (-deg P_tilde.metricE ⊤ / (D : ℝ)) = Real.exp (xT / (D : ℝ)) := by
          rw [← Real.exp_add]; dsimp only [xT]; congr 1; ring
        exact (hgen _ _ (P_tilde.archH v) ((M i).map v.embedding) (P_tilde.archG v)).trans (by rw [hc_ab]; rfl)
      have hP0_sing : ∀ v i r, singVal (P0.archOp v (M i)) r = Real.exp (xT / (D : ℝ)) * pT v i r := fun v i r => by
        rw [hP0_op v i, singVal_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      -- Step 4A: Left + Right approximate nuclear balance for `(A_hn v, B_hn v)` at each `v`!
      have hbal_v : ∀ v : InfinitePlace K,
          -(C_err * η) ≤ ∑ i : ι, ∑ r : Fin D, pT v i r *
            (((Vi v i)ᴴ * A_hn v * Vi v i) r r - ((Ui v i)ᴴ * B_hn v * Ui v i) r r).re := fun v => by
        have hL := reg_minimizer_balance_left hη (hH_det v) (hG_det v) (hmin_v v) (hB_herm v) (hB_tr v) hM_op_nn (hB_bd v)
          (Ui v) (Vi v) (hUil v) (hUir v) (hVil v) (hVir v) (hSVD_M' v)
        have hR := reg_minimizer_balance_right hη (hH_det v) (hG_det v) (hmin_v v) (hA_herm v) (hA_tr v) hM_op_nn (hA_bd v)
          (Ui v) (Vi v) (hUil v) (hUir v) (hVil v) (hVir v) (hSVD_M' v)
        have hscale : ∑ i : ι, ∑ r : Fin D, pT v i r *
              (((Vi v i)ᴴ * A_hn v * Vi v i) r r - ((Ui v i)ᴴ * B_hn v * Ui v i) r r).re =
            ((D : ℝ) / μ_v v) *
              ((∑ i : ι, ∑ r : Fin D, singVal (M'_v v i) r * (((Vi v i)ᴴ * A_hn v * Vi v i) r r).re) -
               (∑ i : ι, ∑ r : Fin D, singVal (M'_v v i) r * (((Ui v i)ᴴ * B_hn v * Ui v i) r r).re)) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [show pT v i r = ((D : ℝ) / μ_v v) * singVal (M'_v v i) r from hPtilde_sing v i r, Complex.sub_re]
          ring
        rw [hscale]
        have hdiff_ge : -(4 * η * M_op) ≤
            (∑ i : ι, ∑ r : Fin D, singVal (M'_v v i) r * (((Vi v i)ᴴ * A_hn v * Vi v i) r r).re) -
            (∑ i : ι, ∑ r : Fin D, singVal (M'_v v i) r * (((Ui v i)ᴴ * B_hn v * Ui v i) r r).re) := by
          linarith [(abs_le.mp hL).2, (abs_le.mp hR).1]
        have hD_mu_le : (D : ℝ) / μ_v v ≤ (D : ℝ) / c_min :=
          div_le_div_of_nonneg_left hDpos.le hc_min_pos (hμ_ge_cmin v)
        have h1 : -(((D : ℝ) / μ_v v) * (4 * η * M_op)) ≤
            ((D : ℝ) / μ_v v) *
              ((∑ i : ι, ∑ r : Fin D, singVal (M'_v v i) r * (((Vi v i)ᴴ * A_hn v * Vi v i) r r).re) -
               (∑ i : ι, ∑ r : Fin D, singVal (M'_v v i) r * (((Ui v i)ᴴ * B_hn v * Ui v i) r r).re)) := by
          have := mul_le_mul_of_nonneg_left hdiff_ge (div_nonneg hDpos.le (hμ_pos v).le); linarith
        have h2 : ((D : ℝ) / μ_v v) * (4 * η * M_op) ≤ C_err * η := by
          have hC : C_err * η = ((D : ℝ) / c_min) * (4 * η * M_op) := by dsimp only [C_err]; ring
          rw [hC]; exact mul_le_mul_of_nonneg_right hD_mu_le (by positivity)
        linarith
      -- Step 4B: For EVERY slice `i`, prove
      -- `∑_v n_v ∑_r pT v i r * ((Vᴴ A_hn V)_{rr} - (Uᴴ B_hn U)_{rr}).re ≤ ∑_v n_v ∑_{r < rk} pT v i r * (log (pT v i r) + xT / D)`!
      have hslice_ent : ∀ i : ι,
          ∑ v : InfinitePlace K, infWeight v *
            ∑ r : Fin D, pT v i r * (((Vi v i)ᴴ * A_hn v * Vi v i) r r - ((Ui v i)ᴴ * B_hn v * Ui v i) r r).re ≤
          ∑ v : InfinitePlace K, infWeight v *
            ∑ r : Fin (M i).rank,
              pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_le i)⟩ *
              (Real.log (pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_le i)⟩) + xT / (D : ℝ)) := by
        intro i
        have hrkD : (M i).rank ≤ D := hrk_le i
        obtain ⟨Q_src, Q_tgt, isrc, jtgt, rk, cEmb, dEmb, hQsrc, hQtgt, hisrc_m, hjtgt_m,
          hE_src, hF_tgt, hPmat, _, htop_pos, hwt_log⟩ :=
          slice_hn_bruhat_weighted_log_bound P0 (M i) (hfin0 i) hnE hnF
        -- Show `rk = (M i).rank` from `hPmat`!
        have hrk_eq : rk = (M i).rank := by
          have h1 : (Q_tgt⁻¹ * M i * Q_src).rank = (M i).rank := by
            change Module.finrank K (LinearMap.range (Matrix.toLin' (Q_tgt⁻¹ * M i * Q_src))) = Module.finrank K (LinearMap.range (Matrix.toLin' (M i)))
            have hQti : IsUnit Q_tgt⁻¹.det := by
              rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hQtgt.ne_zero)
            have hsurj : Function.Surjective (Matrix.toLin' Q_src) := fun y =>
              ⟨Q_src⁻¹ *ᵥ y, by rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q_src hQsrc, Matrix.one_mulVec]⟩
            have hinj : Function.Injective (Matrix.toLin' Q_tgt⁻¹) := fun x y hxy => by
              have h := congrArg (Q_tgt⁻¹⁻¹ *ᵥ ·) hxy; simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQti] using h
            rw [Matrix.toLin'_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj),
              Matrix.toLin'_mul, LinearMap.range_comp]
            exact finrank_map_eq_of_inj hinj _
          rw [← h1]; change rk = Module.finrank K (LinearMap.range (Matrix.toLin' (Q_tgt⁻¹ * M i * Q_src)))
          have hrg : LinearMap.range (Matrix.toLin' (Q_tgt⁻¹ * M i * Q_src)) =
              Submodule.span K (Set.range fun h : Fin rk => (Pi.single (dEmb h) (1 : K) : Fin D → K)) := by
            apply le_antisymm
            · rintro _ ⟨x, rfl⟩
              have hexp : (Q_tgt⁻¹ * M i * Q_src) *ᵥ x = ∑ h : Fin rk, x (cEmb h) • (Pi.single (dEmb h) (1 : K) : Fin D → K) := by
                ext d; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hPmat]
                by_cases hd : ∃ h : Fin rk, dEmb h = d
                · obtain ⟨h0, rfl⟩ := hd
                  rw [Finset.sum_eq_single (cEmb h0), Finset.sum_eq_single h0]
                  · simp
                  · intro h' _ hh'; simp [(dEmb.injective.ne hh').symm]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                  · intro c _ hc; have hnot : ¬ ∃ h : Fin rk, dEmb h = dEmb h0 ∧ cEmb h = c := by
                      rintro ⟨h', h1', h2'⟩; exact hc (by rw [← h2', dEmb.injective h1'])
                    rw [if_neg hnot, zero_mul]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · rw [Finset.sum_eq_zero fun c _ => by
                      have hnot : ¬ ∃ h : Fin rk, dEmb h = d ∧ cEmb h = c := fun ⟨h, h1, _⟩ => hd ⟨h, h1⟩
                      rw [if_neg hnot, zero_mul]]
                  symm; exact Finset.sum_eq_zero fun h _ => by
                    have hne : d ≠ dEmb h := fun he => hd ⟨h, he.symm⟩; simp [hne]
              rw [Matrix.toLin'_apply, hexp]
              exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)
            · rw [Submodule.span_le]; rintro _ ⟨h, rfl⟩
              refine ⟨Pi.single (cEmb h) 1, ?_⟩
              ext d; simp only [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply, hPmat, Pi.single_apply]
              by_cases hd : d = dEmb h
              · subst hd; rw [if_pos ⟨h, rfl, rfl⟩, if_pos rfl]
              · have hnot : ¬ ∃ h' : Fin rk, dEmb h' = d ∧ cEmb h' = cEmb h := by
                  rintro ⟨h', h1', h2'⟩; exact hd (by rw [← h1', cEmb.injective h2'])
                rw [if_neg hnot, if_neg hd]
          have hlin : LinearIndependent K (fun h : Fin rk => (Pi.single (dEmb h) (1 : K) : Fin D → K)) := by
            rw [Fintype.linearIndependent_iff]; intro g hg h0
            have h := congrFun hg (dEmb h0)
            rw [Finset.sum_apply, Finset.sum_eq_single h0] at h
            · simpa using h
            · intro h' _ hh'; simp [Pi.single_apply, dEmb.injective.ne hh']
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hrg, finrank_span_eq_card hlin, Fintype.card_fin]
        let θ : Fin rk → ℝ := fun h => hnE.slope_val (isrc (cEmb h)) - hnF.slope_val (jtgt (dEmb h))
        let σθ : Equiv.Perm (Fin rk) := Tuple.sort (fun h : Fin rk => -θ h)
        let θ_s : Fin rk → ℝ := fun r => θ (σθ r)
        have hθ_anti : Antitone θ_s := fun a b hab => by
          have hle : -θ (σθ a) ≤ -θ (σθ b) := Tuple.monotone_sort (fun h => -θ h) hab
          linarith
        -- (i) Asymptotic slope upper bound at every `v : InfinitePlace K` and every `h ≤ rk`:
        -- `∑_{r < h} ((Vᴴ A_hn V)_{rr} - (Uᴴ B_hn U)_{rr}).re ≤ ∑_{r < h} θ_s r`!
        have hasymp : ∀ (v : InfinitePlace K) (h : ℕ) (hh : h ≤ rk),
            ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < h),
              (((Vi v i)ᴴ * A_hn v * Vi v i) ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩ ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩ -
               ((Ui v i)ᴴ * B_hn v * Ui v i) ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩ ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩).re ≤
            ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < h), θ_s r := by
          intro v h hh
          by_cases hh0 : h = 0
          · subst hh0; simp
          have hh1 : 1 ≤ h := by omega
          have hhD : h ≤ D := hh.trans (hrk_eq ▸ hrkD)
          -- QR-factor `P0.metricE.archMat v * Q_src_v = U_E * T_E` and `P0.metricF.archMat v * Q_tgt_v = U_F * T_F`!
          have hQE_u : IsUnit (P0.metricE.archMat v * Q_src.map v.embedding).det := by
            rw [Matrix.det_mul, det_map_eq]
            exact (P0.metricE.archUnit v).mul (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQsrc.ne_zero))
          have hQF_u : IsUnit (P0.metricF.archMat v * Q_tgt.map v.embedding).det := by
            rw [Matrix.det_mul, det_map_eq]
            exact (P0.metricF.archUnit v).mul (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQtgt.ne_zero))
          obtain ⟨UE, TE, hUEl, hUEr, hTE_tri, hQRE⟩ := exists_arch_qr (P0.metricE.archMat v * Q_src.map v.embedding) hQE_u
          obtain ⟨UF, TF, hUFl, hUFr, hTF_tri, hQRF⟩ := exists_arch_qr (P0.metricF.archMat v * Q_tgt.map v.embedding) hQF_u
          have hTE_u : IsUnit TE.det := by
            have h1 : (UE * TE).det ≠ 0 := by rw [← hQRE]; exact hQE_u.ne_zero
            rw [Matrix.det_mul] at h1
            exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h1)
          have hTEinv_tri : TE⁻¹.BlockTriangular id := blockTriangular_inv_of_isUnit hTE_tri hTE_u
          -- Canonicality of `A_hn v` and `B_hn v` gives exact diagonal forms in `(UE, UF)`!
          have hA_diag := hA_can v Q_src isrc UE TE hQsrc hisrc_m hE_src hUEl hUEr hTE_tri hQRE
          have hB_diag := hB_can v Q_tgt jtgt UF TF hQtgt hjtgt_m hF_tgt hUFl hUFr hTF_tri hQRF
          have hA_conj : A_hn v = UE * Matrix.diagonal (fun c => (hnE.slope_val (isrc c) : ℂ)) * UEᴴ := by
            rw [← hA_diag]; calc A_hn v = (UE * UEᴴ) * A_hn v * (UE * UEᴴ) := by rw [hUEr, Matrix.one_mul, Matrix.mul_one]
              _ = UE * (UEᴴ * A_hn v * UE) * UEᴴ := by simp only [Matrix.mul_assoc]
          have hB_conj : B_hn v = UF * Matrix.diagonal (fun d => (hnF.slope_val (jtgt d) : ℂ)) * UFᴴ := by
            rw [← hB_diag]; calc B_hn v = (UF * UFᴴ) * B_hn v * (UF * UFᴴ) := by rw [hUFr, Matrix.one_mul, Matrix.mul_one]
              _ = UF * (UFᴴ * B_hn v * UF) * UFᴴ := by simp only [Matrix.mul_assoc]
          -- Express `P0.archOp v (M i) = UF * (TF * P_mat_v * TE⁻¹) * UEᴴ`!
          let P_v : Matrix (Fin D) (Fin D) ℂ := (Q_tgt⁻¹ * M i * Q_src).map v.embedding
          have hP0_fac : P0.archOp v (M i) = UF * (TF * P_v * TE⁻¹) * UEᴴ := by
            have hQtgt_v : IsUnit (Q_tgt.map v.embedding).det := by
              rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQtgt.ne_zero)
            have hQsrc_v : IsUnit (Q_src.map v.embedding).det := by
              rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQsrc.ne_zero)
            have hQti_v : Q_tgt⁻¹.map v.embedding = (Q_tgt.map v.embedding)⁻¹ := by
              have hm : Q_tgt.map v.embedding * Q_tgt⁻¹.map v.embedding = 1 := by
                rw [← Matrix.map_mul, Matrix.mul_nonsing_inv Q_tgt hQtgt, Matrix.map_one v.embedding (map_zero _) (map_one _)]
              calc Q_tgt⁻¹.map v.embedding = (Q_tgt.map v.embedding)⁻¹ * (Q_tgt.map v.embedding * Q_tgt⁻¹.map v.embedding) := by
                    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hQtgt_v, Matrix.one_mul]
                _ = (Q_tgt.map v.embedding)⁻¹ := by rw [hm, Matrix.mul_one]
            have hMv : (M i).map v.embedding = Q_tgt.map v.embedding * P_v * (Q_src.map v.embedding)⁻¹ := by
              dsimp only [P_v]; rw [Matrix.map_mul, Matrix.map_mul, hQti_v]
              calc (M i).map v.embedding
                  = (Q_tgt.map v.embedding * (Q_tgt.map v.embedding)⁻¹) * (M i).map v.embedding *
                      (Q_src.map v.embedding * (Q_src.map v.embedding)⁻¹) := by
                    rw [Matrix.mul_nonsing_inv _ hQtgt_v, Matrix.mul_nonsing_inv _ hQsrc_v, Matrix.one_mul, Matrix.mul_one]
                _ = Q_tgt.map v.embedding * ((Q_tgt.map v.embedding)⁻¹ * (M i).map v.embedding * Q_src.map v.embedding) *
                      (Q_src.map v.embedding)⁻¹ := by simp only [Matrix.mul_assoc]
            have hE_inv : (Q_src.map v.embedding)⁻¹ * P0.archG v = TE⁻¹ * UEᴴ := by
              have h1 : P0.metricE.archMat v * Q_src.map v.embedding = (P0.archG v)⁻¹ * Q_src.map v.embedding := rfl
              rw [h1] at hQRE
              have hprod : ((P0.archG v)⁻¹ * Q_src.map v.embedding) * (TE⁻¹ * UEᴴ) = 1 := by
                rw [hQRE]
                calc UE * TE * (TE⁻¹ * UEᴴ) = UE * (TE * TE⁻¹) * UEᴴ := by simp only [Matrix.mul_assoc]
                  _ = 1 := by rw [Matrix.mul_nonsing_inv TE hTE_u, Matrix.mul_one, hUEr]
              have hprod2 : ((P0.archG v)⁻¹ * Q_src.map v.embedding) * ((Q_src.map v.embedding)⁻¹ * P0.archG v) = 1 := by
                calc (P0.archG v)⁻¹ * Q_src.map v.embedding * ((Q_src.map v.embedding)⁻¹ * P0.archG v)
                    = (P0.archG v)⁻¹ * (Q_src.map v.embedding * (Q_src.map v.embedding)⁻¹) * P0.archG v := by simp only [Matrix.mul_assoc]
                  _ = 1 := by rw [Matrix.mul_nonsing_inv _ hQsrc_v, Matrix.mul_one, Matrix.nonsing_inv_mul _ (P0.archG_unit v)]
              have huE : IsUnit ((P0.archG v)⁻¹ * Q_src.map v.embedding).det := hQE_u
              calc (Q_src.map v.embedding)⁻¹ * P0.archG v
                  = ((P0.archG v)⁻¹ * Q_src.map v.embedding)⁻¹ * (((P0.archG v)⁻¹ * Q_src.map v.embedding) * ((Q_src.map v.embedding)⁻¹ * P0.archG v)) := by
                    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huE, Matrix.one_mul]
                _ = ((P0.archG v)⁻¹ * Q_src.map v.embedding)⁻¹ * (((P0.archG v)⁻¹ * Q_src.map v.embedding) * (TE⁻¹ * UEᴴ)) := by
                    rw [hprod2, hprod]
                _ = TE⁻¹ * UEᴴ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huE, Matrix.one_mul]
            unfold AdelicPair.archOp; rw [hMv]
            calc P0.archH v * (Q_tgt.map v.embedding * P_v * (Q_src.map v.embedding)⁻¹) * P0.archG v
                = (P0.metricF.archMat v * Q_tgt.map v.embedding) * P_v * ((Q_src.map v.embedding)⁻¹ * P0.archG v) := by
                  simp only [AdelicPair.metricF, Matrix.mul_assoc]
              _ = UF * (TF * P_v * TE⁻¹) * UEᴴ := by rw [hQRF, hE_inv]; simp only [Matrix.mul_assoc]
          -- Relate `M'_v v i = α • P0.archOp v (M i)` where `α = (μ_v v / D) * exp(-xT / D) > 0`!
          let α_sc : ℝ := (μ_v v / (D : ℝ)) * Real.exp (-(xT / (D : ℝ)))
          have hα_pos : 0 < α_sc := mul_pos (div_pos (hμ_pos v) hDpos) (Real.exp_pos _)
          have hM'_from_P0 : M'_v v i = (α_sc : ℂ) • P0.archOp v (M i) := by
            rw [hP0_op v i, hPtilde_op v i, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
            have h1 : α_sc * Real.exp (xT / (D : ℝ)) * ((D : ℝ) / μ_v v) = 1 := by
              dsimp only [α_sc]
              have hexp1 : Real.exp (-(xT / (D : ℝ))) * Real.exp (xT / (D : ℝ)) = 1 := by
                rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
              calc (μ_v v / (D : ℝ)) * Real.exp (-(xT / (D : ℝ))) * Real.exp (xT / (D : ℝ)) * ((D : ℝ) / μ_v v)
                  = ((μ_v v / (D : ℝ)) * ((D : ℝ) / μ_v v)) * (Real.exp (-(xT / (D : ℝ))) * Real.exp (xT / (D : ℝ))) := by ring
                _ = 1 := by rw [hexp1, mul_one]; field_simp [hDpos.ne', (hμ_pos v).ne']
            rw [h1, Complex.ofReal_one, one_smul]
          -- Bound `opNormSq (compoundMat h (exp(-T B_hn) * M'_v v i * exp(T A_hn)))` uniformly for all `T > 0`!
          have hcomp_frob : ∀ X : Matrix (Fin D) (Fin D) ℂ,
              opNormSq (compoundMat h X) ≤ (frobNormSq X) ^ h := fun X => by
            rw [opNormSq_compoundMat_eq_prod_singValSq hhD]
            calc ∏ r : Fin h, singValSq X ⟨r.1, lt_of_lt_of_le r.2 hhD⟩
                ≤ ∏ _r : Fin h, frobNormSq X := Finset.prod_le_prod₀ (fun _ _ => singValSq_nonneg _ _) fun r _ => by
                  rw [← sum_singValSq_eq_frobNormSq]
                  exact Finset.single_le_sum (f := fun k : Fin D => singValSq X k)
                    (fun _ _ => singValSq_nonneg _ _) (Finset.mem_univ _)
              _ = (frobNormSq X) ^ h := by simp
          let C_const : ℝ := (α_sc ^ 2) ^ h * (frobNormSq TF) ^ h * (frobNormSq TE⁻¹) ^ h
          have hT_bound : ∀ T : ℝ, 0 < T →
              opNormSq (compoundMat h (expHerm (B_hn v) (hB_herm v) (-T) * M'_v v i * expHerm (A_hn v) (hA_herm v) T)) ≤
                C_const * Real.exp (2 * T * ∑ r : Fin h, θ_s ⟨r.1, lt_of_lt_of_le r.2 hh⟩) := fun T hT => by
            have hexpA := expHerm_eq_of_unitary_diag (hA_herm v) (fun c => hnE.slope_val (isrc c)) hUEl hUEr hA_conj T
            have hexpB := expHerm_eq_of_unitary_diag (hB_herm v) (fun d => hnF.slope_val (jtgt d)) hUFl hUFr hB_conj (-T)
            let DA_p : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal (fun c => (Real.exp (T * hnE.slope_val (isrc c)) : ℂ))
            let DA_m : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal (fun c => (Real.exp (-(T * hnE.slope_val (isrc c))) : ℂ))
            let DB_p : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal (fun d => (Real.exp (T * hnF.slope_val (jtgt d)) : ℂ))
            let DB_m : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal (fun d => (Real.exp (-(T * hnF.slope_val (jtgt d))) : ℂ))
            have hDA_id : DA_p * DA_m = 1 := by
              rw [Matrix.diagonal_mul_diagonal]; ext p q; by_cases hpq : p = q
              · subst hpq
                rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul, ← Real.exp_add,
                  add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
              · simp [hpq]
            have hDB_id : DB_p * DB_m = 1 := by
              rw [Matrix.diagonal_mul_diagonal]; ext p q; by_cases hpq : p = q
              · subst hpq
                rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul, ← Real.exp_add,
                  add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
              · simp [hpq]
            let F1 : Matrix (Fin D) (Fin D) ℂ := DB_m * TF * DB_p
            let F2 : Matrix (Fin D) (Fin D) ℂ := DB_m * P_v * DA_p
            let F3 : Matrix (Fin D) (Fin D) ℂ := DA_m * TE⁻¹ * DA_p
            have hfac_3 : expHerm (B_hn v) (hB_herm v) (-T) * M'_v v i * expHerm (A_hn v) (hA_herm v) T =
                (α_sc : ℂ) • (UF * (F1 * F2 * F3) * UEᴴ) := by
              rw [hM'_from_P0, Matrix.mul_smul, Matrix.smul_mul, hP0_fac, hexpA, hexpB]
              refine congrArg ((α_sc : ℂ) • ·) ?_
              have hDBm_eq : Matrix.diagonal (fun d => (Real.exp (-T * hnF.slope_val (jtgt d)) : ℂ)) = DB_m := by
                congr 1; funext d; congr 2; ring
              rw [hDBm_eq]
              dsimp only [F1, F2, F3]
              calc UF * DB_m * UFᴴ * (UF * (TF * P_v * TE⁻¹) * UEᴴ) * (UE * DA_p * UEᴴ)
                  = UF * DB_m * (UFᴴ * UF) * TF * P_v * TE⁻¹ * (UEᴴ * UE) * DA_p * UEᴴ := by simp only [Matrix.mul_assoc]
                _ = UF * (DB_m * TF * (DB_p * DB_m) * P_v * (DA_p * DA_m) * TE⁻¹ * DA_p) * UEᴴ := by
                    rw [hUFl, hUEl, hDB_id, hDA_id]; simp only [Matrix.mul_one, Matrix.mul_assoc]
                _ = UF * (DB_m * TF * DB_p * (DB_m * P_v * DA_p) * (DA_m * TE⁻¹ * DA_p)) * UEᴴ := by
                    simp only [Matrix.mul_assoc]
            have hF1_frob : frobNormSq F1 ≤ frobNormSq TF := by
              unfold frobNormSq; refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
              by_cases hpq : p ≤ q
              · have hslope_le : hnF.slope_val (jtgt q) ≤ hnF.slope_val (jtgt p) := by
                  rcases eq_or_lt_of_le (hjtgt_m hpq) with heq | hlt
                  · rw [heq]
                  · exact (hnF.slope_antitone _ _ hlt).le
                have hexp_le1 : Real.exp (T * (hnF.slope_val (jtgt q) - hnF.slope_val (jtgt p))) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hT.le (by linarith))
                have hent : F1 p q = (Real.exp (T * (hnF.slope_val (jtgt q) - hnF.slope_val (jtgt p))) : ℂ) * TF p q := by
                  dsimp only [F1, DB_m, DB_p]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
                  rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
                rw [hent, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
                have hsq1 : Real.exp (T * (hnF.slope_val (jtgt q) - hnF.slope_val (jtgt p))) ^ 2 ≤ 1 := by
                  nlinarith [Real.exp_pos (T * (hnF.slope_val (jtgt q) - hnF.slope_val (jtgt p)))]
                nlinarith [sq_nonneg ‖TF p q‖]
              · push Not at hpq
                have h0 : TF p q = 0 := hTF_tri hpq
                have hF1_0 : F1 p q = 0 := by dsimp only [F1, DB_m, DB_p]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, h0, mul_zero, zero_mul]
                rw [hF1_0, h0]
            have hF3_frob : frobNormSq F3 ≤ frobNormSq TE⁻¹ := by
              unfold frobNormSq; refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
              by_cases hpq : p ≤ q
              · have hslope_le : hnE.slope_val (isrc q) ≤ hnE.slope_val (isrc p) := by
                  rcases eq_or_lt_of_le (hisrc_m hpq) with heq | hlt
                  · rw [heq]
                  · exact (hnE.slope_antitone _ _ hlt).le
                have hexp_le1 : Real.exp (T * (hnE.slope_val (isrc q) - hnE.slope_val (isrc p))) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hT.le (by linarith))
                have hent : F3 p q = (Real.exp (T * (hnE.slope_val (isrc q) - hnE.slope_val (isrc p))) : ℂ) * TE⁻¹ p q := by
                  dsimp only [F3, DA_m, DA_p]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
                  rw [mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
                rw [hent, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
                have hsq1 : Real.exp (T * (hnE.slope_val (isrc q) - hnE.slope_val (isrc p))) ^ 2 ≤ 1 := by
                  nlinarith [Real.exp_pos (T * (hnE.slope_val (isrc q) - hnE.slope_val (isrc p)))]
                nlinarith [sq_nonneg ‖TE⁻¹ p q‖]
              · push Not at hpq
                have h0 : TE⁻¹ p q = 0 := hTEinv_tri hpq
                have hF3_0 : F3 p q = 0 := by dsimp only [F3, DA_m, DA_p]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, h0, mul_zero, zero_mul]
                rw [hF3_0, h0]
            -- Bound `opNormSq (compoundMat h F2)` via `opNormSq_compoundMat_partial_perm_le`!
            have hF2_op : opNormSq (compoundMat h F2) ≤ Real.exp (2 * T * ∑ r : Fin h, θ_s ⟨r.1, lt_of_lt_of_le r.2 hh⟩) := by
              let wT : Fin rk → ℝ := fun k => Real.exp (T * θ k)
              have hF2_ent : ∀ d c : Fin D, F2 d c =
                  if hex : ∃ k : Fin rk, dEmb k = d ∧ cEmb k = c then (wT hex.choose : ℂ) else 0 := fun d c => by
                dsimp only [F2, DB_m, DA_p, P_v]
                rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, hPmat d c]
                by_cases hex : ∃ k : Fin rk, dEmb k = d ∧ cEmb k = c
                · rw [if_pos hex, dif_pos hex, map_one, mul_one, ← Complex.ofReal_mul, ← Real.exp_add]
                  have hk := hex.choose_spec
                  dsimp only [wT, θ]; rw [hk.1, hk.2]; congr 2; ring
                · rw [if_neg hex, dif_neg hex, map_zero, mul_zero, zero_mul]
              have hpp := opNormSq_compoundMat_partial_perm_le hh (hrk_eq ▸ hrkD) cEmb dEmb wT (fun _ => (Real.exp_pos _).le) F2 hF2_ent
              -- Show `∏ r : Fin h, (wT (σw r))^2 = ∏ r : Fin h, (wT (σθ r))^2` because `exp(T * ·)` is strictly monotone!
              let σw := Tuple.sort (fun k : Fin rk => -wT k)
              have hprod_eq : ∏ r : Fin h, (wT (σw ⟨r.1, lt_of_lt_of_le r.2 hh⟩)) ^ 2 =
                  ∏ r : Fin h, (wT (σθ ⟨r.1, lt_of_lt_of_le r.2 hh⟩)) ^ 2 := by
                -- `fun k => wT (σw k)` and `fun k => wT (σθ k)` are both antitone with the same multiset!
                have hanti1 : Antitone (fun k : Fin rk => wT (σw k)) := fun a b hab => by
                  have hle : -wT (σw a) ≤ -wT (σw b) := Tuple.monotone_sort (fun k => -wT k) hab
                  linarith
                have hanti2 : Antitone (fun k : Fin rk => wT (σθ k)) := fun a b hab =>
                  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hθ_anti hab) hT.le)
                have hms : Multiset.map (fun k : Fin rk => wT (σw k)) Finset.univ.val =
                    Multiset.map (fun k : Fin rk => wT (σθ k)) Finset.univ.val := by
                  have hperm : ∀ σ : Equiv.Perm (Fin rk),
                      Multiset.map (fun k : Fin rk => wT (σ k)) Finset.univ.val = Multiset.map wT Finset.univ.val := fun σ => by
                    have h1' : Multiset.map (fun k : Fin rk => wT (σ k)) Finset.univ.val =
                        Multiset.map wT (Multiset.map σ Finset.univ.val) := by rw [Multiset.map_map]; rfl
                    rw [h1']; congr 1
                    have h2' : Finset.image σ Finset.univ = Finset.univ := by
                      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
                      exact ⟨σ.symm x, σ.apply_symm_apply x⟩
                    have h3 : (Finset.image σ Finset.univ).val = Multiset.map σ Finset.univ.val :=
                      Finset.image_val_of_injOn (fun _ _ _ _ h => σ.injective h)
                    rw [← h3, h2']
                  rw [hperm σw, hperm σθ]
                have heq_fn : (fun k : Fin rk => wT (σw k)) = (fun k : Fin rk => wT (σθ k)) :=
                  antitone_eq_of_multiset_eq hanti1 hanti2 hms
                refine Finset.prod_congr rfl fun r _ => by rw [congrFun heq_fn ⟨r.1, lt_of_lt_of_le r.2 hh⟩]
              dsimp only at hpp
              rw [hprod_eq] at hpp
              refine hpp.trans_eq ?_
              simp_rw [wT, ← Real.exp_nat_mul]; rw [← Real.exp_sum, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun r _ => by dsimp only [θ_s]; ring
            -- Combine all factors!
            rw [hfac_3]
            have hsmul_c : compoundMat h ((α_sc : ℂ) • (UF * (F1 * F2 * F3) * UEᴴ)) =
                ((α_sc ^ h : ℝ) : ℂ) • compoundMat h (UF * (F1 * F2 * F3) * UEᴴ) := by
              ext I J
              change (((α_sc : ℂ) • (UF * (F1 * F2 * F3) * UEᴴ)).submatrix I J).det =
                ((α_sc ^ h : ℝ) : ℂ) * ((UF * (F1 * F2 * F3) * UEᴴ).submatrix I J).det
              have hsub : ((α_sc : ℂ) • (UF * (F1 * F2 * F3) * UEᴴ)).submatrix I J =
                  (α_sc : ℂ) • ((UF * (F1 * F2 * F3) * UEᴴ).submatrix I J) := rfl
              rw [hsub, Matrix.det_smul, Fintype.card_fin, Complex.ofReal_pow]
            have hop_smul : ∀ (c : ℝ) (X : Matrix (Fin h ↪o Fin D) (Fin h ↪o Fin D) ℂ),
                opNormSq ((c : ℂ) • X) = c ^ 2 * opNormSq X := fun c X => by
              haveI : Nonempty (Fin h ↪o Fin D) := ⟨finCastLEOrderEmb hhD⟩
              have h1 : (c : ℂ) • X = Matrix.diagonal (fun _ => (c : ℂ)) * X := by
                ext I J; simp [Matrix.diagonal_mul]
              by_cases hc0 : c = 0
              · subst hc0; simp only [Complex.ofReal_zero, zero_smul, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
                have hle := opNormSq_le_frobNormSq (0 : Matrix (Fin h ↪o Fin D) (Fin h ↪o Fin D) ℂ)
                simp only [Matrix.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero] at hle
                exact le_antisymm hle (opNormSq_nonneg _)
              · have hle1 : opNormSq ((c : ℂ) • X) ≤ c ^ 2 * opNormSq X := by
                  rw [h1]; refine (opNormSq_mul_le _ _).trans_eq ?_
                  rw [opNormSq_diag_eq]; congr 1
                  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sup'_const]
                have hle2 : c ^ 2 * opNormSq X ≤ opNormSq ((c : ℂ) • X) := by
                  have hX : X = ((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • X) := by
                    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hc0, Complex.ofReal_one, one_smul]
                  have h2 : opNormSq X ≤ (c⁻¹) ^ 2 * opNormSq ((c : ℂ) • X) := by
                    conv_lhs => rw [hX]
                    have h1' : ((c⁻¹ : ℝ) : ℂ) • ((c : ℂ) • X) = Matrix.diagonal (fun _ => ((c⁻¹ : ℝ) : ℂ)) * ((c : ℂ) • X) := by
                      ext I J; simp [Matrix.diagonal_mul]
                    rw [h1']; refine (opNormSq_mul_le _ _).trans_eq ?_
                    rw [opNormSq_diag_eq]; congr 1
                    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sup'_const]
                  have hm := mul_le_mul_of_nonneg_left h2 (sq_nonneg c)
                  have hcancel : c ^ 2 * ((c⁻¹) ^ 2 * opNormSq ((c : ℂ) • X)) = opNormSq ((c : ℂ) • X) := by
                    field_simp [hc0]
                  linarith
                exact le_antisymm hle1 hle2
            rw [hsmul_c, hop_smul]
            have hUFc : (compoundMat h UF)ᴴ * compoundMat h UF = 1 := by
              rw [compoundMat_conjTranspose, ← compoundMat_mul, hUFl, compoundMat_one]
            have hUEc1 : (compoundMat h UEᴴ)ᴴ * compoundMat h UEᴴ = 1 := by
              rw [compoundMat_conjTranspose, Matrix.conjTranspose_conjTranspose, ← compoundMat_mul, hUEr, compoundMat_one]
            have hUEc2 : compoundMat h UEᴴ * (compoundMat h UEᴴ)ᴴ = 1 := by
              rw [compoundMat_conjTranspose, Matrix.conjTranspose_conjTranspose, ← compoundMat_mul, hUEl, compoundMat_one]
            rw [compoundMat_mul, compoundMat_mul, opNormSq_unitary_mul_right hUEc1 hUEc2, opNormSq_unitary_mul_left hUFc,
              compoundMat_mul, compoundMat_mul]
            have hmul123 : opNormSq (compoundMat h F1 * compoundMat h F2 * compoundMat h F3) ≤
                opNormSq (compoundMat h F1) * opNormSq (compoundMat h F2) * opNormSq (compoundMat h F3) :=
              (opNormSq_mul_le _ _).trans (mul_le_mul_of_nonneg_right (opNormSq_mul_le _ _) (opNormSq_nonneg _))
            have hF1_b : opNormSq (compoundMat h F1) ≤ (frobNormSq TF) ^ h :=
              (hcomp_frob F1).trans (pow_le_pow_left₀ (frobNormSq_nonneg F1) hF1_frob h)
            have hF3_b : opNormSq (compoundMat h F3) ≤ (frobNormSq TE⁻¹) ^ h :=
              (hcomp_frob F3).trans (pow_le_pow_left₀ (frobNormSq_nonneg F3) hF3_frob h)
            have hpow_α : (α_sc ^ h) ^ 2 = (α_sc ^ 2) ^ h := by rw [← pow_mul, ← pow_mul, mul_comm]
            rw [hpow_α]
            have h12 : opNormSq (compoundMat h F1) * opNormSq (compoundMat h F2) ≤
                (frobNormSq TF) ^ h * Real.exp (2 * T * ∑ r : Fin h, θ_s ⟨r.1, lt_of_lt_of_le r.2 hh⟩) :=
              mul_le_mul hF1_b hF2_op (opNormSq_nonneg _) (pow_nonneg (frobNormSq_nonneg TF) h)
            have h123 : opNormSq (compoundMat h F1) * opNormSq (compoundMat h F2) * opNormSq (compoundMat h F3) ≤
                (frobNormSq TF) ^ h * (frobNormSq TE⁻¹) ^ h * Real.exp (2 * T * ∑ r : Fin h, θ_s ⟨r.1, lt_of_lt_of_le r.2 hh⟩) := by
              have := mul_le_mul h12 hF3_b (opNormSq_nonneg _) (mul_nonneg (pow_nonneg (frobNormSq_nonneg TF) h) (Real.exp_pos _).le)
              linarith
            have htot := mul_le_mul_of_nonneg_left (hmul123.trans h123) (pow_nonneg (sq_nonneg α_sc) h)
            dsimp only [C_const]; linarith
          -- Note `0 < C_const` because `T_F, T_E⁻¹` are invertible (hence nonzero)!
          have hC_pos : 0 < C_const := by
            haveI : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
            have hTF_pos : 0 < frobNormSq TF := by
              have hTF_u : IsUnit TF.det := by
                have h1 : (UF * TF).det ≠ 0 := by rw [← hQRF]; exact hQF_u.ne_zero
                rw [Matrix.det_mul] at h1
                exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h1)
              have hne : TF ≠ 0 := fun h0 => hTF_u.ne_zero (by rw [h0, Matrix.det_zero])
              obtain ⟨p, q, hpq⟩ : ∃ p q, TF p q ≠ 0 := by by_contra h; push Not at h; exact hne (Matrix.ext h)
              unfold frobNormSq
              exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                ⟨p, Finset.mem_univ p, Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨q, Finset.mem_univ q, sq_pos_of_pos (norm_pos_iff.mpr hpq)⟩⟩
            have hTEi_pos : 0 < frobNormSq TE⁻¹ := by
              have hTEi_u : IsUnit TE⁻¹.det := by
                rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hTE_u.ne_zero)
              have hne : TE⁻¹ ≠ 0 := fun h0 => hTEi_u.ne_zero (by rw [h0, Matrix.det_zero])
              obtain ⟨p, q, hpq⟩ : ∃ p q, TE⁻¹ p q ≠ 0 := by by_contra h; push Not at h; exact hne (Matrix.ext h)
              unfold frobNormSq
              exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                ⟨p, Finset.mem_univ p, Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨q, Finset.mem_univ q, sq_pos_of_pos (norm_pos_iff.mpr hpq)⟩⟩
            exact mul_pos (mul_pos (pow_pos (sq_pos_of_pos hα_pos) h) (pow_pos hTF_pos h)) (pow_pos hTEi_pos h)
          -- Apply `compound_slope_le_secant` for arbitrary `T > 0` and let `T → +∞` via `le_of_forall_pos_le_add`!
          have hpos_h : 0 < singVal (M'_v v i) ⟨h - 1, by omega⟩ := (hsing_pos_iff v i ⟨h - 1, by omega⟩).mpr (by dsimp; omega)
          have hL_rew : ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < h),
                (((Vi v i)ᴴ * A_hn v * Vi v i) ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩ ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩ -
                 ((Ui v i)ᴴ * B_hn v * Ui v i) ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩ ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩).re =
              ∑ r : Fin h, (((Vi v i)ᴴ * A_hn v * Vi v i) ⟨r.1, lt_of_lt_of_le r.2 hhD⟩ ⟨r.1, lt_of_lt_of_le r.2 hhD⟩ -
                ((Ui v i)ᴴ * B_hn v * Ui v i) ⟨r.1, lt_of_lt_of_le r.2 hhD⟩ ⟨r.1, lt_of_lt_of_le r.2 hhD⟩).re :=
            Finset.sum_bij (fun r hr => (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin h))
              (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 hh⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
              (fun _ _ => rfl)
          have hR_rew : ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < h), θ_s r =
              ∑ r : Fin h, θ_s ⟨r.1, lt_of_lt_of_le r.2 hh⟩ :=
            Finset.sum_bij (fun r hr => (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin h))
              (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 hh⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
              (fun _ _ => rfl)
          rw [hL_rew, hR_rew]
          refine le_of_forall_pos_le_add fun ε hε => ?_
          let K_c : ℝ := |(1 / 2 : ℝ) * Real.log C_const - ∑ r : Fin h, Real.log (singVal (M'_v v i) ⟨r.1, lt_of_lt_of_le r.2 hhD⟩)|
          let T0 : ℝ := (K_c + 1) / ε
          have hT0 : 0 < T0 := div_pos (by linarith [abs_nonneg ((1 / 2 : ℝ) * Real.log C_const - ∑ r : Fin h, Real.log (singVal (M'_v v i) ⟨r.1, lt_of_lt_of_le r.2 hhD⟩))]) hε
          have hcmp := compound_slope_le_secant hh1 hhD (hUil v i) (hUir v i) (hVil v i) (hVir v i)
            (hSVD_M' v i) hpos_h (hA_herm v) (hB_herm v) hT0
          have hTb := hT_bound T0 hT0
          have hop_pos_T : 0 < opNormSq (compoundMat h (expHerm (B_hn v) (hB_herm v) (-T0) * M'_v v i * expHerm (A_hn v) (hA_herm v) T0)) := by
            have h0 : 0 < opNormSq (compoundMat h (M'_v v i)) := by
              rw [opNormSq_compoundMat_eq_prod_singValSq hhD]
              exact Finset.prod_pos fun r _ => by rw [← singVal_sq]; exact sq_pos_of_pos ((hsing_pos_iff v i _).mpr (by dsimp; omega))
            have hfac : M'_v v i = expHerm (B_hn v) (hB_herm v) T0 *
                (expHerm (B_hn v) (hB_herm v) (-T0) * M'_v v i * expHerm (A_hn v) (hA_herm v) T0) *
                expHerm (A_hn v) (hA_herm v) (-T0) := by
              calc M'_v v i = (expHerm (B_hn v) (hB_herm v) T0 * expHerm (B_hn v) (hB_herm v) (-T0)) * M'_v v i *
                    (expHerm (A_hn v) (hA_herm v) T0 * expHerm (A_hn v) (hA_herm v) (-T0)) := by
                    rw [← expHerm_add, ← expHerm_add, add_neg_cancel, expHerm_zero, expHerm_zero,
                      Matrix.one_mul, Matrix.mul_one]
                _ = _ := by simp only [Matrix.mul_assoc]
            have hle : opNormSq (compoundMat h (M'_v v i)) ≤
                opNormSq (compoundMat h (expHerm (B_hn v) (hB_herm v) T0)) *
                opNormSq (compoundMat h (expHerm (B_hn v) (hB_herm v) (-T0) * M'_v v i * expHerm (A_hn v) (hA_herm v) T0)) *
                opNormSq (compoundMat h (expHerm (A_hn v) (hA_herm v) (-T0))) := by
              conv_lhs => rw [hfac]
              rw [compoundMat_mul, compoundMat_mul]
              exact (opNormSq_mul_le _ _).trans (mul_le_mul_of_nonneg_right (opNormSq_mul_le _ _) (opNormSq_nonneg _))
            by_contra hnp; push Not at hnp
            have h0' : opNormSq (compoundMat h (expHerm (B_hn v) (hB_herm v) (-T0) * M'_v v i * expHerm (A_hn v) (hA_herm v) T0)) = 0 :=
              le_antisymm hnp (opNormSq_nonneg _)
            rw [h0', mul_zero, zero_mul] at hle; linarith
          have hlogT := Real.log_le_log hop_pos_T hTb
          rw [Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlogT
          have hsec : ((1 / 2 : ℝ) * Real.log (opNormSq (compoundMat h (expHerm (B_hn v) (hB_herm v) (-T0) * M'_v v i * expHerm (A_hn v) (hA_herm v) T0))) -
                ∑ r : Fin h, Real.log (singVal (M'_v v i) ⟨r.1, lt_of_lt_of_le r.2 hhD⟩)) / T0 ≤
              (∑ r : Fin h, θ_s ⟨r.1, lt_of_lt_of_le r.2 hh⟩) + ε := by
            have hnum : (1 / 2 : ℝ) * Real.log (opNormSq (compoundMat h (expHerm (B_hn v) (hB_herm v) (-T0) * M'_v v i * expHerm (A_hn v) (hA_herm v) T0))) -
                ∑ r : Fin h, Real.log (singVal (M'_v v i) ⟨r.1, lt_of_lt_of_le r.2 hhD⟩) ≤
                T0 * (∑ r : Fin h, θ_s ⟨r.1, lt_of_lt_of_le r.2 hh⟩) + K_c := by
              have habs : (1 / 2 : ℝ) * Real.log C_const - ∑ r : Fin h, Real.log (singVal (M'_v v i) ⟨r.1, lt_of_lt_of_le r.2 hhD⟩) ≤ K_c :=
                le_abs_self _
              linarith
            have hK_le : K_c / T0 ≤ ε := by
              dsimp only [T0]; rw [div_div_eq_mul_div, div_le_iff₀ (by linarith [abs_nonneg ((1 / 2 : ℝ) * Real.log C_const - ∑ r : Fin h, Real.log (singVal (M'_v v i) ⟨r.1, lt_of_lt_of_le r.2 hhD⟩))])]
              nlinarith
            rw [div_le_iff₀ hT0]
            have hKT : K_c ≤ ε * T0 := (div_le_iff₀ hT0).mp hK_le
            linarith
          exact hcmp.trans hsec
        -- (ii) Abel-sum at each `v` against `pT v i`, average over `v`!
        let pBar : Fin rk → ℝ := fun r => ∑ v : InfinitePlace K, infWeight v * pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩
        have hstep1 : ∑ v : InfinitePlace K, infWeight v *
              ∑ r : Fin D, pT v i r * (((Vi v i)ᴴ * A_hn v * Vi v i) r r - ((Ui v i)ᴴ * B_hn v * Ui v i) r r).re ≤
            ∑ r : Fin rk, pBar r * θ_s r := by
          have htrunc_v : ∀ v : InfinitePlace K,
              ∑ r : Fin D, pT v i r * (((Vi v i)ᴴ * A_hn v * Vi v i) r r - ((Ui v i)ᴴ * B_hn v * Ui v i) r r).re ≤
              ∑ r : Fin rk, pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩ * θ_s r := fun v => by
            have htr : ∑ r : Fin D, pT v i r * (((Vi v i)ᴴ * A_hn v * Vi v i) r r - ((Ui v i)ᴴ * B_hn v * Ui v i) r r).re =
                ∑ r : Fin rk, pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩ *
                  (((Vi v i)ᴴ * A_hn v * Vi v i) ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩ ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩ -
                   ((Ui v i)ᴴ * B_hn v * Ui v i) ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩ ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩).re := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin D => r.1 < rk)]
              have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin D => ¬ r.1 < rk),
                  pT v i r * (((Vi v i)ᴴ * A_hn v * Vi v i) r r - ((Ui v i)ᴴ * B_hn v * Ui v i) r r).re = 0 :=
                Finset.sum_eq_zero fun r hr => by
                  have hs0 : singVal (M'_v v i) r = 0 :=
                    le_antisymm (not_lt.mp fun h => (Finset.mem_filter.mp hr).2 (hrk_eq ▸ (hsing_pos_iff v i r).mp h)) (singVal_nonneg _ _)
                  have hp0 : pT v i r = 0 := by rw [show pT v i r = ((D : ℝ) / μ_v v) * singVal (M'_v v i) r from hPtilde_sing v i r, hs0, mul_zero]
                  rw [hp0, zero_mul]
              rw [h0, add_zero]
              exact Finset.sum_bij (fun r hr => (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin rk))
                (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 (hrk_eq ▸ hrkD)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
                (fun _ _ => rfl)
            rw [htr]
            exact abel_sum_le_of_partial_sum_le
              (fun r => singVal_nonneg _ _) (fun a b hab => singVal_antitone _ hab) (fun h hh => hasymp v h hh)
          calc ∑ v : InfinitePlace K, infWeight v *
                ∑ r : Fin D, pT v i r * (((Vi v i)ᴴ * A_hn v * Vi v i) r r - ((Ui v i)ᴴ * B_hn v * Ui v i) r r).re
              ≤ ∑ v : InfinitePlace K, infWeight v * ∑ r : Fin rk, pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩ * θ_s r :=
                Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (htrunc_v v) (infWeight_nonneg v)
            _ = ∑ r : Fin rk, pBar r * θ_s r := by
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => by dsimp only [pBar]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        -- (iii) Partial sums `∑_{r < h} θ_s r ≤ ∑_{r < h} x_r` via `hwt_log` + `partial_sum_le_of_threshold_and_antitone`!
        let hrk_c : rk ≤ D := by have := Fintype.card_le_of_injective cEmb cEmb.injective; simpa using this
        let xVec : Fin rk → ℝ := fun r =>
          (1 / 2 : ℝ) * ∑ v : InfinitePlace K, infWeight v * Real.log (singValSq (P0.archOp v (M i)) ⟨r.1, lt_of_lt_of_le r.2 hrk_c⟩)
        have hx_anti : Antitone xVec := fun a b hab => by
          dsimp only [xVec]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (infWeight_nonneg v)) (by norm_num)
          exact Real.log_le_log (htop_pos v b) (singValSq_antitone _ hab)
        have hpart_θx : ∀ h : ℕ, h ≤ rk →
            ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < h), θ_s r ≤
            ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < h), xVec r :=
          partial_sum_le_of_threshold_and_antitone hθ_anti hx_anti fun m hm hcond => by
            rcases hcond with hm0 | hmrk | ⟨h1, h2, hjump⟩
            · subst hm0; simp
            · rw [hmrk]
              have hwt1 := hwt_log (fun _ => 1) (fun _ => zero_le_one) monotone_const
              have hall : Finset.univ.filter (fun r : Fin rk => r.1 < rk) = Finset.univ := by ext r; simp
              rw [hall]; simpa [θ_s, θ, σθ, xVec] using hwt1
            · let τ : ℝ := θ_s ⟨m - 1, h1⟩
              let Φ : ℝ → ℝ := fun t => if τ ≤ t then 1 else 0
              have hΦ_nn : ∀ t, 0 ≤ Φ t := fun t => by dsimp only [Φ]; split_ifs <;> norm_num
              have hΦ_mono : Monotone Φ := fun t1 t2 h12 => by
                dsimp only [Φ]; split_ifs with a b
                · exact le_rfl
                · exact absurd (a.trans h12) b
                · exact zero_le_one
                · exact le_rfl
              have hwt_m := hwt_log Φ hΦ_nn hΦ_mono
              have hiff : ∀ r : Fin rk, τ ≤ θ_s r ↔ r.1 < m := fun r => by
                constructor
                · intro hge; by_contra hnot; push Not at hnot
                  have hle : θ_s r ≤ θ_s ⟨m, h2⟩ := hθ_anti hnot
                  linarith
                · intro hlt; exact hθ_anti (show r ≤ ⟨m - 1, h1⟩ by change r.1 ≤ m - 1; omega)
              have hL_eq : ∑ r : Fin rk, Φ (θ_s r) * θ_s r = ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m), θ_s r := by
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => ?_
                dsimp only [Φ]; by_cases hlt : r.1 < m
                · rw [if_pos ((hiff r).mpr hlt), if_pos hlt, one_mul]
                · rw [if_neg (fun h => hlt ((hiff r).mp h)), if_neg hlt, zero_mul]
              have hR_eq : ∑ r : Fin rk, Φ (θ_s r) * xVec r = ∑ r ∈ Finset.univ.filter (fun r : Fin rk => r.1 < m), xVec r := by
                rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ => ?_
                dsimp only [Φ]; by_cases hlt : r.1 < m
                · rw [if_pos ((hiff r).mpr hlt), if_pos hlt, one_mul]
                · rw [if_neg (fun h => hlt ((hiff r).mp h)), if_neg hlt, zero_mul]
              rw [← hL_eq, ← hR_eq]; exact hwt_m
        have hstep2 : ∑ r : Fin rk, pBar r * θ_s r ≤ ∑ r : Fin rk, pBar r * xVec r :=
          abel_sum_le_of_partial_sum_le
            (fun r => Finset.sum_nonneg fun v _ => mul_nonneg (infWeight_nonneg v) (singVal_nonneg _ _))
            (fun a b hab => Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (singVal_antitone _ hab) (infWeight_nonneg v))
            hpart_θx
        -- (iv) Apply `chebyshev_log_sum_le` at each `r : Fin rk`!
        have hstep3 : ∑ r : Fin rk, pBar r * xVec r ≤
            ∑ v : InfinitePlace K, infWeight v *
              ∑ r : Fin (M i).rank, pT v i ⟨r.1, lt_of_lt_of_le r.2 hrkD⟩ *
                (Real.log (pT v i ⟨r.1, lt_of_lt_of_le r.2 hrkD⟩) + xT / (D : ℝ)) := by
          have hx_rew : ∀ r : Fin rk, xVec r =
              ∑ v : InfinitePlace K, infWeight v * (Real.log (pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩) + xT / (D : ℝ)) := fun r => by
            dsimp only [xVec]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            have hp_pos_r : 0 < pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩ := by
              rw [show pT v i _ = ((D : ℝ) / μ_v v) * singVal (M'_v v i) _ from hPtilde_sing v i _]
              exact mul_pos (div_pos hDpos (hμ_pos v)) ((hsing_pos_iff v i _).mpr (by dsimp; omega))
            have hsq : singValSq (P0.archOp v (M i)) ⟨r.1, lt_of_lt_of_le r.2 hrk_c⟩ =
                (Real.exp (xT / (D : ℝ)) * pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩) ^ 2 := by
              rw [← singVal_sq, hP0_sing v i _]
            rw [hsq, Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hp_pos_r.ne', Real.log_exp]; push_cast; ring
          have hch : ∀ r : Fin rk, pBar r * xVec r ≤
              ∑ v : InfinitePlace K, infWeight v * pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩ *
                (Real.log (pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩) + xT / (D : ℝ)) := fun r => by
            rw [hx_rew r]
            exact chebyshev_log_sum_le infWeight (fun v => pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_eq ▸ hrkD)⟩) (xT / (D : ℝ))
              infWeight_nonneg (sum_infWeight_eq_one K) fun v => by
                rw [show pT v i _ = ((D : ℝ) / μ_v v) * singVal (M'_v v i) _ from hPtilde_sing v i _]
                exact mul_pos (div_pos hDpos (hμ_pos v)) ((hsing_pos_iff v i _).mpr (by dsimp; omega))
          refine (Finset.sum_le_sum fun r _ => hch r).trans_eq ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          exact Fintype.sum_equiv (finCongr hrk_eq) _ _ fun r => by
            simp only [finCongr_apply, Fin.val_cast]; ring
        exact hstep1.trans (hstep2.trans hstep3)
      -- Assemble `hbal_v` and `hslice_ent` over all `i` and `v`!
      have hbal_avg : -(C_err * η) ≤ ∑ v : InfinitePlace K, infWeight v *
            ∑ i : ι, ∑ r : Fin D, pT v i r * (((Vi v i)ᴴ * A_hn v * Vi v i) r r - ((Ui v i)ᴴ * B_hn v * Ui v i) r r).re := by
        calc -(C_err * η) = ∑ v : InfinitePlace K, infWeight v * (-(C_err * η)) := by
              rw [← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hbal_v v) (infWeight_nonneg v)
      have hswap_lhs : ∑ v : InfinitePlace K, infWeight v *
            ∑ i : ι, ∑ r : Fin D, pT v i r * (((Vi v i)ᴴ * A_hn v * Vi v i) r r - ((Ui v i)ᴴ * B_hn v * Ui v i) r r).re =
          ∑ i : ι, ∑ v : InfinitePlace K, infWeight v *
            ∑ r : Fin D, pT v i r * (((Vi v i)ᴴ * A_hn v * Vi v i) r r - ((Ui v i)ᴴ * B_hn v * Ui v i) r r).re := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      have hrhs_id : ∑ i : ι, ∑ v : InfinitePlace K, infWeight v *
            ∑ r : Fin (M i).rank,
              pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_le i)⟩ *
              (Real.log (pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_le i)⟩) + xT / (D : ℝ)) =
          xT + ∑ v : InfinitePlace K, infWeight v * negH v := by
        rw [Finset.sum_comm]
        have hloc_id : ∀ v : InfinitePlace K,
            ∑ i : ι, infWeight v *
              ∑ r : Fin (M i).rank,
                pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_le i)⟩ *
                (Real.log (pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_le i)⟩) + xT / (D : ℝ)) =
            infWeight v * xT + infWeight v * negH v := fun v => by
          rw [← Finset.mul_sum]
          have hsum_pT : ∑ i : ι, ∑ r : Fin (M i).rank,
              pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_le i)⟩ = (D : ℝ) := by
            rw [← hPtilde_nuc v]; refine Finset.sum_congr rfl fun i _ => ?_
            unfold nucNorm; have hrkD : (M i).rank ≤ D := hrk_le i
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin D => r.1 < (M i).rank)]
            have h0 : ∑ r ∈ Finset.univ.filter (fun r : Fin D => ¬ r.1 < (M i).rank), pT v i r = 0 :=
              Finset.sum_eq_zero fun r hr => by
                have hs0 : singVal (M'_v v i) r = 0 :=
                  le_antisymm (not_lt.mp fun h => (Finset.mem_filter.mp hr).2 ((hsing_pos_iff v i r).mp h)) (singVal_nonneg _ _)
                rw [show pT v i r = ((D : ℝ) / μ_v v) * singVal (M'_v v i) r from hPtilde_sing v i r, hs0, mul_zero]
            rw [h0, add_zero]
            exact (Finset.sum_bij (fun r hr => (⟨r.1, (Finset.mem_filter.mp hr).2⟩ : Fin (M i).rank))
              (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 hrkD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
              (fun _ _ => rfl)).symm
          have hsplit : ∑ i : ι, ∑ r : Fin (M i).rank,
                pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_le i)⟩ *
                (Real.log (pT v i ⟨r.1, lt_of_lt_of_le r.2 (hrk_le i)⟩) + xT / (D : ℝ)) =
              negH v + (D : ℝ) * (xT / (D : ℝ)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_pT]; rfl
          rw [hsplit, mul_div_cancel₀ _ hDpos.ne']; ring
        rw [Finset.sum_congr rfl fun v _ => hloc_id v, Finset.sum_add_distrib, ← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
      calc -(C_err * η) ≤ _ := hbal_avg
        _ = _ := hswap_lhs
        _ ≤ _ := Finset.sum_le_sum fun i _ => hslice_ent i
        _ = xT + ∑ v : InfinitePlace K, infWeight v * negH v := hrhs_id
    -- Combine `hxT_ge_log`, `hvar1`, and `hvar2`!
    linarith
  -- Send `η → 0⁺` via `le_of_forall_pos_le_add`!
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let η : ℝ := min 1 (ε / (C_err + 1))
  have hC_nn : 0 ≤ C_err := div_nonneg (by positivity) hc_min_pos.le
  have hη_pos : 0 < η := lt_min one_pos (div_pos hε (by linarith))
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hη_err : (1 / 2 : ℝ) * C_err * η ≤ ε := by
    have h1 : η ≤ ε / (C_err + 1) := min_le_right _ _
    have h2 : C_err * η ≤ C_err * (ε / (C_err + 1)) := mul_le_mul_of_nonneg_left h1 hC_nn
    have h3 : C_err * (ε / (C_err + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    nlinarith
  linarith [hstep_eta η hη_pos hη_le1]

/-- **Flagship Asymptotic Theorem (`DB(M) ≥ (1/2) log(D + 1)`)**:
For every number field `K`, dimension `D ≥ 2`, and strictly full tuple `M : ι → Mat_D(K)`,
`(1 / 2) * Real.log (D + 1) ≤ DB M`.
Together with the simplex upper bound `DB(M_simp^{(D)}) = g(D) ≤ log(D + 1) - (1/2)`, this
establishes `μ_sf(D) = Θ(log D)` unconditionally! -/
theorem strictlyFull_DB_ge_half_log_D_add_one {D : ℕ} (hD : 2 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M) :
    (1 / 2 : ℝ) * Real.log ((D + 1 : ℕ) : ℝ) ≤ DB M :=
  DB_ge_of_balanced_pair_bound (by omega) hstrict.1 fun P hfin hvert hhoriz =>
    strictlyFull_balanced_pair_ge_half_log_D_add_one hD hstrict P hfin hvert hhoriz

/-- **Unified Sharp Asymptotic Lower Bounds for Strictly Full Tuples**:
Combines all three unconditional lower bounds for `D ≥ 2`, `k = (∑_i rank M_i) - D`:
`DB(M) ≥ max { (1/2) log(D + 1), (1/2) log(k + 1), log(D + 1) - (D / 2) log(1 + k / D) }`. -/
theorem strictlyFull_asymptotic_sharp_bounds {D : ℕ} (hD : 2 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M) :
    max ((1 / 2 : ℝ) * Real.log ((D + 1 : ℕ) : ℝ))
      (max ((1 / 2 : ℝ) * Real.log ((((∑ i : ι, (M i).rank) - D + 1 : ℕ) : ℝ)))
        (Real.log ((D + 1 : ℕ) : ℝ) -
          ((D : ℝ) / 2) * Real.log (1 + (((∑ i : ι, (M i).rank) - D : ℕ) : ℝ) / (D : ℝ)))) ≤ DB M :=
  max_le (strictlyFull_DB_ge_half_log_D_add_one hD hstrict)
    (max_le (strictlyFull_DB_ge_half_log_excess_add_one hD hstrict)
      (strictlyFull_DB_ge_log_D_sub hD hstrict))

end MainAsymptotics

end SharpOperatorGap
