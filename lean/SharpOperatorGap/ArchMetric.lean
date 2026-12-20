import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import SharpOperatorGap.RealInequalities
import SharpOperatorGap.Algebraic
import SharpOperatorGap.NonArchMetric

/-!
# Archimedean Exterior (Gram) Norms, Stack Equalization, and Sinkhorn Balancing

Over `ℂ`, we define the squared exterior volume `gramDet B = (Bᴴ * B).det.re` of a
`D × r` matrix `B` and the squared Frobenius norm `frobNormSq A = ∑_{i,j} ‖A i j‖^2`.

Using only Mathlib's Hermitian spectral theorem (`Matrix.IsHermitian.spectral_theorem`),
we prove completely algebraically (with zero compactness, topology, or differentiation):
- `gramDet_mul_right`, `gramDet_pos_of_injective`, `exists_orthonormal_basis_cols`,
  `exists_flag_orthonormal`
- `arch_subquotient_gramDet_eq_prod_eigs`: exact singular-value factorization of quotient
  exterior volumes plus eigenvalue-sum bound `∑ μ_t ≤ frobNormSq (T * U_Q)`
- `arch_subquotient_contractive_of_contractive`: if `Tᴴ * T ≤ 1`, then `gramDet` is contractive
- `arch_submodular`: `gramDet B_I * gramDet [B_I | B_U | B_V] ≤ gramDet [B_I | B_U] * gramDet [B_I | B_V]`
- `arch_dual_perp`: exact duality identity matching `nonarch_dual_perp`
- `arch_block_lower_bound`: unitary block-triangularization giving Frobenius sum lower bound
- `arch_equalize_stack`: exact vertical stack equalization `∑ (H M_i G)ᴴ (H M_i G) = 1`
  minimizing `(1/D) ∑ frobNormSq (H M_i G') / ‖G'.det‖^{2/D}` over all `G' ∈ GL_D(ℂ)`
- `arch_sinkhorn_balance`: one-step Sinkhorn balancing from `arch_equalize_stack` +
  `Real.log_le_sub_one_of_pos`, yielding approximate simultaneous vertical and horizontal
  stack contractions `∑ B_iᴴ B_i ≤ 1`, `∑ B_i B_iᴴ ≤ 1` with determinant ratio arbitrarily
  close to `q_∞(M)`.
-/

namespace SharpOperatorGap

open Matrix Finset Complex
open scoped ComplexOrder

section ArchBasic

lemma re_conj_mul_self (z : ℂ) : (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma re_prod_ofReal {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∏ i : ι, (f i : ℂ)).re = ∏ i : ι, f i := by
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

lemma im_prod_ofReal {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∏ i : ι, (f i : ℂ)).im = 0 := by
  rw [← Complex.ofReal_prod, Complex.ofReal_im]

lemma dotProduct_conjTranspose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) :
    star x ⬝ᵥ (Aᴴ * A) *ᵥ x = star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]

lemma dotProduct_mul_conjTranspose_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin m → ℂ) :
    star x ⬝ᵥ (A * Aᴴ) *ᵥ x = star (Aᴴ *ᵥ x) ⬝ᵥ (Aᴴ *ᵥ x) := by
  have h := dotProduct_conjTranspose_mul_self Aᴴ x
  rwa [Matrix.conjTranspose_conjTranspose] at h

lemma dotProduct_star_self_eq_sum_sq {n : ℕ} (v : Fin n → ℂ) :
    star v ⬝ᵥ v = ((∑ i : Fin n, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, star_def, Complex.conj_mul', Complex.ofReal_pow]

lemma re_dotProduct_star_self {n : ℕ} (v : Fin n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : Fin n, ‖v i‖ ^ 2 := by
  rw [dotProduct_star_self_eq_sum_sq, Complex.ofReal_re]

lemma spectral_theorem_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} (hH : S.IsHermitian) :
    S = (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

/-- Squared Hermitian exterior volume `det (Bᴴ * B).re` of a `D × r` complex matrix. -/
noncomputable def gramDet {D r : ℕ} (B : Matrix (Fin D) (Fin r) ℂ) : ℝ :=
  (Bᴴ * B).det.re

/-- Squared Frobenius norm `∑_{i,j} ‖A i j‖^2` of a complex matrix. -/
noncomputable def frobNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2

lemma frobNormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNormSq_eq_trace_re {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    frobNormSq A = (Aᴴ * A).trace.re := by
  unfold frobNormSq
  rw [Matrix.trace, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ∑ i : Fin m, ‖A i j‖ ^ 2 = ((Aᴴ * A) j j).re
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply, star_def, re_conj_mul_self]

lemma frobNormSq_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    frobNormSq Aᴴ = frobNormSq A := by
  unfold frobNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply]

lemma frobNormSq_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    frobNormSq Aᵀ = frobNormSq A := by
  unfold frobNormSq
  rw [Finset.sum_comm]
  rfl

lemma frobNormSq_eq_trace_mul_conjTranspose_re {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    frobNormSq A = (A * Aᴴ).trace.re := by
  rw [← frobNormSq_conjTranspose, frobNormSq_eq_trace_re, Matrix.conjTranspose_conjTranspose]

lemma gramDet_conj {D r : ℕ} (B : Matrix (Fin D) (Fin r) ℂ) :
    gramDet (B.map (starRingEnd ℂ)) = gramDet B := by
  unfold gramDet
  have h1 : (B.map (starRingEnd ℂ))ᴴ * B.map (starRingEnd ℂ) = (Bᴴ * B).map (starRingEnd ℂ) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul]
  rw [h1, det_map_eq, Complex.conj_re]

lemma gramDet_nonneg {D r : ℕ} (B : Matrix (Fin D) (Fin r) ℂ) : 0 ≤ gramDet B := by
  unfold gramDet
  have hpsd : (Bᴴ * B).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  rw [hpsd.isHermitian.det_eq_prod_eigenvalues]
  change 0 ≤ (∏ i : Fin r, (hpsd.isHermitian.eigenvalues i : ℂ)).re
  rw [re_prod_ofReal]
  exact Finset.prod_nonneg fun i _ => hpsd.eigenvalues_nonneg i

lemma gramDet_mul_right {D r : ℕ} (B : Matrix (Fin D) (Fin r) ℂ)
    (C : Matrix (Fin r) (Fin r) ℂ) :
    gramDet (B * C) = gramDet B * ‖C.det‖ ^ 2 := by
  unfold gramDet
  have h1 : (B * C)ᴴ * (B * C) = Cᴴ * (Bᴴ * B) * C := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, star_def]
  have hreal : ((Bᴴ * B).det).im = 0 := by
    have hpsd := Matrix.posSemidef_conjTranspose_mul_self B
    rw [hpsd.isHermitian.det_eq_prod_eigenvalues]
    exact im_prod_ofReal hpsd.isHermitian.eigenvalues
  have hprod : starRingEnd ℂ C.det * (Bᴴ * B).det * C.det =
      (Bᴴ * B).det * (starRingEnd ℂ C.det * C.det) := by ring
  rw [hprod, Complex.conj_mul', ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hreal, mul_zero, sub_zero]

lemma gramDet_unitary_mul_left {D r : ℕ} {U : Matrix (Fin D) (Fin D) ℂ}
    (hU : Uᴴ * U = 1) (B : Matrix (Fin D) (Fin r) ℂ) :
    gramDet (U * B) = gramDet B := by
  unfold gramDet
  have : (U * B)ᴴ * (U * B) = Bᴴ * B := by
    calc (U * B)ᴴ * (U * B) = Bᴴ * (Uᴴ * U) * B := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Bᴴ * B := by rw [hU, Matrix.mul_one]
  rw [this]

lemma frobNormSq_unitary_mul_left {m D n : ℕ} {U : Matrix (Fin m) (Fin D) ℂ}
    (hU : Uᴴ * U = 1) (A : Matrix (Fin D) (Fin n) ℂ) :
    frobNormSq (U * A) = frobNormSq A := by
  rw [frobNormSq_eq_trace_re, frobNormSq_eq_trace_re]
  have : (U * A)ᴴ * (U * A) = Aᴴ * A := by
    calc (U * A)ᴴ * (U * A) = Aᴴ * (Uᴴ * U) * A := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [hU, Matrix.mul_one]
  rw [this]

lemma frobNormSq_unitary_mul_right {m D n : ℕ} {U : Matrix (Fin D) (Fin n) ℂ}
    (hU : U * Uᴴ = 1) (A : Matrix (Fin m) (Fin D) ℂ) :
    frobNormSq (A * U) = frobNormSq A := by
  rw [frobNormSq_eq_trace_mul_conjTranspose_re, frobNormSq_eq_trace_mul_conjTranspose_re]
  have : (A * U) * (A * U)ᴴ = A * Aᴴ := by
    calc (A * U) * (A * U)ᴴ = A * (U * Uᴴ) * Aᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = A * Aᴴ := by rw [hU, Matrix.mul_one]
  rw [this]

lemma posDef_conjTranspose_mul_self_of_injective {D r : ℕ}
    {B : Matrix (Fin D) (Fin r) ℂ} (hinj : Function.Injective (Matrix.toLin' B)) :
    (Bᴴ * B).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_conjTranspose_mul_self B, fun x hx => ?_⟩
  have hBx : B *ᵥ x ≠ 0 := fun h0 => hx (hinj (by simp [Matrix.toLin'_apply, h0]))
  rw [dotProduct_conjTranspose_mul_self, dotProduct_star_self_eq_sum_sq]
  have hpos : 0 < ∑ i : Fin D, ‖(B *ᵥ x) i‖ ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin D, (B *ᵥ x) i ≠ 0 := by
      by_contra hall; push Not at hall; exact hBx (funext hall)
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  exact Complex.zero_lt_real.mpr hpos

lemma gramDet_pos_of_injective {D r : ℕ} {B : Matrix (Fin D) (Fin r) ℂ}
    (hinj : Function.Injective (Matrix.toLin' B)) :
    r ≤ D ∧ 0 < gramDet B := by
  have hrD : r ≤ D := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_pi] using this
  have hpd := posDef_conjTranspose_mul_self_of_injective hinj
  refine ⟨hrD, ?_⟩
  unfold gramDet
  rw [hpd.isHermitian.det_eq_prod_eigenvalues]
  change 0 < (∏ i : Fin r, (hpd.isHermitian.eigenvalues i : ℂ)).re
  rw [re_prod_ofReal]
  exact Finset.prod_pos fun i _ => hpd.eigenvalues_pos i

/-- Positive definite inverse square root: for any `PosDef S`, there is invertible `G` with
`Gᴴ * S * G = 1`, `Gᴴ = G`, and `‖G.det‖^2 * S.det.re = 1`. -/
lemma exists_inv_sqrt_of_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosDef) :
    ∃ G : Matrix (Fin n) (Fin n) ℂ, IsUnit G.det ∧ Gᴴ = G ∧ Gᴴ * S * G = 1 ∧
      G * Gᴴ * S = 1 ∧ ‖G.det‖ ^ 2 * S.det.re = 1 := by
  let hH := hS.isHermitian
  let U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hU_left : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_right : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let d : Fin n → ℝ := fun i => (Real.sqrt (hH.eigenvalues i))⁻¹
  let Dmat : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => (d i : ℂ)
  let G : Matrix (Fin n) (Fin n) ℂ := U * Dmat * Uᴴ
  have hD_herm : Dmatᴴ = Dmat := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Dmat, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    · simp [Dmat, Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
  have hG_herm : Gᴴ = G := by
    simp only [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm, Matrix.mul_assoc]
  have hS_spec : S = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ :=
    spectral_theorem_eq hH
  have hD_sq : Dmat * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Dmat = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hpos : 0 < hH.eigenvalues i := hS.eigenvalues_pos i
      have hsqrt_ne : Real.sqrt (hH.eigenvalues i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hreal : d i * hH.eigenvalues i * d i = 1 := by
        dsimp only [d]
        field_simp [hsqrt_ne]
        exact (Real.sq_sqrt hpos.le).symm
      exact_mod_cast hreal
    · simp [hij]
  have hGSG : Gᴴ * S * G = 1 := by
    rw [hG_herm]
    calc G * S * G
        = U * Dmat * (Uᴴ * U) * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
            (Uᴴ * U) * Dmat * Uᴴ := by
          conv_lhs => rw [hS_spec]
          simp only [G, Matrix.mul_assoc]
      _ = U * (Dmat * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Dmat) * Uᴴ := by
          rw [hU_left]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [hD_sq, Matrix.mul_one]
      _ = 1 := hU_right
  have hG_unit : IsUnit G.det := by
    have hdet := congrArg Matrix.det hGSG
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨(Gᴴ * S).det, by rw [mul_comm]; exact hdet⟩
  have hGGS : G * Gᴴ * S = 1 := by
    have h1 : G * (Gᴴ * S * G) * G⁻¹ = 1 := by
      rw [hGSG, Matrix.mul_one, Matrix.mul_nonsing_inv G hG_unit]
    calc G * Gᴴ * S = G * Gᴴ * S * (G * G⁻¹) := by rw [Matrix.mul_nonsing_inv G hG_unit, Matrix.mul_one]
      _ = G * (Gᴴ * S * G) * G⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := h1
  have hdet_prod : ‖G.det‖ ^ 2 * S.det.re = 1 := by
    have hdet := congrArg (fun M => M.det.re) hGSG
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, star_def, Matrix.det_one,
        Complex.one_re] at hdet
    have hS_im : S.det.im = 0 := by
      rw [hH.det_eq_prod_eigenvalues]
      exact im_prod_ofReal hH.eigenvalues
    have hrearr : starRingEnd ℂ G.det * S.det * G.det = S.det * (starRingEnd ℂ G.det * G.det) := by ring
    rw [hrearr, Complex.conj_mul', ← Complex.ofReal_pow] at hdet
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hS_im] at hdet
    linarith
  exact ⟨G, hG_unit, hG_herm, hGSG, hGGS, hdet_prod⟩

/-- Orthonormalize the columns of any full-column-rank `D × r` complex matrix `B`. -/
theorem exists_orthonormal_basis_cols {D r : ℕ} {B : Matrix (Fin D) (Fin r) ℂ}
    (hinj : Function.Injective (Matrix.toLin' B)) :
    ∃ C : Matrix (Fin r) (Fin r) ℂ, IsUnit C.det ∧
      (B * C)ᴴ * (B * C) = 1 ∧ gramDet (B * C) = 1 ∧ ‖C.det‖ ^ 2 = (gramDet B)⁻¹ := by
  have hpd := posDef_conjTranspose_mul_self_of_injective hinj
  obtain ⟨C, hC_unit, _, hCBC, _, hdet_prod⟩ := exists_inv_sqrt_of_posDef hpd
  have hBC_orth : (B * C)ᴴ * (B * C) = 1 := by
    calc (B * C)ᴴ * (B * C) = Cᴴ * (Bᴴ * B) * C := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := hCBC
  have hBC_det : gramDet (B * C) = 1 := by
    unfold gramDet; rw [hBC_orth, Matrix.det_one, Complex.one_re]
  have hB_pos : 0 < gramDet B := (gramDet_pos_of_injective hinj).2
  have hC_norm : ‖C.det‖ ^ 2 = (gramDet B)⁻¹ := by
    have : ‖C.det‖ ^ 2 * gramDet B = 1 := hdet_prod
    exact eq_inv_of_mul_eq_one_left this
  exact ⟨C, hC_unit, hBC_orth, hBC_det, hC_norm⟩

/-- **Flag Orthonormalization** (archimedean twin of `exists_flag_max_pivot`):
Given `[B₁ | B₂]` with injective `toLin'`, produce block-upper-triangular `(C₁, C₁₂, C₂)`
such that `U₁ = B₁ * C₁` and `U₂ = B₁ * C₁₂ + B₂ * C₂` satisfy `U₁ᴴ U₁ = 1`, `U₂ᴴ U₂ = 1`,
`U₁ᴴ U₂ = 0`, `‖C₁.det‖^2 = (gramDet B₁)⁻¹`, and `‖C₂.det‖^2 = gramDet B₁ / gramDet [B₁ | B₂]`. -/
theorem exists_flag_orthonormal {D r₁ r₂ : ℕ}
    {B₁ : Matrix (Fin D) (Fin r₁) ℂ} {B₂ : Matrix (Fin D) (Fin r₂) ℂ}
    (hinj : Function.Injective (Matrix.toLin' (concatCols B₁ B₂))) :
    ∃ (C₁ : Matrix (Fin r₁) (Fin r₁) ℂ) (C₁₂ : Matrix (Fin r₁) (Fin r₂) ℂ)
      (C₂ : Matrix (Fin r₂) (Fin r₂) ℂ),
      IsUnit C₁.det ∧ IsUnit C₂.det ∧
      (B₁ * C₁)ᴴ * (B₁ * C₁) = 1 ∧
      (B₁ * C₁₂ + B₂ * C₂)ᴴ * (B₁ * C₁₂ + B₂ * C₂) = 1 ∧
      (B₁ * C₁)ᴴ * (B₁ * C₁₂ + B₂ * C₂) = 0 ∧
      ‖C₁.det‖ ^ 2 = (gramDet B₁)⁻¹ ∧
      ‖C₂.det‖ ^ 2 = gramDet B₁ / gramDet (concatCols B₁ B₂) := by
  have hB₁_inj : Function.Injective (Matrix.toLin' B₁) := by
    intro x y hxy
    let wx : Fin (r₁ + r₂) → ℂ := fun j => match finSumFinEquiv.symm j with | Sum.inl a => x a | Sum.inr _ => 0
    let wy : Fin (r₁ + r₂) → ℂ := fun j => match finSumFinEquiv.symm j with | Sum.inl a => y a | Sum.inr _ => 0
    have hEq : Matrix.toLin' (concatCols B₁ B₂) wx = Matrix.toLin' (concatCols B₁ B₂) wy := by
      ext p
      change (concatCols B₁ B₂ *ᵥ wx) p = (concatCols B₁ B₂ *ᵥ wy) p
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
          ← Equiv.sum_comp finSumFinEquiv, ← Equiv.sum_comp finSumFinEquiv,
          Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hz1 : ∀ (w : Fin (r₁ + r₂) → ℂ), (∀ b, w (finSumFinEquiv (Sum.inr b)) = 0) →
          ∑ b : Fin r₂, concatCols B₁ B₂ p (finSumFinEquiv (Sum.inr b)) * w (finSumFinEquiv (Sum.inr b)) = 0 :=
        fun w hw => Finset.sum_eq_zero fun b _ => by rw [hw b, mul_zero]
      rw [hz1 wx (fun b => by simp [wx]), hz1 wy (fun b => by simp [wy]), add_zero, add_zero]
      have h1 : ∑ a : Fin r₁, concatCols B₁ B₂ p (finSumFinEquiv (Sum.inl a)) * wx (finSumFinEquiv (Sum.inl a)) =
          (B₁ *ᵥ x) p := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun a _ => by rw [concatCols_apply_inl]; simp [wx]
      have h2 : ∑ a : Fin r₁, concatCols B₁ B₂ p (finSumFinEquiv (Sum.inl a)) * wy (finSumFinEquiv (Sum.inl a)) =
          (B₁ *ᵥ y) p := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun a _ => by rw [concatCols_apply_inl]; simp [wy]
      rw [h1, h2]
      exact congrFun hxy p
    have hwxy := hinj hEq
    ext a
    have := congrFun hwxy (finSumFinEquiv (Sum.inl a))
    simpa [wx, wy] using this
  obtain ⟨C₁, hC₁, hU₁_orth, _, hC₁_norm⟩ := exists_orthonormal_basis_cols hB₁_inj
  set U₁ := B₁ * C₁
  set Z : Matrix (Fin r₁) (Fin r₂) ℂ := -(U₁ᴴ * B₂)
  set B₂_orth := U₁ * Z + B₂
  have hU₁B₂_orth : U₁ᴴ * B₂_orth = 0 := by
    calc U₁ᴴ * B₂_orth = (U₁ᴴ * U₁) * Z + U₁ᴴ * B₂ := by
          dsimp only [B₂_orth]
          rw [Matrix.mul_add, ← Matrix.mul_assoc]
      _ = Z + U₁ᴴ * B₂ := by rw [hU₁_orth, Matrix.one_mul]
      _ = 0 := neg_add_cancel _
  have hB₂_inj : Function.Injective (Matrix.toLin' B₂_orth) := by
    intro x y hxy
    have h0 : B₂_orth *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
    -- `[U₁ | B₂_orth] = [B₁ | B₂] * block(C₁, C₁ * Z, 1)` is injective too!
    let Mblk := blockSplitMatrix (rfl : r₁ + r₂ = r₁ + r₂) C₁ (C₁ * Z) 1
    have hMblk_det : IsUnit Mblk.det := by
      rw [blockSplitMatrix_det, Matrix.det_one, mul_one]; exact hC₁
    have h12_eq : concatCols U₁ B₂_orth = concatCols B₁ B₂ * Mblk := by
      rw [concatCols_mul_block, Matrix.mul_one, ← Matrix.mul_assoc]
    let w : Fin (r₁ + r₂) → ℂ := fun j => match finSumFinEquiv.symm j with
      | Sum.inl _ => 0 | Sum.inr b => (x - y) b
    have hUw : concatCols U₁ B₂_orth *ᵥ w = 0 := by
      ext p
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      have hz : ∑ a : Fin r₁, concatCols U₁ B₂_orth p (finSumFinEquiv (Sum.inl a)) * w (finSumFinEquiv (Sum.inl a)) = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [w]
      rw [hz, zero_add]
      have h2 : ∑ b : Fin r₂, concatCols U₁ B₂_orth p (finSumFinEquiv (Sum.inr b)) * w (finSumFinEquiv (Sum.inr b)) =
          (B₂_orth *ᵥ (x - y)) p := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun b _ => by rw [concatCols_apply_inr]; simp [w]
      rw [h2, h0]
    have hMw : Mblk *ᵥ w = 0 := by
      apply hinj
      change concatCols B₁ B₂ *ᵥ (Mblk *ᵥ w) = concatCols B₁ B₂ *ᵥ 0
      rw [Matrix.mulVec_mulVec, ← h12_eq, hUw, Matrix.mulVec_zero]
    have hw0 : w = 0 := by
      have := congrArg (Mblk⁻¹ *ᵥ ·) hMw
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Mblk hMblk_det, Matrix.one_mulVec,
           Matrix.mulVec_zero] at this
    ext b
    have := congrFun hw0 (finSumFinEquiv (Sum.inr b))
    simp only [w, Equiv.symm_apply_apply, Pi.zero_apply, Pi.sub_apply, sub_eq_zero] at this
    exact this
  obtain ⟨C₂, hC₂, hU₂_orth, _, _⟩ := exists_orthonormal_basis_cols hB₂_inj
  set U₂ := B₂_orth * C₂
  have hU₂_eq : U₂ = B₁ * (C₁ * Z * C₂) + B₂ * C₂ := by
    simp [U₂, B₂_orth, U₁, Matrix.add_mul, Matrix.mul_assoc]
  have hU₁U₂_orth : U₁ᴴ * U₂ = 0 := by
    rw [show U₁ᴴ * (B₂_orth * C₂) = (U₁ᴴ * B₂_orth) * C₂ from (Matrix.mul_assoc _ _ _).symm,
        hU₁B₂_orth, Matrix.zero_mul]
  have hU_full_orth : (concatCols U₁ U₂)ᴴ * (concatCols U₁ U₂) = 1 := by
    ext i j
    obtain ⟨si, rfl⟩ : ∃ si, finSumFinEquiv si = i := ⟨finSumFinEquiv.symm i, finSumFinEquiv.apply_symm_apply i⟩
    obtain ⟨sj, rfl⟩ : ∃ sj, finSumFinEquiv sj = j := ⟨finSumFinEquiv.symm j, finSumFinEquiv.apply_symm_apply j⟩
    rw [Matrix.mul_apply]
    simp only [Matrix.one_apply, finSumFinEquiv.injective.eq_iff]
    cases si with
    | inl a =>
      cases sj with
      | inl a' =>
        have h := congrFun (congrFun hU₁_orth a) a'
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, concatCols_apply_inl,
          Sum.inl.injEq, Matrix.one_apply] at h ⊢
        exact h
      | inr b' =>
        have h := congrFun (congrFun hU₁U₂_orth a) b'
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, concatCols_apply_inl,
          concatCols_apply_inr, Matrix.zero_apply, reduceCtorEq, ↓reduceIte] at h ⊢
        exact h
    | inr b =>
      cases sj with
      | inl a' =>
        have hU₂U₁ : U₂ᴴ * U₁ = 0 := by
          have := congrArg Matrix.conjTranspose hU₁U₂_orth
          simpa [Matrix.conjTranspose_mul] using this
        have h := congrFun (congrFun hU₂U₁ b) a'
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, concatCols_apply_inl,
          concatCols_apply_inr, Matrix.zero_apply, reduceCtorEq, ↓reduceIte] at h ⊢
        exact h
      | inr b' =>
        have h := congrFun (congrFun hU₂_orth b) b'
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, concatCols_apply_inr,
          Sum.inr.injEq, Matrix.one_apply] at h ⊢
        exact h
  have hU_det : gramDet (concatCols U₁ U₂) = 1 := by
    unfold gramDet; rw [hU_full_orth, Matrix.det_one, Complex.one_re]
  have hC₂_norm : ‖C₂.det‖ ^ 2 = gramDet B₁ / gramDet (concatCols B₁ B₂) := by
    have hmul : concatCols U₁ U₂ = concatCols B₁ B₂ * blockSplitMatrix rfl C₁ (C₁ * Z * C₂) C₂ := by
      rw [concatCols_mul_block, ← hU₂_eq]
    have h := gramDet_mul_right (concatCols B₁ B₂) (blockSplitMatrix rfl C₁ (C₁ * Z * C₂) C₂)
    rw [← hmul, hU_det, blockSplitMatrix_det, norm_mul, mul_pow, hC₁_norm] at h
    have h1_pos : 0 < gramDet B₁ := (gramDet_pos_of_injective hB₁_inj).2
    have h12_pos : 0 < gramDet (concatCols B₁ B₂) := (gramDet_pos_of_injective hinj).2
    field_simp [h1_pos.ne', h12_pos.ne'] at h ⊢
    linarith
  refine ⟨C₁, C₁ * Z * C₂, C₂, hC₁, hC₂, hU₁_orth, ?_, ?_, hC₁_norm, hC₂_norm⟩
  · rw [← hU₂_eq]; exact hU₂_orth
  · rw [← hU₂_eq]; exact hU₁U₂_orth

/-- **Archimedean Subquotient Eigenvalue Formula**:
Given `T : D × D`, `W₁ : D × s₁`, `B_K : D × r₁`, `B_Q : D × k` with `T * B_K = W₁ * X`,
`concatCols B_K B_Q` injective, and `concatCols W₁ (T * B_Q)` injective:
there exist orthonormal `U_K, U_Q` (spanning `B_K` and `[B_K | B_Q] / B_K`) and positive
eigenvalues `μ : Fin k → ℝ` such that:
1. `(gramDet [W₁ | T * B_Q] / gramDet W₁) * (gramDet B_K / gramDet [B_K | B_Q]) = ∏ t, μ t`,
2. `∑ t, μ t ≤ frobNormSq (T * U_Q)`,
3. If `∀ v, (vᴴ * Tᴴ * T * v).re ≤ (vᴴ * v).re` (i.e. `Tᴴ * T ≤ 1`), then every `μ t ≤ 1`
   and hence `gramDet [W₁ | T * B_Q] * gramDet B_K ≤ gramDet W₁ * gramDet [B_K | B_Q]`. -/
theorem arch_subquotient_eigs {D s₁ r₁ k : ℕ}
    (T : Matrix (Fin D) (Fin D) ℂ)
    {W₁ : Matrix (Fin D) (Fin s₁) ℂ} (hW₁ : Function.Injective (Matrix.toLin' W₁))
    {B_K : Matrix (Fin D) (Fin r₁) ℂ} {B_Q : Matrix (Fin D) (Fin k) ℂ}
    (hBKQ : Function.Injective (Matrix.toLin' (concatCols B_K B_Q)))
    (hWT : Function.Injective (Matrix.toLin' (concatCols W₁ (T * B_Q))))
    {X : Matrix (Fin s₁) (Fin r₁) ℂ} (hTK : T * B_K = W₁ * X) :
    ∃ (U_K : Matrix (Fin D) (Fin r₁) ℂ) (U_Q : Matrix (Fin D) (Fin k) ℂ)
      (C₁ : Matrix (Fin r₁) (Fin r₁) ℂ) (C₁₂ : Matrix (Fin r₁) (Fin k) ℂ)
      (C₂ : Matrix (Fin k) (Fin k) ℂ)
      (μ : Fin k → ℝ),
      IsUnit C₁.det ∧ IsUnit C₂.det ∧
      U_K = B_K * C₁ ∧ U_Q = B_K * C₁₂ + B_Q * C₂ ∧
      U_Kᴴ * U_K = 1 ∧ U_Qᴴ * U_Q = 1 ∧ U_Kᴴ * U_Q = 0 ∧
      (∀ t, 0 < μ t) ∧
      (gramDet (concatCols W₁ (T * B_Q)) / gramDet W₁) *
          (gramDet B_K / gramDet (concatCols B_K B_Q)) = ∏ t : Fin k, μ t ∧
      (∑ t : Fin k, μ t) ≤ frobNormSq (T * U_Q) ∧
      ((∀ v : Fin D → ℂ, (star v ⬝ᵥ (Tᴴ * T) *ᵥ v).re ≤ (star v ⬝ᵥ v).re) →
        ∀ t, μ t ≤ 1) := by
  obtain ⟨D₁, hD₁, hV₁_orth, _, hD₁_norm⟩ := exists_orthonormal_basis_cols hW₁
  obtain ⟨C₁, C₁₂, C₂, hC₁, hC₂, hUK_orth, hUQ_orth, hUKQ_orth, _, hC₂_norm⟩ :=
    exists_flag_orthonormal hBKQ
  set V₁ := W₁ * D₁
  set U_K := B_K * C₁
  set U_Q := B_K * C₁₂ + B_Q * C₂
  -- Orthogonal projection `P_perp := 1 - V₁ * V₁ᴴ` onto `(span W₁)⊥`.
  let P_perp : Matrix (Fin D) (Fin D) ℂ := 1 - V₁ * V₁ᴴ
  have hP_herm : P_perpᴴ = P_perp := by
    simp [P_perp, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have hP_idem : P_perp * P_perp = P_perp := by
    calc P_perp * P_perp
        = 1 - V₁ * V₁ᴴ - V₁ * V₁ᴴ + V₁ * (V₁ᴴ * V₁) * V₁ᴴ := by
          simp only [P_perp, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]; abel
      _ = P_perp := by rw [hV₁_orth, Matrix.mul_one]; dsimp only [P_perp]; abel
  have hV₁P : V₁ᴴ * P_perp = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hV₁_orth, Matrix.one_mul, sub_self]
  let R : Matrix (Fin D) (Fin k) ℂ := P_perp * (T * U_Q)
  -- Express `[V₁ | T * U_Q] = [V₁ | R] * block(1, V₁ᴴ * T * U_Q, 1)` so `gramDet [V₁ | T * U_Q] = gramDet R`!
  have hTUQ_decomp : T * U_Q = V₁ * (V₁ᴴ * (T * U_Q)) + R := by
    simp [R, P_perp, Matrix.sub_mul, Matrix.mul_assoc]
  have hWTUQ_eq : concatCols V₁ (T * U_Q) =
      concatCols W₁ (T * B_Q) * blockSplitMatrix rfl D₁ (X * C₁₂) C₂ := by
    rw [concatCols_mul_block]
    congr 1
    calc T * (B_K * C₁₂ + B_Q * C₂)
        = (T * B_K) * C₁₂ + (T * B_Q) * C₂ := by rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = W₁ * (X * C₁₂) + (T * B_Q) * C₂ := by rw [hTK, Matrix.mul_assoc]
  have hWTUQ_R : concatCols V₁ (T * U_Q) =
      concatCols V₁ R * blockSplitMatrix rfl 1 (V₁ᴴ * (T * U_Q)) 1 := by
    rw [concatCols_mul_block, Matrix.mul_one, Matrix.mul_one, ← hTUQ_decomp]
  -- `R` is injective because `[V₁ | R]` is injective!
  have hR_inj : Function.Injective (Matrix.toLin' R) := by
    have hV_R_inj : Function.Injective (Matrix.toLin' (concatCols V₁ R)) := by
      have hblk1 : IsUnit (blockSplitMatrix (rfl : s₁ + k = s₁ + k) D₁ (X * C₁₂) C₂).det := by
        rw [blockSplitMatrix_det]; exact hD₁.mul hC₂
      have hblk2 : IsUnit (blockSplitMatrix (rfl : s₁ + k = s₁ + k)
          (1 : Matrix (Fin s₁) (Fin s₁) ℂ) (V₁ᴴ * (T * U_Q)) (1 : Matrix (Fin k) (Fin k) ℂ)).det := by
        rw [blockSplitMatrix_det, Matrix.det_one, Matrix.det_one, mul_one]; exact isUnit_one
      intro x y hxy
      let M1 := blockSplitMatrix (rfl : s₁ + k = s₁ + k) D₁ (X * C₁₂) C₂
      let M2 := blockSplitMatrix (rfl : s₁ + k = s₁ + k) (1 : Matrix (Fin s₁) (Fin s₁) ℂ)
          (V₁ᴴ * (T * U_Q)) (1 : Matrix (Fin k) (Fin k) ℂ)
      have h1 : concatCols V₁ (T * U_Q) *ᵥ (M2⁻¹ *ᵥ x) =
          concatCols V₁ (T * U_Q) *ᵥ (M2⁻¹ *ᵥ y) := by
        rw [hWTUQ_R, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.mul_assoc, Matrix.mul_nonsing_inv M2 hblk2, Matrix.mul_one]
        exact hxy
      rw [hWTUQ_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
      have h2 := hWT h1
      have h3 := congrArg (M1⁻¹ *ᵥ ·) h2
      change M1⁻¹ *ᵥ (M1 *ᵥ (M2⁻¹ *ᵥ x)) = M1⁻¹ *ᵥ (M1 *ᵥ (M2⁻¹ *ᵥ y)) at h3
      rw [Matrix.mulVec_mulVec (M2⁻¹ *ᵥ x) M1⁻¹ M1, Matrix.mulVec_mulVec (M2⁻¹ *ᵥ y) M1⁻¹ M1,
          Matrix.nonsing_inv_mul M1 hblk1, Matrix.one_mulVec, Matrix.one_mulVec] at h3
      have h4 := congrArg (M2 *ᵥ ·) h3
      rwa [Matrix.mulVec_mulVec x M2 M2⁻¹, Matrix.mulVec_mulVec y M2 M2⁻¹,
           Matrix.mul_nonsing_inv M2 hblk2, Matrix.one_mulVec, Matrix.one_mulVec] at h4
    intro x y hxy
    let wx : Fin (s₁ + k) → ℂ := fun j => match finSumFinEquiv.symm j with | Sum.inl _ => 0 | Sum.inr b => x b
    let wy : Fin (s₁ + k) → ℂ := fun j => match finSumFinEquiv.symm j with | Sum.inl _ => 0 | Sum.inr b => y b
    have hEq : concatCols V₁ R *ᵥ wx = concatCols V₁ R *ᵥ wy := by
      ext p
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
          ← Equiv.sum_comp finSumFinEquiv, ← Equiv.sum_comp finSumFinEquiv,
          Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hz : ∀ (w : Fin (s₁ + k) → ℂ), (∀ a, w (finSumFinEquiv (Sum.inl a)) = 0) →
          ∑ a : Fin s₁, concatCols V₁ R p (finSumFinEquiv (Sum.inl a)) * w (finSumFinEquiv (Sum.inl a)) = 0 :=
        fun w hw => Finset.sum_eq_zero fun a _ => by rw [hw a, mul_zero]
      rw [hz wx (fun a => by simp [wx]), hz wy (fun a => by simp [wy]), zero_add, zero_add]
      have h1 : ∑ b : Fin k, concatCols V₁ R p (finSumFinEquiv (Sum.inr b)) * wx (finSumFinEquiv (Sum.inr b)) = (R *ᵥ x) p := by
        rw [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun b _ => by rw [concatCols_apply_inr]; simp [wx]
      have h2 : ∑ b : Fin k, concatCols V₁ R p (finSumFinEquiv (Sum.inr b)) * wy (finSumFinEquiv (Sum.inr b)) = (R *ᵥ y) p := by
        rw [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun b _ => by rw [concatCols_apply_inr]; simp [wy]
      rw [h1, h2]; exact congrFun hxy p
    have hwxy := hV_R_inj hEq
    ext b
    have := congrFun hwxy (finSumFinEquiv (Sum.inr b))
    simpa [wx, wy] using this
  have hR_pd : (Rᴴ * R).PosDef := posDef_conjTranspose_mul_self_of_injective hR_inj
  -- Compute `gramDet [V₁ | R] = gramDet R` because `V₁ᴴ * R = 0` and `V₁ᴴ * V₁ = 1`!
  have hV₁R_orth : V₁ᴴ * R = 0 := by
    rw [show V₁ᴴ * (P_perp * (T * U_Q)) = (V₁ᴴ * P_perp) * (T * U_Q) from (Matrix.mul_assoc _ _ _).symm,
        hV₁P, Matrix.zero_mul]
  have hVR_det : gramDet (concatCols V₁ R) = gramDet R := by
    unfold gramDet
    let Gmat := ((concatCols V₁ R)ᴴ * concatCols V₁ R).reindex finSumFinEquiv.symm finSumFinEquiv.symm
    have hGmat : Gmat = Matrix.fromBlocks (1 : Matrix (Fin s₁) (Fin s₁) ℂ) 0 0 (Rᴴ * R) := by
      ext sr sc
      simp only [Gmat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      cases sr with
      | inl a =>
        cases sc with
        | inl a' =>
          have h := congrFun (congrFun hV₁_orth a) a'
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Matrix.conjTranspose_apply,
            concatCols_apply_inl] at h ⊢
          exact h
        | inr b' =>
          have h := congrFun (congrFun hV₁R_orth a) b'
          simp only [Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.conjTranspose_apply,
            concatCols_apply_inl, concatCols_apply_inr, Matrix.zero_apply] at h ⊢
          exact h
      | inr b =>
        cases sc with
        | inl a' =>
          have hRV₁ : Rᴴ * V₁ = 0 := by
            have := congrArg Matrix.conjTranspose hV₁R_orth
            simpa [Matrix.conjTranspose_mul] using this
          have h := congrFun (congrFun hRV₁ b) a'
          simp only [Matrix.fromBlocks_apply₂₁, Matrix.mul_apply, Matrix.conjTranspose_apply,
            concatCols_apply_inl, concatCols_apply_inr, Matrix.zero_apply] at h ⊢
          exact h
        | inr b' =>
          simp only [Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.conjTranspose_apply,
            concatCols_apply_inr]
    have hdet1 : Gmat.det = ((concatCols V₁ R)ᴴ * concatCols V₁ R).det := Matrix.det_reindex_self _ _
    rw [← hdet1, hGmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  -- Relate `gramDet R` to the ratio of Gram determinants!
  have hratio : (gramDet (concatCols W₁ (T * B_Q)) / gramDet W₁) *
      (gramDet B_K / gramDet (concatCols B_K B_Q)) = gramDet R := by
    have h1 := gramDet_mul_right (concatCols W₁ (T * B_Q)) (blockSplitMatrix rfl D₁ (X * C₁₂) C₂)
    rw [← hWTUQ_eq, hWTUQ_R, gramDet_mul_right, blockSplitMatrix_det, Matrix.det_one, Matrix.det_one,
        mul_one, norm_one, one_pow, mul_one, hVR_det] at h1
    rw [blockSplitMatrix_det, norm_mul, mul_pow, hD₁_norm, hC₂_norm] at h1
    rw [h1]; ring
  let μ : Fin k → ℝ := hR_pd.isHermitian.eigenvalues
  have hμ_pos : ∀ t, 0 < μ t := fun t => hR_pd.eigenvalues_pos t
  have hμ_prod : gramDet R = ∏ t : Fin k, μ t := by
    unfold gramDet
    rw [hR_pd.isHermitian.det_eq_prod_eigenvalues]
    exact re_prod_ofReal μ
  have hμ_sum : ∑ t : Fin k, μ t ≤ frobNormSq (T * U_Q) := by
    have htr : ∑ t : Fin k, μ t = (Rᴴ * R).trace.re := by
      have h := hR_pd.isHermitian.trace_eq_sum_eigenvalues
      have hre := congrArg Complex.re h
      simpa [μ] using hre.symm
    rw [htr, ← frobNormSq_eq_trace_re]
    -- Show `frobNormSq (P_perp * A) ≤ frobNormSq A` because `Aᴴ A - (P_perp A)ᴴ (P_perp A) = (V₁ᴴ A)ᴴ (V₁ᴴ A)`!
    rw [frobNormSq_eq_trace_re, frobNormSq_eq_trace_re]
    have hdiff : (T * U_Q)ᴴ * (T * U_Q) - Rᴴ * R = (V₁ᴴ * (T * U_Q))ᴴ * (V₁ᴴ * (T * U_Q)) := by
      have hRHR : Rᴴ * R = (T * U_Q)ᴴ * P_perp * (T * U_Q) := by
        calc (P_perp * (T * U_Q))ᴴ * (P_perp * (T * U_Q))
            = (T * U_Q)ᴴ * (P_perpᴴ * P_perp) * (T * U_Q) := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (T * U_Q)ᴴ * P_perp * (T * U_Q) := by rw [hP_herm, hP_idem]
      rw [hRHR]
      simp [P_perp, Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have htr_diff : ((T * U_Q)ᴴ * (T * U_Q)).trace.re - (Rᴴ * R).trace.re =
        frobNormSq (V₁ᴴ * (T * U_Q)) := by
      rw [frobNormSq_eq_trace_re, ← hdiff, Matrix.trace_sub, Complex.sub_re]
    linarith [frobNormSq_nonneg (V₁ᴴ * (T * U_Q))]
  have hμ_le_one : (∀ v : Fin D → ℂ, (star v ⬝ᵥ (Tᴴ * T) *ᵥ v).re ≤ (star v ⬝ᵥ v).re) →
      ∀ t, μ t ≤ 1 := by
    intro hcontr t
    let e_t : Fin k → ℂ := ⇑(hR_pd.isHermitian.eigenvectorBasis t)
    have he_norm : (star e_t ⬝ᵥ e_t).re = 1 := by
      have h := hR_pd.isHermitian.eigenvectorBasis.orthonormal.1 t
      have hsq : ∑ j : Fin k, ‖e_t j‖ ^ 2 = 1 := by
        have := congrArg (fun x : ℝ => x ^ 2) h
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at this
        exact this
      rw [dotProduct, Complex.re_sum, ← hsq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.star_apply, star_def, re_conj_mul_self]
    have hμ_eq : μ t = (star e_t ⬝ᵥ (Rᴴ * R) *ᵥ e_t).re := by
      simpa [μ, e_t] using hR_pd.isHermitian.eigenvalues_eq t
    have h1 : (star e_t ⬝ᵥ (Rᴴ * R) *ᵥ e_t).re ≤ (star e_t ⬝ᵥ ((T * U_Q)ᴴ * (T * U_Q)) *ᵥ e_t).re := by
      have hdiff : (T * U_Q)ᴴ * (T * U_Q) - Rᴴ * R = (V₁ᴴ * (T * U_Q))ᴴ * (V₁ᴴ * (T * U_Q)) := by
        have hRHR : Rᴴ * R = (T * U_Q)ᴴ * P_perp * (T * U_Q) := by
          calc (P_perp * (T * U_Q))ᴴ * (P_perp * (T * U_Q))
              = (T * U_Q)ᴴ * (P_perpᴴ * P_perp) * (T * U_Q) := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = (T * U_Q)ᴴ * P_perp * (T * U_Q) := by rw [hP_herm, hP_idem]
        rw [hRHR]
        simp [P_perp, Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have hpsd := Matrix.posSemidef_conjTranspose_mul_self (V₁ᴴ * (T * U_Q))
      have hnn : 0 ≤ (star e_t ⬝ᵥ ((V₁ᴴ * (T * U_Q))ᴴ * (V₁ᴴ * (T * U_Q))) *ᵥ e_t).re :=
        hpsd.re_dotProduct_nonneg e_t
      rw [← hdiff, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at hnn
      linarith
    have h2 : (star e_t ⬝ᵥ ((T * U_Q)ᴴ * (T * U_Q)) *ᵥ e_t).re =
        (star (U_Q *ᵥ e_t) ⬝ᵥ (Tᴴ * T) *ᵥ (U_Q *ᵥ e_t)).re := by
      congr 1
      rw [dotProduct_conjTranspose_mul_self, dotProduct_conjTranspose_mul_self, Matrix.mulVec_mulVec]
    have h3 : (star (U_Q *ᵥ e_t) ⬝ᵥ (U_Q *ᵥ e_t)).re = (star e_t ⬝ᵥ e_t).re := by
      congr 1
      rw [← dotProduct_conjTranspose_mul_self, hUQ_orth, Matrix.one_mulVec]
    calc μ t = (star e_t ⬝ᵥ (Rᴴ * R) *ᵥ e_t).re := hμ_eq
      _ ≤ (star e_t ⬝ᵥ ((T * U_Q)ᴴ * (T * U_Q)) *ᵥ e_t).re := h1
      _ = (star (U_Q *ᵥ e_t) ⬝ᵥ (Tᴴ * T) *ᵥ (U_Q *ᵥ e_t)).re := h2
      _ ≤ (star (U_Q *ᵥ e_t) ⬝ᵥ (U_Q *ᵥ e_t)).re := hcontr (U_Q *ᵥ e_t)
      _ = 1 := by rw [h3, he_norm]
  exact ⟨U_K, U_Q, C₁, C₁₂, C₂, μ, hC₁, hC₂, rfl, rfl, hUK_orth, hUQ_orth, hUKQ_orth,
    hμ_pos, hratio.trans hμ_prod, hμ_sum, hμ_le_one⟩

/-- For any `A : D × r` whose columns each have Euclidean norm `≤ 1` (i.e. `(Aᴴ * A) j j ≤ 1`),
`gramDet A ≤ 1` (consequence of AM-GM on eigenvalues of `Aᴴ * A`). -/
lemma gramDet_le_one_of_diag_le_one {D r : ℕ} (A : Matrix (Fin D) (Fin r) ℂ)
    (hdiag : ∀ j : Fin r, ((Aᴴ * A) j j).re ≤ 1) :
    gramDet A ≤ 1 := by
  by_cases hr : r = 0
  · subst hr; unfold gramDet; simp
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self A
  let eigs := hpsd.isHermitian.eigenvalues
  have heig_nn : ∀ j, 0 ≤ eigs j := fun j => hpsd.eigenvalues_nonneg j
  have hdet : gramDet A = ∏ j : Fin r, eigs j := by
    unfold gramDet
    rw [hpsd.isHermitian.det_eq_prod_eigenvalues]
    exact re_prod_ofReal eigs
  have hsum_le : ∑ j : Fin r, eigs j ≤ (r : ℝ) := by
    have htr : ∑ j : Fin r, eigs j = (Aᴴ * A).trace.re := by
      have h := congrArg Complex.re hpsd.isHermitian.trace_eq_sum_eigenvalues
      simpa [eigs] using h.symm
    rw [htr, Matrix.trace, Complex.re_sum]
    calc ∑ j : Fin r, ((Aᴴ * A) j j).re ≤ ∑ _j : Fin r, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => hdiag j
      _ = (r : ℝ) := by simp
  rw [hdet]
  by_cases hex0 : ∃ j : Fin r, eigs j = 0
  · obtain ⟨j, hj⟩ := hex0
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]; exact zero_le_one
  · push Not at hex0
    have heig_pos : ∀ j, 0 < eigs j := fun j => lt_of_le_of_ne (heig_nn j) (Ne.symm (hex0 j))
    have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hlog := am_gm_log_sum Finset.univ hne eigs (fun j _ => heig_pos j) hrpos hsum_le
    have hcard : ((Finset.univ : Finset (Fin r)).card : ℝ) = (r : ℝ) := by simp
    rw [hcard, div_self hrpos.ne', Real.log_one, mul_zero] at hlog
    have hsum_log_le : ∑ j : Fin r, Real.log (eigs j) ≤ 0 := by linarith
    have hprod_pos : 0 < ∏ j : Fin r, eigs j := Finset.prod_pos fun j _ => heig_pos j
    rw [← Real.log_prod (fun j _ => (heig_pos j).ne')] at hsum_log_le
    exact (Real.log_nonpos_iff hprod_pos.le).mp hsum_log_le

/-- **Archimedean Submodularity**:
`gramDet B_I * gramDet [B_I | B_U | B_V] ≤ gramDet [B_I | B_U] * gramDet [B_I | B_V]`. -/
theorem arch_submodular {D r₀ r₁ r₂ : ℕ}
    {B_I : Matrix (Fin D) (Fin r₀) ℂ}
    {B_U : Matrix (Fin D) (Fin r₁) ℂ}
    {B_V : Matrix (Fin D) (Fin r₂) ℂ}
    (hIU : Function.Injective (Matrix.toLin' (concatCols B_I B_U)))
    (hIV : Function.Injective (Matrix.toLin' (concatCols B_I B_V))) :
    gramDet B_I * gramDet (concatCols (concatCols B_I B_U) B_V) ≤
      gramDet (concatCols B_I B_U) * gramDet (concatCols B_I B_V) := by
  obtain ⟨C_I, C_IU, C_U, _, _, hUI_orth, hUU_orth, _, hCI_norm, hCU_norm⟩ :=
    exists_flag_orthonormal hIU
  obtain ⟨_, C_IV, C_V, _, _, _, hUV_orth, _, _, hCV_norm⟩ :=
    exists_flag_orthonormal hIV
  set U_I := B_I * C_I
  set U_U := B_I * C_IU + B_U * C_U
  set U_V := B_I * C_IV + B_V * C_V
  -- Every column of `[U_I | U_U | U_V]` has unit norm `1`, so its `gramDet ≤ 1`!
  have hdiag : ∀ j : Fin (r₀ + r₁ + r₂),
      (((concatCols (concatCols U_I U_U) U_V)ᴴ * concatCols (concatCols U_I U_U) U_V) j j).re ≤ 1 := by
    intro j
    obtain ⟨s, rfl⟩ : ∃ s, finSumFinEquiv s = j := ⟨finSumFinEquiv.symm j, finSumFinEquiv.apply_symm_apply j⟩
    cases s with
    | inl ab =>
      obtain ⟨t, rfl⟩ : ∃ t, finSumFinEquiv t = ab := ⟨finSumFinEquiv.symm ab, finSumFinEquiv.apply_symm_apply ab⟩
      cases t with
      | inl a =>
        have h := congrArg Complex.re (congrFun (congrFun hUI_orth a) a)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, concatCols_apply_inl,
          Matrix.one_apply_eq, Complex.one_re] at h ⊢
        exact h.le
      | inr b =>
        have h := congrArg Complex.re (congrFun (congrFun hUU_orth b) b)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, concatCols_apply_inl,
          concatCols_apply_inr, Matrix.one_apply_eq, Complex.one_re] at h ⊢
        exact h.le
    | inr c =>
      have h := congrArg Complex.re (congrFun (congrFun hUV_orth c) c)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, concatCols_apply_inr,
        Matrix.one_apply_eq, Complex.one_re] at h ⊢
      exact h.le
  have hnorm_le : gramDet (concatCols (concatCols U_I U_U) U_V) ≤ 1 :=
    gramDet_le_one_of_diag_le_one _ hdiag
  let M_left : Matrix (Fin (r₀ + r₁)) (Fin (r₀ + r₁)) ℂ := blockSplitMatrix rfl C_I C_IU C_U
  let M_top : Matrix (Fin (r₀ + r₁)) (Fin r₂) ℂ := fun idx j =>
    match finSumFinEquiv.symm idx with
    | Sum.inl a => C_IV a j
    | Sum.inr _ => 0
  have hfac : concatCols (concatCols U_I U_U) U_V =
      concatCols (concatCols B_I B_U) B_V * blockSplitMatrix rfl M_left M_top C_V := by
    rw [concatCols_mul_block]
    congr 1
    · exact (concatCols_mul_block B_I B_U C_I C_IU C_U).symm
    · have hmul : concatCols B_I B_U * M_top = B_I * C_IV := by
        ext p j
        rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        have hz : ∑ b : Fin r₁, concatCols B_I B_U p (finSumFinEquiv (Sum.inr b)) *
            M_top (finSumFinEquiv (Sum.inr b)) j = 0 :=
          Finset.sum_eq_zero fun b _ => by dsimp only [M_top]; rw [Equiv.symm_apply_apply]; ring
        rw [hz, add_zero]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [concatCols_apply_inl]
        have hMt : M_top (finSumFinEquiv (Sum.inl a)) j = C_IV a j := by
          dsimp only [M_top]; rw [Equiv.symm_apply_apply]
        rw [hMt]
      rw [hmul]
  rw [hfac, gramDet_mul_right, blockSplitMatrix_det, blockSplitMatrix_det,
      norm_mul, norm_mul, mul_pow, mul_pow, hCI_norm, hCU_norm, hCV_norm] at hnorm_le
  have hBI_pos : 0 < gramDet B_I := by
    have hBI_inj : Function.Injective (Matrix.toLin' B_I) := by
      intro x y hxy
      let wx : Fin (r₀ + r₁) → ℂ := fun j => match finSumFinEquiv.symm j with | Sum.inl a => x a | Sum.inr _ => 0
      let wy : Fin (r₀ + r₁) → ℂ := fun j => match finSumFinEquiv.symm j with | Sum.inl a => y a | Sum.inr _ => 0
      have hEq : concatCols B_I B_U *ᵥ wx = concatCols B_I B_U *ᵥ wy := by
        ext p
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
            ← Equiv.sum_comp finSumFinEquiv, ← Equiv.sum_comp finSumFinEquiv,
            Fintype.sum_sum_type, Fintype.sum_sum_type]
        have hz : ∀ (w : Fin (r₀ + r₁) → ℂ), (∀ b, w (finSumFinEquiv (Sum.inr b)) = 0) →
            ∑ b : Fin r₁, concatCols B_I B_U p (finSumFinEquiv (Sum.inr b)) * w (finSumFinEquiv (Sum.inr b)) = 0 :=
          fun w hw => Finset.sum_eq_zero fun b _ => by rw [hw b, mul_zero]
        rw [hz wx (fun b => by simp [wx]), hz wy (fun b => by simp [wy]), add_zero, add_zero]
        have h1 : ∑ a : Fin r₀, concatCols B_I B_U p (finSumFinEquiv (Sum.inl a)) * wx (finSumFinEquiv (Sum.inl a)) = (B_I *ᵥ x) p := by
          rw [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun a _ => by rw [concatCols_apply_inl]; simp [wx]
        have h2 : ∑ a : Fin r₀, concatCols B_I B_U p (finSumFinEquiv (Sum.inl a)) * wy (finSumFinEquiv (Sum.inl a)) = (B_I *ᵥ y) p := by
          rw [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun a _ => by rw [concatCols_apply_inl]; simp [wy]
        rw [h1, h2]; exact congrFun hxy p
      have hwxy := hIU hEq
      ext a
      have := congrFun hwxy (finSumFinEquiv (Sum.inl a))
      simpa [wx, wy] using this
    exact (gramDet_pos_of_injective hBI_inj).2
  have hIU_pos : 0 < gramDet (concatCols B_I B_U) := (gramDet_pos_of_injective hIU).2
  have hIV_pos : 0 < gramDet (concatCols B_I B_V) := (gramDet_pos_of_injective hIV).2
  have hmul := mul_le_mul_of_nonneg_right hnorm_le (mul_pos hIU_pos hIV_pos).le
  have hsimp : gramDet (concatCols (concatCols B_I B_U) B_V) *
      ((gramDet B_I)⁻¹ * (gramDet B_I / gramDet (concatCols B_I B_U)) *
        (gramDet B_I / gramDet (concatCols B_I B_V))) *
      (gramDet (concatCols B_I B_U) * gramDet (concatCols B_I B_V)) =
      gramDet B_I * gramDet (concatCols (concatCols B_I B_U) B_V) := by
    field_simp [hBI_pos.ne', hIU_pos.ne', hIV_pos.ne']
  rw [hsimp, one_mul] at hmul
  exact hmul

/-- **Archimedean Duality Identity** (exact twin of `nonarch_dual_perp`):
`gramDet (G⁻¹ᵀ * M_P) * ‖G.det‖^2 * ‖det [M_B | N]‖^2 = gramDet (G * M_B) * ‖det (M_Pᵀ * N)‖^2`. -/
theorem arch_dual_perp {D r s : ℕ} (hrs : r + s = D)
    {G : Matrix (Fin D) (Fin D) ℂ} (hG : IsUnit G.det)
    {M_B : Matrix (Fin D) (Fin r) ℂ} {M_P N : Matrix (Fin D) (Fin s) ℂ}
    (horth : M_Bᵀ * M_P = 0)
    (hMN : IsUnit ((concatCols M_B N).submatrix id (finCongr hrs).symm).det)
    (hPN : IsUnit (M_Pᵀ * N).det) :
    gramDet (G⁻¹ᵀ * M_P) * ‖G.det‖ ^ 2 * ‖((concatCols M_B N).submatrix id (finCongr hrs).symm).det‖ ^ 2 =
      gramDet (G * M_B) * ‖(M_Pᵀ * N).det‖ ^ 2 := by
  -- Full-column-rank check on `G * M_B` and `G⁻¹ᵀ * M_P`.
  have hGMB_inj : Function.Injective (Matrix.toLin' (G * M_B)) := by
    intro x y hxy
    have h0 : M_B *ᵥ (x - y) = 0 := by
      have h1 : G *ᵥ (M_B *ᵥ (x - y)) = 0 := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_sub, sub_eq_zero]; exact hxy
      have h2 := congrArg (G⁻¹ *ᵥ ·) h1
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hG, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    let w : Fin D → ℂ := fun j => match (blockSplitEquiv hrs).symm j with
      | Sum.inl a => (x - y) a | Sum.inr _ => 0
    have hMN_w : ((concatCols M_B N).submatrix id (finCongr hrs).symm) *ᵥ w = 0 := by
      ext p
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (blockSplitEquiv hrs), Fintype.sum_sum_type]
      have hz2 : ∑ b : Fin s,
          ((concatCols M_B N).submatrix id (finCongr hrs).symm) p (blockSplitEquiv hrs (Sum.inr b)) *
            w (blockSplitEquiv hrs (Sum.inr b)) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [w]
      rw [hz2, add_zero]
      have h1' : ∑ a : Fin r,
          ((concatCols M_B N).submatrix id (finCongr hrs).symm) p (blockSplitEquiv hrs (Sum.inl a)) *
            w (blockSplitEquiv hrs (Sum.inl a)) = (M_B *ᵥ (x - y)) p := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hw' : w (blockSplitEquiv hrs (Sum.inl a)) = (x - y) a := by
          dsimp only [w]; rw [Equiv.symm_apply_apply]
        have hcol' : ((concatCols M_B N).submatrix id (finCongr hrs).symm) p (blockSplitEquiv hrs (Sum.inl a)) = M_B p a := by
          rw [Matrix.submatrix_apply, id_eq]
          have harg : (finCongr hrs).symm (blockSplitEquiv hrs (Sum.inl a)) = finSumFinEquiv (Sum.inl a) := by
            simp only [blockSplitEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
          rw [harg, concatCols_apply_inl]
        rw [hw', hcol']
      rw [h1', h0]
    have hw0 : w = 0 := by
      have h1' := congrArg (((concatCols M_B N).submatrix id (finCongr hrs).symm)⁻¹ *ᵥ ·) hMN_w
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMN, Matrix.one_mulVec, Matrix.mulVec_zero] at h1'
    ext a
    have := congrFun hw0 (blockSplitEquiv hrs (Sum.inl a))
    simp only [w, Equiv.symm_apply_apply, Pi.zero_apply, Pi.sub_apply, sub_eq_zero] at this
    exact this
  have hP'_inj : Function.Injective (Matrix.toLin' (G⁻¹ᵀ * M_P)) := by
    intro x y hxy
    have h0 : M_P *ᵥ (x - y) = 0 := by
      have hGinvT : IsUnit G⁻¹ᵀ.det := by
        rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact isUnit_iff_ne_zero.mpr (inv_ne_zero hG.ne_zero)
      have h1 : G⁻¹ᵀ *ᵥ (M_P *ᵥ (x - y)) = 0 := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_sub, sub_eq_zero]; exact hxy
      have h2 := congrArg (G⁻¹ᵀ⁻¹ *ᵥ ·) h1
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGinvT, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    -- `Nᵀ * M_P = (M_Pᵀ * N)ᵀ` is invertible, so `M_P *ᵥ (x - y) = 0 → x - y = 0`!
    have hNTMP : IsUnit (Nᵀ * M_P).det := by
      have : (Nᵀ * M_P).det = (M_Pᵀ * N).det := by
        rw [← Matrix.det_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      rwa [this]
    have h1 : (Nᵀ * M_P) *ᵥ (x - y) = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have h2 := congrArg ((Nᵀ * M_P)⁻¹ *ᵥ ·) h1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hNTMP, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    exact sub_eq_zero.mp h2
  -- Orthonormalize `B' = G * M_B * C₁` and `W' = G⁻¹ᵀ * M_P * C₂`!
  obtain ⟨C₁, hC₁, hB'_orth, _, hC₁_norm⟩ := exists_orthonormal_basis_cols hGMB_inj
  obtain ⟨C₂, hC₂, hW'_orth, _, hC₂_norm⟩ := exists_orthonormal_basis_cols hP'_inj
  set B' := G * M_B * C₁
  set W' := G⁻¹ᵀ * M_P * C₂
  -- Notice `B'ᵀ * W' = 0`! Hence `B'ᴴ * (W'.map conj) = 0`!
  have hB'W' : B'ᵀ * W' = 0 := by
    calc B'ᵀ * W' = C₁ᵀ * (M_Bᵀ * (Gᵀ * G⁻¹ᵀ) * M_P) * C₂ := by
          simp [B', W', Matrix.transpose_mul, Matrix.mul_assoc]
      _ = C₁ᵀ * (M_Bᵀ * M_P) * C₂ := by
          rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul G hG, Matrix.transpose_one, Matrix.mul_one]
      _ = 0 := by rw [horth, Matrix.mul_zero, Matrix.zero_mul]
  -- Define `L_mat : Matrix (Fin r ⊕ Fin s) (Fin D) ℂ` with rows `B'ᴴ` and `W'ᵀ`!
  -- Check `L_mat * L_matᴴ = 1` (it is UNITARY!), so `‖det L_mat‖ = 1`!
  let L_mat : Matrix (Fin r ⊕ Fin s) (Fin D) ℂ := fun sr p =>
    match sr with
    | Sum.inl a => B'ᴴ a p
    | Sum.inr b => W'ᵀ b p
  have hL_unitary : L_mat * L_matᴴ = 1 := by
    ext sr sc
    rw [Matrix.mul_apply, Matrix.one_apply]
    cases sr with
    | inl a =>
      cases sc with
      | inl a' =>
        have h := congrFun (congrFun hB'_orth a) a'
        rw [Matrix.mul_apply, Matrix.one_apply] at h
        simp only [Sum.inl.injEq]
        rw [← h]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.conjTranspose_apply]
        dsimp only [L_mat]
        rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, star_star]
      | inr b' =>
        have h := congrArg (starRingEnd ℂ) (congrFun (congrFun hB'W' a) b')
        rw [Matrix.mul_apply, Matrix.zero_apply, map_sum, map_zero] at h
        simp only [reduceCtorEq, ↓reduceIte]
        rw [← h]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.conjTranspose_apply]
        dsimp only [L_mat]
        rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.transpose_apply, map_mul, star_def]
    | inr b =>
      cases sc with
      | inl a' =>
        have h := congrFun (congrFun hB'W' a') b
        rw [Matrix.mul_apply, Matrix.zero_apply] at h
        simp only [reduceCtorEq, ↓reduceIte]
        rw [← h]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.conjTranspose_apply]
        dsimp only [L_mat]
        rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.transpose_apply, star_star, mul_comm]
      | inr b' =>
        have h := congrArg (starRingEnd ℂ) (congrFun (congrFun hW'_orth b) b')
        rw [Matrix.mul_apply, Matrix.one_apply] at h
        simp only [Sum.inr.injEq]
        have hrhs : starRingEnd ℂ (if b = b' then (1 : ℂ) else 0) = if b = b' then 1 else 0 := by
          split_ifs <;> simp
        rw [map_sum, hrhs] at h
        rw [← h]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.conjTranspose_apply]
        dsimp only [L_mat]
        rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.transpose_apply,
            map_mul, star_def, Complex.conj_conj, mul_comm]
  let R_mat : Matrix (Fin D) (Fin r ⊕ Fin s) ℂ := fun p sc =>
    match sc with
    | Sum.inl a => B' p a
    | Sum.inr b => (G * N) p b
  have hLR : L_mat * R_mat = Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) (B'ᴴ * (G * N))
      0 (W'ᵀ * (G * N)) := by
    ext sr sc
    cases sr with
    | inl a =>
      cases sc with
      | inl a' =>
        have h := congrFun (congrFun hB'_orth a) a'
        rw [Matrix.fromBlocks_apply₁₁, Matrix.mul_apply]
        rw [Matrix.mul_apply] at h
        exact h
      | inr b' =>
        rw [Matrix.fromBlocks_apply₁₂, Matrix.mul_apply, Matrix.mul_apply]
    | inr b =>
      cases sc with
      | inl a' =>
        have h := congrFun (congrFun hB'W' a') b
        rw [Matrix.mul_apply, Matrix.zero_apply] at h
        rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.mul_apply, ← h]
        refine Finset.sum_congr rfl fun k _ => mul_comm (W' k b) (B' k a')
      | inr b' =>
        rw [Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.mul_apply]
  let eD : Fin r ⊕ Fin s ≃ Fin D := blockSplitEquiv hrs
  let L_D : Matrix (Fin D) (Fin D) ℂ := L_mat.submatrix eD.symm id
  let R_D : Matrix (Fin D) (Fin D) ℂ := R_mat.submatrix id eD.symm
  have hLD_unit : ‖L_D.det‖ ^ 2 = 1 := by
    have hmul : L_D * L_Dᴴ = 1 := by
      ext i j
      obtain ⟨si, rfl⟩ : ∃ si, eD si = i := ⟨eD.symm i, eD.apply_symm_apply i⟩
      obtain ⟨sj, rfl⟩ : ∃ sj, eD sj = j := ⟨eD.symm j, eD.apply_symm_apply j⟩
      have h := congrFun (congrFun hL_unitary si) sj
      simpa [L_D, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eD.injective.eq_iff] using h
    have hdet := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => ‖M.det‖) hmul
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, norm_mul, star_def,
        Complex.norm_conj, norm_one, ← sq] at hdet
    exact hdet
  have hLR_D : L_D * R_D = (L_mat * R_mat).reindex eD eD := by
    ext i j; simp [L_D, R_D, Matrix.mul_apply]
  have hdet_eq : ‖(W'ᵀ * (G * N)).det‖ ^ 2 = ‖R_D.det‖ ^ 2 := by
    have h1 := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => ‖M.det‖ ^ 2) hLR_D
    rw [Matrix.det_mul, norm_mul, mul_pow, hLD_unit, one_mul,
        Matrix.det_reindex_self, hLR, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at h1
    exact h1.symm
  have hRD_eq : R_D = G * ((concatCols M_B N).submatrix id (finCongr hrs).symm) *
      blockSplitMatrix hrs C₁ 0 1 := by
    ext p q
    obtain ⟨sq, rfl⟩ : ∃ sq, eD sq = q := ⟨eD.symm q, eD.apply_symm_apply q⟩
    rw [Matrix.mul_apply, ← Equiv.sum_comp eD, Fintype.sum_sum_type]
    cases sq with
    | inl a =>
      have hz : ∑ b : Fin s, (G * (concatCols M_B N).submatrix id (finCongr hrs).symm) p (eD (Sum.inr b)) *
          blockSplitMatrix hrs C₁ 0 (1 : Matrix (Fin s) (Fin s) ℂ) (eD (Sum.inr b)) (eD (Sum.inl a)) = 0 :=
        Finset.sum_eq_zero fun b _ => by rw [blockSplitMatrix_apply_inr_inl, mul_zero]
      rw [hz, add_zero]
      have hRD_l : R_D p (eD (Sum.inl a)) = (G * M_B * C₁) p a := by
        dsimp only [R_D]; rw [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
      rw [hRD_l, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [blockSplitMatrix_apply_inl_inl]
      congr 1
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcol : ((concatCols M_B N).submatrix id (finCongr hrs).symm) k (eD (Sum.inl a')) = M_B k a' := by
        rw [Matrix.submatrix_apply, id_eq]
        have harg : (finCongr hrs).symm (eD (Sum.inl a')) = finSumFinEquiv (Sum.inl a') := by
          simp only [eD, blockSplitEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
        rw [harg, concatCols_apply_inl]
      rw [hcol]
    | inr b =>
      have hz : ∑ a : Fin r, (G * (concatCols M_B N).submatrix id (finCongr hrs).symm) p (eD (Sum.inl a)) *
          blockSplitMatrix hrs C₁ 0 (1 : Matrix (Fin s) (Fin s) ℂ) (eD (Sum.inl a)) (eD (Sum.inr b)) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [blockSplitMatrix_apply_inl_inr]; simp
      rw [hz, zero_add]
      rw [Finset.sum_eq_single b]
      · rw [blockSplitMatrix_apply_inr_inr, Matrix.one_apply_eq, mul_one]
        have hRD_r : R_D p (eD (Sum.inr b)) = (G * N) p b := by
          dsimp only [R_D]; rw [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
        rw [hRD_r, Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcol : ((concatCols M_B N).submatrix id (finCongr hrs).symm) k (eD (Sum.inr b)) = N k b := by
          rw [Matrix.submatrix_apply, id_eq]
          have harg : (finCongr hrs).symm (eD (Sum.inr b)) = finSumFinEquiv (Sum.inr b) := by
            simp only [eD, blockSplitEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
          rw [harg, concatCols_apply_inr]
        rw [hcol]
      · intro b' _ hne
        rw [blockSplitMatrix_apply_inr_inr, Matrix.one_apply_ne hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ b) h
  -- Compute `W'ᵀ * (G * N) = C₂ᵀ * (M_Pᵀ * N)`!
  have hWGN : W'ᵀ * (G * N) = C₂ᵀ * (M_Pᵀ * N) := by
    calc W'ᵀ * (G * N) = C₂ᵀ * (M_Pᵀ * (G⁻¹ * G) * N) := by
          simp [W', Matrix.transpose_mul, Matrix.mul_assoc]
      _ = C₂ᵀ * (M_Pᵀ * N) := by rw [Matrix.nonsing_inv_mul G hG, Matrix.mul_one]
  rw [hWGN, Matrix.det_mul, Matrix.det_transpose, norm_mul, mul_pow, hC₂_norm,
      hRD_eq, Matrix.det_mul, Matrix.det_mul, blockSplitMatrix_det, Matrix.det_one, mul_one,
      norm_mul, norm_mul, mul_pow, mul_pow, hC₁_norm] at hdet_eq
  have h1_pos : 0 < gramDet (G * M_B) := (gramDet_pos_of_injective hGMB_inj).2
  have h2_pos : 0 < gramDet (G⁻¹ᵀ * M_P) := (gramDet_pos_of_injective hP'_inj).2
  field_simp [h1_pos.ne', h2_pos.ne'] at hdet_eq ⊢
  linarith

/-- **Archimedean Block Lower Bound**:
Given block-upper-triangular `M_i = blockSplitMatrix h (A_i) (C_i) (B_i)` and any `G, H ∈ GL_D(ℂ)`,
there exist `G₁, H₁ ∈ GL_{D₁}(ℂ)` and `G₂, H₂ ∈ GL_{D₂}(ℂ)` with
`‖H₁.det * G₁.det‖ * ‖H₂.det * G₂.det‖ = ‖H.det * G.det‖` and
`frobNormSq (H₁ * A i * G₁) + frobNormSq (H₂ * B i * G₂) ≤ frobNormSq (H * M i * G)`. -/
theorem arch_block_lower_bound {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D) {ι : Type*}
    (A : ι → Matrix (Fin D₁) (Fin D₁) ℂ) (C : ι → Matrix (Fin D₁) (Fin D₂) ℂ)
    (B : ι → Matrix (Fin D₂) (Fin D₂) ℂ)
    {G H : Matrix (Fin D) (Fin D) ℂ} (hG : IsUnit G.det) (hH : IsUnit H.det) :
    ∃ (G₁ H₁ : Matrix (Fin D₁) (Fin D₁) ℂ) (G₂ H₂ : Matrix (Fin D₂) (Fin D₂) ℂ),
      IsUnit G₁.det ∧ IsUnit H₁.det ∧ IsUnit G₂.det ∧ IsUnit H₂.det ∧
      ‖H₁.det * G₁.det‖ * ‖H₂.det * G₂.det‖ = ‖H.det * G.det‖ ∧
      ∀ i, frobNormSq (H₁ * A i * G₁) + frobNormSq (H₂ * B i * G₂) ≤
        frobNormSq (H * blockSplitMatrix h (A i) (C i) (B i) * G) := by
  -- Helper: given `X ∈ GL_D(ℂ)`, construct unitary `U` (`Uᴴ * U = 1`, `U * Uᴴ = 1`) such that
  -- `Uᴴ * X = blockSplitMatrix h X₁ X₁₂ X₂`!
  have hex_unitary : ∀ X : Matrix (Fin D) (Fin D) ℂ, IsUnit X.det →
      ∃ (U : Matrix (Fin D) (Fin D) ℂ)
        (X₁ : Matrix (Fin D₁) (Fin D₁) ℂ) (X₁₂ : Matrix (Fin D₁) (Fin D₂) ℂ)
        (X₂ : Matrix (Fin D₂) (Fin D₂) ℂ),
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ‖U.det‖ = 1 ∧
        Uᴴ * X = blockSplitMatrix h X₁ X₁₂ X₂ := by
    intro X hX
    set e := blockSplitEquiv h
    let X₁_cols : Matrix (Fin D) (Fin D₁) ℂ := fun p a => X p (e (Sum.inl a))
    let X₂_cols : Matrix (Fin D) (Fin D₂) ℂ := fun p b => X p (e (Sum.inr b))
    have hX_inj : Function.Injective (Matrix.toLin' (concatCols X₁_cols X₂_cols)) := by
      have heq : concatCols X₁_cols X₂_cols = X.submatrix id (finCongr h) := by
        ext p j
        obtain ⟨s, rfl⟩ : ∃ s, finSumFinEquiv s = j := ⟨finSumFinEquiv.symm j, finSumFinEquiv.apply_symm_apply j⟩
        cases s with
        | inl a => rw [concatCols_apply_inl]; simp [X₁_cols, e, blockSplitEquiv]
        | inr b => rw [concatCols_apply_inr]; simp [X₂_cols, e, blockSplitEquiv]
      rw [heq]
      intro x y hxy
      have h1 : X *ᵥ (x ∘ (finCongr h).symm) = X *ᵥ (y ∘ (finCongr h).symm) := by
        ext p
        have hp := congrFun hxy p
        change (X.submatrix id (finCongr h) *ᵥ x) p = (X.submatrix id (finCongr h) *ᵥ y) p at hp
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
            ← Equiv.sum_comp (finCongr h), ← Equiv.sum_comp (finCongr h)]
        simpa [Matrix.mulVec, dotProduct] using hp
      have h2 := congrArg (X⁻¹ *ᵥ ·) h1
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul X hX,
          Matrix.one_mulVec, Matrix.one_mulVec] at h2
      ext j
      have := congrFun h2 (finCongr h j)
      simpa using this
    obtain ⟨C₁, C₁₂, C₂, hC₁, hC₂, hU₁_orth, hU₂_orth, hU₁₂_orth, _, _⟩ :=
      exists_flag_orthonormal hX_inj
    let U : Matrix (Fin D) (Fin D) ℂ :=
      (concatCols (X₁_cols * C₁) (X₁_cols * C₁₂ + X₂_cols * C₂)).submatrix id (finCongr h).symm
    have hUU : Uᴴ * U = 1 := by
      ext i j
      obtain ⟨si, rfl⟩ : ∃ si, e si = i := ⟨e.symm i, e.apply_symm_apply i⟩
      obtain ⟨sj, rfl⟩ : ∃ sj, e sj = j := ⟨e.symm j, e.apply_symm_apply j⟩
      rw [Matrix.mul_apply]
      simp only [Matrix.one_apply, e.injective.eq_iff]
      cases si with
      | inl a =>
        cases sj with
        | inl a' =>
          have h1 := congrFun (congrFun hU₁_orth a) a'
          have harg1 : (finCongr h).symm (e (Sum.inl a)) = finSumFinEquiv (Sum.inl a) := by
            simp only [e, blockSplitEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
          have harg2 : (finCongr h).symm (e (Sum.inl a')) = finSumFinEquiv (Sum.inl a') := by
            simp only [e, blockSplitEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
          simp only [U, Matrix.submatrix_apply, id_eq, Matrix.conjTranspose_apply, harg1, harg2,
            concatCols_apply_inl, Sum.inl.injEq]
          rw [Matrix.mul_apply, Matrix.one_apply] at h1
          exact h1
        | inr b' =>
          have h1 := congrFun (congrFun hU₁₂_orth a) b'
          have harg1 : (finCongr h).symm (e (Sum.inl a)) = finSumFinEquiv (Sum.inl a) := by
            simp only [e, blockSplitEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
          have harg2 : (finCongr h).symm (e (Sum.inr b')) = finSumFinEquiv (Sum.inr b') := by
            simp only [e, blockSplitEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
          simp only [U, Matrix.submatrix_apply, id_eq, Matrix.conjTranspose_apply, harg1, harg2,
            concatCols_apply_inl, concatCols_apply_inr, reduceCtorEq, ↓reduceIte]
          rw [Matrix.mul_apply, Matrix.zero_apply] at h1
          exact h1
      | inr b =>
        cases sj with
        | inl a' =>
          have h21 : (X₁_cols * C₁₂ + X₂_cols * C₂)ᴴ * (X₁_cols * C₁) = 0 := by
            have := congrArg Matrix.conjTranspose hU₁₂_orth
            simpa [Matrix.conjTranspose_mul] using this
          have h1 := congrFun (congrFun h21 b) a'
          have harg1 : (finCongr h).symm (e (Sum.inr b)) = finSumFinEquiv (Sum.inr b) := by
            simp only [e, blockSplitEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
          have harg2 : (finCongr h).symm (e (Sum.inl a')) = finSumFinEquiv (Sum.inl a') := by
            simp only [e, blockSplitEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
          simp only [U, Matrix.submatrix_apply, id_eq, Matrix.conjTranspose_apply, harg1, harg2,
            concatCols_apply_inl, concatCols_apply_inr, reduceCtorEq, ↓reduceIte]
          rw [Matrix.mul_apply, Matrix.zero_apply] at h1
          exact h1
        | inr b' =>
          have h1 := congrFun (congrFun hU₂_orth b) b'
          have harg1 : (finCongr h).symm (e (Sum.inr b)) = finSumFinEquiv (Sum.inr b) := by
            simp only [e, blockSplitEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
          have harg2 : (finCongr h).symm (e (Sum.inr b')) = finSumFinEquiv (Sum.inr b') := by
            simp only [e, blockSplitEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
          simp only [U, Matrix.submatrix_apply, id_eq, Matrix.conjTranspose_apply, harg1, harg2,
            concatCols_apply_inr, Sum.inr.injEq]
          rw [Matrix.mul_apply, Matrix.one_apply] at h1
          exact h1
    have hU_det_norm : ‖U.det‖ = 1 := by
      have h1 := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => ‖M.det‖) hUU
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, norm_mul, star_def,
          Complex.norm_conj, norm_one, ← sq] at h1
      nlinarith [norm_nonneg U.det]
    have hU_unit : IsUnit U.det := isUnit_iff_ne_zero.mpr fun h0 => by
      rw [h0, norm_zero] at hU_det_norm; norm_num at hU_det_norm
    have hUU_right : U * Uᴴ = 1 := by
      calc U * Uᴴ = U * (Uᴴ * (U * U⁻¹)) := by rw [Matrix.mul_nonsing_inv U hU_unit, Matrix.mul_one]
        _ = U * ((Uᴴ * U) * U⁻¹) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hUU, Matrix.one_mul, Matrix.mul_nonsing_inv U hU_unit]
    have hLL : ∀ (b : Fin D₂) (a : Fin D₁), (Uᴴ * X) (e (Sum.inr b)) (e (Sum.inl a)) = 0 := by
      intro b a
      have h21 : (X₁_cols * C₁₂ + X₂_cols * C₂)ᴴ * (X₁_cols * C₁) = 0 := by
        have := congrArg Matrix.conjTranspose hU₁₂_orth
        simpa [Matrix.conjTranspose_mul] using this
      have h21' : (X₁_cols * C₁₂ + X₂_cols * C₂)ᴴ * X₁_cols = 0 := by
        calc (X₁_cols * C₁₂ + X₂_cols * C₂)ᴴ * X₁_cols
            = ((X₁_cols * C₁₂ + X₂_cols * C₂)ᴴ * (X₁_cols * C₁)) * C₁⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv C₁ hC₁, Matrix.mul_one]
          _ = 0 := by rw [h21, Matrix.zero_mul]
      have h1 := congrFun (congrFun h21' b) a
      have harg : (finCongr h).symm (e (Sum.inr b)) = finSumFinEquiv (Sum.inr b) := by
        simp only [e, blockSplitEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [Matrix.mul_apply, Matrix.zero_apply] at h1
      rw [Matrix.mul_apply, ← h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      have hUk : U k (e (Sum.inr b)) = (X₁_cols * C₁₂ + X₂_cols * C₂) k b := by
        dsimp only [U]; rw [Matrix.submatrix_apply, id_eq, harg, concatCols_apply_inr]
      rw [hUk]
    let X₁ : Matrix (Fin D₁) (Fin D₁) ℂ := fun r c => (Uᴴ * X) (e (Sum.inl r)) (e (Sum.inl c))
    let X₁₂ : Matrix (Fin D₁) (Fin D₂) ℂ := fun r c => (Uᴴ * X) (e (Sum.inl r)) (e (Sum.inr c))
    let X₂ : Matrix (Fin D₂) (Fin D₂) ℂ := fun r c => (Uᴴ * X) (e (Sum.inr r)) (e (Sum.inr c))
    refine ⟨U, X₁, X₁₂, X₂, hUU, hUU_right, hU_det_norm, ?_⟩
    ext r c
    obtain ⟨sr, rfl⟩ : ∃ sr, e sr = r := ⟨e.symm r, e.apply_symm_apply r⟩
    obtain ⟨sc, rfl⟩ : ∃ sc, e sc = c := ⟨e.symm c, e.apply_symm_apply c⟩
    cases sr with
    | inl r₁ =>
      cases sc with
      | inl c₁ => rw [blockSplitMatrix_apply_inl_inl]
      | inr c₂ => rw [blockSplitMatrix_apply_inl_inr]
    | inr r₂ =>
      cases sc with
      | inl c₁ => rw [blockSplitMatrix_apply_inr_inl]; exact hLL r₂ c₁
      | inr c₂ => rw [blockSplitMatrix_apply_inr_inr]
  obtain ⟨U_H, H₁, H₁₂, H₂, hUH_l, hUH_r, hUH_det, hUH_block⟩ := hex_unitary H hH
  have hGinv : IsUnit G⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hG.ne_zero)
  obtain ⟨U_G, K₁, K₁₂, K₂, hUG_l, hUG_r, hUG_det, hUG_block⟩ := hex_unitary G⁻¹ hGinv
  have hH_det : IsUnit H₁.det ∧ IsUnit H₂.det := by
    have hu : IsUnit (H₁.det * H₂.det) := by
      rw [← blockSplitMatrix_det h H₁ H₁₂ H₂, ← hUH_block, Matrix.det_mul, Matrix.det_conjTranspose]
      have hUH_u : IsUnit (star U_H.det) := isUnit_iff_ne_zero.mpr (by
        intro h0; have : ‖U_H.det‖ = 0 := by
          have : U_H.det = 0 := star_eq_zero.mp h0; rw [this, norm_zero]
        linarith)
      exact hUH_u.mul hH
    exact ⟨isUnit_of_mul_isUnit_left hu, isUnit_of_mul_isUnit_right hu⟩
  have hK_det : IsUnit K₁.det ∧ IsUnit K₂.det := by
    have hu : IsUnit (K₁.det * K₂.det) := by
      rw [← blockSplitMatrix_det h K₁ K₁₂ K₂, ← hUG_block, Matrix.det_mul, Matrix.det_conjTranspose]
      have hUG_u : IsUnit (star U_G.det) := isUnit_iff_ne_zero.mpr (by
        intro h0; have : ‖U_G.det‖ = 0 := by
          have : U_G.det = 0 := star_eq_zero.mp h0; rw [this, norm_zero]
        linarith)
      exact hUG_u.mul hGinv
    exact ⟨isUnit_of_mul_isUnit_left hu, isUnit_of_mul_isUnit_right hu⟩
  let G₁ := K₁⁻¹
  let G₂ := K₂⁻¹
  let G₁₂ := -(K₁⁻¹ * K₁₂ * K₂⁻¹)
  have hG₁ : IsUnit G₁.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hK_det.1.ne_zero)
  have hG₂ : IsUnit G₂.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hK_det.2.ne_zero)
  have hGUG_block : G * U_G = blockSplitMatrix h G₁ G₁₂ G₂ := by
    have hmul : blockSplitMatrix h K₁ K₁₂ K₂ * blockSplitMatrix h G₁ G₁₂ G₂ = 1 := by
      rw [blockSplitMatrix_mul]
      have h1' : K₁ * G₁ = 1 := Matrix.mul_nonsing_inv K₁ hK_det.1
      have h2' : K₂ * G₂ = 1 := Matrix.mul_nonsing_inv K₂ hK_det.2
      have h12' : K₁ * G₁₂ + K₁₂ * G₂ = 0 := by
        simp only [G₁₂, G₂, Matrix.mul_neg, ← Matrix.mul_assoc]
        rw [show K₁ * K₁⁻¹ = 1 from h1', Matrix.one_mul, neg_add_cancel]
      rw [h1', h12', h2']
      ext r c
      obtain ⟨sr, rfl⟩ : ∃ sr, blockSplitEquiv h sr = r := ⟨(blockSplitEquiv h).symm r, (blockSplitEquiv h).apply_symm_apply r⟩
      obtain ⟨sc, rfl⟩ : ∃ sc, blockSplitEquiv h sc = c := ⟨(blockSplitEquiv h).symm c, (blockSplitEquiv h).apply_symm_apply c⟩
      cases sr with
      | inl r₁ =>
        cases sc with
        | inl c₁ => rw [blockSplitMatrix_apply_inl_inl]; simp [Matrix.one_apply]
        | inr c₂ => rw [blockSplitMatrix_apply_inl_inr]; simp
      | inr r₂ =>
        cases sc with
        | inl c₁ => rw [blockSplitMatrix_apply_inr_inl]; simp
        | inr c₂ => rw [blockSplitMatrix_apply_inr_inr]; simp [Matrix.one_apply]
    have hinv2 : (G * U_G) * (U_Gᴴ * G⁻¹) = 1 := by
      calc (G * U_G) * (U_Gᴴ * G⁻¹) = G * (U_G * U_Gᴴ) * G⁻¹ := by simp [Matrix.mul_assoc]
        _ = G * G⁻¹ := by rw [hUG_r, Matrix.mul_one]
        _ = 1 := Matrix.mul_nonsing_inv G hG
    calc G * U_G = (G * U_G) * 1 := (Matrix.mul_one _).symm
      _ = (G * U_G) * (blockSplitMatrix h K₁ K₁₂ K₂ * blockSplitMatrix h G₁ G₁₂ G₂) := by rw [hmul]
      _ = ((G * U_G) * (U_Gᴴ * G⁻¹)) * blockSplitMatrix h G₁ G₁₂ G₂ := by
          rw [← hUG_block, ← Matrix.mul_assoc]
      _ = blockSplitMatrix h G₁ G₁₂ G₂ := by rw [hinv2, Matrix.one_mul]
  have hdet_eq : ‖H₁.det * G₁.det‖ * ‖H₂.det * G₂.det‖ = ‖H.det * G.det‖ := by
    have hH' : ‖H₁.det‖ * ‖H₂.det‖ = ‖H.det‖ := by
      have h1 := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => ‖M.det‖) hUH_block
      rw [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, star_def, Complex.norm_conj,
          hUH_det, one_mul, blockSplitMatrix_det, norm_mul] at h1
      exact h1.symm
    have hG' : ‖G₁.det‖ * ‖G₂.det‖ = ‖G.det‖ := by
      have h1 := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ => ‖M.det‖) hGUG_block
      rw [Matrix.det_mul, norm_mul, hUG_det, mul_one, blockSplitMatrix_det, norm_mul] at h1
      exact h1.symm
    simp only [norm_mul]
    calc ‖H₁.det‖ * ‖G₁.det‖ * (‖H₂.det‖ * ‖G₂.det‖)
        = (‖H₁.det‖ * ‖H₂.det‖) * (‖G₁.det‖ * ‖G₂.det‖) := by ring
      _ = ‖H.det‖ * ‖G.det‖ := by rw [hH', hG']
  refine ⟨G₁, H₁, G₂, H₂, hG₁, hH_det.1, hG₂, hH_det.2, hdet_eq, fun i => ?_⟩
  have hblk : U_Hᴴ * (H * blockSplitMatrix h (A i) (C i) (B i) * G) * U_G =
      blockSplitMatrix h (H₁ * A i * G₁)
        (H₁ * A i * G₁₂ + (H₁ * C i + H₁₂ * B i) * G₂) (H₂ * B i * G₂) := by
    calc U_Hᴴ * (H * blockSplitMatrix h (A i) (C i) (B i) * G) * U_G
        = (U_Hᴴ * H) * blockSplitMatrix h (A i) (C i) (B i) * (G * U_G) := by simp [Matrix.mul_assoc]
      _ = blockSplitMatrix h H₁ H₁₂ H₂ * blockSplitMatrix h (A i) (C i) (B i) *
            blockSplitMatrix h G₁ G₁₂ G₂ := by rw [hUH_block, hGUG_block]
      _ = blockSplitMatrix h (H₁ * A i * G₁)
            (H₁ * A i * G₁₂ + (H₁ * C i + H₁₂ * B i) * G₂) (H₂ * B i * G₂) := by
            simp [blockSplitMatrix_mul]
  have hfrob_eq : frobNormSq (H * blockSplitMatrix h (A i) (C i) (B i) * G) =
      frobNormSq (blockSplitMatrix h (H₁ * A i * G₁)
        (H₁ * A i * G₁₂ + (H₁ * C i + H₁₂ * B i) * G₂) (H₂ * B i * G₂)) := by
    have hUH_hh : U_Hᴴᴴ * U_Hᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hUH_r
    rw [← hblk, frobNormSq_unitary_mul_right hUG_r, frobNormSq_unitary_mul_left hUH_hh]
  rw [hfrob_eq]
  -- Expand `frobNormSq (blockSplitMatrix h P Q R) = frobNormSq P + frobNormSq Q + frobNormSq R ≥ frobNormSq P + frobNormSq R`!
  set e := blockSplitEquiv h
  unfold frobNormSq
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  have hsum1 : ∑ r₁ : Fin D₁, ∑ c : Fin D, ‖blockSplitMatrix h (H₁ * A i * G₁)
      (H₁ * A i * G₁₂ + (H₁ * C i + H₁₂ * B i) * G₂) (H₂ * B i * G₂) (e (Sum.inl r₁)) c‖ ^ 2 ≥
      ∑ r₁ : Fin D₁, ∑ c₁ : Fin D₁, ‖(H₁ * A i * G₁) r₁ c₁‖ ^ 2 := by
    refine Finset.sum_le_sum fun r₁ _ => ?_
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hnn : 0 ≤ ∑ c₂ : Fin D₂, ‖blockSplitMatrix h (H₁ * A i * G₁)
        (H₁ * A i * G₁₂ + (H₁ * C i + H₁₂ * B i) * G₂) (H₂ * B i * G₂) (e (Sum.inl r₁)) (e (Sum.inr c₂))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have heq1 : ∑ c₁ : Fin D₁, ‖blockSplitMatrix h (H₁ * A i * G₁)
        (H₁ * A i * G₁₂ + (H₁ * C i + H₁₂ * B i) * G₂) (H₂ * B i * G₂) (e (Sum.inl r₁)) (e (Sum.inl c₁))‖ ^ 2 =
        ∑ c₁ : Fin D₁, ‖(H₁ * A i * G₁) r₁ c₁‖ ^ 2 :=
      Finset.sum_congr rfl fun c₁ _ => by rw [blockSplitMatrix_apply_inl_inl]
    linarith
  have hsum2 : ∑ r₂ : Fin D₂, ∑ c : Fin D, ‖blockSplitMatrix h (H₁ * A i * G₁)
      (H₁ * A i * G₁₂ + (H₁ * C i + H₁₂ * B i) * G₂) (H₂ * B i * G₂) (e (Sum.inr r₂)) c‖ ^ 2 ≥
      ∑ r₂ : Fin D₂, ∑ c₂ : Fin D₂, ‖(H₂ * B i * G₂) r₂ c₂‖ ^ 2 := by
    refine Finset.sum_le_sum fun r₂ _ => ?_
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have hnn : 0 ≤ ∑ c₁ : Fin D₁, ‖blockSplitMatrix h (H₁ * A i * G₁)
        (H₁ * A i * G₁₂ + (H₁ * C i + H₁₂ * B i) * G₂) (H₂ * B i * G₂) (e (Sum.inr r₂)) (e (Sum.inl c₁))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have heq2 : ∑ c₂ : Fin D₂, ‖blockSplitMatrix h (H₁ * A i * G₁)
        (H₁ * A i * G₁₂ + (H₁ * C i + H₁₂ * B i) * G₂) (H₂ * B i * G₂) (e (Sum.inr r₂)) (e (Sum.inr c₂))‖ ^ 2 =
        ∑ c₂ : Fin D₂, ‖(H₂ * B i * G₂) r₂ c₂‖ ^ 2 :=
      Finset.sum_congr rfl fun c₂ _ => by rw [blockSplitMatrix_apply_inr_inr]
    linarith
  linarith

/-- **Archimedean Vertical Stack Equalization**:
If `M : ι → Matrix (Fin D) (Fin D) ℂ` has trivial joint kernel (`∀ x ≠ 0, ∃ i, M i *ᵥ x ≠ 0`),
then for any `H ∈ GL_D(ℂ)`, setting `G = (∑ (H M_i)ᴴ (H M_i))^{-1/2}` makes
`∑ (H M_i G)ᴴ (H M_i G) = 1` AND achieves the exact minimum of
`(1/D) ∑ frobNormSq (H M_i G') / ‖G'.det‖^{2/D}` over all `G' ∈ GL_D(ℂ)`! -/
theorem arch_equalize_stack {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) ℂ)
    (hker : ∀ x : Fin D → ℂ, (∀ i, M i *ᵥ x = 0) → x = 0)
    {H : Matrix (Fin D) (Fin D) ℂ} (hH : IsUnit H.det) :
    ∃ G : Matrix (Fin D) (Fin D) ℂ, IsUnit G.det ∧
      (∑ i : ι, (H * M i * G)ᴴ * (H * M i * G) = 1) ∧
      (∀ G' : Matrix (Fin D) (Fin D) ℂ, IsUnit G'.det →
        (D : ℝ) * (‖G.det‖ ^ 2) ^ (- (1 : ℝ) / D) ≤
          (∑ i : ι, frobNormSq (H * M i * G')) * (‖G'.det‖ ^ 2) ^ (- (1 : ℝ) / D)) := by
  let S : Matrix (Fin D) (Fin D) ℂ := ∑ i : ι, (H * M i)ᴴ * (H * M i)
  have hS_pd : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · -- Hermitian sum of Hermitian matrices
      change (∑ i : ι, (H * M i)ᴴ * (H * M i))ᴴ = _
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => Matrix.isHermitian_conjTranspose_mul_self (H * M i)
    · have hex : ∃ i, (H * M i) *ᵥ x ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hx
        apply hker
        intro i
        have h1 : H *ᵥ (M i *ᵥ x) = 0 := by rw [Matrix.mulVec_mulVec]; exact hall i
        have h2 := congrArg (H⁻¹ *ᵥ ·) h1
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hH, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
      have hsum : star x ⬝ᵥ S *ᵥ x = ∑ i : ι, star ((H * M i) *ᵥ x) ⬝ᵥ ((H * M i) *ᵥ x) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun i _ => dotProduct_conjTranspose_mul_self (H * M i) x
      rw [hsum]
      simp_rw [dotProduct_star_self_eq_sum_sq, ← Complex.ofReal_sum]
      apply Complex.zero_lt_real.mpr
      obtain ⟨i₀, hi₀⟩ := hex
      obtain ⟨r₀, hr₀⟩ : ∃ r₀, ((H * M i₀) *ᵥ x) r₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hi₀ (funext hall)
      exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun _ _ => sq_nonneg _)
          ⟨r₀, Finset.mem_univ r₀, sq_pos_of_pos (norm_pos_iff.mpr hr₀)⟩⟩
  obtain ⟨G, hG_unit, _, hGSG, _, hdet_prod⟩ := exists_inv_sqrt_of_posDef hS_pd
  have hstack : ∑ i : ι, (H * M i * G)ᴴ * (H * M i * G) = 1 := by
    have h1 : ∑ i : ι, (H * M i * G)ᴴ * (H * M i * G) = Gᴴ * S * G := by
      simp only [S, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, hGSG]
  refine ⟨G, hG_unit, hstack, fun G' hG' => ?_⟩
  let A : Matrix (Fin D) (Fin D) ℂ := G'ᴴ * S * G'
  have hA_pd : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · change (G'ᴴ * S * G')ᴴ = G'ᴴ * S * G'
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hS_pd.isHermitian.eq, Matrix.mul_assoc]
    · have hG'x : G' *ᵥ x ≠ 0 := fun h0 => hx (by
        have := congrArg (G'⁻¹ *ᵥ ·) h0
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G' hG', Matrix.one_mulVec, Matrix.mulVec_zero] at this)
      have hdot : star x ⬝ᵥ A *ᵥ x = star (G' *ᵥ x) ⬝ᵥ S *ᵥ (G' *ᵥ x) := by
        dsimp only [A]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_conjTranspose, star_star, ← Matrix.mulVec_mulVec]
      rw [hdot]
      exact hS_pd.dotProduct_mulVec_pos hG'x
  let eigs := hA_pd.isHermitian.eigenvalues
  have heig_pos : ∀ j, 0 < eigs j := fun j => hA_pd.eigenvalues_pos j
  have htr : ∑ j : Fin D, eigs j = ∑ i : ι, frobNormSq (H * M i * G') := by
    have h1 := congrArg Complex.re hA_pd.isHermitian.trace_eq_sum_eigenvalues
    have h2 : A = ∑ i : ι, (H * M i * G')ᴴ * (H * M i * G') := by
      simp only [A, S, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hAtr : A.trace.re = ∑ i : ι, ((H * M i * G')ᴴ * (H * M i * G')).trace.re := by
      rw [h2, Matrix.trace_sum, Complex.re_sum]
    rw [hAtr] at h1
    have h1' : ∑ j : Fin D, eigs j = ∑ i : ι, ((H * M i * G')ᴴ * (H * M i * G')).trace.re := by
      simpa [eigs, Complex.re_sum] using h1.symm
    rw [h1']
    exact Finset.sum_congr rfl fun i _ => (frobNormSq_eq_trace_re _).symm
  have hdetA : ∏ j : Fin D, eigs j = ‖G'.det‖ ^ 2 / ‖G.det‖ ^ 2 := by
    have h1 : A.det.re = ∏ j : Fin D, eigs j := by
      rw [hA_pd.isHermitian.det_eq_prod_eigenvalues]
      exact re_prod_ofReal eigs
    have h2 : A.det.re = ‖G'.det‖ ^ 2 * S.det.re := by
      have hS_im : S.det.im = 0 := by
        rw [hS_pd.isHermitian.det_eq_prod_eigenvalues]
        exact im_prod_ofReal hS_pd.isHermitian.eigenvalues
      rw [show A.det = S.det * (starRingEnd ℂ G'.det * G'.det) from by
            simp only [A, Matrix.det_mul, Matrix.det_conjTranspose, star_def]; ring,
          Complex.conj_mul', ← Complex.ofReal_pow]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hS_im, mul_zero, sub_zero]
      ring
    have hS_eq : S.det.re = (‖G.det‖ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right hdet_prod
    rw [← h1, h2, hS_eq, div_eq_mul_inv]
  have hne : (Finset.univ : Finset (Fin D)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG_pos : 0 < ‖G.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG_unit.ne_zero)
  have hG'_pos : 0 < ‖G'.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG'.ne_zero)
  have hsum_pos : 0 < ∑ i : ι, frobNormSq (H * M i * G') := by
    rw [← htr]; exact Finset.sum_pos (fun j _ => heig_pos j) hne
  have hlog_raw := am_gm_log_sum Finset.univ hne eigs (fun j _ => heig_pos j) hsum_pos (le_of_eq htr)
  have hcard : ((Finset.univ : Finset (Fin D)).card : ℝ) = (D : ℝ) := by simp
  rw [hcard, ← Real.log_prod (fun j _ => (heig_pos j).ne'), hdetA] at hlog_raw
  have hlog : Real.log (‖G'.det‖ ^ 2 / ‖G.det‖ ^ 2) ≤
      (D : ℝ) * Real.log ((∑ i : ι, frobNormSq (H * M i * G')) / (D : ℝ)) := by
    have hinv : Real.log ((D : ℝ) / ∑ i : ι, frobNormSq (H * M i * G')) =
        -Real.log ((∑ i : ι, frobNormSq (H * M i * G')) / (D : ℝ)) := by
      rw [Real.log_div hDpos.ne' hsum_pos.ne', Real.log_div hsum_pos.ne' hDpos.ne']; ring
    rw [hinv] at hlog_raw
    linarith
  -- Convert `log (‖G'.det‖^2 / ‖G.det‖^2) ≤ D * log ((∑ frob) / D)` to `D * (‖G.det‖^2)^(-1/D) ≤ (∑ frob) * (‖G'.det‖^2)^(-1/D)`!
  have hlog2 : (1 / (D : ℝ)) * Real.log (‖G'.det‖ ^ 2 / ‖G.det‖ ^ 2) ≤
      Real.log ((∑ i : ι, frobNormSq (H * M i * G')) / (D : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hDpos.le)
    rw [one_div]
    rwa [← mul_assoc, inv_mul_cancel₀ hDpos.ne', one_mul] at h1
  have hexp := Real.exp_le_exp.mpr hlog2
  rw [Real.exp_log (div_pos hsum_pos hDpos)] at hexp
  have hrpow : Real.exp ((1 / (D : ℝ)) * Real.log (‖G'.det‖ ^ 2 / ‖G.det‖ ^ 2)) =
      (‖G'.det‖ ^ 2) ^ ((1 : ℝ) / D) * (‖G.det‖ ^ 2) ^ (-(1 : ℝ) / D) := by
    rw [Real.log_div hG'_pos.ne' hG_pos.ne', mul_sub, Real.exp_sub, Real.rpow_def_of_pos hG'_pos,
        Real.rpow_def_of_pos hG_pos, mul_comm (Real.log (‖G'.det‖ ^ 2)),
        mul_comm (Real.log (‖G.det‖ ^ 2)), neg_div, neg_mul, Real.exp_neg, div_eq_mul_inv]
  rw [hrpow] at hexp
  have hmul1 := mul_le_mul_of_nonneg_left hexp hDpos.le
  rw [mul_div_cancel₀ _ hDpos.ne'] at hmul1
  have hmul2 := mul_le_mul_of_nonneg_right hmul1 (Real.rpow_nonneg hG'_pos.le (-(1 : ℝ) / D))
  have hcancel : (‖G'.det‖ ^ 2) ^ ((1 : ℝ) / D) * (‖G'.det‖ ^ 2) ^ (-(1 : ℝ) / D) = 1 := by
    rw [← Real.rpow_add hG'_pos, neg_div, add_neg_cancel, Real.rpow_zero]
  have hrearr : (D : ℝ) * ((‖G'.det‖ ^ 2) ^ ((1 : ℝ) / D) * (‖G.det‖ ^ 2) ^ (-(1 : ℝ) / D)) *
      (‖G'.det‖ ^ 2) ^ (-(1 : ℝ) / D) = (D : ℝ) * (‖G.det‖ ^ 2) ^ (-(1 : ℝ) / D) := by
    calc (D : ℝ) * ((‖G'.det‖ ^ 2) ^ ((1 : ℝ) / D) * (‖G.det‖ ^ 2) ^ (-(1 : ℝ) / D)) *
            (‖G'.det‖ ^ 2) ^ (-(1 : ℝ) / D)
        = (D : ℝ) * (‖G.det‖ ^ 2) ^ (-(1 : ℝ) / D) *
            ((‖G'.det‖ ^ 2) ^ ((1 : ℝ) / D) * (‖G'.det‖ ^ 2) ^ (-(1 : ℝ) / D)) := by ring
      _ = (D : ℝ) * (‖G.det‖ ^ 2) ^ (-(1 : ℝ) / D) := by rw [hcancel, mul_one]
  rwa [hrearr] at hmul2

/-- Elementary scalar inequality behind one-step Sinkhorn balancing:
if `a : Fin D → ℝ` are positive with `∑ a = D` and `∏ a ≥ (1 + δ)^{-D}`, and
`D * log(1 + δ) ≤ ε - log(1 + ε)` (`ε > 0`), then every `a j ≤ 1 + ε`! -/
lemma sinkhorn_eigenvalue_bound {D : ℕ} {a : Fin D → ℝ} {δ ε : ℝ}
    (ha_pos : ∀ j, 0 < a j) (hsum : ∑ j : Fin D, a j = (D : ℝ))
    (hδ : 0 < 1 + δ) (hε : 0 < ε)
    (hprod : ((1 + δ) ^ D)⁻¹ ≤ ∏ j : Fin D, a j)
    (hδε : (D : ℝ) * Real.log (1 + δ) ≤ ε - Real.log (1 + ε)) :
    ∀ j : Fin D, a j ≤ 1 + ε := by
  intro j₀
  have hterm_nn : ∀ j : Fin D, 0 ≤ a j - 1 - Real.log (a j) := fun j => by
    have h := Real.log_le_sub_one_of_pos (ha_pos j)
    linarith
  have hsum_ent : ∑ j : Fin D, (a j - 1 - Real.log (a j)) ≤ (D : ℝ) * Real.log (1 + δ) := by
    have h1 : ∑ j : Fin D, (a j - 1 - Real.log (a j)) =
        (∑ j : Fin D, a j) - (D : ℝ) - ∑ j : Fin D, Real.log (a j) := by
      simp [Finset.sum_sub_distrib]
    rw [h1, hsum, sub_self, zero_sub, ← Real.log_prod (fun j _ => (ha_pos j).ne')]
    have hlog_le := Real.log_le_log (inv_pos.mpr (pow_pos hδ D)) hprod
    rw [Real.log_inv, Real.log_pow] at hlog_le
    linarith
  have hj₀_ent : a j₀ - 1 - Real.log (a j₀) ≤ ε - Real.log (1 + ε) := by
    have hle : a j₀ - 1 - Real.log (a j₀) ≤ ∑ j : Fin D, (a j - 1 - Real.log (a j)) :=
      Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ j₀)
    exact hle.trans (hsum_ent.trans hδε)
  -- If `a j₀ > 1 + ε`, then `a j₀ - 1 - log(a j₀) > ε - log(1 + ε)` because
  -- `log(a j₀ / (1 + ε)) ≤ a j₀ / (1 + ε) - 1 < a j₀ - (1 + ε)`!
  by_contra hgt
  push Not at hgt
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hratio_gt : 1 < a j₀ / (1 + ε) := (one_lt_div h1ε_pos).mpr hgt
  have hlog_step : Real.log (a j₀ / (1 + ε)) ≤ a j₀ / (1 + ε) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (ha_pos j₀) h1ε_pos)
  rw [Real.log_div (ha_pos j₀).ne' h1ε_pos.ne'] at hlog_step
  have hstrict : a j₀ / (1 + ε) - 1 < a j₀ - (1 + ε) := by
    have hdiff : (a j₀ - (1 + ε)) - (a j₀ / (1 + ε) - 1) = (a j₀ - (1 + ε)) * (ε / (1 + ε)) := by
      field_simp [h1ε_pos.ne']; ring
    have hpos : 0 < (a j₀ - (1 + ε)) * (ε / (1 + ε)) :=
      mul_pos (by linarith) (div_pos hε h1ε_pos)
    linarith
  linarith

/-- **One-Step Sinkhorn Balancing** (no compactness or topology!):
If `M : ι → Matrix (Fin D) (Fin D) ℂ` has trivial joint kernel AND trivial dual joint kernel
(both hold for any full tuple!) and positive archimedean infimum `q > 0`, then for any `ε > 0`,
there exist `H, G ∈ GL_D(ℂ)` such that `B_i = H * M i * G` satisfy BOTH:
1. Vertical stack contraction: `∀ v, (star v ⬝ᵥ (∑ i, (B i)ᴴ * B i) *ᵥ v).re ≤ (star v ⬝ᵥ v).re`,
2. Horizontal stack contraction: `∀ v, (star v ⬝ᵥ (∑ i, B i * (B i)ᴴ) *ᵥ v).re ≤ (star v ⬝ᵥ v).re`,
3. Near-optimal determinant ratio: `‖H.det * G.det‖ ^ (- (1 : ℝ) / D) ≤ (1 + ε) * q`! -/
theorem arch_sinkhorn_balance {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) ℂ)
    (hker : ∀ x : Fin D → ℂ, (∀ i, M i *ᵥ x = 0) → x = 0)
    (hkerT : ∀ x : Fin D → ℂ, (∀ i, (M i)ᴴ *ᵥ x = 0) → x = 0)
    {q : ℝ} (hq_pos : 0 < q)
    (hq_lb : ∀ H G : Matrix (Fin D) (Fin D) ℂ, IsUnit H.det → IsUnit G.det →
      q ^ 2 ≤ ((∑ i : ι, frobNormSq (H * M i * G)) / (D : ℝ)) * (‖H.det * G.det‖ ^ 2) ^ (-(1 : ℝ) / D))
    (hq_near : ∀ δ : ℝ, 0 < δ → ∃ H G : Matrix (Fin D) (Fin D) ℂ, IsUnit H.det ∧ IsUnit G.det ∧
      ((∑ i : ι, frobNormSq (H * M i * G)) / (D : ℝ)) * (‖H.det * G.det‖ ^ 2) ^ (-(1 : ℝ) / D) <
        (1 + δ) * q ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H G : Matrix (Fin D) (Fin D) ℂ, IsUnit H.det ∧ IsUnit G.det ∧
      (∀ v : Fin D → ℂ, (star v ⬝ᵥ (∑ i : ι, (H * M i * G)ᴴ * (H * M i * G)) *ᵥ v).re ≤ (star v ⬝ᵥ v).re) ∧
      (∀ v : Fin D → ℂ, (star v ⬝ᵥ (∑ i : ι, (H * M i * G) * (H * M i * G)ᴴ) *ᵥ v).re ≤ (star v ⬝ᵥ v).re) ∧
      (‖H.det * G.det‖) ^ (-(1 : ℝ) / D) ≤ (1 + ε) * q := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1ε_pos : 0 < 1 + ε := by linarith
  -- Choose `δ > 0` so that `1 + δ ≤ 1 + ε` AND `D * log (1 + δ) ≤ ε - log (1 + ε)`!
  have hη_pos : 0 < ε - Real.log (1 + ε) := by
    have hlt := Real.log_lt_sub_one_of_pos h1ε_pos (by linarith)
    linarith
  let t : ℝ := min (Real.log (1 + ε)) ((ε - Real.log (1 + ε)) / (D : ℝ))
  have ht_pos : 0 < t := lt_min (Real.log_pos (by linarith)) (div_pos hη_pos hDpos)
  let δ : ℝ := Real.exp t - 1
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith [Real.one_lt_exp_iff.mpr ht_pos]
  have h1δ_eq : 1 + δ = Real.exp t := by dsimp [δ]; ring
  have h1δ_pos : 0 < 1 + δ := by rw [h1δ_eq]; exact Real.exp_pos t
  have h1δ_le : 1 + δ ≤ 1 + ε := by
    rw [h1δ_eq, ← Real.exp_log h1ε_pos]
    exact Real.exp_le_exp.mpr (min_le_left _ _)
  have hδε : (D : ℝ) * Real.log (1 + δ) ≤ ε - Real.log (1 + ε) := by
    rw [h1δ_eq, Real.log_exp]
    have h1 := min_le_right (Real.log (1 + ε)) ((ε - Real.log (1 + ε)) / (D : ℝ))
    have h2 := mul_le_mul_of_nonneg_left h1 hDpos.le
    rwa [mul_div_cancel₀ _ hDpos.ne'] at h2
  -- Pick near-minimizing `(H₀, G₀)` and equalize its vertical stack to `1` via `arch_equalize_stack`!
  obtain ⟨H₀, G₀, hH₀, hG₀, hnear⟩ := hq_near δ hδ_pos
  obtain ⟨G₁, hG₁, hVstack, hmin⟩ := arch_equalize_stack hD M hker hH₀
  -- Define `s² := (‖H₀.det * G₁.det‖^2)^(-1/D)`. Since `∑ frobNormSq (H₀ M_i G₁) = D`,
  -- we get `q² ≤ s² < (1 + δ) q²`!
  have hVsum : ∑ i : ι, frobNormSq (H₀ * M i * G₁) = (D : ℝ) := by
    have htr : ∑ i : ι, ((H₀ * M i * G₁)ᴴ * (H₀ * M i * G₁)).trace.re = (1 : Matrix (Fin D) (Fin D) ℂ).trace.re := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, hVstack]
    simp_rw [frobNormSq_eq_trace_re]
    rw [htr]
    simp [Matrix.trace, Matrix.diag]
  have hHG₁_pos : 0 < ‖H₀.det * G₁.det‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hH₀.ne_zero hG₁.ne_zero))
  have hH₀_pos : 0 < ‖H₀.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hH₀.ne_zero)
  have hG₁_pos : 0 < ‖G₁.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG₁.ne_zero)
  have hG₀_pos : 0 < ‖G₀.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG₀.ne_zero)
  let s2 : ℝ := (‖H₀.det * G₁.det‖ ^ 2) ^ (-(1 : ℝ) / D)
  have hs2_lt : s2 < (1 + δ) * q ^ 2 := by
    have hstep := hmin G₀ hG₀
    have hmul := mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hH₀_pos.le (-(1 : ℝ) / D))
    have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hDpos.le)
    have hL : (D : ℝ)⁻¹ * ((D : ℝ) * (‖G₁.det‖ ^ 2) ^ (-(1 : ℝ) / D) * (‖H₀.det‖ ^ 2) ^ (-(1 : ℝ) / D)) = s2 := by
      dsimp only [s2]
      rw [norm_mul, mul_pow, Real.mul_rpow hH₀_pos.le hG₁_pos.le]
      field_simp [hDpos.ne']
    have hR : (D : ℝ)⁻¹ * ((∑ i : ι, frobNormSq (H₀ * M i * G₀)) * (‖G₀.det‖ ^ 2) ^ (-(1 : ℝ) / D) *
        (‖H₀.det‖ ^ 2) ^ (-(1 : ℝ) / D)) =
        ((∑ i : ι, frobNormSq (H₀ * M i * G₀)) / (D : ℝ)) * (‖H₀.det * G₀.det‖ ^ 2) ^ (-(1 : ℝ) / D) := by
      rw [norm_mul, mul_pow, Real.mul_rpow hH₀_pos.le hG₀_pos.le]
      field_simp [hDpos.ne']
    rw [hL, hR] at hdiv
    exact lt_of_le_of_lt hdiv hnear
  -- Form horizontal matrix `R := ∑ i, (H₀ M_i G₁) (H₀ M_i G₁)ᴴ`; prove `R.PosDef`!
  let R : Matrix (Fin D) (Fin D) ℂ := ∑ i : ι, (H₀ * M i * G₁) * (H₀ * M i * G₁)ᴴ
  have hR_pd : R.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · change (∑ i : ι, (H₀ * M i * G₁) * (H₀ * M i * G₁)ᴴ)ᴴ = _
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => Matrix.isHermitian_mul_conjTranspose_self _
    · have hex : ∃ i, (H₀ * M i * G₁)ᴴ *ᵥ x ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hx
        have hH₀H : IsUnit H₀ᴴ.det := by
          rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (by simpa using hH₀.ne_zero)
        have hG₁H : IsUnit G₁ᴴ.det := by
          rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.mpr (by simpa using hG₁.ne_zero)
        have hH₀x : H₀ᴴ *ᵥ x = 0 := by
          apply hkerT
          intro i
          have h1 : G₁ᴴ *ᵥ ((M i)ᴴ *ᵥ (H₀ᴴ *ᵥ x)) = 0 := by
            have := hall i
            simpa [Matrix.conjTranspose_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc] using this
          have h2 := congrArg (G₁ᴴ⁻¹ *ᵥ ·) h1
          rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG₁H, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
        have h3 := congrArg (H₀ᴴ⁻¹ *ᵥ ·) hH₀x
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH₀H, Matrix.one_mulVec, Matrix.mulVec_zero] at h3
      have hsum : star x ⬝ᵥ R *ᵥ x = ∑ i : ι, star ((H₀ * M i * G₁)ᴴ *ᵥ x) ⬝ᵥ ((H₀ * M i * G₁)ᴴ *ᵥ x) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun i _ => dotProduct_mul_conjTranspose_self (H₀ * M i * G₁) x
      rw [hsum]
      simp_rw [dotProduct_star_self_eq_sum_sq, ← Complex.ofReal_sum]
      apply Complex.zero_lt_real.mpr
      obtain ⟨i₀, hi₀⟩ := hex
      obtain ⟨r₀, hr₀⟩ : ∃ r₀, ((H₀ * M i₀ * G₁)ᴴ *ᵥ x) r₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hi₀ (funext hall)
      exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun _ _ => sq_nonneg _)
          ⟨r₀, Finset.mem_univ r₀, sq_pos_of_pos (norm_pos_iff.mpr hr₀)⟩⟩
  -- Apply one Sinkhorn step `H₂ := R^{-1/2} * H₀`!
  obtain ⟨K, hK_unit, hK_herm, hKRK, _, hKdet⟩ := exists_inv_sqrt_of_posDef hR_pd
  let H₂ := K * H₀
  have hH₂ : IsUnit H₂.det := by rw [Matrix.det_mul]; exact hK_unit.mul hH₀
  have hH₂_sum : ∑ i : ι, frobNormSq (H₂ * M i * G₁) = (D : ℝ) := by
    have hsum : ∑ i : ι, (H₂ * M i * G₁) * (H₂ * M i * G₁)ᴴ = 1 := by
      have h1 : ∑ i : ι, (H₂ * M i * G₁) * (H₂ * M i * G₁)ᴴ = K * R * Kᴴ := by
        simp only [H₂, R, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [h1, hK_herm]
      have : K * R * K = Kᴴ * R * K := by rw [hK_herm]
      rw [this, hKRK]
    simp_rw [frobNormSq_eq_trace_mul_conjTranspose_re]
    rw [← Complex.re_sum, ← Matrix.trace_sum, hsum]
    simp [Matrix.trace, Matrix.diag]
  -- Lower bound `q² ≤ (det R)^{1/D} * s²`!
  have hlb2 := hq_lb H₂ G₁ hH₂ hG₁
  rw [hH₂_sum, div_self hDpos.ne', one_mul] at hlb2
  have hK_pos : 0 < ‖K.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hK_unit.ne_zero)
  have hR_det_pos : 0 < R.det.re := by
    rw [hR_pd.isHermitian.det_eq_prod_eigenvalues]
    change 0 < (∏ j : Fin D, (hR_pd.isHermitian.eigenvalues j : ℂ)).re
    rw [re_prod_ofReal]
    exact Finset.prod_pos fun j _ => hR_pd.eigenvalues_pos j
  have hK_eq : ‖K.det‖ ^ 2 = (R.det.re)⁻¹ := eq_inv_of_mul_eq_one_left hKdet
  have hlb3 : q ^ 2 ≤ (R.det.re) ^ ((1 : ℝ) / D) * s2 := by
    have h1 : (‖H₂.det * G₁.det‖ ^ 2) ^ (-(1 : ℝ) / D) = (R.det.re) ^ ((1 : ℝ) / D) * s2 := by
      dsimp only [H₂, s2]
      rw [Matrix.det_mul, mul_assoc, norm_mul, mul_pow, Real.mul_rpow hK_pos.le hHG₁_pos.le,
          hK_eq, Real.inv_rpow hR_det_pos.le, neg_div, Real.rpow_neg hR_det_pos.le, inv_inv]
    rwa [h1] at hlb2
  -- Hence `((1 + δ)^D)⁻¹ ≤ R.det.re = ∏ eigs R`!
  have hR_prod_ge : ((1 + δ) ^ D)⁻¹ ≤ ∏ j : Fin D, hR_pd.isHermitian.eigenvalues j := by
    have hdet_eq : R.det.re = ∏ j : Fin D, hR_pd.isHermitian.eigenvalues j := by
      rw [hR_pd.isHermitian.det_eq_prod_eigenvalues]
      exact re_prod_ofReal hR_pd.isHermitian.eigenvalues
    rw [← hdet_eq]
    have hs2_pos : 0 < s2 := Real.rpow_pos_of_pos hHG₁_pos _
    have h1 : (1 + δ)⁻¹ ≤ (R.det.re) ^ ((1 : ℝ) / D) := by
      have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq_pos
      have hmul : q ^ 2 < (R.det.re) ^ ((1 : ℝ) / D) * ((1 + δ) * q ^ 2) :=
        lt_of_le_of_lt hlb3 (mul_lt_mul_of_pos_left hs2_lt (Real.rpow_pos_of_pos hR_det_pos _))
      have hcancel : 1 < (R.det.re) ^ ((1 : ℝ) / D) * (1 + δ) := by nlinarith
      exact ((inv_le_iff_one_le_mul₀ h1δ_pos).mpr (by linarith))
    have hpow := pow_le_pow_left₀ (inv_nonneg.mpr h1δ_pos.le) h1 D
    rw [inv_pow] at hpow
    have hrpow_D : ((R.det.re) ^ ((1 : ℝ) / D)) ^ D = R.det.re := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR_det_pos.le, one_div, inv_mul_cancel₀ hDpos.ne',
          Real.rpow_one]
    rwa [hrpow_D] at hpow
  -- Sum of eigenvalues of `R` is `D`!
  have hR_sum_eq : ∑ j : Fin D, hR_pd.isHermitian.eigenvalues j = (D : ℝ) := by
    have h1 := congrArg Complex.re hR_pd.isHermitian.trace_eq_sum_eigenvalues
    have h2 : R.trace.re = ∑ i : ι, frobNormSq (H₀ * M i * G₁) := by
      simp_rw [frobNormSq_eq_trace_mul_conjTranspose_re]
      rw [← Complex.re_sum, ← Matrix.trace_sum]
    rw [h2, hVsum] at h1
    simpa using h1.symm
  -- Apply `sinkhorn_eigenvalue_bound` to get EVERY eigenvalue of `R` is `≤ 1 + ε`!
  have hR_eig_le : ∀ j : Fin D, hR_pd.isHermitian.eigenvalues j ≤ 1 + ε :=
    sinkhorn_eigenvalue_bound (fun j => hR_pd.eigenvalues_pos j) hR_sum_eq h1δ_pos hε hR_prod_ge hδε
  -- Rescale `H := ((1 + ε)^{-1/2} : ℂ) • H₀` and `G := G₁`!
  let c : ℝ := (Real.sqrt (1 + ε))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr h1ε_pos)
  have hc_sq : c ^ 2 = (1 + ε)⁻¹ := by
    dsimp only [c]; rw [inv_pow, Real.sq_sqrt h1ε_pos.le]
  let H : Matrix (Fin D) (Fin D) ℂ := (c : ℂ) • H₀
  have hH_unit : IsUnit H.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero D (Complex.ofReal_ne_zero.mpr hc_pos.ne'))).mul hH₀
  refine ⟨H, G₁, hH_unit, hG₁, ?_, ?_, ?_⟩
  · -- Vertical stack contraction: `∑ (H M_i G₁)ᴴ (H M_i G₁) = c² * 1 ≤ 1`!
    intro v
    have hsum_eq : ∑ i : ι, (H * M i * G₁)ᴴ * (H * M i * G₁) = ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin D) (Fin D) ℂ) := by
      have h1 : ∀ i, (H * M i * G₁)ᴴ * (H * M i * G₁) = ((c ^ 2 : ℝ) : ℂ) • ((H₀ * M i * G₁)ᴴ * (H₀ * M i * G₁)) := by
        intro i
        simp only [H, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul, smul_smul,
          star_def, Complex.conj_ofReal]
        congr 1; push_cast; ring
      simp_rw [h1, ← Finset.smul_sum, hVstack]
    rw [hsum_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hc_sq]
    have hnn : 0 ≤ (star v ⬝ᵥ v).re := by
      rw [dotProduct, Complex.re_sum]
      exact Finset.sum_nonneg fun r _ => by
        rw [Pi.star_apply, star_def, re_conj_mul_self]
        exact sq_nonneg _
    have hinv_le : (1 + ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith
  · -- Horizontal stack contraction: `∑ (H M_i G₁) (H M_i G₁)ᴴ = c² * R ≤ 1`!
    intro v
    have hsum_eq : ∑ i : ι, (H * M i * G₁) * (H * M i * G₁)ᴴ = ((c ^ 2 : ℝ) : ℂ) • R := by
      have h1 : ∀ i, (H * M i * G₁) * (H * M i * G₁)ᴴ = ((c ^ 2 : ℝ) : ℂ) • ((H₀ * M i * G₁) * (H₀ * M i * G₁)ᴴ) := by
        intro i
        simp only [H, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul, smul_smul,
          star_def, Complex.conj_ofReal]
        congr 1; push_cast; ring
      simp_rw [h1, ← Finset.smul_sum]; rfl
    rw [hsum_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hc_sq]
    have hRv_le : (star v ⬝ᵥ R *ᵥ v).re ≤ (1 + ε) * (star v ⬝ᵥ v).re := by
      let U : Matrix (Fin D) (Fin D) ℂ := (hR_pd.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
      have hU_r : U * Uᴴ = 1 := Unitary.coe_mul_star_self hR_pd.isHermitian.eigenvectorUnitary
      have hR_spec : R = U * Matrix.diagonal (fun j => (hR_pd.isHermitian.eigenvalues j : ℂ)) * Uᴴ :=
        spectral_theorem_eq hR_pd.isHermitian
      let w := Uᴴ *ᵥ v
      have hw_norm : (star w ⬝ᵥ w).re = (star v ⬝ᵥ v).re := by
        congr 1
        rw [← dotProduct_mul_conjTranspose_self U v, hU_r, Matrix.one_mulVec]
      have hRv : (star v ⬝ᵥ R *ᵥ v).re = ∑ j : Fin D, hR_pd.isHermitian.eigenvalues j * ‖w j‖ ^ 2 := by
        have h1 : star v ⬝ᵥ R *ᵥ v = star w ⬝ᵥ Matrix.diagonal (fun j => (hR_pd.isHermitian.eigenvalues j : ℂ)) *ᵥ w := by
          conv_lhs => rw [hR_spec]
          calc star v ⬝ᵥ (U * Matrix.diagonal (fun j => (hR_pd.isHermitian.eigenvalues j : ℂ)) * Uᴴ) *ᵥ v
              = star v ⬝ᵥ U *ᵥ (Matrix.diagonal (fun j => (hR_pd.isHermitian.eigenvalues j : ℂ)) *ᵥ w) := by
                simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = star w ⬝ᵥ Matrix.diagonal (fun j => (hR_pd.isHermitian.eigenvalues j : ℂ)) *ᵥ w := by
                rw [Matrix.dotProduct_mulVec]
                conv_lhs => rw [← Matrix.conjTranspose_conjTranspose U]
                rw [Matrix.vecMul_conjTranspose, star_star]
        rw [h1, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mulVec_diagonal, Pi.star_apply, star_def]
        have hre : (starRingEnd ℂ (w j) * ((hR_pd.isHermitian.eigenvalues j : ℂ) * w j)).re =
            hR_pd.isHermitian.eigenvalues j * ‖w j‖ ^ 2 := by
          have : starRingEnd ℂ (w j) * ((hR_pd.isHermitian.eigenvalues j : ℂ) * w j) =
              (hR_pd.isHermitian.eigenvalues j : ℂ) * (starRingEnd ℂ (w j) * w j) := by ring
          rw [this, Complex.conj_mul', ← Complex.ofReal_pow]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact hre
      have hvv : (star v ⬝ᵥ v).re = ∑ j : Fin D, ‖w j‖ ^ 2 := by
        rw [← hw_norm, dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.star_apply, star_def, re_conj_mul_self]
      rw [hRv, hvv, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hR_eig_le j) (sq_nonneg _)
    calc (1 + ε)⁻¹ * (star v ⬝ᵥ R *ᵥ v).re
        ≤ (1 + ε)⁻¹ * ((1 + ε) * (star v ⬝ᵥ v).re) := mul_le_mul_of_nonneg_left hRv_le (inv_nonneg.mpr h1ε_pos.le)
      _ = (star v ⬝ᵥ v).re := by field_simp [h1ε_pos.ne']
  · -- Determinant ratio bound: `‖H.det * G₁.det‖^(-1/D) ≤ (1 + ε) * q`!
    have hHdet_norm : ‖H.det * G₁.det‖ = c ^ D * ‖H₀.det * G₁.det‖ := by
      simp only [H, Matrix.det_smul, Fintype.card_fin, mul_assoc, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have hHG₁_norm_pos : 0 < ‖H₀.det * G₁.det‖ := norm_pos_iff.mpr (mul_ne_zero hH₀.ne_zero hG₁.ne_zero)
    have hpow_c : (c ^ D) ^ (-(1 : ℝ) / D) = Real.sqrt (1 + ε) := by
      rw [← Real.rpow_natCast c D, ← Real.rpow_mul hc_pos.le, neg_div,
          mul_neg, mul_div_cancel₀ _ hDpos.ne', Real.rpow_neg_one, inv_inv]
    have hs2_sqrt : ‖H₀.det * G₁.det‖ ^ (-(1 : ℝ) / D) = Real.sqrt s2 := by
      dsimp only [s2]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ‖H₀.det * G₁.det‖ 2,
          ← Real.rpow_mul hHG₁_norm_pos.le, ← Real.rpow_mul hHG₁_norm_pos.le]
      congr 1; push_cast; ring
    rw [hHdet_norm, Real.mul_rpow (pow_nonneg hc_pos.le D) hHG₁_norm_pos.le, hpow_c, hs2_sqrt]
    have hs2_le : Real.sqrt s2 ≤ Real.sqrt (1 + ε) * q := by
      have h1 : s2 ≤ (1 + ε) * q ^ 2 := le_trans hs2_lt.le (mul_le_mul_of_nonneg_right h1δ_le (sq_nonneg q))
      calc Real.sqrt s2 ≤ Real.sqrt ((1 + ε) * q ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (1 + ε) * Real.sqrt (q ^ 2) := Real.sqrt_mul h1ε_pos.le _
        _ = Real.sqrt (1 + ε) * q := by rw [Real.sqrt_sq hq_pos.le]
    calc Real.sqrt (1 + ε) * Real.sqrt s2
        ≤ Real.sqrt (1 + ε) * (Real.sqrt (1 + ε) * q) := mul_le_mul_of_nonneg_left hs2_le (Real.sqrt_nonneg _)
      _ = (Real.sqrt (1 + ε) * Real.sqrt (1 + ε)) * q := by ring
      _ = (1 + ε) * q := by rw [Real.mul_self_sqrt h1ε_pos.le]

/-- Right multiplication by a matrix with orthonormal columns (`Uᴴ * U = 1`) does not increase
squared Frobenius norm: `frobNormSq (T * U) ≤ frobNormSq T`. -/
lemma frobNormSq_mul_orthonormal_le {m D k : ℕ} (T : Matrix (Fin m) (Fin D) ℂ)
    {U : Matrix (Fin D) (Fin k) ℂ} (hU : Uᴴ * U = 1) :
    frobNormSq (T * U) ≤ frobNormSq T := by
  let P : Matrix (Fin D) (Fin D) ℂ := 1 - U * Uᴴ
  have hP_herm : Pᴴ = P := by
    simp [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have hP_idem : P * P = P := by
    calc P * P = 1 - U * Uᴴ - U * Uᴴ + U * (Uᴴ * U) * Uᴴ := by
          simp only [P, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]; abel
      _ = P := by rw [hU, Matrix.mul_one]; dsimp only [P]; abel
  have hdiff : T * Tᴴ - (T * U) * (T * U)ᴴ = (T * P) * (T * P)ᴴ := by
    have hTP : (T * P) * (T * P)ᴴ = T * P * Tᴴ := by
      calc (T * P) * (T * P)ᴴ = T * (P * Pᴴ) * Tᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = T * P * Tᴴ := by rw [hP_herm, hP_idem]
    rw [hTP]
    simp only [P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]
  have htr : frobNormSq T - frobNormSq (T * U) = frobNormSq (T * P) := by
    rw [frobNormSq_eq_trace_mul_conjTranspose_re, frobNormSq_eq_trace_mul_conjTranspose_re,
        frobNormSq_eq_trace_mul_conjTranspose_re, ← hdiff, Matrix.trace_sub, Complex.sub_re]
  linarith [frobNormSq_nonneg (T * P)]

/-- For a vertical stack contraction `∑ (B i)ᴴ (B i) ≤ 1` and orthonormal columns `U` (`Uᴴ * U = 1`),
`∑ i, frobNormSq (B i * U) ≤ r`. -/
lemma sum_frobNormSq_orth_le_rank {D r : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Matrix (Fin D) (Fin D) ℂ)
    (hV : ∀ v : Fin D → ℂ, (star v ⬝ᵥ (∑ i : ι, (B i)ᴴ * B i) *ᵥ v).re ≤ (star v ⬝ᵥ v).re)
    {U : Matrix (Fin D) (Fin r) ℂ} (hU : Uᴴ * U = 1) :
    ∑ i : ι, frobNormSq (B i * U) ≤ (r : ℝ) := by
  have htr : ∑ i : ι, frobNormSq (B i * U) =
      (Uᴴ * (∑ i : ι, (B i)ᴴ * B i) * U).trace.re := by
    have hsum : Uᴴ * (∑ i : ι, (B i)ᴴ * B i) * U = ∑ i : ι, (B i * U)ᴴ * (B i * U) := by
      simp only [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hsum, Matrix.trace_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => frobNormSq_eq_trace_re _
  rw [htr, Matrix.trace, Complex.re_sum]
  calc ∑ j : Fin r, ((Uᴴ * (∑ i : ι, (B i)ᴴ * B i) * U) j j).re
      ≤ ∑ _j : Fin r, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        let v : Fin D → ℂ := fun p => U p j
        have hdiag : (Uᴴ * (∑ i : ι, (B i)ᴴ * B i) * U) j j =
            star v ⬝ᵥ (∑ i : ι, (B i)ᴴ * B i) *ᵥ v := by
          rw [Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Matrix.conjTranspose_apply, Pi.star_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        have hv1 : (star v ⬝ᵥ v).re = 1 := by
          have h := congrArg Complex.re (congrFun (congrFun hU j) j)
          rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re] at h
          rw [← h]
          congr 1
        rw [hdiag, ← hv1]
        exact hV v
    _ = (r : ℝ) := by simp

/-- Cauchy–Binet lower bound: for any injective row selection `I : Fin r ↪ Fin D`,
`‖det (B.submatrix I id)‖^2 ≤ gramDet B`. -/
lemma gramDet_ge_norm_det_submatrix_sq {D r : ℕ} (B : Matrix (Fin D) (Fin r) ℂ)
    (I : Fin r ↪ Fin D) :
    ‖(B.submatrix I id).det‖ ^ 2 ≤ gramDet B := by
  let B_I : Matrix (Fin r) (Fin r) ℂ := B.submatrix I id
  by_cases hdet : B_I.det = 0
  · rw [hdet, norm_zero, zero_pow (by norm_num)]; exact gramDet_nonneg B
  have hBI_unit : IsUnit B_I.det := isUnit_iff_ne_zero.mpr hdet
  have hBI_inj : Function.Injective (Matrix.toLin' B_I) := by
    intro x y hxy
    have h0 : B_I *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
    have h1 := congrArg (B_I⁻¹ *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B_I hBI_unit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
    exact sub_eq_zero.mp h1
  have hA_pd : (B_Iᴴ * B_I).PosDef := posDef_conjTranspose_mul_self_of_injective hBI_inj
  have hA_det : (B_Iᴴ * B_I).det.re = ‖B_I.det‖ ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
  obtain ⟨G, hG_unit, _, hGAG, _, hGdet⟩ := exists_inv_sqrt_of_posDef hA_pd
  -- Show `Gᴴ * (Bᴴ * B) * G ≥ 1`, so all its eigenvalues are `≥ 1` and its det is `≥ 1`!
  let M : Matrix (Fin r) (Fin r) ℂ := (B * G)ᴴ * (B * G)
  have hM_eq : M = Gᴴ * (Bᴴ * B) * G := by
    simp only [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hM_ge : ∀ x : Fin r → ℂ, (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ M *ᵥ x).re := by
    intro x
    let y := G *ᵥ x
    have h1 : star x ⬝ᵥ M *ᵥ x = star (B *ᵥ y) ⬝ᵥ (B *ᵥ y) := by
      dsimp only [M, y]
      rw [dotProduct_conjTranspose_mul_self, ← Matrix.mulVec_mulVec]
    have h2 : star x ⬝ᵥ x = star (B_I *ᵥ y) ⬝ᵥ (B_I *ᵥ y) := by
      have hG1 : star x ⬝ᵥ x = star x ⬝ᵥ ((B_I * G)ᴴ * (B_I * G)) *ᵥ x := by
        have hbg : (B_I * G)ᴴ * (B_I * G) = 1 := by
          simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hGAG
        rw [hbg, Matrix.one_mulVec]
      rw [hG1, dotProduct_conjTranspose_mul_self, ← Matrix.mulVec_mulVec]
    rw [h1, h2, re_dotProduct_star_self, re_dotProduct_star_self]
    have hBI_y : ∀ t : Fin r, (B_I *ᵥ y) t = (B *ᵥ y) (I t) := fun t => by
      simp [B_I, Matrix.mulVec, dotProduct]
    simp_rw [hBI_y]
    have hsum_img : ∑ t : Fin r, ‖(B *ᵥ y) (I t)‖ ^ 2 =
        ∑ p ∈ Finset.univ.image I, ‖(B *ᵥ y) p‖ ^ 2 :=
      (Finset.sum_image (f := fun p => ‖(B *ᵥ y) p‖ ^ 2) fun _ _ _ _ h => I.injective h).symm
    rw [hsum_img]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hBG_inj : Function.Injective (Matrix.toLin' (B * G)) := by
    intro x y hxy
    have h0 : (B * G) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
    have hle := hM_ge (x - y)
    have hM0 : (star (x - y) ⬝ᵥ M *ᵥ (x - y)).re = 0 := by
      dsimp only [M]
      rw [dotProduct_conjTranspose_mul_self, h0, dotProduct_zero, Complex.zero_re]
    rw [hM0, re_dotProduct_star_self] at hle
    have hall : ∀ j : Fin r, (x - y) j = 0 := fun j => by
      have hj : ‖(x - y) j‖ ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun k _ => sq_nonneg ‖(x - y) k‖) (Finset.mem_univ j)).trans hle
      have h0j : ‖(x - y) j‖ = 0 := by nlinarith [norm_nonneg ((x - y) j)]
      exact norm_eq_zero.mp h0j
    exact sub_eq_zero.mp (funext hall)
  have hM_pd : M.PosDef := posDef_conjTranspose_mul_self_of_injective hBG_inj
  have heig_ge_one : ∀ t : Fin r, 1 ≤ hM_pd.isHermitian.eigenvalues t := by
    intro t
    let e_t : Fin r → ℂ := ⇑(hM_pd.isHermitian.eigenvectorBasis t)
    have he_norm : (star e_t ⬝ᵥ e_t).re = 1 := by
      have h := hM_pd.isHermitian.eigenvectorBasis.orthonormal.1 t
      have hsq : ∑ j : Fin r, ‖e_t j‖ ^ 2 = 1 := by
        have := congrArg (fun x : ℝ => x ^ 2) h
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at this
        exact this
      rw [re_dotProduct_star_self, hsq]
    have heig_eq : hM_pd.isHermitian.eigenvalues t = (star e_t ⬝ᵥ M *ᵥ e_t).re := by
      simpa [e_t] using hM_pd.isHermitian.eigenvalues_eq t
    rw [heig_eq, ← he_norm]
    exact hM_ge e_t
  have hM_det_ge : 1 ≤ M.det.re := by
    rw [hM_pd.isHermitian.det_eq_prod_eigenvalues]
    change 1 ≤ (∏ t : Fin r, (hM_pd.isHermitian.eigenvalues t : ℂ)).re
    rw [re_prod_ofReal]
    exact Finset.one_le_prod₀ fun t _ => heig_ge_one t
  have hM_det_eq : M.det.re = ‖G.det‖ ^ 2 * gramDet B := by
    have h := gramDet_mul_right B G
    unfold gramDet at h ⊢
    rw [show M.det.re = ((B * G)ᴴ * (B * G)).det.re from rfl, h]
    ring
  rw [hM_det_eq] at hM_det_ge
  rw [hA_det] at hGdet
  have hG_pos : 0 < ‖G.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG_unit.ne_zero)
  have hBI_pos : 0 < ‖B_I.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdet)
  have hmul := mul_le_mul_of_nonneg_right hM_det_ge hBI_pos.le
  rw [one_mul, show ‖G.det‖ ^ 2 * gramDet B * ‖B_I.det‖ ^ 2 = (‖G.det‖ ^ 2 * ‖B_I.det‖ ^ 2) * gramDet B by ring,
      hGdet, one_mul] at hmul
  exact hmul

/-- Operator bound on Gram determinant: `gramDet (A * B) ≤ (frobNormSq A)^r * gramDet B`. -/
lemma gramDet_mul_left_le {D r : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) (B : Matrix (Fin D) (Fin r) ℂ) :
    gramDet (A * B) ≤ (frobNormSq A) ^ r * gramDet B := by
  by_cases hr : r = 0
  · subst hr; unfold gramDet; simp
  by_cases hinj : Function.Injective (Matrix.toLin' B)
  · obtain ⟨C, hC, hU_orth, _, hC_norm⟩ := exists_orthonormal_basis_cols hinj
    set U := B * C
    have hB_pos : 0 < gramDet B := (gramDet_pos_of_injective hinj).2
    have hAU_eq : gramDet (A * U) = gramDet (A * B) / gramDet B := by
      rw [show A * U = (A * B) * C from (Matrix.mul_assoc A B C).symm,
          gramDet_mul_right, hC_norm, div_eq_mul_inv]
    -- Bound `gramDet (A * U) ≤ (frobNormSq A)^r` using AM-GM on eigenvalues of `(A * U)ᴴ (A * U)`!
    have hAU_le : gramDet (A * U) ≤ (frobNormSq A) ^ r := by
      have hpsd := Matrix.posSemidef_conjTranspose_mul_self (A * U)
      let eigs := hpsd.isHermitian.eigenvalues
      have heig_nn : ∀ j, 0 ≤ eigs j := fun j => hpsd.eigenvalues_nonneg j
      have hdet : gramDet (A * U) = ∏ j : Fin r, eigs j := by
        unfold gramDet
        rw [hpsd.isHermitian.det_eq_prod_eigenvalues]
        exact re_prod_ofReal eigs
      have hsum : ∑ j : Fin r, eigs j ≤ frobNormSq A := by
        have htr : ∑ j : Fin r, eigs j = frobNormSq (A * U) := by
          rw [frobNormSq_eq_trace_re]
          have h := congrArg Complex.re hpsd.isHermitian.trace_eq_sum_eigenvalues
          simpa [eigs] using h.symm
        rw [htr]
        exact frobNormSq_mul_orthonormal_le A hU_orth
      rw [hdet]
      calc ∏ j : Fin r, eigs j
          ≤ ∏ _j : Fin r, frobNormSq A := by
            refine Finset.prod_le_prod₀ (fun j _ => heig_nn j) fun j _ => ?_
            exact (Finset.single_le_sum (fun k _ => heig_nn k) (Finset.mem_univ j)).trans hsum
        _ = (frobNormSq A) ^ r := by simp
    rw [hAU_eq] at hAU_le
    exact (div_le_iff₀ hB_pos).mp hAU_le
  · -- Not injective: `∃ x ≠ 0, B *ᵥ x = 0`, hence `(A * B) *ᵥ x = 0`, so `gramDet (A * B) = 0`!
    have h0 : gramDet (A * B) = 0 := by
      have hex : ∃ x : Fin r → ℂ, x ≠ 0 ∧ B *ᵥ x = 0 := by
        by_contra hall
        push Not at hall
        apply hinj
        intro x y hxy
        by_contra hne
        have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
        exact hall (x - y) hsub (by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy)
      obtain ⟨x, hx, hBx⟩ := hex
      have hABx : ((A * B)ᴴ * (A * B)) *ᵥ x = 0 := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_zero, Matrix.mulVec_zero]
      have hdet0 : ((A * B)ᴴ * (A * B)).det = 0 := by
        by_contra hne
        have hu : IsUnit ((A * B)ᴴ * (A * B)).det := isUnit_iff_ne_zero.mpr hne
        have h1 := congrArg (((A * B)ᴴ * (A * B))⁻¹ *ᵥ ·) hABx
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact hx h1
      unfold gramDet; rw [hdet0, Complex.zero_re]
    rw [h0]
    exact mul_nonneg (pow_nonneg (frobNormSq_nonneg A) r) (gramDet_nonneg B)

end ArchBasic

end SharpOperatorGap
