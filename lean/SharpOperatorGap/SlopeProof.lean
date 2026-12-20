import Mathlib.Tactic
import SharpOperatorGap.RealInequalities
import SharpOperatorGap.Algebraic
import SharpOperatorGap.NonArchMetric
import SharpOperatorGap.ArchMetric
import SharpOperatorGap.AdelicBundle

/-!
# Harder–Narasimhan Adelic Slope Proof of the Sharp Operator-Capacity Gap

This file formalizes Proof 1 (the Harder–Narasimhan adelic slope proof) in complete generality
over any number field `K`:

- `AdelicPair K D`: a paired family of local matrices `(G_v, H_v)` at all infinite places and
  finitely many finite places (over arbitrary non-archimedean extensions `NonArchExt K w`),
  yielding source metric `P.metricE` (with `G_v⁻¹`) and target metric `P.metricF` (with `H_v`),
  together with exact duality `P.dual` (`P.dual.metricE = dualMetric P.metricF`,
  `P.dual.metricF = dualMetric P.metricE`).
- `subquotient_deg_step`: the local-to-global subquotient degree inequality $(\star)$ combining
  `nonarch_quotient_contractive` at all finite places with `arch_subquotient_eigs` at all
  infinite places.
- `hn_master_lower_bound`: the unified Harder–Narasimhan slope lower bound for ANY full tuple
  `M` and ANY finite-contractive, vertically-contractive `AdelicPair` `P`:
  `deg P.metricF ⊤ - deg P.metricE ⊤ ≥ (s₁ / 2) * log (s₁ / r₁) ≥ 0`.
  This simultaneously gives:
  1. `deg_diff_nonneg_of_isFull`: `0 ≤ deg P.metricF ⊤ - deg P.metricE ⊤` (used later to prove
     `q_v(M) > 0`, summability, and `DB(M) ≥ 0` WITHOUT free-group lifts!).
  2. `unstable_source_bound` (Case 1): if `M` is strictly full and `¬ IsSemistable P.metricE`,
     then `deg P.metricF ⊤ - deg P.metricE ⊤ > 1 / 2 > (D / 2) * log (1 + 1 / D)`.
- `unstable_target_bound` (Case 2): via `P.dual` and `isStrictlyFull_transpose_iff`, if `M` is
  strictly full, `P` is horizontally contractive, and `¬ IsSemistable P.metricF`, then
  `deg P.metricF ⊤ - deg P.metricE ⊤ > 1 / 2 > (D / 2) * log (1 + 1 / D)`.
- `semistable_both_bound` (Case 3): if `M` is strictly full (`D ≥ 2`) and both `P.metricE` and
  `P.metricF` are semistable, then
  `deg P.metricF ⊤ - deg P.metricE ⊤ ≥ (D / 2) * log (1 + 1 / D)`.
- `strictlyFull_pair_lower_bound`: combines Cases 1–3 into the single sharp theorem for any
  strictly full tuple (`D ≥ 2`) and any finite-, vertically-, and horizontally-contractive
  `AdelicPair`.
-/

namespace SharpOperatorGap

open Matrix Finset NumberField
open scoped ComplexOrder

section AdelicPairDef

/-- A paired adelic metric structure `(G_v, H_v)` on source and target `K^D`, sharing the same
non-archimedean extension `e_w : NonArchExt K w` at each finite place `w ∈ finSupp`. -/
structure AdelicPair (K : Type) [Field K] [NumberField K] (D : ℕ) where
  archG : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ
  archH : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ
  archG_unit : ∀ v : InfinitePlace K, IsUnit (archG v).det
  archH_unit : ∀ v : InfinitePlace K, IsUnit (archH v).det
  finSupp : Finset (FinitePlace K)
  finData : ∀ w : FinitePlace K,
    Option (Σ e : NonArchExt K w,
      { G : Matrix (Fin D) (Fin D) e.L // IsUnit G.det } ×
      { H : Matrix (Fin D) (Fin D) e.L // IsUnit H.det })
  finData_none : ∀ w : FinitePlace K, w ∉ finSupp → finData w = none

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

/-- Source adelic metric `E` with local matrix `G_v⁻¹` (so `‖x‖_{E,v} = ‖G_v⁻¹ x‖_v`). -/
noncomputable def AdelicPair.metricE (P : AdelicPair K D) : AdelicMetric K D where
  archMat := fun v => (P.archG v)⁻¹
  archUnit := fun v => by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero (P.archG_unit v).ne_zero)
  finSupp := P.finSupp
  finData := fun w =>
    (P.finData w).map fun ⟨e, G, _⟩ =>
      ⟨e, G.1⁻¹, by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact isUnit_iff_ne_zero.mpr (inv_ne_zero G.2.ne_zero)⟩
  finData_none := fun w hw => by rw [P.finData_none w hw]; rfl

/-- Target adelic metric `F` with local matrix `H_v` (so `‖y‖_{F,v} = ‖H_v y‖_v`). -/
noncomputable def AdelicPair.metricF (P : AdelicPair K D) : AdelicMetric K D where
  archMat := fun v => P.archH v
  archUnit := P.archH_unit
  finSupp := P.finSupp
  finData := fun w =>
    (P.finData w).map fun ⟨e, _, H⟩ => ⟨e, H.1, H.2⟩
  finData_none := fun w hw => by rw [P.finData_none w hw]; rfl

/-- Dual adelic pair `P.dual`, swapping `(G, H)` to `(Hᵀ, Gᵀ)` so that
`P.dual.metricE = dualMetric P.metricF` and `P.dual.metricF = dualMetric P.metricE`. -/
noncomputable def AdelicPair.dual (P : AdelicPair K D) : AdelicPair K D where
  archG := fun v => (P.archH v)ᵀ
  archH := fun v => (P.archG v)ᵀ
  archG_unit := fun v => by rw [Matrix.det_transpose]; exact P.archH_unit v
  archH_unit := fun v => by rw [Matrix.det_transpose]; exact P.archG_unit v
  finSupp := P.finSupp
  finData := fun w =>
    (P.finData w).map fun ⟨e, G, H⟩ =>
      ⟨e, ⟨H.1ᵀ, by rw [Matrix.det_transpose]; exact H.2⟩,
          ⟨G.1ᵀ, by rw [Matrix.det_transpose]; exact G.2⟩⟩
  finData_none := fun w hw => by rw [P.finData_none w hw]; rfl

lemma AdelicPair.dual_metricE_eq (P : AdelicPair K D) :
    P.dual.metricE = dualMetric P.metricF := by
  have hinvT : ∀ {L : Type} [Field L] (A : Matrix (Fin D) (Fin D) L),
      IsUnit A.det → Aᵀ⁻¹ = A⁻¹ᵀ := fun A hA => by
    have hA_T : IsUnit Aᵀ.det := by rw [Matrix.det_transpose]; exact hA
    have hmul : Aᵀ * A⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul A hA, Matrix.transpose_one]
    calc Aᵀ⁻¹ = Aᵀ⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = Aᵀ⁻¹ * (Aᵀ * A⁻¹ᵀ) := by rw [hmul]
      _ = (Aᵀ⁻¹ * Aᵀ) * A⁻¹ᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = A⁻¹ᵀ := by rw [Matrix.nonsing_inv_mul Aᵀ hA_T, Matrix.one_mul]
  cases P
  rename_i archG archH archG_unit archH_unit finSupp finData finData_none
  dsimp only [AdelicPair.dual, AdelicPair.metricE, AdelicPair.metricF, dualMetric]
  congr 1
  · funext v; exact hinvT (archH v) (archH_unit v)
  · funext w
    cases finData w with
    | none => rfl
    | some d =>
      rcases d with ⟨e, ⟨G, hG⟩, ⟨H, hH⟩⟩
      dsimp only [Option.map_some]
      congr 1
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      exact hinvT H hH

lemma AdelicPair.dual_metricF_eq (P : AdelicPair K D) :
    P.dual.metricF = dualMetric P.metricE := by
  have hinv_inv : ∀ {L : Type} [Field L] (A : Matrix (Fin D) (Fin D) L),
      IsUnit A.det → A⁻¹⁻¹ = A := fun A hA => by
    have hAinv : IsUnit A⁻¹.det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hA.ne_zero)
    calc A⁻¹⁻¹ = A⁻¹⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹⁻¹ * (A⁻¹ * A) := by rw [Matrix.nonsing_inv_mul A hA]
      _ = (A⁻¹⁻¹ * A⁻¹) * A := (Matrix.mul_assoc _ _ _).symm
      _ = A := by rw [Matrix.nonsing_inv_mul A⁻¹ hAinv, Matrix.one_mul]
  cases P
  rename_i archG archH archG_unit archH_unit finSupp finData finData_none
  dsimp only [AdelicPair.dual, AdelicPair.metricE, AdelicPair.metricF, dualMetric]
  congr 1
  · funext v
    have h := congrArg Matrix.transpose (hinv_inv (archG v) (archG_unit v))
    exact h.symm
  · funext w
    cases finData w with
    | none => rfl
    | some d =>
      rcases d with ⟨e, ⟨G, hG⟩, ⟨H, hH⟩⟩
      dsimp only [Option.map_some]
      congr 1
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      exact (congrArg Matrix.transpose (hinv_inv G hG)).symm

/-- Conjugated archimedean operator `H_v * M_i * G_v` at infinite place `v`. -/
noncomputable def AdelicPair.archOp (P : AdelicPair K D) (v : InfinitePlace K)
    (M_i : Matrix (Fin D) (Fin D) K) : Matrix (Fin D) (Fin D) ℂ :=
  P.archH v * M_i.map v.embedding * P.archG v

/-- Finite-place contractivity of a single matrix `M_i` under `P`. -/
def AdelicPair.IsFinContractiveMat (P : AdelicPair K D) (M_i : Matrix (Fin D) (Fin D) K) : Prop :=
  ∀ w : FinitePlace K,
    match P.finData w with
    | none => ∀ p q : Fin D, w (M_i p q) ≤ 1
    | some ⟨e, G, H⟩ => ∀ p q : Fin D, e.absVal ((H.1 * M_i.map e.emb * G.1) p q) ≤ 1

/-- Finite-place contractivity of a tuple `M` under `P`. -/
def AdelicPair.IsFinContractive (P : AdelicPair K D) {ι : Type*}
    (M : ι → Matrix (Fin D) (Fin D) K) : Prop :=
  ∀ i : ι, P.IsFinContractiveMat (M i)

/-- Vertical stack contraction at every infinite place: `∑ i, (H_v M_i G_v)ᴴ (H_v M_i G_v) ≤ 1`. -/
def AdelicPair.IsVertContractive (P : AdelicPair K D) {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) K) : Prop :=
  ∀ (v : InfinitePlace K) (x : Fin D → ℂ),
    (star x ⬝ᵥ (∑ i : ι, (P.archOp v (M i))ᴴ * P.archOp v (M i)) *ᵥ x).re ≤ (star x ⬝ᵥ x).re

/-- Horizontal stack contraction at every infinite place: `∑ i, (H_v M_i G_v) (H_v M_i G_v)ᴴ ≤ 1`. -/
def AdelicPair.IsHorizContractive (P : AdelicPair K D) {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) K) : Prop :=
  ∀ (v : InfinitePlace K) (x : Fin D → ℂ),
    (star x ⬝ᵥ (∑ i : ι, P.archOp v (M i) * (P.archOp v (M i))ᴴ) *ᵥ x).re ≤ (star x ⬝ᵥ x).re

lemma AdelicPair.archOp_contractive_of_vert (P : AdelicPair K D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hvert : P.IsVertContractive M)
    (v : InfinitePlace K) (i : ι) (x : Fin D → ℂ) :
    (star x ⬝ᵥ ((P.archOp v (M i))ᴴ * P.archOp v (M i)) *ᵥ x).re ≤ (star x ⬝ᵥ x).re := by
  have hsum : (star x ⬝ᵥ (∑ j : ι, (P.archOp v (M j))ᴴ * P.archOp v (M j)) *ᵥ x).re =
      ∑ j : ι, (star x ⬝ᵥ ((P.archOp v (M j))ᴴ * P.archOp v (M j)) *ᵥ x).re := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  have hnn : ∀ j : ι, 0 ≤ (star x ⬝ᵥ ((P.archOp v (M j))ᴴ * P.archOp v (M j)) *ᵥ x).re := fun j => by
    rw [dotProduct_conjTranspose_mul_self, re_dotProduct_star_self]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  linarith [hvert v x]

lemma AdelicPair.dual_isFinContractive (P : AdelicPair K D) {ι : Type*}
    {M : ι → Matrix (Fin D) (Fin D) K} (hfin : P.IsFinContractive M) :
    P.dual.IsFinContractive (fun i => (M i)ᵀ) := by
  intro i w
  have hi := hfin i w
  dsimp only [AdelicPair.dual]
  cases h : P.finData w with
  | none =>
    rw [h] at hi
    dsimp only [Option.map_none]
    intro p q; exact hi q p
  | some d =>
    rcases d with ⟨e, ⟨G, hG⟩, ⟨H, hH⟩⟩
    rw [h] at hi
    dsimp only [Option.map_some]
    intro p q
    have hT : Gᵀ * (M i)ᵀ.map e.emb * Hᵀ = (H * (M i).map e.emb * G)ᵀ := by
      have hm : (M i)ᵀ.map e.emb = ((M i).map e.emb)ᵀ := rfl
      rw [hm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hT, Matrix.transpose_apply]
    exact hi q p

lemma AdelicPair.dual_isVertContractive (P : AdelicPair K D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hhoriz : P.IsHorizContractive M) :
    P.dual.IsVertContractive (fun i => (M i)ᵀ) := by
  intro v x
  have hT : ∀ i : ι, P.dual.archOp v (M i)ᵀ = (P.archOp v (M i))ᵀ := fun i => by
    unfold AdelicPair.archOp AdelicPair.dual
    have hm : (M i)ᵀ.map v.embedding = ((M i).map v.embedding)ᵀ := rfl
    rw [hm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  -- Compare quadratic form at `x` with horizontal form at `star x`!
  have hq_eq : (star x ⬝ᵥ (∑ i : ι, (P.dual.archOp v (M i)ᵀ)ᴴ * P.dual.archOp v (M i)ᵀ) *ᵥ x).re =
      (star (star x) ⬝ᵥ (∑ i : ι, P.archOp v (M i) * (P.archOp v (M i))ᴴ) *ᵥ (star x)).re := by
    simp_rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT i, dotProduct_conjTranspose_mul_self, dotProduct_mul_conjTranspose_self,
        re_dotProduct_star_self, re_dotProduct_star_self]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hconj : ((P.archOp v (M i))ᵀ *ᵥ x) p = starRingEnd ℂ (((P.archOp v (M i))ᴴ *ᵥ star x) p) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, map_sum, map_mul, Complex.star_def, Complex.conj_conj]
    rw [hconj, Complex.norm_conj]
  have hnorm_eq : (star (star x) ⬝ᵥ star x).re = (star x ⬝ᵥ x).re := by
    rw [re_dotProduct_star_self, re_dotProduct_star_self]
    refine Finset.sum_congr rfl fun p _ => by simp
  rw [hq_eq, ← hnorm_eq]
  exact hhoriz v (star x)

lemma AdelicPair.deg_diff_dual (P : AdelicPair K D) :
    deg P.dual.metricF ⊤ - deg P.dual.metricE ⊤ = deg P.metricF ⊤ - deg P.metricE ⊤ := by
  rw [P.dual_metricE_eq, P.dual_metricF_eq, deg_dualMetric_top, deg_dualMetric_top]
  ring

/-- Exact formula for `deg P.metricF ⊤ - deg P.metricE ⊤` in terms of `P.archH, P.archG` and
`P.finData`. -/
lemma AdelicPair.deg_diff_eq (P : AdelicPair K D) :
    deg P.metricF ⊤ - deg P.metricE ⊤ =
      (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P.archH v).det * (P.archG v).det‖) +
      ∑ w ∈ P.finSupp, -finWeight K *
        Real.log (match P.finData w with
          | none => 1
          | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det)) := by
  rw [deg_top, deg_top]
  have harch : (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P.metricF.archMat v).det‖) -
      (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P.metricE.archMat v).det‖) =
      ∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P.archH v).det * (P.archG v).det‖ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [AdelicPair.metricE, AdelicPair.metricF]
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, Real.log_inv,
        norm_mul, Real.log_mul (norm_pos_iff.mpr (P.archH_unit v).ne_zero).ne'
          (norm_pos_iff.mpr (P.archG_unit v).ne_zero).ne']
    ring
  have hfin : (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalDetNorm P.metricF w)) -
      (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalDetNorm P.metricE w)) =
      ∑ w ∈ P.finSupp, -finWeight K *
        Real.log (match P.finData w with
          | none => 1
          | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det)) := by
    have hsubF : Function.support (fun w : FinitePlace K => -finWeight K * Real.log (finLocalDetNorm P.metricF w)) ⊆
        (P.finSupp : Set (FinitePlace K)) := by
      intro w hw; by_contra hnot
      rw [Function.mem_support, finLocalDetNorm_eq_one_of_not_mem P.metricF hnot, Real.log_one, mul_zero] at hw
      exact hw rfl
    have hsubE : Function.support (fun w : FinitePlace K => -finWeight K * Real.log (finLocalDetNorm P.metricE w)) ⊆
        (P.finSupp : Set (FinitePlace K)) := by
      intro w hw; by_contra hnot
      rw [Function.mem_support, finLocalDetNorm_eq_one_of_not_mem P.metricE hnot, Real.log_one, mul_zero] at hw
      exact hw rfl
    rw [finsum_eq_sum_of_support_subset _ hsubF, finsum_eq_sum_of_support_subset _ hsubE,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    dsimp only [finLocalDetNorm, AdelicPair.metricE, AdelicPair.metricF]
    cases P.finData w with
    | none => simp
    | some d =>
      rcases d with ⟨e, ⟨G, hG⟩, ⟨H, hH⟩⟩
      dsimp only [Option.map_some]
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, Real.log_inv,
          map_mul, Real.log_mul (e.absVal.pos hH.ne_zero).ne' (e.absVal.pos hG.ne_zero).ne']
      ring
  linarith

end AdelicPairDef

section SubquotientStep

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

/-- Helper: given subspaces `K_sub ≤ U` and `W₁` in `K^D`, and `M_i : D × D` with
`W₂ = W₁ ⊔ map (toLin' M_i) U` and `K_sub = U ⊓ comap (toLin' M_i) W₁`, build injective basis
matrices `W₁_mat, B_K, B_Q` and `X` satisfying all hypotheses of `nonarch_quotient_contractive`
and `arch_subquotient_eigs`, plus a column representation `concatCols B_K B_Q = basisMat U * S`. -/
lemma exists_subquotient_bases (M_i : Matrix (Fin D) (Fin D) K)
    (W₁ U : Submodule K (Fin D → K)) :
    let K_sub := U ⊓ Submodule.comap (Matrix.toLin' M_i) W₁
    let W₂ := W₁ ⊔ Submodule.map (Matrix.toLin' M_i) U
    let s₁ := Module.finrank K W₁
    let r₁ := Module.finrank K K_sub
    let k := Module.finrank K W₂ - s₁
    ∃ (B_Q : Matrix (Fin D) (Fin k) K) (X : Matrix (Fin s₁) (Fin r₁) K)
      (S : Matrix (Fin (Module.finrank K U)) (Fin (r₁ + k)) K),
      k = Module.finrank K U - r₁ ∧
      r₁ + k = Module.finrank K U ∧
      s₁ + k = Module.finrank K W₂ ∧
      Function.Injective (Matrix.toLin' (concatCols (basisMat K_sub) B_Q)) ∧
      LinearMap.range (Matrix.toLin' (concatCols (basisMat K_sub) B_Q)) = U ∧
      Function.Injective (Matrix.toLin' (concatCols (basisMat W₁) (M_i * B_Q))) ∧
      LinearMap.range (Matrix.toLin' (concatCols (basisMat W₁) (M_i * B_Q))) = W₂ ∧
      M_i * basisMat K_sub = basisMat W₁ * X ∧
      concatCols (basisMat K_sub) B_Q = basisMat U * S := by
  intro K_sub W₂ s₁ r₁ k
  -- Find a complement `Q` of `K_sub` inside `U`!
  obtain ⟨Q', hQ'⟩ := Submodule.exists_isCompl (K_sub.comap U.subtype)
  let Q : Submodule K (Fin D → K) := Q'.map U.subtype
  have hQ_le : Q ≤ U := Submodule.map_subtype_le U Q'
  have hKQ_inf : K_sub ⊓ Q = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x ⟨hxK, hxQ⟩
    obtain ⟨⟨y, hyU⟩, hyQ', rfl⟩ := Submodule.mem_map.mp hxQ
    have hyK' : (⟨y, hyU⟩ : U) ∈ K_sub.comap U.subtype := hxK
    have hy_bot : (⟨y, hyU⟩ : U) ∈ (K_sub.comap U.subtype) ⊓ Q' := ⟨hyK', hyQ'⟩
    rw [hQ'.inf_eq_bot, Submodule.mem_bot] at hy_bot
    exact congrArg Subtype.val hy_bot
  have hKQ_sup : K_sub ⊔ Q = U := by
    apply le_antisymm
    · exact sup_le inf_le_left hQ_le
    · intro x hxU
      have hmem : (⟨x, hxU⟩ : U) ∈ (K_sub.comap U.subtype) ⊔ Q' := by rw [hQ'.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
      have hsum : (a : Fin D → K) + (b : Fin D → K) = x := congrArg Subtype.val hab
      rw [← hsum]
      exact Submodule.add_mem_sup ha (Submodule.mem_map.mpr ⟨b, hb, rfl⟩)
  -- `W₂ = W₁ ⊔ map M_i Q` and `W₁ ⊓ map M_i Q = ⊥`, and `M_i` is injective on `Q`!
  have hMQ_inf : W₁ ⊓ Submodule.map (Matrix.toLin' M_i) Q = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y ⟨hyW₁, hyMQ⟩
    obtain ⟨q, hqQ, rfl⟩ := Submodule.mem_map.mp hyMQ
    have hqK : q ∈ K_sub := ⟨hQ_le hqQ, hyW₁⟩
    have hq0 : q = 0 := (Submodule.mem_bot K).mp (hKQ_inf ▸ ⟨hqK, hqQ⟩)
    rw [hq0, map_zero]
  have hMQ_sup : W₁ ⊔ Submodule.map (Matrix.toLin' M_i) Q = W₂ := by
    dsimp only [W₂]
    apply le_antisymm
    · exact sup_le le_sup_left (le_trans (Submodule.map_mono hQ_le) le_sup_right)
    · refine sup_le le_sup_left ?_
      rw [← hKQ_sup, Submodule.map_sup]
      refine sup_le ?_ le_sup_right
      rintro y ⟨x, ⟨_, hxW₁⟩, rfl⟩
      exact Submodule.mem_sup_left hxW₁
  have hM_inj_Q : ∀ q ∈ Q, Matrix.toLin' M_i q = 0 → q = 0 := by
    intro q hqQ h0
    have hqK : q ∈ K_sub := ⟨hQ_le hqQ, by change Matrix.toLin' M_i q ∈ W₁; rw [h0]; exact W₁.zero_mem⟩
    exact (Submodule.mem_bot K).mp (hKQ_inf ▸ ⟨hqK, hqQ⟩)
  -- Compute dimensions: `finrank Q = finrank U - r₁ = k`!
  have hdim_U : r₁ + Module.finrank K Q = Module.finrank K U := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq K_sub Q
    rw [hKQ_sup, hKQ_inf, finrank_bot, add_zero] at h
    exact h.symm
  have hdim_MQ : Module.finrank K (Submodule.map (Matrix.toLin' M_i) Q) = Module.finrank K Q := by
    let f : Q →ₗ[K] (Fin D → K) := (Matrix.toLin' M_i).comp Q.subtype
    have hf_inj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro ⟨q, hqQ⟩ h0
      exact Subtype.ext (hM_inj_Q q hqQ h0)
    have hrange : LinearMap.range f = Submodule.map (Matrix.toLin' M_i) Q := by
      ext y; simp [f]
    rw [← hrange]
    exact (LinearEquiv.finrank_eq (LinearEquiv.ofInjective f hf_inj)).symm
  have hdim_W₂ : s₁ + Module.finrank K Q = Module.finrank K W₂ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ (Submodule.map (Matrix.toLin' M_i) Q)
    rw [hMQ_sup, hMQ_inf, finrank_bot, add_zero, hdim_MQ] at h
    exact h.symm
  have hk_eq_Q : k = Module.finrank K Q := by dsimp only [k]; omega
  let B_Q : Matrix (Fin D) (Fin k) K := (basisMat Q).submatrix id (finCongr hk_eq_Q)
  have hBQ_inj : Function.Injective (Matrix.toLin' B_Q) := by
    intro x y hxy
    have h1 : Matrix.toLin' (basisMat Q) (x ∘ (finCongr hk_eq_Q).symm) =
        Matrix.toLin' (basisMat Q) (y ∘ (finCongr hk_eq_Q).symm) := by
      ext p
      have hp := congrFun hxy p
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B_Q, Matrix.submatrix_apply, id_eq] at hp ⊢
      rw [← Equiv.sum_comp (finCongr hk_eq_Q), ← Equiv.sum_comp (finCongr hk_eq_Q)]
      simpa [Function.comp_apply] using hp
    have h2 := basisMat_injective Q h1
    ext j; have := congrFun h2 (finCongr hk_eq_Q j); simpa using this
  have hBQ_range : LinearMap.range (Matrix.toLin' B_Q) = Q := by
    rw [← basisMat_range Q]
    ext v; simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨x ∘ (finCongr hk_eq_Q).symm, ?_⟩
      ext p
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B_Q, Matrix.submatrix_apply, id_eq,
        Function.comp_apply]
      rw [← Equiv.sum_comp (finCongr hk_eq_Q).symm]
      refine Finset.sum_congr rfl fun j _ => by simp
    · rintro ⟨x, rfl⟩
      refine ⟨x ∘ finCongr hk_eq_Q, ?_⟩
      ext p
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B_Q, Matrix.submatrix_apply, id_eq,
        Function.comp_apply]
      rw [← Equiv.sum_comp (finCongr hk_eq_Q)]
  -- Helper for `concatCols A B *ᵥ w = A *ᵥ w₁ + B *ᵥ w₂`:
  have hconcat_mulVec : ∀ {n₁ n₂ : ℕ} (A : Matrix (Fin D) (Fin n₁) K) (B : Matrix (Fin D) (Fin n₂) K)
      (w : Fin (n₁ + n₂) → K),
      concatCols A B *ᵥ w = A *ᵥ (fun a => w (finSumFinEquiv (Sum.inl a))) +
        B *ᵥ (fun b => w (finSumFinEquiv (Sum.inr b))) := fun A B w => by
    ext p
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by rw [concatCols_apply_inl]
    · exact Finset.sum_congr rfl fun b _ => by rw [concatCols_apply_inr]
  -- Check `[basisMat K_sub | B_Q]` injectivity and range!
  have hBKQ_inj : Function.Injective (Matrix.toLin' (concatCols (basisMat K_sub) B_Q)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, hconcat_mulVec] at hw
    set w₁ : Fin r₁ → K := fun a => w (finSumFinEquiv (Sum.inl a))
    set w₂ : Fin k → K := fun b => w (finSumFinEquiv (Sum.inr b))
    have h1 : basisMat K_sub *ᵥ w₁ ∈ K_sub := by
      have hm : basisMat K_sub *ᵥ w₁ ∈ LinearMap.range (Matrix.toLin' (basisMat K_sub)) := ⟨w₁, rfl⟩
      rwa [basisMat_range K_sub] at hm
    have h2 : B_Q *ᵥ w₂ ∈ Q := by rw [← hBQ_range]; exact ⟨w₂, rfl⟩
    have hneg : basisMat K_sub *ᵥ w₁ = -(B_Q *ᵥ w₂) := eq_neg_of_add_eq_zero_left hw
    have hmem : basisMat K_sub *ᵥ w₁ ∈ K_sub ⊓ Q := ⟨h1, hneg ▸ Q.neg_mem h2⟩
    rw [hKQ_inf, Submodule.mem_bot] at hmem
    have hw₁0 : w₁ = 0 := basisMat_injective K_sub (by simpa [Matrix.toLin'_apply] using hmem)
    have h20 : B_Q *ᵥ w₂ = 0 := by rw [hmem, zero_add] at hw; exact hw
    have hw₂0 : w₂ = 0 := hBQ_inj (by simpa [Matrix.toLin'_apply] using h20)
    ext j
    obtain ⟨s, rfl⟩ : ∃ s, finSumFinEquiv s = j := ⟨finSumFinEquiv.symm j, finSumFinEquiv.apply_symm_apply j⟩
    cases s with
    | inl a => exact congrFun hw₁0 a
    | inr b => exact congrFun hw₂0 b
  have hBKQ_range : LinearMap.range (Matrix.toLin' (concatCols (basisMat K_sub) B_Q)) = U := by
    rw [← hKQ_sup]
    ext v; simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      rw [Matrix.toLin'_apply, hconcat_mulVec]
      have hm1 : basisMat K_sub *ᵥ (fun a => w (finSumFinEquiv (Sum.inl a))) ∈ K_sub := by
        have hm : basisMat K_sub *ᵥ (fun a => w (finSumFinEquiv (Sum.inl a))) ∈
            LinearMap.range (Matrix.toLin' (basisMat K_sub)) := ⟨_, rfl⟩
        rwa [basisMat_range K_sub] at hm
      have hm2 : B_Q *ᵥ (fun b => w (finSumFinEquiv (Sum.inr b))) ∈ Q := by
        rw [← hBQ_range]; exact ⟨_, rfl⟩
      exact Submodule.add_mem_sup hm1 hm2
    · intro hv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
      rw [← basisMat_range K_sub] at ha; obtain ⟨x, rfl⟩ := ha
      rw [← hBQ_range] at hb; obtain ⟨y, rfl⟩ := hb
      let w : Fin (r₁ + k) → K := fun j => match finSumFinEquiv.symm j with
        | Sum.inl i => x i | Sum.inr i => y i
      refine ⟨w, ?_⟩
      rw [Matrix.toLin'_apply, hconcat_mulVec]
      congr 1
      · change basisMat K_sub *ᵥ (fun a => w (finSumFinEquiv (Sum.inl a))) = basisMat K_sub *ᵥ x
        congr 1; ext i; simp [w]
      · change B_Q *ᵥ (fun b => w (finSumFinEquiv (Sum.inr b))) = B_Q *ᵥ y
        congr 1; ext i; simp [w]
  -- Check `[basisMat W₁ | M_i * B_Q]` injectivity and range!
  have hWT_inj : Function.Injective (Matrix.toLin' (concatCols (basisMat W₁) (M_i * B_Q))) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, hconcat_mulVec] at hw
    set w₁ : Fin s₁ → K := fun a => w (finSumFinEquiv (Sum.inl a))
    set w₂ : Fin k → K := fun b => w (finSumFinEquiv (Sum.inr b))
    have h1 : basisMat W₁ *ᵥ w₁ ∈ W₁ := by
      have hm : basisMat W₁ *ᵥ w₁ ∈ LinearMap.range (Matrix.toLin' (basisMat W₁)) := ⟨w₁, rfl⟩
      rwa [basisMat_range W₁] at hm
    have h2 : (M_i * B_Q) *ᵥ w₂ ∈ Submodule.map (Matrix.toLin' M_i) Q := by
      rw [← Matrix.mulVec_mulVec]
      exact Submodule.mem_map.mpr ⟨B_Q *ᵥ w₂, hBQ_range ▸ ⟨w₂, rfl⟩, rfl⟩
    have hneg : basisMat W₁ *ᵥ w₁ = -((M_i * B_Q) *ᵥ w₂) := eq_neg_of_add_eq_zero_left hw
    have hmem : basisMat W₁ *ᵥ w₁ ∈ W₁ ⊓ Submodule.map (Matrix.toLin' M_i) Q :=
      ⟨h1, hneg ▸ (Submodule.map (Matrix.toLin' M_i) Q).neg_mem h2⟩
    rw [hMQ_inf, Submodule.mem_bot] at hmem
    have hw₁0 : w₁ = 0 := basisMat_injective W₁ (by simpa [Matrix.toLin'_apply] using hmem)
    have h20 : M_i *ᵥ (B_Q *ᵥ w₂) = 0 := by
      rw [hmem, zero_add, ← Matrix.mulVec_mulVec] at hw; exact hw
    have hBQw0 : B_Q *ᵥ w₂ = 0 := hM_inj_Q (B_Q *ᵥ w₂) (hBQ_range ▸ ⟨w₂, rfl⟩) h20
    have hw₂0 : w₂ = 0 := hBQ_inj (by simpa [Matrix.toLin'_apply] using hBQw0)
    ext j
    obtain ⟨s, rfl⟩ : ∃ s, finSumFinEquiv s = j := ⟨finSumFinEquiv.symm j, finSumFinEquiv.apply_symm_apply j⟩
    cases s with
    | inl a => exact congrFun hw₁0 a
    | inr b => exact congrFun hw₂0 b
  have hWT_range : LinearMap.range (Matrix.toLin' (concatCols (basisMat W₁) (M_i * B_Q))) = W₂ := by
    rw [← hMQ_sup]
    ext v; simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨w, rfl⟩
      rw [Matrix.toLin'_apply, hconcat_mulVec, ← Matrix.mulVec_mulVec]
      have hm1 : basisMat W₁ *ᵥ (fun a => w (finSumFinEquiv (Sum.inl a))) ∈ W₁ := by
        have hm : basisMat W₁ *ᵥ (fun a => w (finSumFinEquiv (Sum.inl a))) ∈
            LinearMap.range (Matrix.toLin' (basisMat W₁)) := ⟨_, rfl⟩
        rwa [basisMat_range W₁] at hm
      exact Submodule.add_mem_sup hm1
        (Submodule.mem_map.mpr ⟨B_Q *ᵥ _, hBQ_range ▸ ⟨_, rfl⟩, rfl⟩)
    · intro hv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
      rw [← basisMat_range W₁] at ha; obtain ⟨x, rfl⟩ := ha
      obtain ⟨q, hqQ, rfl⟩ := Submodule.mem_map.mp hb
      rw [← hBQ_range] at hqQ; obtain ⟨y, rfl⟩ := hqQ
      let w : Fin (s₁ + k) → K := fun j => match finSumFinEquiv.symm j with
        | Sum.inl i => x i | Sum.inr i => y i
      refine ⟨w, ?_⟩
      rw [Matrix.toLin'_apply, hconcat_mulVec, ← Matrix.mulVec_mulVec]
      congr 1
      · change basisMat W₁ *ᵥ (fun a => w (finSumFinEquiv (Sum.inl a))) = basisMat W₁ *ᵥ x
        congr 1; ext i; simp [w]
      · change M_i *ᵥ (B_Q *ᵥ (fun b => w (finSumFinEquiv (Sum.inr b)))) = M_i *ᵥ (B_Q *ᵥ y)
        congr 1; congr 1; ext i; simp [w]
  -- Build `X : s₁ × r₁` with `M_i * basisMat K_sub = basisMat W₁ * X`!
  let bW₁ := Module.finBasis K W₁
  let X : Matrix (Fin s₁) (Fin r₁) K := fun a b =>
    bW₁.repr ⟨fun p => (M_i * basisMat K_sub) p b, by
      have hcol : (fun p => (M_i * basisMat K_sub) p b) = Matrix.toLin' M_i (fun q => basisMat K_sub q b) := by
        ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [hcol]
      exact ((Module.finBasis K K_sub) b).2.2⟩ a
  have hTK : M_i * basisMat K_sub = basisMat W₁ * X := by
    ext p b
    have hsum := bW₁.sum_repr ⟨fun q => (M_i * basisMat K_sub) q b, by
      have hcol : (fun q => (M_i * basisMat K_sub) q b) = Matrix.toLin' M_i (fun q => basisMat K_sub q b) := by
        ext q; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [hcol]; exact ((Module.finBasis K K_sub) b).2.2⟩
    have hp := congrFun (congrArg Subtype.val hsum) p
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hp
    rw [← hp, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [basisMat, X]; ring
  -- Build `S : finrank U × (r₁ + k)` with `concatCols (basisMat K_sub) B_Q = basisMat U * S`!
  let bU := Module.finBasis K U
  let S : Matrix (Fin (Module.finrank K U)) (Fin (r₁ + k)) K := fun a b =>
    bU.repr ⟨fun p => concatCols (basisMat K_sub) B_Q p b, by
      rw [← hBKQ_range]
      exact ⟨Pi.single b 1, by
        ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]⟩⟩ a
  have hS_eq : concatCols (basisMat K_sub) B_Q = basisMat U * S := by
    ext p b
    rw [Matrix.mul_apply]
    have hsum := bU.sum_repr ⟨fun q => concatCols (basisMat K_sub) B_Q q b, by
      rw [← hBKQ_range]
      exact ⟨Pi.single b 1, by
        ext q; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]⟩⟩
    have hp := congrFun (congrArg Subtype.val hsum) p
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hp
    rw [← hp]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [basisMat, S]; ring
  exact ⟨B_Q, X, S, by omega, by omega, by omega, hBKQ_inj, hBKQ_range, hWT_inj, hWT_range, hTK, hS_eq⟩

/-- **Global Subquotient Degree Inequality $(\star)$**:
Given `P : AdelicPair K D`, `M_i` finite-contractive under `P`, subspaces `W₁, U`, let
`K_sub = U ⊓ comap M_i W₁`, `W₂ = W₁ ⊔ map M_i U`, `k = finrank W₂ - finrank W₁`, and let
`U_base v` be ANY orthonormal basis of `P.metricE.archMat v * (basisMat U).map v.embedding`
(of size `D × finrank U`). Then there exist positive reals `μ : InfinitePlace K → Fin k → ℝ` with:
1. `deg P.metricF W₂ - deg P.metricF W₁ ≥ deg P.metricE U - deg P.metricE K_sub + ∑ v, infWeight v * (-(1/2) * ∑ t, log (μ v t))`,
2. `∀ v, ∑ t, μ v t ≤ frobNormSq (P.archOp v M_i * U_base v)`,
3. If `P.archOp v M_i` is contractive (`Tᴴ T ≤ 1`), then `∀ t, μ v t ≤ 1`. -/
theorem subquotient_deg_step (P : AdelicPair K D) (M_i : Matrix (Fin D) (Fin D) K)
    (hfin : P.IsFinContractiveMat M_i)
    (W₁ U : Submodule K (Fin D → K))
    (U_base : InfinitePlace K → Matrix (Fin D) (Fin (Module.finrank K U)) ℂ)
    (C_base : InfinitePlace K → Matrix (Fin (Module.finrank K U)) (Fin (Module.finrank K U)) ℂ)
    (hC_unit : ∀ v, IsUnit (C_base v).det)
    (hU_eq : ∀ v, U_base v = P.metricE.archMat v * (basisMat U).map v.embedding * C_base v)
    (hU_orth : ∀ v, (U_base v)ᴴ * U_base v = 1) :
    let K_sub := U ⊓ Submodule.comap (Matrix.toLin' M_i) W₁
    let W₂ := W₁ ⊔ Submodule.map (Matrix.toLin' M_i) U
    let k := Module.finrank K W₂ - Module.finrank K W₁
    ∃ μ : InfinitePlace K → Fin k → ℝ,
      (∀ v t, 0 < μ v t) ∧
      (∀ v, ∑ t : Fin k, μ v t ≤ frobNormSq (P.archOp v M_i * U_base v)) ∧
      (∀ v, (∀ x : Fin D → ℂ, (star x ⬝ᵥ ((P.archOp v M_i)ᴴ * P.archOp v M_i) *ᵥ x).re ≤ (star x ⬝ᵥ x).re) →
        ∀ t : Fin k, μ v t ≤ 1) ∧
      deg P.metricF W₂ - deg P.metricF W₁ ≥
        deg P.metricE U - deg P.metricE K_sub +
          ∑ v : InfinitePlace K, infWeight v * (-(1 / 2 : ℝ) * ∑ t : Fin k, Real.log (μ v t)) := by
  intro K_sub W₂ k
  obtain ⟨B_Q, X, S, _, hrk_eq, _, hBKQ_inj, hBKQ_range, hWT_inj, hWT_range, hTK, hS_eq⟩ :=
    exists_subquotient_bases M_i W₁ U
  -- Step 1: Finite places give `finLocalExtNorm F [W₁ | M_i B_Q] * finLocalExtNorm E B_K ≤ finLocalExtNorm F W₁ * finLocalExtNorm E [B_K | B_Q]`!
  have hfin_le : ∀ w : FinitePlace K,
      finLocalExtNorm P.metricF w (concatCols (basisMat W₁) (M_i * B_Q)) *
        finLocalExtNorm P.metricE w (basisMat K_sub) ≤
      finLocalExtNorm P.metricF w (basisMat W₁) *
        finLocalExtNorm P.metricE w (concatCols (basisMat K_sub) B_Q) := by
    intro w
    have hw_c := hfin w
    have hs₁_le : Module.finrank K W₁ ≤ D := by
      have := Submodule.finrank_le W₁; rwa [Module.finrank_pi, Fintype.card_fin] at this
    have hrk_le : Module.finrank K K_sub + k ≤ D := by
      rw [hrk_eq]; have := Submodule.finrank_le U; rwa [Module.finrank_pi, Fintype.card_fin] at this
    dsimp only [finLocalExtNorm, AdelicPair.metricE, AdelicPair.metricF]
    cases hd : P.finData w with
    | none =>
      rw [hd] at hw_c
      dsimp only [Option.map_none]
      have hW₁_pos := (extMaxNorm_pos_of_injective w.val (basisMat_injective W₁)).2
      have hBK_pos := (extMaxNorm_pos_of_injective w.val (basisMat_injective K_sub)).2
      have hBKQ_pos := (extMaxNorm_pos_of_injective w.val hBKQ_inj).2
      exact nonarch_quotient_contractive hs₁_le hrk_le (fun x y => FinitePlace.add_le w x y)
        hw_c hW₁_pos hBK_pos hBKQ_pos hTK
    | some d =>
      rcases d with ⟨e, ⟨G, hG⟩, ⟨H, hH⟩⟩
      rw [hd] at hw_c
      dsimp only [Option.map_some]
      let T : Matrix (Fin D) (Fin D) e.L := H * M_i.map e.emb * G
      have hGinv : IsUnit G⁻¹.det := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact isUnit_iff_ne_zero.mpr (inv_ne_zero hG.ne_zero)
      have hW₁_pos := (extMaxNorm_pos_of_injective e.absVal
        (injective_mul_left_of_isUnit hH (injective_toLin_map e.emb (basisMat_injective W₁)))).2
      have hBK_pos := (extMaxNorm_pos_of_injective e.absVal
        (injective_mul_left_of_isUnit hGinv (injective_toLin_map e.emb (basisMat_injective K_sub)))).2
      have hBKQ_pos := (extMaxNorm_pos_of_injective e.absVal
        (injective_mul_left_of_isUnit hGinv (injective_toLin_map e.emb hBKQ_inj))).2
      have hTK_e : T * (G⁻¹ * (basisMat K_sub).map e.emb) =
          (H * (basisMat W₁).map e.emb) * X.map e.emb := by
        dsimp only [T]
        calc H * M_i.map e.emb * G * (G⁻¹ * (basisMat K_sub).map e.emb)
            = H * M_i.map e.emb * (G * G⁻¹) * (basisMat K_sub).map e.emb := by simp only [Matrix.mul_assoc]
          _ = H * (M_i * basisMat K_sub).map e.emb := by
              rw [Matrix.mul_nonsing_inv G hG, Matrix.mul_one, Matrix.mul_assoc, Matrix.map_mul]
          _ = (H * (basisMat W₁).map e.emb) * X.map e.emb := by
              rw [hTK, Matrix.map_mul, Matrix.mul_assoc]
      have hconcat_map : ∀ {n₁ n₂ : ℕ} (A : Matrix (Fin D) (Fin n₁) K) (B : Matrix (Fin D) (Fin n₂) K)
          (Lmat : Matrix (Fin D) (Fin D) e.L),
          Lmat * (concatCols A B).map e.emb = concatCols (Lmat * A.map e.emb) (Lmat * B.map e.emb) := fun A B Lmat => by
        ext p j
        obtain ⟨s, rfl⟩ : ∃ s, finSumFinEquiv s = j := ⟨finSumFinEquiv.symm j, finSumFinEquiv.apply_symm_apply j⟩
        cases s with
        | inl a =>
          rw [concatCols_apply_inl, Matrix.mul_apply, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun t _ => by rw [Matrix.map_apply, concatCols_apply_inl, Matrix.map_apply]
        | inr b =>
          rw [concatCols_apply_inr, Matrix.mul_apply, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun t _ => by rw [Matrix.map_apply, concatCols_apply_inr, Matrix.map_apply]
      have hTBQ : T * (G⁻¹ * B_Q.map e.emb) = H * (M_i * B_Q).map e.emb := by
        dsimp only [T]
        calc H * M_i.map e.emb * G * (G⁻¹ * B_Q.map e.emb)
            = H * M_i.map e.emb * (G * G⁻¹) * B_Q.map e.emb := by simp only [Matrix.mul_assoc]
          _ = H * (M_i * B_Q).map e.emb := by
              rw [Matrix.mul_nonsing_inv G hG, Matrix.mul_one, Matrix.mul_assoc, Matrix.map_mul]
      rw [hconcat_map, hconcat_map, ← hTBQ]
      have hBKQ_pos' : 0 < extMaxNorm e.absVal (concatCols (G⁻¹ * (basisMat K_sub).map e.emb) (G⁻¹ * B_Q.map e.emb)) := by
        rwa [← hconcat_map]
      exact nonarch_quotient_contractive hs₁_le hrk_le e.nonarch hw_c hW₁_pos hBK_pos hBKQ_pos' hTK_e
  -- Step 2: Infinite places give eigenvalues `μ v : Fin k → ℝ` via `arch_subquotient_eigs`!
  have harch_exists : ∀ v : InfinitePlace K,
      ∃ μ_v : Fin k → ℝ,
        (∀ t, 0 < μ_v t) ∧
        (archLocalGramDet P.metricF v (concatCols (basisMat W₁) (M_i * B_Q)) /
            archLocalGramDet P.metricF v (basisMat W₁)) *
          (archLocalGramDet P.metricE v (basisMat K_sub) /
            archLocalGramDet P.metricE v (concatCols (basisMat K_sub) B_Q)) =
          ∏ t : Fin k, μ_v t ∧
        (∑ t : Fin k, μ_v t) ≤ frobNormSq (P.archOp v M_i * U_base v) ∧
        ((∀ x : Fin D → ℂ, (star x ⬝ᵥ ((P.archOp v M_i)ᴴ * P.archOp v M_i) *ᵥ x).re ≤ (star x ⬝ᵥ x).re) →
          ∀ t, μ_v t ≤ 1) := by
    intro v
    let W₁_v := P.metricF.archMat v * (basisMat W₁).map v.embedding
    let B_K_v := P.metricE.archMat v * (basisMat K_sub).map v.embedding
    let B_Q_v := P.metricE.archMat v * B_Q.map v.embedding
    let T_v := P.archOp v M_i
    have hconcat_v : ∀ {n₁ n₂ : ℕ} (A : Matrix (Fin D) (Fin n₁) K) (B : Matrix (Fin D) (Fin n₂) K)
        (Lmat : Matrix (Fin D) (Fin D) ℂ),
        Lmat * (concatCols A B).map v.embedding =
          concatCols (Lmat * A.map v.embedding) (Lmat * B.map v.embedding) := fun A B Lmat => by
      ext p j
      obtain ⟨s, rfl⟩ : ∃ s, finSumFinEquiv s = j := ⟨finSumFinEquiv.symm j, finSumFinEquiv.apply_symm_apply j⟩
      cases s with
      | inl a =>
        rw [concatCols_apply_inl, Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun t _ => by rw [Matrix.map_apply, concatCols_apply_inl, Matrix.map_apply]
      | inr b =>
        rw [concatCols_apply_inr, Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun t _ => by rw [Matrix.map_apply, concatCols_apply_inr, Matrix.map_apply]
    have hTBQ_v : T_v * B_Q_v = P.metricF.archMat v * (M_i * B_Q).map v.embedding := by
      dsimp only [T_v, B_Q_v, AdelicPair.archOp, AdelicPair.metricE, AdelicPair.metricF]
      calc P.archH v * M_i.map v.embedding * P.archG v * ((P.archG v)⁻¹ * B_Q.map v.embedding)
          = P.archH v * M_i.map v.embedding * (P.archG v * (P.archG v)⁻¹) * B_Q.map v.embedding := by
            simp only [Matrix.mul_assoc]
        _ = P.archH v * (M_i * B_Q).map v.embedding := by
            rw [Matrix.mul_nonsing_inv _ (P.archG_unit v), Matrix.mul_one, Matrix.mul_assoc, Matrix.map_mul]
    have hTK_v : T_v * B_K_v = W₁_v * X.map v.embedding := by
      dsimp only [T_v, B_K_v, W₁_v, AdelicPair.archOp, AdelicPair.metricE, AdelicPair.metricF]
      calc P.archH v * M_i.map v.embedding * P.archG v * ((P.archG v)⁻¹ * (basisMat K_sub).map v.embedding)
          = P.archH v * M_i.map v.embedding * (P.archG v * (P.archG v)⁻¹) * (basisMat K_sub).map v.embedding := by
            simp only [Matrix.mul_assoc]
        _ = P.archH v * (M_i * basisMat K_sub).map v.embedding := by
            rw [Matrix.mul_nonsing_inv _ (P.archG_unit v), Matrix.mul_one, Matrix.mul_assoc, Matrix.map_mul]
        _ = (P.archH v * (basisMat W₁).map v.embedding) * X.map v.embedding := by
            rw [hTK, Matrix.map_mul, Matrix.mul_assoc]
    have hW₁_inj_v : Function.Injective (Matrix.toLin' W₁_v) :=
      injective_mul_left_of_isUnit (P.metricF.archUnit v) (injective_toLin_map v.embedding (basisMat_injective W₁))
    have hBKQ_inj_v : Function.Injective (Matrix.toLin' (concatCols B_K_v B_Q_v)) := by
      rw [← hconcat_v]
      exact injective_mul_left_of_isUnit (P.metricE.archUnit v) (injective_toLin_map v.embedding hBKQ_inj)
    have hWT_inj_v : Function.Injective (Matrix.toLin' (concatCols W₁_v (T_v * B_Q_v))) := by
      rw [hTBQ_v, ← hconcat_v]
      exact injective_mul_left_of_isUnit (P.metricF.archUnit v) (injective_toLin_map v.embedding hWT_inj)
    obtain ⟨U_K, U_Q, C₁, C₁₂, C₂, μ_v, _, _, _, hUQ_eq, _, hUQ_orth, _, hμ_pos, hμ_prod, hμ_sum, hμ_le1⟩ :=
      arch_subquotient_eigs T_v hW₁_inj_v hBKQ_inj_v hWT_inj_v hTK_v
    -- Factor `U_Q = U_base v * W_orth` with `W_orthᴴ * W_orth = 1`, so `frobNormSq (T_v * U_Q) ≤ frobNormSq (T_v * U_base v)`!
    let Z_mat : Matrix (Fin (Module.finrank K K_sub + k)) (Fin k) ℂ := fun idx j =>
      match finSumFinEquiv.symm idx with
      | Sum.inl a => C₁₂ a j
      | Sum.inr b => C₂ b j
    have hUQ_concat : U_Q = concatCols B_K_v B_Q_v * Z_mat := by
      rw [hUQ_eq]
      ext p j
      rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, Matrix.add_apply,
          Matrix.mul_apply, Matrix.mul_apply]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [concatCols_apply_inl]; dsimp only [Z_mat]; rw [Equiv.symm_apply_apply]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [concatCols_apply_inr]; dsimp only [Z_mat]; rw [Equiv.symm_apply_apply]
    let W_orth : Matrix (Fin (Module.finrank K U)) (Fin k) ℂ :=
      (C_base v)⁻¹ * S.map v.embedding * Z_mat
    have hUQ_factor : U_Q = U_base v * W_orth := by
      rw [hUQ_concat, ← hconcat_v, hS_eq, Matrix.map_mul, ← Matrix.mul_assoc, hU_eq v]
      dsimp only [W_orth]
      calc P.metricE.archMat v * (basisMat U).map v.embedding * S.map v.embedding * Z_mat
          = P.metricE.archMat v * (basisMat U).map v.embedding * (C_base v * (C_base v)⁻¹) *
              S.map v.embedding * Z_mat := by
            rw [Matrix.mul_nonsing_inv _ (hC_unit v), Matrix.mul_one]
        _ = P.metricE.archMat v * (basisMat U).map v.embedding * C_base v *
              ((C_base v)⁻¹ * S.map v.embedding * Z_mat) := by simp only [Matrix.mul_assoc]
    have hW_orth : W_orthᴴ * W_orth = 1 := by
      calc W_orthᴴ * W_orth = W_orthᴴ * ((U_base v)ᴴ * U_base v) * W_orth := by
            rw [hU_orth v, Matrix.mul_one]
        _ = (U_base v * W_orth)ᴴ * (U_base v * W_orth) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [← hUQ_factor, hUQ_orth]
    have hμ_sum_base : ∑ t : Fin k, μ_v t ≤ frobNormSq (T_v * U_base v) := by
      calc ∑ t : Fin k, μ_v t ≤ frobNormSq (T_v * U_Q) := hμ_sum
        _ = frobNormSq ((T_v * U_base v) * W_orth) := by rw [hUQ_factor, Matrix.mul_assoc]
        _ ≤ frobNormSq (T_v * U_base v) := frobNormSq_mul_orthonormal_le _ hW_orth
    have hμ_prod' : (archLocalGramDet P.metricF v (concatCols (basisMat W₁) (M_i * B_Q)) /
            archLocalGramDet P.metricF v (basisMat W₁)) *
          (archLocalGramDet P.metricE v (basisMat K_sub) /
            archLocalGramDet P.metricE v (concatCols (basisMat K_sub) B_Q)) =
          ∏ t : Fin k, μ_v t := by
      unfold archLocalGramDet
      rw [hconcat_v, hconcat_v, ← hTBQ_v]
      exact hμ_prod
    exact ⟨μ_v, hμ_pos, hμ_prod', hμ_sum_base, hμ_le1⟩
  choose μ hμ_pos hμ_prod hμ_sum hμ_le1 using harch_exists
  refine ⟨μ, hμ_pos, hμ_sum, hμ_le1, ?_⟩
  -- Step 3: Combine infinite and finite log inequalities into the Arakelov degree inequality!
  rw [deg_eq_of_basis P.metricF hWT_inj hWT_range,
      deg_eq_of_basis P.metricF (basisMat_injective W₁) (basisMat_range W₁),
      deg_eq_of_basis P.metricE hBKQ_inj hBKQ_range,
      deg_eq_of_basis P.metricE (basisMat_injective K_sub) (basisMat_range K_sub)]
  unfold degOfMat
  -- Archimedean part is an EXACT equality!
  have harch_eq :
      (∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet P.metricF v (concatCols (basisMat W₁) (M_i * B_Q)))) -
      (∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet P.metricF v (basisMat W₁))) -
      ((∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet P.metricE v (concatCols (basisMat K_sub) B_Q))) -
       (∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet P.metricE v (basisMat K_sub)))) =
      ∑ v : InfinitePlace K, infWeight v * (-(1 / 2 : ℝ) * ∑ t : Fin k, Real.log (μ v t)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hlog := congrArg Real.log (hμ_prod v)
    have h1 := archLocalGramDet_pos P.metricF v hWT_inj
    have h2 := archLocalGramDet_pos P.metricF v (basisMat_injective W₁)
    have h3 := archLocalGramDet_pos P.metricE v (basisMat_injective K_sub)
    have h4 := archLocalGramDet_pos P.metricE v hBKQ_inj
    rw [Real.log_mul (div_pos h1 h2).ne' (div_pos h3 h4).ne',
        Real.log_div h1.ne' h2.ne', Real.log_div h3.ne' h4.ne',
        Real.log_prod (fun t _ => (hμ_pos v t).ne')] at hlog
    have hmul := congrArg (-(1 / 2 : ℝ) * infWeight v * ·) hlog
    linarith
  -- Finite part is `≥ 0`!
  have hfin_ge :
      (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm P.metricF w (concatCols (basisMat W₁) (M_i * B_Q)))) -
      (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm P.metricF w (basisMat W₁))) ≥
      (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm P.metricE w (concatCols (basisMat K_sub) B_Q))) -
      (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm P.metricE w (basisMat K_sub))) := by
    have hs1 := finWeight_log_finLocalExtNorm_finite_support P.metricF hWT_inj
    have hs2 := finWeight_log_finLocalExtNorm_finite_support P.metricF (basisMat_injective W₁)
    have hs3 := finWeight_log_finLocalExtNorm_finite_support P.metricE hBKQ_inj
    have hs4 := finWeight_log_finLocalExtNorm_finite_support P.metricE (basisMat_injective K_sub)
    let S := (hs1.union (hs2.union (hs3.union hs4))).toFinset
    have hsub1 : Function.support (fun w : FinitePlace K => -finWeight K * Real.log (finLocalExtNorm P.metricF w (concatCols (basisMat W₁) (M_i * B_Q)))) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inl hw)
    have hsub2 : Function.support (fun w : FinitePlace K => -finWeight K * Real.log (finLocalExtNorm P.metricF w (basisMat W₁))) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inr (Or.inl hw))
    have hsub3 : Function.support (fun w : FinitePlace K => -finWeight K * Real.log (finLocalExtNorm P.metricE w (concatCols (basisMat K_sub) B_Q))) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inr (Or.inr (Or.inl hw)))
    have hsub4 : Function.support (fun w : FinitePlace K => -finWeight K * Real.log (finLocalExtNorm P.metricE w (basisMat K_sub))) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inr (Or.inr (Or.inr hw)))
    rw [finsum_eq_sum_of_support_subset _ hsub1, finsum_eq_sum_of_support_subset _ hsub2,
        finsum_eq_sum_of_support_subset _ hsub3, finsum_eq_sum_of_support_subset _ hsub4,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h1 := finLocalExtNorm_pos P.metricF w hWT_inj
    have h2 := finLocalExtNorm_pos P.metricF w (basisMat_injective W₁)
    have h3 := finLocalExtNorm_pos P.metricE w hBKQ_inj
    have h4 := finLocalExtNorm_pos P.metricE w (basisMat_injective K_sub)
    have hlog := Real.log_le_log (mul_pos h1 h4) (hfin_le w)
    rw [Real.log_mul h1.ne' h4.ne', Real.log_mul h2.ne' h3.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (finWeight_nonneg K)
    linarith
  linarith

end SubquotientStep

section Cases123

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

/-- Elementary telescoping sum over `Fin n`. -/
lemma fin_sum_sub_telescope : ∀ {n : ℕ} (f : Fin (n + 1) → ℝ),
    ∑ j : Fin n, (f j.succ - f j.castSucc) = f ⟨n, Nat.lt_succ_self n⟩ - f 0
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ => by rw [Fin.succ_castSucc]
    rw [hcongr, fin_sum_sub_telescope (fun i : Fin (n + 1) => f i.castSucc)]
    have h1 : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc = (Fin.last n).castSucc := rfl
    have h2 : (Fin.last n).succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := rfl
    rw [h1, h2, Fin.castSucc_zero]; ring

/-- **Unified HN Slope Master Bound (Case 1 + Positivity)**:
For ANY full tuple `M : ι → M_D(K)` (`D ≥ 1`), ANY finite-contractive and vertically-contractive
`P : AdelicPair K D`, and ANY HN filtration `hn : HNFiltration P.metricE`, letting
`j0 := ⟨0, hn.p_pos hD⟩`, `r₁ := finrank (hn.sub j0.succ)`, `s₁ := finrank (imageSpan M (hn.sub j0.succ))`:
`((s₁ : ℝ) / 2) * Real.log ((s₁ : ℝ) / (r₁ : ℝ)) ≤ deg P.metricF ⊤ - deg P.metricE ⊤`! -/
theorem hn_master_lower_bound (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M)
    (P : AdelicPair K D) (hfin : P.IsFinContractive M) (hvert : P.IsVertContractive M)
    (hn : HNFiltration P.metricE) :
    let j0 : Fin hn.p := ⟨0, hn.p_pos hD⟩
    let r₁ : ℕ := Module.finrank K (hn.sub j0.succ)
    let s₁ : ℕ := Module.finrank K (imageSpan M (hn.sub j0.succ))
    ((s₁ : ℝ) / 2) * Real.log ((s₁ : ℝ) / (r₁ : ℝ)) ≤ deg P.metricF ⊤ - deg P.metricE ⊤ := by
  intro j0 r₁ s₁
  let m := Fintype.card ι
  let ord : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let W : Fin (hn.p + 1) → Submodule K (Fin D → K) := fun j => imageSpan M (hn.sub j)
  have hW_bot : W 0 = ⊥ := by
    dsimp only [W]; rw [hn.bot_eq]; simp [imageSpan]
  have hW_top : W ⟨hn.p, Nat.lt_succ_self hn.p⟩ = ⊤ := by
    dsimp only [W]; rw [hn.top_eq]
    have hge : D ≤ Module.finrank K (imageSpan M ⊤) := by
      have h := hfull ⊤
      rwa [finrank_top, Module.finrank_pi, Fintype.card_fin] at h
    have hle : Module.finrank K (imageSpan M ⊤) ≤ Module.finrank K (Fin D → K) := Submodule.finrank_le _
    exact Submodule.eq_top_of_finrank_eq (le_antisymm hle (by rw [Module.finrank_pi, Fintype.card_fin]; exact hge))
  -- Define intermediate spaces `W_step j ℓ` for each layer `j : Fin hn.p` and `ℓ : Fin (m + 1)`.
  let W_step (j : Fin hn.p) (ℓ : Fin (m + 1)) : Submodule K (Fin D → K) :=
    W j.castSucc ⊔ ⨆ (a : Fin m) (_ : a.1 < ℓ.1), Submodule.map (Matrix.toLin' (M (ord a))) (hn.sub j.succ)
  have hW_step_zero : ∀ j : Fin hn.p, W_step j 0 = W j.castSucc := fun j => by
    dsimp only [W_step]
    have hbot : (⨆ (a : Fin m) (_ : a.1 < (0 : Fin (m + 1)).1),
        Submodule.map (Matrix.toLin' (M (ord a))) (hn.sub j.succ)) = ⊥ := by
      simp
    rw [hbot, sup_bot_eq]
  have hW_step_last : ∀ j : Fin hn.p, W_step j ⟨m, Nat.lt_succ_self m⟩ = W j.succ := fun j => by
    dsimp only [W_step, W, imageSpan]
    apply le_antisymm
    · refine sup_le ?_ ?_
      · exact iSup_mono fun i => Submodule.map_mono (hn.strictMono Fin.castSucc_lt_succ).le
      · refine iSup_le fun a => iSup_le fun _ => le_iSup (fun i => Submodule.map (Matrix.toLin' (M i)) (hn.sub j.succ)) (ord a)
    · refine iSup_le fun i => le_trans ?_ le_sup_right
      have h1 : Submodule.map (Matrix.toLin' (M (ord (ord.symm i)))) (hn.sub j.succ) ≤
          ⨆ (a : Fin m) (_ : a.1 < m), Submodule.map (Matrix.toLin' (M (ord a))) (hn.sub j.succ) :=
        le_iSup₂ (f := fun (a : Fin m) (_ : a.1 < m) => Submodule.map (Matrix.toLin' (M (ord a))) (hn.sub j.succ))
          (ord.symm i) (ord.symm i).2
      rwa [Equiv.apply_symm_apply] at h1
  have hW_step_succ : ∀ (j : Fin hn.p) (ℓ : Fin m),
      W_step j ℓ.succ = W_step j ℓ.castSucc ⊔ Submodule.map (Matrix.toLin' (M (ord ℓ))) (hn.sub j.succ) := fun j ℓ => by
    dsimp only [W_step]
    apply le_antisymm
    · refine sup_le (le_trans le_sup_left le_sup_left) (iSup_le fun a => iSup_le fun ha => ?_)
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
      · refine le_trans ?_ (le_trans le_sup_right le_sup_left)
        exact le_iSup₂ (f := fun (a : Fin m) (_ : a.1 < ℓ.1) =>
          Submodule.map (Matrix.toLin' (M (ord a))) (hn.sub j.succ)) a hlt
      · have : a = ℓ := Fin.ext heq
        subst this; exact le_sup_right
    · refine sup_le (sup_le le_sup_left (iSup_le fun a => iSup_le fun ha => ?_)) ?_
      · refine le_trans ?_ le_sup_right
        exact le_iSup₂ (f := fun (a : Fin m) (_ : a.1 < ℓ.1 + 1) =>
          Submodule.map (Matrix.toLin' (M (ord a))) (hn.sub j.succ)) a (Nat.lt_succ_of_lt ha)
      · refine le_trans ?_ le_sup_right
        exact le_iSup₂ (f := fun (a : Fin m) (_ : a.1 < ℓ.1 + 1) =>
          Submodule.map (Matrix.toLin' (M (ord a))) (hn.sub j.succ)) ℓ (Nat.lt_succ_self ℓ.1)
  -- Helper: orthonormal basis of `P.metricE.archMat v * (basisMat U).map v.embedding` for any `U`!
  have hex_orth : ∀ (U : Submodule K (Fin D → K)),
      ∃ (U_base : InfinitePlace K → Matrix (Fin D) (Fin (Module.finrank K U)) ℂ)
        (C_base : InfinitePlace K → Matrix (Fin (Module.finrank K U)) (Fin (Module.finrank K U)) ℂ),
        (∀ v, IsUnit (C_base v).det) ∧
        (∀ v, U_base v = P.metricE.archMat v * (basisMat U).map v.embedding * C_base v) ∧
        (∀ v, (U_base v)ᴴ * U_base v = 1) := fun U => by
    have h1 : ∀ v : InfinitePlace K,
        ∃ C : Matrix (Fin (Module.finrank K U)) (Fin (Module.finrank K U)) ℂ,
          IsUnit C.det ∧
          (P.metricE.archMat v * (basisMat U).map v.embedding * C)ᴴ *
            (P.metricE.archMat v * (basisMat U).map v.embedding * C) = 1 := fun v => by
      have hinj := injective_mul_left_of_isUnit (P.metricE.archUnit v)
        (injective_toLin_map v.embedding (basisMat_injective U))
      obtain ⟨C, hC, horth, _, _⟩ := exists_orthonormal_basis_cols hinj
      exact ⟨C, hC, horth⟩
    choose C_base hC_unit hC_orth using h1
    exact ⟨fun v => P.metricE.archMat v * (basisMat U).map v.embedding * C_base v, C_base, hC_unit, fun _ => rfl, hC_orth⟩
  -- Layer-by-layer lower bound:
  -- For EVERY `j : Fin hn.p`, `deg_F (W j.succ) - deg_F (W j.castSucc) ≥ hn.slope_val j * (dim W j.succ - dim W j.castSucc)`!
  -- AND for `j = j0`, we ALSO get the extra penalty `+ (s₁ / 2) * log (s₁ / r₁)`!
  have hlayer_ge : ∀ j : Fin hn.p,
      hn.slope_val j * ((Module.finrank K (W j.succ) : ℝ) - (Module.finrank K (W j.castSucc) : ℝ)) +
        (if j = j0 then ((s₁ : ℝ) / 2) * Real.log ((s₁ : ℝ) / (r₁ : ℝ)) else 0) ≤
      deg P.metricF (W j.succ) - deg P.metricF (W j.castSucc) := by
    intro j
    obtain ⟨U_base, C_base, hC_unit, hU_eq, hU_orth⟩ := hex_orth (hn.sub j.succ)
    -- Apply `subquotient_deg_step` to each slice `ℓ : Fin m`!
    have hstep_ex : ∀ ℓ : Fin m,
        let k_ℓ := Module.finrank K (W_step j ℓ.succ) - Module.finrank K (W_step j ℓ.castSucc)
        ∃ μ_ℓ : InfinitePlace K → Fin k_ℓ → ℝ,
          (∀ v t, 0 < μ_ℓ v t) ∧
          (∀ v, ∑ t : Fin k_ℓ, μ_ℓ v t ≤ frobNormSq (P.archOp v (M (ord ℓ)) * U_base v)) ∧
          (∀ v t, μ_ℓ v t ≤ 1) ∧
          deg P.metricF (W_step j ℓ.succ) - deg P.metricF (W_step j ℓ.castSucc) ≥
            hn.slope_val j * (k_ℓ : ℝ) +
              ∑ v : InfinitePlace K, infWeight v * (-(1 / 2 : ℝ) * ∑ t : Fin k_ℓ, Real.log (μ_ℓ v t)) := by
      intro ℓ
      have hraw := subquotient_deg_step P (M (ord ℓ)) (hfin (ord ℓ))
        (W_step j ℓ.castSucc) (hn.sub j.succ) U_base C_base hC_unit hU_eq hU_orth
      rw [← hW_step_succ j ℓ] at hraw
      obtain ⟨μ_ℓ, hμ_pos, hμ_sum, hμ_le1, hdeg_step⟩ := hraw
      let K_sub := hn.sub j.succ ⊓ Submodule.comap (Matrix.toLin' (M (ord ℓ))) (W_step j ℓ.castSucc)
      have hK_lo : hn.sub j.castSucc ≤ K_sub := by
        refine le_inf (hn.strictMono Fin.castSucc_lt_succ).le ?_
        intro x hx
        change Matrix.toLin' (M (ord ℓ)) x ∈ W_step j ℓ.castSucc
        refine Submodule.mem_sup_left ?_
        have hm : Matrix.toLin' (M (ord ℓ)) x ∈ Submodule.map (Matrix.toLin' (M (ord ℓ))) (hn.sub j.castSucc) :=
          ⟨x, hx, rfl⟩
        exact le_iSup (fun i => Submodule.map (Matrix.toLin' (M i)) (hn.sub j.castSucc)) (ord ℓ) hm
      have hK_hi : K_sub ≤ hn.sub j.succ := inf_le_left
      have hsemi := hn.layer_semistable j K_sub hK_lo hK_hi
      -- `finrank (hn.sub j.succ) - finrank K_sub = finrank (W_step j ℓ.succ) - finrank (W_step j ℓ.castSucc)`!
      obtain ⟨_, _, _, hk_eq, _, _, _, _, _, _, _, _⟩ :=
        exists_subquotient_bases (M (ord ℓ)) (W_step j ℓ.castSucc) (hn.sub j.succ)
      rw [← hW_step_succ j ℓ] at hk_eq
      have hdim_cast : (Module.finrank K (hn.sub j.succ) : ℝ) - (Module.finrank K K_sub : ℝ) =
          ((Module.finrank K (W_step j ℓ.succ) - Module.finrank K (W_step j ℓ.castSucc) : ℕ) : ℝ) := by
        have hle : Module.finrank K K_sub ≤ Module.finrank K (hn.sub j.succ) := Submodule.finrank_mono hK_hi
        rw [hk_eq, Nat.cast_sub hle]
      rw [hdim_cast] at hsemi
      refine ⟨μ_ℓ, hμ_pos, hμ_sum, fun v t => hμ_le1 v (P.archOp_contractive_of_vert hvert v (ord ℓ)) t, ?_⟩
      linarith
    choose μ hμ_pos hμ_sum hμ_le1 hstep_deg using hstep_ex
    -- Telescope over `ℓ : Fin m`!
    have htele_deg : deg P.metricF (W j.succ) - deg P.metricF (W j.castSucc) =
        ∑ ℓ : Fin m, (deg P.metricF (W_step j ℓ.succ) - deg P.metricF (W_step j ℓ.castSucc)) := by
      rw [← hW_step_last j, ← hW_step_zero j]
      exact (fin_sum_sub_telescope (fun ℓ : Fin (m + 1) => deg P.metricF (W_step j ℓ))).symm
    have hmono_step : ∀ ℓ : Fin m, Module.finrank K (W_step j ℓ.castSucc) ≤ Module.finrank K (W_step j ℓ.succ) := fun ℓ =>
      Submodule.finrank_mono (by rw [hW_step_succ j ℓ]; exact le_sup_left)
    have htele_dim : (Module.finrank K (W j.succ) : ℝ) - (Module.finrank K (W j.castSucc) : ℝ) =
        ∑ ℓ : Fin m, ((Module.finrank K (W_step j ℓ.succ) - Module.finrank K (W_step j ℓ.castSucc) : ℕ) : ℝ) := by
      rw [← hW_step_last j, ← hW_step_zero j]
      have h1 := (fin_sum_sub_telescope (fun ℓ : Fin (m + 1) => (Module.finrank K (W_step j ℓ) : ℝ))).symm
      rw [h1]
      exact Finset.sum_congr rfl fun ℓ _ => (Nat.cast_sub (hmono_step ℓ)).symm
    have hsum_deg :
        hn.slope_val j * ((Module.finrank K (W j.succ) : ℝ) - (Module.finrank K (W j.castSucc) : ℝ)) +
        ∑ v : InfinitePlace K, infWeight v *
          (-(1 / 2 : ℝ) * ∑ ℓ : Fin m, ∑ t : Fin (Module.finrank K (W_step j ℓ.succ) - Module.finrank K (W_step j ℓ.castSucc)),
            Real.log (μ ℓ v t)) ≤
        deg P.metricF (W j.succ) - deg P.metricF (W j.castSucc) := by
      rw [htele_deg, htele_dim, Finset.mul_sum]
      have hswap : ∑ ℓ : Fin m, ∑ v : InfinitePlace K,
          infWeight v * (-(1 / 2 : ℝ) * ∑ t, Real.log (μ ℓ v t)) =
          ∑ v : InfinitePlace K, infWeight v * (-(1 / 2 : ℝ) * ∑ ℓ : Fin m, ∑ t, Real.log (μ ℓ v t)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [← hswap, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun ℓ _ => hstep_deg ℓ
    split_ifs with hj0
    · -- `j = j0`: lower bound the archimedean penalty at each `v` by `(s₁ / 2) * log (s₁ / r₁)` via `am_gm_log_sum`!
      subst hj0
      have hcard_sum : ∑ ℓ : Fin m, (Module.finrank K (W_step j0 ℓ.succ) - Module.finrank K (W_step j0 ℓ.castSucc)) = s₁ := by
        have h1 : (∑ ℓ : Fin m, ((Module.finrank K (W_step j0 ℓ.succ) - Module.finrank K (W_step j0 ℓ.castSucc) : ℕ) : ℝ)) = (s₁ : ℝ) := by
          rw [← htele_dim]
          have hW0 : W j0.castSucc = ⊥ := hW_bot
          rw [hW0, finrank_bot]; simp [s₁, W]
        exact_mod_cast h1
      have hr₁_pos : 0 < r₁ := by
        have hlt := Submodule.finrank_lt_finrank_of_lt (hn.strictMono (Fin.castSucc_lt_succ (i := j0)))
        have h0 : hn.sub j0.castSucc = ⊥ := hn.bot_eq
        rw [h0, finrank_bot] at hlt
        exact hlt
      have hs₁_ge : r₁ ≤ s₁ := hfull (hn.sub j0.succ)
      have hs₁_pos : 0 < s₁ := lt_of_lt_of_le hr₁_pos hs₁_ge
      have hpen_v : ∀ v : InfinitePlace K,
          ((s₁ : ℝ) / 2) * Real.log ((s₁ : ℝ) / (r₁ : ℝ)) ≤
            -(1 / 2 : ℝ) * ∑ ℓ : Fin m, ∑ t : Fin (Module.finrank K (W_step j0 ℓ.succ) - Module.finrank K (W_step j0 ℓ.castSucc)),
              Real.log (μ ℓ v t) := by
        intro v
        let Idx := Σ ℓ : Fin m, Fin (Module.finrank K (W_step j0 ℓ.succ) - Module.finrank K (W_step j0 ℓ.castSucc))
        have hcard_Idx : Fintype.card Idx = s₁ := by
          simp only [Idx, Fintype.card_sigma, Fintype.card_fin]
          exact hcard_sum
        have hne_Idx : (Finset.univ : Finset Idx).Nonempty := by
          rw [Finset.univ_nonempty_iff]
          exact Fintype.card_pos_iff.mp (by rw [hcard_Idx]; exact hs₁_pos)
        let a : Idx → ℝ := fun ⟨ℓ, t⟩ => μ ℓ v t
        have ha_pos : ∀ x ∈ (Finset.univ : Finset Idx), 0 < a x := fun ⟨ℓ, t⟩ _ => hμ_pos ℓ v t
        have hsum_a : ∑ x : Idx, a x ≤ (r₁ : ℝ) := by
          rw [Fintype.sum_sigma]
          calc ∑ ℓ : Fin m, ∑ t, μ ℓ v t
              ≤ ∑ ℓ : Fin m, frobNormSq (P.archOp v (M (ord ℓ)) * U_base v) :=
                Finset.sum_le_sum fun ℓ _ => hμ_sum ℓ v
            _ = ∑ i : ι, frobNormSq (P.archOp v (M i) * U_base v) :=
                Equiv.sum_comp ord (fun i => frobNormSq (P.archOp v (M i) * U_base v))
            _ ≤ (r₁ : ℝ) := sum_frobNormSq_orth_le_rank (fun i => P.archOp v (M i)) (hvert v) (hU_orth v)
        have hlog := am_gm_log_sum Finset.univ hne_Idx a ha_pos (Nat.cast_pos.mpr hr₁_pos) hsum_a
        have hcard_R : ((Finset.univ : Finset Idx).card : ℝ) = (s₁ : ℝ) := by
          rw [Finset.card_univ, hcard_Idx]
        rw [hcard_R, Fintype.sum_sigma] at hlog
        exact hlog
      have hpen_tot : ((s₁ : ℝ) / 2) * Real.log ((s₁ : ℝ) / (r₁ : ℝ)) ≤
          ∑ v : InfinitePlace K, infWeight v *
            (-(1 / 2 : ℝ) * ∑ ℓ : Fin m, ∑ t, Real.log (μ ℓ v t)) := by
        calc ((s₁ : ℝ) / 2) * Real.log ((s₁ : ℝ) / (r₁ : ℝ))
            = (∑ v : InfinitePlace K, infWeight v) * (((s₁ : ℝ) / 2) * Real.log ((s₁ : ℝ) / (r₁ : ℝ))) := by
              rw [sum_infWeight_eq_one, one_mul]
          _ = ∑ v : InfinitePlace K, infWeight v * (((s₁ : ℝ) / 2) * Real.log ((s₁ : ℝ) / (r₁ : ℝ))) :=
              Finset.sum_mul _ _ _
          _ ≤ ∑ v : InfinitePlace K, infWeight v *
                (-(1 / 2 : ℝ) * ∑ ℓ : Fin m, ∑ t, Real.log (μ ℓ v t)) :=
              Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hpen_v v) (infWeight_nonneg v)
      linarith
    · -- `j ≠ j0`: every `μ ℓ v t ≤ 1`, so `-(1/2) * log (μ ℓ v t) ≥ 0`!
      rw [add_zero]
      have hpen_nn : 0 ≤ ∑ v : InfinitePlace K, infWeight v *
          (-(1 / 2 : ℝ) * ∑ ℓ : Fin m, ∑ t, Real.log (μ ℓ v t)) := by
        refine Finset.sum_nonneg fun v _ => mul_nonneg (infWeight_nonneg v) ?_
        have hsum_le0 : ∑ ℓ : Fin m, ∑ t, Real.log (μ ℓ v t) ≤ 0 :=
          Finset.sum_nonpos fun ℓ _ => Finset.sum_nonpos fun t _ =>
            Real.log_nonpos (hμ_pos ℓ v t).le (hμ_le1 ℓ v t)
        linarith
      linarith
  -- Sum `hlayer_ge` over all `j : Fin hn.p` and apply `summation_by_parts_nonneg`!
  have hF_tot : deg P.metricF ⊤ =
      ∑ j : Fin hn.p, (deg P.metricF (W j.succ) - deg P.metricF (W j.castSucc)) := by
    rw [← hW_top, ← sub_zero (deg P.metricF (W ⟨hn.p, _⟩)), ← deg_bot P.metricF, ← hW_bot]
    exact (fin_sum_sub_telescope (fun j : Fin (hn.p + 1) => deg P.metricF (W j))).symm
  have hE_tot : deg P.metricE ⊤ =
      ∑ j : Fin hn.p, hn.slope_val j *
        ((Module.finrank K (hn.sub j.succ) : ℝ) - (Module.finrank K (hn.sub j.castSucc) : ℝ)) := by
    have htele : deg P.metricE ⊤ =
        ∑ j : Fin hn.p, (deg P.metricE (hn.sub j.succ) - deg P.metricE (hn.sub j.castSucc)) := by
      rw [← hn.top_eq, ← sub_zero (deg P.metricE (hn.sub ⟨hn.p, _⟩)), ← deg_bot P.metricE, ← hn.bot_eq]
      exact (fin_sum_sub_telescope (fun j : Fin (hn.p + 1) => deg P.metricE (hn.sub j))).symm
    rw [htele]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : (0 : ℝ) < (Module.finrank K (hn.sub j.succ) : ℝ) - (Module.finrank K (hn.sub j.castSucc) : ℝ) := by
      have := Submodule.finrank_lt_finrank_of_lt (hn.strictMono (Fin.castSucc_lt_succ (i := j)))
      have : (Module.finrank K (hn.sub j.castSucc) : ℝ) < (Module.finrank K (hn.sub j.succ) : ℝ) := by exact_mod_cast this
      linarith
    rw [hn.slope_eq j, quotSlope]
    field_simp [hd.ne']
  have hsum_all := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin hn.p))) => hlayer_ge j
  rw [← hF_tot, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j0, if_pos (Finset.mem_univ j0)] at hsum_all
  -- Summation by parts: `∑ j, a_j (dim W_{j+1} - dim W_j) ≥ ∑ j, a_j (dim E_{j+1} - dim E_j)`!
  let R_fn : ℕ → ℝ := fun k => if hk : k < hn.p + 1 then (Module.finrank K (hn.sub ⟨k, hk⟩) : ℝ) else 0
  let S_fn : ℕ → ℝ := fun k => if hk : k < hn.p + 1 then (Module.finrank K (W ⟨k, hk⟩) : ℝ) else 0
  let a_fn : ℕ → ℝ := fun k => if hk : k < hn.p then hn.slope_val ⟨k, hk⟩ else 0
  have hsbp := summation_by_parts_nonneg hn.p R_fn S_fn a_fn
    (by dsimp only [R_fn]; rw [dif_pos (Nat.zero_lt_succ _)]; change (Module.finrank K (hn.sub 0) : ℝ) = 0; rw [hn.bot_eq, finrank_bot]; simp)
    (by dsimp only [S_fn]; rw [dif_pos (Nat.zero_lt_succ _)]; change (Module.finrank K (W 0) : ℝ) = 0; rw [hW_bot, finrank_bot]; simp)
    (by dsimp only [R_fn, S_fn]; rw [dif_pos (Nat.lt_succ_self _), dif_pos (Nat.lt_succ_self _), hn.top_eq, hW_top])
    (fun k hk => by
      dsimp only [R_fn, S_fn]
      rw [dif_pos (Nat.lt_succ_of_lt hk), dif_pos (Nat.lt_succ_of_lt hk)]
      exact_mod_cast hfull (hn.sub ⟨k, Nat.lt_succ_of_lt hk⟩))
    (fun k hk => by
      dsimp only [a_fn]
      rw [dif_pos hk, dif_pos (by omega)]
      exact (hn.slope_antitone ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by change k < k + 1; omega)).le)
  have hR_sum : ∑ k ∈ Finset.range hn.p, (R_fn (k + 1) - R_fn k) * a_fn k = deg P.metricE ⊤ := by
    rw [hE_tot, ← Fin.sum_univ_eq_sum_range (fun k => (R_fn (k + 1) - R_fn k) * a_fn k) hn.p]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [R_fn, a_fn]
    rw [dif_pos j.2, dif_pos (Nat.succ_lt_succ j.2), dif_pos (Nat.lt_succ_of_lt j.2)]
    have h1 : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (hn.p + 1)) = j.succ := rfl
    have h2 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (hn.p + 1)) = j.castSucc := rfl
    have h3 : (⟨j.1, j.2⟩ : Fin hn.p) = j := rfl
    rw [h1, h2, h3]; ring
  have hS_sum : ∑ k ∈ Finset.range hn.p, (S_fn (k + 1) - S_fn k) * a_fn k =
      ∑ j : Fin hn.p, hn.slope_val j * ((Module.finrank K (W j.succ) : ℝ) - (Module.finrank K (W j.castSucc) : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => (S_fn (k + 1) - S_fn k) * a_fn k) hn.p]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [S_fn, a_fn]
    rw [dif_pos j.2, dif_pos (Nat.succ_lt_succ j.2), dif_pos (Nat.lt_succ_of_lt j.2)]
    have h1 : (⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ : Fin (hn.p + 1)) = j.succ := rfl
    have h2 : (⟨j.1, Nat.lt_succ_of_lt j.2⟩ : Fin (hn.p + 1)) = j.castSucc := rfl
    have h3 : (⟨j.1, j.2⟩ : Fin hn.p) = j := rfl
    rw [h1, h2, h3]; ring
  rw [hR_sum, hS_sum] at hsbp
  linarith

/-- **Positivity (no free-group lifts!)**: for ANY full tuple `M` (`D ≥ 1`) and ANY finite-contractive,
vertically-contractive `P : AdelicPair K D`, `0 ≤ deg P.metricF ⊤ - deg P.metricE ⊤`. -/
theorem deg_diff_nonneg_of_isFull (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M)
    (P : AdelicPair K D) (hfin : P.IsFinContractive M) (hvert : P.IsVertContractive M) :
    0 ≤ deg P.metricF ⊤ - deg P.metricE ⊤ := by
  obtain ⟨hn⟩ := exists_hn_filtration hD P.metricE
  have hmaster := hn_master_lower_bound hD hfull P hfin hvert hn
  let j0 : Fin hn.p := ⟨0, hn.p_pos hD⟩
  let r₁ := Module.finrank K (hn.sub j0.succ)
  let s₁ := Module.finrank K (imageSpan M (hn.sub j0.succ))
  have hr₁_pos : 0 < r₁ := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (hn.strictMono (Fin.castSucc_lt_succ (i := j0)))
    have h0 : hn.sub j0.castSucc = ⊥ := hn.bot_eq
    rw [h0, finrank_bot] at hlt; exact hlt
  have hs₁_ge : r₁ ≤ s₁ := hfull (hn.sub j0.succ)
  have hpen_nn : 0 ≤ ((s₁ : ℝ) / 2) * Real.log ((s₁ : ℝ) / (r₁ : ℝ)) := by
    refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    exact (one_le_div (Nat.cast_pos.mpr hr₁_pos)).mpr (by exact_mod_cast hs₁_ge)
  exact hpen_nn.trans hmaster

/-- **Case 1 (Unstable Source)**: if `M` is strictly full (`D ≥ 2`), `P` is finite- and
vertically-contractive, and `¬ IsSemistable P.metricE`, then
`1 / 2 < deg P.metricF ⊤ - deg P.metricE ⊤`! -/
theorem unstable_source_bound (hD : 2 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M)
    (P : AdelicPair K D) (hfin : P.IsFinContractive M) (hvert : P.IsVertContractive M)
    (hunst : ¬ IsSemistable P.metricE) :
    (1 / 2 : ℝ) < deg P.metricF ⊤ - deg P.metricE ⊤ := by
  have hD1 : 1 ≤ D := by omega
  obtain ⟨hn⟩ := exists_hn_filtration hD1 P.metricE
  have hmaster := hn_master_lower_bound hD1 hstrict.1 P hfin hvert hn
  let j0 : Fin hn.p := ⟨0, hn.p_pos hD1⟩
  let r₁ := Module.finrank K (hn.sub j0.succ)
  let s₁ := Module.finrank K (imageSpan M (hn.sub j0.succ))
  have hp_gt1 : 1 < hn.p := by
    have hge := hn.p_pos hD1
    have hne : hn.p ≠ 1 := fun h1 => hunst (hn.isSemistable_iff.mp h1)
    omega
  have hr₁_pos : 1 ≤ r₁ := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (hn.strictMono (Fin.castSucc_lt_succ (i := j0)))
    have h0 : hn.sub j0.castSucc = ⊥ := hn.bot_eq
    rw [h0, finrank_bot] at hlt; omega
  have hr₁_lt : r₁ < D := by
    have h1_lt : j0.succ < ⟨hn.p, Nat.lt_succ_self hn.p⟩ := by
      change 1 < hn.p; exact hp_gt1
    have hlt := Submodule.finrank_lt_finrank_of_lt (hn.strictMono h1_lt)
    rw [hn.top_eq, finrank_top, Module.finrank_pi, Fintype.card_fin] at hlt
    exact hlt
  have hne_bot : hn.sub j0.succ ≠ ⊥ := fun hbot => by
    have : r₁ = 0 := by dsimp only [r₁]; rw [hbot, finrank_bot]
    omega
  have hne_top : hn.sub j0.succ ≠ ⊤ := fun htop => by
    have : r₁ = D := by dsimp only [r₁]; rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
    omega
  have hs₁_ge : r₁ + 1 ≤ s₁ := hstrict.2 (hn.sub j0.succ) hne_bot hne_top
  have h1 : (1 / 2 : ℝ) < (((r₁ + 1 : ℕ) : ℝ) / 2) * Real.log (((r₁ + 1 : ℕ) : ℝ) / (r₁ : ℝ)) :=
    half_lt_unstable_penalty r₁ hr₁_pos
  have h2 : (((r₁ + 1 : ℕ) : ℝ) / 2) * Real.log (((r₁ + 1 : ℕ) : ℝ) / (r₁ : ℝ)) ≤
      ((s₁ : ℝ) / 2) * Real.log ((s₁ : ℝ) / (r₁ : ℝ)) :=
    unstable_penalty_mono_s hr₁_pos hs₁_ge
  linarith

/-- **Case 2 (Unstable Target)**: via `P.dual` and `isStrictlyFull_transpose_of_isStrictlyFull`, if `M` is
strictly full (`D ≥ 2`), `P` is finite- and horizontally-contractive, and `¬ IsSemistable P.metricF`,
then `1 / 2 < deg P.metricF ⊤ - deg P.metricE ⊤`! -/
theorem unstable_target_bound (hD : 2 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M)
    (P : AdelicPair K D) (hfin : P.IsFinContractive M) (hhoriz : P.IsHorizContractive M)
    (hunst : ¬ IsSemistable P.metricF) :
    (1 / 2 : ℝ) < deg P.metricF ⊤ - deg P.metricE ⊤ := by
  have hstrict_T : IsStrictlyFull (fun i => (M i)ᵀ) :=
    isStrictlyFull_transpose_of_isStrictlyFull hstrict
  have hfin_T := P.dual_isFinContractive hfin
  have hvert_T := P.dual_isVertContractive hhoriz
  have hunst_T : ¬ IsSemistable P.dual.metricE := by
    rw [P.dual_metricE_eq]
    exact not_isSemistable_dualMetric_of_not_isSemistable (by omega) hunst
  have hbound := unstable_source_bound hD hstrict_T P.dual hfin_T hvert_T hunst_T
  rwa [P.deg_diff_dual] at hbound

/-- **Case 1 (Unstable Source, `D = 2`)**: if `M` is strictly full of dimension `2`, `P` is finite-
and vertically-contractive, and `¬ IsSemistable P.metricE`, then `r₁ = 1`, `s₁ = 2`, so
`Real.log 2 ≤ deg P.metricF ⊤ - deg P.metricE ⊤`. -/
theorem unstable_source_bound_dim2 {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin 2) (Fin 2) K} (hstrict : IsStrictlyFull M)
    (P : AdelicPair K 2) (hfin : P.IsFinContractive M) (hvert : P.IsVertContractive M)
    (hunst : ¬ IsSemistable P.metricE) :
    Real.log 2 ≤ deg P.metricF ⊤ - deg P.metricE ⊤ := by
  have hD1 : 1 ≤ 2 := by omega
  obtain ⟨hn⟩ := exists_hn_filtration hD1 P.metricE
  have hmaster := hn_master_lower_bound hD1 hstrict.1 P hfin hvert hn
  let j0 : Fin hn.p := ⟨0, hn.p_pos hD1⟩
  let r₁ := Module.finrank K (hn.sub j0.succ)
  let s₁ := Module.finrank K (imageSpan M (hn.sub j0.succ))
  have hp_gt1 : 1 < hn.p := by
    have hge := hn.p_pos hD1
    have hne : hn.p ≠ 1 := fun h1 => hunst (hn.isSemistable_iff.mp h1)
    omega
  have hr₁_pos : 1 ≤ r₁ := by
    have hlt := Submodule.finrank_lt_finrank_of_lt (hn.strictMono (Fin.castSucc_lt_succ (i := j0)))
    have h0 : hn.sub j0.castSucc = ⊥ := hn.bot_eq
    rw [h0, finrank_bot] at hlt; omega
  have hr₁_lt : r₁ < 2 := by
    have h1_lt : j0.succ < ⟨hn.p, Nat.lt_succ_self hn.p⟩ := by change 1 < hn.p; exact hp_gt1
    have hlt := Submodule.finrank_lt_finrank_of_lt (hn.strictMono h1_lt)
    rw [hn.top_eq, finrank_top, Module.finrank_pi, Fintype.card_fin] at hlt
    exact hlt
  have hr₁_eq : r₁ = 1 := by omega
  have hne_bot : hn.sub j0.succ ≠ ⊥ := fun hbot => by
    have : r₁ = 0 := by dsimp only [r₁]; rw [hbot, finrank_bot]
    omega
  have hne_top : hn.sub j0.succ ≠ ⊤ := fun htop => by
    have : r₁ = 2 := by dsimp only [r₁]; rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
    omega
  have hs₁_ge : 2 ≤ s₁ := by
    have := hstrict.2 (hn.sub j0.succ) hne_bot hne_top
    omega
  have hs₁_le : s₁ ≤ 2 := by
    have := Submodule.finrank_le (imageSpan M (hn.sub j0.succ))
    simpa [Module.finrank_pi, Fintype.card_fin] using this
  have hs₁_eq : s₁ = 2 := by omega
  have hpen : ((s₁ : ℝ) / 2) * Real.log ((s₁ : ℝ) / (r₁ : ℝ)) = Real.log 2 := by
    rw [hs₁_eq, hr₁_eq]; norm_num
  linarith

/-- **Case 2 (Unstable Target, `D = 2`)**: dualizing `unstable_source_bound_dim2` gives
`Real.log 2 ≤ deg P.metricF ⊤ - deg P.metricE ⊤`. -/
theorem unstable_target_bound_dim2 {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin 2) (Fin 2) K} (hstrict : IsStrictlyFull M)
    (P : AdelicPair K 2) (hfin : P.IsFinContractive M) (hhoriz : P.IsHorizContractive M)
    (hunst : ¬ IsSemistable P.metricF) :
    Real.log 2 ≤ deg P.metricF ⊤ - deg P.metricE ⊤ := by
  have hstrict_T : IsStrictlyFull (fun i => (M i)ᵀ) :=
    isStrictlyFull_transpose_of_isStrictlyFull hstrict
  have hunst_T : ¬ IsSemistable P.dual.metricE := by
    rw [P.dual_metricE_eq]
    exact not_isSemistable_dualMetric_of_not_isSemistable (by omega) hunst
  have hbound := unstable_source_bound_dim2 hstrict_T P.dual
    (P.dual_isFinContractive hfin) (P.dual_isVertContractive hhoriz) hunst_T
  rwa [P.deg_diff_dual] at hbound

/-- **Core Rank-Sum Inequality for Both-Semistable Pairs**: if `P` is finite- and
vertically-contractive and both `P.metricE` and `P.metricF` are semistable, then
`(∑ i, rank (M i)) * exp (-2 * x / D) ≤ D`. -/
theorem semistable_both_rank_sum_le (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K}
    (P : AdelicPair K D) (hfin : P.IsFinContractive M) (hvert : P.IsVertContractive M)
    (hssE : IsSemistable P.metricE) (hssF : IsSemistable P.metricF) :
    (∑ i : ι, (Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) : ℝ)) *
      Real.exp (-2 * (deg P.metricF ⊤ - deg P.metricE ⊤) / (D : ℝ)) ≤ (D : ℝ) := by
  set x := deg P.metricF ⊤ - deg P.metricE ⊤
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : ∀ v : InfinitePlace K,
      ∃ C : Matrix (Fin (Module.finrank K (⊤ : Submodule K (Fin D → K))))
                   (Fin (Module.finrank K (⊤ : Submodule K (Fin D → K)))) ℂ,
        IsUnit C.det ∧
        (P.metricE.archMat v * (basisMat (⊤ : Submodule K (Fin D → K))).map v.embedding * C)ᴴ *
          (P.metricE.archMat v * (basisMat (⊤ : Submodule K (Fin D → K))).map v.embedding * C) = 1 := fun v => by
    have hinj := injective_mul_left_of_isUnit (P.metricE.archUnit v)
      (injective_toLin_map v.embedding (basisMat_injective ⊤))
    obtain ⟨C, hC, horth, _, _⟩ := exists_orthonormal_basis_cols hinj
    exact ⟨C, hC, horth⟩
  choose C_top hC_unit hU_orth using h1
  let U_top : InfinitePlace K → Matrix (Fin D) (Fin (Module.finrank K (⊤ : Submodule K (Fin D → K)))) ℂ :=
    fun v => P.metricE.archMat v * (basisMat (⊤ : Submodule K (Fin D → K))).map v.embedding * C_top v
  have hslice_lb : ∀ i : ι,
      (Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) : ℝ) * Real.exp (-2 * x / (D : ℝ)) ≤
        ∑ v : InfinitePlace K, infWeight v * frobNormSq (P.archOp v (M i)) := by
    intro i
    set k_i := Module.finrank K (LinearMap.range (Matrix.toLin' (M i)))
    by_cases hk0 : k_i = 0
    · rw [hk0, Nat.cast_zero, zero_mul]
      exact Finset.sum_nonneg fun v _ => mul_nonneg (infWeight_nonneg v) (frobNormSq_nonneg _)
    have hk_pos : 0 < k_i := Nat.pos_of_ne_zero hk0
    have hk_pos_R : (0 : ℝ) < (k_i : ℝ) := Nat.cast_pos.mpr hk_pos
    -- Apply `subquotient_deg_step` to `W₁ = ⊥`, `U = ⊤`, `M i`!
    have hraw := subquotient_deg_step P (M i) (hfin i) ⊥ ⊤ U_top C_top hC_unit (fun _ => rfl) hU_orth
    have hW₂_eq : (⊥ : Submodule K (Fin D → K)) ⊔ Submodule.map (Matrix.toLin' (M i)) ⊤ =
        LinearMap.range (Matrix.toLin' (M i)) := by
      rw [bot_sup_eq, Submodule.map_top]
    have hK_eq : (⊤ : Submodule K (Fin D → K)) ⊓ Submodule.comap (Matrix.toLin' (M i)) ⊥ =
        LinearMap.ker (Matrix.toLin' (M i)) := by
      rw [top_inf_eq]; rfl
    have hk_sub_eq : Module.finrank K (((⊥ : Submodule K (Fin D → K)) ⊔ Submodule.map (Matrix.toLin' (M i)) ⊤) : Submodule K (Fin D → K)) -
        Module.finrank K (⊥ : Submodule K (Fin D → K)) = k_i := by
      rw [hW₂_eq, finrank_bot, Nat.sub_zero]
    obtain ⟨μ, hμ_pos, hμ_sum, _, hdeg_step⟩ := hraw
    have hdeg_step' : deg P.metricF (LinearMap.range (Matrix.toLin' (M i))) ≥
        deg P.metricE ⊤ - deg P.metricE (LinearMap.ker (Matrix.toLin' (M i))) +
          ∑ v : InfinitePlace K, infWeight v * (-(1 / 2 : ℝ) * ∑ t, Real.log (μ v t)) := by
      have h1 : deg P.metricF ((⊥ : Submodule K (Fin D → K)) ⊔ Submodule.map (Matrix.toLin' (M i)) ⊤) -
          deg P.metricF ⊥ = deg P.metricF (LinearMap.range (Matrix.toLin' (M i))) := by
        rw [hW₂_eq, deg_bot, sub_zero]
      have h2 : deg P.metricE ((⊤ : Submodule K (Fin D → K)) ⊓ Submodule.comap (Matrix.toLin' (M i)) ⊥) =
          deg P.metricE (LinearMap.ker (Matrix.toLin' (M i))) := by rw [hK_eq]
      linarith
    -- Semistability of `F`: `deg F (range M_i) ≤ k_i * (deg F ⊤ / D)`!
    have hF_ub : deg P.metricF (LinearMap.range (Matrix.toLin' (M i))) ≤
        (k_i : ℝ) * (deg P.metricF ⊤ / (D : ℝ)) := by
      have hne : LinearMap.range (Matrix.toLin' (M i)) ≠ ⊥ := fun hbot => by
        have : k_i = 0 := by dsimp only [k_i]; rw [hbot, finrank_bot]
        exact hk0 this
      have hss := hssF _ hne
      unfold slope at hss
      rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at hss
      have hle := (div_le_iff₀ hk_pos_R).mp hss
      linarith
    -- Semistability of `E`: `deg E ⊤ - deg E (ker M_i) ≥ k_i * (deg E ⊤ / D)`!
    have hE_lb : (k_i : ℝ) * (deg P.metricE ⊤ / (D : ℝ)) ≤
        deg P.metricE ⊤ - deg P.metricE (LinearMap.ker (Matrix.toLin' (M i))) := by
      have hrk_null : Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) +
          Module.finrank K (LinearMap.ker (Matrix.toLin' (M i))) = D := by
        have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (M i))
        rwa [Module.finrank_pi, Fintype.card_fin] at h
      by_cases hker0 : LinearMap.ker (Matrix.toLin' (M i)) = ⊥
      · rw [hker0, deg_bot, sub_zero]
        have hkD : k_i = D := by
          have : Module.finrank K (LinearMap.ker (Matrix.toLin' (M i))) = 0 := by rw [hker0, finrank_bot]
          dsimp only [k_i]; omega
        rw [hkD, mul_div_cancel₀ _ hDpos.ne']
      · have hker_pos : (0 : ℝ) < (Module.finrank K (LinearMap.ker (Matrix.toLin' (M i))) : ℝ) := by
          have : 0 < Module.finrank K (LinearMap.ker (Matrix.toLin' (M i))) := by
            by_contra h0; push Not at h0
            exact hker0 (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0))
          exact_mod_cast this
        have hss := hssE _ hker0
        unfold slope at hss
        rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at hss
        have hker_ub : deg P.metricE (LinearMap.ker (Matrix.toLin' (M i))) ≤
            (Module.finrank K (LinearMap.ker (Matrix.toLin' (M i))) : ℝ) * (deg P.metricE ⊤ / (D : ℝ)) := by
          have hle := (div_le_iff₀ hker_pos).mp hss
          linarith
        have hsum_R : (k_i : ℝ) + (Module.finrank K (LinearMap.ker (Matrix.toLin' (M i))) : ℝ) = (D : ℝ) := by
          exact_mod_cast hrk_null
        have hmul : (D : ℝ) * (deg P.metricE ⊤ / (D : ℝ)) = deg P.metricE ⊤ := mul_div_cancel₀ _ hDpos.ne'
        have hsplit : (k_i : ℝ) * (deg P.metricE ⊤ / (D : ℝ)) +
            (Module.finrank K (LinearMap.ker (Matrix.toLin' (M i))) : ℝ) * (deg P.metricE ⊤ / (D : ℝ)) =
            deg P.metricE ⊤ := by
          rw [← add_mul, hsum_R, hmul]
        linarith
    -- At each `v : InfinitePlace K`, apply `am_gm_log_sum` to `μ v` with `r = frobNormSq (P.archOp v (M i))`!
    let k_sub := Module.finrank K (((⊥ : Submodule K (Fin D → K)) ⊔ Submodule.map (Matrix.toLin' (M i)) ⊤) : Submodule K (Fin D → K)) -
        Module.finrank K (⊥ : Submodule K (Fin D → K))
    have hne_ksub : (Finset.univ : Finset (Fin k_sub)).Nonempty :=
      ⟨⟨0, by dsimp only [k_sub]; rw [hk_sub_eq]; exact hk_pos⟩, Finset.mem_univ _⟩
    have hfrob_pos : ∀ v : InfinitePlace K, 0 < frobNormSq (P.archOp v (M i)) := fun v => by
      have h1 : 0 < ∑ t : Fin k_sub, μ v t := Finset.sum_pos (fun t _ => hμ_pos v t) hne_ksub
      have h2 : ∑ t : Fin k_sub, μ v t ≤ frobNormSq (P.archOp v (M i) * U_top v) := hμ_sum v
      have h3 : frobNormSq (P.archOp v (M i) * U_top v) ≤ frobNormSq (P.archOp v (M i)) :=
        frobNormSq_mul_orthonormal_le _ (hU_orth v)
      linarith
    have harch_v : ∀ v : InfinitePlace K,
        ((k_i : ℝ) / 2) * Real.log ((k_i : ℝ) / frobNormSq (P.archOp v (M i))) ≤
          -(1 / 2 : ℝ) * ∑ t : Fin k_sub, Real.log (μ v t) := fun v => by
      have hsum_le : ∑ t : Fin k_sub, μ v t ≤ frobNormSq (P.archOp v (M i)) :=
        (hμ_sum v).trans (frobNormSq_mul_orthonormal_le _ (hU_orth v))
      have hlog := am_gm_log_sum Finset.univ hne_ksub (μ v) (fun t _ => hμ_pos v t) (hfrob_pos v) hsum_le
      have hcard : ((Finset.univ : Finset (Fin k_sub)).card : ℝ) = (k_i : ℝ) := by
        rw [Finset.card_univ, Fintype.card_fin]; exact_mod_cast hk_sub_eq
      rwa [hcard] at hlog
    -- Apply `weighted_jensen_log` across `v : InfinitePlace K`!
    let S_i := ∑ v : InfinitePlace K, infWeight v * frobNormSq (P.archOp v (M i))
    have hS_i_pos : 0 < S_i := by
      have hne_inf : (Finset.univ : Finset (InfinitePlace K)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h1 := sum_infWeight_eq_one K
        rw [hempty, Finset.sum_empty] at h1
        norm_num at h1
      exact Finset.sum_pos (fun v _ => mul_pos (infWeight_pos v) (hfrob_pos v)) hne_inf
    have hjensen := weighted_jensen_log Finset.univ (fun v : InfinitePlace K => infWeight v)
      (fun v : InfinitePlace K => frobNormSq (P.archOp v (M i)))
      (fun v _ => infWeight_nonneg v) (sum_infWeight_eq_one K) (fun v _ => hfrob_pos v)
    have hpen_tot : ((k_i : ℝ) / 2) * Real.log ((k_i : ℝ) / S_i) ≤
        ∑ v : InfinitePlace K, infWeight v * (-(1 / 2 : ℝ) * ∑ t, Real.log (μ v t)) := by
      have h1 : ∑ v : InfinitePlace K, infWeight v * (((k_i : ℝ) / 2) * Real.log ((k_i : ℝ) / frobNormSq (P.archOp v (M i)))) ≤
          ∑ v : InfinitePlace K, infWeight v * (-(1 / 2 : ℝ) * ∑ t, Real.log (μ v t)) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (harch_v v) (infWeight_nonneg v)
      have h2 : ∑ v : InfinitePlace K, infWeight v * (((k_i : ℝ) / 2) * Real.log ((k_i : ℝ) / frobNormSq (P.archOp v (M i)))) =
          ((k_i : ℝ) / 2) * (Real.log (k_i : ℝ) - ∑ v : InfinitePlace K, infWeight v * Real.log (frobNormSq (P.archOp v (M i)))) := by
        have hsplit : ∑ v : InfinitePlace K, infWeight v * (((k_i : ℝ) / 2) * Real.log ((k_i : ℝ) / frobNormSq (P.archOp v (M i)))) =
            ((k_i : ℝ) / 2) * ∑ v : InfinitePlace K, (infWeight v * Real.log (k_i : ℝ) -
              infWeight v * Real.log (frobNormSq (P.archOp v (M i)))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Real.log_div hk_pos_R.ne' (hfrob_pos v).ne']; ring
        rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
      rw [Real.log_div hk_pos_R.ne' hS_i_pos.ne']
      have h3 : ((k_i : ℝ) / 2) * (Real.log (k_i : ℝ) - Real.log S_i) ≤
          ((k_i : ℝ) / 2) * (Real.log (k_i : ℝ) - ∑ v : InfinitePlace K, infWeight v * Real.log (frobNormSq (P.archOp v (M i)))) :=
        mul_le_mul_of_nonneg_left (by linarith [hjensen]) (by positivity)
      linarith
    -- Deduce `((k_i : ℝ) / 2) * log (k_i / S_i) ≤ k_i * (x / D)`, hence `k_i * exp (-2 * x / D) ≤ S_i`!
    have hkx : ((k_i : ℝ) / 2) * Real.log ((k_i : ℝ) / S_i) ≤ (k_i : ℝ) * (x / (D : ℝ)) := by
      have : (k_i : ℝ) * (deg P.metricF ⊤ / (D : ℝ)) - (k_i : ℝ) * (deg P.metricE ⊤ / (D : ℝ)) =
          (k_i : ℝ) * (x / (D : ℝ)) := by dsimp only [x]; ring
      linarith
    have hlog_bound : Real.log ((k_i : ℝ) / S_i) ≤ 2 * x / (D : ℝ) := by
      have hhalf_pos : 0 < (k_i : ℝ) / 2 := by positivity
      have : ((k_i : ℝ) / 2) * (2 * x / (D : ℝ)) = (k_i : ℝ) * (x / (D : ℝ)) := by ring
      rw [← this] at hkx
      exact le_of_mul_le_mul_left hkx hhalf_pos
    have hneg_log : -2 * x / (D : ℝ) ≤ Real.log (S_i / (k_i : ℝ)) := by
      rw [Real.log_div hk_pos_R.ne' hS_i_pos.ne'] at hlog_bound
      rw [Real.log_div hS_i_pos.ne' hk_pos_R.ne']
      have hneg_eq : -2 * x / (D : ℝ) = -(2 * x / (D : ℝ)) := by ring
      linarith
    have hexp := Real.exp_le_exp.mpr hneg_log
    rw [Real.exp_log (div_pos hS_i_pos hk_pos_R)] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp hk_pos_R.le
    rwa [mul_div_cancel₀ _ hk_pos_R.ne'] at hmul
  -- Sum `hslice_lb` over all `i : ι`!
  have hsum_slices := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => hslice_lb i
  rw [← Finset.sum_mul, Finset.sum_comm] at hsum_slices
  have hsum_le_D : ∑ v : InfinitePlace K, ∑ i : ι, infWeight v * frobNormSq (P.archOp v (M i)) ≤ (D : ℝ) := by
    calc ∑ v : InfinitePlace K, ∑ i : ι, infWeight v * frobNormSq (P.archOp v (M i))
        = ∑ v : InfinitePlace K, infWeight v * (∑ i : ι, frobNormSq (P.archOp v (M i))) :=
          Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ v : InfinitePlace K, infWeight v * (D : ℝ) := by
          refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (infWeight_nonneg v)
          have h1 := sum_frobNormSq_orth_le_rank (fun i => P.archOp v (M i)) (hvert v)
            (U := (1 : Matrix (Fin D) (Fin D) ℂ)) (by simp)
          simpa only [Matrix.mul_one] using h1
      _ = (D : ℝ) := by rw [← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
  exact hsum_slices.trans hsum_le_D

/-- **Case 3 (Both Source and Target Semistable)**: if `M` is strictly full (`D ≥ 2`), `P` is
finite- and vertically-contractive, and BOTH `P.metricE` and `P.metricF` are semistable, then
`(D / 2) * Real.log (1 + 1 / D) ≤ deg P.metricF ⊤ - deg P.metricE ⊤`! -/
theorem semistable_both_bound (hD : 2 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M)
    (P : AdelicPair K D) (hfin : P.IsFinContractive M) (hvert : P.IsVertContractive M)
    (hssE : IsSemistable P.metricE) (hssF : IsSemistable P.metricF) :
    ((D : ℝ) / 2) * Real.log (1 + 1 / (D : ℝ)) ≤ deg P.metricF ⊤ - deg P.metricE ⊤ := by
  set x := deg P.metricF ⊤ - deg P.metricE ⊤
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcore := semistable_both_rank_sum_le (by omega) P hfin hvert hssE hssF
  have hrank_ge : D + 1 ≤ ∑ i : ι, Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) := by
    classical
    exact sum_rank_ge_dim_add_one hstrict hD
  have hrank_R : ((D : ℝ) + 1) ≤ ∑ i : ι, (Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) : ℝ) := by
    exact_mod_cast hrank_ge
  have hexp_le : ((D : ℝ) + 1) * Real.exp (-2 * x / (D : ℝ)) ≤ (D : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right hrank_R (Real.exp_pos _).le) hcore
  have h1_plus : 1 + 1 / (D : ℝ) = ((D : ℝ) + 1) / (D : ℝ) := by field_simp [hDpos.ne']
  have hratio_le : 1 + 1 / (D : ℝ) ≤ Real.exp (2 * x / (D : ℝ)) := by
    rw [h1_plus, div_le_iff₀ hDpos]
    have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (2 * x / (D : ℝ))).le
    have hcancel : Real.exp (-2 * x / (D : ℝ)) * Real.exp (2 * x / (D : ℝ)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc (D : ℝ) + 1 = ((D : ℝ) + 1) * (Real.exp (-2 * x / (D : ℝ)) * Real.exp (2 * x / (D : ℝ))) := by
          rw [hcancel, mul_one]
      _ = ((D : ℝ) + 1) * Real.exp (-2 * x / (D : ℝ)) * Real.exp (2 * x / (D : ℝ)) := by ring
      _ ≤ (D : ℝ) * Real.exp (2 * x / (D : ℝ)) := hmul
      _ = Real.exp (2 * x / (D : ℝ)) * (D : ℝ) := mul_comm _ _
  have hlog := Real.log_le_log (by positivity) hratio_le
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ (D : ℝ) / 2 by positivity)
  have hsimp : ((D : ℝ) / 2) * (2 * x / (D : ℝ)) = x := by field_simp [hDpos.ne']
  rwa [hsimp] at hmul

/-- **Combined Sharp Pair Lower Bound (Cases 1 + 2 + 3)**:
For ANY strictly full tuple `M : ι → M_D(K)` with `2 ≤ D` and ANY `P : AdelicPair K D` that is
finite-, vertically-, and horizontally-contractive:
`(D / 2) * Real.log (1 + 1 / D) ≤ deg P.metricF ⊤ - deg P.metricE ⊤`! -/
theorem strictlyFull_pair_lower_bound (hD : 2 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M)
    (P : AdelicPair K D) (hfin : P.IsFinContractive M)
    (hvert : P.IsVertContractive M) (hhoriz : P.IsHorizContractive M) :
    ((D : ℝ) / 2) * Real.log (1 + 1 / (D : ℝ)) ≤ deg P.metricF ⊤ - deg P.metricE ⊤ := by
  by_cases hssE : IsSemistable P.metricE
  · by_cases hssF : IsSemistable P.metricF
    · exact semistable_both_bound hD hstrict P hfin hvert hssE hssF
    · exact (semistable_bound_lt_half D (by omega)).le.trans
        (unstable_target_bound hD hstrict P hfin hhoriz hssF).le
  · exact (semistable_bound_lt_half D (by omega)).le.trans
      (unstable_source_bound hD hstrict P hfin hvert hssE).le

/-- **Dimension-2 Pair Bound when Total Rank ≥ 4**:
If `M : ι → M_2(K)` is strictly full and `∑ i, rank (M i) ≥ 4`, then any finite-, vertically-,
and horizontally-contractive pair `P` satisfies `Real.log 2 ≤ deg P.metricF ⊤ - deg P.metricE ⊤`. -/
theorem dim2_rank_ge4_pair_bound {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin 2) (Fin 2) K} (hstrict : IsStrictlyFull M)
    (hrank : 4 ≤ ∑ i : ι, Module.finrank K (LinearMap.range (Matrix.toLin' (M i))))
    (P : AdelicPair K 2) (hfin : P.IsFinContractive M)
    (hvert : P.IsVertContractive M) (hhoriz : P.IsHorizContractive M) :
    Real.log 2 ≤ deg P.metricF ⊤ - deg P.metricE ⊤ := by
  by_cases hssE : IsSemistable P.metricE
  · by_cases hssF : IsSemistable P.metricF
    · set x := deg P.metricF ⊤ - deg P.metricE ⊤
      have hcore := semistable_both_rank_sum_le (by omega) P hfin hvert hssE hssF
      have hrank_R : (4 : ℝ) ≤ ∑ i : ι, (Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) : ℝ) := by
        exact_mod_cast hrank
      have hexp_le : (4 : ℝ) * Real.exp (-x) ≤ 2 := by
        have h1 : -2 * x / ((2 : ℕ) : ℝ) = -x := by push_cast; ring
        rw [h1] at hcore
        exact le_trans (mul_le_mul_of_nonneg_right hrank_R (Real.exp_pos _).le) (by simpa using hcore)
      have h2_le : (2 : ℝ) ≤ Real.exp x := by
        have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos x).le
        have hcancel : Real.exp (-x) * Real.exp x = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith
      have hlog := Real.log_le_log (by norm_num) h2_le
      rwa [Real.log_exp] at hlog
    · exact unstable_target_bound_dim2 hstrict P hfin hhoriz hssF
  · exact unstable_source_bound_dim2 hstrict P hfin hvert hssE

end Cases123

end SharpOperatorGap
