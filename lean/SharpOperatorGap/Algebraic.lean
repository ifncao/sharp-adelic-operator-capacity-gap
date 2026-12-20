import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Tactic

/-!
# Algebraic Structure of Full Matrix Tuples

Core linear-algebraic definitions and theorems for the sharp adelic
operator-capacity gap:
- `imageSpan`, `IsFull`, `IsStrictlyFull`, `SatisfiesF`, `SatisfiesF_sum`
- Equivalence of the two formulations of `(F)`
- Duality of fullness and strict fullness under transposition
- Rank-sum lower bounds: `∑ rank M_i ≥ D`, equality implies `(F)` (in fact diagonal),
  and strict fullness in `D ≥ 2` forces `∑ rank M_i ≥ D + max_i rank M_i ≥ D + 1`
- Strict fullness in `D ≥ 2` excludes `(F)`
- Block-upper-triangular decomposition along a tight proper nonzero subspace
-/

namespace SharpOperatorGap

open Matrix Submodule Finset

section BasicDefs

variable {K : Type*} [Field K] {D : ℕ} {ι : Type*} [Fintype ι]

/-- The joint image span `∑_i M_i U` of a subspace `U ⊆ K^D`. -/
def imageSpan (M : ι → Matrix (Fin D) (Fin D) K) (U : Submodule K (Fin D → K)) :
    Submodule K (Fin D → K) :=
  ⨆ i : ι, U.map (Matrix.toLin' (M i))

/-- A tuple `M` is *full* if `dim (∑_i M_i U) ≥ dim U` for every subspace `U`. -/
def IsFull (M : ι → Matrix (Fin D) (Fin D) K) : Prop :=
  ∀ U : Submodule K (Fin D → K), Module.finrank K U ≤ Module.finrank K (imageSpan M U)

/-- A tuple `M` is *strictly full* if it is full and every proper nonzero subspace
has strictly larger image span. -/
def IsStrictlyFull (M : ι → Matrix (Fin D) (Fin D) K) : Prop :=
  IsFull M ∧ ∀ U : Submodule K (Fin D → K), U ≠ ⊥ → U ≠ ⊤ →
    Module.finrank K U + 1 ≤ Module.finrank K (imageSpan M U)

/-- Upper-triangularity of a `D × D` matrix (`c < r → A r c = 0`). -/
def IsUpperTri (A : Matrix (Fin D) (Fin D) K) : Prop :=
  ∀ r c : Fin D, c < r → A r c = 0

/-- Condition `(F)`: after independent invertible changes `P, Q`, all matrices are
upper triangular with a unique nonzero label at each diagonal position. -/
def SatisfiesF (M : ι → Matrix (Fin D) (Fin D) K) : Prop :=
  ∃ (P Q : Matrix (Fin D) (Fin D) K), IsUnit P.det ∧ IsUnit Q.det ∧
    (∀ i, IsUpperTri (P * M i * Q)) ∧
    (∀ r : Fin D, ∃! i : ι, (P * M i * Q) r r ≠ 0)

/-- Equivalent sum-normalized formulation of `(F)`: `A = ∑ M_i` is invertible and
`Q⁻¹ A⁻¹ M_i Q` are simultaneously upper triangular with diagonal `1` on one label
and `0` on all others at each position. -/
def SatisfiesF_sum [DecidableEq ι] (M : ι → Matrix (Fin D) (Fin D) K) : Prop :=
  IsUnit (∑ i, M i).det ∧
  ∃ Q : Matrix (Fin D) (Fin D) K, IsUnit Q.det ∧
    (∀ i, IsUpperTri (Q⁻¹ * (∑ j, M j)⁻¹ * M i * Q)) ∧
    (∀ r : Fin D, ∃ i₀ : ι, ∀ i : ι,
      (Q⁻¹ * (∑ j, M j)⁻¹ * M i * Q) r r = if i = i₀ then 1 else 0)

end BasicDefs

section UpperTriHelpers

variable {K : Type*} [Field K] {D : ℕ}

lemma isUpperTri_mul {A B : Matrix (Fin D) (Fin D) K}
    (hA : IsUpperTri A) (hB : IsUpperTri B) : IsUpperTri (A * B) := by
  intro r c hcr
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkr : k < r
  · rw [hA r k hkr, zero_mul]
  · have hck : c < k := lt_of_lt_of_le hcr (le_of_not_gt hkr)
    rw [hB k c hck, mul_zero]

lemma mul_diag_of_isUpperTri {A B : Matrix (Fin D) (Fin D) K}
    (hA : IsUpperTri A) (hB : IsUpperTri B) (r : Fin D) :
    (A * B) r r = A r r * B r r := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single r]
  · intro k _ hkr
    rcases lt_or_gt_of_ne hkr with hlt | hgt
    · rw [hA r k hlt, zero_mul]
    · rw [hB k r hgt, mul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

lemma isUpperTri_sum {ι : Type*} [Fintype ι] {A : ι → Matrix (Fin D) (Fin D) K}
    (hA : ∀ i, IsUpperTri (A i)) : IsUpperTri (∑ i, A i) := by
  intro r c hcr
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun i _ => hA i r c hcr

lemma isUpperTri_det {A : Matrix (Fin D) (Fin D) K} (hA : IsUpperTri A) :
    A.det = ∏ r : Fin D, A r r := by
  have hbt : A.BlockTriangular id := fun r c hcr => hA r c hcr
  simpa using Matrix.det_of_isUpperTriangular hbt

lemma isUpperTri_inv {A : Matrix (Fin D) (Fin D) K}
    (hA : IsUpperTri A) (hdet : IsUnit A.det) : IsUpperTri A⁻¹ := by
  have hbt : A.BlockTriangular id := fun r c hcr => hA r c hcr
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hdet
  have hinv : (⅟ A).BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hbt
  have hinv_eq : A⁻¹ = ⅟ A := by
    rw [← Matrix.invOf_eq_nonsing_inv]
  rw [hinv_eq]
  intro r c hcr
  exact hinv hcr

lemma satisfiesF_iff_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Matrix (Fin D) (Fin D) K) :
    SatisfiesF M ↔ SatisfiesF_sum M := by
  constructor
  · rintro ⟨P, Q, hP, hQ, htri, hdiag⟩
    set A := ∑ i, M i
    have hPAQ_tri : IsUpperTri (P * A * Q) := by
      have : P * A * Q = ∑ i, P * M i * Q := by
        simp [A, Matrix.mul_sum, Matrix.sum_mul]
      rw [this]
      exact isUpperTri_sum htri
    have hPAQ_diag : ∀ r : Fin D, (P * A * Q) r r ≠ 0 := by
      intro r
      obtain ⟨i₀, hi₀, huniq⟩ := hdiag r
      have hsum : (P * A * Q) r r = ∑ i, (P * M i * Q) r r := by
        simp [A, Matrix.mul_sum, Matrix.sum_mul]
      rw [hsum, Finset.sum_eq_single i₀]
      · exact hi₀
      · intro i _ hne
        by_contra hnz
        exact hne (huniq i hnz)
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hPAQ_det : IsUnit (P * A * Q).det := by
      rw [isUpperTri_det hPAQ_tri, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun r _ => hPAQ_diag r
    have hA_det : IsUnit A.det := by
      rw [Matrix.det_mul, Matrix.det_mul] at hPAQ_det
      exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hPAQ_det)
    refine ⟨hA_det, Q, hQ, ?_, ?_⟩
    · intro i
      have heq : Q⁻¹ * A⁻¹ * M i * Q = (P * A * Q)⁻¹ * (P * M i * Q) := by
        have h1 : (P * A * Q)⁻¹ = Q⁻¹ * A⁻¹ * P⁻¹ := by
          rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
        rw [h1]
        have hPP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
        calc Q⁻¹ * A⁻¹ * M i * Q
            = Q⁻¹ * A⁻¹ * (1 * M i) * Q := by rw [Matrix.one_mul]
          _ = Q⁻¹ * A⁻¹ * (P⁻¹ * P * M i) * Q := by rw [hPP]
          _ = Q⁻¹ * A⁻¹ * P⁻¹ * (P * M i * Q) := by simp [Matrix.mul_assoc]
      rw [heq]
      exact isUpperTri_mul (isUpperTri_inv hPAQ_tri hPAQ_det) (htri i)
    · intro r
      obtain ⟨i₀, hi₀, huniq⟩ := hdiag r
      refine ⟨i₀, fun i => ?_⟩
      have heq : Q⁻¹ * A⁻¹ * M i * Q = (P * A * Q)⁻¹ * (P * M i * Q) := by
        have h1 : (P * A * Q)⁻¹ = Q⁻¹ * A⁻¹ * P⁻¹ := by
          rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
        rw [h1]
        have hPP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
        calc Q⁻¹ * A⁻¹ * M i * Q
            = Q⁻¹ * A⁻¹ * (1 * M i) * Q := by rw [Matrix.one_mul]
          _ = Q⁻¹ * A⁻¹ * (P⁻¹ * P * M i) * Q := by rw [hPP]
          _ = Q⁻¹ * A⁻¹ * P⁻¹ * (P * M i * Q) := by simp [Matrix.mul_assoc]
      rw [heq, mul_diag_of_isUpperTri (isUpperTri_inv hPAQ_tri hPAQ_det) (htri i)]
      have hinv_diag : (P * A * Q)⁻¹ r r * (P * A * Q) r r = 1 := by
        rw [← mul_diag_of_isUpperTri (isUpperTri_inv hPAQ_tri hPAQ_det) hPAQ_tri,
            Matrix.nonsing_inv_mul _ hPAQ_det, Matrix.one_apply_eq]
      have hPAQ_eq : (P * A * Q) r r = (P * M i₀ * Q) r r := by
        have hsum : (P * A * Q) r r = ∑ j, (P * M j * Q) r r := by
          simp [A, Matrix.mul_sum, Matrix.sum_mul]
        rw [hsum, Finset.sum_eq_single i₀]
        · intro j _ hne
          by_contra hnz
          exact hne (huniq j hnz)
        · intro h; exact absurd (Finset.mem_univ i₀) h
      by_cases hi : i = i₀
      · subst hi
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), ← hPAQ_eq, hinv_diag]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hi)]
        have hzero : (P * M i * Q) r r = 0 := by
          by_contra hnz
          exact hi (huniq i hnz)
        rw [hzero, mul_zero]
  · rintro ⟨hA, Q, hQ, htri, hdiag⟩
    set A := ∑ i, M i
    have hP_det : IsUnit (Q⁻¹ * A⁻¹).det := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv]
      simp only [Ring.inverse_eq_inv']
      exact (isUnit_iff_ne_zero.mpr (inv_ne_zero hQ.ne_zero)).mul
        (isUnit_iff_ne_zero.mpr (inv_ne_zero hA.ne_zero))
    refine ⟨Q⁻¹ * A⁻¹, Q, hP_det, hQ, ?_, ?_⟩
    · intro i
      simpa [Matrix.mul_assoc] using htri i
    · intro r
      obtain ⟨i₀, hi₀⟩ := hdiag r
      refine ⟨i₀, ?_, ?_⟩
      · dsimp only
        have hval : (Q⁻¹ * A⁻¹ * M i₀ * Q) r r = 1 := by simpa using hi₀ i₀
        rw [hval]; exact one_ne_zero
      · intro i hi
        have hval := hi₀ i
        by_contra hne
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne)] at hval
        exact hi hval

end UpperTriHelpers

section Duality

variable {K : Type*} [Field K] {D : ℕ} {ι : Type*} [Fintype ι]

/-- Orthogonal complement with respect to the standard dot product on `Fin D → K`. -/
def dotPerp (U : Submodule K (Fin D → K)) : Submodule K (Fin D → K) where
  carrier := {v | ∀ u ∈ U, dotProduct v u = 0}
  add_mem' {x y} hx hy u hu := by rw [add_dotProduct, hx u hu, hy u hu, add_zero]
  zero_mem' u _ := by rw [zero_dotProduct]
  smul_mem' c {x} hx u hu := by rw [smul_dotProduct, hx u hu, smul_zero]

/-- The standard dot product gives a linear equivalence `Fin D → K ≃ₗ[K] Dual K (Fin D → K)`. -/
def dotEquivDual : (Fin D → K) ≃ₗ[K] Module.Dual K (Fin D → K) where
  toFun v :=
    { toFun := fun u => dotProduct v u
      map_add' := fun x y => dotProduct_add v x y
      map_smul' := fun c x => by simp [dotProduct_smul] }
  map_add' x y := LinearMap.ext fun u => add_dotProduct x y u
  map_smul' c x := LinearMap.ext fun u => by simp [smul_dotProduct]
  invFun f := fun j => f (Pi.single j 1)
  left_inv v := by
    ext j
    simp [dotProduct_single]
  right_inv f := LinearMap.ext fun u => by
    change dotProduct (fun j => f (Pi.single j 1)) u = f u
    calc dotProduct (fun j => f (Pi.single j 1)) u
        = ∑ j : Fin D, f (Pi.single j 1) * u j := rfl
      _ = ∑ j : Fin D, u j • f (Pi.single j 1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_eq_mul, mul_comm]
      _ = f (∑ j : Fin D, u j • Pi.single j (1 : K)) := by
          rw [map_sum]; refine Finset.sum_congr rfl fun j _ => (map_smul f _ _).symm
      _ = f u := by
          congr 1
          ext k
          simp [Finset.sum_apply, Pi.single_apply]

lemma finrank_add_finrank_dotPerp (U : Submodule K (Fin D → K)) :
    Module.finrank K U + Module.finrank K (dotPerp U) = D := by
  have hmap : (dotPerp U).map (dotEquivDual (K := K) (D := D)).toLinearMap = U.dualAnnihilator := by
    ext f
    simp only [Submodule.mem_map, Submodule.mem_dualAnnihilator, dotPerp, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩ u hu
      exact hv u hu
    · intro hf
      refine ⟨dotEquivDual.symm f, fun u hu => ?_, dotEquivDual.apply_symm_apply f⟩
      have heq := dotEquivDual.apply_symm_apply f
      have : (dotEquivDual (dotEquivDual.symm f)) u = f u := congrArg (fun g => g u) heq
      simpa [dotEquivDual] using this.trans (hf u hu)
  have hfin : Module.finrank K (dotPerp U) = Module.finrank K U.dualAnnihilator := by
    rw [← hmap]
    exact LinearEquiv.finrank_eq (dotEquivDual.submoduleMap (dotPerp U))
  rw [hfin]
  have hdu := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  simpa using hdu

omit [Fintype ι] in
lemma imageSpan_transpose_dotPerp_le (M : ι → Matrix (Fin D) (Fin D) K)
    (U : Submodule K (Fin D → K)) :
    imageSpan (fun i => (M i)ᵀ) (dotPerp (imageSpan M U)) ≤ dotPerp U := by
  unfold imageSpan
  rw [iSup_le_iff]
  intro i
  rw [Submodule.map_le_iff_le_comap]
  intro v hv u hu
  change dotProduct ((M i)ᵀ *ᵥ v) u = 0
  have hdot : dotProduct ((M i)ᵀ *ᵥ v) u = dotProduct v (M i *ᵥ u) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hdot]
  have hMu : M i *ᵥ u ∈ imageSpan M U := by
    apply Submodule.mem_iSup_of_mem i
    exact ⟨u, hu, rfl⟩
  exact hv (M i *ᵥ u) hMu

lemma isFull_transpose_of_isFull {M : ι → Matrix (Fin D) (Fin D) K} (hM : IsFull M) :
    IsFull (fun i => (M i)ᵀ) := by
  intro W
  set U := dotPerp (imageSpan (fun i => (M i)ᵀ) W)
  have h1 : imageSpan M U ≤ dotPerp W := by
    have h := imageSpan_transpose_dotPerp_le (fun i => (M i)ᵀ) W
    simpa [Matrix.transpose_transpose] using h
  have h2 : Module.finrank K U ≤ Module.finrank K (dotPerp W) :=
    (hM U).trans (Submodule.finrank_mono h1)
  have hU : Module.finrank K (imageSpan (fun i => (M i)ᵀ) W) + Module.finrank K U = D :=
    finrank_add_finrank_dotPerp (imageSpan (fun i => (M i)ᵀ) W)
  have hW := finrank_add_finrank_dotPerp W
  omega

lemma isFull_transpose_iff (M : ι → Matrix (Fin D) (Fin D) K) :
    IsFull (fun i => (M i)ᵀ) ↔ IsFull M :=
  ⟨fun h => by simpa [Matrix.transpose_transpose] using isFull_transpose_of_isFull h,
   isFull_transpose_of_isFull⟩

lemma isStrictlyFull_transpose_of_isStrictlyFull {M : ι → Matrix (Fin D) (Fin D) K}
    (hM : IsStrictlyFull M) : IsStrictlyFull (fun i => (M i)ᵀ) := by
  refine ⟨isFull_transpose_of_isFull hM.1, fun W hW0 hWtop => ?_⟩
  set V := imageSpan (fun i => (M i)ᵀ) W
  set U := dotPerp V
  have h1 : imageSpan M U ≤ dotPerp W := by
    have h := imageSpan_transpose_dotPerp_le (fun i => (M i)ᵀ) W
    simpa [Matrix.transpose_transpose] using h
  have hU_eq : Module.finrank K V + Module.finrank K U = D := finrank_add_finrank_dotPerp V
  have hW_eq := finrank_add_finrank_dotPerp W
  have hW_pos : 0 < Module.finrank K W := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hW0)
  have hW_lt : Module.finrank K W < D := by
    by_contra hge
    push Not at hge
    have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by
      have hle : Module.finrank K W ≤ D := by simpa using Submodule.finrank_le W
      simpa using le_antisymm hle hge)
    exact hWtop htop
  by_cases hV_top : Module.finrank K V = D
  · omega
  · have hV_lt : Module.finrank K V < D := lt_of_le_of_ne
      (by simpa using Submodule.finrank_le V) hV_top
    have hU_ne_bot : U ≠ ⊥ := by
      intro hbot
      have : Module.finrank K U = 0 := by rw [hbot]; exact finrank_bot K _
      omega
    have hV_pos : 0 < Module.finrank K V :=
      lt_of_lt_of_le hW_pos (isFull_transpose_of_isFull hM.1 W)
    have hU_ne_top : U ≠ ⊤ := by
      intro htop
      have : Module.finrank K U = D := by rw [htop]; simp
      omega
    have hstrict := hM.2 U hU_ne_bot hU_ne_top
    have hle : Module.finrank K (imageSpan M U) ≤ Module.finrank K (dotPerp W) :=
      Submodule.finrank_mono h1
    omega

lemma isStrictlyFull_transpose_iff (M : ι → Matrix (Fin D) (Fin D) K) :
    IsStrictlyFull (fun i => (M i)ᵀ) ↔ IsStrictlyFull M :=
  ⟨fun h => by simpa [Matrix.transpose_transpose] using isStrictlyFull_transpose_of_isStrictlyFull h,
   isStrictlyFull_transpose_of_isStrictlyFull⟩

end Duality

section RankSumAndF

variable {K : Type*} [Field K] {D : ℕ} {ι : Type*} [Fintype ι]

lemma finrank_imageSpan_le_sum (M : ι → Matrix (Fin D) (Fin D) K)
    (U : Submodule K (Fin D → K)) :
    Module.finrank K (imageSpan M U) ≤ ∑ i : ι, Module.finrank K (U.map (Matrix.toLin' (M i))) := by
  classical
  let f : ι → Submodule K (Fin D → K) := fun i => U.map (Matrix.toLin' (M i))
  have hsub : ∀ s : Finset ι,
      Module.finrank K ↥(s.sup f) ≤ ∑ i ∈ s, Module.finrank K (f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (f a) (s.sup f)
      omega
  have heq : imageSpan M U = Finset.univ.sup f := by
    simp [imageSpan, f, Finset.sup_eq_iSup]
  rw [heq]
  exact hsub Finset.univ

/-- Fullness implies `∑_i rank M_i ≥ D`. -/
theorem sum_rank_ge_dim {M : ι → Matrix (Fin D) (Fin D) K} (hM : IsFull M) :
    D ≤ ∑ i : ι, Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) := by
  have h1 := hM ⊤
  have htop : Module.finrank K (⊤ : Submodule K (Fin D → K)) = D := by simp
  have h2 := finrank_imageSpan_le_sum M ⊤
  have hrange : ∀ i : ι, (⊤ : Submodule K (Fin D → K)).map (Matrix.toLin' (M i)) =
      LinearMap.range (Matrix.toLin' (M i)) := fun i => Submodule.map_top _
  have hsum_eq : ∑ i : ι, Module.finrank K ((⊤ : Submodule K (Fin D → K)).map (Matrix.toLin' (M i))) =
      ∑ i : ι, Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) :=
    Finset.sum_congr rfl fun i _ => by rw [hrange i]
  omega

/-- Fullness implies `⋂_i ker M_i = ⊥`. -/
lemma iInf_ker_eq_bot_of_isFull {M : ι → Matrix (Fin D) (Fin D) K} (hM : IsFull M) :
    (⨅ i : ι, LinearMap.ker (Matrix.toLin' (M i))) = ⊥ := by
  set U := ⨅ i : ι, LinearMap.ker (Matrix.toLin' (M i))
  have him : imageSpan M U = ⊥ := by
    unfold imageSpan
    rw [iSup_eq_bot]
    intro i
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact (iInf_le (fun j => LinearMap.ker (Matrix.toLin' (M j))) i) hx
  have h0 : Module.finrank K U ≤ 0 := by
    have := hM U
    rw [him, finrank_bot] at this
    exact this
  exact Submodule.finrank_eq_zero.mp (Nat.le_zero.mp h0)

omit [Fintype ι] in
/-- Fullness implies `⨆_i range M_i = ⊤`. -/
lemma iSup_range_eq_top_of_isFull {M : ι → Matrix (Fin D) (Fin D) K} (hM : IsFull M) :
    (⨆ i : ι, LinearMap.range (Matrix.toLin' (M i))) = ⊤ := by
  have h1 := hM ⊤
  have htop : Module.finrank K (⊤ : Submodule K (Fin D → K)) = D := by simp
  have heq : imageSpan M ⊤ = ⨆ i : ι, LinearMap.range (Matrix.toLin' (M i)) := by
    simp [imageSpan, Submodule.map_top]
  rw [heq, htop] at h1
  have hle : Module.finrank K (⨆ i : ι, LinearMap.range (Matrix.toLin' (M i)) : Submodule K (Fin D → K)) ≤ D := by
    simpa using Submodule.finrank_le (⨆ i : ι, LinearMap.range (Matrix.toLin' (M i)))
  exact Submodule.eq_top_of_finrank_eq (by simpa using le_antisymm hle h1)

/-- If `M` is full and `∑_i rank M_i = D`, then `M` satisfies `(F)` (in fact, independent
invertible changes turn the slices into disjoint diagonal coordinate projections). -/
theorem sum_rank_eq_dim_imp_satisfiesF [DecidableEq ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hM : IsFull M)
    (hsum : ∑ i : ι, Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) = D) :
    SatisfiesF M := by
  -- Define the direct-sum target space `W := Π i, range (M i)`.
  let R : ι → Submodule K (Fin D → K) := fun i => LinearMap.range (Matrix.toLin' (M i))
  let W := (i : ι) → R i
  have hW_dim : Module.finrank K W = D := by
    rw [Module.finrank_pi_fintype]
    exact hsum
  -- Vertical stack map `Φ : K^D → W`, `x ↦ (M_i x)_i`
  let Φ : (Fin D → K) →ₗ[K] W :=
    LinearMap.pi fun i => (Matrix.toLin' (M i)).rangeRestrict
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hmem : x ∈ ⨅ i : ι, LinearMap.ker (Matrix.toLin' (M i)) := by
      rw [Submodule.mem_iInf]
      intro i
      have hi := congrFun hx i
      have hval : (Matrix.toLin' (M i) x : Fin D → K) = 0 := congrArg Subtype.val hi
      exact LinearMap.mem_ker.mpr hval
    rw [iInf_ker_eq_bot_of_isFull hM] at hmem
    exact hmem
  have hΦ_eq : Module.finrank K (Fin D → K) = Module.finrank K W := by
    rw [Module.finrank_pi, Fintype.card_fin, hW_dim]
  let eΦ : (Fin D → K) ≃ₗ[K] W :=
    LinearEquiv.ofBijective Φ
      ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hΦ_eq).mp hΦ_inj⟩
  -- Addition map `Ψ : W → K^D`, `w ↦ ∑_i (w i : K^D)`
  let Ψ : W →ₗ[K] (Fin D → K) :=
    ∑ i : ι, (R i).subtype.comp (LinearMap.proj i)
  have hΨ_surj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top]
    refine le_antisymm le_top ?_
    rw [← iSup_range_eq_top_of_isFull hM]
    rw [iSup_le_iff]
    intro i y hy
    classical
    refine ⟨fun j => if h : j = i then ⟨y, h ▸ hy⟩ else 0, ?_⟩
    simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_subtype]
    rw [Finset.sum_eq_single i]
    · change (if h : i = i then (⟨y, h ▸ hy⟩ : R i) else 0).1 = y
      simp
    · intro j _ hne
      change (if h : j = i then (⟨y, h ▸ hy⟩ : R j) else 0).1 = 0
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let eΨ : W ≃ₗ[K] (Fin D → K) :=
    LinearEquiv.ofBijective Ψ
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hΦ_eq.symm).mpr hΨ_surj, hΨ_surj⟩
  -- Choose a basis of each `R i`, combine into a basis of `W` indexed by `Σ i, Fin (dim R i)`.
  let idx := Σ i : ι, Fin (Module.finrank K (R i))
  have hcard : Fintype.card idx = Fintype.card (Fin D) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simpa [R] using hsum
  let eIdx : Fin D ≃ idx := (Fintype.equivOfCardEq hcard).symm
  let bR : ∀ i : ι, Module.Basis (Fin (Module.finrank K (R i))) K (R i) :=
    fun i => Module.finBasis K (R i)
  let bW_sig : Module.Basis idx K W := Pi.basis fun i => bR i
  let bW : Module.Basis (Fin D) K W := bW_sig.reindex eIdx.symm
  -- Transport `bW` to source via `eΦ.symm` and target via `eΨ`.
  let bSrc : Module.Basis (Fin D) K (Fin D → K) := bW.map eΦ.symm
  let bTgt : Module.Basis (Fin D) K (Fin D → K) := bW.map eΨ
  let Q : Matrix (Fin D) (Fin D) K := LinearMap.toMatrix' (bSrc.equivFun.symm.toLinearMap)
  let P : Matrix (Fin D) (Fin D) K := LinearMap.toMatrix' (bTgt.equivFun.toLinearMap)
  have hQ_det : IsUnit Q.det := by
    have hinv : Q * LinearMap.toMatrix' (bSrc.equivFun.toLinearMap) = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have : bSrc.equivFun.symm.toLinearMap.comp bSrc.equivFun.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [this, LinearMap.toMatrix'_id]
    have hdet := congrArg Matrix.det hinv
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  have hP_det : IsUnit P.det := by
    have hinv : P * LinearMap.toMatrix' (bTgt.equivFun.symm.toLinearMap) = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have : bTgt.equivFun.toLinearMap.comp bTgt.equivFun.symm.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [this, LinearMap.toMatrix'_id]
    have hdet := congrArg Matrix.det hinv
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  -- Compute `(P * M i * Q) r c = if i = (eIdx c).1 ∧ r = c then 1 else 0`!
  have hentry : ∀ (i : ι) (r c : Fin D),
      (P * M i * Q) r c = if i = (eIdx c).1 ∧ r = c then 1 else 0 := by
    intro i r c
    have hmul : Matrix.toLin' (P * M i * Q) =
        bTgt.equivFun.toLinearMap.comp ((Matrix.toLin' (M i)).comp bSrc.equivFun.symm.toLinearMap) := by
      simp only [P, Q, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_assoc]
    have hcol : (P * M i * Q) r c = Matrix.toLin' (P * M i * Q) (Pi.single c 1) r := by
      rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
      rfl
    rw [hcol, hmul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hbSrc : bSrc.equivFun.symm (Pi.single c 1) = eΦ.symm (bW c) := by
      simp [bSrc]
    rw [hbSrc]
    have hMi : Matrix.toLin' (M i) (eΦ.symm (bW c)) = (bW c i : Fin D → K) := by
      have hev : Φ (eΦ.symm (bW c)) = bW c := eΦ.apply_symm_apply (bW c)
      have hi : Φ (eΦ.symm (bW c)) i = bW c i := congrFun hev i
      exact congrArg Subtype.val hi
    rw [hMi]
    have hbW_val : bW c = Pi.single (M := fun j => R j) (eIdx c).1 (bR (eIdx c).1 (eIdx c).2) := by
      have h1 : bW c = bW_sig (eIdx c) := by simp [bW]
      rw [h1]
      rcases eIdx c with ⟨i0, k0⟩
      exact Pi.basis_apply bR ⟨i0, k0⟩
    by_cases hi : i = (eIdx c).1
    · subst hi
      have hΨ_c : (bW c (eIdx c).1 : Fin D → K) = eΨ (bW c) := by
        change (bW c (eIdx c).1 : Fin D → K) = Ψ (bW c)
        let w : W := Pi.single (M := fun j => R j) (eIdx c).1 (bR (eIdx c).1 (eIdx c).2)
        have hw : bW c = w := hbW_val
        rw [hw]
        simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_subtype]
        rw [Finset.sum_eq_single (eIdx c).1]
        · rfl
        · intro j _ hne
          change (w j : Fin D → K) = 0
          have hwj : w j = 0 := Pi.single_eq_of_ne hne _
          rw [hwj]; rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hΨ_c]
      have : bTgt.equivFun (eΨ (bW c)) r = (if r = c then 1 else 0) := by
        have h1 : eΨ (bW c) = bTgt c := rfl
        rw [h1, Module.Basis.equivFun_self]
        simp [eq_comm]
      simpa using this
    · have hzero : (bW c i : Fin D → K) = 0 := by
        rw [hbW_val]
        simp [Pi.single_eq_of_ne hi]
      rw [hzero, map_zero, Pi.zero_apply, ite_eq_right_iff.mpr (by tauto)]
  refine ⟨P, Q, hP_det, hQ_det, ?_, ?_⟩
  · intro i r c hcr
    rw [hentry i r c, ite_eq_right_iff]
    rintro ⟨_, heq⟩
    exact absurd heq (ne_of_gt hcr)
  · intro r
    refine ⟨(eIdx r).1, ?_, ?_⟩
    · dsimp only
      rw [hentry (eIdx r).1 r r]
      simp
    · intro i hi
      rw [hentry i r r] at hi
      by_contra hne
      rw [ite_eq_right_iff.mpr (by tauto)] at hi
      exact hi rfl

/-- In dimension `D ≥ 2`, strict fullness implies that deleting any single slice still leaves
an injective stack (`⋂_{i ≠ i₀} ker M_i = ⊥`), hence `∑_{i ≠ i₀} rank M_i ≥ D` and
`∑_i rank M_i ≥ D + rank M_{i₀}`. -/
theorem sum_rank_ge_dim_add_rank [DecidableEq ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hM : IsStrictlyFull M) (hD : 2 ≤ D) (i₀ : ι) :
    D + Module.finrank K (LinearMap.range (Matrix.toLin' (M i₀))) ≤
      ∑ i : ι, Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) := by
  let U : Submodule K (Fin D → K) :=
    ⨅ i ∈ (Finset.univ.erase i₀), LinearMap.ker (Matrix.toLin' (M i))
  have hU_bot : U = ⊥ := by
    by_contra hne
    have him : imageSpan M U ≤ U.map (Matrix.toLin' (M i₀)) := by
      unfold imageSpan
      rw [iSup_le_iff]
      intro i
      by_cases hi : i = i₀
      · subst hi; exact le_rfl
      · have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        have hker : U ≤ LinearMap.ker (Matrix.toLin' (M i)) :=
          biInf_le (fun j => LinearMap.ker (Matrix.toLin' (M j))) hmem
        have : U.map (Matrix.toLin' (M i)) = ⊥ := by
          rw [Submodule.eq_bot_iff]
          rintro _ ⟨x, hx, rfl⟩
          exact hker hx
        rw [this]; exact bot_le
    have hdim_le : Module.finrank K (imageSpan M U) ≤ Module.finrank K U :=
      (Submodule.finrank_mono him).trans (Submodule.finrank_map_le _ _)
    by_cases htop : U = ⊤
    · -- All slices except `i₀` vanish; pick any 1D subspace `L`, then `imageSpan M L = M_{i₀} L` has dim ≤ 1!
      have h0 : Fin D := ⟨0, by omega⟩
      let e0 : Fin D → K := Pi.single h0 1
      let L : Submodule K (Fin D → K) := K ∙ e0
      have he0_ne : e0 ≠ 0 := by
        intro heq
        have := congrFun heq h0
        simp [e0] at this
      have hL_ne_bot : L ≠ ⊥ := by
        intro hbot
        change (K ∙ e0) = ⊥ at hbot
        rw [Submodule.span_singleton_eq_bot] at hbot
        exact he0_ne hbot
      have hL_dim : Module.finrank K L = 1 := finrank_span_singleton he0_ne
      have hL_ne_top : L ≠ ⊤ := by
        intro hLt
        have : Module.finrank K L = D := by rw [hLt]; simp
        omega
      have hL_im : imageSpan M L ≤ L.map (Matrix.toLin' (M i₀)) := by
        unfold imageSpan
        rw [iSup_le_iff]
        intro i
        by_cases hi : i = i₀
        · subst hi; exact le_rfl
        · have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
          have hker : (⊤ : Submodule K (Fin D → K)) ≤ LinearMap.ker (Matrix.toLin' (M i)) := by
            rw [← htop]; exact biInf_le _ hmem
          have : L.map (Matrix.toLin' (M i)) = ⊥ := by
            rw [Submodule.eq_bot_iff]
            rintro _ ⟨x, _, rfl⟩
            exact hker trivial
          rw [this]; exact bot_le
      have hstr := hM.2 L hL_ne_bot hL_ne_top
      have hle := (Submodule.finrank_mono hL_im).trans (Submodule.finrank_map_le _ _)
      omega
    · have hstr := hM.2 U hne htop
      omega
  -- Map `K^D → Π_{i ≠ i₀} range (M_i)` is injective since its kernel is `U = ⊥`.
  let S := Finset.univ.erase i₀
  let Ψ : (Fin D → K) →ₗ[K] ((i : S) → LinearMap.range (Matrix.toLin' (M i.1))) :=
    LinearMap.pi fun i => (Matrix.toLin' (M i.1)).rangeRestrict
  have hΨ_inj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hxU : x ∈ U := by
      simp only [U, Submodule.mem_iInf, LinearMap.mem_ker]
      intro i hi
      have hix := congrFun hx ⟨i, hi⟩
      have hval : (Matrix.toLin' (M i) x : Fin D → K) = 0 := congrArg Subtype.val hix
      exact hval
    rw [hU_bot] at hxU
    exact hxU
  have hle := LinearMap.finrank_le_finrank_of_injective hΨ_inj
  rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_pi_fintype] at hle
  have hsum_erase :
      ∑ i : S, Module.finrank K (LinearMap.range (Matrix.toLin' (M i.1))) =
        ∑ i ∈ Finset.univ.erase i₀, Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) := by
    exact Finset.sum_coe_sort (Finset.univ.erase i₀)
      (fun i => Module.finrank K (LinearMap.range (Matrix.toLin' (M i))))
  rw [hsum_erase] at hle
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i => Module.finrank K (LinearMap.range (Matrix.toLin' (M i)))) (Finset.mem_univ i₀)
  omega

/-- Strictly full tuples in dimension `D ≥ 2` always have `∑_i rank M_i ≥ D + 1`. -/
theorem sum_rank_ge_dim_add_one [DecidableEq ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hM : IsStrictlyFull M) (hD : 2 ≤ D) :
    D + 1 ≤ ∑ i : ι, Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) := by
  have hge := sum_rank_ge_dim hM.1
  have hex : ∃ i₀ : ι, 1 ≤ Module.finrank K (LinearMap.range (Matrix.toLin' (M i₀))) := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : ι, Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) = 0 :=
      Finset.sum_eq_zero fun i _ => Nat.lt_one_iff.mp (hall i)
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have h := sum_rank_ge_dim_add_rank hM hD i₀
  omega

omit [Fintype ι] in
/-- No strictly full tuple in dimension `D ≥ 2` satisfies `(F)`. -/
theorem not_satisfiesF_of_strictlyFull {M : ι → Matrix (Fin D) (Fin D) K}
    (hM : IsStrictlyFull M) (hD : 2 ≤ D) : ¬ SatisfiesF M := by
  rintro ⟨P, Q, hP, hQ, htri, _⟩
  let z0 : Fin D := ⟨0, by omega⟩
  let v0 : Fin D → K := Q *ᵥ Pi.single z0 1
  let w0 : Fin D → K := P⁻¹ *ᵥ Pi.single z0 1
  let U : Submodule K (Fin D → K) := K ∙ v0
  let W : Submodule K (Fin D → K) := K ∙ w0
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    have h1 : Q⁻¹ *ᵥ v0 = Pi.single z0 1 := by
      change Q⁻¹ *ᵥ (Q *ᵥ Pi.single z0 1) = Pi.single z0 1
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at h1
    have := congrFun h1 z0
    simp at this
  have hU_dim : Module.finrank K U = 1 := finrank_span_singleton hv0_ne
  have hU_ne_bot : U ≠ ⊥ := by
    intro hbot
    change (K ∙ v0) = ⊥ at hbot
    rw [Submodule.span_singleton_eq_bot] at hbot
    exact hv0_ne hbot
  have hU_ne_top : U ≠ ⊤ := by
    intro htop
    have : Module.finrank K U = D := by rw [htop]; simp
    omega
  have him : imageSpan M U ≤ W := by
    unfold imageSpan
    rw [iSup_le_iff]
    intro i
    rw [Submodule.map_le_iff_le_comap, Submodule.span_singleton_le_iff_mem]
    change M i *ᵥ v0 ∈ W
    have hcol : (P * M i * Q) *ᵥ Pi.single z0 1 = ((P * M i * Q) z0 z0) • Pi.single z0 1 := by
      ext r
      rw [Matrix.mulVec_single_one, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      change (P * M i * Q) r z0 = (P * M i * Q) z0 z0 * (if r = z0 then 1 else 0)
      by_cases hr : r = z0
      · subst hr; simp
      · have hlt : z0 < r := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero (fun h => hr (Fin.ext h)))
        rw [htri i r z0 hlt, ite_eq_right_iff.mpr (fun h => absurd h hr), mul_zero]
    have hMi_v0 : M i *ᵥ v0 = ((P * M i * Q) z0 z0) • w0 := by
      calc M i *ᵥ v0
          = (P⁻¹ * P) *ᵥ (M i *ᵥ (Q *ᵥ Pi.single z0 1)) := by
            rw [Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec]
        _ = P⁻¹ *ᵥ ((P * M i * Q) *ᵥ Pi.single z0 1) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = P⁻¹ *ᵥ (((P * M i * Q) z0 z0) • Pi.single z0 1) := by rw [hcol]
        _ = ((P * M i * Q) z0 z0) • w0 := by rw [Matrix.mulVec_smul]
    rw [hMi_v0]
    exact Submodule.smul_mem W _ (Submodule.subset_span (Set.mem_singleton w0))
  have hW_dim : Module.finrank K W ≤ 1 := by
    by_cases hw : w0 = 0
    · change Module.finrank K (K ∙ w0) ≤ 1
      rw [hw, Submodule.span_zero_singleton, finrank_bot]
      exact zero_le_one
    · rw [finrank_span_singleton hw]
  have hstr := hM.2 U hU_ne_bot hU_ne_top
  have hle := Submodule.finrank_mono him
  omega

end RankSumAndF

section InvarianceAndBlocks

variable {K : Type*} [Field K] {D : ℕ} {ι : Type*}

/-- Left-right invertible equivalence preserves `imageSpan` dimensions. -/
lemma imageSpan_mul_mul (M : ι → Matrix (Fin D) (Fin D) K)
    (P Q : Matrix (Fin D) (Fin D) K) (U : Submodule K (Fin D → K)) :
    imageSpan (fun i => P * M i * Q) U =
      (imageSpan M (U.map (Matrix.toLin' Q))).map (Matrix.toLin' P) := by
  unfold imageSpan
  rw [Submodule.map_iSup]
  congr 1; ext i
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  have h : ((Matrix.toLin' P).comp (Matrix.toLin' (M i))).comp (Matrix.toLin' Q) =
      Matrix.toLin' (P * M i * Q) := by
    simp [Matrix.toLin'_mul]
  rw [h]

lemma finrank_map_eq_of_inj {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : Function.Injective f)
    (U : Submodule K V) : Module.finrank K (U.map f) = Module.finrank K U :=
  (Submodule.equivMapOfInjective f hf U).finrank_eq.symm

lemma finrank_map_toLin'_of_isUnit {A : Matrix (Fin D) (Fin D) K} (hA : IsUnit A.det)
    (U : Submodule K (Fin D → K)) :
    Module.finrank K (U.map (Matrix.toLin' A)) = Module.finrank K U := by
  have hinj : Function.Injective (Matrix.toLin' A) := by
    intro x y hxy
    have h1 : A⁻¹ *ᵥ (A *ᵥ x) = A⁻¹ *ᵥ (A *ᵥ y) := congrArg (A⁻¹ *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA] using h1
  exact finrank_map_eq_of_inj hinj U

theorem isFull_mul_mul {M : ι → Matrix (Fin D) (Fin D) K}
    {P Q : Matrix (Fin D) (Fin D) K} (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (hM : IsFull M) : IsFull (fun i => P * M i * Q) := by
  intro U
  rw [imageSpan_mul_mul, finrank_map_toLin'_of_isUnit hP]
  have h1 := hM (U.map (Matrix.toLin' Q))
  rw [finrank_map_toLin'_of_isUnit hQ] at h1
  exact h1

theorem isFull_mul_mul_iff {M : ι → Matrix (Fin D) (Fin D) K}
    {P Q : Matrix (Fin D) (Fin D) K} (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    IsFull (fun i => P * M i * Q) ↔ IsFull M := by
  constructor
  · intro h
    have hP' : IsUnit P⁻¹.det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hP.ne_zero)
    have hQ' : IsUnit Q⁻¹.det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hQ.ne_zero)
    have h2 := isFull_mul_mul hP' hQ' h
    have heq : (fun i => P⁻¹ * (P * M i * Q) * Q⁻¹) = M := by
      funext i
      calc P⁻¹ * (P * M i * Q) * Q⁻¹
          = (P⁻¹ * P) * M i * (Q * Q⁻¹) := by simp [Matrix.mul_assoc]
        _ = M i := by rw [Matrix.nonsing_inv_mul P hP, Matrix.mul_nonsing_inv Q hQ,
                          Matrix.one_mul, Matrix.mul_one]
    rwa [heq] at h2
  · exact isFull_mul_mul hP hQ

theorem satisfiesF_mul_mul_iff {M : ι → Matrix (Fin D) (Fin D) K}
    {P Q : Matrix (Fin D) (Fin D) K} (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    SatisfiesF (fun i => P * M i * Q) ↔ SatisfiesF M := by
  constructor
  · rintro ⟨P', Q', hP', hQ', htri, hdiag⟩
    refine ⟨P' * P, Q * Q', ?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_mul]; exact hP'.mul hP
    · rw [Matrix.det_mul]; exact hQ.mul hQ'
    · intro i; simpa [Matrix.mul_assoc] using htri i
    · intro r; simpa [Matrix.mul_assoc] using hdiag r
  · rintro ⟨P', Q', hP', hQ', htri, hdiag⟩
    have hPinv : IsUnit P⁻¹.det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hP.ne_zero)
    have hQinv : IsUnit Q⁻¹.det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hQ.ne_zero)
    refine ⟨P' * P⁻¹, Q⁻¹ * Q', ?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_mul]; exact hP'.mul hPinv
    · rw [Matrix.det_mul]; exact hQinv.mul hQ'
    · intro i
      have heq : P' * P⁻¹ * (P * M i * Q) * (Q⁻¹ * Q') = P' * M i * Q' := by
        calc P' * P⁻¹ * (P * M i * Q) * (Q⁻¹ * Q')
            = P' * (P⁻¹ * P) * M i * (Q * Q⁻¹) * Q' := by simp [Matrix.mul_assoc]
          _ = P' * M i * Q' := by
              rw [Matrix.nonsing_inv_mul P hP, Matrix.mul_nonsing_inv Q hQ,
                  Matrix.mul_one, Matrix.mul_one]
      rw [heq]; exact htri i
    · intro r
      have heq : ∀ i, P' * P⁻¹ * (P * M i * Q) * (Q⁻¹ * Q') = P' * M i * Q' := fun i => by
        calc P' * P⁻¹ * (P * M i * Q) * (Q⁻¹ * Q')
            = P' * (P⁻¹ * P) * M i * (Q * Q⁻¹) * Q' := by simp [Matrix.mul_assoc]
          _ = P' * M i * Q' := by
              rw [Matrix.nonsing_inv_mul P hP, Matrix.mul_nonsing_inv Q hQ,
                  Matrix.mul_one, Matrix.mul_one]
      simpa [heq] using hdiag r

/-- Reindexing equivalence `Fin D₁ ⊕ Fin D₂ ≃ Fin D` given `D₁ + D₂ = D`. -/
def blockSplitEquiv {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D) : Fin D₁ ⊕ Fin D₂ ≃ Fin D :=
  finSumFinEquiv.trans (finCongr h)

/-- Block-upper-triangular `D × D` matrix formed from `A : D₁ × D₁`, `C : D₁ × D₂`, `0`, `B : D₂ × D₂`. -/
def blockSplitMatrix {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D)
    (A : Matrix (Fin D₁) (Fin D₁) K) (C : Matrix (Fin D₁) (Fin D₂) K)
    (B : Matrix (Fin D₂) (Fin D₂) K) : Matrix (Fin D) (Fin D) K :=
  (Matrix.fromBlocks A C 0 B).reindex (blockSplitEquiv h) (blockSplitEquiv h)

lemma blockSplitMatrix_mul {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D)
    (A₁ A₂ : Matrix (Fin D₁) (Fin D₁) K) (C₁ C₂ : Matrix (Fin D₁) (Fin D₂) K)
    (B₁ B₂ : Matrix (Fin D₂) (Fin D₂) K) :
    blockSplitMatrix h A₁ C₁ B₁ * blockSplitMatrix h A₂ C₂ B₂ =
      blockSplitMatrix h (A₁ * A₂) (A₁ * C₂ + C₁ * B₂) (B₁ * B₂) := by
  unfold blockSplitMatrix
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv _ _ _ (blockSplitEquiv h).symm _, Matrix.fromBlocks_multiply]
  simp

lemma blockSplitMatrix_det {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D)
    (A : Matrix (Fin D₁) (Fin D₁) K) (C : Matrix (Fin D₁) (Fin D₂) K)
    (B : Matrix (Fin D₂) (Fin D₂) K) :
    (blockSplitMatrix h A C B).det = A.det * B.det := by
  unfold blockSplitMatrix
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

lemma blockSplitMatrix_apply_inl_inl {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D)
    (A : Matrix (Fin D₁) (Fin D₁) K) (C : Matrix (Fin D₁) (Fin D₂) K)
    (B : Matrix (Fin D₂) (Fin D₂) K) (r c : Fin D₁) :
    blockSplitMatrix h A C B (blockSplitEquiv h (Sum.inl r)) (blockSplitEquiv h (Sum.inl c)) = A r c := by
  simp [blockSplitMatrix]

lemma blockSplitMatrix_apply_inl_inr {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D)
    (A : Matrix (Fin D₁) (Fin D₁) K) (C : Matrix (Fin D₁) (Fin D₂) K)
    (B : Matrix (Fin D₂) (Fin D₂) K) (r : Fin D₁) (c : Fin D₂) :
    blockSplitMatrix h A C B (blockSplitEquiv h (Sum.inl r)) (blockSplitEquiv h (Sum.inr c)) = C r c := by
  simp [blockSplitMatrix]

lemma blockSplitMatrix_apply_inr_inl {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D)
    (A : Matrix (Fin D₁) (Fin D₁) K) (C : Matrix (Fin D₁) (Fin D₂) K)
    (B : Matrix (Fin D₂) (Fin D₂) K) (r : Fin D₂) (c : Fin D₁) :
    blockSplitMatrix h A C B (blockSplitEquiv h (Sum.inr r)) (blockSplitEquiv h (Sum.inl c)) = 0 := by
  simp [blockSplitMatrix]

lemma blockSplitMatrix_apply_inr_inr {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D)
    (A : Matrix (Fin D₁) (Fin D₁) K) (C : Matrix (Fin D₁) (Fin D₂) K)
    (B : Matrix (Fin D₂) (Fin D₂) K) (r c : Fin D₂) :
    blockSplitMatrix h A C B (blockSplitEquiv h (Sum.inr r)) (blockSplitEquiv h (Sum.inr c)) = B r c := by
  simp [blockSplitMatrix]

lemma blockSplitEquiv_inl_lt_inr {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D)
    (a : Fin D₁) (b : Fin D₂) :
    blockSplitEquiv h (Sum.inl a) < blockSplitEquiv h (Sum.inr b) := by
  simp only [blockSplitEquiv, Equiv.trans_apply, finCongr_apply, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  omega

lemma blockSplitEquiv_inl_lt_iff {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D) (a₁ a₂ : Fin D₁) :
    blockSplitEquiv h (Sum.inl a₁) < blockSplitEquiv h (Sum.inl a₂) ↔ a₁ < a₂ := by
  simp only [blockSplitEquiv, Equiv.trans_apply, finCongr_apply, finSumFinEquiv_apply_left,
    Fin.lt_def, Fin.val_cast, Fin.val_castAdd]

lemma blockSplitEquiv_inr_lt_iff {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D) (b₁ b₂ : Fin D₂) :
    blockSplitEquiv h (Sum.inr b₁) < blockSplitEquiv h (Sum.inr b₂) ↔ b₁ < b₂ := by
  simp only [blockSplitEquiv, Equiv.trans_apply, finCongr_apply, finSumFinEquiv_apply_right,
    Fin.lt_def, Fin.val_cast, Fin.val_natAdd, add_lt_add_iff_left]

lemma isUpperTri_blockSplitMatrix {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D)
    {A : Matrix (Fin D₁) (Fin D₁) K} {C : Matrix (Fin D₁) (Fin D₂) K}
    {B : Matrix (Fin D₂) (Fin D₂) K} (hA : IsUpperTri A) (hB : IsUpperTri B) :
    IsUpperTri (blockSplitMatrix h A C B) := by
  intro r c hcr
  obtain ⟨sr, rfl⟩ : ∃ sr, blockSplitEquiv h sr = r := ⟨(blockSplitEquiv h).symm r, (blockSplitEquiv h).apply_symm_apply r⟩
  obtain ⟨sc, rfl⟩ : ∃ sc, blockSplitEquiv h sc = c := ⟨(blockSplitEquiv h).symm c, (blockSplitEquiv h).apply_symm_apply c⟩
  cases sr with
  | inl r₁ =>
    cases sc with
    | inl c₁ =>
      rw [blockSplitMatrix_apply_inl_inl]
      exact hA r₁ c₁ ((blockSplitEquiv_inl_lt_iff h c₁ r₁).mp hcr)
    | inr c₂ =>
      exact absurd hcr (not_lt.mpr (blockSplitEquiv_inl_lt_inr h r₁ c₂).le)
  | inr r₂ =>
    cases sc with
    | inl c₁ =>
      exact blockSplitMatrix_apply_inr_inl h A C B r₂ c₁
    | inr c₂ =>
      rw [blockSplitMatrix_apply_inr_inr]
      exact hB r₂ c₂ ((blockSplitEquiv_inr_lt_iff h c₂ r₂).mp hcr)

/-- If both diagonal blocks of a block-upper-triangular tuple satisfy `(F)`, then so does the whole tuple. -/
theorem satisfiesF_blockSplitMatrix {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D)
    {A : ι → Matrix (Fin D₁) (Fin D₁) K} {C : ι → Matrix (Fin D₁) (Fin D₂) K}
    {B : ι → Matrix (Fin D₂) (Fin D₂) K}
    (hA : SatisfiesF A) (hB : SatisfiesF B) :
    SatisfiesF (fun i => blockSplitMatrix h (A i) (C i) (B i)) := by
  rcases hA with ⟨P₁, Q₁, hP₁, hQ₁, htri₁, hdiag₁⟩
  rcases hB with ⟨P₂, Q₂, hP₂, hQ₂, htri₂, hdiag₂⟩
  let P := blockSplitMatrix h P₁ 0 P₂
  let Q := blockSplitMatrix h Q₁ 0 Q₂
  have hP : IsUnit P.det := by rw [blockSplitMatrix_det]; exact hP₁.mul hP₂
  have hQ : IsUnit Q.det := by rw [blockSplitMatrix_det]; exact hQ₁.mul hQ₂
  have hprod : ∀ i, P * blockSplitMatrix h (A i) (C i) (B i) * Q =
      blockSplitMatrix h (P₁ * A i * Q₁) (P₁ * C i * Q₂) (P₂ * B i * Q₂) := by
    intro i
    simp only [P, Q, blockSplitMatrix_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  refine ⟨P, Q, hP, hQ, ?_, ?_⟩
  · intro i
    rw [hprod i]
    exact isUpperTri_blockSplitMatrix h (htri₁ i) (htri₂ i)
  · intro r
    set e := blockSplitEquiv h
    obtain ⟨sr, rfl⟩ : ∃ sr, e sr = r := ⟨e.symm r, e.apply_symm_apply r⟩
    cases sr with
    | inl r₁ =>
      have hdiag_eq : ∀ i, (P * blockSplitMatrix h (A i) (C i) (B i) * Q) (e (Sum.inl r₁)) (e (Sum.inl r₁)) =
          (P₁ * A i * Q₁) r₁ r₁ := fun i => by
        rw [hprod i]
        simp [blockSplitMatrix, e]
      simpa [hdiag_eq] using hdiag₁ r₁
    | inr r₂ =>
      have hdiag_eq : ∀ i, (P * blockSplitMatrix h (A i) (C i) (B i) * Q) (e (Sum.inr r₂)) (e (Sum.inr r₂)) =
          (P₂ * B i * Q₂) r₂ r₂ := fun i => by
        rw [hprod i]
        simp [blockSplitMatrix, e]
      simpa [hdiag_eq] using hdiag₂ r₂

/-- Given any subspace `U ≤ K^D` with `finrank U = D₁` and `D₁ + D₂ = D`, there exists an
invertible matrix `Q : Matrix (Fin D) (Fin D) K` whose first `D₁` columns form a basis of `U`. -/
lemma exists_basis_matrix_adapted {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D)
    (U : Submodule K (Fin D → K)) (hU : Module.finrank K U = D₁) :
    ∃ Q : Matrix (Fin D) (Fin D) K, IsUnit Q.det ∧
      (∀ x : Fin D → K, x ∈ U ↔ ∀ b : Fin D₂, (Q⁻¹ *ᵥ x) (blockSplitEquiv h (Sum.inr b)) = 0) := by
  obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
  have hV : Module.finrank K V = D₂ := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hUV
    have htop : Module.finrank K (Fin D → K) = D := by simp
    omega
  let bU : Module.Basis (Fin D₁) K U := (Module.finBasis K U).reindex (finCongr hU)
  let bV : Module.Basis (Fin D₂) K V := (Module.finBasis K V).reindex (finCongr hV)
  let eSplit : (U × V) ≃ₗ[K] (Fin D → K) := Submodule.prodEquivOfIsCompl U V hUV
  let bProd : Module.Basis (Fin D₁ ⊕ Fin D₂) K (U × V) := bU.prod bV
  let b : Module.Basis (Fin D) K (Fin D → K) := (bProd.map eSplit).reindex (blockSplitEquiv h)
  let Q : Matrix (Fin D) (Fin D) K := LinearMap.toMatrix' b.equivFun.symm.toLinearMap
  have hQinv_eq : Q⁻¹ = LinearMap.toMatrix' b.equivFun.toLinearMap := by
    have hmul : Q * LinearMap.toMatrix' b.equivFun.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have : b.equivFun.symm.toLinearMap.comp b.equivFun.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [this, LinearMap.toMatrix'_id]
    have hQdet : IsUnit Q.det := by
      have hdet := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
    calc Q⁻¹ = Q⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = Q⁻¹ * (Q * LinearMap.toMatrix' b.equivFun.toLinearMap) := by rw [hmul]
      _ = (Q⁻¹ * Q) * LinearMap.toMatrix' b.equivFun.toLinearMap := (Matrix.mul_assoc _ _ _).symm
      _ = LinearMap.toMatrix' b.equivFun.toLinearMap := by
          rw [Matrix.nonsing_inv_mul Q hQdet, Matrix.one_mul]
  have hQ : IsUnit Q.det := by
    have hmul : Q * Q⁻¹ = 1 := by
      rw [hQinv_eq, ← LinearMap.toMatrix'_comp]
      have : b.equivFun.symm.toLinearMap.comp b.equivFun.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [this, LinearMap.toMatrix'_id]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  refine ⟨Q, hQ, fun x => ?_⟩
  have hQinv_vec : Q⁻¹ *ᵥ x = b.equivFun x := by
    rw [hQinv_eq]
    change Matrix.toLin' (LinearMap.toMatrix' b.equivFun.toLinearMap) x = b.equivFun x
    rw [Matrix.toLin'_toMatrix']
    rfl
  rw [hQinv_vec]
  -- Evaluate `b.equivFun x (e (Sum.inr b₂))` via `eSplit.symm x = (u, v)`!
  have hrepr : ∀ b₂ : Fin D₂,
      b.equivFun x (blockSplitEquiv h (Sum.inr b₂)) = bV.equivFun (eSplit.symm x).2 b₂ := by
    intro b₂
    simp only [b, Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply,
      Equiv.symm_apply_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
      bProd, Module.Basis.prod_repr_inr]
  simp_rw [hrepr]
  constructor
  · intro hx b₂
    have hv0 : (eSplit.symm x).2 = 0 := by
      have h1 : eSplit (⟨x, hx⟩, 0) = x := by simp [eSplit]
      have h2 : eSplit.symm x = (⟨x, hx⟩, 0) := eSplit.injective (by simp [h1])
      rw [h2]
    rw [hv0, map_zero, Pi.zero_apply]
  · intro hall
    have hv0 : (eSplit.symm x).2 = 0 := by
      apply bV.equivFun.injective
      ext b₂
      simp [hall b₂]
    have hx_eq : x = ((eSplit.symm x).1 : Fin D → K) := by
      have h1 := eSplit.apply_symm_apply x
      have h2 : eSplit (eSplit.symm x) = ((eSplit.symm x).1 : Fin D → K) + ((eSplit.symm x).2 : Fin D → K) := rfl
      rw [h2, hv0] at h1
      simpa using h1.symm
    rw [hx_eq]
    exact (eSplit.symm x).1.2

/-- **Block-Upper-Triangular Splitting along a Tight Subspace**:
If `M` is full and `U` is a proper nonzero subspace with `dim (imageSpan M U) = dim U = D₁`
(`1 ≤ D₁ < D`), then invertible changes `P, Q` over `K` put `M` in block-upper-triangular form
with full diagonal blocks `A` (size `D₁`) and `B` (size `D₂ = D - D₁`). -/
theorem block_upper_triangular_of_tight {M : ι → Matrix (Fin D) (Fin D) K}
    (hM : IsFull M) (U : Submodule K (Fin D → K))
    (hU0 : U ≠ ⊥) (hUtop : U ≠ ⊤)
    (htight : Module.finrank K (imageSpan M U) = Module.finrank K U) :
    ∃ (D₁ D₂ : ℕ) (h : D₁ + D₂ = D), 1 ≤ D₁ ∧ 1 ≤ D₂ ∧
      ∃ (P Q : Matrix (Fin D) (Fin D) K)
        (A : ι → Matrix (Fin D₁) (Fin D₁) K)
        (C : ι → Matrix (Fin D₁) (Fin D₂) K)
        (B : ι → Matrix (Fin D₂) (Fin D₂) K),
        IsUnit P.det ∧ IsUnit Q.det ∧
        (∀ i, P * M i * Q = blockSplitMatrix h (A i) (C i) (B i)) ∧
        IsFull A ∧ IsFull B := by
  set D₁ := Module.finrank K U
  have hD₁_pos : 1 ≤ D₁ :=
    Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hU0))
  have hD₁_lt : D₁ < D := by
    by_contra hge
    push Not at hge
    have hle : D₁ ≤ D := by simpa using Submodule.finrank_le U
    exact hUtop (Submodule.eq_top_of_finrank_eq (by simpa using le_antisymm hle hge))
  set D₂ := D - D₁
  have hsum : D₁ + D₂ = D := Nat.add_sub_of_le hD₁_lt.le
  have hD₂_pos : 1 ≤ D₂ := by omega
  obtain ⟨Q, hQ, hQ_mem⟩ := exists_basis_matrix_adapted hsum U rfl
  obtain ⟨Pinv, hPinv, hPinv_mem⟩ := exists_basis_matrix_adapted hsum (imageSpan M U) htight
  let P := Pinv⁻¹
  have hP : IsUnit P.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hPinv.ne_zero)
  set e := blockSplitEquiv hsum
  let A : ι → Matrix (Fin D₁) (Fin D₁) K :=
    fun i a₁ a₂ => (P * M i * Q) (e (Sum.inl a₁)) (e (Sum.inl a₂))
  let C : ι → Matrix (Fin D₁) (Fin D₂) K :=
    fun i a₁ b₂ => (P * M i * Q) (e (Sum.inl a₁)) (e (Sum.inr b₂))
  let B : ι → Matrix (Fin D₂) (Fin D₂) K :=
    fun i b₁ b₂ => (P * M i * Q) (e (Sum.inr b₁)) (e (Sum.inr b₂))
  -- Lower-left block vanishes because `M i U ≤ imageSpan M U`.
  have hLL_zero : ∀ i (b₁ : Fin D₂) (a₂ : Fin D₁),
      (P * M i * Q) (e (Sum.inr b₁)) (e (Sum.inl a₂)) = 0 := by
    intro i b₁ a₂
    let v : Fin D → K := Q *ᵥ Pi.single (e (Sum.inl a₂)) 1
    have hvU : v ∈ U := by
      rw [hQ_mem]
      intro b
      have h1 : Q⁻¹ *ᵥ v = Pi.single (e (Sum.inl a₂)) 1 := by
        change Q⁻¹ *ᵥ (Q *ᵥ Pi.single (e (Sum.inl a₂)) 1) = Pi.single (e (Sum.inl a₂)) 1
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q hQ, Matrix.one_mulVec]
      rw [h1, Pi.single_eq_of_ne]
      intro heq
      have := e.injective heq
      exact Sum.inr_ne_inl this
    have hMv : M i *ᵥ v ∈ imageSpan M U := by
      apply Submodule.mem_iSup_of_mem i
      exact ⟨v, hvU, rfl⟩
    have h0 := (hPinv_mem (M i *ᵥ v)).mp hMv b₁
    have heq : (P * M i * Q) (e (Sum.inr b₁)) (e (Sum.inl a₂)) = (Pinv⁻¹ *ᵥ (M i *ᵥ v)) (e (Sum.inr b₁)) := by
      have hmul : (P * M i * Q) *ᵥ Pi.single (e (Sum.inl a₂)) 1 = Pinv⁻¹ *ᵥ (M i *ᵥ v) := by
        simp only [P, v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have hcol : (P * M i * Q) (e (Sum.inr b₁)) (e (Sum.inl a₂)) =
          ((P * M i * Q) *ᵥ Pi.single (e (Sum.inl a₂)) 1) (e (Sum.inr b₁)) := by
        rw [Matrix.mulVec_single_one]; rfl
      rw [hcol, hmul]
    rw [heq]; exact h0
  have hblock : ∀ i, P * M i * Q = blockSplitMatrix hsum (A i) (C i) (B i) := by
    intro i
    ext r c
    obtain ⟨sr, rfl⟩ : ∃ sr, blockSplitEquiv hsum sr = r :=
      ⟨(blockSplitEquiv hsum).symm r, (blockSplitEquiv hsum).apply_symm_apply r⟩
    obtain ⟨sc, rfl⟩ : ∃ sc, blockSplitEquiv hsum sc = c :=
      ⟨(blockSplitEquiv hsum).symm c, (blockSplitEquiv hsum).apply_symm_apply c⟩
    cases sr with
    | inl r₁ =>
      cases sc with
      | inl c₁ => rw [blockSplitMatrix_apply_inl_inl]
      | inr c₂ => rw [blockSplitMatrix_apply_inl_inr]
    | inr r₂ =>
      cases sc with
      | inl c₁ => rw [blockSplitMatrix_apply_inr_inl]; exact hLL_zero i r₂ c₁
      | inr c₂ => rw [blockSplitMatrix_apply_inr_inr]
  have hPMQ_full : IsFull (fun i => P * M i * Q) := isFull_mul_mul hP hQ hM
  -- Prove `IsFull A` via embedding `K^{D₁} ↪ K^D`.
  let ι₁ : (Fin D₁ → K) →ₗ[K] (Fin D → K) :=
    { toFun := fun x r => match e.symm r with | Sum.inl a => x a | Sum.inr _ => 0
      map_add' := fun x y => by ext r; dsimp; cases h : e.symm r <;> simp
      map_smul' := fun c x => by ext r; dsimp; cases h : e.symm r <;> simp }
  have hι₁_inj : Function.Injective ι₁ := by
    intro x y hxy
    ext a
    have := congrFun hxy (e (Sum.inl a))
    simpa [ι₁] using this
  have hA_full : IsFull A := by
    intro U₁
    have hmap : imageSpan (fun i => P * M i * Q) (U₁.map ι₁) ≤ (imageSpan A U₁).map ι₁ := by
      unfold imageSpan
      rw [iSup_le_iff]
      intro i
      rw [Submodule.map_le_iff_le_comap]
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨A i *ᵥ x, Submodule.mem_iSup_of_mem i ⟨x, hx, rfl⟩, ?_⟩
      ext r
      obtain ⟨sr, rfl⟩ : ∃ sr, e sr = r := ⟨e.symm r, e.apply_symm_apply r⟩
      change (ι₁ (A i *ᵥ x)) (e sr) = ((P * M i * Q) *ᵥ ι₁ x) (e sr)
      rw [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      cases sr with
      | inl r₁ =>
        simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, mul_zero,
          Finset.sum_const_zero, add_zero]
        rfl
      | inr r₂ =>
        simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, mul_zero,
          Finset.sum_const_zero, add_zero]
        symm
        exact Finset.sum_eq_zero fun a _ => by rw [hLL_zero i r₂ a, zero_mul]
    have h1 := hPMQ_full (U₁.map ι₁)
    have h2 := Submodule.finrank_mono hmap
    rw [finrank_map_eq_of_inj hι₁_inj] at h1
    rw [finrank_map_eq_of_inj hι₁_inj] at h2
    exact h1.trans h2
  -- Prove `IsFull B` via projection `π₂ : K^D → K^{D₂}` (`x ↦ x ∘ e ∘ inr`).
  let π₂ : (Fin D → K) →ₗ[K] (Fin D₂ → K) :=
    { toFun := fun x b => x (e (Sum.inr b))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ₂_surj : Function.Surjective π₂ := by
    intro y
    refine ⟨fun r => match e.symm r with | Sum.inl _ => 0 | Sum.inr b => y b, ?_⟩
    ext b; simp [π₂]
  have hker_dim : Module.finrank K (LinearMap.ker π₂) = D₁ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker π₂
    rw [LinearMap.range_eq_top.mpr hπ₂_surj] at h1
    simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at h1
    omega
  have hcomap_dim : ∀ W₂ : Submodule K (Fin D₂ → K),
      Module.finrank K (W₂.comap π₂) = D₁ + Module.finrank K W₂ := by
    intro W₂
    have h1 := LinearMap.finrank_range_add_finrank_ker (π₂.domRestrict (W₂.comap π₂))
    have hrange : LinearMap.range (π₂.domRestrict (W₂.comap π₂)) = W₂ := by
      ext y
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact hx
      · intro hy
        obtain ⟨x, rfl⟩ := hπ₂_surj y
        exact ⟨⟨x, hy⟩, rfl⟩
    have hker : Module.finrank K (LinearMap.ker (π₂.domRestrict (W₂.comap π₂))) = D₁ := by
      have hker_eq : (LinearMap.ker (π₂.domRestrict (W₂.comap π₂))).map (W₂.comap π₂).subtype =
          LinearMap.ker π₂ := by
        ext x
        simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
          Submodule.coe_subtype, Subtype.exists, Submodule.mem_comap]
        constructor
        · rintro ⟨_, _, h0, rfl⟩; exact h0
        · intro h0; exact ⟨x, by rw [h0]; exact W₂.zero_mem, h0, rfl⟩
      rw [← hker_dim, ← hker_eq]
      exact (finrank_map_eq_of_inj (W₂.comap π₂).injective_subtype _).symm
    rw [hrange, hker] at h1
    omega
  have hB_full : IsFull B := by
    intro U₂
    have hmap : imageSpan (fun i => P * M i * Q) (U₂.comap π₂) ≤ (imageSpan B U₂).comap π₂ := by
      unfold imageSpan
      rw [iSup_le_iff]
      intro i
      rw [Submodule.map_le_iff_le_comap]
      intro x hx
      have hcomm : π₂ ((P * M i * Q) *ᵥ x) = B i *ᵥ π₂ x := by
        ext r₂
        change ((P * M i * Q) *ᵥ x) (e (Sum.inr r₂)) = (B i *ᵥ π₂ x) r₂
        rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
        have hzero : ∑ a : Fin D₁, (P * M i * Q) (e (Sum.inr r₂)) (e (Sum.inl a)) * x (e (Sum.inl a)) = 0 :=
          Finset.sum_eq_zero fun a _ => by rw [hLL_zero i r₂ a, zero_mul]
        rw [hzero, zero_add]
        rfl
      change π₂ ((P * M i * Q) *ᵥ x) ∈ ⨆ j, U₂.map (Matrix.toLin' (B j))
      rw [hcomm]
      exact Submodule.mem_iSup_of_mem i ⟨π₂ x, hx, rfl⟩
    have h1 := hPMQ_full (U₂.comap π₂)
    have h2 := Submodule.finrank_mono hmap
    rw [hcomap_dim U₂] at h1
    rw [hcomap_dim (imageSpan B U₂)] at h2
    omega
  exact ⟨D₁, D₂, hsum, hD₁_pos, hD₂_pos, P, Q, A, C, B, hP, hQ, hblock, hA_full, hB_full⟩

lemma det_map_eq {L : Type*} [Field L] (f : K →+* L) (A : Matrix (Fin D) (Fin D) K) :
    (A.map f).det = f A.det :=
  (f.map_det A).symm

/-- **Condition `(F)` descends across arbitrary field extensions**:
For any ring homomorphism `f : K →+* L` between fields, `M` satisfies `(F)` over `K`
if and only if `M.map f` satisfies `(F)` over `L`. -/
theorem satisfiesF_map_iff [Fintype ι] [DecidableEq ι] {L : Type*} [Field L]
    (f : K →+* L) (M : ι → Matrix (Fin D) (Fin D) K) :
    SatisfiesF (fun i => (M i).map f) ↔ SatisfiesF M := by
  constructor
  · -- Descent direction via flag-quotient induction on `D`.
    intro hFL
    rw [satisfiesF_iff_sum] at hFL ⊢
    rcases hFL with ⟨hA_L, Q_L, hQ_L, htri_L, hdiag_L⟩
    set A := ∑ i, M i
    have hA_map : (∑ i, (M i).map f) = A.map f := by
      ext r c; simp [A, Matrix.sum_apply, map_sum]
    have hA_det : IsUnit A.det := by
      rw [hA_map, det_map_eq] at hA_L
      exact isUnit_iff_ne_zero.mpr fun h0 => hA_L.ne_zero (by rw [h0, map_zero])
    refine ⟨hA_det, ?_⟩
    set B : ι → Matrix (Fin D) (Fin D) K := fun i => A⁻¹ * M i
    have hB_sum : ∑ i, B i = 1 := by
      simp only [B, ← Matrix.mul_sum]
      exact Matrix.nonsing_inv_mul A hA_det
    -- Define the flag-based invariant over `L` for strong induction on dimension `d`.
    have hdesc : ∀ (d : ℕ) (T : ι → Matrix (Fin d) (Fin d) K),
        (∑ i, T i = 1) →
        (∃ (F : Fin (d + 1) → Submodule L (Fin d → L)),
          F 0 = ⊥ ∧ F (Fin.last d) = ⊤ ∧
          (∀ k : Fin d, F k.castSucc ≤ F k.succ) ∧
          (∀ k : Fin d, ∃ i₀ : ι, ∀ i (x : Fin d → L), x ∈ F k.succ →
            (T i).map f *ᵥ x - (if i = i₀ then (1 : L) else 0) • x ∈ F k.castSucc)) →
        ∃ Q : Matrix (Fin d) (Fin d) K, IsUnit Q.det ∧
          (∀ i, IsUpperTri (Q⁻¹ * T i * Q)) ∧
          (∀ r : Fin d, ∃ i₀ : ι, ∀ i : ι, (Q⁻¹ * T i * Q) r r = if i = i₀ then 1 else 0) := by
      intro d
      induction d with
      | zero =>
        intro T _ _
        refine ⟨1, by simp, fun _ r => r.elim0, fun r => r.elim0⟩
      | succ n ih =>
        intro T hTsum ⟨F, hF0, hFtop, hFmono, hFstep⟩
        -- Matrices in `M_{n+1}(K)` that strictly lower the flag `F` over `L`.
        let Iset : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
          { X | ∀ (k : Fin (n + 1)) (x : Fin (n + 1) → L), x ∈ F k.succ → X.map f *ᵥ x ∈ F k.castSucc }
        have hT_pres : ∀ i (k : Fin (n + 1)) (x : Fin (n + 1) → L),
            x ∈ F k.succ → (T i).map f *ᵥ x ∈ F k.succ := by
          intro i k x hx
          obtain ⟨i₀, hi₀⟩ := hFstep k
          have hsub := hi₀ i x hx
          have hmem : (T i).map f *ᵥ x - (if i = i₀ then (1 : L) else 0) • x ∈ F k.succ :=
            hFmono k hsub
          have hsc : (if i = i₀ then (1 : L) else 0) • x ∈ F k.succ := (F k.succ).smul_mem _ hx
          simpa using (F k.succ).add_mem hmem hsc
        have hT_idem : ∀ i, T i * T i - T i ∈ Iset := by
          intro i k x hx
          obtain ⟨i₀, hi₀⟩ := hFstep k
          set c : L := if i = i₀ then 1 else 0
          have hc2 : c * c = c := by by_cases h : i = i₀ <;> simp [c, h]
          have h1 : (T i).map f *ᵥ x - c • x ∈ F k.castSucc := hi₀ i x hx
          have h2 : (T i).map f *ᵥ ((T i).map f *ᵥ x - c • x) ∈ F k.castSucc := by
            have hpres_all : ∀ m : Fin (n + 2), ∀ y ∈ F m, (T i).map f *ᵥ y ∈ F m := by
              intro m
              cases m using Fin.cases with
              | zero =>
                intro y hy; rw [hF0, Submodule.mem_bot] at hy; rw [hF0, hy, Matrix.mulVec_zero]; exact Submodule.zero_mem _
              | succ m' => exact hT_pres i m'
            exact hpres_all k.castSucc _ h1
          have h3 : (T i * T i - T i).map f *ᵥ x =
              (T i).map f *ᵥ ((T i).map f *ᵥ x - c • x) + (c - 1) • ((T i).map f *ᵥ x - c • x) := by
            have hsub : (T i * T i - T i).map f = (T i * T i).map f - (T i).map f := by
              ext r s; exact map_sub f _ _
            rw [hsub, Matrix.map_mul, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
                Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub, sub_smul, sub_smul, one_smul,
                one_smul, smul_smul, hc2]
            abel
          rw [h3]
          exact (F k.castSucc).add_mem h2 ((F k.castSucc).smul_mem _ h1)
        have hT_orth : ∀ i j, i ≠ j → T i * T j ∈ Iset := by
          intro i j hij k x hx
          obtain ⟨i₀, hi₀⟩ := hFstep k
          set ci : L := if i = i₀ then 1 else 0
          set cj : L := if j = i₀ then 1 else 0
          have hcicj : ci * cj = 0 := by
            by_cases hi : i = i₀
            · have hj : j ≠ i₀ := fun h => hij (hi.trans h.symm)
              simp [ci, cj, hi, hj]
            · simp [ci, hi]
          have hpres_all : ∀ m : Fin (n + 2), ∀ y ∈ F m, (T i).map f *ᵥ y ∈ F m := by
            intro m
            cases m using Fin.cases with
            | zero =>
              intro y hy; rw [hF0, Submodule.mem_bot] at hy; rw [hF0, hy, Matrix.mulVec_zero]; exact Submodule.zero_mem _
            | succ m' => exact hT_pres i m'
          have hj1 : (T j).map f *ᵥ x - cj • x ∈ F k.castSucc := hi₀ j x hx
          have hi1 : (T i).map f *ᵥ x - ci • x ∈ F k.castSucc := hi₀ i x hx
          have h2 : (T i).map f *ᵥ ((T j).map f *ᵥ x - cj • x) ∈ F k.castSucc :=
            hpres_all k.castSucc _ hj1
          have h3 : (T i * T j).map f *ᵥ x =
              (T i).map f *ᵥ ((T j).map f *ᵥ x - cj • x) + cj • ((T i).map f *ᵥ x - ci • x) := by
            rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
                smul_sub, smul_smul, mul_comm cj ci, hcicj, zero_smul, sub_zero, sub_add_cancel]
          rw [h3]
          exact (F k.castSucc).add_mem h2 ((F k.castSucc).smul_mem _ hi1)
        -- Find a nonzero vector `w ∈ K^{n+1}` annihilated by all `X ∈ Iset`!
        let V : ℕ → Submodule K (Fin (n + 1) → K) :=
          Nat.rec ⊤ (fun _ S => ⨆ X : Iset, S.map (Matrix.toLin' X.1))
        let pullF : Fin (n + 2) → Submodule K (Fin (n + 1) → K) := fun m =>
          { carrier := { u | (fun r => f (u r)) ∈ F m }
            add_mem' := fun {a b} ha hb => by
              change (fun r => f ((a + b) r)) ∈ F m
              have heq : (fun r => f ((a + b) r)) = (fun r => f (a r)) + (fun r => f (b r)) := by
                ext r; exact map_add f (a r) (b r)
              rw [heq]; exact (F m).add_mem ha hb
            zero_mem' := by
              change (fun r => f ((0 : Fin (n + 1) → K) r)) ∈ F m
              have heq : (fun r : Fin (n + 1) => f ((0 : Fin (n + 1) → K) r)) = 0 := by
                ext r; exact map_zero f
              rw [heq]; exact (F m).zero_mem
            smul_mem' := fun c {a} ha => by
              change (fun r => f ((c • a) r)) ∈ F m
              have heq : (fun r => f ((c • a) r)) = f c • (fun r => f (a r)) := by
                ext r; exact map_mul f c (a r)
              rw [heq]; exact (F m).smul_mem (f c) ha }
        have hV_zero : V (n + 1) = ⊥ := by
          have hV_le : ∀ k (hk : k ≤ n + 1), V k ≤ pullF ⟨n + 1 - k, by omega⟩ := by
            intro k
            induction k with
            | zero =>
              intro _ u _
              change (fun r => f (u r)) ∈ F ⟨n + 1 - 0, by omega⟩
              have : (⟨n + 1 - 0, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := by ext; simp
              rw [this, hFtop]; trivial
            | succ k ihk =>
              intro hk
              change (⨆ X : Iset, (V k).map (Matrix.toLin' X.1)) ≤ pullF ⟨n + 1 - (k + 1), by omega⟩
              rw [iSup_le_iff]
              intro X
              rw [Submodule.map_le_iff_le_comap]
              intro z hz
              have hfz : (fun r => f (z r)) ∈ F ⟨n + 1 - k, by omega⟩ := ihk (by omega) hz
              change (fun r => f ((X.1 *ᵥ z) r)) ∈ F ⟨n + 1 - (k + 1), by omega⟩
              have hmul : (fun r => f ((X.1 *ᵥ z) r)) = X.1.map f *ᵥ (fun r => f (z r)) := by
                ext r; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
              rw [hmul]
              have hk' : (⟨n + 1 - (k + 1), by omega⟩ : Fin (n + 1)).succ = ⟨n + 1 - k, by omega⟩ := by
                ext; dsimp; omega
              exact X.2 ⟨n + 1 - (k + 1), by omega⟩ _ (by rwa [hk'])
          rw [Submodule.eq_bot_iff]
          intro u hu
          have h1 : (fun r => f (u r)) ∈ F ⟨n + 1 - (n + 1), by omega⟩ := hV_le (n + 1) le_rfl hu
          have h0 : (⟨n + 1 - (n + 1), by omega⟩ : Fin (n + 2)) = 0 := by ext; simp
          rw [h0, hF0, Submodule.mem_bot] at h1
          ext r
          exact f.injective (by simpa using congrFun h1 r)
        have hV0_ne : V 0 ≠ ⊥ := by
          intro hbot
          have hmem : (Pi.single (0 : Fin (n + 1)) (1 : K) : Fin (n + 1) → K) ∈ V 0 := trivial
          rw [hbot, Submodule.mem_bot] at hmem
          have := congrFun hmem 0; simp at this
        have hex_k : ∃ k ≤ n, V k ≠ ⊥ ∧ V (k + 1) = ⊥ := by
          refine Classical.byContradiction fun hall => ?_
          push Not at hall
          have hne : ∀ m ≤ n + 1, V m ≠ ⊥ := by
            intro m
            induction m with
            | zero => intro _; exact hV0_ne
            | succ m ihm => intro hm; exact hall m (by omega) (ihm (by omega))
          exact hne (n + 1) le_rfl hV_zero
        obtain ⟨k, _, hVk_ne, hVk1_bot⟩ := hex_k
        obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVk_ne
        have hw_ann : ∀ X ∈ Iset, X *ᵥ w = 0 := by
          intro X hX
          have hmem : X *ᵥ w ∈ V (k + 1) :=
            Submodule.mem_iSup_of_mem ⟨X, hX⟩ ⟨w, hw_mem, rfl⟩
          rwa [hVk1_bot, Submodule.mem_bot] at hmem
        -- Pick `i₀` with `v := T i₀ *ᵥ w ≠ 0`; then `T i *ᵥ v = δ_{i, i₀} v`!
        have hex_i₀ : ∃ i₀ : ι, T i₀ *ᵥ w ≠ 0 := by
          by_contra hall
          push Not at hall
          have : (∑ i, T i) *ᵥ w = 0 := by
            rw [Matrix.sum_mulVec]
            exact Finset.sum_eq_zero fun i _ => hall i
          rw [hTsum, Matrix.one_mulVec] at this
          exact hw_ne this
        obtain ⟨i₀, hv_ne⟩ := hex_i₀
        set v := T i₀ *ᵥ w
        have hv_eig : ∀ i, T i *ᵥ v = (if i = i₀ then (1 : K) else 0) • v := by
          intro i
          by_cases hi : i = i₀
          · subst hi
            simp only [↓reduceIte, one_smul]
            have h0 := hw_ann (T i * T i - T i) (hT_idem i)
            rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero] at h0
            exact h0
          · simp only [hi, ↓reduceIte, zero_smul]
            have h0 := hw_ann (T i * T i₀) (hT_orth i i₀ hi)
            rwa [← Matrix.mulVec_mulVec] at h0
        -- Put `v` as the first basis vector using `exists_basis_matrix_adapted`!
        have h1sum : 1 + n = n + 1 := Nat.add_comm 1 n
        have hv_dim : Module.finrank K (K ∙ v) = 1 := finrank_span_singleton hv_ne
        obtain ⟨Q₀, hQ₀, hQ₀_mem⟩ := exists_basis_matrix_adapted h1sum (K ∙ v) hv_dim
        set e₁ := blockSplitEquiv h1sum
        -- First column of `Q₀` is a nonzero scalar multiple of `v`, hence also a common eigenvector!
        have he0_mem : Q₀ *ᵥ Pi.single (e₁ (Sum.inl 0)) 1 ∈ K ∙ v := by
          rw [hQ₀_mem]
          intro b
          have h1 : Q₀⁻¹ *ᵥ (Q₀ *ᵥ Pi.single (e₁ (Sum.inl 0)) 1) = Pi.single (e₁ (Sum.inl 0)) 1 := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q₀ hQ₀, Matrix.one_mulVec]
          rw [h1, Pi.single_eq_of_ne]
          intro heq; exact Sum.inr_ne_inl (e₁.injective heq)
        have hcol0 : ∀ i, (Q₀⁻¹ * T i * Q₀) *ᵥ Pi.single (e₁ (Sum.inl 0)) 1 =
            (if i = i₀ then (1 : K) else 0) • Pi.single (e₁ (Sum.inl 0)) 1 := by
          intro i
          rw [Submodule.mem_span_singleton] at he0_mem
          rcases he0_mem with ⟨c, hc⟩
          have hTv : T i *ᵥ (Q₀ *ᵥ Pi.single (e₁ (Sum.inl 0)) 1) =
              (if i = i₀ then (1 : K) else 0) • (Q₀ *ᵥ Pi.single (e₁ (Sum.inl 0)) 1) := by
            rw [← hc, Matrix.mulVec_smul, hv_eig i, smul_comm]
          calc (Q₀⁻¹ * T i * Q₀) *ᵥ Pi.single (e₁ (Sum.inl 0)) 1
              = Q₀⁻¹ *ᵥ (T i *ᵥ (Q₀ *ᵥ Pi.single (e₁ (Sum.inl 0)) 1)) := by
                  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = Q₀⁻¹ *ᵥ ((if i = i₀ then (1 : K) else 0) • (Q₀ *ᵥ Pi.single (e₁ (Sum.inl 0)) 1)) := by
                  rw [hTv]
            _ = (if i = i₀ then (1 : K) else 0) • (Q₀⁻¹ *ᵥ (Q₀ *ᵥ Pi.single (e₁ (Sum.inl 0)) 1)) := by
                  rw [Matrix.mulVec_smul]
            _ = (if i = i₀ then (1 : K) else 0) • Pi.single (e₁ (Sum.inl 0)) 1 := by
                  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q₀ hQ₀, Matrix.one_mulVec]
        -- Extract lower-right `n × n` block `T' i` and build its quotient flag `F'` over `L`!
        let T' : ι → Matrix (Fin n) (Fin n) K :=
          fun i r c => (Q₀⁻¹ * T i * Q₀) (e₁ (Sum.inr r)) (e₁ (Sum.inr c))
        let A₀ : ι → Matrix (Fin 1) (Fin 1) K :=
          fun i _ _ => if i = i₀ then 1 else 0
        let C₀ : ι → Matrix (Fin 1) (Fin n) K :=
          fun i _ c => (Q₀⁻¹ * T i * Q₀) (e₁ (Sum.inl 0)) (e₁ (Sum.inr c))
        have hblock₀ : ∀ i, Q₀⁻¹ * T i * Q₀ = blockSplitMatrix h1sum (A₀ i) (C₀ i) (T' i) := by
          intro i
          ext r c
          obtain ⟨sr, rfl⟩ : ∃ sr, blockSplitEquiv h1sum sr = r :=
            ⟨(blockSplitEquiv h1sum).symm r, (blockSplitEquiv h1sum).apply_symm_apply r⟩
          obtain ⟨sc, rfl⟩ : ∃ sc, blockSplitEquiv h1sum sc = c :=
            ⟨(blockSplitEquiv h1sum).symm c, (blockSplitEquiv h1sum).apply_symm_apply c⟩
          cases sr with
          | inl r₁ =>
            have hr₁ : r₁ = 0 := Subsingleton.elim r₁ 0
            subst hr₁
            cases sc with
            | inl c₁ =>
              have hc₁ : c₁ = 0 := Subsingleton.elim c₁ 0
              subst hc₁
              rw [blockSplitMatrix_apply_inl_inl]
              have hval := congrFun (hcol0 i) (e₁ (Sum.inl 0))
              rw [Matrix.mulVec_single_one] at hval
              simpa [A₀, e₁] using hval
            | inr c₂ => rw [blockSplitMatrix_apply_inl_inr]
          | inr r₂ =>
            cases sc with
            | inl c₁ =>
              have hc₁ : c₁ = 0 := Subsingleton.elim c₁ 0
              subst hc₁
              rw [blockSplitMatrix_apply_inr_inl]
              have hval := congrFun (hcol0 i) (e₁ (Sum.inr r₂))
              rw [Matrix.mulVec_single_one] at hval
              have hne : e₁ (Sum.inr r₂) ≠ e₁ (Sum.inl 0) :=
                fun h => Sum.inr_ne_inl (e₁.injective h)
              simpa [e₁, Pi.single_eq_of_ne hne] using hval
            | inr c₂ => rw [blockSplitMatrix_apply_inr_inr]
        have hT'_sum : ∑ i, T' i = 1 := by
          ext r c
          have h1 : (∑ i, Q₀⁻¹ * T i * Q₀) = 1 := by
            rw [← Matrix.sum_mul, ← Matrix.mul_sum, hTsum, Matrix.mul_one,
                Matrix.nonsing_inv_mul Q₀ hQ₀]
          have h2 := congrFun (congrFun h1 (e₁ (Sum.inr r))) (e₁ (Sum.inr c))
          simp only [Matrix.sum_apply, Matrix.one_apply, e₁.injective.eq_iff, Sum.inr.injEq] at h2
          rw [Matrix.sum_apply, Matrix.one_apply]
          exact h2
        -- Transport flag `F` by `Q₀⁻¹.map f` and project onto the bottom `n` coordinates via `πL`!
        let πL : (Fin (n + 1) → L) →ₗ[L] (Fin n → L) :=
          { toFun := fun x b => x (e₁ (Sum.inr b))
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let G : Fin (n + 2) → Submodule L (Fin n → L) :=
          fun m => ((F m).map (Matrix.toLin' (Q₀⁻¹.map f))).map πL
        have hG0 : G 0 = ⊥ := by simp [G, hF0]
        have hGtop : G (Fin.last (n + 1)) = ⊤ := by
          rw [eq_top_iff]
          intro y _
          let z : Fin (n + 1) → L := fun r => match e₁.symm r with | Sum.inl _ => 0 | Sum.inr b => y b
          refine ⟨z, ?_, by ext b; simp [πL, z]⟩
          refine ⟨Q₀.map f *ᵥ z, by rw [hFtop]; trivial, ?_⟩
          change (Q₀⁻¹.map f) *ᵥ (Q₀.map f *ᵥ z) = z
          rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.nonsing_inv_mul Q₀ hQ₀,
              Matrix.map_one f (map_zero f) (map_one f), Matrix.one_mulVec]
        have hGmono : ∀ k : Fin (n + 1), G k.castSucc ≤ G k.succ := fun k =>
          Submodule.map_mono (Submodule.map_mono (hFmono k))
        have hGstep : ∀ k : Fin (n + 1), ∃ j₀ : ι, ∀ i (y : Fin n → L), y ∈ G k.succ →
            (T' i).map f *ᵥ y - (if i = j₀ then (1 : L) else 0) • y ∈ G k.castSucc := by
          intro k
          obtain ⟨j₀, hj₀⟩ := hFstep k
          refine ⟨j₀, fun i y hy => ?_⟩
          rcases hy with ⟨z, ⟨x, hx, rfl⟩, rfl⟩
          have hstep := hj₀ i x hx
          have hcomm : πL (Q₀⁻¹.map f *ᵥ ((T i).map f *ᵥ x - (if i = j₀ then (1 : L) else 0) • x)) =
              (T' i).map f *ᵥ πL (Q₀⁻¹.map f *ᵥ x) -
                (if i = j₀ then (1 : L) else 0) • πL (Q₀⁻¹.map f *ᵥ x) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul, map_sub, map_smul]
            congr 1
            ext r₂
            change (Q₀⁻¹.map f *ᵥ ((T i).map f *ᵥ x)) (e₁ (Sum.inr r₂)) =
              ((T' i).map f *ᵥ πL (Q₀⁻¹.map f *ᵥ x)) r₂
            have hrewrite : Q₀⁻¹.map f *ᵥ ((T i).map f *ᵥ x) =
                (Q₀⁻¹ * T i * Q₀).map f *ᵥ (Q₀⁻¹.map f *ᵥ x) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul,
                  Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv Q₀ hQ₀, Matrix.mul_one]
            rw [hrewrite, Matrix.mulVec, dotProduct, ← Equiv.sum_comp e₁, Fintype.sum_sum_type]
            have hzero : ∑ a : Fin 1,
                ((Q₀⁻¹ * T i * Q₀).map f) (e₁ (Sum.inr r₂)) (e₁ (Sum.inl a)) *
                  (Q₀⁻¹.map f *ᵥ x) (e₁ (Sum.inl a)) = 0 := by
              refine Finset.sum_eq_zero fun a _ => ?_
              have ha : a = 0 := Subsingleton.elim a 0
              subst ha
              have h0 : (Q₀⁻¹ * T i * Q₀) (e₁ (Sum.inr r₂)) (e₁ (Sum.inl 0)) = 0 := by
                rw [hblock₀ i]; exact blockSplitMatrix_apply_inr_inl h1sum _ _ _ r₂ 0
              simp [Matrix.map_apply, h0]
            rw [hzero, zero_add]
            rfl
          change (T' i).map f *ᵥ πL (Q₀⁻¹.map f *ᵥ x) -
              (if i = j₀ then (1 : L) else 0) • πL (Q₀⁻¹.map f *ᵥ x) ∈ G k.castSucc
          rw [← hcomm]
          exact ⟨_, ⟨_, hstep, rfl⟩, rfl⟩
        have hex_eq : ∃ k₀ : Fin (n + 1), G k₀.castSucc = G k₀.succ := by
          by_contra hall
          push Not at hall
          have hlt : ∀ m : ℕ, (hm : m ≤ n + 1) → m ≤ Module.finrank L (G ⟨m, by omega⟩) := by
            intro m
            induction m with
            | zero => intro _; exact Nat.zero_le _
            | succ m ihm =>
              intro hm
              have hprev := ihm (by omega)
              have hle := hGmono ⟨m, by omega⟩
              have hne : G ⟨m, by omega⟩ ≠ G ⟨m + 1, by omega⟩ := hall ⟨m, by omega⟩
              have hstrict : G ⟨m, by omega⟩ < G ⟨m + 1, by omega⟩ := lt_of_le_of_ne hle hne
              have hdim := Submodule.finrank_lt_finrank_of_lt hstrict
              omega
          have htop_dim := hlt (n + 1) le_rfl
          have hle_n : Module.finrank L (G ⟨n + 1, by omega⟩) ≤ n := by
            simpa using Submodule.finrank_le (G ⟨n + 1, by omega⟩)
          omega
        obtain ⟨k₀, hk₀⟩ := hex_eq
        let F' : Fin (n + 1) → Submodule L (Fin n → L) :=
          fun m => if m.1 ≤ k₀.1 then G ⟨m.1, by omega⟩ else G ⟨m.1 + 1, by omega⟩
        have hF'0 : F' 0 = ⊥ := by simp [F', hG0]
        have hF'top : F' (Fin.last n) = ⊤ := by
          by_cases hk : n ≤ k₀.1
          · have hkeq : k₀ = Fin.last n := Fin.ext (by have := k₀.2; simp only [Fin.val_last]; omega)
            simp only [F', Fin.val_last, hk, ↓reduceIte]
            have h1 : (⟨n, by omega⟩ : Fin (n + 2)) = k₀.castSucc := Fin.ext (by simp [hkeq])
            have h2 : k₀.succ = Fin.last (n + 1) := Fin.ext (by simp [hkeq])
            rw [h1, hk₀, h2, hGtop]
          · simp only [F', Fin.val_last, hk, ↓reduceIte]
            exact hGtop
        have hF'mono : ∀ k : Fin n, F' k.castSucc ≤ F' k.succ := by
          intro k
          dsimp only [F']
          by_cases h1 : k.1 < k₀.1
          · have ha : k.1 ≤ k₀.1 := h1.le
            have hb : k.1 + 1 ≤ k₀.1 := h1
            simp only [Fin.val_castSucc, Fin.val_succ, ha, hb, ↓reduceIte]
            exact hGmono ⟨k.1, by omega⟩
          · by_cases h2 : k.1 = k₀.1
            · have ha : k.1 ≤ k₀.1 := h2.le
              have hb : ¬ (k.1 + 1 ≤ k₀.1) := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, ha, hb, ↓reduceIte]
              have heq1 : (⟨k.1, by omega⟩ : Fin (n + 2)) = k₀.castSucc := Fin.ext h2
              rw [heq1, hk₀]
              have heq2 : k₀.succ = (⟨k₀.1 + 1, by omega⟩ : Fin (n + 1)).castSucc := by
                ext; simp
              have heq3 : (⟨k.1 + 1 + 1, by omega⟩ : Fin (n + 2)) =
                  (⟨k₀.1 + 1, by omega⟩ : Fin (n + 1)).succ := by
                ext; dsimp; omega
              rw [heq2, heq3]
              exact hGmono ⟨k₀.1 + 1, by omega⟩
            · have ha : ¬ (k.1 ≤ k₀.1) := by omega
              have hb : ¬ (k.1 + 1 ≤ k₀.1) := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, ha, hb, ↓reduceIte]
              exact hGmono ⟨k.1 + 1, by omega⟩
        have hF'step : ∀ k : Fin n, ∃ j₀ : ι, ∀ i (y : Fin n → L), y ∈ F' k.succ →
            (T' i).map f *ᵥ y - (if i = j₀ then (1 : L) else 0) • y ∈ F' k.castSucc := by
          intro k
          by_cases h1 : k.1 < k₀.1
          · obtain ⟨j₀, hj₀⟩ := hGstep ⟨k.1, by omega⟩
            refine ⟨j₀, fun i y hy => ?_⟩
            have ha : k.1 ≤ k₀.1 := h1.le
            have hb : k.1 + 1 ≤ k₀.1 := h1
            simp only [F', Fin.val_castSucc, Fin.val_succ, ha, hb, ↓reduceIte] at hy ⊢
            exact hj₀ i y hy
          · by_cases h2 : k.1 = k₀.1
            · obtain ⟨j₀, hj₀⟩ := hGstep ⟨k₀.1 + 1, by omega⟩
              refine ⟨j₀, fun i y hy => ?_⟩
              have ha : k.1 ≤ k₀.1 := h2.le
              have hb : ¬ (k.1 + 1 ≤ k₀.1) := by omega
              simp only [F', Fin.val_castSucc, Fin.val_succ, ha, hb, ↓reduceIte] at hy ⊢
              have heq1 : (⟨k.1, by omega⟩ : Fin (n + 2)) = k₀.castSucc := Fin.ext h2
              rw [heq1, hk₀]
              have heq2 : k₀.succ = (⟨k₀.1 + 1, by omega⟩ : Fin (n + 1)).castSucc := by ext; simp
              rw [heq2]
              have hy' : y ∈ G (⟨k₀.1 + 1, by omega⟩ : Fin (n + 1)).succ := by
                convert hy using 2; ext; dsimp; omega
              exact hj₀ i y hy'
            · obtain ⟨j₀, hj₀⟩ := hGstep ⟨k.1 + 1, by omega⟩
              refine ⟨j₀, fun i y hy => ?_⟩
              have ha : ¬ (k.1 ≤ k₀.1) := by omega
              have hb : ¬ (k.1 + 1 ≤ k₀.1) := by omega
              simp only [F', Fin.val_castSucc, Fin.val_succ, ha, hb, ↓reduceIte] at hy ⊢
              exact hj₀ i y hy
        -- Apply induction hypothesis to `T'`!
        obtain ⟨Q', hQ', htri', hdiag'⟩ := ih T' hT'_sum ⟨F', hF'0, hF'top, hF'mono, hF'step⟩
        let Q := Q₀ * blockSplitMatrix h1sum (1 : Matrix (Fin 1) (Fin 1) K) 0 Q'
        have hQ : IsUnit Q.det := by
          rw [Matrix.det_mul, blockSplitMatrix_det, Matrix.det_one, one_mul]
          exact hQ₀.mul hQ'
        have hQinv : Q⁻¹ = blockSplitMatrix h1sum 1 0 Q'⁻¹ * Q₀⁻¹ := by
          have hmul : (blockSplitMatrix h1sum (1 : Matrix (Fin 1) (Fin 1) K) 0 Q'⁻¹ * Q₀⁻¹) * Q = 1 := by
            calc (blockSplitMatrix h1sum 1 0 Q'⁻¹ * Q₀⁻¹) * (Q₀ * blockSplitMatrix h1sum 1 0 Q')
                = blockSplitMatrix h1sum 1 0 Q'⁻¹ * (Q₀⁻¹ * Q₀) * blockSplitMatrix h1sum 1 0 Q' := by
                    simp [Matrix.mul_assoc]
              _ = blockSplitMatrix h1sum 1 0 Q'⁻¹ * blockSplitMatrix h1sum 1 0 Q' := by
                    rw [Matrix.nonsing_inv_mul Q₀ hQ₀, Matrix.mul_one]
              _ = blockSplitMatrix h1sum 1 0 1 := by
                    rw [blockSplitMatrix_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
                        add_zero, Matrix.nonsing_inv_mul Q' hQ']
              _ = 1 := by
                    ext r c
                    obtain ⟨sr, rfl⟩ : ∃ sr, blockSplitEquiv h1sum sr = r :=
                      ⟨(blockSplitEquiv h1sum).symm r, (blockSplitEquiv h1sum).apply_symm_apply r⟩
                    obtain ⟨sc, rfl⟩ : ∃ sc, blockSplitEquiv h1sum sc = c :=
                      ⟨(blockSplitEquiv h1sum).symm c, (blockSplitEquiv h1sum).apply_symm_apply c⟩
                    cases sr with
                    | inl r₁ =>
                      cases sc with
                      | inl c₁ => rw [blockSplitMatrix_apply_inl_inl]; simp [Matrix.one_apply]
                      | inr c₂ => rw [blockSplitMatrix_apply_inl_inr]; simp
                    | inr r₂ =>
                      cases sc with
                      | inl c₁ => rw [blockSplitMatrix_apply_inr_inl]; simp
                      | inr c₂ => rw [blockSplitMatrix_apply_inr_inr]; simp [Matrix.one_apply]
          calc Q⁻¹ = 1 * Q⁻¹ := (Matrix.one_mul _).symm
            _ = ((blockSplitMatrix h1sum 1 0 Q'⁻¹ * Q₀⁻¹) * Q) * Q⁻¹ := by rw [hmul]
            _ = (blockSplitMatrix h1sum 1 0 Q'⁻¹ * Q₀⁻¹) * (Q * Q⁻¹) := Matrix.mul_assoc _ _ _
            _ = blockSplitMatrix h1sum 1 0 Q'⁻¹ * Q₀⁻¹ := by
                rw [Matrix.mul_nonsing_inv Q hQ, Matrix.mul_one]
        have hconj : ∀ i, Q⁻¹ * T i * Q =
            blockSplitMatrix h1sum (A₀ i) (C₀ i * Q') (Q'⁻¹ * T' i * Q') := by
          intro i
          calc Q⁻¹ * T i * Q
              = blockSplitMatrix h1sum 1 0 Q'⁻¹ * (Q₀⁻¹ * T i * Q₀) *
                  blockSplitMatrix h1sum 1 0 Q' := by
                  simp [hQinv, Q, Matrix.mul_assoc]
            _ = blockSplitMatrix h1sum 1 0 Q'⁻¹ * blockSplitMatrix h1sum (A₀ i) (C₀ i) (T' i) *
                  blockSplitMatrix h1sum 1 0 Q' := by rw [hblock₀ i]
            _ = blockSplitMatrix h1sum (A₀ i) (C₀ i * Q') (Q'⁻¹ * T' i * Q') := by
                  simp [blockSplitMatrix_mul]
        refine ⟨Q, hQ, ?_, ?_⟩
        · intro i
          rw [hconj i]
          refine isUpperTri_blockSplitMatrix h1sum ?_ (htri' i)
          intro r c hcr; exact absurd (Subsingleton.elim c r) (ne_of_lt hcr)
        · intro r
          obtain ⟨sr, rfl⟩ : ∃ sr, blockSplitEquiv h1sum sr = r :=
            ⟨(blockSplitEquiv h1sum).symm r, (blockSplitEquiv h1sum).apply_symm_apply r⟩
          cases sr with
          | inl r₁ =>
            refine ⟨i₀, fun i => ?_⟩
            rw [hconj i, blockSplitMatrix_apply_inl_inl]
          | inr r₂ =>
            obtain ⟨j₀, hj₀⟩ := hdiag' r₂
            refine ⟨j₀, fun i => ?_⟩
            rw [hconj i, blockSplitMatrix_apply_inr_inr]
            exact hj₀ i
    -- Build the initial flag `F` on `L^D` from `Q_L`!
    let F : Fin (D + 1) → Submodule L (Fin D → L) := fun m =>
      (Submodule.span L { v : Fin D → L | ∃ r : Fin D, r.1 < m.1 ∧ v = Pi.single r 1 }).map
        (Matrix.toLin' Q_L)
    have hF0 : F 0 = ⊥ := by
      simp [F]
    have hFtop : F (Fin.last D) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      refine ⟨Q_L⁻¹ *ᵥ x, ?_, ?_⟩
      · have hdecomp : Q_L⁻¹ *ᵥ x = ∑ r : Fin D, (Q_L⁻¹ *ᵥ x) r • Pi.single r (1 : L) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hdecomp]
        exact Submodule.sum_mem _ fun r _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, r.2, rfl⟩)
      · change Q_L *ᵥ (Q_L⁻¹ *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q_L hQ_L, Matrix.one_mulVec]
    have hFmono : ∀ k : Fin D, F k.castSucc ≤ F k.succ := by
      intro k
      refine Submodule.map_mono (Submodule.span_mono ?_)
      rintro v ⟨r, hr, rfl⟩
      exact ⟨r, Nat.lt_succ_of_lt hr, rfl⟩
    have hB_map : ∀ i, (B i).map f = (∑ j, (M j).map f)⁻¹ * (M i).map f := by
      intro i
      have hAinv_map : A⁻¹.map f = (A.map f)⁻¹ := by
        have hmul : A⁻¹.map f * A.map f = 1 := by
          rw [← Matrix.map_mul, Matrix.nonsing_inv_mul A hA_det,
              Matrix.map_one f (map_zero f) (map_one f)]
        have hAmap_det : IsUnit (A.map f).det := by rwa [← hA_map]
        calc A⁻¹.map f = A⁻¹.map f * 1 := (Matrix.mul_one _).symm
          _ = A⁻¹.map f * (A.map f * (A.map f)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hAmap_det]
          _ = (A⁻¹.map f * A.map f) * (A.map f)⁻¹ := (Matrix.mul_assoc _ _ _).symm
          _ = (A.map f)⁻¹ := by rw [hmul, Matrix.one_mul]
      rw [hA_map, ← hAinv_map, ← Matrix.map_mul]
    have hFstep : ∀ k : Fin D, ∃ i₀ : ι, ∀ i (x : Fin D → L), x ∈ F k.succ →
        (B i).map f *ᵥ x - (if i = i₀ then (1 : L) else 0) • x ∈ F k.castSucc := by
      intro k
      obtain ⟨i₀, hi₀⟩ := hdiag_L k
      refine ⟨i₀, fun i x hx => ?_⟩
      rcases hx with ⟨y, hy, rfl⟩
      have hy_supp : ∀ r : Fin D, k.1 < r.1 → y r = 0 := by
        refine Submodule.span_induction (p := fun y _ => ∀ r : Fin D, k.1 < r.1 → y r = 0)
          (fun v hv r hr => ?_) (fun _ _ => rfl)
          (fun a b _ _ ha hb r hr => by simp [ha r hr, hb r hr])
          (fun c a _ ha r hr => by simp [ha r hr]) hy
        rcases hv with ⟨j, hj, rfl⟩
        rw [Fin.val_succ] at hj
        exact Pi.single_eq_of_ne (fun h => by subst h; omega) _
      set U_i := Q_L⁻¹ * (B i).map f * Q_L
      have hU_tri : IsUpperTri U_i := by
        have := htri_L i; simpa [U_i, hB_map i, Matrix.mul_assoc] using this
      have hU_diag : U_i k k = if i = i₀ then 1 else 0 := by
        have := hi₀ i; simpa [U_i, hB_map i, Matrix.mul_assoc] using this
      set z := U_i *ᵥ y - (if i = i₀ then (1 : L) else 0) • y
      have hz_supp : ∀ r : Fin D, k.1 ≤ r.1 → z r = 0 := by
        intro r hr
        by_cases hreq : r = k
        · subst hreq
          simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single r]
          · rw [hU_diag, sub_self]
          · intro c _ hcr
            rcases lt_or_gt_of_ne hcr with hlt | hgt
            · rw [hU_tri r c hlt, zero_mul]
            · rw [hy_supp c hgt, mul_zero]
          · intro h; exact absurd (Finset.mem_univ r) h
        · have hgt : k.1 < r.1 := lt_of_le_of_ne hr (fun h => hreq (Fin.ext h.symm))
          simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hy_supp r hgt, mul_zero, sub_zero,
            Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun c _ => by
            by_cases hcr : c < r
            · rw [hU_tri r c hcr, zero_mul]
            · rw [hy_supp c (lt_of_lt_of_le hgt (not_lt.mp hcr)), mul_zero]
      have hz_mem : z ∈ Submodule.span L { v : Fin D → L | ∃ r : Fin D, r.1 < k.1 ∧ v = Pi.single r 1 } := by
        have hdecomp : z = ∑ r : Fin D, z r • Pi.single r (1 : L) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hdecomp]
        refine Submodule.sum_mem _ fun r _ => ?_
        by_cases hr : r.1 < k.1
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, rfl⟩)
        · rw [hz_supp r (not_lt.mp hr), zero_smul]; exact Submodule.zero_mem _
      refine ⟨z, hz_mem, ?_⟩
      change Q_L *ᵥ z = (B i).map f *ᵥ (Q_L *ᵥ y) - (if i = i₀ then (1 : L) else 0) • (Q_L *ᵥ y)
      simp only [z, U_i, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
      have hQQ : Q_L * (Q_L⁻¹ * ((B i).map f * Q_L)) = (B i).map f * Q_L := by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Q_L hQ_L, Matrix.one_mul]
      rw [hQQ]
    obtain ⟨Q, hQ, htri, hdiag⟩ := hdesc D B hB_sum ⟨F, hF0, hFtop, hFmono, hFstep⟩
    exact ⟨Q, hQ, by simpa [B, Matrix.mul_assoc] using htri, by simpa [B, Matrix.mul_assoc] using hdiag⟩
  · -- Easy direction: map `P, Q` along `f`.
    rintro ⟨P, Q, hP, hQ, htri, hdiag⟩
    refine ⟨P.map f, Q.map f, ?_, ?_, ?_, ?_⟩
    · rw [det_map_eq]
      exact isUnit_iff_ne_zero.mpr (by simpa using hP.ne_zero)
    · rw [det_map_eq]
      exact isUnit_iff_ne_zero.mpr (by simpa using hQ.ne_zero)
    · intro i r c hcr
      rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply, htri i r c hcr, map_zero]
    · intro r
      obtain ⟨i₀, hi₀, huniq⟩ := hdiag r
      refine ⟨i₀, ?_, ?_⟩
      · dsimp only
        rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply]
        exact (map_ne_zero f).mpr hi₀
      · intro i hi
        rw [← Matrix.map_mul, ← Matrix.map_mul, Matrix.map_apply] at hi
        exact huniq i fun h0 => hi (by rw [h0, map_zero])

end InvarianceAndBlocks

end SharpOperatorGap
