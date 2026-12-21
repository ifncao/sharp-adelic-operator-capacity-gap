import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.Tactic
import SharpOperatorGap.RealInequalities
import SharpOperatorGap.Algebraic
import SharpOperatorGap.NonArchMetric
import SharpOperatorGap.ArchMetric
import SharpOperatorGap.AdelicBundle
import SharpOperatorGap.SlopeProof
import SharpOperatorGap.MainTheorem

/-!
# Local Normal Forms, Base-Field Invariance, Direct-Sum Additivity, Bad-Prime Reduction, and Mai–Speicher

This file eliminates all external black boxes (Berkovich amalgamation, Cohn/IQS blow-ups)
by proving a single elementary finite-place **Local Normal-Form Theorem**:

1. **Fullness ascent & descent** (`isFull_map_of_finiteDimensional`, `isFull_of_isFull_map`):
   restriction of scalars proves fullness ascends under finite field extensions with zero Galois descent.
2. **Elementary finite-field blow-ups** (`exists_invertible_blowup_finiteField`):
   exact rank-nullity double counting over an extension `E` of cardinality `> D + 1`, followed by
   regular-representation descent back to the base finite field `F`.
3. **Local normal-form theorem** (`exists_local_normal_form`):
   for every number field `K`, finite place `w`, and full tuple `M`, there exist `P, Q ∈ GL_D(K)`
   such that `N = P M Q` is `w`-integral with full residue reduction and `qFin w N = 1` over
   *every* non-archimedean extension admitted by `NonArchExt`.
-/

namespace SharpOperatorGap

open Matrix Finset NumberField Submodule

/-! ## Section 1: Fullness Ascent, Descent, and Block-Triangular Fullness -/

section FullnessExtension

variable {K : Type*} [Field K] {D : ℕ} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Block-upper-triangular assembly of two full tuples is full. -/
theorem isFull_blockSplitMatrix {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D)
    {A : ι → Matrix (Fin D₁) (Fin D₁) K} {C : ι → Matrix (Fin D₁) (Fin D₂) K}
    {B : ι → Matrix (Fin D₂) (Fin D₂) K} (hA : IsFull A) (hB : IsFull B) :
    IsFull (fun i => blockSplitMatrix h (A i) (C i) (B i)) := by
  let M : ι → Matrix (Fin D) (Fin D) K := fun i => blockSplitMatrix h (A i) (C i) (B i)
  intro U
  let e := blockSplitEquiv h
  let π₂ : (Fin D → K) →ₗ[K] (Fin D₂ → K) :=
    { toFun := fun v b => v (e (Sum.inr b))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ι₁ : (Fin D₁ → K) →ₗ[K] (Fin D → K) :=
    { toFun := fun v j => match e.symm j with | Sum.inl a => v a | Sum.inr _ => 0
      map_add' := fun u v => by ext j; cases hsym : e.symm j <;> simp [hsym]
      map_smul' := fun c v => by ext j; cases hsym : e.symm j <;> simp [hsym] }
  have hι₁_inj : Function.Injective ι₁ := fun u v huv => by
    ext a; have := congrFun huv (e (Sum.inl a)); simpa [ι₁] using this
  have hdim_split : ∀ W : Submodule K (Fin D → K),
      Module.finrank K (W.comap ι₁) + Module.finrank K (W.map π₂) = Module.finrank K W := by
    intro W
    let f : W →ₗ[K] (Fin D₂ → K) := π₂.comp W.subtype
    have hrf : LinearMap.range f = W.map π₂ := by ext y; simp [f]
    have hkf : Module.finrank K (LinearMap.ker f) = Module.finrank K (W.comap ι₁) := by
      let g : (W.comap ι₁) →ₗ[K] LinearMap.ker f :=
        { toFun := fun x => ⟨⟨ι₁ x.1, x.2⟩, by rw [LinearMap.mem_ker]; ext b; simp [f, π₂, ι₁]⟩
          map_add' := fun x y => by apply Subtype.ext; apply Subtype.ext; exact ι₁.map_add x.1 y.1
          map_smul' := fun c x => by apply Subtype.ext; apply Subtype.ext; exact ι₁.map_smul c x.1 }
      have hg_bij : Function.Bijective g := by
        refine ⟨fun x y hxy => Subtype.ext (hι₁_inj (congrArg (fun z => z.1.1) hxy)), fun ⟨⟨v, hvW⟩, hv0⟩ => ?_⟩
        have hv2 : ∀ b : Fin D₂, v (e (Sum.inr b)) = 0 := fun b => congrFun hv0 b
        let x : Fin D₁ → K := fun a => v (e (Sum.inl a))
        have hx_eq : ι₁ x = v := by
          ext j
          obtain ⟨sj, rfl⟩ : ∃ sj, e sj = j := ⟨e.symm j, e.apply_symm_apply j⟩
          cases sj with
          | inl a => simp [ι₁, x]
          | inr b => simp [ι₁, hv2 b]
        exact ⟨⟨x, show x ∈ W.comap ι₁ from by change ι₁ x ∈ W; rwa [hx_eq]⟩,
          by apply Subtype.ext; apply Subtype.ext; exact hx_eq⟩
      exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective g hg_bij)).symm
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrf, hkf] at hrn; omega
  have h1 : imageSpan A (U.comap ι₁) ≤ (imageSpan M U).comap ι₁ := by
    unfold imageSpan
    rw [iSup_le_iff]
    intro i
    rintro y ⟨x, hx, rfl⟩
    change ι₁ (A i *ᵥ x) ∈ imageSpan M U
    have heq : M i *ᵥ (ι₁ x) = ι₁ (A i *ᵥ x) := by
      ext j
      obtain ⟨sj, rfl⟩ : ∃ sj, e sj = j := ⟨e.symm j, e.apply_symm_apply j⟩
      rw [Matrix.mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sum_type]
      have hzero_r : ∑ b : Fin D₂, M i (e sj) (e (Sum.inr b)) * (ι₁ x) (e (Sum.inr b)) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [ι₁]
      rw [hzero_r, add_zero]
      cases sj with
      | inl a =>
        simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, M, e,
          blockSplitMatrix_apply_inl_inl, Matrix.mulVec, dotProduct]
      | inr b =>
        simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, M, e,
          blockSplitMatrix_apply_inr_inl, zero_mul, Finset.sum_const_zero]
    rw [← heq]
    exact le_iSup (fun j => Submodule.map (Matrix.toLin' (M j)) U) i ⟨ι₁ x, hx, rfl⟩
  have h2 : imageSpan B (U.map π₂) ≤ (imageSpan M U).map π₂ := by
    unfold imageSpan
    rw [iSup_le_iff]
    intro i
    rintro y ⟨z, ⟨u, hu, rfl⟩, rfl⟩
    have heq : π₂ (M i *ᵥ u) = B i *ᵥ (π₂ u) := by
      ext b
      simp only [π₂, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
      rw [← e.sum_comp, Fintype.sum_sum_type]
      have hzero_l : ∑ a : Fin D₁, M i (e (Sum.inr b)) (e (Sum.inl a)) * u (e (Sum.inl a)) = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [M, e, blockSplitMatrix_apply_inr_inl]
      rw [hzero_l, zero_add]
      refine Finset.sum_congr rfl fun c _ => by simp [M, e, blockSplitMatrix_apply_inr_inr]
    exact ⟨M i *ᵥ u, le_iSup (fun j => Submodule.map (Matrix.toLin' (M j)) U) i ⟨u, hu, rfl⟩, heq⟩
  have hU := hdim_split U
  have hV := hdim_split (imageSpan M U)
  have hd1 := (hA (U.comap ι₁)).trans (Submodule.finrank_mono h1)
  have hd2 := (hB (U.map π₂)).trans (Submodule.finrank_mono h2)
  change Module.finrank K U ≤ Module.finrank K (imageSpan M U)
  omega

/-- The `n`-fold diagonal copy of a full tuple `M` acting on `Fin n → (Fin D → K)` is full. -/
lemma isFull_pi_copy {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M) (n : ℕ) :
    ∀ W : Submodule K (Fin n → Fin D → K),
      Module.finrank K W ≤
        Module.finrank K ((⨆ i : ι, W.map
          (LinearMap.pi fun k : Fin n => (Matrix.toLin' (M i)).comp (LinearMap.proj k))) :
            Submodule K (Fin n → Fin D → K)) := by
  induction n with
  | zero =>
    intro W
    have h0 : Module.finrank K W = 0 := by
      have hle := Submodule.finrank_le W
      have htop : Module.finrank K (Fin 0 → Fin D → K) = 0 := by
        rw [Module.finrank_pi_fintype]; simp
      omega
    omega
  | succ n ih =>
    intro W
    let diagM : ι → (Fin (n + 1) → Fin D → K) →ₗ[K] (Fin (n + 1) → Fin D → K) :=
      fun i => LinearMap.pi fun k => (Matrix.toLin' (M i)).comp (LinearMap.proj k)
    let diagM' : ι → (Fin n → Fin D → K) →ₗ[K] (Fin n → Fin D → K) :=
      fun i => LinearMap.pi fun k => (Matrix.toLin' (M i)).comp (LinearMap.proj k)
    let π : (Fin (n + 1) → Fin D → K) →ₗ[K] (Fin n → Fin D → K) :=
      { toFun := fun x k => x k.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let ι₀ : (Fin D → K) →ₗ[K] (Fin (n + 1) → Fin D → K) :=
      { toFun := fun v k => Fin.cases v (fun _ => 0) k
        map_add' := fun u v => by ext k j; refine Fin.cases ?_ ?_ k <;> simp
        map_smul' := fun c v => by ext k j; refine Fin.cases ?_ ?_ k <;> simp }
    have hι₀_inj : Function.Injective ι₀ := fun u v huv => by
      have := congrFun huv 0; simpa [ι₀] using this
    have hdim_split : ∀ S : Submodule K (Fin (n + 1) → Fin D → K),
        Module.finrank K (S.comap ι₀) + Module.finrank K (S.map π) = Module.finrank K S := by
      intro S
      let f := π.comp S.subtype
      have hrf : LinearMap.range f = S.map π := by ext y; simp [f]
      have hkf : Module.finrank K (LinearMap.ker f) = Module.finrank K (S.comap ι₀) := by
        let g : (S.comap ι₀) →ₗ[K] LinearMap.ker f :=
          { toFun := fun x => ⟨⟨ι₀ x.1, x.2⟩, by rw [LinearMap.mem_ker]; ext k j; simp [f, π, ι₀]⟩
            map_add' := fun x y => by apply Subtype.ext; apply Subtype.ext; exact ι₀.map_add x.1 y.1
            map_smul' := fun c x => by apply Subtype.ext; apply Subtype.ext; exact ι₀.map_smul c x.1 }
        have hg_bij : Function.Bijective g := by
          refine ⟨fun x y hxy => Subtype.ext (hι₀_inj (congrArg (fun z => z.1.1) hxy)), fun ⟨⟨v, hvS⟩, hv0⟩ => ?_⟩
          have hvsucc : ∀ k : Fin n, v k.succ = 0 := fun k => congrFun hv0 k
          have hx_eq : ι₀ (v 0) = v := by
            ext k j
            refine Fin.cases ?_ ?_ k
            · simp [ι₀]
            · intro k'; simp [ι₀, hvsucc k']
          exact ⟨⟨v 0, show v 0 ∈ S.comap ι₀ from by change ι₀ (v 0) ∈ S; rwa [hx_eq]⟩,
            by apply Subtype.ext; apply Subtype.ext; exact hx_eq⟩
        exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective g hg_bij)).symm
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [hrf, hkf] at hrn; omega
    let V : Submodule K (Fin (n + 1) → Fin D → K) := ⨆ i : ι, W.map (diagM i)
    have h1 : imageSpan M (W.comap ι₀) ≤ V.comap ι₀ := by
      unfold imageSpan
      rw [iSup_le_iff]
      intro i
      rintro y ⟨x, hx, rfl⟩
      change ι₀ (M i *ᵥ x) ∈ V
      have heq : diagM i (ι₀ x) = ι₀ (M i *ᵥ x) := by
        ext k j
        refine Fin.cases ?_ ?_ k
        · simp [diagM, ι₀, Matrix.toLin'_apply]
        · intro k'; simp [diagM, ι₀, Matrix.toLin'_apply]
      rw [← heq]
      exact le_iSup (fun l => W.map (diagM l)) i ⟨ι₀ x, hx, rfl⟩
    have h2 : (⨆ i : ι, (W.map π).map (diagM' i)) ≤ V.map π := by
      rw [iSup_le_iff]
      intro i
      rintro y ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      have heq : π (diagM i w) = diagM' i (π w) := by
        ext k j; simp [π, diagM, diagM', Matrix.toLin'_apply]
      exact ⟨diagM i w, le_iSup (fun l => W.map (diagM l)) i ⟨w, hw, rfl⟩, heq⟩
    have hW := hdim_split W
    have hV := hdim_split V
    have hd1 := (hfull (W.comap ι₀)).trans (Submodule.finrank_mono h1)
    have hd2 := (ih (W.map π)).trans (Submodule.finrank_mono h2)
    change Module.finrank K W ≤ Module.finrank K V
    omega

/-- **Fullness ascent under finite field extensions** (via restriction of scalars, zero Galois descent). -/
theorem isFull_map_of_finiteDimensional {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]
    {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M) :
    IsFull (fun i => (M i).map (algebraMap K L)) := by
  intro U
  let d := Module.finrank K L
  have hd_pos : 0 < d := Module.finrank_pos
  let b : Module.Basis (Fin d) K L := Module.finBasis K L
  let Φ : (Fin D → L) ≃ₗ[K] (Fin d → Fin D → K) :=
    { toFun := fun v k j => b.repr (v j) k
      map_add' := fun u v => by ext k j; simp
      map_smul' := fun c v => by ext k j; simp
      invFun := fun w j => b.repr.symm (Finsupp.equivFunOnFinite.symm (fun k => w k j))
      left_inv := fun v => by
        ext j
        dsimp only
        have : Finsupp.equivFunOnFinite.symm (fun k => b.repr (v j) k) = b.repr (v j) := by
          ext k; simp
        rw [this, LinearEquiv.symm_apply_apply]
      right_inv := fun w => by
        ext k j; simp }
  let diagM : ι → (Fin d → Fin D → K) →ₗ[K] (Fin d → Fin D → K) :=
    fun i => LinearMap.pi fun k => (Matrix.toLin' (M i)).comp (LinearMap.proj k)
  have hintertwine : ∀ (i : ι) (v : Fin D → L),
      Φ ((M i).map (algebraMap K L) *ᵥ v) = diagM i (Φ v) := by
    intro i v
    ext k j
    simp only [Φ, diagM, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply]
    have hsmul : ∑ l : Fin D, algebraMap K L (M i j l) * v l = ∑ l : Fin D, (M i j l) • v l :=
      Finset.sum_congr rfl fun l _ => (Algebra.smul_def (M i j l) (v l)).symm
    rw [hsmul, map_sum]
    simp [map_smul]
  let U_K : Submodule K (Fin D → L) := U.restrictScalars K
  let V_L : Submodule L (Fin D → L) := imageSpan (fun i => (M i).map (algebraMap K L)) U
  let V_K : Submodule K (Fin D → L) := V_L.restrictScalars K
  let W : Submodule K (Fin d → Fin D → K) := U_K.map Φ.toLinearMap
  have hW_dim : Module.finrank K W = Module.finrank K U_K :=
    LinearEquiv.finrank_map_eq Φ U_K
  have him_le : (⨆ i : ι, W.map (diagM i)) ≤ V_K.map Φ.toLinearMap := by
    rw [iSup_le_iff]
    intro i
    rintro y ⟨z, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨(M i).map (algebraMap K L) *ᵥ u, ?_, hintertwine i u⟩
    exact le_iSup (fun l => U.map (Matrix.toLin' ((M l).map (algebraMap K L)))) i ⟨u, hu, rfl⟩
  have hcopy := isFull_pi_copy hfull d W
  have hV_dim : Module.finrank K (V_K.map Φ.toLinearMap) = Module.finrank K V_K :=
    LinearEquiv.finrank_map_eq Φ V_K
  have hK_le : Module.finrank K U_K ≤ Module.finrank K V_K := by
    have := hcopy.trans (Submodule.finrank_mono him_le)
    rw [hW_dim, hV_dim] at this
    exact this
  have hmul_U : Module.finrank K L * Module.finrank L U = Module.finrank K U_K :=
    Module.finrank_mul_finrank K L U
  have hmul_V : Module.finrank K L * Module.finrank L V_L = Module.finrank K V_K :=
    Module.finrank_mul_finrank K L V_L
  rw [← hmul_U, ← hmul_V] at hK_le
  exact Nat.le_of_mul_le_mul_left hK_le hd_pos

/-- Matrix rank is preserved by any field homomorphism `f : K →+* L`. -/
lemma rank_map_eq_of_ringHom {L : Type*} [Field L] (f : K →+* L) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    (A.map f).rank = A.rank := by
  classical
  set r := A.rank
  let B_sub := LinearMap.range A.mulVecLin
  have hdim : Module.finrank K B_sub = r := rfl
  let b : Module.Basis (Fin r) K B_sub := Module.finBasisOfFinrankEq K B_sub hdim
  have hle : (A.map f).rank ≤ r := by
    let colA : Fin n → B_sub := fun j => ⟨fun i => A i j, ⟨Pi.single j 1, by
      ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩⟩
    let U : Matrix (Fin m) (Fin r) K := fun i k => (b k).1 i
    let V : Matrix (Fin r) (Fin n) K := fun k j => b.repr (colA j) k
    have hUV : U * V = A := by
      ext i j
      rw [Matrix.mul_apply]
      have hrep := b.sum_repr (colA j)
      have hi := congrFun (congrArg Subtype.val hrep) i
      change (∑ k : Fin r, (b k).1 i * (b.repr (colA j) k)) = (colA j).1 i
      rw [← hi, Submodule.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (b k).1 i * (b.repr (colA j) k) = (b.repr (colA j) k) * (b k).1 i
      exact mul_comm _ _
    have hUV_map : (U.map f) * (V.map f) = A.map f := by
      rw [← Matrix.map_mul, hUV]
    rw [← hUV_map]
    calc ((U.map f) * (V.map f)).rank ≤ (U.map f).rank := Matrix.rank_mul_le_left _ _
      _ ≤ r := Matrix.rank_le_width (U.map f)
  have hge : r ≤ (A.map f).rank := by
    have hx : ∀ k : Fin r, ∃ x : Fin n → K, A *ᵥ x = (b k).1 := fun k => (b k).2
    let R_mat : Matrix (Fin n) (Fin r) K := fun j k => Classical.choose (hx k) j
    have hAR : ∀ k : Fin r, (A * R_mat) *ᵥ Pi.single k 1 = (b k).1 := by
      intro k
      have hcol : (A * R_mat) *ᵥ Pi.single k 1 = A *ᵥ (Classical.choose (hx k)) := by
        rw [← Matrix.mulVec_mulVec]; congr 1; ext j
        simp [R_mat, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol]
      exact Classical.choose_spec (hx k)
    have hinj : Function.Injective (Matrix.mulVecLin (A * R_mat)) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have hv_eq : ∑ k : Fin r, v k • (b k).1 = 0 := by
        have hv1 : v = ∑ k : Fin r, v k • Pi.single k (1 : K) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        calc ∑ k : Fin r, v k • (b k).1
            = ∑ k : Fin r, v k • ((A * R_mat) *ᵥ Pi.single k 1) := by simp_rw [hAR]
          _ = (A * R_mat) *ᵥ (∑ k : Fin r, v k • Pi.single k (1 : K)) := by
                rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun k _ => (Matrix.mulVec_smul _ _ _).symm
          _ = (A * R_mat) *ᵥ v := by rw [← hv1]
          _ = 0 := hv
      have hv_sub : ∑ k : Fin r, v k • b k = 0 := Subtype.ext (by simpa using hv_eq)
      have hli := Fintype.linearIndependent_iff.mp b.linearIndependent v hv_sub
      ext k; exact hli k
    obtain ⟨L_lin, hL⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin (A * R_mat))
      (LinearMap.ker_eq_bot.mpr hinj)
    let L_mat : Matrix (Fin r) (Fin m) K := LinearMap.toMatrix' L_lin
    have hLAR : L_mat * (A * R_mat) = 1 := by
      ext p q
      have h1 := congrFun (LinearMap.congr_fun hL (Pi.single q (1 : K))) p
      have hL_mat : L_lin ((A * R_mat) *ᵥ Pi.single q 1) = L_mat *ᵥ ((A * R_mat) *ᵥ Pi.single q 1) :=
        (LinearMap.congr_fun (Matrix.toLin'_toMatrix' L_lin) _).symm
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply] at h1
      rw [hL_mat, Matrix.mulVec_mulVec] at h1
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h1
    have hLAR_map : (L_mat.map f) * ((A.map f) * (R_mat.map f)) = 1 := by
      have h := congrArg (Matrix.map · f) hLAR
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_one f (map_zero f) (map_one f)] at h
      exact h
    calc r = (1 : Matrix (Fin r) (Fin r) L).rank := by
            rw [Matrix.rank_one, Fintype.card_fin]
      _ = ((L_mat.map f) * ((A.map f) * (R_mat.map f))).rank := by rw [hLAR_map]
      _ ≤ ((A.map f) * (R_mat.map f)).rank := Matrix.rank_mul_le_right _ _
      _ ≤ (A.map f).rank := Matrix.rank_mul_le_left _ _
  exact le_antisymm hle hge

/-- **Fullness descent under any field homomorphism `f : K →+* L`**. -/
theorem isFull_of_isFull_map {L : Type*} [Field L] (f : K →+* L)
    {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull (fun i => (M i).map f)) :
    IsFull M := by
  classical
  intro U
  set r := Module.finrank K U
  let b : Module.Basis (Fin r) K U := Module.finBasisOfFinrankEq K U rfl
  let B : Matrix (Fin D) (Fin r) K := fun p k => (b k).1 p
  let S : Matrix (Fin D) (ι × Fin r) K := fun p ik => (M ik.1 * B) p ik.2
  have hB_repr : ∀ (u : Fin D → K) (hu : u ∈ U), B *ᵥ (fun k => b.repr ⟨u, hu⟩ k) = u := by
    intro u hu
    ext p
    have hrep := b.sum_repr ⟨u, hu⟩
    have hp := congrFun (congrArg Subtype.val hrep) p
    change (∑ k : Fin r, (b k).1 p * b.repr ⟨u, hu⟩ k) = (⟨u, hu⟩ : U).1 p
    rw [← hp, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (b k).1 p * b.repr ⟨u, hu⟩ k = b.repr ⟨u, hu⟩ k * (b k).1 p
    exact mul_comm _ _
  have hU_rank : B.rank = r := by
    have hrange : LinearMap.range B.mulVecLin = U := by
      ext v
      constructor
      · rintro ⟨c, rfl⟩
        have hv : B *ᵥ c = ∑ k : Fin r, c k • (b k).1 := by
          ext p; simp [B, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
        change B *ᵥ c ∈ U
        rw [hv]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (b k).2
      · intro hv
        exact ⟨fun k => b.repr ⟨v, hv⟩ k, hB_repr v hv⟩
    change Module.finrank K (LinearMap.range B.mulVecLin) = r
    rw [hrange]
  have hS_range : LinearMap.range S.mulVecLin = imageSpan M U := by
    ext v
    constructor
    · rintro ⟨c, rfl⟩
      have hv : S *ᵥ c = ∑ i : ι, M i *ᵥ (B *ᵥ (fun k => c (i, k))) := by
        ext p
        simp only [S, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc ∑ k : Fin r, (M i * B) p k * c (i, k)
            = ∑ k : Fin r, (∑ q : Fin D, M i p q * B q k) * c (i, k) := by simp [Matrix.mul_apply]
          _ = ∑ k : Fin r, ∑ q : Fin D, M i p q * (B q k * c (i, k)) := by
                refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => by ring
          _ = ∑ q : Fin D, M i p q * ∑ k : Fin r, B q k * c (i, k) := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
      change S *ᵥ c ∈ imageSpan M U
      rw [hv]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hBc : B *ᵥ (fun k => c (i, k)) ∈ U := by
        have h1 : B *ᵥ (fun k => c (i, k)) = ∑ k : Fin r, c (i, k) • (b k).1 := by
          ext p; simp [B, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
        rw [h1]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (b k).2
      exact le_iSup (fun j => U.map (Matrix.toLin' (M j))) i ⟨_, hBc, rfl⟩
    · intro hv
      have hle : imageSpan M U ≤ LinearMap.range S.mulVecLin := by
        unfold imageSpan
        rw [iSup_le_iff]
        intro i
        rintro y ⟨u, hu, rfl⟩
        set c : Fin r → K := fun k => b.repr ⟨u, hu⟩ k
        have hu_eq : B *ᵥ c = u := hB_repr u hu
        refine ⟨fun jk => if jk.1 = i then c jk.2 else 0, ?_⟩
        ext p
        change (S *ᵥ fun jk => if jk.1 = i then c jk.2 else 0) p = (M i *ᵥ u) p
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
        · simp only [↓reduceIte, ← hu_eq, S, Matrix.mulVec, dotProduct]
          calc ∑ k : Fin r, (M i * B) p k * c k
              = ∑ k : Fin r, (∑ q : Fin D, M i p q * B q k) * c k := by simp [Matrix.mul_apply]
            _ = ∑ k : Fin r, ∑ q : Fin D, M i p q * (B q k * c k) := by
                  refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => by ring
            _ = ∑ q : Fin D, M i p q * ∑ k : Fin r, B q k * c k := by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
        · intro j _ hji
          exact Finset.sum_eq_zero fun k _ => by simp [hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      exact hle hv
  let U_L : Submodule L (Fin D → L) := LinearMap.range (B.map f).mulVecLin
  have hUL_dim : Module.finrank L U_L = r := by
    change (B.map f).rank = r
    rw [rank_map_eq_of_ringHom f B, hU_rank]
  let eIdx : Fin (Fintype.card (ι × Fin r)) ≃ (ι × Fin r) := (Fintype.equivFin (ι × Fin r)).symm
  let S' : Matrix (Fin D) (Fin (Fintype.card (ι × Fin r))) K := S.submatrix id eIdx
  have hS'_rank : S'.rank = Module.finrank K (imageSpan M U) := by
    have hr : LinearMap.range S'.mulVecLin = LinearMap.range S.mulVecLin := by
      ext v; constructor
      · rintro ⟨x, rfl⟩
        refine ⟨x ∘ eIdx.symm, ?_⟩
        ext p; simp only [S', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
        rw [← eIdx.sum_comp]; simp
      · rintro ⟨x, rfl⟩
        refine ⟨x ∘ eIdx, ?_⟩
        ext p; simp only [S', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
        rw [← eIdx.sum_comp]; simp
    change Module.finrank K (LinearMap.range S'.mulVecLin) = _
    rw [hr, hS_range]
  have himL_le : imageSpan (fun i => (M i).map f) U_L ≤ LinearMap.range (S'.map f).mulVecLin := by
    unfold imageSpan
    rw [iSup_le_iff]
    intro i
    rintro y ⟨u, ⟨c, rfl⟩, rfl⟩
    refine ⟨fun t => if (eIdx t).1 = i then c (eIdx t).2 else 0, ?_⟩
    ext p
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, S',
      Matrix.submatrix_apply, id_eq, Matrix.toLin'_apply]
    rw [eIdx.sum_comp (fun ik => f (S p ik) * (if ik.1 = i then c ik.2 else 0))]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp only [↓reduceIte, S, Matrix.mul_apply, map_sum, map_mul]
      calc ∑ k : Fin r, (∑ q : Fin D, f (M i p q) * f (B q k)) * c k
          = ∑ k : Fin r, ∑ q : Fin D, f (M i p q) * (f (B q k) * c k) := by
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => by ring
        _ = ∑ q : Fin D, f (M i p q) * ∑ k : Fin r, f (B q k) * c k := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
    · intro j _ hji; exact Finset.sum_eq_zero fun k _ => by simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h1 := hfull U_L
  rw [hUL_dim] at h1
  have h2 : Module.finrank L (imageSpan (fun i => (M i).map f) U_L) ≤ (S'.map f).rank :=
    Submodule.finrank_mono himL_le
  rw [rank_map_eq_of_ringHom f S', hS'_rank] at h2
  exact h1.trans h2

end FullnessExtension

/-! ## Section 2: Elementary Finite-Field Blow-Ups -/

section FiniteFieldBlowup

open Polynomial

/-- Every finite field `F` admits a finite extension `E` (in the same universe) of cardinality
strictly exceeding `B`. -/
lemma exists_large_finite_field_extension.{u} (F : Type u) [Field F] [Fintype F] (B : ℕ) :
    ∃ (E : Type u) (_ : Field E) (_ : Fintype E) (_ : Algebra F E) (_ : FiniteDimensional F E),
      B < Fintype.card E := by
  classical
  let q := Fintype.card F
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 ≤ k ∧ B < q ^ k := by
    refine ⟨B + 1, by omega, ?_⟩
    calc B < B + 1 := Nat.lt_succ_self B
      _ < 2 ^ (B + 1) := Nat.lt_two_pow_self
      _ ≤ q ^ (B + 1) := Nat.pow_le_pow_left hq_ge2 (B + 1)
  let N := q ^ k
  have hN_gt1 : 1 < N := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ q ^ 1 := Nat.pow_le_pow_left hq_ge2 1
      _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk.1
  let g : F[X] := X ^ N - X
  have hg_natDeg : g.natDegree = N := by
    have hlt : (X : F[X]).natDegree < (X ^ N : F[X]).natDegree := by
      rw [natDegree_X, natDegree_X_pow]; exact hN_gt1
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hN_cast_zero : (N : F) = 0 := by
    let p := ringChar F
    have hchar : CharP F p := ringChar.charP F
    obtain ⟨n, _, hcard⟩ := FiniteField.card F p
    have hdvd : p ∣ N := by
      have hp_dvd_q : p ∣ q := by
        exact ⟨p ^ ((n : ℕ) - 1), by dsimp only [q]; rw [hcard, ← pow_succ', Nat.sub_add_cancel n.pos]⟩
      exact hp_dvd_q.trans (dvd_pow_self q (by omega : k ≠ 0))
    exact (CharP.cast_eq_zero_iff F p N).mpr hdvd
  have hg_deriv : derivative g = -1 := by
    simp [g, derivative_sub, derivative_X_pow, hN_cast_zero]
  have hg_sep : g.Separable := by
    rw [Polynomial.Separable, hg_deriv]
    exact ⟨0, -1, by ring⟩
  let E : Type u := g.SplittingField
  have hfin : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  have hroots : Fintype.card (g.rootSet E) = N := by
    rw [Polynomial.card_rootSet_eq_natDegree hg_sep (SplittingField.splits g), hg_natDeg]
  have hcard_ge : N ≤ Fintype.card E := by
    rw [← hroots]
    exact Fintype.card_subtype_le _
  exact ⟨E, inferInstance, Fintype.ofFinite E, inferInstance, inferInstance, lt_of_lt_of_le hk.2 hcard_ge⟩

/-- Kronecker blow-up `∑ i, M_i ⊗ X_i` on `Fin D × Fin r`. -/
def kroneckerBlowup {R : Type*} [CommRing R] {D r : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) R) (X : ι → Matrix (Fin r) (Fin r) R) :
    Matrix (Fin D × Fin r) (Fin D × Fin r) R :=
  ∑ i : ι, Matrix.kroneckerMap (· * ·) (M i) (X i)

/-- Every element of a finite supremum of submodules is a finite sum of elements from the summands. -/
lemma mem_iSup_finset_iff_exists_sum {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    {ι : Type*} (s : Finset ι) (f : ι → Submodule E W) (y : W) :
    y ∈ (⨆ i ∈ s, f i) ↔ ∃ g : ι → W, (∀ i ∈ s, g i ∈ f i) ∧ y = ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot,
      IsEmpty.forall_iff, implies_true, Finset.sum_empty, true_and]
    exact ⟨fun hy => ⟨0, hy⟩, fun ⟨_, hy⟩ => hy⟩
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Submodule.mem_sup]
    constructor
    · rintro ⟨x, hx, z, hz, rfl⟩
      obtain ⟨g, hg_mem, rfl⟩ := (ih z).mp hz
      refine ⟨fun i => if i = a then x else g i, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · simpa using hx
        · have hne : i ≠ a := fun h => ha (h ▸ his)
          simpa [hne] using hg_mem i his
      · rw [Finset.sum_insert ha]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        simp [hne]
    · rintro ⟨g, hg_mem, rfl⟩
      rw [Finset.sum_insert ha]
      refine ⟨g a, hg_mem a (Finset.mem_insert_self a s), ∑ i ∈ s, g i, ?_, rfl⟩
      exact (ih _).mpr ⟨g, fun i hi => hg_mem i (Finset.mem_insert_of_mem hi), rfl⟩

/-- Exact rank-nullity double-counting bound for the number of singular blow-ups of a strictly
full tuple `A` over a finite field `E`:
`(q - 1) * |{X | det B_A(X) = 0}| < |Ω| * (1 + N_d / q^n)`. -/
lemma card_singular_blowup_strictlyFull {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {d : ℕ} (_hd : 1 ≤ d) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Matrix (Fin d) (Fin d) E} (hsf : IsStrictlyFull A) (n : ℕ) (_hn : 1 ≤ n) :
    ((Fintype.card E : ℝ) - 1) *
      ((Finset.univ.filter fun X : ι → Matrix (Fin n) (Fin n) E => (kroneckerBlowup A X).det = 0).card : ℝ) <
      (Fintype.card (ι → Matrix (Fin n) (Fin n) E) : ℝ) *
        (1 + (Fintype.card (Submodule E (Fin d → E)) : ℝ) / (Fintype.card E : ℝ) ^ n) := by
  classical
  set q : ℝ := (Fintype.card E : ℝ)
  let Ω := ι → Matrix (Fin n) (Fin n) E
  set N_d : ℝ := (Fintype.card (Submodule E (Fin d → E)) : ℝ)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge2 : (2 : ℝ) ≤ q := by
    have h2 : 2 ≤ Fintype.card E := Fintype.one_lt_card
    dsimp only [q]; exact_mod_cast h2
  let Φ : Matrix (Fin d) (Fin n) E → (Ω →ₗ[E] Matrix (Fin d) (Fin n) E) := fun Z =>
    { toFun := fun X => ∑ i : ι, A i * Z * (X i)ᵀ
      map_add' := fun X Y => by
        ext p r
        simp only [Matrix.sum_apply, Matrix.add_apply]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.add_apply, Matrix.transpose_add, Matrix.mul_add, Matrix.add_apply]
      map_smul' := fun c X => by
        ext p r
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] }
  have hvec_apply : ∀ (X : Ω) (Z : Matrix (Fin d) (Fin n) E) (p : Fin d) (r : Fin n),
      (kroneckerBlowup A X *ᵥ fun ps : Fin d × Fin n => Z ps.1 ps.2) (p, r) = (Φ Z X) p r := by
    intro X Z p r
    simp only [kroneckerBlowup, Matrix.mulVec, dotProduct, Matrix.sum_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Φ, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mul_apply, Matrix.transpose_apply]
    trans ∑ j : Fin d, ∑ s : Fin n, ∑ i : ι, A i p j * X i r s * Z j s
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => Finset.sum_mul _ _ _
    · rw [Finset.sum_comm]
      trans ∑ s : Fin n, ∑ i : ι, ∑ j : Fin d, A i p j * Z j s * X i r s
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
  have hvec_eq : ∀ (X : Ω) (Z : Matrix (Fin d) (Fin n) E),
      (kroneckerBlowup A X *ᵥ fun ps : Fin d × Fin n => Z ps.1 ps.2) = 0 ↔ Φ Z X = 0 := by
    intro X Z
    constructor
    · intro h0; ext p r; rw [← hvec_apply X Z p r, h0]; rfl
    · intro h0; ext ⟨p, r⟩; rw [hvec_apply X Z p r, h0]; rfl
  let colIn : Submodule E (Fin d → E) → Submodule E (Matrix (Fin d) (Fin n) E) := fun W =>
    { carrier := { Y | ∀ r : Fin n, (fun p => Y p r) ∈ W }
      add_mem' := fun hx hy r => W.add_mem (hx r) (hy r)
      zero_mem' := fun _ => W.zero_mem
      smul_mem' := fun c _ hx r => W.smul_mem c (hx r) }
  have hcolIn_finrank : ∀ W : Submodule E (Fin d → E),
      Module.finrank E (colIn W) = n * Module.finrank E W := by
    intro W
    let e : colIn W ≃ₗ[E] (Fin n → W) :=
      { toFun := fun Y r => ⟨fun p => Y.1 p r, Y.2 r⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨fun p r => (f r).1 p, fun r => (f r).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [LinearEquiv.finrank_eq e, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hcolIn_card : ∀ W : Submodule E (Fin d → E),
      Fintype.card (colIn W) = (Fintype.card E) ^ (n * Module.finrank E W) := by
    intro W
    rw [← hcolIn_finrank W]
    exact Module.card_eq_pow_finrank (K := E) (V := colIn W)
  have hrange_Phi : ∀ Z : Matrix (Fin d) (Fin n) E,
      LinearMap.range (Φ Z) = colIn (imageSpan A (LinearMap.range Z.mulVecLin)) := by
    intro Z
    set U := LinearMap.range Z.mulVecLin
    set V := imageSpan A U
    ext Y
    constructor
    · rintro ⟨X, rfl⟩ r
      change (fun p => (∑ i : ι, A i * Z * (X i)ᵀ) p r) ∈ V
      have hcol : (fun p => (∑ i : ι, A i * Z * (X i)ᵀ) p r) =
          ∑ i : ι, A i *ᵥ (Z *ᵥ (fun s => X i r s)) := by
        ext p
        simp only [Matrix.sum_apply, Finset.sum_apply, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc ∑ s : Fin n, (∑ j : Fin d, A i p j * Z j s) * X i r s
            = ∑ s : Fin n, ∑ j : Fin d, A i p j * (Z j s * X i r s) :=
              Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : Fin d, A i p j * ∑ s : Fin n, Z j s * X i r s := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      rw [hcol]
      refine Submodule.sum_mem _ fun i _ => ?_
      exact le_iSup (fun j => U.map (Matrix.toLin' (A j))) i
        ⟨Z *ᵥ (fun s => X i r s), ⟨fun s => X i r s, rfl⟩, rfl⟩
    · intro hY
      have hsup : V = ⨆ i ∈ (Finset.univ : Finset ι), U.map (Matrix.toLin' (A i)) := by
        unfold V imageSpan; simp
      have hex_col : ∀ r : Fin n, ∃ w : ι → Fin n → E,
          (fun p => Y p r) = ∑ i : ι, A i *ᵥ (Z *ᵥ (w i)) := by
        intro r
        have hr : (fun p => Y p r) ∈ ⨆ i ∈ (Finset.univ : Finset ι), U.map (Matrix.toLin' (A i)) :=
          hsup ▸ hY r
        obtain ⟨g, hg_mem, hg_sum⟩ := (mem_iSup_finset_iff_exists_sum Finset.univ _ _).mp hr
        have hex_i : ∀ i : ι, ∃ wi : Fin n → E, A i *ᵥ (Z *ᵥ wi) = g i := by
          intro i
          rcases hg_mem i (Finset.mem_univ i) with ⟨u, ⟨wi, rfl⟩, hAu⟩
          exact ⟨wi, hAu⟩
        refine ⟨fun i => Classical.choose (hex_i i), ?_⟩
        rw [hg_sum]
        exact Finset.sum_congr rfl fun i _ => (Classical.choose_spec (hex_i i)).symm
      let X : Ω := fun i r s => Classical.choose (hex_col r) i s
      refine ⟨X, ?_⟩
      ext p r
      have hr := congrFun (Classical.choose_spec (hex_col r)) p
      rw [hr]
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Finset.sum_apply,
        Matrix.mulVec, dotProduct, Matrix.mul_apply, X]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc ∑ s : Fin n, (∑ j : Fin d, A i p j * Z j s) * Classical.choose (hex_col r) i s
          = ∑ s : Fin n, ∑ j : Fin d, A i p j * (Z j s * Classical.choose (hex_col r) i s) :=
            Finset.sum_congr rfl fun s _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin d, A i p j * ∑ s : Fin n, Z j s * Classical.choose (hex_col r) i s := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hker_card : ∀ Z : Matrix (Fin d) (Fin n) E,
      ((Finset.univ.filter fun X : Ω => Φ Z X = 0).card : ℝ) =
        (Fintype.card Ω : ℝ) / q ^ (n * Module.finrank E (imageSpan A (LinearMap.range Z.mulVecLin))) := by
    intro Z
    have hcard_eq : (Finset.univ.filter fun X : Ω => Φ Z X = 0).card = Fintype.card (LinearMap.ker (Φ Z)) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
    rw [hcard_eq]
    have hrn := LinearMap.finrank_range_add_finrank_ker (Φ Z)
    rw [hrange_Phi Z, hcolIn_finrank] at hrn
    have hpow_ker : Fintype.card (LinearMap.ker (Φ Z)) = (Fintype.card E) ^ (Module.finrank E (LinearMap.ker (Φ Z))) :=
      Module.card_eq_pow_finrank (K := E) (V := LinearMap.ker (Φ Z))
    have hpow_dom : Fintype.card Ω = (Fintype.card E) ^ (Module.finrank E Ω) :=
      Module.card_eq_pow_finrank (K := E) (V := Ω)
    have hmul_nat : Fintype.card (LinearMap.ker (Φ Z)) *
        (Fintype.card E) ^ (n * Module.finrank E (imageSpan A (LinearMap.range Z.mulVecLin))) =
        Fintype.card Ω := by
      rw [hpow_ker, hpow_dom, ← pow_add, add_comm, hrn]
    have hmul_real : (Fintype.card (LinearMap.ker (Φ Z)) : ℝ) *
        q ^ (n * Module.finrank E (imageSpan A (LinearMap.range Z.mulVecLin))) =
        (Fintype.card Ω : ℝ) := by
      dsimp only [q]; exact_mod_cast hmul_nat
    exact eq_div_of_mul_eq (pow_pos hq_pos _).ne' hmul_real
  let singSet := Finset.univ.filter fun X : Ω => (kroneckerBlowup A X).det = 0
  let nzZ := Finset.univ.filter fun Z : Matrix (Fin d) (Fin n) E => Z ≠ 0
  have hLHS : (q - 1) * (singSet.card : ℝ) ≤
      ∑ X ∈ Finset.univ, ((nzZ.filter fun Z => Φ Z X = 0).card : ℝ) := by
    have hperX : ∀ X ∈ singSet, (Fintype.card E - 1 : ℕ) ≤ (nzZ.filter fun Z => Φ Z X = 0).card := by
      intro X hX
      have hdet0 : (kroneckerBlowup A X).det = 0 := (Finset.mem_filter.mp hX).2
      have hnotinj : ¬ Function.Injective (kroneckerBlowup A X).mulVecLin := by
        intro hinj
        have hunit : IsUnit (kroneckerBlowup A X).det := by
          have hsurj := LinearMap.injective_iff_surjective.mp hinj
          obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hsurj)
          let G := LinearMap.toMatrix' g
          have hmul : kroneckerBlowup A X * G = 1 := by
            ext p q
            have h1 := congrFun (LinearMap.congr_fun hg (Pi.single q (1 : E))) p
            have hG : g (Pi.single q 1) = G *ᵥ Pi.single q 1 := (LinearMap.congr_fun (Matrix.toLin'_toMatrix' g) _).symm
            simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.mulVecLin_apply] at h1
            rw [hG, Matrix.mulVec_mulVec] at h1
            simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h1
          have hdm := congrArg Matrix.det hmul
          rw [Matrix.det_mul, Matrix.det_one] at hdm
          exact isUnit_iff_exists_inv.mpr ⟨_, hdm⟩
        exact hunit.ne_zero hdet0
      have hker_ne : LinearMap.ker (kroneckerBlowup A X).mulVecLin ≠ ⊥ := fun h =>
        hnotinj (LinearMap.ker_eq_bot.mp h)
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      let Z₀ : Matrix (Fin d) (Fin n) E := fun p r => v (p, r)
      have hZ₀_ne : Z₀ ≠ 0 := by
        intro h0; apply hv_ne; ext ⟨p, r⟩; exact congrFun (congrFun h0 p) r
      have hZ₀_ker : Φ Z₀ X = 0 := (hvec_eq X Z₀).mp hv_mem
      let nzE := Finset.univ.filter fun c : E => c ≠ 0
      have hnzE_card : nzE.card = Fintype.card E - 1 := by
        have : nzE = Finset.univ.erase (0 : E) := by ext c; simp [nzE]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
      rw [← hnzE_card]
      refine Finset.card_le_card_of_injOn (fun c : E => c • Z₀) ?_ ?_
      · intro c hc
        have hc0 : c ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
        rw [Finset.mem_coe, Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, smul_ne_zero hc0 hZ₀_ne⟩, ?_⟩
        ext p r
        have hpr : (Φ (c • Z₀) X) p r = c * (Φ Z₀ X) p r := by
          simp [Φ, Matrix.smul_mul, Matrix.mul_smul, Finset.mul_sum]
        rw [hpr, hZ₀_ker, Matrix.zero_apply, mul_zero]
      · intro c₁ _ c₂ _ heq
        have hex : ∃ p r, Z₀ p r ≠ 0 := by
          by_contra hall; push Not at hall; exact hZ₀_ne (by ext p r; exact hall p r)
        obtain ⟨p, r, hpr⟩ := hex
        have h1 := congrFun (congrFun heq p) r
        simp only [Matrix.smul_apply, smul_eq_mul] at h1
        exact mul_right_cancel₀ hpr h1
    have hnat : (Fintype.card E - 1) * singSet.card ≤
        ∑ X ∈ Finset.univ, (nzZ.filter fun Z => Φ Z X = 0).card := by
      calc (Fintype.card E - 1) * singSet.card
          = ∑ _ ∈ singSet, (Fintype.card E - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ X ∈ singSet, (nzZ.filter fun Z => Φ Z X = 0).card := Finset.sum_le_sum hperX
        _ ≤ ∑ X ∈ Finset.univ, (nzZ.filter fun Z => Φ Z X = 0).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hcast : ((Fintype.card E - 1 : ℕ) : ℝ) = q - 1 := by
      rw [Nat.cast_sub (Nat.one_le_of_lt Fintype.one_lt_card)]; simp [q]
    have hreal : ((Fintype.card E - 1 : ℕ) : ℝ) * (singSet.card : ℝ) ≤
        ∑ X ∈ Finset.univ, ((nzZ.filter fun Z => Φ Z X = 0).card : ℝ) := by
      exact_mod_cast hnat
    rwa [hcast] at hreal
  have hswap : ∑ X ∈ Finset.univ, ((nzZ.filter fun Z => Φ Z X = 0).card : ℝ) =
      ∑ Z ∈ nzZ, ((Finset.univ.filter fun X : Ω => Φ Z X = 0).card : ℝ) := by
    have hnat : ∑ X ∈ Finset.univ, (nzZ.filter fun Z => Φ Z X = 0).card =
        ∑ Z ∈ nzZ, (Finset.univ.filter fun X : Ω => Φ Z X = 0).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    exact_mod_cast hnat
  have hRHS : ∑ Z ∈ nzZ, ((Finset.univ.filter fun X : Ω => Φ Z X = 0).card : ℝ) <
      (Fintype.card Ω : ℝ) * (1 + N_d / q ^ n) := by
    simp_rw [hker_card]
    have hpart : ∑ Z ∈ nzZ, (Fintype.card Ω : ℝ) / q ^ (n * Module.finrank E (imageSpan A (LinearMap.range Z.mulVecLin))) =
        ∑ U : Submodule E (Fin d → E),
          ∑ Z ∈ nzZ.filter (fun Z => LinearMap.range Z.mulVecLin = U),
            (Fintype.card Ω : ℝ) / q ^ (n * Module.finrank E (imageSpan A U)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun Z : Matrix (Fin d) (Fin n) E => LinearMap.range Z.mulVecLin)
        (t := (Finset.univ : Finset (Submodule E (Fin d → E)))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun Z hZ => ?_
      rw [(Finset.mem_filter.mp hZ).2]
    rw [hpart]
    have hbot : ∑ Z ∈ nzZ.filter (fun Z => LinearMap.range Z.mulVecLin = ⊥),
        (Fintype.card Ω : ℝ) / q ^ (n * Module.finrank E (imageSpan A ⊥)) = 0 := by
      refine Finset.sum_eq_zero fun Z hZ => ?_
      exfalso
      have hZne : Z ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hZ).1).2
      have hZb : LinearMap.range Z.mulVecLin = ⊥ := (Finset.mem_filter.mp hZ).2
      apply hZne; ext p r
      have hcol : (Z *ᵥ Pi.single r 1) ∈ LinearMap.range Z.mulVecLin := ⟨Pi.single r 1, rfl⟩
      rw [hZb, Submodule.mem_bot] at hcol
      have hp := congrFun hcol p
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hp
    have htop_lt : ∑ Z ∈ nzZ.filter (fun Z => LinearMap.range Z.mulVecLin = ⊤),
        (Fintype.card Ω : ℝ) / q ^ (n * Module.finrank E (imageSpan A ⊤)) < (Fintype.card Ω : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hdim_top : Module.finrank E (imageSpan A ⊤) = d := by
        have hle := Submodule.finrank_le (imageSpan A ⊤)
        have hge := hsf.1 ⊤
        simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at hle hge ⊢
        omega
      rw [hdim_top]
      have hcard_lt : (nzZ.filter fun Z => LinearMap.range Z.mulVecLin = ⊤).card < (Fintype.card E) ^ (n * d) := by
        have hsub : nzZ.filter (fun Z => LinearMap.range Z.mulVecLin = ⊤) ⊆ nzZ := Finset.filter_subset _ _
        have hnz_card : nzZ.card = Fintype.card (Matrix (Fin d) (Fin n) E) - 1 := by
          have : nzZ = Finset.univ.erase (0 : Matrix (Fin d) (Fin n) E) := by ext Z; simp [nzZ]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
        have hmat_card : Fintype.card (Matrix (Fin d) (Fin n) E) = (Fintype.card E) ^ (n * d) := by
          change Fintype.card (Fin d → Fin n → E) = _
          rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
        have hpos_mat : 0 < (Fintype.card E) ^ (n * d) := pow_pos Fintype.card_pos _
        calc (nzZ.filter fun Z => LinearMap.range Z.mulVecLin = ⊤).card
            ≤ nzZ.card := Finset.card_le_card hsub
          _ = (Fintype.card E) ^ (n * d) - 1 := by rw [hnz_card, hmat_card]
          _ < (Fintype.card E) ^ (n * d) := Nat.sub_lt hpos_mat Nat.one_pos
      have hcard_lt_R : ((nzZ.filter fun Z => LinearMap.range Z.mulVecLin = ⊤).card : ℝ) < q ^ (n * d) := by
        dsimp only [q]; exact_mod_cast hcard_lt
      have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [mul_div_assoc', div_lt_iff₀ (pow_pos hq_pos _)]
      nlinarith
    have hproper : ∀ U : Submodule E (Fin d → E), U ≠ ⊥ → U ≠ ⊤ →
        ∑ Z ∈ nzZ.filter (fun Z => LinearMap.range Z.mulVecLin = U),
          (Fintype.card Ω : ℝ) / q ^ (n * Module.finrank E (imageSpan A U)) ≤
          (Fintype.card Ω : ℝ) / q ^ n := by
      intro U hU0 hUtop
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : (nzZ.filter fun Z => LinearMap.range Z.mulVecLin = U).card ≤
          (Fintype.card E) ^ (n * Module.finrank E U) := by
        rw [← hcolIn_card U]
        have hsub : (nzZ.filter fun Z => LinearMap.range Z.mulVecLin = U) ⊆
            Finset.univ.filter (fun Z : Matrix (Fin d) (Fin n) E => Z ∈ colIn U) := by
          intro Z hZ
          have hZU : LinearMap.range Z.mulVecLin = U := (Finset.mem_filter.mp hZ).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun r => ?_⟩
          rw [← hZU]
          refine ⟨Pi.single r 1, ?_⟩
          ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        calc (nzZ.filter fun Z => LinearMap.range Z.mulVecLin = U).card
            ≤ (Finset.univ.filter fun Z : Matrix (Fin d) (Fin n) E => Z ∈ colIn U).card :=
              Finset.card_le_card hsub
          _ = Fintype.card (colIn U) := by
              rw [← Fintype.card_subtype]
      have hcard_le_R : ((nzZ.filter fun Z => LinearMap.range Z.mulVecLin = U).card : ℝ) ≤
          q ^ (n * Module.finrank E U) := by dsimp only [q]; exact_mod_cast hcard_le
      have hsf_U : Module.finrank E U + 1 ≤ Module.finrank E (imageSpan A U) := hsf.2 U hU0 hUtop
      have hpow_le : q ^ (n * Module.finrank E U) * q ^ n ≤
          q ^ (n * Module.finrank E (imageSpan A U)) := by
        rw [← pow_add]
        have h1 : n * Module.finrank E U + n ≤ n * Module.finrank E (imageSpan A U) := by
          calc n * Module.finrank E U + n = n * (Module.finrank E U + 1) := by ring
            _ ≤ n * Module.finrank E (imageSpan A U) := Nat.mul_le_mul_left n hsf_U
        exact pow_le_pow_right₀ (by linarith) h1
      have hΩ_nn : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
      calc ((nzZ.filter fun Z => LinearMap.range Z.mulVecLin = U).card : ℝ) *
              ((Fintype.card Ω : ℝ) / q ^ (n * Module.finrank E (imageSpan A U)))
          ≤ q ^ (n * Module.finrank E U) *
              ((Fintype.card Ω : ℝ) / q ^ (n * Module.finrank E (imageSpan A U))) :=
            mul_le_mul_of_nonneg_right hcard_le_R (by positivity)
        _ ≤ (Fintype.card Ω : ℝ) / q ^ n := by
            rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hq_pos _) (pow_pos hq_pos _)]
            have := mul_le_mul_of_nonneg_left hpow_le hΩ_nn
            linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⊤ : Submodule E (Fin d → E)))]
    have herase : ∑ U ∈ Finset.univ.erase (⊤ : Submodule E (Fin d → E)),
        ∑ Z ∈ nzZ.filter (fun Z => LinearMap.range Z.mulVecLin = U),
          (Fintype.card Ω : ℝ) / q ^ (n * Module.finrank E (imageSpan A U)) ≤
        (Fintype.card Ω : ℝ) * (N_d / q ^ n) := by
      have h1 : ∑ U ∈ Finset.univ.erase (⊤ : Submodule E (Fin d → E)),
          ∑ Z ∈ nzZ.filter (fun Z => LinearMap.range Z.mulVecLin = U),
            (Fintype.card Ω : ℝ) / q ^ (n * Module.finrank E (imageSpan A U)) ≤
          ∑ _ ∈ Finset.univ.erase (⊤ : Submodule E (Fin d → E)), (Fintype.card Ω : ℝ) / q ^ n := by
        refine Finset.sum_le_sum fun U hU => ?_
        have hUtop : U ≠ ⊤ := (Finset.mem_erase.mp hU).1
        by_cases hU0 : U = ⊥
        · subst hU0; rw [hbot]; positivity
        · exact hproper U hU0 hUtop
      refine h1.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((Finset.univ.erase (⊤ : Submodule E (Fin d → E))).card : ℝ) ≤ N_d := by
        dsimp only [N_d]
        have hnat : (Finset.univ.erase (⊤ : Submodule E (Fin d → E))).card ≤
            Fintype.card (Submodule E (Fin d → E)) := Finset.card_erase_le
        exact_mod_cast hnat
      calc ((Finset.univ.erase (⊤ : Submodule E (Fin d → E))).card : ℝ) * ((Fintype.card Ω : ℝ) / q ^ n)
          ≤ N_d * ((Fintype.card Ω : ℝ) / q ^ n) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (Fintype.card Ω : ℝ) * (N_d / q ^ n) := by ring
    linarith
  have hfin : (q - 1) * (singSet.card : ℝ) < (Fintype.card Ω : ℝ) * (1 + N_d / q ^ n) := by
    linarith
  exact hfin

/-- A strictly full block of positive dimension, bundled for list-based decomposition. -/
structure StrictlyFullBlock (E : Type*) [Field E] (ι : Type*) [Fintype ι] where
  dim : ℕ
  dim_pos : 1 ≤ dim
  tuple : ι → Matrix (Fin dim) (Fin dim) E
  strictlyFull : IsStrictlyFull tuple

/-- Any full tuple `M` of dimension `D ≥ 1` decomposes into a nonempty list of `≤ D` strictly
full blocks whose Kronecker blow-ups detect singularity of `kroneckerBlowup M X`. -/
lemma exists_strictlyFull_blowup_blocks {E : Type*} [Field E] {ι : Type*} [Fintype ι] :
    ∀ D : ℕ, 1 ≤ D → ∀ M : ι → Matrix (Fin D) (Fin D) E, IsFull M →
      ∃ L : List (StrictlyFullBlock E ι), L ≠ [] ∧ L.length ≤ D ∧
        ∀ (n : ℕ) (X : ι → Matrix (Fin n) (Fin n) E),
          (kroneckerBlowup M X).det = 0 → ∃ b ∈ L, (kroneckerBlowup b.tuple X).det = 0 := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro hD M hfull
    by_cases hsf : IsStrictlyFull M
    · refine ⟨[⟨D, hD, M, hsf⟩], by simp, by simpa using hD, ?_⟩
      intro n X h0
      exact ⟨⟨D, hD, M, hsf⟩, by simp, h0⟩
    · have htight : ∃ U : Submodule E (Fin D → E), U ≠ ⊥ ∧ U ≠ ⊤ ∧
          Module.finrank E (imageSpan M U) = Module.finrank E U := by
        unfold IsStrictlyFull at hsf
        push Not at hsf
        obtain ⟨U, hU0, hUtop, hlt⟩ := hsf hfull
        have hge := hfull U
        exact ⟨U, hU0, hUtop, by omega⟩
      obtain ⟨U, hU0, hUtop, hUeq⟩ := htight
      obtain ⟨D₁, D₂, hsum, hD₁, hD₂, P, Q, A, C, B, hP, hQ, hblock, hAfull, hBfull⟩ :=
        block_upper_triangular_of_tight hfull U hU0 hUtop hUeq
      obtain ⟨L₁, hL₁_ne, hL₁_len, hdet₁⟩ := ih D₁ (by omega) hD₁ A hAfull
      obtain ⟨L₂, _, hL₂_len, hdet₂⟩ := ih D₂ (by omega) hD₂ B hBfull
      refine ⟨L₁ ++ L₂, by simp [hL₁_ne], by simp; omega, ?_⟩
      intro n X hdet0
      let M' : ι → Matrix (Fin D) (Fin D) E := fun i => P * M i * Q
      have hkron_PMQ : kroneckerBlowup M' X =
          Matrix.kroneckerMap (· * ·) P (1 : Matrix (Fin n) (Fin n) E) *
          kroneckerBlowup M X *
          Matrix.kroneckerMap (· * ·) Q (1 : Matrix (Fin n) (Fin n) E) := by
        unfold kroneckerBlowup M'
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      have hM'_det0 : (kroneckerBlowup M' X).det = 0 := by
        rw [hkron_PMQ, Matrix.det_mul, Matrix.det_mul, hdet0, mul_zero, zero_mul]
      let eS := blockSplitEquiv hsum
      let eB : (Fin D₁ × Fin n) ⊕ (Fin D₂ × Fin n) ≃ (Fin D × Fin n) :=
        (Equiv.sumProdDistrib (Fin D₁) (Fin D₂) (Fin n)).symm.trans (Equiv.prodCongr eS (Equiv.refl (Fin n)))
      let C_kron : Matrix (Fin D₁ × Fin n) (Fin D₂ × Fin n) E :=
        ∑ i : ι, Matrix.kroneckerMap (· * ·) (C i) (X i)
      have hreindex : (kroneckerBlowup M' X).submatrix eB eB =
          Matrix.fromBlocks (kroneckerBlowup A X) C_kron 0 (kroneckerBlowup B X) := by
        ext sr sc
        cases sr with
        | inl a =>
          cases sc with
          | inl b => simp [kroneckerBlowup, eB, eS, M', hblock, blockSplitMatrix_apply_inl_inl]
          | inr b => simp [kroneckerBlowup, C_kron, eB, eS, M', hblock, blockSplitMatrix_apply_inl_inr]
        | inr a =>
          cases sc with
          | inl b => simp [kroneckerBlowup, eB, eS, M', hblock, blockSplitMatrix_apply_inr_inl]
          | inr b => simp [kroneckerBlowup, eB, eS, M', hblock, blockSplitMatrix_apply_inr_inr]
      have hdet_prod : (kroneckerBlowup A X).det * (kroneckerBlowup B X).det = 0 := by
        rw [← Matrix.det_fromBlocks_zero₂₁ (kroneckerBlowup A X) C_kron (kroneckerBlowup B X),
            ← hreindex, Matrix.det_submatrix_equiv_self eB, hM'_det0]
      rcases mul_eq_zero.mp hdet_prod with hA0 | hB0
      · obtain ⟨b, hb, h0⟩ := hdet₁ n X hA0
        exact ⟨b, List.mem_append_left L₂ hb, h0⟩
      · obtain ⟨b, hb, h0⟩ := hdet₂ n X hB0
        exact ⟨b, List.mem_append_right L₁ hb, h0⟩

/-- Over any finite field `E` with `D + 1 < |E|`, every full `D × D` tuple admits an invertible
Kronecker blow-up over `E`. -/
lemma exists_invertible_blowup_large_field {E : Type*} [Field E] [Fintype E] {D : ℕ} (hD : 1 ≤ D)
    (hq : D + 1 < Fintype.card E) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) E} (hfull : IsFull M) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (X : ι → Matrix (Fin n) (Fin n) E), IsUnit (kroneckerBlowup M X).det := by
  classical
  obtain ⟨L, hL_ne, hL_len, hdet⟩ := exists_strictlyFull_blowup_blocks D hD M hfull
  let k := L.length
  have hk_pos : 0 < k := List.length_pos_of_ne_nil hL_ne
  let S : ℕ := ∑ j : Fin k, Fintype.card (Submodule E (Fin (L.get j).dim → E))
  have hq_ge2 : 2 ≤ Fintype.card E := by omega
  obtain ⟨n, hn1, hnS⟩ : ∃ n : ℕ, 1 ≤ n ∧ S < (Fintype.card E) ^ n := by
    refine ⟨S + 1, by omega, ?_⟩
    calc S < S + 1 := Nat.lt_succ_self S
      _ < 2 ^ (S + 1) := Nat.lt_two_pow_self
      _ ≤ (Fintype.card E) ^ (S + 1) := Nat.pow_le_pow_left hq_ge2 (S + 1)
  let Ω := ι → Matrix (Fin n) (Fin n) E
  let singM := Finset.univ.filter fun X : Ω => (kroneckerBlowup M X).det = 0
  have hsub : singM ⊆ Finset.univ.biUnion fun j : Fin k =>
      Finset.univ.filter fun X : Ω => (kroneckerBlowup (L.get j).tuple X).det = 0 := by
    intro X hX
    obtain ⟨b, hb, h0⟩ := hdet n X (Finset.mem_filter.mp hX).2
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ X, h0⟩⟩
  have hcard_union : (singM.card : ℝ) ≤
      ∑ j : Fin k, ((Finset.univ.filter fun X : Ω => (kroneckerBlowup (L.get j).tuple X).det = 0).card : ℝ) := by
    have hnat : singM.card ≤
        ∑ j : Fin k, (Finset.univ.filter fun X : Ω => (kroneckerBlowup (L.get j).tuple X).det = 0).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  set qR : ℝ := (Fintype.card E : ℝ)
  have hqR_pos : 0 < qR - 1 := by
    have : (2 : ℝ) ≤ qR := by dsimp only [qR]; exact_mod_cast hq_ge2
    linarith
  have hstrict : (qR - 1) * (singM.card : ℝ) < (qR - 1) * (Fintype.card Ω : ℝ) := by
    have hsum_lt : ∑ j : Fin k, (qR - 1) *
        ((Finset.univ.filter fun X : Ω => (kroneckerBlowup (L.get j).tuple X).det = 0).card : ℝ) <
        ∑ j : Fin k, (Fintype.card Ω : ℝ) *
          (1 + (Fintype.card (Submodule E (Fin (L.get j).dim → E)) : ℝ) / qR ^ n) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_pos⟩⟩)
        fun j _ => card_singular_blowup_strictlyFull (L.get j).dim_pos (L.get j).strictlyFull n hn1
    have hLHS_le : (qR - 1) * (singM.card : ℝ) ≤
        ∑ j : Fin k, (qR - 1) *
          ((Finset.univ.filter fun X : Ω => (kroneckerBlowup (L.get j).tuple X).det = 0).card : ℝ) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hcard_union hqR_pos.le
    have hRHS_eq : ∑ j : Fin k, (Fintype.card Ω : ℝ) *
        (1 + (Fintype.card (Submodule E (Fin (L.get j).dim → E)) : ℝ) / qR ^ n) =
        (Fintype.card Ω : ℝ) * ((k : ℝ) + (S : ℝ) / qR ^ n) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div]
      congr 3
      exact_mod_cast (rfl : ∑ j : Fin k, Fintype.card (Submodule E (Fin (L.get j).dim → E)) = S)
    have hS_lt : (S : ℝ) / qR ^ n < 1 := by
      rw [div_lt_one (pow_pos (by linarith : 0 < qR) n)]
      dsimp only [qR]; exact_mod_cast hnS
    have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hk_le_q : (k : ℝ) + 1 ≤ qR - 1 := by
      have : k + 2 ≤ Fintype.card E := by omega
      have hR : (k : ℝ) + 2 ≤ qR := by dsimp only [qR]; exact_mod_cast this
      linarith
    calc (qR - 1) * (singM.card : ℝ)
        < (Fintype.card Ω : ℝ) * ((k : ℝ) + (S : ℝ) / qR ^ n) := by linarith
      _ < (Fintype.card Ω : ℝ) * ((k : ℝ) + 1) := by nlinarith
      _ ≤ (Fintype.card Ω : ℝ) * (qR - 1) := by nlinarith
      _ = (qR - 1) * (Fintype.card Ω : ℝ) := mul_comm _ _
  have hcard_lt : singM.card < Fintype.card Ω := by
    have hlt_R : (singM.card : ℝ) < (Fintype.card Ω : ℝ) := by nlinarith
    exact_mod_cast hlt_R
  have hex : ∃ X : Ω, X ∉ singM := by
    by_contra hall
    push Not at hall
    have heq : singM = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [heq, Finset.card_univ] at hcard_lt
    exact lt_irrefl _ hcard_lt
  obtain ⟨X, hX⟩ := hex
  have hdet_ne : (kroneckerBlowup M X).det ≠ 0 := fun h0 => hX (Finset.mem_filter.mpr ⟨Finset.mem_univ X, h0⟩)
  exact ⟨n, hn1, X, isUnit_iff_ne_zero.mpr hdet_ne⟩

/-- **Elementary Finite-Field Blow-Up Existence** (zero Cohn/IQS/Derksen–Makam):
Every full tuple `M : ι → Mat_D(F)` over ANY finite field `F` (`D ≥ 1`) admits an invertible
Kronecker blow-up `∑ i, M_i ⊗ Y_i` of some size `r ≥ 1` over `F` itself. -/
theorem exists_invertible_blowup_finiteField.{u} {F : Type u} [Field F] [Fintype F]
    {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι] {M : ι → Matrix (Fin D) (Fin D) F}
    (hfull : IsFull M) :
    ∃ (r : ℕ) (_ : 1 ≤ r) (Y : ι → Matrix (Fin r) (Fin r) F), IsUnit (kroneckerBlowup M Y).det := by
  classical
  obtain ⟨E, hFieldE, hFintypeE, hAlgFE, hFinDimFE, hq⟩ := exists_large_finite_field_extension F (D + 1)
  have hfull_E : IsFull (fun i => (M i).map (algebraMap F E)) := isFull_map_of_finiteDimensional hfull
  obtain ⟨n, hn1, X, hunit⟩ := exists_invertible_blowup_large_field hD hq hfull_E
  -- Descend from `E` to `F` via the regular representation `ρ : E →+* Matrix (Fin e) (Fin e) F`!
  let e := Module.finrank F E
  have he_pos : 1 ≤ e := Module.finrank_pos
  let b : Module.Basis (Fin e) F E := Module.finBasis F E
  let ρ : E →+* Matrix (Fin e) (Fin e) F :=
    { toFun := fun x => LinearMap.toMatrix b b (Algebra.lmul F E x)
      map_one' := by
        have h1 : Algebra.lmul F E (1 : E) = LinearMap.id := by ext y; simp
        rw [h1, LinearMap.toMatrix_id]
      map_mul' := fun x y => by
        rw [map_mul, LinearMap.toMatrix_mul]
      map_zero' := by
        have h0 : Algebra.lmul F E (0 : E) = 0 := by ext y; simp
        rw [h0, map_zero]
      map_add' := fun x y => by
        rw [map_add, map_add] }
  have hρ_alg : ∀ c : F, ρ (algebraMap F E c) = c • (1 : Matrix (Fin e) (Fin e) F) := by
    intro c
    ext p q
    change LinearMap.toMatrix b b (Algebra.lmul F E (algebraMap F E c)) p q =
      (c • (1 : Matrix (Fin e) (Fin e) F)) p q
    rw [LinearMap.toMatrix_apply]
    have hmul : Algebra.lmul F E (algebraMap F E c) (b q) = c • b q := by
      change algebraMap F E c * b q = c • b q
      exact (Algebra.smul_def c (b q)).symm
    rw [hmul, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq]
  let eqNE : Fin n × Fin e ≃ Fin (n * e) := finProdFinEquiv
  let Y : ι → Matrix (Fin (n * e)) (Fin (n * e)) F := fun i r c =>
    ρ (X i (eqNE.symm r).1 (eqNE.symm c).1) (eqNE.symm r).2 (eqNE.symm c).2
  let ΨFun : Matrix (Fin D × Fin n) (Fin D × Fin n) E →
      Matrix (Fin D × Fin (n * e)) (Fin D × Fin (n * e)) F :=
    fun A pr qc => ρ (A (pr.1, (eqNE.symm pr.2).1) (qc.1, (eqNE.symm qc.2).1))
      (eqNE.symm pr.2).2 (eqNE.symm qc.2).2
  let Ψ : Matrix (Fin D × Fin n) (Fin D × Fin n) E →+*
      Matrix (Fin D × Fin (n * e)) (Fin D × Fin (n * e)) F :=
    { toFun := ΨFun
      map_one' := by
        ext ⟨p, r⟩ ⟨q, c⟩
        simp only [ΨFun, Matrix.one_apply]
        by_cases h1 : (p, (eqNE.symm r).1) = (q, (eqNE.symm c).1)
        · simp only [h1, ↓reduceIte, map_one, Matrix.one_apply]
          rcases Prod.mk.inj h1 with ⟨rfl, hr1⟩
          by_cases h2 : (eqNE.symm r).2 = (eqNE.symm c).2
          · have hrc : r = c := eqNE.symm.injective (Prod.ext hr1 h2)
            simp [hrc]
          · have hrc : r ≠ c := fun h => h2 (by rw [h])
            simp [h2, hrc]
        · simp only [h1, ↓reduceIte, map_zero, Matrix.zero_apply]
          have hne : (p, r) ≠ (q, c) := fun h => by
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact h1 rfl
          simp [hne]
      map_mul' := fun A B => by
        ext ⟨p, r⟩ ⟨q, c⟩
        change ρ ((A * B) (p, (eqNE.symm r).1) (q, (eqNE.symm c).1)) (eqNE.symm r).2 (eqNE.symm c).2 =
          (ΨFun A * ΨFun B) (p, r) (q, c)
        rw [Matrix.mul_apply, map_sum, Matrix.sum_apply, Fintype.sum_prod_type]
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← eqNE.sum_comp (fun y => ΨFun A (p, r) (d, y) * ΨFun B (d, y) (q, c)),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [ΨFun]
      map_zero' := by
        ext ⟨p, r⟩ ⟨q, c⟩; change ρ 0 _ _ = 0; rw [map_zero]; rfl
      map_add' := fun A B => by
        ext ⟨p, r⟩ ⟨q, c⟩
        change ρ ((A + B) (p, (eqNE.symm r).1) (q, (eqNE.symm c).1)) (eqNE.symm r).2 (eqNE.symm c).2 =
          ΨFun A (p, r) (q, c) + ΨFun B (p, r) (q, c)
        rw [Matrix.add_apply, map_add, Matrix.add_apply] }
  have hΨ_eq : Ψ (kroneckerBlowup (fun i => (M i).map (algebraMap F E)) X) = kroneckerBlowup M Y := by
    ext ⟨p, r⟩ ⟨q, c⟩
    change ρ ((∑ i : ι, Matrix.kroneckerMap (· * ·) ((M i).map (algebraMap F E)) (X i))
        (p, (eqNE.symm r).1) (q, (eqNE.symm c).1)) (eqNE.symm r).2 (eqNE.symm c).2 =
      (∑ i : ι, Matrix.kroneckerMap (· * ·) (M i) (Y i)) (p, r) (q, c)
    rw [Matrix.sum_apply, map_sum, Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, Matrix.map_apply, map_mul,
      hρ_alg (M i p q), Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  set B_E := kroneckerBlowup (fun i => (M i).map (algebraMap F E)) X
  have hmul : Ψ B_E * Ψ B_E⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv B_E hunit, map_one]
  have hdet_unit : IsUnit (kroneckerBlowup M Y).det := by
    rw [← hΨ_eq]
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact isUnit_iff_exists_inv.mpr ⟨_, hd⟩
  exact ⟨n * e, Nat.mul_pos hn1 he_pos, Y, hdet_unit⟩

end FiniteFieldBlowup

/-! ## Section 3: The Finite-Place Local Normal-Form Theorem -/

section LocalNormalForm

variable {K : Type} [Field K] [NumberField K]

/-- The local valuation subring `𝒪_w = { x : K | w x ≤ 1 }` at a finite place `w`. -/
def valSubring (w : FinitePlace K) : Subring K where
  carrier := { x : K | w x ≤ 1 }
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    rw [map_mul]
    calc w a * w b ≤ 1 * 1 := mul_le_mul ha hb (w.val.nonneg b) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by change w 1 ≤ 1; rw [map_one]
  add_mem' {a b} ha hb := (FinitePlace.add_le w a b).trans (max_le ha hb)
  zero_mem' := by change w 0 ≤ 1; rw [map_zero]; exact zero_le_one
  neg_mem' {a} ha := by
    change w.val (-a) ≤ 1
    rwa [map_neg_eq_map]

/-- The maximal ideal `𝔪_w = { x : 𝒪_w | w x < 1 }`. -/
def valMaxIdeal (w : FinitePlace K) : Ideal (valSubring w) where
  carrier := { x : valSubring w | w x.1 < 1 }
  add_mem' {a b} ha hb := (FinitePlace.add_le w a.1 b.1).trans_lt (max_lt ha hb)
  zero_mem' := by change w 0 < 1; rw [map_zero]; exact zero_lt_one
  smul_mem' c {x} hx := by
    change w (c.1 * x.1) < 1
    rw [map_mul]
    have hc : w c.1 ≤ 1 := c.2
    have hxn : 0 ≤ w x.1 := w.val.nonneg x.1
    by_cases hx0 : w x.1 = 0
    · rw [hx0, mul_zero]; exact zero_lt_one
    · have hxpos : 0 < w x.1 := lt_of_le_of_ne hxn (Ne.symm hx0)
      calc w c.1 * w x.1 ≤ 1 * w x.1 := mul_le_mul_of_nonneg_right hc hxpos.le
        _ = w x.1 := one_mul _
        _ < 1 := hx

instance valMaxIdeal_isMaximal (w : FinitePlace K) : (valMaxIdeal w).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => ?_, fun J x hJ hx_not hxJ => ?_⟩
  · change w (1 : K) < 1 at h1; rw [map_one] at h1; exact lt_irrefl 1 h1
  · have hge : 1 ≤ w x.1 := not_lt.mp hx_not
    have heq : w x.1 = 1 := le_antisymm x.2 hge
    have hx_ne : x.1 ≠ 0 := fun h0 => by rw [h0, map_zero] at heq; norm_num at heq
    have hinv_mem : x.1⁻¹ ∈ valSubring w := by
      change w x.1⁻¹ ≤ 1; rw [map_inv₀, heq, inv_one]
    let y : valSubring w := ⟨x.1⁻¹, hinv_mem⟩
    have hmul : y * x = 1 := Subtype.ext (inv_mul_cancel₀ hx_ne)
    rw [← hmul]
    exact J.mul_mem_left y hxJ

/-- Residue field `κ_w = 𝒪_w ⧸ 𝔪_w` at a finite place `w`. -/
abbrev ResField (w : FinitePlace K) := valSubring w ⧸ valMaxIdeal w

noncomputable instance (w : FinitePlace K) : Field (ResField w) :=
  Ideal.Quotient.field (valMaxIdeal w)

/-- The canonical reduction homomorphism `𝒪_w →+* κ_w`. -/
def resMk (w : FinitePlace K) : valSubring w →+* ResField w :=
  Ideal.Quotient.mk (valMaxIdeal w)

lemma resMk_eq_zero_iff (w : FinitePlace K) (x : valSubring w) :
    resMk w x = 0 ↔ w x.1 < 1 := by
  rw [resMk, Ideal.Quotient.eq_zero_iff_mem]; rfl

lemma resMk_ne_zero_iff (w : FinitePlace K) (x : valSubring w) :
    resMk w x ≠ 0 ↔ w x.1 = 1 := by
  rw [ne_eq, resMk_eq_zero_iff]
  constructor
  · intro h; exact le_antisymm x.2 (not_lt.mp h)
  · intro h; rw [h]; exact lt_irrefl 1

/-- Exact correspondence between `w x` and `w.maximalIdeal.valuation K x`. -/
lemma finitePlace_apply_eq_toNNReal (w : FinitePlace K) (x : K) :
    w x = (WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)
      (w.maximalIdeal.valuation K x) : ℝ) := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding']

lemma finitePlace_le_one_iff_valuation (w : FinitePlace K) (x : K) :
    w x ≤ 1 ↔ w.maximalIdeal.valuation K x ≤ 1 := by
  rw [finitePlace_apply_eq_toNNReal]
  have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal
  simpa using (WithZeroMulInt.toNNReal_le_one_iff h1 (m := w.maximalIdeal.valuation K x))

lemma finitePlace_lt_one_iff_valuation (w : FinitePlace K) (x : K) :
    w x < 1 ↔ w.maximalIdeal.valuation K x < 1 := by
  rw [finitePlace_apply_eq_toNNReal]
  have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal
  simpa using (WithZeroMulInt.toNNReal_lt_one_iff h1 (m := w.maximalIdeal.valuation K x))

/-- The residue field `ResField w` is finite (since `𝓞 K → ResField w` is surjective with kernel `w.maximalIdeal.asIdeal`). -/
instance resField_finite (w : FinitePlace K) : Finite (ResField w) := by
  let ιInt : 𝓞 K →+* valSubring w :=
    { toFun := fun a => ⟨algebraMap (𝓞 K) K a, by
        change w (algebraMap (𝓞 K) K a) ≤ 1
        rw [← FinitePlace.norm_embedding_eq]
        exact FinitePlace.norm_le_one K w.maximalIdeal a⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  let φ : 𝓞 K →+* ResField w := (resMk w).comp ιInt
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hval : w.maximalIdeal.valuation K x.1 ≤ 1 := (finitePlace_le_one_iff_valuation w x.1).mp x.2
    obtain ⟨a, ha⟩ := w.maximalIdeal.exists_valuation_sub_lt_of_integer hval 1
    refine ⟨a, ?_⟩
    rw [← sub_eq_zero]
    change resMk w (ιInt a) - resMk w x = 0
    rw [← map_sub, resMk_eq_zero_iff, finitePlace_lt_one_iff_valuation]
    simpa [ιInt] using ha
  have hker : w.maximalIdeal.asIdeal ≤ RingHom.ker φ := by
    intro a ha
    rw [RingHom.mem_ker]
    change resMk w (ιInt a) = 0
    rw [resMk_eq_zero_iff, ← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_lt_one_iff_mem K w.maximalIdeal a).mpr ha
  let ψ : (𝓞 K ⧸ w.maximalIdeal.asIdeal) →+* ResField w := Ideal.Quotient.lift _ φ hker
  have hψ_surj : Function.Surjective ψ := fun y => by
    obtain ⟨a, rfl⟩ := hsurj y
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  have hfinQ : Finite (𝓞 K ⧸ w.maximalIdeal.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient w.maximalIdeal.ne_bot
  exact Finite.of_surjective ψ hψ_surj

/-- Existence of a local uniformizer `π ∈ K` with `w π = (absNorm w.maximalIdeal)⁻¹ ≤ 1/2`
and `w x < 1 → w x ≤ w π`. -/
lemma exists_uniformizer (w : FinitePlace K) :
    ∃ π : K, π ≠ 0 ∧ w π = ((w.maximalIdeal.asIdeal.absNorm : ℝ))⁻¹ ∧
      w π ≤ (1 / 2 : ℝ) ∧ ∀ x : K, w x < 1 → w x ≤ w π := by
  obtain ⟨π, hπ⟩ := w.maximalIdeal.valuation_exists_uniformizer K
  have hπ_ne : π ≠ 0 := by
    intro h0; rw [h0, map_zero] at hπ; exact WithZero.zero_ne_coe hπ
  have hnorm_ge2 : (2 : ℝ) ≤ (w.maximalIdeal.asIdeal.absNorm : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hval_π : w π = ((w.maximalIdeal.asIdeal.absNorm : ℝ))⁻¹ := by
    rw [finitePlace_apply_eq_toNNReal, hπ, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
    simp
  have hle_half : w π ≤ (1 / 2 : ℝ) := by
    rw [hval_π, one_div]
    exact inv_anti₀ two_pos hnorm_ge2
  refine ⟨π, hπ_ne, hval_π, hle_half, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; rw [map_zero]; exact w.val.nonneg π
  · have hlt : w.maximalIdeal.valuation K x < 1 := (finitePlace_lt_one_iff_valuation w x).mp hx
    have hne : w.maximalIdeal.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx0
    have hle_v : w.maximalIdeal.valuation K x ≤ WithZero.exp (-1 : ℤ) := by
      have hlog : WithZero.log (w.maximalIdeal.valuation K x) < 0 := by
        simpa [WithZero.log_one] using (WithZero.log_lt_log hne one_ne_zero).mpr hlt
      have hlog_le : WithZero.log (w.maximalIdeal.valuation K x) ≤ (-1 : ℤ) := by omega
      calc w.maximalIdeal.valuation K x
          = WithZero.exp (WithZero.log (w.maximalIdeal.valuation K x)) := (WithZero.exp_log hne).symm
        _ ≤ WithZero.exp (-1 : ℤ) := WithZero.exp_le_exp.mpr hlog_le
    rw [finitePlace_apply_eq_toNNReal, finitePlace_apply_eq_toNNReal, hπ]
    exact_mod_cast (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)).monotone hle_v

/-- Entrywise determinant bound over any non-archimedean absolute value on any finite index type `α`. -/
lemma det_le_pow_of_entries_le_fintype {L : Type*} [Field L] {α : Type*} [Fintype α] [DecidableEq α]
    {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v) {A : Matrix α α L}
    {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, v (A i j) ≤ C) :
    v A.det ≤ C ^ Fintype.card α := by
  rw [Matrix.det_apply]
  have hne : (Finset.univ : Finset (Equiv.Perm α)).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨σ, _, hσ⟩ := hv.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm α => Equiv.Perm.sign σ • ∏ i : α, A (σ i) i) hne
  refine hσ.trans ?_
  have hsign : v (Equiv.Perm.sign σ • ∏ i : α, A (σ i) i) = v (∏ i : α, A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  rw [hsign, map_prod]
  have hprod : ∀ s : Finset α, (∏ i ∈ s, v (A (σ i) i)) ≤ C ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hA (σ a) a) ih (Finset.prod_nonneg fun i _ => v.nonneg _) hC
  simpa [Finset.card_univ] using hprod Finset.univ

/-- Helper: reduction of a `w`-integral matrix tuple `N` modulo `𝔪_w`. -/
def reduceTuple (w : FinitePlace K) {D : ℕ} {ι : Type*}
    (N : ι → Matrix (Fin D) (Fin D) K) (hint : ∀ i p q, w (N i p q) ≤ 1) :
    ι → Matrix (Fin D) (Fin D) (ResField w) :=
  fun i p q => resMk w ⟨N i p q, hint i p q⟩

/-- **Core Local-Capacity Certification Lemma**:
If `N` is `w`-integral (`∀ i p q, w (N i p q) ≤ 1`) and its residue reduction over `ResField w`
is full (`D ≥ 1`), then **`qFin w N = 1`** (certified over *every* `e : NonArchExt K w` via an
elementary finite-field blow-up!). -/
theorem qFin_eq_one_of_full_reduction {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    (w : FinitePlace K) {N : ι → Matrix (Fin D) (Fin D) K}
    (hint : ∀ i p q, w (N i p q) ≤ 1)
    (hred : IsFull (reduceTuple w N hint)) :
    qFin w N = 1 := by
  classical
  let _ : Fintype (ResField w) := Fintype.ofFinite (ResField w)
  have hle1 : qFin w N ≤ 1 := by
    have h1 := qFin_le w N (NonArchExt.trivial K w) (H := 1) (G := 1)
      (by rw [Matrix.det_one]; exact isUnit_one) (by rw [Matrix.det_one]; exact isUnit_one)
    have hobj : finObj w N (NonArchExt.trivial K w) 1 1 ≤ 1 := by
      unfold finObj
      rw [Matrix.det_one, mul_one, map_one, Real.one_rpow, mul_one, tupleMaxEntry_le_iff _ _ zero_le_one]
      intro i p q
      have hM : ((1 : Matrix (Fin D) (Fin D) K) * (N i).map (RingHom.id K) * 1) = N i := by ext r c; simp
      change w (((1 : Matrix (Fin D) (Fin D) K) * (N i).map (RingHom.id K) * (1 : Matrix (Fin D) (Fin D) K)) p q) ≤ 1
      rw [hM]; exact hint i p q
    exact h1.trans hobj
  obtain ⟨r, hr1, Y, hYunit⟩ := exists_invertible_blowup_finiteField hD hred
  have hlift : ∀ (i : ι) (a b : Fin r), ∃ x : valSubring w, resMk w x = Y i a b := fun i a b =>
    Ideal.Quotient.mk_surjective (Y i a b)
  let X_sub : ι → Matrix (Fin r) (Fin r) (valSubring w) := fun i a b => Classical.choose (hlift i a b)
  let N_sub : ι → Matrix (Fin D) (Fin D) (valSubring w) := fun i p q => ⟨N i p q, hint i p q⟩
  let X : ι → Matrix (Fin r) (Fin r) K := fun i a b => (X_sub i a b).1
  have hX_int : ∀ i a b, w (X i a b) ≤ 1 := fun i a b => (X_sub i a b).2
  have hB_det_norm : w (kroneckerBlowup N X).det = 1 := by
    let B_sub : Matrix (Fin D × Fin r) (Fin D × Fin r) (valSubring w) := kroneckerBlowup N_sub X_sub
    have hB_val : (kroneckerBlowup N X) = B_sub.map (valSubring w).subtype := by
      ext ⟨p, a⟩ ⟨q, b⟩
      simp only [kroneckerBlowup, B_sub, Matrix.sum_apply, Matrix.map_apply, map_sum, N_sub, X]
      rfl
    have hB_red : B_sub.map (resMk w) = kroneckerBlowup (reduceTuple w N hint) Y := by
      ext ⟨p, a⟩ ⟨q, b⟩
      simp only [B_sub, kroneckerBlowup, Matrix.map_apply, Matrix.sum_apply,
        Matrix.kroneckerMap_apply, map_sum, reduceTuple]
      refine Finset.sum_congr rfl fun i _ => ?_
      change resMk w (N_sub i p q * X_sub i a b) = resMk w (N_sub i p q) * Y i a b
      rw [map_mul]
      congr 1
      exact Classical.choose_spec (hlift i a b)
    have hdet_red : resMk w B_sub.det = (kroneckerBlowup (reduceTuple w N hint) Y).det := by
      rw [← hB_red]
      exact RingHom.map_det (resMk w) B_sub
    have hdet_ne : resMk w B_sub.det ≠ 0 := by rw [hdet_red]; exact hYunit.ne_zero
    have hdet_one : w B_sub.det.1 = 1 := (resMk_ne_zero_iff w B_sub.det).mp hdet_ne
    have hdet_coe : (kroneckerBlowup N X).det = B_sub.det.1 := by
      rw [hB_val]
      exact (RingHom.map_det (valSubring w).subtype B_sub).symm
    rwa [hdet_coe]
  apply le_antisymm hle1
  refine (le_qFin_iff w N 1).mpr fun e H G hH hG => ?_
  set C := tupleMaxEntry e.absVal (fun i => H * (N i).map e.emb * G)
  have hC_nn : 0 ≤ C := tupleMaxEntry_nonneg _ _
  let B_e : Matrix (Fin D × Fin r) (Fin D × Fin r) e.L :=
    Matrix.kroneckerMap (· * ·) H (1 : Matrix (Fin r) (Fin r) e.L) *
    (kroneckerBlowup N X).map e.emb *
    Matrix.kroneckerMap (· * ·) G (1 : Matrix (Fin r) (Fin r) e.L)
  have hBe_eq : B_e = kroneckerBlowup (fun i => H * (N i).map e.emb * G) (fun i => (X i).map e.emb) := by
    unfold B_e kroneckerBlowup
    have hmap : (∑ i : ι, Matrix.kroneckerMap (· * ·) (N i) (X i)).map e.emb =
        ∑ i : ι, Matrix.kroneckerMap (· * ·) ((N i).map e.emb) ((X i).map e.emb) := by
      ext ⟨p, a⟩ ⟨q, b⟩; simp [Matrix.sum_apply, map_sum, map_mul]
    rw [hmap, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hBe_ent : ∀ pa qb, e.absVal (B_e pa qb) ≤ C := by
    rintro ⟨p, a⟩ ⟨q, b⟩
    rw [hBe_eq]
    simp only [kroneckerBlowup, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    by_cases hne : (Finset.univ : Finset ι).Nonempty
    · obtain ⟨i, _, hi⟩ := (show IsNonarchimedean e.absVal from e.nonarch).finset_image_add_of_nonempty
        (fun i : ι => (H * (N i).map e.emb * G) p q * ((X i).map e.emb) a b) hne
      refine hi.trans ?_
      rw [map_mul, Matrix.map_apply, e.extends_v]
      calc e.absVal ((H * (N i).map e.emb * G) p q) * w (X i a b)
          ≤ C * 1 := mul_le_mul (entry_le_tupleMaxEntry e.absVal _ i p q) (hX_int i a b) (w.val.nonneg _) hC_nn
        _ = C := mul_one C
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, map_zero]; exact hC_nn
  have hdet_ub : e.absVal B_e.det ≤ C ^ (D * r) := by
    have h := det_le_pow_of_entries_le_fintype (v := e.absVal) e.nonarch hC_nn hBe_ent
    simpa [Fintype.card_prod, Fintype.card_fin] using h
  have hdet_Be : e.absVal B_e.det = (e.absVal (H.det * G.det)) ^ r := by
    unfold B_e
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_kronecker, Matrix.det_kronecker,
      Matrix.det_one, one_pow, mul_one, mul_one, Fintype.card_fin]
    have hmapdet : ((kroneckerBlowup N X).map e.emb).det = e.emb (kroneckerBlowup N X).det :=
      (RingHom.map_det e.emb (kroneckerBlowup N X)).symm
    rw [hmapdet, map_mul, map_mul, map_pow, map_pow, e.extends_v, hB_det_norm, mul_one,
      map_mul, mul_pow]
  rw [hdet_Be, pow_mul] at hdet_ub
  have hHG_pos : 0 < e.absVal (H.det * G.det) := e.absVal.pos (mul_ne_zero hH.ne_zero hG.ne_zero)
  have hle_D : e.absVal (H.det * G.det) ≤ C ^ D := by
    by_contra hgt; push Not at hgt
    have hpow := pow_lt_pow_left₀ hgt (pow_nonneg hC_nn D) (by omega : r ≠ 0)
    linarith
  have hC_pos : 0 < C := by
    by_contra hle0; push Not at hle0
    have hC0 : C = 0 := le_antisymm hle0 hC_nn
    rw [hC0, zero_pow (by omega : D ≠ 0)] at hle_D
    linarith
  have hrpow := Real.rpow_le_rpow hHG_pos.le hle_D (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (D : ℝ))
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Real.rpow_natCast C D, ← Real.rpow_mul hC_pos.le,
    mul_div_cancel₀ (1 : ℝ) hD_pos.ne', Real.rpow_one] at hrpow
  unfold finObj
  change 1 ≤ C * (e.absVal (H.det * G.det)) ^ (-(1 : ℝ) / (D : ℝ))
  rw [neg_div, Real.rpow_neg hHG_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hHG_pos _)]
  exact hrpow

/-- **Local Normal-Form Theorem**:
For every number field `K`, finite place `w`, and full tuple `M : ι → Mat_D(K)` (`D ≥ 1`),
there exist `P, Q ∈ GL_D(K)` such that `N = P M Q` is `w`-integral (`∀ i p q, w (N i p q) ≤ 1`),
has full residue reduction over `ResField w`, and satisfies **`qFin w N = 1`**. -/
theorem exists_local_normal_form {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    (w : FinitePlace K) {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M) :
    ∃ (P Q : Matrix (Fin D) (Fin D) K), IsUnit P.det ∧ IsUnit Q.det ∧
      (∀ i p q, w ((P * M i * Q) p q) ≤ 1) ∧
      qFin w (fun i => P * M i * Q) = 1 := by
  classical
  obtain ⟨π, hπ_ne, hπ_val, hπ_half, hπ_step⟩ := exists_uniformizer w
  have hπ_pos : 0 < w π := FinitePlace.pos_iff.mpr hπ_ne
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, tupleMaxEntry w.val M * (w π) ^ k₀ ≤ 1 := by
    by_cases hle : tupleMaxEntry w.val M ≤ 1
    · exact ⟨0, by simpa using hle⟩
    · push Not at hle
      have hinv : 1 < (w π)⁻¹ := (one_lt_inv₀ hπ_pos).mpr (by linarith)
      obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (tupleMaxEntry w.val M) hinv
      refine ⟨k₀, ?_⟩
      rw [inv_pow] at hk₀
      have hpos := pow_pos hπ_pos k₀
      have hmul := mul_le_mul_of_nonneg_right hk₀.le hpos.le
      rwa [inv_mul_cancel₀ hpos.ne'] at hmul
  let P₀ : Matrix (Fin D) (Fin D) K := (π ^ k₀) • (1 : Matrix (Fin D) (Fin D) K)
  have hP₀_unit : IsUnit P₀.det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero D (pow_ne_zero k₀ hπ_ne))
  let N₀ : ι → Matrix (Fin D) (Fin D) K := fun i => P₀ * M i * 1
  have hN₀_int : ∀ i p q, w (N₀ i p q) ≤ 1 := by
    intro i p q
    have hent : N₀ i p q = π ^ k₀ * M i p q := by simp [N₀, P₀]
    rw [hent, map_mul, map_pow, mul_comm]
    exact (mul_le_mul_of_nonneg_right (entry_le_tupleMaxEntry w.val M i p q) (pow_nonneg hπ_pos.le _)).trans hk₀
  have hN₀_full : IsFull N₀ := isFull_mul_mul hP₀_unit (by rw [Matrix.det_one]; exact isUnit_one) hfull
  have hstep : ∀ (N : ι → Matrix (Fin D) (Fin D) K) (hint : ∀ i p q, w (N i p q) ≤ 1),
      IsFull N → ¬ IsFull (reduceTuple w N hint) →
      ∃ P' Q' : Matrix (Fin D) (Fin D) K, IsUnit P'.det ∧ IsUnit Q'.det ∧
        (∀ i p q, w ((P' * N i * Q') p q) ≤ 1) ∧
        qFin w N * (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) ≤ qFin w (fun i => P' * N i * Q') := by
    intro N hint hNfull hnotfull
    unfold IsFull at hnotfull
    push Not at hnotfull
    obtain ⟨Ubar, hlt⟩ := hnotfull
    set b := Module.finrank (ResField w) Ubar
    set a := Module.finrank (ResField w) (imageSpan (reduceTuple w N hint) Ubar)
    have hab : a < b := hlt
    have hbD : b ≤ D := by simpa using Submodule.finrank_le Ubar
    have haD : a ≤ D := by omega
    have ha_sum : a + (D - a) = D := Nat.add_sub_of_le haD
    have hb_sum : b + (D - b) = D := Nat.add_sub_of_le hbD
    obtain ⟨Vbar, hVbar_unit, hVbar_mem⟩ := exists_basis_matrix_adapted hb_sum Ubar rfl
    obtain ⟨Ubar0, hUbar0_unit, hUbar0_mem⟩ := exists_basis_matrix_adapted ha_sum (imageSpan (reduceTuple w N hint) Ubar) rfl
    let Ubar_mat := Ubar0⁻¹
    have hUbar_unit : IsUnit Ubar_mat.det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hUbar0_unit.ne_zero)
    let U_sub : Matrix (Fin D) (Fin D) (valSubring w) := fun r c => Classical.choose (Ideal.Quotient.mk_surjective (Ubar_mat r c))
    let V_sub : Matrix (Fin D) (Fin D) (valSubring w) := fun r c => Classical.choose (Ideal.Quotient.mk_surjective (Vbar r c))
    let U_mat : Matrix (Fin D) (Fin D) K := U_sub.map (valSubring w).subtype
    let V_mat : Matrix (Fin D) (Fin D) K := V_sub.map (valSubring w).subtype
    have hU_red : U_sub.map (resMk w) = Ubar_mat := by
      ext r c; exact Classical.choose_spec (Ideal.Quotient.mk_surjective (Ubar_mat r c))
    have hV_red : V_sub.map (resMk w) = Vbar := by
      ext r c; exact Classical.choose_spec (Ideal.Quotient.mk_surjective (Vbar r c))
    have hU_det1 : w U_mat.det = 1 := by
      have h1 : resMk w U_sub.det = Ubar_mat.det := by rw [← hU_red]; exact RingHom.map_det (resMk w) U_sub
      have h2 : w U_sub.det.1 = 1 := (resMk_ne_zero_iff w U_sub.det).mp (by rw [h1]; exact hUbar_unit.ne_zero)
      have h3 : U_mat.det = U_sub.det.1 := (RingHom.map_det (valSubring w).subtype U_sub).symm
      rwa [h3]
    have hV_det1 : w V_mat.det = 1 := by
      have h1 : resMk w V_sub.det = Vbar.det := by rw [← hV_red]; exact RingHom.map_det (resMk w) V_sub
      have h2 : w V_sub.det.1 = 1 := (resMk_ne_zero_iff w V_sub.det).mp (by rw [h1]; exact hVbar_unit.ne_zero)
      have h3 : V_mat.det = V_sub.det.1 := (RingHom.map_det (valSubring w).subtype V_sub).symm
      rwa [h3]
    have hU_unit : IsUnit U_mat.det := isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, map_zero] at hU_det1; norm_num at hU_det1)
    have hV_unit : IsUnit V_mat.det := isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, map_zero] at hV_det1; norm_num at hV_det1)
    let N_sub : ι → Matrix (Fin D) (Fin D) (valSubring w) := fun i r c => ⟨N i r c, hint i r c⟩
    let N₁_sub : ι → Matrix (Fin D) (Fin D) (valSubring w) := fun i => U_sub * N_sub i * V_sub
    have hN₁_coe : ∀ i, U_mat * N i * V_mat = (N₁_sub i).map (valSubring w).subtype := fun i => by
      simp only [N₁_sub, U_mat, V_mat, Matrix.map_mul]; congr 1
    have hN₁_int : ∀ i r c, w ((U_mat * N i * V_mat) r c) ≤ 1 := fun i r c => by
      rw [hN₁_coe i]; exact (N₁_sub i r c).2
    have hN₁_small : ∀ i (r c : Fin D), a ≤ r.1 → c.1 < b → w ((U_mat * N i * V_mat) r c) ≤ w π := by
      intro i r c hr hc
      apply hπ_step
      rw [hN₁_coe i]
      change w (N₁_sub i r c).1 < 1
      rw [← resMk_eq_zero_iff]
      have hred_eq : resMk w (N₁_sub i r c) = (Ubar_mat * reduceTuple w N hint i * Vbar) r c := by
        have h : (U_sub * N_sub i * V_sub).map (resMk w) = Ubar_mat * reduceTuple w N hint i * Vbar := by
          rw [Matrix.map_mul, Matrix.map_mul, hU_red, hV_red]; rfl
        exact congrFun (congrFun h r) c
      rw [hred_eq]
      have hcol_in_U : (Vbar *ᵥ Pi.single c 1) ∈ Ubar := by
        rw [hVbar_mem]
        intro b₂
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Vbar hVbar_unit, Matrix.one_mulVec]
        refine Pi.single_eq_of_ne (fun h => ?_) 1
        have hval := congrArg Fin.val h
        simp only [blockSplitEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd] at hval
        omega
      have him_in : (reduceTuple w N hint i *ᵥ (Vbar *ᵥ Pi.single c 1)) ∈ imageSpan (reduceTuple w N hint) Ubar :=
        le_iSup (fun j => Ubar.map (Matrix.toLin' (reduceTuple w N hint j))) i ⟨_, hcol_in_U, rfl⟩
      let r₂ : Fin (D - a) := ⟨r.1 - a, by omega⟩
      have hr_eq : blockSplitEquiv ha_sum (Sum.inr r₂) = r := by
        ext; simp [blockSplitEquiv, r₂]; omega
      have hzero := (hUbar0_mem _).mp him_in r₂
      rw [hr_eq] at hzero
      have hmat : (Ubar_mat * reduceTuple w N hint i * Vbar) r c =
          (Ubar0⁻¹ *ᵥ (reduceTuple w N hint i *ᵥ (Vbar *ᵥ Pi.single c 1))) r := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp [Ubar_mat, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hmat, hzero]
    let H_sc : Matrix (Fin D) (Fin D) K := Matrix.diagonal fun r : Fin D => if r.1 < a then 1 else π⁻¹
    let G_sc : Matrix (Fin D) (Fin D) K := Matrix.diagonal fun c : Fin D => if c.1 < b then 1 else π
    have hH_unit : IsUnit H_sc.det := by
      rw [Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r _ => by split_ifs; exact one_ne_zero; exact inv_ne_zero hπ_ne)
    have hG_unit : IsUnit G_sc.det := by
      rw [Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun c _ => by split_ifs; exact one_ne_zero; exact hπ_ne)
    let P' := H_sc * U_mat
    let Q' := V_mat * G_sc
    have hP'_unit : IsUnit P'.det := by rw [Matrix.det_mul]; exact hH_unit.mul hU_unit
    have hQ'_unit : IsUnit Q'.det := by rw [Matrix.det_mul]; exact hV_unit.mul hG_unit
    refine ⟨P', Q', hP'_unit, hQ'_unit, ?_, ?_⟩
    · intro i r c
      have heq : (P' * N i * Q') r c =
          (if r.1 < a then 1 else π⁻¹) * (U_mat * N i * V_mat) r c * (if c.1 < b then 1 else π) := by
        have h1 : P' * N i * Q' = H_sc * (U_mat * N i * V_mat) * G_sc := by simp [P', Q', Matrix.mul_assoc]
        rw [h1]; simp [H_sc, G_sc, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [heq]
      by_cases hr : r.1 < a <;> by_cases hc : c.1 < b
      · simp only [hr, hc, ↓reduceIte, one_mul, mul_one]; exact hN₁_int i r c
      · simp only [hr, hc, ↓reduceIte, one_mul, map_mul]
        calc w ((U_mat * N i * V_mat) r c) * w π ≤ 1 * 1 := mul_le_mul (hN₁_int i r c) (by linarith) hπ_pos.le zero_le_one
          _ = 1 := one_mul 1
      · simp only [hr, hc, ↓reduceIte, mul_one, map_mul, map_inv₀]
        have hsm := hN₁_small i r c (not_lt.mp hr) hc
        calc (w π)⁻¹ * w ((U_mat * N i * V_mat) r c) ≤ (w π)⁻¹ * w π :=
              mul_le_mul_of_nonneg_left hsm (inv_nonneg.mpr hπ_pos.le)
          _ = 1 := inv_mul_cancel₀ hπ_pos.ne'
      · simp only [hr, hc, ↓reduceIte, map_mul, map_inv₀]
        rw [mul_assoc, mul_comm (w _), ← mul_assoc, inv_mul_cancel₀ hπ_pos.ne', one_mul]
        exact hN₁_int i r c
    · rw [qFin_mul_mul w N hP'_unit hQ'_unit]
      have hdet_w : 2 ≤ w (P'.det * Q'.det) := by
        have hH_det : w H_sc.det = (w π)⁻¹ ^ (D - a) := by
          rw [Matrix.det_diagonal, map_prod]
          have hcard : (Finset.univ.filter fun r : Fin D => ¬ r.1 < a).card = D - a := by
            have hbi : (Finset.univ.filter fun r : Fin D => ¬ r.1 < a) =
                Finset.image (fun j : Fin (D - a) => (⟨a + j.1, by omega⟩ : Fin D)) Finset.univ := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hr; exact ⟨⟨r.1 - a, by omega⟩, by ext; dsimp; omega⟩
              · rintro ⟨j, rfl⟩; dsimp; omega
            rw [hbi, Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by
              have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_univ, Fintype.card_fin]
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin D => r.1 < a)]
          have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin D => r.1 < a), w (if r.1 < a then (1 : K) else π⁻¹) = 1 :=
            Finset.prod_eq_one fun r hr => by simp [(Finset.mem_filter.mp hr).2]
          have h2 : ∏ r ∈ Finset.univ.filter (fun r : Fin D => ¬ r.1 < a), w (if r.1 < a then (1 : K) else π⁻¹) =
              (w π)⁻¹ ^ (D - a) := by
            trans ∏ _ ∈ Finset.univ.filter (fun r : Fin D => ¬ r.1 < a), (w π)⁻¹
            · exact Finset.prod_congr rfl fun r hr => by simp [(Finset.mem_filter.mp hr).2]
            · rw [Finset.prod_const, hcard]
          rw [h1, one_mul, h2]
        have hG_det : w G_sc.det = (w π) ^ (D - b) := by
          rw [Matrix.det_diagonal, map_prod]
          have hcard : (Finset.univ.filter fun c : Fin D => ¬ c.1 < b).card = D - b := by
            have hbi : (Finset.univ.filter fun c : Fin D => ¬ c.1 < b) =
                Finset.image (fun j : Fin (D - b) => (⟨b + j.1, by omega⟩ : Fin D)) Finset.univ := by
              ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hc; exact ⟨⟨c.1 - b, by omega⟩, by ext; dsimp; omega⟩
              · rintro ⟨j, rfl⟩; dsimp; omega
            rw [hbi, Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by
              have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_univ, Fintype.card_fin]
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c : Fin D => c.1 < b)]
          have h1 : ∏ c ∈ Finset.univ.filter (fun c : Fin D => c.1 < b), w (if c.1 < b then (1 : K) else π) = 1 :=
            Finset.prod_eq_one fun c hc => by simp [(Finset.mem_filter.mp hc).2]
          have h2 : ∏ c ∈ Finset.univ.filter (fun c : Fin D => ¬ c.1 < b), w (if c.1 < b then (1 : K) else π) =
              (w π) ^ (D - b) := by
            trans ∏ _ ∈ Finset.univ.filter (fun c : Fin D => ¬ c.1 < b), w π
            · exact Finset.prod_congr rfl fun c hc => by simp [(Finset.mem_filter.mp hc).2]
            · rw [Finset.prod_const, hcard]
          rw [h1, one_mul, h2]
        have hPQ_det : w (P'.det * Q'.det) = (w π)⁻¹ ^ (b - a) := by
          simp only [P', Q', Matrix.det_mul, map_mul, hH_det, hG_det, hU_det1, hV_det1, mul_one, one_mul]
          have hsplit : D - a = (b - a) + (D - b) := by omega
          rw [hsplit, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hπ_pos.ne', one_pow, mul_one]
        rw [hPQ_det]
        have h2le : (2 : ℝ) ≤ (w π)⁻¹ := by
          rw [le_inv_comm₀ two_pos hπ_pos]; linarith
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (w π)⁻¹ ^ 1 := pow_le_pow_left₀ zero_le_two h2le 1
          _ ≤ (w π)⁻¹ ^ (b - a) := pow_le_pow_right₀ (by linarith) (by omega)
      refine mul_le_mul_of_nonneg_left ?_ (qFin_pos hD hNfull w).le
      exact Real.rpow_le_rpow zero_le_two hdet_w (by positivity)
  have hloop : ∀ k : ℕ, ∀ (N : ι → Matrix (Fin D) (Fin D) K), IsFull N →
      (∀ i p q, w (N i p q) ≤ 1) → 1 < qFin w N * ((2 : ℝ) ^ ((1 : ℝ) / (D : ℝ))) ^ k →
      ∃ P Q : Matrix (Fin D) (Fin D) K, IsUnit P.det ∧ IsUnit Q.det ∧
        (∀ i p q, w ((P * N i * Q) p q) ≤ 1) ∧ qFin w (fun i => P * N i * Q) = 1 := by
    intro k
    induction k with
    | zero =>
      intro N hNf hint hgt
      exfalso
      simp only [pow_zero, mul_one] at hgt
      have hle1 : qFin w N ≤ 1 := by
        have h1 := qFin_le w N (NonArchExt.trivial K w) (H := 1) (G := 1)
          (by rw [Matrix.det_one]; exact isUnit_one) (by rw [Matrix.det_one]; exact isUnit_one)
        have hobj : finObj w N (NonArchExt.trivial K w) 1 1 ≤ 1 := by
          unfold finObj
          rw [Matrix.det_one, mul_one, map_one, Real.one_rpow, mul_one, tupleMaxEntry_le_iff _ _ zero_le_one]
          intro i p q
          have hM : ((1 : Matrix (Fin D) (Fin D) K) * (N i).map (RingHom.id K) * 1) = N i := by ext r c; simp
          change w (((1 : Matrix (Fin D) (Fin D) K) * (N i).map (RingHom.id K) * (1 : Matrix (Fin D) (Fin D) K)) p q) ≤ 1
          rw [hM]; exact hint i p q
        exact h1.trans hobj
      linarith
    | succ k ih =>
      intro N hNf hint hgt
      by_cases hred : IsFull (reduceTuple w N hint)
      · refine ⟨1, 1, by rw [Matrix.det_one]; exact isUnit_one, by rw [Matrix.det_one]; exact isUnit_one, ?_, ?_⟩
        · intro i p q; simpa using hint i p q
        · simpa using qFin_eq_one_of_full_reduction hD w hint hred
      · obtain ⟨P', Q', hP', hQ', hint', hq'⟩ := hstep N hint hNf hred
        have hgt' : 1 < qFin w (fun i => P' * N i * Q') * ((2 : ℝ) ^ ((1 : ℝ) / (D : ℝ))) ^ k := by
          have hpow : ((2 : ℝ) ^ ((1 : ℝ) / (D : ℝ))) ^ (k + 1) =
              (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * ((2 : ℝ) ^ ((1 : ℝ) / (D : ℝ))) ^ k := pow_succ' _ k
          rw [hpow, ← mul_assoc] at hgt
          exact lt_of_lt_of_le hgt (mul_le_mul_of_nonneg_right hq' (pow_nonneg (by positivity) k))
        obtain ⟨P, Q, hP, hQ, hint_f, hq_f⟩ := ih (fun i => P' * N i * Q') (isFull_mul_mul hP' hQ' hNf) hint' hgt'
        refine ⟨P * P', Q' * Q, by rw [Matrix.det_mul]; exact hP.mul hP', by rw [Matrix.det_mul]; exact hQ'.mul hQ, ?_, ?_⟩
        · intro i p q
          have heq : (P * P') * N i * (Q' * Q) = P * (P' * N i * Q') * Q := by simp [Matrix.mul_assoc]
          rw [heq]; exact hint_f i p q
        · have heq : (fun i => (P * P') * N i * (Q' * Q)) = fun i => P * (P' * N i * Q') * Q :=
            funext fun i => by simp [Matrix.mul_assoc]
          rw [heq]; exact hq_f
  have hq0_pos : 0 < qFin w N₀ := qFin_pos hD hN₀_full w
  have hbase_gt1 : 1 < (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    exact Real.one_lt_rpow one_lt_two (by positivity)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (qFin w N₀)⁻¹ hbase_gt1
  have hgt_k : 1 < qFin w N₀ * ((2 : ℝ) ^ ((1 : ℝ) / (D : ℝ))) ^ k := by
    have := mul_lt_mul_of_pos_left hk hq0_pos
    rwa [mul_inv_cancel₀ hq0_pos.ne'] at this
  obtain ⟨P, Q, hP, hQ, hint_f, hq_f⟩ := hloop k N₀ hN₀_full hN₀_int hgt_k
  refine ⟨P * P₀, Q, by rw [Matrix.det_mul]; exact hP.mul hP₀_unit, hQ, ?_, ?_⟩
  · intro i p q
    have heq : (P * P₀) * M i * Q = P * N₀ i * Q := by simp [N₀, Matrix.mul_assoc]
    rw [heq]; exact hint_f i p q
  · have heq : (fun i => (P * P₀) * M i * Q) = fun i => P * N₀ i * Q :=
      funext fun i => by simp [N₀, Matrix.mul_assoc]
    rw [heq]; exact hq_f

end LocalNormalForm

/-! ## Section 4: Base-Field Invariance (`DB_L(M) = DB_K(M)`) -/

section BaseFieldInvariance

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]

/-- Complex conjugation preserves `frobNormSq`. -/
lemma frobNormSq_map_conj {D : ℕ} (A : Matrix (Fin D) (Fin D) ℂ) :
    frobNormSq (A.map (starRingEnd ℂ)) = frobNormSq A := by
  unfold frobNormSq
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  simp [Matrix.map_apply]

/-- Local archimedean capacity is invariant under passage to any infinite place `w` lying over `v`. -/
theorem qArch_map_eq {D : ℕ} {ι : Type*} [Fintype ι]
    (v : InfinitePlace K) (w : InfinitePlace L) [w.LiesOver v]
    (M : ι → Matrix (Fin D) (Fin D) K) :
    qArch w (fun i => (M i).map (algebraMap K L)) = qArch v M := by
  let f := algebraMap K L
  let ML : ι → Matrix (Fin D) (Fin D) L := fun i => (M i).map f
  rcases InfinitePlace.LiesOver.embedding_comp_eq_or_conjugate_embedding_comp_eq w v with hEq | hConj
  · have hM : ∀ i, (ML i).map w.embedding = (M i).map v.embedding := fun i => by
      ext r c; simp only [ML, Matrix.map_apply]
      exact congrArg (fun φ : K →+* ℂ => φ (M i r c)) hEq
    have hobj : ∀ H G : Matrix (Fin D) (Fin D) ℂ, archObj w ML H G = archObj v M H G := fun H G => by
      unfold archObj; simp_rw [hM]
    exact le_antisymm
      ((le_qArch_iff v M _).mpr fun H G hH hG => (qArch_le w ML hH hG).trans_eq (hobj H G))
      ((le_qArch_iff w ML _).mpr fun H G hH hG => (qArch_le v M hH hG).trans_eq (hobj H G).symm)
  · have hM : ∀ i, (ML i).map w.embedding = ((M i).map v.embedding).map (starRingEnd ℂ) := fun i => by
      ext r c; simp only [ML, Matrix.map_apply]
      have h := congrArg (fun φ : K →+* ℂ => φ (M i r c)) hConj
      simp only [RingHom.comp_apply, ComplexEmbedding.conjugate_coe_eq] at h
      have h2 := congrArg (starRingEnd ℂ) h
      simpa [f] using h2
    have hobj : ∀ H G : Matrix (Fin D) (Fin D) ℂ,
        archObj w ML H G = archObj v M (H.map (starRingEnd ℂ)) (G.map (starRingEnd ℂ)) := by
      intro H G
      unfold archObj
      have hfrob : ∀ i, frobNormSq (H * (ML i).map w.embedding * G) =
          frobNormSq (H.map (starRingEnd ℂ) * (M i).map v.embedding * G.map (starRingEnd ℂ)) := fun i => by
        rw [← frobNormSq_map_conj (H * (ML i).map w.embedding * G)]
        congr 1
        rw [Matrix.map_mul, Matrix.map_mul, hM i]
        congr 1
        congr 1
        ext r c
        simp [Matrix.map_apply]
      simp_rw [hfrob]
      congr 1
      have hdet : ‖H.det * G.det‖ = ‖(H.map (starRingEnd ℂ)).det * (G.map (starRingEnd ℂ)).det‖ := by
        rw [det_map_eq, det_map_eq, ← map_mul, Complex.norm_conj]
      rw [hdet]
    have hunit_conj : ∀ A : Matrix (Fin D) (Fin D) ℂ,
        IsUnit (A.map (starRingEnd ℂ)).det ↔ IsUnit A.det := fun A => by
      rw [det_map_eq, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
      exact map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective
    have hcc : ∀ A : Matrix (Fin D) (Fin D) ℂ, (A.map (starRingEnd ℂ)).map (starRingEnd ℂ) = A := fun A => by
      ext r c; simp
    refine le_antisymm ?_ ?_
    · refine (le_qArch_iff v M _).mpr fun H G hH hG => ?_
      have hle := qArch_le w ML ((hunit_conj H).mpr hH) ((hunit_conj G).mpr hG)
      rw [hobj, hcc H, hcc G] at hle
      exact hle
    · refine (le_qArch_iff w ML _).mpr fun H G hH hG => ?_
      rw [hobj H G]
      exact qArch_le v M ((hunit_conj H).mpr hH) ((hunit_conj G).mpr hG)

open scoped Classical in
/-- Sum of `infWeight` over all infinite places of `L` lying over a fixed `v : InfinitePlace K`
equals `infWeight v`. -/
lemma sum_infWeight_placesOver_eq (v : InfinitePlace K) :
    ∑ w ∈ (Finset.univ.filter fun w : InfinitePlace L => w.comap (algebraMap K L) = v),
      infWeight w = infWeight v := by
  let s := Finset.univ.filter fun w : InfinitePlace L => w.comap (algebraMap K L) = v
  let sU := (InfinitePlace.unramifiedPlacesOver L v).toFinset
  let sR := (InfinitePlace.ramifiedPlacesOver L v).toFinset
  have hs_eq : s = sU ∪ sR := by
    ext w
    simp only [s, sU, sR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [Set.mem_toFinset, Set.mem_toFinset]
    simp only [InfinitePlace.unramifiedPlacesOver, InfinitePlace.ramifiedPlacesOver, Set.mem_ofPred_eq]
    constructor
    · intro hw
      have hlo : w.LiesOver v := ⟨by
        have hval := congrArg Subtype.val hw
        exact hval⟩
      rcases w.isUnramified_or_isRamified K with hu | hr
      · exact Or.inl ⟨hlo, hu⟩
      · exact Or.inr ⟨hlo, hr⟩
    · rintro (⟨hlo, _⟩ | ⟨hlo, _⟩)
      · exact Subtype.ext hlo.under_eq
      · exact Subtype.ext hlo.under_eq
  have hdisj : Disjoint sU sR :=
    Set.disjoint_toFinset.mpr (InfinitePlace.disjoint_ramifiedPlacesOver_unramifiedPlacesOver L v).symm
  have hmult_U : ∀ w ∈ sU, w.mult = v.mult := by
    intro w hw
    have hmem : w ∈ InfinitePlace.unramifiedPlacesOver L v := Set.mem_toFinset.mp hw
    have hlo : w.LiesOver v := hmem.1
    have hv_eq : v = w.comap (algebraMap K L) := Subtype.ext hlo.under_eq.symm
    rw [hv_eq, hmem.2.eq]
  have hmult_R : ∀ w ∈ sR, w.mult = 2 * v.mult := by
    intro w hw
    have hmem : w ∈ InfinitePlace.ramifiedPlacesOver L v := Set.mem_toFinset.mp hw
    have hlo : w.LiesOver v := hmem.1
    have hv_eq : v = w.comap (algebraMap K L) := Subtype.ext hlo.under_eq.symm
    rw [hmem.2.isComplex.mult_eq_two, hv_eq, hmem.2.isReal.mult_eq_one, mul_one]
  have hsum_mult : ∑ w ∈ s, w.mult = v.mult * Module.finrank K L := by
    rw [hs_eq, Finset.sum_union hdisj]
    have h1 : ∑ w ∈ sU, w.mult = sU.card * v.mult := by
      rw [Finset.sum_congr rfl hmult_U, Finset.sum_const, smul_eq_mul]
    have h2 : ∑ w ∈ sR, w.mult = sR.card * (2 * v.mult) := by
      rw [Finset.sum_congr rfl hmult_R, Finset.sum_const, smul_eq_mul]
    rw [h1, h2]
    have hcard := InfinitePlace.unramifiedPlacesOver_ncard_add_eq_finrank (K := K) (L := L) (v := v)
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card'] at hcard
    change sU.card + 2 * sR.card = Module.finrank K L at hcard
    rw [← hcard]; ring
  unfold infWeight Kdeg
  rw [← Finset.sum_div]
  have hsum_R : (∑ w ∈ s, (w.mult : ℝ)) = (v.mult : ℝ) * (Module.finrank K L : ℝ) := by
    exact_mod_cast hsum_mult
  have hdeg : (Module.finrank ℚ L : ℝ) = (Module.finrank ℚ K : ℝ) * (Module.finrank K L : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ K L).symm
  rw [hsum_R, hdeg]
  have hKL_ne : (Module.finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  exact mul_div_mul_right _ _ hKL_ne

/-- Local non-archimedean capacity scales by the exact Mathlib exponent `e(u/v) * f(u/v)`
at any finite place `u` of `L` lying over a finite place `v` of `K`. -/
theorem qFin_map_eq {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (u : IsDedekindDomain.HeightOneSpectrum (𝓞 L))
    [u.asIdeal.LiesOver v.asIdeal]
    {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M) :
    let wK := FinitePlace.equivHeightOneSpectrum.symm v
    let wL := FinitePlace.equivHeightOneSpectrum.symm u
    qFin wL (fun i => (M i).map (algebraMap K L)) =
      (qFin wK M) ^ (u.asIdeal.ramificationIdx (𝓞 K) * u.asIdeal.inertiaDeg (𝓞 K)) := by
  classical
  intro wK wL
  set ef := u.asIdeal.ramificationIdx (𝓞 K) * u.asIdeal.inertiaDeg (𝓞 K)
  have hef_pos : 0 < ef :=
    mul_pos (u.asIdeal.ramificationIdx_pos (𝓞 K)) (u.asIdeal.inertiaDeg_pos (𝓞 K))
  have hval_eq : ∀ x : K, wL (algebraMap K L x) = (wK x) ^ ef := fun x =>
    FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap v u x
  -- Put `M` in local normal form at `wK` over `K`!
  obtain ⟨P, Q, hP, hQ, hN_int, hN_q1⟩ := exists_local_normal_form hD wK hfull
  let N : ι → Matrix (Fin D) (Fin D) K := fun i => P * M i * Q
  have hN_full : IsFull N := isFull_mul_mul hP hQ hfull
  -- Wait: we also need `reduceTuple wK N hN_int` to be full!
  -- Actually `qFin wK N = 1` ALREADY implies `reduceTuple wK N hN_int` is full (otherwise one
  -- reduction step in `exists_local_normal_form` would produce an integral tuple with `qFin ≥ 2^(1/D) > 1`, impossible!).
  -- Even simpler: prove `reduceTuple wK N hN_int` is full right here in 10 lines — or note that
  -- `N_L` is `wL`-integral and its residue reduction over `ResField wL` is `(reduceTuple wK N).map φ_res`!
  have hN_red_full : IsFull (reduceTuple wK N hN_int) := by
    by_contra hnotfull
    -- Re-run one uniformizer scaling step to get an integral tuple with `qFin > 1`, contradicting `qFin ≤ 1`!
    obtain ⟨π, hπ_ne, _, hπ_half, hπ_step⟩ := exists_uniformizer wK
    have hπ_pos : 0 < wK π := FinitePlace.pos_iff.mpr hπ_ne
    unfold IsFull at hnotfull
    push Not at hnotfull
    obtain ⟨Ubar, hlt⟩ := hnotfull
    set b := Module.finrank (ResField wK) Ubar
    set a := Module.finrank (ResField wK) (imageSpan (reduceTuple wK N hN_int) Ubar)
    have hbD : b ≤ D := by simpa using Submodule.finrank_le Ubar
    have haD : a ≤ D := by omega
    obtain ⟨Vbar, hVbar_unit, hVbar_mem⟩ := exists_basis_matrix_adapted (Nat.add_sub_of_le hbD) Ubar rfl
    obtain ⟨Ubar0, hUbar0_unit, hUbar0_mem⟩ := exists_basis_matrix_adapted (Nat.add_sub_of_le haD)
      (imageSpan (reduceTuple wK N hN_int) Ubar) rfl
    let Ubar_mat := Ubar0⁻¹
    have hUbar_unit : IsUnit Ubar_mat.det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hUbar0_unit.ne_zero)
    let U_sub : Matrix (Fin D) (Fin D) (valSubring wK) := fun r c => Classical.choose (Ideal.Quotient.mk_surjective (Ubar_mat r c))
    let V_sub : Matrix (Fin D) (Fin D) (valSubring wK) := fun r c => Classical.choose (Ideal.Quotient.mk_surjective (Vbar r c))
    let U_mat : Matrix (Fin D) (Fin D) K := U_sub.map (valSubring wK).subtype
    let V_mat : Matrix (Fin D) (Fin D) K := V_sub.map (valSubring wK).subtype
    have hU_red : U_sub.map (resMk wK) = Ubar_mat := by ext r c; exact Classical.choose_spec (Ideal.Quotient.mk_surjective (Ubar_mat r c))
    have hV_red : V_sub.map (resMk wK) = Vbar := by ext r c; exact Classical.choose_spec (Ideal.Quotient.mk_surjective (Vbar r c))
    have hU_det1 : wK U_mat.det = 1 := by
      have h1 : resMk wK U_sub.det = Ubar_mat.det := by rw [← hU_red]; exact RingHom.map_det (resMk wK) U_sub
      have h2 : wK U_sub.det.1 = 1 := (resMk_ne_zero_iff wK U_sub.det).mp (by rw [h1]; exact hUbar_unit.ne_zero)
      have h3 : U_mat.det = U_sub.det.1 := (RingHom.map_det (valSubring wK).subtype U_sub).symm
      rwa [h3]
    have hV_det1 : wK V_mat.det = 1 := by
      have h1 : resMk wK V_sub.det = Vbar.det := by rw [← hV_red]; exact RingHom.map_det (resMk wK) V_sub
      have h2 : wK V_sub.det.1 = 1 := (resMk_ne_zero_iff wK V_sub.det).mp (by rw [h1]; exact hVbar_unit.ne_zero)
      have h3 : V_mat.det = V_sub.det.1 := (RingHom.map_det (valSubring wK).subtype V_sub).symm
      rwa [h3]
    have hU_unit : IsUnit U_mat.det := isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, map_zero] at hU_det1; norm_num at hU_det1)
    have hV_unit : IsUnit V_mat.det := isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, map_zero] at hV_det1; norm_num at hV_det1)
    let N_sub : ι → Matrix (Fin D) (Fin D) (valSubring wK) := fun i r c => ⟨N i r c, hN_int i r c⟩
    let N₁_sub : ι → Matrix (Fin D) (Fin D) (valSubring wK) := fun i => U_sub * N_sub i * V_sub
    have hN₁_coe : ∀ i, U_mat * N i * V_mat = (N₁_sub i).map (valSubring wK).subtype := fun i => by
      simp only [N₁_sub, U_mat, V_mat, Matrix.map_mul]; congr 1
    have hN₁_int : ∀ i r c, wK ((U_mat * N i * V_mat) r c) ≤ 1 := fun i r c => by
      rw [hN₁_coe i]; exact (N₁_sub i r c).2
    have hN₁_small : ∀ i (r c : Fin D), a ≤ r.1 → c.1 < b → wK ((U_mat * N i * V_mat) r c) ≤ wK π := by
      intro i r c hr hc
      apply hπ_step; rw [hN₁_coe i]; change wK (N₁_sub i r c).1 < 1; rw [← resMk_eq_zero_iff]
      have hred_eq : resMk wK (N₁_sub i r c) = (Ubar_mat * reduceTuple wK N hN_int i * Vbar) r c := by
        have h : (U_sub * N_sub i * V_sub).map (resMk wK) = Ubar_mat * reduceTuple wK N hN_int i * Vbar := by
          rw [Matrix.map_mul, Matrix.map_mul, hU_red, hV_red]; rfl
        exact congrFun (congrFun h r) c
      rw [hred_eq]
      have hcol_in_U : (Vbar *ᵥ Pi.single c 1) ∈ Ubar := by
        rw [hVbar_mem]; intro b₂
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Vbar hVbar_unit, Matrix.one_mulVec]
        refine Pi.single_eq_of_ne (fun h => ?_) 1
        have hval := congrArg Fin.val h
        simp only [blockSplitEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd] at hval; omega
      have him_in : (reduceTuple wK N hN_int i *ᵥ (Vbar *ᵥ Pi.single c 1)) ∈ imageSpan (reduceTuple wK N hN_int) Ubar :=
        le_iSup (fun j => Ubar.map (Matrix.toLin' (reduceTuple wK N hN_int j))) i ⟨_, hcol_in_U, rfl⟩
      let r₂ : Fin (D - a) := ⟨r.1 - a, by omega⟩
      have hr_eq : blockSplitEquiv (Nat.add_sub_of_le haD) (Sum.inr r₂) = r := by ext; simp [blockSplitEquiv, r₂]; omega
      have hzero := (hUbar0_mem _).mp him_in r₂
      rw [hr_eq] at hzero
      have hmat : (Ubar_mat * reduceTuple wK N hN_int i * Vbar) r c =
          (Ubar0⁻¹ *ᵥ (reduceTuple wK N hN_int i *ᵥ (Vbar *ᵥ Pi.single c 1))) r := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp [Ubar_mat, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hmat, hzero]
    let H_sc : Matrix (Fin D) (Fin D) K := Matrix.diagonal fun r : Fin D => if r.1 < a then 1 else π⁻¹
    let G_sc : Matrix (Fin D) (Fin D) K := Matrix.diagonal fun c : Fin D => if c.1 < b then 1 else π
    have hH_unit : IsUnit H_sc.det := by
      rw [Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r _ => by split_ifs; exact one_ne_zero; exact inv_ne_zero hπ_ne)
    have hG_unit : IsUnit G_sc.det := by
      rw [Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun c _ => by split_ifs; exact one_ne_zero; exact hπ_ne)
    let P' := H_sc * U_mat
    let Q' := V_mat * G_sc
    have hP'_unit : IsUnit P'.det := by rw [Matrix.det_mul]; exact hH_unit.mul hU_unit
    have hQ'_unit : IsUnit Q'.det := by rw [Matrix.det_mul]; exact hV_unit.mul hG_unit
    have hint' : ∀ i r c, wK ((P' * N i * Q') r c) ≤ 1 := by
      intro i r c
      have heq : (P' * N i * Q') r c =
          (if r.1 < a then 1 else π⁻¹) * (U_mat * N i * V_mat) r c * (if c.1 < b then 1 else π) := by
        have h1 : P' * N i * Q' = H_sc * (U_mat * N i * V_mat) * G_sc := by simp [P', Q', Matrix.mul_assoc]
        rw [h1]; simp [H_sc, G_sc, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [heq]
      by_cases hr : r.1 < a <;> by_cases hc : c.1 < b
      · simp only [hr, hc, ↓reduceIte, one_mul, mul_one]; exact hN₁_int i r c
      · simp only [hr, hc, ↓reduceIte, one_mul, map_mul]
        calc wK ((U_mat * N i * V_mat) r c) * wK π ≤ 1 * 1 := mul_le_mul (hN₁_int i r c) (by linarith) hπ_pos.le zero_le_one
          _ = 1 := one_mul 1
      · simp only [hr, hc, ↓reduceIte, mul_one, map_mul, map_inv₀]
        calc (wK π)⁻¹ * wK ((U_mat * N i * V_mat) r c) ≤ (wK π)⁻¹ * wK π :=
              mul_le_mul_of_nonneg_left (hN₁_small i r c (not_lt.mp hr) hc) (inv_nonneg.mpr hπ_pos.le)
          _ = 1 := inv_mul_cancel₀ hπ_pos.ne'
      · simp only [hr, hc, ↓reduceIte, map_mul, map_inv₀]
        rw [mul_assoc, mul_comm (wK _), ← mul_assoc, inv_mul_cancel₀ hπ_pos.ne', one_mul]
        exact hN₁_int i r c
    have hq_le1 : qFin wK (fun i => P' * N i * Q') ≤ 1 := by
      have h1 := qFin_le wK (fun i => P' * N i * Q') (NonArchExt.trivial K wK) (H := 1) (G := 1)
        (by rw [Matrix.det_one]; exact isUnit_one) (by rw [Matrix.det_one]; exact isUnit_one)
      have hobj : finObj wK (fun i => P' * N i * Q') (NonArchExt.trivial K wK) 1 1 ≤ 1 := by
        unfold finObj
        rw [Matrix.det_one, mul_one, map_one, Real.one_rpow, mul_one, tupleMaxEntry_le_iff _ _ zero_le_one]
        intro i r c
        have hM : ((1 : Matrix (Fin D) (Fin D) K) * (P' * N i * Q').map (RingHom.id K) * 1) = P' * N i * Q' := by ext p q; simp
        change wK (((1 : Matrix (Fin D) (Fin D) K) * (P' * N i * Q').map (RingHom.id K) * (1 : Matrix (Fin D) (Fin D) K)) r c) ≤ 1
        rw [hM]; exact hint' i r c
      exact h1.trans hobj
    have hdet_gt1 : 1 < wK (P'.det * Q'.det) := by
      have hH_det : wK H_sc.det = (wK π)⁻¹ ^ (D - a) := by
        rw [Matrix.det_diagonal, map_prod]
        have hcard : (Finset.univ.filter fun r : Fin D => ¬ r.1 < a).card = D - a := by
          have hbi : (Finset.univ.filter fun r : Fin D => ¬ r.1 < a) =
              Finset.image (fun j : Fin (D - a) => (⟨a + j.1, by omega⟩ : Fin D)) Finset.univ := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun hr => ⟨⟨r.1 - a, by omega⟩, by ext; dsimp; omega⟩, fun ⟨j, hj⟩ => by rw [← hj]; dsimp; omega⟩
          rw [hbi, Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
            Finset.card_univ, Fintype.card_fin]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin D => r.1 < a)]
        have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin D => r.1 < a), wK (if r.1 < a then (1 : K) else π⁻¹) = 1 :=
          Finset.prod_eq_one fun r hr => by simp [(Finset.mem_filter.mp hr).2]
        have h2 : ∏ r ∈ Finset.univ.filter (fun r : Fin D => ¬ r.1 < a), wK (if r.1 < a then (1 : K) else π⁻¹) =
            (wK π)⁻¹ ^ (D - a) := by
          trans ∏ _ ∈ Finset.univ.filter (fun r : Fin D => ¬ r.1 < a), (wK π)⁻¹
          · exact Finset.prod_congr rfl fun r hr => by simp [(Finset.mem_filter.mp hr).2]
          · rw [Finset.prod_const, hcard]
        rw [h1, one_mul, h2]
      have hG_det : wK G_sc.det = (wK π) ^ (D - b) := by
        rw [Matrix.det_diagonal, map_prod]
        have hcard : (Finset.univ.filter fun c : Fin D => ¬ c.1 < b).card = D - b := by
          have hbi : (Finset.univ.filter fun c : Fin D => ¬ c.1 < b) =
              Finset.image (fun j : Fin (D - b) => (⟨b + j.1, by omega⟩ : Fin D)) Finset.univ := by
            ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun hc => ⟨⟨c.1 - b, by omega⟩, by ext; dsimp; omega⟩, fun ⟨j, hj⟩ => by rw [← hj]; dsimp; omega⟩
          rw [hbi, Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
            Finset.card_univ, Fintype.card_fin]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c : Fin D => c.1 < b)]
        have h1 : ∏ c ∈ Finset.univ.filter (fun c : Fin D => c.1 < b), wK (if c.1 < b then (1 : K) else π) = 1 :=
          Finset.prod_eq_one fun c hc => by simp [(Finset.mem_filter.mp hc).2]
        have h2 : ∏ c ∈ Finset.univ.filter (fun c : Fin D => ¬ c.1 < b), wK (if c.1 < b then (1 : K) else π) =
            (wK π) ^ (D - b) := by
          trans ∏ _ ∈ Finset.univ.filter (fun c : Fin D => ¬ c.1 < b), wK π
          · exact Finset.prod_congr rfl fun c hc => by simp [(Finset.mem_filter.mp hc).2]
          · rw [Finset.prod_const, hcard]
        rw [h1, one_mul, h2]
      simp only [P', Q', Matrix.det_mul, map_mul, hH_det, hG_det, hU_det1, hV_det1, mul_one, one_mul]
      have hsplit : D - a = (b - a) + (D - b) := by omega
      rw [hsplit, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hπ_pos.ne', one_pow, mul_one]
      have h2le : (2 : ℝ) ≤ (wK π)⁻¹ := by rw [le_inv_comm₀ two_pos hπ_pos]; linarith
      calc (1 : ℝ) < 2 := one_lt_two
        _ = 2 ^ 1 := (pow_one 2).symm
        _ ≤ (wK π)⁻¹ ^ 1 := pow_le_pow_left₀ zero_le_two h2le 1
        _ ≤ (wK π)⁻¹ ^ (b - a) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [qFin_mul_mul wK N hP'_unit hQ'_unit, hN_q1, one_mul] at hq_le1
    have hgt1 : 1 < (wK (P'.det * Q'.det)) ^ ((1 : ℝ) / (D : ℝ)) :=
      Real.one_lt_rpow hdet_gt1 (by positivity)
    linarith
  -- Map `N` to `L`: it is `wL`-integral and its residue reduction over `ResField wL` is full!
  let NL : ι → Matrix (Fin D) (Fin D) L := fun i => (N i).map (algebraMap K L)
  have hNL_int : ∀ i r c, wL (NL i r c) ≤ 1 := fun i r c => by
    change wL (algebraMap K L (N i r c)) ≤ 1
    rw [hval_eq]
    exact pow_le_one₀ (wK.val.nonneg _) (hN_int i r c)
  -- Construct the induced ring homomorphism `φ_res : ResField wK →+* ResField wL`!
  let valMap : valSubring wK →+* valSubring wL :=
    { toFun := fun x => ⟨algebraMap K L x.1, by
        change wL (algebraMap K L x.1) ≤ 1
        rw [hval_eq]; exact pow_le_one₀ (wK.val.nonneg _) x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  have hker_res : valMaxIdeal wK ≤ RingHom.ker ((resMk wL).comp valMap) := by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, resMk_eq_zero_iff]
    change wL (algebraMap K L x.1) < 1
    rw [hval_eq]
    exact pow_lt_one₀ (wK.val.nonneg _) hx hef_pos.ne'
  let φ_res : ResField wK →+* ResField wL := Ideal.Quotient.lift (valMaxIdeal wK) ((resMk wL).comp valMap) hker_res
  let _ : Algebra (ResField wK) (ResField wL) := φ_res.toAlgebra
  have _ : Finite (ResField wL) := resField_finite wL
  have _ : FiniteDimensional (ResField wK) (ResField wL) := Module.Finite.of_finite
  have hNL_red_eq : reduceTuple wL NL hNL_int = fun i => (reduceTuple wK N hN_int i).map (algebraMap (ResField wK) (ResField wL)) := by
    funext i; ext r c; rfl
  have hNL_red_full : IsFull (reduceTuple wL NL hNL_int) := by
    rw [hNL_red_eq]
    exact isFull_map_of_finiteDimensional hN_red_full
  have hNL_q1 : qFin wL NL = 1 := qFin_eq_one_of_full_reduction hD wL hNL_int hNL_red_full
  have hK_mul := qFin_mul_mul wK M hP hQ
  change qFin wK N = qFin wK M * (wK (P.det * Q.det)) ^ ((1 : ℝ) / (D : ℝ)) at hK_mul
  rw [hN_q1] at hK_mul
  have hPL : IsUnit (P.map (algebraMap K L)).det := by
    rw [det_map_eq, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr hP.ne_zero
  have hQL : IsUnit (Q.map (algebraMap K L)).det := by
    rw [det_map_eq, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr hQ.ne_zero
  have hNL_mul_eq : NL = fun i => P.map (algebraMap K L) * (M i).map (algebraMap K L) * Q.map (algebraMap K L) := by
    funext i; simp [NL, N, Matrix.map_mul]
  have hL_mul := qFin_mul_mul wL (fun i => (M i).map (algebraMap K L)) hPL hQL
  rw [← hNL_mul_eq, hNL_q1] at hL_mul
  have hdet_L : wL ((P.map (algebraMap K L)).det * (Q.map (algebraMap K L)).det) = (wK (P.det * Q.det)) ^ ef := by
    rw [det_map_eq, det_map_eq, ← map_mul, hval_eq]
  rw [hdet_L] at hL_mul
  have hPQ_pos : 0 < wK (P.det * Q.det) := FinitePlace.pos_iff.mpr (mul_ne_zero hP.ne_zero hQ.ne_zero)
  have hpow_rpow : ((wK (P.det * Q.det)) ^ ef) ^ ((1 : ℝ) / (D : ℝ)) =
      ((wK (P.det * Q.det)) ^ ((1 : ℝ) / (D : ℝ))) ^ ef := by
    rw [← Real.rpow_natCast (wK (P.det * Q.det)) ef, ← Real.rpow_natCast _ ef,
      ← Real.rpow_mul hPQ_pos.le, ← Real.rpow_mul hPQ_pos.le]
    congr 1; ring
  rw [hpow_rpow] at hL_mul
  have hK_pow : (1 : ℝ) = (qFin wK M) ^ ef * ((wK (P.det * Q.det)) ^ ((1 : ℝ) / (D : ℝ))) ^ ef := by
    calc (1 : ℝ) = 1 ^ ef := (one_pow ef).symm
      _ = (qFin wK M * (wK (P.det * Q.det)) ^ ((1 : ℝ) / (D : ℝ))) ^ ef := by rw [← hK_mul]
      _ = _ := mul_pow _ _ _
  have hpos_den : 0 < ((wK (P.det * Q.det)) ^ ((1 : ℝ) / (D : ℝ))) ^ ef :=
    pow_pos (Real.rpow_pos_of_pos hPQ_pos _) ef
  exact mul_right_cancel₀ hpos_den.ne' (hL_mul.symm.trans hK_pow)

/-- For any nonzero prime `v` of `𝓞 K` in a finite extension of number fields `L / K`,
the sum of `e(u/v) * f(u/v)` over all primes `u` of `𝓞 L` lying over `v` is at most `[L : K]`. -/
lemma sum_ramification_inertia_le_finrank
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    let fRing : 𝓞 K →+* 𝓞 L := algebraMap (𝓞 K) (𝓞 L)
    let I : Ideal (𝓞 L) := v.asIdeal.map fRing
    ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
      P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) ≤ Module.finrank K L := by
  classical
  intro fRing I
  have : v.asIdeal.IsMaximal := v.isMaximal
  have hI_ne : I ≠ ⊥ := by
    intro h0
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have hf_mem : fRing a ∈ I := Ideal.mem_map_of_mem fRing ha_mem
    rw [h0, Ideal.mem_bot] at hf_mem
    have hinj : Function.Injective fRing := fun x y hxy => by
      have h1 : algebraMap K L (algebraMap (𝓞 K) K x) = algebraMap K L (algebraMap (𝓞 K) K y) := by
        rw [← IsScalarTower.algebraMap_apply (𝓞 K) K L, ← IsScalarTower.algebraMap_apply (𝓞 K) K L,
          IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L]
        exact congrArg (algebraMap (𝓞 L) L) hxy
      exact IsFractionRing.injective (𝓞 K) K ((algebraMap K L).injective h1)
    exact ha_ne (hinj (by simpa using hf_mem))
  let κv := 𝓞 K ⧸ v.asIdeal
  let _ : Field κv := Ideal.Quotient.field v.asIdeal
  have hchain : ∀ (Ls : List (Ideal (𝓞 L))),
      (∀ P ∈ Ls, P.IsPrime ∧ P ≠ ⊥ ∧ P.LiesOver v.asIdeal) →
      ∀ (hle : I ≤ Ls.prod),
      (Ls.map fun P => P.inertiaDeg (𝓞 K)).sum ≤
        letI : Algebra κv (𝓞 L ⧸ Ls.prod) :=
          (Ideal.Quotient.lift v.asIdeal ((Ideal.Quotient.mk Ls.prod).comp fRing) (fun a ha => by
            rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
            exact hle (Ideal.mem_map_of_mem fRing ha))).toAlgebra
        Module.finrank κv (𝓞 L ⧸ Ls.prod) := by
    intro Ls
    induction Ls with
    | nil =>
      intro _ _
      simp
    | cons P rest ih =>
      intro hmem hle
      have hP_prime : P.IsPrime := (hmem P (by simp)).1
      have hP_ne : P ≠ ⊥ := (hmem P (by simp)).2.1
      have hP_over : P.LiesOver v.asIdeal := (hmem P (by simp)).2.2
      have _ : P.IsPrime := hP_prime
      have _ : P.IsMaximal := hP_prime.isMaximal hP_ne
      have _ : P.LiesOver v.asIdeal := hP_over
      have hrest_mem : ∀ Q ∈ rest, Q.IsPrime ∧ Q ≠ ⊥ ∧ Q.LiesOver v.asIdeal :=
        fun Q hQ => hmem Q (by simp [hQ])
      rw [List.prod_cons] at hle
      have hI_le_rest : I ≤ rest.prod := hle.trans Ideal.mul_le_right
      have hrest_ne : rest.prod ≠ ⊥ := fun h0 => hI_ne (le_antisymm (hI_le_rest.trans (le_of_eq h0)) bot_le)
      let φ₂ : κv →+* (𝓞 L ⧸ (P * rest.prod)) :=
        Ideal.Quotient.lift v.asIdeal ((Ideal.Quotient.mk (P * rest.prod)).comp fRing) (fun a ha => by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact hle (Ideal.mem_map_of_mem fRing ha))
      let φ₁ : κv →+* (𝓞 L ⧸ rest.prod) :=
        Ideal.Quotient.lift v.asIdeal ((Ideal.Quotient.mk rest.prod).comp fRing) (fun a ha => by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact hI_le_rest (Ideal.mem_map_of_mem fRing ha))
      let _ : Algebra κv (𝓞 L ⧸ (P * rest.prod)) := φ₂.toAlgebra
      let _ : Algebra κv (𝓞 L ⧸ rest.prod) := φ₁.toAlgebra
      let πRing : (𝓞 L ⧸ (P * rest.prod)) →+* (𝓞 L ⧸ rest.prod) :=
        Ideal.Quotient.factor Ideal.mul_le_right
      have hπ_comp : ∀ c : κv, πRing (φ₂ c) = φ₁ c := fun c => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        rfl
      let π : (𝓞 L ⧸ (P * rest.prod)) →ₗ[κv] (𝓞 L ⧸ rest.prod) :=
        { toFun := πRing
          map_add' := πRing.map_add
          map_smul' := fun c x => by
            change πRing (φ₂ c * x) = φ₁ c * πRing x
            rw [map_mul, hπ_comp] }
      have hπ_surj : Function.Surjective π := Ideal.Quotient.factor_surjective Ideal.mul_le_right
      let κP := 𝓞 L ⧸ P
      let _ : Field κP := Ideal.Quotient.field P
      let _ : Algebra κv κP := Ideal.Quotient.algebraOfLiesOver P v.asIdeal
      have hP_ann : ∀ (y : 𝓞 L), y ∈ P → ∀ x ∈ LinearMap.ker π, Ideal.Quotient.mk (P * rest.prod) y * x = 0 := by
        intro y hy x hx
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [LinearMap.mem_ker] at hx
        have hz : z ∈ rest.prod := by
          change Ideal.Quotient.mk rest.prod z = 0 at hx
          exact Ideal.Quotient.eq_zero_iff_mem.mp hx
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_mul hy hz
      let smulκP : κP → LinearMap.ker π → LinearMap.ker π := fun c x =>
        Quotient.liftOn' c (fun y => ⟨Ideal.Quotient.mk (P * rest.prod) y * x.1, by
          rw [LinearMap.mem_ker]
          change πRing (Ideal.Quotient.mk (P * rest.prod) y * x.1) = 0
          rw [map_mul, (show πRing x.1 = 0 from x.2), mul_zero]⟩)
          (fun y₁ y₂ hy => by
            apply Subtype.ext
            dsimp only
            rw [← sub_eq_zero, ← sub_mul, ← map_sub]
            have hmk : Ideal.Quotient.mk P y₁ = Ideal.Quotient.mk P y₂ := Quotient.sound hy
            exact hP_ann (y₁ - y₂) (Ideal.Quotient.eq.mp hmk) x.1 x.2)
      let _ : Module κP (LinearMap.ker π) :=
        { smul := smulκP
          one_smul := fun x => Subtype.ext (by change Ideal.Quotient.mk _ 1 * x.1 = x.1; rw [map_one, one_mul])
          mul_smul := fun c₁ c₂ x => by
            obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
            obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂
            apply Subtype.ext
            change Ideal.Quotient.mk _ (y₁ * y₂) * x.1 = Ideal.Quotient.mk _ y₁ * (Ideal.Quotient.mk _ y₂ * x.1)
            rw [map_mul, mul_assoc]
          smul_zero := fun c => by
            obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective c
            apply Subtype.ext; change Ideal.Quotient.mk _ y * 0 = 0; rw [mul_zero]
          smul_add := fun c x₁ x₂ => by
            obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective c
            apply Subtype.ext
            change Ideal.Quotient.mk _ y * (x₁.1 + x₂.1) =
              Ideal.Quotient.mk _ y * x₁.1 + Ideal.Quotient.mk _ y * x₂.1
            rw [mul_add]
          add_smul := fun c₁ c₂ x => by
            obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective c₁
            obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective c₂
            apply Subtype.ext
            change Ideal.Quotient.mk _ (y₁ + y₂) * x.1 =
              Ideal.Quotient.mk _ y₁ * x.1 + Ideal.Quotient.mk _ y₂ * x.1
            rw [map_add, add_mul]
          zero_smul := fun x => Subtype.ext (by change Ideal.Quotient.mk _ 0 * x.1 = 0; rw [map_zero, zero_mul]) }
      have _ : IsScalarTower κv κP (LinearMap.ker π) :=
        { smul_assoc := fun c d x => by
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
            obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective d
            apply Subtype.ext
            have hsc : Ideal.Quotient.mk v.asIdeal a • Ideal.Quotient.mk P y =
                Ideal.Quotient.mk P (fRing a * y) := by
              rw [Algebra.smul_def, map_mul]
              rfl
            rw [hsc]
            change Ideal.Quotient.mk _ (fRing a * y) * x.1 = φ₂ (Ideal.Quotient.mk _ a) * (Ideal.Quotient.mk _ y * x.1)
            rw [map_mul, mul_assoc]; rfl }
      have hlt_ideal : P * rest.prod < rest.prod := by
        apply lt_of_le_of_ne Ideal.mul_le_right
        intro heq
        have h1 : P * rest.prod = ⊤ * rest.prod := by rwa [Ideal.top_mul]
        have hPtop : P = ⊤ := mul_right_cancel₀ hrest_ne h1
        exact hP_prime.ne_top hPtop
      obtain ⟨z, hz_mem, hz_not⟩ := IsConcreteLE.exists_of_lt hlt_ideal
      have _ : Nontrivial (LinearMap.ker π) := by
        refine ⟨⟨⟨Ideal.Quotient.mk _ z, ?_⟩, 0, ?_⟩⟩
        · rw [LinearMap.mem_ker]; change Ideal.Quotient.mk rest.prod z = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hz_mem
        · intro h0
          have h1 := congrArg Subtype.val h0
          change Ideal.Quotient.mk (P * rest.prod) z = 0 at h1
          exact hz_not (Ideal.Quotient.eq_zero_iff_mem.mp h1)
      have _ : Finite (𝓞 L ⧸ (P * rest.prod)) :=
        Ring.HasFiniteQuotients.finiteQuotient (mul_ne_zero hP_ne hrest_ne)
      have _ : FiniteDimensional κv (𝓞 L ⧸ (P * rest.prod)) := Module.Finite.of_finite
      have _ : FiniteDimensional κv (LinearMap.ker π) := inferInstance
      have _ : FiniteDimensional κP (LinearMap.ker π) := Module.Finite.of_finite
      have _ : Finite (𝓞 L ⧸ P) := Ring.HasFiniteQuotients.finiteQuotient hP_ne
      have _ : FiniteDimensional κv κP := Module.Finite.of_finite
      have hker_dim_P : 1 ≤ Module.finrank κP (LinearMap.ker π) := Module.finrank_pos
      have hdeg_P : P.inertiaDeg (𝓞 K) = Module.finrank κv κP :=
        Ideal.inertiaDeg_eq_of_isMaximal (p := v.asIdeal) (q := P)
      have hker_ge : P.inertiaDeg (𝓞 K) ≤ Module.finrank κv (LinearMap.ker π) := by
        rw [hdeg_P, ← Module.finrank_mul_finrank κv κP (LinearMap.ker π)]
        exact Nat.le_mul_of_pos_right _ hker_dim_P
      have hrn := LinearMap.finrank_range_add_finrank_ker π
      rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top] at hrn
      have hih := ih hrest_mem hI_le_rest
      simp only [List.map_cons, List.sum_cons, List.prod_cons]
      change P.inertiaDeg (𝓞 K) + (rest.map fun P => P.inertiaDeg (𝓞 K)).sum ≤
        Module.finrank κv (𝓞 L ⧸ (P * rest.prod))
      omega
  let φI : κv →+* (𝓞 L ⧸ I) :=
    Ideal.Quotient.lift v.asIdeal ((Ideal.Quotient.mk I).comp fRing) (fun a ha => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem fRing ha)
  let _ : Algebra κv (𝓞 L ⧸ I) := φI.toAlgebra
  have _ : Finite (𝓞 L ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI_ne
  have _ : FiniteDimensional κv (𝓞 L ⧸ I) := Module.Finite.of_finite
  have hQ_le_finrank : Module.finrank κv (𝓞 L ⧸ I) ≤ Module.finrank K L := by
    set r := Module.finrank κv (𝓞 L ⧸ I)
    let bQ : Module.Basis (Fin r) κv (𝓞 L ⧸ I) := Module.finBasis κv (𝓞 L ⧸ I)
    let lift : Fin r → 𝓞 L := fun i => Classical.choose (Ideal.Quotient.mk_surjective (bQ i))
    have hlift : ∀ i, Ideal.Quotient.mk I (lift i) = bQ i := fun i =>
      Classical.choose_spec (Ideal.Quotient.mk_surjective (bQ i))
    have hli_K : LinearIndependent K (fun i : Fin r => algebraMap (𝓞 L) L (lift i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hnot0
      push Not at hnot0
      obtain ⟨j₀, hj₀⟩ := hnot0
      have hne_univ : (Finset.univ : Finset (Fin r)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
      obtain ⟨i₀, _, himax⟩ := Finset.univ.exists_max_image (fun i => v.valuation K (c i)) hne_univ
      have hci₀_ne : c i₀ ≠ 0 := by
        intro h0
        have hle := himax j₀ (Finset.mem_univ j₀)
        rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at hle
        exact hj₀ hle
      let d : Fin r → K := fun i => c i / c i₀
      have hd_le1 : ∀ i, v.valuation K (d i) ≤ 1 := fun i => by
        dsimp only [d]; rw [map_div₀]
        have hpos : 0 < v.valuation K (c i₀) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hci₀_ne)
        exact (div_le_one₀ hpos).mpr (himax i (Finset.mem_univ i))
      have hd_i₀ : d i₀ = 1 := div_self hci₀_ne
      have hrat : ∀ i, ∃ (a : 𝓞 K) (t : v.asIdeal.primeCompl),
          d i * algebraMap (𝓞 K) K t = algebraMap (𝓞 K) K a := fun i =>
        v.exists_primeCompl_mul_eq_of_integer (d i) (hd_le1 i)
      let ai : Fin r → 𝓞 K := fun i => Classical.choose (hrat i)
      let ti : Fin r → v.asIdeal.primeCompl := fun i => Classical.choose (Classical.choose_spec (hrat i))
      have hdt : ∀ i, d i * algebraMap (𝓞 K) K (ti i) = algebraMap (𝓞 K) K (ai i) := fun i =>
        Classical.choose_spec (Classical.choose_spec (hrat i))
      let T : v.asIdeal.primeCompl := ∏ j : Fin r, ti j
      let bi : Fin r → 𝓞 K := fun i => ai i * ∏ j ∈ Finset.univ.erase i, (ti j).1
      have hdb : ∀ i, d i * algebraMap (𝓞 K) K T = algebraMap (𝓞 K) K (bi i) := fun i => by
        have hT_eq : (T : 𝓞 K) = (ti i).1 * ∏ j ∈ Finset.univ.erase i, (ti j).1 := by
          rw [show (T : 𝓞 K) = ∏ j : Fin r, (ti j).1 from map_prod v.asIdeal.primeCompl.subtype ti Finset.univ]
          exact (Finset.mul_prod_erase Finset.univ (fun j => (ti j).1) (Finset.mem_univ i)).symm
        rw [hT_eq, map_mul, ← mul_assoc, hdt i, ← map_mul]
      have hbi₀ : bi i₀ = T.1 := by
        have h1 : algebraMap (𝓞 K) K (bi i₀) = algebraMap (𝓞 K) K T.1 := by
          rw [← hdb i₀, hd_i₀, one_mul]
        exact IsFractionRing.injective (𝓞 K) K h1
      have hsum_L : algebraMap (𝓞 L) L (∑ i : Fin r, fRing (bi i) * lift i) = 0 := by
        rw [map_sum]
        have hterm : ∀ i, algebraMap (𝓞 L) L (fRing (bi i) * lift i) =
            (algebraMap K L (algebraMap (𝓞 K) K T.1 / c i₀)) * (c i • algebraMap (𝓞 L) L (lift i)) := fun i => by
          rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
            IsScalarTower.algebraMap_apply (𝓞 K) K L, ← hdb i]
          simp only [d, Algebra.smul_def, map_mul, map_div₀]
          ring
        simp_rw [hterm, ← Finset.mul_sum, hc, mul_zero]
      have hsum_O : ∑ i : Fin r, fRing (bi i) * lift i = 0 :=
        IsFractionRing.injective (𝓞 L) L (by simpa using hsum_L)
      have hsum_Q : ∑ i : Fin r, Ideal.Quotient.mk v.asIdeal (bi i) • bQ i = 0 := by
        have h0 := congrArg (Ideal.Quotient.mk I) hsum_O
        rw [map_sum, map_zero] at h0
        rw [← h0]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hlift i, map_mul]; rfl
      have hcoeff0 := Fintype.linearIndependent_iff.mp bQ.linearIndependent
        (fun i => Ideal.Quotient.mk v.asIdeal (bi i)) hsum_Q i₀
      rw [hbi₀, Ideal.Quotient.eq_zero_iff_mem] at hcoeff0
      exact T.2 hcoeff0
    have hcard_le := hli_K.fintype_card_le_finrank
    simpa [r] using hcard_le
  let M_fac := UniqueFactorizationMonoid.normalizedFactors I
  have hM_prod : M_fac.prod = I := Ideal.prod_normalizedFactors_eq_self hI_ne
  obtain ⟨Ls, hLs_eq⟩ := Quotient.exists_rep M_fac
  have hLs_prod : Ls.prod = I := by
    have h1 : (Ls : Multiset (Ideal (𝓞 L))).prod = M_fac.prod := by rw [← hLs_eq]; rfl
    rw [← hM_prod, ← h1]; exact Multiset.prod_coe Ls
  have hLs_mem : ∀ P ∈ Ls, P.IsPrime ∧ P ≠ ⊥ ∧ P.LiesOver v.asIdeal := by
    intro P hP
    have hPm : P ∈ M_fac := by rw [← hLs_eq]; exact hP
    have hirr : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hPm
    have hprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    have hPne : P ≠ ⊥ := hprime.ne_zero
    have hPisP : P.IsPrime := Ideal.isPrime_of_prime hprime
    have hI_le_P : I ≤ P := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPm)
    have hcomap_ge : v.asIdeal ≤ P.comap fRing := fun a ha => hI_le_P (Ideal.mem_map_of_mem fRing ha)
    have hcomap_ne : P.comap fRing ≠ ⊤ := (Ideal.IsPrime.comap fRing).ne_top
    have hcomap_eq : v.asIdeal = P.comap fRing := v.isMaximal.eq_of_le hcomap_ne hcomap_ge
    exact ⟨hPisP, hPne, ⟨hcomap_eq⟩⟩
  have hstep1 := hchain Ls hLs_mem (by rw [hLs_prod])
  have hsum_eq : (Ls.map fun P => P.inertiaDeg (𝓞 K)).sum =
      ∑ P ∈ M_fac.toFinset, P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) := by
    have hm : (Ls.map fun P => P.inertiaDeg (𝓞 K)).sum = (M_fac.map fun P => P.inertiaDeg (𝓞 K)).sum := by
      rw [← hLs_eq]; rfl
    rw [hm, Finset.sum_multiset_map_count]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hPm : P ∈ M_fac := Multiset.mem_toFinset.mp hP
    have hLs_eq' : (Ls : Multiset (Ideal (𝓞 L))) = M_fac := hLs_eq
    have hP_in_Ls : P ∈ Ls := Multiset.mem_coe.mp (hLs_eq'.symm ▸ hPm)
    have hP_info := hLs_mem P hP_in_Ls
    have _ : P.IsPrime := hP_info.1
    have _ : P.LiesOver v.asIdeal := hP_info.2.2
    rw [smul_eq_mul, Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count v.asIdeal P hI_ne]
  rw [hsum_eq] at hstep1
  have hfin_eq : ∀ (J : Ideal (𝓞 L)) (hJ : J = I),
      (letI : Algebra κv (𝓞 L ⧸ J) :=
        (Ideal.Quotient.lift v.asIdeal ((Ideal.Quotient.mk J).comp fRing) (fun a ha => by
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          exact hJ.symm ▸ (Ideal.mem_map_of_mem fRing ha))).toAlgebra;
        Module.finrank κv (𝓞 L ⧸ J)) = Module.finrank κv (𝓞 L ⧸ I) := by
    rintro J rfl; rfl
  rw [hfin_eq Ls.prod hLs_prod] at hstep1
  exact hstep1.trans hQ_le_finrank

/-- **Ramification-inertia degree sum identity (`∑_{u | v} e(u/v) f(u/v) = [L : K]`)**,
proved directly from `sum_ramification_inertia_le_finrank` + `log_product_formula`! -/
theorem sum_ramification_inertia_eq_finrank_nf
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    let fRing : 𝓞 K →+* 𝓞 L := algebraMap (𝓞 K) (𝓞 L)
    let I : Ideal (𝓞 L) := v.asIdeal.map fRing
    ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset,
      P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) = Module.finrank K L := by
  classical
  intro fRing I
  -- Pick any nonzero `a ∈ v.asIdeal`!
  obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  let x : K := algebraMap (𝓞 K) K a
  have hx_ne : x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha_ne
  have hxL_ne : algebraMap K L x ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hx_ne
  have hpfK := log_product_formula hx_ne
  have hpfL := log_product_formula hxL_ne
  have hinf_eq : ∑ w : InfinitePlace L, infWeight w * Real.log (w (algebraMap K L x)) =
      ∑ p : InfinitePlace K, infWeight p * Real.log (p x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : InfinitePlace L => w.comap (algebraMap K L))
      (t := (Finset.univ : Finset (InfinitePlace K))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hterm : ∀ w ∈ Finset.univ.filter (fun w : InfinitePlace L => w.comap (algebraMap K L) = p),
        infWeight w * Real.log (w (algebraMap K L x)) = infWeight w * Real.log (p x) := by
      intro w hw
      have hcomap : w.comap (algebraMap K L) = p := (Finset.mem_filter.mp hw).2
      rw [← hcomap]; rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_infWeight_placesOver_eq p]
  let below : FinitePlace L → FinitePlace K := fun wL =>
    let u := FinitePlace.equivHeightOneSpectrum wL
    let P_K : Ideal (𝓞 K) := u.asIdeal.comap fRing
    have hPK_prime : P_K.IsPrime := Ideal.IsPrime.comap fRing
    have hPK_ne : P_K ≠ ⊥ := by
      intro h0
      have _ : Finite (𝓞 L ⧸ u.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient u.ne_bot
      let n := Nat.card (𝓞 L ⧸ u.asIdeal)
      have hn_pos : 0 < n := Nat.card_pos
      have hn_mem : (n : 𝓞 L) ∈ u.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← nsmul_one]
        exact card_nsmul_eq_zero'
      have hn_in : (n : 𝓞 K) ∈ P_K := by
        change fRing (n : 𝓞 K) ∈ u.asIdeal
        rwa [map_natCast]
      rw [h0, Ideal.mem_bot] at hn_in
      exact Nat.cast_ne_zero.mpr hn_pos.ne' hn_in
    FinitePlace.equivHeightOneSpectrum.symm ⟨P_K, hPK_prime, hPK_ne⟩
  let cNat : FinitePlace K → ℕ := fun p =>
    ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors (p.maximalIdeal.asIdeal.map fRing)).toFinset,
      P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K)
  have hc_le : ∀ p : FinitePlace K, cNat p ≤ Module.finrank K L := fun p =>
    sum_ramification_inertia_le_finrank p.maximalIdeal
  have hSK_fin : (Function.mulSupport fun w : FinitePlace K => w x).Finite := FinitePlace.hasFiniteMulSupport hx_ne
  have hSL_fin : (Function.mulSupport fun w : FinitePlace L => w (algebraMap K L x)).Finite :=
    FinitePlace.hasFiniteMulSupport hxL_ne
  let SK : Finset (FinitePlace K) := hSK_fin.toFinset
  let SL : Finset (FinitePlace L) := hSL_fin.toFinset
  have hbelow_maps : ∀ wL ∈ SL, below wL ∈ SK := by
    intro wL hwL
    dsimp only [SL, SK] at hwL ⊢
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport] at hwL ⊢
    intro h1
    apply hwL
    let u := FinitePlace.equivHeightOneSpectrum wL
    let v' := FinitePlace.equivHeightOneSpectrum (below wL)
    have _ : u.asIdeal.LiesOver v'.asIdeal := ⟨by simp [v', below, u]; rfl⟩
    have hval := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap v' u x
    have hwL_eq : FinitePlace.equivHeightOneSpectrum.symm u = wL := Equiv.symm_apply_apply _ _
    have hvp_eq : FinitePlace.equivHeightOneSpectrum.symm v' = below wL := Equiv.symm_apply_apply _ _
    rw [hwL_eq, hvp_eq, h1, one_pow] at hval
    exact hval
  have hfinL_eq : ∑ᶠ wL : FinitePlace L, finWeight L * Real.log (wL (algebraMap K L x)) =
      ∑ p ∈ SK, ((cNat p : ℝ) / (Module.finrank K L : ℝ)) * (finWeight K * Real.log (p x)) := by
    have hsubL : Function.support (fun wL : FinitePlace L => finWeight L * Real.log (wL (algebraMap K L x))) ⊆ (SL : Set (FinitePlace L)) := by
      intro wL hwL
      rw [Function.mem_support] at hwL
      rw [Finset.mem_coe]; dsimp only [SL]
      rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
      exact fun h1 => hwL (by rw [h1, Real.log_one, mul_zero])
    rw [finsum_eq_sum_of_support_subset _ hsubL]
    rw [← Finset.sum_fiberwise_of_maps_to hbelow_maps]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_ne1 : p x ≠ 1 := by
      dsimp only [SK] at hp
      exact (Set.Finite.mem_toFinset _).mp hp
    let I_p := p.maximalIdeal.asIdeal.map fRing
    let facP := (UniqueFactorizationMonoid.normalizedFactors I_p).toFinset
    have hbij : ∑ wL ∈ SL.filter (fun wL => below wL = p), finWeight L * Real.log (wL (algebraMap K L x)) =
        ∑ P ∈ facP, finWeight L * ((P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) : ℕ) : ℝ) * Real.log (p x) := by
      refine Finset.sum_nbij (fun wL => wL.maximalIdeal.asIdeal) ?_ ?_ ?_ ?_
      · intro wL hwL
        have hbel : below wL = p := (Finset.mem_filter.mp hwL).2
        have hcomap : wL.maximalIdeal.asIdeal.comap fRing = p.maximalIdeal.asIdeal := by
          have := congrArg (fun q : FinitePlace K => (FinitePlace.equivHeightOneSpectrum q).asIdeal) hbel
          simpa [below] using this
        have _ : wL.maximalIdeal.asIdeal.LiesOver p.maximalIdeal.asIdeal := ⟨hcomap.symm⟩
        have _ : p.maximalIdeal.asIdeal.IsMaximal := p.maximalIdeal.isMaximal
        rw [Multiset.mem_toFinset]
        have hmem_ov : wL.maximalIdeal.asIdeal ∈ p.maximalIdeal.asIdeal.primesOver (𝓞 L) :=
          ⟨wL.maximalIdeal.isPrime, ⟨hcomap.symm⟩⟩
        exact (Ideal.mem_primesOver_iff_mem_normalizedFactors (𝓞 L) p.maximalIdeal.ne_bot).mp hmem_ov
      · intro w₁ _ w₂ _ heq
        exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext heq)
      · intro P hP
        have hPm : P ∈ UniqueFactorizationMonoid.normalizedFactors I_p := Multiset.mem_toFinset.mp (Finset.mem_coe.mp hP)
        have _ : p.maximalIdeal.asIdeal.IsMaximal := p.maximalIdeal.isMaximal
        have hmem_ov := (Ideal.mem_primesOver_iff_mem_normalizedFactors (𝓞 L) p.maximalIdeal.ne_bot).mpr hPm
        have hP_prime : P.IsPrime := hmem_ov.1
        have hP_over : P.LiesOver p.maximalIdeal.asIdeal := hmem_ov.2
        have hP_ne : P ≠ ⊥ := (UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (UniqueFactorizationMonoid.irreducible_of_normalized_factor P hPm)).ne_zero
        let u : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨P, hP_prime, hP_ne⟩
        let wL : FinitePlace L := FinitePlace.equivHeightOneSpectrum.symm u
        have hbel : below wL = p := by
          apply FinitePlace.equivHeightOneSpectrum.injective
          apply IsDedekindDomain.HeightOneSpectrum.ext
          simp only [below, wL, Equiv.apply_symm_apply, u]
          exact hP_over.over.symm
        have hwL_SL : wL ∈ SL := by
          dsimp only [SL]
          rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
          have hval := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap p.maximalIdeal u x
          have hpeq : FinitePlace.equivHeightOneSpectrum.symm p.maximalIdeal = p := Equiv.symm_apply_apply _ _
          rw [hpeq] at hval
          change wL (algebraMap K L x) ≠ 1
          rw [hval]
          intro hpow1
          have hef : 0 < u.asIdeal.ramificationIdx (𝓞 K) * u.asIdeal.inertiaDeg (𝓞 K) :=
            mul_pos (u.asIdeal.ramificationIdx_pos (𝓞 K)) (u.asIdeal.inertiaDeg_pos (𝓞 K))
          have hpx_pos : 0 < p x := FinitePlace.pos_iff.mpr hx_ne
          have h1 : p x = 1 := by
            rcases lt_trichotomy (p x) 1 with hlt | heq | hgt
            · exact absurd hpow1 (ne_of_lt (pow_lt_one₀ hpx_pos.le hlt hef.ne'))
            · exact heq
            · exact absurd hpow1 (ne_of_gt (one_lt_pow₀ hgt hef.ne'))
          exact hp_ne1 h1
        refine ⟨wL, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hwL_SL, hbel⟩), ?_⟩
        dsimp only
        rw [← FinitePlace.equivHeightOneSpectrum_apply]
        simp [wL, u]
      · intro wL hwL
        have hbel : below wL = p := (Finset.mem_filter.mp hwL).2
        have hcomap : wL.maximalIdeal.asIdeal.comap fRing = p.maximalIdeal.asIdeal := by
          have := congrArg (fun q : FinitePlace K => (FinitePlace.equivHeightOneSpectrum q).asIdeal) hbel
          simpa [below] using this
        have _ : wL.maximalIdeal.asIdeal.LiesOver p.maximalIdeal.asIdeal := ⟨hcomap.symm⟩
        have hval := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap p.maximalIdeal wL.maximalIdeal x
        have hpeq : FinitePlace.equivHeightOneSpectrum.symm p.maximalIdeal = p := Equiv.symm_apply_apply _ _
        have hweq : FinitePlace.equivHeightOneSpectrum.symm wL.maximalIdeal = wL := Equiv.symm_apply_apply _ _
        rw [hpeq, hweq] at hval
        rw [hval, Real.log_pow]; ring
    rw [hbij]
    have hdegL : finWeight L = finWeight K / (Module.finrank K L : ℝ) := by
      unfold finWeight Kdeg
      have hdeg : (Module.finrank ℚ L : ℝ) = (Module.finrank ℚ K : ℝ) * (Module.finrank K L : ℝ) := by
        exact_mod_cast (Module.finrank_mul_finrank ℚ K L).symm
      rw [hdeg, div_div]
    rw [hdegL]
    have hpull : ∑ P ∈ facP, finWeight K / (Module.finrank K L : ℝ) *
        ((P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) : ℕ) : ℝ) * Real.log (p x) =
        ((∑ P ∈ facP, (P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) : ℕ) : ℕ) : ℝ) /
          (Module.finrank K L : ℝ) * (finWeight K * Real.log (p x)) := by
      push_cast [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun P _ => by ring
    exact hpull
  have hfinK_eq : ∑ᶠ p : FinitePlace K, finWeight K * Real.log (p x) =
      ∑ p ∈ SK, finWeight K * Real.log (p x) := by
    refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
    rw [Function.mem_support] at hp
    rw [Finset.mem_coe]; dsimp only [SK]
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
    exact fun h1 => hp (by rw [h1, Real.log_one, mul_zero])
  rw [hinf_eq, hfinL_eq] at hpfL
  rw [hfinK_eq] at hpfK
  have hdiff : ∑ p ∈ SK, (1 - (cNat p : ℝ) / (Module.finrank K L : ℝ)) * (finWeight K * (-Real.log (p x))) = 0 := by
    have hsub : ∑ p ∈ SK, ((cNat p : ℝ) / (Module.finrank K L : ℝ)) * (finWeight K * Real.log (p x)) -
        ∑ p ∈ SK, finWeight K * Real.log (p x) = 0 := by linarith
    rw [← Finset.sum_sub_distrib] at hsub
    rw [← hsub]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hterm_nn : ∀ p ∈ SK, 0 ≤ (1 - (cNat p : ℝ) / (Module.finrank K L : ℝ)) * (finWeight K * (-Real.log (p x))) := by
    intro p _
    have h1 : (cNat p : ℝ) / (Module.finrank K L : ℝ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr Module.finrank_pos)]
      exact_mod_cast hc_le p
    have hle1 : p x ≤ 1 := by
      rw [← FinitePlace.norm_embedding_eq]; exact FinitePlace.norm_le_one K p.maximalIdeal a
    have hlog_np : Real.log (p x) ≤ 0 := Real.log_nonpos (FinitePlace.pos_iff.mpr hx_ne).le hle1
    have hfw : 0 ≤ finWeight K := finWeight_nonneg K
    exact mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg hfw (neg_nonneg.mpr hlog_np))
  let wv := FinitePlace.equivHeightOneSpectrum.symm v
  have hwv_max : wv.maximalIdeal = v := by
    rw [← FinitePlace.equivHeightOneSpectrum_apply]
    exact Equiv.apply_symm_apply _ _
  have hwv_lt1 : wv x < 1 := by
    rw [← FinitePlace.norm_embedding_eq, hwv_max]
    exact (FinitePlace.norm_lt_one_iff_mem K v a).mpr ha_mem
  have hwv_SK : wv ∈ SK := by
    dsimp only [SK]
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
    exact ne_of_lt hwv_lt1
  have hwv_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff wv hwv_SK
  have hlog_neg : 0 < -Real.log (wv x) := neg_pos.mpr (Real.log_neg (FinitePlace.pos_iff.mpr hx_ne) hwv_lt1)
  have hfac_pos : 0 < finWeight K * (-Real.log (wv x)) := mul_pos (finWeight_pos K) hlog_neg
  have hc_eq_R : 1 - (cNat wv : ℝ) / (Module.finrank K L : ℝ) = 0 :=
    (mul_eq_zero.mp hwv_zero).resolve_right hfac_pos.ne'
  have hc_eq_R2 : (cNat wv : ℝ) = (Module.finrank K L : ℝ) := by
    have hpos : (0 : ℝ) < (Module.finrank K L : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    have h1 : (cNat wv : ℝ) / (Module.finrank K L : ℝ) = 1 := by linarith
    exact (div_eq_one_iff_eq hpos.ne').mp h1
  have hc_eq : cNat wv = Module.finrank K L := by exact_mod_cast hc_eq_R2
  simpa [cNat, hwv_max, I, fRing] using hc_eq

/-- **Base-Field Invariance (`DB_L(M) = DB_K(M)`)**:
For every finite extension of number fields `L / K` and every full tuple `M : ι → Mat_D(K)`
(`D ≥ 1`), the adelic operator-capacity height is unchanged by base change to `L`. -/
theorem DB_map_eq {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M) :
    DB (fun i => (M i).map (algebraMap K L)) = DB M := by
  classical
  let fRing : 𝓞 K →+* 𝓞 L := algebraMap (𝓞 K) (𝓞 L)
  let ML : ι → Matrix (Fin D) (Fin D) L := fun i => (M i).map (algebraMap K L)
  have hML_full : IsFull ML := isFull_map_of_finiteDimensional hfull
  -- 1. Infinite places match!
  have harch : ∑ w : InfinitePlace L, infWeight w * Real.log (qArch w ML) =
      ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : InfinitePlace L => w.comap (algebraMap K L))
      (t := (Finset.univ : Finset (InfinitePlace K))) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hterm : ∀ w ∈ Finset.univ.filter (fun w : InfinitePlace L => w.comap (algebraMap K L) = v),
        infWeight w * Real.log (qArch w ML) = infWeight w * Real.log (qArch v M) := by
      intro w hw
      have hcomap : w.comap (algebraMap K L) = v := (Finset.mem_filter.mp hw).2
      have _ : w.LiesOver v := ⟨congrArg Subtype.val hcomap⟩
      rw [qArch_map_eq v w M]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_infWeight_placesOver_eq v]
  let below : FinitePlace L → FinitePlace K := fun wL =>
    let u := FinitePlace.equivHeightOneSpectrum wL
    let P_K : Ideal (𝓞 K) := u.asIdeal.comap fRing
    have hPK_prime : P_K.IsPrime := Ideal.IsPrime.comap fRing
    have hPK_ne : P_K ≠ ⊥ := by
      intro h0
      have _ : Finite (𝓞 L ⧸ u.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient u.ne_bot
      let n := Nat.card (𝓞 L ⧸ u.asIdeal)
      have hn_mem : (n : 𝓞 L) ∈ u.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← nsmul_one]
        exact card_nsmul_eq_zero'
      have hn_in : (n : 𝓞 K) ∈ P_K := by
        change fRing (n : 𝓞 K) ∈ u.asIdeal; rwa [map_natCast]
      rw [h0, Ideal.mem_bot] at hn_in
      exact Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓞 L ⧸ u.asIdeal)).ne' hn_in
    FinitePlace.equivHeightOneSpectrum.symm ⟨P_K, hPK_prime, hPK_ne⟩
  have hfiber_sum : ∀ p : FinitePlace K,
      ∑' (wL : { wL : FinitePlace L // below wL = p }), finWeight L * Real.log (qFin wL.1 ML) =
        finWeight K * Real.log (qFin p M) := by
    intro p
    let I_p := p.maximalIdeal.asIdeal.map fRing
    let facP := (UniqueFactorizationMonoid.normalizedFactors I_p).toFinset
    let eFib : { wL : FinitePlace L // below wL = p } ≃ facP :=
      { toFun := fun wL => ⟨wL.1.maximalIdeal.asIdeal, by
          have hcomap : wL.1.maximalIdeal.asIdeal.comap fRing = p.maximalIdeal.asIdeal := by
            have := congrArg (fun q : FinitePlace K => (FinitePlace.equivHeightOneSpectrum q).asIdeal) wL.2
            simpa [below] using this
          have _ : wL.1.maximalIdeal.asIdeal.LiesOver p.maximalIdeal.asIdeal := ⟨hcomap.symm⟩
          have _ : p.maximalIdeal.asIdeal.IsMaximal := p.maximalIdeal.isMaximal
          rw [Multiset.mem_toFinset]
          exact (Ideal.mem_primesOver_iff_mem_normalizedFactors (𝓞 L) p.maximalIdeal.ne_bot).mp
            ⟨wL.1.maximalIdeal.isPrime, ⟨hcomap.symm⟩⟩⟩
        invFun := fun P =>
          let hPm := Multiset.mem_toFinset.mp P.2
          have _ : p.maximalIdeal.asIdeal.IsMaximal := p.maximalIdeal.isMaximal
          let hmem_ov := (Ideal.mem_primesOver_iff_mem_normalizedFactors (𝓞 L) p.maximalIdeal.ne_bot).mpr hPm
          let hP_ne : P.1 ≠ ⊥ := (UniqueFactorizationMonoid.irreducible_iff_prime.mp
            (UniqueFactorizationMonoid.irreducible_of_normalized_factor P.1 hPm)).ne_zero
          let u : IsDedekindDomain.HeightOneSpectrum (𝓞 L) := ⟨P.1, hmem_ov.1, hP_ne⟩
          ⟨FinitePlace.equivHeightOneSpectrum.symm u, by
            apply FinitePlace.equivHeightOneSpectrum.injective
            apply IsDedekindDomain.HeightOneSpectrum.ext
            simp only [below, Equiv.apply_symm_apply, u]
            exact hmem_ov.2.over.symm⟩
        left_inv := fun wL => Subtype.ext (by
          apply FinitePlace.maximalIdeal_injective
          apply IsDedekindDomain.HeightOneSpectrum.ext
          change (FinitePlace.equivHeightOneSpectrum (FinitePlace.equivHeightOneSpectrum.symm _)).asIdeal = _
          rw [Equiv.apply_symm_apply])
        right_inv := fun P => Subtype.ext (by
          change (FinitePlace.equivHeightOneSpectrum (FinitePlace.equivHeightOneSpectrum.symm _)).asIdeal = _
          rw [Equiv.apply_symm_apply]) }
    rw [← eFib.symm.tsum_eq (fun wL : { wL : FinitePlace L // below wL = p } => finWeight L * Real.log (qFin wL.1 ML))]
    rw [tsum_fintype, Finset.univ_eq_attach]
    have hterm : ∀ P : facP,
        finWeight L * Real.log (qFin (eFib.symm P).1 ML) =
          finWeight L * ((P.1.ramificationIdx (𝓞 K) * P.1.inertiaDeg (𝓞 K) : ℕ) : ℝ) *
            Real.log (qFin p M) := by
      intro P
      let wL := (eFib.symm P).1
      have hbel : below wL = p := (eFib.symm P).2
      have hmax_eq : wL.maximalIdeal.asIdeal = P.1 := by
        rw [← FinitePlace.equivHeightOneSpectrum_apply]; simp [wL, eFib]
      have hcomap : wL.maximalIdeal.asIdeal.comap fRing = p.maximalIdeal.asIdeal := by
        have := congrArg (fun q : FinitePlace K => (FinitePlace.equivHeightOneSpectrum q).asIdeal) hbel
        simpa [below] using this
      have _ : wL.maximalIdeal.asIdeal.LiesOver p.maximalIdeal.asIdeal := ⟨hcomap.symm⟩
      have hq := qFin_map_eq hD p.maximalIdeal wL.maximalIdeal hfull
      have hpeq : FinitePlace.equivHeightOneSpectrum.symm p.maximalIdeal = p := Equiv.symm_apply_apply _ _
      have hweq : FinitePlace.equivHeightOneSpectrum.symm wL.maximalIdeal = wL := Equiv.symm_apply_apply _ _
      rw [hpeq, hweq] at hq
      change finWeight L * Real.log (qFin wL ML) = _
      rw [hq, hmax_eq, Real.log_pow]; ring
    simp_rw [hterm]
    rw [Finset.sum_attach (s := facP)
      (f := fun P : Ideal (𝓞 L) => finWeight L * ((P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) : ℕ) : ℝ) *
        Real.log (qFin p M))]
    have hpull : ∑ P ∈ facP, finWeight L * ((P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) : ℕ) : ℝ) *
        Real.log (qFin p M) =
        finWeight L * ((∑ P ∈ facP, P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) : ℕ) : ℝ) *
          Real.log (qFin p M) := by
      push_cast [Finset.mul_sum, Finset.sum_mul]; rfl
    rw [hpull, sum_ramification_inertia_eq_finrank_nf p.maximalIdeal]
    unfold finWeight Kdeg
    have hdeg : (Module.finrank ℚ L : ℝ) = (Module.finrank ℚ K : ℝ) * (Module.finrank K L : ℝ) := by
      exact_mod_cast (Module.finrank_mul_finrank ℚ K L).symm
    have hKL_ne : (Module.finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    rw [hdeg]; field_simp [hKL_ne]
  have hfin : ∑' wL : FinitePlace L, finWeight L * Real.log (qFin wL ML) =
      ∑' p : FinitePlace K, finWeight K * Real.log (qFin p M) := by
    have hsumL := summable_finWeight_log_qFin hD hML_full
    have hfib := hsumL.hasSum.tsum_fiberwise below
    rw [← hfib.tsum_eq]
    congr 1
    funext p
    exact hfiber_sum p
  unfold DB
  rw [harch, hfin]

end BaseFieldInvariance

/-! ## Section 5: Exact Direct-Sum Additivity (`DB(A ⊕ B) = DB(A) + DB(B)`) -/

section DirectSumExactAdditivity

variable {K : Type} [Field K] [NumberField K]

/-- Local non-archimedean exact multiplicativity for direct sums (`q_w(A ⊕ B)^D = q_w(A)^D₁ * q_w(B)^D₂`). -/
theorem qFin_directSum_eq {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    {ι : Type*} [Fintype ι] (w : FinitePlace K)
    {A : ι → Matrix (Fin D₁) (Fin D₁) K} {B : ι → Matrix (Fin D₂) (Fin D₂) K}
    (hA : IsFull A) (hB : IsFull B) :
    (qFin w (fun i => blockSplitMatrix h (A i) 0 (B i))) ^ D =
      (qFin w A) ^ D₁ * (qFin w B) ^ D₂ := by
  classical
  have hD : 1 ≤ D := by omega
  obtain ⟨P₁, Q₁, hP₁, hQ₁, hA_int, hA_q1⟩ := exists_local_normal_form hD₁ w hA
  obtain ⟨P₂, Q₂, hP₂, hQ₂, hB_int, hB_q1⟩ := exists_local_normal_form hD₂ w hB
  let A' : ι → Matrix (Fin D₁) (Fin D₁) K := fun i => P₁ * A i * Q₁
  let B' : ι → Matrix (Fin D₂) (Fin D₂) K := fun i => P₂ * B i * Q₂
  -- Verify `reduceTuple w A'` and `reduceTuple w B'` are full via `qFin = 1`?
  -- Better: use `exists_local_normal_form` directly! Notice we already proved `qFin = 1` implies full reduction,
  -- OR even better: factor out `isFull_reduceTuple_of_qFin_eq_one`! Here `qFin w (A' ⊕ B') ≤ 1` directly by
  -- testing `H = 1, G = 1`, AND `qFin w (A' ⊕ B') ≥ 1` follows immediately from `nonarch_block_lower_bound` (used in `DB_blockSplitMatrix_ge`)!
  -- WAIT A SECOND!! We don't even need full reduction of `A' ⊕ B'`!!
  -- Because `qFin w (A' ⊕ B') ≤ 1` (since `A' ⊕ B'` is `w`-integral!), AND `qFin w (A' ⊕ B') ^ D ≥ qFin w A' ^ D₁ * qFin w B' ^ D₂ = 1 * 1 = 1`!!
  let M : ι → Matrix (Fin D) (Fin D) K := fun i => blockSplitMatrix h (A i) 0 (B i)
  let M' : ι → Matrix (Fin D) (Fin D) K := fun i => blockSplitMatrix h (A' i) 0 (B' i)
  let P : Matrix (Fin D) (Fin D) K := blockSplitMatrix h P₁ 0 P₂
  let Q : Matrix (Fin D) (Fin D) K := blockSplitMatrix h Q₁ 0 Q₂
  have hP : IsUnit P.det := by rw [blockSplitMatrix_det]; exact hP₁.mul hP₂
  have hQ : IsUnit Q.det := by rw [blockSplitMatrix_det]; exact hQ₁.mul hQ₂
  have hPMQ : ∀ i, P * M i * Q = M' i := fun i => by
    simp only [P, Q, M, M', A', B', blockSplitMatrix_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  -- Upper bound `qFin w M' ≤ 1` since `M'` is `w`-integral!
  have hM'_int : ∀ i r c, w (M' i r c) ≤ 1 := by
    intro i r c
    obtain ⟨sr, rfl⟩ : ∃ sr, blockSplitEquiv h sr = r := ⟨(blockSplitEquiv h).symm r, (blockSplitEquiv h).apply_symm_apply r⟩
    obtain ⟨sc, rfl⟩ : ∃ sc, blockSplitEquiv h sc = c := ⟨(blockSplitEquiv h).symm c, (blockSplitEquiv h).apply_symm_apply c⟩
    dsimp only [M']
    cases sr with
    | inl r₁ =>
      cases sc with
      | inl c₁ => rw [blockSplitMatrix_apply_inl_inl]; exact hA_int i r₁ c₁
      | inr c₂ => rw [blockSplitMatrix_apply_inl_inr]; simp
    | inr r₂ =>
      cases sc with
      | inl c₁ => rw [blockSplitMatrix_apply_inr_inl]; simp
      | inr c₂ => rw [blockSplitMatrix_apply_inr_inr]; exact hB_int i r₂ c₂
  have hM'_le1 : qFin w M' ≤ 1 := by
    have h1 := qFin_le w M' (NonArchExt.trivial K w) (H := 1) (G := 1)
      (by rw [Matrix.det_one]; exact isUnit_one) (by rw [Matrix.det_one]; exact isUnit_one)
    have hobj : finObj w M' (NonArchExt.trivial K w) 1 1 ≤ 1 := by
      unfold finObj
      rw [Matrix.det_one, mul_one, map_one, Real.one_rpow, mul_one, tupleMaxEntry_le_iff _ _ zero_le_one]
      intro i r c
      have h1M : ((1 : Matrix (Fin D) (Fin D) K) * (M' i).map (RingHom.id K) * 1) = M' i := by ext p q; simp
      change w (((1 : Matrix (Fin D) (Fin D) K) * (M' i).map (RingHom.id K) * (1 : Matrix (Fin D) (Fin D) K)) r c) ≤ 1
      rw [h1M]; exact hM'_int i r c
    exact h1.trans hobj
  -- Convert `qFin w M' ≤ 1` to `qFin w M ^ D ≤ qFin w A ^ D₁ * qFin w B ^ D₂` via `qFin_mul_mul`!
  have hA_mul := qFin_mul_mul w A hP₁ hQ₁
  change qFin w A' = qFin w A * (w (P₁.det * Q₁.det)) ^ ((1 : ℝ) / (D₁ : ℝ)) at hA_mul
  rw [hA_q1] at hA_mul
  have hB_mul := qFin_mul_mul w B hP₂ hQ₂
  change qFin w B' = qFin w B * (w (P₂.det * Q₂.det)) ^ ((1 : ℝ) / (D₂ : ℝ)) at hB_mul
  rw [hB_q1] at hB_mul
  have hM_mul := qFin_mul_mul w M hP hQ
  have hM_eq : (fun i => P * M i * Q) = M' := funext hPMQ
  rw [hM_eq] at hM_mul
  have hP1Q1_pos : 0 < w (P₁.det * Q₁.det) := FinitePlace.pos_iff.mpr (mul_ne_zero hP₁.ne_zero hQ₁.ne_zero)
  have hP2Q2_pos : 0 < w (P₂.det * Q₂.det) := FinitePlace.pos_iff.mpr (mul_ne_zero hP₂.ne_zero hQ₂.ne_zero)
  have hPQ_det : w (P.det * Q.det) = w (P₁.det * Q₁.det) * w (P₂.det * Q₂.det) := by
    simp only [P, Q, blockSplitMatrix_det]
    rw [show P₁.det * P₂.det * (Q₁.det * Q₂.det) = (P₁.det * Q₁.det) * (P₂.det * Q₂.det) by ring, map_mul]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD₂_pos : (0 : ℝ) < (D₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_pow : (qFin w A) ^ D₁ * w (P₁.det * Q₁.det) = 1 := by
    have h1 := congrArg (· ^ D₁) hA_mul
    rw [one_pow, mul_pow, ← Real.rpow_natCast (w (P₁.det * Q₁.det) ^ ((1 : ℝ) / (D₁ : ℝ))) D₁,
      ← Real.rpow_mul hP1Q1_pos.le, one_div, inv_mul_cancel₀ hD₁_pos.ne', Real.rpow_one] at h1
    exact h1.symm
  have hB_pow : (qFin w B) ^ D₂ * w (P₂.det * Q₂.det) = 1 := by
    have h1 := congrArg (· ^ D₂) hB_mul
    rw [one_pow, mul_pow, ← Real.rpow_natCast (w (P₂.det * Q₂.det) ^ ((1 : ℝ) / (D₂ : ℝ))) D₂,
      ← Real.rpow_mul hP2Q2_pos.le, one_div, inv_mul_cancel₀ hD₂_pos.ne', Real.rpow_one] at h1
    exact h1.symm
  have hM_pow : (qFin w M') ^ D = (qFin w M) ^ D * (w (P₁.det * Q₁.det) * w (P₂.det * Q₂.det)) := by
    have hPQ_pos : 0 < w (P.det * Q.det) := by rw [hPQ_det]; exact mul_pos hP1Q1_pos hP2Q2_pos
    rw [hM_mul, mul_pow, ← Real.rpow_natCast (w (P.det * Q.det) ^ ((1 : ℝ) / (D : ℝ))) D,
      ← Real.rpow_mul hPQ_pos.le, one_div, inv_mul_cancel₀ hD_pos.ne', Real.rpow_one, hPQ_det]
  have hM_full : IsFull M := isFull_blockSplitMatrix h hA hB
  have hM'_full : IsFull M' := hM_eq ▸ isFull_mul_mul hP hQ hM_full
  have hM'_pos : 0 < qFin w M' := qFin_pos hD hM'_full w
  have hub : (qFin w M) ^ D ≤ (qFin w A) ^ D₁ * (qFin w B) ^ D₂ := by
    have hpow_le : (qFin w M') ^ D ≤ 1 := pow_le_one₀ hM'_pos.le hM'_le1
    rw [hM_pow] at hpow_le
    have hprod_eq : ((qFin w A) ^ D₁ * (qFin w B) ^ D₂) * (w (P₁.det * Q₁.det) * w (P₂.det * Q₂.det)) = 1 := by
      calc ((qFin w A) ^ D₁ * (qFin w B) ^ D₂) * (w (P₁.det * Q₁.det) * w (P₂.det * Q₂.det))
          = ((qFin w A) ^ D₁ * w (P₁.det * Q₁.det)) * ((qFin w B) ^ D₂ * w (P₂.det * Q₂.det)) := by ring
        _ = 1 * 1 := by rw [hA_pow, hB_pow]
        _ = 1 := one_mul 1
    exact le_of_mul_le_mul_right (hpow_le.trans_eq hprod_eq.symm) (mul_pos hP1Q1_pos hP2Q2_pos)
  -- Reverse inequality via `nonarch_block_lower_bound`!
  have hlb : (qFin w A) ^ D₁ * (qFin w B) ^ D₂ ≤ (qFin w M) ^ D := by
    have hqA := qFin_pos hD₁ hA w
    have hqB := qFin_pos hD₂ hB w
    have hqM := qFin_pos hD hM_full w
    suffices hle : qFin w A ^ ((D₁ : ℝ) / D) * qFin w B ^ ((D₂ : ℝ) / D) ≤ qFin w M by
      have hpow := pow_le_pow_left₀ (by positivity) hle D
      rw [mul_pow, ← Real.rpow_natCast _ D, ← Real.rpow_natCast _ D,
        ← Real.rpow_mul hqA.le, ← Real.rpow_mul hqB.le,
        div_mul_cancel₀ _ hD_pos.ne', div_mul_cancel₀ _ hD_pos.ne',
        Real.rpow_natCast, Real.rpow_natCast] at hpow
      exact hpow
    refine (le_qFin_iff w M _).mpr fun e H G hH hG => ?_
    unfold finObj
    have hMmap : ∀ i, (M i).map e.emb =
        blockSplitMatrix h ((A i).map e.emb) 0 ((B i).map e.emb) := fun i => by
      ext r c
      obtain ⟨sr, rfl⟩ : ∃ sr, blockSplitEquiv h sr = r := ⟨(blockSplitEquiv h).symm r, (blockSplitEquiv h).apply_symm_apply r⟩
      obtain ⟨sc, rfl⟩ : ∃ sc, blockSplitEquiv h sc = c := ⟨(blockSplitEquiv h).symm c, (blockSplitEquiv h).apply_symm_apply c⟩
      cases sr <;> cases sc <;>
        simp only [M, Matrix.map_apply, Matrix.zero_apply, map_zero,
          blockSplitMatrix_apply_inl_inl, blockSplitMatrix_apply_inl_inr,
          blockSplitMatrix_apply_inr_inl, blockSplitMatrix_apply_inr_inr]
    obtain ⟨G₁, H₁, G₂, H₂, hG₁, hH₁, hG₂, hH₂, hdet_eq, hmax1, hmax2⟩ :=
      nonarch_block_lower_bound h e.nonarch (fun i => (A i).map e.emb) (fun _ => 0)
        (fun i => (B i).map e.emb) hG hH
    have ht1 : tupleMaxEntry e.absVal (fun i => H₁ * (A i).map e.emb * G₁) ≤
        tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G) := by
      rw [tupleMaxEntry_le_iff _ _ (tupleMaxEntry_nonneg _ _)]
      intro i p q
      exact (entry_le_maxEntryNorm e.absVal _ p q).trans ((hmax1 i).trans
        (by rw [← hMmap i]; exact maxEntryNorm_le_tupleMaxEntry e.absVal (fun j => H * (M j).map e.emb * G) i))
    have ht2 : tupleMaxEntry e.absVal (fun i => H₂ * (B i).map e.emb * G₂) ≤
        tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G) := by
      rw [tupleMaxEntry_le_iff _ _ (tupleMaxEntry_nonneg _ _)]
      intro i p q
      exact (entry_le_maxEntryNorm e.absVal _ p q).trans ((hmax2 i).trans
        (by rw [← hMmap i]; exact maxEntryNorm_le_tupleMaxEntry e.absVal (fun j => H * (M j).map e.emb * G) i))
    have hA_obj : qFin w A ≤ finObj w A e H₁ G₁ := qFin_le w A e hH₁ hG₁
    have hB_obj : qFin w B ≤ finObj w B e H₂ G₂ := qFin_le w B e hH₂ hG₂
    have h1_pos : 0 < e.absVal (H₁.det * G₁.det) := e.absVal.pos (mul_ne_zero hH₁.ne_zero hG₁.ne_zero)
    have h2_pos : 0 < e.absVal (H₂.det * G₂.det) := e.absVal.pos (mul_ne_zero hH₂.ne_zero hG₂.ne_zero)
    have hm_pos : 0 < e.absVal (H.det * G.det) := e.absVal.pos (mul_ne_zero hH.ne_zero hG.ne_zero)
    set tM := tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G)
    have hA_le : qFin w A ≤ tM * (e.absVal (H₁.det * G₁.det)) ^ (-(1 : ℝ) / (D₁ : ℝ)) :=
      hA_obj.trans (mul_le_mul_of_nonneg_right ht1 (Real.rpow_nonneg h1_pos.le _))
    have hB_le : qFin w B ≤ tM * (e.absVal (H₂.det * G₂.det)) ^ (-(1 : ℝ) / (D₂ : ℝ)) :=
      hB_obj.trans (mul_le_mul_of_nonneg_right ht2 (Real.rpow_nonneg h2_pos.le _))
    have htM_pos : 0 < tM := by
      by_contra hle0; push Not at hle0
      have ht0 : tM = 0 := le_antisymm hle0 (tupleMaxEntry_nonneg _ _)
      rw [ht0, zero_mul] at hA_le; linarith
    have hsumD : (D₁ : ℝ) / (D : ℝ) + (D₂ : ℝ) / (D : ℝ) = 1 := by
      rw [← add_div, show (D₁ : ℝ) + (D₂ : ℝ) = (D : ℝ) by exact_mod_cast h, div_self hD_pos.ne']
    have hrA := Real.rpow_le_rpow hqA.le hA_le (by positivity : (0 : ℝ) ≤ (D₁ : ℝ) / (D : ℝ))
    have hrB := Real.rpow_le_rpow hqB.le hB_le (by positivity : (0 : ℝ) ≤ (D₂ : ℝ) / (D : ℝ))
    calc qFin w A ^ ((D₁ : ℝ) / D) * qFin w B ^ ((D₂ : ℝ) / D)
        ≤ (tM * (e.absVal (H₁.det * G₁.det)) ^ (-(1 : ℝ) / (D₁ : ℝ))) ^ ((D₁ : ℝ) / D) *
          (tM * (e.absVal (H₂.det * G₂.det)) ^ (-(1 : ℝ) / (D₂ : ℝ))) ^ ((D₂ : ℝ) / D) :=
            mul_le_mul hrA hrB (Real.rpow_nonneg hqB.le _) (Real.rpow_nonneg (by positivity) _)
      _ = tM * (e.absVal (H.det * G.det)) ^ (-(1 : ℝ) / D) := by
          rw [Real.mul_rpow htM_pos.le (Real.rpow_nonneg h1_pos.le _),
            Real.mul_rpow htM_pos.le (Real.rpow_nonneg h2_pos.le _),
            ← Real.rpow_mul h1_pos.le, ← Real.rpow_mul h2_pos.le]
          have he1 : -(1 : ℝ) / (D₁ : ℝ) * ((D₁ : ℝ) / (D : ℝ)) = -(1 : ℝ) / (D : ℝ) := by field_simp [hD₁_pos.ne', hD_pos.ne']
          have he2 : -(1 : ℝ) / (D₂ : ℝ) * ((D₂ : ℝ) / (D : ℝ)) = -(1 : ℝ) / (D : ℝ) := by field_simp [hD₂_pos.ne', hD_pos.ne']
          rw [he1, he2]
          calc tM ^ ((D₁ : ℝ) / D) * e.absVal (H₁.det * G₁.det) ^ (-(1 : ℝ) / D) *
                (tM ^ ((D₂ : ℝ) / D) * e.absVal (H₂.det * G₂.det) ^ (-(1 : ℝ) / D))
              = (tM ^ ((D₁ : ℝ) / D) * tM ^ ((D₂ : ℝ) / D)) *
                (e.absVal (H₁.det * G₁.det) ^ (-(1 : ℝ) / D) * e.absVal (H₂.det * G₂.det) ^ (-(1 : ℝ) / D)) := by ring
            _ = tM ^ ((D₁ : ℝ) / D + (D₂ : ℝ) / D) *
                (e.absVal (H₁.det * G₁.det) * e.absVal (H₂.det * G₂.det)) ^ (-(1 : ℝ) / D) := by
                rw [← Real.rpow_add htM_pos, ← Real.mul_rpow h1_pos.le h2_pos.le]
            _ = tM * (e.absVal (H.det * G.det)) ^ (-(1 : ℝ) / D) := by
                rw [hsumD, Real.rpow_one, hdet_eq]
  exact le_antisymm hub hlb

/-- Local archimedean upper bound for direct sums: `q_v(A ⊕ B)^D ≤ q_v(A)^D₁ * q_v(B)^D₂`. -/
lemma qArch_directSum_le {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    {ι : Type*} [Fintype ι] (v : InfinitePlace K)
    {A : ι → Matrix (Fin D₁) (Fin D₁) K} {B : ι → Matrix (Fin D₂) (Fin D₂) K}
    (hA : IsFull A) (hB : IsFull B) :
    (qArch v (fun i => blockSplitMatrix h (A i) 0 (B i))) ^ D ≤
      (qArch v A) ^ D₁ * (qArch v B) ^ D₂ := by
  have hD : 1 ≤ D := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD₂_pos : (0 : ℝ) < (D₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  let M : ι → Matrix (Fin D) (Fin D) K := fun i => blockSplitMatrix h (A i) 0 (B i)
  have hpair : ∀ (H₁ G₁ : Matrix (Fin D₁) (Fin D₁) ℂ) (H₂ G₂ : Matrix (Fin D₂) (Fin D₂) ℂ),
      IsUnit H₁.det → IsUnit G₁.det → IsUnit H₂.det → IsUnit G₂.det →
      (qArch v M) ^ D ≤ (archObj v A H₁ G₁) ^ D₁ * (archObj v B H₂ G₂) ^ D₂ := by
    intro H₁ G₁ H₂ G₂ hH₁ hG₁ hH₂ hG₂
    set S₁ := ∑ i : ι, frobNormSq (H₁ * (A i).map v.embedding * G₁)
    set S₂ := ∑ i : ι, frobNormSq (H₂ * (B i).map v.embedding * G₂)
    have hS₁_pos : 0 < S₁ := by
      have h1 := qArch_pos hD₁ hA v
      have h2 := qArch_le v A hH₁ hG₁
      unfold archObj at h2
      change qArch v A ≤ Real.sqrt (S₁ / (D₁ : ℝ)) * _ at h2
      by_contra hle0; push Not at hle0
      have hS0 : S₁ = 0 := le_antisymm hle0 (Finset.sum_nonneg fun i _ => frobNormSq_nonneg _)
      rw [hS0, zero_div, Real.sqrt_zero, zero_mul] at h2; linarith
    have hS₂_pos : 0 < S₂ := by
      have h1 := qArch_pos hD₂ hB v
      have h2 := qArch_le v B hH₂ hG₂
      unfold archObj at h2
      change qArch v B ≤ Real.sqrt (S₂ / (D₂ : ℝ)) * _ at h2
      by_contra hle0; push Not at hle0
      have hS0 : S₂ = 0 := le_antisymm hle0 (Finset.sum_nonneg fun i _ => frobNormSq_nonneg _)
      rw [hS0, zero_div, Real.sqrt_zero, zero_mul] at h2; linarith
    let c₁ : ℝ := Real.sqrt ((D₁ : ℝ) / S₁)
    let c₂ : ℝ := Real.sqrt ((D₂ : ℝ) / S₂)
    have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr (div_pos hD₁_pos hS₁_pos)
    have hc₂_pos : 0 < c₂ := Real.sqrt_pos.mpr (div_pos hD₂_pos hS₂_pos)
    let H : Matrix (Fin D) (Fin D) ℂ := blockSplitMatrix h ((c₁ : ℂ) • H₁) 0 ((c₂ : ℂ) • H₂)
    let G : Matrix (Fin D) (Fin D) ℂ := blockSplitMatrix h G₁ 0 G₂
    have hH_unit : IsUnit H.det := by
      rw [blockSplitMatrix_det, Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, Fintype.card_fin]
      refine (IsUnit.mul ?_ hH₁).mul (IsUnit.mul ?_ hH₂)
      · exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc₁_pos.ne'))
      · exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc₂_pos.ne'))
    have hG_unit : IsUnit G.det := by rw [blockSplitMatrix_det]; exact hG₁.mul hG₂
    have hM_map : ∀ i, (M i).map v.embedding = blockSplitMatrix h ((A i).map v.embedding) 0 ((B i).map v.embedding) := fun i => by
      ext r c
      obtain ⟨sr, rfl⟩ : ∃ sr, blockSplitEquiv h sr = r := ⟨(blockSplitEquiv h).symm r, (blockSplitEquiv h).apply_symm_apply r⟩
      obtain ⟨sc, rfl⟩ : ∃ sc, blockSplitEquiv h sc = c := ⟨(blockSplitEquiv h).symm c, (blockSplitEquiv h).apply_symm_apply c⟩
      cases sr <;> cases sc <;> simp [M, blockSplitMatrix_apply_inl_inl, blockSplitMatrix_apply_inl_inr,
        blockSplitMatrix_apply_inr_inl, blockSplitMatrix_apply_inr_inr]
    have hfrob_i : ∀ i, frobNormSq (H * (M i).map v.embedding * G) =
        c₁ ^ 2 * frobNormSq (H₁ * (A i).map v.embedding * G₁) +
        c₂ ^ 2 * frobNormSq (H₂ * (B i).map v.embedding * G₂) := by
      intro i
      have hprod : H * (M i).map v.embedding * G =
          blockSplitMatrix h ((c₁ : ℂ) • (H₁ * (A i).map v.embedding * G₁)) 0
            ((c₂ : ℂ) • (H₂ * (B i).map v.embedding * G₂)) := by
        rw [hM_map i]
        simp [H, G, blockSplitMatrix_mul]
      rw [hprod]
      unfold frobNormSq
      rw [← (blockSplitEquiv h).sum_comp, Fintype.sum_sum_type]
      have hrow_inl : ∀ r₁ : Fin D₁,
          ∑ c : Fin D, ‖blockSplitMatrix h ((c₁ : ℂ) • (H₁ * (A i).map v.embedding * G₁)) 0
              ((c₂ : ℂ) • (H₂ * (B i).map v.embedding * G₂)) (blockSplitEquiv h (Sum.inl r₁)) c‖ ^ 2 =
          c₁ ^ 2 * ∑ c₁' : Fin D₁, ‖(H₁ * (A i).map v.embedding * G₁) r₁ c₁'‖ ^ 2 := fun r₁ => by
        rw [← (blockSplitEquiv h).sum_comp, Fintype.sum_sum_type]
        have h0 : ∑ c₂' : Fin D₂, ‖blockSplitMatrix h ((c₁ : ℂ) • (H₁ * (A i).map v.embedding * G₁)) 0
            ((c₂ : ℂ) • (H₂ * (B i).map v.embedding * G₂)) (blockSplitEquiv h (Sum.inl r₁))
            (blockSplitEquiv h (Sum.inr c₂'))‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun c₂' _ => by simp [blockSplitMatrix_apply_inl_inr]
        rw [h0, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₁' _ => ?_
        rw [blockSplitMatrix_apply_inl_inl, Matrix.smul_apply, smul_eq_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hc₁_pos.le, mul_pow]
      have hrow_inr : ∀ r₂ : Fin D₂,
          ∑ c : Fin D, ‖blockSplitMatrix h ((c₁ : ℂ) • (H₁ * (A i).map v.embedding * G₁)) 0
              ((c₂ : ℂ) • (H₂ * (B i).map v.embedding * G₂)) (blockSplitEquiv h (Sum.inr r₂)) c‖ ^ 2 =
          c₂ ^ 2 * ∑ c₂' : Fin D₂, ‖(H₂ * (B i).map v.embedding * G₂) r₂ c₂'‖ ^ 2 := fun r₂ => by
        rw [← (blockSplitEquiv h).sum_comp, Fintype.sum_sum_type]
        have h0 : ∑ c₁' : Fin D₁, ‖blockSplitMatrix h ((c₁ : ℂ) • (H₁ * (A i).map v.embedding * G₁)) 0
            ((c₂ : ℂ) • (H₂ * (B i).map v.embedding * G₂)) (blockSplitEquiv h (Sum.inr r₂))
            (blockSplitEquiv h (Sum.inl c₁'))‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun c₁' _ => by simp [blockSplitMatrix_apply_inr_inl]
        rw [h0, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₂' _ => ?_
        rw [blockSplitMatrix_apply_inr_inr, Matrix.smul_apply, smul_eq_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hc₂_pos.le, mul_pow]
      simp_rw [hrow_inl, hrow_inr, ← Finset.mul_sum]
    have hfrob_sum : ∑ i : ι, frobNormSq (H * (M i).map v.embedding * G) = (D : ℝ) := by
      simp_rw [hfrob_i]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hc1sq : c₁ ^ 2 = (D₁ : ℝ) / S₁ := Real.sq_sqrt (div_nonneg hD₁_pos.le hS₁_pos.le)
      have hc2sq : c₂ ^ 2 = (D₂ : ℝ) / S₂ := Real.sq_sqrt (div_nonneg hD₂_pos.le hS₂_pos.le)
      rw [hc1sq, hc2sq, div_mul_cancel₀ _ hS₁_pos.ne', div_mul_cancel₀ _ hS₂_pos.ne']
      exact_mod_cast h
    have hq_le := qArch_le v M hH_unit hG_unit
    have hM_full : IsFull M := isFull_blockSplitMatrix h hA hB
    have hpow := pow_le_pow_left₀ (qArch_pos hD hM_full v).le hq_le D
    refine hpow.trans_eq ?_
    unfold archObj
    rw [hfrob_sum, div_self hD_pos.ne', Real.sqrt_one, one_mul]
    have hHG_pos : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH_unit.ne_zero hG_unit.ne_zero)
    have h1_pos : 0 < ‖H₁.det * G₁.det‖ := norm_pos_iff.mpr (mul_ne_zero hH₁.ne_zero hG₁.ne_zero)
    have h2_pos : 0 < ‖H₂.det * G₂.det‖ := norm_pos_iff.mpr (mul_ne_zero hH₂.ne_zero hG₂.ne_zero)
    rw [← Real.rpow_natCast (‖H.det * G.det‖ ^ (-(1 : ℝ) / (D : ℝ))) D, ← Real.rpow_mul hHG_pos.le,
      neg_div, neg_mul, one_div, inv_mul_cancel₀ hD_pos.ne', Real.rpow_neg_one]
    have hdet_HG : ‖H.det * G.det‖ = c₁ ^ D₁ * ‖H₁.det * G₁.det‖ * (c₂ ^ D₂ * ‖H₂.det * G₂.det‖) := by
      have : H.det * G.det = ((c₁ : ℂ) ^ D₁ * (H₁.det * G₁.det)) * ((c₂ : ℂ) ^ D₂ * (H₂.det * G₂.det)) := by
        simp only [H, G, blockSplitMatrix_det, Matrix.det_smul, Fintype.card_fin]; ring
      rw [this, norm_mul]
      congr 1
      · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc₁_pos.le]
      · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc₂_pos.le]
    have hA_pow : (Real.sqrt (S₁ / (D₁ : ℝ)) * ‖H₁.det * G₁.det‖ ^ (-(1 : ℝ) / (D₁ : ℝ))) ^ D₁ =
        (c₁ ^ D₁ * ‖H₁.det * G₁.det‖)⁻¹ := by
      rw [mul_pow, ← Real.rpow_natCast (‖H₁.det * G₁.det‖ ^ (-(1 : ℝ) / (D₁ : ℝ))) D₁,
        ← Real.rpow_mul h1_pos.le, neg_div, neg_mul, one_div, inv_mul_cancel₀ hD₁_pos.ne',
        Real.rpow_neg_one, mul_inv]
      congr 1
      have hrt : Real.sqrt (S₁ / (D₁ : ℝ)) = c₁⁻¹ := by
        rw [← Real.sqrt_inv, inv_div]
      rw [hrt, inv_pow]
    have hB_pow : (Real.sqrt (S₂ / (D₂ : ℝ)) * ‖H₂.det * G₂.det‖ ^ (-(1 : ℝ) / (D₂ : ℝ))) ^ D₂ =
        (c₂ ^ D₂ * ‖H₂.det * G₂.det‖)⁻¹ := by
      rw [mul_pow, ← Real.rpow_natCast (‖H₂.det * G₂.det‖ ^ (-(1 : ℝ) / (D₂ : ℝ))) D₂,
        ← Real.rpow_mul h2_pos.le, neg_div, neg_mul, one_div, inv_mul_cancel₀ hD₂_pos.ne',
        Real.rpow_neg_one, mul_inv]
      congr 1
      have hrt : Real.sqrt (S₂ / (D₂ : ℝ)) = c₂⁻¹ := by
        rw [← Real.sqrt_inv, inv_div]
      rw [hrt, inv_pow]
    rw [hA_pow, hB_pow, hdet_HG, mul_inv]
  have hM_nn : 0 ≤ qArch v M := (qArch_pos hD (isFull_blockSplitMatrix h hA hB) v).le
  have hstep1 : ∀ H₂ G₂ : Matrix (Fin D₂) (Fin D₂) ℂ, IsUnit H₂.det → IsUnit G₂.det →
      (qArch v M) ^ D ≤ (qArch v A) ^ D₁ * (archObj v B H₂ G₂) ^ D₂ := by
    intro H₂ G₂ hH₂ hG₂
    have hB_pos : 0 < archObj v B H₂ G₂ := lt_of_lt_of_le (qArch_pos hD₂ hB v) (qArch_le v B hH₂ hG₂)
    have hle_A : ((qArch v M) ^ D / (archObj v B H₂ G₂) ^ D₂) ^ ((1 : ℝ) / (D₁ : ℝ)) ≤ qArch v A := by
      refine (le_qArch_iff v A _).mpr fun H₁ G₁ hH₁ hG₁ => ?_
      have h1 := hpair H₁ G₁ H₂ G₂ hH₁ hG₁ hH₂ hG₂
      have h2 : (qArch v M) ^ D / (archObj v B H₂ G₂) ^ D₂ ≤ (archObj v A H₁ G₁) ^ D₁ :=
        (div_le_iff₀ (pow_pos hB_pos D₂)).mpr h1
      have hA_pos : 0 < archObj v A H₁ G₁ := lt_of_lt_of_le (qArch_pos hD₁ hA v) (qArch_le v A hH₁ hG₁)
      have h3 := Real.rpow_le_rpow (by positivity) h2 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (D₁ : ℝ))
      rwa [← Real.rpow_natCast (archObj v A H₁ G₁) D₁, ← Real.rpow_mul hA_pos.le,
        mul_div_cancel₀ _ hD₁_pos.ne', Real.rpow_one] at h3
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hle_A D₁
    have hM_div_nn : 0 ≤ (qArch v M) ^ D / (archObj v B H₂ G₂) ^ D₂ := by positivity
    rw [← Real.rpow_natCast _ D₁, ← Real.rpow_mul hM_div_nn, one_div, inv_mul_cancel₀ hD₁_pos.ne',
      Real.rpow_one] at hpow
    exact (div_le_iff₀ (pow_pos hB_pos D₂)).mp hpow
  have hA_pos : 0 < qArch v A := qArch_pos hD₁ hA v
  have hle_B : ((qArch v M) ^ D / (qArch v A) ^ D₁) ^ ((1 : ℝ) / (D₂ : ℝ)) ≤ qArch v B := by
    refine (le_qArch_iff v B _).mpr fun H₂ G₂ hH₂ hG₂ => ?_
    have h1 := hstep1 H₂ G₂ hH₂ hG₂
    have h2 : (qArch v M) ^ D / (qArch v A) ^ D₁ ≤ (archObj v B H₂ G₂) ^ D₂ :=
      (div_le_iff₀ (pow_pos hA_pos D₁)).mpr (by linarith)
    have hB_pos : 0 < archObj v B H₂ G₂ := lt_of_lt_of_le (qArch_pos hD₂ hB v) (qArch_le v B hH₂ hG₂)
    have h3 := Real.rpow_le_rpow (by positivity) h2 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (D₂ : ℝ))
    rwa [← Real.rpow_natCast (archObj v B H₂ G₂) D₂, ← Real.rpow_mul hB_pos.le,
      mul_div_cancel₀ _ hD₂_pos.ne', Real.rpow_one] at h3
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hle_B D₂
  have hM_div_nn : 0 ≤ (qArch v M) ^ D / (qArch v A) ^ D₁ := by positivity
  rw [← Real.rpow_natCast _ D₂, ← Real.rpow_mul hM_div_nn, one_div, inv_mul_cancel₀ hD₂_pos.ne',
    Real.rpow_one] at hpow
  have := (div_le_iff₀ (pow_pos hA_pos D₁)).mp hpow
  linarith

/-- **Exact Direct-Sum Additivity (`DB(A ⊕ B) = DB(A) + DB(B)`)**:
Unconditional over every number field `K` (proved via `exists_local_normal_form`, zero Berkovich). -/
theorem DB_directSum_eq {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    {ι : Type*} [Fintype ι]
    {A : ι → Matrix (Fin D₁) (Fin D₁) K} {B : ι → Matrix (Fin D₂) (Fin D₂) K}
    (hA : IsFull A) (hB : IsFull B) :
    DB (fun i => blockSplitMatrix h (A i) 0 (B i)) = DB A + DB B := by
  have hD : 1 ≤ D := by omega
  let M : ι → Matrix (Fin D) (Fin D) K := fun i => blockSplitMatrix h (A i) 0 (B i)
  have hM_full : IsFull M := isFull_blockSplitMatrix h hA hB
  apply le_antisymm _ (DB_blockSplitMatrix_ge h hD₁ hD₂ hA hB)
  have harch : (D : ℝ) * ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M) ≤
      (D₁ : ℝ) * ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v A) +
      (D₂ : ℝ) * ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v B) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have hle := qArch_directSum_le h hD₁ hD₂ v hA hB
    have hlog := Real.log_le_log (pow_pos (qArch_pos hD hM_full v) D) hle
    rw [Real.log_pow, Real.log_mul (pow_pos (qArch_pos hD₁ hA v) D₁).ne'
      (pow_pos (qArch_pos hD₂ hB v) D₂).ne', Real.log_pow, Real.log_pow] at hlog
    have := mul_le_mul_of_nonneg_left hlog (infWeight_nonneg v)
    linarith
  have hfin : (D : ℝ) * ∑' w : FinitePlace K, finWeight K * Real.log (qFin w M) =
      (D₁ : ℝ) * ∑' w : FinitePlace K, finWeight K * Real.log (qFin w A) +
      (D₂ : ℝ) * ∑' w : FinitePlace K, finWeight K * Real.log (qFin w B) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← ((summable_finWeight_log_qFin hD₁ hA).mul_left (D₁ : ℝ)).tsum_add
        ((summable_finWeight_log_qFin hD₂ hB).mul_left (D₂ : ℝ))]
    congr 1
    funext w
    have heq := qFin_directSum_eq h hD₁ hD₂ w hA hB
    have hlog := congrArg Real.log heq
    rw [Real.log_pow, Real.log_mul (pow_pos (qFin_pos hD₁ hA w) D₁).ne'
      (pow_pos (qFin_pos hD₂ hB w) D₂).ne', Real.log_pow, Real.log_pow] at hlog
    have := congrArg (finWeight K * ·) hlog
    linarith
  unfold DB
  rw [mul_add, mul_add, mul_add]
  linarith

end DirectSumExactAdditivity

/-! ## Section 6: Gurvits / Mai–Speicher Capacity, Sharp Integer Dichotomy, and Bad-Prime Reduction -/

section BadPrimeReductionAndMaiSpeicher

open scoped ComplexOrder

/-- For every positive definite `D × D` Hermitian matrix `Z` (`1 ≤ D`),
`det(Z).re ≤ (tr(Z).re / D) ^ D` (eigenvalue AM–GM). -/
lemma posDef_det_re_le_trace_div_pow {D : ℕ} (hD : 1 ≤ D) {Z : Matrix (Fin D) (Fin D) ℂ}
    (hZ : Z.PosDef) :
    Z.det.re ≤ (Z.trace.re / (D : ℝ)) ^ D := by
  let hH := hZ.isHermitian
  let lam : Fin D → ℝ := hH.eigenvalues
  have hlam_pos : ∀ i : Fin D, 0 < lam i := fun i => hZ.eigenvalues_pos i
  have hdet : Z.det.re = ∏ i : Fin D, lam i := by
    rw [hH.det_eq_prod_eigenvalues]
    exact re_prod_ofReal lam
  have htr : Z.trace.re = ∑ i : Fin D, lam i := by
    let U : Matrix (Fin D) (Fin D) ℂ := (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
    have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hsp := spectral_theorem_eq hH
    have h1 : Z.trace = (Matrix.diagonal fun i : Fin D => (lam i : ℂ)).trace := by
      conv_lhs => rw [hsp]
      rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    rw [h1, Matrix.trace_diagonal]
    simp [Complex.re_sum]
  rw [hdet, htr]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : 0 < ∑ i : Fin D, lam i :=
    Finset.sum_pos (fun i _ => hlam_pos i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have ham := am_gm_log_sum Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ lam
    (fun i _ => hlam_pos i) hS_pos le_rfl
  rw [Finset.card_univ, Fintype.card_fin] at ham
  have hlog_prod : ∑ i : Fin D, Real.log (lam i) = Real.log (∏ i : Fin D, lam i) :=
    (Real.log_prod fun i _ => (hlam_pos i).ne').symm
  rw [hlog_prod, Real.log_div hD_pos.ne' hS_pos.ne'] at ham
  have hlog_le : Real.log (∏ i : Fin D, lam i) ≤ Real.log (((∑ i : Fin D, lam i) / (D : ℝ)) ^ D) := by
    rw [Real.log_pow, Real.log_div hS_pos.ne' hD_pos.ne']
    linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rwa [Real.exp_log (Finset.prod_pos fun i _ => hlam_pos i),
    Real.exp_log (pow_pos (div_pos hS_pos hD_pos) D)] at hexp

/-- Gurvits / Mai–Speicher completely-positive operator capacity:
`cap(η_A) = inf_{X ≻ 0} det(∑_i A_i X A_iᴴ) / det(X)`. -/
noncomputable def gurvitsOpCap {D : ℕ} {ι : Type*} [Fintype ι]
    (A : ι → Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  sInf { r : ℝ | ∃ X : Matrix (Fin D) (Fin D) ℂ, X.PosDef ∧
    r = (∑ i : ι, A i * X * (A i)ᴴ).det.re / X.det.re }

/-- Exact identification of Gurvits / Mai–Speicher operator capacity with our archimedean
local capacity `qArch`: `gurvitsOpCap (M_v) = (qArch v M) ^ (2 * D)`. -/
theorem gurvitsOpCap_eq_qArch_pow {K : Type} [Field K] [NumberField K]
    {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    (v : InfinitePlace K) {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M) :
    gurvitsOpCap (fun i => (M i).map v.embedding) = (qArch v M) ^ (2 * D) := by
  let A : ι → Matrix (Fin D) (Fin D) ℂ := fun i => (M i).map v.embedding
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2D_pos : (0 : ℝ) < ((2 * D : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdet_pos_of_posDef : ∀ {X : Matrix (Fin D) (Fin D) ℂ}, X.PosDef → 0 < X.det.re := by
    intro X hX
    obtain ⟨G, _, _, _, _, hprod⟩ := exists_inv_sqrt_of_posDef hX
    nlinarith [sq_nonneg ‖G.det‖]
  have hCP_posDef : ∀ {X : Matrix (Fin D) (Fin D) ℂ}, X.PosDef → (∑ i : ι, A i * X * (A i)ᴴ).PosDef := by
    intro X hX
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · show (∑ i : ι, A i * X * (A i)ᴴ)ᴴ = ∑ i : ι, A i * X * (A i)ᴴ
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hX.isHermitian.eq, Matrix.mul_assoc]
    · have hterm : ∀ i : ι, star x ⬝ᵥ (A i * X * (A i)ᴴ) *ᵥ x =
          star ((A i)ᴴ *ᵥ x) ⬝ᵥ X *ᵥ ((A i)ᴴ *ᵥ x) := fun i => by
        calc star x ⬝ᵥ (A i * X * (A i)ᴴ) *ᵥ x
            = star x ⬝ᵥ A i *ᵥ (X *ᵥ ((A i)ᴴ *ᵥ x)) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = (star x ᵥ* A i) ⬝ᵥ (X *ᵥ ((A i)ᴴ *ᵥ x)) := Matrix.dotProduct_mulVec _ _ _
          _ = star ((A i)ᴴ *ᵥ x) ⬝ᵥ (X *ᵥ ((A i)ᴴ *ᵥ x)) := by
              congr 1; ext j
              simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      have hsum_eq : star x ⬝ᵥ (∑ i : ι, A i * X * (A i)ᴴ) *ᵥ x =
          ∑ i : ι, star ((A i)ᴴ *ᵥ x) ⬝ᵥ X *ᵥ ((A i)ᴴ *ᵥ x) := by
        rw [Matrix.sum_mulVec, dotProduct_sum]
        exact Finset.sum_congr rfl fun i _ => hterm i
      rw [hsum_eq]
      have hne_ex : ∃ i₀ : ι, (A i₀)ᴴ *ᵥ x ≠ 0 := by
        by_contra hall; push Not at hall
        exact hx (arch_kerH_eq_zero_of_isFull v hfull x hall)
      obtain ⟨i₀, hi₀⟩ := hne_ex
      refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀,
        (Matrix.posDef_iff_dotProduct_mulVec.mp hX).2 hi₀⟩
      by_cases hy : (A i)ᴴ *ᵥ x = 0
      · rw [hy, Matrix.mulVec_zero, dotProduct_zero]
      · exact ((Matrix.posDef_iff_dotProduct_mulVec.mp hX).2 hy).le
  have hS_ne : { r : ℝ | ∃ X : Matrix (Fin D) (Fin D) ℂ, X.PosDef ∧
      r = (∑ i : ι, A i * X * (A i)ᴴ).det.re / X.det.re }.Nonempty :=
    ⟨_, 1, Matrix.PosDef.one, rfl⟩
  have hS_bdd : BddBelow { r : ℝ | ∃ X : Matrix (Fin D) (Fin D) ℂ, X.PosDef ∧
      r = (∑ i : ι, A i * X * (A i)ᴴ).det.re / X.det.re } := by
    refine ⟨0, ?_⟩
    rintro r ⟨X, hX, rfl⟩
    exact div_nonneg (hdet_pos_of_posDef (hCP_posDef hX)).le (hdet_pos_of_posDef hX).le
  have hlb : (qArch v M) ^ (2 * D) ≤ gurvitsOpCap A := by
    refine le_csInf hS_ne ?_
    rintro r ⟨X, hX, rfl⟩
    let Y := ∑ i : ι, A i * X * (A i)ᴴ
    have hY : Y.PosDef := hCP_posDef hX
    obtain ⟨Ginv, hGinv_u, hGinv_h, hGinvX, _, hGinv_det⟩ := exists_inv_sqrt_of_posDef hX
    obtain ⟨H, hH_u, hH_h, hHYH, _, hH_det⟩ := exists_inv_sqrt_of_posDef hY
    let G : Matrix (Fin D) (Fin D) ℂ := Ginv⁻¹
    have hG_u : IsUnit G.det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hGinv_u.ne_zero)
    have hG_h : Gᴴ = G := by
      have h1 : Ginv * Gᴴ = 1 := by
        have := congrArg Matrix.conjTranspose (Matrix.nonsing_inv_mul Ginv hGinv_u)
        rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hGinv_h] at this
      calc Gᴴ = (G * Ginv) * Gᴴ := by rw [Matrix.nonsing_inv_mul Ginv hGinv_u, Matrix.one_mul]
        _ = G * (Ginv * Gᴴ) := Matrix.mul_assoc _ _ _
        _ = G := by rw [h1, Matrix.mul_one]
    have hGG : G * Gᴴ = X := by
      have h1 : G * (Ginvᴴ * X * Ginv) * G = G * 1 * G := by rw [hGinvX]
      rw [hGinv_h, Matrix.mul_one] at h1
      calc G * Gᴴ = G * G := by rw [hG_h]
        _ = G * (Ginv * X * Ginv) * G := h1.symm
        _ = (G * Ginv) * X * (Ginv * G) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [Matrix.nonsing_inv_mul Ginv hGinv_u, Matrix.mul_nonsing_inv Ginv hGinv_u,
            Matrix.one_mul, Matrix.mul_one]
    have hfrob_sum : ∑ i : ι, frobNormSq (H * A i * G) = (D : ℝ) := by
      have h1 : ∀ i : ι, frobNormSq (H * A i * G) = ((H * A i * G) * (H * A i * G)ᴴ).trace.re :=
        fun i => frobNormSq_eq_trace_mul_conjTranspose_re _
      simp_rw [h1]
      have hsum_mat : ∑ i : ι, (H * A i * G) * (H * A i * G)ᴴ = 1 := by
        have hterm : ∀ i : ι, (H * A i * G) * (H * A i * G)ᴴ = H * (A i * X * (A i)ᴴ) * Hᴴ := fun i => by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← hGG]
          simp only [Matrix.mul_assoc]
        simp_rw [hterm]
        rw [← Matrix.sum_mul, ← Matrix.mul_sum]
        change H * Y * Hᴴ = 1
        rw [hH_h] at hHYH ⊢
        exact hHYH
      rw [← Complex.re_sum, ← Matrix.trace_sum, hsum_mat, Matrix.trace_one, Fintype.card_fin]
      simp
    have hG_det_sq : ‖G.det‖ ^ 2 = X.det.re := by
      have hposGinv : 0 < ‖Ginv.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hGinv_u.ne_zero)
      have hGinv_det' : ‖G.det‖ = ‖Ginv.det‖⁻¹ := by
        simp only [G, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv]
      rw [hGinv_det', inv_pow]
      have : ‖Ginv.det‖ ^ 2 * X.det.re = 1 := hGinv_det
      exact mul_left_cancel₀ hposGinv.ne' (by rw [mul_inv_cancel₀ hposGinv.ne', this])
    have hq_le := qArch_le v M hH_u hG_u
    have hpow := pow_le_pow_left₀ (qArch_pos hD hfull v).le hq_le (2 * D)
    refine hpow.trans_eq ?_
    unfold archObj
    change (Real.sqrt ((∑ i : ι, frobNormSq (H * A i * G)) / (D : ℝ)) *
      ‖H.det * G.det‖ ^ (-(1 : ℝ) / (D : ℝ))) ^ (2 * D) = Y.det.re / X.det.re
    rw [hfrob_sum, div_self hD_pos.ne', Real.sqrt_one, one_mul]
    have hHG_pos : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH_u.ne_zero hG_u.ne_zero)
    rw [← Real.rpow_natCast _ (2 * D), ← Real.rpow_mul hHG_pos.le]
    have hexp : -(1 : ℝ) / (D : ℝ) * ((2 * D : ℕ) : ℝ) = -(2 : ℝ) := by
      push_cast; field_simp [hD_pos.ne']
    rw [hexp, Real.rpow_neg hHG_pos.le, Real.rpow_two, norm_mul, mul_pow, hG_det_sq]
    have hH_pos : 0 < ‖H.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hH_u.ne_zero)
    have hX_pos : 0 < X.det.re := hdet_pos_of_posDef hX
    have hH_inv : (‖H.det‖ ^ 2)⁻¹ = Y.det.re :=
      mul_left_cancel₀ hH_pos.ne' (by rw [mul_inv_cancel₀ hH_pos.ne', hH_det])
    rw [mul_inv, hH_inv, div_eq_mul_inv]
  have hub : gurvitsOpCap A ≤ (qArch v M) ^ (2 * D) := by
    have hcap_nn : 0 ≤ gurvitsOpCap A := le_csInf hS_ne (by
      rintro r ⟨X, hX, rfl⟩
      exact div_nonneg (hdet_pos_of_posDef (hCP_posDef hX)).le (hdet_pos_of_posDef hX).le)
    have hle_root : (gurvitsOpCap A) ^ ((1 : ℝ) / ((2 * D : ℕ) : ℝ)) ≤ qArch v M := by
      refine (le_qArch_iff v M _).mpr fun H G hH hG => ?_
      let X : Matrix (Fin D) (Fin D) ℂ := G * Gᴴ
      have hX : X.PosDef := by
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
      let Y : Matrix (Fin D) (Fin D) ℂ := ∑ i : ι, A i * X * (A i)ᴴ
      have hY : Y.PosDef := hCP_posDef hX
      let Z : Matrix (Fin D) (Fin D) ℂ := H * Y * Hᴴ
      have hZ : Z.PosDef := by
        rw [Matrix.posDef_iff_dotProduct_mulVec]
        refine ⟨?_, fun x hx => ?_⟩
        · show (H * Y * Hᴴ)ᴴ = H * Y * Hᴴ
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            hY.isHermitian.eq, Matrix.mul_assoc]
        have hHx : Hᴴ *ᵥ x ≠ 0 := fun h0 => hx (by
          have hHu : IsUnit Hᴴ.det := by
            rw [Matrix.det_conjTranspose, isUnit_iff_ne_zero]
            exact (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hH.ne_zero
          calc x = (Hᴴ⁻¹ * Hᴴ) *ᵥ x := by rw [Matrix.nonsing_inv_mul Hᴴ hHu, Matrix.one_mulVec]
            _ = Hᴴ⁻¹ *ᵥ (Hᴴ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [h0, Matrix.mulVec_zero])
        have hrew : star x ⬝ᵥ Z *ᵥ x = star (Hᴴ *ᵥ x) ⬝ᵥ Y *ᵥ (Hᴴ *ᵥ x) := by
          calc star x ⬝ᵥ (H * Y * Hᴴ) *ᵥ x
              = star x ⬝ᵥ H *ᵥ (Y *ᵥ (Hᴴ *ᵥ x)) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            _ = (star x ᵥ* H) ⬝ᵥ (Y *ᵥ (Hᴴ *ᵥ x)) := Matrix.dotProduct_mulVec _ _ _
            _ = star (Hᴴ *ᵥ x) ⬝ᵥ (Y *ᵥ (Hᴴ *ᵥ x)) := by
                congr 1; ext j
                simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
        rw [hrew]
        exact (Matrix.posDef_iff_dotProduct_mulVec.mp hY).2 hHx
      have hX_det : X.det.re = ‖G.det‖ ^ 2 := by
        have h1 : X.det = ((‖G.det‖ ^ 2 : ℝ) : ℂ) := by
          dsimp only [X]
          rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, mul_comm, Complex.conj_mul',
            ← Complex.ofReal_pow]
        rw [h1, Complex.ofReal_re]
      have hZ_det : Z.det.re = ‖H.det‖ ^ 2 * Y.det.re := by
        have hY_im : Y.det.im = 0 := by
          rw [hY.isHermitian.det_eq_prod_eigenvalues]
          exact im_prod_ofReal hY.isHermitian.eigenvalues
        have h1 : Z.det = ((‖H.det‖ ^ 2 : ℝ) : ℂ) * Y.det := by
          dsimp only [Z]
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def]
          have : H.det * Y.det * (starRingEnd ℂ) H.det = ((starRingEnd ℂ) H.det * H.det) * Y.det := by ring
          rw [this, Complex.conj_mul', ← Complex.ofReal_pow]
        rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hZ_tr : Z.trace.re = ∑ i : ι, frobNormSq (H * A i * G) := by
        have h1 : Z = ∑ i : ι, (H * A i * G) * (H * A i * G)ᴴ := by
          dsimp only [Z, Y]
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
          simp only [X, Matrix.mul_assoc]
        rw [h1, Matrix.trace_sum, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => (frobNormSq_eq_trace_mul_conjTranspose_re _).symm
      have hcap_le_pow : gurvitsOpCap A ≤ (archObj v M H G) ^ (2 * D) := by
        have h1 : gurvitsOpCap A ≤ Y.det.re / X.det.re := csInf_le hS_bdd ⟨X, hX, rfl⟩
        have ham := posDef_det_re_le_trace_div_pow hD hZ
        have hH_sq_pos : 0 < ‖H.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hH.ne_zero)
        have hG_sq_pos : 0 < ‖G.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG.ne_zero)
        have hHG_pos : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
        have hdiv_le : Y.det.re / X.det.re ≤ (Z.trace.re / (D : ℝ)) ^ D / ‖H.det * G.det‖ ^ 2 := by
          rw [hX_det, norm_mul, mul_pow]
          have hY_eq : Y.det.re = Z.det.re / ‖H.det‖ ^ 2 := by
            rw [hZ_det, mul_div_cancel_left₀ _ hH_sq_pos.ne']
          rw [hY_eq, div_div]
          exact div_le_div_of_nonneg_right ham (mul_pos hH_sq_pos hG_sq_pos).le
        have hobj_pow : (archObj v M H G) ^ (2 * D) =
            (Z.trace.re / (D : ℝ)) ^ D / ‖H.det * G.det‖ ^ 2 := by
          unfold archObj
          change (Real.sqrt ((∑ i : ι, frobNormSq (H * A i * G)) / (D : ℝ)) *
            ‖H.det * G.det‖ ^ (-(1 : ℝ) / (D : ℝ))) ^ (2 * D) = _
          rw [← hZ_tr, mul_pow, pow_mul, Real.sq_sqrt (div_nonneg (hZ_tr ▸ Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _) hD_pos.le)]
          rw [← Real.rpow_natCast (‖H.det * G.det‖ ^ (-(1 : ℝ) / (D : ℝ))) (2 * D), ← Real.rpow_mul hHG_pos.le]
          have hexp : -(1 : ℝ) / (D : ℝ) * ((2 * D : ℕ) : ℝ) = -(2 : ℝ) := by
            push_cast; field_simp [hD_pos.ne']
          rw [hexp, Real.rpow_neg hHG_pos.le, Real.rpow_two, ← div_eq_mul_inv]
        exact (h1.trans hdiv_le).trans_eq hobj_pow.symm
      have hroot := Real.rpow_le_rpow hcap_nn hcap_le_pow (by positivity : (0 : ℝ) ≤ (1 : ℝ) / ((2 * D : ℕ) : ℝ))
      rwa [← Real.rpow_natCast (archObj v M H G) (2 * D), ← Real.rpow_mul (archObj_nonneg v M H G),
        mul_one_div_cancel h2D_pos.ne', Real.rpow_one] at hroot
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hcap_nn _) hle_root (2 * D)
    rwa [← Real.rpow_natCast _ (2 * D), ← Real.rpow_mul hcap_nn, one_div_mul_cancel h2D_pos.ne',
      Real.rpow_one] at hpow
  exact le_antisymm hub hlb

/-- **Exact local capacity formulas under Condition `(F)`**:
if `SatisfiesF M` holds for a full tuple `M : ι → Mat_D(K)` (`1 ≤ D`), there exists `c ∈ Kˣ`
such that `qArch v M = (v c)^(1/D)` at EVERY infinite place `v` and
`qFin w M = (w c)^(1/D)` at EVERY finite place `w`. -/
theorem satisfiesF_local_cap_eq {K : Type} [Field K] [NumberField K]
    {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M) (hF : SatisfiesF M) :
    ∃ c : K, c ≠ 0 ∧
      (∀ v : InfinitePlace K, qArch v M = (v c) ^ ((1 : ℝ) / D)) ∧
      (∀ w : FinitePlace K, qFin w M = (w c) ^ ((1 : ℝ) / D)) := by
  classical
  obtain ⟨c, hc_ne, harch_ub, hfin_ub⟩ := satisfiesF_local_ub hD hfull hF
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDB0 : DB M = 0 := satisfiesF_imp_DB_zero hD hfull hF
  let dArch : InfinitePlace K → ℝ := fun v =>
    infWeight v * ((1 / (D : ℝ)) * Real.log (v c) - Real.log (qArch v M))
  let dFin : FinitePlace K → ℝ := fun w =>
    finWeight K * ((1 / (D : ℝ)) * Real.log (w c) - Real.log (qFin w M))
  have hdArch_nn : ∀ v, 0 ≤ dArch v := fun v => by
    have hpos := infPlace_pos_of_ne_zero v hc_ne
    have hlog := Real.log_le_log (qArch_pos hD hfull v) (harch_ub v)
    rw [Real.log_rpow hpos] at hlog
    exact mul_nonneg (infWeight_nonneg v) (by linarith)
  have hdFin_nn : ∀ w, 0 ≤ dFin w := fun w => by
    have hpos : 0 < w c := FinitePlace.pos_iff.mpr hc_ne
    have hlog := Real.log_le_log (qFin_pos hD hfull w) (hfin_ub w)
    rw [Real.log_rpow hpos] at hlog
    exact mul_nonneg (finWeight_nonneg K) (by linarith)
  have hfin_supp_c : (Function.support fun w : FinitePlace K => finWeight K * Real.log (w c)).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hc_ne).subset fun w hw => ?_
    rw [Function.mem_support] at hw
    exact fun h1 => hw (by dsimp only at h1; rw [h1, Real.log_one, mul_zero])
  have hsum_c : Summable (fun w : FinitePlace K => (1 / (D : ℝ)) * (finWeight K * Real.log (w c))) := by
    refine (summable_of_ne_finset_zero (s := hfin_supp_c.toFinset) fun w hw => ?_).mul_left (1 / (D : ℝ))
    by_contra hne; exact hw (hfin_supp_c.mem_toFinset.mpr hne)
  have hsum_dFin : Summable dFin := by
    have heq : dFin = fun w => (1 / (D : ℝ)) * (finWeight K * Real.log (w c)) -
        finWeight K * Real.log (qFin w M) := funext fun w => by dsimp only [dFin]; ring
    rw [heq]
    exact hsum_c.sub (summable_finWeight_log_qFin hD hfull)
  have htot_eq0 : (∑ v : InfinitePlace K, dArch v) + (∑' w : FinitePlace K, dFin w) = 0 := by
    have h1 : ∑ v : InfinitePlace K, dArch v =
        (1 / (D : ℝ)) * (∑ v : InfinitePlace K, infWeight v * Real.log (v c)) -
        ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by dsimp only [dArch]; ring
    have h2 : ∑' w : FinitePlace K, dFin w =
        (1 / (D : ℝ)) * (∑ᶠ w : FinitePlace K, finWeight K * Real.log (w c)) -
        ∑' w : FinitePlace K, finWeight K * Real.log (qFin w M) := by
      have heq : dFin = fun w => (1 / (D : ℝ)) * (finWeight K * Real.log (w c)) -
          finWeight K * Real.log (qFin w M) := funext fun w => by dsimp only [dFin]; ring
      rw [heq, hsum_c.tsum_sub (summable_finWeight_log_qFin hD hfull), tsum_mul_left,
        tsum_eq_finsum hfin_supp_c]
    have hpf := log_product_formula hc_ne
    have hDB' : (∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
        ∑' w : FinitePlace K, finWeight K * Real.log (qFin w M) = 0 := by
      unfold DB at hDB0
      exact (mul_eq_zero.mp hDB0).resolve_left hDpos.ne'
    rw [h1, h2]
    have h3 : (1 / (D : ℝ)) * (∑ v : InfinitePlace K, infWeight v * Real.log (v c)) +
        (1 / (D : ℝ)) * (∑ᶠ w : FinitePlace K, finWeight K * Real.log (w c)) = 0 := by
      rw [← mul_add, hpf, mul_zero]
    linarith
  have hfin_nn : 0 ≤ ∑' w : FinitePlace K, dFin w := tsum_nonneg hdFin_nn
  have harch0 : ∑ v : InfinitePlace K, dArch v = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun v _ => hdArch_nn v)
  have hfin0 : ∑' w : FinitePlace K, dFin w = 0 := by linarith
  refine ⟨c, hc_ne, fun v => ?_, fun w => ?_⟩
  · have hv0 : dArch v = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hdArch_nn u).mp harch0 v (Finset.mem_univ v)
    have hlog : Real.log (qArch v M) = Real.log ((v c) ^ ((1 : ℝ) / D)) := by
      rw [Real.log_rpow (infPlace_pos_of_ne_zero v hc_ne)]
      have := (mul_eq_zero.mp hv0).resolve_left (infWeight_pos v).ne'
      linarith
    exact Real.log_injOn_pos (qArch_pos hD hfull v) (Real.rpow_pos_of_pos (infPlace_pos_of_ne_zero v hc_ne) _) hlog
  · have hw0 : dFin w = 0 := le_antisymm
      ((hsum_dFin.le_tsum w fun u _ => hdFin_nn u).trans_eq hfin0) (hdFin_nn w)
    have hlog : Real.log (qFin w M) = Real.log ((w c) ^ ((1 : ℝ) / D)) := by
      rw [Real.log_rpow (FinitePlace.pos_iff.mpr hc_ne)]
      have := (mul_eq_zero.mp hw0).resolve_left (finWeight_pos K).ne'
      linarith
    exact Real.log_injOn_pos (qFin_pos hD hfull w) (Real.rpow_pos_of_pos (FinitePlace.pos_iff.mpr hc_ne) _) hlog

/-- Any integer matrix tuple over `ℚ` has `qFin w ≤ 1` at every finite place `w`. -/
lemma qFin_int_le_one {D : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) ℤ) (w : FinitePlace ℚ) :
    qFin w (fun i => (M i).map (Int.castRingHom ℚ)) ≤ 1 := by
  have hnotbad : w ∉ badEntryPlaces (fun i => (M i).map (Int.castRingHom ℚ)) := by
    intro hmem
    unfold badEntryPlaces at hmem
    rw [Set.Finite.mem_toFinset] at hmem
    rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨p, hp⟩
    rcases Set.mem_iUnion.mp hp with ⟨q, hgt⟩
    change 1 < w ((M i p q : ℤ) : ℚ) at hgt
    have hle1 : w ((M i p q : ℤ) : ℚ) ≤ 1 := by
      rw [← Rat.ringOfIntegersEquiv_symm_apply_coe (M i p q), ← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one ℚ w.maximalIdeal _
    linarith
  exact qFin_le_one_of_not_mem_badEntryPlaces _ hnotbad

/-- For any finite place `w : FinitePlace K` and `x : K`, `w x ≤ 1` implies
`w.maximalIdeal.valuation K x ≤ 1`. -/
lemma valuation_le_one_of_finitePlace_le_one {K : Type} [Field K] [NumberField K]
    (w : FinitePlace K) {x : K} (hx : w x ≤ 1) :
    w.maximalIdeal.valuation K x ≤ 1 := by
  let v := w.maximalIdeal
  by_contra hgt; push Not at hgt
  have hx_ne : x ≠ 0 := fun h0 => by rw [h0, map_zero] at hgt; exact not_lt_of_ge zero_le_one hgt
  have hinv_lt : v.valuation K x⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
  obtain ⟨a, t, hat⟩ := v.exists_primeCompl_mul_eq_of_integer x⁻¹ hinv_lt.le
  have ht_val1 : v.valuation K (algebraMap (𝓞 K) K t.1) = 1 :=
    (v.valuation_of_algebraMap t.1).trans (by
      rw [IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]; exact t.2)
  have ha_lt1 : v.valuation K (algebraMap (𝓞 K) K a) < 1 := by
    rw [← hat, map_mul, ht_val1, mul_one]; exact hinv_lt
  have ha_mem : a ∈ v.asIdeal := by
    rw [v.valuation_of_algebraMap, IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_dvd] at ha_lt1
    exact Ideal.dvd_span_singleton.mp ha_lt1
  have hwa_lt1 : w (algebraMap (𝓞 K) K a) < 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_lt_one_iff_mem K v a).mpr ha_mem
  have hwt_eq1 : w (algebraMap (𝓞 K) K t.1) = 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_eq_one_iff_notMem K v t.1).mpr t.2
  have hwx_inv : w x⁻¹ < 1 := by
    have h1 := congrArg (fun z : K => w z) hat
    rw [map_mul, hwt_eq1, mul_one] at h1
    rwa [h1]
  rw [map_inv₀] at hwx_inv
  have hwx_pos : 0 < w x := FinitePlace.pos_iff.mpr hx_ne
  have hwx_gt1 : 1 < w x := (inv_lt_one_iff₀.mp hwx_inv).resolve_left (not_le_of_gt hwx_pos)
  linarith

/-- Every rational number `x : ℚ` satisfying `w x ≤ 1` at every finite place `w : FinitePlace ℚ`
is an integer (`∃ n : ℤ, (n : ℚ) = x`). -/
lemma exists_int_of_forall_finitePlace_le_one {x : ℚ}
    (h : ∀ w : FinitePlace ℚ, w x ≤ 1) : ∃ n : ℤ, (n : ℚ) = x := by
  have hval : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ), v.valuation ℚ x ≤ 1 := by
    intro v
    let w := FinitePlace.equivHeightOneSpectrum.symm v
    have hw_max : w.maximalIdeal = v := by
      rw [← FinitePlace.equivHeightOneSpectrum_apply]; exact Equiv.apply_symm_apply _ _
    rw [← hw_max]
    exact valuation_le_one_of_finitePlace_le_one w (h w)
  obtain ⟨z, hz⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (K := ℚ) x hval
  refine ⟨Rat.ringOfIntegersEquiv z, ?_⟩
  rw [Rat.ringOfIntegersEquiv_apply_coe, hz]

/-- **Sharp Integer Operator-Capacity Dichotomy (strengthening Mai–Speicher 2024, Thm. 1.3 / 4.1)**:
For every dimension `D ≥ 1` and every full integer matrix tuple `M : ι → Mat_D(ℤ)` with
complexification `M_ℂ` and rational tuple `M_ℚ`:
1. `1 ≤ gurvitsOpCap M_ℂ` (Mai–Speicher's lower bound),
2. `Real.exp (2 * DB M_ℚ) ≤ gurvitsOpCap M_ℂ`,
3. `¬ SatisfiesF M_ℚ → 2 ≤ gurvitsOpCap M_ℂ`,
4. `SatisfiesF M_ℚ → ∃ n : ℕ, 1 ≤ n ∧ gurvitsOpCap M_ℂ = (n : ℝ) ^ 2`,
5. **Sharp gap dichotomy**: `gurvitsOpCap M_ℂ = 1 ∨ 2 ≤ gurvitsOpCap M_ℂ`! -/
theorem mai_speicher_sharp_integer_capacity_gap {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) ℤ)
    (hfull : IsFull (fun i => (M i).map (Int.castRingHom ℚ))) :
    let M_Q : ι → Matrix (Fin D) (Fin D) ℚ := fun i => (M i).map (Int.castRingHom ℚ)
    let M_C : ι → Matrix (Fin D) (Fin D) ℂ := fun i => (M i).map (Int.castRingHom ℂ)
    1 ≤ gurvitsOpCap M_C ∧
    Real.exp (2 * DB M_Q) ≤ gurvitsOpCap M_C ∧
    (¬ SatisfiesF M_Q → 2 ≤ gurvitsOpCap M_C) ∧
    (SatisfiesF M_Q → ∃ n : ℕ, 1 ≤ n ∧ gurvitsOpCap M_C = (n : ℝ) ^ 2) ∧
    (gurvitsOpCap M_C = 1 ∨ 2 ≤ gurvitsOpCap M_C) := by
  intro M_Q M_C
  let v₀ : InfinitePlace ℚ := Rat.infinitePlace
  have hMC_eq : (fun i => (M_Q i).map v₀.embedding) = M_C := by
    funext i; ext p q
    simp only [M_Q, M_C, Matrix.map_apply, Int.coe_castRingHom, map_intCast]
  have hcap_eq : gurvitsOpCap M_C = (qArch v₀ M_Q) ^ (2 * D) := by
    rw [← hMC_eq]; exact gurvitsOpCap_eq_qArch_pow hD v₀ hfull
  have hinf_wt : infWeight v₀ = 1 := by
    have hsum := sum_infWeight_eq_one ℚ
    rw [Fintype.sum_unique] at hsum
    have hv_eq : (default : InfinitePlace ℚ) = v₀ := Subsingleton.elim _ _
    rwa [hv_eq] at hsum
  have hfin_le0 : ∑' w : FinitePlace ℚ, finWeight ℚ * Real.log (qFin w M_Q) ≤ 0 := by
    have hle : ∀ w : FinitePlace ℚ, finWeight ℚ * Real.log (qFin w M_Q) ≤ 0 := fun w =>
      mul_nonpos_of_nonneg_of_nonpos (finWeight_nonneg ℚ)
        (Real.log_nonpos (qFin_pos hD hfull w).le (qFin_int_le_one M w))
    rw [← (tsum_zero : (∑' _ : FinitePlace ℚ, (0 : ℝ)) = 0)]
    exact (summable_finWeight_log_qFin hD hfull).tsum_le_tsum hle summable_zero
  have hDB_le : DB M_Q ≤ (D : ℝ) * Real.log (qArch v₀ M_Q) := by
    unfold DB
    rw [Fintype.sum_unique]
    have hv_eq : (default : InfinitePlace ℚ) = v₀ := Subsingleton.elim _ _
    rw [hv_eq, hinf_wt, one_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) D]
  have hexp_le : Real.exp (2 * DB M_Q) ≤ gurvitsOpCap M_C := by
    rw [hcap_eq]
    have hq_pos : 0 < qArch v₀ M_Q := qArch_pos hD hfull v₀
    have h2le : 2 * DB M_Q ≤ Real.log ((qArch v₀ M_Q) ^ (2 * D)) := by
      rw [Real.log_pow]; push_cast; linarith
    have hexp := Real.exp_le_exp.mpr h2le
    rwa [Real.exp_log (pow_pos hq_pos (2 * D))] at hexp
  have hge1 : 1 ≤ gurvitsOpCap M_C :=
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (2 * DB M_Q) := Real.exp_le_exp.mpr (by linarith [DB_nonneg hD hfull])
      _ ≤ gurvitsOpCap M_C := hexp_le
  have hnotF : ¬ SatisfiesF M_Q → 2 ≤ gurvitsOpCap M_C := fun hnF => by
    have hgap := (sharp_operator_capacity_gap hD hfull).2 hnF
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
      _ ≤ Real.exp (2 * DB M_Q) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ gurvitsOpCap M_C := hexp_le
  have hF_sq : SatisfiesF M_Q → ∃ n : ℕ, 1 ≤ n ∧ gurvitsOpCap M_C = (n : ℝ) ^ 2 := fun hF => by
    obtain ⟨c, hc_ne, harch_eq, hfin_eq⟩ := satisfiesF_local_cap_eq hD hfull hF
    have hc_int : ∀ w : FinitePlace ℚ, w c ≤ 1 := fun w => by
      have hle1 : qFin w M_Q ≤ 1 := qFin_int_le_one M w
      rw [hfin_eq w] at hle1
      have hpos : 0 < w c := FinitePlace.pos_iff.mpr hc_ne
      have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hpos.le _) hle1 D
      rwa [one_pow, ← Real.rpow_natCast _ D, ← Real.rpow_mul hpos.le,
        one_div_mul_cancel hD_pos.ne', Real.rpow_one] at hpow
    obtain ⟨m, hm⟩ := exists_int_of_forall_finitePlace_le_one hc_int
    have hm_ne : m ≠ 0 := fun h0 => hc_ne (by rw [← hm, h0, Int.cast_zero])
    refine ⟨m.natAbs, Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hm_ne), ?_⟩
    rw [hcap_eq, harch_eq v₀]
    have hv_pos : 0 < v₀ c := infPlace_pos_of_ne_zero v₀ hc_ne
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.rpow_natCast _ (2 * D), ← Real.rpow_mul hv_pos.le]
    have hexp : (1 : ℝ) / (D : ℝ) * ((2 * D : ℕ) : ℝ) = (2 : ℝ) := by
      push_cast; field_simp [hD_pos.ne']
    rw [hexp, Real.rpow_two]
    have hv_abs : v₀ c = (m.natAbs : ℝ) := by
      rw [Rat.infinitePlace_apply, ← hm]
      simp [Int.cast_abs]
    rw [hv_abs]
  have hdich : gurvitsOpCap M_C = 1 ∨ 2 ≤ gurvitsOpCap M_C := by
    by_cases hF : SatisfiesF M_Q
    · obtain ⟨n, hn1, hsq⟩ := hF_sq hF
      rcases eq_or_lt_of_le hn1 with rfl | hgt1
      · left; simpa using hsq
      · right; rw [hsq]
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt1
        nlinarith
    · exact Or.inr (hnotF hF)
  exact ⟨hge1, hexp_le, hnotF, hF_sq, hdich⟩

/-- Every finite place `w : FinitePlace ℚ` corresponds to a rational prime `p : ℕ`
with `w p < 1`, `w' p = 1` for all `w' ≠ w`, and `w (m : ℚ) < 1 ↔ (p : ℤ) ∣ m` for `m : ℤ`. -/
lemma exists_rat_prime_of_finitePlace (w : FinitePlace ℚ) :
    ∃ p : ℕ, Nat.Prime p ∧ w (p : ℚ) < 1 ∧ w (p : ℚ) ≤ 1 / 2 ∧
      (∀ w' : FinitePlace ℚ, w' ≠ w → w' (p : ℚ) = 1) ∧
      (∀ m : ℤ, w (m : ℚ) < 1 ↔ (p : ℤ) ∣ m) ∧
      (∀ x : ℚ, w x ≤ 1 → ∃ m : ℤ, w (x - (m : ℚ)) < 1) := by
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  let J : Ideal ℤ := w.maximalIdeal.asIdeal.map e
  have hJ_prime : J.IsPrime := Ideal.map_isPrime_of_equiv e
  have hJ_ne : J ≠ ⊥ := by
    intro h0
    obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.maximalIdeal.ne_bot
    have hm : e a ∈ J := Ideal.mem_map_of_mem e ha_mem
    rw [h0, Ideal.mem_bot] at hm
    exact ha_ne (e.injective (by simpa using hm))
  let g : ℤ := Submodule.IsPrincipal.generator J
  have hJ_span : J = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator J).symm
  have hg_ne : g ≠ 0 := fun h0 => hJ_ne (by rw [hJ_span, h0, Ideal.span_singleton_zero])
  have hg_prime : Prime g := by
    rw [← Ideal.span_singleton_prime hg_ne, ← hJ_span]; exact hJ_prime
  let p : ℕ := g.natAbs
  have hp_prime : Nat.Prime p := Int.prime_iff_natAbs_prime.mp hg_prime
  have hJ_span_p : J = Ideal.span {(p : ℤ)} := by
    rw [hJ_span]
    exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs g)
  have hdiv_iff : ∀ m : ℤ, w (m : ℚ) < 1 ↔ (p : ℤ) ∣ m := fun m => by
    rw [← Rat.ringOfIntegersEquiv_symm_apply_coe m, ← FinitePlace.norm_embedding_eq,
      FinitePlace.norm_lt_one_iff_mem ℚ w.maximalIdeal]
    have hmem : e.symm m ∈ w.maximalIdeal.asIdeal ↔ m ∈ J := by
      constructor
      · intro h; simpa using Ideal.mem_map_of_mem e h
      · intro h
        rw [Ideal.mem_map_iff_of_surjective e e.surjective] at h
        rcases h with ⟨a, ha, hea⟩
        rw [← hea, e.symm_apply_apply]; exact ha
    rw [hmem, hJ_span_p, Ideal.mem_span_singleton]
  have hwp_lt1 : w (p : ℚ) < 1 := by
    have := (hdiv_iff (p : ℤ)).mpr dvd_rfl
    simpa using this
  have hwp_half : w (p : ℚ) ≤ 1 / 2 := by
    obtain ⟨π, _, _, hπ_half, hπ_step⟩ := exists_uniformizer w
    exact (hπ_step (p : ℚ) hwp_lt1).trans hπ_half
  have hother : ∀ w' : FinitePlace ℚ, w' ≠ w → w' (p : ℚ) = 1 := by
    intro w' hne
    have hle1 : w' (p : ℚ) ≤ 1 := by
      have : ((p : ℤ) : ℚ) = (p : ℚ) := by push_cast; rfl
      rw [← this, ← Rat.ringOfIntegersEquiv_symm_apply_coe (p : ℤ), ← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one ℚ w'.maximalIdeal _
    refine le_antisymm hle1 (le_of_not_gt fun hlt => hne ?_)
    have hp_in_w' : e.symm (p : ℤ) ∈ w'.maximalIdeal.asIdeal := by
      have : ((p : ℤ) : ℚ) = (p : ℚ) := by push_cast; rfl
      rw [← this, ← Rat.ringOfIntegersEquiv_symm_apply_coe (p : ℤ), ← FinitePlace.norm_embedding_eq,
        FinitePlace.norm_lt_one_iff_mem ℚ w'.maximalIdeal] at hlt
      exact hlt
    have hle_id : w.maximalIdeal.asIdeal ≤ w'.maximalIdeal.asIdeal := by
      intro a ha
      have haJ : e a ∈ J := Ideal.mem_map_of_mem e ha
      rw [hJ_span_p, Ideal.mem_span_singleton] at haJ
      rcases haJ with ⟨k, hk⟩
      have ha_eq : a = e.symm (p : ℤ) * e.symm k := by
        apply e.injective; simp [hk]
      rw [ha_eq]
      exact w'.maximalIdeal.asIdeal.mul_mem_right _ hp_in_w'
    have heq_id : w.maximalIdeal.asIdeal = w'.maximalIdeal.asIdeal :=
      w.maximalIdeal.isMaximal.eq_of_le w'.maximalIdeal.isPrime.ne_top hle_id
    exact (FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext heq_id)).symm
  have hres_int : ∀ x : ℚ, w x ≤ 1 → ∃ m : ℤ, w (x - (m : ℚ)) < 1 := by
    intro x hx
    have hval_le1 : w.maximalIdeal.valuation ℚ x ≤ 1 := valuation_le_one_of_finitePlace_le_one w hx
    obtain ⟨a, t, hat⟩ := w.maximalIdeal.exists_primeCompl_mul_eq_of_integer x hval_le1
    let aZ : ℤ := e a
    let tZ : ℤ := e t.1
    have ht_ndiv : ¬ (p : ℤ) ∣ tZ := by
      intro hdvd
      have hlt : w (tZ : ℚ) < 1 := (hdiv_iff tZ).mpr hdvd
      rw [← Rat.ringOfIntegersEquiv_symm_apply_coe tZ, ← FinitePlace.norm_embedding_eq,
        FinitePlace.norm_lt_one_iff_mem ℚ w.maximalIdeal] at hlt
      have ht_eq : Rat.ringOfIntegersEquiv.symm tZ = t.1 := e.symm_apply_apply t.1
      rw [ht_eq] at hlt
      exact t.2 hlt
    have hcop : IsCoprime (p : ℤ) tZ := by
      have hgcd : Int.gcd (p : ℤ) tZ = 1 :=
        hp_prime.coprime_iff_not_dvd.mpr fun hd => ht_ndiv (Int.natCast_dvd.mpr hd)
      exact Int.isCoprime_iff_gcd_eq_one.mpr hgcd
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨aZ * v, ?_⟩
    have hx_eq : x * (tZ : ℚ) = (aZ : ℚ) := by
      have h1 : ((tZ : ℤ) : ℚ) = algebraMap (𝓞 ℚ) ℚ t.1 := Rat.ringOfIntegersEquiv_apply_coe t.1
      have h2 : ((aZ : ℤ) : ℚ) = algebraMap (𝓞 ℚ) ℚ a := Rat.ringOfIntegersEquiv_apply_coe a
      rw [h1, h2]; exact hat
    have ht_ne : (tZ : ℚ) ≠ 0 := by
      intro h0; exact ht_ndiv (by have : tZ = 0 := Int.cast_eq_zero.mp h0; rw [this]; exact dvd_zero _)
    have hdiff : x - ((aZ * v : ℤ) : ℚ) = ((aZ * u * (p : ℤ) : ℤ) : ℚ) / (tZ : ℚ) := by
      field_simp [ht_ne]
      have huv_Q : (u : ℚ) * (p : ℚ) + (v : ℚ) * (tZ : ℚ) = 1 := by exact_mod_cast huv
      push_cast
      linear_combination hx_eq - (aZ : ℚ) * huv_Q
    rw [hdiff, map_div₀]
    have hnum_lt : w ((aZ * u * (p : ℤ) : ℤ) : ℚ) < 1 :=
      (hdiv_iff _).mpr ⟨aZ * u, by ring⟩
    have hden_eq1 : w (tZ : ℚ) = 1 := by
      have hle1 : w (tZ : ℚ) ≤ 1 := by
        rw [← Rat.ringOfIntegersEquiv_symm_apply_coe tZ, ← FinitePlace.norm_embedding_eq]
        exact FinitePlace.norm_le_one ℚ w.maximalIdeal _
      exact le_antisymm hle1 (le_of_not_gt fun hlt => ht_ndiv ((hdiv_iff tZ).mp hlt))
    rw [hden_eq1, div_one]
    exact hnum_lt
  exact ⟨p, hp_prime, hwp_lt1, hwp_half, hother, hdiv_iff, hres_int⟩

/-- Canonical ring homomorphism `ℤ →+* ResField w` at a finite place `w : FinitePlace ℚ`. -/
noncomputable def intToRes (w : FinitePlace ℚ) : ℤ →+* ResField w :=
  (resMk w).comp
    { toFun := fun m : ℤ => ⟨(m : ℚ), by
        show w (m : ℚ) ≤ 1
        rw [← Rat.ringOfIntegersEquiv_symm_apply_coe m, ← FinitePlace.norm_embedding_eq]
        exact FinitePlace.norm_le_one ℚ w.maximalIdeal _⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }

lemma intToRes_surjective (w : FinitePlace ℚ) : Function.Surjective (intToRes w) := by
  obtain ⟨_, _, _, _, _, _, hres⟩ := exists_rat_prime_of_finitePlace w
  intro c
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨m, hm⟩ := hres x.1 x.2
  refine ⟨m, ?_⟩
  rw [← sub_eq_zero]
  change resMk w ⟨(m : ℚ), _⟩ - resMk w x = 0
  rw [← map_sub, resMk_eq_zero_iff]
  change w ((m : ℚ) - x.1) < 1
  rw [← neg_sub, map_neg_eq_map]
  exact hm

/-- **Unimodular integer graph-shear lift (`GL_D(ℤ)`)**:
for any finite place `w : FinitePlace ℚ` and any `r`-dimensional subspace `U ≤ (ResField w)^D`,
there exists an integer matrix `V ∈ GL_D(ℤ)` (`V.det = 1 ∨ V.det = -1`) whose reduction mod `w`
maps the first `r` standard basis vectors onto `U`! -/
lemma exists_unimodular_int_graph_basis {D r : ℕ} (hr : r ≤ D) (w : FinitePlace ℚ)
    (U : Submodule (ResField w) (Fin D → ResField w))
    (hdim : Module.finrank (ResField w) U = r) :
    ∃ V : Matrix (Fin D) (Fin D) ℤ, (V.det = 1 ∨ V.det = -1) ∧
      ∀ v : Fin D → ResField w,
        v ∈ U ↔ ∀ b : Fin (D - r),
          ((V.map (intToRes w))⁻¹ *ᵥ v) (blockSplitEquiv (Nat.add_sub_of_le hr) (Sum.inr b)) = 0 := by
  classical
  let F := ResField w
  let hsum : r + (D - r) = D := Nat.add_sub_of_le hr
  let bU : Module.Basis (Fin r) F U := (Module.finBasis F U).reindex (finCongr hdim)
  let M_U : Matrix (Fin D) (Fin r) F := fun p j => (bU j : Fin D → F) p
  have hM_U_inj : Function.Injective (Matrix.toLin' M_U) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hy
    have hsumU : ∑ j : Fin r, y j • (bU j : U) = 0 := by
      apply Subtype.ext; ext p
      have hp := congrFun hy p
      simpa [Matrix.mulVec, dotProduct, M_U, mul_comm] using hp
    exact funext (Fintype.linearIndependent_iff.mp bU.linearIndependent y hsumU)
  have hI_ex : ∃ I : Fin r ↪ Fin D, (M_U.submatrix I id).det ≠ 0 := by
    let trivVal : AbsoluteValue F ℝ :=
      { toFun := fun x => if x = 0 then 0 else 1
        map_mul' := fun x y => by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
        nonneg' := fun x => by split_ifs <;> norm_num
        eq_zero' := fun x => by by_cases hx : x = 0 <;> simp [hx]
        add_le' := fun x y => by
          by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hxy : x + y = 0 <;> simp [hx, hy, hxy] }
    have ⟨hr', hpos⟩ := extMaxNorm_pos_of_injective trivVal hM_U_inj
    obtain ⟨I, hI⟩ := exists_eq_extMaxNorm hr' trivVal M_U
    refine ⟨I, fun h0 => ?_⟩
    rw [h0, map_zero] at hI
    linarith
  obtain ⟨I, hI_det⟩ := hI_ex
  let B : Matrix (Fin r) (Fin r) F := M_U.submatrix I id
  have hB_u : IsUnit B.det := isUnit_iff_ne_zero.mpr hI_det
  let M' : Matrix (Fin D) (Fin r) F := M_U * B⁻¹
  have hM'_I : ∀ a j : Fin r, M' (I a) j = if a = j then 1 else 0 := fun a j => by
    have hmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB_u
    have h1 := congrFun (congrFun hmul a) j
    simpa [M', B, Matrix.mul_apply, Matrix.one_apply] using h1
  let S : Finset (Fin D) := Finset.univ.image I
  have hS_card : S.card = r := by
    rw [Finset.card_image_of_injective _ I.injective, Finset.card_univ, Fintype.card_fin]
  have hSc_card : Sᶜ.card = D - r := by
    rw [Finset.card_compl, Fintype.card_fin, hS_card]
  let e₁ : Fin r ≃ (S : Set (Fin D)) :=
    Equiv.ofBijective (fun j => ⟨I j, Finset.mem_coe.mpr (Finset.mem_image_of_mem I (Finset.mem_univ j))⟩)
      ⟨fun j₁ j₂ h => I.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, _, rfl⟩
        exact ⟨j, rfl⟩⟩
  let e₂ : Fin (D - r) ≃ ((S : Set (Fin D))ᶜ : Set (Fin D)) :=
    (Fintype.equivFinOfCardEq (by
      have : Fintype.card ((S : Set (Fin D))ᶜ : Set (Fin D)) = Sᶜ.card := by
        rw [Fintype.card_of_subtype Sᶜ (fun x => by simp)]
      rw [this, hSc_card])).symm
  let σ : Equiv.Perm (Fin D) :=
    (blockSplitEquiv hsum).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl (S : Set (Fin D))))
  have hσ_inl : ∀ j : Fin r, σ (blockSplitEquiv hsum (Sum.inl j)) = I j := fun j => by
    simp only [σ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.Set.sumCompl_apply_inl]
    rfl
  let Cbar : Matrix (Fin (D - r)) (Fin r) F := fun b j => M' (σ (blockSplitEquiv hsum (Sum.inr b))) j
  let C_Z : Matrix (Fin (D - r)) (Fin r) ℤ := fun b j => Classical.choose (intToRes_surjective w (Cbar b j))
  have hC_map : C_Z.map (intToRes w) = Cbar := by
    ext b j; exact Classical.choose_spec (intToRes_surjective w (Cbar b j))
  let L_Z : Matrix (Fin D) (Fin D) ℤ :=
    Matrix.reindex (blockSplitEquiv hsum) (blockSplitEquiv hsum) (Matrix.fromBlocks 1 0 C_Z 1)
  let P_σ : Matrix (Fin D) (Fin D) ℤ := Matrix.submatrix (1 : Matrix (Fin D) (Fin D) ℤ) (σ.symm : Fin D → Fin D) id
  let V : Matrix (Fin D) (Fin D) ℤ := P_σ * L_Z
  have hL_det : L_Z.det = 1 := by
    dsimp only [L_Z]
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hP_det : P_σ.det = 1 ∨ P_σ.det = -1 := by
    have h1 : P_σ.det = (Equiv.Perm.sign σ.symm : ℤ) := by
      dsimp only [P_σ]
      rw [Matrix.det_permute, Matrix.det_one, mul_one]; simp
    rw [h1]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with h | h
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  have hV_det : V.det = 1 ∨ V.det = -1 := by
    dsimp only [V]
    rw [Matrix.det_mul, hL_det, mul_one]
    exact hP_det
  let Vbar : Matrix (Fin D) (Fin D) F := V.map (intToRes w)
  have hVbar_u : IsUnit Vbar.det := by
    rw [show Vbar.det = intToRes w V.det from (RingHom.map_det (intToRes w) V).symm]
    rcases hV_det with h1 | h1
    · rw [h1, map_one]; exact isUnit_one
    · rw [h1, map_neg, map_one]; exact isUnit_one.neg
  have hVbar_cols : ∀ (p : Fin D) (j : Fin r),
      Vbar p (blockSplitEquiv hsum (Sum.inl j)) = M' p j := by
    intro p j
    have hV_ent : V p (blockSplitEquiv hsum (Sum.inl j)) =
        L_Z (σ.symm p) (blockSplitEquiv hsum (Sum.inl j)) := by
      dsimp only [V, Matrix.mul_apply, P_σ, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
      rw [Finset.sum_eq_single (σ.symm p)]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    change intToRes w (V p (blockSplitEquiv hsum (Sum.inl j))) = M' p j
    rw [hV_ent]
    obtain ⟨s, hs⟩ : ∃ s, blockSplitEquiv hsum s = σ.symm p :=
      ⟨(blockSplitEquiv hsum).symm (σ.symm p), (blockSplitEquiv hsum).apply_symm_apply _⟩
    rw [← hs]
    have hp_eq : p = σ (blockSplitEquiv hsum s) := by rw [hs, Equiv.apply_symm_apply]
    cases s with
    | inl a =>
      have hL_val : L_Z (blockSplitEquiv hsum (Sum.inl a)) (blockSplitEquiv hsum (Sum.inl j)) =
          if a = j then 1 else 0 := by
        dsimp only [L_Z]
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      rw [hL_val, hp_eq, hσ_inl a, hM'_I a j]
      by_cases haj : a = j
      · subst haj; simp
      · simp [haj]
    | inr b =>
      have hL_val : L_Z (blockSplitEquiv hsum (Sum.inr b)) (blockSplitEquiv hsum (Sum.inl j)) = C_Z b j := by
        dsimp only [L_Z]
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
          Matrix.fromBlocks_apply₂₁]
      rw [hL_val, hp_eq]
      have hc := congrFun (congrFun hC_map b) j
      simpa [Cbar, Matrix.map_apply] using hc
  refine ⟨V, hV_det, fun v => ?_⟩
  constructor
  · intro hv b
    let y0 : Fin r → F := bU.repr ⟨v, hv⟩
    have hv_eq : M_U *ᵥ y0 = v := by
      ext p
      have h1 := congrArg (fun u : U => (u : Fin D → F) p) (bU.sum_repr ⟨v, hv⟩)
      change (M_U *ᵥ y0) p = (⟨v, hv⟩ : U).1 p
      rw [← h1]
      simp only [M_U, Matrix.mulVec, dotProduct, y0, Submodule.coe_sum, Finset.sum_apply,
        SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    let y : Fin r → F := B *ᵥ y0
    have hv_M' : M' *ᵥ y = v := by
      dsimp only [M', y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul B hB_u, Matrix.mul_one, hv_eq]
    let z : Fin D → F := fun q => match (blockSplitEquiv hsum).symm q with
      | Sum.inl j => y j
      | Sum.inr _ => 0
    have hVz : Vbar *ᵥ z = v := by
      rw [← hv_M']
      ext p
      rw [Matrix.mulVec, dotProduct, ← (blockSplitEquiv hsum).sum_comp, Fintype.sum_sum_type]
      have h0 : ∑ b' : Fin (D - r), Vbar p (blockSplitEquiv hsum (Sum.inr b')) *
          z (blockSplitEquiv hsum (Sum.inr b')) = 0 :=
        Finset.sum_eq_zero fun b' _ => by
          have hz0 : z (blockSplitEquiv hsum (Sum.inr b')) = 0 := by
            dsimp only [z]; rw [Equiv.symm_apply_apply]
          rw [hz0, mul_zero]
      rw [h0, add_zero, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hzj : z (blockSplitEquiv hsum (Sum.inl j)) = y j := by
        dsimp only [z]; rw [Equiv.symm_apply_apply]
      rw [hzj, hVbar_cols p j]
    have hinv : Vbar⁻¹ *ᵥ v = z := by
      rw [← hVz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Vbar hVbar_u, Matrix.one_mulVec]
    rw [hinv]; dsimp only [z]; rw [Equiv.symm_apply_apply]
  · intro hzero
    let z : Fin D → F := Vbar⁻¹ *ᵥ v
    let y : Fin r → F := fun j => z (blockSplitEquiv hsum (Sum.inl j))
    have hv_M' : M' *ᵥ y = v := by
      have hVz : Vbar *ᵥ z = v := by
        dsimp only [z]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Vbar hVbar_u, Matrix.one_mulVec]
      rw [← hVz]
      ext p
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, ← (blockSplitEquiv hsum).sum_comp, Fintype.sum_sum_type]
      have h0 : ∑ b' : Fin (D - r), Vbar p (blockSplitEquiv hsum (Sum.inr b')) *
          z (blockSplitEquiv hsum (Sum.inr b')) = 0 :=
        Finset.sum_eq_zero fun b' _ => by
          have hz0 : z (blockSplitEquiv hsum (Sum.inr b')) = 0 := hzero b'
          rw [hz0, mul_zero]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [y, hVbar_cols p j]
    let y0 : Fin r → F := B⁻¹ *ᵥ y
    have hv_MU : M_U *ᵥ y0 = v := by
      rw [← hv_M']
      dsimp only [M', y0]; rw [Matrix.mulVec_mulVec]
    rw [← hv_MU]
    have hmem : M_U *ᵥ y0 = ∑ j : Fin r, y0 j • (bU j : Fin D → F) := by
      ext p; simp [M_U, Matrix.mulVec, dotProduct, mul_comm]
    rw [hmem]
    exact Submodule.sum_mem U fun j _ => U.smul_mem (y0 j) (bU j).2

/-- **Global Bad-Prime Reduction over `ℚ`**:
Every full integer matrix tuple `M : ι → Mat_D(ℤ)` (`1 ≤ D`) is `GL_D(ℚ) × GL_D(ℚ)`-equivalent
to an integer tuple `N : ι → Mat_D(ℤ)` whose local non-archimedean capacity equals `1` at
EVERY finite place `w : FinitePlace ℚ` (`qFin w N_ℚ = 1`), with
`gurvitsOpCap N_ℂ = exp(2 * DB M_ℚ) ≤ gurvitsOpCap M_ℂ`! -/
theorem bad_prime_reduction_rat {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) ℤ)
    (hfull : IsFull (fun i => (M i).map (Int.castRingHom ℚ))) :
    ∃ (P Q : Matrix (Fin D) (Fin D) ℚ) (N : ι → Matrix (Fin D) (Fin D) ℤ),
      IsUnit P.det ∧ IsUnit Q.det ∧
      (∀ i, P * (M i).map (Int.castRingHom ℚ) * Q = (N i).map (Int.castRingHom ℚ)) ∧
      (∀ w : FinitePlace ℚ, qFin w (fun i => (N i).map (Int.castRingHom ℚ)) = 1) ∧
      gurvitsOpCap (fun i => (N i).map (Int.castRingHom ℂ)) =
        Real.exp (2 * DB (fun i => (M i).map (Int.castRingHom ℚ))) ∧
      gurvitsOpCap (fun i => (N i).map (Int.castRingHom ℂ)) ≤
        gurvitsOpCap (fun i => (M i).map (Int.castRingHom ℂ)) := by
  classical
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep_pos : 0 < Real.log 2 / (D : ℝ) := div_pos (Real.log_pos one_lt_two) hD_pos
  -- Prove existence of `(P, Q, N)` with `∀ w, qFin w N_ℚ = 1` and `|P.det * Q.det| ≤ 1` by induction on `k`!
  have haux : ∀ k : ℕ, ∀ M : ι → Matrix (Fin D) (Fin D) ℤ,
      IsFull (fun i => (M i).map (Int.castRingHom ℚ)) →
      (- ∑' w : FinitePlace ℚ, Real.log (qFin w (fun i => (M i).map (Int.castRingHom ℚ)))) <
        (k : ℝ) * (Real.log 2 / (D : ℝ)) →
      ∃ (P Q : Matrix (Fin D) (Fin D) ℚ) (N : ι → Matrix (Fin D) (Fin D) ℤ),
        IsUnit P.det ∧ IsUnit Q.det ∧
        (∀ i, P * (M i).map (Int.castRingHom ℚ) * Q = (N i).map (Int.castRingHom ℚ)) ∧
        (∀ w : FinitePlace ℚ, qFin w (fun i => (N i).map (Int.castRingHom ℚ)) = 1) := by
    intro k
    induction k with
    | zero =>
      intro M hfullM hlt0
      have hle0 : ∑' w : FinitePlace ℚ, Real.log (qFin w (fun i => (M i).map (Int.castRingHom ℚ))) ≤ 0 := by
        have hsum : Summable (fun w : FinitePlace ℚ => Real.log (qFin w (fun i => (M i).map (Int.castRingHom ℚ)))) := by
          have hs := (summable_finWeight_log_qFin hD hfullM).mul_left (finWeight ℚ)⁻¹
          convert hs using 1; funext w; rw [← mul_assoc, inv_mul_cancel₀ (finWeight_pos ℚ).ne', one_mul]
        rw [← (tsum_zero : (∑' _ : FinitePlace ℚ, (0 : ℝ)) = 0)]
        exact hsum.tsum_le_tsum (fun w => Real.log_nonpos (qFin_pos hD hfullM w).le (qFin_int_le_one M w)) summable_zero
      simp only [Nat.cast_zero, zero_mul] at hlt0
      linarith
    | succ k ih =>
      intro M hfullM hlt
      let M_Q : ι → Matrix (Fin D) (Fin D) ℚ := fun i => (M i).map (Int.castRingHom ℚ)
      by_cases hall1 : ∀ w : FinitePlace ℚ, qFin w M_Q = 1
      · exact ⟨1, 1, M, by rw [Matrix.det_one]; exact isUnit_one, by rw [Matrix.det_one]; exact isUnit_one,
          fun i => by simp, hall1⟩
      · push Not at hall1
        obtain ⟨w, hw_ne1⟩ := hall1
        have hM_int : ∀ i r c, w (M_Q i r c) ≤ 1 := fun i r c => by
          change w ((M i r c : ℤ) : ℚ) ≤ 1
          rw [← Rat.ringOfIntegersEquiv_symm_apply_coe (M i r c), ← FinitePlace.norm_embedding_eq]
          exact FinitePlace.norm_le_one ℚ w.maximalIdeal _
        have hred_eq : reduceTuple w M_Q hM_int = fun i => (M i).map (intToRes w) := by
          funext i; ext r c; rfl
        have hred_not_full : ¬ IsFull (fun i => (M i).map (intToRes w)) := fun hf =>
          hw_ne1 (qFin_eq_one_of_full_reduction hD w hM_int (hred_eq ▸ hf))
        obtain ⟨p, hp_prime, hwp_lt1, hwp_half, hother, hdiv_iff, _⟩ := exists_rat_prime_of_finitePlace w
        have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
        have hwp_pos : 0 < w (p : ℚ) := FinitePlace.pos_iff.mpr hp_ne
        unfold IsFull at hred_not_full
        push Not at hred_not_full
        obtain ⟨Ubar, hlt_dim⟩ := hred_not_full
        set b := Module.finrank (ResField w) Ubar
        set a := Module.finrank (ResField w) (imageSpan (fun i => (M i).map (intToRes w)) Ubar)
        have hbD : b ≤ D := by simpa using Submodule.finrank_le Ubar
        have haD : a ≤ D := by omega
        obtain ⟨V_Z, hV_det, hV_mem⟩ := exists_unimodular_int_graph_basis hbD w Ubar rfl
        obtain ⟨U0_Z, hU0_det, hU0_mem⟩ := exists_unimodular_int_graph_basis haD w
          (imageSpan (fun i => (M i).map (intToRes w)) Ubar) rfl
        let U_Z : Matrix (Fin D) (Fin D) ℤ := U0_Z.det • U0_Z.adjugate
        have hU_mul_U0 : U_Z * U0_Z = 1 := by
          dsimp only [U_Z]
          rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
          rcases hU0_det with h1 | h1 <;> simp [h1]
        have hU_det : U_Z.det = 1 ∨ U_Z.det = -1 := by
          have h1 : U_Z.det * U0_Z.det = 1 := by rw [← Matrix.det_mul, hU_mul_U0, Matrix.det_one]
          rcases hU0_det with h | h
          · left; rw [h, mul_one] at h1; exact h1
          · right; rw [h, mul_neg_one] at h1; omega
        let N₁ : ι → Matrix (Fin D) (Fin D) ℤ := fun i => U_Z * M i * V_Z
        have hdiv_block : ∀ i (r c : Fin D), a ≤ r.1 → c.1 < b → (p : ℤ) ∣ N₁ i r c := by
          intro i r c hr hc
          rw [← hdiv_iff]
          rw [← resMk_eq_zero_iff w ⟨((N₁ i r c : ℤ) : ℚ), by
            show w ((N₁ i r c : ℤ) : ℚ) ≤ 1
            rw [← Rat.ringOfIntegersEquiv_symm_apply_coe (N₁ i r c), ← FinitePlace.norm_embedding_eq]
            exact FinitePlace.norm_le_one ℚ w.maximalIdeal _⟩]
          change intToRes w (N₁ i r c) = 0
          let Vbar := V_Z.map (intToRes w)
          let U0bar := U0_Z.map (intToRes w)
          let Ubar_mat := U_Z.map (intToRes w)
          have hVbar_u : IsUnit Vbar.det := by
            rw [show Vbar.det = intToRes w V_Z.det from (RingHom.map_det (intToRes w) V_Z).symm]
            rcases hV_det with h1 | h1
            · rw [h1, map_one]; exact isUnit_one
            · rw [h1, map_neg, map_one]; exact isUnit_one.neg
          have hU0bar_u : IsUnit U0bar.det := by
            rw [show U0bar.det = intToRes w U0_Z.det from (RingHom.map_det (intToRes w) U0_Z).symm]
            rcases hU0_det with h1 | h1
            · rw [h1, map_one]; exact isUnit_one
            · rw [h1, map_neg, map_one]; exact isUnit_one.neg
          have hUbar_inv : Ubar_mat = U0bar⁻¹ := by
            have hmul : Ubar_mat * U0bar = 1 := by
              dsimp only [Ubar_mat, U0bar]
              rw [← Matrix.map_mul, hU_mul_U0, Matrix.map_one (intToRes w) (map_zero _) (map_one _)]
            calc Ubar_mat = Ubar_mat * (U0bar * U0bar⁻¹) := by rw [Matrix.mul_nonsing_inv U0bar hU0bar_u, Matrix.mul_one]
              _ = (Ubar_mat * U0bar) * U0bar⁻¹ := (Matrix.mul_assoc _ _ _).symm
              _ = U0bar⁻¹ := by rw [hmul, Matrix.one_mul]
          have hN₁_map : intToRes w (N₁ i r c) = (U0bar⁻¹ * (M i).map (intToRes w) * Vbar) r c := by
            have h : (N₁ i).map (intToRes w) = U0bar⁻¹ * (M i).map (intToRes w) * Vbar := by
              change (U_Z * M i * V_Z).map (intToRes w) = U0bar⁻¹ * (M i).map (intToRes w) * Vbar
              rw [Matrix.map_mul, Matrix.map_mul]
              change Ubar_mat * (M i).map (intToRes w) * Vbar = _
              rw [hUbar_inv]
            exact congrFun (congrFun h r) c
          rw [hN₁_map]
          have hcol_in_U : Vbar *ᵥ Pi.single c (1 : ResField w) ∈ Ubar := by
            rw [hV_mem]; intro b₂
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Vbar hVbar_u, Matrix.one_mulVec]
            refine Pi.single_eq_of_ne (fun h => ?_) 1
            have hval := congrArg Fin.val h
            simp only [blockSplitEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
              Fin.val_cast, Fin.val_natAdd] at hval; omega
          have him_in : (M i).map (intToRes w) *ᵥ (Vbar *ᵥ Pi.single c 1) ∈
              imageSpan (fun j => (M j).map (intToRes w)) Ubar :=
            le_iSup (fun j => Ubar.map (Matrix.toLin' ((M j).map (intToRes w)))) i ⟨_, hcol_in_U, rfl⟩
          let r₂ : Fin (D - a) := ⟨r.1 - a, by omega⟩
          have hr_eq : blockSplitEquiv (Nat.add_sub_of_le haD) (Sum.inr r₂) = r := by
            ext; simp [blockSplitEquiv, r₂]; omega
          have hzero := (hU0_mem _).mp him_in r₂
          rw [hr_eq] at hzero
          have hmat : (U0bar⁻¹ * (M i).map (intToRes w) * Vbar) r c =
              (U0bar⁻¹ *ᵥ ((M i).map (intToRes w) *ᵥ (Vbar *ᵥ Pi.single c 1))) r := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          rw [hmat, hzero]
        let N_new : ι → Matrix (Fin D) (Fin D) ℤ := fun i r c =>
          if a ≤ r.1 ∧ c.1 < b then N₁ i r c / (p : ℤ)
          else if r.1 < a ∧ b ≤ c.1 then N₁ i r c * (p : ℤ)
          else N₁ i r c
        let H_sc : Matrix (Fin D) (Fin D) ℚ := Matrix.diagonal fun r : Fin D => if r.1 < a then 1 else (p : ℚ)⁻¹
        let G_sc : Matrix (Fin D) (Fin D) ℚ := Matrix.diagonal fun c : Fin D => if c.1 < b then 1 else (p : ℚ)
        let P₁ : Matrix (Fin D) (Fin D) ℚ := H_sc * U_Z.map (Int.castRingHom ℚ)
        let Q₁ : Matrix (Fin D) (Fin D) ℚ := V_Z.map (Int.castRingHom ℚ) * G_sc
        have hH_u : IsUnit H_sc.det := by
          rw [Matrix.det_diagonal]
          exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun r _ => by
            split_ifs; exact one_ne_zero; exact inv_ne_zero hp_ne)
        have hG_u : IsUnit G_sc.det := by
          rw [Matrix.det_diagonal]
          exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun c _ => by
            split_ifs; exact one_ne_zero; exact hp_ne)
        have hU_Q_det : (U_Z.map (Int.castRingHom ℚ)).det = 1 ∨ (U_Z.map (Int.castRingHom ℚ)).det = -1 := by
          rw [show (U_Z.map (Int.castRingHom ℚ)).det = (U_Z.det : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) U_Z).symm]
          rcases hU_det with h | h <;> simp [h]
        have hV_Q_det : (V_Z.map (Int.castRingHom ℚ)).det = 1 ∨ (V_Z.map (Int.castRingHom ℚ)).det = -1 := by
          rw [show (V_Z.map (Int.castRingHom ℚ)).det = (V_Z.det : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) V_Z).symm]
          rcases hV_det with h | h <;> simp [h]
        have hU_Q_u : IsUnit (U_Z.map (Int.castRingHom ℚ)).det := by
          rcases hU_Q_det with h | h <;> rw [h]; exact isUnit_one; exact isUnit_one.neg
        have hV_Q_u : IsUnit (V_Z.map (Int.castRingHom ℚ)).det := by
          rcases hV_Q_det with h | h <;> rw [h]; exact isUnit_one; exact isUnit_one.neg
        have hP₁_u : IsUnit P₁.det := by rw [Matrix.det_mul]; exact hH_u.mul hU_Q_u
        have hQ₁_u : IsUnit Q₁.det := by rw [Matrix.det_mul]; exact hV_Q_u.mul hG_u
        have hN_new_Q : ∀ i, P₁ * M_Q i * Q₁ = (N_new i).map (Int.castRingHom ℚ) := by
          intro i; ext r c
          have h1 : P₁ * M_Q i * Q₁ = H_sc * (N₁ i).map (Int.castRingHom ℚ) * G_sc := by
            dsimp only [P₁, Q₁, N₁, M_Q]
            simp only [Matrix.map_mul, Matrix.mul_assoc]
          rw [h1]
          simp only [H_sc, G_sc, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply,
            Int.coe_castRingHom]
          dsimp only [N_new]
          by_cases hr : r.1 < a <;> by_cases hc : c.1 < b
          · have hnr : ¬ a ≤ r.1 := by omega
            have hnc : ¬ b ≤ c.1 := by omega
            simp [hr, hc, hnr]
          · have hnr : ¬ a ≤ r.1 := by omega
            have hbc : b ≤ c.1 := by omega
            simp [hr, hc, hnr, hbc]
          · have har : a ≤ r.1 := by omega
            simp only [hr, hc, har, ↓reduceIte, and_self, mul_one]
            obtain ⟨q, hq⟩ := hdiv_block i r c har hc
            rw [hq, Int.mul_ediv_cancel_left q (by exact_mod_cast hp_prime.ne_zero : (p : ℤ) ≠ 0)]
            push_cast; field_simp [hp_ne]
          · have har : a ≤ r.1 := by omega
            simp only [hr, hc, ↓reduceIte, and_false, false_and]
            field_simp [hp_ne]
        have hN_new_full : IsFull (fun i => (N_new i).map (Int.castRingHom ℚ)) := by
          have heq : (fun i => (N_new i).map (Int.castRingHom ℚ)) = fun i => P₁ * M_Q i * Q₁ :=
            funext fun i => (hN_new_Q i).symm
          rw [heq]; exact isFull_mul_mul hP₁_u hQ₁_u hfullM
        -- Compute `P₁.det * Q₁.det = ± p^{-(b - a)}`!
        have hPQ_det_abs : ∀ w' : FinitePlace ℚ, w' (P₁.det * Q₁.det) = (w' (p : ℚ))⁻¹ ^ (b - a) := by
          intro w'
          have hH_det : H_sc.det = (p : ℚ)⁻¹ ^ (D - a) := by
            rw [Matrix.det_diagonal, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin D => r.1 < a)]
            have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin D => r.1 < a), (if r.1 < a then (1 : ℚ) else (p : ℚ)⁻¹) = 1 :=
              Finset.prod_eq_one fun r hr => by simp [(Finset.mem_filter.mp hr).2]
            have hcard : (Finset.univ.filter fun r : Fin D => ¬ r.1 < a).card = D - a := by
              have hbi : (Finset.univ.filter fun r : Fin D => ¬ r.1 < a) =
                  Finset.image (fun j : Fin (D - a) => (⟨a + j.1, by omega⟩ : Fin D)) Finset.univ := by
                ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun hr => ⟨⟨r.1 - a, by omega⟩, by ext; dsimp; omega⟩, fun ⟨j, hj⟩ => by rw [← hj]; dsimp; omega⟩
              rw [hbi, Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
                Finset.card_univ, Fintype.card_fin]
            have h2 : ∏ r ∈ Finset.univ.filter (fun r : Fin D => ¬ r.1 < a), (if r.1 < a then (1 : ℚ) else (p : ℚ)⁻¹) =
                (p : ℚ)⁻¹ ^ (D - a) := by
              trans ∏ _ ∈ Finset.univ.filter (fun r : Fin D => ¬ r.1 < a), (p : ℚ)⁻¹
              · exact Finset.prod_congr rfl fun r hr => by simp [(Finset.mem_filter.mp hr).2]
              · rw [Finset.prod_const, hcard]
            rw [h1, one_mul, h2]
          have hG_det : G_sc.det = (p : ℚ) ^ (D - b) := by
            rw [Matrix.det_diagonal, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c : Fin D => c.1 < b)]
            have h1 : ∏ c ∈ Finset.univ.filter (fun c : Fin D => c.1 < b), (if c.1 < b then (1 : ℚ) else (p : ℚ)) = 1 :=
              Finset.prod_eq_one fun c hc => by simp [(Finset.mem_filter.mp hc).2]
            have hcard : (Finset.univ.filter fun c : Fin D => ¬ c.1 < b).card = D - b := by
              have hbi : (Finset.univ.filter fun c : Fin D => ¬ c.1 < b) =
                  Finset.image (fun j : Fin (D - b) => (⟨b + j.1, by omega⟩ : Fin D)) Finset.univ := by
                ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun hc => ⟨⟨c.1 - b, by omega⟩, by ext; dsimp; omega⟩, fun ⟨j, hj⟩ => by rw [← hj]; dsimp; omega⟩
              rw [hbi, Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
                Finset.card_univ, Fintype.card_fin]
            have h2 : ∏ c ∈ Finset.univ.filter (fun c : Fin D => ¬ c.1 < b), (if c.1 < b then (1 : ℚ) else (p : ℚ)) =
                (p : ℚ) ^ (D - b) := by
              trans ∏ _ ∈ Finset.univ.filter (fun c : Fin D => ¬ c.1 < b), (p : ℚ)
              · exact Finset.prod_congr rfl fun c hc => by simp [(Finset.mem_filter.mp hc).2]
              · rw [Finset.prod_const, hcard]
            rw [h1, one_mul, h2]
          have hU1 : w' (U_Z.map (Int.castRingHom ℚ)).det = 1 := by
            rcases hU_Q_det with h | h <;> rw [h] <;> simp
          have hV1 : w' (V_Z.map (Int.castRingHom ℚ)).det = 1 := by
            rcases hV_Q_det with h | h <;> rw [h] <;> simp
          have hsplit : D - a = (b - a) + (D - b) := by omega
          simp only [P₁, Q₁, Matrix.det_mul, map_mul, hH_det, hG_det, hU1, hV1, mul_one, one_mul, map_pow, map_inv₀]
          rw [hsplit, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ (FinitePlace.pos_iff.mpr hp_ne).ne', one_pow, mul_one]
        have hq_other : ∀ w' : FinitePlace ℚ, w' ≠ w →
            qFin w' (fun i => (N_new i).map (Int.castRingHom ℚ)) = qFin w' M_Q := fun w' hne => by
          have heq : (fun i => (N_new i).map (Int.castRingHom ℚ)) = fun i => P₁ * M_Q i * Q₁ :=
            funext fun i => (hN_new_Q i).symm
          rw [heq, qFin_mul_mul w' M_Q hP₁_u hQ₁_u, hPQ_det_abs w', hother w' hne, inv_one, one_pow,
            Real.one_rpow, mul_one]
        have hq_w_ge : qFin w M_Q * (2 : ℝ) ^ ((1 : ℝ) / (D : ℝ)) ≤
            qFin w (fun i => (N_new i).map (Int.castRingHom ℚ)) := by
          have heq : (fun i => (N_new i).map (Int.castRingHom ℚ)) = fun i => P₁ * M_Q i * Q₁ :=
            funext fun i => (hN_new_Q i).symm
          rw [heq, qFin_mul_mul w M_Q hP₁_u hQ₁_u, hPQ_det_abs w]
          refine mul_le_mul_of_nonneg_left ?_ (qFin_pos hD hfullM w).le
          have h2le : (2 : ℝ) ≤ (w (p : ℚ))⁻¹ := by rw [le_inv_comm₀ two_pos hwp_pos]; linarith
          have hpow_ge : (2 : ℝ) ≤ (w (p : ℚ))⁻¹ ^ (b - a) :=
            calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
              _ ≤ (w (p : ℚ))⁻¹ ^ 1 := pow_le_pow_left₀ zero_le_two h2le 1
              _ ≤ (w (p : ℚ))⁻¹ ^ (b - a) := pow_le_pow_right₀ (by linarith) (by omega)
          exact Real.rpow_le_rpow zero_le_two hpow_ge (by positivity)
        -- Decrease the measure by `≥ (Real.log 2) / D`!
        have hsum_M : Summable (fun w' : FinitePlace ℚ => Real.log (qFin w' M_Q)) := by
          have hs := (summable_finWeight_log_qFin hD hfullM).mul_left (finWeight ℚ)⁻¹
          convert hs using 1; funext w'; rw [← mul_assoc, inv_mul_cancel₀ (finWeight_pos ℚ).ne', one_mul]
        have hsum_N : Summable (fun w' : FinitePlace ℚ => Real.log (qFin w' (fun i => (N_new i).map (Int.castRingHom ℚ)))) := by
          have hs := (summable_finWeight_log_qFin hD hN_new_full).mul_left (finWeight ℚ)⁻¹
          convert hs using 1; funext w'; rw [← mul_assoc, inv_mul_cancel₀ (finWeight_pos ℚ).ne', one_mul]
        have hdiff_tsum : (∑' w' : FinitePlace ℚ, Real.log (qFin w' (fun i => (N_new i).map (Int.castRingHom ℚ)))) -
            (∑' w' : FinitePlace ℚ, Real.log (qFin w' M_Q)) =
            Real.log (qFin w (fun i => (N_new i).map (Int.castRingHom ℚ))) - Real.log (qFin w M_Q) := by
          rw [← hsum_N.tsum_sub hsum_M]
          rw [tsum_eq_single w]
          intro w' hne; rw [hq_other w' hne, sub_self]
        have hlog_inc : Real.log 2 / (D : ℝ) ≤
            Real.log (qFin w (fun i => (N_new i).map (Int.castRingHom ℚ))) - Real.log (qFin w M_Q) := by
          have hlog := Real.log_le_log (mul_pos (qFin_pos hD hfullM w) (Real.rpow_pos_of_pos two_pos _)) hq_w_ge
          rw [Real.log_mul (qFin_pos hD hfullM w).ne' (Real.rpow_pos_of_pos two_pos _).ne',
            Real.log_rpow two_pos] at hlog
          change Real.log (qFin w M_Q) + 1 / (D : ℝ) * Real.log 2 ≤ _ at hlog
          have hrew : (1 : ℝ) / (D : ℝ) * Real.log 2 = Real.log 2 / (D : ℝ) := by ring
          linarith
        have hlt_k : (- ∑' w' : FinitePlace ℚ, Real.log (qFin w' (fun i => (N_new i).map (Int.castRingHom ℚ)))) <
            (k : ℝ) * (Real.log 2 / (D : ℝ)) := by
          push_cast at hlt; linarith
        obtain ⟨P₂, Q₂, N, hP₂_u, hQ₂_u, hmul₂, hallN1⟩ := ih N_new hN_new_full hlt_k
        refine ⟨P₂ * P₁, Q₁ * Q₂, N, by rw [Matrix.det_mul]; exact hP₂_u.mul hP₁_u,
          by rw [Matrix.det_mul]; exact hQ₁_u.mul hQ₂_u, fun i => ?_, hallN1⟩
        calc P₂ * P₁ * M_Q i * (Q₁ * Q₂)
            = P₂ * (P₁ * M_Q i * Q₁) * Q₂ := by simp only [Matrix.mul_assoc]
          _ = P₂ * (N_new i).map (Int.castRingHom ℚ) * Q₂ := by rw [hN_new_Q i]
          _ = (N i).map (Int.castRingHom ℚ) := hmul₂ i
  let M_Q : ι → Matrix (Fin D) (Fin D) ℚ := fun i => (M i).map (Int.castRingHom ℚ)
  obtain ⟨k, hk⟩ := exists_nat_gt ((- ∑' w : FinitePlace ℚ, Real.log (qFin w M_Q)) / (Real.log 2 / (D : ℝ)))
  have hlt : (- ∑' w : FinitePlace ℚ, Real.log (qFin w M_Q)) < (k : ℝ) * (Real.log 2 / (D : ℝ)) :=
    (div_lt_iff₀ hstep_pos).mp hk
  obtain ⟨P, Q, N, hP, hQ, hmul, hall1⟩ := haux k M hfull hlt
  let N_Q : ι → Matrix (Fin D) (Fin D) ℚ := fun i => (N i).map (Int.castRingHom ℚ)
  let N_C : ι → Matrix (Fin D) (Fin D) ℂ := fun i => (N i).map (Int.castRingHom ℂ)
  let M_C : ι → Matrix (Fin D) (Fin D) ℂ := fun i => (M i).map (Int.castRingHom ℂ)
  have hN_full : IsFull N_Q := by
    have heq : N_Q = fun i => P * M_Q i * Q := funext fun i => (hmul i).symm
    rw [heq]; exact isFull_mul_mul hP hQ hfull
  have hDB_eq : DB N_Q = DB M_Q := by
    have heq : N_Q = fun i => P * M_Q i * Q := funext fun i => (hmul i).symm
    rw [heq]; exact DB_mul_mul hD hfull hP hQ
  let v₀ : InfinitePlace ℚ := Rat.infinitePlace
  have hNC_eq : (fun i => (N_Q i).map v₀.embedding) = N_C := by
    funext i; ext p q; simp [N_Q, N_C, Matrix.map_apply]
  have hcap_N : gurvitsOpCap N_C = (qArch v₀ N_Q) ^ (2 * D) := by
    rw [← hNC_eq]; exact gurvitsOpCap_eq_qArch_pow hD v₀ hN_full
  have hinf_wt : infWeight v₀ = 1 := by
    have hsum := sum_infWeight_eq_one ℚ
    rw [Fintype.sum_unique] at hsum
    have hv_eq : (default : InfinitePlace ℚ) = v₀ := Subsingleton.elim _ _
    rwa [hv_eq] at hsum
  have hDB_N : DB N_Q = (D : ℝ) * Real.log (qArch v₀ N_Q) := by
    unfold DB
    have hfin0 : ∑' w : FinitePlace ℚ, finWeight ℚ * Real.log (qFin w N_Q) = 0 := by
      simp_rw [show ∀ w, qFin w N_Q = 1 from hall1, Real.log_one, mul_zero, tsum_zero]
    rw [hfin0, add_zero, Fintype.sum_unique]
    have hv_eq : (default : InfinitePlace ℚ) = v₀ := Subsingleton.elim _ _
    rw [hv_eq, hinf_wt, one_mul]
  have hcap_exp : gurvitsOpCap N_C = Real.exp (2 * DB M_Q) := by
    rw [hcap_N, ← hDB_eq, hDB_N]
    have hq_pos : 0 < qArch v₀ N_Q := qArch_pos hD hN_full v₀
    have h1 : 2 * ((D : ℝ) * Real.log (qArch v₀ N_Q)) = Real.log ((qArch v₀ N_Q) ^ (2 * D)) := by
      rw [Real.log_pow]; push_cast; ring
    rw [h1, Real.exp_log (pow_pos hq_pos (2 * D))]
  have hcap_le : gurvitsOpCap N_C ≤ gurvitsOpCap M_C := by
    rw [hcap_exp]
    exact (mai_speicher_sharp_integer_capacity_gap hD M hfull).2.1
  exact ⟨P, Q, N, hP, hQ, hmul, hall1, hcap_exp, hcap_le⟩

end BadPrimeReductionAndMaiSpeicher

end SharpOperatorGap
