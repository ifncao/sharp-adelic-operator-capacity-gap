import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import SharpOperatorGap.RealInequalities
import SharpOperatorGap.Algebraic
import SharpOperatorGap.NonArchMetric
import SharpOperatorGap.ArchMetric

/-!
# Adelic Hermitian/Ultrametric Bundles, Arakelov Degrees, Northcott, and HN Filtrations

For a number field `K` and dimension `D`, an `AdelicMetric K D` equips `K^D` with:
- an invertible complex matrix `archMat v ∈ GL_D(ℂ)` at each infinite place `v : InfinitePlace K`,
- a finite support `finSupp : Finset (FinitePlace K)` and, at each `w ∈ finSupp`, a non-archimedean
  extension `e : NonArchExt K w` together with an invertible matrix `A ∈ GL_D(e.L)` (and the
  standard metric `I_D` over `K` at all `w ∉ finSupp`).

We define:
- normalized place weights `infWeight v = v.mult / [K : ℚ]` and `finWeight K = 1 / [K : ℚ]`
  (since Mathlib's `NumberField.FinitePlace K` already carries the local degree `[K_w : ℚ_p]`),
- the logarithmic product formula `log_product_formula`,
- the Arakelov degree `deg E U` of any `K`-subspace `U ≤ K^D`, proved basis-independent via
  `log_product_formula`,
- `deg_bot`, `deg_top`, `deg_dual_dotPerp` (`deg (dualMetric E) (dotPerp U) = deg E U - deg E ⊤`),
- Northcott finiteness `finite_subspaces_deg_ge` via pivot-normalized bases and Mathlib's
  `NumberField.finite_setOfPred_mulHeight₁_le`,
- the Harder–Narasimhan filtration `exists_hn_filtration`: a strictly ascending chain
  `0 = E_0 < E_1 < ... < E_p = ⊤` with strictly decreasing slopes `a_1 > ... > a_p`, semistable
  layers `E_j / E_{j-1}`, and `p = 1 ↔ IsSemistable E`.
-/

namespace SharpOperatorGap

open Matrix Finset NumberField

section PlaceWeights

variable {K : Type} [Field K] [NumberField K]

/-- Degree `[K : ℚ]` as a real number. -/
noncomputable def Kdeg (K : Type) [Field K] [NumberField K] : ℝ :=
  (Module.finrank ℚ K : ℝ)

lemma Kdeg_pos (K : Type) [Field K] [NumberField K] : 0 < Kdeg K := by
  unfold Kdeg
  exact Nat.cast_pos.mpr Module.finrank_pos

/-- Normalized weight `n_v = [K_v : ℝ] / [K : ℚ]` of an infinite place `v`. -/
noncomputable def infWeight (v : InfinitePlace K) : ℝ :=
  (v.mult : ℝ) / Kdeg K

/-- Normalized weight `1 / [K : ℚ]` for Mathlib's `FinitePlace K` (which already includes `[K_w : ℚ_p]`). -/
noncomputable def finWeight (K : Type) [Field K] [NumberField K] : ℝ :=
  1 / Kdeg K

lemma infWeight_pos (v : InfinitePlace K) : 0 < infWeight v := by
  unfold infWeight
  refine div_pos ?_ (Kdeg_pos K)
  have hpos : 0 < v.mult := by
    unfold InfinitePlace.mult
    split_ifs <;> norm_num
  exact Nat.cast_pos.mpr hpos

lemma infWeight_nonneg (v : InfinitePlace K) : 0 ≤ infWeight v := (infWeight_pos v).le

lemma finWeight_pos (K : Type) [Field K] [NumberField K] : 0 < finWeight K :=
  div_pos one_pos (Kdeg_pos K)

lemma finWeight_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ finWeight K :=
  (finWeight_pos K).le

lemma sum_infWeight_eq_one (K : Type) [Field K] [NumberField K] :
    ∑ v : InfinitePlace K, infWeight v = 1 := by
  unfold infWeight Kdeg
  rw [← Finset.sum_div]
  have hsum : (∑ v : InfinitePlace K, (v.mult : ℝ)) = (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
  rw [hsum, div_self (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]

lemma infPlace_pos_of_ne_zero (v : InfinitePlace K) {x : K} (hx : x ≠ 0) : 0 < v x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_pos_iff.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hx)

/-- The logarithmic product formula for any `x ≠ 0` in a number field `K`. -/
theorem log_product_formula {x : K} (hx : x ≠ 0) :
    (∑ v : InfinitePlace K, infWeight v * Real.log (v x)) +
      ∑ᶠ w : FinitePlace K, finWeight K * Real.log (w x) = 0 := by
  have hpf := NumberField.prod_abs_eq_one hx
  have hfin_supp : (fun w : FinitePlace K => w x).HasFiniteMulSupport :=
    FinitePlace.hasFiniteMulSupport hx
  have hinf_pos : ∀ v : InfinitePlace K, 0 < v x := fun v => infPlace_pos_of_ne_zero v hx
  have hfin_pos : ∀ w : FinitePlace K, 0 < w x := fun w => FinitePlace.pos_iff.mpr hx
  have hprod_inf_pos : 0 < ∏ v : InfinitePlace K, v x ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (hinf_pos v) v.mult
  have hsub_mul : Function.mulSupport (fun w : FinitePlace K => w x) ⊆ (hfin_supp.toFinset : Set (FinitePlace K)) :=
    fun w hw => hfin_supp.mem_toFinset.mpr hw
  have hprod_fin_pos : 0 < ∏ᶠ w : FinitePlace K, w x := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub_mul]
    exact Finset.prod_pos fun w _ => hfin_pos w
  have hlog := congrArg Real.log hpf
  rw [Real.log_one, Real.log_mul hprod_inf_pos.ne' hprod_fin_pos.ne',
      Real.log_prod (fun v _ => (pow_pos (hinf_pos v) v.mult).ne')] at hlog
  have hlog_inf : ∑ v : InfinitePlace K, Real.log (v x ^ v.mult) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v x) :=
    Finset.sum_congr rfl fun v _ => Real.log_pow (v x) v.mult
  rw [hlog_inf] at hlog
  have hlog_fin : Real.log (∏ᶠ w : FinitePlace K, w x) = ∑ᶠ w : FinitePlace K, Real.log (w x) := by
    let S := hfin_supp.toFinset
    have hsub_add : Function.support (fun w : FinitePlace K => Real.log (w x)) ⊆ (S : Set (FinitePlace K)) := by
      intro w hw
      rw [Function.mem_support] at hw
      exact hsub_mul (fun h1 => hw (by dsimp only at h1; rw [h1, Real.log_one]))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub_mul,
        finsum_eq_sum_of_support_subset _ hsub_add,
        Real.log_prod (fun w _ => (hfin_pos w).ne')]
  rw [hlog_fin] at hlog
  have hdiv : ((∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v x)) +
      ∑ᶠ w : FinitePlace K, Real.log (w x)) / Kdeg K = 0 := by
    rw [hlog, zero_div]
  rw [add_div, Finset.sum_div] at hdiv
  have hinf_eq : (∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v x) / Kdeg K) =
      ∑ v : InfinitePlace K, infWeight v * Real.log (v x) :=
    Finset.sum_congr rfl fun v _ => by unfold infWeight; ring
  have hfin_eq : (∑ᶠ w : FinitePlace K, Real.log (w x)) / Kdeg K =
      ∑ᶠ w : FinitePlace K, finWeight K * Real.log (w x) := by
    unfold finWeight
    rw [div_eq_mul_inv, mul_comm, one_div]
    have hsupp_log : (Function.support fun w : FinitePlace K => Real.log (w x)).Finite := by
      refine hfin_supp.subset fun w hw => ?_
      rw [Function.mem_support] at hw
      exact fun h1 => hw (by dsimp only at h1; rw [h1, Real.log_one])
    let S := hsupp_log.toFinset
    have hsub1 : Function.support (fun w : FinitePlace K => Real.log (w x)) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => hsupp_log.mem_toFinset.mpr hw
    have hsub2 : Function.support (fun w : FinitePlace K => (Kdeg K)⁻¹ * Real.log (w x)) ⊆
        (S : Set (FinitePlace K)) := by
      intro w hw; apply hsub1; rw [Function.mem_support] at hw ⊢
      exact fun h0 => hw (by rw [h0, mul_zero])
    rw [finsum_eq_sum_of_support_subset _ hsub1, finsum_eq_sum_of_support_subset _ hsub2,
        Finset.mul_sum]
  rw [hinf_eq, hfin_eq] at hdiv
  exact hdiv

end PlaceWeights

section NonArchExtDef

/-- A non-archimedean valued field extension `(L, absVal)` of `(K, w)`. -/
structure NonArchExt (K : Type) [Field K] [NumberField K] (w : FinitePlace K) where
  L : Type
  [fieldL : Field L]
  emb : K →+* L
  absVal : AbsoluteValue L ℝ
  nonarch : ∀ x y : L, absVal (x + y) ≤ max (absVal x) (absVal y)
  extends_v : ∀ x : K, absVal (emb x) = w x

attribute [instance] NonArchExt.fieldL

/-- The trivial extension `(K, w)` of itself. -/
noncomputable def NonArchExt.trivial (K : Type) [Field K] [NumberField K] (w : FinitePlace K) :
    NonArchExt K w where
  L := K
  fieldL := inferInstance
  emb := RingHom.id K
  absVal := w.val
  nonarch := fun x y => FinitePlace.add_le w x y
  extends_v := fun _ => rfl

/-- Applying `extMaxNorm` to a mapped matrix over `e : NonArchExt K w` gives the exact same value
as over `(K, w)` itself. -/
lemma extMaxNorm_map_nonArchExt {K : Type} [Field K] [NumberField K] {w : FinitePlace K}
    (e : NonArchExt K w) {D r : ℕ} (B : Matrix (Fin D) (Fin r) K) :
    extMaxNorm e.absVal (B.map e.emb) = extMaxNorm w.val B := by
  unfold extMaxNorm extMaxNormNN
  congr 1
  apply Finset.sup_congr rfl
  intro I _
  ext
  change e.absVal ((B.map e.emb).submatrix I id).det = w.val (B.submatrix I id).det
  have hsub : (B.map e.emb).submatrix I id = (B.submatrix I id).map e.emb := rfl
  rw [hsub, det_map_eq, e.extends_v]
  rfl

end NonArchExtDef

section AdelicMetricDef

/-- An adelic metric on `K^D`, given by invertible complex matrices at infinite places and
invertible matrices over non-archimedean extensions at finitely many finite places. -/
structure AdelicMetric (K : Type) [Field K] [NumberField K] (D : ℕ) where
  archMat : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ
  archUnit : ∀ v : InfinitePlace K, IsUnit (archMat v).det
  finSupp : Finset (FinitePlace K)
  finData : ∀ w : FinitePlace K,
    Option (Σ e : NonArchExt K w, { A : Matrix (Fin D) (Fin D) e.L // IsUnit A.det })
  finData_none : ∀ w : FinitePlace K, w ∉ finSupp → finData w = none

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

/-- Standard (trivial) adelic metric `I_D` at all places. -/
noncomputable def AdelicMetric.trivial (K : Type) [Field K] [NumberField K] (D : ℕ) :
    AdelicMetric K D where
  archMat := fun _ => 1
  archUnit := fun _ => by rw [Matrix.det_one]; exact isUnit_one
  finSupp := ∅
  finData := fun _ => none
  finData_none := fun _ _ => rfl

/-- Dual adelic metric `E^*`, obtained by replacing every local matrix `A` with `A⁻¹ᵀ`. -/
noncomputable def dualMetric (E : AdelicMetric K D) : AdelicMetric K D where
  archMat := fun v => (E.archMat v)⁻¹ᵀ
  archUnit := fun v => by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero (E.archUnit v).ne_zero)
  finSupp := E.finSupp
  finData := fun w =>
    (E.finData w).map fun ⟨e, A, hA⟩ =>
      ⟨e, A⁻¹ᵀ, by
        rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact isUnit_iff_ne_zero.mpr (inv_ne_zero hA.ne_zero)⟩
  finData_none := fun w hw => by rw [E.finData_none w hw]; rfl

/-- Local squared archimedean exterior volume `gramDet (E.archMat v * B_v)`. -/
noncomputable def archLocalGramDet (E : AdelicMetric K D) (v : InfinitePlace K) {r : ℕ}
    (B : Matrix (Fin D) (Fin r) K) : ℝ :=
  gramDet (E.archMat v * B.map v.embedding)

/-- Local non-archimedean exterior norm of a `D × r` matrix `B` over `K` under `E`. -/
noncomputable def finLocalExtNorm (E : AdelicMetric K D) (w : FinitePlace K) {r : ℕ}
    (B : Matrix (Fin D) (Fin r) K) : ℝ :=
  match E.finData w with
  | none => extMaxNorm w.val B
  | some ⟨e, A, _⟩ => extMaxNorm e.absVal (A * B.map e.emb)

/-- Local determinant norm at a finite place `w` (`|det A|_w` if present, else `1`). -/
noncomputable def finLocalDetNorm (E : AdelicMetric K D) (w : FinitePlace K) : ℝ :=
  match E.finData w with
  | none => 1
  | some ⟨e, A, _⟩ => e.absVal A.det

lemma finLocalDetNorm_pos (E : AdelicMetric K D) (w : FinitePlace K) :
    0 < finLocalDetNorm E w := by
  unfold finLocalDetNorm
  cases h : E.finData w with
  | none => exact one_pos
  | some d => exact d.1.absVal.pos d.2.2.ne_zero

lemma finLocalDetNorm_eq_one_of_not_mem (E : AdelicMetric K D) {w : FinitePlace K}
    (hw : w ∉ E.finSupp) : finLocalDetNorm E w = 1 := by
  unfold finLocalDetNorm
  rw [E.finData_none w hw]

/-- Mapping an injective matrix `B : Matrix (Fin D) (Fin r) K` via any field homomorphism `f : K →+* L`
preserves injectivity of `toLin'`. -/
lemma injective_toLin_map {L : Type*} [Field L] (f : K →+* L) {r : ℕ}
    {B : Matrix (Fin D) (Fin r) K} (hinj : Function.Injective (Matrix.toLin' B)) :
    Function.Injective (Matrix.toLin' (B.map f)) := by
  -- Use a nonzero `r × r` minor of `B`!
  -- First, show there exists `I : Fin r ↪ Fin D` with `(B.submatrix I id).det ≠ 0`.
  -- Actually, if `B` is injective, there is a left inverse `P : Matrix (Fin r) (Fin D) K` with `P * B = 1`!
  have hleft : ∃ P : Matrix (Fin r) (Fin D) K, P * B = 1 := by
    let e := LinearEquiv.ofInjective (Matrix.toLin' B) hinj
    -- Extend `e.symm : range (toLin' B) →ₗ[K] (Fin r → K)` to all of `Fin D → K`!
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' B)
      (LinearMap.ker_eq_bot.mpr hinj)
    refine ⟨LinearMap.toMatrix' g, ?_⟩
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hg
  obtain ⟨P, hPB⟩ := hleft
  have hPB_map : P.map f * B.map f = 1 := by
    rw [← Matrix.map_mul, hPB, Matrix.map_one f (map_zero f) (map_one f)]
  intro x y hxy
  have h1 := congrArg (P.map f *ᵥ ·) hxy
  change (P.map f) *ᵥ (B.map f *ᵥ x) = (P.map f) *ᵥ (B.map f *ᵥ y) at h1
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPB_map, Matrix.one_mulVec, Matrix.one_mulVec] at h1

/-- Any injective `D × r` matrix over a field `K` has a nonzero `r × r` minor `I : Fin r ↪ Fin D`. -/
lemma exists_nonzero_minor_of_injective {r : ℕ} {B : Matrix (Fin D) (Fin r) K}
    (hinj : Function.Injective (Matrix.toLin' B)) :
    ∃ I : Fin r ↪ Fin D, (B.submatrix I id).det ≠ 0 := by
  classical
  let trivVal : AbsoluteValue K ℝ :=
    { toFun := fun x => if x = 0 then 0 else 1
      map_mul' := fun x y => by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
      nonneg' := fun x => by split_ifs <;> norm_num
      eq_zero' := fun x => by by_cases hx : x = 0 <;> simp [hx]
      add_le' := fun x y => by
        by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hxy : x + y = 0 <;> simp [hx, hy, hxy] }
  have ⟨hr, hpos⟩ := extMaxNorm_pos_of_injective trivVal hinj
  obtain ⟨I, hI⟩ := exists_eq_extMaxNorm hr trivVal B
  refine ⟨I, fun h0 => ?_⟩
  rw [h0, map_zero] at hI
  linarith

lemma injective_mul_left_of_isUnit {L : Type*} [Field L] {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) L} (hA : IsUnit A.det)
    {B : Matrix (Fin n) (Fin r) L} (hinj : Function.Injective (Matrix.toLin' B)) :
    Function.Injective (Matrix.toLin' (A * B)) := by
  intro x y hxy
  apply hinj
  have h1 : A *ᵥ (B *ᵥ x) = A *ᵥ (B *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; exact hxy
  have h2 := congrArg (A⁻¹ *ᵥ ·) h1
  rwa [Matrix.mulVec_mulVec (B *ᵥ x) A⁻¹ A, Matrix.mulVec_mulVec (B *ᵥ y) A⁻¹ A,
       Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec, Matrix.one_mulVec] at h2

lemma archLocalGramDet_pos (E : AdelicMetric K D) (v : InfinitePlace K) {r : ℕ}
    {B : Matrix (Fin D) (Fin r) K} (hinj : Function.Injective (Matrix.toLin' B)) :
    0 < archLocalGramDet E v B := by
  unfold archLocalGramDet
  have h1 := injective_mul_left_of_isUnit (E.archUnit v) (injective_toLin_map v.embedding hinj)
  exact (gramDet_pos_of_injective h1).2

lemma finLocalExtNorm_pos (E : AdelicMetric K D) (w : FinitePlace K) {r : ℕ}
    {B : Matrix (Fin D) (Fin r) K} (hinj : Function.Injective (Matrix.toLin' B)) :
    0 < finLocalExtNorm E w B := by
  unfold finLocalExtNorm
  cases E.finData w with
  | none =>
    exact (extMaxNorm_pos_of_injective w.val hinj).2
  | some d =>
    have h1 := injective_mul_left_of_isUnit d.2.2 (injective_toLin_map d.1.emb hinj)
    exact (extMaxNorm_pos_of_injective d.1.absVal h1).2

lemma archLocalGramDet_mul_right (E : AdelicMetric K D) (v : InfinitePlace K) {r : ℕ}
    (B : Matrix (Fin D) (Fin r) K) (C : Matrix (Fin r) (Fin r) K) :
    archLocalGramDet E v (B * C) = archLocalGramDet E v B * (v C.det) ^ 2 := by
  unfold archLocalGramDet
  rw [Matrix.map_mul, ← Matrix.mul_assoc, gramDet_mul_right, det_map_eq,
      InfinitePlace.norm_embedding_eq]

lemma finLocalExtNorm_mul_right (E : AdelicMetric K D) (w : FinitePlace K) {r : ℕ}
    (B : Matrix (Fin D) (Fin r) K) (C : Matrix (Fin r) (Fin r) K) :
    finLocalExtNorm E w (B * C) = finLocalExtNorm E w B * w C.det := by
  unfold finLocalExtNorm
  cases E.finData w with
  | none =>
    dsimp only; rw [extMaxNorm_mul_right]; rfl
  | some d =>
    rcases d with ⟨e, A, hA⟩
    dsimp only
    rw [Matrix.map_mul, ← Matrix.mul_assoc, extMaxNorm_mul_right, det_map_eq, e.extends_v]

/-- Outside a finite set of finite places depending on `E` and `B`, `finLocalExtNorm E w B = 1`. -/
lemma finLocalExtNorm_eq_one_cofinite (E : AdelicMetric K D) {r : ℕ}
    {B : Matrix (Fin D) (Fin r) K} (hinj : Function.Injective (Matrix.toLin' B)) :
    (Function.support fun w : FinitePlace K => Real.log (finLocalExtNorm E w B)).Finite := by
  obtain ⟨I₀, hI₀⟩ := exists_nonzero_minor_of_injective hinj
  have hminor_fin : (Function.mulSupport fun w : FinitePlace K => w (B.submatrix I₀ id).det).Finite :=
    FinitePlace.hasFiniteMulSupport hI₀
  have hentry_fin : ∀ (p : Fin D) (j : Fin r),
      {w : FinitePlace K | 1 < w (B p j)}.Finite := fun p j => by
    by_cases h0 : B p j = 0
    · have : {w : FinitePlace K | 1 < w (B p j)} = ∅ := by
        ext w; simp [h0]
      rw [this]; exact Set.finite_empty
    · refine (FinitePlace.hasFiniteMulSupport h0).subset fun w hw => ?_
      exact ne_of_gt hw
  have hunion : ((E.finSupp : Set (FinitePlace K)) ∪
      Function.mulSupport (fun w : FinitePlace K => w (B.submatrix I₀ id).det) ∪
      ⋃ (p : Fin D) (j : Fin r), {w : FinitePlace K | 1 < w (B p j)}).Finite := by
    refine ((E.finSupp.finite_toSet.union hminor_fin).union ?_)
    exact Set.finite_iUnion fun p => Set.finite_iUnion fun j => hentry_fin p j
  refine hunion.subset fun w hw => ?_
  by_contra hnot
  simp only [Set.mem_union, Finset.mem_coe, Function.mem_mulSupport, Set.mem_iUnion,
    Set.mem_setOf_eq, not_or, not_exists, not_lt] at hnot
  obtain ⟨⟨hw_supp, hw_det⟩, hw_entries⟩ := hnot
  push Not at hw_det
  have hval : finLocalExtNorm E w B = 1 := by
    unfold finLocalExtNorm
    rw [E.finData_none w hw_supp]
    apply le_antisymm
    · exact extMaxNorm_le_one_of_entries_le_one (fun x y => FinitePlace.add_le w x y)
        (fun p j => hw_entries p j)
    · have hge := minor_le_extMaxNorm w.val B I₀
      have h1 : w.val (B.submatrix I₀ id).det = 1 := hw_det
      linarith
  rw [Function.mem_support, hval, Real.log_one] at hw
  exact hw rfl

lemma finWeight_log_finLocalExtNorm_finite_support (E : AdelicMetric K D) {r : ℕ}
    {B : Matrix (Fin D) (Fin r) K} (hinj : Function.Injective (Matrix.toLin' B)) :
    (Function.support fun w : FinitePlace K => -finWeight K * Real.log (finLocalExtNorm E w B)).Finite := by
  refine (finLocalExtNorm_eq_one_cofinite E hinj).subset fun w hw => ?_
  rw [Function.mem_support] at hw ⊢
  exact fun h0 => hw (by rw [h0, mul_zero])

end AdelicMetricDef

section ArakelovDegree

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

/-- Canonical basis matrix `D × finrank U` of a `K`-subspace `U ≤ K^D`. -/
noncomputable def basisMat (U : Submodule K (Fin D → K)) :
    Matrix (Fin D) (Fin (Module.finrank K U)) K :=
  fun p j => ((Module.finBasis K U) j : Fin D → K) p

lemma basisMat_injective (U : Submodule K (Fin D → K)) :
    Function.Injective (Matrix.toLin' (basisMat U)) := by
  let b := Module.finBasis K U
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hsum : ∑ j : Fin (Module.finrank K U), x j • b j = 0 := by
    apply Subtype.ext
    ext p
    have hp := congrFun hx p
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, basisMat, Pi.zero_apply] at hp
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
    simpa only [mul_comm] using hp
  have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent x hsum
  exact funext hlin

lemma basisMat_range (U : Submodule K (Fin D → K)) :
    LinearMap.range (Matrix.toLin' (basisMat U)) = U := by
  let b := Module.finBasis K U
  ext v
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    have hv : Matrix.toLin' (basisMat U) x = (∑ j, x j • b j : U) := by
      ext p
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, basisMat,
        Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hv]
    exact (∑ j, x j • b j : U).2
  · intro hv
    refine ⟨b.repr ⟨v, hv⟩, ?_⟩
    ext p
    have hsum := b.sum_repr ⟨v, hv⟩
    have hp := congrFun (congrArg Subtype.val hsum) p
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hp
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, basisMat]
    rw [← hp]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Degree computed directly from an injective `D × r` basis matrix `B`. -/
noncomputable def degOfMat (E : AdelicMetric K D) {r : ℕ} (B : Matrix (Fin D) (Fin r) K) : ℝ :=
  (∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v B)) +
    ∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm E w B)

/-- Multiplying an injective basis matrix on the right by `C ∈ GL_r(K)` preserves `degOfMat`
by the product formula! -/
lemma degOfMat_mul_right (E : AdelicMetric K D) {r : ℕ}
    {B : Matrix (Fin D) (Fin r) K} (hinj : Function.Injective (Matrix.toLin' B))
    {C : Matrix (Fin r) (Fin r) K} (hC : IsUnit C.det) :
    degOfMat E (B * C) = degOfMat E B := by
  unfold degOfMat
  have hB_arch : ∀ v : InfinitePlace K, 0 < archLocalGramDet E v B :=
    fun v => archLocalGramDet_pos E v hinj
  have hB_fin : ∀ w : FinitePlace K, 0 < finLocalExtNorm E w B :=
    fun w => finLocalExtNorm_pos E w hinj
  have hC_ne : C.det ≠ 0 := hC.ne_zero
  have hinf_eq : (∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v (B * C))) =
      (∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v B)) -
      ∑ v : InfinitePlace K, infWeight v * Real.log (v C.det) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [archLocalGramDet_mul_right,
        Real.log_mul (hB_arch v).ne' (pow_pos (infPlace_pos_of_ne_zero v hC_ne) 2).ne',
        Real.log_pow]
    push_cast; ring
  have hfin_eq : (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm E w (B * C))) =
      (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm E w B)) -
      ∑ᶠ w : FinitePlace K, finWeight K * Real.log (w C.det) := by
    have hsuppB := finWeight_log_finLocalExtNorm_finite_support E hinj
    have hsuppC : (Function.support fun w : FinitePlace K => finWeight K * Real.log (w C.det)).Finite := by
      refine (FinitePlace.hasFiniteMulSupport hC_ne).subset fun w hw => ?_
      rw [Function.mem_support] at hw
      exact fun h1 => hw (by dsimp only at h1; rw [h1, Real.log_one, mul_zero])
    have hBC_inj : Function.Injective (Matrix.toLin' (B * C)) := by
      intro x y hxy
      have h1 : B *ᵥ (C *ᵥ x) = B *ᵥ (C *ᵥ y) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; exact hxy
      have h2 := hinj h1
      have h3 := congrArg (C⁻¹ *ᵥ ·) h2
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C hC,
           Matrix.one_mulVec, Matrix.one_mulVec] at h3
    have hsuppBC := finWeight_log_finLocalExtNorm_finite_support E hBC_inj
    let S := (hsuppB.union (hsuppC.union hsuppBC)).toFinset
    have h1 : Function.support (fun w : FinitePlace K => -finWeight K * Real.log (finLocalExtNorm E w (B * C))) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inr (Or.inr hw))
    have h2 : Function.support (fun w : FinitePlace K => -finWeight K * Real.log (finLocalExtNorm E w B)) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inl hw)
    have h3 : Function.support (fun w : FinitePlace K => finWeight K * Real.log (w C.det)) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inr (Or.inl hw))
    rw [finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2,
        finsum_eq_sum_of_support_subset _ h3, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [finLocalExtNorm_mul_right,
        Real.log_mul (hB_fin w).ne' (FinitePlace.pos_iff.mpr hC_ne).ne']
    ring
  rw [hinf_eq, hfin_eq]
  have hpf := log_product_formula hC_ne
  linarith

/-- Reindexing columns of `B` by an equivalence `e : Fin r' ≃ Fin r` preserves `degOfMat`. -/
lemma degOfMat_submatrix_equiv (E : AdelicMetric K D) {r r' : ℕ}
    (B : Matrix (Fin D) (Fin r) K) (e : Fin r' ≃ Fin r) :
    degOfMat E (B.submatrix id e) = degOfMat E B := by
  have heq : r' = r := by
    have := Fintype.card_eq.mpr ⟨e⟩
    simpa only [Fintype.card_fin] using this
  subst heq
  have harch : ∀ v : InfinitePlace K, archLocalGramDet E v (B.submatrix id e) = archLocalGramDet E v B := by
    intro v
    unfold archLocalGramDet gramDet
    have h1 : E.archMat v * (B.submatrix id e).map v.embedding =
        (E.archMat v * B.map v.embedding).submatrix id e := by
      ext p j; simp [Matrix.mul_apply]
    rw [h1]
    have h2 : ((E.archMat v * B.map v.embedding).submatrix id e)ᴴ *
        (E.archMat v * B.map v.embedding).submatrix id e =
        ((E.archMat v * B.map v.embedding)ᴴ * (E.archMat v * B.map v.embedding)).reindex e.symm e.symm := by
      ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply]
    rw [h2, Matrix.det_reindex_self]
  have hfin : ∀ w : FinitePlace K, finLocalExtNorm E w (B.submatrix id e) = finLocalExtNorm E w B := by
    intro w
    unfold finLocalExtNorm
    cases E.finData w with
    | none =>
      dsimp only
      unfold extMaxNorm extMaxNormNN
      congr 1; apply Finset.sup_congr rfl; intro I _; ext
      change w.val ((B.submatrix id e).submatrix I id).det = w.val (B.submatrix I id).det
      have hsub : (B.submatrix id e).submatrix I id = (B.submatrix I id).submatrix id e := rfl
      rw [hsub, Matrix.det_permute', map_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hs | hs
      · rw [hs]; simp
      · rw [hs]; simp
    | some d =>
      rcases d with ⟨ex, A, hA⟩
      dsimp only
      have hmul : A * (B.submatrix id e).map ex.emb = (A * B.map ex.emb).submatrix id e := by
        ext p j; simp [Matrix.mul_apply]
      rw [hmul]
      unfold extMaxNorm extMaxNormNN
      congr 1; apply Finset.sup_congr rfl; intro I _; ext
      change ex.absVal (((A * B.map ex.emb).submatrix id e).submatrix I id).det =
        ex.absVal ((A * B.map ex.emb).submatrix I id).det
      have hsub : ((A * B.map ex.emb).submatrix id e).submatrix I id =
          ((A * B.map ex.emb).submatrix I id).submatrix id e := rfl
      rw [hsub, Matrix.det_permute', map_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hs | hs
      · rw [hs]; simp
      · rw [hs]; simp
  unfold degOfMat
  simp_rw [harch, hfin]

/-- **Arakelov degree** `deg E U` of a `K`-subspace `U ≤ K^D`. -/
noncomputable def deg (E : AdelicMetric K D) (U : Submodule K (Fin D → K)) : ℝ :=
  degOfMat E (basisMat U)

/-- **Basis-independence of `deg`**: for ANY `r` and ANY injective `D × r` matrix `B` whose
column space equals `U`, `deg E U = degOfMat E B`! -/
theorem deg_eq_of_basis (E : AdelicMetric K D) {U : Submodule K (Fin D → K)} {r : ℕ}
    {B : Matrix (Fin D) (Fin r) K} (hinj : Function.Injective (Matrix.toLin' B))
    (hrange : LinearMap.range (Matrix.toLin' B) = U) :
    deg E U = degOfMat E B := by
  have hr : r = Module.finrank K U := by
    have h1 := LinearEquiv.finrank_eq (LinearEquiv.ofInjective (Matrix.toLin' B) hinj)
    rw [Module.finrank_pi, Fintype.card_fin, hrange] at h1
    exact h1
  subst hr
  -- Express each column of `B` in the canonical basis `basisMat U`!
  let b := Module.finBasis K U
  let C : Matrix (Fin (Module.finrank K U)) (Fin (Module.finrank K U)) K :=
    fun i j => b.repr ⟨fun p => B p j, by
      rw [← hrange]
      exact ⟨Pi.single j 1, by
        ext p
        simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]⟩⟩ i
  have hBC : basisMat U * C = B := by
    ext p j
    rw [Matrix.mul_apply]
    have hsum := b.sum_repr ⟨fun q => B q j, by
      rw [← hrange]
      exact ⟨Pi.single j 1, by
        ext q
        simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]⟩⟩
    have hp := congrFun (congrArg Subtype.val hsum) p
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hp
    rw [← hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [basisMat, C]; ring
  have hC_inj : Function.Injective (Matrix.toLin' C) := by
    intro x y hxy
    apply hinj
    change B *ᵥ x = B *ᵥ y
    rw [← hBC, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrArg (basisMat U *ᵥ ·) hxy
  have hC_unit : IsUnit C.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hker : LinearMap.ker (Matrix.toLin' C) ≠ ⊥ := by
      intro hbot
      have hsurj : Function.Surjective (Matrix.toLin' C) :=
        LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hbot)
      let e := LinearEquiv.ofBijective (Matrix.toLin' C)
        ⟨LinearMap.ker_eq_bot.mp hbot, hsurj⟩
      have hinv : ∃ C', C * C' = 1 := ⟨LinearMap.toMatrix' e.symm.toLinearMap, by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
        exact LinearMap.ext fun x => e.apply_symm_apply x⟩
      obtain ⟨C', hCC'⟩ := hinv
      have hdet := congrArg Matrix.det hCC'
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet
      exact zero_ne_one hdet
    exact hker (LinearMap.ker_eq_bot.mpr hC_inj)
  unfold deg
  rw [← hBC, degOfMat_mul_right E (basisMat_injective U) hC_unit]

lemma deg_bot (E : AdelicMetric K D) : deg E ⊥ = 0 := by
  let B0 : Matrix (Fin D) (Fin 0) K := fun _ j => Fin.elim0 j
  have hinj : Function.Injective (Matrix.toLin' B0) := fun x y _ => funext fun j => Fin.elim0 j
  have hrange : LinearMap.range (Matrix.toLin' B0) = ⊥ := by
    ext v; simp only [LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨x, rfl⟩; ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    · intro hv; subst hv; exact ⟨fun j => Fin.elim0 j, by ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]⟩
  rw [deg_eq_of_basis E hinj hrange]
  have h1 : ∀ v : InfinitePlace K, archLocalGramDet E v B0 = 1 := by
    intro v; unfold archLocalGramDet gramDet; simp
  have h2 : ∀ w : FinitePlace K, finLocalExtNorm E w B0 = 1 := by
    intro w
    let I0 : Fin 0 ↪ Fin D := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
    unfold finLocalExtNorm
    cases E.finData w with
    | none =>
      dsimp only
      apply le_antisymm
      · exact extMaxNorm_le_one_of_entries_le_one (fun x y => FinitePlace.add_le w x y)
          (fun _ j => Fin.elim0 j)
      · have h := minor_le_extMaxNorm w.val B0 I0; simpa using h
    | some d =>
      rcases d with ⟨e, A, hA⟩
      dsimp only
      apply le_antisymm
      · exact extMaxNorm_le_one_of_entries_le_one e.nonarch (fun _ j => Fin.elim0 j)
      · have h := minor_le_extMaxNorm e.absVal (A * B0.map e.emb) I0; simpa using h
  unfold degOfMat
  simp_rw [h1, h2, Real.log_one, mul_zero, Finset.sum_const_zero, finsum_zero, add_zero]

lemma deg_top (E : AdelicMetric K D) :
    deg E ⊤ =
      (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(E.archMat v).det‖) +
        ∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalDetNorm E w) := by
  have hinj : Function.Injective (Matrix.toLin' (1 : Matrix (Fin D) (Fin D) K)) := by
    intro x y hxy; simpa using hxy
  have hrange : LinearMap.range (Matrix.toLin' (1 : Matrix (Fin D) (Fin D) K)) = ⊤ := by
    ext v; simp only [LinearMap.mem_range, Submodule.mem_top, iff_true]
    exact ⟨v, by simp⟩
  rw [deg_eq_of_basis E hinj hrange]
  unfold degOfMat
  have harch : ∀ v : InfinitePlace K,
      -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v (1 : Matrix (Fin D) (Fin D) K)) =
        -infWeight v * Real.log ‖(E.archMat v).det‖ := by
    intro v
    unfold archLocalGramDet gramDet
    rw [Matrix.map_one v.embedding (map_zero _) (map_one _), Matrix.mul_one]
    have hdet : ((E.archMat v)ᴴ * E.archMat v).det.re = ‖(E.archMat v).det‖ ^ 2 := by
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hdet, Real.log_pow]
    push_cast; ring
  have hfin : ∀ w : FinitePlace K,
      finLocalExtNorm E w (1 : Matrix (Fin D) (Fin D) K) = finLocalDetNorm E w := by
    intro w
    have hsq : ∀ {L : Type} [Field L] (v : AbsoluteValue L ℝ) (A : Matrix (Fin D) (Fin D) L),
        extMaxNorm v A = v A.det := by
      intro L _ v A
      apply le_antisymm
      · rw [extMaxNorm_le_iff v A (v.nonneg _)]
        intro I
        let e : Fin D ≃ Fin D := Equiv.ofBijective I (Finite.injective_iff_bijective.mp I.injective)
        have hsub : A.submatrix I id = A.submatrix e id := rfl
        rw [hsub, Matrix.det_permute, map_mul]
        rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hs | hs
        · rw [hs]; simp
        · rw [hs]; simp
      · exact minor_le_extMaxNorm v A (Function.Embedding.refl (Fin D))
    unfold finLocalExtNorm finLocalDetNorm
    cases E.finData w with
    | none => dsimp only; rw [hsq, Matrix.det_one, map_one]
    | some d =>
      rcases d with ⟨e, A, hA⟩
      dsimp only
      rw [Matrix.map_one e.emb (map_zero _) (map_one _), Matrix.mul_one, hsq]
  simp_rw [harch, hfin]

lemma deg_dualMetric_top (E : AdelicMetric K D) :
    deg (dualMetric E) ⊤ = -deg E ⊤ := by
  rw [deg_top, deg_top]
  have harch : ∀ v : InfinitePlace K,
      -infWeight v * Real.log ‖((dualMetric E).archMat v).det‖ =
        -(-infWeight v * Real.log ‖(E.archMat v).det‖) := by
    intro v
    dsimp only [dualMetric]
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, Real.log_inv]
    ring
  have hfin : ∀ w : FinitePlace K,
      -finWeight K * Real.log (finLocalDetNorm (dualMetric E) w) =
        -(-finWeight K * Real.log (finLocalDetNorm E w)) := by
    intro w
    dsimp only [finLocalDetNorm, dualMetric]
    cases E.finData w with
    | none => simp
    | some d =>
      rcases d with ⟨e, A, hA⟩
      dsimp only [Option.map_some]
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, Real.log_inv]
      ring
  simp_rw [harch, hfin, Finset.sum_neg_distrib, finsum_neg_distrib]
  ring

/-- **Exact Global Duality Identity**:
`deg (dualMetric E) (dotPerp U) = deg E U - deg E ⊤`! -/
theorem deg_dual_dotPerp (E : AdelicMetric K D) (U : Submodule K (Fin D → K)) :
    deg (dualMetric E) (dotPerp U) = deg E U - deg E ⊤ := by
  set r := Module.finrank K U
  set s := Module.finrank K (dotPerp U)
  have hrs : r + s = D := by
    have h := finrank_add_finrank_dotPerp U
    simpa [r, s] using h
  -- Pick basis matrix `M_B` of `U`, basis matrix `M_P` of `dotPerp U`, and complementary basis `N`
  -- of a complement `W` of `U` (so `[M_B | N]` is invertible and `M_Pᵀ * N` is invertible)!
  let M_B : Matrix (Fin D) (Fin r) K := basisMat U
  let M_P : Matrix (Fin D) (Fin s) K := basisMat (dotPerp U)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
  have hW_dim : Module.finrank K W = s := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, Module.finrank_pi, Fintype.card_fin,
        finrank_bot, add_zero] at hsum
    omega
  let N : Matrix (Fin D) (Fin s) K := (basisMat W).submatrix id (finCongr hW_dim.symm)
  -- `M_Bᵀ * M_P = 0` because columns of `M_P` lie in `dotPerp U` and columns of `M_B` lie in `U`!
  have horth : M_Bᵀ * M_P = 0 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hu : (fun p => M_B p a) ∈ U := ((Module.finBasis K U) a).2
    have hp : (fun p => M_P p b) ∈ dotPerp U := ((Module.finBasis K (dotPerp U)) b).2
    have hdot := hp (fun p => M_B p a) hu
    rw [dotProduct] at hdot
    rw [← hdot]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  -- `[M_B | N]` is invertible because `U ⊕ W = ⊤`!
  let MN : Matrix (Fin D) (Fin D) K := (concatCols M_B N).submatrix id (finCongr hrs).symm
  have hMN_inj : Function.Injective (Matrix.toLin' MN) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    let x₁ : Fin r → K := fun a => x (blockSplitEquiv hrs (Sum.inl a))
    let x₂ : Fin s → K := fun b => x (blockSplitEquiv hrs (Sum.inr b))
    have hsum : M_B *ᵥ x₁ + N *ᵥ x₂ = 0 := by
      ext p
      have hp := congrFun hx p
      change (MN *ᵥ x) p = 0 at hp
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (blockSplitEquiv hrs), Fintype.sum_sum_type] at hp
      rw [Pi.add_apply, Pi.zero_apply, ← hp]
      congr 1
      · rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hcol : MN p (blockSplitEquiv hrs (Sum.inl a)) = M_B p a := by
          dsimp only [MN]; rw [Matrix.submatrix_apply, id_eq]
          have : (finCongr hrs).symm (blockSplitEquiv hrs (Sum.inl a)) = finSumFinEquiv (Sum.inl a) := by
            simp only [blockSplitEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
          rw [this, concatCols_apply_inl]
        rw [hcol]
      · rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hcol : MN p (blockSplitEquiv hrs (Sum.inr b)) = N p b := by
          dsimp only [MN]; rw [Matrix.submatrix_apply, id_eq]
          have : (finCongr hrs).symm (blockSplitEquiv hrs (Sum.inr b)) = finSumFinEquiv (Sum.inr b) := by
            simp only [blockSplitEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
          rw [this, concatCols_apply_inr]
        rw [hcol]
    have hu : M_B *ᵥ x₁ ∈ U := by
      rw [← basisMat_range U]; exact ⟨x₁, rfl⟩
    have hw : N *ᵥ x₂ ∈ W := by
      rw [← basisMat_range W]
      refine ⟨x₂ ∘ finCongr hW_dim, ?_⟩
      ext p
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, N, Matrix.submatrix_apply, id_eq,
        Function.comp_apply]
      rw [← Equiv.sum_comp (finCongr hW_dim)]
      refine Finset.sum_congr rfl fun b _ => by simp
    have hboth : M_B *ᵥ x₁ = 0 ∧ N *ᵥ x₂ = 0 := by
      have hneg : M_B *ᵥ x₁ = -(N *ᵥ x₂) := eq_neg_of_add_eq_zero_left hsum
      have hmem : M_B *ᵥ x₁ ∈ U ⊓ W := ⟨hu, hneg ▸ W.neg_mem hw⟩
      rw [hW.inf_eq_bot, Submodule.mem_bot] at hmem
      exact ⟨hmem, by rw [hmem, zero_add] at hsum; exact hsum⟩
    have hx₁ : x₁ = 0 := basisMat_injective U (by simpa [Matrix.toLin'_apply] using hboth.1)
    have hx₂ : x₂ = 0 := by
      have hW_inj := basisMat_injective W
      have h0 : Matrix.toLin' (basisMat W) (x₂ ∘ finCongr hW_dim) = 0 := by
        ext p
        have hp := congrFun hboth.2 p
        rw [← hp]
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, N, Matrix.submatrix_apply, id_eq,
          Function.comp_apply]
        rw [← Equiv.sum_comp (finCongr hW_dim)]
        refine Finset.sum_congr rfl fun b _ => by simp
      have hcomp0 : x₂ ∘ finCongr hW_dim = 0 := hW_inj (by simpa using h0)
      ext b
      have := congrFun hcomp0 ((finCongr hW_dim).symm b)
      simpa using this
    ext j
    obtain ⟨sj, rfl⟩ : ∃ sj, blockSplitEquiv hrs sj = j :=
      ⟨(blockSplitEquiv hrs).symm j, (blockSplitEquiv hrs).apply_symm_apply j⟩
    cases sj with
    | inl a => exact congrFun hx₁ a
    | inr b => exact congrFun hx₂ b
  have hMN : IsUnit MN.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hsurj := LinearMap.injective_iff_surjective.mp hMN_inj
    let e := LinearEquiv.ofBijective (Matrix.toLin' MN) ⟨hMN_inj, hsurj⟩
    have hinv : MN * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
      exact LinearMap.ext fun x => e.apply_symm_apply x
    have hdet := congrArg Matrix.det hinv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet
    exact zero_ne_one hdet
  -- `M_Pᵀ * N` is invertible because if `Nᵀ * M_P *ᵥ y = 0` then `M_P *ᵥ y ∈ dotPerp (U ⊔ W) = ⊥`!
  have hPN : IsUnit (M_Pᵀ * N).det := by
    have hNTMP_inj : Function.Injective (Matrix.toLin' (Nᵀ * M_P)) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      rw [LinearMap.mem_ker] at hy
      have hPy_perp_U : M_P *ᵥ y ∈ dotPerp U := by
        rw [← basisMat_range (dotPerp U)]; exact ⟨y, rfl⟩
      have hPy_perp_W : M_P *ᵥ y ∈ dotPerp W := by
        intro w hw
        rw [← basisMat_range W] at hw
        obtain ⟨z, rfl⟩ := hw
        have hz_eq : Matrix.toLin' (basisMat W) z = N *ᵥ (z ∘ (finCongr hW_dim).symm) := by
          ext p
          simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, N, Matrix.submatrix_apply, id_eq,
            Function.comp_apply]
          rw [← Equiv.sum_comp (finCongr hW_dim).symm]
          refine Finset.sum_congr rfl fun b _ => by simp
        rw [hz_eq, dotProduct_comm]
        calc (N *ᵥ (z ∘ (finCongr hW_dim).symm)) ⬝ᵥ (M_P *ᵥ y)
            = (z ∘ (finCongr hW_dim).symm) ⬝ᵥ (Nᵀ * M_P) *ᵥ y := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                  dotProduct_comm, Matrix.mulVec_mulVec]
          _ = 0 := by rw [show (Nᵀ * M_P) *ᵥ y = 0 from hy, dotProduct_zero]
      have hPy_zero : M_P *ᵥ y = 0 := by
        ext p
        have hep : (Pi.single p (1 : K) : Fin D → K) ∈ U ⊔ W := by rw [hW.sup_eq_top]; trivial
        obtain ⟨u, hu, w, hw, huv⟩ := Submodule.mem_sup.mp hep
        have hdot0 : (M_P *ᵥ y) ⬝ᵥ (u + w) = 0 := by
          rw [dotProduct_add, hPy_perp_U u hu, hPy_perp_W w hw, add_zero]
        rw [huv] at hdot0
        simpa [dotProduct, Pi.single_apply] using hdot0
      exact basisMat_injective (dotPerp U) (by simpa [Matrix.toLin'_apply] using hPy_zero)
    have hNTMP_unit : IsUnit (Nᵀ * M_P).det := by
      rw [isUnit_iff_ne_zero]
      intro h0
      have hsurj := LinearMap.injective_iff_surjective.mp hNTMP_inj
      let e := LinearEquiv.ofBijective (Matrix.toLin' (Nᵀ * M_P)) ⟨hNTMP_inj, hsurj⟩
      have hinv : (Nᵀ * M_P) * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
        exact LinearMap.ext fun x => e.apply_symm_apply x
      have hdet := congrArg Matrix.det hinv
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet
      exact zero_ne_one hdet
    have heq : (M_Pᵀ * N).det = (Nᵀ * M_P).det := by
      rw [← Matrix.det_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rwa [heq]
  -- Now apply `arch_dual_perp` at every infinite place and `nonarch_dual_perp` at every finite place!
  have hMN_ne : MN.det ≠ 0 := hMN.ne_zero
  have hPN_ne : (M_Pᵀ * N).det ≠ 0 := hPN.ne_zero
  have harch_id : ∀ v : InfinitePlace K,
      archLocalGramDet (dualMetric E) v M_P * ‖(E.archMat v).det‖ ^ 2 * (v MN.det) ^ 2 =
        archLocalGramDet E v M_B * (v (M_Pᵀ * N).det) ^ 2 := by
    intro v
    have horth_v : (M_B.map v.embedding)ᵀ * (M_P.map v.embedding) = 0 := by
      have hT : (M_B.map v.embedding)ᵀ = M_Bᵀ.map v.embedding := rfl
      rw [hT, ← Matrix.map_mul, horth, Matrix.map_zero _ (map_zero _)]
    have hMN_map : (concatCols (M_B.map v.embedding) (N.map v.embedding)).submatrix id (finCongr hrs).symm =
        MN.map v.embedding := by
      ext p q
      dsimp only [MN]
      rw [Matrix.map_apply, Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq]
      generalize (finCongr hrs).symm q = j
      obtain ⟨s, rfl⟩ : ∃ s, finSumFinEquiv s = j := ⟨finSumFinEquiv.symm j, finSumFinEquiv.apply_symm_apply j⟩
      cases s with
      | inl a => rw [concatCols_apply_inl, concatCols_apply_inl, Matrix.map_apply]
      | inr b => rw [concatCols_apply_inr, concatCols_apply_inr, Matrix.map_apply]
    have hMN_v : IsUnit ((concatCols (M_B.map v.embedding) (N.map v.embedding)).submatrix id (finCongr hrs).symm).det := by
      rw [hMN_map, det_map_eq]
      exact isUnit_iff_ne_zero.mpr (map_ne_zero_iff v.embedding v.embedding.injective |>.mpr hMN_ne)
    have hPN_map : (M_P.map v.embedding)ᵀ * (N.map v.embedding) = (M_Pᵀ * N).map v.embedding := by
      have hT : (M_P.map v.embedding)ᵀ = M_Pᵀ.map v.embedding := rfl
      rw [hT, ← Matrix.map_mul]
    have hPN_v : IsUnit ((M_P.map v.embedding)ᵀ * (N.map v.embedding)).det := by
      rw [hPN_map, det_map_eq]
      exact isUnit_iff_ne_zero.mpr (map_ne_zero_iff v.embedding v.embedding.injective |>.mpr hPN_ne)
    have h := arch_dual_perp hrs (E.archUnit v) horth_v hMN_v hPN_v
    rw [hMN_map, hPN_map, det_map_eq, det_map_eq,
        InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq] at h
    exact h
  have hfin_id : ∀ w : FinitePlace K,
      finLocalExtNorm (dualMetric E) w M_P * finLocalDetNorm E w * w MN.det =
        finLocalExtNorm E w M_B * w (M_Pᵀ * N).det := by
    intro w
    dsimp only [finLocalExtNorm, finLocalDetNorm, dualMetric]
    cases E.finData w with
    | none =>
      dsimp only [Option.map_none]
      rw [mul_one]
      have h1 := nonarch_dual_perp hrs (v := w.val) (fun x y => FinitePlace.add_le w x y)
        (by rw [Matrix.det_one]; exact isUnit_one) horth hMN hPN
      have hinv1 : (1 : Matrix (Fin D) (Fin D) K)⁻¹ = 1 := by
        rw [Matrix.inv_def, Matrix.adjugate_one, Matrix.det_one, Ring.inverse_one, one_smul]
      simpa only [hinv1, Matrix.transpose_one, Matrix.one_mul, Matrix.det_one,
        map_one, mul_one, MN, FinitePlace.coe_apply] using h1
    | some d =>
      rcases d with ⟨e, A, hA⟩
      dsimp only [Option.map_some]
      have horth_w : (M_B.map e.emb)ᵀ * (M_P.map e.emb) = 0 := by
        have hT : (M_B.map e.emb)ᵀ = M_Bᵀ.map e.emb := rfl
        rw [hT, ← Matrix.map_mul, horth, Matrix.map_zero _ (map_zero _)]
      have hMN_map : (concatCols (M_B.map e.emb) (N.map e.emb)).submatrix id (finCongr hrs).symm =
          MN.map e.emb := by
        ext p q
        dsimp only [MN]
        rw [Matrix.map_apply, Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq]
        generalize (finCongr hrs).symm q = j
        obtain ⟨s, rfl⟩ : ∃ s, finSumFinEquiv s = j := ⟨finSumFinEquiv.symm j, finSumFinEquiv.apply_symm_apply j⟩
        cases s with
        | inl a => rw [concatCols_apply_inl, concatCols_apply_inl, Matrix.map_apply]
        | inr b => rw [concatCols_apply_inr, concatCols_apply_inr, Matrix.map_apply]
      have hMN_w : IsUnit ((concatCols (M_B.map e.emb) (N.map e.emb)).submatrix id (finCongr hrs).symm).det := by
        rw [hMN_map, det_map_eq]
        exact isUnit_iff_ne_zero.mpr (map_ne_zero_iff e.emb e.emb.injective |>.mpr hMN_ne)
      have hPN_map : (M_P.map e.emb)ᵀ * (N.map e.emb) = (M_Pᵀ * N).map e.emb := by
        have hT : (M_P.map e.emb)ᵀ = M_Pᵀ.map e.emb := rfl
        rw [hT, ← Matrix.map_mul]
      have hPN_w : IsUnit ((M_P.map e.emb)ᵀ * (N.map e.emb)).det := by
        rw [hPN_map, det_map_eq]
        exact isUnit_iff_ne_zero.mpr (map_ne_zero_iff e.emb e.emb.injective |>.mpr hPN_ne)
      have h1 := nonarch_dual_perp hrs (v := e.absVal) e.nonarch hA horth_w hMN_w hPN_w
      rw [hMN_map, hPN_map, det_map_eq, det_map_eq, e.extends_v, e.extends_v] at h1
      exact h1
  -- Take logarithms, multiply by place weights, and cancel `MN.det` and `(M_Pᵀ * N).det` via `log_product_formula`!
  rw [deg, deg, deg_top]
  unfold degOfMat
  have harch_sum :
      (∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet (dualMetric E) v M_P)) +
      (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(E.archMat v).det‖) -
      (∑ v : InfinitePlace K, infWeight v * Real.log (v MN.det)) =
      (∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v M_B)) -
      (∑ v : InfinitePlace K, infWeight v * Real.log (v (M_Pᵀ * N).det)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hlog := congrArg Real.log (harch_id v)
    have h1 := archLocalGramDet_pos (dualMetric E) v (basisMat_injective (dotPerp U))
    have h2 : 0 < ‖(E.archMat v).det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (E.archUnit v).ne_zero)
    have h3 : 0 < (v MN.det) ^ 2 := sq_pos_of_pos (infPlace_pos_of_ne_zero v hMN_ne)
    have h4 := archLocalGramDet_pos E v (basisMat_injective U)
    have h5 : 0 < (v (M_Pᵀ * N).det) ^ 2 := sq_pos_of_pos (infPlace_pos_of_ne_zero v hPN_ne)
    rw [Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
        Real.log_mul h4.ne' h5.ne', Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have hmul := congrArg (-(1 / 2 : ℝ) * infWeight v * ·) hlog
    linarith
  have hfin_sum :
      (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm (dualMetric E) w M_P)) +
      (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalDetNorm E w)) -
      (∑ᶠ w : FinitePlace K, finWeight K * Real.log (w MN.det)) =
      (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm E w M_B)) -
      (∑ᶠ w : FinitePlace K, finWeight K * Real.log (w (M_Pᵀ * N).det)) := by
    have hs1 := finWeight_log_finLocalExtNorm_finite_support (dualMetric E) (basisMat_injective (dotPerp U))
    have hs2 : (Function.support fun w : FinitePlace K => -finWeight K * Real.log (finLocalDetNorm E w)).Finite := by
      refine E.finSupp.finite_toSet.subset fun w hw => ?_
      by_contra hnot
      rw [Function.mem_support, finLocalDetNorm_eq_one_of_not_mem E hnot, Real.log_one, mul_zero] at hw
      exact hw rfl
    have hs3 : (Function.support fun w : FinitePlace K => finWeight K * Real.log (w MN.det)).Finite := by
      refine (FinitePlace.hasFiniteMulSupport hMN_ne).subset fun w hw => ?_
      rw [Function.mem_support] at hw; exact fun h1 => hw (by dsimp only at h1; rw [h1, Real.log_one, mul_zero])
    have hs4 := finWeight_log_finLocalExtNorm_finite_support E (basisMat_injective U)
    have hs5 : (Function.support fun w : FinitePlace K => finWeight K * Real.log (w (M_Pᵀ * N).det)).Finite := by
      refine (FinitePlace.hasFiniteMulSupport hPN_ne).subset fun w hw => ?_
      rw [Function.mem_support] at hw; exact fun h1 => hw (by dsimp only at h1; rw [h1, Real.log_one, mul_zero])
    let S := (hs1.union (hs2.union (hs3.union (hs4.union hs5)))).toFinset
    have hsub1 : Function.support (fun w : FinitePlace K => -finWeight K * Real.log (finLocalExtNorm (dualMetric E) w M_P)) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inl hw)
    have hsub2 : Function.support (fun w : FinitePlace K => -finWeight K * Real.log (finLocalDetNorm E w)) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inr (Or.inl hw))
    have hsub3 : Function.support (fun w : FinitePlace K => finWeight K * Real.log (w MN.det)) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inr (Or.inr (Or.inl hw)))
    have hsub4 : Function.support (fun w : FinitePlace K => -finWeight K * Real.log (finLocalExtNorm E w M_B)) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inr (Or.inr (Or.inr (Or.inl hw))))
    have hsub5 : Function.support (fun w : FinitePlace K => finWeight K * Real.log (w (M_Pᵀ * N).det)) ⊆ (S : Set (FinitePlace K)) :=
      fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inr (Or.inr (Or.inr (Or.inr hw))))
    rw [finsum_eq_sum_of_support_subset _ hsub1, finsum_eq_sum_of_support_subset _ hsub2,
        finsum_eq_sum_of_support_subset _ hsub3, finsum_eq_sum_of_support_subset _ hsub4,
        finsum_eq_sum_of_support_subset _ hsub5, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hlog := congrArg Real.log (hfin_id w)
    have h1 := finLocalExtNorm_pos (dualMetric E) w (basisMat_injective (dotPerp U))
    have h2 := finLocalDetNorm_pos E w
    have h3 : 0 < w MN.det := FinitePlace.pos_iff.mpr hMN_ne
    have h4 := finLocalExtNorm_pos E w (basisMat_injective U)
    have h5 : 0 < w (M_Pᵀ * N).det := FinitePlace.pos_iff.mpr hPN_ne
    rw [Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
        Real.log_mul h4.ne' h5.ne'] at hlog
    have hmul := congrArg (-finWeight K * ·) hlog
    linarith
  have hpf1 := log_product_formula hMN_ne
  have hpf2 := log_product_formula hPN_ne
  linarith

end ArakelovDegree

section Northcott

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

/-- Determinant of a matrix equal to `1` on all rows `t ≠ j` and having `(j, j)` entry `x` equals `x`. -/
lemma det_updateRow_one {r : ℕ} (M : Matrix (Fin r) (Fin r) K) (j : Fin r)
    (hrows : ∀ t : Fin r, t ≠ j → ∀ c : Fin r, M t c = (1 : Matrix (Fin r) (Fin r) K) t c) :
    M.det = M j j := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [Finset.prod_eq_single j]
    · intro t _ htj
      rw [hrows t htj t, Matrix.one_apply_eq]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro σ _ hσ
    -- Since `σ ≠ 1`, there is some `t ≠ j` with `σ t ≠ t`, so `M (σ t) t = 0` or `M t (σ t) = 0`!
    -- Wait: `Matrix.det_apply` sums `∏ i, M (σ i) i`!
    have hex : ∃ i : Fin r, σ i ≠ j ∧ σ i ≠ i := by
      by_cases hσj : σ j = j
      · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
          by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
        refine ⟨i, ?_, hi⟩
        intro heq
        have : i = j := σ.injective (heq.trans hσj.symm)
        exact hi (by rw [this, hσj])
      · -- `σ j ≠ j`, take `i = j`!
        exact ⟨j, hσj, hσj⟩
    obtain ⟨i, hi_nej, hi_nei⟩ := hex
    have h0 : M (σ i) i = 0 := by
      rw [hrows (σ i) hi_nej i, Matrix.one_apply_ne hi_nei]
    have hprod0 : ∏ k : Fin r, M (σ k) k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0
    rw [hprod0, smul_zero]
  · intro h; exact absurd (Finset.mem_univ 1) h

/-- For a `D × r` matrix `B` over `K` with `B.submatrix I id = 1`, every entry `B p j` satisfies:
1. at every infinite place `v`: `(max (v (B p j)) 1)^2 ≤ gramDet (B.map v.embedding)`,
2. at every finite place `w`: `max (w (B p j)) 1 ≤ extMaxNorm w.val B`. -/
lemma pivot_entry_bounds {r : ℕ} (B : Matrix (Fin D) (Fin r) K) (I : Fin r ↪ Fin D)
    (hI : B.submatrix I id = 1) (p : Fin D) (j : Fin r) :
    (∀ v : InfinitePlace K, (max (v (B p j)) 1) ^ 2 ≤ gramDet (B.map v.embedding)) ∧
    (∀ w : FinitePlace K, max (w (B p j)) 1 ≤ extMaxNorm w.val B) := by
  -- First, `1 = det (B.submatrix I id)` gives the bound `1 ≤ ...`!
  have h1_arch : ∀ v : InfinitePlace K, (1 : ℝ) ^ 2 ≤ gramDet (B.map v.embedding) := fun v => by
    have h := gramDet_ge_norm_det_submatrix_sq (B.map v.embedding) I
    have hsub : (B.map v.embedding).submatrix I id = 1 := by
      have : (B.map v.embedding).submatrix I id = (B.submatrix I id).map v.embedding := rfl
      rw [this, hI, Matrix.map_one v.embedding (map_zero _) (map_one _)]
    rw [hsub, Matrix.det_one, norm_one] at h
    exact h
  have h1_fin : ∀ w : FinitePlace K, (1 : ℝ) ≤ extMaxNorm w.val B := fun w => by
    have h := minor_le_extMaxNorm w.val B I
    rw [hI, Matrix.det_one, map_one] at h
    exact h
  -- Second, for `B p j`: either `p ∈ range I` (so `B p j ∈ {0, 1}`), or `p ∉ range I` (replace `I j` by `p`)!
  have hval_arch : ∀ v : InfinitePlace K, (v (B p j)) ^ 2 ≤ gramDet (B.map v.embedding) := fun v => by
    by_cases hp : ∃ t : Fin r, I t = p
    · obtain ⟨t, rfl⟩ := hp
      have hent : B (I t) j = (1 : Matrix (Fin r) (Fin r) K) t j := congrFun (congrFun hI t) j
      rw [hent, Matrix.one_apply]
      split_ifs
      · rw [map_one]; exact h1_arch v
      · rw [map_zero, zero_pow (by norm_num)]; exact gramDet_nonneg _
    · push Not at hp
      let I' : Fin r ↪ Fin D :=
        ⟨fun t => if t = j then p else I t, fun a b hab => by
          by_cases ha : a = j <;> by_cases hb : b = j
          · rw [ha, hb]
          · simp only [ha, hb, ↓reduceIte] at hab; exact absurd hab.symm (hp b)
          · simp only [ha, hb, ↓reduceIte] at hab; exact absurd hab (hp a)
          · simp only [ha, hb, ↓reduceIte] at hab; exact I.injective hab⟩
      have hdet : (B.submatrix I' id).det = B p j := by
        have h := det_updateRow_one (B.submatrix I' id) j (fun t htj c => by
          change B (if t = j then p else I t) c = (1 : Matrix (Fin r) (Fin r) K) t c
          rw [if_neg htj]
          exact congrFun (congrFun hI t) c)
        rw [h]
        change B (if j = j then p else I j) j = B p j
        simp
      have hg := gramDet_ge_norm_det_submatrix_sq (B.map v.embedding) I'
      have hsub : (B.map v.embedding).submatrix I' id = (B.submatrix I' id).map v.embedding := rfl
      rw [hsub, det_map_eq, hdet, InfinitePlace.norm_embedding_eq] at hg
      exact hg
  have hval_fin : ∀ w : FinitePlace K, w (B p j) ≤ extMaxNorm w.val B := fun w => by
    by_cases hp : ∃ t : Fin r, I t = p
    · obtain ⟨t, rfl⟩ := hp
      have hent : B (I t) j = (1 : Matrix (Fin r) (Fin r) K) t j := congrFun (congrFun hI t) j
      rw [hent, Matrix.one_apply]
      split_ifs
      · rw [map_one]; exact h1_fin w
      · rw [map_zero]; exact extMaxNorm_nonneg _ _
    · push Not at hp
      let I' : Fin r ↪ Fin D :=
        ⟨fun t => if t = j then p else I t, fun a b hab => by
          by_cases ha : a = j <;> by_cases hb : b = j
          · rw [ha, hb]
          · simp only [ha, hb, ↓reduceIte] at hab; exact absurd hab.symm (hp b)
          · simp only [ha, hb, ↓reduceIte] at hab; exact absurd hab (hp a)
          · simp only [ha, hb, ↓reduceIte] at hab; exact I.injective hab⟩
      have hdet : (B.submatrix I' id).det = B p j := by
        have h := det_updateRow_one (B.submatrix I' id) j (fun t htj c => by
          change B (if t = j then p else I t) c = (1 : Matrix (Fin r) (Fin r) K) t c
          rw [if_neg htj]
          exact congrFun (congrFun hI t) c)
        rw [h]
        change B (if j = j then p else I j) j = B p j
        simp
      have hg := minor_le_extMaxNorm w.val B I'
      rw [hdet] at hg
      exact hg
  refine ⟨fun v => ?_, fun w => max_le (hval_fin w) (h1_fin w)⟩
  rcases max_choice (v (B p j)) 1 with hm | hm
  · rw [hm]; exact hval_arch v
  · rw [hm]; exact h1_arch v

/-- **Northcott Finiteness for Subspaces of Bounded Arakelov Degree**:
for any adelic metric `E` on `K^D` and any `c : ℝ`, `{U ≤ K^D | c ≤ deg E U}` is finite! -/
theorem finite_subspaces_deg_ge (E : AdelicMetric K D) (c : ℝ) :
    {U : Submodule K (Fin D → K) | c ≤ deg E U}.Finite := by
  -- Decompose over `r ∈ {0, ..., D}` and pivot row set `I : Fin r ↪ Fin D`.
  have hsub_union : {U : Submodule K (Fin D → K) | c ≤ deg E U} ⊆
      ⋃ (r : Fin (D + 1)) (I : Fin r.1 ↪ Fin D),
        {U : Submodule K (Fin D → K) | ∃ h : Module.finrank K U = r.1,
          c ≤ deg E U ∧ (((basisMat U).submatrix I (finCongr h.symm)).det ≠ 0)} := by
    intro U hU
    have hr : Module.finrank K U < D + 1 := by
      have := Submodule.finrank_le U
      rw [Module.finrank_pi, Fintype.card_fin] at this; omega
    obtain ⟨I, hI⟩ := exists_nonzero_minor_of_injective (basisMat_injective U)
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨⟨Module.finrank K U, hr⟩, I, rfl, hU, ?_⟩
    simpa using hI
  refine (Set.finite_iUnion fun r => Set.finite_iUnion fun I => ?_).subset hsub_union
  -- Fix `r : Fin (D + 1)` and `I : Fin r.1 ↪ Fin D`.
  -- Define a constant `C_E ≥ 0` bounding the metric distortion of `E⁻¹` at all places!
  let C_arch : ℝ := ∑ v : InfinitePlace K, (1 / 2 : ℝ) * infWeight v * (r.1 : ℝ) *
      Real.log (max 1 (frobNormSq (E.archMat v)⁻¹))
  let C_fin : ℝ := ∑ w ∈ E.finSupp, finWeight K * (r.1 : ℝ) *
      Real.log (match E.finData w with
        | none => 1
        | some ⟨e, A, _⟩ => max 1 (maxEntryNorm e.absVal A⁻¹))
  let B_ht : ℝ := Real.exp (Kdeg K * (C_arch + C_fin - c))
  -- Map each `U` in the slice to its unique pivot-normalized matrix `B' U : Matrix (Fin D) (Fin r.1) K`!
  let S_slice := {U : Submodule K (Fin D → K) | ∃ h : Module.finrank K U = r.1,
    c ≤ deg E U ∧ (((basisMat U).submatrix I (finCongr h.symm)).det ≠ 0)}
  let pivotMat : S_slice → Matrix (Fin D) (Fin r.1) K := fun ⟨U, hU⟩ =>
    let B0 : Matrix (Fin D) (Fin r.1) K := (basisMat U).submatrix id (finCongr hU.1.symm)
    B0 * (B0.submatrix I id)⁻¹
  -- Step 1: `pivotMat` is injective because `range (toLin' (pivotMat U)) = U`!
  have hpivot_inj : Function.Injective pivotMat := by
    have hrange : ∀ u : S_slice, LinearMap.range (Matrix.toLin' (pivotMat u)) = u.1 := by
      rintro ⟨U, h, hc, hdet⟩
      let B0 : Matrix (Fin D) (Fin r.1) K := (basisMat U).submatrix id (finCongr h.symm)
      have hdet0 : IsUnit (B0.submatrix I id).det := isUnit_iff_ne_zero.mpr hdet
      have hB0_range : LinearMap.range (Matrix.toLin' B0) = U := by
        rw [← basisMat_range U]
        ext v; simp only [LinearMap.mem_range]
        constructor
        · rintro ⟨x, rfl⟩
          refine ⟨x ∘ finCongr h, ?_⟩
          ext p
          simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B0, Matrix.submatrix_apply, id_eq,
            Function.comp_apply]
          rw [← Equiv.sum_comp (finCongr h)]
          refine Finset.sum_congr rfl fun j _ => by simp
        · rintro ⟨x, rfl⟩
          refine ⟨x ∘ (finCongr h).symm, ?_⟩
          ext p
          simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B0, Matrix.submatrix_apply, id_eq,
            Function.comp_apply]
          rw [← Equiv.sum_comp (finCongr h).symm]
          refine Finset.sum_congr rfl fun j _ => by simp
      show LinearMap.range (Matrix.toLin' (B0 * (B0.submatrix I id)⁻¹)) = U
      rw [← hB0_range]
      ext v; simp only [LinearMap.mem_range]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(B0.submatrix I id)⁻¹ *ᵥ x, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]⟩
      · rintro ⟨x, rfl⟩
        refine ⟨(B0.submatrix I id) *ᵥ x, ?_⟩
        simp only [Matrix.toLin'_apply]
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc B0,
            Matrix.nonsing_inv_mul _ hdet0, Matrix.mul_one]
    intro u₁ u₂ heq
    apply Subtype.ext
    rw [← hrange u₁, ← hrange u₂, heq]
  -- Step 2: Every entry of `pivotMat u` has `Height.mulHeight₁ ≤ B_ht`!
  have hpivot_ht : ∀ (u : S_slice) (p : Fin D) (j : Fin r.1),
      Height.mulHeight₁ (pivotMat u p j) ≤ B_ht := by
    rintro ⟨U, h, hdeg_c, hdet⟩ p j
    let B0 : Matrix (Fin D) (Fin r.1) K := (basisMat U).submatrix id (finCongr h.symm)
    have hdet0 : IsUnit (B0.submatrix I id).det := isUnit_iff_ne_zero.mpr hdet
    let B' : Matrix (Fin D) (Fin r.1) K := B0 * (B0.submatrix I id)⁻¹
    have hB'_I : B'.submatrix I id = 1 := by
      have hsub : (B0 * (B0.submatrix I id)⁻¹).submatrix I id =
          (B0.submatrix I id) * (B0.submatrix I id)⁻¹ := by
        ext a b; simp [Matrix.mul_apply]
      rw [hsub, Matrix.mul_nonsing_inv _ hdet0]
    have hB0_inj : Function.Injective (Matrix.toLin' B0) := by
      intro x y hxy
      have h1 : Matrix.toLin' (basisMat U) (x ∘ finCongr h) =
          Matrix.toLin' (basisMat U) (y ∘ finCongr h) := by
        ext q
        have hq := congrFun hxy q
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B0, Matrix.submatrix_apply, id_eq] at hq ⊢
        rw [← Equiv.sum_comp (finCongr h).symm, ← Equiv.sum_comp (finCongr h).symm]
        simpa [Function.comp_apply] using hq
      have h2 := basisMat_injective U h1
      ext k
      have := congrFun h2 ((finCongr h).symm k)
      simpa using this
    have hB'_inj : Function.Injective (Matrix.toLin' B') := by
      intro x y hxy
      have h1 := hB0_inj (by
        change B0 *ᵥ ((B0.submatrix I id)⁻¹ *ᵥ x) = B0 *ᵥ ((B0.submatrix I id)⁻¹ *ᵥ y)
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; exact hxy)
      have h2 := congrArg ((B0.submatrix I id) *ᵥ ·) h1
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet0,
           Matrix.one_mulVec, Matrix.one_mulVec] at h2
    have hdeg_B' : deg E U = degOfMat E B' := by
      have hinv_unit : IsUnit (B0.submatrix I id)⁻¹.det := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact isUnit_iff_ne_zero.mpr (inv_ne_zero hdet0.ne_zero)
      unfold deg
      rw [← degOfMat_submatrix_equiv E (basisMat U) (finCongr h.symm),
          ← degOfMat_mul_right E hB0_inj hinv_unit]
    set x := B' p j
    obtain ⟨harch_x, hfin_x⟩ := pivot_entry_bounds B' I hB'_I p j
    -- Local log bounds at infinite places:
    have hinf_le : ∑ v : InfinitePlace K, infWeight v * Real.log (max (v x) 1) ≤
        C_arch + ∑ v : InfinitePlace K, (1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v B') := by
      dsimp only [C_arch]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      have hmx_pos : 0 < max (v x) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hgram_le : gramDet (B'.map v.embedding) ≤
          (max 1 (frobNormSq (E.archMat v)⁻¹)) ^ r.1 * archLocalGramDet E v B' := by
        unfold archLocalGramDet
        have hfac : B'.map v.embedding = (E.archMat v)⁻¹ * (E.archMat v * B'.map v.embedding) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (E.archUnit v), Matrix.one_mul]
        calc gramDet (B'.map v.embedding)
            = gramDet ((E.archMat v)⁻¹ * (E.archMat v * B'.map v.embedding)) := by rw [← hfac]
          _ ≤ (frobNormSq (E.archMat v)⁻¹) ^ r.1 * gramDet (E.archMat v * B'.map v.embedding) :=
              gramDet_mul_left_le _ _
          _ ≤ (max 1 (frobNormSq (E.archMat v)⁻¹)) ^ r.1 * gramDet (E.archMat v * B'.map v.embedding) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (frobNormSq_nonneg _) (le_max_right _ _) r.1) (gramDet_nonneg _)
      have hle := (harch_x v).trans hgram_le
      have hC_pos : 0 < max 1 (frobNormSq (E.archMat v)⁻¹) := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hE_pos := archLocalGramDet_pos E v hB'_inj
      have hlog := Real.log_le_log (sq_pos_of_pos hmx_pos) hle
      rw [Real.log_pow, Real.log_mul (pow_pos hC_pos r.1).ne' hE_pos.ne', Real.log_pow] at hlog
      push_cast at hlog
      have hw_nn := infWeight_nonneg v
      nlinarith
    -- Local log bounds at finite places:
    have hfin_le : ∑ᶠ w : FinitePlace K, finWeight K * Real.log (max (w x) 1) ≤
        C_fin + ∑ᶠ w : FinitePlace K, finWeight K * Real.log (finLocalExtNorm E w B') := by
      have hsupp_x : (Function.support fun w : FinitePlace K => finWeight K * Real.log (max (w x) 1)).Finite := by
        by_cases hx0 : x = 0
        · have : (Function.support fun w : FinitePlace K => finWeight K * Real.log (max (w x) 1)) = ∅ := by
            ext w; simp [hx0]
          rw [this]; exact Set.finite_empty
        · refine (FinitePlace.hasFiniteMulSupport hx0).subset fun w hw => ?_
          rw [Function.mem_support] at hw
          exact fun h1 => hw (by dsimp only at h1; rw [h1, max_self, Real.log_one, mul_zero])
      have hsupp_B' : (Function.support fun w : FinitePlace K => finWeight K * Real.log (finLocalExtNorm E w B')).Finite := by
        refine (finLocalExtNorm_eq_one_cofinite E hB'_inj).subset fun w hw => ?_
        rw [Function.mem_support] at hw ⊢
        exact fun h0 => hw (by rw [h0, mul_zero])
      let S := (hsupp_x.union (hsupp_B'.union E.finSupp.finite_toSet)).toFinset
      have hsub1 : Function.support (fun w : FinitePlace K => finWeight K * Real.log (max (w x) 1)) ⊆ (S : Set (FinitePlace K)) :=
        fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inl hw)
      have hsub2 : Function.support (fun w : FinitePlace K => finWeight K * Real.log (finLocalExtNorm E w B')) ⊆ (S : Set (FinitePlace K)) :=
        fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inr (Or.inl hw))
      have hES : E.finSupp ⊆ S := fun w hw => Set.Finite.mem_toFinset _ |>.mpr (Or.inr (Or.inr hw))
      rw [finsum_eq_sum_of_support_subset _ hsub1, finsum_eq_sum_of_support_subset _ hsub2]
      let g_C : FinitePlace K → ℝ := fun w => finWeight K * (r.1 : ℝ) *
          Real.log (match E.finData w with
            | none => 1
            | some ⟨e, A, _⟩ => max 1 (maxEntryNorm e.absVal A⁻¹))
      have hC_eq : C_fin = ∑ w ∈ S, g_C w := by
        dsimp only [C_fin, g_C]
        refine Finset.sum_subset hES fun w _ hw_not => ?_
        rw [E.finData_none w hw_not, Real.log_one, mul_zero]
      rw [hC_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => ?_
      have hmx_pos : 0 < max (w x) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hE_pos := finLocalExtNorm_pos E w hB'_inj
      dsimp only [g_C]
      cases hd : E.finData w with
      | none =>
        rw [Real.log_one, mul_zero, zero_add]
        have hle : max (w x) 1 ≤ finLocalExtNorm E w B' := by
          unfold finLocalExtNorm; rw [hd]; exact hfin_x w
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hmx_pos hle) (finWeight_nonneg K)
      | some d =>
        have hfac : B'.map d.1.emb = d.2.1⁻¹ * (d.2.1 * B'.map d.1.emb) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ d.2.2, Matrix.one_mul]
        have hnorm_le : extMaxNorm w.val B' ≤
            (max 1 (maxEntryNorm d.1.absVal d.2.1⁻¹)) ^ r.1 * finLocalExtNorm E w B' := by
          unfold finLocalExtNorm; rw [hd]
          have hrD : r.1 ≤ D := Nat.lt_succ_iff.mp r.2
          have hpos_AB' : 0 < extMaxNorm d.1.absVal (d.2.1 * B'.map d.1.emb) :=
            (extMaxNorm_pos_of_injective d.1.absVal
              (injective_mul_left_of_isUnit d.2.2 (injective_toLin_map d.1.emb hB'_inj))).2
          calc extMaxNorm w.val B'
              = extMaxNorm d.1.absVal (B'.map d.1.emb) := (extMaxNorm_map_nonArchExt d.1 B').symm
            _ = extMaxNorm d.1.absVal (d.2.1⁻¹ * (d.2.1 * B'.map d.1.emb)) := by rw [← hfac]
            _ ≤ (maxEntryNorm d.1.absVal d.2.1⁻¹) ^ r.1 * extMaxNorm d.1.absVal (d.2.1 * B'.map d.1.emb) :=
                extMaxNorm_mul_left_le hrD d.1.nonarch _ _ hpos_AB'
            _ ≤ (max 1 (maxEntryNorm d.1.absVal d.2.1⁻¹)) ^ r.1 * extMaxNorm d.1.absVal (d.2.1 * B'.map d.1.emb) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (maxEntryNorm_nonneg _ _) (le_max_right _ _) r.1)
                  (extMaxNorm_nonneg _ _)
        have hle := (hfin_x w).trans hnorm_le
        have hC_pos : 0 < max 1 (maxEntryNorm d.1.absVal d.2.1⁻¹) := lt_of_lt_of_le one_pos (le_max_left _ _)
        have hlog := Real.log_le_log hmx_pos hle
        rw [Real.log_mul (pow_pos hC_pos r.1).ne' hE_pos.ne', Real.log_pow] at hlog
        have hw_nn := finWeight_nonneg K
        nlinarith
    -- Relate `Height.mulHeight₁ x` to the sum of logs via `NumberField.mulHeight₁_eq`!
    have hht_log : Real.log (Height.mulHeight₁ x) =
        Kdeg K * ((∑ v : InfinitePlace K, infWeight v * Real.log (max (v x) 1)) +
          ∑ᶠ w : FinitePlace K, finWeight K * Real.log (max (w x) 1)) := by
      rw [NumberField.mulHeight₁_eq x]
      have hinf_pos : 0 < ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult :=
        Finset.prod_pos fun v _ => pow_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) v.mult
      have hfin_supp_x : (fun w : FinitePlace K => max (w x) 1).HasFiniteMulSupport := by
        by_cases hx0 : x = 0
        · have : Function.mulSupport (fun w : FinitePlace K => max (w x) 1) = ∅ := by
            ext w; simp [hx0]
          rw [Function.HasFiniteMulSupport, this]; exact Set.finite_empty
        · refine (FinitePlace.hasFiniteMulSupport hx0).subset fun w hw => ?_
          rw [Function.mem_mulSupport] at hw ⊢
          exact fun h1 => hw (by rw [h1, max_self])
      have hfin_sub_x : Function.mulSupport (fun w : FinitePlace K => max (w x) 1) ⊆
          (hfin_supp_x.toFinset : Set (FinitePlace K)) :=
        fun w hw => hfin_supp_x.mem_toFinset.mpr hw
      have hfin_pos : 0 < ∏ᶠ w : FinitePlace K, max (w x) 1 := by
        rw [finprod_eq_prod_of_mulSupport_subset _ hfin_sub_x]
        exact Finset.prod_pos fun w _ => lt_of_lt_of_le one_pos (le_max_right _ _)
      rw [Real.log_mul hinf_pos.ne' hfin_pos.ne',
          Real.log_prod (fun v _ => (pow_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) v.mult).ne')]
      have h1 : ∑ v : InfinitePlace K, Real.log (max (v x) 1 ^ v.mult) =
          Kdeg K * ∑ v : InfinitePlace K, infWeight v * Real.log (max (v x) 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Real.log_pow]
        unfold infWeight
        have hK := (Kdeg_pos K).ne'
        field_simp [hK]
      have h2 : Real.log (∏ᶠ w : FinitePlace K, max (w x) 1) =
          Kdeg K * ∑ᶠ w : FinitePlace K, finWeight K * Real.log (max (w x) 1) := by
        let S := hfin_supp_x.toFinset
        have hsub2 : Function.support (fun w : FinitePlace K => finWeight K * Real.log (max (w x) 1)) ⊆ (S : Set (FinitePlace K)) := by
          intro w hw; apply hfin_sub_x; rw [Function.mem_support] at hw
          exact fun h1 => hw (by dsimp only at h1; rw [h1, Real.log_one, mul_zero])
        rw [finprod_eq_prod_of_mulSupport_subset _ hfin_sub_x,
            finsum_eq_sum_of_support_subset _ hsub2,
            Real.log_prod (fun w _ => (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'),
            Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        unfold finWeight
        have hK := (Kdeg_pos K).ne'
        field_simp [hK]
      rw [h1, h2, ← mul_add]
    -- Combine with `degOfMat E B' = deg E U ≥ c`!
    have hneg_deg : (∑ v : InfinitePlace K, (1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v B')) +
        ∑ᶠ w : FinitePlace K, finWeight K * Real.log (finLocalExtNorm E w B') = -degOfMat E B' := by
      unfold degOfMat
      have h1 : (∑ v : InfinitePlace K, -(1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v B')) =
          -(∑ v : InfinitePlace K, (1 / 2 : ℝ) * infWeight v * Real.log (archLocalGramDet E v B')) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : (∑ᶠ w : FinitePlace K, -finWeight K * Real.log (finLocalExtNorm E w B')) =
          -(∑ᶠ w : FinitePlace K, finWeight K * Real.log (finLocalExtNorm E w B')) := by
        rw [← finsum_neg_distrib]
        exact finsum_congr fun _ => by ring
      rw [h1, h2]; ring
    have hlog_le : Real.log (Height.mulHeight₁ x) ≤ Kdeg K * (C_arch + C_fin - c) := by
      rw [hht_log]
      refine mul_le_mul_of_nonneg_left ?_ (Kdeg_pos K).le
      linarith [hinf_le, hfin_le, hneg_deg, hdeg_B', hdeg_c]
    have hht_pos : 0 < Height.mulHeight₁ x := by
      rw [NumberField.mulHeight₁_eq x]
      have hfin_supp_x : (fun w : FinitePlace K => max (w x) 1).HasFiniteMulSupport := by
        by_cases hx0 : x = 0
        · have : Function.mulSupport (fun w : FinitePlace K => max (w x) 1) = ∅ := by
            ext w; simp [hx0]
          rw [Function.HasFiniteMulSupport, this]; exact Set.finite_empty
        · refine (FinitePlace.hasFiniteMulSupport hx0).subset fun w hw => ?_
          rw [Function.mem_mulSupport] at hw ⊢
          exact fun h1 => hw (by rw [h1, max_self])
      have hfin_sub_x' : Function.mulSupport (fun w : FinitePlace K => max (w x) 1) ⊆
          (hfin_supp_x.toFinset : Set (FinitePlace K)) :=
        fun w hw => hfin_supp_x.mem_toFinset.mpr hw
      refine mul_pos (Finset.prod_pos fun v _ => pow_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) v.mult) ?_
      rw [finprod_eq_prod_of_mulSupport_subset _ hfin_sub_x']
      exact Finset.prod_pos fun w _ => lt_of_lt_of_le one_pos (le_max_right _ _)
    calc Height.mulHeight₁ x = Real.exp (Real.log (Height.mulHeight₁ x)) := (Real.exp_log hht_pos).symm
      _ ≤ B_ht := Real.exp_le_exp.mpr hlog_le
  -- Step 3: `{M : Matrix (Fin D) (Fin r.1) K | ∀ p j, mulHeight₁ (M p j) ≤ B_ht}` is finite!
  have hfin_K : {x : K | Height.mulHeight₁ x ≤ B_ht}.Finite :=
    Northcott.finite_le (h := Height.mulHeight₁ (K := K)) B_ht
  have hfin_mat : {M : Matrix (Fin D) (Fin r.1) K | ∀ p j, Height.mulHeight₁ (M p j) ≤ B_ht}.Finite := by
    let Fset := hfin_K.toFinset
    have hsub : {M : Matrix (Fin D) (Fin r.1) K | ∀ p j, Height.mulHeight₁ (M p j) ≤ B_ht} ⊆
        Set.range (fun (f : Fin D → Fin r.1 → Fset) => (fun p j => (f p j : K) : Matrix (Fin D) (Fin r.1) K)) := by
      intro M hM
      refine ⟨fun p j => ⟨M p j, hfin_K.mem_toFinset.mpr (hM p j)⟩, rfl⟩
    exact (Set.finite_range _).subset hsub
  have hrange_fin : (Set.range pivotMat).Finite :=
    hfin_mat.subset (by rintro M ⟨u, rfl⟩ p j; exact hpivot_ht u p j)
  haveI : Finite (Set.range pivotMat) := hrange_fin.to_subtype
  haveI : Finite S_slice :=
    Finite.of_injective (fun u => (⟨pivotMat u, ⟨u, rfl⟩⟩ : Set.range pivotMat))
      (fun _ _ hab => hpivot_inj (congrArg Subtype.val hab))
  exact Set.toFinite S_slice

end Northcott

section HNFiltration

variable {K : Type} [Field K] [NumberField K] {D : ℕ}

/-- Slope `μ_E(U) = deg E U / dim U` (for nonzero subspaces `U`). -/
noncomputable def slope (E : AdelicMetric K D) (U : Submodule K (Fin D → K)) : ℝ :=
  deg E U / (Module.finrank K U : ℝ)

/-- Quotient slope `μ_E(V / U) = (deg E V - deg E U) / (dim V - dim U)`. -/
noncomputable def quotSlope (E : AdelicMetric K D) (U V : Submodule K (Fin D → K)) : ℝ :=
  (deg E V - deg E U) / ((Module.finrank K V : ℝ) - (Module.finrank K U : ℝ))

/-- An adelic bundle `(K^D, E)` is semistable if every nonzero subspace `U` has `μ_E(U) ≤ μ_E(⊤)`. -/
def IsSemistable (E : AdelicMetric K D) : Prop :=
  ∀ U : Submodule K (Fin D → K), U ≠ ⊥ → slope E U ≤ slope E ⊤

/-- **Maximal-slope quotient step**: for any proper subspace `U < ⊤`, there exists `V` with
`U < V ≤ ⊤` maximizing `quotSlope E U V` and, among maximizers, maximizing `Module.finrank K V`. -/
theorem exists_max_slope_step (E : AdelicMetric K D) (U : Submodule K (Fin D → K)) (hU : U < ⊤) :
    ∃ V : Submodule K (Fin D → K), U < V ∧
      (∀ W : Submodule K (Fin D → K), U < W → quotSlope E U W ≤ quotSlope E U V) ∧
      (∀ W : Submodule K (Fin D → K), U < W → quotSlope E U W = quotSlope E U V →
        Module.finrank K W ≤ Module.finrank K V) := by
  let c₀ : ℝ := quotSlope E U ⊤
  let c_deg : ℝ := deg E U + min c₀ ((D : ℝ) * c₀)
  -- Any `W > U` with `quotSlope E U W ≥ c₀` satisfies `deg E W ≥ c_deg`!
  have hdeg_lb : ∀ W : Submodule K (Fin D → K), U < W → c₀ ≤ quotSlope E U W → c_deg ≤ deg E W := by
    intro W hUW hq
    have hdim_lt : Module.finrank K U < Module.finrank K W := Submodule.finrank_lt_finrank_of_lt hUW
    have hdim_le : Module.finrank K W ≤ D := by
      have := Submodule.finrank_le W; rwa [Module.finrank_pi, Fintype.card_fin] at this
    have hd_ge1 : (1 : ℝ) ≤ (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) := by
      have : Module.finrank K U + 1 ≤ Module.finrank K W := hdim_lt
      have : (Module.finrank K U : ℝ) + 1 ≤ (Module.finrank K W : ℝ) := by exact_mod_cast this
      linarith
    have hd_leD : (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) ≤ (D : ℝ) := by
      have : (Module.finrank K W : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdim_le
      have : (0 : ℝ) ≤ (Module.finrank K U : ℝ) := Nat.cast_nonneg _
      linarith
    have hd_pos : 0 < (Module.finrank K W : ℝ) - (Module.finrank K U : ℝ) := by linarith
    have hmul : c₀ * ((Module.finrank K W : ℝ) - (Module.finrank K U : ℝ)) ≤ deg E W - deg E U :=
      (le_div_iff₀ hd_pos).mp hq
    have hmin : min c₀ ((D : ℝ) * c₀) ≤ c₀ * ((Module.finrank K W : ℝ) - (Module.finrank K U : ℝ)) := by
      by_cases hc : 0 ≤ c₀
      · exact (min_le_left _ _).trans (by nlinarith)
      · push Not at hc
        exact (min_le_right _ _).trans (by nlinarith)
    dsimp only [c_deg]
    linarith
  have hfin_all : {W : Submodule K (Fin D → K) | U < W ∧ c₀ ≤ quotSlope E U W}.Finite :=
    (finite_subspaces_deg_ge E c_deg).subset fun W ⟨hUW, hq⟩ => hdeg_lb W hUW hq
  let S : Finset (Submodule K (Fin D → K)) := hfin_all.toFinset
  have htop_mem : (⊤ : Submodule K (Fin D → K)) ∈ S := by
    rw [Set.Finite.mem_toFinset]; exact ⟨hU, le_rfl⟩
  have hS_ne : S.Nonempty := ⟨⊤, htop_mem⟩
  -- Pick maximal slope `μ_max` over `S`!
  obtain ⟨V₀, hV₀_mem, hV₀_max⟩ := S.exists_max_image (quotSlope E U) hS_ne
  let μ_max := quotSlope E U V₀
  -- Among maximizers in `S`, pick one of maximal dimension!
  let S_max := S.filter fun W => quotSlope E U W = μ_max
  have hSmax_ne : S_max.Nonempty := ⟨V₀, Finset.mem_filter.mpr ⟨hV₀_mem, rfl⟩⟩
  obtain ⟨V, hV_mem, hV_dim_max⟩ := S_max.exists_max_image (fun W => Module.finrank K W) hSmax_ne
  have hV_S : V ∈ S := (Finset.mem_filter.mp hV_mem).1
  have hV_slope : quotSlope E U V = μ_max := (Finset.mem_filter.mp hV_mem).2
  have hUV : U < V := (hfin_all.mem_toFinset.mp hV_S).1
  have hμ_ge_c₀ : c₀ ≤ μ_max := (hfin_all.mem_toFinset.mp hV₀_mem).2
  refine ⟨V, hUV, ?_, ?_⟩
  · intro W hUW
    by_cases hq : c₀ ≤ quotSlope E U W
    · have hW_S : W ∈ S := hfin_all.mem_toFinset.mpr ⟨hUW, hq⟩
      rw [hV_slope]; exact hV₀_max W hW_S
    · push Not at hq; rw [hV_slope]; linarith
  · intro W hUW hWeq
    have hW_S : W ∈ S := hfin_all.mem_toFinset.mpr ⟨hUW, by rw [hWeq, hV_slope]; exact hμ_ge_c₀⟩
    have hW_Smax : W ∈ S_max := Finset.mem_filter.mpr ⟨hW_S, hWeq.trans hV_slope⟩
    exact hV_dim_max W hW_Smax

/-- **Harder–Narasimhan Filtration** of an adelic bundle `(K^D, E)`. -/
structure HNFiltration (E : AdelicMetric K D) where
  p : ℕ
  sub : Fin (p + 1) → Submodule K (Fin D → K)
  bot_eq : sub 0 = ⊥
  top_eq : sub ⟨p, Nat.lt_succ_self p⟩ = ⊤
  strictMono : StrictMono sub
  slope_val : Fin p → ℝ
  slope_eq : ∀ j : Fin p,
    slope_val j = quotSlope E (sub j.castSucc) (sub j.succ)
  slope_antitone : ∀ (j₁ j₂ : Fin p), j₁ < j₂ → slope_val j₂ < slope_val j₁
  layer_semistable : ∀ (j : Fin p) (W : Submodule K (Fin D → K)),
    sub j.castSucc ≤ W → W ≤ sub j.succ →
    slope_val j * ((Module.finrank K (sub j.succ) : ℝ) - (Module.finrank K W : ℝ)) ≤
      deg E (sub j.succ) - deg E W
  isSemistable_iff : p = 1 ↔ IsSemistable E

/-- Existence of the Harder–Narasimhan filtration for every adelic bundle `(K^D, E)` with `D ≥ 1`. -/
theorem exists_hn_filtration (hD : 1 ≤ D) (E : AdelicMetric K D) :
    Nonempty (HNFiltration E) := by
  -- Build by strong induction on `D - finrank U` a maximal-slope chain from any `U < ⊤` to `⊤`!
  have hbuild : ∀ (n : ℕ) (U : Submodule K (Fin D → K)),
      D - Module.finrank K U = n → U < ⊤ →
      ∃ (p : ℕ) (hp : 1 ≤ p) (sub : Fin (p + 1) → Submodule K (Fin D → K)),
        sub 0 = U ∧
        sub ⟨p, Nat.lt_succ_self p⟩ = ⊤ ∧
        StrictMono sub ∧
        (∀ j : Fin p,
          (∀ W, sub j.castSucc < W → quotSlope E (sub j.castSucc) W ≤
            quotSlope E (sub j.castSucc) (sub j.succ)) ∧
          (∀ W, sub j.castSucc < W →
            quotSlope E (sub j.castSucc) W = quotSlope E (sub j.castSucc) (sub j.succ) →
            Module.finrank K W ≤ Module.finrank K (sub j.succ))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hn hU
      obtain ⟨V, hUV, hV_max, hV_dim⟩ := exists_max_slope_step E U hU
      have hdim_lt : Module.finrank K U < Module.finrank K V := Submodule.finrank_lt_finrank_of_lt hUV
      have hdim_le : Module.finrank K V ≤ D := by
        have := Submodule.finrank_le V; rwa [Module.finrank_pi, Fintype.card_fin] at this
      by_cases hVtop : V = ⊤
      · subst hVtop
        let sub : Fin 2 → Submodule K (Fin D → K) := ![U, ⊤]
        refine ⟨1, le_rfl, sub, rfl, rfl, ?_, ?_⟩
        · intro a b hab
          fin_cases a <;> fin_cases b <;> simp_all [sub]
        · intro j
          fin_cases j
          exact ⟨hV_max, hV_dim⟩
      · have hV_lt : V < ⊤ := lt_top_iff_ne_top.mpr hVtop
        have hrem_lt : D - Module.finrank K V < n := by omega
        obtain ⟨q, hq_pos, sub', hsub'0, hsub'top, hsub'mono, hsub'opt⟩ :=
          ih (D - Module.finrank K V) hrem_lt V rfl hV_lt
        let sub : Fin (q + 1 + 1) → Submodule K (Fin D → K) :=
          Fin.cons (α := fun _ => Submodule K (Fin D → K)) U sub'
        refine ⟨q + 1, by omega, sub, rfl, ?_, ?_, ?_⟩
        · change Fin.cons (α := fun _ => Submodule K (Fin D → K)) U sub' (Fin.succ ⟨q, Nat.lt_succ_self q⟩) = ⊤
          rw [Fin.cons_succ]; exact hsub'top
        · intro a b hab
          induction a using Fin.cases with
          | zero =>
            induction b using Fin.cases with
            | zero => exact absurd hab (lt_irrefl _)
            | succ b' =>
              simp only [sub, Fin.cons_zero, Fin.cons_succ]
              rcases eq_or_lt_of_le (Fin.zero_le b') with rfl | hb'
              · rw [hsub'0]; exact hUV
              · exact lt_trans hUV (hsub'0 ▸ hsub'mono hb')
          | succ a' =>
            induction b using Fin.cases with
            | zero => exact absurd hab (not_lt.mpr (Fin.zero_le _))
            | succ b' =>
              simp only [sub, Fin.cons_succ]
              exact hsub'mono (Fin.succ_lt_succ_iff.mp hab)
        · intro j
          induction j using Fin.cases with
          | zero =>
            have h0 : sub (Fin.castSucc (0 : Fin (q + 1))) = U := rfl
            have h1 : sub (Fin.succ (0 : Fin (q + 1))) = V := by
              change Fin.cons (α := fun _ => Submodule K (Fin D → K)) U sub' (Fin.succ 0) = V
              rw [Fin.cons_succ, hsub'0]
            rw [h0, h1]
            exact ⟨hV_max, hV_dim⟩
          | succ j' =>
            have h0 : sub (Fin.castSucc (Fin.succ j')) = sub' j'.castSucc := by
              rw [Fin.castSucc_succ]
              exact Fin.cons_succ (α := fun _ => Submodule K (Fin D → K)) U sub' j'.castSucc
            have h1 : sub (Fin.succ (Fin.succ j')) = sub' j'.succ :=
              Fin.cons_succ (α := fun _ => Submodule K (Fin D → K)) U sub' j'.succ
            rw [h0, h1]
            exact hsub'opt j'
  have hbot_lt : (⊥ : Submodule K (Fin D → K)) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    have hdim := congrArg (fun W : Submodule K (Fin D → K) => Module.finrank K W) h
    rw [finrank_bot, finrank_top, Module.finrank_pi, Fintype.card_fin] at hdim
    omega
  obtain ⟨p, hp_pos, sub, h0, htop, hmono, hopt⟩ :=
    hbuild D ⊥ (by rw [finrank_bot, Nat.sub_zero]) hbot_lt
  let s_val : Fin p → ℝ := fun j => quotSlope E (sub j.castSucc) (sub j.succ)
  -- Step 1: Adjacent slopes strictly decrease: `s_val j.succ < s_val j.castSucc`!
  have hadj : ∀ (j : ℕ) (hj : j + 1 < p),
      s_val ⟨j + 1, hj⟩ < s_val ⟨j, by omega⟩ := by
    intro j hj
    let j0 : Fin p := ⟨j, by omega⟩
    let j1 : Fin p := ⟨j + 1, hj⟩
    have hlt_01 : sub j0.castSucc < sub j0.succ := hmono Fin.castSucc_lt_succ
    have hlt_12 : sub j1.castSucc < sub j1.succ := hmono Fin.castSucc_lt_succ
    have hmid : sub j0.succ = sub j1.castSucc := congrArg sub (Fin.ext rfl)
    have hlt_02 : sub j0.castSucc < sub j1.succ := lt_trans hlt_01 (hmid ▸ hlt_12)
    have hle := (hopt j0).1 (sub j1.succ) hlt_02
    have hlt_strict : quotSlope E (sub j0.castSucc) (sub j1.succ) < s_val j0 := by
      refine lt_of_le_of_ne hle fun heq => ?_
      have hdim_le := (hopt j0).2 (sub j1.succ) hlt_02 heq
      have hdim_lt : Module.finrank K (sub j0.succ) < Module.finrank K (sub j1.succ) := by
        rw [hmid]; exact Submodule.finrank_lt_finrank_of_lt hlt_12
      omega
    -- Unpack the weighted average of slopes!
    have hd1 : (0 : ℝ) < (Module.finrank K (sub j0.succ) : ℝ) - (Module.finrank K (sub j0.castSucc) : ℝ) := by
      have := Submodule.finrank_lt_finrank_of_lt hlt_01
      have : (Module.finrank K (sub j0.castSucc) : ℝ) < (Module.finrank K (sub j0.succ) : ℝ) := by exact_mod_cast this
      linarith
    have hd2 : (0 : ℝ) < (Module.finrank K (sub j1.succ) : ℝ) - (Module.finrank K (sub j1.castSucc) : ℝ) := by
      have := Submodule.finrank_lt_finrank_of_lt hlt_12
      have : (Module.finrank K (sub j1.castSucc) : ℝ) < (Module.finrank K (sub j1.succ) : ℝ) := by exact_mod_cast this
      linarith
    have hdeg1 : deg E (sub j0.succ) - deg E (sub j0.castSucc) =
        s_val j0 * ((Module.finrank K (sub j0.succ) : ℝ) - (Module.finrank K (sub j0.castSucc) : ℝ)) := by
      dsimp only [s_val, quotSlope]; field_simp [hd1.ne']
    have hdeg_tot : deg E (sub j1.succ) - deg E (sub j0.castSucc) <
        s_val j0 * ((Module.finrank K (sub j1.succ) : ℝ) - (Module.finrank K (sub j0.castSucc) : ℝ)) := by
      have hdtot : (0 : ℝ) < (Module.finrank K (sub j1.succ) : ℝ) - (Module.finrank K (sub j0.castSucc) : ℝ) := by
        rw [← hmid] at hd2; linarith
      exact (div_lt_iff₀ hdtot).mp hlt_strict
    have hdeg2 : deg E (sub j1.succ) - deg E (sub j1.castSucc) <
        s_val j0 * ((Module.finrank K (sub j1.succ) : ℝ) - (Module.finrank K (sub j1.castSucc) : ℝ)) := by
      rw [← hmid]; linarith
    dsimp only [s_val, quotSlope]
    exact (div_lt_iff₀ hd2).mpr hdeg2
  -- Step 2: Strict antitone for arbitrary `j₁ < j₂` by induction on `j₂ - j₁`!
  have hanti : ∀ (j₁ j₂ : Fin p), j₁ < j₂ → s_val j₂ < s_val j₁ := by
    intro j₁ j₂ hlt
    have hk : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d + 1 < p),
        s_val ⟨a + d + 1, ha⟩ < s_val ⟨a, by omega⟩ := by
      intro d
      induction d with
      | zero => intro a ha; exact hadj a ha
      | succ d ih =>
        intro a ha
        exact lt_trans (hadj (a + d + 1) ha) (ih a (by omega))
    have hdiff : j₂.1 = j₁.1 + (j₂.1 - j₁.1 - 1) + 1 := by omega
    have h1 := hk (j₂.1 - j₁.1 - 1) j₁.1 (by omega)
    have hEq2 : (⟨j₁.1 + (j₂.1 - j₁.1 - 1) + 1, by omega⟩ : Fin p) = j₂ := Fin.ext hdiff.symm
    have hEq1 : (⟨j₁.1, by omega⟩ : Fin p) = j₁ := Fin.ext rfl
    rwa [hEq2, hEq1] at h1
  -- Step 3: Layer semistability!
  have hsemi : ∀ (j : Fin p) (W : Submodule K (Fin D → K)),
      sub j.castSucc ≤ W → W ≤ sub j.succ →
      s_val j * ((Module.finrank K (sub j.succ) : ℝ) - (Module.finrank K W : ℝ)) ≤
        deg E (sub j.succ) - deg E W := by
    intro j W hlo hhi
    have hd_tot : (0 : ℝ) < (Module.finrank K (sub j.succ) : ℝ) - (Module.finrank K (sub j.castSucc) : ℝ) := by
      have := Submodule.finrank_lt_finrank_of_lt (hmono (Fin.castSucc_lt_succ (i := j)))
      have : (Module.finrank K (sub j.castSucc) : ℝ) < (Module.finrank K (sub j.succ) : ℝ) := by exact_mod_cast this
      linarith
    have hdeg_tot : deg E (sub j.succ) - deg E (sub j.castSucc) =
        s_val j * ((Module.finrank K (sub j.succ) : ℝ) - (Module.finrank K (sub j.castSucc) : ℝ)) := by
      dsimp only [s_val, quotSlope]; field_simp [hd_tot.ne']
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · linarith
    · have hle := (hopt j).1 W hlt
      have hd_W : (0 : ℝ) < (Module.finrank K W : ℝ) - (Module.finrank K (sub j.castSucc) : ℝ) := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        have : (Module.finrank K (sub j.castSucc) : ℝ) < (Module.finrank K W : ℝ) := by exact_mod_cast this
        linarith
      have hdeg_W : deg E W - deg E (sub j.castSucc) ≤
          s_val j * ((Module.finrank K W : ℝ) - (Module.finrank K (sub j.castSucc) : ℝ)) :=
        (div_le_iff₀ hd_W).mp hle
      linarith
  -- Step 4: `p = 1 ↔ IsSemistable E`!
  have hiff : p = 1 ↔ IsSemistable E := by
    let j0 : Fin p := ⟨0, by omega⟩
    have hsub0 : sub j0.castSucc = ⊥ := h0
    have hq_eq : ∀ W : Submodule K (Fin D → K), quotSlope E ⊥ W = slope E W := fun W => by
      unfold quotSlope slope; rw [deg_bot, finrank_bot]; simp
    constructor
    · intro hp1 W hW
      have hsub1 : sub j0.succ = ⊤ := by
        have : j0.succ = ⟨p, Nat.lt_succ_self p⟩ := Fin.ext (by simp [j0, hp1])
        rw [this, htop]
      have hle := (hopt j0).1 W (hsub0 ▸ bot_lt_iff_ne_bot.mpr hW)
      rwa [hsub0, hsub1, hq_eq, hq_eq] at hle
    · intro hss
      -- Since `E` is semistable, `⊤` achieves the maximal slope from `⊥` AND has largest dimension `D`,
      -- so `sub j0.succ` MUST equal `⊤`, forcing `p = 1`!
      have htop_max : quotSlope E (sub j0.castSucc) ⊤ = quotSlope E (sub j0.castSucc) (sub j0.succ) := by
        apply le_antisymm
        · exact (hopt j0).1 ⊤ (hsub0 ▸ hbot_lt)
        · rw [hsub0, hq_eq, hq_eq]
          exact hss (sub j0.succ) (ne_of_gt (hsub0 ▸ hmono Fin.castSucc_lt_succ))
      have hdim_ge : Module.finrank K (⊤ : Submodule K (Fin D → K)) ≤ Module.finrank K (sub j0.succ) :=
        (hopt j0).2 ⊤ (hsub0 ▸ hbot_lt) htop_max
      rw [finrank_top] at hdim_ge
      have hsub1_top : sub j0.succ = ⊤ :=
        Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) hdim_ge)
      by_contra hne1
      have h1_lt : (⟨1, by omega⟩ : Fin (p + 1)) < ⟨p, Nat.lt_succ_self p⟩ := by
        change 1 < p; omega
      have hlt_top : sub ⟨1, by omega⟩ < sub ⟨p, Nat.lt_succ_self p⟩ := hmono h1_lt
      have h1eq : j0.succ = ⟨1, by omega⟩ := Fin.ext rfl
      rw [← h1eq, hsub1_top, htop] at hlt_top
      exact lt_irrefl ⊤ hlt_top
  exact ⟨⟨p, sub, h0, htop, hmono, s_val, fun _ => rfl, hanti, hsemi, hiff⟩⟩

/-- Every HN filtration has `1 ≤ hn.p`. -/
lemma HNFiltration.p_pos {E : AdelicMetric K D} (hD : 1 ≤ D) (hn : HNFiltration E) :
    1 ≤ hn.p := by
  by_contra h0
  have hp0 : hn.p = 0 := by omega
  have h0_eq : (0 : Fin (hn.p + 1)) = ⟨hn.p, Nat.lt_succ_self hn.p⟩ := Fin.ext (by simp [hp0])
  have hbt : (⊥ : Submodule K (Fin D → K)) = ⊤ := by
    rw [← hn.bot_eq, h0_eq, hn.top_eq]
  have hdim := congrArg (fun W : Submodule K (Fin D → K) => Module.finrank K W) hbt
  rw [finrank_bot, finrank_top, Module.finrank_pi, Fintype.card_fin] at hdim
  omega

/-- If `E` is unstable (`¬ IsSemistable E`), then `dualMetric E` is also unstable! -/
lemma not_isSemistable_dualMetric_of_not_isSemistable (hD : 1 ≤ D) {E : AdelicMetric K D}
    (hunst : ¬ IsSemistable E) : ¬ IsSemistable (dualMetric E) := by
  unfold IsSemistable at hunst ⊢
  push Not at hunst ⊢
  obtain ⟨W, hW_ne, hW_gt⟩ := hunst
  have hW_ne_top : W ≠ ⊤ := fun htop => by rw [htop] at hW_gt; exact lt_irrefl _ hW_gt
  refine ⟨dotPerp W, ?_, ?_⟩
  · -- `dotPerp W ≠ ⊥` because `finrank (dotPerp W) = D - finrank W > 0`!
    intro hbot
    have hsum := finrank_add_finrank_dotPerp W
    rw [hbot, finrank_bot, add_zero] at hsum
    have hW_top : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, Fintype.card_fin]; exact hsum)
    exact hW_ne_top hW_top
  · -- `slope (dualMetric E) (dotPerp W) > slope (dualMetric E) ⊤`!
    unfold slope at hW_gt ⊢
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at hW_gt
    rw [deg_dual_dotPerp, deg_dualMetric_top, finrank_top, Module.finrank_pi, Fintype.card_fin]
    have hsum := finrank_add_finrank_dotPerp W
    have hW_pos : (0 : ℝ) < (Module.finrank K W : ℝ) := by
      have : 0 < Module.finrank K W := by
        by_contra h0; push Not at h0
        exact hW_ne (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0))
      exact_mod_cast this
    have hP_pos : (0 : ℝ) < (Module.finrank K (dotPerp W) : ℝ) := by
      have hlt : Module.finrank K W < D := by
        have := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW_ne_top)
        rwa [finrank_top, Module.finrank_pi, Fintype.card_fin] at this
      have : 0 < Module.finrank K (dotPerp W) := by omega
      exact_mod_cast this
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_R : (Module.finrank K W : ℝ) + (Module.finrank K (dotPerp W) : ℝ) = (D : ℝ) := by
      exact_mod_cast hsum
    rw [div_lt_div_iff₀ hD_pos hW_pos] at hW_gt
    rw [div_lt_div_iff₀ hD_pos hP_pos]
    have hP_eq : (Module.finrank K (dotPerp W) : ℝ) = (D : ℝ) - (Module.finrank K W : ℝ) := by
      linarith
    rw [hP_eq]
    linarith

end HNFiltration

end SharpOperatorGap
