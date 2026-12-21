import Mathlib.Tactic
import SharpOperatorGap.ExactFamilies
import SharpOperatorGap.TheoremD
import SharpOperatorGap.Dim3AndTwoFiltration

/-!
# Exact Dimension-3 Strictly-Full Adelic Operator-Capacity Minimum

This file formalizes the exact strictly-full minimum in dimension `D = 3` over EVERY number field `K`:

> **Theorem (`dim3_strictlyFull_DB_ge_g3`)**: For every number field `K` and every strictly full
> matrix tuple `M : ι → Matrix (Fin 3) (Fin 3) K`,
> $$DB(M) \ge g(3) = \frac{1}{2}\log\frac{27}{4} = \log 4 - \frac{3}{2}\log\frac{4}{3},$$
> with equality attained by `simplexWitness 3` (proved in `ExactFamilies.lean`).

## Structure
1. **Section 1**: General reduction to nonzero slices, the universal `qFin^6` determinant-pencil
   coefficient bound, and the universal product-formula lower-bound engine
   `DB_ge_half_log_of_pow6_bounds`.
2. **Section 2**: Rank pattern `(2, 2, 1)` (`dim3_pattern_221_DB_ge`, proving `e^{2DB(M)} ≥ 3√6 > 27/4`).
3. **Section 3**: Rank pattern `(2, 1, 1, 1)` (`dim3_pattern_2111_DB_ge`, proving `e^{2DB(M)} > 7 > 27/4`,
   covering both Case I with ≥ 2 nonzero principal minors and Case II with 1 nonzero principal minor,
   including the boundary `x = 0` subcase).
4. **Section 4**: Rank pattern `(1, 1, 1, 1, 1)` (`dim3_pattern_11111_DB_ge`, proving
   `e^{2DB(M)} ≥ 3√6 > 27/4` via rank-1 entropy–Cauchy–Binet + Gale duality).
5. **Section 5**: Master assembly (`dim3_strictlyFull_DB_ge_g3`) combining `R = 4`
   (`strictlyFull_rankSum_D_add_one_DB_ge`), `R ≥ 6` (`dim3_rankSum_ge6_DB_ge`), and the three
   rank-5 patterns `(2, 2, 1)`, `(2, 1, 1, 1)`, `(1, 1, 1, 1, 1)`.
-/

namespace SharpOperatorGap

open Matrix Submodule Finset NumberField
open scoped ComplexConjugate ComplexOrder

/-! ### Section 1: Nonzero-Slice Restriction, Determinant-Pencil `qFin` Bound, and Product Formula -/

section Dim3ExactHelpers

private lemma rpow_pow_nat {a r : ℝ} {n : ℕ} (ha : 0 ≤ a) :
    (a ^ r) ^ n = a ^ (r * (n : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]

private lemma sq_rpow_eq {a r : ℝ} (ha : 0 ≤ a) :
    (a ^ 2) ^ r = a ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

variable {K : Type} [Field K] [NumberField K]

/-- Reindexing or restricting a tuple `M : ι → Mat_D(K)` to its nonzero slices `S := {i | M i ≠ 0}`
preserves `imageSpan`. -/
lemma imageSpan_restrict_nonzero {F : Type*} [Field F] {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Matrix (Fin D) (Fin D) F) (U : Submodule F (Fin D → F)) :
    imageSpan (fun i : {i : ι // M i ≠ 0} => M i.1) U = imageSpan M U := by
  classical
  unfold imageSpan
  apply le_antisymm
  · exact iSup_le fun i => le_iSup (fun j => U.map (Matrix.toLin' (M j))) i.1
  · refine iSup_le fun j => ?_
    by_cases hj : M j = 0
    · rw [hj, map_zero, Submodule.map_zero]; exact bot_le
    · exact le_iSup (fun i : {i : ι // M i ≠ 0} => U.map (Matrix.toLin' (M i.1))) ⟨j, hj⟩

/-- Restricting to nonzero slices preserves `IsFull`. -/
lemma isFull_restrict_nonzero {F : Type*} [Field F] {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Matrix (Fin D) (Fin D) F} (hfull : IsFull M) :
    IsFull (fun i : {i : ι // M i ≠ 0} => M i.1) := fun U => by
  rw [imageSpan_restrict_nonzero]; exact hfull U

/-- Restricting to nonzero slices preserves `IsStrictlyFull`. -/
lemma isStrictlyFull_restrict_nonzero {F : Type*} [Field F] {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Matrix (Fin D) (Fin D) F} (hstrict : IsStrictlyFull M) :
    IsStrictlyFull (fun i : {i : ι // M i ≠ 0} => M i.1) :=
  ⟨isFull_restrict_nonzero hstrict.1, fun U hbot htop => by
    rw [imageSpan_restrict_nonzero]; exact hstrict.2 U hbot htop⟩

/-- Restricting to nonzero slices preserves `DB`. -/
lemma DB_restrict_nonzero {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Matrix (Fin D) (Fin D) K) [DecidablePred (fun i : ι => M i ≠ 0)] :
    DB (fun i : {i : ι // M i ≠ 0} => M i.1) = DB M := by
  let M' : {i : ι // M i ≠ 0} → Matrix (Fin D) (Fin D) K := fun i => M i.1
  have harch : ∀ v : InfinitePlace K, qArch v M' = qArch v M := fun v => by
    unfold qArch
    have hobj : ∀ H G : Matrix (Fin D) (Fin D) ℂ, archObj v M' H G = archObj v M H G := fun H G => by
      unfold archObj
      congr 2; congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι => M i ≠ 0)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : ι => ¬ M i ≠ 0),
          frobNormSq (H * (M i).map v.embedding * G) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have h0 : M i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
          have hm0 : (M i).map v.embedding = 0 := by rw [h0]; ext p q; simp
          rw [hm0, Matrix.mul_zero, Matrix.zero_mul]; simp [frobNormSq]
      rw [hzero, add_zero]
      exact (Finset.sum_subtype (Finset.univ.filter fun i : ι => M i ≠ 0) (by simp)
        (fun i => frobNormSq (H * (M i).map v.embedding * G))).symm
    congr 1; ext x; simp only [Set.mem_setOf_eq]
    exact ⟨fun ⟨H, G, hH, hG, h⟩ => ⟨H, G, hH, hG, h.trans (hobj H G)⟩,
           fun ⟨H, G, hH, hG, h⟩ => ⟨H, G, hH, hG, h.trans (hobj H G).symm⟩⟩
  have hfin : ∀ w : FinitePlace K, qFin w M' = qFin w M := fun w => by
    unfold qFin
    have hobj : ∀ (e : NonArchExt K w) (H G : Matrix (Fin D) (Fin D) e.L),
        finObj w M' e H G = finObj w M e H G := fun e H G => by
      unfold finObj
      congr 1
      apply le_antisymm
      · rw [tupleMaxEntry_le_iff _ _ (tupleMaxEntry_nonneg _ _)]
        intro i p q
        exact entry_le_tupleMaxEntry e.absVal (fun k => H * (M k).map e.emb * G) i.1 p q
      · rw [tupleMaxEntry_le_iff _ _ (tupleMaxEntry_nonneg _ _)]
        intro j p q
        by_cases hj : M j = 0
        · have hm0 : (M j).map e.emb = 0 := by rw [hj]; ext a b; simp
          rw [hm0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, map_zero]
          exact tupleMaxEntry_nonneg _ _
        · exact entry_le_tupleMaxEntry e.absVal (fun k : {i : ι // M i ≠ 0} => H * (M' k).map e.emb * G) ⟨j, hj⟩ p q
    congr 1; ext x; simp only [Set.mem_setOf_eq]
    exact ⟨fun ⟨e, H, G, hH, hG, h⟩ => ⟨e, H, G, hH, hG, h.trans (hobj e H G)⟩,
           fun ⟨e, H, G, hH, hG, h⟩ => ⟨e, H, G, hH, hG, h.trans (hobj e H G).symm⟩⟩
  change DB M' = DB M
  unfold DB
  simp_rw [harch, hfin]

/-- Reindexing a tuple along an equivalence `e : ι' ≃ ι` preserves `IsStrictlyFull` and `DB`. -/
lemma isStrictlyFull_comp_equiv {F : Type*} [Field F] {D : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {M : ι → Matrix (Fin D) (Fin D) F} (hstrict : IsStrictlyFull M) (e : ι' ≃ ι) :
    IsStrictlyFull (M ∘ e) := by
  have himg : ∀ U, imageSpan (M ∘ e) U = imageSpan M U := fun U => by
    unfold imageSpan; exact Equiv.iSup_comp (g := fun i => U.map (Matrix.toLin' (M i))) e
  exact ⟨fun U => by rw [himg]; exact hstrict.1 U, fun U h1 h2 => by rw [himg]; exact hstrict.2 U h1 h2⟩

lemma DB_comp_equiv {D : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (M : ι → Matrix (Fin D) (Fin D) K) (e : ι' ≃ ι) :
    DB (M ∘ e) = DB M := by
  have harch : ∀ v : InfinitePlace K, qArch v (M ∘ e) = qArch v M := fun v => by
    unfold qArch
    have hobj : ∀ H G, archObj v (M ∘ e) H G = archObj v M H G := fun H G => by
      unfold archObj; congr 2; congr 1
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    congr 1; ext x; simp only [Set.mem_setOf_eq]
    exact ⟨fun ⟨H, G, hH, hG, h⟩ => ⟨H, G, hH, hG, h.trans (hobj H G)⟩,
           fun ⟨H, G, hH, hG, h⟩ => ⟨H, G, hH, hG, h.trans (hobj H G).symm⟩⟩
  have hfin : ∀ w : FinitePlace K, qFin w (M ∘ e) = qFin w M := fun w => by
    unfold qFin
    have hobj : ∀ (eK : NonArchExt K w) H G, finObj w (M ∘ e) eK H G = finObj w M eK H G := fun eK H G => by
      unfold finObj; congr 1
      apply le_antisymm
      · rw [tupleMaxEntry_le_iff _ _ (tupleMaxEntry_nonneg _ _)]
        intro i p q; exact entry_le_tupleMaxEntry _ _ (e i) p q
      · rw [tupleMaxEntry_le_iff _ _ (tupleMaxEntry_nonneg _ _)]
        intro j p q
        have h := entry_le_tupleMaxEntry eK.absVal (fun i => H * (M (e i)).map eK.emb * G) (e.symm j) p q
        simpa using h
    congr 1; ext x; simp only [Set.mem_setOf_eq]
    exact ⟨fun ⟨eK, H, G, hH, hG, h⟩ => ⟨eK, H, G, hH, hG, h.trans (hobj eK H G)⟩,
           fun ⟨eK, H, G, hH, hG, h⟩ => ⟨eK, H, G, hH, hG, h.trans (hobj eK H G).symm⟩⟩
  unfold DB; simp_rw [harch, hfin]

/-- Exact closed form `gMin 3 = (1 / 2) * log (27 / 4)`. -/
lemma gMin_three_eq : gMin 3 = (1 / 2 : ℝ) * Real.log (27 / 4) := by
  unfold gMin; push_cast
  have h43 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
  rw [h43, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  have h27 : Real.log 27 = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = 3 ^ 3 from by norm_num, Real.log_pow]; push_cast; rfl
  rw [h27]; ring

/-- `27 / 4 < 7 < 3 * √6`. -/
lemma twentyseven_div_four_lt_seven : (27 / 4 : ℝ) < 7 := by norm_num

lemma seven_lt_three_sqrt_six : (7 : ℝ) < 3 * Real.sqrt 6 := by
  have hsq : (7 : ℝ) ^ 2 < (3 * Real.sqrt 6) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 6]

lemma gMin_three_le_of_seven {x : ℝ} (hx : (1 / 2 : ℝ) * Real.log 7 ≤ x) : gMin 3 ≤ x := by
  rw [gMin_three_eq]
  exact le_trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by norm_num) twentyseven_div_four_lt_seven.le) (by norm_num)) hx

lemma gMin_three_le_of_three_sqrt_six {x : ℝ} (hx : (1 / 2 : ℝ) * Real.log (3 * Real.sqrt 6) ≤ x) :
    gMin 3 ≤ x :=
  gMin_three_le_of_seven <| le_trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) seven_lt_three_sqrt_six.le) (by norm_num)) hx

/-- **Universal `D = 3` product-formula lower-bound engine**:
if `M : ι → Mat_3(K)` is full, `0 < C`, `cs : Fin k → K` are all nonzero, and `w : Fin k → ℝ`
satisfy `C * ∏ t, (v (cs t)) ^ (w t) ≤ qArch v M ^ 6` at every infinite place `v` and
`∏ t, (w0 (cs t)) ^ (w t) ≤ qFin w0 M ^ 6` at every finite place `w0`, then
`(1 / 2) * Real.log C ≤ DB M`. -/
theorem DB_ge_half_log_of_pow6_bounds {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin 3) (Fin 3) K} (hfull : IsFull M)
    {C : ℝ} (hC : 0 < C) {k : ℕ} (cs : Fin k → K) (hcs : ∀ t, cs t ≠ 0) (w : Fin k → ℝ)
    (harch : ∀ v : InfinitePlace K, C * ∏ t : Fin k, (v (cs t)) ^ (w t) ≤ (qArch v M) ^ 6)
    (hfin : ∀ w0 : FinitePlace K, ∏ t : Fin k, (w0 (cs t)) ^ (w t) ≤ (qFin w0 M) ^ 6) :
    (1 / 2 : ℝ) * Real.log C ≤ DB M := by
  have hD3 : (1 : ℕ) ≤ 3 := by omega
  have hlog_arch : ∀ v : InfinitePlace K,
      Real.log C + ∑ t : Fin k, w t * Real.log (v (cs t)) ≤ 6 * Real.log (qArch v M) := fun v => by
    have hprod_pos : 0 < ∏ t : Fin k, (v (cs t)) ^ (w t) :=
      Finset.prod_pos fun t _ => Real.rpow_pos_of_pos (infPlace_pos_of_ne_zero v (hcs t)) _
    have hq_pos : 0 < qArch v M := qArch_pos hD3 hfull v
    have h1 := Real.log_le_log (mul_pos hC hprod_pos) (harch v)
    rw [Real.log_mul hC.ne' hprod_pos.ne', Real.log_pow,
      Real.log_prod (fun t _ => (Real.rpow_pos_of_pos (infPlace_pos_of_ne_zero v (hcs t)) _).ne')] at h1
    have hsum : ∑ t : Fin k, Real.log ((v (cs t)) ^ (w t)) = ∑ t : Fin k, w t * Real.log (v (cs t)) :=
      Finset.sum_congr rfl fun t _ => Real.log_rpow (infPlace_pos_of_ne_zero v (hcs t)) _
    rw [hsum] at h1; simpa using h1
  have hlog_fin : ∀ w0 : FinitePlace K,
      ∑ t : Fin k, w t * Real.log (w0 (cs t)) ≤ 6 * Real.log (qFin w0 M) := fun w0 => by
    have hprod_pos : 0 < ∏ t : Fin k, (w0 (cs t)) ^ (w t) :=
      Finset.prod_pos fun t _ => Real.rpow_pos_of_pos (FinitePlace.pos_iff.mpr (hcs t)) _
    have hq_pos : 0 < qFin w0 M := qFin_pos hD3 hfull w0
    have h1 := Real.log_le_log hprod_pos (hfin w0)
    rw [Real.log_pow,
      Real.log_prod (fun t _ => (Real.rpow_pos_of_pos (FinitePlace.pos_iff.mpr (hcs t)) _).ne')] at h1
    have hsum : ∑ t : Fin k, Real.log ((w0 (cs t)) ^ (w t)) = ∑ t : Fin k, w t * Real.log (w0 (cs t)) :=
      Finset.sum_congr rfl fun t _ => Real.log_rpow (FinitePlace.pos_iff.mpr (hcs t)) _
    rw [hsum] at h1; simpa using h1
  -- Summability & finsum = tsum for each `t : Fin k`:
  have hsupp_fin : ∀ t : Fin k, (Function.support fun w0 : FinitePlace K => finWeight K * Real.log (w0 (cs t))).Finite := fun t => by
    refine (FinitePlace.hasFiniteMulSupport (hcs t)).subset fun w0 hw0 => ?_
    rw [Function.mem_support] at hw0
    rw [Function.mem_mulSupport]
    intro h1; exact hw0 (by rw [h1, Real.log_one, mul_zero])
  have hsumm_base : ∀ t : Fin k, Summable (fun w0 : FinitePlace K => finWeight K * Real.log (w0 (cs t))) := fun t =>
    summable_of_ne_finset_zero (s := (hsupp_fin t).toFinset) fun w0 hw0 => by
      by_contra hne; exact hw0 ((hsupp_fin t).mem_toFinset.mpr hne)
  have hsumm_t : ∀ t : Fin k, Summable (fun w0 : FinitePlace K => w t * (finWeight K * Real.log (w0 (cs t)))) := fun t =>
    (hsumm_base t).mul_left (w t)
  have hsumm_lhs : Summable (fun w0 : FinitePlace K => ∑ t : Fin k, w t * (finWeight K * Real.log (w0 (cs t)))) :=
    summable_sum fun t _ => hsumm_t t
  have hsumm_rhs : Summable (fun w0 : FinitePlace K => 6 * (finWeight K * Real.log (qFin w0 M))) :=
    (summable_finWeight_log_qFin hD3 hfull).mul_left 6
  have htsum_le : ∑' w0 : FinitePlace K, (∑ t : Fin k, w t * (finWeight K * Real.log (w0 (cs t)))) ≤
      ∑' w0 : FinitePlace K, 6 * (finWeight K * Real.log (qFin w0 M)) :=
    hsumm_lhs.tsum_le_tsum (fun w0 => by
      have h1 := mul_le_mul_of_nonneg_left (hlog_fin w0) (finWeight_nonneg K)
      rw [Finset.mul_sum] at h1
      calc ∑ t : Fin k, w t * (finWeight K * Real.log (w0 (cs t)))
          = ∑ t : Fin k, finWeight K * (w t * Real.log (w0 (cs t))) :=
            Finset.sum_congr rfl fun t _ => by ring
        _ ≤ finWeight K * (6 * Real.log (qFin w0 M)) := h1
        _ = 6 * (finWeight K * Real.log (qFin w0 M)) := by ring) hsumm_rhs
  have htsum_eq : ∑' w0 : FinitePlace K, (∑ t : Fin k, w t * (finWeight K * Real.log (w0 (cs t)))) =
      ∑ t : Fin k, w t * ∑ᶠ w0 : FinitePlace K, finWeight K * Real.log (w0 (cs t)) := by
    rw [Summable.tsum_finsetSum (fun t _ => hsumm_t t)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [tsum_mul_left]
    congr 1
    rw [tsum_eq_sum (s := (hsupp_fin t).toFinset) (fun w0 hw0 => by
          by_contra hne; exact hw0 ((hsupp_fin t).mem_toFinset.mpr hne)),
        finsum_eq_sum_of_support_subset _ (fun w0 hw0 => (hsupp_fin t).mem_toFinset.mpr hw0)]
  have harch_sum : Real.log C + ∑ t : Fin k, w t * ∑ v : InfinitePlace K, infWeight v * Real.log (v (cs t)) ≤
      6 * ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M) := by
    calc Real.log C + ∑ t : Fin k, w t * ∑ v : InfinitePlace K, infWeight v * Real.log (v (cs t))
        = (∑ v : InfinitePlace K, infWeight v) * Real.log C +
          ∑ v : InfinitePlace K, ∑ t : Fin k, infWeight v * (w t * Real.log (v (cs t))) := by
            rw [sum_infWeight_eq_one, one_mul, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ v : InfinitePlace K, infWeight v * (Real.log C + ∑ t : Fin k, w t * Real.log (v (cs t))) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => by rw [mul_add, Finset.mul_sum]
      _ ≤ ∑ v : InfinitePlace K, infWeight v * (6 * Real.log (qArch v M)) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hlog_arch v) (infWeight_nonneg v)
      _ = 6 * ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
  have hpf_sum : ∑ t : Fin k, w t *
      ((∑ v : InfinitePlace K, infWeight v * Real.log (v (cs t))) +
        ∑ᶠ w0 : FinitePlace K, finWeight K * Real.log (w0 (cs t))) = 0 :=
    Finset.sum_eq_zero fun t _ => by rw [log_product_formula (hcs t), mul_zero]
  rw [htsum_eq, tsum_mul_left] at htsum_le
  have h2DB : Real.log C ≤ 2 * DB M := by
    unfold DB
    have hsplit : ∑ t : Fin k, w t *
        ((∑ v : InfinitePlace K, infWeight v * Real.log (v (cs t))) +
          ∑ᶠ w0 : FinitePlace K, finWeight K * Real.log (w0 (cs t))) =
        (∑ t : Fin k, w t * ∑ v : InfinitePlace K, infWeight v * Real.log (v (cs t))) +
        (∑ t : Fin k, w t * ∑ᶠ w0 : FinitePlace K, finWeight K * Real.log (w0 (cs t))) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => mul_add _ _ _
    rw [hsplit] at hpf_sum
    push_cast
    linarith
  linarith

/-- Determinant pencil over a commutative ring `R` for `M : Fin m → Mat_3(R)`. -/
noncomputable def detPencil3 {R : Type*} [CommRing R] {m : ℕ}
    (M : Fin m → Matrix (Fin 3) (Fin 3) R) : MvPolynomial (Fin m) R :=
  (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) R) • (M i).map MvPolynomial.C).det

/-- **Universal finite-place `qFin^6` bound for every coefficient of `detPencil3 M`**:
for every `M : Fin m → Mat_3(K)`, every finite place `w0`, and every monomial `α` of total degree `3`
(`∑ i, α i = 3`), `(w0 ((detPencil3 M).coeff α)) ^ 2 ≤ (qFin w0 M) ^ 6`. -/
lemma qFin_pow_six_ge_sq_coeff_detPencil3 {m : ℕ} (M : Fin m → Matrix (Fin 3) (Fin 3) K)
    (w0 : FinitePlace K) (α : Fin m →₀ ℕ) (hdeg : ∑ i : Fin m, α i = 3) :
    (w0 ((detPencil3 M).coeff α)) ^ 2 ≤ (qFin w0 M) ^ 6 := by
  have h13 : (w0 ((detPencil3 M).coeff α)) ^ ((1 : ℝ) / 3) ≤ qFin w0 M := by
    refine (le_qFin_iff w0 M _).mpr fun e H G hH hG => ?_
    unfold finObj
    let r : ℝ := tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G)
    have hr_nn : 0 ≤ r := tupleMaxEntry_nonneg _ _
    let B : Fin m → Matrix (Fin 3) (Fin 3) e.L := fun i => H * (M i).map e.emb * G
    have hdet_eq : detPencil3 B = MvPolynomial.C (H.det * G.det) * (detPencil3 M).map e.emb := by
      unfold detPencil3
      have hmap : (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) K) • (M i).map (MvPolynomial.C : K →+* MvPolynomial (Fin m) K)).det.map e.emb =
          (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) e.L) • ((M i).map e.emb).map (MvPolynomial.C : e.L →+* MvPolynomial (Fin m) e.L)).det := by
        have h1 := RingHom.map_det (MvPolynomial.map e.emb)
          (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) K) • (M i).map (MvPolynomial.C : K →+* MvPolynomial (Fin m) K))
        rw [h1]; congr 1; ext p q
        simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, map_sum,
          map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
      rw [hmap]
      have hmat : (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) e.L) • (B i).map (MvPolynomial.C : e.L →+* MvPolynomial (Fin m) e.L)) =
          H.map (MvPolynomial.C : e.L →+* MvPolynomial (Fin m) e.L) *
            (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) e.L) • ((M i).map e.emb).map (MvPolynomial.C : e.L →+* MvPolynomial (Fin m) e.L)) *
            G.map (MvPolynomial.C : e.L →+* MvPolynomial (Fin m) e.L) := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1; simp only [B, Matrix.map_mul]
      rw [hmat, Matrix.det_mul, Matrix.det_mul]
      have hH_det : (H.map (MvPolynomial.C : e.L →+* MvPolynomial (Fin m) e.L)).det =
          (MvPolynomial.C : e.L →+* MvPolynomial (Fin m) e.L) H.det := by
        simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (MvPolynomial.C : e.L →+* MvPolynomial (Fin m) e.L) H).symm
      have hG_det : (G.map (MvPolynomial.C : e.L →+* MvPolynomial (Fin m) e.L)).det =
          (MvPolynomial.C : e.L →+* MvPolynomial (Fin m) e.L) G.det := by
        simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (MvPolynomial.C : e.L →+* MvPolynomial (Fin m) e.L) G).symm
      rw [hH_det, hG_det, map_mul]; ring
    have hcoeff_B : (detPencil3 B).coeff α = (H.det * G.det) * e.emb ((detPencil3 M).coeff α) := by
      rw [hdet_eq, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
    have hbd := absVal_coeff_detPencil_le e.nonarch B (fun _ => r) (fun _ => hr_nn)
      (fun i p q => entry_le_tupleMaxEntry e.absVal B i p q) α
    change e.absVal ((detPencil3 B).coeff α) ≤ _ at hbd
    rw [hcoeff_B, map_mul, e.extends_v, Finset.prod_pow_eq_pow_sum, hdeg] at hbd
    have hdet_pos : 0 < e.absVal (H.det * G.det) :=
      e.absVal.pos (mul_ne_zero hH.ne_zero hG.ne_zero)
    have hle_div : w0 ((detPencil3 M).coeff α) ≤ r ^ 3 / e.absVal (H.det * G.det) :=
      (le_div_iff₀' hdet_pos).mpr hbd
    have hpow := Real.rpow_le_rpow (w0.val.nonneg _) hle_div (by norm_num : (0 : ℝ) ≤ 1 / 3)
    refine hpow.trans_eq ?_
    rw [div_eq_mul_inv, Real.mul_rpow (pow_nonneg hr_nn 3) (inv_nonneg.mpr hdet_pos.le),
      ← Real.rpow_natCast r 3, ← Real.rpow_mul hr_nn, Real.inv_rpow hdet_pos.le,
      ← Real.rpow_neg hdet_pos.le]
    dsimp only [r]; rw [map_mul]; norm_num
  have hpow6 := pow_le_pow_left₀ (Real.rpow_nonneg (w0.val.nonneg _) _) h13 6
  refine le_trans ?_ hpow6
  rw [rpow_pow_nat (w0.val.nonneg _)]; norm_num; exact le_rfl

/-- **3-term weighted AM–GM in `ℝ`**: for `x, y, z ≥ 0` and weights `a, b, c ≥ 0` with `a + b + c = 1`,
`x ^ a * y ^ b * z ^ c ≤ a * x + b * y + c * z`. -/
lemma weighted_amgm3 {x y z a b c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    x ^ a * y ^ b * z ^ c ≤ a * x + b * y + c * z := by
  have h := Real.geom_mean_le_arith_mean3_weighted ha hb hc hx hy hz hsum
  linarith

/-- **5-term weighted AM–GM in `ℝ`** for `w : Fin 5 → ℝ` summing to `3`:
if `∀ i, 0 < w i`, `∀ i, 0 ≤ x i`, and `∑ i, w i = 3`, then
`(∏ i, (x i) ^ (w i)) / (∏ i, (w i) ^ (w i)) ≤ ((∑ i, x i) / 3) ^ 3`. -/
lemma weighted_amgm5_sum3 {x w : Fin 5 → ℝ} (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 5, w i = 3) :
    (∏ i : Fin 5, (x i) ^ (w i)) / (∏ i : Fin 5, (w i) ^ (w i)) ≤ ((∑ i : Fin 5, x i) / 3) ^ 3 := by
  have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun i => w i / 3) (fun i => x i / w i)
    (fun i _ => div_nonneg (hw i).le (by norm_num))
    (by rw [← Finset.sum_div, hsum]; norm_num)
    (fun i _ => div_nonneg (hx i) (hw i).le)
  have havg : ∑ i : Fin 5, (w i / 3) * (x i / w i) = (∑ i : Fin 5, x i) / 3 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [(hw i).ne']
  rw [havg] at h1
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (div_nonneg (hx i) (hw i).le) _) h1 3
  refine le_trans ?_ hpow
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
  rw [rpow_pow_nat (div_nonneg (hx i) (hw i).le), Real.div_rpow (hx i) (hw i).le]
  have hw3 : w i / 3 * ((3 : ℕ) : ℝ) = w i := by push_cast; ring
  rw [hw3]

/-- **Key 2D angle polynomial inequality** (used in Pattern `(2, 2, 1)` and Pattern `(2, 1, 1, 1)`):
for nonnegative reals `a, b, c, s ≥ 0` with `a^2 + b^2 = 1` and `c^2 + s^2 = 1`,
`a^2 * (c * a + s * b) * s ≤ 16 / 27`. -/
lemma angle_poly_bound_16_div_27 {a b c s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hab : a ^ 2 + b ^ 2 = 1) (hcs : c ^ 2 + s ^ 2 = 1) :
    a ^ 2 * (c * a + s * b) * s ≤ 16 / 27 := by
  have h1b_pos : 0 < 1 + b := by linarith
  have hstep1 : 2 * s * (c * a + s * b) ≤ 1 + b := by
    have hid : (1 + b) * (1 + b - 2 * s * (c * a + s * b)) =
        (c * (1 + b) - a * s) ^ 2 + s ^ 2 * (1 - a ^ 2 - b ^ 2) + (1 + b) ^ 2 * (1 - c ^ 2 - s ^ 2) := by
      ring
    rw [show 1 - a ^ 2 - b ^ 2 = 0 by linarith, show 1 - c ^ 2 - s ^ 2 = 0 by linarith] at hid
    nlinarith [sq_nonneg (c * (1 + b) - a * s)]
  have hstep2 : (1 - b ^ 2) * (1 + b) ≤ 32 / 27 := by
    have hid : (32 / 27 : ℝ) - (1 - b ^ 2) * (1 + b) = (3 * b - 1) ^ 2 * (3 * b + 5) / 27 := by ring
    have hnn : 0 ≤ (3 * b - 1) ^ 2 * (3 * b + 5) / 27 := by positivity
    linarith
  have ha2 : a ^ 2 = 1 - b ^ 2 := by linarith
  nlinarith [sq_nonneg a]

/-- **3-vector unit projection volume inequality** (Case I of `(2, 1, 1, 1)`):
for unit vectors `u₁, u₂, u₃ ∈ ℂ^3` and a unit vector `n ∈ ℂ^3`, letting
`δ = ‖det ![u₁, u₂, u₃]‖`, `p₂ = ‖∑ k, conj (n k) * u₂ k‖`, `p₃ = ‖∑ k, conj (n k) * u₃ k‖`,
we have `δ ^ 2 * p₂ * p₃ ≤ 16 / 27`. -/
lemma unit_vec3_det_sq_proj_bound (u1 u2 u3 n : Fin 3 → ℂ)
    (hu1 : ∑ k : Fin 3, ‖u1 k‖ ^ 2 = 1) (hu2 : ∑ k : Fin 3, ‖u2 k‖ ^ 2 = 1)
    (hu3 : ∑ k : Fin 3, ‖u3 k‖ ^ 2 = 1) (hn : ∑ k : Fin 3, ‖n k‖ ^ 2 = 1) :
    ‖(Matrix.of ![u1, u2, u3]).det‖ ^ 2 *
      ‖∑ k : Fin 3, conj (n k) * u2 k‖ * ‖∑ k : Fin 3, conj (n k) * u3 k‖ ≤ 16 / 27 := by
  let ip : (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ := fun x y => ∑ k : Fin 3, conj (x k) * y k
  let ρ : ℝ := ‖ip u2 u3‖
  have hρ_nn : 0 ≤ ρ := norm_nonneg _
  have hρ_le1 : ρ ≤ 1 := by
    have hcs : ‖ip u2 u3‖ ^ 2 ≤ (∑ k : Fin 3, ‖u2 k‖ ^ 2) * (∑ k : Fin 3, ‖u3 k‖ ^ 2) := by
      have h1 : ‖ip u2 u3‖ ≤ ∑ k : Fin 3, ‖u2 k‖ * ‖u3 k‖ := by
        calc ‖∑ k : Fin 3, conj (u2 k) * u3 k‖
            ≤ ∑ k : Fin 3, ‖conj (u2 k) * u3 k‖ := norm_sum_le _ _
          _ = ∑ k : Fin 3, ‖u2 k‖ * ‖u3 k‖ :=
              Finset.sum_congr rfl fun k _ => by rw [norm_mul, Complex.norm_conj]
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖u2 k‖) (fun k => ‖u3 k‖))
    rw [hu2, hu3, mul_one] at hcs
    nlinarith [norm_nonneg (ip u2 u3)]
  -- Step 1: `‖det ![u1, u2, u3]‖^2 ≤ 1 - ρ^2` (via Gram determinant `det(U * Uᴴ) ≤ (U*Uᴴ)_{00} * det((U*Uᴴ)_{1,2})`)!
  have hdet_le : ‖(Matrix.of ![u1, u2, u3]).det‖ ^ 2 ≤ 1 - ρ ^ 2 := by
    let U : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![u1, u2, u3]
    let G : Matrix (Fin 3) (Fin 3) ℂ := U * Uᴴ
    have hG_eq : ∀ i j : Fin 3, G i j = ip (![u1, u2, u3] j) (![u1, u2, u3] i) := fun i j => by
      dsimp only [G, U, ip]; rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => by
        simp [Matrix.conjTranspose_apply, mul_comm]
    have hG_herm : G.IsHermitian := by
      dsimp only [G]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hG_psd : G.PosSemidef := by
      simpa [G] using Matrix.posSemidef_self_mul_conjTranspose U
    -- Principal `2 × 2` minor `det G_{1,2} = 1 - ρ^2` and `G_{00} = 1`; by Schur/Cholesky or
    -- `det G = G_{00} * det(G_{1,2}) - (Hermitian quadratic form ≥ 0)`:
    have hdiag0 : G 0 0 = 1 := by
      rw [hG_eq 0 0]; dsimp only [ip]
      have h1 : ∀ k : Fin 3, conj (u1 k) * u1 k = ((‖u1 k‖ ^ 2 : ℝ) : ℂ) := fun k => by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [Matrix.cons_val_zero, h1, ← Complex.ofReal_sum, hu1, Complex.ofReal_one]
    have hdiag1 : G 1 1 = 1 := by
      rw [hG_eq 1 1]; dsimp only [ip]
      have h1 : ∀ k : Fin 3, conj (u2 k) * u2 k = ((‖u2 k‖ ^ 2 : ℝ) : ℂ) := fun k => by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, h1, ← Complex.ofReal_sum, hu2, Complex.ofReal_one]
    have hdiag2 : G 2 2 = 1 := by
      rw [hG_eq 2 2]; dsimp only [ip]
      have h1 : ∀ k : Fin 3, conj (u3 k) * u3 k = ((‖u3 k‖ ^ 2 : ℝ) : ℂ) := fun k => by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [Matrix.cons_val, h1, ← Complex.ofReal_sum, hu3, Complex.ofReal_one]
    have hGdet_re : (G.det).re = ‖U.det‖ ^ 2 := by
      dsimp only [G]; rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    -- Direct algebraic expansion: for any PSD `3 × 3` matrix `G` with `G_{00} = G_{11} = G_{22} = 1`:
    -- `(1 - |G_{12}|^2) - det G = |G_{01} - G_{02} G_{21}|^2 + (1 - |G_{12}|^2) |G_{02}|^2`?
    -- Check: `det G = 1 - |G_{01}|^2 - |G_{02}|^2 - |G_{12}|^2 + 2 Re(G_{01} G_{12} G_{20})`,
    -- so `1 - |G_{12}|^2 - det G = |G_{01}|^2 + |G_{02}|^2 - 2 Re(G_{01} G_{12} G_{20}) ≥ |G_{01}|^2 + |G_{02}|^2 - 2 |G_{01}| |G_{02}| = (|G_{01}| - |G_{02}|)^2 ≥ 0`!!
    have hG10 : G 1 0 = conj (G 0 1) := by simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hG_herm 1) 0).symm
    have hG20 : G 2 0 = conj (G 0 2) := by simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hG_herm 2) 0).symm
    have hG21 : G 2 1 = conj (G 1 2) := by simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hG_herm 2) 1).symm
    have hdet_exp : (G.det).re =
        1 - ‖G 0 1‖ ^ 2 - ‖G 0 2‖ ^ 2 - ‖G 1 2‖ ^ 2 + 2 * (G 0 1 * G 1 2 * conj (G 0 2)).re := by
      have hm : ∀ z : ℂ, z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hre_pair : (G 0 1 * G 1 2 * conj (G 0 2) + G 0 2 * conj (G 0 1) * conj (G 1 2)).re =
          2 * (G 0 1 * G 1 2 * conj (G 0 2)).re := by
        rw [Complex.add_re]
        have hEq : G 0 2 * conj (G 0 1) * conj (G 1 2) = conj (G 0 1 * G 1 2 * conj (G 0 2)) := by
          simp [map_mul, Complex.conj_conj]; ring
        rw [hEq, Complex.conj_re]; ring
      have hpoly : G.det =
          (1 : ℂ) - (G 0 1 * conj (G 0 1)) - (G 0 2 * conj (G 0 2)) - (G 1 2 * conj (G 1 2)) +
          (G 0 1 * G 1 2 * conj (G 0 2) + G 0 2 * conj (G 0 1) * conj (G 1 2)) := by
        rw [Matrix.det_fin_three, hdiag0, hdiag1, hdiag2, hG10, hG20, hG21]; ring
      rw [hpoly, hm, hm, hm]
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, hre_pair]
    have hG12_norm : ‖G 1 2‖ = ρ := by
      rw [hG_eq 1 2]; dsimp only [ρ, ip]
      have hswap : (∑ k : Fin 3, conj (u3 k) * u2 k) = conj (∑ k : Fin 3, conj (u2 k) * u3 k) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun k _ => by simp [map_mul, Complex.conj_conj, mul_comm]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
      rw [hswap, Complex.norm_conj]
    have hre_le : (G 0 1 * G 1 2 * conj (G 0 2)).re ≤ ‖G 0 1‖ * ‖G 0 2‖ := by
      calc (G 0 1 * G 1 2 * conj (G 0 2)).re
          ≤ ‖G 0 1 * G 1 2 * conj (G 0 2)‖ := Complex.re_le_norm _
        _ = ‖G 0 1‖ * ‖G 1 2‖ * ‖G 0 2‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]
        _ ≤ ‖G 0 1‖ * 1 * ‖G 0 2‖ := by
            rw [hG12_norm]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_le1 (norm_nonneg _)) (norm_nonneg _)
        _ = ‖G 0 1‖ * ‖G 0 2‖ := by ring
    rw [← hGdet_re, hdet_exp, hG12_norm]
    nlinarith [sq_nonneg (‖G 0 1‖ - ‖G 0 2‖)]
  -- Step 2: `(p₂ + p₃)^2 ≤ 2 + 2 ρ` by choosing phases aligning `⟨n, u₂⟩` and `⟨n, u₃⟩`!
  have hproj_le : (‖ip n u2‖ + ‖ip n u3‖) ^ 2 ≤ 2 + 2 * ρ := by
    let α2 : ℂ := if ip n u2 = 0 then 1 else conj (ip n u2) / ‖ip n u2‖
    let α3 : ℂ := if ip n u3 = 0 then 1 else conj (ip n u3) / ‖ip n u3‖
    have hα2_norm : ‖α2‖ = 1 := by
      dsimp only [α2]; split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
    have hα3_norm : ‖α3‖ = 1 := by
      dsimp only [α3]; split_ifs with h0
      · simp
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
    have hα2_mul : α2 * ip n u2 = (‖ip n u2‖ : ℂ) := by
      dsimp only [α2]; split_ifs with h0
      · simp [h0]
      · rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hne : (‖ip n u2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        push_cast; field_simp [hne]
    have hα3_mul : α3 * ip n u3 = (‖ip n u3‖ : ℂ) := by
      dsimp only [α3]; split_ifs with h0
      · simp [h0]
      · rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hne : (‖ip n u3‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        push_cast; field_simp [hne]
    let w : Fin 3 → ℂ := fun k => α2 * u2 k + α3 * u3 k
    have hip_w : ip n w = ((‖ip n u2‖ + ‖ip n u3‖ : ℝ) : ℂ) := by
      dsimp only [ip, w]
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h2 : ∑ k : Fin 3, conj (n k) * (α2 * u2 k) = α2 * ip n u2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      have h3 : ∑ k : Fin 3, conj (n k) * (α3 * u3 k) = α3 * ip n u3 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [h2, h3, hα2_mul, hα3_mul, Complex.ofReal_add]
    have hcs_w : ‖ip n w‖ ^ 2 ≤ (∑ k : Fin 3, ‖n k‖ ^ 2) * (∑ k : Fin 3, ‖w k‖ ^ 2) := by
      have h1 : ‖ip n w‖ ≤ ∑ k : Fin 3, ‖n k‖ * ‖w k‖ := by
        calc ‖∑ k : Fin 3, conj (n k) * w k‖
            ≤ ∑ k : Fin 3, ‖conj (n k) * w k‖ := norm_sum_le _ _
          _ = ∑ k : Fin 3, ‖n k‖ * ‖w k‖ :=
              Finset.sum_congr rfl fun k _ => by rw [norm_mul, Complex.norm_conj]
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖n k‖) (fun k => ‖w k‖))
    rw [hip_w, Complex.norm_real, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      hn, one_mul] at hcs_w
    refine hcs_w.trans ?_
    -- Compute `∑ k, ‖α2 u2 k + α3 u3 k‖^2 = 2 + 2 Re(conj α2 * α3 * ip u2 u3) ≤ 2 + 2 ρ`!
    have hnorm_w : ∑ k : Fin 3, ‖w k‖ ^ 2 =
        2 + 2 * (conj α2 * α3 * ip u2 u3).re := by
      have hterm : ∀ k : Fin 3, ‖w k‖ ^ 2 =
          ‖u2 k‖ ^ 2 + ‖u3 k‖ ^ 2 + 2 * (conj α2 * α3 * (conj (u2 k) * u3 k)).re := fun k => by
        have h1 : ((‖w k‖ ^ 2 : ℝ) : ℂ) = conj (w k) * w k := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : conj (w k) * w k =
            conj (α2 * u2 k) * (α2 * u2 k) + conj (α3 * u3 k) * (α3 * u3 k) +
            (conj α2 * α3 * (conj (u2 k) * u3 k) + conj (conj α2 * α3 * (conj (u2 k) * u3 k))) := by
          dsimp only [w]; simp only [map_add, map_mul, Complex.conj_conj]; ring
        have h3 := congrArg Complex.re (h1.trans h2)
        have hnorm2 : (conj (α2 * u2 k) * (α2 * u2 k)).re = ‖u2 k‖ ^ 2 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
            norm_mul, hα2_norm, one_mul]
        have hnorm3 : (conj (α3 * u3 k) * (α3 * u3 k)).re = ‖u3 k‖ ^ 2 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
            norm_mul, hα3_norm, one_mul]
        simp only [Complex.ofReal_re, Complex.add_re, hnorm2, hnorm3, Complex.conj_re] at h3
        linarith
      simp_rw [hterm, Finset.sum_add_distrib, hu2, hu3, ← Finset.mul_sum, ← Complex.re_sum,
        ← Finset.mul_sum]
      ring
    rw [hnorm_w]
    have hre : (conj α2 * α3 * ip u2 u3).re ≤ ρ := by
      calc (conj α2 * α3 * ip u2 u3).re
          ≤ ‖conj α2 * α3 * ip u2 u3‖ := Complex.re_le_norm _
        _ = ‖conj α2‖ * ‖α3‖ * ρ := by rw [norm_mul, norm_mul]
        _ = ρ := by rw [Complex.norm_conj, hα2_norm, hα3_norm, one_mul, one_mul]
    linarith
  -- Step 3: Combine via `p₂ p₃ ≤ (p₂ + p₃)^2 / 4 ≤ (1 + ρ) / 2` and `(1 - ρ^2)(1 + ρ)/2 ≤ 16/27`!
  have hp23 : ‖ip n u2‖ * ‖ip n u3‖ ≤ (1 + ρ) / 2 := by
    nlinarith [sq_nonneg (‖ip n u2‖ - ‖ip n u3‖)]
  have hpoly : (1 - ρ ^ 2) * ((1 + ρ) / 2) ≤ 16 / 27 := by
    have hid : (16 / 27 : ℝ) - (1 - ρ ^ 2) * ((1 + ρ) / 2) = (3 * ρ - 1) ^ 2 * (3 * ρ + 5) / 54 := by ring
    have hnn : 0 ≤ (3 * ρ - 1) ^ 2 * (3 * ρ + 5) / 54 := by positivity
    linarith
  have hnn1 : 0 ≤ ‖(Matrix.of ![u1, u2, u3]).det‖ ^ 2 := sq_nonneg _
  have hnn2 : 0 ≤ ‖ip n u2‖ * ‖ip n u3‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnn3 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  calc ‖(Matrix.of ![u1, u2, u3]).det‖ ^ 2 * ‖ip n u2‖ * ‖ip n u3‖
      = ‖(Matrix.of ![u1, u2, u3]).det‖ ^ 2 * (‖ip n u2‖ * ‖ip n u3‖) := by ring
    _ ≤ (1 - ρ ^ 2) * ((1 + ρ) / 2) := mul_le_mul hdet_le hp23 hnn2 hnn3
    _ ≤ 16 / 27 := hpoly

/-- Helper: `frobNormSq` of a rank-1 matrix `u * vᵀ` equals `(∑ ‖u_p‖^2) * (∑ ‖v_q‖^2)`. -/
lemma frobNormSq_outer_prod {D : ℕ} (u v : Fin D → ℂ) :
    frobNormSq (Matrix.of fun p q => u p * v q) = (∑ p : Fin D, ‖u p‖ ^ 2) * (∑ q : Fin D, ‖v q‖ ^ 2) := by
  unfold frobNormSq
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [Matrix.of_apply, norm_mul, mul_pow]

/-- Helper: for any `B : Mat_3(ℂ)` and `H, G ∈ GL_3(ℂ)` with `B_i = H * (M_i).map v * G`,
`archObj v M H G ^ 6 = ((∑ i, frobNormSq (B i)) / 3) ^ 3 / ‖H.det * G.det‖ ^ 2`. -/
lemma archObj_pow_six_eq {ι : Type*} [Fintype ι] (v : InfinitePlace K)
    (M : ι → Matrix (Fin 3) (Fin 3) K) {H G : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : IsUnit H.det) (hG : IsUnit G.det) :
    (archObj v M H G) ^ 6 =
      ((∑ i : ι, frobNormSq (H * (M i).map v.embedding * G)) / 3) ^ 3 / ‖H.det * G.det‖ ^ 2 := by
  unfold archObj; push_cast
  have hsum_nn : 0 ≤ (∑ i : ι, frobNormSq (H * (M i).map v.embedding * G)) / (3 : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => frobNormSq_nonneg _) (by norm_num)
  have hdet_pos : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
  rw [mul_pow, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hsum_nn,
    rpow_pow_nat hdet_pos.le]
  have hexp : (-(1 : ℝ) / 3) * ((2 * 3 : ℕ) : ℝ) = -2 := by norm_num
  rw [hexp, Real.rpow_neg hdet_pos.le, Real.rpow_two]; ring

/-- Helper: `‖(Uᴴ * B * W).det‖ = ‖B.det‖` when `U, W` are unitary (`Uᴴ * U = 1`, `Wᴴ * W = 1`). -/
lemma norm_det_unitary_mul {n : ℕ} {U W B : Matrix (Fin n) (Fin n) ℂ}
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) :
    ‖(Uᴴ * B * W).det‖ = ‖B.det‖ := by
  have hUn : ‖U.det‖ = 1 := by
    have h1 := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, Complex.star_def, mul_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    have hre : ‖U.det‖ ^ 2 = 1 := by exact_mod_cast congrArg Complex.re h1
    nlinarith [norm_nonneg U.det]
  have hWn : ‖W.det‖ = 1 := by
    have h1 := congrArg Matrix.det hW
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, Complex.star_def, mul_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    have hre : ‖W.det‖ ^ 2 = 1 := by exact_mod_cast congrArg Complex.re h1
    nlinarith [norm_nonneg W.det]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_mul,
    Complex.star_def, Complex.norm_conj, hUn, hWn, one_mul, mul_one]

/-- Helper: for any `A : Mat_3(ℂ)` with `rank A = 2` over `K`, its embedded matrix `A.map v.embedding`
also has `finrank ℂ (range (toLin' (A.map v.embedding))) = 2`. -/
lemma finrank_range_map_eq {F L : Type} [Field F] [NumberField F] [Field L] (f : F →+* L) {D : ℕ}
    (A : Matrix (Fin D) (Fin D) F) :
    Module.finrank L (LinearMap.range (Matrix.toLin' (A.map f))) = A.rank := by
  -- Use `Matrix.rank_eq_finrank_range_toLin` or invariant under field embedding via minors/row echelon!
  -- Actually `A.rank` is defined as `Module.finrank F (LinearMap.range A.mulVecLin)`.
  classical
  set r := A.rank
  have hr_eq : r = Module.finrank F (LinearMap.range (Matrix.toLin' A)) := rfl
  -- Factor `A = U * V` with `U : Mat_{D×r}(F)` injective and `V : Mat_{r×D}(F)` surjective (left/right)!
  let b := Module.finBasis F (LinearMap.range (Matrix.toLin' A))
  let U : Matrix (Fin D) (Fin r) F := Matrix.of fun p k => (b k : Fin D → F) p
  have hU_inj : Function.Injective (Matrix.toLin' U) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hlc : ∑ k : Fin r, c k • (b k : Fin D → F) = 0 := by
      ext p; have hp := congrFun hc p
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, U, mul_comm] using hp
    have hlc_sub : ∑ k : Fin r, c k • b k = 0 := Subtype.ext (by simpa using hlc)
    ext k; exact Fintype.linearIndependent_iff.mp b.linearIndependent c hlc_sub k
  -- Every column `q` of `A` lies in `range (toLin' A) = span b`, giving `V : Mat_{r×D}(F)` with `A = U * V`!
  let V : Matrix (Fin r) (Fin D) F := Matrix.of fun k q =>
    b.repr ⟨fun p => A p q, ⟨Pi.single q 1, by ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]⟩⟩ k
  have hA_fac : A = U * V := by
    ext p q
    have hrep := b.sum_repr ⟨fun p' => A p' q, ⟨Pi.single q 1, by ext p'; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]⟩⟩
    have hp := congrFun (congrArg Subtype.val hrep) p
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hp
    rw [Matrix.mul_apply, ← hp]
    refine Finset.sum_congr rfl fun k _ => by simp only [U, V, Matrix.of_apply]; exact mul_comm _ _
  have hV_surj : Function.Surjective (Matrix.toLin' V) := by
    intro y
    -- `U *ᵥ y ∈ range (toLin' A)`, so `∃ x, A *ᵥ x = U *ᵥ y`, hence `U *ᵥ (V *ᵥ x) = U *ᵥ y`, so `V *ᵥ x = y`!
    have hUy_mem : (U *ᵥ y) ∈ LinearMap.range (Matrix.toLin' A) := by
      have heq : U *ᵥ y = (∑ k : Fin r, y k • b k : LinearMap.range (Matrix.toLin' A)).1 := by
        ext p; simp [Matrix.mulVec, dotProduct, U, mul_comm]
      rw [heq]; exact (∑ k : Fin r, y k • b k).2
    obtain ⟨x, hx⟩ := hUy_mem
    refine ⟨x, hU_inj ?_⟩
    change U *ᵥ (V *ᵥ x) = U *ᵥ y
    rw [Matrix.mulVec_mulVec, ← hA_fac]
    exact hx
  -- Lift `A.map f = U.map f * V.map f` where `U.map f` is injective and `V.map f` is surjective!
  have hUf_inj : Function.Injective (Matrix.toLin' (U.map f)) := by
    obtain ⟨row, hdet⟩ := exists_nonzero_minor_of_injective hU_inj
    intro x y hxy
    have hsub : ((U.map f).submatrix row id) *ᵥ x = ((U.map f).submatrix row id) *ᵥ y := by
      ext i; exact congrFun hxy (row i)
    have hdet_f : IsUnit ((U.map f).submatrix row id).det := by
      have h1 : (U.map f).submatrix row id = (U.submatrix row id).map f := by ext i j; rfl
      rw [h1]
      have h2 := RingHom.map_det f (U.submatrix row id)
      change IsUnit ((f.mapMatrix (U.submatrix row id)).det)
      rw [← h2]; exact isUnit_iff_ne_zero.mpr (map_ne_zero_iff f f.injective |>.mpr hdet)
    have hinv := congrArg (fun v => ((U.map f).submatrix row id)⁻¹ *ᵥ v) hsub
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_f] using hinv
  have hVf_surj : Function.Surjective (Matrix.toLin' (V.map f)) := by
    obtain ⟨R, hVR⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hV_surj)
    have hmat : V * LinearMap.toMatrix' R = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact hVR
    have hmat_f : V.map f * (LinearMap.toMatrix' R).map f = 1 := by
      rw [← Matrix.map_mul, hmat, Matrix.map_one f (map_zero f) (map_one f)]
    intro y
    refine ⟨(LinearMap.toMatrix' R).map f *ᵥ y, ?_⟩
    change V.map f *ᵥ ((LinearMap.toMatrix' R).map f *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, hmat_f, Matrix.one_mulVec]
  have hrange_eq : LinearMap.range (Matrix.toLin' (A.map f)) = LinearMap.range (Matrix.toLin' (U.map f)) := by
    have hfac_f : A.map f = U.map f * V.map f := by rw [hA_fac, Matrix.map_mul]
    rw [hfac_f, Matrix.toLin'_mul, LinearMap.range_comp, LinearMap.range_eq_top.mpr hVf_surj, Submodule.map_top]
  rw [hrange_eq, LinearMap.finrank_range_of_inj hUf_inj, Module.finrank_pi, Fintype.card_fin]

end Dim3ExactHelpers

/-! ### Section 2: Pattern `(2, 2, 1)` (`e^{2DB(M)} ≥ 3√6 > 27/4`) -/

section Pattern221

variable {K : Type} [Field K] [NumberField K]

/-- **Helper**: for any `B : Mat_3(ℂ)` of rank 2 with SVD `Uᴴ * B * W = diag(a, b, 0)` (`a, b > 0`),
and any rank-1 perturbation `X = Matrix.of (fun p q => u p * v q)`, the coefficient of `t^2 * s` in
`det (t • B + s • X)` has norm equal to `a * b * ‖∑ p, conj (U p 2) * u p‖ * ‖∑ q, W q 2 * v q‖`. -/
lemma rank2_rank1_det_coeff_norm (B : Matrix (Fin 3) (Fin 3) ℂ)
    {U W : Matrix (Fin 3) (Fin 3) ℂ} {a b : ℝ}
    (hUl : Uᴴ * U = 1) (hWl : Wᴴ * W = 1) (ha : 0 < a) (hb : 0 < b)
    (hdiag : Uᴴ * B * W = Matrix.diagonal ![(a : ℂ), (b : ℂ), 0])
    (u v : Fin 3 → ℂ) :
    let X : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun p q => u p * v q
    ‖(detPencil3 ![B, X]).coeff (Finsupp.single 0 2 + Finsupp.single 1 1)‖ =
      a * b * ‖∑ p : Fin 3, conj (U p 2) * u p‖ * ‖∑ q : Fin 3, W q 2 * v q‖ := by
  intro X
  let α : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  -- Invariant under unitary multiplication `(Uᴴ, W)`!
  let B' : Matrix (Fin 3) (Fin 3) ℂ := Uᴴ * B * W
  let X' : Matrix (Fin 3) (Fin 3) ℂ := Uᴴ * X * W
  have hpoly_eq : detPencil3 ![B', X'] = MvPolynomial.C (Uᴴ.det * W.det) * detPencil3 ![B, X] := by
    unfold detPencil3
    have hmat : (∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) • (![B', X'] i).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)) =
        Uᴴ.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) *
          (∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) • (![B, X] i).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)) *
          W.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1; fin_cases i <;> simp [B', X', Matrix.map_mul]
    rw [hmat, Matrix.det_mul, Matrix.det_mul]
    have h1 : (Uᴴ.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)).det = MvPolynomial.C Uᴴ.det := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) Uᴴ).symm
    have h2 : (W.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)).det = MvPolynomial.C W.det := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) W).symm
    rw [h1, h2, map_mul]; ring
  have hnorm_eq : ‖(detPencil3 ![B', X']).coeff α‖ = ‖(detPencil3 ![B, X]).coeff α‖ := by
    rw [hpoly_eq, MvPolynomial.coeff_C_mul, norm_mul]
    have hdet1 : ‖Uᴴ.det * W.det‖ = 1 := by
      have := norm_det_unitary_mul (B := (1 : Matrix (Fin 3) (Fin 3) ℂ)) hUl hWl
      simpa [Matrix.det_mul, Matrix.det_one] using this
    rw [hdet1, one_mul]
  rw [← hnorm_eq]
  -- Compute `(detPencil3 ![B', X']).coeff α = a * b * X' 2 2` explicitly via `Matrix.det_fin_three`!
  have hB'_eq : B' = Matrix.diagonal ![(a : ℂ), (b : ℂ), 0] := hdiag
  let S : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) ℂ) :=
    ∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) • (![B', X'] i).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)
  have hS : ∀ r c : Fin 3, S r c =
      MvPolynomial.C (B' r c) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) +
      MvPolynomial.C (X' r c) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) := fun r c => by
    simp [S, Fin.sum_univ_two]; ring
  -- Expand `(detPencil3 ![B', X']).coeff α = (S.det).coeff α = a * b * X' 2 2`!
  have hcoeff_val : (detPencil3 ![B', X']).coeff α = (a : ℂ) * (b : ℂ) * X' 2 2 := by
    change (S.det).coeff α = _
    rw [Matrix.det_fin_three]
    have hprod : ∀ r1 c1 r2 c2 r3 c3 : Fin 3,
        (S r1 c1 * S r2 c2 * S r3 c3).coeff α =
          B' r1 c1 * B' r2 c2 * X' r3 c3 + B' r1 c1 * X' r2 c2 * B' r3 c3 + X' r1 c1 * B' r2 c2 * B' r3 c3 := by
      intro r1 c1 r2 c2 r3 c3
      rw [hS, hS, hS]
      have h000 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 * MvPolynomial.X 0).coeff α = 0 := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 * MvPolynomial.X 0 =
          MvPolynomial.monomial (Finsupp.single 0 3) 1 by
            simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_neg]
        intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [α] at this
      have h111 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 * MvPolynomial.X 1).coeff α = 0 := by
        rw [show (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 * MvPolynomial.X 1 =
          MvPolynomial.monomial (Finsupp.single 1 3) 1 by
            simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_neg]
        intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [α] at this
      have h011 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 * MvPolynomial.X 1).coeff α = 0 := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 * MvPolynomial.X 1 =
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 by
            simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_neg]
        intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [α] at this
      have h001 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 * MvPolynomial.X 1).coeff α = 1 := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 * MvPolynomial.X 1 =
          MvPolynomial.monomial α 1 by
            simp only [α, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_pos rfl]
      have hexp :
          (MvPolynomial.C (B' r1 c1) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) + MvPolynomial.C (X' r1 c1) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) *
          (MvPolynomial.C (B' r2 c2) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) + MvPolynomial.C (X' r2 c2) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) *
          (MvPolynomial.C (B' r3 c3) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) + MvPolynomial.C (X' r3 c3) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) =
          MvPolynomial.C (B' r1 c1 * B' r2 c2 * B' r3 c3) * ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 * MvPolynomial.X 0) +
          MvPolynomial.C (B' r1 c1 * B' r2 c2 * X' r3 c3 + B' r1 c1 * X' r2 c2 * B' r3 c3 + X' r1 c1 * B' r2 c2 * B' r3 c3) *
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.C (B' r1 c1 * X' r2 c2 * X' r3 c3 + X' r1 c1 * B' r2 c2 * X' r3 c3 + X' r1 c1 * X' r2 c2 * B' r3 c3) *
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 * MvPolynomial.X 1) +
          MvPolynomial.C (X' r1 c1 * X' r2 c2 * X' r3 c3) * ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 * MvPolynomial.X 1) := by
        simp only [map_add, map_mul]; ring
      rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        h000, h001, h011, h111]; ring
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, hprod, hB'_eq, Matrix.diagonal_apply]
    norm_num [Fin.ext_iff]
  have hX'22 : X' 2 2 = (∑ p : Fin 3, conj (U p 2) * u p) * (∑ q : Fin 3, W q 2 * v q) := by
    dsimp only [X', X]
    rw [Matrix.mul_apply]
    trans ∑ q : Fin 3, (∑ p : Fin 3, conj (U p 2) * u p) * (W q 2 * v q)
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => by simp [Matrix.conjTranspose_apply, Complex.star_def]; ring
    · rw [← Finset.mul_sum]
  rw [hcoeff_val, hX'22, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]; ring

/-- **Helper**: for two `3 × 3` complex matrices `B₀, B₁` where `U₁ᴴ * B₁ * W₁ = diag(a₁, b₁, 0)`
(`a₁, b₁ > 0`), the coefficient of `X₀ * X₁^2` in `detPencil3 ![B₀, B₁]` has norm equal to
`a₁ * b₁ * ‖(U₁ᴴ * B₀ * W₁) 2 2‖`. -/
lemma rank2_any_det_coeff_norm (B0 B1 : Matrix (Fin 3) (Fin 3) ℂ)
    {U1 W1 : Matrix (Fin 3) (Fin 3) ℂ} {a1 b1 : ℝ}
    (hUl : U1ᴴ * U1 = 1) (hWl : W1ᴴ * W1 = 1) (ha1 : 0 < a1) (hb1 : 0 < b1)
    (hdiag : U1ᴴ * B1 * W1 = Matrix.diagonal ![(a1 : ℂ), (b1 : ℂ), 0]) :
    ‖(detPencil3 ![B0, B1]).coeff (Finsupp.single 0 1 + Finsupp.single 1 2)‖ =
      a1 * b1 * ‖(U1ᴴ * B0 * W1) 2 2‖ := by
  let α : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
  let B0' : Matrix (Fin 3) (Fin 3) ℂ := U1ᴴ * B0 * W1
  let B1' : Matrix (Fin 3) (Fin 3) ℂ := U1ᴴ * B1 * W1
  have hpoly_eq : detPencil3 ![B0', B1'] = MvPolynomial.C (U1ᴴ.det * W1.det) * detPencil3 ![B0, B1] := by
    unfold detPencil3
    have hmat : (∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) • (![B0', B1'] i).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)) =
        U1ᴴ.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) *
          (∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) • (![B0, B1] i).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)) *
          W1.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1; fin_cases i <;> simp [B0', B1', Matrix.map_mul]
    rw [hmat, Matrix.det_mul, Matrix.det_mul]
    have h1 : (U1ᴴ.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)).det = MvPolynomial.C U1ᴴ.det := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) U1ᴴ).symm
    have h2 : (W1.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)).det = MvPolynomial.C W1.det := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) W1).symm
    rw [h1, h2, map_mul]; ring
  have hnorm_eq : ‖(detPencil3 ![B0', B1']).coeff α‖ = ‖(detPencil3 ![B0, B1]).coeff α‖ := by
    rw [hpoly_eq, MvPolynomial.coeff_C_mul, norm_mul]
    have hdet1 : ‖U1ᴴ.det * W1.det‖ = 1 := by
      have := norm_det_unitary_mul (B := (1 : Matrix (Fin 3) (Fin 3) ℂ)) hUl hWl
      simpa [Matrix.det_mul, Matrix.det_one] using this
    rw [hdet1, one_mul]
  rw [← hnorm_eq]
  have hB1'_eq : B1' = Matrix.diagonal ![(a1 : ℂ), (b1 : ℂ), 0] := hdiag
  let S : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) ℂ) :=
    ∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) • (![B0', B1'] i).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)
  have hS : ∀ r c : Fin 3, S r c =
      MvPolynomial.C (B0' r c) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) +
      MvPolynomial.C (B1' r c) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) := fun r c => by
    simp [S, Fin.sum_univ_two]; ring
  have hcoeff_val : (detPencil3 ![B0', B1']).coeff α = (a1 : ℂ) * (b1 : ℂ) * B0' 2 2 := by
    change (S.det).coeff α = _
    rw [Matrix.det_fin_three]
    have hprod : ∀ r1 c1 r2 c2 r3 c3 : Fin 3,
        (S r1 c1 * S r2 c2 * S r3 c3).coeff α =
          B0' r1 c1 * B1' r2 c2 * B1' r3 c3 + B1' r1 c1 * B0' r2 c2 * B1' r3 c3 + B1' r1 c1 * B1' r2 c2 * B0' r3 c3 := by
      intro r1 c1 r2 c2 r3 c3
      rw [hS, hS, hS]
      have h000 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 * MvPolynomial.X 0).coeff α = 0 := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 * MvPolynomial.X 0 =
          MvPolynomial.monomial (Finsupp.single 0 3) 1 by
            simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_neg]
        intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [α] at this
      have h111 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 * MvPolynomial.X 1).coeff α = 0 := by
        rw [show (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 * MvPolynomial.X 1 =
          MvPolynomial.monomial (Finsupp.single 1 3) 1 by
            simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_neg]
        intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [α] at this
      have h001 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 * MvPolynomial.X 1).coeff α = 0 := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 * MvPolynomial.X 1 =
          MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 by
            simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_neg]
        intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [α] at this
      have h011 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 * MvPolynomial.X 1).coeff α = 1 := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 * MvPolynomial.X 1 =
          MvPolynomial.monomial α 1 by
            simp only [α, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_pos rfl]
      have hexp :
          (MvPolynomial.C (B0' r1 c1) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) + MvPolynomial.C (B1' r1 c1) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) *
          (MvPolynomial.C (B0' r2 c2) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) + MvPolynomial.C (B1' r2 c2) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) *
          (MvPolynomial.C (B0' r3 c3) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) + MvPolynomial.C (B1' r3 c3) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) =
          MvPolynomial.C (B0' r1 c1 * B0' r2 c2 * B0' r3 c3) * ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 * MvPolynomial.X 0) +
          MvPolynomial.C (B0' r1 c1 * B0' r2 c2 * B1' r3 c3 + B0' r1 c1 * B1' r2 c2 * B0' r3 c3 + B1' r1 c1 * B0' r2 c2 * B0' r3 c3) *
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.C (B0' r1 c1 * B1' r2 c2 * B1' r3 c3 + B1' r1 c1 * B0' r2 c2 * B1' r3 c3 + B1' r1 c1 * B1' r2 c2 * B0' r3 c3) *
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 * MvPolynomial.X 1) +
          MvPolynomial.C (B1' r1 c1 * B1' r2 c2 * B1' r3 c3) * ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 * MvPolynomial.X 1) := by
        simp only [map_add, map_mul]; ring
      rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        h000, h001, h011, h111]; ring
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, hprod, hB1'_eq, Matrix.diagonal_apply]
    norm_num [Fin.ext_iff]
  rw [hcoeff_val, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha1.le, Real.norm_of_nonneg hb1.le]

/-- **Helper**: for three unit vectors `n0, n1, w ∈ ℂ^3` such that `n0` and `n1` are BOTH orthogonal
to a nonzero vector `e ∈ ℂ^3` (`⟨e, n0⟩ = ⟨e, n1⟩ = 0`), letting
`p0 = ‖⟨n0, w⟩‖`, `p1 = ‖⟨n1, w⟩‖`, and `s = √(1 - ‖⟨n0, n1⟩‖^2)`,
we have `p0^2 * p1 * s ≤ 16 / 27`. -/
lemma coplanar_normals_angle_bound (n0 n1 w e : Fin 3 → ℂ)
    (hn0 : ∑ k : Fin 3, ‖n0 k‖ ^ 2 = 1) (hn1 : ∑ k : Fin 3, ‖n1 k‖ ^ 2 = 1)
    (hw : ∑ k : Fin 3, ‖w k‖ ^ 2 = 1) (he : ∑ k : Fin 3, ‖e k‖ ^ 2 = 1)
    (he0 : ∑ k : Fin 3, conj (e k) * n0 k = 0) (he1 : ∑ k : Fin 3, conj (e k) * n1 k = 0) :
    ‖∑ k : Fin 3, conj (n0 k) * w k‖ ^ 2 *
      ‖∑ k : Fin 3, conj (n1 k) * w k‖ *
      Real.sqrt (1 - ‖∑ k : Fin 3, conj (n0 k) * n1 k‖ ^ 2) ≤ 16 / 27 := by
  let ip : (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ := fun x y => ∑ k : Fin 3, conj (x k) * y k
  -- Complete `(n0, e)` to an orthonormal basis `(n0, f, e)` of `ℂ^3` via the complex cross product
  -- `f = conj (n0 × e)`!
  let f : Fin 3 → ℂ := ![conj (n0 1 * e 2 - n0 2 * e 1),
                         conj (n0 2 * e 0 - n0 0 * e 2),
                         conj (n0 0 * e 1 - n0 1 * e 0)]
  have hfn0 : ip n0 f = 0 := by
    simp [ip, f, Fin.sum_univ_three]; ring
  have hfe : ip e f = 0 := by
    simp [ip, f, Fin.sum_univ_three]; ring
  have hff : ∑ k : Fin 3, ‖f k‖ ^ 2 = 1 := by
    -- Lagrange identity in `ℂ^3`: `‖n0 × e‖^2 = ‖n0‖^2 ‖e‖^2 - |⟨e, n0⟩|^2 = 1`!
    have hnormSq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * conj z := fun z => by
      rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hlhs : ((∑ k : Fin 3, ‖f k‖ ^ 2 : ℝ) : ℂ) =
        ((∑ k : Fin 3, ‖n0 k‖ ^ 2 : ℝ) : ℂ) * ((∑ k : Fin 3, ‖e k‖ ^ 2 : ℝ) : ℂ) -
        (∑ k : Fin 3, conj (e k) * n0 k) * conj (∑ k : Fin 3, conj (e k) * n0 k) := by
      simp [Fin.sum_univ_three, hnormSq, f]
      ring
    rw [hn0, he, he0] at hlhs
    have hre := congrArg Complex.re hlhs
    simpa [← Complex.ofReal_pow, Complex.ofReal_re] using hre
  -- Form the unitary matrix `U = [n0 | f | e]` (columns `n0, f, e`) so `Uᴴ * U = 1` and `U * Uᴴ = 1`!
  let U : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun k j =>
    match j with | 0 => n0 k | 1 => f k | 2 => e k
  have hUl : Uᴴ * U = 1 := by
    ext i j
    have hmul : (Uᴴ * U) i j = ∑ k : Fin 3, conj (U k i) * U k j := by
      rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ => rfl
    rw [hmul, Matrix.one_apply]
    have hdiag : ∀ x : Fin 3 → ℂ, ∑ k : Fin 3, ‖x k‖ ^ 2 = 1 → ∑ k : Fin 3, conj (x k) * x k = 1 := fun x hx => by
      have h1 : ∀ k, conj (x k) * x k = ((‖x k‖ ^ 2 : ℝ) : ℂ) := fun k => by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [h1, ← Complex.ofReal_sum, hx, Complex.ofReal_one]
    have hflip : ∀ x y : Fin 3 → ℂ, ip x y = 0 → ip y x = 0 := fun x y hxy => by
      have h1 : ip y x = conj (ip x y) := by
        dsimp only [ip]; rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => by simp [map_mul, Complex.conj_conj, mul_comm]
      rw [h1, hxy, map_zero]
    fin_cases i <;> fin_cases j <;> simp only [U, Matrix.of_apply, Fin.reduceEq, ↓reduceIte]
    · exact hdiag n0 hn0
    · exact hfn0
    · exact hflip e n0 he0
    · exact hflip n0 f hfn0
    · exact hdiag f hff
    · exact hflip e f hfe
    · exact he0
    · exact hfe
    · exact hdiag e he
  have hUr : U * Uᴴ = 1 := mul_eq_one_comm.mp hUl
  -- Expand `n1` and `w` in the ONB `U`: `x' = Uᴴ *ᵥ x` has `∑ ‖x'_j‖^2 = ∑ ‖x_k‖^2 = 1`!
  let n1' : Fin 3 → ℂ := Uᴴ *ᵥ n1
  let w' : Fin 3 → ℂ := Uᴴ *ᵥ w
  have hn1'_2 : n1' 2 = 0 := by
    dsimp only [n1', Matrix.mulVec, dotProduct]; simpa [U, Matrix.conjTranspose_apply] using he1
  have hnorm_pres : ∀ x : Fin 3 → ℂ, ∑ j : Fin 3, ‖(Uᴴ *ᵥ x) j‖ ^ 2 = ∑ k : Fin 3, ‖x k‖ ^ 2 := fun x => by
    have h1 : ((∑ j : Fin 3, ‖(Uᴴ *ᵥ x) j‖ ^ 2 : ℝ) : ℂ) = ((∑ k : Fin 3, ‖x k‖ ^ 2 : ℝ) : ℂ) := by
      have hsq : ∀ v : Fin 3 → ℂ, ((∑ j : Fin 3, ‖v j‖ ^ 2 : ℝ) : ℂ) = dotProduct (star v) v := fun v => by
        rw [dotProduct, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ => by
          simp [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq, hsq]
      have hstar : star (Uᴴ *ᵥ x) = star x ᵥ* U := by
        ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul, mul_comm]
      rw [hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUr, Matrix.vecMul_one]
    exact_mod_cast congrArg Complex.re h1
  have hn1'_norm : ‖n1' 0‖ ^ 2 + ‖n1' 1‖ ^ 2 = 1 := by
    have h := hnorm_pres n1
    rw [hn1, Fin.sum_univ_three] at h
    change ‖n1' 0‖ ^ 2 + ‖n1' 1‖ ^ 2 + ‖n1' 2‖ ^ 2 = 1 at h
    rw [hn1'_2, norm_zero, zero_pow two_ne_zero, add_zero] at h
    exact h
  have hw'_norm : ‖w' 0‖ ^ 2 + ‖w' 1‖ ^ 2 + ‖w' 2‖ ^ 2 = 1 := by
    have h := hnorm_pres w
    rw [hw, Fin.sum_univ_three] at h; linarith
  have h_n0n1 : ip n0 n1 = n1' 0 := by
    dsimp only [ip, n1', Matrix.mulVec, dotProduct]; simp [U, Matrix.conjTranspose_apply]
  have h_n0w : ip n0 w = w' 0 := by
    dsimp only [ip, w', Matrix.mulVec, dotProduct]; simp [U, Matrix.conjTranspose_apply]
  have h_n1w : ip n1 w = conj (n1' 0) * w' 0 + conj (n1' 1) * w' 1 := by
    have h1 : ip n1 w = dotProduct (star n1') w' := by
      have hstar : star n1' = star n1 ᵥ* U := by
        ext j; simp [n1', Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul, mul_comm]
      rw [hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUr, Matrix.vecMul_one]
      rfl
    rw [h1, dotProduct, Fin.sum_univ_three, Pi.star_apply, Pi.star_apply, Pi.star_apply,
      hn1'_2, star_zero, zero_mul, add_zero]; rfl
  -- Apply `angle_poly_bound_16_div_27` with `a = ‖w' 0‖`, `b = √(1 - a^2) ≥ ‖w' 1‖`, `c = ‖n1' 0‖`, `s = ‖n1' 1‖`!
  let a : ℝ := ‖w' 0‖
  let b : ℝ := Real.sqrt (1 - a ^ 2)
  let c : ℝ := ‖n1' 0‖
  let s : ℝ := ‖n1' 1‖
  have ha_le1 : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖w' 1‖, sq_nonneg ‖w' 2‖]
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp only [b]; rw [Real.sq_sqrt (by linarith)]; ring
  have hw1_le_b : ‖w' 1‖ ≤ b := by
    have hsq : ‖w' 1‖ ^ 2 ≤ 1 - a ^ 2 := by nlinarith [sq_nonneg ‖w' 2‖]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at h
  have hs_eq : Real.sqrt (1 - ‖ip n0 n1‖ ^ 2) = s := by
    rw [h_n0n1, show 1 - ‖n1' 0‖ ^ 2 = s ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  have hp1_le : ‖ip n1 w‖ ≤ c * a + s * b := by
    rw [h_n1w]
    calc ‖conj (n1' 0) * w' 0 + conj (n1' 1) * w' 1‖
        ≤ ‖conj (n1' 0) * w' 0‖ + ‖conj (n1' 1) * w' 1‖ := norm_add_le _ _
      _ = c * a + s * ‖w' 1‖ := by rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      _ ≤ c * a + s * b := by nlinarith [norm_nonneg (n1' 1)]
  change ‖ip n0 w‖ ^ 2 * ‖ip n1 w‖ * Real.sqrt (1 - ‖ip n0 n1‖ ^ 2) ≤ 16 / 27
  rw [h_n0w, hs_eq]
  calc a ^ 2 * ‖ip n1 w‖ * s
      ≤ a ^ 2 * (c * a + s * b) * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp1_le (sq_nonneg a)) (norm_nonneg (n1' 1))
    _ ≤ 16 / 27 := angle_poly_bound_16_div_27 (norm_nonneg _) (Real.sqrt_nonneg _)
        (norm_nonneg _) (norm_nonneg _) hab hn1'_norm

set_option maxHeartbeats 2400000 in
/-- **Pattern `(2, 2, 1)` Exact Gap**:
Every strictly full tuple `M : Fin 3 → Mat_3(K)` with ranks `(2, 2, 1)` over ANY number field `K`
satisfies `(1 / 2) * Real.log (3 * Real.sqrt 6) ≤ DB M` (hence `gMin 3 ≤ DB M`). -/
theorem dim3_pattern_221_DB_ge {M : Fin 3 → Matrix (Fin 3) (Fin 3) K}
    (hstrict : IsStrictlyFull M)
    (hr0 : (M 0).rank = 2) (hr1 : (M 1).rank = 2) (hr2 : (M 2).rank = 1) :
    (1 / 2 : ℝ) * Real.log (3 * Real.sqrt 6) ≤ DB M := by
  classical
  -- Step 1: Rational left-right reduction to `N 0` supported on `{0, 2} × {0, 2}`,
  -- `N 1` supported on `{1, 2} × {1, 2}`, `N 2 = u * vᵀ` with `u 0, u 1, v 0, v 1 ≠ 0`,
  -- and `N 0 0 0 ≠ 0`!
  have hker_dim : ∀ i : Fin 3, Module.finrank K (LinearMap.ker (Matrix.toLin' (M i))) = 3 - (M i).rank := fun i => by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (M i))
    rw [Module.finrank_pi, Fintype.card_fin] at h
    change (M i).rank + _ = 3 at h; omega
  have hker0_dim : Module.finrank K (LinearMap.ker (Matrix.toLin' (M 0))) = 1 := by rw [hker_dim 0, hr0]
  have hker1_dim : Module.finrank K (LinearMap.ker (Matrix.toLin' (M 1))) = 1 := by rw [hker_dim 1, hr1]
  have hker0_ne1 : LinearMap.ker (Matrix.toLin' (M 0)) ≠ LinearMap.ker (Matrix.toLin' (M 1)) := by
    intro heq
    let U := LinearMap.ker (Matrix.toLin' (M 0))
    have hUdim : Module.finrank K U = 1 := hker0_dim
    have hbot : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hUdim; omega
    have htop : U ≠ ⊤ := fun h => by rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hUdim; omega
    have hgt := hstrict.2 U hbot htop
    have himg : imageSpan M U ≤ LinearMap.range (Matrix.toLin' (M 2)) := by
      unfold imageSpan; rw [iSup_le_iff]; intro i
      match i with
      | 0 => rintro _ ⟨x, hx, rfl⟩; rw [LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem _
      | 1 => rintro _ ⟨x, hx, rfl⟩; dsimp only [U] at hx; rw [heq] at hx; rw [LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem _
      | 2 => rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
    have hle := Submodule.finrank_mono himg
    change Module.finrank K (imageSpan M U) ≤ (M 2).rank at hle
    omega
  -- Pick nonzero vectors `g1 ∈ ker(M 0)` and `g0 ∈ ker(M 1)`; they are linearly independent, extend to basis `(g0, g1, g2)`!
  obtain ⟨g1, hg1_mem, hg1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (Matrix.toLin' (M 0)))
    (fun h => by rw [h, finrank_bot] at hker0_dim; omega)
  obtain ⟨g0, hg0_mem, hg0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (Matrix.toLin' (M 1)))
    (fun h => by rw [h, finrank_bot] at hker1_dim; omega)
  have hg01_ind : LinearIndependent K ![g0, g1] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h1 : c 0 • g0 + c 1 • g1 = 0 := by simpa [Fin.sum_univ_two] using hc
    by_cases hc0 : c 0 = 0
    · have hc1 : c 1 = 0 := by
        rw [hc0, zero_smul, zero_add] at h1
        exact (smul_eq_zero.mp h1).resolve_right hg1_ne
      intro i; fin_cases i; exact hc0; exact hc1
    · exfalso
      have hg0_in : g0 ∈ LinearMap.ker (Matrix.toLin' (M 0)) := by
        have : g0 = (-(c 0)⁻¹ * c 1) • g1 := by
          have h2 : c 0 • g0 = -(c 1 • g1) := eq_neg_of_add_eq_zero_left h1
          calc g0 = (c 0)⁻¹ • (c 0 • g0) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
            _ = (c 0)⁻¹ • (-(c 1 • g1)) := by rw [h2]
            _ = (-(c 0)⁻¹ * c 1) • g1 := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
        rw [this]; exact Submodule.smul_mem _ _ hg1_mem
      have hle : LinearMap.ker (Matrix.toLin' (M 1)) ≤ LinearMap.ker (Matrix.toLin' (M 0)) := by
        have hsp : Submodule.span K {g0} = LinearMap.ker (Matrix.toLin' (M 1)) :=
          Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg0_mem))
            (by rw [finrank_span_singleton hg0_ne, hker1_dim])
        rw [← hsp, Submodule.span_le, Set.singleton_subset_iff]; exact hg0_in
      exact hker0_ne1 (Submodule.eq_of_le_of_finrank_eq hle (by rw [hker0_dim, hker1_dim])).symm
  -- Find `g2 ∉ span {g0, g1}` so `(g0, g1, g2)` is a basis of `K^3`!
  have hg2_ex : ∃ g2 : Fin 3 → K, g2 ∉ Submodule.span K (Set.range ![g0, g1]) := by
    by_contra hall; push Not at hall
    have htop : Submodule.span K (Set.range ![g0, g1]) = ⊤ := eq_top_iff.mpr fun v _ => hall v
    have hfr := finrank_span_eq_card hg01_ind
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hfr; omega
  obtain ⟨g2, hg2⟩ := hg2_ex
  let G0 : Matrix (Fin 3) (Fin 3) K := Matrix.of fun p q => ![g0, g1, g2] q p
  have hG0_unit : IsUnit G0.det := by
    have hli : LinearIndependent K ![g0, g1, g2] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h1 : c 0 • g0 + c 1 • g1 + c 2 • g2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hc
      by_cases hc2 : c 2 = 0
      · rw [hc2, zero_smul, add_zero] at h1
        have h01 := Fintype.linearIndependent_iff.mp hg01_ind ![c 0, c 1] (by simpa [Fin.sum_univ_two] using h1)
        intro i; fin_cases i; exact h01 0; exact h01 1; exact hc2
      · exfalso; apply hg2
        have hg2_eq : g2 = (-(c 2)⁻¹ * c 0) • g0 + (-(c 2)⁻¹ * c 1) • g1 := by
          have h2 : c 2 • g2 = -(c 0 • g0 + c 1 • g1) := eq_neg_of_add_eq_zero_right h1
          calc g2 = (c 2)⁻¹ • (c 2 • g2) := by rw [smul_smul, inv_mul_cancel₀ hc2, one_smul]
            _ = (c 2)⁻¹ • (-(c 0 • g0 + c 1 • g1)) := by rw [h2]
            _ = (-(c 2)⁻¹ * c 0) • g0 + (-(c 2)⁻¹ * c 1) • g1 := by
                rw [smul_neg, smul_add, neg_add, smul_smul, smul_smul]; simp [neg_mul]
        rw [hg2_eq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have hinj : Function.Injective (Matrix.toLin' G0) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
      ext k; exact Fintype.linearIndependent_iff.mp hli c (by
        ext p; have hp := congrFun hc p
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, G0, mul_comm] using hp) k
    have hsurj := LinearMap.injective_iff_surjective.mp hinj
    let e := LinearEquiv.ofBijective (Matrix.toLin' G0) ⟨hinj, hsurj⟩
    have hinv : G0 * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
      apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
      exact LinearMap.ext fun x => e.apply_symm_apply x
    have hdet := congrArg Matrix.det hinv; rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  -- Symmetrically on the left (using `Mᵀ`): find `H0` putting `range(M 0) = span{e_0, e_2}` and `range(M 1) = span{e_1, e_2}`!
  have hstrictT : IsStrictlyFull (fun i => (M i)ᵀ) := isStrictlyFull_transpose_of_isStrictlyFull hstrict
  have hrkT : ∀ i : Fin 3, (M i)ᵀ.rank = (M i).rank := fun i => Matrix.rank_transpose (M i)
  have hkerT_dim : ∀ i : Fin 3, Module.finrank K (LinearMap.ker (Matrix.toLin' (M i)ᵀ)) = 3 - (M i).rank := fun i => by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (M i)ᵀ)
    rw [Module.finrank_pi, Fintype.card_fin] at h
    have hr := hrkT i; change (M i)ᵀ.rank + _ = 3 at h; omega
  have hkerT0_dim : Module.finrank K (LinearMap.ker (Matrix.toLin' (M 0)ᵀ)) = 1 := by rw [hkerT_dim 0, hr0]
  have hkerT1_dim : Module.finrank K (LinearMap.ker (Matrix.toLin' (M 1)ᵀ)) = 1 := by rw [hkerT_dim 1, hr1]
  have hkerT0_ne1 : LinearMap.ker (Matrix.toLin' (M 0)ᵀ) ≠ LinearMap.ker (Matrix.toLin' (M 1)ᵀ) := by
    intro heq
    let U := LinearMap.ker (Matrix.toLin' (M 0)ᵀ)
    have hUdim : Module.finrank K U = 1 := hkerT0_dim
    have hbot : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hUdim; omega
    have htop : U ≠ ⊤ := fun h => by rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hUdim; omega
    have hgt := hstrictT.2 U hbot htop
    have himg : imageSpan (fun i => (M i)ᵀ) U ≤ LinearMap.range (Matrix.toLin' (M 2)ᵀ) := by
      unfold imageSpan; rw [iSup_le_iff]; intro i
      match i with
      | 0 => rintro _ ⟨x, hx, rfl⟩; rw [LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem _
      | 1 => rintro _ ⟨x, hx, rfl⟩; dsimp only [U] at hx; rw [heq] at hx; rw [LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem _
      | 2 => rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
    have hle := Submodule.finrank_mono himg
    have hr2T := hrkT 2; change Module.finrank K (imageSpan (fun i => (M i)ᵀ) U) ≤ (M 2)ᵀ.rank at hle
    omega
  obtain ⟨h1, hh1_mem, hh1_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (Matrix.toLin' (M 0)ᵀ))
    (fun h => by rw [h, finrank_bot] at hkerT0_dim; omega)
  obtain ⟨h0, hh0_mem, hh0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (Matrix.toLin' (M 1)ᵀ))
    (fun h => by rw [h, finrank_bot] at hkerT1_dim; omega)
  have hh01_ind : LinearIndependent K ![h0, h1] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h1' : c 0 • h0 + c 1 • h1 = 0 := by simpa [Fin.sum_univ_two] using hc
    by_cases hc0 : c 0 = 0
    · have hc1 : c 1 = 0 := by rw [hc0, zero_smul, zero_add] at h1'; exact (smul_eq_zero.mp h1').resolve_right hh1_ne
      intro i; fin_cases i; exact hc0; exact hc1
    · exfalso
      have hh0_in : h0 ∈ LinearMap.ker (Matrix.toLin' (M 0)ᵀ) := by
        have : h0 = (-(c 0)⁻¹ * c 1) • h1 := by
          have h2 : c 0 • h0 = -(c 1 • h1) := eq_neg_of_add_eq_zero_left h1'
          calc h0 = (c 0)⁻¹ • (c 0 • h0) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
            _ = (c 0)⁻¹ • (-(c 1 • h1)) := by rw [h2]
            _ = (-(c 0)⁻¹ * c 1) • h1 := by rw [smul_neg, smul_smul, ← neg_smul, neg_mul]
        rw [this]; exact Submodule.smul_mem _ _ hh1_mem
      have hle : LinearMap.ker (Matrix.toLin' (M 1)ᵀ) ≤ LinearMap.ker (Matrix.toLin' (M 0)ᵀ) := by
        have hsp : Submodule.span K {h0} = LinearMap.ker (Matrix.toLin' (M 1)ᵀ) :=
          Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hh0_mem))
            (by rw [finrank_span_singleton hh0_ne, hkerT1_dim])
        rw [← hsp, Submodule.span_le, Set.singleton_subset_iff]; exact hh0_in
      exact hkerT0_ne1 (Submodule.eq_of_le_of_finrank_eq hle (by rw [hkerT0_dim, hkerT1_dim])).symm
  have hh2_ex : ∃ h2 : Fin 3 → K, h2 ∉ Submodule.span K (Set.range ![h0, h1]) := by
    by_contra hall; push Not at hall
    have htop : Submodule.span K (Set.range ![h0, h1]) = ⊤ := eq_top_iff.mpr fun v _ => hall v
    have hfr := finrank_span_eq_card hh01_ind
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at hfr; omega
  obtain ⟨h2, hh2⟩ := hh2_ex
  -- Rows of `H0` are `h0, h1, h2` so row 1 of `H0 * M 0` is `h1ᵀ M 0 = 0` and row 0 of `H0 * M 1` is `h0ᵀ M 1 = 0`!
  let H0 : Matrix (Fin 3) (Fin 3) K := Matrix.of ![h0, h1, h2]
  have hH0_unit : IsUnit H0.det := by
    have hli : LinearIndependent K ![h0, h1, h2] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h1' : c 0 • h0 + c 1 • h1 + c 2 • h2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hc
      by_cases hc2 : c 2 = 0
      · rw [hc2, zero_smul, add_zero] at h1'
        have h01 := Fintype.linearIndependent_iff.mp hh01_ind ![c 0, c 1] (by simpa [Fin.sum_univ_two] using h1')
        intro i; fin_cases i; exact h01 0; exact h01 1; exact hc2
      · exfalso; apply hh2
        have hh2_eq : h2 = (-(c 2)⁻¹ * c 0) • h0 + (-(c 2)⁻¹ * c 1) • h1 := by
          have h2' : c 2 • h2 = -(c 0 • h0 + c 1 • h1) := eq_neg_of_add_eq_zero_right h1'
          calc h2 = (c 2)⁻¹ • (c 2 • h2) := by rw [smul_smul, inv_mul_cancel₀ hc2, one_smul]
            _ = (c 2)⁻¹ • (-(c 0 • h0 + c 1 • h1)) := by rw [h2']
            _ = (-(c 2)⁻¹ * c 0) • h0 + (-(c 2)⁻¹ * c 1) • h1 := by
                rw [smul_neg, smul_add, neg_add, smul_smul, smul_smul]; simp [neg_mul]
        rw [hh2_eq]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have hinj : Function.Injective (Matrix.toLin' H0ᵀ) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
      ext k; exact Fintype.linearIndependent_iff.mp hli c (by
        ext p; have hp := congrFun hc p
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, H0, mul_comm] using hp) k
    have hsurj := LinearMap.injective_iff_surjective.mp hinj
    let e := LinearEquiv.ofBijective (Matrix.toLin' H0ᵀ) ⟨hinj, hsurj⟩
    have hinv : H0ᵀ * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
      apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
      exact LinearMap.ext fun x => e.apply_symm_apply x
    have hdet := congrArg Matrix.det hinv; rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  -- Define reduced tuple `N0 i = H0 * M i * G0`!
  let N0 : Fin 3 → Matrix (Fin 3) (Fin 3) K := fun i => H0 * M i * G0
  have hN0_DB : DB N0 = DB M := DB_mul_mul (by omega : 1 ≤ 3) hstrict.1 hH0_unit hG0_unit
  have hN0_strict : IsStrictlyFull N0 := by
    refine ⟨isFull_mul_mul hH0_unit hG0_unit hstrict.1, fun U hbot htop => ?_⟩
    have hH_inj : Function.Injective (Matrix.toLin' H0) := fun x y h => by
      simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH0_unit] using
        congrArg (Matrix.toLin' H0⁻¹) h
    have hG_inj : Function.Injective (Matrix.toLin' G0) := fun x y h => by
      simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG0_unit] using
        congrArg (Matrix.toLin' G0⁻¹) h
    let U' := U.map (Matrix.toLin' G0)
    have hU'_dim : Module.finrank K U' = Module.finrank K U := finrank_map_eq_of_inj hG_inj U
    have himg : imageSpan N0 U = (imageSpan M U').map (Matrix.toLin' H0) := by
      unfold imageSpan; rw [Submodule.map_iSup]; refine iSup_congr fun i => ?_
      ext v; simp only [Submodule.mem_map, Matrix.toLin'_apply, U', N0]
      exact ⟨fun ⟨u, hu, h⟩ => ⟨M i *ᵥ (G0 *ᵥ u), ⟨G0 *ᵥ u, ⟨u, hu, rfl⟩, rfl⟩, by
          rw [← h]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩,
        fun ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, h⟩ => ⟨u, hu, by rw [← h]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩⟩
    rw [himg, finrank_map_eq_of_inj hH_inj, ← hU'_dim]
    exact hstrict.2 U' (fun h => hbot (Submodule.finrank_eq_zero.mp (by rw [← hU'_dim, h, finrank_bot])))
      (fun h => htop (Submodule.eq_top_of_finrank_eq (by rw [← hU'_dim, h, finrank_top])))
  -- Verify zero rows/columns of `N0 0` and `N0 1`!
  have hN0_col1 : ∀ p : Fin 3, N0 0 p 1 = 0 := fun p => by
    have hcol : (M 0 * G0) = Matrix.of fun r q => (M 0 *ᵥ ![g0, g1, g2] q) r := by
      ext r q; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, G0]
    have h0 : M 0 *ᵥ g1 = 0 := hg1_mem
    dsimp only [N0]; rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => by rw [hcol, Matrix.of_apply]; simp [h0]
  have hN0_row1 : ∀ q : Fin 3, N0 0 1 q = 0 := fun q => by
    have hrow : (H0 * M 0) 1 = fun s => ((M 0)ᵀ *ᵥ h1) s := by
      ext s; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, H0, mul_comm]
    have h0 : (M 0)ᵀ *ᵥ h1 = 0 := hh1_mem
    dsimp only [N0]; rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ => by rw [congrFun hrow s, h0]; simp
  have hN1_col0 : ∀ p : Fin 3, N0 1 p 0 = 0 := fun p => by
    have hcol : (M 1 * G0) = Matrix.of fun r q => (M 1 *ᵥ ![g0, g1, g2] q) r := by
      ext r q; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, G0]
    have h0 : M 1 *ᵥ g0 = 0 := hg0_mem
    dsimp only [N0]; rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => by rw [hcol, Matrix.of_apply]; simp [h0]
  have hN1_row0 : ∀ q : Fin 3, N0 1 0 q = 0 := fun q => by
    have hrow : (H0 * M 1) 0 = fun s => ((M 1)ᵀ *ᵥ h0) s := by
      ext s; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, H0, mul_comm]
    have h0 : (M 1)ᵀ *ᵥ h0 = 0 := hh0_mem
    dsimp only [N0]; rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun s _ => by rw [congrFun hrow s, h0]; simp
  -- Ranks of `N0 i` equal ranks of `M i`!
  have hN0_rk : ∀ i : Fin 3, (N0 i).rank = (M i).rank := fun i => by
    have hH_inj : Function.Injective (Matrix.toLin' H0) := fun x y h => by
      simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH0_unit] using
        congrArg (Matrix.toLin' H0⁻¹) h
    have hG_surj : Function.Surjective (Matrix.toLin' G0) := fun y =>
      ⟨G0⁻¹ *ᵥ y, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG0_unit]⟩
    change Module.finrank K (LinearMap.range (Matrix.toLin' (H0 * M i * G0))) = _
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.range_comp, LinearMap.range_eq_top.mpr hG_surj,
      Submodule.map_top, LinearMap.range_comp, finrank_map_eq_of_inj hH_inj]; rfl
  -- At least one of `N0 0 0 0 ≠ 0` or `N0 1 1 1 ≠ 0` by strict fullness on `span {e_0, e_1}`!
  have hdiag_or : N0 0 0 0 ≠ 0 ∨ N0 1 1 1 ≠ 0 := by
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨h00, h11⟩
    let U01 : Submodule K (Fin 3 → K) := Submodule.span K {(Pi.single 0 1 : Fin 3 → K), (Pi.single 1 1 : Fin 3 → K)}
    have hU01_dim : Module.finrank K U01 = 2 := by
      have hli : LinearIndependent K ![(Pi.single 0 1 : Fin 3 → K), (Pi.single 1 1 : Fin 3 → K)] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have h0 := congrFun hc 0; have h1 := congrFun hc 1
        simp [Fin.sum_univ_two, Pi.single_apply] at h0 h1
        intro k; fin_cases k; exact h0; exact h1
      have hset : ({(Pi.single 0 1 : Fin 3 → K), (Pi.single 1 1 : Fin 3 → K)} : Set (Fin 3 → K)) =
          Set.range ![(Pi.single 0 1 : Fin 3 → K), (Pi.single 1 1 : Fin 3 → K)] := by
        ext x; simp [Fin.exists_fin_two, eq_comm]; tauto
      have hsub : U01 = Submodule.span K (Set.range ![(Pi.single 0 1 : Fin 3 → K), (Pi.single 1 1 : Fin 3 → K)]) :=
        congrArg (Submodule.span K) hset
      exact (congrArg (fun S : Submodule K (Fin 3 → K) => Module.finrank K S) hsub).trans
        (by rw [finrank_span_eq_card hli, Fintype.card_fin])
    have hgt := hN0_strict.2 U01
      (fun h => by rw [h, finrank_bot] at hU01_dim; omega)
      (fun h => by rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hU01_dim; omega)
    have himg : imageSpan N0 U01 ≤ Submodule.span K {(Pi.single 2 1 : Fin 3 → K)} ⊔ LinearMap.range (Matrix.toLin' (N0 2)) := by
      unfold imageSpan; rw [iSup_le_iff]; intro i; fin_cases i
      · rw [Submodule.map_span_le]; rintro _ (rfl | rfl)
        · have hv : N0 0 *ᵥ (Pi.single 0 1 : Fin 3 → K) = N0 0 2 0 • (Pi.single 2 1 : Fin 3 → K) := by
            ext p; fin_cases p <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply, h00, hN0_row1]
          change N0 0 *ᵥ (Pi.single 0 1 : Fin 3 → K) ∈ _; rw [hv]
          exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        · have hv : N0 0 *ᵥ (Pi.single 1 1 : Fin 3 → K) = 0 := by
            ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hN0_col1]
          change N0 0 *ᵥ (Pi.single 1 1 : Fin 3 → K) ∈ _; rw [hv]; exact Submodule.zero_mem _
      · rw [Submodule.map_span_le]; rintro _ (rfl | rfl)
        · have hv : N0 1 *ᵥ (Pi.single 0 1 : Fin 3 → K) = 0 := by
            ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hN1_col0]
          change N0 1 *ᵥ (Pi.single 0 1 : Fin 3 → K) ∈ _; rw [hv]; exact Submodule.zero_mem _
        · have hv : N0 1 *ᵥ (Pi.single 1 1 : Fin 3 → K) = N0 1 2 1 • (Pi.single 2 1 : Fin 3 → K) := by
            ext p; fin_cases p <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply, h11, hN1_row0]
          change N0 1 *ᵥ (Pi.single 1 1 : Fin 3 → K) ∈ _; rw [hv]
          exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      · rintro _ ⟨x, _, rfl⟩; exact Submodule.mem_sup_right ⟨x, rfl⟩
    have hle := Submodule.finrank_mono himg
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span K {(Pi.single 2 1 : Fin 3 → K)}) (LinearMap.range (Matrix.toLin' (N0 2)))
    have hsp1 : Module.finrank K (Submodule.span K {(Pi.single 2 1 : Fin 3 → K)}) = 1 :=
      finrank_span_singleton (fun h => by have := congrFun h 2; simp at this)
    have hrk2 : Module.finrank K (LinearMap.range (Matrix.toLin' (N0 2))) = 1 := by
      change (N0 2).rank = 1; rw [hN0_rk 2, hr2]
    omega
  -- Reduce WLOG to `N` with the SAME properties AND `N 0 0 0 ≠ 0` (by swapping `0 ↔ 1` if needed)!
  suffices hmain : ∀ N : Fin 3 → Matrix (Fin 3) (Fin 3) K,
      IsStrictlyFull N → (N 0).rank = 2 → (N 1).rank = 2 → (N 2).rank = 1 →
      (∀ p, N 0 p 1 = 0) → (∀ q, N 0 1 q = 0) →
      (∀ p, N 1 p 0 = 0) → (∀ q, N 1 0 q = 0) →
      N 0 0 0 ≠ 0 → (1 / 2 : ℝ) * Real.log (3 * Real.sqrt 6) ≤ DB N by
    rw [← hN0_DB]
    rcases hdiag_or with h00 | h11
    · exact hmain N0 hN0_strict (by rw [hN0_rk 0, hr0]) (by rw [hN0_rk 1, hr1]) (by rw [hN0_rk 2, hr2])
        hN0_col1 hN0_row1 hN1_col0 hN1_row0 h00
    · -- Swap indices `0 ↔ 1` both in the tuple and on rows/cols via `S01`!
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      let S01 : Matrix (Fin 3) (Fin 3) K := Matrix.of fun p q => if σ p = q then 1 else 0
      have hS01_u : IsUnit S01.det := by
        have h1 : S01 = (1 : Matrix (Fin 3) (Fin 3) K).submatrix σ id := by ext p q; simp [S01, Matrix.one_apply]
        rw [h1, Matrix.det_permute, Matrix.det_one, mul_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      let N1 : Fin 3 → Matrix (Fin 3) (Fin 3) K := fun i => S01 * N0 (σ i) * S01
      have hN1_apply : ∀ i p q, N1 i p q = N0 (σ i) (σ p) (σ q) := fun i p q => by
        dsimp only [N1, S01]
        rw [Matrix.mul_apply, Finset.sum_eq_single (σ q)]
        · rw [Matrix.mul_apply, Finset.sum_eq_single (σ p)]
          · simp [σ]
          · intro r _ hr; simp [Ne.symm hr]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro s _ hs; simp [σ, Equiv.swap_apply_eq_iff, hs]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hN1_DB : DB N1 = DB N0 := by
        have h1 := DB_mul_mul (by omega : 1 ≤ 3) (isStrictlyFull_comp_equiv hN0_strict σ).1 hS01_u hS01_u
        exact h1.trans (DB_comp_equiv N0 σ)
      have hN1_strict : IsStrictlyFull N1 := by
        have hs0 := isStrictlyFull_comp_equiv hN0_strict σ
        refine ⟨isFull_mul_mul hS01_u hS01_u hs0.1, fun U hbot htop => ?_⟩
        have hS_inj : Function.Injective (Matrix.toLin' S01) := fun x y h => by
          simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS01_u] using
            congrArg (Matrix.toLin' S01⁻¹) h
        let U' := U.map (Matrix.toLin' S01)
        have hU'_dim : Module.finrank K U' = Module.finrank K U := finrank_map_eq_of_inj hS_inj U
        have himg : imageSpan N1 U = (imageSpan (N0 ∘ σ) U').map (Matrix.toLin' S01) := by
          unfold imageSpan; rw [Submodule.map_iSup]; refine iSup_congr fun i => ?_
          ext v; simp only [Submodule.mem_map, Matrix.toLin'_apply, U', N1, Function.comp_apply]
          exact ⟨fun ⟨u, hu, h⟩ => ⟨N0 (σ i) *ᵥ (S01 *ᵥ u), ⟨S01 *ᵥ u, ⟨u, hu, rfl⟩, rfl⟩, by
              rw [← h]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩,
            fun ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, h⟩ => ⟨u, hu, by rw [← h]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩⟩
        rw [himg, finrank_map_eq_of_inj hS_inj, ← hU'_dim]
        exact hs0.2 U' (fun h => hbot (Submodule.finrank_eq_zero.mp (by rw [← hU'_dim, h, finrank_bot])))
          (fun h => htop (Submodule.eq_top_of_finrank_eq (by rw [← hU'_dim, h, finrank_top])))
      have hN1_rk : ∀ i, (N1 i).rank = (N0 (σ i)).rank := fun i => by
        have hS_inj : Function.Injective (Matrix.toLin' S01) := fun x y h => by
          simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS01_u] using
            congrArg (Matrix.toLin' S01⁻¹) h
        have hS_surj : Function.Surjective (Matrix.toLin' S01) := fun y =>
          ⟨S01⁻¹ *ᵥ y, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS01_u]⟩
        change Module.finrank K (LinearMap.range (Matrix.toLin' (S01 * N0 (σ i) * S01))) = _
        rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.range_comp, LinearMap.range_eq_top.mpr hS_surj,
          Submodule.map_top, LinearMap.range_comp, finrank_map_eq_of_inj hS_inj]; rfl
      rw [← hN1_DB]
      exact hmain N1 hN1_strict
        (by rw [hN1_rk 0]; simp [σ, hN0_rk, hr1])
        (by rw [hN1_rk 1]; simp [σ, hN0_rk, hr0])
        (by rw [hN1_rk 2]; simp [σ, Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1), hN0_rk, hr2])
        (fun p => by rw [hN1_apply]; simp [σ, hN1_col0])
        (fun q => by rw [hN1_apply]; simp [σ, hN1_row0])
        (fun p => by rw [hN1_apply]; simp [σ, hN0_col1])
        (fun q => by rw [hN1_apply]; simp [σ, hN0_row1])
        (by rw [hN1_apply]; simpa [σ] using h11)
  -- Now prove `hmain` for the normalized `(2, 2, 1)` tuple `N`!
  intro N hN_strict hNr0 hNr1 hNr2 hN0c hN0r hN1c hN1r hN00
  -- Factor `N 2 = u * vᵀ`!
  have hN2_ne : N 2 ≠ 0 := fun h0 => by rw [h0, Matrix.rank_zero] at hNr2; omega
  obtain ⟨u, v, hN2_fac⟩ : ∃ u v : Fin 3 → K, N 2 = Matrix.of fun p q => u p * v q := by
    have hex : ∃ q0 : Fin 3, (fun p => N 2 p q0) ≠ 0 := by
      by_contra hall; push Not at hall; exact hN2_ne (by ext p q; exact congrFun (hall q) p)
    obtain ⟨q0, hq0⟩ := hex
    let u : Fin 3 → K := fun p => N 2 p q0
    have hu_mem : u ∈ LinearMap.range (Matrix.toLin' (N 2)) :=
      ⟨Pi.single q0 1, by ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply, u]⟩
    have hsp : Submodule.span K {u} = LinearMap.range (Matrix.toLin' (N 2)) :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
        (by rw [finrank_span_singleton hq0]; exact hNr2.symm)
    have hcol_mem : ∀ q : Fin 3, ∃ c : K, (fun p => N 2 p q) = c • u := fun q => by
      have hm : (fun p => N 2 p q) ∈ Submodule.span K {u} := by
        rw [hsp]; exact ⟨Pi.single q 1, by ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
      exact ⟨c, hc.symm⟩
    choose v hv using hcol_mem
    exact ⟨u, v, by ext p q; simpa [mul_comm] using congrFun (hv q) p⟩
  -- Check `u 0, u 1, v 0, v 1 ≠ 0` and the 2×2 minors `det0, det1 ≠ 0`!
  have hv1_ne : v 1 ≠ 0 := by
    intro hv1
    let U1 : Submodule K (Fin 3 → K) := Submodule.span K {Pi.single (1 : Fin 3) (1 : K)}
    have hU1_dim : Module.finrank K U1 = 1 := finrank_span_singleton (fun h => by have := congrFun h 1; simp at this)
    have hgt := hN_strict.2 U1 (fun h => by rw [h, finrank_bot] at hU1_dim; omega)
      (fun h => by rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hU1_dim; omega)
    have himg : imageSpan N U1 ≤ U1.map (Matrix.toLin' (N 1)) := by
      unfold imageSpan; rw [iSup_le_iff]; intro i; fin_cases i
      · rw [Submodule.map_span_le]; rintro _ rfl
        have h0 : N 0 *ᵥ Pi.single 1 (1 : K) = 0 := by ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hN0c]
        change N 0 *ᵥ Pi.single 1 (1 : K) ∈ _; rw [h0]; exact Submodule.zero_mem _
      · exact le_rfl
      · rw [Submodule.map_span_le]; rintro _ rfl
        have h0 : N 2 *ᵥ Pi.single 1 (1 : K) = 0 := by
          ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hN2_fac, hv1]
        change N 2 *ᵥ Pi.single 1 (1 : K) ∈ _; rw [h0]; exact Submodule.zero_mem _
    have hle := (Submodule.finrank_mono himg).trans (Submodule.finrank_map_le _ _)
    omega
  have hv0_ne : v 0 ≠ 0 := by
    intro hv0
    let U0 : Submodule K (Fin 3 → K) := Submodule.span K {Pi.single (0 : Fin 3) (1 : K)}
    have hU0_dim : Module.finrank K U0 = 1 := finrank_span_singleton (fun h => by have := congrFun h 0; simp at this)
    have hgt := hN_strict.2 U0 (fun h => by rw [h, finrank_bot] at hU0_dim; omega)
      (fun h => by rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hU0_dim; omega)
    have himg : imageSpan N U0 ≤ U0.map (Matrix.toLin' (N 0)) := by
      unfold imageSpan; rw [iSup_le_iff]; intro i; fin_cases i
      · exact le_rfl
      · rw [Submodule.map_span_le]; rintro _ rfl
        have h0 : N 1 *ᵥ Pi.single 0 (1 : K) = 0 := by ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hN1c]
        change N 1 *ᵥ Pi.single 0 (1 : K) ∈ _; rw [h0]; exact Submodule.zero_mem _
      · rw [Submodule.map_span_le]; rintro _ rfl
        have h0 : N 2 *ᵥ Pi.single 0 (1 : K) = 0 := by
          ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hN2_fac, hv0]
        change N 2 *ᵥ Pi.single 0 (1 : K) ∈ _; rw [h0]; exact Submodule.zero_mem _
    have hle := (Submodule.finrank_mono himg).trans (Submodule.finrank_map_le _ _)
    omega
  have hNT_strict : IsStrictlyFull (fun i => (N i)ᵀ) := isStrictlyFull_transpose_of_isStrictlyFull hN_strict
  have hu1_ne : u 1 ≠ 0 := by
    intro hu1
    let U1 : Submodule K (Fin 3 → K) := Submodule.span K {Pi.single (1 : Fin 3) (1 : K)}
    have hU1_dim : Module.finrank K U1 = 1 := finrank_span_singleton (fun h => by have := congrFun h 1; simp at this)
    have hgt := hNT_strict.2 U1 (fun h => by rw [h, finrank_bot] at hU1_dim; omega)
      (fun h => by rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hU1_dim; omega)
    have himg : imageSpan (fun i => (N i)ᵀ) U1 ≤ U1.map (Matrix.toLin' (N 1)ᵀ) := by
      unfold imageSpan; rw [iSup_le_iff]; intro i; fin_cases i
      · rw [Submodule.map_span_le]; rintro _ rfl
        have h0 : (N 0)ᵀ *ᵥ Pi.single 1 (1 : K) = 0 := by ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hN0r]
        change (N 0)ᵀ *ᵥ Pi.single 1 (1 : K) ∈ _; rw [h0]; exact Submodule.zero_mem _
      · exact le_rfl
      · rw [Submodule.map_span_le]; rintro _ rfl
        have h0 : (N 2)ᵀ *ᵥ Pi.single 1 (1 : K) = 0 := by
          ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hN2_fac, hu1]
        change (N 2)ᵀ *ᵥ Pi.single 1 (1 : K) ∈ _; rw [h0]; exact Submodule.zero_mem _
    have hle := (Submodule.finrank_mono himg).trans (Submodule.finrank_map_le _ _)
    omega
  have hu0_ne : u 0 ≠ 0 := by
    intro hu0
    let U0 : Submodule K (Fin 3 → K) := Submodule.span K {Pi.single (0 : Fin 3) (1 : K)}
    have hU0_dim : Module.finrank K U0 = 1 := finrank_span_singleton (fun h => by have := congrFun h 0; simp at this)
    have hgt := hNT_strict.2 U0 (fun h => by rw [h, finrank_bot] at hU0_dim; omega)
      (fun h => by rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hU0_dim; omega)
    have himg : imageSpan (fun i => (N i)ᵀ) U0 ≤ U0.map (Matrix.toLin' (N 0)ᵀ) := by
      unfold imageSpan; rw [iSup_le_iff]; intro i; fin_cases i
      · exact le_rfl
      · rw [Submodule.map_span_le]; rintro _ rfl
        have h0 : (N 1)ᵀ *ᵥ Pi.single 0 (1 : K) = 0 := by ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hN1r]
        change (N 1)ᵀ *ᵥ Pi.single 0 (1 : K) ∈ _; rw [h0]; exact Submodule.zero_mem _
      · rw [Submodule.map_span_le]; rintro _ rfl
        have h0 : (N 2)ᵀ *ᵥ Pi.single 0 (1 : K) = 0 := by
          ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hN2_fac, hu0]
        change (N 2)ᵀ *ᵥ Pi.single 0 (1 : K) ∈ _; rw [h0]; exact Submodule.zero_mem _
    have hle := (Submodule.finrank_mono himg).trans (Submodule.finrank_map_le _ _)
    omega
  let det0 : K := N 0 0 0 * N 0 2 2 - N 0 0 2 * N 0 2 0
  let det1 : K := N 1 1 1 * N 1 2 2 - N 1 1 2 * N 1 2 1
  have hdet0_ne : det0 ≠ 0 := by
    intro h0
    let A0 : Matrix (Fin 2) (Fin 2) K := !![N 0 0 0, N 0 0 2; N 0 2 0, N 0 2 2]
    have hA0_det : A0.det = 0 := by simpa [A0, det0, Matrix.det_fin_two] using h0
    have hnot_inj : ¬ Function.Injective (Matrix.toLin' A0) := by
      intro hinj
      have hsurj := LinearMap.injective_iff_surjective.mp hinj
      let e := LinearEquiv.ofBijective (Matrix.toLin' A0) ⟨hinj, hsurj⟩
      have hinv : A0 * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
        apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
        exact LinearMap.ext fun x => e.apply_symm_apply x
      have hd := congrArg Matrix.det hinv; rw [Matrix.det_mul, hA0_det, zero_mul, Matrix.det_one] at hd
      exact zero_ne_one hd
    have hker_ne : LinearMap.ker (Matrix.toLin' A0) ≠ ⊥ := fun h => hnot_inj (LinearMap.ker_eq_bot.mp h)
    obtain ⟨z, hz, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let w0 : Fin 3 → K := ![z 0, 0, z 1]
    have hw0_ker : w0 ∈ LinearMap.ker (Matrix.toLin' (N 0)) := by
      rw [LinearMap.mem_ker]; ext p; fin_cases p
      · have h := congrFun hz 0; simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_two, A0, w0, hN0c] using h
      · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hN0r]
      · have h := congrFun hz 1; simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_two, A0, w0, hN0c] using h
    have he1_ker : Pi.single (1 : Fin 3) (1 : K) ∈ LinearMap.ker (Matrix.toLin' (N 0)) := by
      rw [LinearMap.mem_ker]; ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply, hN0c]
    have hli : LinearIndependent K ![w0, Pi.single (1 : Fin 3) (1 : K)] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h1 := congrFun hc 1; simp [Fin.sum_univ_two, w0, Pi.single_apply] at h1
      have hc0 : c 0 = 0 := by
        have h0' : c 0 • w0 = 0 := by simpa [Fin.sum_univ_two, h1] using hc
        exact (smul_eq_zero.mp h0').resolve_right (fun hw => hz_ne (by
          ext i; fin_cases i
          · exact congrFun hw 0
          · exact congrFun hw 2))
      intro i; fin_cases i; exact hc0; exact h1
    have hge2 : 2 ≤ Module.finrank K (LinearMap.ker (Matrix.toLin' (N 0))) := by
      have hsub : Submodule.span K (Set.range ![w0, Pi.single (1 : Fin 3) (1 : K)]) ≤ LinearMap.ker (Matrix.toLin' (N 0)) := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k; exact hw0_ker; exact he1_ker
      have := Submodule.finrank_mono hsub; rwa [finrank_span_eq_card hli, Fintype.card_fin] at this
    have hrt := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (N 0))
    rw [Module.finrank_pi, Fintype.card_fin] at hrt; change (N 0).rank + _ = 3 at hrt; omega
  have hdet1_ne : det1 ≠ 0 := by
    intro h0
    let A1 : Matrix (Fin 2) (Fin 2) K := !![N 1 1 1, N 1 1 2; N 1 2 1, N 1 2 2]
    have hA1_det : A1.det = 0 := by simpa [A1, det1, Matrix.det_fin_two] using h0
    have hnot_inj : ¬ Function.Injective (Matrix.toLin' A1) := by
      intro hinj
      have hsurj := LinearMap.injective_iff_surjective.mp hinj
      let e := LinearEquiv.ofBijective (Matrix.toLin' A1) ⟨hinj, hsurj⟩
      have hinv : A1 * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
        apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
        exact LinearMap.ext fun x => e.apply_symm_apply x
      have hd := congrArg Matrix.det hinv; rw [Matrix.det_mul, hA1_det, zero_mul, Matrix.det_one] at hd
      exact zero_ne_one hd
    have hker_ne : LinearMap.ker (Matrix.toLin' A1) ≠ ⊥ := fun h => hnot_inj (LinearMap.ker_eq_bot.mp h)
    obtain ⟨z, hz, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let w1 : Fin 3 → K := ![0, z 0, z 1]
    have hw1_ker : w1 ∈ LinearMap.ker (Matrix.toLin' (N 1)) := by
      rw [LinearMap.mem_ker]; ext p; fin_cases p
      · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hN1r]
      · have h := congrFun hz 0; simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_two, A1, w1, hN1c] using h
      · have h := congrFun hz 1; simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_two, A1, w1, hN1c] using h
    have he0_ker : Pi.single (0 : Fin 3) (1 : K) ∈ LinearMap.ker (Matrix.toLin' (N 1)) := by
      rw [LinearMap.mem_ker]; ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply, hN1c]
    have hli : LinearIndependent K ![w1, Pi.single (0 : Fin 3) (1 : K)] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0' := congrFun hc 0; simp [Fin.sum_univ_two, w1, Pi.single_apply] at h0'
      have hc0 : c 0 = 0 := by
        have h0'' : c 0 • w1 = 0 := by simpa [Fin.sum_univ_two, h0'] using hc
        exact (smul_eq_zero.mp h0'').resolve_right (fun hw => hz_ne (by
          ext i; fin_cases i
          · exact congrFun hw 1
          · exact congrFun hw 2))
      intro i; fin_cases i; exact hc0; exact h0'
    have hge2 : 2 ≤ Module.finrank K (LinearMap.ker (Matrix.toLin' (N 1))) := by
      have hsub : Submodule.span K (Set.range ![w1, Pi.single (0 : Fin 3) (1 : K)]) ≤ LinearMap.ker (Matrix.toLin' (N 1)) := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k; exact hw1_ker; exact he0_ker
      have := Submodule.finrank_mono hsub; rwa [finrank_span_eq_card hli, Fintype.card_fin] at this
    have hrt := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (N 1))
    rw [Module.finrank_pi, Fintype.card_fin] at hrt; change (N 1).rank + _ = 3 at hrt; omega
  -- Step 2: Compute the three nonzero determinant coefficients `c201, c021, c120` of `detPencil3 N`!
  let α201 : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 2 1
  let α021 : Fin 3 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 2 1
  let α120 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
  have hc201_eq : (detPencil3 N).coeff α201 = det0 * u 1 * v 1 := by
    -- Specialize `X 1 ↦ 0` to compare with `detPencil3 ![N 0, N 2]`!
    let φ : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 2) K :=
      MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, 0, MvPolynomial.X 1]
    have hφ_det : φ (detPencil3 N) = detPencil3 ![N 0, N 2] := by
      unfold detPencil3
      have h1 := RingHom.map_det φ (∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) K) • (N i).map MvPolynomial.C)
      rw [h1]; congr 1; ext p q
      simp [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Fin.sum_univ_three, Fin.sum_univ_two, map_sum]
    have hφ_coeff : (φ (detPencil3 N)).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = (detPencil3 N).coeff α201 := by
      conv_lhs => rw [MvPolynomial.as_sum (detPencil3 N), map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single α201]
      · simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three, α201, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
          add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, mul_one, pow_one]
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 2 * MvPolynomial.X 1 =
          MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 by
            simp only [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro γ _ hne
        simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        by_cases hγ1 : γ 1 = 0
        · rw [hγ1, pow_zero, mul_one,
            show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ γ 0 * MvPolynomial.X 1 ^ γ 2 =
              MvPolynomial.monomial (Finsupp.single 0 (γ 0) + Finsupp.single 1 (γ 2)) 1 by
                simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial],
            MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
          intro heq; apply hne; ext i
          have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) heq
          have h2 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) heq
          fin_cases i <;> simp [α201] at h0 h2 ⊢ <;> omega
        · simp [zero_pow hγ1]
      · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [← hφ_coeff, hφ_det]
    -- Compute `(detPencil3 ![N 0, N 2]).coeff (single 0 2 + single 1 1)` directly via `Matrix.det_fin_three`!
    let S : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) K) :=
      ∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) K) • (![N 0, N 2] i).map (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)
    have hS : ∀ r c : Fin 3, S r c =
        MvPolynomial.C (N 0 r c) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) +
        MvPolynomial.C (N 2 r c) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) := fun r c => by
      simp [S, Fin.sum_univ_two]; ring
    change (S.det).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = _
    rw [Matrix.det_fin_three]
    have hprod : ∀ r1 c1 r2 c2 r3 c3 : Fin 3,
        (S r1 c1 * S r2 c2 * S r3 c3).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) =
          N 0 r1 c1 * N 0 r2 c2 * N 2 r3 c3 + N 0 r1 c1 * N 2 r2 c2 * N 0 r3 c3 + N 2 r1 c1 * N 0 r2 c2 * N 0 r3 c3 := by
      intro r1 c1 r2 c2 r3 c3; rw [hS, hS, hS]
      let β := Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1
      have h000 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 0).coeff β = 0 := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 0 =
          MvPolynomial.monomial (Finsupp.single 0 3) 1 by simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_neg]; intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [β] at this
      have h111 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1).coeff β = 0 := by
        rw [show (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1 =
          MvPolynomial.monomial (Finsupp.single 1 3) 1 by simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_neg]; intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [β] at this
      have h011 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1).coeff β = 0 := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1 =
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 by simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_neg]; intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [β] at this
      have h001 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 1).coeff β = 1 := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 1 =
          MvPolynomial.monomial β 1 by simp only [β, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_pos rfl]
      have hexp :
          (MvPolynomial.C (N 0 r1 c1) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) + MvPolynomial.C (N 2 r1 c1) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) *
          (MvPolynomial.C (N 0 r2 c2) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) + MvPolynomial.C (N 2 r2 c2) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) *
          (MvPolynomial.C (N 0 r3 c3) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) + MvPolynomial.C (N 2 r3 c3) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) =
          MvPolynomial.C (N 0 r1 c1 * N 0 r2 c2 * N 0 r3 c3) * ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 0) +
          MvPolynomial.C (N 0 r1 c1 * N 0 r2 c2 * N 2 r3 c3 + N 0 r1 c1 * N 2 r2 c2 * N 0 r3 c3 + N 2 r1 c1 * N 0 r2 c2 * N 0 r3 c3) *
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.C (N 0 r1 c1 * N 2 r2 c2 * N 2 r3 c3 + N 2 r1 c1 * N 0 r2 c2 * N 2 r3 c3 + N 2 r1 c1 * N 2 r2 c2 * N 0 r3 c3) *
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1) +
          MvPolynomial.C (N 2 r1 c1 * N 2 r2 c2 * N 2 r3 c3) * ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1) := by
        simp only [map_add, map_mul]; ring
      rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        h000, h001, h011, h111]; ring
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, hprod, hN0c, hN0r, hN2_fac, Matrix.of_apply, det0]
    ring
  have hc021_eq : (detPencil3 N).coeff α021 = det1 * u 0 * v 0 := by
    let φ : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 2) K :=
      MvPolynomial.eval₂Hom MvPolynomial.C ![0, MvPolynomial.X 0, MvPolynomial.X 1]
    have hφ_det : φ (detPencil3 N) = detPencil3 ![N 1, N 2] := by
      unfold detPencil3
      have h1 := RingHom.map_det φ (∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) K) • (N i).map MvPolynomial.C)
      rw [h1]; congr 1; ext p q
      simp [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Fin.sum_univ_three, Fin.sum_univ_two, map_sum]
    have hφ_coeff : (φ (detPencil3 N)).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = (detPencil3 N).coeff α021 := by
      conv_lhs => rw [MvPolynomial.as_sum (detPencil3 N), map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single α021]
      · simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three, α021, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
          add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, one_mul, pow_one]
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 2 * MvPolynomial.X 1 =
          MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 by
            simp only [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro γ _ hne
        simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        by_cases hγ0 : γ 0 = 0
        · rw [hγ0, pow_zero, one_mul,
            show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ γ 1 * MvPolynomial.X 1 ^ γ 2 =
              MvPolynomial.monomial (Finsupp.single 0 (γ 1) + Finsupp.single 1 (γ 2)) 1 by
                simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial],
            MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
          intro heq; apply hne; ext i
          have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) heq
          have h2 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) heq
          fin_cases i <;> simp [α021] at h0 h2 ⊢ <;> omega
        · simp [zero_pow hγ0]
      · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [← hφ_coeff, hφ_det]
    let S : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) K) :=
      ∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) K) • (![N 1, N 2] i).map (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)
    have hS : ∀ r c : Fin 3, S r c =
        MvPolynomial.C (N 1 r c) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) +
        MvPolynomial.C (N 2 r c) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) := fun r c => by
      simp [S, Fin.sum_univ_two]; ring
    change (S.det).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = _
    rw [Matrix.det_fin_three]
    have hprod : ∀ r1 c1 r2 c2 r3 c3 : Fin 3,
        (S r1 c1 * S r2 c2 * S r3 c3).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) =
          N 1 r1 c1 * N 1 r2 c2 * N 2 r3 c3 + N 1 r1 c1 * N 2 r2 c2 * N 1 r3 c3 + N 2 r1 c1 * N 1 r2 c2 * N 1 r3 c3 := by
      intro r1 c1 r2 c2 r3 c3; rw [hS, hS, hS]
      let β := Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1
      have h000 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 0).coeff β = 0 := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 0 =
          MvPolynomial.monomial (Finsupp.single 0 3) 1 by simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_neg]; intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [β] at this
      have h111 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1).coeff β = 0 := by
        rw [show (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1 =
          MvPolynomial.monomial (Finsupp.single 1 3) 1 by simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_neg]; intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [β] at this
      have h011 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1).coeff β = 0 := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1 =
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 by simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_neg]; intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [β] at this
      have h001 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 1).coeff β = 1 := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 1 =
          MvPolynomial.monomial β 1 by simp only [β, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_pos rfl]
      have hexp :
          (MvPolynomial.C (N 1 r1 c1) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) + MvPolynomial.C (N 2 r1 c1) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) *
          (MvPolynomial.C (N 1 r2 c2) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) + MvPolynomial.C (N 2 r2 c2) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) *
          (MvPolynomial.C (N 1 r3 c3) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) + MvPolynomial.C (N 2 r3 c3) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) =
          MvPolynomial.C (N 1 r1 c1 * N 1 r2 c2 * N 1 r3 c3) * ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 0) +
          MvPolynomial.C (N 1 r1 c1 * N 1 r2 c2 * N 2 r3 c3 + N 1 r1 c1 * N 2 r2 c2 * N 1 r3 c3 + N 2 r1 c1 * N 1 r2 c2 * N 1 r3 c3) *
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.C (N 1 r1 c1 * N 2 r2 c2 * N 2 r3 c3 + N 2 r1 c1 * N 1 r2 c2 * N 2 r3 c3 + N 2 r1 c1 * N 2 r2 c2 * N 1 r3 c3) *
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1) +
          MvPolynomial.C (N 2 r1 c1 * N 2 r2 c2 * N 2 r3 c3) * ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1) := by
        simp only [map_add, map_mul]; ring
      rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        h000, h001, h011, h111]; ring
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, hprod, hN1c, hN1r, hN2_fac, Matrix.of_apply, det1]
    ring
  have hc120_eq : (detPencil3 N).coeff α120 = N 0 0 0 * det1 := by
    let φ : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 2) K :=
      MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, 0]
    have hφ_det : φ (detPencil3 N) = detPencil3 ![N 0, N 1] := by
      unfold detPencil3
      have h1 := RingHom.map_det φ (∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) K) • (N i).map MvPolynomial.C)
      rw [h1]; congr 1; ext p q
      simp [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Fin.sum_univ_three, Fin.sum_univ_two, map_sum]
    have hφ_coeff : (φ (detPencil3 N)).coeff (Finsupp.single 0 1 + Finsupp.single 1 2) = (detPencil3 N).coeff α120 := by
      conv_lhs => rw [MvPolynomial.as_sum (detPencil3 N), map_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single α120]
      · simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three, α120, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
          add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, mul_one, pow_one]
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 ^ 2 =
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 by
            simp only [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc, ← Finsupp.single_add],
          MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro γ _ hne
        simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        by_cases hγ2 : γ 2 = 0
        · rw [hγ2, pow_zero, mul_one,
            show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ γ 0 * MvPolynomial.X 1 ^ γ 1 =
              MvPolynomial.monomial (Finsupp.single 0 (γ 0) + Finsupp.single 1 (γ 1)) 1 by
                simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial],
            MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
          intro heq; apply hne; ext i
          have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) heq
          have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) heq
          fin_cases i <;> simp [α120] at h0 h1 ⊢ <;> omega
        · simp [zero_pow hγ2]
      · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [← hφ_coeff, hφ_det]
    let S : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) K) :=
      ∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) K) • (![N 0, N 1] i).map (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)
    have hS : ∀ r c : Fin 3, S r c =
        MvPolynomial.C (N 0 r c) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) +
        MvPolynomial.C (N 1 r c) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) := fun r c => by
      simp [S, Fin.sum_univ_two]; ring
    change (S.det).coeff (Finsupp.single 0 1 + Finsupp.single 1 2) = _
    rw [Matrix.det_fin_three]
    have hprod : ∀ r1 c1 r2 c2 r3 c3 : Fin 3,
        (S r1 c1 * S r2 c2 * S r3 c3).coeff (Finsupp.single 0 1 + Finsupp.single 1 2) =
          N 0 r1 c1 * N 1 r2 c2 * N 1 r3 c3 + N 1 r1 c1 * N 0 r2 c2 * N 1 r3 c3 + N 1 r1 c1 * N 1 r2 c2 * N 0 r3 c3 := by
      intro r1 c1 r2 c2 r3 c3; rw [hS, hS, hS]
      let β := Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 2
      have h000 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 0).coeff β = 0 := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 0 =
          MvPolynomial.monomial (Finsupp.single 0 3) 1 by simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_neg]; intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [β] at this
      have h111 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1).coeff β = 0 := by
        rw [show (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1 =
          MvPolynomial.monomial (Finsupp.single 1 3) 1 by simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_neg]; intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [β] at this
      have h001 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 1).coeff β = 0 := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 1 =
          MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 by simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_neg]; intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [β] at this
      have h011 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1).coeff β = 1 := by
        rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1 =
          MvPolynomial.monomial β 1 by simp only [β, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc, ← Finsupp.single_add],
          MvPolynomial.coeff_monomial, if_pos rfl]
      have hexp :
          (MvPolynomial.C (N 0 r1 c1) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) + MvPolynomial.C (N 1 r1 c1) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) *
          (MvPolynomial.C (N 0 r2 c2) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) + MvPolynomial.C (N 1 r2 c2) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) *
          (MvPolynomial.C (N 0 r3 c3) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) + MvPolynomial.C (N 1 r3 c3) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) =
          MvPolynomial.C (N 0 r1 c1 * N 0 r2 c2 * N 0 r3 c3) * ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 0) +
          MvPolynomial.C (N 0 r1 c1 * N 0 r2 c2 * N 1 r3 c3 + N 0 r1 c1 * N 1 r2 c2 * N 0 r3 c3 + N 1 r1 c1 * N 0 r2 c2 * N 0 r3 c3) *
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.C (N 0 r1 c1 * N 1 r2 c2 * N 1 r3 c3 + N 1 r1 c1 * N 0 r2 c2 * N 1 r3 c3 + N 1 r1 c1 * N 1 r2 c2 * N 0 r3 c3) *
            ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1) +
          MvPolynomial.C (N 1 r1 c1 * N 1 r2 c2 * N 1 r3 c3) * ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1) := by
        simp only [map_add, map_mul]; ring
      rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        h000, h001, h011, h111]; ring
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, hprod, hN1c, hN1r, det1]
    ring
  let c201 : K := (detPencil3 N).coeff α201
  let c021 : K := (detPencil3 N).coeff α021
  let c120 : K := (detPencil3 N).coeff α120
  have hc201_ne : c201 ≠ 0 := by rw [show c201 = det0 * u 1 * v 1 from hc201_eq]; exact mul_ne_zero (mul_ne_zero hdet0_ne hu1_ne) hv1_ne
  have hc021_ne : c021 ≠ 0 := by rw [show c021 = det1 * u 0 * v 0 from hc021_eq]; exact mul_ne_zero (mul_ne_zero hdet1_ne hu0_ne) hv0_ne
  have hc120_ne : c120 ≠ 0 := by rw [show c120 = N 0 0 0 * det1 from hc120_eq]; exact mul_ne_zero hN00 hdet1_ne
  -- Step 3: Apply `DB_ge_half_log_of_pow6_bounds` with `C = 3 * √6`, `cs = ![c201, c021, c120]`, `w = ![1, 1/2, 1/2]`!
  refine DB_ge_half_log_of_pow6_bounds hN_strict.1 (by positivity : (0 : ℝ) < 3 * Real.sqrt 6)
    ![c201, c021, c120] (fun t => by fin_cases t; exact hc201_ne; exact hc021_ne; exact hc120_ne)
    ![1, (1 / 2 : ℝ), (1 / 2 : ℝ)] ?_ ?_
  · -- Infinite place bound:
    intro v0
    have hRHS_pos : 0 < 3 * Real.sqrt 6 * ∏ t : Fin 3, (v0 (![c201, c021, c120] t)) ^ (![(1 : ℝ), 1 / 2, 1 / 2] t) :=
      mul_pos (by positivity) (Finset.prod_pos fun t _ => Real.rpow_pos_of_pos
        (infPlace_pos_of_ne_zero v0 (by fin_cases t; exact hc201_ne; exact hc021_ne; exact hc120_ne)) _)
    have h16 : (3 * Real.sqrt 6 * ∏ t : Fin 3, (v0 (![c201, c021, c120] t)) ^ (![(1 : ℝ), 1 / 2, 1 / 2] t)) ^ ((1 : ℝ) / 6) ≤
        qArch v0 N := by
      refine (le_qArch_iff v0 N _).mpr fun H G hH hG => ?_
      have hpow6 : 3 * Real.sqrt 6 * ∏ t : Fin 3, (v0 (![c201, c021, c120] t)) ^ (![(1 : ℝ), 1 / 2, 1 / 2] t) ≤
          (archObj v0 N H G) ^ 6 := by
        rw [archObj_pow_six_eq v0 N hH hG]
        let B : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun i => H * (N i).map v0.embedding * G
        have hB0_rk : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B 0))) = 2 := by
          have hH_inj : Function.Injective (Matrix.toLin' H) := fun x y h => by
            simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH] using
              congrArg (Matrix.toLin' H⁻¹) h
          have hG_surj : Function.Surjective (Matrix.toLin' G) := fun y =>
            ⟨G⁻¹ *ᵥ y, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG]⟩
          dsimp only [B]; rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.range_comp,
            LinearMap.range_eq_top.mpr hG_surj, Submodule.map_top, LinearMap.range_comp,
            finrank_map_eq_of_inj hH_inj, finrank_range_map_eq, hNr0]
        have hB1_rk : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B 1))) = 2 := by
          have hH_inj : Function.Injective (Matrix.toLin' H) := fun x y h => by
            simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH] using
              congrArg (Matrix.toLin' H⁻¹) h
          have hG_surj : Function.Surjective (Matrix.toLin' G) := fun y =>
            ⟨G⁻¹ *ᵥ y, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG]⟩
          dsimp only [B]; rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.range_comp,
            LinearMap.range_eq_top.mpr hG_surj, Submodule.map_top, LinearMap.range_comp,
            finrank_map_eq_of_inj hH_inj, finrank_range_map_eq, hNr1]
        obtain ⟨U0, W0, s01', s02', hU0l, hU0r, hW0l, hW0r, hs01'_pos, hs02'_pos, hdiag0'⟩ :=
          exists_svd_rank2_fin3 (B 0) hB0_rk
        obtain ⟨U1, W1, s11, s12, hU1l, hU1r, hW1l, hW1r, hs11_pos, hs12_pos, hdiag1⟩ :=
          exists_svd_rank2_fin3 (B 1) hB1_rk
        -- Order `s01 ≥ s02 > 0` by swapping columns 0 and 1 of `U0, W0` if `s01' < s02'`!
        obtain ⟨U0s, W0s, s01, s02, hU0sl, hU0sr, hW0sl, hW0sr, hs01_pos, hs02_pos, hs02_le_s01, hdiag0⟩ :
            ∃ (U0s W0s : Matrix (Fin 3) (Fin 3) ℂ) (s01 s02 : ℝ),
              U0sᴴ * U0s = 1 ∧ U0s * U0sᴴ = 1 ∧ W0sᴴ * W0s = 1 ∧ W0s * W0sᴴ = 1 ∧
              0 < s01 ∧ 0 < s02 ∧ s02 ≤ s01 ∧ U0sᴴ * B 0 * W0s = Matrix.diagonal ![(s01 : ℂ), (s02 : ℂ), 0] := by
          by_cases hle : s02' ≤ s01'
          · exact ⟨U0, W0, s01', s02', hU0l, hU0r, hW0l, hW0r, hs01'_pos, hs02'_pos, hle, hdiag0'⟩
          · let S : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 1]
            have hSh : Sᴴ = S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
            have hS2 : S * S = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_three]
            refine ⟨U0 * S, W0 * S, s02', s01', ?_, ?_, ?_, ?_, hs02'_pos, hs01'_pos, le_of_not_ge hle, ?_⟩
            · rw [Matrix.conjTranspose_mul, hSh, Matrix.mul_assoc, ← Matrix.mul_assoc U0ᴴ, hU0l, Matrix.one_mul, hS2]
            · rw [Matrix.conjTranspose_mul, hSh, Matrix.mul_assoc, ← Matrix.mul_assoc S, hS2, Matrix.one_mul, hU0r]
            · rw [Matrix.conjTranspose_mul, hSh, Matrix.mul_assoc, ← Matrix.mul_assoc W0ᴴ, hW0l, Matrix.one_mul, hS2]
            · rw [Matrix.conjTranspose_mul, hSh, Matrix.mul_assoc, ← Matrix.mul_assoc S, hS2, Matrix.one_mul, hW0r]
            · calc (U0 * S)ᴴ * B 0 * (W0 * S)
                  = S * (U0ᴴ * B 0 * W0) * S := by rw [Matrix.conjTranspose_mul, hSh]; simp only [Matrix.mul_assoc]
                _ = S * Matrix.diagonal ![(s01' : ℂ), (s02' : ℂ), 0] * S := by rw [hdiag0']
                _ = Matrix.diagonal ![(s02' : ℂ), (s01' : ℂ), 0] := by
                    ext i j; rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;>
                      simp [S, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
        -- Extract Frobenius norms of `B 0, B 1, B 2`!
        have hfrob0 : frobNormSq (B 0) = s01 ^ 2 + s02 ^ 2 := by
          have h1 := frobNormSq_unitary_mul_right hW0sr (U0sᴴ * B 0)
          have h2 := frobNormSq_unitary_mul_left (U := U0sᴴ) (by simpa using hU0sr) (B 0)
          rw [← h2, ← h1, hdiag0]
          unfold frobNormSq; simp [Fin.sum_univ_three, Complex.norm_real, Real.norm_of_nonneg hs01_pos.le,
            Real.norm_of_nonneg hs02_pos.le]
        have hfrob1 : frobNormSq (B 1) = s11 ^ 2 + s12 ^ 2 := by
          have h1 := frobNormSq_unitary_mul_right hW1r (U1ᴴ * B 1)
          have h2 := frobNormSq_unitary_mul_left (U := U1ᴴ) (by simpa using hU1r) (B 1)
          rw [← h2, ← h1, hdiag1]
          unfold frobNormSq; simp [Fin.sum_univ_three, Complex.norm_real, Real.norm_of_nonneg hs11_pos.le,
            Real.norm_of_nonneg hs12_pos.le]
        let uC : Fin 3 → ℂ := H *ᵥ (v0.embedding ∘ u)
        let vC : Fin 3 → ℂ := Gᵀ *ᵥ (v0.embedding ∘ v)
        have hB2_fac : B 2 = Matrix.of fun p q => uC p * vC q := by
          ext p q; dsimp only [B, uC, vC, Matrix.mulVec, dotProduct, Function.comp_apply]
          rw [Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
          calc ∑ j : Fin 3, (H * (N 2).map v0.embedding) p j * G j q
              = ∑ j : Fin 3, ∑ s : Fin 3, H p s * v0.embedding (u s) * (v0.embedding (v j) * G j q) :=
                Finset.sum_congr rfl fun j _ => by
                  rw [Matrix.mul_apply, Finset.sum_mul]
                  exact Finset.sum_congr rfl fun s _ => by simp [hN2_fac, map_mul]; ring
            _ = ∑ s : Fin 3, ∑ j : Fin 3, (H p s * v0.embedding (u s)) * (Gᵀ q j * v0.embedding (v j)) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun s _ =>
                  Finset.sum_congr rfl fun j _ => by simp only [Matrix.transpose_apply]; ring
            _ = ∑ s : Fin 3, (H p s * v0.embedding (u s)) * ∑ j : Fin 3, Gᵀ q j * v0.embedding (v j) :=
                Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
        let nu : ℝ := Real.sqrt (∑ p : Fin 3, ‖uC p‖ ^ 2)
        let nv : ℝ := Real.sqrt (∑ q : Fin 3, ‖vC q‖ ^ 2)
        have hB2_frob : frobNormSq (B 2) = (nu * nv) ^ 2 := by
          rw [hB2_fac, frobNormSq_outer_prod, mul_pow,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have huC_pos : 0 < nu := by
          have hne : uC ≠ 0 := fun h0 => by
            have h1 : (v0.embedding ∘ u) = 0 := by
              have := congrArg (Matrix.toLin' H⁻¹) h0
              simpa [uC, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH] using this
            have := congrFun h1 0
            exact hu0_ne ((map_eq_zero_iff v0.embedding v0.embedding.injective).mp this)
          have hpos : 0 < ∑ p : Fin 3, ‖uC p‖ ^ 2 := by
            obtain ⟨p0, hp0⟩ : ∃ p0, uC p0 ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
            exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hp0))
              (Finset.single_le_sum (fun p _ => sq_nonneg ‖uC p‖) (Finset.mem_univ p0))
          exact Real.sqrt_pos.mpr hpos
        have hvC_pos : 0 < nv := by
          have hne : vC ≠ 0 := fun h0 => by
            have hGt : IsUnit Gᵀ.det := by rw [Matrix.det_transpose]; exact hG
            have h1 : (v0.embedding ∘ v) = 0 := by
              have := congrArg (Matrix.toLin' Gᵀ⁻¹) h0
              simpa [vC, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGt] using this
            have := congrFun h1 0
            exact hv0_ne ((map_eq_zero_iff v0.embedding v0.embedding.injective).mp this)
          have hpos : 0 < ∑ q : Fin 3, ‖vC q‖ ^ 2 := by
            obtain ⟨q0, hq0⟩ : ∃ q0, vC q0 ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
            exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hq0))
              (Finset.single_le_sum (fun q _ => sq_nonneg ‖vC q‖) (Finset.mem_univ q0))
          exact Real.sqrt_pos.mpr hpos
        -- Unit vectors on left (`nL0, nL1, uhat, eL`) and right (`nR0, nR1, vhat, eR`):
        let nL0 : Fin 3 → ℂ := fun p => U0s p 2
        let nL1 : Fin 3 → ℂ := fun p => U1 p 2
        let uhat : Fin 3 → ℂ := fun p => uC p / (nu : ℂ)
        let nR0 : Fin 3 → ℂ := fun q => conj (W0s q 2)
        let nR1 : Fin 3 → ℂ := fun q => conj (W1 q 2)
        let vhat : Fin 3 → ℂ := fun q => vC q / (nv : ℂ)
        let eL_raw : Fin 3 → ℂ := fun p => H p 2
        let eR_raw : Fin 3 → ℂ := fun q => G 2 q
        have hcol_norm : ∀ (U : Matrix (Fin 3) (Fin 3) ℂ), Uᴴ * U = 1 → ∑ p : Fin 3, ‖U p 2‖ ^ 2 = 1 := fun U hU => by
          have h1 := congrFun (congrFun hU 2) 2
          rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
          have h2 : ∀ p : Fin 3, Uᴴ 2 p * U p 2 = ((‖U p 2‖ ^ 2 : ℝ) : ℂ) := fun p => by
            simp [Matrix.conjTranspose_apply, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp_rw [h2, ← Complex.ofReal_sum] at h1
          exact_mod_cast congrArg Complex.re h1
        have hnL0 : ∑ p : Fin 3, ‖nL0 p‖ ^ 2 = 1 := hcol_norm U0s hU0sl
        have hnL1 : ∑ p : Fin 3, ‖nL1 p‖ ^ 2 = 1 := hcol_norm U1 hU1l
        have hnR0 : ∑ q : Fin 3, ‖nR0 q‖ ^ 2 = 1 := by
          simpa [nR0, Complex.norm_conj] using hcol_norm W0s hW0sl
        have hnR1 : ∑ q : Fin 3, ‖nR1 q‖ ^ 2 = 1 := by
          simpa [nR1, Complex.norm_conj] using hcol_norm W1 hW1l
        have huhat : ∑ p : Fin 3, ‖uhat p‖ ^ 2 = 1 := by
          have hsum_pos : 0 < ∑ p : Fin 3, ‖uC p‖ ^ 2 := by
            nlinarith [Real.sq_sqrt (Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => sq_nonneg ‖uC p‖), huC_pos]
          simp only [uhat, norm_div, Complex.norm_real, Real.norm_of_nonneg huC_pos.le, div_pow, ← Finset.sum_div]
          rw [Real.sq_sqrt hsum_pos.le, div_self hsum_pos.ne']
        have hvhat : ∑ q : Fin 3, ‖vhat q‖ ^ 2 = 1 := by
          have hsum_pos : 0 < ∑ q : Fin 3, ‖vC q‖ ^ 2 := by
            nlinarith [Real.sq_sqrt (Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => sq_nonneg ‖vC q‖), hvC_pos]
          simp only [vhat, norm_div, Complex.norm_real, Real.norm_of_nonneg hvC_pos.le, div_pow, ← Finset.sum_div]
          rw [Real.sq_sqrt hsum_pos.le, div_self hsum_pos.ne']
        -- Check `eL_raw` is nonzero and orthogonal to `nL0, nL1` (`B 0` and `B 1` both contain `H e_2` in their column spaces)!
        have heL_pos : 0 < ∑ p : Fin 3, ‖eL_raw p‖ ^ 2 := by
          have hne : eL_raw ≠ 0 := fun h0 => by
            have h1 : (Pi.single 2 1 : Fin 3 → ℂ) = 0 := by
              have hH2 : H *ᵥ (Pi.single 2 1 : Fin 3 → ℂ) = 0 := by ext p; simpa [eL_raw, Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h0 p
              have := congrArg (fun v => H⁻¹ *ᵥ v) hH2
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH, Matrix.one_mulVec, Matrix.mulVec_zero] at this
              exact this
            have := congrFun h1 2; simp at this
          obtain ⟨p0, hp0⟩ : ∃ p0, eL_raw p0 ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
          exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hp0))
            (Finset.single_le_sum (fun p _ => sq_nonneg ‖eL_raw p‖) (Finset.mem_univ p0))
        have heR_pos : 0 < ∑ q : Fin 3, ‖eR_raw q‖ ^ 2 := by
          have hne : eR_raw ≠ 0 := fun h0 => by
            have hGt : IsUnit Gᵀ.det := by rw [Matrix.det_transpose]; exact hG
            have h1 : (Pi.single 2 1 : Fin 3 → ℂ) = 0 := by
              have hG2 : Gᵀ *ᵥ (Pi.single 2 1 : Fin 3 → ℂ) = 0 := by ext q; simpa [eR_raw, Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h0 q
              have := congrArg (fun v => Gᵀ⁻¹ *ᵥ v) hG2
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGt, Matrix.one_mulVec, Matrix.mulVec_zero] at this
              exact this
            have := congrFun h1 2; simp at this
          obtain ⟨q0, hq0⟩ : ∃ q0, eR_raw q0 ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
          exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hq0))
            (Finset.single_le_sum (fun q _ => sq_nonneg ‖eR_raw q‖) (Finset.mem_univ q0))
        -- Orthogonality: `nL0ᴴ * (H e_2) = 0` and `nL1ᴴ * (H e_2) = 0`!
        have hnL_orth_B : ∀ (Bi : Matrix (Fin 3) (Fin 3) ℂ) (Ui Wi : Matrix (Fin 3) (Fin 3) ℂ) (ai bi : ℝ),
            Wi * Wiᴴ = 1 → Uiᴴ * Bi * Wi = Matrix.diagonal ![(ai : ℂ), (bi : ℂ), 0] →
            ∀ x : Fin 3 → ℂ, ∑ p : Fin 3, conj (Ui p 2) * (Bi *ᵥ x) p = 0 := fun Bi Ui Wi ai bi hWr hd x => by
          have h1 : Uiᴴ * Bi = Matrix.diagonal ![(ai : ℂ), (bi : ℂ), 0] * Wiᴴ := by
            calc Uiᴴ * Bi = (Uiᴴ * Bi * Wi) * Wiᴴ := by rw [Matrix.mul_assoc, hWr, Matrix.mul_one]
              _ = Matrix.diagonal ![(ai : ℂ), (bi : ℂ), 0] * Wiᴴ := by rw [hd]
          have hrow2 : ∀ q : Fin 3, (Uiᴴ * Bi) 2 q = 0 := fun q => by
            rw [h1, Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ => by fin_cases r <;> simp
          have hmul : ∑ p : Fin 3, conj (Ui p 2) * (Bi *ᵥ x) p = ((Uiᴴ * Bi) *ᵥ x) 2 := by
            rw [← Matrix.mulVec_mulVec]; rfl
          rw [hmul, Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun q _ => by rw [hrow2 q, zero_mul]
        have hnR_orth_B : ∀ (Bi : Matrix (Fin 3) (Fin 3) ℂ) (Ui Wi : Matrix (Fin 3) (Fin 3) ℂ) (ai bi : ℝ),
            Ui * Uiᴴ = 1 → Uiᴴ * Bi * Wi = Matrix.diagonal ![(ai : ℂ), (bi : ℂ), 0] →
            ∀ y : Fin 3 → ℂ, ∑ q : Fin 3, (y ᵥ* Bi) q * Wi q 2 = 0 := fun Bi Ui Wi ai bi hUr hd y => by
          have h1 : Bi * Wi = Ui * Matrix.diagonal ![(ai : ℂ), (bi : ℂ), 0] := by
            calc Bi * Wi = Ui * (Uiᴴ * Bi * Wi) := by simp only [← Matrix.mul_assoc, hUr, Matrix.one_mul]
              _ = Ui * Matrix.diagonal ![(ai : ℂ), (bi : ℂ), 0] := by rw [hd]
          have hcol2 : ∀ p : Fin 3, (Bi * Wi) p 2 = 0 := fun p => by
            rw [h1, Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ => by fin_cases r <;> simp
          have hmul : ∑ q : Fin 3, (y ᵥ* Bi) q * Wi q 2 = (y ᵥ* (Bi * Wi)) 2 := by
            rw [← Matrix.vecMul_vecMul]; rfl
          rw [hmul, Matrix.vecMul, dotProduct]
          exact Finset.sum_eq_zero fun p _ => by rw [hcol2 p, mul_zero]
        -- Since `det0 ≠ 0`, `e_2 ∈ range(N 0)` and `e_2 ∈ range((N 0)ᵀ)`, and similarly for `N 1`!
        have he2_in_N0 : ∃ x : Fin 3 → K, N 0 *ᵥ x = Pi.single 2 1 := by
          refine ⟨![-N 0 0 2 * det0⁻¹, 0, N 0 0 0 * det0⁻¹], ?_⟩
          ext p; fin_cases p
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hN0c, Pi.single_apply]; ring
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hN0r, Pi.single_apply]
          · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, mul_zero, add_zero, Pi.single_apply, ↓reduceIte]
            change N 0 2 0 * (-N 0 0 2 * det0⁻¹) + N 0 2 2 * (N 0 0 0 * det0⁻¹) = 1
            have : N 0 2 0 * (-N 0 0 2 * det0⁻¹) + N 0 2 2 * (N 0 0 0 * det0⁻¹) = det0 * det0⁻¹ := by
              dsimp only [det0]; ring
            rw [this, mul_inv_cancel₀ hdet0_ne]
        have he2_in_N1 : ∃ x : Fin 3 → K, N 1 *ᵥ x = Pi.single 2 1 := by
          refine ⟨![0, -N 1 1 2 * det1⁻¹, N 1 1 1 * det1⁻¹], ?_⟩
          ext p; fin_cases p
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hN1r, Pi.single_apply]
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hN1c, Pi.single_apply]; ring
          · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, mul_zero, zero_add, Pi.single_apply, ↓reduceIte]
            change N 1 2 1 * (-N 1 1 2 * det1⁻¹) + N 1 2 2 * (N 1 1 1 * det1⁻¹) = 1
            have : N 1 2 1 * (-N 1 1 2 * det1⁻¹) + N 1 2 2 * (N 1 1 1 * det1⁻¹) = det1 * det1⁻¹ := by
              dsimp only [det1]; ring
            rw [this, mul_inv_cancel₀ hdet1_ne]
        have he2_in_N0T : ∃ y : Fin 3 → K, y ᵥ* N 0 = Pi.single 2 1 := by
          refine ⟨![-N 0 2 0 * det0⁻¹, 0, N 0 0 0 * det0⁻¹], ?_⟩
          ext q; fin_cases q
          · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hN0r, Pi.single_apply]; ring
          · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hN0c, Pi.single_apply]
          · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, zero_mul, add_zero, Pi.single_apply, ↓reduceIte]
            change (-N 0 2 0 * det0⁻¹) * N 0 0 2 + (N 0 0 0 * det0⁻¹) * N 0 2 2 = 1
            have : (-N 0 2 0 * det0⁻¹) * N 0 0 2 + (N 0 0 0 * det0⁻¹) * N 0 2 2 = det0 * det0⁻¹ := by
              dsimp only [det0]; ring
            rw [this, mul_inv_cancel₀ hdet0_ne]
        have he2_in_N1T : ∃ y : Fin 3 → K, y ᵥ* N 1 = Pi.single 2 1 := by
          refine ⟨![0, -N 1 2 1 * det1⁻¹, N 1 1 1 * det1⁻¹], ?_⟩
          ext q; fin_cases q
          · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hN1c, Pi.single_apply]
          · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hN1r, Pi.single_apply]; ring
          · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, zero_mul, zero_add, Pi.single_apply, ↓reduceIte]
            change (-N 1 2 1 * det1⁻¹) * N 1 1 2 + (N 1 1 1 * det1⁻¹) * N 1 2 2 = 1
            have : (-N 1 2 1 * det1⁻¹) * N 1 1 2 + (N 1 1 1 * det1⁻¹) * N 1 2 2 = det1 * det1⁻¹ := by
              dsimp only [det1]; ring
            rw [this, mul_inv_cancel₀ hdet1_ne]
        -- Deduce `⟨eL, nL0⟩ = ⟨eL, nL1⟩ = 0` and `⟨eR, nR0⟩ = ⟨eR, nR1⟩ = 0`!
        let eL : Fin 3 → ℂ := fun p => eL_raw p / (Real.sqrt (∑ k : Fin 3, ‖eL_raw k‖ ^ 2) : ℂ)
        let eR : Fin 3 → ℂ := fun q => eR_raw q / (Real.sqrt (∑ k : Fin 3, ‖eR_raw k‖ ^ 2) : ℂ)
        have heL_norm : ∑ p : Fin 3, ‖eL p‖ ^ 2 = 1 := by
          simp only [eL, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
            ← Finset.sum_div, Real.sq_sqrt heL_pos.le, div_self heL_pos.ne']
        have heR_norm : ∑ q : Fin 3, ‖eR q‖ ^ 2 = 1 := by
          simp only [eR, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            div_pow, ← Finset.sum_div, Real.sq_sqrt heR_pos.le, div_self heR_pos.ne']
        have heL_orth : ∀ (Ui Wi : Matrix (Fin 3) (Fin 3) ℂ) (ai bi : ℝ) (i : Fin 3),
            Wi * Wiᴴ = 1 → Uiᴴ * B i * Wi = Matrix.diagonal ![(ai : ℂ), (bi : ℂ), 0] →
            (∃ x : Fin 3 → K, N i *ᵥ x = Pi.single 2 1) →
            ∑ p : Fin 3, conj (eL p) * Ui p 2 = 0 := fun Ui Wi ai bi i hWr hd ⟨x, hx⟩ => by
          have hBx : B i *ᵥ (G⁻¹ *ᵥ (v0.embedding ∘ x)) = eL_raw := by
            dsimp only [B]
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, Matrix.mul_one]
            have hNx : (N i).map v0.embedding *ᵥ (v0.embedding ∘ x) = Pi.single 2 (1 : ℂ) := by
              ext p
              have hp := congrArg v0.embedding (congrFun hx p)
              simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, map_sum,
                map_mul, Pi.single_apply, apply_ite v0.embedding, map_one, map_zero] at hp ⊢
              exact hp
            rw [← Matrix.mulVec_mulVec, hNx]
            ext p; simp [eL_raw, Matrix.mulVec, dotProduct, Pi.single_apply]
          have h0 := hnL_orth_B (B i) Ui Wi ai bi hWr hd (G⁻¹ *ᵥ (v0.embedding ∘ x))
          rw [hBx] at h0
          have hconj : ∑ p : Fin 3, conj (eL_raw p) * Ui p 2 = 0 := by
            have := congrArg conj h0
            rw [map_sum, map_zero] at this
            simpa [map_mul, Complex.conj_conj, mul_comm] using this
          dsimp only [eL]
          simp only [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, ← Finset.sum_div, hconj, zero_div]
        have heR_orth : ∀ (Ui Wi : Matrix (Fin 3) (Fin 3) ℂ) (ai bi : ℝ) (i : Fin 3),
            Ui * Uiᴴ = 1 → Uiᴴ * B i * Wi = Matrix.diagonal ![(ai : ℂ), (bi : ℂ), 0] →
            (∃ y : Fin 3 → K, y ᵥ* N i = Pi.single 2 1) →
            ∑ q : Fin 3, conj (eR q) * conj (Wi q 2) = 0 := fun Ui Wi ai bi i hUr hd ⟨y, hy⟩ => by
          have hyB : ((v0.embedding ∘ y) ᵥ* H⁻¹) ᵥ* B i = eR_raw := by
            dsimp only [B]
            rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hH, Matrix.one_mul]
            have hyN : (v0.embedding ∘ y) ᵥ* (N i).map v0.embedding = Pi.single 2 (1 : ℂ) := by
              ext q
              have hq := congrArg v0.embedding (congrFun hy q)
              simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Function.comp_apply, map_sum,
                map_mul, Pi.single_apply, apply_ite v0.embedding, map_one, map_zero] at hq ⊢
              exact hq
            rw [← Matrix.vecMul_vecMul, hyN]
            ext q; simp [eR_raw, Matrix.vecMul, dotProduct, Pi.single_apply]
          have h0 := hnR_orth_B (B i) Ui Wi ai bi hUr hd ((v0.embedding ∘ y) ᵥ* H⁻¹)
          rw [hyB] at h0
          have hconj : ∑ q : Fin 3, conj (eR_raw q) * conj (Wi q 2) = 0 := by
            have := congrArg conj h0
            rw [map_sum, map_zero] at this
            simpa [map_mul] using this
          dsimp only [eR]
          simp only [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, ← Finset.sum_div, hconj, zero_div]
        -- Relate the 3 determinant coefficients of `B` to `c201, c021, c120`!
        have hdetB_coeff : ∀ α : Fin 3 →₀ ℕ,
            ‖(detPencil3 B).coeff α‖ = ‖H.det * G.det‖ * v0 ((detPencil3 N).coeff α) := fun α => by
          have hpoly : detPencil3 B = MvPolynomial.C (H.det * G.det) * (detPencil3 N).map v0.embedding := by
            unfold detPencil3
            have hmap : (∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) K) • (N i).map (MvPolynomial.C : K →+* MvPolynomial (Fin 3) K)).det.map v0.embedding =
                (∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) • ((N i).map v0.embedding).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ)).det := by
              have h1 := RingHom.map_det (MvPolynomial.map v0.embedding)
                (∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) K) • (N i).map (MvPolynomial.C : K →+* MvPolynomial (Fin 3) K))
              rw [h1]; congr 1; ext p q
              simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, map_sum,
                map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
            rw [hmap]
            have hmat : (∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) • (B i).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ)) =
                H.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ) *
                  (∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) • ((N i).map v0.embedding).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ)) *
                  G.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ) := by
              rw [Matrix.mul_sum, Matrix.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Matrix.mul_smul, Matrix.smul_mul]
              congr 1; simp only [B, Matrix.map_mul]
            rw [hmat, Matrix.det_mul, Matrix.det_mul]
            have hH_det : (H.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ)).det = MvPolynomial.C H.det := by
              simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ) H).symm
            have hG_det : (G.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ)).det = MvPolynomial.C G.det := by
              simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ) G).symm
            rw [hH_det, hG_det, map_mul]; ring
          rw [hpoly, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, norm_mul, InfinitePlace.norm_embedding_eq]
        -- Helper: specialize a 3-variable pencil to 2 variables!
        have hspec201 : (detPencil3 B).coeff α201 = (detPencil3 ![B 0, B 2]).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) := by
          let φ : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 2) ℂ :=
            MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, 0, MvPolynomial.X 1]
          have hφ_det : φ (detPencil3 B) = detPencil3 ![B 0, B 2] := by
            unfold detPencil3
            have h1 := RingHom.map_det φ (∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) • (B i).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ))
            rw [h1]; congr 1; ext p q
            simp [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Fin.sum_univ_three, Fin.sum_univ_two, map_sum]
          symm
          conv_lhs => rw [← hφ_det, MvPolynomial.as_sum (detPencil3 B), map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single α201]
          · simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_three, α201, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
              add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, mul_one, pow_one]
            rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 * MvPolynomial.X 1 =
              MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 by
                simp only [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
              MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
          · intro γ _ hne
            simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            by_cases hγ1 : γ 1 = 0
            · rw [hγ1, pow_zero, mul_one,
                show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ γ 0 * MvPolynomial.X 1 ^ γ 2 =
                  MvPolynomial.monomial (Finsupp.single 0 (γ 0) + Finsupp.single 1 (γ 2)) 1 by
                    simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial],
                MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
              intro heq; apply hne; ext i
              have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) heq
              have h2 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) heq
              fin_cases i <;> simp [α201] at h0 h2 ⊢ <;> omega
            · simp [zero_pow hγ1]
          · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
        have hspec021 : (detPencil3 B).coeff α021 = (detPencil3 ![B 1, B 2]).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) := by
          let φ : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 2) ℂ :=
            MvPolynomial.eval₂Hom MvPolynomial.C ![0, MvPolynomial.X 0, MvPolynomial.X 1]
          have hφ_det : φ (detPencil3 B) = detPencil3 ![B 1, B 2] := by
            unfold detPencil3
            have h1 := RingHom.map_det φ (∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) • (B i).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ))
            rw [h1]; congr 1; ext p q
            simp [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Fin.sum_univ_three, Fin.sum_univ_two, map_sum]
          symm
          conv_lhs => rw [← hφ_det, MvPolynomial.as_sum (detPencil3 B), map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single α021]
          · simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_three, α021, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
              add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, one_mul, pow_one]
            rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 * MvPolynomial.X 1 =
              MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 by
                simp only [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
              MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
          · intro γ _ hne
            simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            by_cases hγ0 : γ 0 = 0
            · rw [hγ0, pow_zero, one_mul,
                show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ γ 1 * MvPolynomial.X 1 ^ γ 2 =
                  MvPolynomial.monomial (Finsupp.single 0 (γ 1) + Finsupp.single 1 (γ 2)) 1 by
                    simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial],
                MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
              intro heq; apply hne; ext i
              have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) heq
              have h2 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) heq
              fin_cases i <;> simp [α021] at h0 h2 ⊢ <;> omega
            · simp [zero_pow hγ0]
          · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
        have hspec120 : (detPencil3 B).coeff α120 = (detPencil3 ![B 0, B 1]).coeff (Finsupp.single 0 1 + Finsupp.single 1 2) := by
          let φ : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 2) ℂ :=
            MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, 0]
          have hφ_det : φ (detPencil3 B) = detPencil3 ![B 0, B 1] := by
            unfold detPencil3
            have h1 := RingHom.map_det φ (∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) • (B i).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ))
            rw [h1]; congr 1; ext p q
            simp [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Fin.sum_univ_three, Fin.sum_univ_two, map_sum]
          symm
          conv_lhs => rw [← hφ_det, MvPolynomial.as_sum (detPencil3 B), map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single α120]
          · simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_three, α120, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
              add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, mul_one, pow_one]
            rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) * MvPolynomial.X 1 ^ 2 =
              MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 by
                simp only [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc, ← Finsupp.single_add],
              MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
          · intro γ _ hne
            simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            by_cases hγ2 : γ 2 = 0
            · rw [hγ2, pow_zero, mul_one,
                show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ γ 0 * MvPolynomial.X 1 ^ γ 1 =
                  MvPolynomial.monomial (Finsupp.single 0 (γ 0) + Finsupp.single 1 (γ 1)) 1 by
                    simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial],
                MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
              intro heq; apply hne; ext i
              have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) heq
              have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) heq
              fin_cases i <;> simp [α120] at h0 h1 ⊢ <;> omega
            · simp [zero_pow hγ2]
          · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
        -- Define the 6 angle scalars `α02, α12, α01` (left) and `β02, β12, β01` (right)!
        let α02 : ℝ := ‖∑ p : Fin 3, conj (nL0 p) * uhat p‖
        let α12 : ℝ := ‖∑ p : Fin 3, conj (nL1 p) * uhat p‖
        let α01 : ℝ := Real.sqrt (1 - ‖∑ p : Fin 3, conj (nL0 p) * nL1 p‖ ^ 2)
        let β02 : ℝ := ‖∑ q : Fin 3, conj (nR0 q) * vhat q‖
        let β12 : ℝ := ‖∑ q : Fin 3, conj (nR1 q) * vhat q‖
        let β01 : ℝ := Real.sqrt (1 - ‖∑ q : Fin 3, conj (nR0 q) * nR1 q‖ ^ 2)
        have hangleL : α02 ^ 2 * α12 * α01 ≤ 16 / 27 :=
          coplanar_normals_angle_bound nL0 nL1 uhat eL hnL0 hnL1 huhat heL_norm
            (heL_orth U0s W0s s01 s02 0 hW0sr hdiag0 he2_in_N0)
            (heL_orth U1 W1 s11 s12 1 hW1r hdiag1 he2_in_N1)
        have hangleR : β02 ^ 2 * β12 * β01 ≤ 16 / 27 :=
          coplanar_normals_angle_bound nR0 nR1 vhat eR hnR0 hnR1 hvhat heR_norm
            (heR_orth U0s W0s s01 s02 0 hU0sr hdiag0 he2_in_N0T)
            (heR_orth U1 W1 s11 s12 1 hU1r hdiag1 he2_in_N1T)
        have hc201_bd : ‖H.det * G.det‖ * v0 c201 = s01 * s02 * (nu * nv) * α02 * β02 := by
          rw [← hdetB_coeff α201, hspec201, hB2_fac]
          rw [rank2_rank1_det_coeff_norm (B 0) hU0sl hW0sl hs01_pos hs02_pos hdiag0 uC vC]
          have hu_sc : ‖∑ p : Fin 3, conj (U0s p 2) * uC p‖ = nu * α02 := by
            have : ∑ p : Fin 3, conj (U0s p 2) * uC p = (nu : ℂ) * ∑ p : Fin 3, conj (nL0 p) * uhat p := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
              dsimp only [nL0, uhat]
              have hne : (nu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huC_pos.ne'
              field_simp [hne]
            rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg huC_pos.le]
          have hv_sc : ‖∑ q : Fin 3, W0s q 2 * vC q‖ = nv * β02 := by
            have : ∑ q : Fin 3, W0s q 2 * vC q = (nv : ℂ) * ∑ q : Fin 3, conj (nR0 q) * vhat q := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
              dsimp only [nR0, vhat]; rw [Complex.conj_conj]
              have hne : (nv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvC_pos.ne'
              field_simp [hne]
            rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hvC_pos.le]
          rw [hu_sc, hv_sc]; ring
        have hc021_bd : ‖H.det * G.det‖ * v0 c021 = s11 * s12 * (nu * nv) * α12 * β12 := by
          rw [← hdetB_coeff α021, hspec021, hB2_fac]
          rw [rank2_rank1_det_coeff_norm (B 1) hU1l hW1l hs11_pos hs12_pos hdiag1 uC vC]
          have hu_sc : ‖∑ p : Fin 3, conj (U1 p 2) * uC p‖ = nu * α12 := by
            have : ∑ p : Fin 3, conj (U1 p 2) * uC p = (nu : ℂ) * ∑ p : Fin 3, conj (nL1 p) * uhat p := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
              dsimp only [nL1, uhat]
              have hne : (nu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huC_pos.ne'
              field_simp [hne]
            rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg huC_pos.le]
          have hv_sc : ‖∑ q : Fin 3, W1 q 2 * vC q‖ = nv * β12 := by
            have : ∑ q : Fin 3, W1 q 2 * vC q = (nv : ℂ) * ∑ q : Fin 3, conj (nR1 q) * vhat q := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
              dsimp only [nR1, vhat]; rw [Complex.conj_conj]
              have hne : (nv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvC_pos.ne'
              field_simp [hne]
            rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hvC_pos.le]
          rw [hu_sc, hv_sc]; ring
        have hc120_bd : ‖H.det * G.det‖ * v0 c120 ≤ s01 * s11 * s12 * α01 * β01 := by
          rw [← hdetB_coeff α120, hspec120,
            rank2_any_det_coeff_norm (B 0) (B 1) hU1l hW1l hs11_pos hs12_pos hdiag1]
          have hB0_eq : B 0 = U0s * Matrix.diagonal ![(s01 : ℂ), (s02 : ℂ), 0] * W0sᴴ := by
            calc B 0 = (U0s * U0sᴴ) * B 0 * (W0s * W0sᴴ) := by rw [hU0sr, hW0sr, Matrix.one_mul, Matrix.mul_one]
              _ = U0s * (U0sᴴ * B 0 * W0s) * W0sᴴ := by simp only [Matrix.mul_assoc]
              _ = U0s * Matrix.diagonal ![(s01 : ℂ), (s02 : ℂ), 0] * W0sᴴ := by rw [hdiag0]
          let x : Fin 3 → ℂ := U0sᴴ *ᵥ nL1
          let y : Fin 3 → ℂ := W0sᴴ *ᵥ (fun q => W1 q 2)
          have hentry : (U1ᴴ * B 0 * W1) 2 2 = (s01 : ℂ) * conj (x 0) * y 0 + (s02 : ℂ) * conj (x 1) * y 1 := by
            have h1 : U1ᴴ * B 0 * W1 = (U1ᴴ * U0s) * Matrix.diagonal ![(s01 : ℂ), (s02 : ℂ), 0] * (W0sᴴ * W1) := by
              rw [hB0_eq]; simp only [Matrix.mul_assoc]
            rw [h1, Matrix.mul_apply, Fin.sum_univ_three]
            have hleft : ∀ j : Fin 3, ((U1ᴴ * U0s) * Matrix.diagonal ![(s01 : ℂ), (s02 : ℂ), 0]) 2 j =
                conj (x j) * ![(s01 : ℂ), (s02 : ℂ), 0] j := fun j => by
              rw [Matrix.mul_diagonal]
              congr 1; dsimp only [x, nL1, Matrix.mulVec, dotProduct]; rw [Matrix.mul_apply, map_sum]
              refine Finset.sum_congr rfl fun p _ => by simp [Matrix.conjTranspose_apply, map_mul, mul_comm]
            have hright : ∀ j : Fin 3, (W0sᴴ * W1) j 2 = y j := fun j => rfl
            simp only [hleft, hright, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              mul_zero, zero_mul, add_zero]; ring
          have hnorm_unit : ∀ (U : Matrix (Fin 3) (Fin 3) ℂ), U * Uᴴ = 1 → ∀ z : Fin 3 → ℂ,
              ∑ j : Fin 3, ‖(Uᴴ *ᵥ z) j‖ ^ 2 = ∑ k : Fin 3, ‖z k‖ ^ 2 := fun U hUr z => by
            have hsq : ∀ v : Fin 3 → ℂ, ((∑ j : Fin 3, ‖v j‖ ^ 2 : ℝ) : ℂ) = dotProduct (star v) v := fun v => by
              rw [dotProduct, Complex.ofReal_sum]
              exact Finset.sum_congr rfl fun j _ => by simp [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            have h1 : ((∑ j : Fin 3, ‖(Uᴴ *ᵥ z) j‖ ^ 2 : ℝ) : ℂ) = ((∑ k : Fin 3, ‖z k‖ ^ 2 : ℝ) : ℂ) := by
              rw [hsq, hsq]
              have hstar : star (Uᴴ *ᵥ z) = star z ᵥ* U := by
                ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, map_sum, map_mul, mul_comm]
              rw [hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUr, Matrix.vecMul_one]
            exact_mod_cast congrArg Complex.re h1
          have hx_sq : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 - ‖∑ p : Fin 3, conj (nL0 p) * nL1 p‖ ^ 2 := by
            have h := hnorm_unit U0s hU0sr nL1
            rw [hnL1, Fin.sum_univ_three] at h
            change ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 = 1 at h
            have hx2 : x 2 = ∑ p : Fin 3, conj (nL0 p) * nL1 p := by
              dsimp only [x, nL0, nL1, Matrix.mulVec, dotProduct]; simp [Matrix.conjTranspose_apply]
            rw [hx2] at h; linarith
          have hy_sq : ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 = 1 - ‖∑ q : Fin 3, conj (nR0 q) * nR1 q‖ ^ 2 := by
            have h := hnorm_unit W0s hW0sr (fun q => W1 q 2)
            rw [hcol_norm W1 hW1l, Fin.sum_univ_three] at h
            change ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 + ‖y 2‖ ^ 2 = 1 at h
            have hy2 : ‖y 2‖ = ‖∑ q : Fin 3, conj (nR0 q) * nR1 q‖ := by
              have hconj : y 2 = conj (∑ q : Fin 3, conj (nR0 q) * nR1 q) := by
                dsimp only [y, nR0, nR1, Matrix.mulVec, dotProduct]
                rw [map_sum]; refine Finset.sum_congr rfl fun q _ => by
                  simp [Matrix.conjTranspose_apply, map_mul, Complex.conj_conj]
              rw [hconj, Complex.norm_conj]
            rw [hy2] at h; linarith
          have hent_le : ‖(U1ᴴ * B 0 * W1) 2 2‖ ≤ s01 * α01 * β01 := by
            rw [hentry]
            have h1 : ‖(s01 : ℂ) * conj (x 0) * y 0 + (s02 : ℂ) * conj (x 1) * y 1‖ ≤
                s01 * (‖x 0‖ * ‖y 0‖ + ‖x 1‖ * ‖y 1‖) := by
              calc ‖(s01 : ℂ) * conj (x 0) * y 0 + (s02 : ℂ) * conj (x 1) * y 1‖
                  ≤ ‖(s01 : ℂ) * conj (x 0) * y 0‖ + ‖(s02 : ℂ) * conj (x 1) * y 1‖ := norm_add_le _ _
                _ = s01 * (‖x 0‖ * ‖y 0‖) + s02 * (‖x 1‖ * ‖y 1‖) := by
                    simp only [norm_mul, Complex.norm_conj, Complex.norm_real,
                      Real.norm_of_nonneg hs01_pos.le, Real.norm_of_nonneg hs02_pos.le]; ring
                _ ≤ s01 * (‖x 0‖ * ‖y 0‖ + ‖x 1‖ * ‖y 1‖) := by
                    have hle := mul_le_mul_of_nonneg_right hs02_le_s01 (mul_nonneg (norm_nonneg (x 1)) (norm_nonneg (y 1)))
                    linarith
            have hcs : ‖x 0‖ * ‖y 0‖ + ‖x 1‖ * ‖y 1‖ ≤ α01 * β01 := by
              have hsq_cs : (‖x 0‖ * ‖y 0‖ + ‖x 1‖ * ‖y 1‖) ^ 2 ≤ (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) * (‖y 0‖ ^ 2 + ‖y 1‖ ^ 2) := by
                nlinarith [sq_nonneg (‖x 0‖ * ‖y 1‖ - ‖x 1‖ * ‖y 0‖)]
              rw [hx_sq, hy_sq] at hsq_cs
              have hnn_x : 0 ≤ 1 - ‖∑ p : Fin 3, conj (nL0 p) * nL1 p‖ ^ 2 := by nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
              have hnn_y : 0 ≤ 1 - ‖∑ q : Fin 3, conj (nR0 q) * nR1 q‖ ^ 2 := by nlinarith [sq_nonneg ‖y 0‖, sq_nonneg ‖y 1‖]
              have hsq_ab : (α01 * β01) ^ 2 = (1 - ‖∑ p : Fin 3, conj (nL0 p) * nL1 p‖ ^ 2) *
                  (1 - ‖∑ q : Fin 3, conj (nR0 q) * nR1 q‖ ^ 2) := by
                dsimp only [α01, β01]
                rw [mul_pow, Real.sq_sqrt hnn_x, Real.sq_sqrt hnn_y]
              nlinarith [mul_nonneg (show 0 ≤ α01 from Real.sqrt_nonneg _) (show 0 ≤ β01 from Real.sqrt_nonneg _),
                show 0 ≤ ‖x 0‖ * ‖y 0‖ + ‖x 1‖ * ‖y 1‖ by positivity]
            calc ‖(s01 : ℂ) * conj (x 0) * y 0 + (s02 : ℂ) * conj (x 1) * y 1‖
                ≤ s01 * (‖x 0‖ * ‖y 0‖ + ‖x 1‖ * ‖y 1‖) := h1
              _ ≤ s01 * (α01 * β01) := mul_le_mul_of_nonneg_left hcs hs01_pos.le
              _ = s01 * α01 * β01 := by ring
          calc s11 * s12 * ‖(U1ᴴ * B 0 * W1) 2 2‖
              ≤ s11 * s12 * (s01 * α01 * β01) := mul_le_mul_of_nonneg_left hent_le (by positivity)
            _ = s01 * s11 * s12 * α01 * β01 := by ring
        -- Combine the 3 bounds with weights `(1, 1/2, 1/2)` and weighted AM–GM on the 5 energies!
        have hdet_pos : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
        rw [le_div_iff₀ (sq_pos_of_pos hdet_pos)]
        have hprod_le : ‖H.det * G.det‖ ^ 2 * (v0 c201 * (v0 c021) ^ ((1 : ℝ) / 2) * (v0 c120) ^ ((1 : ℝ) / 2)) ≤
            (16 / 27 : ℝ) * (s01 ^ ((3 : ℝ) / 2) * s02 * s11 * s12 * (nu * nv) ^ ((3 : ℝ) / 2)) := by
          have hsq021 : (‖H.det * G.det‖ * v0 c021) ^ ((1 : ℝ) / 2) =
              (s11 * s12 * (nu * nv) * α12 * β12) ^ ((1 : ℝ) / 2) := by rw [hc021_bd]
          have hsq120 : (‖H.det * G.det‖ * v0 c120) ^ ((1 : ℝ) / 2) ≤
              (s01 * s11 * s12 * α01 * β01) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (mul_nonneg hdet_pos.le ((by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _))) hc120_bd (by norm_num)
          have hL_eq : ‖H.det * G.det‖ ^ 2 * (v0 c201 * (v0 c021) ^ ((1 : ℝ) / 2) * (v0 c120) ^ ((1 : ℝ) / 2)) =
              (‖H.det * G.det‖ * v0 c201) * (‖H.det * G.det‖ * v0 c021) ^ ((1 : ℝ) / 2) *
                (‖H.det * G.det‖ * v0 c120) ^ ((1 : ℝ) / 2) := by
            rw [Real.mul_rpow hdet_pos.le ((by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _)), Real.mul_rpow hdet_pos.le ((by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _))]
            have hd2 : ‖H.det * G.det‖ * ‖H.det * G.det‖ ^ ((1 : ℝ) / 2) * ‖H.det * G.det‖ ^ ((1 : ℝ) / 2) =
                ‖H.det * G.det‖ ^ 2 := by
              rw [mul_assoc, ← Real.rpow_add hdet_pos]; norm_num; ring
            calc ‖H.det * G.det‖ ^ 2 * (v0 c201 * (v0 c021) ^ ((1 : ℝ) / 2) * (v0 c120) ^ ((1 : ℝ) / 2))
                = (‖H.det * G.det‖ * ‖H.det * G.det‖ ^ ((1 : ℝ) / 2) * ‖H.det * G.det‖ ^ ((1 : ℝ) / 2)) *
                    (v0 c201 * (v0 c021) ^ ((1 : ℝ) / 2) * (v0 c120) ^ ((1 : ℝ) / 2)) := by rw [hd2]
              _ = _ := by ring
          rw [hL_eq, hc201_bd, hsq021]
          have hmul_le := mul_le_mul_of_nonneg_left hsq120
            (mul_nonneg
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs01_pos.le hs02_pos.le) (mul_nonneg huC_pos.le hvC_pos.le)) (show 0 ≤ α02 from norm_nonneg _)) (show 0 ≤ β02 from norm_nonneg _))
              (Real.rpow_nonneg
                (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs11_pos.le hs12_pos.le) (mul_nonneg huC_pos.le hvC_pos.le)) (show 0 ≤ α12 from norm_nonneg _)) (show 0 ≤ β12 from norm_nonneg _)) ((1 : ℝ) / 2)))
          refine hmul_le.trans ?_
          have hA_eq : (s01 * s02 * (nu * nv) * α02 * β02) * (s11 * s12 * (nu * nv) * α12 * β12) ^ ((1 : ℝ) / 2) *
              (s01 * s11 * s12 * α01 * β01) ^ ((1 : ℝ) / 2) =
              (s01 ^ ((3 : ℝ) / 2) * s02 * s11 * s12 * (nu * nv) ^ ((3 : ℝ) / 2)) *
                ((α02 ^ 2 * α12 * α01) ^ ((1 : ℝ) / 2) * (β02 ^ 2 * β12 * β01) ^ ((1 : ℝ) / 2)) := by
            have hnn_α : 0 ≤ α02 := norm_nonneg _; have hnn_α1 : 0 ≤ α12 := norm_nonneg _
            have hnn_α01 : 0 ≤ α01 := Real.sqrt_nonneg _
            have hnn_β : 0 ≤ β02 := norm_nonneg _; have hnn_β1 : 0 ≤ β12 := norm_nonneg _
            have hnn_β01 : 0 ≤ β01 := Real.sqrt_nonneg _
            have h12 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x * y) ^ ((1 : ℝ) / 2) = x ^ ((1 : ℝ) / 2) * y ^ ((1 : ℝ) / 2) :=
              fun x y hx hy => Real.mul_rpow hx hy
            have hsq_half : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ ((1 : ℝ) / 2) = x := fun x hx => by
              rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; norm_num
            have hx_32 : ∀ x : ℝ, 0 < x → x * x ^ ((1 : ℝ) / 2) = x ^ ((3 : ℝ) / 2) := fun x hx => by
              calc x * x ^ ((1 : ℝ) / 2) = x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
                _ = x ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hx _ _).symm
                _ = x ^ ((3 : ℝ) / 2) := by norm_num
            have hx_11 : ∀ x : ℝ, 0 < x → x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := fun x hx => by
              rw [← Real.rpow_add hx]; norm_num
            repeat rw [Real.mul_rpow (by positivity) (by positivity)]
            rw [hsq_half α02 hnn_α, hsq_half β02 hnn_β]
            calc s01 * s02 * (nu * nv) * α02 * β02 *
                  (s11 ^ ((1 : ℝ) / 2) * s12 ^ ((1 : ℝ) / 2) * (nu ^ ((1 : ℝ) / 2) * nv ^ ((1 : ℝ) / 2)) * α12 ^ ((1 : ℝ) / 2) * β12 ^ ((1 : ℝ) / 2)) *
                  (s01 ^ ((1 : ℝ) / 2) * s11 ^ ((1 : ℝ) / 2) * s12 ^ ((1 : ℝ) / 2) * α01 ^ ((1 : ℝ) / 2) * β01 ^ ((1 : ℝ) / 2))
                = (s01 * s01 ^ ((1 : ℝ) / 2)) * s02 * (s11 ^ ((1 : ℝ) / 2) * s11 ^ ((1 : ℝ) / 2)) *
                  (s12 ^ ((1 : ℝ) / 2) * s12 ^ ((1 : ℝ) / 2)) * ((nu * nu ^ ((1 : ℝ) / 2)) * (nv * nv ^ ((1 : ℝ) / 2))) *
                  ((α02 * α12 ^ ((1 : ℝ) / 2) * α01 ^ ((1 : ℝ) / 2)) * (β02 * β12 ^ ((1 : ℝ) / 2) * β01 ^ ((1 : ℝ) / 2))) := by ring
              _ = _ := by
                  rw [hx_32 s01 hs01_pos, hx_11 s11 hs11_pos, hx_11 s12 hs12_pos, hx_32 nu huC_pos, hx_32 nv hvC_pos]
          rw [hA_eq]
          have hang_prod : (α02 ^ 2 * α12 * α01) ^ ((1 : ℝ) / 2) * (β02 ^ 2 * β12 * β01) ^ ((1 : ℝ) / 2) ≤ 16 / 27 := by
            have hL1 := Real.rpow_le_rpow (by positivity) hangleL (by norm_num : (0 : ℝ) ≤ 1 / 2)
            have hR1 := Real.rpow_le_rpow (by positivity) hangleR (by norm_num : (0 : ℝ) ≤ 1 / 2)
            calc (α02 ^ 2 * α12 * α01) ^ ((1 : ℝ) / 2) * (β02 ^ 2 * β12 * β01) ^ ((1 : ℝ) / 2)
                ≤ (16 / 27 : ℝ) ^ ((1 : ℝ) / 2) * (16 / 27 : ℝ) ^ ((1 : ℝ) / 2) :=
                  mul_le_mul hL1 hR1 (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by norm_num) _)
              _ = 16 / 27 := by rw [← Real.rpow_add (by norm_num)]; norm_num
          nlinarith [show 0 ≤ s01 ^ ((3 : ℝ) / 2) * s02 * s11 * s12 * (nu * nv) ^ ((3 : ℝ) / 2) by positivity]
        -- Weighted AM–GM on the 5 energies `![s01^2, s02^2, s11^2, s12^2, (nu*nv)^2]` with weights `![3/4, 1/2, 1/2, 1/2, 3/4]`!
        have hamgm := weighted_amgm5_sum3
          (x := ![s01 ^ 2, s02 ^ 2, s11 ^ 2, s12 ^ 2, (nu * nv) ^ 2])
          (w := ![(3 / 4 : ℝ), 1 / 2, 1 / 2, 1 / 2, 3 / 4])
          (fun i => by fin_cases i <;> exact sq_nonneg _)
          (fun i => by fin_cases i <;> norm_num)
          (by simp [Fin.sum_univ_five]; norm_num)
        have hsum_frob : ∑ i : Fin 5, (![s01 ^ 2, s02 ^ 2, s11 ^ 2, s12 ^ 2, (nu * nv) ^ 2] i) =
            ∑ i : Fin 3, frobNormSq (B i) := by
          rw [Fin.sum_univ_five, Fin.sum_univ_three, hfrob0, hfrob1, hB2_frob]
          simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        have hnum_eq : ∏ i : Fin 5, (![s01 ^ 2, s02 ^ 2, s11 ^ 2, s12 ^ 2, (nu * nv) ^ 2] i) ^ (![(3 / 4 : ℝ), 1 / 2, 1 / 2, 1 / 2, 3 / 4] i) =
            s01 ^ ((3 : ℝ) / 2) * s02 * s11 * s12 * (nu * nv) ^ ((3 : ℝ) / 2) := by
          rw [Fin.prod_univ_five]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hsqp : ∀ x p : ℝ, 0 ≤ x → (x ^ 2) ^ p = x ^ (2 * p) := fun x p hx => by
            rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; push_cast; rfl
          rw [hsqp s01 (3/4) hs01_pos.le, hsqp s02 (1/2) hs02_pos.le, hsqp s11 (1/2) hs11_pos.le,
            hsqp s12 (1/2) hs12_pos.le, hsqp (nu * nv) (3/4) (by positivity)]
          norm_num
        have hden_eq : ∏ i : Fin 5, (![(3 / 4 : ℝ), 1 / 2, 1 / 2, 1 / 2, 3 / 4] i) ^ (![(3 / 4 : ℝ), 1 / 2, 1 / 2, 1 / 2, 3 / 4] i) =
            9 / (16 * Real.sqrt 6) := by
          rw [Fin.prod_univ_five]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have hposL : 0 < (3 / 4 : ℝ) ^ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) *
              (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (3 / 4 : ℝ) := by positivity
          have hposR : 0 < (9 : ℝ) / (16 * Real.sqrt 6) := by positivity
          have hsq : ((3 / 4 : ℝ) ^ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) *
              (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (3 / 4 : ℝ)) ^ (2 : ℕ) = (9 / (16 * Real.sqrt 6)) ^ (2 : ℕ) := by
            have hA : (3 / 4 : ℝ) ^ (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (3 / 4 : ℝ) = (3 / 4 : ℝ) ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_add (by norm_num)]; norm_num
            have hB : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
            have hre : (3 / 4 : ℝ) ^ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) *
                (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ (3 / 4 : ℝ) =
                (3 / 4 : ℝ) ^ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
              rw [← hA, ← hB]; ring
            rw [hre, mul_pow, rpow_pow_nat (by norm_num), rpow_pow_nat (by norm_num),
              div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
            norm_num
          exact (pow_left_inj₀ hposL.le hposR.le (by norm_num : 2 ≠ 0)).mp hsq
        rw [hsum_frob, hnum_eq, hden_eq] at hamgm
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.rpow_one]
        have hconst : 3 * Real.sqrt 6 * (16 / 27 : ℝ) = 1 / (9 / (16 * Real.sqrt 6)) := by
          have hsq6 : Real.sqrt 6 ≠ 0 := by positivity
          field_simp [hsq6]; ring
        calc 3 * Real.sqrt 6 * (v0 c201 * (v0 c021) ^ ((1 : ℝ) / 2) * (v0 c120) ^ ((1 : ℝ) / 2)) * ‖H.det * G.det‖ ^ 2
            = 3 * Real.sqrt 6 * (‖H.det * G.det‖ ^ 2 * (v0 c201 * (v0 c021) ^ ((1 : ℝ) / 2) * (v0 c120) ^ ((1 : ℝ) / 2))) := by ring
          _ ≤ 3 * Real.sqrt 6 * ((16 / 27 : ℝ) * (s01 ^ ((3 : ℝ) / 2) * s02 * s11 * s12 * (nu * nv) ^ ((3 : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = (s01 ^ ((3 : ℝ) / 2) * s02 * s11 * s12 * (nu * nv) ^ ((3 : ℝ) / 2)) / (9 / (16 * Real.sqrt 6)) := by
              rw [← mul_assoc, hconst]; ring
          _ ≤ ((∑ i : Fin 3, frobNormSq (B i)) / 3) ^ 3 := hamgm
      have hpow16 := Real.rpow_le_rpow hRHS_pos.le hpow6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      refine hpow16.trans_eq ?_
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by unfold archObj; positivity)]
      norm_num
    have h6 := pow_le_pow_left₀ (Real.rpow_nonneg hRHS_pos.le _) h16 6
    refine le_trans ?_ h6
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hRHS_pos.le]; norm_num; try exact le_rfl
  · -- Finite place bound:
    intro w0
    have h201 : (w0 c201) ^ 2 ≤ (qFin w0 N) ^ 6 :=
      qFin_pow_six_ge_sq_coeff_detPencil3 N w0 α201 (by simp [α201, Fin.sum_univ_three])
    have h021 : (w0 c021) ^ 2 ≤ (qFin w0 N) ^ 6 :=
      qFin_pow_six_ge_sq_coeff_detPencil3 N w0 α021 (by simp [α021, Fin.sum_univ_three])
    have h120 : (w0 c120) ^ 2 ≤ (qFin w0 N) ^ 6 :=
      qFin_pow_six_ge_sq_coeff_detPencil3 N w0 α120 (by simp [α120, Fin.sum_univ_three])
    have hq_nn : 0 ≤ (qFin w0 N) ^ 6 := pow_nonneg (qFin_pos (by omega : 1 ≤ 3) hN_strict.1 w0).le 6
    have hp1 : w0 c201 ≤ ((qFin w0 N) ^ 6) ^ ((1 : ℝ) / 2) := by
      have h := Real.rpow_le_rpow (sq_nonneg _) h201 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [sq_rpow_eq (a := w0 c201) (w0.val.nonneg _), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
        Real.rpow_one] at h
    have hp2 : (w0 c021) ^ ((1 : ℝ) / 2) ≤ ((qFin w0 N) ^ 6) ^ ((1 : ℝ) / 4) := by
      have h := Real.rpow_le_rpow (sq_nonneg _) h021 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [sq_rpow_eq (a := w0 c021) (w0.val.nonneg _), show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at h
    have hp3 : (w0 c120) ^ ((1 : ℝ) / 2) ≤ ((qFin w0 N) ^ 6) ^ ((1 : ℝ) / 4) := by
      have h := Real.rpow_le_rpow (sq_nonneg _) h120 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [sq_rpow_eq (a := w0 c120) (w0.val.nonneg _), show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at h
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.rpow_one]
    calc w0 c201 * (w0 c021) ^ ((1 : ℝ) / 2) * (w0 c120) ^ ((1 : ℝ) / 2)
        ≤ ((qFin w0 N) ^ 6) ^ ((1 : ℝ) / 2) * ((qFin w0 N) ^ 6) ^ ((1 : ℝ) / 4) * ((qFin w0 N) ^ 6) ^ ((1 : ℝ) / 4) := by
          have h12 := mul_le_mul hp1 hp2 (Real.rpow_nonneg (w0.val.nonneg _) _) (Real.rpow_nonneg hq_nn _)
          exact mul_le_mul h12 hp3 (Real.rpow_nonneg (w0.val.nonneg _) _) (mul_nonneg (Real.rpow_nonneg hq_nn _) (Real.rpow_nonneg hq_nn _))
      _ = (qFin w0 N) ^ 6 := by
          rw [← Real.rpow_add (pow_pos (qFin_pos (by omega : 1 ≤ 3) hN_strict.1 w0) 6),
              ← Real.rpow_add (pow_pos (qFin_pos (by omega : 1 ≤ 3) hN_strict.1 w0) 6)]
          norm_num

end Pattern221

/-! ### Section 3: Pattern `(2, 1, 1, 1)` (`e^{2DB(M)} > 7 > 27/4`) -/

section Pattern2111

variable {K : Type} [Field K] [NumberField K]

/-- **3×3 Hermitian PSD Trace–Determinant AM–GM**:
for any `W : Matrix (Fin 3) (Fin 3) ℂ` with `W.PosSemidef`,
`((W.det).re) ≤ ((W.trace).re / 3) ^ 3`. -/
lemma det_re_le_trace_div_three_cubed {W : Matrix (Fin 3) (Fin 3) ℂ} (hW : W.PosSemidef) :
    (W.det).re ≤ ((W.trace).re / 3) ^ 3 := by
  let hH := hW.isHermitian
  let ev : Fin 3 → ℝ := hH.eigenvalues
  have hev_nn : ∀ i : Fin 3, 0 ≤ ev i := fun i => hW.eigenvalues_nonneg i
  have hdet_eq : W.det = ∏ i : Fin 3, (ev i : ℂ) := by
    have hspec := spectral_theorem_eq hH
    let U : Matrix (Fin 3) (Fin 3) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
    have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hUr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    have hdetU : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hUr, Matrix.det_one]
    conv_lhs => rw [hspec]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    calc U.det * (∏ i : Fin 3, (ev i : ℂ)) * Uᴴ.det
        = (U.det * Uᴴ.det) * ∏ i : Fin 3, (ev i : ℂ) := by ring
      _ = ∏ i : Fin 3, (ev i : ℂ) := by rw [hdetU, one_mul]
  have htr_eq : W.trace = ∑ i : Fin 3, (ev i : ℂ) := by
    have hspec := spectral_theorem_eq hH
    let U : Matrix (Fin 3) (Fin 3) ℂ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
    have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    conv_lhs => rw [hspec]
    rw [Matrix.trace_mul_cycle, hUl, Matrix.one_mul, Matrix.trace_diagonal]
  have hdet_re : (W.det).re = ev 0 * ev 1 * ev 2 := by
    rw [hdet_eq, Fin.prod_univ_three, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have htr_re : (W.trace).re = ev 0 + ev 1 + ev 2 := by
    rw [htr_eq, Fin.sum_univ_three, ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.ofReal_re]
  rw [hdet_re, htr_re]
  have hamgm := weighted_amgm3 (hev_nn 0) (hev_nn 1) (hev_nn 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num)
  have havg : (1 / 3 : ℝ) * ev 0 + (1 / 3 : ℝ) * ev 1 + (1 / 3 : ℝ) * ev 2 = (ev 0 + ev 1 + ev 2) / 3 := by ring
  rw [havg] at hamgm
  have hpow := pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hev_nn 0) _) (Real.rpow_nonneg (hev_nn 1) _))
      (Real.rpow_nonneg (hev_nn 2) _)) hamgm 3
  refine le_trans ?_ hpow
  rw [mul_pow, mul_pow, rpow_pow_nat (hev_nn 0), rpow_pow_nat (hev_nn 1), rpow_pow_nat (hev_nn 2)]
  norm_num

/-- **Left-scaling elimination** (`Q ≥ (det W).re / ‖det G‖^2`) for any tuple `N : Fin m → Mat_3(ℂ)`. -/
lemma archObj_pow_six_ge_gram_det {m : ℕ} (B0 : Fin m → Matrix (Fin 3) (Fin 3) ℂ)
    {H G : Matrix (Fin 3) (Fin 3) ℂ} (hH : IsUnit H.det) (hG : IsUnit G.det) :
    let W : Matrix (Fin 3) (Fin 3) ℂ := ∑ i : Fin m, (B0 i * G) * (B0 i * G)ᴴ
    (W.det).re / ‖G.det‖ ^ 2 ≤
      ((∑ i : Fin m, frobNormSq (H * B0 i * G)) / 3) ^ 3 / ‖H.det * G.det‖ ^ 2 := by
  intro W
  have hW_psd : W.PosSemidef := by
    have hgen : ∀ S : Finset (Fin m), (∑ i ∈ S, (B0 i * G) * (B0 i * G)ᴴ).PosSemidef := fun S => by
      induction S using Finset.cons_induction with
      | empty => simpa using Matrix.PosSemidef.zero
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        exact (Matrix.posSemidef_self_mul_conjTranspose (B0 a * G)).add ih
    exact hgen Finset.univ
  have hHWH_psd : (H * W * Hᴴ).PosSemidef := by
    simpa [Matrix.mul_assoc] using hW_psd.mul_mul_conjTranspose_same H
  have htr : ((H * W * Hᴴ).trace).re = ∑ i : Fin m, frobNormSq (H * B0 i * G) := by
    have hmul : H * W * Hᴴ = ∑ i : Fin m, (H * B0 i * G) * (H * B0 i * G)ᴴ := by
      dsimp only [W]; rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold frobNormSq
    dsimp only [Matrix.trace, Matrix.diag]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [Matrix.conjTranspose_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]
  have hdet : ((H * W * Hᴴ).det).re = ‖H.det‖ ^ 2 * (W.det).re := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def]
    have h1 : H.det * W.det * conj H.det = ((‖H.det‖ ^ 2 : ℝ) : ℂ) * W.det := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; ring
    rw [h1, Complex.re_ofReal_mul]
  have hamgm := det_re_le_trace_div_three_cubed hHWH_psd
  rw [htr, hdet] at hamgm
  have hHpos : 0 < ‖H.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hH.ne_zero)
  have hGpos : 0 < ‖G.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG.ne_zero)
  rw [norm_mul, mul_pow, div_le_div_iff₀ hGpos (mul_pos hHpos hGpos)]
  have := mul_le_mul_of_nonneg_right hamgm hGpos.le
  linarith

/-- **Key 2-vector projection geometric inequality** (Equation (15) in Case II of `(2, 1, 1, 1)`):
for any linearly independent vectors `u, b ∈ ℂ^3`, letting
`r = ∑ ‖u_k‖^2`, `s = ∑ ‖b_k‖^2`, `t = ∑ ‖u_k + b_k‖^2`, `Δ = r * s - ‖∑ conj(u_k) b_k‖^2`,
and `R = r*s/Δ`, `m = s*t/Δ`, `n = r*t/Δ`:
`0 < Δ`, `1 ≤ R`, `1 ≤ m`, `1 ≤ n`, and `64 / 27 ≤ R * m * n`. -/
lemma proj2_geom_ineqs {r s t zre zim : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht_eq : t = r + s + 2 * zre)
    (hΔ_pos : 0 < r * s - (zre ^ 2 + zim ^ 2)) :
    let Δ := r * s - (zre ^ 2 + zim ^ 2)
    let R := r * s / Δ
    let m := s * t / Δ
    let n := r * t / Δ
    0 < t ∧ 1 ≤ R ∧ 1 ≤ m ∧ 1 ≤ n ∧ (64 / 27 : ℝ) ≤ R * m * n := by
  intro Δ R m n
  have hΔ : 0 < Δ := hΔ_pos
  have hR : 1 ≤ R := by
    dsimp only [R]; rw [one_le_div hΔ]
    dsimp only [Δ]; nlinarith [sq_nonneg zre, sq_nonneg zim]
  have hst : Δ ≤ s * t := by
    dsimp only [Δ]; rw [ht_eq]
    nlinarith [sq_nonneg (s + zre), sq_nonneg zim]
  have hrt : Δ ≤ r * t := by
    dsimp only [Δ]; rw [ht_eq]
    nlinarith [sq_nonneg (r + zre), sq_nonneg zim]
  have ht_pos : 0 < t := by nlinarith
  have hm : 1 ≤ m := by dsimp only [m]; rw [one_le_div hΔ]; exact hst
  have hn : 1 ≤ n := by dsimp only [n]; rw [one_le_div hΔ]; exact hrt
  have hRmn : (64 / 27 : ℝ) ≤ R * m * n := by
    -- Let `ρ = √(zre^2 + zim^2) / √(r * s) ∈ [0, 1)`; then `t ≥ 2 √(r*s) (1 - ρ)` and `Δ = r*s*(1 - ρ^2)`!
    let ρ : ℝ := Real.sqrt (zre ^ 2 + zim ^ 2) / Real.sqrt (r * s)
    have hρ_nn : 0 ≤ ρ := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hρ_sq : ρ ^ 2 = (zre ^ 2 + zim ^ 2) / (r * s) := by
      dsimp only [ρ]; rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hΔ_eq : Δ = r * s * (1 - ρ ^ 2) := by
      dsimp only [Δ]; rw [hρ_sq]; field_simp [(mul_pos hr hs).ne']
    have hρ_lt1 : ρ < 1 := by
      have hsq : ρ ^ 2 < 1 := by
        rw [hρ_sq, div_lt_one (mul_pos hr hs)]; dsimp only [Δ] at hΔ; linarith
      nlinarith
    have hneg_zre : -zre ≤ ρ * Real.sqrt (r * s) := by
      have h1 : Real.sqrt (zre ^ 2 + zim ^ 2) = ρ * Real.sqrt (r * s) := by
        dsimp only [ρ]; field_simp [(Real.sqrt_pos.mpr (mul_pos hr hs)).ne']
      rw [← h1]
      have h2 : (-zre) ^ 2 ≤ zre ^ 2 + zim ^ 2 := by nlinarith [sq_nonneg zim]
      have h3 := Real.sqrt_le_sqrt h2
      exact (le_abs_self (-zre)).trans (by rwa [← Real.sqrt_sq_eq_abs])
    have ht_ge : 2 * Real.sqrt (r * s) * (1 - ρ) ≤ t := by
      rw [ht_eq]
      have h2rs : 2 * Real.sqrt (r * s) ≤ r + s := by
        have hsq : (Real.sqrt r - Real.sqrt s) ^ 2 ≥ 0 := sq_nonneg _
        have hmul : Real.sqrt (r * s) = Real.sqrt r * Real.sqrt s := Real.sqrt_mul hr.le s
        rw [hmul]; nlinarith [Real.sq_sqrt hr.le, Real.sq_sqrt hs.le]
      linarith
    have hRmn_eq : R * m * n = r ^ 2 * s ^ 2 * t ^ 2 / Δ ^ 3 := by dsimp only [R, m, n]; ring
    rw [hRmn_eq, le_div_iff₀ (pow_pos hΔ 3)]
    have ht_sq : 4 * (r * s) * (1 - ρ) ^ 2 ≤ t ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) ht_ge 2
      refine le_trans ?_ h
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring_nf; exact le_rfl
    have hpoly : (64 / 27 : ℝ) * (1 - ρ ^ 2) ^ 3 ≤ 4 * (1 - ρ) ^ 2 := by
      have hid : 4 * (1 - ρ) ^ 2 - (64 / 27 : ℝ) * (1 - ρ ^ 2) ^ 3 =
          (4 / 27 : ℝ) * (1 - ρ) ^ 2 * ((2 * ρ - 1) ^ 2 * (4 * ρ ^ 2 + 12 * ρ + 11)) := by ring
      have hnn : 0 ≤ (4 / 27 : ℝ) * (1 - ρ) ^ 2 * ((2 * ρ - 1) ^ 2 * (4 * ρ ^ 2 + 12 * ρ + 11)) := by
        have h1 : 0 ≤ 4 * ρ ^ 2 + 12 * ρ + 11 := by nlinarith
        positivity
      linarith
    calc (64 / 27 : ℝ) * Δ ^ 3
        = (r * s) ^ 3 * ((64 / 27 : ℝ) * (1 - ρ ^ 2) ^ 3) := by rw [hΔ_eq]; ring
      _ ≤ (r * s) ^ 3 * (4 * (1 - ρ) ^ 2) := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = r ^ 2 * s ^ 2 * (4 * (r * s) * (1 - ρ) ^ 2) := by ring
      _ ≤ r ^ 2 * s ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left ht_sq (by positivity)
  exact ⟨ht_pos, hR, hm, hn, hRmn⟩

/-- **Case II Exact Arch-Bound Algebra (subcase `x ≠ 0`)**:
given positive `D, Δ, R, m, n, t, X, Y, Z` with `R * t^2 / Δ = m * n` and `R * m * n ≥ 64 / 27`,
`4 * 2^(5/6) * Y^(2/3) * X^(1/6) * Z^(1/2) ≤ R + R * (t / D) + m * X^2 + n * Y^2 + m * Z^2 + (D * t / Δ) * Y^2 * Z^2`. -/
lemma caseII_x_ne_zero_bound {D Δ R m n t X Y Z : ℝ}
    (hD : 0 < D) (hΔ : 0 < Δ) (hR : 0 < R) (hm : 0 < m) (hn : 0 < n) (ht : 0 < t)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (hRmn_id : R * t ^ 2 / Δ = m * n) (hRmn : (64 / 27 : ℝ) ≤ R * m * n) :
    4 * (2 : ℝ) ^ ((5 : ℝ) / 6) * Y ^ ((2 : ℝ) / 3) * X ^ ((1 : ℝ) / 6) * Z ^ ((1 : ℝ) / 2) ≤
      R + R * (t / D) + m * X ^ 2 + n * Y ^ 2 + m * Z ^ 2 + (D * t / Δ) * Y ^ 2 * Z ^ 2 := by
  -- Step 1: `R*(t/D) + (D*t/Δ)*Y^2*Z^2 ≥ 2 √(mn) Y Z`!
  have h1 : 2 * Real.sqrt (m * n) * Y * Z ≤ R * (t / D) + (D * t / Δ) * Y ^ 2 * Z ^ 2 := by
    have hprod : (R * (t / D)) * ((D * t / Δ) * Y ^ 2 * Z ^ 2) = (Real.sqrt (m * n) * Y * Z) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← hRmn_id]
      field_simp [hD.ne', hΔ.ne']
    have hsq : 0 ≤ (Real.sqrt (R * (t / D)) - Real.sqrt ((D * t / Δ) * Y ^ 2 * Z ^ 2)) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt (R * (t / D)) * Real.sqrt ((D * t / Δ) * Y ^ 2 * Z ^ 2) = Real.sqrt (m * n) * Y * Z := by
      rw [← Real.sqrt_mul (by positivity), hprod, Real.sqrt_sq (by positivity)]
    nlinarith [Real.sq_sqrt (show 0 ≤ R * (t / D) by positivity),
      Real.sq_sqrt (show 0 ≤ (D * t / Δ) * Y ^ 2 * Z ^ 2 by positivity)]
  -- Step 2: `m (X^2 + Z^2) + n Y^2 ≥ 2 √(mn) Y √(X^2 + Z^2)`!
  have h2 : 2 * Real.sqrt (m * n) * Y * Real.sqrt (X ^ 2 + Z ^ 2) ≤ m * X ^ 2 + n * Y ^ 2 + m * Z ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt (m * (X ^ 2 + Z ^ 2)) - Real.sqrt (n * Y ^ 2)) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt (m * (X ^ 2 + Z ^ 2)) * Real.sqrt (n * Y ^ 2) = Real.sqrt (m * n) * Y * Real.sqrt (X ^ 2 + Z ^ 2) := by
      rw [← Real.sqrt_mul (by positivity),
        show m * (X ^ 2 + Z ^ 2) * (n * Y ^ 2) = (m * n) * Y ^ 2 * (X ^ 2 + Z ^ 2) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hY.le]
    nlinarith [Real.sq_sqrt (show 0 ≤ m * (X ^ 2 + Z ^ 2) by positivity),
      Real.sq_sqrt (show 0 ≤ n * Y ^ 2 by positivity)]
  -- Step 3: `√(X^2 + Z^2) + Z ≥ √(2 X Z) + Z ≥ 2 * 2^(1/4) * X^(1/4) * Z^(3/4)`!
  have h3 : 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) * Z ^ ((3 : ℝ) / 4) ≤ Real.sqrt (X ^ 2 + Z ^ 2) + Z := by
    have hxz : Real.sqrt (2 * X * Z) ≤ Real.sqrt (X ^ 2 + Z ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (X - Z)])
    have ham : 2 * Real.sqrt (Real.sqrt (2 * X * Z) * Z) ≤ Real.sqrt (2 * X * Z) + Z := by
      have hsq : 0 ≤ (Real.sqrt (Real.sqrt (2 * X * Z)) - Real.sqrt Z) ^ 2 := sq_nonneg _
      have hmul : Real.sqrt (Real.sqrt (2 * X * Z)) * Real.sqrt Z = Real.sqrt (Real.sqrt (2 * X * Z) * Z) :=
        (Real.sqrt_mul (Real.sqrt_nonneg _) Z).symm
      nlinarith [Real.sq_sqrt (Real.sqrt_nonneg (2 * X * Z)), Real.sq_sqrt hZ.le]
    have heq : 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) * Z ^ ((3 : ℝ) / 4) =
        2 * Real.sqrt (Real.sqrt (2 * X * Z) * Z) := by
      have hposL : 0 ≤ 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) * Z ^ ((3 : ℝ) / 4) := by positivity
      have hposR : 0 ≤ 2 * Real.sqrt (Real.sqrt (2 * X * Z) * Z) := by positivity
      have hp4 : (2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) * Z ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) =
          (2 * Real.sqrt (Real.sqrt (2 * X * Z) * Z)) ^ (4 : ℕ) := by
        have h4L : (2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4) * Z ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) =
            32 * X * Z ^ 3 := by
          repeat rw [mul_pow]
          rw [rpow_pow_nat (by norm_num), rpow_pow_nat hX.le, rpow_pow_nat hZ.le]
          norm_num
        have h4R : (2 * Real.sqrt (Real.sqrt (2 * X * Z) * Z)) ^ (4 : ℕ) = 32 * X * Z ^ 3 := by
          rw [mul_pow, show (Real.sqrt (Real.sqrt (2 * X * Z) * Z)) ^ 4 =
            ((Real.sqrt (Real.sqrt (2 * X * Z) * Z)) ^ 2) ^ 2 by ring,
            Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]; ring
        rw [h4L, h4R]
      exact (pow_left_inj₀ hposL hposR (by norm_num : 4 ≠ 0)).mp hp4
    linarith
  -- Step 4: `R + 4 * 2^(1/4) * √(mn) * Y * X^(1/4) * Z^(3/4) ≥ 3 * (2^(5/2) Rmn)^(1/3) * Y^(2/3) * X^(1/6) * Z^(1/2)`!
  let B := 2 * (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (m * n) * Y * X ^ ((1 : ℝ) / 4) * Z ^ ((3 : ℝ) / 4)
  have hcomb : R + 2 * B ≤ R + R * (t / D) + m * X ^ 2 + n * Y ^ 2 + m * Z ^ 2 + (D * t / Δ) * Y ^ 2 * Z ^ 2 := by
    have h4 : 2 * B ≤ 2 * Real.sqrt (m * n) * Y * (Real.sqrt (X ^ 2 + Z ^ 2) + Z) := by
      dsimp only [B]
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * Real.sqrt (m * n) * Y by positivity)
      linarith
    linarith
  have ham3 := weighted_amgm3 hR.le (show 0 ≤ B by positivity) (show 0 ≤ B by positivity)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num)
  have hRHS3 : 3 * (R ^ ((1 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) * B ^ ((1 : ℝ) / 3)) ≤ R + 2 * B := by linarith
  refine le_trans ?_ (hRHS3.trans hcomb)
  have hcube : (4 * (2 : ℝ) ^ ((5 : ℝ) / 6) * Y ^ ((2 : ℝ) / 3) * X ^ ((1 : ℝ) / 6) * Z ^ ((1 : ℝ) / 2)) ^ (3 : ℕ) ≤
      (3 * (R ^ ((1 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) * B ^ ((1 : ℝ) / 3))) ^ (3 : ℕ) := by
    have hL3 : (4 * (2 : ℝ) ^ ((5 : ℝ) / 6) * Y ^ ((2 : ℝ) / 3) * X ^ ((1 : ℝ) / 6) * Z ^ ((1 : ℝ) / 2)) ^ (3 : ℕ) =
        64 * (2 : ℝ) ^ ((5 : ℝ) / 2) * Y ^ 2 * X ^ ((1 : ℝ) / 2) * Z ^ ((3 : ℝ) / 2) := by
      repeat rw [mul_pow]
      rw [rpow_pow_nat (by norm_num), rpow_pow_nat hY.le, rpow_pow_nat hX.le, rpow_pow_nat hZ.le]
      norm_num
    have hR3 : (3 * (R ^ ((1 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) * B ^ ((1 : ℝ) / 3))) ^ (3 : ℕ) =
        27 * R * B ^ 2 := by
      repeat rw [mul_pow]
      rw [rpow_pow_nat hR.le, rpow_pow_nat (show 0 ≤ B by positivity)]
      norm_num; ring
    have hB2 : B ^ 2 = 4 * (2 : ℝ) ^ ((1 : ℝ) / 2) * (m * n) * Y ^ 2 * X ^ ((1 : ℝ) / 2) * Z ^ ((3 : ℝ) / 2) := by
      dsimp only [B]; repeat rw [mul_pow]
      rw [Real.sq_sqrt (by positivity),
        rpow_pow_nat (by norm_num), rpow_pow_nat hX.le, rpow_pow_nat hZ.le]
      norm_num
    have h2_52 : (2 : ℝ) ^ ((5 : ℝ) / 2) = 4 * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      have hpos1 : (0 : ℝ) ≤ (2 : ℝ) ^ ((5 : ℝ) / 2) := by positivity
      have hpos2 : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
      exact (pow_left_inj₀ hpos1 hpos2 (by norm_num : 2 ≠ 0)).mp (by
        rw [mul_pow, rpow_pow_nat (by norm_num), rpow_pow_nat (by norm_num)]; norm_num)
    rw [hL3, hR3, hB2, h2_52]
    have hfac : 27 * R * (4 * (2 : ℝ) ^ ((1 : ℝ) / 2) * (m * n) * Y ^ 2 * X ^ ((1 : ℝ) / 2) * Z ^ ((3 : ℝ) / 2)) =
        (27 * (R * m * n)) * (4 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Y ^ 2 * X ^ ((1 : ℝ) / 2) * Z ^ ((3 : ℝ) / 2)) := by ring
    have hfacL : 64 * (4 * (2 : ℝ) ^ ((1 : ℝ) / 2)) * Y ^ 2 * X ^ ((1 : ℝ) / 2) * Z ^ ((3 : ℝ) / 2) =
        64 * (4 * (2 : ℝ) ^ ((1 : ℝ) / 2) * Y ^ 2 * X ^ ((1 : ℝ) / 2) * Z ^ ((3 : ℝ) / 2)) := by ring
    rw [hfac, hfacL]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h13 := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rwa [← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 3,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h13

/-- **Case II Exact Arch-Bound Algebra (boundary subcase `x = 0`)**:
given positive `D, Δ, R, m, n, t, Y, Z` with `R * t^2 / Δ = m * n`, `1 ≤ R`, `1 ≤ m`, `R * m * n ≥ 64 / 27`,
`4 * (9/5)^(2/3) * (Y * Z)^(2/3) + (6/5) * Z ≤ R + R*(t/D) + m*Z^2 + n*Y^2 + m*Z^2*(D/t) + (D*t/Δ)*Y^2*Z^2`. -/
lemma caseII_x_eq_zero_bound {D Δ R m n t Y Z : ℝ}
    (hD : 0 < D) (hΔ : 0 < Δ) (hR : 1 ≤ R) (hm : 1 ≤ m) (hn : 0 < n) (ht : 0 < t)
    (hY : 0 < Y) (hZ : 0 < Z)
    (hRmn_id : R * t ^ 2 / Δ = m * n) (hRmn : (64 / 27 : ℝ) ≤ R * m * n) :
    4 * (9 / 5 : ℝ) ^ ((2 : ℝ) / 3) * (Y * Z) ^ ((2 : ℝ) / 3) + (6 / 5 : ℝ) * Z ≤
      R + R * (t / D) + m * Z ^ 2 + n * Y ^ 2 + m * Z ^ 2 * (D / t) + (D * t / Δ) * Y ^ 2 * Z ^ 2 := by
  have hRpos : 0 < R := by linarith
  have hmpos : 0 < m := by linarith
  -- Step 1: `R*(t/D) + (m*Z^2 + (t^2/Δ)*Y^2*Z^2)*(D/t) ≥ 2 Z √m √(R + n Y^2)`!
  have h1 : 2 * Z * Real.sqrt m * Real.sqrt (R + n * Y ^ 2) ≤
      R * (t / D) + m * Z ^ 2 * (D / t) + (D * t / Δ) * Y ^ 2 * Z ^ 2 := by
    have hsplit : m * Z ^ 2 * (D / t) + (D * t / Δ) * Y ^ 2 * Z ^ 2 =
        (D / t) * Z ^ 2 * (m + (t ^ 2 / Δ) * Y ^ 2) := by field_simp [ht.ne', hΔ.ne']
    rw [add_assoc, hsplit]
    have hprod : (R * (t / D)) * ((D / t) * Z ^ 2 * (m + (t ^ 2 / Δ) * Y ^ 2)) =
        (Z * Real.sqrt m * Real.sqrt (R + n * Y ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hmpos.le, Real.sq_sqrt (by positivity)]
      have hterm : R * (m + t ^ 2 / Δ * Y ^ 2) = m * (R + n * Y ^ 2) := by
        have : R * (t ^ 2 / Δ) = m * n := by rw [← mul_div_assoc, hRmn_id]
        linear_combination Y ^ 2 * this
      calc R * (t / D) * (D / t * Z ^ 2 * (m + t ^ 2 / Δ * Y ^ 2))
          = Z ^ 2 * (R * (m + t ^ 2 / Δ * Y ^ 2)) := by field_simp [hD.ne', ht.ne']
        _ = Z ^ 2 * (m * (R + n * Y ^ 2)) := by rw [hterm]
        _ = Z ^ 2 * m * (R + n * Y ^ 2) := by ring
    have hsq : 0 ≤ (Real.sqrt (R * (t / D)) - Real.sqrt ((D / t) * Z ^ 2 * (m + (t ^ 2 / Δ) * Y ^ 2))) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt (R * (t / D)) * Real.sqrt ((D / t) * Z ^ 2 * (m + (t ^ 2 / Δ) * Y ^ 2)) =
        Z * Real.sqrt m * Real.sqrt (R + n * Y ^ 2) := by
      rw [← Real.sqrt_mul (by positivity), hprod, Real.sqrt_sq (by positivity)]
    nlinarith [Real.sq_sqrt (show 0 ≤ R * (t / D) by positivity),
      Real.sq_sqrt (show 0 ≤ (D / t) * Z ^ 2 * (m + (t ^ 2 / Δ) * Y ^ 2) by positivity)]
  -- Step 2: Cauchy–Schwarz `√(R + n Y^2) ≥ (3/5) √R + (4/5) √n Y` and AM–GM `m Z^2 + n Y^2 ≥ 2 √(mn) Y Z`!
  have hcs : (3 / 5 : ℝ) * Real.sqrt R + (4 / 5 : ℝ) * Real.sqrt n * Y ≤ Real.sqrt (R + n * Y ^ 2) := by
    have hsq : ((3 / 5 : ℝ) * Real.sqrt R + (4 / 5 : ℝ) * Real.sqrt n * Y) ^ 2 ≤ R + n * Y ^ 2 := by
      nlinarith [sq_nonneg ((4 / 5 : ℝ) * Real.sqrt R - (3 / 5 : ℝ) * Real.sqrt n * Y),
        Real.sq_sqrt hRpos.le, Real.sq_sqrt hn.le]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity)] at h
  have ham2 : 2 * Real.sqrt (m * n) * Y * Z ≤ m * Z ^ 2 + n * Y ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt m * Z - Real.sqrt n * Y) ^ 2 := sq_nonneg _
    rw [Real.sqrt_mul hmpos.le]
    nlinarith [Real.sq_sqrt hmpos.le, Real.sq_sqrt hn.le]
  have hmid : R + (18 / 5 : ℝ) * Real.sqrt (m * n) * (Y * Z) + (6 / 5 : ℝ) * Z ≤
      R + R * (t / D) + m * Z ^ 2 + n * Y ^ 2 + m * Z ^ 2 * (D / t) + (D * t / Δ) * Y ^ 2 * Z ^ 2 := by
    have hRm : 1 ≤ Real.sqrt R * Real.sqrt m := by
      have h1 : 1 ≤ Real.sqrt R := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hR
      have h2 : 1 ≤ Real.sqrt m := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm
      nlinarith
    have hmul_cs := mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * Z * Real.sqrt m by positivity)
    rw [Real.sqrt_mul hmpos.le] at ham2 ⊢
    nlinarith
  -- Step 3: 3-term AM–GM on `R + (9/5) √(mn) YZ + (9/5) √(mn) YZ ≥ 4 (9/5)^(2/3) (YZ)^(2/3)`!
  let B := (9 / 5 : ℝ) * Real.sqrt (m * n) * (Y * Z)
  have ham3 := weighted_amgm3 hRpos.le (show 0 ≤ B by positivity) (show 0 ≤ B by positivity)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num)
  have hcube : (4 * (9 / 5 : ℝ) ^ ((2 : ℝ) / 3) * (Y * Z) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) ≤
      (3 * (R ^ ((1 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) * B ^ ((1 : ℝ) / 3))) ^ (3 : ℕ) := by
    have hL3 : (4 * (9 / 5 : ℝ) ^ ((2 : ℝ) / 3) * (Y * Z) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) =
        64 * (81 / 25 : ℝ) * (Y * Z) ^ 2 := by
      repeat rw [mul_pow]
      rw [rpow_pow_nat (by norm_num), rpow_pow_nat (by positivity)]
      norm_num; ring
    have hR3 : (3 * (R ^ ((1 : ℝ) / 3) * B ^ ((1 : ℝ) / 3) * B ^ ((1 : ℝ) / 3))) ^ (3 : ℕ) =
        27 * R * B ^ 2 := by
      repeat rw [mul_pow]
      rw [rpow_pow_nat hRpos.le, rpow_pow_nat (show 0 ≤ B by positivity)]
      norm_num; ring
    have hB2 : B ^ 2 = (81 / 25 : ℝ) * (m * n) * (Y * Z) ^ 2 := by
      dsimp only [B]; repeat rw [mul_pow]
      rw [Real.sq_sqrt (by positivity)]; ring
    rw [hL3, hR3, hB2]
    have hfac : 27 * R * (81 / 25 * (m * n) * (Y * Z) ^ 2) =
        (27 * (R * m * n)) * ((81 / 25 : ℝ) * (Y * Z) ^ 2) := by ring
    have hfacL : 64 * (81 / 25 : ℝ) * (Y * Z) ^ 2 = 64 * ((81 / 25 : ℝ) * (Y * Z) ^ 2) := by ring
    rw [hfac, hfacL]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h13 := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 3,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h13
  have h2B : R + 2 * B = R + (18 / 5 : ℝ) * Real.sqrt (m * n) * (Y * Z) := by dsimp only [B]; ring
  linarith

lemma four_mul_two_rpow_five_sixths_gt_seven : (7 : ℝ) < 4 * (2 : ℝ) ^ ((5 : ℝ) / 6) := by
  have h6 : (7 : ℝ) ^ (6 : ℕ) < (4 * (2 : ℝ) ^ ((5 : ℝ) / 6)) ^ (6 : ℕ) := by
    rw [mul_pow, rpow_pow_nat (by norm_num)]; norm_num
  by_contra hle; push Not at hle
  have := pow_le_pow_left₀ (by positivity) hle 6; linarith

lemma caseII_zero_const_gt_seven : (7 : ℝ) < 4 * (9 / 5 : ℝ) ^ ((2 : ℝ) / 3) + 6 / 5 := by
  have h3 : (29 / 5 : ℝ) ^ (3 : ℕ) < (4 * (9 / 5 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) := by
    rw [mul_pow, rpow_pow_nat (by norm_num)]; norm_num
  have h29 : (29 / 5 : ℝ) < 4 * (9 / 5 : ℝ) ^ ((2 : ℝ) / 3) := by
    by_contra hle; push Not at hle
    have := pow_le_pow_left₀ (by positivity) hle 3; linarith
  linarith

set_option maxHeartbeats 4800000 in
/-- **Pattern `(2, 1, 1, 1)` Exact Gap**:
Every strictly full tuple `M : Fin 4 → Mat_3(K)` with ranks `(2, 1, 1, 1)` over ANY number field `K`
satisfies `(1 / 2) * Real.log 7 ≤ DB M` (hence `gMin 3 ≤ DB M`). -/
theorem dim3_pattern_2111_DB_ge {M : Fin 4 → Matrix (Fin 3) (Fin 3) K}
    (hstrict : IsStrictlyFull M)
    (hr0 : (M 0).rank = 2) (hr1 : (M 1).rank = 1) (hr2 : (M 2).rank = 1) (hr3 : (M 3).rank = 1) :
    (1 / 2 : ℝ) * Real.log 7 ≤ DB M := by
  classical
  -- Step 1: Factor `M 1 = u0 v0ᵀ`, `M 2 = u1 v1ᵀ`, `M 3 = u2 v2ᵀ` and reduce to `![A, E00, E11, E22]`!
  have hfac1 : ∀ j : Fin 3, ∃ u v : Fin 3 → K, M j.succ = Matrix.of fun p q => u p * v q := fun j => by
    have hrj : (M j.succ).rank = 1 := by fin_cases j; exact hr1; exact hr2; exact hr3
    have hne : M j.succ ≠ 0 := fun h0 => by rw [h0, Matrix.rank_zero] at hrj; omega
    have hex : ∃ q0 : Fin 3, (fun p => M j.succ p q0) ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (by ext p q; exact congrFun (hall q) p)
    obtain ⟨q0, hq0⟩ := hex
    let u : Fin 3 → K := fun p => M j.succ p q0
    have hu_mem : u ∈ LinearMap.range (Matrix.toLin' (M j.succ)) :=
      ⟨Pi.single q0 1, by ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply, u]⟩
    have hsp : Submodule.span K {u} = LinearMap.range (Matrix.toLin' (M j.succ)) :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
        (by rw [finrank_span_singleton hq0]; exact hrj.symm)
    have hcol : ∀ q : Fin 3, ∃ c : K, (fun p => M j.succ p q) = c • u := fun q => by
      have hm : (fun p => M j.succ p q) ∈ Submodule.span K {u} := by
        rw [hsp]; exact ⟨Pi.single q 1, by ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm; exact ⟨c, hc.symm⟩
    choose v hv using hcol
    exact ⟨u, v, by ext p q; simpa [mul_comm] using congrFun (hv q) p⟩
  choose uF vF hMF using hfac1
  -- `uF 0, uF 1, uF 2` and `vF 0, vF 1, vF 2` are BOTH bases of `K^3`!
  let Umat : Matrix (Fin 3) (Fin 3) K := Matrix.of fun p j => uF j p
  let Vmat : Matrix (Fin 3) (Fin 3) K := Matrix.of fun j q => vF j q
  have hV_unit : IsUnit Vmat.det := by
    have hinj : Function.Injective (Matrix.toLin' Vmat) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx; by_contra hxne
      let L : Submodule K (Fin 3 → K) := Submodule.span K {x}
      have hL_dim : Module.finrank K L = 1 := finrank_span_singleton hxne
      have hgt := hstrict.2 L (fun h => by rw [h, finrank_bot] at hL_dim; omega)
        (fun h => by rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hL_dim; omega)
      have himg : imageSpan M L ≤ L.map (Matrix.toLin' (M 0)) := by
        unfold imageSpan; rw [iSup_le_iff]; intro i
        cases i using Fin.cases with
        | zero => exact le_rfl
        | succ j =>
          rw [Submodule.map_span_le]; rintro y hy; rw [Set.mem_singleton_iff.mp hy]
          have h0 : M j.succ *ᵥ x = 0 := by
            have hvx : dotProduct (vF j) x = 0 := by
              have h := congrFun hx j; simpa [Matrix.toLin'_apply, Matrix.mulVec, Vmat] using h
            ext p; rw [Matrix.mulVec, dotProduct]
            trans uF j p * dotProduct (vF j) x
            · rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by
                rw [hMF j, Matrix.of_apply]; ring
            · rw [hvx, mul_zero]; rfl
          change M j.succ *ᵥ x ∈ _; rw [h0]; exact Submodule.zero_mem _
      have hle := (Submodule.finrank_mono himg).trans (Submodule.finrank_map_le _ _)
      omega
    have hsurj := LinearMap.injective_iff_surjective.mp hinj
    let e := LinearEquiv.ofBijective (Matrix.toLin' Vmat) ⟨hinj, hsurj⟩
    have hinv : Vmat * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
      apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
      exact LinearMap.ext fun x => e.apply_symm_apply x
    have hd := congrArg Matrix.det hinv; rw [Matrix.det_mul, Matrix.det_one] at hd
    exact isUnit_iff_exists_inv.mpr ⟨_, hd⟩
  have hU_unit : IsUnit Umat.det := by
    have hstrictT := isStrictlyFull_transpose_of_isStrictlyFull hstrict
    have hinj : Function.Injective (Matrix.toLin' Umatᵀ) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx; by_contra hxne
      let L : Submodule K (Fin 3 → K) := Submodule.span K {x}
      have hL_dim : Module.finrank K L = 1 := finrank_span_singleton hxne
      have hgt := hstrictT.2 L (fun h => by rw [h, finrank_bot] at hL_dim; omega)
        (fun h => by rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hL_dim; omega)
      have himg : imageSpan (fun i => (M i)ᵀ) L ≤ L.map (Matrix.toLin' (M 0)ᵀ) := by
        unfold imageSpan; rw [iSup_le_iff]; intro i
        cases i using Fin.cases with
        | zero => exact le_rfl
        | succ j =>
          rw [Submodule.map_span_le]; rintro y hy; rw [Set.mem_singleton_iff.mp hy]
          have h0 : (M j.succ)ᵀ *ᵥ x = 0 := by
            have hux : dotProduct (uF j) x = 0 := by
              have h := congrFun hx j; simpa [Matrix.toLin'_apply, Matrix.mulVec, Umat] using h
            ext q; rw [Matrix.mulVec, dotProduct]
            trans vF j q * dotProduct (uF j) x
            · rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by
                rw [Matrix.transpose_apply, hMF j, Matrix.of_apply]; ring
            · rw [hux, mul_zero]; rfl
          change (M j.succ)ᵀ *ᵥ x ∈ _; rw [h0]; exact Submodule.zero_mem _
      have hle := (Submodule.finrank_mono himg).trans (Submodule.finrank_map_le _ _)
      omega
    have hsurj := LinearMap.injective_iff_surjective.mp hinj
    let e := LinearEquiv.ofBijective (Matrix.toLin' Umatᵀ) ⟨hinj, hsurj⟩
    have hinv : Umatᵀ * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
      apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
      exact LinearMap.ext fun x => e.apply_symm_apply x
    have hd := congrArg Matrix.det hinv; rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hd
    exact isUnit_iff_exists_inv.mpr ⟨_, hd⟩
  let H0 : Matrix (Fin 3) (Fin 3) K := Umat⁻¹
  let G0 : Matrix (Fin 3) (Fin 3) K := Vmat⁻¹
  have hH0_u : IsUnit H0.det := by
    have h := Matrix.det_mul Umat H0; rw [Matrix.mul_nonsing_inv _ hU_unit, Matrix.det_one] at h
    exact isUnit_iff_exists_inv.mpr ⟨Umat.det, mul_comm Umat.det H0.det ▸ h.symm⟩
  have hG0_u : IsUnit G0.det := by
    have h := Matrix.det_mul Vmat G0; rw [Matrix.mul_nonsing_inv _ hV_unit, Matrix.det_one] at h
    exact isUnit_iff_exists_inv.mpr ⟨Vmat.det, mul_comm Vmat.det G0.det ▸ h.symm⟩
  let A0 : Matrix (Fin 3) (Fin 3) K := H0 * M 0 * G0
  let mkStd : Matrix (Fin 3) (Fin 3) K → Fin 4 → Matrix (Fin 3) (Fin 3) K := fun A =>
    ![A, Matrix.single 0 0 1, Matrix.single 1 1 1, Matrix.single 2 2 1]
  have hN0_eq : (fun i => H0 * M i * G0) = mkStd A0 := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      have hMj_eq : M j.succ = Umat * Matrix.single j j (1 : K) * Vmat := by
        ext p q; rw [hMF j, Matrix.of_apply, Matrix.mul_apply]
        rw [Finset.sum_eq_single j]
        · rw [Matrix.mul_apply, Finset.sum_eq_single j]
          · simp [Umat, Vmat, Matrix.single_apply]
          · intro r _ hr; simp [Matrix.single_apply, Ne.symm hr]
          · intro hm; exact absurd (Finset.mem_univ j) hm
        · intro s _ hs; rw [Matrix.mul_apply, Finset.sum_eq_zero fun r _ => by simp [Matrix.single_apply, Ne.symm hs], zero_mul]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      have hres : H0 * M j.succ * G0 = Matrix.single j j (1 : K) := by
        rw [hMj_eq]; dsimp only [H0, G0]
        calc Umat⁻¹ * (Umat * Matrix.single j j 1 * Vmat) * Vmat⁻¹
            = (Umat⁻¹ * Umat) * Matrix.single j j 1 * (Vmat * Vmat⁻¹) := by simp only [Matrix.mul_assoc]
          _ = Matrix.single j j 1 := by rw [Matrix.nonsing_inv_mul _ hU_unit, Matrix.mul_nonsing_inv _ hV_unit, Matrix.one_mul, Matrix.mul_one]
      rw [hres]; fin_cases j <;> rfl
  have hN0_DB : DB (mkStd A0) = DB M := by
    rw [← hN0_eq]; exact DB_mul_mul (by omega : 1 ≤ 3) hstrict.1 hH0_u hG0_u
  have hN0_strict : IsStrictlyFull (mkStd A0) := by
    rw [← hN0_eq]
    refine ⟨isFull_mul_mul hH0_u hG0_u hstrict.1, fun U hbot htop => ?_⟩
    have hH_inj : Function.Injective (Matrix.toLin' H0) := fun x y h => by
      simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH0_u] using
        congrArg (Matrix.toLin' H0⁻¹) h
    have hG_inj : Function.Injective (Matrix.toLin' G0) := fun x y h => by
      simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG0_u] using
        congrArg (Matrix.toLin' G0⁻¹) h
    let U' := U.map (Matrix.toLin' G0)
    have hU'_dim : Module.finrank K U' = Module.finrank K U := finrank_map_eq_of_inj hG_inj U
    have himg : imageSpan (fun i => H0 * M i * G0) U = (imageSpan M U').map (Matrix.toLin' H0) := by
      unfold imageSpan; rw [Submodule.map_iSup]; refine iSup_congr fun i => ?_
      ext v; simp only [Submodule.mem_map, Matrix.toLin'_apply, U']
      exact ⟨fun ⟨u, hu, h⟩ => ⟨M i *ᵥ (G0 *ᵥ u), ⟨G0 *ᵥ u, ⟨u, hu, rfl⟩, rfl⟩, by
          rw [← h]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩,
        fun ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, h⟩ => ⟨u, hu, by rw [← h]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩⟩
    rw [himg, finrank_map_eq_of_inj hH_inj, ← hU'_dim]
    exact hstrict.2 U' (fun h => hbot (Submodule.finrank_eq_zero.mp (by rw [← hU'_dim, h, finrank_bot])))
      (fun h => htop (Submodule.eq_top_of_finrank_eq (by rw [← hU'_dim, h, finrank_top])))
  have hA0_rk : A0.rank = 2 := by
    have hH_inj : Function.Injective (Matrix.toLin' H0) := fun x y h => by
      simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH0_u] using
        congrArg (Matrix.toLin' H0⁻¹) h
    have hG_surj : Function.Surjective (Matrix.toLin' G0) := fun y =>
      ⟨G0⁻¹ *ᵥ y, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG0_u]⟩
    change Module.finrank K (LinearMap.range (Matrix.toLin' (H0 * M 0 * G0))) = 2
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.range_comp, LinearMap.range_eq_top.mpr hG_surj,
      Submodule.map_top, LinearMap.range_comp, finrank_map_eq_of_inj hH_inj]; exact hr0
  -- Helper: conjugating `mkStd A` by a simultaneous coordinate permutation `σ` preserves `DB`, `IsStrictlyFull`, and `rank`!
  have hperm_std : ∀ (A : Matrix (Fin 3) (Fin 3) K) (σ : Equiv.Perm (Fin 3)),
      IsStrictlyFull (mkStd A) →
      let A' : Matrix (Fin 3) (Fin 3) K := A.submatrix σ σ
      DB (mkStd A') = DB (mkStd A) ∧ IsStrictlyFull (mkStd A') ∧ A'.rank = A.rank := fun A σ hst => by
    intro A'
    let P : Matrix (Fin 3) (Fin 3) K := Matrix.of fun p r => if σ p = r then 1 else 0
    have hP_u : IsUnit P.det := by
      have h1 : P = (1 : Matrix (Fin 3) (Fin 3) K).submatrix σ id := by ext p r; simp [P, Matrix.one_apply]
      rw [h1, Matrix.det_permute, Matrix.det_one, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hPT_u : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact hP_u
    have hconj : ∀ X : Matrix (Fin 3) (Fin 3) K, P * X * Pᵀ = X.submatrix σ σ := fun X => by
      ext p q; dsimp only [P]
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ q)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (σ p)]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro s _ hs; simp [Matrix.transpose_apply, Ne.symm hs]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    let τ : Equiv.Perm (Fin 4) :=
      { toFun := Fin.cases 0 (fun j => (σ j).succ)
        invFun := Fin.cases 0 (fun j => (σ.symm j).succ)
        left_inv := Fin.cases rfl (fun j => by simp)
        right_inv := Fin.cases rfl (fun j => by simp) }
    have hrel : mkStd A' = (fun i => P * mkStd A (τ i) * Pᵀ) := by
      have hmkStd_succ : ∀ j : Fin 3, mkStd A j.succ = Matrix.single j j (1 : K) := fun j => by
        fin_cases j <;> rfl
      have hmkStd_succ' : ∀ j : Fin 3, mkStd A' j.succ = Matrix.single j j (1 : K) := fun j => by
        fin_cases j <;> rfl
      funext i; rw [hconj]
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [hmkStd_succ' j, show τ j.succ = (σ j).succ from rfl, hmkStd_succ (σ j)]
        ext p q
        simp only [Matrix.submatrix_apply, Matrix.single_apply]
        exact if_congr (by simp [σ.injective.eq_iff]) rfl rfl
    have hDB_eq : DB (mkStd A') = DB (mkStd A) := by
      rw [hrel]
      exact (DB_mul_mul (by omega : 1 ≤ 3) (isStrictlyFull_comp_equiv hst τ).1 hP_u hPT_u).trans (DB_comp_equiv (mkStd A) τ)
    have hst' : IsStrictlyFull (mkStd A') := by
      rw [hrel]
      have hs0 := isStrictlyFull_comp_equiv hst τ
      refine ⟨isFull_mul_mul hP_u hPT_u hs0.1, fun U hbot htop => ?_⟩
      have hP_inj : Function.Injective (Matrix.toLin' P) := fun x y h => by
        simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP_u] using congrArg (Matrix.toLin' P⁻¹) h
      have hPT_inj : Function.Injective (Matrix.toLin' Pᵀ) := fun x y h => by
        simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPT_u] using congrArg (Matrix.toLin' Pᵀ⁻¹) h
      let U' := U.map (Matrix.toLin' Pᵀ)
      have hU'_dim : Module.finrank K U' = Module.finrank K U := finrank_map_eq_of_inj hPT_inj U
      have himg : imageSpan (fun i => P * mkStd A (τ i) * Pᵀ) U = (imageSpan (mkStd A ∘ τ) U').map (Matrix.toLin' P) := by
        unfold imageSpan; rw [Submodule.map_iSup]; refine iSup_congr fun i => ?_
        ext v; simp only [Submodule.mem_map, Matrix.toLin'_apply, U', Function.comp_apply]
        exact ⟨fun ⟨u, hu, h⟩ => ⟨mkStd A (τ i) *ᵥ (Pᵀ *ᵥ u), ⟨Pᵀ *ᵥ u, ⟨u, hu, rfl⟩, rfl⟩, by
            rw [← h]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩,
          fun ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, h⟩ => ⟨u, hu, by rw [← h]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩⟩
      rw [himg, finrank_map_eq_of_inj hP_inj, ← hU'_dim]
      exact hs0.2 U' (fun h => hbot (Submodule.finrank_eq_zero.mp (by rw [← hU'_dim, h, finrank_bot])))
        (fun h => htop (Submodule.eq_top_of_finrank_eq (by rw [← hU'_dim, h, finrank_top])))
    have hrk' : A'.rank = A.rank := by
      have hP_inj : Function.Injective (Matrix.toLin' P) := fun x y h => by
        simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP_u] using congrArg (Matrix.toLin' P⁻¹) h
      have hPT_surj : Function.Surjective (Matrix.toLin' Pᵀ) := fun y =>
        ⟨Pᵀ⁻¹ *ᵥ y, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hPT_u]⟩
      change Module.finrank K (LinearMap.range (Matrix.toLin' (A.submatrix σ σ))) = _
      rw [← hconj A, Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.range_comp,
        LinearMap.range_eq_top.mpr hPT_surj, Submodule.map_top, LinearMap.range_comp, finrank_map_eq_of_inj hP_inj]; rfl
    exact ⟨hDB_eq, hst', hrk'⟩
  -- Helper: every row and column of `A` in strictly full `mkStd A` has a nonzero off-diagonal entry!
  have hoff_diag : ∀ (A : Matrix (Fin 3) (Fin 3) K), IsStrictlyFull (mkStd A) →
      (∀ p : Fin 3, ∃ q : Fin 3, q ≠ p ∧ A p q ≠ 0) ∧ (∀ q : Fin 3, ∃ p : Fin 3, p ≠ q ∧ A p q ≠ 0) := fun A hst => by
    have hmkStd_succ : ∀ j : Fin 3, mkStd A j.succ = Matrix.single j j (1 : K) := fun j => by
      fin_cases j <;> rfl
    constructor
    · intro p; by_contra hall; push Not at hall
      let U : Submodule K (Fin 3 → K) :=
        { carrier := {v | v p = 0}
          add_mem' := fun {a b} ha hb => by change a p + b p = 0; rw [Set.mem_setOf_eq] at ha hb; simp [ha, hb]
          zero_mem' := rfl
          smul_mem' := fun c {x} hx => by change c * x p = 0; rw [Set.mem_setOf_eq] at hx; simp [hx] }
      have hU_dim : Module.finrank K U = 2 := by
        let φ : (Fin 3 → K) →ₗ[K] K := LinearMap.proj p
        have hker : LinearMap.ker φ = U := rfl
        have hsurj : Function.Surjective φ := fun c => ⟨Pi.single p c, by simp [φ]⟩
        have hrt := LinearMap.finrank_range_add_finrank_ker φ
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin, hker] at hrt
        omega
      have hgt := hst.2 U (fun h => by rw [h, finrank_bot] at hU_dim; omega)
        (fun h => by rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hU_dim; omega)
      have himg : imageSpan (mkStd A) U ≤ U := by
        unfold imageSpan; rw [iSup_le_iff]; intro i; rintro _ ⟨v, hv, rfl⟩
        change (mkStd A i *ᵥ v) p = 0
        have hvp : v p = 0 := hv
        cases i using Fin.cases with
        | zero =>
          change (A *ᵥ v) p = 0
          rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun q _ => ?_
          by_cases hqp : q = p
          · subst hqp; rw [hvp, mul_zero]
          · rw [hall q hqp, zero_mul]
        | succ j =>
          rw [hmkStd_succ j, Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun q _ => ?_
          by_cases hpj : p = j
          · subst hpj; by_cases hqp : q = p
            · subst hqp; rw [hvp, mul_zero]
            · simp [Matrix.single_apply, Ne.symm hqp]
          · simp [Matrix.single_apply, Ne.symm hpj]
      have hle := Submodule.finrank_mono himg; omega
    · intro q; by_contra hall; push Not at hall
      let U : Submodule K (Fin 3 → K) := Submodule.span K {(Pi.single q 1 : Fin 3 → K)}
      have hU_dim : Module.finrank K U = 1 := finrank_span_singleton (fun h => by have := congrFun h q; simp at this)
      have hgt := hst.2 U (fun h => by rw [h, finrank_bot] at hU_dim; omega)
        (fun h => by rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hU_dim; omega)
      have himg : imageSpan (mkStd A) U ≤ U := by
        unfold imageSpan; rw [iSup_le_iff]; intro i; rw [Submodule.map_span_le]; rintro _ rfl
        change mkStd A i *ᵥ (Pi.single q 1 : Fin 3 → K) ∈ U
        cases i using Fin.cases with
        | zero =>
          change A *ᵥ (Pi.single q 1 : Fin 3 → K) ∈ U
          have hv : A *ᵥ (Pi.single q 1 : Fin 3 → K) = A q q • (Pi.single q 1 : Fin 3 → K) := by
            ext p; by_cases hpq : p = q
            · subst hpq; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
            · simp [Matrix.mulVec, dotProduct, Pi.single_apply, hall p hpq, hpq]
          rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        | succ j =>
          rw [hmkStd_succ j]
          have hv : Matrix.single j j (1 : K) *ᵥ (Pi.single q 1 : Fin 3 → K) =
              (if q = j then (1 : K) else 0) • (Pi.single q 1 : Fin 3 → K) := by
            ext p
            by_cases hqj : q = j
            · subst hqj; by_cases hpq : p = q
              · subst hpq; simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply]
              · simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply, hpq, Ne.symm hpq]
            · simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply, hqj, Ne.symm hqj]
          rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hle := Submodule.finrank_mono himg; omega
  -- Step 2: Analyze principal minors `c_j = adj(A0) j j` via `k ∈ ker(A0)` and `ℓ ∈ ker(A0ᵀ)`!
  -- Define principal `2 × 2` minors `pMinor A j`:
  let pMinor : Matrix (Fin 3) (Fin 3) K → Fin 3 → K := fun A j =>
    match j with
    | 0 => A 1 1 * A 2 2 - A 1 2 * A 2 1
    | 1 => A 0 0 * A 2 2 - A 0 2 * A 2 0
    | 2 => A 0 0 * A 1 1 - A 0 1 * A 1 0
  -- Case split on whether at least TWO principal minors of `A0` are nonzero!
  rw [← hN0_DB]
  by_cases htwo : ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧ pMinor A0 j1 ≠ 0 ∧ pMinor A0 j2 ≠ 0
  · -- **CASE I**: At least two nonzero principal minors → permute so `pMinor A 1 ≠ 0 ∧ pMinor A 2 ≠ 0`, prove `e^{2DB} ≥ 3√6 > 7`!
    obtain ⟨j1, j2, hj12, hc1, hc2⟩ := htwo
    have hex_j0 : ∃ j0 : Fin 3, j0 ≠ j1 ∧ j0 ≠ j2 := by
      fin_cases j1 <;> fin_cases j2 <;> first | exact absurd rfl hj12 | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
    obtain ⟨j0, hj01, hj02⟩ := hex_j0
    let σ : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective ![j0, j1, j2] (Finite.injective_iff_bijective.mp fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> first | exact absurd hab hj01 | exact absurd hab.symm hj01 | exact absurd hab hj02 | exact absurd hab.symm hj02 | exact absurd hab hj12 | exact absurd hab.symm hj12)
    obtain ⟨hDB_p, hst_p, hrk_p⟩ := hperm_std A0 σ hN0_strict
    let A : Matrix (Fin 3) (Fin 3) K := A0.submatrix σ σ
    have hA_rk : A.rank = 2 := by rw [hrk_p, hA0_rk]
    have hp1_ne : pMinor A 1 ≠ 0 := by
      have h1 : pMinor A 1 = pMinor A0 j1 ∨ pMinor A 1 = -pMinor A0 j1 := by
        fin_cases j0 <;> fin_cases j1 <;> fin_cases j2 <;>
          first | exact absurd rfl hj01 | exact absurd rfl hj02 | exact absurd rfl hj12 |
            (left; simp [pMinor, A, σ]; try ring)
      rcases h1 with h | h <;> rw [h]
      · exact hc1
      · exact neg_ne_zero.mpr hc1
    have hp2_ne : pMinor A 2 ≠ 0 := by
      have h2 : pMinor A 2 = pMinor A0 j2 ∨ pMinor A 2 = -pMinor A0 j2 := by
        fin_cases j0 <;> fin_cases j1 <;> fin_cases j2 <;>
          first | exact absurd rfl hj01 | exact absurd rfl hj02 | exact absurd rfl hj12 |
            (left; simp [pMinor, A, σ]; try ring)
      rcases h2 with h | h <;> rw [h]
      · exact hc2
      · exact neg_ne_zero.mpr hc2
    rw [← hDB_p]
    -- Show `pMinor A 1` and `pMinor A 2` are coefficients of `detPencil3 (mkStd A)` at `α1 = 2 e_0 + e_2` and `α2 = 2 e_0 + e_3`!
    let α1 : Fin 4 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 2 1
    let α2 : Fin 4 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 3 1
    have hcoeff_pMinor : ∀ (j : Fin 3),
        (detPencil3 (mkStd A)).coeff (Finsupp.single 0 2 + Finsupp.single j.succ 1) = pMinor A j := fun j => by
      let φ : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 2) K :=
        MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i = 0 then MvPolynomial.X 0 else if i = j.succ then MvPolynomial.X 1 else 0)
      have hφ_det : φ (detPencil3 (mkStd A)) = detPencil3 ![A, Matrix.single j j 1] := by
        unfold detPencil3
        have h1 := RingHom.map_det φ (∑ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) K) • (mkStd A i).map (MvPolynomial.C : K →+* MvPolynomial (Fin 4) K))
        rw [h1]; congr 1; ext p q
        fin_cases j <;> fin_cases p <;> fin_cases q <;>
          simp [φ, mkStd, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Fin.sum_univ_four, Fin.sum_univ_two, map_sum, Matrix.single_apply]
      have hφ_coeff : (φ (detPencil3 (mkStd A))).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) =
          (detPencil3 (mkStd A)).coeff (Finsupp.single 0 2 + Finsupp.single j.succ 1) := by
        conv_lhs => rw [MvPolynomial.as_sum (detPencil3 (mkStd A)), map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single (Finsupp.single 0 2 + Finsupp.single j.succ 1)]
        · simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          have hs0 : (0 : Fin 3).succ = 1 := rfl
          have hs1 : (1 : Fin 3).succ = 2 := rfl
          have hs2 : (2 : Fin 3).succ = 3 := rfl
          fin_cases j <;> (
            simp only [Fin.prod_univ_four, hs0, hs1, hs2, Fin.succ_mk, Fin.reduceFinMk, Finsupp.add_apply, Finsupp.single_apply,
              Fin.reduceEq, ↓reduceIte, add_zero, zero_add, pow_zero, pow_one, mul_one, one_mul]
            rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 2 * MvPolynomial.X 1 =
              MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 by
                simp only [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
              MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl])
        · intro γ _ hne
          simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          by_cases hother : ∀ i : Fin 4, i ≠ 0 → i ≠ j.succ → γ i = 0
          · have hprod : ∏ i : Fin 4, (if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)
                else if i = j.succ then MvPolynomial.X 1 else 0) ^ γ i =
                MvPolynomial.monomial (Finsupp.single 0 (γ 0) + Finsupp.single 1 (γ j.succ)) 1 := by
              have hs0 : (0 : Fin 3).succ = 1 := rfl
              have hs1 : (1 : Fin 3).succ = 2 := rfl
              have hs2 : (2 : Fin 3).succ = 3 := rfl
              fin_cases j <;> (
                simp only [Fin.prod_univ_four, hs0, hs1, hs2, Fin.succ_mk, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
                have := hother 1; have := hother 2; have := hother 3
                simp only [ne_eq, hs0, hs1, hs2, Fin.succ_mk, Fin.reduceFinMk, Fin.reduceEq, not_false_eq_true, forall_const] at *
                simp [*, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial])
            rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
            intro heq; apply hne; ext i
            have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) heq
            have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) heq
            by_cases hi0 : i = 0
            · subst hi0; simpa using h0
            · by_cases hij : i = j.succ
              · subst hij; simpa [Fin.succ_ne_zero] using h1
              · rw [hother i hi0 hij]; simp [hi0, hij]
          · push Not at hother; obtain ⟨i0, hi00, hi0j, hγi0⟩ := hother
            have hz : ∏ i : Fin 4, (if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)
                else if i = j.succ then MvPolynomial.X 1 else 0) ^ γ i = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi00, hi0j, zero_pow hγi0])
            rw [hz, mul_zero]; rfl
        · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
      rw [← hφ_coeff, hφ_det]
      let S : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) K) :=
        ∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) K) • (![A, Matrix.single j j 1] i).map (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)
      have hS : ∀ r c : Fin 3, S r c =
          MvPolynomial.C (A r c) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) +
          MvPolynomial.C ((Matrix.single j j (1 : K)) r c) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) := fun r c => by
        simp [S, Fin.sum_univ_two, Matrix.single_apply]; ring
      change (S.det).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = _
      rw [Matrix.det_fin_three]
      have hprod : ∀ r1 c1 r2 c2 r3 c3 : Fin 3,
          (S r1 c1 * S r2 c2 * S r3 c3).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) =
            A r1 c1 * A r2 c2 * (Matrix.single j j 1) r3 c3 +
            A r1 c1 * (Matrix.single j j 1) r2 c2 * A r3 c3 +
            (Matrix.single j j 1) r1 c1 * A r2 c2 * A r3 c3 := by
        intro r1 c1 r2 c2 r3 c3; rw [hS, hS, hS]
        let β := Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1
        have h000 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 0).coeff β = 0 := by
          rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 0 =
            MvPolynomial.monomial (Finsupp.single 0 3) 1 by simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
            MvPolynomial.coeff_monomial, if_neg]; intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [β] at this
        have h111 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1).coeff β = 0 := by
          rw [show (MvPolynomial.X 1 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1 =
            MvPolynomial.monomial (Finsupp.single 1 3) 1 by simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
            MvPolynomial.coeff_monomial, if_neg]; intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [β] at this
        have h011 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1).coeff β = 0 := by
          rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1 =
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 by simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_assoc, ← Finsupp.single_add],
            MvPolynomial.coeff_monomial, if_neg]; intro h; have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h; simp [β] at this
        have h001 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 1).coeff β = 1 := by
          rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 1 =
            MvPolynomial.monomial β 1 by simp only [β, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
            MvPolynomial.coeff_monomial, if_pos rfl]
        let E := Matrix.single j j (1 : K)
        have hexp :
            (MvPolynomial.C (A r1 c1) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) + MvPolynomial.C (E r1 c1) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) *
            (MvPolynomial.C (A r2 c2) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) + MvPolynomial.C (E r2 c2) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) *
            (MvPolynomial.C (A r3 c3) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) + MvPolynomial.C (E r3 c3) * (MvPolynomial.X 1 : MvPolynomial (Fin 2) K)) =
            MvPolynomial.C (A r1 c1 * A r2 c2 * A r3 c3) * ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 0) +
            MvPolynomial.C (A r1 c1 * A r2 c2 * E r3 c3 + A r1 c1 * E r2 c2 * A r3 c3 + E r1 c1 * A r2 c2 * A r3 c3) *
              ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 1) +
            MvPolynomial.C (A r1 c1 * E r2 c2 * E r3 c3 + E r1 c1 * A r2 c2 * E r3 c3 + E r1 c1 * E r2 c2 * A r3 c3) *
              ((MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1) +
            MvPolynomial.C (E r1 c1 * E r2 c2 * E r3 c3) * ((MvPolynomial.X 1 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1 * MvPolynomial.X 1) := by
          simp only [map_add, map_mul]; ring
        rw [hexp, MvPolynomial.coeff_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
          h000, h001, h011, h111]; ring
      fin_cases j <;> (simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, hprod, Matrix.single_apply, pMinor]; norm_num [Fin.ext_iff]; try ring)
    -- Apply `DB_ge_half_log_of_pow6_bounds` with `C = 3 * √6 > 7`, `cs = ![pMinor A 1, pMinor A 2]`, `w = ![1/2, 1/2]`!
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) seven_lt_three_sqrt_six.le) (by norm_num)) ?_
    refine DB_ge_half_log_of_pow6_bounds hst_p.1 (by positivity : (0 : ℝ) < 3 * Real.sqrt 6)
      ![pMinor A 1, pMinor A 2] (fun t => by fin_cases t; exact hp1_ne; exact hp2_ne)
      ![(1 / 2 : ℝ), (1 / 2 : ℝ)] ?_ ?_
    · -- Infinite place bound (Case I):
      intro v0
      have hRHS_pos : 0 < 3 * Real.sqrt 6 * ∏ t : Fin 2, (v0 (![pMinor A 1, pMinor A 2] t)) ^ (![(1 / 2 : ℝ), 1 / 2] t) :=
        mul_pos (by positivity) (Finset.prod_pos fun t _ => Real.rpow_pos_of_pos
          (infPlace_pos_of_ne_zero v0 (by fin_cases t; exact hp1_ne; exact hp2_ne)) _)
      have h16 : (3 * Real.sqrt 6 * ∏ t : Fin 2, (v0 (![pMinor A 1, pMinor A 2] t)) ^ (![(1 / 2 : ℝ), 1 / 2] t)) ^ ((1 : ℝ) / 6) ≤
          qArch v0 (mkStd A) := by
        refine (le_qArch_iff v0 (mkStd A) _).mpr fun H G hH hG => ?_
        have hpow6 : 3 * Real.sqrt 6 * ∏ t : Fin 2, (v0 (![pMinor A 1, pMinor A 2] t)) ^ (![(1 / 2 : ℝ), 1 / 2] t) ≤
            (archObj v0 (mkStd A) H G) ^ 6 := by
          rw [archObj_pow_six_eq v0 (mkStd A) hH hG]
          let B : Fin 4 → Matrix (Fin 3) (Fin 3) ℂ := fun i => H * (mkStd A i).map v0.embedding * G
          have hB0_rk : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B 0))) = 2 := by
            have hH_inj : Function.Injective (Matrix.toLin' H) := fun x y h => by
              simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH] using congrArg (Matrix.toLin' H⁻¹) h
            have hG_surj : Function.Surjective (Matrix.toLin' G) := fun y =>
              ⟨G⁻¹ *ᵥ y, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG]⟩
            dsimp only [B, mkStd]; rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.range_comp,
              LinearMap.range_eq_top.mpr hG_surj, Submodule.map_top, LinearMap.range_comp,
              finrank_map_eq_of_inj hH_inj, finrank_range_map_eq, Matrix.cons_val_zero, hA_rk]
          obtain ⟨U, W, s1, s2, hUl, hUr, hWl, hWr, hs1_pos, hs2_pos, hdiag⟩ := exists_svd_rank2_fin3 (B 0) hB0_rk
          have hfrob0 : frobNormSq (B 0) = s1 ^ 2 + s2 ^ 2 := by
            have h1 := frobNormSq_unitary_mul_right hWr (Uᴴ * B 0)
            have h2 := frobNormSq_unitary_mul_left (U := Uᴴ) (by simpa using hUr) (B 0)
            rw [← h2, ← h1, hdiag]; unfold frobNormSq
            simp [Fin.sum_univ_three, Complex.norm_real, Real.norm_of_nonneg hs1_pos.le, Real.norm_of_nonneg hs2_pos.le]
          -- Columns `h_j` of `H` and rows `g_j` of `G`:
          let hcol : Fin 3 → Fin 3 → ℂ := fun j p => H p j
          let grow : Fin 3 → Fin 3 → ℂ := fun j q => G j q
          let nh : Fin 3 → ℝ := fun j => Real.sqrt (∑ p : Fin 3, ‖hcol j p‖ ^ 2)
          let ng : Fin 3 → ℝ := fun j => Real.sqrt (∑ q : Fin 3, ‖grow j q‖ ^ 2)
          have hnh_pos : ∀ j : Fin 3, 0 < nh j := fun j => by
            have hne : hcol j ≠ 0 := fun h0 => by
              have hHj : H *ᵥ (Pi.single j 1 : Fin 3 → ℂ) = 0 := by ext p; simpa [hcol, Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h0 p
              have h1 := congrArg (fun v => H⁻¹ *ᵥ v) hHj
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
              have := congrFun h1 j; simp [Pi.single_apply] at this
            obtain ⟨p0, hp0⟩ : ∃ p0, hcol j p0 ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
            exact Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hp0))
              (Finset.single_le_sum (fun p _ => sq_nonneg ‖hcol j p‖) (Finset.mem_univ p0)))
          have hng_pos : ∀ j : Fin 3, 0 < ng j := fun j => by
            have hGt : IsUnit Gᵀ.det := by rw [Matrix.det_transpose]; exact hG
            have hne : grow j ≠ 0 := fun h0 => by
              have hGj : Gᵀ *ᵥ (Pi.single j 1 : Fin 3 → ℂ) = 0 := by ext q; simpa [grow, Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h0 q
              have h1 := congrArg (fun v => Gᵀ⁻¹ *ᵥ v) hGj
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGt, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
              have := congrFun h1 j; simp [Pi.single_apply] at this
            obtain ⟨q0, hq0⟩ : ∃ q0, grow j q0 ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
            exact Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hq0))
              (Finset.single_le_sum (fun q _ => sq_nonneg ‖grow j q‖) (Finset.mem_univ q0)))
          have hBj_fac : ∀ j : Fin 3, B j.succ = Matrix.of fun p q => hcol j p * grow j q := fun j => by
            ext p q; dsimp only [B, hcol, grow]
            have hE : (mkStd A j.succ).map v0.embedding = Matrix.single j j (1 : ℂ) := by
              fin_cases j <;> (ext r c; simp [mkStd, Matrix.single_apply, apply_ite v0.embedding])
            rw [hE, Matrix.mul_apply, Finset.sum_eq_single j]
            · rw [Matrix.mul_apply, Finset.sum_eq_single j]
              · simp [Matrix.single_apply]
              · intro r _ hr; simp [Matrix.single_apply, Ne.symm hr]
              · intro hm; exact absurd (Finset.mem_univ j) hm
            · intro s _ hs; rw [Matrix.mul_apply, Finset.sum_eq_zero fun r _ => by simp [Matrix.single_apply, Ne.symm hs], zero_mul]
            · intro hm; exact absurd (Finset.mem_univ j) hm
          have hfrob_j : ∀ j : Fin 3, frobNormSq (B j.succ) = (nh j * ng j) ^ 2 := fun j => by
            rw [hBj_fac j, frobNormSq_outer_prod, mul_pow,
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          -- Normalized unit vectors `uH j`, `uG j`, `nL`, `nR`:
          let uH : Fin 3 → Fin 3 → ℂ := fun j p => hcol j p / (nh j : ℂ)
          let uG : Fin 3 → Fin 3 → ℂ := fun j q => grow j q / (ng j : ℂ)
          let nL : Fin 3 → ℂ := fun p => U p 2
          let nR : Fin 3 → ℂ := fun q => conj (W q 2)
          have hcol_norm : ∀ (Q : Matrix (Fin 3) (Fin 3) ℂ), Qᴴ * Q = 1 → ∑ p : Fin 3, ‖Q p 2‖ ^ 2 = 1 := fun Q hQ => by
            have h1 := congrFun (congrFun hQ 2) 2
            rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
            have h2 : ∀ p : Fin 3, Qᴴ 2 p * Q p 2 = ((‖Q p 2‖ ^ 2 : ℝ) : ℂ) := fun p => by
              simp [Matrix.conjTranspose_apply, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            simp_rw [h2, ← Complex.ofReal_sum] at h1; exact_mod_cast congrArg Complex.re h1
          have huH_unit : ∀ j : Fin 3, ∑ p : Fin 3, ‖uH j p‖ ^ 2 = 1 := fun j => by
            have hsum_pos : 0 < ∑ p : Fin 3, ‖hcol j p‖ ^ 2 := by
              nlinarith [Real.sq_sqrt (Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => sq_nonneg ‖hcol j p‖), hnh_pos j]
            simp only [uH, norm_div, Complex.norm_real, Real.norm_of_nonneg (hnh_pos j).le, div_pow, ← Finset.sum_div]
            rw [Real.sq_sqrt hsum_pos.le, div_self hsum_pos.ne']
          have huG_unit : ∀ j : Fin 3, ∑ q : Fin 3, ‖uG j q‖ ^ 2 = 1 := fun j => by
            have hsum_pos : 0 < ∑ q : Fin 3, ‖grow j q‖ ^ 2 := by
              nlinarith [Real.sq_sqrt (Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => sq_nonneg ‖grow j q‖), hng_pos j]
            simp only [uG, norm_div, Complex.norm_real, Real.norm_of_nonneg (hng_pos j).le, div_pow, ← Finset.sum_div]
            rw [Real.sq_sqrt hsum_pos.le, div_self hsum_pos.ne']
          have hnL_unit : ∑ p : Fin 3, ‖nL p‖ ^ 2 = 1 := hcol_norm U hUl
          have hnR_unit : ∑ q : Fin 3, ‖nR q‖ ^ 2 = 1 := by simpa [nR, Complex.norm_conj] using hcol_norm W hWl
          let δH : ℝ := ‖(Matrix.of ![uH 0, uH 1, uH 2]).det‖
          let δG : ℝ := ‖(Matrix.of ![uG 0, uG 1, uG 2]).det‖
          let pproj : Fin 3 → ℝ := fun j => ‖∑ p : Fin 3, conj (nL p) * uH j p‖
          let sproj : Fin 3 → ℝ := fun j => ‖∑ q : Fin 3, conj (nR q) * uG j q‖
          have hvolH : δH ^ 2 * pproj 1 * pproj 2 ≤ 16 / 27 :=
            unit_vec3_det_sq_proj_bound (uH 0) (uH 1) (uH 2) nL (huH_unit 0) (huH_unit 1) (huH_unit 2) hnL_unit
          have hvolG : δG ^ 2 * sproj 1 * sproj 2 ≤ 16 / 27 :=
            unit_vec3_det_sq_proj_bound (uG 0) (uG 1) (uG 2) nR (huG_unit 0) (huG_unit 1) (huG_unit 2) hnR_unit
          -- Express `‖H.det‖ = (∏ nh j) * δH` and `‖G.det‖ = (∏ ng j) * δG`!
          have hHdet_eq : ‖H.det‖ = (nh 0 * nh 1 * nh 2) * δH := by
            have hfac : Hᵀ = Matrix.diagonal (fun j : Fin 3 => (nh j : ℂ)) * Matrix.of ![uH 0, uH 1, uH 2] := by
              ext j p; rw [Matrix.diagonal_mul]
              match j with
              | 0 => simp [uH, hcol]; exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hnh_pos 0).ne')).symm
              | 1 => simp [uH, hcol]; exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hnh_pos 1).ne')).symm
              | 2 => simp [uH, hcol]; exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hnh_pos 2).ne')).symm
            have hd := congrArg (fun X => ‖X.det‖) hfac
            rw [Matrix.det_transpose, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod, Fin.prod_univ_three] at hd
            simpa [δH, Complex.norm_real, Real.norm_of_nonneg (hnh_pos _).le, mul_assoc] using hd
          have hGdet_eq : ‖G.det‖ = (ng 0 * ng 1 * ng 2) * δG := by
            have hfac : G = Matrix.diagonal (fun j : Fin 3 => (ng j : ℂ)) * Matrix.of ![uG 0, uG 1, uG 2] := by
              ext j q; rw [Matrix.diagonal_mul]
              match j with
              | 0 => simp [uG, grow]; exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hng_pos 0).ne')).symm
              | 1 => simp [uG, grow]; exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hng_pos 1).ne')).symm
              | 2 => simp [uG, grow]; exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hng_pos 2).ne')).symm
            have hd := congrArg (fun X => ‖X.det‖) hfac
            rw [Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod, Fin.prod_univ_three] at hd
            simpa [δG, Complex.norm_real, Real.norm_of_nonneg (hng_pos _).le, mul_assoc] using hd
          -- Express `‖H.det * G.det‖ * v0 (pMinor A j) = s1 * s2 * (nh j * ng j) * pproj j * sproj j`!
          have hminor_eq : ∀ j : Fin 3,
              ‖H.det * G.det‖ * v0 (pMinor A j) = s1 * s2 * (nh j * ng j) * pproj j * sproj j := fun j => by
            have hpoly : detPencil3 ![B 0, B j.succ] =
                MvPolynomial.C (H.det * G.det) * (detPencil3 ![A, Matrix.single j j 1]).map v0.embedding := by
              unfold detPencil3
              have hmap : (∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) K) • (![A, Matrix.single j j 1] i).map (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)).det.map v0.embedding =
                  (∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) • ((![A, Matrix.single j j 1] i).map v0.embedding).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)).det := by
                have h1 := RingHom.map_det (MvPolynomial.map v0.embedding)
                  (∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) K) • (![A, Matrix.single j j 1] i).map (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K))
                rw [h1]; congr 1; ext p q
                fin_cases j <;> fin_cases p <;> fin_cases q <;>
                  simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Fin.sum_univ_two, map_sum,
                    map_mul, MvPolynomial.map_X, MvPolynomial.map_C, Matrix.single_apply]
              rw [hmap]
              have hmat : (∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) • (![B 0, B j.succ] i).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)) =
                  H.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) *
                    (∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) • ((![A, Matrix.single j j 1] i).map v0.embedding).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)) *
                    G.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) := by
                rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
                rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
                fin_cases i
                · simp [B, mkStd, Matrix.map_mul]
                · fin_cases j <;> simp [B, mkStd, Matrix.map_mul]
              rw [hmat, Matrix.det_mul, Matrix.det_mul]
              have h1 : (H.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)).det = MvPolynomial.C H.det := by
                simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) H).symm
              have h2 : (G.map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ)).det = MvPolynomial.C G.det := by
                simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 2) ℂ) G).symm
              rw [h1, h2, map_mul]; ring
            have hcoeffK : (detPencil3 ![A, Matrix.single j j 1]).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = pMinor A j := by
              rw [← hcoeff_pMinor j]
              let φ : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 2) K :=
                MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i = 0 then MvPolynomial.X 0 else if i = j.succ then MvPolynomial.X 1 else 0)
              have hφ_det : φ (detPencil3 (mkStd A)) = detPencil3 ![A, Matrix.single j j 1] := by
                unfold detPencil3
                have h1 := RingHom.map_det φ (∑ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) K) • (mkStd A i).map (MvPolynomial.C : K →+* MvPolynomial (Fin 4) K))
                rw [h1]; congr 1; ext p q
                fin_cases j <;> fin_cases p <;> fin_cases q <;>
                  simp [φ, mkStd, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Fin.sum_univ_four, Fin.sum_univ_two, map_sum, Matrix.single_apply]
              conv_lhs => rw [← hφ_det, MvPolynomial.as_sum (detPencil3 (mkStd A)), map_sum, MvPolynomial.coeff_sum]
              rw [Finset.sum_eq_single (Finsupp.single 0 2 + Finsupp.single j.succ 1)]
              · simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
                have hs0 : (0 : Fin 3).succ = 1 := rfl
                have hs1 : (1 : Fin 3).succ = 2 := rfl
                have hs2 : (2 : Fin 3).succ = 3 := rfl
                fin_cases j <;> (
                  simp only [Fin.prod_univ_four, hs0, hs1, hs2, Fin.succ_mk, Fin.reduceFinMk, Finsupp.add_apply, Finsupp.single_apply,
                    Fin.reduceEq, ↓reduceIte, add_zero, zero_add, pow_zero, pow_one, mul_one, one_mul]
                  rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 2 * MvPolynomial.X 1 =
                    MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 by
                      simp only [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
                    MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl])
              · intro γ _ hne
                simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
                by_cases hother : ∀ i : Fin 4, i ≠ 0 → i ≠ j.succ → γ i = 0
                · have hprod : ∏ i : Fin 4, (if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)
                      else if i = j.succ then MvPolynomial.X 1 else 0) ^ γ i =
                      MvPolynomial.monomial (Finsupp.single 0 (γ 0) + Finsupp.single 1 (γ j.succ)) 1 := by
                    have hs0 : (0 : Fin 3).succ = 1 := rfl
                    have hs1 : (1 : Fin 3).succ = 2 := rfl
                    have hs2 : (2 : Fin 3).succ = 3 := rfl
                    fin_cases j <;> (
                      simp only [Fin.prod_univ_four, hs0, hs1, hs2, Fin.succ_mk, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
                      have := hother 1; have := hother 2; have := hother 3
                      simp only [ne_eq, hs0, hs1, hs2, Fin.succ_mk, Fin.reduceFinMk, Fin.reduceEq, not_false_eq_true, forall_const] at *
                      simp [*, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial])
                  rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
                  intro heq; apply hne; ext i
                  have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) heq
                  have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) heq
                  by_cases hi0 : i = 0
                  · subst hi0; simpa using h0
                  · by_cases hij : i = j.succ
                    · subst hij; simpa [Fin.succ_ne_zero] using h1
                    · rw [hother i hi0 hij]; simp [hi0, hij]
                · push Not at hother; obtain ⟨i0, hi00, hi0j, hγi0⟩ := hother
                  have hz : ∏ i : Fin 4, (if i = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)
                      else if i = j.succ then MvPolynomial.X 1 else 0) ^ γ i = 0 :=
                    Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi00, hi0j, zero_pow hγi0])
                  rw [hz, mul_zero]; rfl
              · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
            have hnorm := congrArg (fun f => ‖f.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)‖) hpoly
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hcoeffK, norm_mul, InfinitePlace.norm_embedding_eq] at hnorm
            rw [← hnorm, hBj_fac j, rank2_rank1_det_coeff_norm (B 0) hUl hWl hs1_pos hs2_pos hdiag (hcol j) (grow j)]
            have hu_sc : ‖∑ p : Fin 3, conj (U p 2) * hcol j p‖ = nh j * pproj j := by
              have : ∑ p : Fin 3, conj (U p 2) * hcol j p = (nh j : ℂ) * ∑ p : Fin 3, conj (nL p) * uH j p := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
                dsimp only [nL, uH]; have hne : (nh j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hnh_pos j).ne'
                field_simp [hne]
              rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnh_pos j).le]
            have hv_sc : ‖∑ q : Fin 3, W q 2 * grow j q‖ = ng j * sproj j := by
              have : ∑ q : Fin 3, W q 2 * grow j q = (ng j : ℂ) * ∑ q : Fin 3, conj (nR q) * uG j q := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
                dsimp only [nR, uG]; rw [Complex.conj_conj]
                have hne : (ng j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hng_pos j).ne'
                field_simp [hne]
              rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hng_pos j).le]
            rw [hu_sc, hv_sc]; ring
          -- Combine `d^2 * √(|c1 c2|) ≤ (16/27) * s1 * s2 * b0 * (b1 * b2)^(3/2)` and weighted AM–GM!
          let b : Fin 3 → ℝ := fun j => nh j * ng j
          have hdet_pos : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
          rw [le_div_iff₀ (sq_pos_of_pos hdet_pos)]
          have hd_eq : ‖H.det * G.det‖ = b 0 * b 1 * b 2 * δH * δG := by
            rw [norm_mul, hHdet_eq, hGdet_eq]; dsimp only [b]; ring
          have hprod_le : ‖H.det * G.det‖ ^ 2 * ((v0 (pMinor A 1)) ^ ((1 : ℝ) / 2) * (v0 (pMinor A 2)) ^ ((1 : ℝ) / 2)) ≤
              (16 / 27 : ℝ) * (s1 * s2 * b 0 * (b 1) ^ ((3 : ℝ) / 2) * (b 2) ^ ((3 : ℝ) / 2)) := by
            have hL : ‖H.det * G.det‖ ^ 2 * ((v0 (pMinor A 1)) ^ ((1 : ℝ) / 2) * (v0 (pMinor A 2)) ^ ((1 : ℝ) / 2)) =
                ‖H.det * G.det‖ * ((‖H.det * G.det‖ * v0 (pMinor A 1)) ^ ((1 : ℝ) / 2) *
                  (‖H.det * G.det‖ * v0 (pMinor A 2)) ^ ((1 : ℝ) / 2)) := by
              rw [Real.mul_rpow hdet_pos.le ((by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _)), Real.mul_rpow hdet_pos.le ((by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _))]
              have hd2 : ‖H.det * G.det‖ * (‖H.det * G.det‖ ^ ((1 : ℝ) / 2) * ‖H.det * G.det‖ ^ ((1 : ℝ) / 2)) =
                  ‖H.det * G.det‖ ^ 2 := by
                rw [← Real.rpow_add hdet_pos]; norm_num; ring
              calc ‖H.det * G.det‖ ^ 2 * ((v0 (pMinor A 1)) ^ ((1 : ℝ) / 2) * (v0 (pMinor A 2)) ^ ((1 : ℝ) / 2))
                  = ‖H.det * G.det‖ * (‖H.det * G.det‖ ^ ((1 : ℝ) / 2) * ‖H.det * G.det‖ ^ ((1 : ℝ) / 2)) *
                      ((v0 (pMinor A 1)) ^ ((1 : ℝ) / 2) * (v0 (pMinor A 2)) ^ ((1 : ℝ) / 2)) := by rw [hd2]
                _ = _ := by ring
            rw [hL, hminor_eq 1, hminor_eq 2, hd_eq]
            have hR_eq : b 0 * b 1 * b 2 * δH * δG *
                ((s1 * s2 * b 1 * pproj 1 * sproj 1) ^ ((1 : ℝ) / 2) *
                 (s1 * s2 * b 2 * pproj 2 * sproj 2) ^ ((1 : ℝ) / 2)) =
                (s1 * s2 * b 0 * (b 1) ^ ((3 : ℝ) / 2) * (b 2) ^ ((3 : ℝ) / 2)) *
                  ((δH ^ 2 * pproj 1 * pproj 2) ^ ((1 : ℝ) / 2) * (δG ^ 2 * sproj 1 * sproj 2) ^ ((1 : ℝ) / 2)) := by
              have hb1_pos : 0 < b 1 := mul_pos (hnh_pos 1) (hng_pos 1)
              have hb2_pos : 0 < b 2 := mul_pos (hnh_pos 2) (hng_pos 2)
              have hsqh : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ ((1 : ℝ) / 2) = x := fun x hx => by
                rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; norm_num
              have h32 : ∀ x : ℝ, 0 < x → x * x ^ ((1 : ℝ) / 2) = x ^ ((3 : ℝ) / 2) := fun x hx => by
                calc x * x ^ ((1 : ℝ) / 2) = x ^ (1 : ℝ) * x ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
                  _ = x ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hx _ _).symm
                  _ = x ^ ((3 : ℝ) / 2) := by norm_num
              have h11 : ∀ x : ℝ, 0 < x → x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) = x := fun x hx => by
                rw [← Real.rpow_add hx]; norm_num
              have h5 : ∀ x1 x2 x3 x4 x5 : ℝ, 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 → 0 ≤ x4 → 0 ≤ x5 →
                  (x1 * x2 * x3 * x4 * x5) ^ ((1 : ℝ) / 2) =
                    x1 ^ ((1 : ℝ) / 2) * x2 ^ ((1 : ℝ) / 2) * x3 ^ ((1 : ℝ) / 2) * x4 ^ ((1 : ℝ) / 2) * x5 ^ ((1 : ℝ) / 2) :=
                fun x1 x2 x3 x4 x5 h1 h2 h3 h4 h5' => by
                  rw [Real.mul_rpow (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) h5',
                    Real.mul_rpow (mul_nonneg (mul_nonneg h1 h2) h3) h4,
                    Real.mul_rpow (mul_nonneg h1 h2) h3, Real.mul_rpow h1 h2]
              have h3 : ∀ x1 x2 x3 : ℝ, 0 ≤ x1 → 0 ≤ x2 → 0 ≤ x3 →
                  (x1 * x2 * x3) ^ ((1 : ℝ) / 2) =
                    x1 ^ ((1 : ℝ) / 2) * x2 ^ ((1 : ℝ) / 2) * x3 ^ ((1 : ℝ) / 2) :=
                fun x1 x2 x3 h1 h2 h3' => by
                  rw [Real.mul_rpow (mul_nonneg h1 h2) h3', Real.mul_rpow h1 h2]
              rw [h5 s1 s2 (b 1) (pproj 1) (sproj 1) hs1_pos.le hs2_pos.le hb1_pos.le (norm_nonneg _) (norm_nonneg _),
                h5 s1 s2 (b 2) (pproj 2) (sproj 2) hs1_pos.le hs2_pos.le hb2_pos.le (norm_nonneg _) (norm_nonneg _),
                h3 (δH ^ 2) (pproj 1) (pproj 2) (sq_nonneg _) (norm_nonneg _) (norm_nonneg _),
                h3 (δG ^ 2) (sproj 1) (sproj 2) (sq_nonneg _) (norm_nonneg _) (norm_nonneg _)]
              rw [hsqh δH (norm_nonneg _), hsqh δG (norm_nonneg _)]
              calc b 0 * b 1 * b 2 * δH * δG *
                    (s1 ^ ((1 : ℝ) / 2) * s2 ^ ((1 : ℝ) / 2) * (b 1) ^ ((1 : ℝ) / 2) * (pproj 1) ^ ((1 : ℝ) / 2) * (sproj 1) ^ ((1 : ℝ) / 2) *
                     (s1 ^ ((1 : ℝ) / 2) * s2 ^ ((1 : ℝ) / 2) * (b 2) ^ ((1 : ℝ) / 2) * (pproj 2) ^ ((1 : ℝ) / 2) * (sproj 2) ^ ((1 : ℝ) / 2)))
                  = (s1 ^ ((1 : ℝ) / 2) * s1 ^ ((1 : ℝ) / 2)) * (s2 ^ ((1 : ℝ) / 2) * s2 ^ ((1 : ℝ) / 2)) *
                    b 0 * (b 1 * (b 1) ^ ((1 : ℝ) / 2)) * (b 2 * (b 2) ^ ((1 : ℝ) / 2)) *
                    (δH * (pproj 1) ^ ((1 : ℝ) / 2) * (pproj 2) ^ ((1 : ℝ) / 2) *
                     (δG * (sproj 1) ^ ((1 : ℝ) / 2) * (sproj 2) ^ ((1 : ℝ) / 2))) := by ring
                _ = s1 * s2 * b 0 * (b 1) ^ ((3 : ℝ) / 2) * (b 2) ^ ((3 : ℝ) / 2) *
                    (δH * (pproj 1) ^ ((1 : ℝ) / 2) * (pproj 2) ^ ((1 : ℝ) / 2) *
                     (δG * (sproj 1) ^ ((1 : ℝ) / 2) * (sproj 2) ^ ((1 : ℝ) / 2))) := by
                      rw [h11 s1 hs1_pos, h11 s2 hs2_pos, h32 (b 1) hb1_pos, h32 (b 2) hb2_pos]
            rw [hR_eq]
            have hvol_prod : (δH ^ 2 * pproj 1 * pproj 2) ^ ((1 : ℝ) / 2) * (δG ^ 2 * sproj 1 * sproj 2) ^ ((1 : ℝ) / 2) ≤ 16 / 27 := by
              have h1 := Real.rpow_le_rpow (by positivity) hvolH (by norm_num : (0 : ℝ) ≤ 1 / 2)
              have h2 := Real.rpow_le_rpow (by positivity) hvolG (by norm_num : (0 : ℝ) ≤ 1 / 2)
              calc _ ≤ (16 / 27 : ℝ) ^ ((1 : ℝ) / 2) * (16 / 27 : ℝ) ^ ((1 : ℝ) / 2) :=
                    mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by norm_num) _)
                _ = 16 / 27 := by rw [← Real.rpow_add (by norm_num)]; norm_num
            nlinarith [show 0 ≤ s1 * s2 * b 0 * (b 1) ^ ((3 : ℝ) / 2) * (b 2) ^ ((3 : ℝ) / 2) by positivity]
          -- Weighted AM–GM with weights `(1/2, 1/2, 1/2, 3/4, 3/4)`!
          have hamgm := weighted_amgm5_sum3
            (x := ![s1 ^ 2, s2 ^ 2, (b 0) ^ 2, (b 1) ^ 2, (b 2) ^ 2])
            (w := ![(1 / 2 : ℝ), 1 / 2, 1 / 2, 3 / 4, 3 / 4])
            (fun i => by fin_cases i <;> exact sq_nonneg _)
            (fun i => by fin_cases i <;> norm_num)
            (by simp [Fin.sum_univ_five]; norm_num)
          have hsum_frob : ∑ i : Fin 5, (![s1 ^ 2, s2 ^ 2, (b 0) ^ 2, (b 1) ^ 2, (b 2) ^ 2] i) =
              ∑ i : Fin 4, frobNormSq (B i) := by
            have hf0 : frobNormSq (B 1) = (b 0) ^ 2 := hfrob_j 0
            have hf1 : frobNormSq (B 2) = (b 1) ^ 2 := hfrob_j 1
            have hf2 : frobNormSq (B 3) = (b 2) ^ 2 := hfrob_j 2
            rw [Fin.sum_univ_five, Fin.sum_univ_four, hfrob0, hf0, hf1, hf2]
            simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; try ring
          have hnum_eq : ∏ i : Fin 5, (![s1 ^ 2, s2 ^ 2, (b 0) ^ 2, (b 1) ^ 2, (b 2) ^ 2] i) ^ (![(1 / 2 : ℝ), 1 / 2, 1 / 2, 3 / 4, 3 / 4] i) =
              s1 * s2 * b 0 * (b 1) ^ ((3 : ℝ) / 2) * (b 2) ^ ((3 : ℝ) / 2) := by
            rw [Fin.prod_univ_five]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have hsqp : ∀ x p : ℝ, 0 ≤ x → (x ^ 2) ^ p = x ^ (2 * p) := fun x p hx => by
              rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; push_cast; rfl
            rw [hsqp s1 (1/2) hs1_pos.le, hsqp s2 (1/2) hs2_pos.le, hsqp (b 0) (1/2) (by positivity),
              hsqp (b 1) (3/4) (by positivity), hsqp (b 2) (3/4) (by positivity)]; norm_num
          have hden_eq : ∏ i : Fin 5, (![(1 / 2 : ℝ), 1 / 2, 1 / 2, 3 / 4, 3 / 4] i) ^ (![(1 / 2 : ℝ), 1 / 2, 1 / 2, 3 / 4, 3 / 4] i) =
              9 / (16 * Real.sqrt 6) := by
            rw [Fin.prod_univ_five]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have hposL : 0 < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) *
                (3 / 4 : ℝ) ^ (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (3 / 4 : ℝ) := by positivity
            have hposR : 0 < (9 : ℝ) / (16 * Real.sqrt 6) := by positivity
            have hsq : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) *
                (3 / 4 : ℝ) ^ (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (3 / 4 : ℝ)) ^ (2 : ℕ) = (9 / (16 * Real.sqrt 6)) ^ (2 : ℕ) := by
              have hA : (3 / 4 : ℝ) ^ (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (3 / 4 : ℝ) = (3 / 4 : ℝ) ^ (3 / 2 : ℝ) := by
                rw [← Real.rpow_add (by norm_num)]; norm_num
              have hB : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
                rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
              have hre : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) *
                  (3 / 4 : ℝ) ^ (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (3 / 4 : ℝ) =
                  (3 / 4 : ℝ) ^ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) := by
                rw [← hA, ← hB]; ring
              rw [hre, mul_pow, rpow_pow_nat (by norm_num), rpow_pow_nat (by norm_num),
                div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
            exact (pow_left_inj₀ hposL.le hposR.le (by norm_num : 2 ≠ 0)).mp hsq
          rw [hsum_frob, hnum_eq, hden_eq] at hamgm
          simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hconst : 3 * Real.sqrt 6 * (16 / 27 : ℝ) = 1 / (9 / (16 * Real.sqrt 6)) := by
            have hsq6 : Real.sqrt 6 ≠ 0 := by positivity
            field_simp [hsq6]; ring
          calc 3 * Real.sqrt 6 * ((v0 (pMinor A 1)) ^ ((1 : ℝ) / 2) * (v0 (pMinor A 2)) ^ ((1 : ℝ) / 2)) * ‖H.det * G.det‖ ^ 2
              = 3 * Real.sqrt 6 * (‖H.det * G.det‖ ^ 2 * ((v0 (pMinor A 1)) ^ ((1 : ℝ) / 2) * (v0 (pMinor A 2)) ^ ((1 : ℝ) / 2))) := by ring
            _ ≤ 3 * Real.sqrt 6 * ((16 / 27 : ℝ) * (s1 * s2 * b 0 * (b 1) ^ ((3 : ℝ) / 2) * (b 2) ^ ((3 : ℝ) / 2))) :=
                mul_le_mul_of_nonneg_left hprod_le (by positivity)
            _ = (s1 * s2 * b 0 * (b 1) ^ ((3 : ℝ) / 2) * (b 2) ^ ((3 : ℝ) / 2)) / (9 / (16 * Real.sqrt 6)) := by
                rw [← mul_assoc, hconst]; ring
            _ ≤ ((∑ i : Fin 4, frobNormSq (B i)) / 3) ^ 3 := hamgm
        have hpow16 := Real.rpow_le_rpow hRHS_pos.le hpow6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
        refine hpow16.trans_eq ?_
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by unfold archObj; positivity)]; norm_num
      have h6 := pow_le_pow_left₀ (Real.rpow_nonneg hRHS_pos.le _) h16 6
      refine le_trans ?_ h6
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hRHS_pos.le]; norm_num
    · -- Finite place bound (Case I):
      intro w0
      have h1 := qFin_pow_six_ge_sq_coeff_detPencil3 (mkStd A) w0 α1 (by simp [α1, Fin.sum_univ_four])
      have h2 := qFin_pow_six_ge_sq_coeff_detPencil3 (mkStd A) w0 α2 (by simp [α2, Fin.sum_univ_four])
      have hc1_eq : (detPencil3 (mkStd A)).coeff α1 = pMinor A 1 := hcoeff_pMinor 1
      have hc2_eq : (detPencil3 (mkStd A)).coeff α2 = pMinor A 2 := hcoeff_pMinor 2
      rw [hc1_eq] at h1; rw [hc2_eq] at h2
      have hq_pos : 0 < (qFin w0 (mkStd A)) ^ 6 := pow_pos (qFin_pos (by omega : 1 ≤ 3) hst_p.1 w0) 6
      have hp1 : (w0 (pMinor A 1)) ^ ((1 : ℝ) / 2) ≤ ((qFin w0 (mkStd A)) ^ 6) ^ ((1 : ℝ) / 4) := by
        have h := Real.rpow_le_rpow (sq_nonneg _) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rwa [sq_rpow_eq (a := w0 (pMinor A 1)) (w0.val.nonneg _), show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at h
      have hp2 : (w0 (pMinor A 2)) ^ ((1 : ℝ) / 2) ≤ ((qFin w0 (mkStd A)) ^ 6) ^ ((1 : ℝ) / 4) := by
        have h := Real.rpow_le_rpow (sq_nonneg _) h2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rwa [sq_rpow_eq (a := w0 (pMinor A 2)) (w0.val.nonneg _), show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at h
      have h1_le : (1 : ℝ) ≤ (qFin w0 (mkStd A)) ^ 6 := by
        have h111 := qFin_pow_six_ge_sq_coeff_detPencil3 (mkStd A) w0
          (Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1) (by simp [Fin.sum_univ_four])
        have hc111 : (detPencil3 (mkStd A)).coeff (Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1) = 1 := by
          let φ : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 3) K :=
            MvPolynomial.eval₂Hom MvPolynomial.C ![0, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
          have hφ_det : φ (detPencil3 (mkStd A)) = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
            unfold detPencil3
            have h1 := RingHom.map_det φ (∑ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) K) • (mkStd A i).map MvPolynomial.C)
            rw [h1]
            have hmat : φ.mapMatrix (∑ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) K) • (mkStd A i).map MvPolynomial.C) =
                Matrix.diagonal ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] := by
              ext p q; fin_cases p <;> fin_cases q <;>
                simp [φ, mkStd, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Fin.sum_univ_four, map_sum]
            rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]; simp [mul_assoc]
          have hφ_c : (φ (detPencil3 (mkStd A))).coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) =
              (detPencil3 (mkStd A)).coeff (Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1) := by
            conv_lhs => rw [MvPolynomial.as_sum (detPencil3 (mkStd A)), map_sum, MvPolynomial.coeff_sum]
            rw [Finset.sum_eq_single (Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1)]
            · simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                Fin.prod_univ_four, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
                add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one, one_mul]
              rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) * MvPolynomial.X 1 * MvPolynomial.X 2 =
                MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 by
                  simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_assoc],
                MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
            · intro γ _ hne
              simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
              by_cases hγ0 : γ 0 = 0
              · rw [hγ0, pow_zero, one_mul,
                  show (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) ^ γ 1 * MvPolynomial.X 1 ^ γ 2 * MvPolynomial.X 2 ^ γ 3 =
                    MvPolynomial.monomial (Finsupp.single 0 (γ 1) + Finsupp.single 1 (γ 2) + Finsupp.single 2 (γ 3)) 1 by
                      simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, add_assoc],
                  MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
                intro heq; apply hne; ext i
                have h1' := congrArg (fun g : Fin 3 →₀ ℕ => g 0) heq
                have h2' := congrArg (fun g : Fin 3 →₀ ℕ => g 1) heq
                have h3' := congrArg (fun g : Fin 3 →₀ ℕ => g 2) heq
                fin_cases i <;> simp at h1' h2' h3' ⊢ <;> omega
              · simp [zero_pow hγ0]
            · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
          rw [← hφ_c, hφ_det,
            show (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) * MvPolynomial.X 1 * MvPolynomial.X 2 =
              MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 by
                simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_assoc],
            MvPolynomial.coeff_monomial, if_pos rfl]
        rw [hc111, map_one, one_pow] at h111; exact h111
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc (w0 (pMinor A 1)) ^ ((1 : ℝ) / 2) * (w0 (pMinor A 2)) ^ ((1 : ℝ) / 2)
          ≤ ((qFin w0 (mkStd A)) ^ 6) ^ ((1 : ℝ) / 4) * ((qFin w0 (mkStd A)) ^ 6) ^ ((1 : ℝ) / 4) :=
            mul_le_mul hp1 hp2 (Real.rpow_nonneg (w0.val.nonneg _) _) (Real.rpow_nonneg hq_pos.le _)
        _ = ((qFin w0 (mkStd A)) ^ 6) ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hq_pos]; norm_num
        _ ≤ ((qFin w0 (mkStd A)) ^ 6) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1_le (by norm_num)
        _ = (qFin w0 (mkStd A)) ^ 6 := Real.rpow_one _
  · -- **CASE II**: At most one nonzero principal minor → row incidence `p0` and column incidence `q0` at `p0 ≠ q0`!
    push Not at htwo
    have hker_dim : Module.finrank K (LinearMap.ker (Matrix.toLin' A0)) = 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A0)
      rw [Module.finrank_pi, Fintype.card_fin] at h; change A0.rank + _ = 3 at h; omega
    have hkerT_dim : Module.finrank K (LinearMap.ker (Matrix.toLin' A0ᵀ)) = 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A0ᵀ)
      rw [Module.finrank_pi, Fintype.card_fin] at h; have hr := Matrix.rank_transpose A0
      change A0ᵀ.rank + _ = 3 at h; omega
    obtain ⟨kv, hkv_mem, hkv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (Matrix.toLin' A0))
      (fun h => by rw [h, finrank_bot] at hker_dim; omega)
    obtain ⟨lv, hlv_mem, hlv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.ker (Matrix.toLin' A0ᵀ))
      (fun h => by rw [h, finrank_bot] at hkerT_dim; omega)
    have hdet0 : A0.det = 0 := by
      by_contra hne
      have hu : IsUnit A0.det := isUnit_iff_ne_zero.mpr hne
      have h0 : kv = 0 := by
        have h1 := congrArg (fun v => A0⁻¹ *ᵥ v) (LinearMap.mem_ker.mp hkv_mem)
        simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using h1
      exact hkv_ne h0
    -- Every column of `A0.adjugate` lies in `ker(A0) = span{kv}` and every row lies in `ker(A0ᵀ) = span{lv}`!
    have hadj_ne : A0.adjugate ≠ 0 := by
      intro h0
      -- If `A0.adjugate = 0`, all `2 × 2` minors of `A0` vanish, forcing `A0.rank ≤ 1`!
      have hne0 : A0 ≠ 0 := fun hz => by rw [hz, Matrix.rank_zero] at hA0_rk; omega
      obtain ⟨p0, q0, hpq0⟩ : ∃ p0 q0, A0 p0 q0 ≠ 0 := by
        by_contra h; push Not at h; exact hne0 (by ext p q; exact h p q)
      have hmin0 : ∀ p q : Fin 3, A0 p0 q0 * A0 p q - A0 p0 q * A0 p q0 = 0 := fun p q => by
        by_cases hp : p = p0
        · subst hp; ring
        · by_cases hq : q = q0
          · subst hq; ring
          · have hex_p : ∃ p' : Fin 3, p' ≠ p0 ∧ p' ≠ p := by
              fin_cases p0 <;> fin_cases p <;> first | exact absurd rfl hp | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
            have hex_q : ∃ q' : Fin 3, q' ≠ q0 ∧ q' ≠ q := by
              fin_cases q0 <;> fin_cases q <;> first | exact absurd rfl hq | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
            obtain ⟨p', hp'0, hp'1⟩ := hex_p; obtain ⟨q', hq'0, hq'1⟩ := hex_q
            have hadj_entry : A0.adjugate q' p' = 0 := congrFun (congrFun h0 q') p'
            rw [Matrix.adjugate_apply, Matrix.det_fin_three] at hadj_entry
            fin_cases p0 <;> fin_cases p <;> fin_cases p' <;> fin_cases q0 <;> fin_cases q <;> fin_cases q' <;>
              first | exact absurd rfl hp | exact absurd rfl hq | exact absurd rfl hp'0 | exact absurd rfl hp'1 |
                exact absurd rfl hq'0 | exact absurd rfl hq'1 |
                (simp [Matrix.updateRow_apply, Fin.ext_iff] at hadj_entry ⊢; linear_combination hadj_entry) |
                (simp [Matrix.updateRow_apply, Fin.ext_iff] at hadj_entry ⊢; linear_combination -hadj_entry)
      have hrk_le1 : A0.rank ≤ 1 := by
        have hsub : LinearMap.range (Matrix.toLin' A0) ≤ Submodule.span K {fun p => A0 p q0} := by
          rintro _ ⟨x, rfl⟩
          have hv : A0 *ᵥ x = ((A0 p0 q0)⁻¹ * ∑ q : Fin 3, A0 p0 q * x q) • (fun p => A0 p q0) := by
            ext p; rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
            have hsum : A0 p0 q0 * ∑ q : Fin 3, A0 p q * x q = (∑ q : Fin 3, A0 p0 q * x q) * A0 p q0 := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun q _ => by linear_combination x q * hmin0 p q
            calc ∑ q : Fin 3, A0 p q * x q
                = (A0 p0 q0)⁻¹ * (A0 p0 q0 * ∑ q : Fin 3, A0 p q * x q) := by field_simp [hpq0]
              _ = (A0 p0 q0)⁻¹ * ((∑ q : Fin 3, A0 p0 q * x q) * A0 p q0) := by rw [hsum]
              _ = _ := by ring
          change A0 *ᵥ x ∈ _; rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        have hle := Submodule.finrank_mono hsub
        have hsp : Module.finrank K (Submodule.span K {fun p : Fin 3 => A0 p q0}) ≤ 1 := by
          by_cases h0' : (fun p : Fin 3 => A0 p q0) = 0
          · rw [h0', Submodule.span_zero_singleton, finrank_bot]; omega
          · rw [finrank_span_singleton h0']
        change Module.finrank K (LinearMap.range (Matrix.toLin' A0)) ≤ 1; omega
      omega
    -- Write `A0.adjugate = λ • (kv * lvᵀ)` with `λ ≠ 0`!
    obtain ⟨lam, hlam_ne, hadj_eq⟩ : ∃ lam : K, lam ≠ 0 ∧ ∀ p q : Fin 3, A0.adjugate p q = lam * kv p * lv q := by
      have hsp_k : Submodule.span K {kv} = LinearMap.ker (Matrix.toLin' A0) :=
        Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hkv_mem))
          (by rw [finrank_span_singleton hkv_ne, hker_dim])
      have hsp_l : Submodule.span K {lv} = LinearMap.ker (Matrix.toLin' A0ᵀ) :=
        Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hlv_mem))
          (by rw [finrank_span_singleton hlv_ne, hkerT_dim])
      have hcol_k : ∀ q : Fin 3, ∃ c : K, (fun p => A0.adjugate p q) = c • kv := fun q => by
        have hm : (fun p => A0.adjugate p q) ∈ Submodule.span K {kv} := by
          rw [hsp_k, LinearMap.mem_ker]; ext r
          have h := congrFun (congrFun (Matrix.mul_adjugate A0) r) q
          rw [hdet0, zero_smul] at h; simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply] using h
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm; exact ⟨c, hc.symm⟩
      choose cvec hcvec using hcol_k
      have hc_l : cvec ∈ LinearMap.ker (Matrix.toLin' A0ᵀ) := by
        obtain ⟨p0, hp0⟩ : ∃ p0, kv p0 ≠ 0 := by by_contra h; push Not at h; exact hkv_ne (funext h)
        rw [LinearMap.mem_ker]; ext r
        have h := congrFun (congrFun (Matrix.adjugate_mul A0) p0) r
        rw [hdet0, zero_smul] at h
        have hsum : kv p0 * ∑ q : Fin 3, A0 q r * cvec q = 0 := by
          rw [Finset.mul_sum]
          have h0 : ∑ q : Fin 3, A0.adjugate p0 q * A0 q r = 0 := by
            rw [← Matrix.mul_apply]; simpa using h
          rw [← h0]
          refine Finset.sum_congr rfl fun q _ => ?_
          have h1 := congrFun (hcvec q) p0; simp only [Pi.smul_apply, smul_eq_mul] at h1
          rw [h1]; ring
        have h0 := (mul_eq_zero.mp hsum).resolve_left hp0
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm] using h0
      rw [← hsp_l] at hc_l
      obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hc_l
      have hfac : ∀ p q : Fin 3, A0.adjugate p q = lam * kv p * lv q := fun p q => by
        have h1 := congrFun (hcvec q) p; simp only [Pi.smul_apply, smul_eq_mul] at h1
        have h2 := congrFun hlam q; simp only [Pi.smul_apply, smul_eq_mul] at h2
        rw [h1, ← h2]; ring
      have hlam_ne : lam ≠ 0 := fun h0 => hadj_ne (by ext p q; rw [hfac, h0, zero_mul, zero_mul]; rfl)
      exact ⟨lam, hlam_ne, hfac⟩
    -- Notice `pMinor A0 j = A0.adjugate j j = lam * kv j * lv j`!
    have hpMinor_adj : ∀ j : Fin 3, pMinor A0 j = lam * kv j * lv j := fun j => by
      rw [← hadj_eq j j, Matrix.adjugate_apply, Matrix.det_fin_three]
      fin_cases j <;> (simp [pMinor, Matrix.updateRow_apply, Fin.ext_iff]; try ring)
    -- Neither `kv` nor `lv` can have TWO zeros (otherwise `A0` has a zero column or row, contradicting `hoff_diag`)!
    have hfin3_trich : ∀ i j r : Fin 3, i ≠ j → r ≠ i → r ≠ j → ∀ t : Fin 3, t = i ∨ t = j ∨ t = r := by
      intro i j r hij hri hrj t
      have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hri' : r.val ≠ i.val := fun h => hri (Fin.ext h)
      have hrj' : r.val ≠ j.val := fun h => hrj (Fin.ext h)
      by_cases h1 : t = i
      · exact Or.inl h1
      · by_cases h2 : t = j
        · exact Or.inr (Or.inl h2)
        · right; right; apply Fin.ext
          have h1' : t.val ≠ i.val := fun h => h1 (Fin.ext h)
          have h2' : t.val ≠ j.val := fun h => h2 (Fin.ext h)
          omega
    have hkv_atmost1 : ∀ i j : Fin 3, i ≠ j → kv i = 0 → kv j ≠ 0 := fun i j hij hi hj => by
      obtain ⟨r, hri, hrj⟩ : ∃ r : Fin 3, r ≠ i ∧ r ≠ j := by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
      have hkr_ne : kv r ≠ 0 := fun hr => hkv_ne (funext fun t => by
        rcases hfin3_trich i j r hij hri hrj t with rfl | rfl | rfl <;> assumption)
      have hcol0 : ∀ p : Fin 3, A0 p r = 0 := fun p => by
        have h := congrFun (LinearMap.mem_ker.mp hkv_mem) p
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at h
        rw [Finset.sum_eq_single r] at h
        · exact (mul_eq_zero.mp h).resolve_right hkr_ne
        · intro t _ ht
          have hkt : kv t = 0 := by
            rcases hfin3_trich i j r hij hri hrj t with rfl | rfl | rfl
            · exact hi
            · exact hj
            · exact absurd rfl ht
          rw [hkt, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ r) hm
      obtain ⟨p, _, hp⟩ := (hoff_diag A0 hN0_strict).2 r
      exact hp (hcol0 p)
    have hlv_atmost1 : ∀ i j : Fin 3, i ≠ j → lv i = 0 → lv j ≠ 0 := fun i j hij hi hj => by
      obtain ⟨r, hri, hrj⟩ : ∃ r : Fin 3, r ≠ i ∧ r ≠ j := by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
      have hlr_ne : lv r ≠ 0 := fun hr => hlv_ne (funext fun t => by
        rcases hfin3_trich i j r hij hri hrj t with rfl | rfl | rfl <;> assumption)
      have hrow0 : ∀ q : Fin 3, A0 r q = 0 := fun q => by
        have h := congrFun (LinearMap.mem_ker.mp hlv_mem) q
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at h
        rw [Finset.sum_eq_single r] at h
        · exact (mul_eq_zero.mp h).resolve_right hlr_ne
        · intro t _ ht
          have hlt : lv t = 0 := by
            rcases hfin3_trich i j r hij hri hrj t with rfl | rfl | rfl
            · exact hi
            · exact hj
            · exact absurd rfl ht
          rw [hlt, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ r) hm
      obtain ⟨q, _, hq⟩ := (hoff_diag A0 hN0_strict).1 r
      exact hq (hrow0 q)
    -- Because at most ONE `j` has `lam * kv j * lv j ≠ 0`, `kv` and `lv` MUST vanish at DISTINCT indices `p0 ≠ q0`!
    obtain ⟨p0, q0, hpq0, hkp0, hlq0⟩ : ∃ p0 q0 : Fin 3, p0 ≠ q0 ∧ kv p0 = 0 ∧ lv q0 = 0 := by
      have hk_zero : ∃ p0 : Fin 3, kv p0 = 0 := by
        by_contra hno; push Not at hno
        have hl_nz : ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧ lv j1 ≠ 0 ∧ lv j2 ≠ 0 := by
          by_cases h0 : lv 0 = 0
          · exact ⟨1, 2, by decide, hlv_atmost1 0 1 (by decide) h0, hlv_atmost1 0 2 (by decide) h0⟩
          · by_cases h1 : lv 1 = 0
            · exact ⟨0, 2, by decide, h0, hlv_atmost1 1 2 (by decide) h1⟩
            · exact ⟨0, 1, by decide, h0, h1⟩
        obtain ⟨j1, j2, hj12, hl1, hl2⟩ := hl_nz
        have h1 : pMinor A0 j1 ≠ 0 := by rw [hpMinor_adj]; exact mul_ne_zero (mul_ne_zero hlam_ne (hno j1)) hl1
        have h2 : pMinor A0 j2 ≠ 0 := by rw [hpMinor_adj]; exact mul_ne_zero (mul_ne_zero hlam_ne (hno j2)) hl2
        exact h2 (htwo j1 j2 hj12 h1)
      obtain ⟨p0, hkp0⟩ := hk_zero
      have hl_zero : ∃ q0 : Fin 3, q0 ≠ p0 ∧ lv q0 = 0 := by
        obtain ⟨j1, j2, hj12, hj1p, hj2p⟩ : ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧ j1 ≠ p0 ∧ j2 ≠ p0 := by
          fin_cases p0
          · exact ⟨1, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 1, by decide, by decide, by decide⟩
        by_cases hl1 : lv j1 = 0
        · exact ⟨j1, hj1p, hl1⟩
        · by_cases hl2 : lv j2 = 0
          · exact ⟨j2, hj2p, hl2⟩
          · exfalso
            have h1 : pMinor A0 j1 ≠ 0 := by rw [hpMinor_adj]; exact mul_ne_zero (mul_ne_zero hlam_ne (hkv_atmost1 p0 j1 hj1p.symm hkp0)) hl1
            have h2 : pMinor A0 j2 ≠ 0 := by rw [hpMinor_adj]; exact mul_ne_zero (mul_ne_zero hlam_ne (hkv_atmost1 p0 j2 hj2p.symm hkp0)) hl2
            exact h2 (htwo j1 j2 hj12 h1)
      obtain ⟨q0, hqp0, hlq0⟩ := hl_zero
      exact ⟨p0, q0, hqp0.symm, hkp0, hlq0⟩
    -- Permute coordinates so `p0 ↦ 0, q0 ↦ 1, r0 ↦ 2`!
    obtain ⟨r0, hrp0, hrq0⟩ : ∃ r0 : Fin 3, r0 ≠ p0 ∧ r0 ≠ q0 := by
      fin_cases p0 <;> fin_cases q0 <;> first | exact absurd rfl hpq0 | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
    let σ : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective ![p0, q0, r0] (Finite.injective_iff_bijective.mp fun a b hab => by
        fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> first | exact absurd hab hpq0 | exact absurd hab.symm hpq0 | exact absurd hab hrp0.symm | exact absurd hab hrp0 | exact absurd hab hrq0.symm | exact absurd hab hrq0)
    obtain ⟨hDB_p, hst_p, hrk_p⟩ := hperm_std A0 σ hN0_strict
    let A1 : Matrix (Fin 3) (Fin 3) K := A0.submatrix σ σ
    have hA1_rk : A1.rank = 2 := by rw [hrk_p, hA0_rk]
    let k1 : Fin 3 → K := fun j => kv (σ j)
    let l1 : Fin 3 → K := fun i => lv (σ i)
    have hk1_ker : A1 *ᵥ k1 = 0 := by
      ext i; rw [Matrix.mulVec, dotProduct]; dsimp only [A1, k1, Matrix.submatrix_apply]
      rw [Equiv.sum_comp σ (fun t => A0 (σ i) t * kv t)]
      exact congrFun (LinearMap.mem_ker.mp hkv_mem) (σ i)
    have hl1_ker : A1ᵀ *ᵥ l1 = 0 := by
      ext j; rw [Matrix.mulVec, dotProduct]; dsimp only [A1, l1, Matrix.transpose_apply, Matrix.submatrix_apply]
      rw [Equiv.sum_comp σ (fun t => A0 t (σ j) * lv t)]
      exact congrFun (LinearMap.mem_ker.mp hlv_mem) (σ j)
    have hk1_0 : k1 0 = 0 := by simpa [k1, σ] using hkp0
    have hk1_1 : k1 1 ≠ 0 := hkv_atmost1 p0 q0 hpq0 hkp0
    have hk1_2 : k1 2 ≠ 0 := hkv_atmost1 p0 r0 hrp0.symm hkp0
    have hl1_1 : l1 1 = 0 := by simpa [l1, σ] using hlq0
    have hl1_0 : l1 0 ≠ 0 := hlv_atmost1 q0 p0 hpq0.symm hlq0
    have hl1_2 : l1 2 ≠ 0 := hlv_atmost1 q0 r0 hrq0.symm hlq0
    -- Columns 1 and 2 of `A1` are proportional, and `A1 0 1, A1 0 2 ≠ 0`!
    have hcol12 : ∀ p : Fin 3, A1 p 1 * k1 1 + A1 p 2 * k1 2 = 0 := fun p => by
      have h := congrFun hk1_ker p
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hk1_0] using h
    have hrow02 : ∀ q : Fin 3, A1 0 q * l1 0 + A1 2 q * l1 2 = 0 := fun q => by
      have h := congrFun hl1_ker q
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hl1_1] using h
    have hA1_01_ne : A1 0 1 ≠ 0 := by
      intro h0
      have h02 : A1 0 2 = 0 := by have := hcol12 0; rw [h0, zero_mul, zero_add] at this; exact (mul_eq_zero.mp this).resolve_right hk1_2
      obtain ⟨q, hq0, hAq⟩ := (hoff_diag A1 hst_p).1 0
      fin_cases q; exact hq0 rfl; exact hAq h0; exact hAq h02
    have hA1_02_ne : A1 0 2 ≠ 0 := by
      intro h0
      have h01 : A1 0 1 = 0 := by have := hcol12 0; rw [h0, zero_mul, add_zero] at this; exact (mul_eq_zero.mp this).resolve_right hk1_1
      exact hA1_01_ne h01
    -- Conjugate by diagonal `Dmat = diag(1, A1 0 1, A1 0 2)` (`Dmat * mkStd A1 * Dmat⁻¹ = mkStd A`)!
    let Dmat : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal ![1, A1 0 1, A1 0 2]
    let Dinv : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal ![1, (A1 0 1)⁻¹, (A1 0 2)⁻¹]
    have hDD : Dmat * Dinv = 1 := by
      ext p q; fin_cases p <;> fin_cases q <;> simp [Dmat, Dinv, Matrix.mul_apply, Fin.sum_univ_three, hA1_01_ne, hA1_02_ne]
    have hD_u : IsUnit Dmat.det := by
      have h := congrArg Matrix.det hDD; rw [Matrix.det_mul, Matrix.det_one] at h; exact isUnit_iff_exists_inv.mpr ⟨_, h⟩
    have hDi_u : IsUnit Dinv.det := by
      have h := congrArg Matrix.det hDD; rw [Matrix.det_mul, Matrix.det_one] at h; exact isUnit_iff_exists_inv.mpr ⟨_, mul_comm Dmat.det Dinv.det ▸ h⟩
    let A : Matrix (Fin 3) (Fin 3) K := Dmat * A1 * Dinv
    have hconjD : (fun i => Dmat * mkStd A1 i * Dinv) = mkStd A := by
      funext i; fin_cases i
      · rfl
      · ext p q; fin_cases p <;> fin_cases q <;> simp [mkStd, Dmat, Dinv, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, hA1_01_ne, hA1_02_ne]
      · ext p q; fin_cases p <;> fin_cases q <;> simp [mkStd, Dmat, Dinv, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, hA1_01_ne, hA1_02_ne]
      · ext p q; fin_cases p <;> fin_cases q <;> simp [mkStd, Dmat, Dinv, Matrix.mul_apply, Fin.sum_univ_three, Matrix.single_apply, hA1_01_ne, hA1_02_ne]
    have hDB_D : DB (mkStd A) = DB (mkStd A1) := by
      rw [← hconjD]; exact DB_mul_mul (by omega : 1 ≤ 3) hst_p.1 hD_u hDi_u
    have hA_full : IsFull (mkStd A) := by rw [← hconjD]; exact isFull_mul_mul hD_u hDi_u hst_p.1
    -- Extract exact normal form `A = !![a, 1, 1; a*x + z, x, x; a*y, y, y]` with `y ≠ 0, z ≠ 0`!
    let a : K := A 0 0
    let x : K := A 1 1
    let y : K := A 2 1
    let z : K := A 1 0 - a * x
    have hA_ent : ∀ p q : Fin 3, A p q = ![1, A1 0 1, A1 0 2] p * A1 p q * ![1, (A1 0 1)⁻¹, (A1 0 2)⁻¹] q := fun p q => by
      dsimp only [A, Dmat, Dinv]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hA_01 : A 0 1 = 1 := by rw [hA_ent]; simp [hA1_01_ne]
    have hA_02 : A 0 2 = 1 := by rw [hA_ent]; simp [hA1_02_ne]
    have hA_col12 : ∀ p : Fin 3, A p 2 = A p 1 := fun p => by
      have h0 := hcol12 0; have hp := hcol12 p
      have hrat : A1 p 2 * A1 0 1 = A1 p 1 * A1 0 2 := by
        have h1 : A1 p 2 * A1 0 1 * k1 2 = A1 p 1 * A1 0 2 * k1 2 := by
          linear_combination A1 0 1 * hp - A1 p 1 * h0
        exact mul_right_cancel₀ hk1_2 h1
      rw [hA_ent p 2, hA_ent p 1]; simp only [Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hA1_01_ne, hA1_02_ne]; linear_combination ![1, A1 0 1, A1 0 2] p * hrat
    have hy_ne : y ≠ 0 := by
      have h0 := hrow02 1
      have h21_ne : A1 2 1 ≠ 0 := fun h21 => by
        rw [h21, zero_mul, add_zero] at h0; exact hA1_01_ne ((mul_eq_zero.mp h0).resolve_right hl1_0)
      dsimp only [y]; rw [hA_ent 2 1]; simp only [Matrix.cons_val_one, Matrix.cons_val]
      exact mul_ne_zero (mul_ne_zero hA1_02_ne h21_ne) (inv_ne_zero hA1_01_ne)
    have hA_20 : A 2 0 = a * y := by
      have h0 := hrow02 0; have h1 := hrow02 1
      have hrat : A1 2 0 * A1 0 1 = A1 0 0 * A1 2 1 := by
        have h2 : A1 2 0 * A1 0 1 * l1 2 = A1 0 0 * A1 2 1 * l1 2 := by
          linear_combination A1 0 1 * h0 - A1 0 0 * h1
        exact mul_right_cancel₀ hl1_2 h2
      dsimp only [a, y]; rw [hA_ent 2 0, hA_ent 0 0, hA_ent 2 1]
      have h1' : ![1, A1 0 1, A1 0 2] 0 = 1 := rfl
      have h2' : ![1, A1 0 1, A1 0 2] 2 = A1 0 2 := rfl
      have h3' : ![1, (A1 0 1)⁻¹, (A1 0 2)⁻¹] 0 = 1 := rfl
      have h4' : ![1, (A1 0 1)⁻¹, (A1 0 2)⁻¹] 1 = (A1 0 1)⁻¹ := rfl
      rw [h1', h2', h3', h4']
      field_simp [hA1_01_ne]; linear_combination hrat
    have hA_eq : A = !![a, 1, 1; a * x + z, x, x; a * y, y, y] := by
      ext p q; fin_cases p <;> fin_cases q <;> simp [hA_01, hA_02, hA_col12, hA_20, a, x, y, z]
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hA_rk1 : A.rank ≤ 1 := by
        have hsub : LinearMap.range (Matrix.toLin' A) ≤ Submodule.span K {![1, x, y]} := by
          rintro _ ⟨v, rfl⟩
          have hv : A *ᵥ v = (a * v 0 + v 1 + v 2) • ![1, x, y] := by
            ext p; fin_cases p <;> simp [hA_eq, hz0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
          change A *ᵥ v ∈ _; rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        have hle := Submodule.finrank_mono hsub
        have hsp : Module.finrank K (Submodule.span K {(![1, x, y] : Fin 3 → K)}) = 1 :=
          finrank_span_singleton (fun h => by have := congrFun h 0; simp at this)
        exact hle.trans hsp.le
      have hA_rk2 : A.rank = 2 := by
        have hD_inj : Function.Injective (Matrix.toLin' Dmat) := fun u v h => by
          simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hD_u] using congrArg (Matrix.toLin' Dmat⁻¹) h
        have hDi_surj : Function.Surjective (Matrix.toLin' Dinv) := fun v =>
          ⟨Dinv⁻¹ *ᵥ v, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDi_u]⟩
        change Module.finrank K (LinearMap.range (Matrix.toLin' (Dmat * A1 * Dinv))) = 2
        rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.range_comp, LinearMap.range_eq_top.mpr hDi_surj,
          Submodule.map_top, LinearMap.range_comp, finrank_map_eq_of_inj hD_inj]; exact hA1_rk
      omega
    -- Relevant coefficients of `detPencil3 (mkStd A)`: `1`, `x`, `y`, `-z`!
    have hqFin_ge_1 : ∀ w0 : FinitePlace K, (1 : ℝ) ≤ (qFin w0 (mkStd A)) ^ 6 := fun w0 => by
      have h := qFin_pow_six_ge_sq_coeff_detPencil3 (mkStd A) w0
        (Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1) (by simp [Fin.sum_univ_four])
      have hc : (detPencil3 (mkStd A)).coeff (Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1) = 1 := by
        let φ : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 3) K :=
          MvPolynomial.eval₂Hom MvPolynomial.C ![0, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
        have hφ_det : φ (detPencil3 (mkStd A)) = MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
          unfold detPencil3
          have h1 := RingHom.map_det φ (∑ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) K) • (mkStd A i).map MvPolynomial.C)
          rw [h1]
          have hmat : φ.mapMatrix (∑ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) K) • (mkStd A i).map MvPolynomial.C) =
              Matrix.diagonal ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] := by
            ext p q; fin_cases p <;> fin_cases q <;>
              simp [φ, mkStd, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Fin.sum_univ_four, map_sum]
          rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]; simp [mul_assoc]
        have hφ_c : (φ (detPencil3 (mkStd A))).coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) =
            (detPencil3 (mkStd A)).coeff (Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1) := by
          conv_lhs => rw [MvPolynomial.as_sum (detPencil3 (mkStd A)), map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single (Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1)]
          · simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
              add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one, one_mul]
            rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) * MvPolynomial.X 1 * MvPolynomial.X 2 =
              MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 by
                simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_assoc],
              MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
          · intro γ _ hne
            simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            by_cases hγ0 : γ 0 = 0
            · rw [hγ0, pow_zero, one_mul,
                show (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) ^ γ 1 * MvPolynomial.X 1 ^ γ 2 * MvPolynomial.X 2 ^ γ 3 =
                  MvPolynomial.monomial (Finsupp.single 0 (γ 1) + Finsupp.single 1 (γ 2) + Finsupp.single 2 (γ 3)) 1 by
                    simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, add_assoc],
                MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
              intro heq; apply hne; ext i
              have h1' := congrArg (fun g : Fin 3 →₀ ℕ => g 0) heq
              have h2' := congrArg (fun g : Fin 3 →₀ ℕ => g 1) heq
              have h3' := congrArg (fun g : Fin 3 →₀ ℕ => g 2) heq
              fin_cases i <;> simp at h1' h2' h3' ⊢ <;> omega
            · simp [zero_pow hγ0]
          · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
        rw [← hφ_c, hφ_det,
          show (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) * MvPolynomial.X 1 * MvPolynomial.X 2 =
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 by
              simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_assoc],
          MvPolynomial.coeff_monomial, if_pos rfl]
      rw [hc, map_one, one_pow] at h; exact h
    have hqFin_ge_x : ∀ w0 : FinitePlace K, (w0 x) ^ 2 ≤ (qFin w0 (mkStd A)) ^ 6 := fun w0 => by
      have h := qFin_pow_six_ge_sq_coeff_detPencil3 (mkStd A) w0
        (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1) (by simp [Fin.sum_univ_four])
      have hc : (detPencil3 (mkStd A)).coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1) = x := by
        let φ : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 3) K :=
          MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, 0, MvPolynomial.X 2]
        have hφ_det : φ (detPencil3 (mkStd A)) =
            (Matrix.of ![![MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.C 1 * MvPolynomial.X 0, MvPolynomial.C 1 * MvPolynomial.X 0],
              ![MvPolynomial.C (a * x + z) * MvPolynomial.X 0, MvPolynomial.C x * MvPolynomial.X 0, MvPolynomial.C x * MvPolynomial.X 0],
              ![MvPolynomial.C (a * y) * MvPolynomial.X 0, MvPolynomial.C y * MvPolynomial.X 0, MvPolynomial.C y * MvPolynomial.X 0 + MvPolynomial.X 2]]).det := by
          unfold detPencil3
          have h1 := RingHom.map_det φ (∑ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) K) • (mkStd A i).map MvPolynomial.C)
          rw [h1]; congr 1; apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
            (simp [φ, mkStd, hA_eq, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Fin.sum_univ_four, map_sum]; try ring)
        have hφ_c : (φ (detPencil3 (mkStd A))).coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) =
            (detPencil3 (mkStd A)).coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1) := by
          conv_lhs => rw [MvPolynomial.as_sum (detPencil3 (mkStd A)), map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1)]
          · simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
              add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one, mul_one]
            rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) * MvPolynomial.X 1 * MvPolynomial.X 2 =
              MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 by
                simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_assoc],
              MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
          · intro γ _ hne
            simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            by_cases hγ2 : γ 2 = 0
            · rw [hγ2, pow_zero, mul_one,
                show (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) ^ γ 0 * MvPolynomial.X 1 ^ γ 1 * MvPolynomial.X 2 ^ γ 3 =
                  MvPolynomial.monomial (Finsupp.single 0 (γ 0) + Finsupp.single 1 (γ 1) + Finsupp.single 2 (γ 3)) 1 by
                    simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, add_assoc],
                MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
              intro heq; apply hne; ext i
              have h0' := congrArg (fun g : Fin 3 →₀ ℕ => g 0) heq
              have h1' := congrArg (fun g : Fin 3 →₀ ℕ => g 1) heq
              have h3' := congrArg (fun g : Fin 3 →₀ ℕ => g 2) heq
              fin_cases i <;> simp at h0' h1' h3' ⊢ <;> omega
            · simp [zero_pow hγ2]
          · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
        rw [← hφ_c, hφ_det, Matrix.det_fin_three]
        have hpoly_s :
            (MvPolynomial.C a * (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) + MvPolynomial.X 1) * (MvPolynomial.C x * MvPolynomial.X 0) * (MvPolynomial.C y * MvPolynomial.X 0 + MvPolynomial.X 2) -
            (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.C x * MvPolynomial.X 0) * (MvPolynomial.C y * MvPolynomial.X 0) -
            (MvPolynomial.C 1 * MvPolynomial.X 0) * (MvPolynomial.C (a * x + z) * MvPolynomial.X 0) * (MvPolynomial.C y * MvPolynomial.X 0 + MvPolynomial.X 2) +
            (MvPolynomial.C 1 * MvPolynomial.X 0) * (MvPolynomial.C x * MvPolynomial.X 0) * (MvPolynomial.C (a * y) * MvPolynomial.X 0) +
            (MvPolynomial.C 1 * MvPolynomial.X 0) * (MvPolynomial.C (a * x + z) * MvPolynomial.X 0) * (MvPolynomial.C y * MvPolynomial.X 0) -
            (MvPolynomial.C 1 * MvPolynomial.X 0) * (MvPolynomial.C x * MvPolynomial.X 0) * (MvPolynomial.C (a * y) * MvPolynomial.X 0) =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1) x +
            MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 2 1) (-z) := by
          have hm1 : MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1) x =
              MvPolynomial.C x * (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) * MvPolynomial.X 1 * MvPolynomial.X 2 := by
            simp [MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, add_assoc]
          have hm2 : MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 2 + Finsupp.single 2 1) (-z) =
              MvPolynomial.C (-z) * (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) * MvPolynomial.X 0 * MvPolynomial.X 2 := by
            simp only [MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add, add_assoc]
          rw [hm1, hm2]; simp only [map_add, map_mul, map_neg, map_one]; ring
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [hpoly_s, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, if_pos rfl, if_neg]
        · ring
        · intro heq; have := congrArg (fun g : Fin 3 →₀ ℕ => g 0) heq; simp at this
      rw [hc] at h; exact h
    have hqFin_ge_z : ∀ w0 : FinitePlace K, (w0 z) ^ 2 ≤ (qFin w0 (mkStd A)) ^ 6 := fun w0 => by
      have h := qFin_pow_six_ge_sq_coeff_detPencil3 (mkStd A) w0
        (Finsupp.single 0 2 + Finsupp.single 3 1) (by simp [Fin.sum_univ_four])
      have hc : (detPencil3 (mkStd A)).coeff (Finsupp.single 0 2 + Finsupp.single 3 1) = -z := by
        let φ : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 2) K :=
          MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, 0, 0, MvPolynomial.X 1]
        have hφ_det : φ (detPencil3 (mkStd A)) =
            (Matrix.of ![![MvPolynomial.C a * MvPolynomial.X 0, MvPolynomial.C 1 * MvPolynomial.X 0, MvPolynomial.C 1 * MvPolynomial.X 0],
              ![MvPolynomial.C (a * x + z) * MvPolynomial.X 0, MvPolynomial.C x * MvPolynomial.X 0, MvPolynomial.C x * MvPolynomial.X 0],
              ![MvPolynomial.C (a * y) * MvPolynomial.X 0, MvPolynomial.C y * MvPolynomial.X 0, MvPolynomial.C y * MvPolynomial.X 0 + MvPolynomial.X 1]]).det := by
          unfold detPencil3
          have h1 := RingHom.map_det φ (∑ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) K) • (mkStd A i).map MvPolynomial.C)
          rw [h1]; congr 1; apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
            (simp [φ, mkStd, hA_eq, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Fin.sum_univ_four, map_sum]; try ring)
        have hφ_c : (φ (detPencil3 (mkStd A))).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) =
            (detPencil3 (mkStd A)).coeff (Finsupp.single 0 2 + Finsupp.single 3 1) := by
          conv_lhs => rw [MvPolynomial.as_sum (detPencil3 (mkStd A)), map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single (Finsupp.single 0 2 + Finsupp.single 3 1)]
          · simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
              add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one, mul_one]
            rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ 2 * MvPolynomial.X 1 =
              MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 by
                simp only [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add],
              MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
          · intro γ _ hne
            simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            by_cases hγ1 : γ 1 = 0
            · by_cases hγ2 : γ 2 = 0
              · simp only [hγ1, hγ2, pow_zero, mul_one]
                rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ γ 0 * MvPolynomial.X 1 ^ γ 3 =
                    MvPolynomial.monomial (Finsupp.single 0 (γ 0) + Finsupp.single 1 (γ 3)) 1 by
                      simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial],
                  MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
                intro heq; apply hne; ext i
                have h0' := congrArg (fun g : Fin 2 →₀ ℕ => g 0) heq
                have h3' := congrArg (fun g : Fin 2 →₀ ℕ => g 1) heq
                fin_cases i <;> simp at h0' h3' ⊢ <;> omega
              · simp [zero_pow hγ2]
            · simp [zero_pow hγ1]
          · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
        rw [← hφ_c, hφ_det, Matrix.det_fin_three]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hpoly_s :
            (MvPolynomial.C a * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)) * (MvPolynomial.C x * MvPolynomial.X 0) * (MvPolynomial.C y * MvPolynomial.X 0 + MvPolynomial.X 1) -
            (MvPolynomial.C a * MvPolynomial.X 0) * (MvPolynomial.C x * MvPolynomial.X 0) * (MvPolynomial.C y * MvPolynomial.X 0) -
            (MvPolynomial.C 1 * MvPolynomial.X 0) * (MvPolynomial.C (a * x + z) * MvPolynomial.X 0) * (MvPolynomial.C y * MvPolynomial.X 0 + MvPolynomial.X 1) +
            (MvPolynomial.C 1 * MvPolynomial.X 0) * (MvPolynomial.C x * MvPolynomial.X 0) * (MvPolynomial.C (a * y) * MvPolynomial.X 0) +
            (MvPolynomial.C 1 * MvPolynomial.X 0) * (MvPolynomial.C (a * x + z) * MvPolynomial.X 0) * (MvPolynomial.C y * MvPolynomial.X 0) -
            (MvPolynomial.C 1 * MvPolynomial.X 0) * (MvPolynomial.C x * MvPolynomial.X 0) * (MvPolynomial.C (a * y) * MvPolynomial.X 0) =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1) (-z) := by
          have hm : MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1) (-z) =
              MvPolynomial.C (-z) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) * MvPolynomial.X 0 * MvPolynomial.X 1 := by
            simp only [MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, ← Finsupp.single_add]
          rw [hm]; simp only [map_add, map_mul, map_neg, map_one]; ring
        rw [hpoly_s, MvPolynomial.coeff_monomial, if_pos rfl]
      rw [hc] at h
      have hneg : w0 (-z) = w0 z := w0.val.map_neg z
      rwa [hneg] at h
    have hqFin_ge_y : ∀ w0 : FinitePlace K, (w0 y) ^ 2 ≤ (qFin w0 (mkStd A)) ^ 6 := fun w0 => by
      have h := qFin_pow_six_ge_sq_coeff_detPencil3 (mkStd A) w0
        (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) (by simp [Fin.sum_univ_four])
      have hc : (detPencil3 (mkStd A)).coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) = y := by
        let φ : MvPolynomial (Fin 4) K →+* MvPolynomial (Fin 3) K :=
          MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]
        have hφ_det : φ (detPencil3 (mkStd A)) =
            (Matrix.of ![![MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.C 1 * MvPolynomial.X 0, MvPolynomial.C 1 * MvPolynomial.X 0],
              ![MvPolynomial.C (a * x + z) * MvPolynomial.X 0, MvPolynomial.C x * MvPolynomial.X 0 + MvPolynomial.X 2, MvPolynomial.C x * MvPolynomial.X 0],
              ![MvPolynomial.C (a * y) * MvPolynomial.X 0, MvPolynomial.C y * MvPolynomial.X 0, MvPolynomial.C y * MvPolynomial.X 0]]).det := by
          unfold detPencil3
          have h1 := RingHom.map_det φ (∑ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) K) • (mkStd A i).map MvPolynomial.C)
          rw [h1]; congr 1; apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
            (simp [φ, mkStd, hA_eq, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Fin.sum_univ_four, map_sum]; try ring)
        have hφ_c : (φ (detPencil3 (mkStd A))).coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) =
            (detPencil3 (mkStd A)).coeff (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) := by
          conv_lhs => rw [MvPolynomial.as_sum (detPencil3 (mkStd A)), map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1)]
          · simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four, Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
              add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one, mul_one]
            rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) * MvPolynomial.X 1 * MvPolynomial.X 2 =
              MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 by
                simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_assoc],
              MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_pos rfl]
          · intro γ _ hne
            simp only [φ, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            by_cases hγ3 : γ 3 = 0
            · rw [hγ3, pow_zero, mul_one,
                show (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) ^ γ 0 * MvPolynomial.X 1 ^ γ 1 * MvPolynomial.X 2 ^ γ 2 =
                  MvPolynomial.monomial (Finsupp.single 0 (γ 0) + Finsupp.single 1 (γ 1) + Finsupp.single 2 (γ 2)) 1 by
                    simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, add_assoc],
                MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, if_neg]
              intro heq; apply hne; ext i
              have h0' := congrArg (fun g : Fin 3 →₀ ℕ => g 0) heq
              have h1' := congrArg (fun g : Fin 3 →₀ ℕ => g 1) heq
              have h2' := congrArg (fun g : Fin 3 →₀ ℕ => g 2) heq
              fin_cases i <;> simp at h0' h1' h2' ⊢ <;> omega
            · simp [zero_pow hγ3]
          · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
        rw [← hφ_c, hφ_det, Matrix.det_fin_three]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hpoly_s :
            (MvPolynomial.C a * (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) + MvPolynomial.X 1) * (MvPolynomial.C x * MvPolynomial.X 0 + MvPolynomial.X 2) * (MvPolynomial.C y * MvPolynomial.X 0) -
            (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.C x * MvPolynomial.X 0) * (MvPolynomial.C y * MvPolynomial.X 0) -
            (MvPolynomial.C 1 * MvPolynomial.X 0) * (MvPolynomial.C (a * x + z) * MvPolynomial.X 0) * (MvPolynomial.C y * MvPolynomial.X 0) +
            (MvPolynomial.C 1 * MvPolynomial.X 0) * (MvPolynomial.C x * MvPolynomial.X 0) * (MvPolynomial.C (a * y) * MvPolynomial.X 0) +
            (MvPolynomial.C 1 * MvPolynomial.X 0) * (MvPolynomial.C (a * x + z) * MvPolynomial.X 0) * (MvPolynomial.C y * MvPolynomial.X 0) -
            (MvPolynomial.C 1 * MvPolynomial.X 0) * (MvPolynomial.C x * MvPolynomial.X 0 + MvPolynomial.X 2) * (MvPolynomial.C (a * y) * MvPolynomial.X 0) =
            MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1) y := by
          have hm : MvPolynomial.monomial (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1) y =
              MvPolynomial.C y * (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) * MvPolynomial.X 1 * MvPolynomial.X 2 := by
            simp [MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, add_assoc]
          rw [hm]; simp only [map_add, map_mul, map_one]; ring
        rw [hpoly_s, MvPolynomial.coeff_monomial, if_pos rfl]
      rw [hc] at h; exact h
    -- Master infinite-place Gram-determinant lower bound for `mkStd A`:
    have harch_gram : ∀ (v0 : InfinitePlace K) (H G : Matrix (Fin 3) (Fin 3) ℂ),
        IsUnit H.det → IsUnit G.det →
        let X : ℝ := v0 x; let Y : ℝ := v0 y; let Z : ℝ := v0 z
        ∃ (D Δ R m n t : ℝ),
          0 < D ∧ 0 < Δ ∧ 1 ≤ R ∧ 1 ≤ m ∧ 1 ≤ n ∧ 0 < t ∧
          R * t ^ 2 / Δ = m * n ∧ (64 / 27 : ℝ) ≤ R * m * n ∧
          R + R * (t / D) + m * X ^ 2 + n * Y ^ 2 + m * Z ^ 2 + (D * t / Δ) * Y ^ 2 * Z ^ 2 ≤
            (archObj v0 (mkStd A) H G) ^ 6 ∧
          (x = 0 → R + R * (t / D) + m * Z ^ 2 + n * Y ^ 2 + m * Z ^ 2 * (D / t) + (D * t / Δ) * Y ^ 2 * Z ^ 2 ≤
            (archObj v0 (mkStd A) H G) ^ 6) := by
      intro v0 H G hH hG X Y Z
      have hQ_ge := archObj_pow_six_ge_gram_det (fun i => (mkStd A i).map v0.embedding) hH hG
      rw [← archObj_pow_six_eq v0 (mkStd A) hH hG] at hQ_ge
      -- Rows of `G`: `p, v, w' ∈ ℂ^3`, and complex scalars `aC, xC, yC, zC`:
      let aC : ℂ := v0.embedding a; let xC : ℂ := v0.embedding x
      let yC : ℂ := v0.embedding y; let zC : ℂ := v0.embedding z
      have hX_eq : ‖xC‖ = X := InfinitePlace.norm_embedding_eq v0 x
      have hY_eq : ‖yC‖ = Y := InfinitePlace.norm_embedding_eq v0 y
      have hZ_eq : ‖zC‖ = Z := InfinitePlace.norm_embedding_eq v0 z
      let p : Fin 3 → ℂ := fun k => G 0 k
      let v : Fin 3 → ℂ := fun k => G 1 k
      let w' : Fin 3 → ℂ := fun k => G 2 k
      let ip : (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℂ := fun f g => ∑ k : Fin 3, f k * conj (g k)
      let D : ℝ := ∑ k : Fin 3, ‖p k‖ ^ 2
      let r0 : ℝ := ∑ k : Fin 3, ‖v k‖ ^ 2
      let s0 : ℝ := ∑ k : Fin 3, ‖w' k‖ ^ 2
      have hD_pos : 0 < D := by
        have hne : p ≠ 0 := fun h0 => hG.ne_zero (by
          rw [Matrix.det_fin_three]; have hp0 := congrFun h0 0; have hp1 := congrFun h0 1; have hp2 := congrFun h0 2
          simp [p] at hp0 hp1 hp2; simp [hp0, hp1, hp2])
        obtain ⟨k0, hk0⟩ : ∃ k0, p k0 ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
        exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hk0))
          (Finset.single_le_sum (fun k _ => sq_nonneg ‖p k‖) (Finset.mem_univ k0))
      -- Orthogonal projections `u, b` of `v, w'` onto `p^⊥`:
      let αv : ℂ := ip v p / (D : ℂ)
      let αw : ℂ := ip w' p / (D : ℂ)
      let u : Fin 3 → ℂ := fun k => v k - αv * p k
      let b : Fin 3 → ℂ := fun k => w' k - αw * p k
      have hip_self : ∀ f : Fin 3 → ℂ, ip f f = ((∑ k : Fin 3, ‖f k‖ ^ 2 : ℝ) : ℂ) := fun f => by
        dsimp only [ip]; rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hup : ip u p = 0 := by
        dsimp only [ip, u, αv]
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        change ip v p - (ip v p / (D : ℂ)) * ip p p = 0
        rw [hip_self p]; have hDne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
        field_simp [hDne]; ring
      have hbp : ip b p = 0 := by
        dsimp only [ip, b, αw]
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        change ip w' p - (ip w' p / (D : ℂ)) * ip p p = 0
        rw [hip_self p]; have hDne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
        field_simp [hDne]; ring
      let r : ℝ := ∑ k : Fin 3, ‖u k‖ ^ 2
      let s : ℝ := ∑ k : Fin 3, ‖b k‖ ^ 2
      let t : ℝ := ∑ k : Fin 3, ‖u k + b k‖ ^ 2
      let Δ : ℝ := r * s - ‖ip u b‖ ^ 2
      -- Row-operation invariance: `det G = det ![p, u, b]`, hence `‖det G‖^2 = D * Δ`!
      have hdetG_sq : ‖G.det‖ ^ 2 = D * Δ := by
        let G' : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![p, u, b]
        have hdet_eq : G.det = G'.det := by
          let L : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; -αv, 1, 0; -αw, 0, 1]
          have hLG : L * G = G' := by
            ext i k; fin_cases i <;> simp [L, G', p, u, b, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
          have hLdet : L.det = 1 := by rw [Matrix.det_fin_three]; simp [L]
          have hd := congrArg Matrix.det hLG; rw [Matrix.det_mul, hLdet, one_mul] at hd; exact hd
        have hgram : (G' * G'ᴴ).det = ((D * Δ : ℝ) : ℂ) := by
          have hent : G' * G'ᴴ = !![ip p p, 0, 0; 0, ip u u, ip u b; 0, conj (ip u b), ip b b] := by
            have hconj_ip : ∀ f g : Fin 3 → ℂ, ip g f = conj (ip f g) := fun f g => by
              dsimp only [ip]; rw [map_sum]; refine Finset.sum_congr rfl fun k _ => by simp [map_mul, Complex.conj_conj, mul_comm]
            have hpu : ip p u = 0 := by rw [hconj_ip, hup, map_zero]
            have hpb : ip p b = 0 := by rw [hconj_ip, hbp, map_zero]
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [G', Matrix.mul_apply, Matrix.conjTranspose_apply, ip, hup, hbp, hpu, hpb, ← hconj_ip]
          rw [hent, Matrix.det_fin_three, hip_self p, hip_self u, hip_self b]
          have hm : ip u b * conj (ip u b) = ((‖ip u b‖ : ℂ) ^ 2) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          rw [show (∑ k : Fin 3, ‖p k‖ ^ 2) = D from rfl,
              show (∑ k : Fin 3, ‖u k‖ ^ 2) = r from rfl,
              show (∑ k : Fin 3, ‖b k‖ ^ 2) = s from rfl]
          simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            zero_mul, mul_zero, sub_zero, add_zero]
          push_cast [Δ]
          rw [← hm]; ring
        have h1 : ((‖G.det‖ ^ 2 : ℝ) : ℂ) = (G' * G'ᴴ).det := by
          rw [hdet_eq, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
            Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hgram] at h1; exact_mod_cast congrArg Complex.re h1
      have hΔ_pos : 0 < Δ := by
        have hpos : 0 < D * Δ := by rw [← hdetG_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hG.ne_zero)
        exact pos_of_mul_pos_right hpos hD_pos.le
      have hr_pos : 0 < r := by
        by_contra hle; push Not at hle
        have hr0' : r = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hΔ_le : Δ ≤ 0 := by dsimp only [Δ]; rw [hr0', zero_mul, zero_sub]; exact neg_nonpos.mpr (sq_nonneg _)
        linarith
      have hs_pos : 0 < s := by
        by_contra hle; push Not at hle
        have hs0' : s = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hΔ_le : Δ ≤ 0 := by dsimp only [Δ]; rw [hs0', mul_zero, zero_sub]; exact neg_nonpos.mpr (sq_nonneg _)
        linarith
      have ht_eq : t = r + s + 2 * (ip u b).re := by
        have h1 : ((t : ℝ) : ℂ) = ip (fun k => u k + b k) (fun k => u k + b k) := (hip_self _).symm
        have h2 : ip (fun k => u k + b k) (fun k => u k + b k) = ip u u + ip b b + (ip u b + conj (ip u b)) := by
          dsimp only [ip]
          have hconj_ip : conj (∑ k : Fin 3, u k * conj (b k)) = ∑ k : Fin 3, b k * conj (u k) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by simp [map_mul, Complex.conj_conj, mul_comm]
          rw [hconj_ip, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by simp only [map_add]; ring
        rw [h2, hip_self u, hip_self b] at h1
        have hre := congrArg Complex.re h1
        simp only [Complex.ofReal_re, Complex.add_re, Complex.conj_re] at hre
        linarith
      have hnorm_ip : ‖ip u b‖ ^ 2 = (ip u b).re ^ 2 + (ip u b).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      obtain ⟨ht_pos, hR_ge1, hm_ge1, hn_ge1, hRmn_ge⟩ := proj2_geom_ineqs hr_pos hs_pos ht_eq (by
        dsimp only [Δ] at hΔ_pos; linarith)
      rw [← hnorm_ip] at hR_ge1 hm_ge1 hn_ge1 hRmn_ge
      let R : ℝ := r * s / Δ; let m : ℝ := s * t / Δ; let n : ℝ := r * t / Δ
      -- Orthogonal Pythagoras bounds: `r0 ≥ r`, `s0 ≥ s`, `‖h‖^2 ≥ t`, `‖x h + z p‖^2 ≥ X^2 t`, `D ‖h‖^2 - |⟨h, p⟩|^2 = D t`!
      have hpyth : ∀ (f : Fin 3 → ℂ) (c : ℂ), ip f p = 0 →
          ∑ k : Fin 3, ‖f k + c * p k‖ ^ 2 = (∑ k : Fin 3, ‖f k‖ ^ 2) + ‖c‖ ^ 2 * D := fun f c hfp => by
        have h1 : ((∑ k : Fin 3, ‖f k + c * p k‖ ^ 2 : ℝ) : ℂ) = ip (fun k => f k + c * p k) (fun k => f k + c * p k) :=
          (hip_self _).symm
        have h2 : ip (fun k => f k + c * p k) (fun k => f k + c * p k) =
            ip f f + (c * conj c) * ip p p + (conj c * ip f p + c * conj (ip f p)) := by
          dsimp only [ip]
          have hc : conj (∑ k : Fin 3, f k * conj (p k)) = ∑ k : Fin 3, p k * conj (f k) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by simp [map_mul, Complex.conj_conj, mul_comm]
          rw [hc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by simp only [map_add, map_mul]; ring
        rw [h2, hfp, mul_zero, map_zero, mul_zero, add_zero, add_zero, hip_self f, hip_self p,
          Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
        exact_mod_cast congrArg Complex.re h1
      have hr0_ge : r ≤ r0 := by
        have hveq : v = fun k => u k + αv * p k := funext fun k => by dsimp only [u]; ring
        have := hpyth u αv hup
        have hv2 : r0 = ∑ k : Fin 3, ‖u k + αv * p k‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ => by rw [congrFun hveq k]
        rw [← hv2] at this; linarith [mul_nonneg (sq_nonneg ‖αv‖) hD_pos.le]
      have hs0_ge : s ≤ s0 := by
        have hweq : w' = fun k => b k + αw * p k := funext fun k => by dsimp only [b]; ring
        have := hpyth b αw hbp
        have hw2 : s0 = ∑ k : Fin 3, ‖b k + αw * p k‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ => by rw [congrFun hweq k]
        rw [← hw2] at this; linarith [mul_nonneg (sq_nonneg ‖αw‖) hD_pos.le]
      let h : Fin 3 → ℂ := fun k => aC * p k + v k + w' k
      let H2 : ℝ := ∑ k : Fin 3, ‖h k‖ ^ 2
      let Q2 : ℝ := ∑ k : Fin 3, ‖xC * h k + zC * p k‖ ^ 2
      have hub_orth : ip (fun k => u k + b k) p = 0 := by
        dsimp only [ip] at hup hbp ⊢; simp_rw [add_mul, Finset.sum_add_distrib, hup, hbp, add_zero]
      have hh_decomp : h = fun k => (u k + b k) + (aC + αv + αw) * p k := funext fun k => by
        dsimp only [h, u, b]; ring
      have hH2_eq : H2 = t + ‖aC + αv + αw‖ ^ 2 * D := by
        dsimp only [H2]; rw [hh_decomp]; exact hpyth (fun k => u k + b k) (aC + αv + αw) hub_orth
      have hH2_ge : t ≤ H2 := by rw [hH2_eq]; linarith [mul_nonneg (sq_nonneg ‖aC + αv + αw‖) hD_pos.le]
      have hQ2_ge : X ^ 2 * t ≤ Q2 := by
        have hdec : (fun k => xC * h k + zC * p k) =
            fun k => (xC * (u k + b k)) + (xC * (aC + αv + αw) + zC) * p k := funext fun k => by
          rw [congrFun hh_decomp k]; ring
        have horth : ip (fun k => xC * (u k + b k)) p = 0 := by
          dsimp only [ip]; simp_rw [mul_assoc, ← Finset.mul_sum]; rw [show ∑ k : Fin 3, (u k + b k) * conj (p k) = 0 from hub_orth, mul_zero]
        have hpy := hpyth (fun k => xC * (u k + b k)) (xC * (aC + αv + αw) + zC) horth
        have h1 : ∑ k : Fin 3, ‖xC * (u k + b k)‖ ^ 2 = X ^ 2 * t := by
          dsimp only [t]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, mul_pow, hX_eq]
        have hQ2_eq : Q2 = ∑ k : Fin 3, ‖xC * (u k + b k) + (xC * (aC + αv + αw) + zC) * p k‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ => by rw [congrFun hdec k]
        rw [hQ2_eq, hpy, h1]; linarith [mul_nonneg (sq_nonneg ‖xC * (aC + αv + αw) + zC‖) hD_pos.le]
      have hQ2_x0 : x = 0 → Q2 = Z ^ 2 * D := fun hx0 => by
        have hxC0 : xC = 0 := by dsimp only [xC]; rw [hx0, map_zero]
        dsimp only [Q2, D]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [hxC0, zero_mul, zero_add, norm_mul, mul_pow, hZ_eq]
      have hDetHP : D * H2 - ‖ip h p‖ ^ 2 = D * t := by
        have hip_hp : ip h p = (aC + αv + αw) * (D : ℂ) := by
          dsimp only [ip] at hub_orth ⊢
          have hpp : ∑ k : Fin 3, p k * conj (p k) = (D : ℂ) := hip_self p
          simp_rw [congrFun hh_decomp, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          have h1 : ∑ k : Fin 3, (u k + b k) * conj (p k) = 0 := hub_orth
          have h2 : ∑ k : Fin 3, u k * conj (p k) + ∑ k : Fin 3, b k * conj (p k) = 0 := by
            rw [← Finset.sum_add_distrib]; simpa [add_mul] using h1
          rw [h2, zero_add, hpp]
        rw [hip_hp, norm_mul, Complex.norm_real, Real.norm_of_nonneg hD_pos.le, mul_pow, hH2_eq]; ring
      -- Exact determinant expansion of `W = ∑ (M_i G)(M_i G)ᴴ` (Equation (17), proved by `ring`!):
      let W : Matrix (Fin 3) (Fin 3) ℂ := ∑ i : Fin 4, ((mkStd A i).map v0.embedding * G) * ((mkStd A i).map v0.embedding * G)ᴴ
      have hW_det : (W.det).re =
          D * r0 * s0 + r0 * s0 * H2 + D * s0 * Q2 + D * r0 * Y ^ 2 * H2 + (s0 + D * Y ^ 2) * Z ^ 2 * (D * t) := by
        -- Compute the 9 entries of `W = diag(D, r0, s0) + (AG)(AG)ᴴ`!
        let AG : Matrix (Fin 3) (Fin 3) ℂ := A.map v0.embedding * G
        have hAG_rows : (∀ k, AG 0 k = h k) ∧ (∀ k, AG 1 k = xC * h k + zC * p k) ∧ (∀ k, AG 2 k = yC * h k) := by
          refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
          · dsimp only [AG, h, p, v, w', aC]; rw [Matrix.mul_apply, Fin.sum_univ_three]
            simp [hA_eq, map_one]
          · dsimp only [AG, h, p, v, w', aC, xC, zC]; rw [Matrix.mul_apply, Fin.sum_univ_three]
            simp [hA_eq, map_add, map_mul]; ring
          · dsimp only [AG, h, p, v, w', aC, yC]; rw [Matrix.mul_apply, Fin.sum_univ_three]
            simp [hA_eq, map_mul]; ring
        have hW_eq : W = Matrix.diagonal ![(D : ℂ), (r0 : ℂ), (s0 : ℂ)] + AG * AGᴴ := by
          dsimp only [W]; rw [Fin.sum_univ_four]
          have hE : ∀ j : Fin 3, ((mkStd A j.succ).map v0.embedding * G) * ((mkStd A j.succ).map v0.embedding * G)ᴴ =
              Matrix.single j j ((![D, r0, s0] j : ℝ) : ℂ) := fun j => by
            ext r' c'
            have hEG : ∀ i k, ((mkStd A j.succ).map v0.embedding * G) i k = if i = j then G j k else 0 := fun i k => by
              have hS : (mkStd A j.succ).map v0.embedding = Matrix.single j j (1 : ℂ) := by
                fin_cases j <;> (ext a1 a2; simp [mkStd, Matrix.single_apply, apply_ite v0.embedding])
              rw [hS, Matrix.mul_apply, Finset.sum_eq_single j]
              · simp [Matrix.single_apply, eq_comm]
              · intro s _ hs; simp [Matrix.single_apply, hs.symm]
              · intro hm; exact absurd (Finset.mem_univ j) hm
            rw [Matrix.mul_apply]
            simp only [Matrix.conjTranspose_apply, hEG, Matrix.single_apply]
            by_cases hrj : r' = j <;> by_cases hcj : c' = j
            · rw [hrj, hcj]; simp only [↓reduceIte, and_self]
              fin_cases j <;> simpa [D, r0, s0, p, v, w', Complex.ofReal_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq] using
                (hip_self (fun k => G _ k)).symm
            · simp [hrj, hcj, Ne.symm hcj]
            · simp [hrj, hcj, Ne.symm hrj]
            · simp [hrj, hcj, Ne.symm hrj]
          have hE0 : ((mkStd A 1).map v0.embedding * G) * ((mkStd A 1).map v0.embedding * G)ᴴ = Matrix.single 0 0 (D : ℂ) := hE 0
          have hE1 : ((mkStd A 2).map v0.embedding * G) * ((mkStd A 2).map v0.embedding * G)ᴴ = Matrix.single 1 1 (r0 : ℂ) := hE 1
          have hE2 : ((mkStd A 3).map v0.embedding * G) * ((mkStd A 3).map v0.embedding * G)ᴴ = Matrix.single 2 2 (s0 : ℂ) := hE 2
          rw [hE0, hE1, hE2]
          have hdiag : Matrix.single (0 : Fin 3) 0 ((D : ℂ)) + Matrix.single 1 1 ((r0 : ℂ)) + Matrix.single 2 2 ((s0 : ℂ)) =
              Matrix.diagonal ![(D : ℂ), (r0 : ℂ), (s0 : ℂ)] := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]
          rw [show (mkStd A 0).map v0.embedding * G = AG from rfl, ← hdiag]; abel
        -- Let `c = ip h p` so every entry of `AG * AGᴴ` is an explicit polynomial in `H2, Q2, c, conj c, xC, yC, zC`!
        let c : ℂ := ip h p
        have h00 : (AG * AGᴴ) 0 0 = (H2 : ℂ) := by
          rw [Matrix.mul_apply]; trans ip h h
          · exact Finset.sum_congr rfl fun k _ => by simp [Matrix.conjTranspose_apply, hAG_rows.1]
          · exact hip_self h
        have h11 : (AG * AGᴴ) 1 1 = (Q2 : ℂ) := by
          rw [Matrix.mul_apply]; trans ip (fun k => xC * h k + zC * p k) (fun k => xC * h k + zC * p k)
          · exact Finset.sum_congr rfl fun k _ => by simp [Matrix.conjTranspose_apply, hAG_rows.2.1]
          · exact hip_self _
        have h22 : (AG * AGᴴ) 2 2 = ((Y ^ 2 * H2 : ℝ) : ℂ) := by
          rw [Matrix.mul_apply]
          have h1 : ∑ k : Fin 3, AG 2 k * (AGᴴ) k 2 = (yC * conj yC) * ip h h := by
            dsimp only [ip]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
              simp [Matrix.conjTranspose_apply, hAG_rows.2.2, map_mul]; ring
          rw [h1, hip_self h, Complex.mul_conj, Complex.normSq_eq_norm_sq, hY_eq, Complex.ofReal_mul]
        have h01 : (AG * AGᴴ) 0 1 = conj xC * (H2 : ℂ) + conj zC * c := by
          rw [Matrix.mul_apply]
          have h1 : ∑ k : Fin 3, AG 0 k * (AGᴴ) k 1 = conj xC * ip h h + conj zC * ip h p := by
            dsimp only [ip]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by
              simp [Matrix.conjTranspose_apply, hAG_rows.1, hAG_rows.2.1, map_add, map_mul]; ring
          rw [h1, hip_self h]
        have h10 : (AG * AGᴴ) 1 0 = xC * (H2 : ℂ) + zC * conj c := by
          rw [Matrix.mul_apply]
          have hconj_c : conj c = ip p h := by
            dsimp only [c, ip]; rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by simp [map_mul, Complex.conj_conj, mul_comm]
          have h1 : ∑ k : Fin 3, AG 1 k * (AGᴴ) k 0 = xC * ip h h + zC * ip p h := by
            dsimp only [ip]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => by
              simp [Matrix.conjTranspose_apply, hAG_rows.1, hAG_rows.2.1]; ring
          rw [h1, hip_self h, hconj_c]
        have h02 : (AG * AGᴴ) 0 2 = conj yC * (H2 : ℂ) := by
          rw [Matrix.mul_apply]
          have h1 : ∑ k : Fin 3, AG 0 k * (AGᴴ) k 2 = conj yC * ip h h := by
            dsimp only [ip]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
              simp [Matrix.conjTranspose_apply, hAG_rows.1, hAG_rows.2.2, map_mul]; ring
          rw [h1, hip_self h]
        have h20 : (AG * AGᴴ) 2 0 = yC * (H2 : ℂ) := by
          rw [Matrix.mul_apply]
          have h1 : ∑ k : Fin 3, AG 2 k * (AGᴴ) k 0 = yC * ip h h := by
            dsimp only [ip]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
              simp [Matrix.conjTranspose_apply, hAG_rows.1, hAG_rows.2.2]; ring
          rw [h1, hip_self h]
        have h12 : (AG * AGᴴ) 1 2 = conj yC * (xC * (H2 : ℂ) + zC * conj c) := by
          rw [← h10, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by simp [Matrix.conjTranspose_apply, hAG_rows.1, hAG_rows.2.2, map_mul]; ring
        have h21 : (AG * AGᴴ) 2 1 = yC * (conj xC * (H2 : ℂ) + conj zC * c) := by
          rw [← h01, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by simp [Matrix.conjTranspose_apply, hAG_rows.1, hAG_rows.2.2]; ring
        have hQ2_id : (Q2 : ℂ) = (xC * conj xC) * (H2 : ℂ) + xC * conj zC * c + conj xC * zC * conj c + (zC * conj zC) * (D : ℂ) := by
          rw [← h11, Matrix.mul_apply]
          have hconj_c : conj c = ip p h := by
            dsimp only [c, ip]; rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by simp [map_mul, Complex.conj_conj, mul_comm]
          rw [hconj_c, ← hip_self h, ← hip_self p]
          dsimp only [c, ip]
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by
            simp [Matrix.conjTranspose_apply, hAG_rows.2.1, map_add, map_mul]; ring
        have hW_detC : W.det = ((D * r0 * s0 + r0 * s0 * H2 + D * s0 * Q2 + D * r0 * Y ^ 2 * H2 +
            (s0 + D * Y ^ 2) * Z ^ 2 * (D * t) : ℝ) : ℂ) := by
          rw [hW_eq, Matrix.det_fin_three]
          simp only [Matrix.add_apply, Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add,
            h00, h11, h22, h01, h10, h02, h20, h12, h21]
          have hy2 : yC * conj yC = (Y : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, hY_eq]
          have hz2 : zC * conj zC = (Z : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, hZ_eq]
          have hc2 : c * conj c = ((‖ip h p‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hDt : (D : ℂ) * (t : ℂ) = (D : ℂ) * (H2 : ℂ) - c * conj c := by
            rw [← Complex.ofReal_mul, hc2, ← hDetHP]; push_cast; rfl
          push_cast
          rw [hDt, ← hy2, ← hz2, hQ2_id]
          ring
        rw [hW_detC, Complex.ofReal_re]
      -- Divide by `‖det G‖^2 = D * Δ` and substitute `r0 ≥ r`, `s0 ≥ s`, `H2 ≥ t`, `Q2 ≥ X^2 t` (or `Z^2 D`)!
      have hdiv_ge : (D * r * s + r * s * t + D * s * Q2 + D * r * Y ^ 2 * t + (s + D * Y ^ 2) * Z ^ 2 * (D * t)) / (D * Δ) ≤
          (archObj v0 (mkStd A) H G) ^ 6 := by
        refine le_trans ?_ hQ_ge
        rw [hdetG_sq, hW_det]
        refine div_le_div_of_nonneg_right ?_ (mul_pos hD_pos hΔ_pos).le
        have hQ2_nn : 0 ≤ Q2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hrs : r * s ≤ r0 * s0 := mul_le_mul hr0_ge hs0_ge hs_pos.le (le_trans hr_pos.le hr0_ge)
        have h1 : D * r * s ≤ D * r0 * s0 := by
          rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hrs hD_pos.le
        have h2 : r * s * t ≤ r0 * s0 * H2 :=
          mul_le_mul hrs hH2_ge ht_pos.le (mul_nonneg (le_trans hr_pos.le hr0_ge) (le_trans hs_pos.le hs0_ge))
        have h3 : D * s * Q2 ≤ D * s0 * Q2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs0_ge hD_pos.le) hQ2_nn
        have h4 : D * r * Y ^ 2 * t ≤ D * r0 * Y ^ 2 * H2 := by
          have hrt : r * t ≤ r0 * H2 := mul_le_mul hr0_ge hH2_ge ht_pos.le (le_trans hr_pos.le hr0_ge)
          have hmul := mul_le_mul_of_nonneg_left hrt (mul_nonneg hD_pos.le (sq_nonneg Y))
          linarith
        have h5 : (s + D * Y ^ 2) * Z ^ 2 * (D * t) ≤ (s0 + D * Y ^ 2) * Z ^ 2 * (D * t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add hs0_ge le_rfl) (sq_nonneg Z)) (mul_pos hD_pos ht_pos).le
        linarith
      refine ⟨D, Δ, R, m, n, t, hD_pos, hΔ_pos, hR_ge1, hm_ge1, hn_ge1, ht_pos,
        by dsimp only [R, m, n]; field_simp [hΔ_pos.ne']; try ring, hRmn_ge, ?_, ?_⟩
      · refine le_trans ?_ hdiv_ge
        have hstep : R + R * (t / D) + m * X ^ 2 + n * Y ^ 2 + m * Z ^ 2 + (D * t / Δ) * Y ^ 2 * Z ^ 2 =
            (D * r * s + r * s * t + D * s * (X ^ 2 * t) + D * r * Y ^ 2 * t + (s + D * Y ^ 2) * Z ^ 2 * (D * t)) / (D * Δ) := by
          dsimp only [R, m, n]; field_simp [hD_pos.ne', hΔ_pos.ne']; ring
        rw [hstep]
        refine div_le_div_of_nonneg_right ?_ (mul_pos hD_pos hΔ_pos).le
        have hle := mul_le_mul_of_nonneg_left hQ2_ge (mul_pos hD_pos hs_pos).le
        linarith
      · intro hx0
        refine le_trans ?_ hdiv_ge
        rw [hQ2_x0 hx0]
        have hstep : R + R * (t / D) + m * Z ^ 2 + n * Y ^ 2 + m * Z ^ 2 * (D / t) + (D * t / Δ) * Y ^ 2 * Z ^ 2 =
            (D * r * s + r * s * t + D * s * (Z ^ 2 * D) + D * r * Y ^ 2 * t + (s + D * Y ^ 2) * Z ^ 2 * (D * t)) / (D * Δ) := by
          dsimp only [R, m, n]; field_simp [hD_pos.ne', hΔ_pos.ne', ht_pos.ne']; ring
        rw [hstep]
    -- Split Case II into Subcase `x ≠ 0` (5.4) and Boundary Subcase `x = 0` (5.5)!
    rw [← hDB_p, ← hDB_D]
    by_cases hx0 : x = 0
    · -- **Subcase 5.5 (`x = 0`)**: `C = α + β > 7`, `cs = ![y, z]`, `w = ![(2/3)*θ, 1 - (1/3)*θ]`!
      let α : ℝ := 4 * (9 / 5 : ℝ) ^ ((2 : ℝ) / 3)
      let β : ℝ := 6 / 5
      have hα_pos : 0 < α := by positivity
      have hβ_pos : 0 < β := by norm_num
      let θ : ℝ := α / (α + β)
      have hθ_pos : 0 < θ := div_pos hα_pos (by positivity)
      have hθ_lt1 : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hC_gt7 : (7 : ℝ) < α + β := caseII_zero_const_gt_seven
      refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hC_gt7.le) (by norm_num)) ?_
      refine DB_ge_half_log_of_pow6_bounds hA_full (by positivity : 0 < α + β)
        ![y, z] (fun t => by fin_cases t; exact hy_ne; exact hz_ne)
        ![(2 / 3 : ℝ) * θ, 1 - (1 / 3 : ℝ) * θ] ?_ ?_
      · intro v0
        have hYpos : 0 < v0 y := infPlace_pos_of_ne_zero v0 hy_ne
        have hZpos : 0 < v0 z := infPlace_pos_of_ne_zero v0 hz_ne
        have hRHS_pos : 0 < (α + β) * ∏ t : Fin 2, (v0 (![y, z] t)) ^ (![(2 / 3 : ℝ) * θ, 1 - (1 / 3 : ℝ) * θ] t) :=
          mul_pos (by positivity) (Finset.prod_pos fun t _ => Real.rpow_pos_of_pos
            (by fin_cases t; exact hYpos; exact hZpos) _)
        have h16 : ((α + β) * ∏ t : Fin 2, (v0 (![y, z] t)) ^ (![(2 / 3 : ℝ) * θ, 1 - (1 / 3 : ℝ) * θ] t)) ^ ((1 : ℝ) / 6) ≤
            qArch v0 (mkStd A) := by
          refine (le_qArch_iff v0 (mkStd A) _).mpr fun H G hH hG => ?_
          have hpow6 : (α + β) * ∏ t : Fin 2, (v0 (![y, z] t)) ^ (![(2 / 3 : ℝ) * θ, 1 - (1 / 3 : ℝ) * θ] t) ≤
              (archObj v0 (mkStd A) H G) ^ 6 := by
            obtain ⟨D, Δ, R, m, n, t, hD, hΔ, hR, hm, hn, ht, hRmn_id, hRmn, _, hQ0⟩ := harch_gram v0 H G hH hG
            have hbound := (caseII_x_eq_zero_bound hD hΔ hR hm (by linarith) ht hYpos hZpos hRmn_id hRmn).trans (hQ0 hx0)
            -- Weighted AM–GM: `α * (Y*Z)^(2/3) + β * Z ≥ (α + β) * ((Y*Z)^(2/3))^θ * Z^(1 - θ)`!
            have ham := Real.geom_mean_le_arith_mean2_weighted hθ_pos.le (by linarith : 0 ≤ 1 - θ)
              (Real.rpow_nonneg (mul_pos hYpos hZpos).le ((2 : ℝ) / 3)) hZpos.le (by ring : θ + (1 - θ) = 1)
            have hmul_am := mul_le_mul_of_nonneg_left ham (show 0 ≤ α + β by positivity)
            have hRHS_am : (α + β) * (θ * (v0 y * v0 z) ^ ((2 : ℝ) / 3) + (1 - θ) * v0 z) =
                α * (v0 y * v0 z) ^ ((2 : ℝ) / 3) + β * v0 z := by
              dsimp only [θ]; field_simp [(show α + β ≠ 0 by positivity)]; ring
            rw [hRHS_am] at hmul_am
            refine le_trans ?_ (hmul_am.trans hbound)
            simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
            refine le_of_eq (congrArg ((α + β) * ·) ?_)
            rw [Real.mul_rpow hYpos.le hZpos.le, Real.mul_rpow (Real.rpow_nonneg hYpos.le _) (Real.rpow_nonneg hZpos.le _),
              ← Real.rpow_mul hYpos.le, ← Real.rpow_mul hZpos.le, mul_assoc, ← Real.rpow_add hZpos]
            congr 2; ring
          have hpow16 := Real.rpow_le_rpow hRHS_pos.le hpow6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
          refine hpow16.trans_eq ?_
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by unfold archObj; positivity)]; norm_num
        have h6 := pow_le_pow_left₀ (Real.rpow_nonneg hRHS_pos.le _) h16 6
        refine le_trans ?_ h6
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hRHS_pos.le]; norm_num
      · intro w0
        have hq_pos : 0 < (qFin w0 (mkStd A)) ^ 6 := pow_pos (qFin_pos (by omega : 1 ≤ 3) hA_full w0) 6
        have h1_le := hqFin_ge_1 w0
        have hy_le : (w0 y) ^ ((2 / 3 : ℝ) * θ) ≤ ((qFin w0 (mkStd A)) ^ 6) ^ ((1 / 3 : ℝ) * θ) := by
          have h := Real.rpow_le_rpow (sq_nonneg _) (hqFin_ge_y w0) (show (0 : ℝ) ≤ (1 / 3 : ℝ) * θ by positivity)
          rwa [sq_rpow_eq (a := w0 y) (w0.val.nonneg _),
            show (2 : ℝ) * ((1 / 3 : ℝ) * θ) = (2 / 3 : ℝ) * θ by ring] at h
        have hz_le : (w0 z) ^ (1 - (1 / 3 : ℝ) * θ) ≤ ((qFin w0 (mkStd A)) ^ 6) ^ ((1 - (1 / 3 : ℝ) * θ) / 2) := by
          have h := Real.rpow_le_rpow (sq_nonneg _) (hqFin_ge_z w0) (show (0 : ℝ) ≤ (1 - (1 / 3 : ℝ) * θ) / 2 by linarith)
          rwa [sq_rpow_eq (a := w0 z) (w0.val.nonneg _),
            show (2 : ℝ) * ((1 - (1 / 3 : ℝ) * θ) / 2) = 1 - (1 / 3 : ℝ) * θ by ring] at h
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc (w0 y) ^ ((2 / 3 : ℝ) * θ) * (w0 z) ^ (1 - (1 / 3 : ℝ) * θ)
            ≤ ((qFin w0 (mkStd A)) ^ 6) ^ ((1 / 3 : ℝ) * θ) * ((qFin w0 (mkStd A)) ^ 6) ^ ((1 - (1 / 3 : ℝ) * θ) / 2) :=
              mul_le_mul hy_le hz_le (Real.rpow_nonneg (w0.val.nonneg _) _) (Real.rpow_nonneg hq_pos.le _)
          _ = ((qFin w0 (mkStd A)) ^ 6) ^ ((1 / 3 : ℝ) * θ + (1 - (1 / 3 : ℝ) * θ) / 2) := (Real.rpow_add hq_pos _ _).symm
          _ ≤ ((qFin w0 (mkStd A)) ^ 6) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1_le (by linarith)
          _ = (qFin w0 (mkStd A)) ^ 6 := Real.rpow_one _
    · -- **Subcase 5.4 (`x ≠ 0`)**: `C = 4 * 2^(5/6) > 7`, `cs = ![y, x, z]`, `w = ![2/3, 1/6, 1/2]`!
      let C : ℝ := 4 * (2 : ℝ) ^ ((5 : ℝ) / 6)
      have hC_gt7 : (7 : ℝ) < C := four_mul_two_rpow_five_sixths_gt_seven
      refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hC_gt7.le) (by norm_num)) ?_
      refine DB_ge_half_log_of_pow6_bounds hA_full (by positivity : 0 < C)
        ![y, x, z] (fun t => by fin_cases t; exact hy_ne; exact hx0; exact hz_ne)
        ![(2 / 3 : ℝ), (1 / 6 : ℝ), (1 / 2 : ℝ)] ?_ ?_
      · intro v0
        have hXpos : 0 < v0 x := infPlace_pos_of_ne_zero v0 hx0
        have hYpos : 0 < v0 y := infPlace_pos_of_ne_zero v0 hy_ne
        have hZpos : 0 < v0 z := infPlace_pos_of_ne_zero v0 hz_ne
        have hRHS_pos : 0 < C * ∏ t : Fin 3, (v0 (![y, x, z] t)) ^ (![(2 / 3 : ℝ), 1 / 6, 1 / 2] t) :=
          mul_pos (by positivity) (Finset.prod_pos fun t _ => Real.rpow_pos_of_pos
            (by fin_cases t; exact hYpos; exact hXpos; exact hZpos) _)
        have h16 : (C * ∏ t : Fin 3, (v0 (![y, x, z] t)) ^ (![(2 / 3 : ℝ), 1 / 6, 1 / 2] t)) ^ ((1 : ℝ) / 6) ≤
            qArch v0 (mkStd A) := by
          refine (le_qArch_iff v0 (mkStd A) _).mpr fun H G hH hG => ?_
          have hpow6 : C * ∏ t : Fin 3, (v0 (![y, x, z] t)) ^ (![(2 / 3 : ℝ), 1 / 6, 1 / 2] t) ≤
              (archObj v0 (mkStd A) H G) ^ 6 := by
            obtain ⟨D, Δ, R, m, n, t, hD, hΔ, hR, hm, hn, ht, hRmn_id, hRmn, hQx, _⟩ := harch_gram v0 H G hH hG
            have hbound := (caseII_x_ne_zero_bound hD hΔ (by linarith) (by linarith) (by linarith) ht hXpos hYpos hZpos hRmn_id hRmn).trans hQx
            simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            linarith [show C * ((v0 y) ^ ((2 : ℝ) / 3) * (v0 x) ^ ((1 : ℝ) / 6) * (v0 z) ^ ((1 : ℝ) / 2)) =
              4 * (2 : ℝ) ^ ((5 : ℝ) / 6) * (v0 y) ^ ((2 : ℝ) / 3) * (v0 x) ^ ((1 : ℝ) / 6) * (v0 z) ^ ((1 : ℝ) / 2) by dsimp only [C]; ring]
          have hpow16 := Real.rpow_le_rpow hRHS_pos.le hpow6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
          refine hpow16.trans_eq ?_
          rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by unfold archObj; positivity)]; norm_num
        have h6 := pow_le_pow_left₀ (Real.rpow_nonneg hRHS_pos.le _) h16 6
        refine le_trans ?_ h6
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hRHS_pos.le]; norm_num
      · intro w0
        have hq_pos : 0 < (qFin w0 (mkStd A)) ^ 6 := pow_pos (qFin_pos (by omega : 1 ≤ 3) hA_full w0) 6
        have h1_le := hqFin_ge_1 w0
        have hy_le : (w0 y) ^ ((2 : ℝ) / 3) ≤ ((qFin w0 (mkStd A)) ^ 6) ^ ((1 : ℝ) / 3) := by
          have h := Real.rpow_le_rpow (sq_nonneg _) (hqFin_ge_y w0) (by norm_num : (0 : ℝ) ≤ 1 / 3)
          rwa [sq_rpow_eq (a := w0 y) (w0.val.nonneg _), show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num] at h
        have hx_le : (w0 x) ^ ((1 : ℝ) / 6) ≤ ((qFin w0 (mkStd A)) ^ 6) ^ ((1 : ℝ) / 12) := by
          have h := Real.rpow_le_rpow (sq_nonneg _) (hqFin_ge_x w0) (by norm_num : (0 : ℝ) ≤ 1 / 12)
          rwa [sq_rpow_eq (a := w0 x) (w0.val.nonneg _), show (2 : ℝ) * (1 / 12) = 1 / 6 by norm_num] at h
        have hz_le : (w0 z) ^ ((1 : ℝ) / 2) ≤ ((qFin w0 (mkStd A)) ^ 6) ^ ((1 : ℝ) / 4) := by
          have h := Real.rpow_le_rpow (sq_nonneg _) (hqFin_ge_z w0) (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rwa [sq_rpow_eq (a := w0 z) (w0.val.nonneg _), show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at h
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        calc (w0 y) ^ ((2 : ℝ) / 3) * (w0 x) ^ ((1 : ℝ) / 6) * (w0 z) ^ ((1 : ℝ) / 2)
            ≤ ((qFin w0 (mkStd A)) ^ 6) ^ ((1 : ℝ) / 3) * ((qFin w0 (mkStd A)) ^ 6) ^ ((1 : ℝ) / 12) *
                ((qFin w0 (mkStd A)) ^ 6) ^ ((1 : ℝ) / 4) := by
              have h12 := mul_le_mul hy_le hx_le (Real.rpow_nonneg (w0.val.nonneg _) _) (Real.rpow_nonneg hq_pos.le _)
              exact mul_le_mul h12 hz_le (Real.rpow_nonneg (w0.val.nonneg _) _) (mul_nonneg (Real.rpow_nonneg hq_pos.le _) (Real.rpow_nonneg hq_pos.le _))
          _ = ((qFin w0 (mkStd A)) ^ 6) ^ ((2 : ℝ) / 3) := by
              rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; norm_num
          _ ≤ ((qFin w0 (mkStd A)) ^ 6) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1_le (by norm_num)
          _ = (qFin w0 (mkStd A)) ^ 6 := Real.rpow_one _

end Pattern2111

/-! ### Section 4: Rank Pattern `(1, 1, 1, 1, 1)` (`e^{2DB(M)} ≥ 3√6 > 27/4`) -/

section Pattern11111

variable {K : Type} [Field K] [NumberField K]

/-- Ultrametric `3 × 3` determinant row-norm bound: if `v` is a non-archimedean absolute value on `L`
and `∀ p q, v (A p q) ≤ a p` with `0 ≤ a p`, then `v A.det ≤ ∏ p : Fin 3, a p`. -/
private lemma absVal_det3_le_prod_row {L : Type*} [Field L] {v : AbsoluteValue L ℝ}
    (hultra : ∀ x y : L, v (x + y) ≤ max (v x) (v y))
    (A : Matrix (Fin 3) (Fin 3) L) (a : Fin 3 → ℝ) (ha : ∀ p, 0 ≤ a p)
    (hA : ∀ p q : Fin 3, v (A p q) ≤ a p) :
    v A.det ≤ ∏ p : Fin 3, a p := by
  have hsum_le : ∀ {α : Type} (s : Finset α) (f : α → L) (B : ℝ),
      0 ≤ B → (∀ x ∈ s, v (f x) ≤ B) → v (∑ x ∈ s, f x) ≤ B := by
    intro α s f B hB
    classical
    induction s using Finset.induction with
    | empty => intro _; simp [hB]
    | insert x s hx ih =>
      intro hf
      rw [Finset.sum_insert hx]
      exact (hultra _ _).trans (max_le (hf x (Finset.mem_insert_self _ _))
        (ih fun y hy => hf y (Finset.mem_insert_of_mem hy)))
  rw [Matrix.det_apply]
  refine hsum_le (Finset.univ : Finset (Equiv.Perm (Fin 3))) _ (∏ p : Fin 3, a p) (Finset.prod_nonneg fun p _ => ha p) fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul]
  have hsign : v ((Equiv.Perm.sign σ : ℤ) : L) ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  calc v ((Equiv.Perm.sign σ : ℤ) : L) * v (∏ q : Fin 3, A (σ q) q)
      ≤ 1 * v (∏ q : Fin 3, A (σ q) q) := mul_le_mul_of_nonneg_right hsign (v.nonneg _)
    _ = ∏ q : Fin 3, v (A (σ q) q) := by rw [one_mul, map_prod]
    _ ≤ ∏ q : Fin 3, a (σ q) := Finset.prod_le_prod₀ (fun q _ => v.nonneg _) (fun q _ => hA (σ q) q)
    _ = ∏ p : Fin 3, a p := Fintype.prod_equiv σ _ _ fun _ => rfl

/-- Helper: for any family of order-embeddings `I : Fin k → (Fin 3 ↪o Fin 5)` and weights `μ : Fin k → ℝ`
with marginals `p i := ∑ s ∈ univ.filter (fun s => ∃ a, I s a = i), μ s`, the product of per-basis
3-products `(∏ a : Fin 3, x (I s a)) ^ (μ s)` equals `∏ i : Fin 5, (x i) ^ (p i)`. -/
private lemma prod_rpow_basis_eq_prod_marginal {k : ℕ}
    (I : Fin k → (Fin 3 ↪o Fin 5)) (μ : Fin k → ℝ) (x : Fin 5 → ℝ) (hx : ∀ i, 0 < x i) :
    ∏ s : Fin k, (∏ a : Fin 3, x (I s a)) ^ (μ s) =
      ∏ i : Fin 5, (x i) ^ (∑ s ∈ Finset.univ.filter (fun s : Fin k => ∃ a : Fin 3, I s a = i), μ s) := by
  classical
  have h1 : ∀ s : Fin k, (∏ a : Fin 3, x (I s a)) ^ (μ s) =
      ∏ i : Fin 5, (x i) ^ (if ∃ a : Fin 3, I s a = i then μ s else 0) := fun s => by
    have hpr : ∀ S : Finset (Fin 3), (∏ a ∈ S, x (I s a)) ^ (μ s) = ∏ a ∈ S, (x (I s a)) ^ (μ s) := fun S => by
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a S ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, Real.mul_rpow (hx _).le (Finset.prod_nonneg fun _ _ => (hx _).le), ih]
    rw [hpr Finset.univ]
    have hsub : Finset.univ.image (fun a : Fin 3 => I s a) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub (fun i _ hi => by
      have hnot : ¬ ∃ a : Fin 3, I s a = i := fun ⟨a, ha⟩ =>
        hi (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
      rw [if_neg hnot, Real.rpow_zero])]
    rw [Finset.prod_image (fun a _ b _ hab => (I s).injective hab)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [if_pos ⟨a, rfl⟩]
  simp_rw [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_sum_of_pos (hx i), Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Marginals of any probability distribution `μ` on 3-subsets of `Fin 5` sum to `3`. -/
private lemma sum_marginals_eq_three {k : ℕ}
    (I : Fin k → (Fin 3 ↪o Fin 5)) (μ : Fin k → ℝ) (hμ_sum : ∑ s : Fin k, μ s = 1) :
    ∑ i : Fin 5, (∑ s ∈ Finset.univ.filter (fun s : Fin k => ∃ a : Fin 3, I s a = i), μ s) = 3 := by
  classical
  have hrew : ∀ i : Fin 5,
      (∑ s ∈ Finset.univ.filter (fun s : Fin k => ∃ a : Fin 3, I s a = i), μ s) =
        ∑ s : Fin k, if ∃ a : Fin 3, I s a = i then μ s else 0 := fun i => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hinner : ∀ s : Fin k, (∑ i : Fin 5, if ∃ a : Fin 3, I s a = i then μ s else 0) = 3 * μ s := fun s => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun i : Fin 5 => ∃ a : Fin 3, I s a = i).card = 3 := by
      have heq : (Finset.univ.filter fun i : Fin 5 => ∃ a : Fin 3, I s a = i) =
          Finset.univ.image (fun a : Fin 3 => I s a) := by ext i; simp
      rw [heq, Finset.card_image_of_injective _ (I s).injective, Finset.card_univ, Fintype.card_fin]
    rw [hcard]; push_cast; rfl
  simp_rw [hinner, ← Finset.mul_sum, hμ_sum, mul_one]

set_option maxHeartbeats 2400000 in
/-- **Rank-1 Entropy–Cauchy–Binet Lower-Bound Engine** for `5` rank-1 slices in `Mat_3(K)`:
given `M i = u i * (v i)ᵀ` full, injective basis supports `IU : Fin kU → (Fin 3 ↪o Fin 5)` and
`JV : Fin kV → (Fin 3 ↪o Fin 5)` with strictly positive probability distributions `μ, ν` having
identical strictly positive inclusion marginals `p : Fin 5 → ℝ`, we have
`(1 / 2) * log ((∏ s, μ s ^ (-μ s)) * (∏ t, ν t ^ (-ν t)) * (∏ i, p i ^ p i)) ≤ DB M`. -/
theorem rank1_entropy_DB_ge
    {u v : Fin 5 → Fin 3 → K} {M : Fin 5 → Matrix (Fin 3) (Fin 3) K}
    (hM : ∀ i p q, M i p q = u i p * v i q) (hfull : IsFull M)
    {kU kV : ℕ}
    (IU : Fin kU → (Fin 3 ↪o Fin 5)) (JV : Fin kV → (Fin 3 ↪o Fin 5))
    (hIU_inj : Function.Injective IU) (hJV_inj : Function.Injective JV)
    (μ : Fin kU → ℝ) (ν : Fin kV → ℝ)
    (hμ_pos : ∀ s, 0 < μ s) (hμ_sum : ∑ s : Fin kU, μ s = 1)
    (hν_pos : ∀ t, 0 < ν t) (hν_sum : ∑ t : Fin kV, ν t = 1)
    (hdetU : ∀ s, (Matrix.of fun a b : Fin 3 => u (IU s a) b).det ≠ 0)
    (hdetV : ∀ t, (Matrix.of fun a b : Fin 3 => v (JV t a) b).det ≠ 0)
    (hp_pos : ∀ i : Fin 5, 0 < ∑ s ∈ Finset.univ.filter (fun s : Fin kU => ∃ a : Fin 3, IU s a = i), μ s)
    (hp_eq : ∀ i : Fin 5,
      (∑ s ∈ Finset.univ.filter (fun s : Fin kU => ∃ a : Fin 3, IU s a = i), μ s) =
      (∑ t ∈ Finset.univ.filter (fun t : Fin kV => ∃ a : Fin 3, JV t a = i), ν t)) :
    (1 / 2 : ℝ) * Real.log
      ((∏ s : Fin kU, (μ s) ^ (-μ s)) * (∏ t : Fin kV, (ν t) ^ (-ν t)) *
        (∏ i : Fin 5, (∑ s ∈ Finset.univ.filter (fun s : Fin kU => ∃ a : Fin 3, IU s a = i), μ s) ^
          (∑ s ∈ Finset.univ.filter (fun s : Fin kU => ∃ a : Fin 3, IU s a = i), μ s))) ≤ DB M := by
  classical
  let p : Fin 5 → ℝ := fun i => ∑ s ∈ Finset.univ.filter (fun s : Fin kU => ∃ a : Fin 3, IU s a = i), μ s
  have hp_sum : ∑ i : Fin 5, p i = 3 := sum_marginals_eq_three IU μ hμ_sum
  let detU : Fin kU → K := fun s => (Matrix.of fun a b : Fin 3 => u (IU s a) b).det
  let detV : Fin kV → K := fun t => (Matrix.of fun a b : Fin 3 => v (JV t a) b).det
  let C : ℝ := (∏ s : Fin kU, (μ s) ^ (-μ s)) * (∏ t : Fin kV, (ν t) ^ (-ν t)) * (∏ i : Fin 5, (p i) ^ (p i))
  have hC_pos : 0 < C := mul_pos (mul_pos
    (Finset.prod_pos fun s _ => Real.rpow_pos_of_pos (hμ_pos s) _)
    (Finset.prod_pos fun t _ => Real.rpow_pos_of_pos (hν_pos t) _))
    (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hp_pos i) _)
  -- Pack `detU` and `detV` into a single `Fin (kU + kV)` tuple for `DB_ge_half_log_of_pow6_bounds`!
  let cs : Fin (kU + kV) → K := fun idx => Sum.elim detU detV (finSumFinEquiv.symm idx)
  let ws : Fin (kU + kV) → ℝ := fun idx => Sum.elim (fun s => 2 * μ s) (fun t => 2 * ν t) (finSumFinEquiv.symm idx)
  have hcs_ne : ∀ idx : Fin (kU + kV), cs idx ≠ 0 := fun idx => by
    dsimp only [cs]; cases finSumFinEquiv.symm idx with
    | inl s => exact hdetU s
    | inr t => exact hdetV t
  have hprod_split : ∀ (f : K → ℝ),
      ∏ idx : Fin (kU + kV), (f (cs idx)) ^ (ws idx) =
        (∏ s : Fin kU, (f (detU s)) ^ (2 * μ s)) * (∏ t : Fin kV, (f (detV t)) ^ (2 * ν t)) := fun f => by
    rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
    congr 1 <;> refine Finset.prod_congr rfl fun _ _ => by simp [cs, ws]
  -- Every `u i ≠ 0` and `v i ≠ 0` because `p i > 0` guarantees `i` lies in some nonsingular basis!
  have hu_ne : ∀ i : Fin 5, u i ≠ 0 := fun i hi => by
    have hex : (Finset.univ.filter fun s : Fin kU => ∃ a : Fin 3, IU s a = i).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 := hp_pos i; rw [hempty, Finset.sum_empty] at h0; exact lt_irrefl 0 h0
    obtain ⟨s, hs⟩ := hex
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hs).2
    apply hdetU s
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
    simp [ha, hi]
  have hv_ne : ∀ i : Fin 5, v i ≠ 0 := fun i hi => by
    have hex : (Finset.univ.filter fun t : Fin kV => ∃ a : Fin 3, JV t a = i).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 := hp_pos i; rw [hp_eq i, hempty, Finset.sum_empty] at h0; exact lt_irrefl 0 h0
    obtain ⟨t, ht⟩ := hex
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp ht).2
    apply hdetV t
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b => ?_
    simp [ha, hi]
  refine DB_ge_half_log_of_pow6_bounds hfull hC_pos cs hcs_ne ws ?_ ?_
  · -- **Infinite place `v0`**
    intro v0
    rw [hprod_split v0]
    have hRHS_pos : 0 < C * ((∏ s : Fin kU, (v0 (detU s)) ^ (2 * μ s)) * (∏ t : Fin kV, (v0 (detV t)) ^ (2 * ν t))) :=
      mul_pos hC_pos (mul_pos
        (Finset.prod_pos fun s _ => Real.rpow_pos_of_pos (infPlace_pos_of_ne_zero v0 (hdetU s)) _)
        (Finset.prod_pos fun t _ => Real.rpow_pos_of_pos (infPlace_pos_of_ne_zero v0 (hdetV t)) _))
    have h16 : (C * ((∏ s : Fin kU, (v0 (detU s)) ^ (2 * μ s)) * (∏ t : Fin kV, (v0 (detV t)) ^ (2 * ν t)))) ^ ((1 : ℝ) / 6) ≤
        qArch v0 M := by
      refine (le_qArch_iff v0 M _).mpr fun H G hH hG => ?_
      have hpow6 : C * ((∏ s : Fin kU, (v0 (detU s)) ^ (2 * μ s)) * (∏ t : Fin kV, (v0 (detV t)) ^ (2 * ν t))) ≤
          (archObj v0 M H G) ^ 6 := by
        let B : Fin 5 → Matrix (Fin 3) (Fin 3) ℂ := fun i => H * (M i).map v0.embedding * G
        let uC : Fin 5 → Fin 3 → ℂ := fun i => H *ᵥ (fun q => v0.embedding (u i q))
        let vC : Fin 5 → Fin 3 → ℂ := fun i => Gᵀ *ᵥ (fun q => v0.embedding (v i q))
        have hB_fac : ∀ i r c, B i r c = uC i r * vC i c := fun i r c => by
          dsimp only [B, uC, vC]
          simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hM, map_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
        let a2 : Fin 5 → ℝ := fun i => ∑ r : Fin 3, ‖uC i r‖ ^ 2
        let b2 : Fin 5 → ℝ := fun i => ∑ c : Fin 3, ‖vC i c‖ ^ 2
        have ha2_pos : ∀ i : Fin 5, 0 < a2 i := fun i => by
          have hne_uC : uC i ≠ 0 := by
            intro h0
            have h1 : (fun q => v0.embedding (u i q)) = 0 := by
              calc (fun q => v0.embedding (u i q)) = (1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ _ := (Matrix.one_mulVec _).symm
                _ = (H⁻¹ * H) *ᵥ _ := by rw [Matrix.nonsing_inv_mul H hH]
                _ = H⁻¹ *ᵥ (uC i) := by rw [Matrix.mulVec_mulVec]
                _ = 0 := by rw [h0, Matrix.mulVec_zero]
            exact hu_ne i (funext fun q => (map_eq_zero_iff v0.embedding v0.embedding.injective).mp (congrFun h1 q))
          have hex : ∃ r : Fin 3, uC i r ≠ 0 := Function.ne_iff.mp hne_uC
          obtain ⟨r, hr⟩ := hex
          dsimp only [a2]
          exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hr))
            (Finset.single_le_sum (fun x _ => sq_nonneg ‖uC i x‖) (Finset.mem_univ r))
        have hb2_pos : ∀ i : Fin 5, 0 < b2 i := fun i => by
          have hGT : IsUnit Gᵀ.det := by rwa [Matrix.det_transpose]
          have hne_vC : vC i ≠ 0 := by
            intro h0
            have h1 : (fun q => v0.embedding (v i q)) = 0 := by
              calc (fun q => v0.embedding (v i q)) = (1 : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ _ := (Matrix.one_mulVec _).symm
                _ = (Gᵀ⁻¹ * Gᵀ) *ᵥ _ := by rw [Matrix.nonsing_inv_mul Gᵀ hGT]
                _ = Gᵀ⁻¹ *ᵥ (vC i) := by rw [Matrix.mulVec_mulVec]
                _ = 0 := by rw [h0, Matrix.mulVec_zero]
            exact hv_ne i (funext fun q => (map_eq_zero_iff v0.embedding v0.embedding.injective).mp (congrFun h1 q))
          obtain ⟨c, hc⟩ := Function.ne_iff.mp hne_vC
          dsimp only [b2]
          exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hc))
            (Finset.single_le_sum (fun x _ => sq_nonneg ‖vC i x‖) (Finset.mem_univ c))
        have hfrob_eq : ∀ i : Fin 5, frobNormSq (B i) = a2 i * b2 i := fun i => by
          unfold frobNormSq; dsimp only [a2, b2]
          simp_rw [hB_fac, norm_mul, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
        -- Gram bound on `U_mat` (`5 × 3` matrix with rows `√(p i / a2 i) • uC i`):
        let U_mat : Matrix (Fin 5) (Fin 3) ℂ := Matrix.of fun i r => ((Real.sqrt (p i / a2 i) : ℝ) : ℂ) * uC i r
        have hgramU_le1 : gramDet U_mat ≤ 1 := by
          have hpsd : (U_matᴴ * U_mat).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self U_mat
          have htr : ((U_matᴴ * U_mat).trace).re = 3 := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
            rw [Finset.sum_comm]
            have hrow : ∀ i : Fin 5, (∑ r : Fin 3, (star (U_mat i r) * U_mat i r).re) = p i := fun i => by
              have h1 : ∀ r : Fin 3, (star (U_mat i r) * U_mat i r).re = (p i / a2 i) * ‖uC i r‖ ^ 2 := fun r => by
                rw [Complex.star_def, re_conj_mul_self]
                dsimp only [U_mat]; rw [Matrix.of_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
                  sq_abs, Real.sq_sqrt (div_nonneg (hp_pos i).le (ha2_pos i).le)]
              simp_rw [h1, ← Finset.mul_sum]
              exact div_mul_cancel₀ (p i) (ha2_pos i).ne'
            simp_rw [hrow]; exact hp_sum
          have h1 := det_re_le_trace_div_three_cubed hpsd
          unfold gramDet; rw [htr] at h1; norm_num at h1; exact h1
        have hdet_U_sub : ∀ s : Fin kU, ‖(U_mat.submatrix (IU s) id).det‖ ^ 2 =
            (∏ a : Fin 3, p (IU s a) / a2 (IU s a)) * ‖H.det‖ ^ 2 * (v0 (detU s)) ^ 2 := fun s => by
          let D_s : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun a => ((Real.sqrt (p (IU s a) / a2 (IU s a)) : ℝ) : ℂ)
          let UK_s : Matrix (Fin 3) (Fin 3) K := Matrix.of fun a b => u (IU s a) b
          have hfac : U_mat.submatrix (IU s) id = D_s * UK_s.map v0.embedding * Hᵀ := by
            ext a r
            rw [Matrix.mul_assoc, Matrix.diagonal_mul]
            simp only [Matrix.submatrix_apply, id_eq, U_mat, Matrix.of_apply, D_s,
              Matrix.mul_apply, Matrix.map_apply, UK_s, Matrix.transpose_apply, uC, Matrix.mulVec, dotProduct]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose,
            norm_mul, norm_mul, mul_pow, mul_pow, norm_prod, ← Finset.prod_pow]
          have hdiag : ∏ a : Fin 3, ‖((Real.sqrt (p (IU s a) / a2 (IU s a)) : ℝ) : ℂ)‖ ^ 2 =
              ∏ a : Fin 3, p (IU s a) / a2 (IU s a) :=
            Finset.prod_congr rfl fun a _ => by
              rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_nonneg (hp_pos _).le (ha2_pos _).le)]
          have hUK : ‖(UK_s.map v0.embedding).det‖ = v0 (detU s) := by
            change ‖(v0.embedding.mapMatrix UK_s).det‖ = _
            rw [← RingHom.map_det v0.embedding UK_s]; exact InfinitePlace.norm_embedding_eq v0 (detU s)
          rw [hdiag, hUK]; ring
        have hU_amgm : (∏ s : Fin kU, (μ s) ^ (-μ s)) * (∏ i : Fin 5, (p i / a2 i) ^ (p i)) *
            ‖H.det‖ ^ 2 * (∏ s : Fin kU, (v0 (detU s)) ^ (2 * μ s)) ≤ 1 := by
          have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ μ
            (fun s => ‖(U_mat.submatrix (IU s) id).det‖ ^ 2 / μ s)
            (fun s _ => (hμ_pos s).le) hμ_sum (fun s _ => div_nonneg (sq_nonneg _) (hμ_pos s).le)
          have hrhs : ∑ s : Fin kU, μ s * (‖(U_mat.submatrix (IU s) id).det‖ ^ 2 / μ s) ≤ 1 := by
            calc ∑ s : Fin kU, μ s * (‖(U_mat.submatrix (IU s) id).det‖ ^ 2 / μ s)
                = ∑ s : Fin kU, ‖(U_mat.submatrix (IU s) id).det‖ ^ 2 :=
                  Finset.sum_congr rfl fun s _ => mul_div_cancel₀ _ (hμ_pos s).ne'
              _ = ∑ I ∈ Finset.univ.image IU, ‖(U_mat.submatrix I id).det‖ ^ 2 :=
                  (Finset.sum_image (f := fun I : Fin 3 ↪o Fin 5 => ‖(U_mat.submatrix I id).det‖ ^ 2)
                    (fun _ _ _ _ h => hIU_inj h)).symm
              _ ≤ ∑ I : Fin 3 ↪o Fin 5, ‖(U_mat.submatrix I id).det‖ ^ 2 :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
              _ = gramDet U_mat := (gramDet_eq_sum_orderEmb_norm_sq U_mat).symm
              _ ≤ 1 := hgramU_le1
          refine le_trans (le_of_eq ?_) (ham.trans hrhs)
          have hHpos : 0 < ‖H.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hH.ne_zero)
          have hstep : ∀ s : Fin kU,
              (‖(U_mat.submatrix (IU s) id).det‖ ^ 2 / μ s) ^ (μ s) =
                (μ s) ^ (-μ s) * (∏ a : Fin 3, p (IU s a) / a2 (IU s a)) ^ (μ s) *
                (‖H.det‖ ^ 2) ^ (μ s) * (v0 (detU s)) ^ (2 * μ s) := fun s => by
            rw [hdet_U_sub s, div_eq_mul_inv,
              Real.mul_rpow (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (hp_pos _).le (ha2_pos _).le)
                (sq_nonneg _)) (sq_nonneg _)) (inv_nonneg.mpr (hμ_pos s).le),
              Real.mul_rpow (mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (hp_pos _).le (ha2_pos _).le) (sq_nonneg _)) (sq_nonneg _),
              Real.mul_rpow (Finset.prod_nonneg fun _ _ => div_nonneg (hp_pos _).le (ha2_pos _).le) (sq_nonneg _),
              Real.inv_rpow (hμ_pos s).le, ← Real.rpow_neg (hμ_pos s).le,
              ← Real.rpow_natCast (v0 (detU s)) 2, ← Real.rpow_mul ((by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _))]
            push_cast; ring
          simp_rw [hstep, Finset.prod_mul_distrib]
          rw [← Real.rpow_sum_of_pos hHpos, hμ_sum, Real.rpow_one,
            prod_rpow_basis_eq_prod_marginal IU μ (fun i => p i / a2 i) (fun i => div_pos (hp_pos i) (ha2_pos i))]
        -- Symmetrically, Gram bound on `V_mat` (`5 × 3` matrix with rows `√(p i / b2 i) • vC i`):
        let V_mat : Matrix (Fin 5) (Fin 3) ℂ := Matrix.of fun i c => ((Real.sqrt (p i / b2 i) : ℝ) : ℂ) * vC i c
        have hgramV_le1 : gramDet V_mat ≤ 1 := by
          have hpsd : (V_matᴴ * V_mat).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self V_mat
          have htr : ((V_matᴴ * V_mat).trace).re = 3 := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
            rw [Finset.sum_comm]
            have hrow : ∀ i : Fin 5, (∑ c : Fin 3, (star (V_mat i c) * V_mat i c).re) = p i := fun i => by
              have h1 : ∀ c : Fin 3, (star (V_mat i c) * V_mat i c).re = (p i / b2 i) * ‖vC i c‖ ^ 2 := fun c => by
                rw [Complex.star_def, re_conj_mul_self]
                dsimp only [V_mat]; rw [Matrix.of_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
                  sq_abs, Real.sq_sqrt (div_nonneg (hp_pos i).le (hb2_pos i).le)]
              simp_rw [h1, ← Finset.mul_sum]
              exact div_mul_cancel₀ (p i) (hb2_pos i).ne'
            simp_rw [hrow]; exact hp_sum
          have h1 := det_re_le_trace_div_three_cubed hpsd
          unfold gramDet; rw [htr] at h1; norm_num at h1; exact h1
        have hdet_V_sub : ∀ t : Fin kV, ‖(V_mat.submatrix (JV t) id).det‖ ^ 2 =
            (∏ a : Fin 3, p (JV t a) / b2 (JV t a)) * ‖G.det‖ ^ 2 * (v0 (detV t)) ^ 2 := fun t => by
          let D_t : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun a => ((Real.sqrt (p (JV t a) / b2 (JV t a)) : ℝ) : ℂ)
          let VK_t : Matrix (Fin 3) (Fin 3) K := Matrix.of fun a b => v (JV t a) b
          have hfac : V_mat.submatrix (JV t) id = D_t * VK_t.map v0.embedding * G := by
            ext a c
            rw [Matrix.mul_assoc, Matrix.diagonal_mul]
            simp only [Matrix.submatrix_apply, id_eq, V_mat, Matrix.of_apply, D_t,
              Matrix.mul_apply, Matrix.map_apply, VK_t, vC, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
            norm_mul, norm_mul, mul_pow, mul_pow, norm_prod, ← Finset.prod_pow]
          have hdiag : ∏ a : Fin 3, ‖((Real.sqrt (p (JV t a) / b2 (JV t a)) : ℝ) : ℂ)‖ ^ 2 =
              ∏ a : Fin 3, p (JV t a) / b2 (JV t a) :=
            Finset.prod_congr rfl fun a _ => by
              rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (div_nonneg (hp_pos _).le (hb2_pos _).le)]
          have hVK : ‖(VK_t.map v0.embedding).det‖ = v0 (detV t) := by
            change ‖(v0.embedding.mapMatrix VK_t).det‖ = _
            rw [← RingHom.map_det v0.embedding VK_t]; exact InfinitePlace.norm_embedding_eq v0 (detV t)
          rw [hdiag, hVK]; ring
        have hV_amgm : (∏ t : Fin kV, (ν t) ^ (-ν t)) * (∏ i : Fin 5, (p i / b2 i) ^ (p i)) *
            ‖G.det‖ ^ 2 * (∏ t : Fin kV, (v0 (detV t)) ^ (2 * ν t)) ≤ 1 := by
          have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ ν
            (fun t => ‖(V_mat.submatrix (JV t) id).det‖ ^ 2 / ν t)
            (fun t _ => (hν_pos t).le) hν_sum (fun t _ => div_nonneg (sq_nonneg _) (hν_pos t).le)
          have hrhs : ∑ t : Fin kV, ν t * (‖(V_mat.submatrix (JV t) id).det‖ ^ 2 / ν t) ≤ 1 := by
            calc ∑ t : Fin kV, ν t * (‖(V_mat.submatrix (JV t) id).det‖ ^ 2 / ν t)
                = ∑ t : Fin kV, ‖(V_mat.submatrix (JV t) id).det‖ ^ 2 :=
                  Finset.sum_congr rfl fun t _ => mul_div_cancel₀ _ (hν_pos t).ne'
              _ = ∑ J ∈ Finset.univ.image JV, ‖(V_mat.submatrix J id).det‖ ^ 2 :=
                  (Finset.sum_image (f := fun J : Fin 3 ↪o Fin 5 => ‖(V_mat.submatrix J id).det‖ ^ 2)
                    (fun _ _ _ _ h => hJV_inj h)).symm
              _ ≤ ∑ J : Fin 3 ↪o Fin 5, ‖(V_mat.submatrix J id).det‖ ^ 2 :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
              _ = gramDet V_mat := (gramDet_eq_sum_orderEmb_norm_sq V_mat).symm
              _ ≤ 1 := hgramV_le1
          refine le_trans (le_of_eq ?_) (ham.trans hrhs)
          have hGpos : 0 < ‖G.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG.ne_zero)
          have hstep : ∀ t : Fin kV,
              (‖(V_mat.submatrix (JV t) id).det‖ ^ 2 / ν t) ^ (ν t) =
                (ν t) ^ (-ν t) * (∏ a : Fin 3, p (JV t a) / b2 (JV t a)) ^ (ν t) *
                (‖G.det‖ ^ 2) ^ (ν t) * (v0 (detV t)) ^ (2 * ν t) := fun t => by
            rw [hdet_V_sub t, div_eq_mul_inv,
              Real.mul_rpow (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (hp_pos _).le (hb2_pos _).le)
                (sq_nonneg _)) (sq_nonneg _)) (inv_nonneg.mpr (hν_pos t).le),
              Real.mul_rpow (mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (hp_pos _).le (hb2_pos _).le) (sq_nonneg _)) (sq_nonneg _),
              Real.mul_rpow (Finset.prod_nonneg fun _ _ => div_nonneg (hp_pos _).le (hb2_pos _).le) (sq_nonneg _),
              Real.inv_rpow (hν_pos t).le, ← Real.rpow_neg (hν_pos t).le,
              ← Real.rpow_natCast (v0 (detV t)) 2, ← Real.rpow_mul ((by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _))]
            push_cast; ring
          simp_rw [hstep, Finset.prod_mul_distrib]
          have hmarg : (∏ i : Fin 5, (p i / b2 i) ^ (∑ t ∈ Finset.univ.filter (fun t : Fin kV => ∃ a : Fin 3, JV t a = i), ν t)) =
              ∏ i : Fin 5, (p i / b2 i) ^ (p i) :=
            Finset.prod_congr rfl fun i _ => by rw [← hp_eq i]
          rw [← Real.rpow_sum_of_pos hGpos, hν_sum, Real.rpow_one,
            prod_rpow_basis_eq_prod_marginal JV ν (fun i => p i / b2 i) (fun i => div_pos (hp_pos i) (hb2_pos i)), hmarg]
        -- Combine `hU_amgm * hV_amgm ≤ 1` with `weighted_amgm5_sum3`!
        have hmul_uv := mul_le_mul hU_amgm hV_amgm
          (mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (hν_pos _).le _)
            (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (div_nonneg (hp_pos _).le (hb2_pos _).le) _)) (sq_nonneg _))
            (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg ((by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _)) _))
          zero_le_one
        rw [one_mul] at hmul_uv
        have ham5 := weighted_amgm5_sum3 (x := fun i => a2 i * b2 i) (w := p)
          (fun i => mul_nonneg (ha2_pos i).le (hb2_pos i).le) hp_pos hp_sum
        have hprod_p_pos : 0 < ∏ i : Fin 5, (p i) ^ (p i) :=
          Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hp_pos i) _
        have hprod_ab_pos : 0 < ∏ i : Fin 5, (a2 i * b2 i) ^ (p i) :=
          Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (mul_pos (ha2_pos i) (hb2_pos i)) _
        have hdiv_split : (∏ i : Fin 5, (p i / a2 i) ^ (p i)) * (∏ i : Fin 5, (p i / b2 i) ^ (p i)) =
            (∏ i : Fin 5, (p i) ^ (p i)) ^ 2 / (∏ i : Fin 5, (a2 i * b2 i) ^ (p i)) := by
          rw [← Finset.prod_mul_distrib, pow_two, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Real.div_rpow (hp_pos i).le (ha2_pos i).le, Real.div_rpow (hp_pos i).le (hb2_pos i).le,
            Real.mul_rpow (ha2_pos i).le (hb2_pos i).le]
          field_simp [(Real.rpow_pos_of_pos (ha2_pos i) _).ne', (Real.rpow_pos_of_pos (hb2_pos i) _).ne']; rfl
        have hdet_pos : 0 < ‖H.det * G.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero))
        have harch_eq : (archObj v0 M H G) ^ 6 = ((∑ i : Fin 5, a2 i * b2 i) / 3) ^ 3 / ‖H.det * G.det‖ ^ 2 := by
          rw [archObj_pow_six_eq v0 M hH hG]
          congr 1; congr 1; congr 1
          exact Finset.sum_congr rfl fun i _ => hfrob_eq i
        rw [harch_eq, le_div_iff₀ hdet_pos]
        have hstep1 : C * ((∏ s : Fin kU, (v0 (detU s)) ^ (2 * μ s)) * (∏ t : Fin kV, (v0 (detV t)) ^ (2 * ν t))) *
            ‖H.det * G.det‖ ^ 2 ≤ (∏ i : Fin 5, (a2 i * b2 i) ^ (p i)) / (∏ i : Fin 5, (p i) ^ (p i)) := by
          rw [le_div_iff₀ hprod_p_pos]
          have hrew : C * ((∏ s : Fin kU, (v0 (detU s)) ^ (2 * μ s)) * (∏ t : Fin kV, (v0 (detV t)) ^ (2 * ν t))) *
              ‖H.det * G.det‖ ^ 2 * (∏ i : Fin 5, (p i) ^ (p i)) =
              ((∏ s : Fin kU, (μ s) ^ (-μ s)) * (∏ i : Fin 5, (p i / a2 i) ^ (p i)) * ‖H.det‖ ^ 2 *
                (∏ s : Fin kU, (v0 (detU s)) ^ (2 * μ s))) *
              ((∏ t : Fin kV, (ν t) ^ (-ν t)) * (∏ i : Fin 5, (p i / b2 i) ^ (p i)) * ‖G.det‖ ^ 2 *
                (∏ t : Fin kV, (v0 (detV t)) ^ (2 * ν t))) *
              (∏ i : Fin 5, (a2 i * b2 i) ^ (p i)) := by
            have h1 : ‖H.det * G.det‖ ^ 2 = ‖H.det‖ ^ 2 * ‖G.det‖ ^ 2 := by rw [norm_mul, mul_pow]
            dsimp only [C]; rw [h1]
            have h2 := congrArg (fun z => z * (∏ i : Fin 5, (a2 i * b2 i) ^ (p i))) hdiv_split
            rw [div_mul_cancel₀ _ hprod_ab_pos.ne'] at h2
            linear_combination
              -((∏ s : Fin kU, (μ s) ^ (-μ s)) * (∏ t : Fin kV, (ν t) ^ (-ν t)) * ‖H.det‖ ^ 2 * ‖G.det‖ ^ 2 *
                (∏ s : Fin kU, (v0 (detU s)) ^ (2 * μ s)) * (∏ t : Fin kV, (v0 (detV t)) ^ (2 * ν t))) * h2
          rw [hrew]
          simpa using mul_le_mul_of_nonneg_right hmul_uv hprod_ab_pos.le
        exact hstep1.trans ham5
      have hpow16 := Real.rpow_le_rpow hRHS_pos.le hpow6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      refine hpow16.trans_eq ?_
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by unfold archObj; positivity)]; norm_num
    have h6 := pow_le_pow_left₀ (Real.rpow_nonneg hRHS_pos.le _) h16 6
    refine le_trans ?_ h6
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hRHS_pos.le]; norm_num; try exact le_rfl
  · -- **Finite place `w0`**
    intro w0
    rw [hprod_split w0]
    have hLHS_pos : 0 < (∏ s : Fin kU, (w0 (detU s)) ^ (2 * μ s)) * (∏ t : Fin kV, (w0 (detV t)) ^ (2 * ν t)) :=
      mul_pos
        (Finset.prod_pos fun s _ => Real.rpow_pos_of_pos (w0.val.pos (hdetU s)) _)
        (Finset.prod_pos fun t _ => Real.rpow_pos_of_pos (w0.val.pos (hdetV t)) _)
    have h16 : ((∏ s : Fin kU, (w0 (detU s)) ^ (2 * μ s)) * (∏ t : Fin kV, (w0 (detV t)) ^ (2 * ν t))) ^ ((1 : ℝ) / 6) ≤
        qFin w0 M := by
      refine (le_qFin_iff w0 M _).mpr fun e H G hH hG => ?_
      have hpow6 : (∏ s : Fin kU, (w0 (detU s)) ^ (2 * μ s)) * (∏ t : Fin kV, (w0 (detV t)) ^ (2 * ν t)) ≤
          (finObj w0 M e H G) ^ 6 := by
        let B : Fin 5 → Matrix (Fin 3) (Fin 3) e.L := fun i => H * (M i).map e.emb * G
        let r : ℝ := tupleMaxEntry e.absVal B
        have hr_nn : 0 ≤ r := tupleMaxEntry_nonneg _ _
        let uL : Fin 5 → Fin 3 → e.L := fun i => H *ᵥ (fun q => e.emb (u i q))
        let vL : Fin 5 → Fin 3 → e.L := fun i => Gᵀ *ᵥ (fun q => e.emb (v i q))
        have hB_fac : ∀ i p0 q0, B i p0 q0 = uL i p0 * vL i q0 := fun i p0 q0 => by
          dsimp only [B, uL, vL]
          simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hM, map_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
        let a : Fin 5 → ℝ := fun i => Finset.univ.sup' Finset.univ_nonempty fun r0 : Fin 3 => e.absVal (uL i r0)
        let b : Fin 5 → ℝ := fun i => Finset.univ.sup' Finset.univ_nonempty fun c0 : Fin 3 => e.absVal (vL i c0)
        have ha_pos : ∀ i : Fin 5, 0 < a i := fun i => by
          have hne_uL : uL i ≠ 0 := by
            intro h0
            have h1 : (fun q => e.emb (u i q)) = 0 := by
              calc (fun q => e.emb (u i q)) = (1 : Matrix (Fin 3) (Fin 3) e.L) *ᵥ _ := (Matrix.one_mulVec _).symm
                _ = (H⁻¹ * H) *ᵥ _ := by rw [Matrix.nonsing_inv_mul H hH]
                _ = H⁻¹ *ᵥ (uL i) := by rw [Matrix.mulVec_mulVec]
                _ = 0 := by rw [h0, Matrix.mulVec_zero]
            exact hu_ne i (funext fun q => (map_eq_zero_iff e.emb e.emb.injective).mp (congrFun h1 q))
          obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hne_uL
          exact lt_of_lt_of_le (e.absVal.pos hr0) (Finset.le_sup' (f := fun r0 : Fin 3 => e.absVal (uL i r0)) (Finset.mem_univ r0))
        have hb_pos : ∀ i : Fin 5, 0 < b i := fun i => by
          have hGT : IsUnit Gᵀ.det := by rwa [Matrix.det_transpose]
          have hne_vL : vL i ≠ 0 := by
            intro h0
            have h1 : (fun q => e.emb (v i q)) = 0 := by
              calc (fun q => e.emb (v i q)) = (1 : Matrix (Fin 3) (Fin 3) e.L) *ᵥ _ := (Matrix.one_mulVec _).symm
                _ = (Gᵀ⁻¹ * Gᵀ) *ᵥ _ := by rw [Matrix.nonsing_inv_mul Gᵀ hGT]
                _ = Gᵀ⁻¹ *ᵥ (vL i) := by rw [Matrix.mulVec_mulVec]
                _ = 0 := by rw [h0, Matrix.mulVec_zero]
            exact hv_ne i (funext fun q => (map_eq_zero_iff e.emb e.emb.injective).mp (congrFun h1 q))
          obtain ⟨c0, hc0⟩ := Function.ne_iff.mp hne_vL
          exact lt_of_lt_of_le (e.absVal.pos hc0) (Finset.le_sup' (f := fun c0 : Fin 3 => e.absVal (vL i c0)) (Finset.mem_univ c0))
        have hab_le_r : ∀ i : Fin 5, a i * b i ≤ r := fun i => by
          obtain ⟨r0, _, hr0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun r0 : Fin 3 => e.absVal (uL i r0))
          obtain ⟨c0, _, hc0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun c0 : Fin 3 => e.absVal (vL i c0))
          calc a i * b i = e.absVal (uL i r0) * e.absVal (vL i c0) := by dsimp only [a, b]; rw [hr0, hc0]
            _ = e.absVal (B i r0 c0) := by rw [hB_fac, map_mul]
            _ ≤ r := entry_le_tupleMaxEntry e.absVal B i r0 c0
        have hU_det_le : ∀ s : Fin kU, e.absVal H.det * w0 (detU s) ≤ ∏ j : Fin 3, a (IU s j) := fun s => by
          let UK_s : Matrix (Fin 3) (Fin 3) K := Matrix.of fun j q => u (IU s j) q
          let M_s : Matrix (Fin 3) (Fin 3) e.L := Matrix.of fun j r0 => uL (IU s j) r0
          have hMs : M_s = UK_s.map e.emb * Hᵀ := by
            ext j r0; simp [M_s, UK_s, uL, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
          have hdet_eq : e.absVal M_s.det = e.absVal H.det * w0 (detU s) := by
            rw [hMs, Matrix.det_mul, Matrix.det_transpose, map_mul, mul_comm]
            congr 1
            change e.absVal (e.emb.mapMatrix UK_s).det = _
            rw [← RingHom.map_det e.emb UK_s, e.extends_v]
          rw [← hdet_eq]
          exact absVal_det3_le_prod_row e.nonarch M_s (fun j => a (IU s j)) (fun j => (ha_pos _).le)
            (fun j r0 => Finset.le_sup' (f := fun r0 : Fin 3 => e.absVal (uL (IU s j) r0)) (Finset.mem_univ r0))
        have hV_det_le : ∀ t : Fin kV, e.absVal G.det * w0 (detV t) ≤ ∏ j : Fin 3, b (JV t j) := fun t => by
          let VK_t : Matrix (Fin 3) (Fin 3) K := Matrix.of fun j q => v (JV t j) q
          let N_t : Matrix (Fin 3) (Fin 3) e.L := Matrix.of fun j c0 => vL (JV t j) c0
          have hNt : N_t = VK_t.map e.emb * G := by
            ext j c0; simp [N_t, VK_t, vL, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
          have hdet_eq : e.absVal N_t.det = e.absVal G.det * w0 (detV t) := by
            rw [hNt, Matrix.det_mul, map_mul, mul_comm]
            congr 1
            change e.absVal (e.emb.mapMatrix VK_t).det = _
            rw [← RingHom.map_det e.emb VK_t, e.extends_v]
          rw [← hdet_eq]
          exact absVal_det3_le_prod_row e.nonarch N_t (fun j => b (JV t j)) (fun j => (hb_pos _).le)
            (fun j c0 => Finset.le_sup' (f := fun c0 : Fin 3 => e.absVal (vL (JV t j) c0)) (Finset.mem_univ c0))
        have hH_pos : 0 < e.absVal H.det := e.absVal.pos hH.ne_zero
        have hG_pos : 0 < e.absVal G.det := e.absVal.pos hG.ne_zero
        have hprodU : e.absVal H.det ^ 2 * (∏ s : Fin kU, (w0 (detU s)) ^ (2 * μ s)) ≤
            ∏ i : Fin 5, (a i) ^ (2 * p i) := by
          have h1 : ∏ s : Fin kU, (e.absVal H.det * w0 (detU s)) ^ (2 * μ s) ≤
              ∏ s : Fin kU, (∏ j : Fin 3, a (IU s j)) ^ (2 * μ s) :=
            Finset.prod_le_prod₀ (fun s _ => Real.rpow_nonneg (mul_nonneg hH_pos.le (w0.val.nonneg _)) _)
              (fun s _ => Real.rpow_le_rpow (mul_nonneg hH_pos.le (w0.val.nonneg _)) (hU_det_le s) (by linarith [hμ_pos s]))
          have hlhs : ∏ s : Fin kU, (e.absVal H.det * w0 (detU s)) ^ (2 * μ s) =
              e.absVal H.det ^ 2 * ∏ s : Fin kU, (w0 (detU s)) ^ (2 * μ s) := by
            have hmul_r : ∀ s : Fin kU, (e.absVal H.det * w0 (detU s)) ^ (2 * μ s) =
                (e.absVal H.det) ^ (2 * μ s) * (w0 (detU s)) ^ (2 * μ s) := fun s =>
              Real.mul_rpow hH_pos.le (show 0 ≤ w0 (detU s) from w0.val.nonneg _)
            simp_rw [hmul_r, Finset.prod_mul_distrib]
            rw [← Real.rpow_sum_of_pos hH_pos, ← Finset.mul_sum, hμ_sum, mul_one, Real.rpow_two]
          have hrhs : ∏ s : Fin kU, (∏ j : Fin 3, a (IU s j)) ^ (2 * μ s) = ∏ i : Fin 5, (a i) ^ (2 * p i) := by
            have h2 := prod_rpow_basis_eq_prod_marginal IU (fun s => 2 * μ s) a ha_pos
            rw [h2]; refine Finset.prod_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
          rwa [hlhs, hrhs] at h1
        have hprodV : e.absVal G.det ^ 2 * (∏ t : Fin kV, (w0 (detV t)) ^ (2 * ν t)) ≤
            ∏ i : Fin 5, (b i) ^ (2 * p i) := by
          have h1 : ∏ t : Fin kV, (e.absVal G.det * w0 (detV t)) ^ (2 * ν t) ≤
              ∏ t : Fin kV, (∏ j : Fin 3, b (JV t j)) ^ (2 * ν t) :=
            Finset.prod_le_prod₀ (fun t _ => Real.rpow_nonneg (mul_nonneg hG_pos.le (w0.val.nonneg _)) _)
              (fun t _ => Real.rpow_le_rpow (mul_nonneg hG_pos.le (w0.val.nonneg _)) (hV_det_le t) (by linarith [hν_pos t]))
          have hlhs : ∏ t : Fin kV, (e.absVal G.det * w0 (detV t)) ^ (2 * ν t) =
              e.absVal G.det ^ 2 * ∏ t : Fin kV, (w0 (detV t)) ^ (2 * ν t) := by
            have hmul_r : ∀ t : Fin kV, (e.absVal G.det * w0 (detV t)) ^ (2 * ν t) =
                (e.absVal G.det) ^ (2 * ν t) * (w0 (detV t)) ^ (2 * ν t) := fun t =>
              Real.mul_rpow hG_pos.le (show 0 ≤ w0 (detV t) from w0.val.nonneg _)
            simp_rw [hmul_r, Finset.prod_mul_distrib]
            rw [← Real.rpow_sum_of_pos hG_pos, ← Finset.mul_sum, hν_sum, mul_one, Real.rpow_two]
          have hrhs : ∏ t : Fin kV, (∏ j : Fin 3, b (JV t j)) ^ (2 * ν t) = ∏ i : Fin 5, (b i) ^ (2 * p i) := by
            have h2 := prod_rpow_basis_eq_prod_marginal JV (fun t => 2 * ν t) b hb_pos
            rw [h2]; refine Finset.prod_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum, ← hp_eq i]
          rwa [hlhs, hrhs] at h1
        have hr_pos : 0 < r := lt_of_lt_of_le (mul_pos (ha_pos 0) (hb_pos 0)) (hab_le_r 0)
        have hmul : (e.absVal (H.det * G.det)) ^ 2 *
            ((∏ s : Fin kU, (w0 (detU s)) ^ (2 * μ s)) * (∏ t : Fin kV, (w0 (detV t)) ^ (2 * ν t))) ≤ r ^ 6 := by
          calc (e.absVal (H.det * G.det)) ^ 2 *
                ((∏ s : Fin kU, (w0 (detU s)) ^ (2 * μ s)) * (∏ t : Fin kV, (w0 (detV t)) ^ (2 * ν t)))
              = (e.absVal H.det ^ 2 * (∏ s : Fin kU, (w0 (detU s)) ^ (2 * μ s))) *
                (e.absVal G.det ^ 2 * (∏ t : Fin kV, (w0 (detV t)) ^ (2 * ν t))) := by
                  rw [map_mul, mul_pow]; ring
            _ ≤ (∏ i : Fin 5, (a i) ^ (2 * p i)) * (∏ i : Fin 5, (b i) ^ (2 * p i)) :=
                  mul_le_mul hprodU hprodV
                    (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (w0.val.nonneg _) _))
                    (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (ha_pos _).le _)
            _ = ∏ i : Fin 5, (a i * b i) ^ (2 * p i) := by
                  rw [← Finset.prod_mul_distrib]
                  exact Finset.prod_congr rfl fun i _ => (Real.mul_rpow (ha_pos i).le (hb_pos i).le).symm
            _ ≤ ∏ i : Fin 5, r ^ (2 * p i) :=
                  Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (mul_nonneg (ha_pos i).le (hb_pos i).le) _)
                    (fun i _ => Real.rpow_le_rpow (mul_nonneg (ha_pos i).le (hb_pos i).le) (hab_le_r i) (by linarith [hp_pos i]))
            _ = r ^ 6 := by
                  rw [← Real.rpow_sum_of_pos hr_pos, ← Finset.mul_sum, hp_sum]
                  rw [show (2 : ℝ) * 3 = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hdet_pos : 0 < e.absVal (H.det * G.det) := e.absVal.pos (mul_ne_zero hH.ne_zero hG.ne_zero)
        have hfin_pow6 : (finObj w0 M e H G) ^ 6 = r ^ 6 / (e.absVal (H.det * G.det)) ^ 2 := by
          unfold finObj
          have hpow_det : (e.absVal (H.det * G.det) ^ (-(1 : ℝ) / ((3 : ℕ) : ℝ))) ^ (6 : ℕ) =
              ((e.absVal (H.det * G.det)) ^ 2)⁻¹ := by
            rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hdet_pos.le,
              show (-(1 : ℝ) / ((3 : ℕ) : ℝ)) * (6 : ℕ) = -(2 : ℝ) by norm_num,
              Real.rpow_neg hdet_pos.le, Real.rpow_two]
          rw [mul_pow, hpow_det, ← div_eq_mul_inv]
        rw [hfin_pow6, le_div_iff₀ (sq_pos_of_pos hdet_pos)]
        linarith
      have hpow16 := Real.rpow_le_rpow hLHS_pos.le hpow6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      refine hpow16.trans_eq ?_
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by unfold finObj; exact mul_nonneg (tupleMaxEntry_nonneg _ _) (Real.rpow_nonneg (e.absVal.nonneg _) _))]; norm_num
    have h6 := pow_le_pow_left₀ (Real.rpow_nonneg hLHS_pos.le _) h16 6
    refine le_trans ?_ h6
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hLHS_pos.le]; norm_num

/-- Helper: given any `g : Fin 5 → Fin 2 → K` whose parallel classes all have size `≤ 2` and every
`g i ≠ 0`, and ANY 2-element set `B ⊆ Fin 5`, there exists a 2-element set `A ⊆ Fin 5` separating
parallel classes (`∀ a ∈ A, ∀ c ∉ A, g a 0 * g c 1 - g a 1 * g c 0 ≠ 0`) with `(A ∩ B).Nonempty`. -/
private lemma exists_sep2_intersecting {g : Fin 5 → Fin 2 → K}
    (hg_ne : ∀ i : Fin 5, g i ≠ 0)
    (hmax2 : ∀ i : Fin 5, ∀ S : Finset (Fin 5), (∀ j ∈ S, g i 0 * g j 1 - g i 1 * g j 0 = 0) → S.card ≤ 2)
    (B : Finset (Fin 5)) (hB : B.card = 2) :
    ∃ A : Finset (Fin 5), A.card = 2 ∧ (A ∩ B).Nonempty ∧
      ∀ a ∈ A, ∀ c ∉ A, g a 0 * g c 1 - g a 1 * g c 0 ≠ 0 := by
  classical
  let par : Fin 5 → Fin 5 → Prop := fun i j => g i 0 * g j 1 - g i 1 * g j 0 = 0
  let cls : Fin 5 → Finset (Fin 5) := fun i => Finset.univ.filter fun j => par i j
  have hpar_refl : ∀ i, par i i := fun i => by dsimp only [par]; ring
  have hpar_symm : ∀ {i j}, par i j → par j i := fun h => by dsimp only [par] at h ⊢; linear_combination -h
  have hpar_trans : ∀ {i j k}, par i j → par j k → par i k := fun {i j k} h1 h2 => by
    dsimp only [par] at h1 h2 ⊢
    by_cases hj0 : g j 0 = 0
    · have hj1 : g j 1 ≠ 0 := fun h => hg_ne j (funext fun r => by fin_cases r; exact hj0; exact h)
      have hi0 : g i 0 = 0 := by
        have : g i 0 * g j 1 = 0 := by linear_combination h1 + g i 1 * hj0
        exact (mul_eq_zero.mp this).resolve_right hj1
      have hk0 : g k 0 = 0 := by
        have : g j 1 * g k 0 = 0 := by linear_combination -h2 + g k 1 * hj0
        exact (mul_eq_zero.mp this).resolve_left hj1
      simp [hi0, hk0]
    · have hcomb : g j 0 * (g i 0 * g k 1 - g i 1 * g k 0) = 0 := by
        linear_combination g k 0 * h1 + g i 0 * h2
      exact (mul_eq_zero.mp hcomb).resolve_left hj0
  have hcls_sep : ∀ i, ∀ a ∈ cls i, ∀ c ∉ cls i, ¬ par a c := fun i a ha c hc hac =>
    hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hpar_trans (Finset.mem_filter.mp ha).2 hac⟩)
  obtain ⟨b0, b1, hb01, hBeq⟩ := Finset.card_eq_two.mp hB
  -- Case 1: `cls b0` has size 2 → take `A = cls b0`!
  by_cases hcb0 : (cls b0).card = 2
  · exact ⟨cls b0, hcb0, ⟨b0, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar_refl b0⟩,
      hBeq ▸ Finset.mem_insert_self _ _⟩⟩, hcls_sep b0⟩
  -- Case 2: `cls b1` has size 2 → take `A = cls b1`!
  by_cases hcb1 : (cls b1).card = 2
  · exact ⟨cls b1, hcb1, ⟨b1, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar_refl b1⟩,
      hBeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩, hcls_sep b1⟩
  -- Case 3: Both `cls b0` and `cls b1` have size 1! Take `A = B = {b0, b1}`!
  have hcb0_1 : (cls b0).card = 1 := by
    have hge : 1 ≤ (cls b0).card := Finset.card_pos.mpr ⟨b0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar_refl b0⟩⟩
    have hle : (cls b0).card ≤ 2 := hmax2 b0 (cls b0) (fun j hj => (Finset.mem_filter.mp hj).2)
    omega
  have hcb1_1 : (cls b1).card = 1 := by
    have hge : 1 ≤ (cls b1).card := Finset.card_pos.mpr ⟨b1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar_refl b1⟩⟩
    have hle : (cls b1).card ≤ 2 := hmax2 b1 (cls b1) (fun j hj => (Finset.mem_filter.mp hj).2)
    omega
  have hcls_eq_sing : ∀ x, (cls x).card = 1 → cls x = {x} := fun x hx =>
    (Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar_refl x⟩,
      fun y hy => by
        by_contra hne
        have h2 : 2 ≤ (cls x).card := Finset.one_lt_card.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar_refl x⟩, y, hy, Ne.symm hne⟩
        omega⟩)
  have hs0 := hcls_eq_sing b0 hcb0_1
  have hs1 := hcls_eq_sing b1 hcb1_1
  refine ⟨B, hB, ⟨b0, Finset.mem_inter.mpr ⟨hBeq ▸ Finset.mem_insert_self _ _, hBeq ▸ Finset.mem_insert_self _ _⟩⟩, fun a ha c hc hac => ?_⟩
  rw [hBeq] at ha hc
  rcases Finset.mem_insert.mp ha with ha0 | ha1
  · rw [ha0] at hac
    have : c ∈ cls b0 := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hac⟩
    rw [hs0, Finset.mem_singleton] at this
    exact hc (this ▸ Finset.mem_insert_self _ _)
  · rw [Finset.mem_singleton.mp ha1] at hac
    have : c ∈ cls b1 := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hac⟩
    rw [hs1, Finset.mem_singleton] at this
    exact hc (this ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

private lemma exists_fin3_iff (P : Fin 3 → Prop) : (∃ a : Fin 3, P a) ↔ P 0 ∨ P 1 ∨ P 2 :=
  ⟨fun ⟨a, ha⟩ => by fin_cases a; exact Or.inl ha; exact Or.inr (Or.inl ha); exact Or.inr (Or.inr ha),
   fun h => by rcases h with h | h | h; exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩⟩

/-- Explicit `Fin 6` order-embeddings of the 6 bases omitting `(a, b) ∈ {0, 1} × {2, 3, 4}`:
`0 ↦ {1, 3, 4}`, `1 ↦ {1, 2, 4}`, `2 ↦ {1, 2, 3}`, `3 ↦ {0, 3, 4}`, `4 ↦ {0, 2, 4}`, `5 ↦ {0, 2, 3}`. -/
private def bases01 : Fin 6 → (Fin 3 ↪o Fin 5) :=
  ![⟨⟨![1, 3, 4], by decide⟩, by decide⟩,
    ⟨⟨![1, 2, 4], by decide⟩, by decide⟩,
    ⟨⟨![1, 2, 3], by decide⟩, by decide⟩,
    ⟨⟨![0, 3, 4], by decide⟩, by decide⟩,
    ⟨⟨![0, 2, 4], by decide⟩, by decide⟩,
    ⟨⟨![0, 2, 3], by decide⟩, by decide⟩]

/-- Explicit `Fin 6` order-embeddings of the 6 bases omitting `(a, b) ∈ {0, 2} × {1, 3, 4}`:
`0 ↦ {2, 3, 4}`, `1 ↦ {1, 2, 4}`, `2 ↦ {1, 2, 3}`, `3 ↦ {0, 3, 4}`, `4 ↦ {0, 1, 4}`, `5 ↦ {0, 1, 3}`. -/
private def bases02 : Fin 6 → (Fin 3 ↪o Fin 5) :=
  ![⟨⟨![2, 3, 4], by decide⟩, by decide⟩,
    ⟨⟨![1, 2, 4], by decide⟩, by decide⟩,
    ⟨⟨![1, 2, 3], by decide⟩, by decide⟩,
    ⟨⟨![0, 3, 4], by decide⟩, by decide⟩,
    ⟨⟨![0, 1, 4], by decide⟩, by decide⟩,
    ⟨⟨![0, 1, 3], by decide⟩, by decide⟩]

private lemma bases01_injective : Function.Injective bases01 := by
  intro s t h; fin_cases s <;> fin_cases t <;> first | rfl | (exfalso; have := congrArg (fun e : Fin 3 ↪o Fin 5 => (e 0, e 1, e 2)) h; revert this; decide)

private lemma bases02_injective : Function.Injective bases02 := by
  intro s t h; fin_cases s <;> fin_cases t <;> first | rfl | (exfalso; have := congrArg (fun e : Fin 3 ↪o Fin 5 => (e 0, e 1, e 2)) h; revert this; decide)

set_option maxHeartbeats 2400000 in
/-- **Exact lower bound for rank pattern `(1, 1, 1, 1, 1)` over EVERY number field `K`**:
every strictly full tuple `M : Fin 5 → Mat_3(K)` with all five slices of rank `1` satisfies
`DB(M) ≥ (1 / 2) * log (3 * √6) > g(3)`. -/
theorem dim3_pattern_11111_DB_ge {M : Fin 5 → Matrix (Fin 3) (Fin 3) K}
    (hstrict : IsStrictlyFull M) (hr : ∀ i : Fin 5, (M i).rank = 1) :
    (1 / 2 : ℝ) * Real.log (3 * Real.sqrt 6) ≤ DB M := by
  classical
  -- Step 1: Factor `M i = u i * (v i)ᵀ` via `exists_rank_one_factor`.
  have hfac : ∀ i : Fin 5, ∃ u v : Fin 3 → K, ∀ p q : Fin 3, M i p q = u p * v q :=
    fun i => exists_rank_one_factor (hr i)
  choose u v hM using hfac
  have hu_ne : ∀ i : Fin 5, u i ≠ 0 := fun i hi => by
    have h0 : M i = 0 := by ext p q; rw [hM, hi]; simp
    have := hr i; rw [h0, Matrix.rank_zero] at this; omega
  have hv_ne : ∀ i : Fin 5, v i ≠ 0 := fun i hi => by
    have h0 : M i = 0 := by ext p q; rw [hM, hi]; simp
    have := hr i; rw [h0, Matrix.rank_zero] at this; omega
  -- Step 2: Construct Gale duals `gU, gV : Fin 5 → Fin 2 → K` from `ker (∑ x_i • u_i)` and `ker (∑ x_i • v_i)`!
  let buildGale : ∀ (w : Fin 5 → Fin 3 → K),
      (∀ i : Fin 5, w i ≠ 0) →
      (∀ i₀ : Fin 5, ∀ y : Fin 3 → K, (∀ i : Fin 5, i ≠ i₀ → dotProduct (w i) y = 0) → y = 0) →
      ∃ g : Fin 5 → Fin 2 → K,
        (∀ i : Fin 5, g i ≠ 0) ∧
        (∀ (I : Fin 3 ↪o Fin 5) (a b : Fin 5), a ≠ b → (∀ r : Fin 3, I r ≠ a) → (∀ r : Fin 3, I r ≠ b) →
          g a 0 * g b 1 - g a 1 * g b 0 ≠ 0 → (Matrix.of fun r c : Fin 3 => w (I r) c).det ≠ 0) ∧
        (∀ i : Fin 5, (Finset.univ.filter fun j : Fin 5 => g i 0 * g j 1 - g i 1 * g j 0 = 0).card ≤ 3) ∧
        (∀ C : Finset (Fin 5), C.card = 3 → (∀ i ∈ C, ∀ j ∈ C, g i 0 * g j 1 - g i 1 * g j 0 = 0) →
          Module.finrank K (Submodule.span K (Set.image w (Cᶜ : Finset (Fin 5)))) ≤ 1) := by
    intro w hw_ne hdel_w
    let φ : (Fin 5 → K) →ₗ[K] (Fin 3 → K) :=
      { toFun := fun x => ∑ i : Fin 5, x i • w i
        map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [Finset.smul_sum, mul_smul] }
    -- `φ` is surjective (otherwise a nonzero `y ⊥ range φ` has `dotProduct (w i) y = 0` for all `i`)!
    have hφ_surj : LinearMap.range φ = ⊤ := by
      by_contra hne
      have hlt : Module.finrank K (LinearMap.range φ) < 3 := by
        have h1 := Submodule.finrank_lt hne; rwa [Module.finrank_pi, Fintype.card_fin] at h1
      let W_mat : Matrix (Fin 5) (Fin 3) K := Matrix.of fun i q => w i q
      have hker_ne : LinearMap.ker (Matrix.toLin' W_mat) ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective (Matrix.toLin' W_mat) := LinearMap.ker_eq_bot.mp hbot
        have hrg : Module.finrank K (LinearMap.range (Matrix.toLin' W_mat)) = 3 := by
          rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
        have hrk : W_mat.rank = 3 := hrg
        have htr : W_matᵀ.rank = 3 := by rwa [Matrix.rank_transpose]
        have hrange_eq : LinearMap.range (Matrix.toLin' W_matᵀ) = LinearMap.range φ := by
          ext z; simp only [LinearMap.mem_range, Matrix.toLin'_apply]
          constructor <;> rintro ⟨x, rfl⟩ <;> refine ⟨x, by ext q; simp [φ, W_mat, Matrix.mulVec, dotProduct, mul_comm]⟩
        have : Module.finrank K (LinearMap.range φ) = 3 := by rw [← hrange_eq]; exact htr
        omega
      obtain ⟨y, hy, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      exact hy_ne (hdel_w 0 y fun i _ => by have := congrFun hy i; simpa [Matrix.toLin'_apply, W_mat, Matrix.mulVec] using this)
    have hker_dim : Module.finrank K (LinearMap.ker φ) = 2 := by
      have h := LinearMap.finrank_range_add_finrank_ker φ
      rw [hφ_surj, finrank_top, Module.finrank_pi, Fintype.card_fin, Module.finrank_pi, Fintype.card_fin] at h
      omega
    let bK : Module.Basis (Fin 2) K (LinearMap.ker φ) := Module.finBasisOfFinrankEq K _ hker_dim
    let g : Fin 5 → Fin 2 → K := fun i j => (bK j).1 i
    have hg_ne : ∀ i : Fin 5, g i ≠ 0 := fun i hi => by
      have hall_zero : ∀ x ∈ LinearMap.ker φ, x i = 0 := fun x hx => by
        have hrep := bK.sum_repr ⟨x, hx⟩
        have hval := congrArg (fun z : LinearMap.ker φ => z.1 i) hrep
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
        rw [← hval]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : (bK j).1 i = 0 := congrFun hi j
        rw [hj, mul_zero]
      -- Then `φ` restricted to `H_i := {x | x i = 0}` has kernel `ker φ` (dim 2), so range dim `4 - 2 = 2 < 3`!
      let e4 : Fin 4 ≃ {j : Fin 5 // j ≠ i} :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).symm
      let W4 : Matrix (Fin 4) (Fin 3) K := Matrix.of fun k q => w (e4 k).1 q
      have hW4_rk : W4.rank ≤ 2 := by
        rw [← Matrix.rank_transpose]
        let ι4 : (Fin 4 → K) →ₗ[K] (Fin 5 → K) :=
          { toFun := fun z j => if h : j = i then 0 else z (e4.symm ⟨j, h⟩)
            map_add' := fun x y => funext fun j => by by_cases h : j = i <;> simp [h]
            map_smul' := fun c x => funext fun j => by by_cases h : j = i <;> simp [h] }
        have hι4_inj : Function.Injective ι4 := fun x y h => funext fun k => by
          have := congrFun h (e4 k).1
          simp only [ι4, LinearMap.coe_mk, AddHom.coe_mk, dif_neg (e4 k).2, Subtype.coe_eta, Equiv.symm_apply_apply] at this
          exact this
        have hcomp : Matrix.toLin' W4ᵀ = φ.comp ι4 := by
          apply LinearMap.ext; intro z; funext q
          simp only [Matrix.toLin'_apply, LinearMap.comp_apply, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply, W4, Matrix.of_apply, φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hi0 : ι4 z i * w i q = 0 := by simp [ι4]
          rw [hi0, zero_add]
          rw [← Finset.sum_coe_sort (Finset.univ.erase i)]
          let eE : (Fin 4) ≃ (Finset.univ.erase i : Finset (Fin 5)) :=
            e4.trans (Equiv.subtypeEquivRight fun j => by simp)
          refine Fintype.sum_equiv eE _ _ fun k => ?_
          simp only [eE, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe, ι4, LinearMap.coe_mk, AddHom.coe_mk,
            dif_neg (e4 k).2, Subtype.coe_eta, Equiv.symm_apply_apply]
          ring
        have hker_le : (LinearMap.ker φ).comap ι4 = LinearMap.ker (φ.comp ι4) := (LinearMap.ker_comp ι4 φ).symm
        have hker_dim4 : 2 ≤ Module.finrank K (LinearMap.ker (φ.comp ι4)) := by
          have hsub : LinearMap.ker φ ≤ LinearMap.range ι4 := fun x hx => by
            refine ⟨fun k => x (e4 k).1, funext fun j => ?_⟩
            by_cases hj : j = i
            · subst hj; simp [ι4, hall_zero x hx]
            · simp [ι4, hj]
          have hmap : (LinearMap.ker (φ.comp ι4)).map ι4 = LinearMap.ker φ := by
            rw [← hker_le, Submodule.map_comap_eq, inf_eq_right.mpr hsub]
          have heq : Module.finrank K (LinearMap.ker (φ.comp ι4)) =
              Module.finrank K ((LinearMap.ker (φ.comp ι4)).map ι4) := (finrank_map_eq_of_inj hι4_inj _).symm
          rw [hmap, hker_dim] at heq; omega
        have hnull := LinearMap.finrank_range_add_finrank_ker (φ.comp ι4)
        rw [Module.finrank_pi, Fintype.card_fin] at hnull
        change Module.finrank K (LinearMap.range (Matrix.toLin' W4ᵀ)) ≤ 2
        rw [hcomp]; omega
      have hker4 : LinearMap.ker (Matrix.toLin' W4) ≠ ⊥ := by
        intro hbot
        have hinj := LinearMap.ker_eq_bot.mp hbot
        have : W4.rank = 3 := by
          unfold Matrix.rank
          change Module.finrank K (LinearMap.range (Matrix.toLin' W4)) = 3
          rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
        omega
      obtain ⟨y, hy, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker4
      exact hy_ne (hdel_w i y fun j hj => by
        have := congrFun hy (e4.symm ⟨j, hj⟩)
        simpa [Matrix.toLin'_apply, W4, Matrix.mulVec] using this)
    -- Helper: for any subset `S` on which all `g j` are parallel to `g i0`, get nonzero `x ∈ ker φ` vanishing on `S`!
    have hex_ker_vanish : ∀ (i0 : Fin 5) (S : Finset (Fin 5)),
        (∀ j ∈ S, g i0 0 * g j 1 - g i0 1 * g j 0 = 0) →
        ∃ x ∈ LinearMap.ker φ, x ≠ 0 ∧ ∀ j ∈ S, x j = 0 := fun i0 S hS => by
      let c0 : K := -(g i0 1)
      let c1 : K := g i0 0
      let xK : LinearMap.ker φ := c0 • bK 0 + c1 • bK 1
      have hxK_ne : xK ≠ 0 := by
        intro h0
        have hli := bK.linearIndependent
        have hsum : (∑ t : Fin 2, (![c0, c1] t) • bK t) = 0 := by simpa [Fin.sum_univ_two, xK] using h0
        have hc := Fintype.linearIndependent_iff.mp hli ![c0, c1] hsum
        have hc0 : g i0 1 = 0 := by have := hc 0; simp [c0] at this; exact this
        have hc1 : g i0 0 = 0 := by have := hc 1; simp [c1] at this; exact this
        exact hg_ne i0 (funext fun r => by fin_cases r; exact hc1; exact hc0)
      refine ⟨xK.1, xK.2, fun h => hxK_ne (Subtype.ext h), fun j hj => ?_⟩
      change c0 * g j 0 + c1 * g j 1 = 0
      have h := hS j hj; dsimp only [c0, c1]; linear_combination h
    refine ⟨g, hg_ne, ?_, ?_, ?_⟩
    · -- Basis criterion: `det (g a, g b) ≠ 0 → det (w_{I r}) ≠ 0`!
      intro I a b hab hIa hIb hdet2
      intro hdet3
      have hker_ne : LinearMap.ker (Matrix.toLin' (Matrix.of fun r c : Fin 3 => w (I r) c)ᵀ) ≠ ⊥ := by
        intro hbot
        have hinj := LinearMap.ker_eq_bot.mp hbot
        have hsurj := LinearMap.injective_iff_surjective.mp hinj
        let e := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
        have hinv : (Matrix.of fun r c : Fin 3 => w (I r) c)ᵀ * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
          apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
          exact LinearMap.ext fun x => e.apply_symm_apply x
        have hd := congrArg Matrix.det hinv
        rw [Matrix.det_mul, Matrix.det_transpose, hdet3, zero_mul, Matrix.det_one] at hd
        exact zero_ne_one hd
      obtain ⟨c, hc, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      let x : Fin 5 → K := fun j => if h : ∃ r : Fin 3, I r = j then c (Classical.choose h) else 0
      have hx_ker : x ∈ LinearMap.ker φ := by
        rw [LinearMap.mem_ker]; ext q
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hsub : Finset.univ.image (fun r : Fin 3 => I r) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun j _ hj => by
          have hnot : ¬ ∃ r : Fin 3, I r = j := fun ⟨r, hr⟩ => hj (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
          simp [x, hnot])]
        rw [Finset.sum_image (fun _ _ _ _ h => I.injective h)]
        have hEq : ∀ r : Fin 3, x (I r) * w (I r) q = w (I r) q * c r := fun r => by
          have hex : ∃ r' : Fin 3, I r' = I r := ⟨r, rfl⟩
          have hch : Classical.choose hex = r := I.injective (Classical.choose_spec hex)
          simp [x, hex, hch, mul_comm]
        simp_rw [hEq]
        have hcq := congrFun hc q
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using hcq
      have hxa : x a = 0 := by
        have hnot : ¬ ∃ r : Fin 3, I r = a := fun ⟨r, hr⟩ => hIa r hr
        simp [x, hnot]
      have hxb : x b = 0 := by
        have hnot : ¬ ∃ r : Fin 3, I r = b := fun ⟨r, hr⟩ => hIb r hr
        simp [x, hnot]
      have hrep := bK.sum_repr ⟨x, hx_ker⟩
      let l0 : K := bK.repr ⟨x, hx_ker⟩ 0
      let l1 : K := bK.repr ⟨x, hx_ker⟩ 1
      have hx_eq : ∀ j : Fin 5, x j = l0 * g j 0 + l1 * g j 1 := fun j => by
        have hval := congrArg (fun z : LinearMap.ker φ => z.1 j) hrep
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two] at hval
        simpa [l0, l1, g] using hval.symm
      have ha0 : l0 * g a 0 + l1 * g a 1 = 0 := by rw [← hx_eq a, hxa]
      have hb0 : l0 * g b 0 + l1 * g b 1 = 0 := by rw [← hx_eq b, hxb]
      have hl0 : l0 = 0 := by
        have : l0 * (g a 0 * g b 1 - g a 1 * g b 0) = 0 := by linear_combination g b 1 * ha0 - g a 1 * hb0
        exact (mul_eq_zero.mp this).resolve_right hdet2
      have hl1 : l1 = 0 := by
        have : l1 * (g a 0 * g b 1 - g a 1 * g b 0) = 0 := by linear_combination -g b 0 * ha0 + g a 0 * hb0
        exact (mul_eq_zero.mp this).resolve_right hdet2
      apply hc_ne; ext r
      have hex : ∃ r' : Fin 3, I r' = I r := ⟨r, rfl⟩
      have hch : Classical.choose hex = r := I.injective (Classical.choose_spec hex)
      have hxr : x (I r) = c r := by simp [x, hex, hch]
      rw [← hxr, hx_eq (I r), hl0, hl1]; simp
    · -- Every parallel class has size `≤ 3`!
      intro i0
      by_contra hgt; push Not at hgt
      let S := Finset.univ.filter fun j : Fin 5 => g i0 0 * g j 1 - g i0 1 * g j 0 = 0
      obtain ⟨x, hx_ker, hx_ne, hx_zero⟩ := hex_ker_vanish i0 S (fun j hj => (Finset.mem_filter.mp hj).2)
      have hSc_le1 : Sᶜ.card ≤ 1 := by
        have hSgt : 3 < S.card := hgt
        have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; omega
      by_cases hSc0 : Sᶜ = ∅
      · exact hx_ne (funext fun j => hx_zero j (by by_contra h; exact Finset.notMem_empty j (hSc0 ▸ Finset.mem_compl.mpr h)))
      · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hSc0
        have hSc_eq : Sᶜ = {j0} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hj0, fun j hj => by
          by_contra hne
          have h2 : 2 ≤ Sᶜ.card := Finset.one_lt_card.mpr ⟨j0, hj0, j, hj, Ne.symm hne⟩
          omega⟩
        have hxj0_ne : x j0 ≠ 0 := fun h0 => hx_ne (funext fun j => by
          by_cases hj : j ∈ S
          · exact hx_zero j hj
          · have hmem : j ∈ Sᶜ := Finset.mem_compl.mpr hj
            rw [hSc_eq, Finset.mem_singleton] at hmem; rwa [hmem])
        have hsum0 : φ x = 0 := LinearMap.mem_ker.mp hx_ker
        have hphi : φ x = x j0 • w j0 := by
          change ∑ i : Fin 5, x i • w i = x j0 • w j0
          rw [Finset.sum_eq_single j0]
          · intro j _ hne
            have hjS : j ∈ S := by
              by_contra hnot; have hmem : j ∈ Sᶜ := Finset.mem_compl.mpr hnot
              rw [hSc_eq, Finset.mem_singleton] at hmem; exact hne hmem
            rw [hx_zero j hjS, zero_smul]
          · intro hm; exact absurd (Finset.mem_univ j0) hm
        rw [hphi] at hsum0
        exact hw_ne j0 ((smul_eq_zero.mp hsum0).resolve_left hxj0_ne)
    · -- Size-3 parallel class `C` forces `finrank (span (w '' Cᶜ)) ≤ 1`!
      intro C hC_card hC_par
      obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
      obtain ⟨x, hx_ker, hx_ne, hx_zero⟩ := hex_ker_vanish i0 C (fun j hj => hC_par i0 hi0 j hj)
      have hCc_card : Cᶜ.card = 2 := by have := Finset.card_add_card_compl C; rw [Fintype.card_fin] at this; omega
      obtain ⟨a, b, hab, hCc_eq⟩ := Finset.card_eq_two.mp hCc_card
      have hphi0 : x a • w a + x b • w b = 0 := by
        have h0 : φ x = 0 := LinearMap.mem_ker.mp hx_ker
        have h1 : φ x = ∑ j ∈ Cᶜ, x j • w j := by
          change ∑ i : Fin 5, x i • w i = ∑ j ∈ Cᶜ, x j • w j
          rw [← Finset.sum_subset (Finset.subset_univ Cᶜ)]
          intro j _ hj; rw [hx_zero j (Finset.notMem_compl.mp hj), zero_smul]
        rw [h1, hCc_eq, Finset.sum_pair hab] at h0; exact h0
      have hnotboth : x a ≠ 0 ∨ x b ≠ 0 := by
        by_contra h; push Not at h
        apply hx_ne; ext j
        by_cases hj : j ∈ C
        · exact hx_zero j hj
        · have : j ∈ Cᶜ := Finset.mem_compl.mpr hj
          rw [hCc_eq] at this; rcases Finset.mem_insert.mp this with rfl | hb'
          · exact h.1
          · rw [Finset.mem_singleton.mp hb']; exact h.2
      have hsp_le : ∃ z : Fin 3 → K, Submodule.span K (Set.image w (Cᶜ : Finset (Fin 5))) ≤ Submodule.span K {z} := by
        rcases hnotboth with hxa | hxb
        · refine ⟨w b, Submodule.span_le.mpr ?_⟩
          rintro _ ⟨j, hj, rfl⟩
          have hj' : j ∈ Cᶜ := Finset.mem_coe.mp hj
          rw [hCc_eq] at hj'
          rcases Finset.mem_insert.mp hj' with ha' | hb'
          · rw [ha']
            have hwa : w a = (-(x a)⁻¹ * x b) • w b := by
              have h1 : x a • w a = (-x b) • w b := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hphi0
              calc w a = (x a)⁻¹ • (x a • w a) := by rw [inv_smul_smul₀ hxa]
                _ = (x a)⁻¹ • ((-x b) • w b) := by rw [h1]
                _ = (-(x a)⁻¹ * x b) • w b := by rw [smul_smul]; congr 1; ring
            rw [hwa]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          · rw [Finset.mem_singleton.mp hb']; exact Submodule.subset_span rfl
        · refine ⟨w a, Submodule.span_le.mpr ?_⟩
          rintro _ ⟨j, hj, rfl⟩
          have hj' : j ∈ Cᶜ := Finset.mem_coe.mp hj
          rw [hCc_eq] at hj'
          rcases Finset.mem_insert.mp hj' with ha' | hb'
          · rw [ha']; exact Submodule.subset_span rfl
          · rw [Finset.mem_singleton.mp hb']
            have hwb : w b = (-(x b)⁻¹ * x a) • w a := by
              have h1 : x b • w b = (-x a) • w a := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hphi0
              calc w b = (x b)⁻¹ • (x b • w b) := by rw [inv_smul_smul₀ hxb]
                _ = (x b)⁻¹ • ((-x a) • w a) := by rw [h1]
                _ = (-(x b)⁻¹ * x a) • w a := by rw [smul_smul]; congr 1; ring
            rw [hwb]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      obtain ⟨z, hz⟩ := hsp_le
      refine (Submodule.finrank_mono hz).trans ?_
      by_cases hz0 : z = 0
      · rw [hz0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton hz0]
  -- Apply `buildGale` to `u` (via `Mᵀ`) and `v` (via `M`)!
  have hMT_strict : IsStrictlyFull (fun i => (M i)ᵀ) := isStrictlyFull_transpose_of_isStrictlyFull hstrict
  have hdel_v : ∀ i₀ : Fin 5, ∀ y : Fin 3 → K, (∀ i : Fin 5, i ≠ i₀ → dotProduct (v i) y = 0) → y = 0 :=
    fun i₀ y hy => (strictlyFull_deletion_ker_eq_bot (by omega : 2 ≤ 3) hstrict i₀).1 y fun i hi => by
      ext p; simp only [Matrix.mulVec, dotProduct, hM, Pi.zero_apply]
      have h1 : ∑ q : Fin 3, u i p * v i q * y q = u i p * dotProduct (v i) y := by
        dsimp only [dotProduct]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, hy i hi, mul_zero]
  have hdel_u : ∀ i₀ : Fin 5, ∀ y : Fin 3 → K, (∀ i : Fin 5, i ≠ i₀ → dotProduct (u i) y = 0) → y = 0 :=
    fun i₀ y hy => (strictlyFull_deletion_ker_eq_bot (by omega : 2 ≤ 3) hMT_strict i₀).1 y fun i hi => by
      ext q; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hM, Pi.zero_apply]
      have h1 : ∑ p : Fin 3, u i p * v i q * y p = v i q * dotProduct (u i) y := by
        dsimp only [dotProduct]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, hy i hi, mul_zero]
  obtain ⟨gU, hgU_ne, hgU_bas, hgU_max3, hgU_c3⟩ := buildGale u hu_ne hdel_u
  obtain ⟨gV, hgV_ne, hgV_bas, hgV_max3, hgV_c3⟩ := buildGale v hv_ne hdel_v
  -- Step 3: Extract separating 2-sets `A` (for `gU`) and `B` (for `gV`) with `(A ∩ B).Nonempty`!
  let parU : Fin 5 → Fin 5 → Prop := fun i j => gU i 0 * gU j 1 - gU i 1 * gU j 0 = 0
  let parV : Fin 5 → Fin 5 → Prop := fun i j => gV i 0 * gV j 1 - gV i 1 * gV j 0 = 0
  have hpar_eqv : ∀ (g : Fin 5 → Fin 2 → K), (∀ i, g i ≠ 0) →
      ∀ i j k, (g i 0 * g j 1 - g i 1 * g j 0 = 0) → (g j 0 * g k 1 - g j 1 * g k 0 = 0) →
        g i 0 * g k 1 - g i 1 * g k 0 = 0 := fun g hg i j k h1 h2 => by
    by_cases hj0 : g j 0 = 0
    · have hj1 : g j 1 ≠ 0 := fun h => hg j (funext fun r => by fin_cases r; exact hj0; exact h)
      have hi0 : g i 0 = 0 := (mul_eq_zero.mp (by linear_combination h1 + g i 1 * hj0)).resolve_right hj1
      have hk0 : g k 0 = 0 := (mul_eq_zero.mp (by linear_combination -h2 + g k 1 * hj0)).resolve_left hj1
      simp [hi0, hk0]
    · exact (mul_eq_zero.mp (by linear_combination g k 0 * h1 + g i 0 * h2)).resolve_left hj0
  have hex_AB : ∃ A B : Finset (Fin 5), A.card = 2 ∧ B.card = 2 ∧ (A ∩ B).Nonempty ∧
      (∀ a ∈ A, ∀ c ∉ A, ¬ parU a c) ∧ (∀ b ∈ B, ∀ c ∉ B, ¬ parV b c) := by
    by_cases hU3 : ∃ iU : Fin 5, (Finset.univ.filter fun j => parU iU j).card = 3
    · obtain ⟨iU, hiU⟩ := hU3
      let Cu := Finset.univ.filter fun j => parU iU j
      let A := Cuᶜ
      have hCu_card : Cu.card = 3 := hiU
      have hA_card : A.card = 2 := by
        change Cuᶜ.card = 2
        have := Finset.card_add_card_compl Cu; rw [Fintype.card_fin] at this; omega
      have hA_sep : ∀ a ∈ A, ∀ c ∉ A, ¬ parU a c := fun a ha c hc hac => by
        have hcCu : c ∈ Cu := Finset.notMem_compl.mp hc
        have haCu : a ∈ Cu := Finset.mem_filter.mpr ⟨Finset.mem_univ a,
          hpar_eqv gU hgU_ne iU c a (Finset.mem_filter.mp hcCu).2 (by dsimp only [parU] at hac ⊢; linear_combination -hac)⟩
        exact Finset.mem_compl.mp ha haCu
      by_cases hV3 : ∃ iV : Fin 5, (Finset.univ.filter fun j => parV iV j).card = 3
      · obtain ⟨iV, hiV⟩ := hV3
        let Cv := Finset.univ.filter fun j => parV iV j
        let B := Cvᶜ
        have hCv_card : Cv.card = 3 := hiV
        have hB_card : B.card = 2 := by
          change Cvᶜ.card = 2
          have := Finset.card_add_card_compl Cv; rw [Fintype.card_fin] at this; omega
        have hB_sep : ∀ b ∈ B, ∀ c ∉ B, ¬ parV b c := fun b hb c hc hbc => by
          have hcCv : c ∈ Cv := Finset.notMem_compl.mp hc
          have hbCv : b ∈ Cv := Finset.mem_filter.mpr ⟨Finset.mem_univ b,
            hpar_eqv gV hgV_ne iV c b (Finset.mem_filter.mp hcCv).2 (by dsimp only [parV] at hbc ⊢; linear_combination -hbc)⟩
          exact Finset.mem_compl.mp hb hbCv
        -- Must have `(A ∩ B).Nonempty`, otherwise `B ⊆ Cu` forces a contracting subspace contradicting `hstrict`!
        have hAB_ne : (A ∩ B).Nonempty := by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hB_sub_Cu : B ⊆ Cu := fun j hj => by
            by_contra hnot
            have : j ∈ A ∩ B := Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hnot, hj⟩
            rw [hempty] at this; exact Finset.notMem_empty j this
          have hCu_par : ∀ i ∈ Cu, ∀ j ∈ Cu, parU i j := fun i hi j hj =>
            hpar_eqv gU hgU_ne i iU j (by have h := (Finset.mem_filter.mp hi).2; dsimp only [parU] at h ⊢; linear_combination -h)
              (Finset.mem_filter.mp hj).2
          have hCv_par : ∀ i ∈ Cv, ∀ j ∈ Cv, parV i j := fun i hi j hj =>
            hpar_eqv gV hgV_ne i iV j (by have h := (Finset.mem_filter.mp hi).2; dsimp only [parV] at h ⊢; linear_combination -h)
              (Finset.mem_filter.mp hj).2
          have huA_le1 : Module.finrank K (Submodule.span K (Set.image u (A : Finset (Fin 5)))) ≤ 1 := hgU_c3 Cu hiU hCu_par
          have hvB_le1 : Module.finrank K (Submodule.span K (Set.image v (B : Finset (Fin 5)))) ≤ 1 := hgV_c3 Cv hiV hCv_par
          -- Since `B ⊆ Cu`, `|Cu \ B| = 1`, so `finrank (span (v '' Cu)) ≤ finrank (span (v '' B)) + 1 ≤ 2`!
          have hCuB_card : (Cu \ B).card = 1 := by
            rw [Finset.card_sdiff_of_subset hB_sub_Cu]; omega
          obtain ⟨w0, hw0⟩ := Finset.card_eq_one.mp hCuB_card
          have hCu_eq : Cu = insert w0 B := by
            ext j; simp only [Finset.mem_insert]
            constructor
            · intro hj; by_cases hjB : j ∈ B
              · right; exact hjB
              · left; exact Finset.mem_singleton.mp (hw0 ▸ Finset.mem_sdiff.mpr ⟨hj, hjB⟩)
            · rintro (hj | hjB)
              · rw [hj]; exact (Finset.mem_sdiff.mp (hw0.symm ▸ Finset.mem_singleton_self w0)).1
              · exact hB_sub_Cu hjB
          have hvCu_le2 : Module.finrank K (Submodule.span K (Set.image v (Cu : Finset (Fin 5)))) ≤ 2 := by
            have hsp : Submodule.span K (Set.image v (Cu : Finset (Fin 5))) =
                Submodule.span K {v w0} ⊔ Submodule.span K (Set.image v (B : Finset (Fin 5))) := by
              rw [hCu_eq, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert]
            rw [hsp]
            have hsup := Submodule.finrank_sup_add_finrank_inf_eq
              (Submodule.span K {v w0}) (Submodule.span K (Set.image v (B : Finset (Fin 5))))
            have h1 : Module.finrank K (Submodule.span K {v w0}) = 1 := finrank_span_singleton (hv_ne w0)
            omega
          -- Let `U_0 := {x | ∀ i ∈ Cu, dotProduct (v i) x = 0}`: `1 ≤ dim U_0 ≤ 2` and `imageSpan M U_0 ≤ span (u '' A)` (dim ≤ 1)!
          let eCu : Fin 3 ≃ Cu := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hiU])).symm
          let VCu : Matrix (Fin 3) (Fin 3) K := Matrix.of fun r q => v (eCu r).1 q
          have hVCu_rk : VCu.rank ≤ 2 := by
            rw [← Matrix.rank_transpose]
            have hle : LinearMap.range (Matrix.toLin' VCuᵀ) ≤ Submodule.span K (Set.image v (Cu : Finset (Fin 5))) := by
              rintro _ ⟨x, rfl⟩
              have hsum : VCuᵀ *ᵥ x = ∑ r : Fin 3, x r • v (eCu r).1 := by
                ext q; simp [Matrix.mulVec, dotProduct, VCu, mul_comm]
              change VCuᵀ *ᵥ x ∈ _; rw [hsum]
              exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(eCu r).1, (eCu r).2, rfl⟩)
            exact (Submodule.finrank_mono hle).trans hvCu_le2
          let U0 : Submodule K (Fin 3 → K) := LinearMap.ker (Matrix.toLin' VCu)
          have hU0_pos : 1 ≤ Module.finrank K U0 := by
            have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' VCu)
            rw [Module.finrank_pi, Fintype.card_fin] at h
            change VCu.rank + Module.finrank K U0 = 3 at h; omega
          have hU0_ne_bot : U0 ≠ ⊥ := fun h => by rw [h, finrank_bot] at hU0_pos; omega
          have hU0_ne_top : U0 ≠ ⊤ := fun h => by
            have h0 : VCu = 0 := by
              ext r q
              have hx : Pi.single q (1 : K) ∈ U0 := by rw [h]; trivial
              have := congrFun (LinearMap.mem_ker.mp hx) r
              simpa [Matrix.toLin'_apply, Matrix.mulVec_single] using this
            exact hv_ne (eCu 0).1 (funext fun q => congrFun (congrFun h0 0) q)
          have himg_le : imageSpan M U0 ≤ Submodule.span K (Set.image u (A : Finset (Fin 5))) := by
            unfold imageSpan; rw [iSup_le_iff]; intro i
            rintro _ ⟨x, hx, rfl⟩
            change M i *ᵥ x ∈ _
            have hMx : M i *ᵥ x = (dotProduct (v i) x) • u i := by
              ext p; simp only [Matrix.mulVec, dotProduct, hM, Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hMx]
            by_cases hi : i ∈ Cu
            · have hdot : dotProduct (v i) x = 0 := by
                have := congrFun (LinearMap.mem_ker.mp hx) (eCu.symm ⟨i, hi⟩)
                simpa [Matrix.toLin'_apply, Matrix.mulVec, VCu] using this
              rw [hdot, zero_smul]; exact Submodule.zero_mem _
            · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_compl.mpr hi, rfl⟩)
          have hlt := hstrict.2 U0 hU0_ne_bot hU0_ne_top
          have hle := (Submodule.finrank_mono himg_le).trans huA_le1
          omega
        exact ⟨A, B, hA_card, hB_card, hAB_ne, hA_sep, hB_sep⟩
      · -- `gV` has NO parallel class of size 3 → `exists_sep2_intersecting` finds `B` intersecting `A`!
        push Not at hV3
        have hVmax2 : ∀ i : Fin 5, ∀ S : Finset (Fin 5), (∀ j ∈ S, gV i 0 * gV j 1 - gV i 1 * gV j 0 = 0) → S.card ≤ 2 := fun i S hS => by
          have hle1 : S.card ≤ (Finset.univ.filter fun j => parV i j).card :=
            Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hS j hj⟩
          have h1 : (Finset.univ.filter fun j => parV i j).card ≤ 3 := hgV_max3 i
          have h2 : (Finset.univ.filter fun j => parV i j).card ≠ 3 := hV3 i
          omega
        obtain ⟨B, hB_card, hBA, hB_sep⟩ := exists_sep2_intersecting hgV_ne hVmax2 A hA_card
        exact ⟨A, B, hA_card, hB_card, by rwa [Finset.inter_comm], hA_sep, hB_sep⟩
    · -- `gU` has NO parallel class of size 3! First find ANY separating 2-set `B` of `gV`, then `A` intersecting `B`!
      push Not at hU3
      have hUmax2 : ∀ i : Fin 5, ∀ S : Finset (Fin 5), (∀ j ∈ S, gU i 0 * gU j 1 - gU i 1 * gU j 0 = 0) → S.card ≤ 2 := fun i S hS => by
        have hle1 : S.card ≤ (Finset.univ.filter fun j => parU i j).card :=
          Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hS j hj⟩
        have h1 : (Finset.univ.filter fun j => parU i j).card ≤ 3 := hgU_max3 i
        have h2 : (Finset.univ.filter fun j => parU i j).card ≠ 3 := hU3 i
        omega
      have hex_B : ∃ B : Finset (Fin 5), B.card = 2 ∧ ∀ b ∈ B, ∀ c ∉ B, ¬ parV b c := by
        by_cases hV3 : ∃ iV : Fin 5, (Finset.univ.filter fun j => parV iV j).card = 3
        · obtain ⟨iV, hiV⟩ := hV3
          let Cv := Finset.univ.filter fun j => parV iV j
          have hCv_card : Cv.card = 3 := hiV
          refine ⟨Cvᶜ, by have := Finset.card_add_card_compl Cv; rw [Fintype.card_fin] at this; omega,
            fun b hb c hc hbc => ?_⟩
          have hcCv : c ∈ Cv := Finset.notMem_compl.mp hc
          have hbCv : b ∈ Cv := Finset.mem_filter.mpr ⟨Finset.mem_univ b,
            hpar_eqv gV hgV_ne iV c b (Finset.mem_filter.mp hcCv).2 (by dsimp only [parV] at hbc ⊢; linear_combination -hbc)⟩
          exact Finset.mem_compl.mp hb hbCv
        · push Not at hV3
          have hVmax2 : ∀ i : Fin 5, ∀ S : Finset (Fin 5), (∀ j ∈ S, gV i 0 * gV j 1 - gV i 1 * gV j 0 = 0) → S.card ≤ 2 := fun i S hS => by
            have hle1 : S.card ≤ (Finset.univ.filter fun j => parV i j).card :=
              Finset.card_le_card fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hS j hj⟩
            have h1 : (Finset.univ.filter fun j => parV i j).card ≤ 3 := hgV_max3 i
            have h2 : (Finset.univ.filter fun j => parV i j).card ≠ 3 := hV3 i
            omega
          obtain ⟨B, hB_card, _, hB_sep⟩ := exists_sep2_intersecting hgV_ne hVmax2 ({0, 1} : Finset (Fin 5)) (by simp)
          exact ⟨B, hB_card, hB_sep⟩
      obtain ⟨B, hB_card, hB_sep⟩ := hex_B
      obtain ⟨A, hA_card, hAB, hA_sep⟩ := exists_sep2_intersecting hgU_ne hUmax2 B hB_card
      exact ⟨A, B, hA_card, hB_card, hAB, hA_sep, hB_sep⟩
  obtain ⟨A, B, hA_card, hB_card, hAB_ne, hA_sep, hB_sep⟩ := hex_AB
  -- Step 4: Relabel `Fin 5` via `σ : Fin 5 ≃ Fin 5` and invoke `rank1_entropy_DB_ge`!
  by_cases hAB_eq : A = B
  · -- **Case A (`A = B`):** map `A ↦ {0, 1}`, `Aᶜ ↦ {2, 3, 4}` and apply uniform `1/6` weights (`C = 8 > 3√6`)!
    obtain ⟨a0, a1, ha01, hA_eq⟩ := Finset.card_eq_two.mp hA_card
    have hAc_card : Aᶜ.card = 3 := by have := Finset.card_add_card_compl A; rw [Fintype.card_fin] at this; omega
    let eAc : Fin 3 ≃ (Aᶜ : Finset (Fin 5)) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAc_card])).symm
    let fσ : Fin 5 → Fin 5 := ![a0, a1, (eAc 0).1, (eAc 1).1, (eAc 2).1]
    have hfσ_inj : Function.Injective fσ := by
      intro x y h
      have hAc_ne : ∀ r : Fin 3, (eAc r).1 ≠ a0 ∧ (eAc r).1 ≠ a1 := fun r =>
        ⟨fun heq => Finset.mem_compl.mp (eAc r).2 (by rw [heq, hA_eq]; simp),
         fun heq => Finset.mem_compl.mp (eAc r).2 (by rw [heq, hA_eq]; simp)⟩
      fin_cases x <;> fin_cases y <;> simp only [fσ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h <;>
        first
        | rfl
        | exact absurd h ha01
        | exact absurd h.symm ha01
        | exact absurd h.symm (hAc_ne _).1
        | exact absurd h.symm (hAc_ne _).2
        | exact absurd h (hAc_ne _).1
        | exact absurd h (hAc_ne _).2
        | (have h1 := eAc.injective (Subtype.ext h); simp at h1)
    let σ : Fin 5 ≃ Fin 5 := Equiv.ofBijective fσ (Finite.injective_iff_bijective.mp hfσ_inj)
    have hσ0 : σ 0 ∈ A := by simp [σ, fσ, hA_eq]
    have hσ1 : σ 1 ∈ A := by simp [σ, fσ, hA_eq]
    have hσ2 : σ 2 ∉ A := Finset.mem_compl.mp (eAc 0).2
    have hσ3 : σ 3 ∉ A := Finset.mem_compl.mp (eAc 1).2
    have hσ4 : σ 4 ∉ A := Finset.mem_compl.mp (eAc 2).2
    have hdet_ok : ∀ (w : Fin 5 → Fin 3 → K) (g : Fin 5 → Fin 2 → K),
        (∀ (I : Fin 3 ↪o Fin 5) (a b : Fin 5), a ≠ b → (∀ r : Fin 3, I r ≠ a) → (∀ r : Fin 3, I r ≠ b) →
          g a 0 * g b 1 - g a 1 * g b 0 ≠ 0 → (Matrix.of fun r c : Fin 3 => w (I r) c).det ≠ 0) →
        (∀ a ∈ A, ∀ c ∉ A, g a 0 * g c 1 - g a 1 * g c 0 ≠ 0) →
        ∀ s : Fin 6, (Matrix.of fun r c : Fin 3 => w (σ (bases01 s r)) c).det ≠ 0 := by
      intro w g hbas hsep s
      -- The image of `σ ∘ bases01 s` is `{σ a, σ b}ᶜ` for explicit `(a, b) ∈ {0, 1} × {2, 3, 4}`!
      have hex_ab : ∃ a b : Fin 5, σ a ∈ A ∧ σ b ∉ A ∧ (∀ r : Fin 3, bases01 s r ≠ a) ∧ (∀ r : Fin 3, bases01 s r ≠ b) := by
        fin_cases s
        · exact ⟨0, 2, hσ0, hσ2, fun r => by fin_cases r <;> simp [bases01], fun r => by fin_cases r <;> simp [bases01]⟩
        · exact ⟨0, 3, hσ0, hσ3, fun r => by fin_cases r <;> simp [bases01], fun r => by fin_cases r <;> simp [bases01]⟩
        · exact ⟨0, 4, hσ0, hσ4, fun r => by fin_cases r <;> simp [bases01], fun r => by fin_cases r <;> simp [bases01]⟩
        · exact ⟨1, 2, hσ1, hσ2, fun r => by fin_cases r <;> simp [bases01], fun r => by fin_cases r <;> simp [bases01]⟩
        · exact ⟨1, 3, hσ1, hσ3, fun r => by fin_cases r <;> simp [bases01], fun r => by fin_cases r <;> simp [bases01]⟩
        · exact ⟨1, 4, hσ1, hσ4, fun r => by fin_cases r <;> simp [bases01], fun r => by fin_cases r <;> simp [bases01]⟩
      obtain ⟨a, b, haA, hbA, hra, hrb⟩ := hex_ab
      let S_img : Finset (Fin 5) := Finset.univ.image fun r : Fin 3 => σ (bases01 s r)
      have hS_card : S_img.card = 3 := by
        change (Finset.univ.image (σ ∘ bases01 s)).card = 3
        rw [Finset.card_image_of_injective _ (σ.injective.comp (bases01 s).injective), Finset.card_univ, Fintype.card_fin]
      let I_ord : Fin 3 ↪o Fin 5 := S_img.orderEmbOfFin hS_card
      have hord_ne : (Matrix.of fun r c : Fin 3 => w (I_ord r) c).det ≠ 0 :=
        hbas I_ord (σ a) (σ b) (fun h => hbA (h ▸ haA))
          (fun r hr => by
            have hmem_set : σ a ∈ (S_img : Set (Fin 5)) := by
              rw [← Finset.range_orderEmbOfFin S_img hS_card]; exact ⟨r, hr⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem_set) with ⟨r', _, hr'⟩
            exact hra r' (σ.injective hr'))
          (fun r hr => by
            have hmem_set : σ b ∈ (S_img : Set (Fin 5)) := by
              rw [← Finset.range_orderEmbOfFin S_img hS_card]; exact ⟨r, hr⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem_set) with ⟨r', _, hr'⟩
            exact hrb r' (σ.injective hr'))
          (hsep (σ a) haA (σ b) hbA)
      -- Row-permute `Matrix.of fun r c => w (σ (bases01 s r)) c` into `Matrix.of fun r c => w (I_ord r) c`!
      have hmem_range : ∀ r : Fin 3, ∃ r' : Fin 3, I_ord r' = σ (bases01 s r) := fun r => by
        have hmem : σ (bases01 s r) ∈ (S_img : Set (Fin 5)) := Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
        rw [← Finset.range_orderEmbOfFin S_img hS_card] at hmem; exact hmem
      let τ : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective (fun r => Classical.choose (hmem_range r))
          (Finite.injective_iff_bijective.mp fun r1 r2 h => (bases01 s).injective (σ.injective (by
            rw [← Classical.choose_spec (hmem_range r1), ← Classical.choose_spec (hmem_range r2), h])))
      have hsub : (Matrix.of fun r c : Fin 3 => w (σ (bases01 s r)) c) =
          (Matrix.of fun r c : Fin 3 => w (I_ord r) c).submatrix τ id := by
        ext r c; simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
        exact congrArg (fun idx => w idx c) (Classical.choose_spec (hmem_range r)).symm
      rw [hsub, Matrix.det_permute]
      refine mul_ne_zero ?_ hord_ne
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    have hm0 : (∑ s ∈ Finset.univ.filter (fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 0), (1 / 6 : ℝ)) = 1 / 2 := by
      have h : (Finset.univ.filter fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 0) = {3, 4, 5} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        fin_cases s <;> simp [bases01, exists_fin3_iff]
      rw [h]; norm_num
    have hm1 : (∑ s ∈ Finset.univ.filter (fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 1), (1 / 6 : ℝ)) = 1 / 2 := by
      have h : (Finset.univ.filter fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 1) = {0, 1, 2} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        fin_cases s <;> simp [bases01, exists_fin3_iff]
      rw [h]; norm_num
    have hm2 : (∑ s ∈ Finset.univ.filter (fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 2), (1 / 6 : ℝ)) = 2 / 3 := by
      have h : (Finset.univ.filter fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 2) = {1, 2, 4, 5} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        fin_cases s <;> simp [bases01, exists_fin3_iff]
      rw [h]; norm_num
    have hm3 : (∑ s ∈ Finset.univ.filter (fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 3), (1 / 6 : ℝ)) = 2 / 3 := by
      have h : (Finset.univ.filter fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 3) = {0, 2, 3, 5} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        fin_cases s <;> simp [bases01, exists_fin3_iff]
      rw [h]; norm_num
    have hm4 : (∑ s ∈ Finset.univ.filter (fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 4), (1 / 6 : ℝ)) = 2 / 3 := by
      have h : (Finset.univ.filter fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 4) = {0, 1, 3, 4} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        fin_cases s <;> simp [bases01, exists_fin3_iff]
      rw [h]; norm_num
    have hMσ_full : IsFull (M ∘ σ) := (isStrictlyFull_comp_equiv hstrict σ).1
    have hbound := rank1_entropy_DB_ge (u := u ∘ σ) (v := v ∘ σ) (M := M ∘ σ)
      (fun i p q => hM (σ i) p q) hMσ_full bases01 bases01 bases01_injective bases01_injective
      (fun _ => (1 / 6 : ℝ)) (fun _ => (1 / 6 : ℝ))
      (fun _ => by norm_num) (by norm_num) (fun _ => by norm_num) (by norm_num)
      (hdet_ok u gU hgU_bas hA_sep) (hdet_ok v gV hgV_bas (hAB_eq ▸ hB_sep))
      (fun | 0 => by rw [hm0]; norm_num | 1 => by rw [hm1]; norm_num | 2 => by rw [hm2]; norm_num
           | 3 => by rw [hm3]; norm_num | 4 => by rw [hm4]; norm_num)
      (fun _ => rfl)
    rw [DB_comp_equiv] at hbound
    have hC8 : (∏ _s : Fin 6, ((1 / 6 : ℝ)) ^ (-(1 / 6 : ℝ))) *
        (∏ _t : Fin 6, ((1 / 6 : ℝ)) ^ (-(1 / 6 : ℝ))) *
        (∏ i : Fin 5, (∑ s ∈ Finset.univ.filter (fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = i), (1 / 6 : ℝ)) ^
          (∑ s ∈ Finset.univ.filter (fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = i), (1 / 6 : ℝ))) = 8 := by
      have hp6 : (∏ _s : Fin 6, ((1 / 6 : ℝ)) ^ (-(1 / 6 : ℝ))) = 6 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 6)]
        norm_num
      rw [hp6, Fin.prod_univ_five, hm0, hm1, hm2, hm3, hm4]
      have h12 : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) = 1 / 2 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
      have h23 : ((2 / 3 : ℝ) ^ (2 / 3 : ℝ)) * ((2 / 3 : ℝ) ^ (2 / 3 : ℝ)) * ((2 / 3 : ℝ) ^ (2 / 3 : ℝ)) = 4 / 9 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2 / 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2 / 3)]
        norm_num
      calc 6 * 6 * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ (2 / 3 : ℝ) *
              (2 / 3 : ℝ) ^ (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (2 / 3 : ℝ))
          = 36 * (((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) *
              ((2 / 3 : ℝ) ^ (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (2 / 3 : ℝ))) := by ring
        _ = 36 * ((1 / 2 : ℝ) * (4 / 9 : ℝ)) := by rw [h12, h23]
        _ = 8 := by norm_num
    rw [hC8] at hbound
    have hlt : 3 * Real.sqrt 6 ≤ 8 := by
      have hsq : (3 * Real.sqrt 6) ^ 2 ≤ (8 : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 6]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hlt) (by norm_num)) hbound
  · -- **Case B (`|A ∩ B| = 1`):** map `A ∩ B ↦ {0}`, `A \ B ↦ {1}`, `B \ A ↦ {2}`, `(A ∪ B)ᶜ ↦ {3, 4}`!
    have hAB_le1 : (A ∩ B).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := B))
      have heq1 : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have heq2 : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hAB_eq (heq1.symm.trans heq2)
    have hAB_card1 : (A ∩ B).card = 1 := by
      have := Finset.card_pos.mpr hAB_ne; omega
    obtain ⟨c0, hc0⟩ := Finset.card_eq_one.mp hAB_card1
    have hA_diff : (A \ B).card = 1 := by
      have := Finset.card_sdiff_add_card_inter A B; omega
    have hB_diff : (B \ A).card = 1 := by
      have := Finset.card_sdiff_add_card_inter B A; rw [Finset.inter_comm] at this; omega
    obtain ⟨c1, hc1⟩ := Finset.card_eq_one.mp hA_diff
    obtain ⟨c2, hc2⟩ := Finset.card_eq_one.mp hB_diff
    have hAB_u_card : (A ∪ B).card = 3 := by
      have := Finset.card_union_add_card_inter A B; omega
    have hAB_c_card : (A ∪ B)ᶜ.card = 2 := by
      have := Finset.card_add_card_compl (A ∪ B); rw [Fintype.card_fin] at this; omega
    obtain ⟨c3, c4, hc34, hABc_eq⟩ := Finset.card_eq_two.mp hAB_c_card
    have hc0A : c0 ∈ A := (Finset.mem_inter.mp (hc0.symm ▸ Finset.mem_singleton_self c0)).1
    have hc0B : c0 ∈ B := (Finset.mem_inter.mp (hc0.symm ▸ Finset.mem_singleton_self c0)).2
    have hc1A : c1 ∈ A := (Finset.mem_sdiff.mp (hc1.symm ▸ Finset.mem_singleton_self c1)).1
    have hc1nB : c1 ∉ B := (Finset.mem_sdiff.mp (hc1.symm ▸ Finset.mem_singleton_self c1)).2
    have hc2B : c2 ∈ B := (Finset.mem_sdiff.mp (hc2.symm ▸ Finset.mem_singleton_self c2)).1
    have hc2nA : c2 ∉ A := (Finset.mem_sdiff.mp (hc2.symm ▸ Finset.mem_singleton_self c2)).2
    have hc3nU : c3 ∉ A ∪ B := Finset.mem_compl.mp (by rw [hABc_eq]; simp)
    have hc4nU : c4 ∉ A ∪ B := Finset.mem_compl.mp (by rw [hABc_eq]; simp)
    have hc3nA : c3 ∉ A := fun h => hc3nU (Finset.mem_union_left B h)
    have hc3nB : c3 ∉ B := fun h => hc3nU (Finset.mem_union_right A h)
    have hc4nA : c4 ∉ A := fun h => hc4nU (Finset.mem_union_left B h)
    have hc4nB : c4 ∉ B := fun h => hc4nU (Finset.mem_union_right A h)
    let fσ : Fin 5 → Fin 5 := ![c0, c1, c2, c3, c4]
    have hfσ_inj : Function.Injective fσ := by
      intro x y h
      fin_cases x <;> fin_cases y <;> simp [fσ] at h <;>
        first
        | rfl
        | (rw [h] at hc0B; exact absurd hc0B hc1nB)
        | (rw [← h] at hc0B; exact absurd hc0B hc1nB)
        | (rw [h] at hc0A; exact absurd hc0A hc2nA)
        | (rw [← h] at hc0A; exact absurd hc0A hc2nA)
        | (rw [h] at hc0A; exact absurd hc0A hc3nA)
        | (rw [← h] at hc0A; exact absurd hc0A hc3nA)
        | (rw [h] at hc0A; exact absurd hc0A hc4nA)
        | (rw [← h] at hc0A; exact absurd hc0A hc4nA)
        | (rw [h] at hc1A; exact absurd hc1A hc2nA)
        | (rw [← h] at hc1A; exact absurd hc1A hc2nA)
        | (rw [h] at hc1A; exact absurd hc1A hc3nA)
        | (rw [← h] at hc1A; exact absurd hc1A hc3nA)
        | (rw [h] at hc1A; exact absurd hc1A hc4nA)
        | (rw [← h] at hc1A; exact absurd hc1A hc4nA)
        | (rw [h] at hc2B; exact absurd hc2B hc3nB)
        | (rw [← h] at hc2B; exact absurd hc2B hc3nB)
        | (rw [h] at hc2B; exact absurd hc2B hc4nB)
        | (rw [← h] at hc2B; exact absurd hc2B hc4nB)
        | exact absurd h hc34
        | exact absurd h.symm hc34
    let σ : Fin 5 ≃ Fin 5 := Equiv.ofBijective fσ (Finite.injective_iff_bijective.mp hfσ_inj)
    have hdet_gen : ∀ (w : Fin 5 → Fin 3 → K) (g : Fin 5 → Fin 2 → K) (S : Finset (Fin 5))
        (bas : Fin 6 → (Fin 3 ↪o Fin 5)),
        (∀ (I : Fin 3 ↪o Fin 5) (a b : Fin 5), a ≠ b → (∀ r : Fin 3, I r ≠ a) → (∀ r : Fin 3, I r ≠ b) →
          g a 0 * g b 1 - g a 1 * g b 0 ≠ 0 → (Matrix.of fun r c : Fin 3 => w (I r) c).det ≠ 0) →
        (∀ a ∈ S, ∀ c ∉ S, g a 0 * g c 1 - g a 1 * g c 0 ≠ 0) →
        (∀ s : Fin 6, ∃ a b : Fin 5, σ a ∈ S ∧ σ b ∉ S ∧ (∀ r : Fin 3, bas s r ≠ a) ∧ (∀ r : Fin 3, bas s r ≠ b)) →
        ∀ s : Fin 6, (Matrix.of fun r c : Fin 3 => w (σ (bas s r)) c).det ≠ 0 := by
      intro w g S bas hbas hsep hex_ab s
      obtain ⟨a, b, haS, hbS, hra, hrb⟩ := hex_ab s
      let S_img : Finset (Fin 5) := Finset.univ.image fun r : Fin 3 => σ (bas s r)
      have hS_card : S_img.card = 3 := by
        change (Finset.univ.image (σ ∘ bas s)).card = 3
        rw [Finset.card_image_of_injective _ (σ.injective.comp (bas s).injective), Finset.card_univ, Fintype.card_fin]
      let I_ord : Fin 3 ↪o Fin 5 := S_img.orderEmbOfFin hS_card
      have hord_ne : (Matrix.of fun r c : Fin 3 => w (I_ord r) c).det ≠ 0 :=
        hbas I_ord (σ a) (σ b) (fun h => hbS (h ▸ haS))
          (fun r hr => by
            have hmem_set : σ a ∈ (S_img : Set (Fin 5)) := by
              rw [← Finset.range_orderEmbOfFin S_img hS_card]; exact ⟨r, hr⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem_set) with ⟨r', _, hr'⟩
            exact hra r' (σ.injective hr'))
          (fun r hr => by
            have hmem_set : σ b ∈ (S_img : Set (Fin 5)) := by
              rw [← Finset.range_orderEmbOfFin S_img hS_card]; exact ⟨r, hr⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem_set) with ⟨r', _, hr'⟩
            exact hrb r' (σ.injective hr'))
          (hsep (σ a) haS (σ b) hbS)
      have hmem_range : ∀ r : Fin 3, ∃ r' : Fin 3, I_ord r' = σ (bas s r) := fun r => by
        have hmem : σ (bas s r) ∈ (S_img : Set (Fin 5)) := Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
        rw [← Finset.range_orderEmbOfFin S_img hS_card] at hmem; exact hmem
      let τ : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective (fun r => Classical.choose (hmem_range r))
          (Finite.injective_iff_bijective.mp fun r1 r2 h => (bas s).injective (σ.injective (by
            rw [← Classical.choose_spec (hmem_range r1), ← Classical.choose_spec (hmem_range r2), h])))
      have hsub : (Matrix.of fun r c : Fin 3 => w (σ (bas s r)) c) =
          (Matrix.of fun r c : Fin 3 => w (I_ord r) c).submatrix τ id := by
        ext r c; simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
        exact congrArg (fun idx => w idx c) (Classical.choose_spec (hmem_range r)).symm
      rw [hsub, Matrix.det_permute]
      refine mul_ne_zero ?_ hord_ne
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    let μw : Fin 6 → ℝ := ![(1 / 4 : ℝ), 1 / 8, 1 / 8, 1 / 4, 1 / 8, 1 / 8]
    have hμw_pos : ∀ s : Fin 6, 0 < μw s := fun s => by fin_cases s <;> norm_num [μw]
    have hμw_sum : ∑ s : Fin 6, μw s = 1 := by simp [Fin.sum_univ_six, μw]; norm_num
    have hMσ_full : IsFull (M ∘ σ) := (isStrictlyFull_comp_equiv hstrict σ).1
    have hdetU_ok : ∀ s : Fin 6, (Matrix.of fun r c : Fin 3 => u (σ (bases01 s r)) c).det ≠ 0 :=
      hdet_gen u gU A bases01 hgU_bas hA_sep fun s => by
        fin_cases s
        · exact ⟨0, 2, hc0A, hc2nA, fun r => by fin_cases r <;> simp [bases01], fun r => by fin_cases r <;> simp [bases01]⟩
        · exact ⟨0, 3, hc0A, hc3nA, fun r => by fin_cases r <;> simp [bases01], fun r => by fin_cases r <;> simp [bases01]⟩
        · exact ⟨0, 4, hc0A, hc4nA, fun r => by fin_cases r <;> simp [bases01], fun r => by fin_cases r <;> simp [bases01]⟩
        · exact ⟨1, 2, hc1A, hc2nA, fun r => by fin_cases r <;> simp [bases01], fun r => by fin_cases r <;> simp [bases01]⟩
        · exact ⟨1, 3, hc1A, hc3nA, fun r => by fin_cases r <;> simp [bases01], fun r => by fin_cases r <;> simp [bases01]⟩
        · exact ⟨1, 4, hc1A, hc4nA, fun r => by fin_cases r <;> simp [bases01], fun r => by fin_cases r <;> simp [bases01]⟩
    have hdetV_ok : ∀ t : Fin 6, (Matrix.of fun r c : Fin 3 => v (σ (bases02 t r)) c).det ≠ 0 :=
      hdet_gen v gV B bases02 hgV_bas hB_sep fun t => by
        fin_cases t
        · exact ⟨0, 1, hc0B, hc1nB, fun r => by fin_cases r <;> simp [bases02], fun r => by fin_cases r <;> simp [bases02]⟩
        · exact ⟨0, 3, hc0B, hc3nB, fun r => by fin_cases r <;> simp [bases02], fun r => by fin_cases r <;> simp [bases02]⟩
        · exact ⟨0, 4, hc0B, hc4nB, fun r => by fin_cases r <;> simp [bases02], fun r => by fin_cases r <;> simp [bases02]⟩
        · exact ⟨2, 1, hc2B, hc1nB, fun r => by fin_cases r <;> simp [bases02], fun r => by fin_cases r <;> simp [bases02]⟩
        · exact ⟨2, 3, hc2B, hc3nB, fun r => by fin_cases r <;> simp [bases02], fun r => by fin_cases r <;> simp [bases02]⟩
        · exact ⟨2, 4, hc2B, hc4nB, fun r => by fin_cases r <;> simp [bases02], fun r => by fin_cases r <;> simp [bases02]⟩
    -- Exact marginals of `bases01` and `bases02` under `μw`: `(1/2, 1/2, 1/2, 3/4, 3/4)`!
    have hmU0 : (∑ s ∈ Finset.univ.filter (fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 0), μw s) = 1 / 2 := by
      have h : (Finset.univ.filter fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 0) = {3, 4, 5} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        fin_cases s <;> simp [bases01, exists_fin3_iff]
      rw [h]; simp [μw]; norm_num
    have hmU1 : (∑ s ∈ Finset.univ.filter (fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 1), μw s) = 1 / 2 := by
      have h : (Finset.univ.filter fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 1) = {0, 1, 2} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        fin_cases s <;> simp [bases01, exists_fin3_iff]
      rw [h]; simp [μw]; norm_num
    have hmU2 : (∑ s ∈ Finset.univ.filter (fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 2), μw s) = 1 / 2 := by
      have h : (Finset.univ.filter fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 2) = {1, 2, 4, 5} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        fin_cases s <;> simp [bases01, exists_fin3_iff]
      rw [h]; simp [μw]; norm_num
    have hmU3 : (∑ s ∈ Finset.univ.filter (fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 3), μw s) = 3 / 4 := by
      have h : (Finset.univ.filter fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 3) = {0, 2, 3, 5} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        fin_cases s <;> simp [bases01, exists_fin3_iff]
      rw [h]; simp [μw]; norm_num
    have hmU4 : (∑ s ∈ Finset.univ.filter (fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 4), μw s) = 3 / 4 := by
      have h : (Finset.univ.filter fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = 4) = {0, 1, 3, 4} := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        fin_cases s <;> simp [bases01, exists_fin3_iff]
      rw [h]; simp [μw]; norm_num
    have hmV0 : (∑ t ∈ Finset.univ.filter (fun t : Fin 6 => ∃ a : Fin 3, bases02 t a = 0), μw t) = 1 / 2 := by
      have h : (Finset.univ.filter fun t : Fin 6 => ∃ a : Fin 3, bases02 t a = 0) = {3, 4, 5} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        fin_cases t <;> simp [bases02, exists_fin3_iff]
      rw [h]; simp [μw]; norm_num
    have hmV1 : (∑ t ∈ Finset.univ.filter (fun t : Fin 6 => ∃ a : Fin 3, bases02 t a = 1), μw t) = 1 / 2 := by
      have h : (Finset.univ.filter fun t : Fin 6 => ∃ a : Fin 3, bases02 t a = 1) = {1, 2, 4, 5} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        fin_cases t <;> simp [bases02, exists_fin3_iff]
      rw [h]; simp [μw]; norm_num
    have hmV2 : (∑ t ∈ Finset.univ.filter (fun t : Fin 6 => ∃ a : Fin 3, bases02 t a = 2), μw t) = 1 / 2 := by
      have h : (Finset.univ.filter fun t : Fin 6 => ∃ a : Fin 3, bases02 t a = 2) = {0, 1, 2} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        fin_cases t <;> simp [bases02, exists_fin3_iff]
      rw [h]; simp [μw]; norm_num
    have hmV3 : (∑ t ∈ Finset.univ.filter (fun t : Fin 6 => ∃ a : Fin 3, bases02 t a = 3), μw t) = 3 / 4 := by
      have h : (Finset.univ.filter fun t : Fin 6 => ∃ a : Fin 3, bases02 t a = 3) = {0, 2, 3, 5} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        fin_cases t <;> simp [bases02, exists_fin3_iff]
      rw [h]; simp [μw]; norm_num
    have hmV4 : (∑ t ∈ Finset.univ.filter (fun t : Fin 6 => ∃ a : Fin 3, bases02 t a = 4), μw t) = 3 / 4 := by
      have h : (Finset.univ.filter fun t : Fin 6 => ∃ a : Fin 3, bases02 t a = 4) = {0, 1, 3, 4} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        fin_cases t <;> simp [bases02, exists_fin3_iff]
      rw [h]; simp [μw]; norm_num
    have hbound := rank1_entropy_DB_ge (u := u ∘ σ) (v := v ∘ σ) (M := M ∘ σ)
      (fun i p q => hM (σ i) p q) hMσ_full bases01 bases02 bases01_injective bases02_injective
      μw μw hμw_pos hμw_sum hμw_pos hμw_sum hdetU_ok hdetV_ok
      (fun | 0 => by rw [hmU0]; norm_num | 1 => by rw [hmU1]; norm_num | 2 => by rw [hmU2]; norm_num
           | 3 => by rw [hmU3]; norm_num | 4 => by rw [hmU4]; norm_num)
      (fun | 0 => by rw [hmU0, hmV0] | 1 => by rw [hmU1, hmV1] | 2 => by rw [hmU2, hmV2]
           | 3 => by rw [hmU3, hmV3] | 4 => by rw [hmU4, hmV4])
    rw [DB_comp_equiv] at hbound
    -- Compute `C = 2^(5/2) * 2^(5/2) * (1/2)^(3/2) * (3/4)^(3/2) = 3 * √6`!
    have hC_eq : (∏ s : Fin 6, (μw s) ^ (-μw s)) * (∏ t : Fin 6, (μw t) ^ (-μw t)) *
        (∏ i : Fin 5, (∑ s ∈ Finset.univ.filter (fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = i), μw s) ^
          (∑ s ∈ Finset.univ.filter (fun s : Fin 6 => ∃ a : Fin 3, bases01 s a = i), μw s)) =
        3 * Real.sqrt 6 := by
      have hprod_μ : (∏ s : Fin 6, (μw s) ^ (-μw s)) = (2 : ℝ) ^ ((5 : ℝ) / 2) := by
        rw [Fin.prod_univ_six]; dsimp only [μw]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
        have h8 : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) := by
          rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
        rw [h4, h8]
        simp_rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        simp_rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; norm_num
      rw [hprod_μ, Fin.prod_univ_five, hmU0, hmU1, hmU2, hmU3, hmU4]
      have h12 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) =
          (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2),
          show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by
            rw [show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; norm_num
      have h34 : (3 / 4 : ℝ) ^ (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (3 / 4 : ℝ) =
          (3 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (-3 : ℝ) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 4),
          show (3 / 4 : ℝ) + 3 / 4 = 3 / 2 by norm_num,
          Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 4),
          div_eq_mul_inv,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        congr 2; norm_num
      have hLHS : (2 : ℝ) ^ ((5 : ℝ) / 2) * (2 : ℝ) ^ ((5 : ℝ) / 2) *
          ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) *
            (3 / 4 : ℝ) ^ (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (3 / 4 : ℝ)) =
          (2 : ℝ) ^ ((1 : ℝ) / 2) * (3 : ℝ) ^ ((3 : ℝ) / 2) := by
        calc (2 : ℝ) ^ ((5 : ℝ) / 2) * (2 : ℝ) ^ ((5 : ℝ) / 2) *
              ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) *
                (3 / 4 : ℝ) ^ (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (3 / 4 : ℝ))
            = (2 : ℝ) ^ ((5 : ℝ) / 2) * (2 : ℝ) ^ ((5 : ℝ) / 2) *
              (((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ)) *
                ((3 / 4 : ℝ) ^ (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ (3 / 4 : ℝ))) := by ring
          _ = ((2 : ℝ) ^ ((5 : ℝ) / 2) * (2 : ℝ) ^ ((5 : ℝ) / 2) * (2 : ℝ) ^ (-(3 : ℝ) / 2) * (2 : ℝ) ^ (-3 : ℝ)) *
              (3 : ℝ) ^ ((3 : ℝ) / 2) := by rw [h12, h34]; ring
          _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * (3 : ℝ) ^ ((3 : ℝ) / 2) := by
              congr 1
              simp_rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; norm_num
      rw [hLHS]
      have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 2) * (3 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (3 * Real.sqrt 6) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
          rpow_pow_nat (by norm_num : (0 : ℝ) ≤ 2), rpow_pow_nat (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
    rwa [hC_eq] at hbound

end Pattern11111

/-! ### Section 5: Master Assembly — Exact Dimension-3 Strictly-Full Minimum (`dim3_strictlyFull_DB_ge_g3`) -/

section Dim3Master

variable {K : Type} [Field K] [NumberField K]

/-- **Exact Dimension-3 Strictly-Full Minimum (Theorem B', Complete Resolution for `D = 3`)**:
Over EVERY number field `K` and for EVERY strictly full tuple `M : ι → Matrix (Fin 3) (Fin 3) K`,
$$DB(M) \ge g(3) = \frac{1}{2}\log\frac{27}{4} = \log 4 - \frac{3}{2}\log\frac{4}{3},$$
with equality attained by `simplexWitness 3` (proved in `ExactFamilies.lean`). -/
theorem dim3_strictlyFull_DB_ge_g3 {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin 3) (Fin 3) K} (hstrict : IsStrictlyFull M) :
    gMin 3 ≤ DB M := by
  classical
  -- Step 1: Total rank sum `R := ∑ i, (M i).rank ≥ 4` (by deletion injectivity).
  let R : ℕ := ∑ i : ι, (M i).rank
  have hR_ge4 : 4 ≤ R := by
    have hne : ∃ i₀ : ι, M i₀ ≠ 0 := by
      by_contra hall; push Not at hall
      have hfull := hstrict.1 ⊤
      have himg : imageSpan M ⊤ = ⊥ := by
        unfold imageSpan; rw [iSup_eq_bot]; intro i; rw [hall i, map_zero, Submodule.map_zero]
      rw [himg, finrank_bot, finrank_top, Module.finrank_pi, Fintype.card_fin] at hfull; omega
    obtain ⟨i₀, hi₀⟩ := hne
    have hr_pos : 1 ≤ (M i₀).rank := by
      by_contra h0; push Not at h0
      have hr0 : (M i₀).rank = 0 := by omega
      apply hi₀; ext p q
      have hrange : LinearMap.range (Matrix.toLin' (M i₀)) = ⊥ := Submodule.finrank_eq_zero.mp hr0
      have hmem : M i₀ *ᵥ Pi.single q (1 : K) ∈ LinearMap.range (Matrix.toLin' (M i₀)) := ⟨Pi.single q 1, rfl⟩
      rw [hrange, Submodule.mem_bot] at hmem
      have := congrFun hmem p; simpa [Matrix.mulVec_single] using this
    have hdel := (strictlyFull_deletion_ker_eq_bot (by omega : 2 ≤ 3) hstrict i₀).2
    have hadd := Finset.add_sum_erase Finset.univ (fun i => (M i).rank) (Finset.mem_univ i₀)
    dsimp only [R]; omega
  -- Step 2: Case split on `R = 4`, `R ≥ 6`, or `R = 5`!
  by_cases hR4 : R = 4
  · exact strictlyFull_rankSum_D_add_one_DB_ge (by omega : 2 ≤ 3) hstrict hR4
  by_cases hR6 : 6 ≤ R
  · exact dim3_rankSum_ge6_DB_ge hstrict hR6
  -- Remaining case: `R = 5`! Restrict to nonzero slices `S := {i : ι // M i ≠ 0}`!
  have hR5 : R = 5 := by omega
  let M' : {i : ι // M i ≠ 0} → Matrix (Fin 3) (Fin 3) K := fun i => M i.1
  have hM'_strict : IsStrictlyFull M' := isStrictlyFull_restrict_nonzero hstrict
  rw [← DB_restrict_nonzero M]
  have hR'_eq5 : ∑ i : {i : ι // M i ≠ 0}, (M' i).rank = 5 := by
    have h1 : ∑ i : ι, (M i).rank = ∑ i ∈ Finset.univ.filter (fun i : ι => M i ≠ 0), (M i).rank := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι => M i ≠ 0)]
      have hz : ∑ i ∈ Finset.univ.filter (fun i : ι => ¬ M i ≠ 0), (M i).rank = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have h0 : M i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
          rw [h0, Matrix.rank_zero]
      omega
    have h2 : ∑ i : {i : ι // M i ≠ 0}, (M' i).rank = ∑ i ∈ Finset.univ.filter (fun i : ι => M i ≠ 0), (M i).rank := by
      rw [← Finset.sum_coe_sort (Finset.univ.filter fun i : ι => M i ≠ 0)]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun i => by simp) _ _ fun _ => rfl
    rw [h2, ← h1]; exact hR5
  -- Every nonzero slice `i` has `1 ≤ (M' i).rank ≤ 2` (if rank = 3, deleting `i` leaves rank sum `2 < 3`)!
  have hrk_bounds : ∀ i : {i : ι // M i ≠ 0}, (M' i).rank = 1 ∨ (M' i).rank = 2 := fun i => by
    have hpos : 1 ≤ (M' i).rank := by
      by_contra h0; push Not at h0
      have hr0 : (M' i).rank = 0 := by omega
      apply i.2; ext p q
      have hrange : LinearMap.range (Matrix.toLin' (M' i)) = ⊥ := Submodule.finrank_eq_zero.mp hr0
      have hmem : M' i *ᵥ Pi.single q (1 : K) ∈ LinearMap.range (Matrix.toLin' (M' i)) := ⟨Pi.single q 1, rfl⟩
      rw [hrange, Submodule.mem_bot] at hmem
      have := congrFun hmem p; simpa [M', Matrix.mulVec_single] using this
    have hdel := (strictlyFull_deletion_ker_eq_bot (by omega : 2 ≤ 3) hM'_strict i).2
    have hadd := Finset.add_sum_erase Finset.univ (fun j => (M' j).rank) (Finset.mem_univ i)
    omega
  -- Partition `univ` into rank-2 slices `S2` and rank-1 slices `S1`: `2 * |S2| + |S1| = 5`!
  let S2 : Finset {i : ι // M i ≠ 0} := Finset.univ.filter fun i => (M' i).rank = 2
  let S1 : Finset {i : ι // M i ≠ 0} := Finset.univ.filter fun i => (M' i).rank = 1
  have hdisj : Disjoint S2 S1 := Finset.disjoint_left.mpr fun i h2 h1 => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h1).2; omega
  have hunion : S2 ∪ S1 = Finset.univ := by
    ext i; simp only [S2, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (hrk_bounds i).symm
  have hsum_eq : 2 * S2.card + S1.card = 5 := by
    have h := hR'_eq5
    rw [← hunion, Finset.sum_union hdisj] at h
    have h2 : ∑ i ∈ S2, (M' i).rank = 2 * S2.card := by
      trans ∑ _i ∈ S2, 2
      · exact Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
      · rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h1 : ∑ i ∈ S1, (M' i).rank = S1.card := by
      trans ∑ _i ∈ S1, 1
      · exact Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
      · simp
    omega
  have hcard_tot : Fintype.card {i : ι // M i ≠ 0} = S2.card + S1.card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  -- Three rank-5 patterns: `|S2| = 2` (`(2, 2, 1)`), `|S2| = 1` (`(2, 1, 1, 1)`), `|S2| = 0` (`(1, 1, 1, 1, 1)`)!
  have hS2_cases : S2.card = 2 ∨ S2.card = 1 ∨ S2.card = 0 := by omega
  rcases hS2_cases with h2 | h1 | h0
  · -- **Pattern `(2, 2, 1)`**: `|S2| = 2`, `|S1| = 1`, total `3` slices!
    have hS1 : S1.card = 1 := by omega
    obtain ⟨i0, i1, hi01, hS2_eq⟩ := Finset.card_eq_two.mp h2
    obtain ⟨i2, hS1_eq⟩ := Finset.card_eq_one.mp hS1
    have hi2_ne0 : i2 ≠ i0 := fun h =>
      Finset.disjoint_left.mp hdisj (show i0 ∈ S2 by rw [hS2_eq]; simp) (show i0 ∈ S1 by rw [hS1_eq, ← h]; simp)
    have hi2_ne1 : i2 ≠ i1 := fun h =>
      Finset.disjoint_left.mp hdisj (show i1 ∈ S2 by rw [hS2_eq]; simp) (show i1 ∈ S1 by rw [hS1_eq, ← h]; simp)
    let f : Fin 3 → {i : ι // M i ≠ 0} := ![i0, i1, i2]
    have hf_inj : Function.Injective f := fun x y h => by
      fin_cases x <;> fin_cases y <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h <;>
        first | rfl | exact absurd h hi01 | exact absurd h.symm hi01
              | exact absurd h hi2_ne0.symm | exact absurd h.symm hi2_ne0.symm
              | exact absurd h hi2_ne1.symm | exact absurd h.symm hi2_ne1.symm
    have hf_bij : Function.Bijective f := by
      refine ⟨hf_inj, fun x => ?_⟩
      have hx : x ∈ S2 ∪ S1 := by rw [hunion]; exact Finset.mem_univ x
      rw [hS2_eq, hS1_eq] at hx
      rcases Finset.mem_union.mp hx with hx2 | hx1
      · rcases Finset.mem_insert.mp hx2 with rfl | hx'
        · exact ⟨0, rfl⟩
        · exact ⟨1, (Finset.mem_singleton.mp hx').symm⟩
      · exact ⟨2, (Finset.mem_singleton.mp hx1).symm⟩
    let e : Fin 3 ≃ {i : ι // M i ≠ 0} := Equiv.ofBijective f hf_bij
    rw [← DB_comp_equiv M' e]
    refine gMin_three_le_of_three_sqrt_six (dim3_pattern_221_DB_ge (isStrictlyFull_comp_equiv hM'_strict e) ?_ ?_ ?_)
    · exact (Finset.mem_filter.mp (by rw [hS2_eq]; simp : i0 ∈ S2)).2
    · exact (Finset.mem_filter.mp (by rw [hS2_eq]; simp : i1 ∈ S2)).2
    · exact (Finset.mem_filter.mp (by rw [hS1_eq]; simp : i2 ∈ S1)).2
  · -- **Pattern `(2, 1, 1, 1)`**: `|S2| = 1`, `|S1| = 3`, total `4` slices!
    have hS1 : S1.card = 3 := by omega
    obtain ⟨i0, hS2_eq⟩ := Finset.card_eq_one.mp h1
    let eS1 : Fin 3 ≃ (S1 : Finset {i : ι // M i ≠ 0}) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS1])).symm
    let f : Fin 4 → {i : ι // M i ≠ 0} := ![i0, (eS1 0).1, (eS1 1).1, (eS1 2).1]
    have hS1_ne0 : ∀ r : Fin 3, (eS1 r).1 ≠ i0 := fun r h =>
      Finset.disjoint_left.mp hdisj (show i0 ∈ S2 by rw [hS2_eq]; simp) (show i0 ∈ S1 from h ▸ (eS1 r).2)
    have hf_inj : Function.Injective f := fun x y h => by
      fin_cases x <;> fin_cases y <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h <;>
        first | rfl | exact absurd h.symm (hS1_ne0 _) | exact absurd h (hS1_ne0 _)
              | (have h1 := eS1.injective (Subtype.ext h); simp at h1)
    have hf_bij : Function.Bijective f := by
      refine ⟨hf_inj, fun x => ?_⟩
      have hx : x ∈ S2 ∪ S1 := by rw [hunion]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hx with hx2 | hx1
      · rw [hS2_eq, Finset.mem_singleton] at hx2; exact ⟨0, hx2.symm⟩
      · have hr : (eS1 (eS1.symm ⟨x, hx1⟩)).1 = x := by simp
        match hr_eq : eS1.symm ⟨x, hx1⟩ with
        | 0 => exact ⟨1, by simpa [f, hr_eq] using hr⟩
        | 1 => exact ⟨2, by simpa [f, hr_eq] using hr⟩
        | 2 => exact ⟨3, by simpa [f, hr_eq] using hr⟩
    let e : Fin 4 ≃ {i : ι // M i ≠ 0} := Equiv.ofBijective f hf_bij
    rw [← DB_comp_equiv M' e]
    refine gMin_three_le_of_seven (dim3_pattern_2111_DB_ge (isStrictlyFull_comp_equiv hM'_strict e) ?_ ?_ ?_ ?_)
    · exact (Finset.mem_filter.mp (by rw [hS2_eq]; simp : i0 ∈ S2)).2
    · exact (Finset.mem_filter.mp (eS1 0).2).2
    · exact (Finset.mem_filter.mp (eS1 1).2).2
    · exact (Finset.mem_filter.mp (eS1 2).2).2
  · -- **Pattern `(1, 1, 1, 1, 1)`**: `|S2| = 0`, `|S1| = 5`, total `5` slices!
    have hcard5 : Fintype.card {i : ι // M i ≠ 0} = 5 := by omega
    let e : Fin 5 ≃ {i : ι // M i ≠ 0} := (Fintype.equivFinOfCardEq hcard5).symm
    rw [← DB_comp_equiv M' e]
    refine gMin_three_le_of_three_sqrt_six (dim3_pattern_11111_DB_ge (isStrictlyFull_comp_equiv hM'_strict e) fun k => ?_)
    have hS2_empty : S2 = ∅ := Finset.card_eq_zero.mp h0
    have hnot2 : (M' (e k)).rank ≠ 2 := fun h2 =>
      Finset.notMem_empty (e k) (hS2_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    exact (hrk_bounds (e k)).resolve_right hnot2

end Dim3Master

end SharpOperatorGap
