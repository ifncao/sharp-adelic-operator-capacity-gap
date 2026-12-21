import Mathlib.Tactic
import SharpOperatorGap.Dim3AndTwoFiltration

/-!
# Singular Values, Nuclear Norm, Gale Duality, and Exact Nuclear Minimum `DB_*(M) ≥ log(D + 1)`

This module develops the nuclear-norm and Gale-duality machinery over an arbitrary number field `K`:

1. **Section 1 — Singular Values, Full SVD, and Nuclear Norm**:
   - `singVal`, `nucNorm`, unitary invariance, full complex SVD (`exists_svd`),
   - trace duality `re_trace_unitary_mul_le_nucNorm`, triangle inequality `nucNorm_add_le`,
   - Cauchy–Schwarz bounds `nucNorm_mul_le_frob`, `nucNorm_le_sqrt_rank_frob`, `continuous_nucNorm`,
   - determinant AM–GM `nucNorm_det_amgm`, and compact rank-`r` SVD factorization `exists_compact_svd_fac`.

2. **Section 2 — Primal Excess-Rank Bound & Nuclear Two-Filtration Bound**:
   - `strictlyFull_DB_ge_half_log_excess_add_one`: `(1/2) * log (R - D + 1) ≤ DB M` (from
     `two_filtration_comparison_bound`),
   - `slice_hn_weighted_nuc_bound` and `two_filtration_nuclear_comparison_bound`,
   - `nuclear_pair_deg_diff_ge_log_excess_add_one`: for any finite-contractive `AdelicPair` with
     `∑_i nucNorm (P.archOp v (M i)) ≤ D`, `log (R - D + 1) ≤ deg F - deg E` (handling both `D = 1`
     and `D ≥ 2`),
   - `hn_slopes_abs_le_of_nuclear`: uniform bound `|slope| ≤ D * log D + x_P` on all HN slopes.

3. **Section 3 — Jacobi Complementary Minor Theorem, Algebraic Gale Duality, and Corollaries**:
   - `jacobi_complementary_minor_det` over any field `L`,
   - `exact_seq_vol_ratio_arch` and `exact_seq_vol_ratio_nonarch`,
   - `galeDual_nuclear_transfer`: constructs the strictly full complementary tuple `N : ι → Mat_k(K)`
     preserving every slice rank and transferring any nuclear-normalized pair `P` on `M` to a
     nuclear-normalized pair `P_dual` on `N` with `deg F_dual - deg E_dual ≤ deg F - deg E`,
   - `strictlyFull_nuclear_deg_diff_ge_log_D_add_one`: exact nuclear lower bound `log(D + 1) ≤ x_P`,
   - `strictlyFull_DB_ge_log_D_sub`: `log(D + 1) - (D / 2) * log(1 + k / D) ≤ DB M`,
   - `strictlyFull_uniform_rank_k_DB_ge`: when every nonzero slice has rank `k`, `k * g(m_nz - 1) ≤ DB M`.
-/

namespace SharpOperatorGap

open Matrix Finset NumberField
open scoped ComplexOrder

/-! ### Auxiliary Helpers -/

private lemma matrix_rank_eq_finrank_toLin {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    A.rank = Module.finrank F (LinearMap.range (Matrix.toLin' A)) := rfl

private lemma mem_dotPerp {F : Type*} [Field F] {D : ℕ} (U : Submodule F (Fin D → F))
    (x : Fin D → F) :
    x ∈ dotPerp U ↔ ∀ u ∈ U, x ⬝ᵥ u = 0 := Iff.rfl

private lemma dotPerp_dotPerp {F : Type*} [Field F] {D : ℕ} (U : Submodule F (Fin D → F)) :
    dotPerp (dotPerp U) = U := by
  have hle : U ≤ dotPerp (dotPerp U) := fun u hu w hw => by rw [dotProduct_comm]; exact hw u hu
  have h1 := finrank_add_finrank_dotPerp U
  have h2 := finrank_add_finrank_dotPerp (dotPerp U)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

private lemma finrank_iSup_le_sum {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] {ι : Type*} [Fintype ι] (S : ι → Submodule F V) :
    Module.finrank F ↥(⨆ i : ι, S i) ≤ ∑ i : ι, Module.finrank F (S i) := by
  classical
  have hfin : ∀ (t : Finset ι), Module.finrank F ↥(⨆ i ∈ t, S i) ≤ ∑ i ∈ t, Module.finrank F (S i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.iSup_insert]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ i ∈ s, S i)
      omega
  have hall : (⨆ i : ι, S i) = ⨆ i ∈ (Finset.univ : Finset ι), S i := by simp
  rw [hall]
  exact hfin Finset.univ

private lemma fin_sum_univ_sub {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp
  | succ n' ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin n', i.castSucc.succ = i.succ.castSucc := fun _ => Fin.ext rfl
    simp_rw [hcast]
    rw [ih (fun j : Fin (n' + 1) => g j.castSucc)]
    have h2 : (Fin.last (n' + 1)) = (Fin.last n').succ := rfl
    have h3 : (0 : Fin (n' + 1)).castSucc = (0 : Fin (n' + 2)) := rfl
    rw [h2, ← h3]; ring

private lemma isUnit_det_of_injective_toLin' {F : Type*} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} (hinj : Function.Injective (Matrix.toLin' A)) :
    IsUnit A.det := by
  have hsurj : Function.Surjective (Matrix.toLin' A) := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨B_lin, hB_lin⟩ := LinearMap.exists_rightInverse_of_surjective (Matrix.toLin' A) (LinearMap.range_eq_top.mpr hsurj)
  let B : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' B_lin
  have hAB : A * B = 1 := Matrix.toLin'.injective (by rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hB_lin, Matrix.toLin'_one])
  have hdet := congrArg Matrix.det hAB
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

private lemma mulVec_surjective_of_isUnit_det {F : Type*} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} (hA : IsUnit A.det) :
    Function.Surjective (Matrix.toLin' A) := fun y =>
  ⟨A⁻¹ *ᵥ y, by rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec]⟩

private lemma mulVec_injective_of_isUnit_det {F : Type*} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} (hA : IsUnit A.det) :
    Function.Injective (Matrix.toLin' A) := fun x y hxy => by
  have h := congrArg (A⁻¹ *ᵥ ·) hxy
  simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA] using h

private lemma finset_prod_rpow_eq {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (p : ℝ) :
    (∏ a ∈ s, f a) ^ p = ∏ a ∈ s, (f a) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

private lemma det_updateRow_one_eq {L : Type*} [CommRing L] {r : ℕ} (a : Fin r) (row : Fin r → L) :
    ((1 : Matrix (Fin r) (Fin r) L).updateRow a row).det = row a := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [Finset.prod_eq_single a]
    · simp [Matrix.updateRow_self]
    · intro k _ hka; simp [Matrix.updateRow_ne hka, Matrix.one_apply_eq]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  · intro σ _ hσ
    have hex : ∃ i : Fin r, σ i ≠ i := by
      by_contra h; push Not at h; exact hσ (Equiv.ext h)
    obtain ⟨i, hi⟩ := hex
    have hzero_idx : ∃ k : Fin r, σ k ≠ a ∧ σ k ≠ k := by
      by_cases hia : σ i = a
      · have hinv : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
        refine ⟨σ⁻¹ i, ?_, ?_⟩
        · rw [hinv]; intro h; exact hi (by rw [hia, h])
        · rw [hinv]; intro h; exact hi ((congrArg σ h).trans hinv)
      · exact ⟨i, hia, hi⟩
    obtain ⟨k, hka, hkk⟩ := hzero_idx
    have h0 : ((1 : Matrix (Fin r) (Fin r) L).updateRow a row) (σ k) k = 0 := by
      rw [Matrix.updateRow_ne hka, Matrix.one_apply_ne hkk]
    have hprod0 : ∏ i : Fin r, ((1 : Matrix (Fin r) (Fin r) L).updateRow a row) (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) h0
    rw [hprod0, smul_zero]
  · intro hm; exact absurd (Finset.mem_univ 1) hm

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
          Finset.sum_eq_zero fun s _ => by rw [if_neg]; omega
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
            by_cases h1 : s.1 + 1 ≤ k'
            · have h2 : s.1 + 1 ≤ k' + 1 := by omega
              simp [h1, h2]
            · have h2 : ¬ (s.1 + 1 ≤ k' + 1) := by omega
              simp [h1, h2]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        linarith
    exact hind j.1 j.2
  have hC_rew : ∀ (r s : ℕ), C r s =
      ∑ i : Fin D, ∑ j : Fin D, if i.1 < r ∧ s ≤ j.1 then f i j else 0 := fun r s => by
    dsimp only [C]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.1 < r
    · simp only [hi, ↓reduceIte, true_and, Finset.sum_filter]
    · simp only [hi, ↓reduceIte, false_and, Finset.sum_const_zero]
  have hprod : ∀ i j : Fin D, f i j * (x i * y j) =
      f i j * (x ⟨D - 1, by omega⟩ * y ⟨0, by omega⟩) +
      (∑ r : Fin (D - 1), (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * y ⟨0, by omega⟩ *
        (if i.1 < r.1 + 1 then f i j else 0)) +
      (∑ s : Fin (D - 1), x ⟨D - 1, by omega⟩ * (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) *
        (if s.1 + 1 ≤ j.1 then f i j else 0)) +
      (∑ r : Fin (D - 1), ∑ s : Fin (D - 1),
        (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) *
        (if i.1 < r.1 + 1 ∧ s.1 + 1 ≤ j.1 then f i j else 0)) := fun i j => by
    conv_lhs => rw [hx_tele i, hy_tele j]
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
    have h1 : ∑ r : Fin (D - 1), f i j * ((if i.1 < r.1 + 1 then x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩ else 0) * y ⟨0, by omega⟩) =
        ∑ r : Fin (D - 1), (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * y ⟨0, by omega⟩ * (if i.1 < r.1 + 1 then f i j else 0) :=
      Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
    have h2 : ∑ s : Fin (D - 1), f i j * (x ⟨D - 1, by omega⟩ * if s.1 + 1 ≤ j.1 then y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩ else 0) =
        ∑ s : Fin (D - 1), x ⟨D - 1, by omega⟩ * (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * (if s.1 + 1 ≤ j.1 then f i j else 0) :=
      Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    have h3 : ∑ s : Fin (D - 1), ∑ r : Fin (D - 1),
        f i j * ((if i.1 < r.1 + 1 then x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩ else 0) *
          if s.1 + 1 ≤ j.1 then y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩ else 0) =
        ∑ r : Fin (D - 1), ∑ s : Fin (D - 1),
          (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) *
          (if i.1 < r.1 + 1 ∧ s.1 + 1 ≤ j.1 then f i j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      by_cases h1' : i.1 < r.1 + 1 <;> by_cases h2' : s.1 + 1 ≤ j.1 <;> simp [h1', h2'] <;> ring
    rw [h1, h2, h3]; ring
  simp_rw [hprod, Finset.sum_add_distrib]
  congr 1; congr 1; congr 1
  · rw [hC_rew D 0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp [i.2, mul_comm]
  · rw [Finset.mul_sum]
    have hsw : ∑ i : Fin D, ∑ j : Fin D, ∑ r : Fin (D - 1),
        (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * y ⟨0, by omega⟩ * (if i.1 < r.1 + 1 then f i j else 0) =
        ∑ r : Fin (D - 1), ∑ i : Fin D, ∑ j : Fin D,
        (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * y ⟨0, by omega⟩ * (if i.1 < r.1 + 1 then f i j else 0) := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin D))) (t := (Finset.univ : Finset (Fin (D - 1))))]
    rw [hsw]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [hC_rew (r.1 + 1) 0, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp only [Nat.zero_le, and_true]; ring
  · rw [Finset.mul_sum]
    have hsw : ∑ i : Fin D, ∑ j : Fin D, ∑ s : Fin (D - 1),
        x ⟨D - 1, by omega⟩ * (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * (if s.1 + 1 ≤ j.1 then f i j else 0) =
        ∑ s : Fin (D - 1), ∑ i : Fin D, ∑ j : Fin D,
        x ⟨D - 1, by omega⟩ * (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) * (if s.1 + 1 ≤ j.1 then f i j else 0) := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin D))) (t := (Finset.univ : Finset (Fin (D - 1))))]
    rw [hsw]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [hC_rew D (s.1 + 1), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by simp only [i.2, true_and]; ring
  · have hsw1 : ∀ i : Fin D, ∑ j : Fin D, ∑ r : Fin (D - 1), ∑ s : Fin (D - 1),
        (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) *
          (if i.1 < r.1 + 1 ∧ s.1 + 1 ≤ j.1 then f i j else 0) =
        ∑ r : Fin (D - 1), ∑ s : Fin (D - 1), ∑ j : Fin D,
        (x ⟨r.1, by omega⟩ - x ⟨r.1 + 1, by omega⟩) * (y ⟨s.1 + 1, by omega⟩ - y ⟨s.1, by omega⟩) *
          (if i.1 < r.1 + 1 ∧ s.1 + 1 ≤ j.1 then f i j else 0) := fun i => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
    simp_rw [hsw1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hC_rew (r.1 + 1) (s.1 + 1), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

/-! ## Section 1: Singular Values, Full SVD, and Nuclear Norm -/

section SingularValuesAndNuclearNorm

/-- Singular values `σ_0 ≥ σ_1 ≥ ... ≥ σ_{D-1} ≥ 0` of `B : Matrix (Fin D) (Fin D) ℂ`. -/
noncomputable def singVal {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) (r : Fin D) : ℝ :=
  Real.sqrt (singValSq B r)

/-- Nuclear (trace) norm `‖B‖_* = ∑_r σ_r(B)` of `B : Matrix (Fin D) (Fin D) ℂ`. -/
noncomputable def nucNorm {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  ∑ r : Fin D, singVal B r

lemma singVal_nonneg {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) (r : Fin D) :
    0 ≤ singVal B r :=
  Real.sqrt_nonneg _

lemma singVal_sq {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) (r : Fin D) :
    (singVal B r) ^ 2 = singValSq B r :=
  Real.sq_sqrt (singValSq_nonneg B r)

lemma singVal_antitone {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) :
    Antitone (singVal B) := fun _ _ hab =>
  Real.sqrt_le_sqrt (singValSq_antitone B hab)

lemma nucNorm_nonneg {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) :
    0 ≤ nucNorm B :=
  Finset.sum_nonneg fun r _ => singVal_nonneg B r

lemma sum_singVal_sq_eq_frobNormSq {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) :
    ∑ r : Fin D, (singVal B r) ^ 2 = frobNormSq B := by
  simp_rw [singVal_sq]
  exact sum_singValSq_eq_frobNormSq B

lemma singVal_unitary_mul_left {D : ℕ} {U B : Matrix (Fin D) (Fin D) ℂ}
    (hUl : Uᴴ * U = 1) :
    singVal (U * B) = singVal B := by
  ext r; unfold singVal; rw [singValSq_unitary_mul_left hUl]

lemma singVal_unitary_mul_right {D : ℕ} {B V : Matrix (Fin D) (Fin D) ℂ}
    (hVr : V * Vᴴ = 1) :
    singVal (B * V) = singVal B := by
  ext r; unfold singVal; rw [singValSq_unitary_mul_right hVr]

lemma nucNorm_unitary_mul_left {D : ℕ} {U B : Matrix (Fin D) (Fin D) ℂ}
    (hUl : Uᴴ * U = 1) :
    nucNorm (U * B) = nucNorm B := by
  unfold nucNorm; simp_rw [singVal_unitary_mul_left hUl]

lemma nucNorm_unitary_mul_right {D : ℕ} {B V : Matrix (Fin D) (Fin D) ℂ}
    (hVr : V * Vᴴ = 1) :
    nucNorm (B * V) = nucNorm B := by
  unfold nucNorm; simp_rw [singVal_unitary_mul_right hVr]

lemma singValSq_smul {D : ℕ} (c : ℂ) (B : Matrix (Fin D) (Fin D) ℂ) :
    singValSq (c • B) = fun r => ‖c‖ ^ 2 * singValSq B r := by
  apply antitone_eq_of_multiset_eq (singValSq_antitone (c • B))
    (fun _ _ hab => mul_le_mul_of_nonneg_left (singValSq_antitone B hab) (sq_nonneg ‖c‖))
  have hgram : (c • B)ᴴ * (c • B) = ((‖c‖ ^ 2 : ℝ) : ℂ) • (Bᴴ * B) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  let h1 := (Matrix.posSemidef_conjTranspose_mul_self (c • B)).isHermitian
  let h2 := (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian
  let U2 : Matrix (Fin D) (Fin D) ℂ := (h2.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  have hU2l : U2ᴴ * U2 = 1 := Unitary.coe_star_mul_self h2.eigenvectorUnitary
  have hB_spec : Bᴴ * B = U2 * Matrix.diagonal (fun r => (h2.eigenvalues r : ℂ)) * U2ᴴ :=
    spectral_theorem_eq h2
  have hcp : ((c • B)ᴴ * (c • B)).charpoly =
      ∏ r : Fin D, (Polynomial.X - Polynomial.C (((‖c‖ ^ 2 * h2.eigenvalues r : ℝ) : ℂ))) := by
    rw [hgram]
    conv_lhs => rw [hB_spec]
    have hsm : ((‖c‖ ^ 2 : ℝ) : ℂ) • (U2 * Matrix.diagonal (fun r => (h2.eigenvalues r : ℂ)) * U2ᴴ) =
        U2 * Matrix.diagonal (fun r => (((‖c‖ ^ 2 * h2.eigenvalues r : ℝ) : ℂ))) * U2ᴴ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext p q; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp [Complex.ofReal_mul]
    rw [hsm, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU2l, Matrix.one_mul, Matrix.charpoly_diagonal]
  rw [charpoly_hermitian_eq_prod h1] at hcp
  have hroots := congrArg Polynomial.roots hcp
  have hprod_roots : ∀ (f : Fin D → ℝ),
      (∏ r : Fin D, (Polynomial.X - Polynomial.C (f r : ℂ))).roots =
        Multiset.map (fun r => (f r : ℂ)) Finset.univ.val := fun f => by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun r _ => Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C]
    exact Multiset.bind_singleton _ _
  rw [hprod_roots, hprod_roots] at hroots
  have hreal : Multiset.map h1.eigenvalues Finset.univ.val =
      Multiset.map (fun r => ‖c‖ ^ 2 * h2.eigenvalues r) Finset.univ.val := by
    have hre := congrArg (Multiset.map Complex.re) hroots
    simpa [Multiset.map_map, Function.comp_def, ← Complex.ofReal_pow] using hre
  have hperm : ∀ (f : Fin D → ℝ) (σ : Equiv.Perm (Fin D)),
      Multiset.map (fun r => f (σ r)) Finset.univ.val = Multiset.map f Finset.univ.val := fun f σ => by
    have h1' : Multiset.map (fun r => f (σ r)) Finset.univ.val =
        Multiset.map f (Multiset.map σ Finset.univ.val) := by rw [Multiset.map_map]; rfl
    rw [h1']; congr 1
    have h2' : Finset.image σ Finset.univ = Finset.univ := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨σ.symm x, σ.apply_symm_apply x⟩
    have h3 : (Finset.image σ Finset.univ).val = Multiset.map σ Finset.univ.val :=
      Finset.image_val_of_injOn (fun _ _ _ _ h => σ.injective h)
    rw [← h3, h2']
  unfold singValSq
  rw [hperm h1.eigenvalues _, hperm (fun r => ‖c‖ ^ 2 * h2.eigenvalues r) _]
  exact hreal

lemma singVal_smul {D : ℕ} (c : ℂ) (B : Matrix (Fin D) (Fin D) ℂ) (r : Fin D) :
    singVal (c • B) r = ‖c‖ * singVal B r := by
  unfold singVal
  rw [congrFun (singValSq_smul c B) r, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

lemma nucNorm_smul {D : ℕ} (c : ℂ) (B : Matrix (Fin D) (Fin D) ℂ) :
    nucNorm (c • B) = ‖c‖ * nucNorm B := by
  unfold nucNorm; simp_rw [singVal_smul]; rw [← Finset.mul_sum]

/-- An upper-triangular complex matrix `T` satisfying `Tᴴ * T = 1` is diagonal with unit-modulus entries. -/
private lemma upperTriangular_unitary_diag {m : ℕ} {T : Matrix (Fin m) (Fin m) ℂ}
    (htri : T.BlockTriangular id) (hU : Tᴴ * T = 1) :
    (∀ p q : Fin m, p ≠ q → T p q = 0) ∧ (∀ p : Fin m, ‖T p p‖ = 1) := by
  have hcol : ∀ q : Fin m, ∑ p : Fin m, ‖T p q‖ ^ 2 = 1 := fun q => by
    have h := congrArg Complex.re (congrFun (congrFun hU q) q)
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at h
    simpa only [Matrix.conjTranspose_apply, Complex.star_def, re_conj_mul_self] using h
  -- Strong induction on column `q`: `T p q = 0` for `p < q` and `‖T q q‖ = 1`!
  have hind : ∀ (n : ℕ) (hn : n < m), (∀ p : Fin m, p ≠ ⟨n, hn⟩ → T p ⟨n, hn⟩ = 0) ∧ ‖T ⟨n, hn⟩ ⟨n, hn⟩‖ = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let q : Fin m := ⟨n, hn⟩
      have hlt0 : ∀ p : Fin m, p < q → T p q = 0 := fun p hpq => by
        have h := congrFun (congrFun hU p) q
        rw [Matrix.mul_apply, Matrix.one_apply_ne (ne_of_lt hpq)] at h
        have hihp := ih p.1 hpq p.2
        have hterm : ∀ r : Fin m, r ≠ p → (Tᴴ) p r * T r q = 0 := fun r hr => by
          rw [Matrix.conjTranspose_apply, hihp.1 r hr, star_zero, zero_mul]
        rw [Finset.sum_eq_single p (fun r _ hr => hterm r hr) (fun hm => absurd (Finset.mem_univ p) hm)] at h
        have hpp_ne : star (T p p) ≠ 0 := by
          intro h0; have h1 : T p p = 0 := star_eq_zero.mp h0
          have h2 := hihp.2; rw [h1, norm_zero] at h2; norm_num at h2
        exact (mul_eq_zero.mp h).resolve_left hpp_ne
      have hne : ∀ p : Fin m, p ≠ q → T p q = 0 := fun p hpq => by
        rcases lt_or_gt_of_ne hpq with hlt | hgt
        · exact hlt0 p hlt
        · exact htri hgt
      refine ⟨hne, ?_⟩
      have hsq := hcol q
      rw [Finset.sum_eq_single q (fun p _ hp => by rw [hne p hp, norm_zero, zero_pow (by norm_num)])
        (fun hm => absurd (Finset.mem_univ q) hm)] at hsq
      nlinarith [norm_nonneg (T q q)]
  exact ⟨fun p q h => (hind q.1 q.2).1 p h, fun p => (hind p.1 p.2).2⟩

set_option maxHeartbeats 800000 in
/-- **Full Complex Singular Value Decomposition**: every `B : Matrix (Fin D) (Fin D) ℂ` factors as
`B = U * diag(singVal B) * Vᴴ` with unitary `U, V`. -/
theorem exists_svd {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) :
    ∃ U V : Matrix (Fin D) (Fin D) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      B = U * Matrix.diagonal (fun r => (singVal B r : ℂ)) * Vᴴ := by
  classical
  let hpsd := Matrix.posSemidef_conjTranspose_mul_self B
  let σ : Equiv.Perm (Fin D) := Tuple.sort (fun i => -hpsd.isHermitian.eigenvalues i)
  let V0 : Matrix (Fin D) (Fin D) ℂ := (hpsd.isHermitian.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ)
  let V : Matrix (Fin D) (Fin D) ℂ := V0.submatrix id σ
  have hV0l : V0ᴴ * V0 = 1 := Unitary.coe_star_mul_self hpsd.isHermitian.eigenvectorUnitary
  have hV0r : V0 * V0ᴴ = 1 := Unitary.coe_mul_star_self hpsd.isHermitian.eigenvectorUnitary
  have hVl : Vᴴ * V = 1 := by
    ext p q; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.submatrix_apply, id_eq]
    have h := congrFun (congrFun hV0l (σ p)) (σ q)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, σ.injective.eq_iff] using h
  have hVr : V * Vᴴ = 1 := by
    ext p q; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.submatrix_apply, id_eq]
    rw [Fintype.sum_equiv σ _ (fun r => V0 p r * star (V0 q r)) (fun _ => rfl)]
    exact congrFun (congrFun hV0r p) q
  have hBV_gram : (B * V)ᴴ * (B * V) = Matrix.diagonal (fun r => (singValSq B r : ℂ)) := by
    have hspec : Bᴴ * B = V * Matrix.diagonal (fun r => (singValSq B r : ℂ)) * Vᴴ := by
      rw [spectral_theorem_eq hpsd.isHermitian]
      ext p q
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, V, Matrix.submatrix_apply, id_eq,
        Matrix.conjTranspose_apply, singValSq, mul_ite, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
    calc (B * V)ᴴ * (B * V) = Vᴴ * (Bᴴ * B) * V := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (Vᴴ * V) * Matrix.diagonal (fun r => (singValSq B r : ℂ)) * (Vᴴ * V) := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun r => (singValSq B r : ℂ)) := by rw [hVl, Matrix.one_mul, Matrix.mul_one]
  -- Let `m := card {r | 0 < singVal B r}`. Because `singVal B` is antitone, `0 < singVal B r ↔ r.1 < m`!
  let Spos : Finset (Fin D) := Finset.univ.filter (fun r : Fin D => 0 < singVal B r)
  let m : ℕ := Spos.card
  have hm_le : m ≤ D := by simpa [m] using Finset.card_le_univ Spos
  have hpos_iff : ∀ r : Fin D, 0 < singVal B r ↔ r.1 < m := fun r => by
    have hdown : ∀ x y : Fin D, y ∈ Spos → x ≤ y → x ∈ Spos := fun x y hy hxy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hy).2 (singVal_antitone B hxy)⟩
    have hSeq : Spos = Finset.univ.filter (fun x : Fin D => x.1 < m) := by
      by_contra hne
      have hnot_sub : ¬ Spos ⊆ Finset.univ.filter (fun x : Fin D => x.1 < m) := fun hsub => by
        have hle : (Finset.univ.filter (fun x : Fin D => x.1 < m)).card ≤ m := by
          have heq : Finset.univ.filter (fun x : Fin D => x.1 < m) =
              Finset.image (Fin.castLEEmb hm_le) Finset.univ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h => ⟨⟨x.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
          rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb hm_le).injective, Finset.card_univ, Fintype.card_fin]
        exact hne (Finset.eq_of_subset_of_card_le hsub hle)
      rw [Finset.subset_iff] at hnot_sub; push Not at hnot_sub
      obtain ⟨y, hyS, hy_ge⟩ := hnot_sub
      have hy_ge' : m ≤ y.1 := by simpa using hy_ge
      have hsub_le : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) ⊆ Spos := fun x hx =>
        hdown x y hyS (Finset.mem_filter.mp hx).2
      have hcard_le := Finset.card_le_card hsub_le
      have hcard_y : (Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1)).card = y.1 + 1 := by
        have heq : Finset.univ.filter (fun x : Fin D => x.1 ≤ y.1) =
            Finset.image (Fin.castLEEmb y.2) Finset.univ := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨⟨x.1, by omega⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact Nat.le_of_lt_succ a.2⟩
        rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb y.2).injective, Finset.card_univ, Fintype.card_fin]
      dsimp only [m] at hy_ge'
      omega
    have hmem := Finset.ext_iff.mp hSeq r
    simpa [Spos] using hmem
  -- Define orthonormal `D × m` matrix `U_pos` of normalized columns `col r (B * V) / singVal B r` (`r < m`)!
  let Upos : Matrix (Fin D) (Fin m) ℂ := Matrix.of fun p a =>
    ((singVal B ⟨a.1, lt_of_lt_of_le a.2 hm_le⟩ : ℂ))⁻¹ * (B * V) p ⟨a.1, lt_of_lt_of_le a.2 hm_le⟩
  have hUpos_orth : Uposᴴ * Upos = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Upos, Matrix.of_apply, Matrix.one_apply]
    have ha : (singVal B ⟨a.1, lt_of_lt_of_le a.2 hm_le⟩ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((hpos_iff _).mpr a.2).ne'
    have hb : (singVal B ⟨b.1, lt_of_lt_of_le b.2 hm_le⟩ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((hpos_iff _).mpr b.2).ne'
    have hsum : ∑ p : Fin D, star (((singVal B ⟨a.1, lt_of_lt_of_le a.2 hm_le⟩ : ℂ))⁻¹ * (B * V) p ⟨a.1, lt_of_lt_of_le a.2 hm_le⟩) *
        (((singVal B ⟨b.1, lt_of_lt_of_le b.2 hm_le⟩ : ℂ))⁻¹ * (B * V) p ⟨b.1, lt_of_lt_of_le b.2 hm_le⟩) =
        (((singVal B ⟨a.1, lt_of_lt_of_le a.2 hm_le⟩ : ℂ))⁻¹ * ((singVal B ⟨b.1, lt_of_lt_of_le b.2 hm_le⟩ : ℂ))⁻¹) *
        ((B * V)ᴴ * (B * V)) ⟨a.1, lt_of_lt_of_le a.2 hm_le⟩ ⟨b.1, lt_of_lt_of_le b.2 hm_le⟩ := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Matrix.conjTranspose_apply, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hsum, hBV_gram, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl, ← singVal_sq, Complex.ofReal_pow, sq]
      field_simp [ha]
    · have hne : (⟨a.1, lt_of_lt_of_le a.2 hm_le⟩ : Fin D) ≠ ⟨b.1, lt_of_lt_of_le b.2 hm_le⟩ :=
        fun h => hab (Fin.ext (@congrArg (Fin D) ℕ _ _ Fin.val h))
      simp [hab, hne]
  -- Extend columns of `Upos` to a full basis `W ∈ GL_D(ℂ)`, then apply `exists_arch_qr W`!
  have hUpos_li : LinearIndependent ℂ (fun a : Fin m => fun p : Fin D => Upos p a) := by
    rw [Fintype.linearIndependent_iff]; intro g hg a
    have hmul : Upos *ᵥ g = 0 := by
      ext p; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have h1 := congrFun hg p
      simpa [Finset.sum_apply, mul_comm] using h1
    have h2 := congrFun (congrArg (Uposᴴ *ᵥ ·) hmul) a
    simpa [Matrix.mulVec_mulVec, hUpos_orth] using h2
  -- Complete `range (toLin' Upos)` with a complement to obtain an invertible `W : D × D` whose first `m` cols are `Upos`!
  let sub1 : Submodule ℂ (Fin D → ℂ) := LinearMap.range (Matrix.toLin' Upos)
  obtain ⟨sub2, hcompl⟩ := Submodule.exists_isCompl sub1
  have hfin1 : Module.finrank ℂ sub1 = m := by
    have hinj : Function.Injective (Matrix.toLin' Upos) := by
      intro x y hxy
      have h1 := congrArg (Uposᴴ *ᵥ ·) hxy
      simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hUpos_orth] using h1
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hfin2 : Module.finrank ℂ sub2 = D - m := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hfin1, Module.finrank_fin_fun] at hadd; omega
  let b2 : Module.Basis (Fin (D - m)) ℂ sub2 := (Module.finBasis ℂ sub2).reindex (finCongr hfin2)
  let W : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun p q =>
    if hq : q.1 < m then Upos p ⟨q.1, hq⟩ else (b2 ⟨q.1 - m, by omega⟩ : Fin D → ℂ) p
  have hW_unit : IsUnit W.det := by
    -- Show `toLin' W` is injective!
    have hinj : Function.Injective (Matrix.toLin' W) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      let x1 : Fin m → ℂ := fun a => x ⟨a.1, lt_of_lt_of_le a.2 hm_le⟩
      let x2 : Fin (D - m) → ℂ := fun b => x ⟨m + b.1, by omega⟩
      have hsplit : W *ᵥ x = Upos *ᵥ x1 + ∑ b : Fin (D - m), x2 b • (b2 b : Fin D → ℂ) := by
        ext p
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin D => q.1 < m)]
        congr 1
        · refine Finset.sum_bij (fun q hq => (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : Fin m))
            (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun a _ => ⟨⟨a.1, lt_of_lt_of_le a.2 hm_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
            (fun q hq => by simp [W, x1, (Finset.mem_filter.mp hq).2])
        · refine Finset.sum_bij (fun q hq => (⟨q.1 - m, by have := (Finset.mem_filter.mp hq).2; have := q.2; omega⟩ : Fin (D - m)))
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb h => by
              have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
              have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
            (fun b _ => ⟨⟨m + b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by dsimp; omega)⟩)
            (fun q hq => by
              have hge : ¬ q.1 < m := (Finset.mem_filter.mp hq).2
              have hqeq : (⟨m + (q.1 - m), by omega⟩ : Fin D) = q := Fin.ext (by dsimp; omega)
              simp only [W, Matrix.of_apply, dif_neg hge, x2, hqeq]; ring)
      rw [Matrix.toLin'_apply, hsplit] at hx
      have hv1_mem : Upos *ᵥ x1 ∈ sub1 := ⟨x1, rfl⟩
      have hv2_mem : ∑ b : Fin (D - m), x2 b • (b2 b : Fin D → ℂ) ∈ sub2 :=
        Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (b2 b).2
      have hv1_zero : Upos *ᵥ x1 = 0 := by
        have hmem_inf : Upos *ᵥ x1 ∈ sub1 ⊓ sub2 := by
          refine ⟨hv1_mem, ?_⟩
          have heq : Upos *ᵥ x1 = -(∑ b : Fin (D - m), x2 b • (b2 b : Fin D → ℂ)) := eq_neg_of_add_eq_zero_left hx
          rw [heq]; exact Submodule.neg_mem _ hv2_mem
        rw [hcompl.inf_eq_bot] at hmem_inf; exact hmem_inf
      have hv2_zero : ∑ b : Fin (D - m), x2 b • (b2 b : Fin D → ℂ) = 0 := by rw [hv1_zero, zero_add] at hx; exact hx
      have hx1 : x1 = 0 := by
        have h1 := congrArg (Uposᴴ *ᵥ ·) hv1_zero
        simpa [Matrix.mulVec_mulVec, hUpos_orth] using h1
      have hx2 : x2 = 0 := by
        have hli := b2.linearIndependent
        rw [Fintype.linearIndependent_iff] at hli
        ext b
        exact hli x2 (Subtype.ext (by simpa [Submodule.coe_sum] using hv2_zero)) b
      ext q
      by_cases hq : q.1 < m
      · exact congrFun hx1 ⟨q.1, hq⟩
      · have hqeq : (⟨m + (q.1 - m), by omega⟩ : Fin D) = q := Fin.ext (by dsimp; omega)
        simpa [x2, hqeq] using congrFun hx2 ⟨q.1 - m, by omega⟩
    exact isUnit_det_of_injective_toLin' hinj
  obtain ⟨U0, T, hU0l, hU0r, hTtri, hWT⟩ := exists_arch_qr W hW_unit
  -- On the top-left `m × m` block, `T11` is upper triangular and unitary, hence diagonal with unit phases!
  let T11 : Matrix (Fin m) (Fin m) ℂ := T.submatrix (Fin.castLEEmb hm_le) (Fin.castLEEmb hm_le)
  have hT11_tri : T11.BlockTriangular id := fun a b hab =>
    hTtri (show (⟨b.1, lt_of_lt_of_le b.2 hm_le⟩ : Fin D) < ⟨a.1, lt_of_lt_of_le a.2 hm_le⟩ from hab)
  have hT_bot : ∀ (p : Fin D) (a : Fin m), m ≤ p.1 → T p ⟨a.1, lt_of_lt_of_le a.2 hm_le⟩ = 0 := fun p a hp =>
    hTtri (Fin.lt_def.mpr (lt_of_lt_of_le a.2 hp))
  have hT11_unitary : T11ᴴ * T11 = 1 := by
    ext a b
    have hW_col : ∀ p (c : Fin m), W p ⟨c.1, lt_of_lt_of_le c.2 hm_le⟩ = Upos p c := fun p c => by
      simp [W, c.2]
    have hT_gram : (Tᴴ * T) ⟨a.1, lt_of_lt_of_le a.2 hm_le⟩ ⟨b.1, lt_of_lt_of_le b.2 hm_le⟩ = (Uposᴴ * Upos) a b := by
      have h1 : Tᴴ * T = Wᴴ * W := by
        rw [hWT, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U0ᴴ U0 T, hU0l, Matrix.one_mul]
      rw [h1, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ => by simp only [Matrix.conjTranspose_apply, hW_col]
    rw [hUpos_orth] at hT_gram
    rw [← hT_gram, Matrix.mul_apply, Matrix.mul_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin D => p.1 < m)]
    have h0 : ∑ p ∈ Finset.univ.filter (fun p : Fin D => ¬ p.1 < m),
        (Tᴴ) ⟨a.1, lt_of_lt_of_le a.2 hm_le⟩ p * T p ⟨b.1, lt_of_lt_of_le b.2 hm_le⟩ = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [hT_bot p b (Nat.le_of_not_lt (Finset.mem_filter.mp hp).2), mul_zero]
    rw [h0, add_zero]
    refine (Finset.sum_bij (fun p hp => (⟨p.1, (Finset.mem_filter.mp hp).2⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _) (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun r _ => ⟨⟨r.1, lt_of_lt_of_le r.2 hm_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
      (fun p hp => by dsimp only [T11, Matrix.submatrix_apply, Fin.castLEEmb_apply, Matrix.conjTranspose_apply]; rfl)).symm
  obtain ⟨hT11_off, hT11_diag⟩ := upperTriangular_unitary_diag hT11_tri hT11_unitary
  -- Multiply columns `r < m` of `U0` by `T r r` (unit modulus!), leaving columns `≥ m` unchanged!
  let phase : Fin D → ℂ := fun r => if hr : r.1 < m then T r r else 1
  have hphase_norm : ∀ r, ‖phase r‖ = 1 := fun r => by
    dsimp only [phase]; split_ifs with hr
    · exact hT11_diag ⟨r.1, hr⟩
    · exact norm_one
  let U : Matrix (Fin D) (Fin D) ℂ := U0 * Matrix.diagonal phase
  have hD_unit : (Matrix.diagonal phase)ᴴ * Matrix.diagonal phase = 1 ∧
      Matrix.diagonal phase * (Matrix.diagonal phase)ᴴ = 1 := by
    have h1 : ∀ r, star (phase r) * phase r = 1 := fun r => by
      rw [Complex.star_def, Complex.conj_mul', hphase_norm r]; norm_num
    have h2 : ∀ r, phase r * star (phase r) = 1 := fun r => by rw [mul_comm, h1 r]
    constructor
    · ext p q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.one_apply, apply_ite star, star_zero, mul_ite, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hpq : p = q
      · subst hpq; simpa using h1 p
      · simp [hpq, Ne.symm hpq]
    · ext p q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.one_apply, apply_ite star, star_zero, mul_ite, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hpq : p = q
      · subst hpq; simpa using h2 p
      · simp [hpq, Ne.symm hpq]
  have hUl : Uᴴ * U = 1 := by
    dsimp only [U]
    calc (U0 * Matrix.diagonal phase)ᴴ * (U0 * Matrix.diagonal phase)
        = (Matrix.diagonal phase)ᴴ * (U0ᴴ * U0) * Matrix.diagonal phase := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hU0l, Matrix.mul_one, hD_unit.1]
  have hUr : U * Uᴴ = 1 := by
    dsimp only [U]
    calc (U0 * Matrix.diagonal phase) * (U0 * Matrix.diagonal phase)ᴴ
        = U0 * (Matrix.diagonal phase * (Matrix.diagonal phase)ᴴ) * U0ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hD_unit.2, Matrix.mul_one, hU0r]
  refine ⟨U, V, hUl, hUr, hVl, hVr, ?_⟩
  -- Show `B * V = U * diag(singVal B)`, then multiply on right by `Vᴴ`!
  have hBV_eq : B * V = U * Matrix.diagonal (fun r => (singVal B r : ℂ)) := by
    ext p r
    simp only [Matrix.mul_diagonal]
    by_cases hr : r.1 < m
    · -- For `r < m`: `U p r = U0 p r * T r r = (U0 * T) p r = W p r = Upos p r = (singVal B r)⁻¹ * (B * V) p r`!
      have hU_eq : U p r = Upos p ⟨r.1, hr⟩ := by
        have hUT : (U0 * T) p r = U0 p r * T r r := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_single r (fun k _ hk => ?_) (fun hm => absurd (Finset.mem_univ r) hm)
          by_cases hk_lt : k.1 < m
          · have hne : (⟨k.1, hk_lt⟩ : Fin m) ≠ ⟨r.1, hr⟩ := fun h => hk (Fin.ext (@congrArg (Fin m) ℕ _ _ Fin.val h))
            have h0 : T k r = 0 := by
              have h1 := hT11_off ⟨k.1, hk_lt⟩ ⟨r.1, hr⟩ hne
              simpa only [T11, Matrix.submatrix_apply, Fin.castLEEmb_apply, Fin.castLE, Fin.eta] using h1
            rw [h0, mul_zero]
          · rw [hT_bot k ⟨r.1, hr⟩ (Nat.le_of_not_lt hk_lt), mul_zero]
        have hWr : W p r = Upos p ⟨r.1, hr⟩ := by simp [W, hr]
        dsimp only [U]
        rw [Matrix.mul_diagonal]
        dsimp only [phase]; rw [dif_pos hr, ← hUT, ← hWT, hWr]
      rw [hU_eq]
      dsimp only [Upos]; simp only [Matrix.of_apply, Fin.eta]
      have hne : (singVal B r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((hpos_iff r).mpr hr).ne'
      field_simp [hne]
    · -- For `r ≥ m`: `singVal B r = 0`, so `‖col r (B * V)‖^2 = 0`, hence `(B * V) p r = 0`!
      have hsr0 : singVal B r = 0 :=
        le_antisymm (not_lt.mp (fun h => hr ((hpos_iff r).mp h))) (singVal_nonneg B r)
      have hsq0 : singValSq B r = 0 := by rw [← singVal_sq, hsr0, zero_pow (by norm_num)]
      have hcol0 : ∑ k : Fin D, ‖(B * V) k r‖ ^ 2 = 0 := by
        have h := congrArg Complex.re (congrFun (congrFun hBV_gram r) r)
        rw [Matrix.mul_apply, Matrix.diagonal_apply_eq, Complex.ofReal_re, hsq0, Complex.re_sum] at h
        simpa only [Matrix.conjTranspose_apply, Complex.star_def, re_conj_mul_self] using h
      have hnorm0 : ‖(B * V) p r‖ ^ 2 = 0 :=
        le_antisymm (hcol0 ▸ Finset.single_le_sum (f := fun k : Fin D => ‖(B * V) k r‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ p)) (sq_nonneg _)
      have h0 : (B * V) p r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      rw [h0, hsr0, Complex.ofReal_zero, mul_zero]
  calc B = (B * V) * Vᴴ := by rw [Matrix.mul_assoc, hVr, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun r => (singVal B r : ℂ)) * Vᴴ := by rw [hBV_eq]

/-- **Trace Duality**: for any unitary `W` (`Wᴴ * W = 1`) and any matrix `B`, `(W * B).trace.re ≤ nucNorm B`. -/
lemma re_trace_unitary_mul_le_nucNorm {D : ℕ} {W B : Matrix (Fin D) (Fin D) ℂ}
    (hWl : Wᴴ * W = 1) :
    (W * B).trace.re ≤ nucNorm B := by
  obtain ⟨U, V, hUl, hUr, hVl, hVr, hSVD⟩ := exists_svd B
  let Q : Matrix (Fin D) (Fin D) ℂ := Vᴴ * W * U
  have hQl : Qᴴ * Q = 1 := by
    dsimp only [Q]
    calc (Vᴴ * W * U)ᴴ * (Vᴴ * W * U)
        = Uᴴ * (Wᴴ * (V * Vᴴ) * W) * U := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Uᴴ * (Wᴴ * W) * U := by rw [hVr, Matrix.mul_one]
      _ = 1 := by rw [hWl, Matrix.mul_one, hUl]
  have hQ_diag : ∀ r : Fin D, (Q r r).re ≤ 1 := fun r => by
    have hnorm : ‖Q r r‖ ^ 2 ≤ 1 := by
      have hcol : ∑ k : Fin D, ‖Q k r‖ ^ 2 = 1 := by
        have h := congrArg Complex.re (congrFun (congrFun hQl r) r)
        rw [Matrix.mul_apply, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum] at h
        simpa only [Matrix.conjTranspose_apply, Complex.star_def, re_conj_mul_self] using h
      exact hcol ▸ Finset.single_le_sum (f := fun k : Fin D => ‖Q k r‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
    have hle1 : ‖Q r r‖ ≤ 1 := by nlinarith [norm_nonneg (Q r r)]
    exact (Complex.re_le_norm (Q r r)).trans hle1
  let Dmat : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal (fun r => (singVal B r : ℂ))
  have hSVD' : B = U * Dmat * Vᴴ := hSVD
  have htr : (W * B).trace = (Q * Dmat).trace := by
    rw [hSVD']
    calc (W * (U * Dmat * Vᴴ)).trace
        = ((W * U * Dmat) * Vᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Vᴴ * (W * U * Dmat)).trace := Matrix.trace_mul_comm _ _
      _ = (Q * Dmat).trace := by dsimp only [Q]; simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace, Complex.re_sum]
  unfold nucNorm
  refine Finset.sum_le_sum fun r _ => ?_
  simp only [Dmat, Matrix.diag_apply, Matrix.mul_diagonal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  nlinarith [hQ_diag r, singVal_nonneg B r]

/-- **Triangle Inequality for the Nuclear Norm**: `nucNorm (A + B) ≤ nucNorm A + nucNorm B`. -/
lemma nucNorm_add_le {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℂ) :
    nucNorm (A + B) ≤ nucNorm A + nucNorm B := by
  obtain ⟨U, V, hUl, hUr, hVl, hVr, hSVD⟩ := exists_svd (A + B)
  let Dmat : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal (fun r => (singVal (A + B) r : ℂ))
  have hSVD' : A + B = U * Dmat * Vᴴ := hSVD
  let W : Matrix (Fin D) (Fin D) ℂ := V * Uᴴ
  have hWl : Wᴴ * W = 1 := by
    dsimp only [W]
    calc (V * Uᴴ)ᴴ * (V * Uᴴ) = U * (Vᴴ * V) * Uᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hVl, Matrix.mul_one, hUr]
  have heq : (W * (A + B)).trace.re = nucNorm (A + B) := by
    conv_lhs => rw [hSVD']
    have h1 : W * (U * Dmat * Vᴴ) = V * Dmat * Vᴴ := by
      dsimp only [W]
      calc V * Uᴴ * (U * Dmat * Vᴴ)
          = V * (Uᴴ * U) * Dmat * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * Dmat * Vᴴ := by rw [hUl, Matrix.mul_one]
    rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVl, Matrix.one_mul, Matrix.trace, Complex.re_sum]
    unfold nucNorm
    exact Finset.sum_congr rfl fun r _ => by simp [Dmat, Matrix.diag_apply, Complex.ofReal_re]
  rw [← heq, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (re_trace_unitary_mul_le_nucNorm hWl) (re_trace_unitary_mul_le_nucNorm hWl)

/-- **Cauchy–Schwarz Nuclear-Frobenius Product Bound**:
`nucNorm (X * Y) ≤ √(frobNormSq X) * √(frobNormSq Y)`. -/
lemma nucNorm_mul_le_frob {D r : ℕ} (X : Matrix (Fin D) (Fin r) ℂ) (Y : Matrix (Fin r) (Fin D) ℂ) :
    nucNorm (X * Y) ≤ Real.sqrt (frobNormSq X) * Real.sqrt (frobNormSq Y) := by
  obtain ⟨U, V, hUl, hUr, hVl, hVr, hSVD⟩ := exists_svd (X * Y)
  let Dmat : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal (fun i => (singVal (X * Y) i : ℂ))
  have hSVD' : X * Y = U * Dmat * Vᴴ := hSVD
  let X' : Matrix (Fin D) (Fin r) ℂ := Uᴴ * X
  let Y' : Matrix (Fin r) (Fin D) ℂ := Y * V
  have htr : nucNorm (X * Y) = (X' * Y').trace.re := by
    have h1 : X' * Y' = Dmat := by
      dsimp only [X', Y']
      calc Uᴴ * X * (Y * V) = Uᴴ * (X * Y) * V := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (U * Dmat * Vᴴ) * V := by rw [hSVD']
        _ = (Uᴴ * U) * Dmat * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = Dmat := by rw [hUl, hVl, Matrix.one_mul, Matrix.mul_one]
    rw [h1, Matrix.trace, Complex.re_sum]; unfold nucNorm
    exact Finset.sum_congr rfl fun i _ => by simp [Dmat, Matrix.diag_apply, Complex.ofReal_re]
  have hfX : frobNormSq X' = frobNormSq X :=
    frobNormSq_unitary_mul_left (by rw [Matrix.conjTranspose_conjTranspose]; exact hUr) X
  have hfY : frobNormSq Y' = frobNormSq Y := frobNormSq_unitary_mul_right hVr Y
  rw [htr, ← hfX, ← hfY, Matrix.trace, Complex.re_sum]
  have hstep1 : ∑ i : Fin D, ((X' * Y').diag i).re ≤ ∑ i : Fin D, ∑ k : Fin r, ‖X' i k‖ * ‖Y' k i‖ := by
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    exact (Complex.re_le_norm _).trans (norm_mul _ _).le
  refine hstep1.trans ?_
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin D × Fin r))
    (fun p => ‖X' p.1 p.2‖) (fun p => ‖Y' p.2 p.1‖)
  have hL : ∑ i : Fin D, ∑ k : Fin r, ‖X' i k‖ * ‖Y' k i‖ =
      ∑ p : Fin D × Fin r, ‖X' p.1 p.2‖ * ‖Y' p.2 p.1‖ :=
    (Fintype.sum_prod_type (fun p : Fin D × Fin r => ‖X' p.1 p.2‖ * ‖Y' p.2 p.1‖)).symm
  have hRX : ∑ p : Fin D × Fin r, ‖X' p.1 p.2‖ ^ 2 = frobNormSq X' := by
    rw [Fintype.sum_prod_type]; rfl
  have hRY : ∑ p : Fin D × Fin r, ‖Y' p.2 p.1‖ ^ 2 = frobNormSq Y' := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
  rw [hL, ← hRX, ← hRY]
  exact hcs

private lemma rank_mul_left_right_unit {F : Type*} [Field F] {D : ℕ}
    {U A V : Matrix (Fin D) (Fin D) F} (hU : IsUnit U.det) (hV : IsUnit V.det) :
    (U * A * V).rank = A.rank := by
  rw [matrix_rank_eq_finrank_toLin, matrix_rank_eq_finrank_toLin]
  have h1 : Module.finrank F (LinearMap.range (Matrix.toLin' (U * A * V))) =
      Module.finrank F (LinearMap.range (Matrix.toLin' (U * A))) := by
    rw [Matrix.toLin'_mul, LinearMap.range_comp_of_range_eq_top]
    exact LinearMap.range_eq_top.mpr (mulVec_surjective_of_isUnit_det hV)
  rw [h1, Matrix.toLin'_mul, LinearMap.range_comp]
  exact finrank_map_eq_of_inj (mulVec_injective_of_isUnit_det hU) (LinearMap.range (Matrix.toLin' A))

/-- Rank equals the number of strictly positive singular values. -/
lemma card_pos_singVal_eq_rank {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) :
    (Finset.univ.filter (fun r : Fin D => 0 < singVal B r)).card = B.rank := by
  classical
  obtain ⟨U, V, hUl, hUr, hVl, hVr, hSVD⟩ := exists_svd B
  have hU_unit : IsUnit U.det := by
    have h1 := congrArg Matrix.det hUl; rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h1)
  have hV_unit : IsUnit Vᴴ.det := by
    have h1 := congrArg Matrix.det hVr; rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h1)
  have hrk_eq : B.rank = (Matrix.diagonal (fun r => (singVal B r : ℂ))).rank := by
    conv_lhs => rw [hSVD]
    exact rank_mul_left_right_unit hU_unit hV_unit
  rw [hrk_eq]
  let S := Finset.univ.filter (fun r : Fin D => 0 < singVal B r)
  have hrange : LinearMap.range (Matrix.toLin' (Matrix.diagonal (fun r => (singVal B r : ℂ)))) =
      Submodule.span ℂ (Set.range fun r : S => (Pi.single r.1 (1 : ℂ) : Fin D → ℂ)) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      have hexp : Matrix.diagonal (fun r => (singVal B r : ℂ)) *ᵥ x =
          ∑ r : S, ((singVal B r.1 : ℂ) * x r.1) • (Pi.single r.1 (1 : ℂ) : Fin D → ℂ) := by
        ext i; simp only [Matrix.mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hi : i ∈ S
        · rw [Finset.sum_eq_single ⟨i, hi⟩]
          · simp
          · intro b _ hb
            have hne : i ≠ b.1 := fun h => hb (Subtype.ext h.symm)
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · have h0 : singVal B i = 0 :=
            le_antisymm (not_lt.mp (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) (singVal_nonneg B i)
          rw [h0, Complex.ofReal_zero, zero_mul]
          symm; exact Finset.sum_eq_zero fun b _ => by
            have hne : i ≠ b.1 := fun h => hi (h ▸ b.2)
            simp [hne]
      rw [Matrix.toLin'_apply, hexp]
      exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
      have hpos : 0 < singVal B r.1 := (Finset.mem_filter.mp r.2).2
      refine ⟨Pi.single r.1 ((singVal B r.1 : ℂ)⁻¹), ?_⟩
      ext i; simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal, Pi.single_apply]
      by_cases hi : i = r.1
      · subst hi; simp [Complex.ofReal_ne_zero.mpr hpos.ne']
      · simp [hi]
  have hli : LinearIndependent ℂ (fun r : S => (Pi.single r.1 (1 : ℂ) : Fin D → ℂ)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg r
    have h := congrFun hg r.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply] at h
    rw [Finset.sum_eq_single r] at h
    · simpa using h
    · intro b _ hb; simp [show r.1 ≠ b.1 from fun h' => hb (Subtype.ext h'.symm)]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [matrix_rank_eq_finrank_toLin, hrange, finrank_span_eq_card hli, Fintype.card_coe]

/-- **Rank-Frobenius Cauchy–Schwarz Bound**: `nucNorm B ≤ √(B.rank) * √(frobNormSq B)`. -/
lemma nucNorm_le_sqrt_rank_frob {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) :
    nucNorm B ≤ Real.sqrt (B.rank : ℝ) * Real.sqrt (frobNormSq B) := by
  let S := Finset.univ.filter (fun r : Fin D => 0 < singVal B r)
  have hsum_S : nucNorm B = ∑ r ∈ S, 1 * singVal B r := by
    unfold nucNorm
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun r _ => (one_mul _).symm
    · intro r _ hr
      have h0 : singVal B r = 0 :=
        le_antisymm (not_lt.mp (fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) (singVal_nonneg B r)
      rw [h0]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ : Fin D => (1 : ℝ)) (fun r => singVal B r)
  rw [hsum_S]
  refine hcs.trans ?_
  have h1 : ∑ _ ∈ S, (1 : ℝ) ^ 2 = (B.rank : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, one_pow, mul_one, ← card_pos_singVal_eq_rank B]
  have h2 : ∑ r ∈ S, (singVal B r) ^ 2 ≤ frobNormSq B := by
    rw [← sum_singVal_sq_eq_frobNormSq B]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
  rw [h1]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)

lemma nucNorm_le_sqrt_dim_frob {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) :
    nucNorm B ≤ Real.sqrt (D : ℝ) * Real.sqrt (frobNormSq B) := by
  refine (nucNorm_le_sqrt_rank_frob B).trans ?_
  have hrk_le : B.rank ≤ D := by
    rw [matrix_rank_eq_finrank_toLin]
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range (Matrix.toLin' B))
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hrk_le)) (Real.sqrt_nonneg _)

/-- Continuity of `nucNorm` on `Matrix (Fin D) (Fin D) ℂ`. -/
lemma continuous_nucNorm {D : ℕ} : Continuous (nucNorm (D := D)) := by
  let f : (Fin D → Fin D → ℂ) → ℝ := fun A => nucNorm (Matrix.of A)
  suffices hf : Continuous f by exact hf
  rw [Metric.continuous_iff]
  intro A ε hε
  have hLip : ∀ X Y : Matrix (Fin D) (Fin D) ℂ,
      |nucNorm X - nucNorm Y| ≤ Real.sqrt (D : ℝ) * Real.sqrt (frobNormSq (X - Y)) := fun X Y => by
    have h1 : nucNorm X - nucNorm Y ≤ nucNorm (X - Y) := by
      have h := nucNorm_add_le (X - Y) Y; rw [sub_add_cancel] at h; linarith
    have h2 : nucNorm Y - nucNorm X ≤ nucNorm (X - Y) := by
      have h := nucNorm_add_le (Y - X) X; rw [sub_add_cancel] at h
      have hneg : nucNorm (Y - X) = nucNorm (X - Y) := by
        have heq : Y - X = (-1 : ℂ) • (X - Y) := by ext p q; simp
        rw [heq, nucNorm_smul]; simp
      linarith
    exact (abs_le.mpr ⟨by linarith, h1⟩).trans (nucNorm_le_sqrt_dim_frob (X - Y))
  let M : ℝ := (D : ℝ) * Real.sqrt (D : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM_pos, fun B hdist => ?_⟩
  rw [Real.dist_eq]
  have hfrob : frobNormSq (Matrix.of B - Matrix.of A) ≤ ((D : ℝ) * dist B A) ^ 2 := by
    unfold frobNormSq
    have hentry : ∀ p q : Fin D, ‖(Matrix.of B - Matrix.of A) p q‖ ≤ dist B A := fun p q => by
      have h1 : dist (B p) (A p) ≤ dist B A := dist_le_pi_dist B A p
      have h2 : dist (B p q) (A p q) ≤ dist (B p) (A p) := dist_le_pi_dist (B p) (A p) q
      simpa [dist_eq_norm] using h2.trans h1
    calc ∑ p : Fin D, ∑ q : Fin D, ‖(Matrix.of B - Matrix.of A) p q‖ ^ 2
        ≤ ∑ _p : Fin D, ∑ _q : Fin D, (dist B A) ^ 2 :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hentry p q) 2
      _ = ((D : ℝ) * dist B A) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hsqrt : Real.sqrt (frobNormSq (Matrix.of B - Matrix.of A)) ≤ (D : ℝ) * dist B A := by
    refine (Real.sqrt_le_sqrt hfrob).trans_eq ?_
    exact Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg D) dist_nonneg)
  calc |f B - f A|
      ≤ Real.sqrt (D : ℝ) * Real.sqrt (frobNormSq (Matrix.of B - Matrix.of A)) := hLip (Matrix.of B) (Matrix.of A)
    _ ≤ Real.sqrt (D : ℝ) * ((D : ℝ) * dist B A) := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    _ = ((D : ℝ) * Real.sqrt (D : ℝ)) * dist B A := by ring
    _ ≤ M * dist B A := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) dist_nonneg
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- **Determinant AM–GM for Nuclear Norm**: for `1 ≤ k` and `B : Mat_k(ℂ)`,
`k * ‖B.det‖^(1/k) ≤ nucNorm B`. -/
lemma nucNorm_det_amgm {k : ℕ} (hk : 1 ≤ k) (B : Matrix (Fin k) (Fin k) ℂ) :
    (k : ℝ) * ‖B.det‖ ^ ((1 : ℝ) / (k : ℝ)) ≤ nucNorm B := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨U, V, hUl, _, hVl, _, hSVD⟩ := exists_svd B
  have hdet_eq : ‖B.det‖ = ∏ r : Fin k, singVal B r := by
    conv_lhs => rw [hSVD]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_mul, norm_prod]
    have hU1 : ‖U.det‖ = 1 := by
      have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ => ‖M.det‖) hUl
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, norm_mul, norm_one,
        Complex.star_def, Complex.norm_conj] at h
      nlinarith [norm_nonneg U.det]
    have hV1 : ‖Vᴴ.det‖ = 1 := by
      have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ => ‖M.det‖) hVl
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, norm_mul, norm_one,
        Complex.star_def, Complex.norm_conj] at h
      rw [Matrix.det_conjTranspose, Complex.star_def, Complex.norm_conj]
      nlinarith [norm_nonneg V.det]
    rw [hU1, one_mul, hV1, mul_one]
    exact Finset.prod_congr rfl fun r _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (singVal_nonneg B r)]
  rw [hdet_eq]
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin k))
    (fun _ => (1 : ℝ) / (k : ℝ)) (singVal B)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hkpos.ne'])
    (fun r _ => singVal_nonneg B r)
  have hL : ∏ r : Fin k, (singVal B r) ^ ((1 : ℝ) / (k : ℝ)) =
      (∏ r : Fin k, singVal B r) ^ ((1 : ℝ) / (k : ℝ)) :=
    (finset_prod_rpow_eq Finset.univ (singVal B) (fun r _ => singVal_nonneg B r) _).symm
  have hR : ∑ r : Fin k, (1 : ℝ) / (k : ℝ) * singVal B r = nucNorm B / (k : ℝ) := by
    rw [← Finset.mul_sum]; unfold nucNorm; ring
  rw [hL, hR] at hamgm
  have hmul := (le_div_iff₀ hkpos).mp hamgm
  linarith

/-- **Compact Rank-`r` Square-Root SVD Factorization**:
Every `B : Mat_D(ℂ)` of rank `r = B.rank` factors as `B = B_fac * A_fac` (`B_fac : D × r`, `A_fac : r × D`)
with `frobNormSq B_fac = nucNorm B`, `frobNormSq A_fac = nucNorm B`, `tr (B_fac * B_facᴴ) = nucNorm B`,
and `tr (A_facᴴ * A_fac) = nucNorm B`. -/
lemma exists_compact_svd_fac {D : ℕ} (B : Matrix (Fin D) (Fin D) ℂ) :
    ∃ (B_fac : Matrix (Fin D) (Fin B.rank) ℂ) (A_fac : Matrix (Fin B.rank) (Fin D) ℂ),
      B = B_fac * A_fac ∧
      (B_fac * B_facᴴ).trace.re = nucNorm B ∧
      (A_facᴴ * A_fac).trace.re = nucNorm B := by
  obtain ⟨U, V, hUl, hUr, hVl, hVr, hSVD⟩ := exists_svd B
  let r := B.rank
  have hr_le : r ≤ D := by
    dsimp only [r]; rw [matrix_rank_eq_finrank_toLin]
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range (Matrix.toLin' B))
  let Spos := Finset.univ.filter (fun j : Fin D => 0 < singVal B j)
  have hScard : Spos.card = r := card_pos_singVal_eq_rank B
  have hzero_ge : ∀ j : Fin D, r ≤ j.1 → singVal B j = 0 := fun j hj => by
    by_contra hne
    have hpos : 0 < singVal B j := lt_of_le_of_ne (singVal_nonneg B j) (Ne.symm hne)
    have hsub : Finset.univ.filter (fun i : Fin D => i.1 ≤ j.1) ⊆ Spos := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hpos (singVal_antitone B (Finset.mem_filter.mp hi).2)⟩
    have hc1 := Finset.card_le_card hsub
    have hc2 : (Finset.univ.filter (fun i : Fin D => i.1 ≤ j.1)).card = j.1 + 1 := by
      have heq : Finset.univ.filter (fun i : Fin D => i.1 ≤ j.1) =
          Finset.image (Fin.castLEEmb j.2) Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨i.1, by omega⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact Nat.le_of_lt_succ a.2⟩
      rw [heq, Finset.card_image_of_injective _ (Fin.castLEEmb j.2).injective, Finset.card_univ, Fintype.card_fin]
    omega
  let B_fac : Matrix (Fin D) (Fin r) ℂ :=
    Matrix.of fun p a => U p ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩ * (Real.sqrt (singVal B ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩) : ℂ)
  let A_fac : Matrix (Fin r) (Fin D) ℂ :=
    Matrix.of fun a q => (Real.sqrt (singVal B ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩) : ℂ) * (Vᴴ) ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩ q
  refine ⟨B_fac, A_fac, ?_, ?_, ?_⟩
  · conv_lhs => rw [hSVD]
    ext p q
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, B_fac, A_fac, Matrix.of_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin D => j.1 < r)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin D => ¬ j.1 < r),
        U p j * (singVal B j : ℂ) * (Vᴴ) j q = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [hzero_ge j (Nat.le_of_not_lt (Finset.mem_filter.mp hj).2)]; simp
    rw [h0, add_zero]
    refine (Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin r))
      (fun _ _ => Finset.mem_univ _) (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun a _ => ⟨⟨a.1, lt_of_lt_of_le a.2 hr_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
      (fun j hj => ?_))
    have hsq : (Real.sqrt (singVal B j) : ℂ) * (Real.sqrt (singVal B j) : ℂ) = (singVal B j : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (singVal_nonneg B j)]
    calc U p j * (singVal B j : ℂ) * (Vᴴ) j q
        = U p j * ((Real.sqrt (singVal B j) : ℂ) * (Real.sqrt (singVal B j) : ℂ)) * (Vᴴ) j q := by rw [hsq]
      _ = U p j * (Real.sqrt (singVal B j) : ℂ) * ((Real.sqrt (singVal B j) : ℂ) * (Vᴴ) j q) := by ring
  · rw [Matrix.trace_mul_comm, Matrix.trace, Complex.re_sum]
    have hgram : ∀ a : Fin r, (B_facᴴ * B_fac) a a = (singVal B ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩ : ℂ) := fun a => by
      rw [Matrix.mul_apply]
      have hfac : ∑ p : Fin D, (B_facᴴ) a p * B_fac p a =
          (singVal B ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩ : ℂ) * (Uᴴ * U) ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩ ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩ := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Matrix.conjTranspose_apply, B_fac, Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hsq : (Real.sqrt (singVal B ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩) : ℂ) *
            (Real.sqrt (singVal B ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩) : ℂ) = (singVal B ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩ : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (singVal_nonneg B _)]
        rw [← hsq]; ring
      rw [hfac, hUl, Matrix.one_apply_eq, mul_one]
    simp_rw [Matrix.diag_apply, hgram, Complex.ofReal_re]
    unfold nucNorm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin D => j.1 < r)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin D => ¬ j.1 < r), singVal B j = 0 :=
      Finset.sum_eq_zero fun j hj => hzero_ge j (Nat.le_of_not_lt (Finset.mem_filter.mp hj).2)
    rw [h0, add_zero]
    exact (Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin r))
      (fun _ _ => Finset.mem_univ _) (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun a _ => ⟨⟨a.1, lt_of_lt_of_le a.2 hr_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
      (fun _ _ => rfl)).symm
  · rw [Matrix.trace_mul_comm, Matrix.trace, Complex.re_sum]
    have hgram : ∀ a : Fin r, (A_fac * A_facᴴ) a a = (singVal B ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩ : ℂ) := fun a => by
      rw [Matrix.mul_apply]
      have hfac : ∑ q : Fin D, A_fac a q * (A_facᴴ) q a =
          (singVal B ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩ : ℂ) * (Vᴴ * V) ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩ ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩ := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
        simp only [A_fac, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul', star_star]
        rw [Complex.star_def, Complex.conj_ofReal]
        have hsq : (Real.sqrt (singVal B ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩) : ℂ) *
            (Real.sqrt (singVal B ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩) : ℂ) = (singVal B ⟨a.1, lt_of_lt_of_le a.2 hr_le⟩ : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (singVal_nonneg B _)]
        rw [← hsq]; ring
      rw [hfac, hVl, Matrix.one_apply_eq, mul_one]
    simp_rw [Matrix.diag_apply, hgram, Complex.ofReal_re]
    unfold nucNorm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin D => j.1 < r)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin D => ¬ j.1 < r), singVal B j = 0 :=
      Finset.sum_eq_zero fun j hj => hzero_ge j (Nat.le_of_not_lt (Finset.mem_filter.mp hj).2)
    rw [h0, add_zero]
    exact (Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin r))
      (fun _ _ => Finset.mem_univ _) (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun a _ => ⟨⟨a.1, lt_of_lt_of_le a.2 hr_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
      (fun _ _ => rfl)).symm

end SingularValuesAndNuclearNorm

/-! ## Section 2: Primal Excess-Rank Bound & Nuclear Two-Filtration Bound -/

section NuclearTwoFiltration

variable {K : Type} [Field K] [NumberField K]

/-- **Primal Excess-Rank Logarithmic Lower Bound**:
For every number field `K`, dimension `D ≥ 2`, and strictly full `M : ι → Mat_D(K)` with rank sum
`R = ∑ i, (M i).rank ≥ D + 1`, we have `(1 / 2) * log (R - D + 1) ≤ DB M`. -/
theorem strictlyFull_DB_ge_half_log_excess_add_one {D : ℕ} (hD : 2 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M) :
    (1 / 2 : ℝ) * Real.log ((((∑ i : ι, (M i).rank) - D + 1 : ℕ) : ℝ)) ≤ DB M := by
  classical
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR_ge : D + 1 ≤ ∑ i : ι, (M i).rank := sum_rank_ge_dim_add_one hstrict hD
  let R : ℕ := ∑ i : ι, (M i).rank
  let k : ℕ := R - D
  have hk_pos : 1 ≤ k := by omega
  have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine DB_ge_of_degZero_energy_bound (by omega : 1 ≤ D) hstrict.1 fun P hfin hdegE hdegF => ?_
  obtain ⟨a, b, ha_anti, hb_anti, ha_sum, hb_sum, hcmp⟩ :=
    two_filtration_comparison_bound hD hstrict P hfin hdegE hdegF
  let p : ℝ := Real.exp (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨0, by omega⟩)
  let t : ℝ := Real.exp ((1 / ((D - 1 : ℕ) : ℝ)) *
    ∑ i : Fin (D - 1), (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩))
  have hp_pos : 0 < p := Real.exp_pos _
  have ht_pos : 0 < t := Real.exp_pos _
  have hDm1_pos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- `p * t^(D - 1) = 1`!
  have hsum_sup : (∑ i : Fin (D - 1), (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩)) +
      (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨0, by omega⟩) = 0 := by
    have ha_split : ∑ i : Fin D, a i = (∑ i : Fin (D - 1), a ⟨i.1, by omega⟩) + a ⟨D - 1, by omega⟩ := by
      have h1 : (∑ i : Fin D, a i) = ∑ i : Fin ((D - 1) + 1), a ⟨i.1, by omega⟩ :=
        Fintype.sum_equiv (finCongr (by omega : D = (D - 1) + 1)) _ _ fun _ => rfl
      rw [h1, Fin.sum_univ_castSucc]; rfl
    have hb_split : ∑ j : Fin D, b j = b ⟨0, by omega⟩ + ∑ i : Fin (D - 1), b ⟨i.1 + 1, by omega⟩ := by
      have h1 : (∑ j : Fin D, b j) = ∑ j : Fin ((D - 1) + 1), b ⟨j.1, by omega⟩ :=
        Fintype.sum_equiv (finCongr (by omega : D = (D - 1) + 1)) _ _ fun _ => rfl
      rw [h1, Fin.sum_univ_succ]; rfl
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hpt : p * t ^ (D - 1) = 1 := by
    dsimp only [p, t]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have hexp0 : (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨0, by omega⟩) +
        ((D - 1 : ℕ) : ℝ) * (1 / ((D - 1 : ℕ) : ℝ) *
          ∑ i : Fin (D - 1), (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩)) = 0 := by
      have hc : ((D - 1 : ℕ) : ℝ) * (1 / ((D - 1 : ℕ) : ℝ)) = 1 := by field_simp [hDm1_pos.ne']
      calc (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨0, by omega⟩) +
            ((D - 1 : ℕ) : ℝ) * (1 / ((D - 1 : ℕ) : ℝ) *
              ∑ i : Fin (D - 1), (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩))
          = (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨0, by omega⟩) +
            (((D - 1 : ℕ) : ℝ) * (1 / ((D - 1 : ℕ) : ℝ))) *
              ∑ i : Fin (D - 1), (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩) := by ring
        _ = 0 := by rw [hc, one_mul]; linarith
    rw [hexp0, Real.exp_zero]
  -- Superdiagonal AM–GM: `(D - 1) * t ≤ ∑_{i < D - 1} exp(2 a_i - 2 b_{i+1})`!
  have hsup_ge : ((D - 1 : ℕ) : ℝ) * t ≤ ∑ i : Fin (D - 1), Real.exp (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩) := by
    have ham := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin (D - 1)))
      (fun _ => (1 : ℝ) / ((D - 1 : ℕ) : ℝ))
      (fun i => Real.exp (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩))
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hDm1_pos.ne'])
      (fun _ _ => (Real.exp_pos _).le)
    have hL : ∏ i : Fin (D - 1), (Real.exp (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩)) ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ)) = t := by
      simp_rw [← Real.exp_mul]
      rw [← Real.exp_sum, ← Finset.sum_mul, mul_comm]
    rw [hL, ← Finset.mul_sum] at ham
    have h1 := mul_le_mul_of_nonneg_left ham hDm1_pos.le
    calc ((D - 1 : ℕ) : ℝ) * t
        ≤ ((D - 1 : ℕ) : ℝ) * ((1 : ℝ) / ((D - 1 : ℕ) : ℝ) *
          ∑ i : Fin (D - 1), Real.exp (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩)) := h1
      _ = _ := by field_simp [hDm1_pos.ne']
  -- Endpoint monotonicity: `p ≤ exp(2 a_0 - 2 b_0)` and `p ≤ exp(2 a_{D-1} - 2 b_{D-1})`!
  have hep1 : p ≤ Real.exp (2 * a ⟨0, by omega⟩ - 2 * b ⟨0, by omega⟩) :=
    Real.exp_le_exp.mpr (by linarith [ha_anti (show (⟨0, by omega⟩ : Fin D) ≤ ⟨D - 1, by omega⟩ from Nat.zero_le _)])
  have hep2 : p ≤ Real.exp (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨D - 1, by omega⟩) :=
    Real.exp_le_exp.mpr (by linarith [hb_anti (show (⟨0, by omega⟩ : Fin D) ≤ ⟨D - 1, by omega⟩ from Nat.zero_le _)])
  -- Weighted AM–GM on `(t, ..., t, (k + 1) * p)` with weights `((D - 1)/D, 1/D)`:
  -- `D * exp(log(k + 1) / D) = D * (k + 1)^(1/D) ≤ (D - 1) * t + (k + 1) * p`!
  have hRHS_ge : (D : ℝ) * Real.exp (2 * ((1 / 2 : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) / (D : ℝ)) ≤
      ((D - 1 : ℕ) : ℝ) * t + ((k + 1 : ℕ) : ℝ) * p := by
    have ham := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := ((D - 1 : ℕ) : ℝ) / (D : ℝ)) (w₂ := (1 : ℝ) / (D : ℝ))
      (p₁ := t) (p₂ := ((k + 1 : ℕ) : ℝ) * p)
      (by positivity) (by positivity)
      ht_pos.le (mul_nonneg hkp1_pos.le hp_pos.le)
      (by have : ((D - 1 : ℕ) : ℝ) + 1 = (D : ℝ) := by exact_mod_cast (show D - 1 + 1 = D by omega)
          rw [← add_div, this, div_self hDpos.ne'])
    have hL : t ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) * (((k + 1 : ℕ) : ℝ) * p) ^ ((1 : ℝ) / (D : ℝ)) =
        Real.exp (2 * ((1 / 2 : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) / (D : ℝ)) := by
      rw [Real.mul_rpow hkp1_pos.le hp_pos.le]
      have hpow : t ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) * p ^ ((1 : ℝ) / (D : ℝ)) = 1 := by
        rw [div_eq_mul_inv, Real.rpow_mul ht_pos.le, Real.rpow_natCast,
          one_div, ← Real.mul_rpow (pow_nonneg ht_pos.le _) hp_pos.le, mul_comm, hpt, Real.one_rpow]
      calc t ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * p ^ ((1 : ℝ) / (D : ℝ)))
          = ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * (t ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) * p ^ ((1 : ℝ) / (D : ℝ))) := by ring
        _ = ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by rw [hpow, mul_one]
        _ = Real.exp (Real.log ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / (D : ℝ))) := Real.rpow_def_of_pos hkp1_pos _
        _ = Real.exp (2 * ((1 / 2 : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) / (D : ℝ)) := by congr 1; ring
    rw [hL] at ham
    have hmul := mul_le_mul_of_nonneg_left ham hDpos.le
    calc (D : ℝ) * Real.exp (2 * ((1 / 2 : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) / (D : ℝ))
        ≤ (D : ℝ) * ((((D - 1 : ℕ) : ℝ) / (D : ℝ)) * t + ((1 : ℝ) / (D : ℝ)) * (((k + 1 : ℕ) : ℝ) * p)) := hmul
      _ = ((D - 1 : ℕ) : ℝ) * t + ((k + 1 : ℕ) : ℝ) * p := by field_simp [hDpos.ne']
  have hcast_k : ((k + 1 : ℕ) : ℝ) = ((R - D - 1 : ℕ) : ℝ) + 2 := by
    have : k + 1 = (R - D - 1) + 2 := by omega
    exact_mod_cast this
  have hcomb : ((D - 1 : ℕ) : ℝ) * t + ((k + 1 : ℕ) : ℝ) * p ≤
      (∑ i : Fin (D - 1), Real.exp (2 * a ⟨i.1, by omega⟩ - 2 * b ⟨i.1 + 1, by omega⟩)) +
        Real.exp (2 * a ⟨0, by omega⟩ - 2 * b ⟨0, by omega⟩) +
        Real.exp (2 * a ⟨D - 1, by omega⟩ - 2 * b ⟨D - 1, by omega⟩) +
        ((R - D - 1 : ℕ) : ℝ) * p := by
    rw [hcast_k]; linarith
  exact hRHS_ge.trans (hcomb.trans hcmp)

/-- **Single-Slice Nuclear HN Weighted Lower Bound**:
Analogous to `slice_hn_weighted_frob_bound`, using `Φ t = Real.exp t` instead of `exp (2 * t)`. -/
lemma slice_hn_weighted_nuc_bound {D : ℕ} (P : AdelicPair K D) (A : Matrix (Fin D) (Fin D) K)
    (hfin : P.IsFinContractiveMat A)
    (hnE : HNFiltration P.metricE) (hnF : HNFiltration P.metricF) :
    ∃ (f : Fin hnE.p → Fin hnF.p → ℕ),
      (∀ (r : Fin (hnE.p + 1)) (s : Fin (hnF.p + 1)),
        ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < r.1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), f i j =
        Module.finrank K (hnE.sub r) -
          Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' A) (hnF.sub s))) ∧
      ∑ i : Fin hnE.p, ∑ j : Fin hnF.p, (f i j : ℝ) * Real.exp (hnE.slope_val i - hnF.slope_val j) ≤
        ∑ v : InfinitePlace K, infWeight v * nucNorm (P.archOp v A) := by
  classical
  obtain ⟨Q_src, Q_tgt, isrc, jtgt, rk, cEmb, dEmb, _, _, _, _, _, _, _, hcum_f, htop_pos, hwt⟩ :=
    slice_hn_bruhat_weighted_log_bound P A hfin hnE hnF
  let f : Fin hnE.p → Fin hnF.p → ℕ := fun i j =>
    (Finset.univ.filter fun h : Fin rk => isrc (cEmb h) = i ∧ jtgt (dEmb h) = j).card
  refine ⟨f, hcum_f, ?_⟩
  have hrk : rk ≤ D := by have := Fintype.card_le_of_injective cEmb cEmb.injective; simpa using this
  let θ : Fin rk → ℝ := fun h => hnE.slope_val (isrc (cEmb h)) - hnF.slope_val (jtgt (dEmb h))
  let σθ : Equiv.Perm (Fin rk) := Tuple.sort (fun h : Fin rk => -θ h)
  let x : Fin rk → ℝ := fun r =>
    (1 / 2 : ℝ) * ∑ v : InfinitePlace K, infWeight v * Real.log (singValSq (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hrk⟩)
  have h1 := hwt Real.exp (fun _ => (Real.exp_pos _).le) (fun _ _ hab => Real.exp_le_exp.mpr hab)
  have hgroup : ∑ i : Fin hnE.p, ∑ j : Fin hnF.p, (f i j : ℝ) * Real.exp (hnE.slope_val i - hnF.slope_val j) =
      ∑ r : Fin rk, Real.exp (θ (σθ r)) := by
    have hsum_h : ∑ p : Fin hnE.p × Fin hnF.p, (f p.1 p.2 : ℝ) * Real.exp (hnE.slope_val p.1 - hnF.slope_val p.2) =
        ∑ h : Fin rk, Real.exp (θ h) := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun h : Fin rk => (isrc (cEmb h), jtgt (dEmb h)))
        (t := (Finset.univ : Finset (Fin hnE.p × Fin hnF.p))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
      have hfilt : Finset.univ.filter (fun h : Fin rk => (isrc (cEmb h), jtgt (dEmb h)) = (i, j)) =
          Finset.univ.filter (fun h : Fin rk => isrc (cEmb h) = i ∧ jtgt (dEmb h) = j) := by
        ext h; simp [Prod.ext_iff]
      rw [hfilt]
      have hconst : ∀ h ∈ Finset.univ.filter (fun h : Fin rk => isrc (cEmb h) = i ∧ jtgt (dEmb h) = j),
          Real.exp (θ h) = Real.exp (hnE.slope_val i - hnF.slope_val j) := fun h hh => by
        have ⟨hi, hj⟩ := (Finset.mem_filter.mp hh).2
        simp [θ, hi, hj]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [← Fintype.sum_prod_type', hsum_h]
    exact (Fintype.sum_equiv σθ _ _ fun _ => rfl).symm
  have hjensen : ∀ r : Fin rk,
      Real.exp (x r) ≤ ∑ v : InfinitePlace K, infWeight v * singVal (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hrk⟩ := fun r => by
    have hpos_sv : ∀ v : InfinitePlace K, 0 < singVal (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hrk⟩ := fun v =>
      Real.sqrt_pos.mpr (htop_pos v r)
    have hlog := weighted_jensen_log Finset.univ infWeight
      (fun v => singVal (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hrk⟩)
      (fun v _ => infWeight_nonneg v) (sum_infWeight_eq_one K) (fun v _ => hpos_sv v)
    have hx_eq : x r = ∑ v : InfinitePlace K, infWeight v * Real.log (singVal (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hrk⟩) := by
      dsimp only [x]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold singVal; rw [Real.log_sqrt (singValSq_nonneg _ _)]; ring
    rw [hx_eq]
    have hsum_pos : 0 < ∑ v : InfinitePlace K, infWeight v * singVal (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hrk⟩ := by
      have h1' : 0 < (1 : ℝ) := one_pos
      rw [← sum_infWeight_eq_one K] at h1'
      obtain ⟨v0, _, hv0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1'.ne'
      exact Finset.sum_pos' (fun v _ => mul_nonneg (infWeight_nonneg v) (singVal_nonneg _ _))
        ⟨v0, Finset.mem_univ v0, mul_pos (infWeight_pos v0) (hpos_sv v0)⟩
    exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hsum_pos)
  have htan : ∀ r : Fin rk, Real.exp (θ (σθ r)) * (1 + x r - θ (σθ r)) ≤ Real.exp (x r) := fun r => by
    have h2 := Real.add_one_le_exp (x r - θ (σθ r))
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (θ (σθ r))).le
    rw [← Real.exp_add] at hmul
    have harg : θ (σθ r) + (x r - θ (σθ r)) = x r := by ring
    rw [harg] at hmul; linarith
  have hsv_sum : ∀ v : InfinitePlace K,
      ∑ r : Fin rk, singVal (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hrk⟩ ≤ nucNorm (P.archOp v A) := fun v => by
    unfold nucNorm
    let emb : Fin rk ↪ Fin D := Fin.castLEEmb hrk
    calc ∑ r : Fin rk, singVal (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hrk⟩
        = ∑ r ∈ Finset.image emb Finset.univ, singVal (P.archOp v A) r :=
          (Finset.sum_image (fun _ _ _ _ h => emb.injective h)).symm
      _ ≤ ∑ r : Fin D, singVal (P.archOp v A) r :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun r _ _ => singVal_nonneg _ r)
  have hsum_tan : ∑ r : Fin rk, Real.exp (θ (σθ r)) ≤ ∑ r : Fin rk, Real.exp (x r) := by
    have hlin : ∑ r : Fin rk, Real.exp (θ (σθ r)) * (1 + x r - θ (σθ r)) =
        (∑ r : Fin rk, Real.exp (θ (σθ r))) +
        ((∑ r : Fin rk, Real.exp (θ (σθ r)) * x r) - ∑ r : Fin rk, Real.exp (θ (σθ r)) * θ (σθ r)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hle : ∑ r : Fin rk, Real.exp (θ (σθ r)) * (1 + x r - θ (σθ r)) ≤ ∑ r : Fin rk, Real.exp (x r) :=
      Finset.sum_le_sum fun r _ => htan r
    linarith
  rw [hgroup]
  calc ∑ r : Fin rk, Real.exp (θ (σθ r))
      ≤ ∑ r : Fin rk, Real.exp (x r) := hsum_tan
    _ ≤ ∑ r : Fin rk, ∑ v : InfinitePlace K, infWeight v * singVal (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hrk⟩ :=
        Finset.sum_le_sum fun r _ => hjensen r
    _ = ∑ v : InfinitePlace K, infWeight v * ∑ r : Fin rk, singVal (P.archOp v A) ⟨r.1, lt_of_lt_of_le r.2 hrk⟩ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ v : InfinitePlace K, infWeight v * nucNorm (P.archOp v A) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hsv_sum v) (infWeight_nonneg v)

set_option maxHeartbeats 1200000 in
/-- **Two-Filtration Nuclear Comparison Bound** (exact nuclear analogue of `two_filtration_comparison_bound`):
For any strictly full `M : ι → Mat_D(K)` (`D ≥ 2`) and any finite-contractive `P : AdelicPair K D`
with `deg P.metricE ⊤ = 0`, `deg P.metricF ⊤ = 0`, for ANY HN filtrations `(hnE, hnF)` of
`(P.metricE, P.metricF)`, their repeated length-`D` slope lists `a, b : Fin D → ℝ` satisfy:
`∑_{i < D-1} exp(a_i - b_{i+1}) + exp(a_0 - b_0) + exp(a_{D-1} - b_{D-1}) + (R - D - 1) exp(a_{D-1} - b_0) ≤ ∑_{v|∞} n_v ∑_i nucNorm (P.archOp v (M i))`. -/
theorem two_filtration_nuclear_comparison_bound {D : ℕ} (hD : 2 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M)
    (P : AdelicPair K D) (hfin : P.IsFinContractive M)
    (hdegE : deg P.metricE ⊤ = 0) (hdegF : deg P.metricF ⊤ = 0)
    (hnE : HNFiltration P.metricE) (hnF : HNFiltration P.metricF) :
    let R : ℕ := ∑ i : ι, (M i).rank
    ∃ (a b : Fin D → ℝ),
      Antitone a ∧ Antitone b ∧
      ∑ i : Fin D, a i = 0 ∧ ∑ j : Fin D, b j = 0 ∧
      (∀ i : Fin hnE.p, ∃ idx : Fin D, a idx = hnE.slope_val i) ∧
      (∀ j : Fin hnF.p, ∃ idx : Fin D, b idx = hnF.slope_val j) ∧
      (∑ i : Fin (D - 1), Real.exp (a ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩)) +
        Real.exp (a ⟨0, by omega⟩ - b ⟨0, by omega⟩) +
        Real.exp (a ⟨D - 1, by omega⟩ - b ⟨D - 1, by omega⟩) +
        ((R - D - 1 : ℕ) : ℝ) * Real.exp (a ⟨D - 1, by omega⟩ - b ⟨0, by omega⟩) ≤
      ∑ v : InfinitePlace K, infWeight v * ∑ i : ι, nucNorm (P.archOp v (M i)) := by
  classical
  intro R
  have hslice : ∀ l : ι, ∃ f : Fin hnE.p → Fin hnF.p → ℕ,
      (∀ (r : Fin (hnE.p + 1)) (s : Fin (hnF.p + 1)),
        ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < r.1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), f i j =
        Module.finrank K (hnE.sub r) -
          Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s))) ∧
      ∑ i : Fin hnE.p, ∑ j : Fin hnF.p, (f i j : ℝ) * Real.exp (hnE.slope_val i - hnF.slope_val j) ≤
        ∑ v : InfinitePlace K, infWeight v * nucNorm (P.archOp v (M l)) :=
    fun l => slice_hn_weighted_nuc_bound P (M l) (hfin l) hnE hnF
  choose f_sl hf_cum hf_bd using hslice
  let Ftot : Fin hnE.p → Fin hnF.p → ℕ := fun i j => ∑ l : ι, f_sl l i j
  have hT_ge_Ftot : ∑ i : Fin hnE.p, ∑ j : Fin hnF.p,
        (Ftot i j : ℝ) * Real.exp (hnE.slope_val i - hnF.slope_val j) ≤
      ∑ v : InfinitePlace K, infWeight v * ∑ l : ι, nucNorm (P.archOp v (M l)) := by
    calc ∑ i : Fin hnE.p, ∑ j : Fin hnF.p, (Ftot i j : ℝ) * Real.exp (hnE.slope_val i - hnF.slope_val j)
        = ∑ l : ι, ∑ i : Fin hnE.p, ∑ j : Fin hnF.p,
            (f_sl l i j : ℝ) * Real.exp (hnE.slope_val i - hnF.slope_val j) := by
          simp_rw [Ftot, Nat.cast_sum, Finset.sum_mul]
          have hswap_j : ∀ i : Fin hnE.p,
              ∑ j : Fin hnF.p, ∑ l : ι, (f_sl l i j : ℝ) * Real.exp (hnE.slope_val i - hnF.slope_val j) =
              ∑ l : ι, ∑ j : Fin hnF.p, (f_sl l i j : ℝ) * Real.exp (hnE.slope_val i - hnF.slope_val j) :=
            fun _ => Finset.sum_comm
          simp_rw [hswap_j]; exact Finset.sum_comm
      _ ≤ ∑ l : ι, ∑ v : InfinitePlace K, infWeight v * nucNorm (P.archOp v (M l)) :=
          Finset.sum_le_sum fun l _ => hf_bd l
      _ = ∑ v : InfinitePlace K, infWeight v * ∑ l : ι, nucNorm (P.archOp v (M l)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
  -- Expand `hnE.slope_val` and `hnF.slope_val` to repeated length-`D` lists `a, b : Fin D → ℝ`!
  have hex_layer : ∀ (E : AdelicMetric K D) (hn : HNFiltration E) (k : Fin D),
      ∃ i : Fin hn.p, Module.finrank K (hn.sub i.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hn.sub i.succ) := by
    intro E hn k
    have htop : Module.finrank K (hn.sub ⟨hn.p, Nat.lt_succ_self hn.p⟩) = D := by
      rw [hn.top_eq, finrank_top, Module.finrank_fin_fun]
    have hbot : Module.finrank K (hn.sub 0) = 0 := by rw [hn.bot_eq, finrank_bot]
    have hind : ∀ m : ℕ, (hm : m ≤ hn.p) → k.1 < Module.finrank K (hn.sub ⟨m, by omega⟩) →
        ∃ i : Fin hn.p, i.1 < m ∧
          Module.finrank K (hn.sub i.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hn.sub i.succ) := by
      intro m; induction m with
      | zero => intro _ hlt; change k.1 < Module.finrank K (hn.sub 0) at hlt; omega
      | succ m' ih =>
        intro hm hlt
        by_cases hle : Module.finrank K (hn.sub ⟨m', by omega⟩) ≤ k.1
        · exact ⟨⟨m', by omega⟩, Nat.lt_succ_self m', hle, hlt⟩
        · obtain ⟨i, hi, h1, h2⟩ := ih (by omega) (by omega)
          exact ⟨i, by omega, h1, h2⟩
    obtain ⟨i, _, h1, h2⟩ := hind hn.p le_rfl (htop.symm ▸ k.2)
    exact ⟨i, h1, h2⟩
  choose layerE hlayerE_lo hlayerE_hi using hex_layer P.metricE hnE
  choose layerF hlayerF_lo hlayerF_hi using hex_layer P.metricF hnF
  have hlayer_mono : ∀ (E : AdelicMetric K D) (hn : HNFiltration E) (lay : Fin D → Fin hn.p)
      (hlo : ∀ k, Module.finrank K (hn.sub (lay k).castSucc) ≤ k.1)
      (hhi : ∀ k, k.1 < Module.finrank K (hn.sub (lay k).succ)),
      Monotone lay := by
    intro E hn lay hlo hhi k1 k2 hk
    by_contra hgt; push Not at hgt
    have hle : (lay k2).succ ≤ (lay k1).castSucc := hgt
    have hfr := Submodule.finrank_mono (hn.strictMono.monotone hle)
    have := hlo k1; have := hhi k2; omega
  have hlayerE_mono : Monotone layerE := hlayer_mono _ hnE layerE hlayerE_lo hlayerE_hi
  have hlayerF_mono : Monotone layerF := hlayer_mono _ hnF layerF hlayerF_lo hlayerF_hi
  let a : Fin D → ℝ := fun k => hnE.slope_val (layerE k)
  let b : Fin D → ℝ := fun k => hnF.slope_val (layerF k)
  have ha_anti : Antitone a := fun k1 k2 hk => by
    rcases eq_or_lt_of_le (hlayerE_mono hk) with heq | hlt
    · simp [a, heq]
    · exact (hnE.slope_antitone _ _ hlt).le
  have hb_anti : Antitone b := fun k1 k2 hk => by
    rcases eq_or_lt_of_le (hlayerF_mono hk) with heq | hlt
    · simp [b, heq]
    · exact (hnF.slope_antitone _ _ hlt).le
  have hsum_slopes : ∀ (E : AdelicMetric K D) (hn : HNFiltration E) (lay : Fin D → Fin hn.p)
      (hlo : ∀ k, Module.finrank K (hn.sub (lay k).castSucc) ≤ k.1)
      (hhi : ∀ k, k.1 < Module.finrank K (hn.sub (lay k).succ))
      (hdeg : deg E ⊤ = 0),
      ∑ k : Fin D, hn.slope_val (lay k) = 0 := by
    intro E hn lay hlo hhi hdeg
    rw [← Finset.sum_fiberwise_of_maps_to (g := lay) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ i : Fin hn.p, ∑ k ∈ Finset.univ.filter (fun k : Fin D => lay k = i), hn.slope_val (lay k) =
        deg E (hn.sub i.succ) - deg E (hn.sub i.castSucc) := fun i => by
      have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin D => lay k = i), hn.slope_val (lay k) = hn.slope_val i :=
        fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun k : Fin D => lay k = i)).card =
          Module.finrank K (hn.sub i.succ) - Module.finrank K (hn.sub i.castSucc) := by
        have heq : Finset.univ.filter (fun k : Fin D => lay k = i) =
            Finset.univ.filter (fun k : Fin D => Module.finrank K (hn.sub i.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hn.sub i.succ)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h; subst h; exact ⟨hlo k, hhi k⟩
          · rintro ⟨h1, h2⟩
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hle : (lay k).succ ≤ i.castSucc := hlt
              have hfr := Submodule.finrank_mono (hn.strictMono.monotone hle)
              have := hhi k; omega
            · have hle : i.succ ≤ (lay k).castSucc := hgt
              have hfr := Submodule.finrank_mono (hn.strictMono.monotone hle)
              have := hlo k; omega
        rw [heq]
        have hhi_le : Module.finrank K (hn.sub i.succ) ≤ D := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hn.sub i.succ)
        have hlo_lt : Module.finrank K (hn.sub i.castSucc) < Module.finrank K (hn.sub i.succ) :=
          Submodule.finrank_lt_finrank_of_lt (hn.strictMono (Fin.castSucc_lt_succ (i := i)))
        let S1 := Finset.univ.filter (fun k : Fin D => k.1 < Module.finrank K (hn.sub i.succ))
        let S2 := Finset.univ.filter (fun k : Fin D => k.1 < Module.finrank K (hn.sub i.castSucc))
        have hsub : S2 ⊆ S1 := fun k hk =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 hlo_lt⟩
        have hsdiff : S1 \ S2 = Finset.univ.filter (fun k : Fin D =>
            Module.finrank K (hn.sub i.castSucc) ≤ k.1 ∧ k.1 < Module.finrank K (hn.sub i.succ)) := by
          ext k; simp only [S1, S2, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hc_lt : ∀ m ≤ D, (Finset.univ.filter (fun k : Fin D => k.1 < m)).card = m := fun m hm => by
          have heq' : Finset.univ.filter (fun k : Fin D => k.1 < m) = Finset.image (Fin.castLEEmb hm) Finset.univ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h => ⟨⟨k.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
          rw [heq', Finset.card_image_of_injective _ (Fin.castLEEmb hm).injective, Finset.card_univ, Fintype.card_fin]
        rw [← hsdiff, Finset.card_sdiff_of_subset hsub, hc_lt _ hhi_le, hc_lt _ (hlo_lt.le.trans hhi_le)]
      rw [hcard]
      have hlo_lt : Module.finrank K (hn.sub i.castSucc) < Module.finrank K (hn.sub i.succ) :=
        Submodule.finrank_lt_finrank_of_lt (hn.strictMono (Fin.castSucc_lt_succ (i := i)))
      have hcast : ((Module.finrank K (hn.sub i.succ) - Module.finrank K (hn.sub i.castSucc) : ℕ) : ℝ) =
          (Module.finrank K (hn.sub i.succ) : ℝ) - (Module.finrank K (hn.sub i.castSucc) : ℝ) :=
        Nat.cast_sub hlo_lt.le
      rw [hcast, hn.slope_eq i]; unfold quotSlope
      have hpos : (0 : ℝ) < (Module.finrank K (hn.sub i.succ) : ℝ) - (Module.finrank K (hn.sub i.castSucc) : ℝ) := by
        have : (Module.finrank K (hn.sub i.castSucc) : ℝ) < (Module.finrank K (hn.sub i.succ) : ℝ) := by exact_mod_cast hlo_lt
        linarith
      field_simp [hpos.ne']
    rw [Finset.sum_congr rfl fun i _ => hfib i, fin_sum_univ_sub (fun r : Fin (hn.p + 1) => deg E (hn.sub r))]
    change deg E (hn.sub ⟨hn.p, Nat.lt_succ_self hn.p⟩) - deg E (hn.sub 0) = 0
    rw [hn.top_eq, hn.bot_eq, deg_bot, hdeg, sub_zero]
  have ha_sum : ∑ i : Fin D, a i = 0 := hsum_slopes P.metricE hnE layerE hlayerE_lo hlayerE_hi hdegE
  have hb_sum : ∑ j : Fin D, b j = 0 := hsum_slopes P.metricF hnF layerF hlayerF_lo hlayerF_hi hdegF
  have ha_surj : ∀ i : Fin hnE.p, ∃ idx : Fin D, a idx = hnE.slope_val i := fun i => by
    have hlt : Module.finrank K (hnE.sub i.castSucc) < Module.finrank K (hnE.sub i.succ) :=
      Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (Fin.castSucc_lt_succ (i := i)))
    have hhi : Module.finrank K (hnE.sub i.succ) ≤ D := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnE.sub i.succ)
    let idx : Fin D := ⟨Module.finrank K (hnE.sub i.castSucc), lt_of_lt_of_le hlt hhi⟩
    refine ⟨idx, ?_⟩
    have heq : layerE idx = i := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h2
      · have hfr := Submodule.finrank_mono (hnE.strictMono.monotone (show (layerE idx).succ ≤ i.castSucc from h1))
        have hbd : Module.finrank K (hnE.sub i.castSucc) < Module.finrank K (hnE.sub (layerE idx).succ) := hlayerE_hi idx
        omega
      · have hfr := Submodule.finrank_mono (hnE.strictMono.monotone (show i.succ ≤ (layerE idx).castSucc from h2))
        have hbd : Module.finrank K (hnE.sub (layerE idx).castSucc) ≤ Module.finrank K (hnE.sub i.castSucc) := hlayerE_lo idx
        omega
    simp [a, heq]
  have hb_surj : ∀ j : Fin hnF.p, ∃ idx : Fin D, b idx = hnF.slope_val j := fun j => by
    have hlt : Module.finrank K (hnF.sub j.castSucc) < Module.finrank K (hnF.sub j.succ) :=
      Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (Fin.castSucc_lt_succ (i := j)))
    have hhi : Module.finrank K (hnF.sub j.succ) ≤ D := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnF.sub j.succ)
    let idx : Fin D := ⟨Module.finrank K (hnF.sub j.castSucc), lt_of_lt_of_le hlt hhi⟩
    refine ⟨idx, ?_⟩
    have heq : layerF idx = j := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h2
      · have hfr := Submodule.finrank_mono (hnF.strictMono.monotone (show (layerF idx).succ ≤ j.castSucc from h1))
        have hbd : Module.finrank K (hnF.sub j.castSucc) < Module.finrank K (hnF.sub (layerF idx).succ) := hlayerF_hi idx
        omega
      · have hfr := Submodule.finrank_mono (hnF.strictMono.monotone (show j.succ ≤ (layerF idx).castSucc from h2))
        have hbd : Module.finrank K (hnF.sub (layerF idx).castSucc) ≤ Module.finrank K (hnF.sub j.castSucc) := hlayerF_lo idx
        omega
    simp [b, heq]
  -- Embed `Ftot` into a `D × D` table `G` by putting `Ftot i j` at `(finrank(hnE.sub i.castSucc), finrank(hnF.sub j.castSucc))`!
  let startE : Fin hnE.p → Fin D := fun i =>
    ⟨Module.finrank K (hnE.sub i.castSucc),
      lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (Fin.castSucc_lt_succ (i := i))))
        (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnE.sub i.succ))⟩
  let startF : Fin hnF.p → Fin D := fun j =>
    ⟨Module.finrank K (hnF.sub j.castSucc),
      lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (Fin.castSucc_lt_succ (i := j))))
        (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnF.sub j.succ))⟩
  have hstartE_inj : Function.Injective startE := fun i1 i2 h => by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfr := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (show i1.castSucc < i2.castSucc from hlt))
      have hv := congrArg Fin.val h; dsimp [startE] at hv; omega
    · have hfr := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (show i2.castSucc < i1.castSucc from hgt))
      have hv := congrArg Fin.val h; dsimp [startE] at hv; omega
  have hstartF_inj : Function.Injective startF := fun j1 j2 h => by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfr := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (show j1.castSucc < j2.castSucc from hlt))
      have hv := congrArg Fin.val h; dsimp [startF] at hv; omega
    · have hfr := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (show j2.castSucc < j1.castSucc from hgt))
      have hv := congrArg Fin.val h; dsimp [startF] at hv; omega
  have ha_startE : ∀ i : Fin hnE.p, a (startE i) = hnE.slope_val i := fun i => by
    have heq : layerE (startE i) = i := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h2
      · have hfr := Submodule.finrank_mono (hnE.strictMono.monotone (show (layerE (startE i)).succ ≤ i.castSucc from h1))
        have hbd : Module.finrank K (hnE.sub i.castSucc) < Module.finrank K (hnE.sub (layerE (startE i)).succ) := hlayerE_hi (startE i)
        omega
      · have hfr := Submodule.finrank_mono (hnE.strictMono.monotone (show i.succ ≤ (layerE (startE i)).castSucc from h2))
        have hbd : Module.finrank K (hnE.sub (layerE (startE i)).castSucc) ≤ Module.finrank K (hnE.sub i.castSucc) := hlayerE_lo (startE i)
        have hlt := Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (Fin.castSucc_lt_succ (i := i)))
        omega
    simp [a, heq]
  have hb_startF : ∀ j : Fin hnF.p, b (startF j) = hnF.slope_val j := fun j => by
    have heq : layerF (startF j) = j := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h2
      · have hfr := Submodule.finrank_mono (hnF.strictMono.monotone (show (layerF (startF j)).succ ≤ j.castSucc from h1))
        have hbd : Module.finrank K (hnF.sub j.castSucc) < Module.finrank K (hnF.sub (layerF (startF j)).succ) := hlayerF_hi (startF j)
        omega
      · have hfr := Submodule.finrank_mono (hnF.strictMono.monotone (show j.succ ≤ (layerF (startF j)).castSucc from h2))
        have hbd : Module.finrank K (hnF.sub (layerF (startF j)).castSucc) ≤ Module.finrank K (hnF.sub j.castSucc) := hlayerF_lo (startF j)
        have hlt := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (Fin.castSucc_lt_succ (i := j)))
        omega
    simp [b, heq]
  -- Define `G, G0 : Fin D → Fin D → ℝ` and compare via `sum_by_parts_2d`!
  let G : Fin D → Fin D → ℝ := fun u v =>
    ∑ i : Fin hnE.p, ∑ j : Fin hnF.p, if startE i = u ∧ startF j = v then (Ftot i j : ℝ) else 0
  let G0 : Fin D → Fin D → ℝ := fun u v =>
    (if u.1 + 1 = v.1 then 1 else 0) +
    (if u.1 = 0 ∧ v.1 = 0 then 1 else 0) +
    (if u.1 = D - 1 ∧ v.1 = D - 1 then 1 else 0) +
    (if u.1 = D - 1 ∧ v.1 = 0 then ((R - D - 1 : ℕ) : ℝ) else 0)
  have hG_sum : ∑ u : Fin D, ∑ v : Fin D, G u v * Real.exp (a u - b v) =
      ∑ i : Fin hnE.p, ∑ j : Fin hnF.p, (Ftot i j : ℝ) * Real.exp (hnE.slope_val i - hnF.slope_val j) := by
    simp_rw [G, Finset.sum_mul]
    trans (∑ q : Fin D × Fin D, ∑ p : Fin hnE.p × Fin hnF.p,
        (if startE p.1 = q.1 ∧ startF p.2 = q.2 then (Ftot p.1 p.2 : ℝ) * Real.exp (a q.1 - b q.2) else 0))
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    · rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (startE i, startF j)]
      · simp [ha_startE, hb_startF]
      · intro ⟨u, v⟩ _ hne; split_ifs with h
        · exact absurd (Prod.ext h.1.symm h.2.symm) hne
        · rfl
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hG0_sum : ∑ u : Fin D, ∑ v : Fin D, G0 u v * Real.exp (a u - b v) =
      (∑ i : Fin (D - 1), Real.exp (a ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩)) +
        Real.exp (a ⟨0, by omega⟩ - b ⟨0, by omega⟩) +
        Real.exp (a ⟨D - 1, by omega⟩ - b ⟨D - 1, by omega⟩) +
        ((R - D - 1 : ℕ) : ℝ) * Real.exp (a ⟨D - 1, by omega⟩ - b ⟨0, by omega⟩) := by
    simp_rw [G0, add_mul, Finset.sum_add_distrib]
    congr 1; congr 1; congr 1
    · have h1 : ∑ u : Fin D, ∑ v : Fin D, (if u.1 + 1 = v.1 then (1 : ℝ) else 0) * Real.exp (a u - b v) =
          ∑ u : Fin D, if h : u.1 + 1 < D then Real.exp (a u - b ⟨u.1 + 1, h⟩) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases h : u.1 + 1 < D
        · rw [dif_pos h, Finset.sum_eq_single ⟨u.1 + 1, h⟩]
          · simp
          · intro v _ hv; have hne : u.1 + 1 ≠ v.1 := fun heq => hv (Fin.ext heq.symm); simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · rw [dif_neg h]; exact Finset.sum_eq_zero fun v _ => by
            have hne : u.1 + 1 ≠ v.1 := by have := v.2; omega
            simp [hne]
      rw [h1]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin D => u.1 + 1 < D)]
      have h0 : ∑ u ∈ Finset.univ.filter (fun u : Fin D => ¬ u.1 + 1 < D),
          (if h : u.1 + 1 < D then Real.exp (a u - b ⟨u.1 + 1, h⟩) else 0) = 0 :=
        Finset.sum_eq_zero fun u hu => by rw [dif_neg (Finset.mem_filter.mp hu).2]
      rw [h0, add_zero]
      refine (Finset.sum_bij (fun u hu => (⟨u.1, by have := (Finset.mem_filter.mp hu).2; omega⟩ : Fin (D - 1)))
        (fun _ _ => Finset.mem_univ _) (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩)
        (fun u hu => by simp [(Finset.mem_filter.mp hu).2]))
    · rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro v _ hv; have : v.1 ≠ 0 := fun h => hv (Fin.ext h); simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by have : u.1 ≠ 0 := fun h => hu (Fin.ext h); simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [Finset.sum_eq_single ⟨D - 1, by omega⟩]
      · rw [Finset.sum_eq_single ⟨D - 1, by omega⟩]
        · simp
        · intro v _ hv; have : v.1 ≠ D - 1 := fun h => hv (Fin.ext h); simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by have : u.1 ≠ D - 1 := fun h => hu (Fin.ext h); simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [Finset.sum_eq_single ⟨D - 1, by omega⟩]
      · rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro v _ hv; have : v.1 ≠ 0 := fun h => hv (Fin.ext h); simp [this]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by have : u.1 ≠ D - 1 := fun h => hu (Fin.ext h); simp [this]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Use `sum_by_parts_2d` on `G - G0` with `x u = Real.exp (a u)`, `y v = Real.exp (-b v)`!
  let xE : Fin D → ℝ := fun u => Real.exp (a u)
  let yF : Fin D → ℝ := fun v => Real.exp (-b v)
  have hG_le : ∑ u : Fin D, ∑ v : Fin D, G0 u v * (xE u * yF v) ≤ ∑ u : Fin D, ∑ v : Fin D, G u v * (xE u * yF v) := by
    have hdiff : ∑ u : Fin D, ∑ v : Fin D, (G u v - G0 u v) * (xE u * yF v) =
        (∑ u : Fin D, ∑ v : Fin D, G u v * (xE u * yF v)) - ∑ u : Fin D, ∑ v : Fin D, G0 u v * (xE u * yF v) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    suffices h0 : 0 ≤ ∑ u : Fin D, ∑ v : Fin D, (G u v - G0 u v) * (xE u * yF v) by linarith
    -- Helper: cumulative sum `CG r s := ∑_{u < r} ∑_{v ≥ s} G u v` at actual HN boundaries!
    have hCG_eq : ∀ (r : Fin (hnE.p + 1)) (s : Fin (hnF.p + 1)),
        ∑ u ∈ Finset.univ.filter (fun u : Fin D => u.1 < Module.finrank K (hnE.sub r)),
          ∑ v ∈ Finset.univ.filter (fun v : Fin D => Module.finrank K (hnF.sub s) ≤ v.1), G u v =
        ∑ l : ι, ((Module.finrank K (hnE.sub r) -
          Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s)) : ℕ) : ℝ) := by
      intro r s
      -- `startE i < finrank (hnE.sub r) ↔ i.1 < r.1` and `finrank (hnF.sub s) ≤ startF j ↔ s.1 ≤ j.1`!
      have hi_iff : ∀ i : Fin hnE.p, (startE i).1 < Module.finrank K (hnE.sub r) ↔ i.1 < r.1 := fun i => by
        dsimp only [startE]
        constructor
        · intro hlt; by_contra hge; push Not at hge
          have := Submodule.finrank_mono (hnE.strictMono.monotone (show r ≤ i.castSucc from hge)); omega
        · intro hlt
          exact Submodule.finrank_lt_finrank_of_lt (hnE.strictMono (show i.castSucc < r from hlt))
      have hj_iff : ∀ j : Fin hnF.p, Module.finrank K (hnF.sub s) ≤ (startF j).1 ↔ s.1 ≤ j.1 := fun j => by
        dsimp only [startF]
        constructor
        · intro hle; by_contra hlt; push Not at hlt
          have := Submodule.finrank_lt_finrank_of_lt (hnF.strictMono (show j.castSucc < s from hlt)); omega
        · intro hle
          exact Submodule.finrank_mono (hnF.strictMono.monotone (show s ≤ j.castSucc from hle))
      -- Sum `G u v` over `u < dim E_r`, `v ≥ dim F_s` picks up exactly `Ftot i j` for `i < r, j ≥ s`!
      have hLHS : ∑ u ∈ Finset.univ.filter (fun u : Fin D => u.1 < Module.finrank K (hnE.sub r)),
          ∑ v ∈ Finset.univ.filter (fun v : Fin D => Module.finrank K (hnF.sub s) ≤ v.1), G u v =
          ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < r.1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), (Ftot i j : ℝ) := by
        dsimp only [G]
        have hstep : ∀ u : Fin D, ∀ v : Fin D,
            (∑ i : Fin hnE.p, ∑ j : Fin hnF.p, if startE i = u ∧ startF j = v then (Ftot i j : ℝ) else 0) =
            ∑ p : Fin hnE.p × Fin hnF.p, if startE p.1 = u ∧ startF p.2 = v then (Ftot p.1 p.2 : ℝ) else 0 :=
          fun u v => (Fintype.sum_prod_type (fun p : Fin hnE.p × Fin hnF.p =>
            if startE p.1 = u ∧ startF p.2 = v then (Ftot p.1 p.2 : ℝ) else 0)).symm
        simp_rw [hstep]
        rw [Finset.sum_comm]
        have hinner : ∀ v ∈ Finset.univ.filter (fun v : Fin D => Module.finrank K (hnF.sub s) ≤ v.1),
            ∑ u ∈ Finset.univ.filter (fun u : Fin D => u.1 < Module.finrank K (hnE.sub r)),
              ∑ p : Fin hnE.p × Fin hnF.p, (if startE p.1 = u ∧ startF p.2 = v then (Ftot p.1 p.2 : ℝ) else 0) =
            ∑ p : Fin hnE.p × Fin hnF.p,
              if p.1.1 < r.1 ∧ startF p.2 = v then (Ftot p.1 p.2 : ℝ) else 0 := fun v _ => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hcond : p.1.1 < r.1 ∧ startF p.2 = v
          · rw [if_pos hcond, Finset.sum_eq_single (startE p.1)]
            · simp [hcond.2]
            · intro u _ hu; simp [Ne.symm hu]
            · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (startE p.1), (hi_iff p.1).mpr hcond.1⟩) hm
          · rw [if_neg hcond]
            refine Finset.sum_eq_zero fun u hu => ?_
            split_ifs with h
            · exfalso; apply hcond; exact ⟨(hi_iff p.1).mp (h.1 ▸ (Finset.mem_filter.mp hu).2), h.2⟩
            · rfl
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        have houter : ∀ p : Fin hnE.p × Fin hnF.p,
            ∑ v ∈ Finset.univ.filter (fun v : Fin D => Module.finrank K (hnF.sub s) ≤ v.1),
              (if p.1.1 < r.1 ∧ startF p.2 = v then (Ftot p.1 p.2 : ℝ) else 0) =
            if p.1.1 < r.1 ∧ s.1 ≤ p.2.1 then (Ftot p.1 p.2 : ℝ) else 0 := fun p => by
          by_cases hcond : p.1.1 < r.1 ∧ s.1 ≤ p.2.1
          · rw [if_pos hcond, Finset.sum_eq_single (startF p.2)]
            · simp [hcond.1]
            · intro v _ hv; simp [Ne.symm hv]
            · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (startF p.2), (hj_iff p.2).mpr hcond.2⟩) hm
          · rw [if_neg hcond]
            refine Finset.sum_eq_zero fun v hv => ?_
            split_ifs with h
            · exfalso; apply hcond; exact ⟨h.1, (hj_iff p.2).mp (h.2 ▸ (Finset.mem_filter.mp hv).2)⟩
            · rfl
        rw [Finset.sum_congr rfl fun p _ => houter p, Fintype.sum_prod_type]
        simp_rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i.1 < r.1
        · simp [hi]
        · simp [hi]
      rw [hLHS]
      simp_rw [Ftot, Nat.cast_sum]
      have hswap : ∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < r.1),
          ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), ∑ l : ι, (f_sl l i j : ℝ) =
          ∑ l : ι, ((∑ i ∈ Finset.univ.filter (fun i : Fin hnE.p => i.1 < r.1),
            ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), f_sl l i j : ℕ) : ℝ) := by
        have h1 : ∀ i, ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), ∑ l : ι, (f_sl l i j : ℝ) =
            ∑ l : ι, ∑ j ∈ Finset.univ.filter (fun j : Fin hnF.p => s.1 ≤ j.1), (f_sl l i j : ℝ) :=
          fun _ => Finset.sum_comm
        simp_rw [h1]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => by push_cast; rfl
      rw [hswap]
      exact Finset.sum_congr rfl fun l _ => by rw [hf_cum l r s]
    -- Cumulative lower bounds on `G - G0` at actual HN boundaries!
    have hcum_ge_strict : ∀ (r : Fin (hnE.p + 1)) (s : Fin (hnF.p + 1)),
        let mE := Module.finrank K (hnE.sub r)
        let mF := Module.finrank K (hnF.sub s)
        (if mE = D ∧ mF = 0 then (R : ℝ)
         else if 0 < mE ∧ mE < D ∧ mF = 0 then ((mE + 1 : ℕ) : ℝ)
         else if mE = D ∧ 0 < mF ∧ mF < D then ((D - mF + 1 : ℕ) : ℝ)
         else if 0 < mE ∧ mE < D ∧ 0 < mF ∧ mF < D ∧ mF ≤ mE then ((mE - mF + 1 : ℕ) : ℝ)
         else 0) ≤
        ∑ l : ι, ((Module.finrank K (hnE.sub r) -
          Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s)) : ℕ) : ℝ) := by
      intro r s mE mF
      have hterm_eq : ∀ l : ι,
          Module.finrank K (hnE.sub r) -
            Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s)) =
          Module.finrank K (Submodule.map (hnF.sub s).mkQ (Submodule.map (Matrix.toLin' (M l)) (hnE.sub r))) := fun l => by
        let φ := ((hnF.sub s).mkQ.comp (Matrix.toLin' (M l))).domRestrict (hnE.sub r)
        have hker : LinearMap.ker φ = Submodule.comap (hnE.sub r).subtype (hnE.sub r ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s)) := by
          ext ⟨x, hx⟩; simp [φ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hx]
        have hker_dim : Module.finrank K (LinearMap.ker φ) =
            Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s)) := by
          rw [hker]
          exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)
        have hrg : LinearMap.range φ = Submodule.map (hnF.sub s).mkQ (Submodule.map (Matrix.toLin' (M l)) (hnE.sub r)) := by
          ext y; simp [φ, Submodule.mem_map]
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        rw [hker_dim, hrg] at hrn; omega
      have hsum_cast : (∑ l : ι, ((Module.finrank K (hnE.sub r) -
          Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s)) : ℕ) : ℝ)) =
          ((∑ l : ι, (Module.finrank K (hnE.sub r) -
            Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s))) : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hsum_cast]
      split_ifs with h1 h2 h3 h4
      · -- `mE = D ∧ mF = 0`: `hnE.sub r = ⊤`, `hnF.sub s = ⊥`, sum = `R`!
        have hEtop : hnE.sub r = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact h1.1)
        have hFbot : hnF.sub s = ⊥ := Submodule.finrank_eq_zero.mp h1.2
        have hsum_R : ∑ l : ι, (Module.finrank K (hnE.sub r) -
            Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s))) = R := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hEtop, hFbot, top_inf_eq]
          have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (M l))
          rw [Module.finrank_fin_fun] at hrn
          have hcomap : Submodule.comap (Matrix.toLin' (M l)) ⊥ = LinearMap.ker (Matrix.toLin' (M l)) := rfl
          rw [hcomap, finrank_top, Module.finrank_fin_fun, matrix_rank_eq_finrank_toLin]; omega
        rw [hsum_R]
      · -- `0 < mE < D ∧ mF = 0`: strict fullness on `hnE.sub r` gives `sum ≥ mE + 1`!
        have hFbot : hnF.sub s = ⊥ := Submodule.finrank_eq_zero.mp h2.2.2
        have hne_bot : hnE.sub r ≠ ⊥ := fun h => by dsimp only [mE] at h2; rw [h, finrank_bot] at h2; omega
        have hne_top : hnE.sub r ≠ ⊤ := fun h => by dsimp only [mE] at h2; rw [h, finrank_top, Module.finrank_fin_fun] at h2; omega
        have himg := hstrict.2 (hnE.sub r) hne_bot hne_top
        have hle_sum : Module.finrank K (imageSpan M (hnE.sub r)) ≤
            ∑ l : ι, Module.finrank K (Submodule.map (Matrix.toLin' (M l)) (hnE.sub r)) :=
          finrank_imageSpan_le_sum M (hnE.sub r)
        have heq_l : ∀ l : ι, Module.finrank K (hnE.sub r) -
            Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s)) =
            Module.finrank K (Submodule.map (Matrix.toLin' (M l)) (hnE.sub r)) := fun l => by
          rw [hterm_eq l, hFbot]
          exact finrank_map_eq_of_inj (LinearMap.ker_eq_bot.mp (Submodule.ker_mkQ ⊥)) _
        exact_mod_cast (by simp_rw [heq_l]; omega : mE + 1 ≤ _)
      · -- `mE = D ∧ 0 < mF < D`: transpose strict fullness on `dotPerp (hnF.sub s)` gives `sum ≥ D - mF + 1`!
        have hEtop : hnE.sub r = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact h3.1)
        have hdual : IsStrictlyFull (fun l : ι => (M l)ᵀ) := isStrictlyFull_transpose_of_isStrictlyFull hstrict
        let W : Submodule K (Fin D → K) := dotPerp (hnF.sub s)
        have hWdim : Module.finrank K W = D - mF := by
          have := finrank_add_finrank_dotPerp (hnF.sub s); dsimp only [W, mF] at *; omega
        have hW_ne_bot : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at hWdim; omega
        have hW_ne_top : W ≠ ⊤ := fun h => by rw [h, finrank_top, Module.finrank_fin_fun] at hWdim; omega
        have himg := hdual.2 W hW_ne_bot hW_ne_top
        have hle_sum : Module.finrank K (imageSpan (fun l => (M l)ᵀ) W) ≤
            ∑ l : ι, Module.finrank K (Submodule.map (Matrix.toLin' (M l)ᵀ) W) :=
          finrank_imageSpan_le_sum (fun l => (M l)ᵀ) W
        have heq_l : ∀ l : ι,
            Module.finrank K (Submodule.map (Matrix.toLin' (M l)ᵀ) W) =
            Module.finrank K (hnE.sub r) -
              Module.finrank K ↥(hnE.sub r ⊓ Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s)) := fun l => by
          rw [hEtop, top_inf_eq, finrank_top, Module.finrank_fin_fun]
          have hker_eq : (Submodule.map (Matrix.toLin' (M l)ᵀ) W) = dotPerp (Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s)) := by
            have h1 : dotPerp (Submodule.map (Matrix.toLin' (M l)ᵀ) W) = Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s) := by
              ext x; simp only [mem_dotPerp, Submodule.mem_map, Submodule.mem_comap, Matrix.toLin'_apply]
              constructor
              · intro hx
                have h2 : M l *ᵥ x ∈ dotPerp W := by
                  rw [mem_dotPerp]; intro w hw
                  have h3 := hx ((M l)ᵀ *ᵥ w) ⟨w, hw, rfl⟩
                  rwa [dotProduct_mulVec, Matrix.vecMul_transpose] at h3
                rwa [dotPerp_dotPerp] at h2
              · rintro hx _ ⟨w, hw, rfl⟩
                rw [dotProduct_mulVec, Matrix.vecMul_transpose]
                exact (mem_dotPerp W (M l *ᵥ x)).mp (by rwa [dotPerp_dotPerp]) w hw
            rw [← h1, dotPerp_dotPerp]
          rw [hker_eq]
          have hsum_d := finrank_add_finrank_dotPerp (Submodule.comap (Matrix.toLin' (M l)) (hnF.sub s))
          omega
        exact_mod_cast (by simp_rw [← heq_l]; omega : D - mF + 1 ≤ _)
      · -- `0 < mE < D ∧ 0 < mF < D ∧ mF ≤ mE`: strict fullness on `hnE.sub r` + quotient by `hnF.sub s`!
        have hne_bot : hnE.sub r ≠ ⊥ := fun h => by dsimp only [mE] at h4; rw [h, finrank_bot] at h4; omega
        have hne_top : hnE.sub r ≠ ⊤ := fun h => by dsimp only [mE] at h4; rw [h, finrank_top, Module.finrank_fin_fun] at h4; omega
        have himg := hstrict.2 (hnE.sub r) hne_bot hne_top
        have hq_ge : mE + 1 - mF ≤ Module.finrank K (Submodule.map (hnF.sub s).mkQ (imageSpan M (hnE.sub r))) := by
          let φ := (hnF.sub s).mkQ.domRestrict (imageSpan M (hnE.sub r))
          have hker : Module.finrank K (LinearMap.ker φ) ≤ mF := by
            have hker_eq : LinearMap.ker φ = Submodule.comap (imageSpan M (hnE.sub r)).subtype (imageSpan M (hnE.sub r) ⊓ hnF.sub s) := by
              ext ⟨x, hx⟩; simp [φ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            rw [hker_eq, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)]
            exact Submodule.finrank_mono inf_le_right
          have hrg : LinearMap.range φ = Submodule.map (hnF.sub s).mkQ (imageSpan M (hnE.sub r)) := by
            ext y; simp [φ, Submodule.mem_map]
          have hrn := LinearMap.finrank_range_add_finrank_ker φ
          rw [hrg] at hrn; omega
        have hle_sum : Module.finrank K (Submodule.map (hnF.sub s).mkQ (imageSpan M (hnE.sub r))) ≤
            ∑ l : ι, Module.finrank K (Submodule.map (hnF.sub s).mkQ (Submodule.map (Matrix.toLin' (M l)) (hnE.sub r))) := by
          unfold imageSpan; rw [Submodule.map_iSup]
          exact finrank_iSup_le_sum _
        exact_mod_cast (by simp_rw [hterm_eq]; omega : mE - mF + 1 ≤ _)
      · exact Nat.cast_nonneg _
    -- Apply `sum_by_parts_2d` directly!
    have hsbp := sum_by_parts_2d (by omega : 1 ≤ D) (fun u v => G u v - G0 u v) xE yF
    rw [hsbp]
    -- Helper: cumulative sum of `G0` on `{u < mE, v ≥ mF}`!
    have hCG0 : ∀ (mE mF : ℕ), mE ≤ D → mF ≤ D →
        ∑ u ∈ Finset.univ.filter (fun u : Fin D => u.1 < mE),
          ∑ v ∈ Finset.univ.filter (fun v : Fin D => mF ≤ v.1), G0 u v =
        (if mE = D ∧ mF = 0 then (R : ℝ)
         else if 0 < mE ∧ mE < D ∧ mF = 0 then ((mE + 1 : ℕ) : ℝ)
         else if mE = D ∧ 0 < mF ∧ mF < D then ((D - mF + 1 : ℕ) : ℝ)
         else if 0 < mE ∧ mE < D ∧ 0 < mF ∧ mF < D ∧ mF ≤ mE then ((mE - mF + 1 : ℕ) : ℝ)
         else 0) := by
      intro mE mF hmE hmF
      have hR_ge : D + 1 ≤ R := sum_rank_ge_dim_add_one hstrict hD
      dsimp only [G0]
      simp_rw [Finset.sum_add_distrib]
      have hT1 : ∑ u ∈ Finset.univ.filter (fun u : Fin D => u.1 < mE),
          ∑ v ∈ Finset.univ.filter (fun v : Fin D => mF ≤ v.1), (if u.1 + 1 = v.1 then (1 : ℝ) else 0) =
          if mF ≤ mE then ((min mE (D - 1) - (mF - 1) : ℕ) : ℝ) else 0 := by
        -- Count `u : Fin D` with `u.1 < mE ∧ mF ≤ u.1 + 1 ∧ u.1 + 1 < D`!
        have hinner : ∀ u : Fin D, ∑ v ∈ Finset.univ.filter (fun v : Fin D => mF ≤ v.1),
            (if u.1 + 1 = v.1 then (1 : ℝ) else 0) = if mF ≤ u.1 + 1 ∧ u.1 + 1 < D then 1 else 0 := fun u => by
          by_cases hc : mF ≤ u.1 + 1 ∧ u.1 + 1 < D
          · rw [if_pos hc, Finset.sum_eq_single ⟨u.1 + 1, hc.2⟩]
            · simp
            · intro v _ hv; have : u.1 + 1 ≠ v.1 := fun h => hv (Fin.ext h.symm); simp [this]
            · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨u.1 + 1, hc.2⟩ : Fin D), hc.1⟩) hm
          · rw [if_neg hc]; exact Finset.sum_eq_zero fun v hv => by
              have : u.1 + 1 ≠ v.1 := fun h => hc ⟨h ▸ (Finset.mem_filter.mp hv).2, h ▸ v.2⟩
              simp [this]
        simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hfilt : (Finset.univ.filter (fun u : Fin D => u.1 < mE)).filter (fun u : Fin D => mF ≤ u.1 + 1 ∧ u.1 + 1 < D) =
            Finset.univ.filter (fun u : Fin D => mF - 1 ≤ u.1 ∧ u.1 < min mE (D - 1)) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfilt]
        have hc : (Finset.univ.filter (fun u : Fin D => mF - 1 ≤ u.1 ∧ u.1 < min mE (D - 1))).card =
            min mE (D - 1) - (mF - 1) := by
          have hhi : min mE (D - 1) ≤ D := by omega
          by_cases hle : mF - 1 ≤ min mE (D - 1)
          · let S1 := Finset.univ.filter (fun u : Fin D => u.1 < min mE (D - 1))
            let S2 := Finset.univ.filter (fun u : Fin D => u.1 < mF - 1)
            have hsub : S2 ⊆ S1 := fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hu).2 hle⟩
            have hsdiff : S1 \ S2 = Finset.univ.filter (fun u : Fin D => mF - 1 ≤ u.1 ∧ u.1 < min mE (D - 1)) := by
              ext u; simp only [S1, S2, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have hc_lt : ∀ m ≤ D, (Finset.univ.filter (fun u : Fin D => u.1 < m)).card = m := fun m hm => by
              have heq' : Finset.univ.filter (fun u : Fin D => u.1 < m) = Finset.image (Fin.castLEEmb hm) Finset.univ := by
                ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                exact ⟨fun h => ⟨⟨u.1, h⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
              rw [heq', Finset.card_image_of_injective _ (Fin.castLEEmb hm).injective, Finset.card_univ, Fintype.card_fin]
            rw [← hsdiff, Finset.card_sdiff_of_subset hsub, hc_lt _ hhi, hc_lt _ (hle.trans hhi)]
          · have hemp : Finset.univ.filter (fun u : Fin D => mF - 1 ≤ u.1 ∧ u.1 < min mE (D - 1)) = ∅ := by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
            rw [hemp, Finset.card_empty]; omega
        rw [hc]; split_ifs with hle
        · rfl
        · have : min mE (D - 1) - (mF - 1) = 0 := by omega
          rw [this, Nat.cast_zero]
      have hT2 : ∑ u ∈ Finset.univ.filter (fun u : Fin D => u.1 < mE),
          ∑ v ∈ Finset.univ.filter (fun v : Fin D => mF ≤ v.1), (if u.1 = 0 ∧ v.1 = 0 then (1 : ℝ) else 0) =
          if 0 < mE ∧ mF = 0 then 1 else 0 := by
        by_cases hc : 0 < mE ∧ mF = 0
        · rw [if_pos hc, Finset.sum_eq_single ⟨0, by omega⟩]
          · rw [Finset.sum_eq_single ⟨0, by omega⟩]
            · simp
            · intro v _ hv; have : v.1 ≠ 0 := fun h => hv (Fin.ext h); simp [this]
            · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) hm
          · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by have : u.1 ≠ 0 := fun h => hu (Fin.ext h); simp [this]
          · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨0, by omega⟩ : Fin D), hc.1⟩) hm
        · rw [if_neg hc]; exact Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
            split_ifs with h
            · exfalso; apply hc; have := (Finset.mem_filter.mp hu).2; have := (Finset.mem_filter.mp hv).2; omega
            · rfl
      have hT3 : ∑ u ∈ Finset.univ.filter (fun u : Fin D => u.1 < mE),
          ∑ v ∈ Finset.univ.filter (fun v : Fin D => mF ≤ v.1), (if u.1 = D - 1 ∧ v.1 = D - 1 then (1 : ℝ) else 0) =
          if mE = D ∧ mF < D then 1 else 0 := by
        by_cases hc : mE = D ∧ mF < D
        · rw [if_pos hc, Finset.sum_eq_single ⟨D - 1, by omega⟩]
          · rw [Finset.sum_eq_single ⟨D - 1, by omega⟩]
            · simp
            · intro v _ hv; have : v.1 ≠ D - 1 := fun h => hv (Fin.ext h); simp [this]
            · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨D - 1, by omega⟩ : Fin D), by dsimp only; omega⟩) hm
          · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by have : u.1 ≠ D - 1 := fun h => hu (Fin.ext h); simp [this]
          · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨D - 1, by omega⟩ : Fin D), by dsimp only; omega⟩) hm
        · rw [if_neg hc]; exact Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
            split_ifs with h
            · exfalso; apply hc; have := (Finset.mem_filter.mp hu).2; have := (Finset.mem_filter.mp hv).2; omega
            · rfl
      have hT4 : ∑ u ∈ Finset.univ.filter (fun u : Fin D => u.1 < mE),
          ∑ v ∈ Finset.univ.filter (fun v : Fin D => mF ≤ v.1), (if u.1 = D - 1 ∧ v.1 = 0 then ((R - D - 1 : ℕ) : ℝ) else 0) =
          if mE = D ∧ mF = 0 then ((R - D - 1 : ℕ) : ℝ) else 0 := by
        by_cases hc : mE = D ∧ mF = 0
        · rw [if_pos hc, Finset.sum_eq_single ⟨D - 1, by omega⟩]
          · rw [Finset.sum_eq_single ⟨0, by omega⟩]
            · simp
            · intro v _ hv; have : v.1 ≠ 0 := fun h => hv (Fin.ext h); simp [this]
            · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) hm
          · intro u _ hu; exact Finset.sum_eq_zero fun v _ => by have : u.1 ≠ D - 1 := fun h => hu (Fin.ext h); simp [this]
          · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) hm
        · rw [if_neg hc]; exact Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
            split_ifs with h
            · exfalso; apply hc; have := (Finset.mem_filter.mp hu).2; have := (Finset.mem_filter.mp hv).2; omega
            · rfl
      rw [hT1, hT2, hT3, hT4]
      split_ifs <;> try (exfalso; omega)
      all_goals
        norm_cast; try omega
        try (have : (D - 1 - 0) + 1 + 1 + (R - D - 1) = R := by omega; omega)
    -- Every boundary jump in `sum_by_parts_2d` either has zero slope gap or hits an actual HN boundary!
    have hE_bdry : ∀ r : Fin (D - 1),
        xE ⟨r.1, by omega⟩ - xE ⟨r.1 + 1, by omega⟩ = 0 ∨
        ∃ r0 : Fin (hnE.p + 1), Module.finrank K (hnE.sub r0) = r.1 + 1 := fun r => by
      by_cases heq : layerE ⟨r.1, by omega⟩ = layerE ⟨r.1 + 1, by omega⟩
      · left; simp [xE, a, heq]
      · right
        have hlt : layerE ⟨r.1, by omega⟩ < layerE ⟨r.1 + 1, by omega⟩ :=
          lt_of_le_of_ne (hlayerE_mono (show (⟨r.1, by omega⟩ : Fin D) ≤ ⟨r.1 + 1, by omega⟩ from Nat.le_succ r.1)) heq
        refine ⟨(layerE ⟨r.1, by omega⟩).succ, ?_⟩
        have h1 := hlayerE_hi ⟨r.1, by omega⟩
        have h2 := hlayerE_lo ⟨r.1 + 1, by omega⟩
        have h3 := Submodule.finrank_mono (hnE.strictMono.monotone (show (layerE ⟨r.1, by omega⟩).succ ≤ (layerE ⟨r.1 + 1, by omega⟩).castSucc from hlt))
        dsimp only at h1 h2; omega
    have hF_bdry : ∀ s : Fin (D - 1),
        yF ⟨s.1 + 1, by omega⟩ - yF ⟨s.1, by omega⟩ = 0 ∨
        ∃ s0 : Fin (hnF.p + 1), Module.finrank K (hnF.sub s0) = s.1 + 1 := fun s => by
      by_cases heq : layerF ⟨s.1, by omega⟩ = layerF ⟨s.1 + 1, by omega⟩
      · left; simp [yF, b, heq]
      · right
        have hlt : layerF ⟨s.1, by omega⟩ < layerF ⟨s.1 + 1, by omega⟩ :=
          lt_of_le_of_ne (hlayerF_mono (show (⟨s.1, by omega⟩ : Fin D) ≤ ⟨s.1 + 1, by omega⟩ from Nat.le_succ s.1)) heq
        refine ⟨(layerF ⟨s.1, by omega⟩).succ, ?_⟩
        have h1 := hlayerF_hi ⟨s.1, by omega⟩
        have h2 := hlayerF_lo ⟨s.1 + 1, by omega⟩
        have h3 := Submodule.finrank_mono (hnF.strictMono.monotone (show (layerF ⟨s.1, by omega⟩).succ ≤ (layerF ⟨s.1 + 1, by omega⟩).castSucc from hlt))
        dsimp only at h1 h2; omega
    have hcum_diff : ∀ (r0 : Fin (hnE.p + 1)) (s0 : Fin (hnF.p + 1)),
        0 ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin D => u.1 < Module.finrank K (hnE.sub r0)),
          ∑ v ∈ Finset.univ.filter (fun v : Fin D => Module.finrank K (hnF.sub s0) ≤ v.1), (G u v - G0 u v) := by
      intro r0 s0
      simp_rw [Finset.sum_sub_distrib]
      rw [hCG_eq r0 s0, hCG0 _ _ (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnE.sub r0))
        (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le (hnF.sub s0))]
      linarith [hcum_ge_strict r0 s0]
    have hx_diff_nn : ∀ r : Fin (D - 1), 0 ≤ xE ⟨r.1, by omega⟩ - xE ⟨r.1 + 1, by omega⟩ := fun r =>
      sub_nonneg.mpr (Real.exp_le_exp.mpr (ha_anti (Nat.le_succ r.1)))
    have hy_diff_nn : ∀ s : Fin (D - 1), 0 ≤ yF ⟨s.1 + 1, by omega⟩ - yF ⟨s.1, by omega⟩ := fun s =>
      sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (hb_anti (Nat.le_succ s.1))))
    have htopE : Module.finrank K (hnE.sub ⟨hnE.p, Nat.lt_succ_self hnE.p⟩) = D := by
      rw [hnE.top_eq, finrank_top, Module.finrank_fin_fun]
    have hbotF : Module.finrank K (hnF.sub 0) = 0 := by rw [hnF.bot_eq, finrank_bot]
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
    · refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ?_
      have h := hcum_diff ⟨hnE.p, Nat.lt_succ_self hnE.p⟩ 0
      rw [htopE, hbotF] at h
      exact h
    · refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun r _ => ?_)
      rcases hE_bdry r with h0 | ⟨r0, hr0⟩
      · rw [h0, zero_mul]
      · refine mul_nonneg (hx_diff_nn r) ?_
        have h := hcum_diff r0 0; rw [hr0, hbotF] at h
        exact h
    · refine mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun s _ => ?_)
      rcases hF_bdry s with h0 | ⟨s0, hs0⟩
      · rw [h0, zero_mul]
      · refine mul_nonneg (hy_diff_nn s) ?_
        have h := hcum_diff ⟨hnE.p, Nat.lt_succ_self hnE.p⟩ s0; rw [htopE, hs0] at h
        exact h
    · refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => ?_
      rcases hE_bdry r with h0 | ⟨r0, hr0⟩
      · rw [h0, zero_mul, zero_mul]
      · rcases hF_bdry s with h0' | ⟨s0, hs0⟩
        · rw [h0', mul_zero, zero_mul]
        · refine mul_nonneg (mul_nonneg (hx_diff_nn r) (hy_diff_nn s)) ?_
          have h := hcum_diff r0 s0; rwa [hr0, hs0] at h
  refine ⟨a, b, ha_anti, hb_anti, ha_sum, hb_sum, ha_surj, hb_surj, ?_⟩
  have hxy : ∀ u v : Fin D, xE u * yF v = Real.exp (a u - b v) := fun u v => by
    dsimp only [xE, yF]; rw [← Real.exp_add, sub_eq_add_neg]
  simp_rw [hxy] at hG_le
  rw [hG0_sum, hG_sum] at hG_le
  exact hG_le.trans hT_ge_Ftot

/-- **Nuclear Degree-Zero Scaling Energy Bound**:
If `P : AdelicPair K D` has `∑_i nucNorm (P.archOp v (M i)) ≤ D` at every infinite place `v`, then
its degree-zero normalization `P.normalizeDegZero` satisfies
`∑_v n_v ∑_i nucNorm (P.normalizeDegZero.archOp v (M i)) ≤ D * exp ((deg F - deg E) / D)`. -/
lemma AdelicPair.normalizeDegZero_nuc_energy_le {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} {P : AdelicPair K D}
    (hnuc : ∀ v : InfinitePlace K, ∑ i : ι, nucNorm (P.archOp v (M i)) ≤ (D : ℝ)) :
    ∑ v : InfinitePlace K, infWeight v * ∑ i : ι, nucNorm (P.normalizeDegZero.archOp v (M i)) ≤
      (D : ℝ) * Real.exp ((deg P.metricF ⊤ - deg P.metricE ⊤) / (D : ℝ)) := by
  let c : ℝ := Real.exp ((deg P.metricF ⊤ - deg P.metricE ⊤) / (D : ℝ))
  have hc_pos : 0 < c := Real.exp_pos _
  have hop : ∀ v i, P.normalizeDegZero.archOp v (M i) = (c : ℂ) • P.archOp v (M i) := fun v i => by
    have hgen : ∀ (a b : ℝ) (H A G : Matrix (Fin D) (Fin D) ℂ),
        ((a : ℂ) • H) * A * ((b : ℂ) • G) = (((a * b : ℝ) : ℂ)) • (H * A * G) := fun a b H A G => by
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
    have hc_ab : Real.exp (deg P.metricF ⊤ / (D : ℝ)) * Real.exp (-deg P.metricE ⊤ / (D : ℝ)) = c := by
      rw [← Real.exp_add]; dsimp only [c]; congr 1; ring
    exact (hgen _ _ (P.archH v) ((M i).map v.embedding) (P.archG v)).trans (by rw [hc_ab]; rfl)
  have hnorm : ∀ v i, nucNorm (P.normalizeDegZero.archOp v (M i)) = c * nucNorm (P.archOp v (M i)) := fun v i => by
    rw [hop v i, nucNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  simp_rw [hnorm, ← Finset.mul_sum]
  calc ∑ v : InfinitePlace K, infWeight v * (c * ∑ i : ι, nucNorm (P.archOp v (M i)))
      ≤ ∑ v : InfinitePlace K, infWeight v * (c * (D : ℝ)) :=
        Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hnuc v) hc_pos.le) (infWeight_nonneg v)
    _ = (∑ v : InfinitePlace K, infWeight v) * (c * (D : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ = (D : ℝ) * Real.exp ((deg P.metricF ⊤ - deg P.metricE ⊤) / (D : ℝ)) := by
        rw [sum_infWeight_eq_one, one_mul, mul_comm]

/-- **Nuclear Two-Filtration Excess-Rank Lower Bound** (for BOTH `D = 1` and `D ≥ 2`):
If `P : AdelicPair K D` (`D ≥ 1`) is finite-contractive for `M : ι → Mat_D(K)` with
`∑_i nucNorm (P.archOp v (M i)) ≤ D` at all infinite places, and either (`D = 1` and `1 ≤ R`) or
(`D ≥ 2` and `IsStrictlyFull M`), then `log (R - D + 1) ≤ deg P.metricF ⊤ - deg P.metricE ⊤`. -/
theorem nuclear_pair_deg_diff_ge_log_excess_add_one {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K}
    (hcond : (D = 1 ∧ 1 ≤ ∑ i : ι, (M i).rank) ∨ (2 ≤ D ∧ IsStrictlyFull M))
    (P : AdelicPair K D) (hfin : P.IsFinContractive M)
    (hnuc : ∀ v : InfinitePlace K, ∑ i : ι, nucNorm (P.archOp v (M i)) ≤ (D : ℝ)) :
    Real.log ((((∑ i : ι, (M i).rank) - D + 1 : ℕ) : ℝ)) ≤ deg P.metricF ⊤ - deg P.metricE ⊤ := by
  classical
  let R : ℕ := ∑ i : ι, (M i).rank
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hcond with ⟨rfl, hR1⟩ | ⟨hD2, hstrict⟩
  · -- `D = 1`: each nonzero `1 × 1` slice `M i` gives `1 ≤ ∑ v, n_v ‖P0.archOp v (M i)‖` by product formula!
    let P0 := P.normalizeDegZero
    have hE0 := P.normalizeDegZero_degE hD
    have hF0 := P.normalizeDegZero_degF hD
    have hfin0 := P.normalizeDegZero_isFinContractive hfin
    have hen := P.normalizeDegZero_nuc_energy_le hD hnuc
    -- For every `i` with `M i ≠ 0`, `1 ≤ ∑ v, n_v nucNorm (P0.archOp v (M i))`!
    have h1x1_nuc : ∀ (B : Matrix (Fin 1) (Fin 1) ℂ), nucNorm B = ‖B 0 0‖ := fun B => by
      have hsq : (singVal B 0) ^ 2 = ‖B 0 0‖ ^ 2 := by
        have h := sum_singVal_sq_eq_frobNormSq B
        simpa [frobNormSq] using h
      unfold nucNorm; rw [Fin.sum_univ_one]
      nlinarith [singVal_nonneg B 0, norm_nonneg (B 0 0)]
    have hslice_ge1 : ∀ i : ι, M i ≠ 0 → 1 ≤ ∑ v : InfinitePlace K, infWeight v * nucNorm (P0.archOp v (M i)) := fun i hi => by
      have hne : M i 0 0 ≠ 0 := fun h0 => hi (by ext p q; fin_cases p; fin_cases q; exact h0)
      have harch_pos : ∀ v : InfinitePlace K, 0 < ‖P0.archOp v (M i) 0 0‖ := fun v => by
        have hdet : P0.archOp v (M i) 0 0 = P0.archH v 0 0 * v.embedding (M i 0 0) * P0.archG v 0 0 := by
          simp [AdelicPair.archOp, Matrix.mul_apply]
        rw [hdet]
        have hH : P0.archH v 0 0 ≠ 0 := by simpa [Matrix.det_fin_one] using (P0.archH_unit v).ne_zero
        have hG : P0.archG v 0 0 ≠ 0 := by simpa [Matrix.det_fin_one] using (P0.archG_unit v).ne_zero
        exact norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero hH ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hne)) hG)
      have hlog_sum : 0 ≤ ∑ v : InfinitePlace K, infWeight v * Real.log ‖P0.archOp v (M i) 0 0‖ := by
        -- From `deg P0.metricF ⊤ - deg P0.metricE ⊤ = 0`, product formula for `M i 0 0 ≠ 0`, and finite contractivity!
        have hpf := log_product_formula hne
        have hdiff0 : deg P0.metricF ⊤ - deg P0.metricE ⊤ = 0 := by rw [hF0, hE0, sub_zero]
        rw [P0.deg_diff_eq] at hdiff0
        let finTerm : ℝ := ∑ w ∈ P0.finSupp, -finWeight K *
          Real.log (match P0.finData w with
            | none => 1
            | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det))
        have hdiff0' : (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P0.archH v).det * (P0.archG v).det‖) + finTerm = 0 := by
          rw [← hdiff0]; congr 1
          refine Finset.sum_congr rfl fun w _ => ?_
          cases P0.finData w <;> rfl
        have harch_eq : ∑ v : InfinitePlace K, infWeight v * Real.log ‖P0.archOp v (M i) 0 0‖ =
            (∑ v : InfinitePlace K, infWeight v * Real.log (v (M i 0 0))) -
              ∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P0.archH v).det * (P0.archG v).det‖ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hdet : P0.archOp v (M i) 0 0 = ((P0.archH v).det * (P0.archG v).det) * v.embedding (M i 0 0) := by
            simp only [AdelicPair.archOp, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
              Finset.sum_singleton, Matrix.det_fin_one, Matrix.map_apply]; ring
          rw [hdet, norm_mul, InfinitePlace.norm_embedding_eq,
            Real.log_mul (norm_pos_iff.mpr (mul_ne_zero (P0.archH_unit v).ne_zero (P0.archG_unit v).ne_zero)).ne'
              (infPlace_pos_of_ne_zero v hne).ne']
          ring
        have hfin_le : ∑ᶠ w : FinitePlace K, finWeight K * Real.log (w (M i 0 0)) ≤ finTerm := by
          dsimp only [finTerm]
          have hsupp_M : (Function.support fun w : FinitePlace K => finWeight K * Real.log (w (M i 0 0))).Finite := by
            refine (FinitePlace.hasFiniteMulSupport hne).subset fun w hw => ?_
            rw [Function.mem_support] at hw
            exact fun h1 => hw (by dsimp only at h1; rw [h1, Real.log_one, mul_zero])
          let Sfin : Finset (FinitePlace K) := P0.finSupp ∪ hsupp_M.toFinset
          have hsub : Function.support (fun w : FinitePlace K => finWeight K * Real.log (w (M i 0 0))) ⊆ (Sfin : Set (FinitePlace K)) :=
            fun w hw => Finset.mem_coe.mpr (Finset.mem_union_right _ (hsupp_M.mem_toFinset.mpr hw))
          rw [finsum_eq_sum_of_support_subset _ hsub]
          have hpad : ∑ w ∈ P0.finSupp, -finWeight K * Real.log (match P0.finData w with
              | none => 1
              | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det)) =
              ∑ w ∈ Sfin, -finWeight K * Real.log (match P0.finData w with
              | none => 1
              | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det)) :=
            Finset.sum_subset Finset.subset_union_left fun w _ hw => by
              rw [P0.finData_none w hw, Real.log_one, mul_zero]
          rw [hpad]
          refine Finset.sum_le_sum fun w _ => ?_
          have hfw := hfin0 i w
          cases hfd : P0.finData w with
          | none =>
            rw [hfd] at hfw; simp only [Real.log_one, mul_zero]
            have hle1 : w (M i 0 0) ≤ 1 := hfw 0 0
            exact mul_nonpos_of_nonneg_of_nonpos (finWeight_nonneg K) (Real.log_nonpos (FinitePlace.pos_iff.mpr hne).le hle1)
          | some d =>
            rcases d with ⟨e, G, H⟩
            rw [hfd] at hfw
            have hcontr : e.absVal (H.1.det * G.1.det) * w (M i 0 0) ≤ 1 := by
              have h1 := hfw 0 0
              have heq : (H.1 * (M i).map e.emb * G.1) 0 0 = (H.1.det * G.1.det) * e.emb (M i 0 0) := by
                simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
                  Matrix.det_fin_one, Matrix.map_apply]; ring
              rw [heq, map_mul, e.extends_v] at h1; exact h1
            have hpos1 : 0 < e.absVal (H.1.det * G.1.det) := e.absVal.pos (mul_ne_zero H.2.ne_zero G.2.ne_zero)
            have hpos2 : 0 < w (M i 0 0) := FinitePlace.pos_iff.mpr hne
            have hlog := Real.log_le_log (mul_pos hpos1 hpos2) hcontr
            rw [Real.log_mul hpos1.ne' hpos2.ne', Real.log_one] at hlog
            have := finWeight_nonneg K; nlinarith
        linarith [hpf, hdiff0', harch_eq, hfin_le]
      simp_rw [h1x1_nuc]
      have hj := weighted_jensen_log Finset.univ infWeight (fun v => ‖P0.archOp v (M i) 0 0‖)
        (fun v _ => infWeight_nonneg v) (sum_infWeight_eq_one K) (fun v _ => harch_pos v)
      have hsum_pos : 0 < ∑ v : InfinitePlace K, infWeight v * ‖P0.archOp v (M i) 0 0‖ := by
        have h1' : 0 < (1 : ℝ) := one_pos; rw [← sum_infWeight_eq_one K] at h1'
        obtain ⟨v0, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1'.ne'
        exact Finset.sum_pos' (fun v _ => mul_nonneg (infWeight_nonneg v) (norm_nonneg _))
          ⟨v0, Finset.mem_univ v0, mul_pos (infWeight_pos v0) (harch_pos v0)⟩
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (∑ v : InfinitePlace K, infWeight v * Real.log ‖P0.archOp v (M i) 0 0‖) := Real.exp_le_exp.mpr hlog_sum
        _ ≤ Real.exp (Real.log (∑ v : InfinitePlace K, infWeight v * ‖P0.archOp v (M i) 0 0‖)) := Real.exp_le_exp.mpr hj
        _ = ∑ v : InfinitePlace K, infWeight v * ‖P0.archOp v (M i) 0 0‖ := Real.exp_log hsum_pos
    -- Rank of a `1 × 1` matrix is `1` iff nonzero, `0` iff zero!
    have hrk1 : ∀ i : ι, (M i).rank = if M i ≠ 0 then 1 else 0 := fun i => by
      by_cases hi : M i ≠ 0
      · rw [if_pos hi]
        have hle : (M i).rank ≤ 1 := by
          rw [matrix_rank_eq_finrank_toLin]; simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range (Matrix.toLin' (M i)))
        have hne0 : (M i).rank ≠ 0 := fun h0 => by
          have hbot : LinearMap.range (Matrix.toLin' (M i)) = ⊥ := Submodule.finrank_eq_zero.mp h0
          apply hi; ext p q; fin_cases p; fin_cases q
          have hmem : M i *ᵥ Pi.single 0 1 ∈ LinearMap.range (Matrix.toLin' (M i)) := ⟨Pi.single 0 1, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          simpa [Matrix.mulVec_single_one] using congrFun hmem 0
        omega
      · push Not at hi; rw [if_neg (not_not.mpr hi), hi, matrix_rank_eq_finrank_toLin]; simp
    have hR_le : (R : ℝ) ≤ ∑ v : InfinitePlace K, infWeight v * ∑ i : ι, nucNorm (P0.archOp v (M i)) := by
      have hReq : (R : ℝ) = ∑ i ∈ Finset.univ.filter (fun i : ι => M i ≠ 0), (1 : ℝ) := by
        dsimp only [R]; simp_rw [hrk1, Finset.sum_boole, Nat.cast_id]; simp
      have hrew : ∑ v : InfinitePlace K, infWeight v * ∑ i : ι, nucNorm (P0.archOp v (M i)) =
          ∑ i : ι, ∑ v : InfinitePlace K, infWeight v * nucNorm (P0.archOp v (M i)) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hReq, hrew]
      refine (Finset.sum_le_sum fun i hi => hslice_ge1 i (Finset.mem_filter.mp hi).2).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
        Finset.sum_nonneg fun v _ => mul_nonneg (infWeight_nonneg v) (nucNorm_nonneg _)
    have hR_le_exp : (R : ℝ) ≤ Real.exp (deg P.metricF ⊤ - deg P.metricE ⊤) := by
      have h1 := hR_le.trans hen
      simpa using h1
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hR1) hR_le_exp
    rw [Real.log_exp] at hlog
    have hsub : R - 1 + 1 = R := by omega
    change Real.log ((R - 1 + 1 : ℕ) : ℝ) ≤ deg P.metricF ⊤ - deg P.metricE ⊤
    rw [hsub]; exact hlog
  · -- `2 ≤ D` and `IsStrictlyFull M`: apply `two_filtration_nuclear_comparison_bound` to `P.normalizeDegZero`!
    let P0 := P.normalizeDegZero
    have hR_ge : D + 1 ≤ R := sum_rank_ge_dim_add_one hstrict hD2
    let k : ℕ := R - D
    have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hnE⟩ := exists_hn_filtration hD P0.metricE
    obtain ⟨hnF⟩ := exists_hn_filtration hD P0.metricF
    obtain ⟨a, b, ha_anti, hb_anti, ha_sum, hb_sum, _, _, hcmp⟩ :=
      two_filtration_nuclear_comparison_bound hD2 hstrict P0 (P.normalizeDegZero_isFinContractive hfin)
        (P.normalizeDegZero_degE hD) (P.normalizeDegZero_degF hD) hnE hnF
    have hen := P.normalizeDegZero_nuc_energy_le hD hnuc
    -- Exact 1-line AM–GM on `(D - 1)` superdiagonal terms and `(k + 1)` copies of `exp(a_{D-1} - b_0)`!
    let p : ℝ := Real.exp (a ⟨D - 1, by omega⟩ - b ⟨0, by omega⟩)
    let t : ℝ := Real.exp ((1 / ((D - 1 : ℕ) : ℝ)) *
      ∑ i : Fin (D - 1), (a ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩))
    have hp_pos : 0 < p := Real.exp_pos _
    have ht_pos : 0 < t := Real.exp_pos _
    have hDm1_pos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_sup : (∑ i : Fin (D - 1), (a ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩)) +
        (a ⟨D - 1, by omega⟩ - b ⟨0, by omega⟩) = 0 := by
      have ha_split : ∑ i : Fin D, a i = (∑ i : Fin (D - 1), a ⟨i.1, by omega⟩) + a ⟨D - 1, by omega⟩ := by
        have h1 : (∑ i : Fin D, a i) = ∑ i : Fin ((D - 1) + 1), a ⟨i.1, by omega⟩ :=
          Fintype.sum_equiv (finCongr (by omega : D = (D - 1) + 1)) _ _ fun _ => rfl
        rw [h1, Fin.sum_univ_castSucc]; rfl
      have hb_split : ∑ j : Fin D, b j = b ⟨0, by omega⟩ + ∑ i : Fin (D - 1), b ⟨i.1 + 1, by omega⟩ := by
        have h1 : (∑ j : Fin D, b j) = ∑ j : Fin ((D - 1) + 1), b ⟨j.1, by omega⟩ :=
          Fintype.sum_equiv (finCongr (by omega : D = (D - 1) + 1)) _ _ fun _ => rfl
        rw [h1, Fin.sum_univ_succ]; rfl
      rw [Finset.sum_sub_distrib]; linarith
    have hpt : p * t ^ (D - 1) = 1 := by
      dsimp only [p, t]; rw [← Real.exp_nat_mul, ← Real.exp_add]
      have hexp0 : (a ⟨D - 1, by omega⟩ - b ⟨0, by omega⟩) +
          ((D - 1 : ℕ) : ℝ) * (1 / ((D - 1 : ℕ) : ℝ) *
            ∑ i : Fin (D - 1), (a ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩)) = 0 := by
        have hc : ((D - 1 : ℕ) : ℝ) * (1 / ((D - 1 : ℕ) : ℝ)) = 1 := by field_simp [hDm1_pos.ne']
        calc (a ⟨D - 1, by omega⟩ - b ⟨0, by omega⟩) +
              ((D - 1 : ℕ) : ℝ) * (1 / ((D - 1 : ℕ) : ℝ) *
                ∑ i : Fin (D - 1), (a ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩))
            = (a ⟨D - 1, by omega⟩ - b ⟨0, by omega⟩) +
              (((D - 1 : ℕ) : ℝ) * (1 / ((D - 1 : ℕ) : ℝ))) *
                ∑ i : Fin (D - 1), (a ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩) := by ring
          _ = 0 := by rw [hc, one_mul]; linarith
      rw [hexp0, Real.exp_zero]
    have hsup_ge : ((D - 1 : ℕ) : ℝ) * t ≤ ∑ i : Fin (D - 1), Real.exp (a ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩) := by
      have ham := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin (D - 1)))
        (fun _ => (1 : ℝ) / ((D - 1 : ℕ) : ℝ))
        (fun i => Real.exp (a ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩))
        (fun _ _ => by positivity)
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hDm1_pos.ne'])
        (fun _ _ => (Real.exp_pos _).le)
      have hL : ∏ i : Fin (D - 1), (Real.exp (a ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩)) ^ ((1 : ℝ) / ((D - 1 : ℕ) : ℝ)) = t := by
        simp_rw [← Real.exp_mul]; rw [← Real.exp_sum, ← Finset.sum_mul, mul_comm]
      rw [hL, ← Finset.mul_sum] at ham
      have h1 := mul_le_mul_of_nonneg_left ham hDm1_pos.le
      calc ((D - 1 : ℕ) : ℝ) * t
          ≤ ((D - 1 : ℕ) : ℝ) * ((1 : ℝ) / ((D - 1 : ℕ) : ℝ) *
            ∑ i : Fin (D - 1), Real.exp (a ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩)) := h1
        _ = _ := by field_simp [hDm1_pos.ne']
    have hep1 : p ≤ Real.exp (a ⟨0, by omega⟩ - b ⟨0, by omega⟩) :=
      Real.exp_le_exp.mpr (by linarith [ha_anti (show (⟨0, by omega⟩ : Fin D) ≤ ⟨D - 1, by omega⟩ from Nat.zero_le _)])
    have hep2 : p ≤ Real.exp (a ⟨D - 1, by omega⟩ - b ⟨D - 1, by omega⟩) :=
      Real.exp_le_exp.mpr (by linarith [hb_anti (show (⟨0, by omega⟩ : Fin D) ≤ ⟨D - 1, by omega⟩ from Nat.zero_le _)])
    have hRHS_ge : (D : ℝ) * Real.exp (Real.log ((k + 1 : ℕ) : ℝ) / (D : ℝ)) ≤
        ((D - 1 : ℕ) : ℝ) * t + ((k + 1 : ℕ) : ℝ) * p := by
      have ham := Real.geom_mean_le_arith_mean2_weighted
        (w₁ := ((D - 1 : ℕ) : ℝ) / (D : ℝ)) (w₂ := (1 : ℝ) / (D : ℝ))
        (p₁ := t) (p₂ := ((k + 1 : ℕ) : ℝ) * p)
        (by positivity) (by positivity)
        ht_pos.le (mul_nonneg hkp1_pos.le hp_pos.le)
        (by have : ((D - 1 : ℕ) : ℝ) + 1 = (D : ℝ) := by exact_mod_cast (show D - 1 + 1 = D by omega)
            rw [← add_div, this, div_self hDpos.ne'])
      have hL : t ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) * (((k + 1 : ℕ) : ℝ) * p) ^ ((1 : ℝ) / (D : ℝ)) =
          Real.exp (Real.log ((k + 1 : ℕ) : ℝ) / (D : ℝ)) := by
        rw [Real.mul_rpow hkp1_pos.le hp_pos.le]
        have hpow : t ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) * p ^ ((1 : ℝ) / (D : ℝ)) = 1 := by
          rw [div_eq_mul_inv, Real.rpow_mul ht_pos.le, Real.rpow_natCast,
            one_div, ← Real.mul_rpow (pow_nonneg ht_pos.le _) hp_pos.le, mul_comm, hpt, Real.one_rpow]
        calc t ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) * (((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * p ^ ((1 : ℝ) / (D : ℝ)))
            = ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)) * (t ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) * p ^ ((1 : ℝ) / (D : ℝ))) := by ring
          _ = ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (D : ℝ)) := by rw [hpow, mul_one]
          _ = Real.exp (Real.log ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / (D : ℝ))) := Real.rpow_def_of_pos hkp1_pos _
          _ = Real.exp (Real.log ((k + 1 : ℕ) : ℝ) / (D : ℝ)) := by congr 1; ring
      rw [hL] at ham
      have hmul := mul_le_mul_of_nonneg_left ham hDpos.le
      calc (D : ℝ) * Real.exp (Real.log ((k + 1 : ℕ) : ℝ) / (D : ℝ))
          ≤ (D : ℝ) * ((((D - 1 : ℕ) : ℝ) / (D : ℝ)) * t + ((1 : ℝ) / (D : ℝ)) * (((k + 1 : ℕ) : ℝ) * p)) := hmul
        _ = ((D - 1 : ℕ) : ℝ) * t + ((k + 1 : ℕ) : ℝ) * p := by field_simp [hDpos.ne']
    have hcast_k : ((k + 1 : ℕ) : ℝ) = ((R - D - 1 : ℕ) : ℝ) + 2 := by
      have : k + 1 = (R - D - 1) + 2 := by omega
      exact_mod_cast this
    have hcomb : ((D - 1 : ℕ) : ℝ) * t + ((k + 1 : ℕ) : ℝ) * p ≤
        (∑ i : Fin (D - 1), Real.exp (a ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩)) +
          Real.exp (a ⟨0, by omega⟩ - b ⟨0, by omega⟩) +
          Real.exp (a ⟨D - 1, by omega⟩ - b ⟨D - 1, by omega⟩) +
          ((R - D - 1 : ℕ) : ℝ) * p := by
      rw [hcast_k]; linarith
    have htot := hRHS_ge.trans (hcomb.trans (hcmp.trans hen))
    have hdiv := le_of_mul_le_mul_left htot hDpos
    have hexp := Real.exp_le_exp.mp hdiv
    exact (div_le_div_iff_of_pos_right hDpos).mp hexp

/-- **Uniform HN-Slope Bound under Nuclear Normalization**:
If `P : AdelicPair K D` (`D ≥ 2`) is normalized to `deg E = deg F = 0` and has nuclear energy
`≤ D * exp (X / D)` for a strictly full `M`, then every HN slope of `E` and `F` has absolute
value at most `D * log D + X`. -/
theorem hn_slopes_abs_le_of_nuclear {D : ℕ} (hD : 2 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M)
    (P : AdelicPair K D) (hfin : P.IsFinContractive M)
    (hdegE : deg P.metricE ⊤ = 0) (hdegF : deg P.metricF ⊤ = 0)
    (hnE : HNFiltration P.metricE) (hnF : HNFiltration P.metricF)
    {X : ℝ} (hen : ∑ v : InfinitePlace K, infWeight v * ∑ i : ι, nucNorm (P.archOp v (M i)) ≤ (D : ℝ) * Real.exp (X / (D : ℝ))) :
    (∀ i : Fin hnE.p, |hnE.slope_val i| ≤ (D : ℝ) * Real.log (D : ℝ) + X) ∧
    (∀ j : Fin hnF.p, |hnF.slope_val j| ≤ (D : ℝ) * Real.log (D : ℝ) + X) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨a, b, ha_anti, hb_anti, ha_sum, hb_sum, ha_surj, hb_surj, hcmp⟩ :=
    two_filtration_nuclear_comparison_bound hD hstrict P hfin hdegE hdegF hnE hnF
  have hbound := hcmp.trans hen
  let C : ℝ := Real.log (D : ℝ) + X / (D : ℝ)
  have hexpC : Real.exp C = (D : ℝ) * Real.exp (X / (D : ℝ)) := by
    dsimp only [C]; rw [Real.exp_add, Real.exp_log hDpos]
  -- Every individual exponential term on LHS is `≤ exp C`!
  have hsup_le : ∀ i : Fin (D - 1), a ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩ ≤ C := fun i => by
    have h1 : Real.exp (a ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩) ≤
        ∑ r : Fin (D - 1), Real.exp (a ⟨r.1, by omega⟩ - b ⟨r.1 + 1, by omega⟩) :=
      Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
    have h2 : Real.exp (a ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩) ≤ Real.exp C := by
      rw [hexpC]
      have hp1 := (Real.exp_pos (a ⟨0, by omega⟩ - b ⟨0, by omega⟩)).le
      have hp2 := (Real.exp_pos (a ⟨D - 1, by omega⟩ - b ⟨D - 1, by omega⟩)).le
      have hp3 : 0 ≤ (((∑ i : ι, (M i).rank) - D - 1 : ℕ) : ℝ) * Real.exp (a ⟨D - 1, by omega⟩ - b ⟨0, by omega⟩) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
      linarith
    exact Real.exp_le_exp.mp h2
  have hep0_le : a ⟨0, by omega⟩ - b ⟨0, by omega⟩ ≤ C := by
    have h2 : Real.exp (a ⟨0, by omega⟩ - b ⟨0, by omega⟩) ≤ Real.exp C := by
      rw [hexpC]
      have hs : 0 ≤ ∑ r : Fin (D - 1), Real.exp (a ⟨r.1, by omega⟩ - b ⟨r.1 + 1, by omega⟩) :=
        Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
      have hp2 := (Real.exp_pos (a ⟨D - 1, by omega⟩ - b ⟨D - 1, by omega⟩)).le
      have hp3 : 0 ≤ (((∑ i : ι, (M i).rank) - D - 1 : ℕ) : ℝ) * Real.exp (a ⟨D - 1, by omega⟩ - b ⟨0, by omega⟩) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
      linarith
    exact Real.exp_le_exp.mp h2
  have hepD_le : a ⟨D - 1, by omega⟩ - b ⟨D - 1, by omega⟩ ≤ C := by
    have h2 : Real.exp (a ⟨D - 1, by omega⟩ - b ⟨D - 1, by omega⟩) ≤ Real.exp C := by
      rw [hexpC]
      have hs : 0 ≤ ∑ r : Fin (D - 1), Real.exp (a ⟨r.1, by omega⟩ - b ⟨r.1 + 1, by omega⟩) :=
        Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
      have hp1 := (Real.exp_pos (a ⟨0, by omega⟩ - b ⟨0, by omega⟩)).le
      have hp3 : 0 ≤ (((∑ i : ι, (M i).rank) - D - 1 : ℕ) : ℝ) * Real.exp (a ⟨D - 1, by omega⟩ - b ⟨0, by omega⟩) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
      linarith
    exact Real.exp_le_exp.mp h2
  -- Sum `b_0 ≥ a_0 - C` and `b_{i+1} ≥ a_i - C` (`0 ≤ i < D - 1`) to get `a_0 - a_{D-1} ≤ D * C`!
  have hsum_DC : (D : ℝ) * C = (D : ℝ) * Real.log (D : ℝ) + X := by
    dsimp only [C]; field_simp [hDpos.ne']
  have ha_split : ∑ i : Fin D, a i = (∑ i : Fin (D - 1), a ⟨i.1, by omega⟩) + a ⟨D - 1, by omega⟩ := by
    have h1 : (∑ i : Fin D, a i) = ∑ i : Fin ((D - 1) + 1), a ⟨i.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega : D = (D - 1) + 1)) _ _ fun _ => rfl
    rw [h1, Fin.sum_univ_castSucc]; rfl
  have hb_split : ∑ j : Fin D, b j = b ⟨0, by omega⟩ + ∑ i : Fin (D - 1), b ⟨i.1 + 1, by omega⟩ := by
    have h1 : (∑ j : Fin D, b j) = ∑ j : Fin ((D - 1) + 1), b ⟨j.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega : D = (D - 1) + 1)) _ _ fun _ => rfl
    rw [h1, Fin.sum_univ_succ]; rfl
  have hsum_sup_le : (∑ i : Fin (D - 1), a ⟨i.1, by omega⟩) - (∑ i : Fin (D - 1), b ⟨i.1 + 1, by omega⟩) ≤
      ((D - 1 : ℕ) : ℝ) * C := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ i : Fin (D - 1), (a ⟨i.1, by omega⟩ - b ⟨i.1 + 1, by omega⟩)
        ≤ ∑ _i : Fin (D - 1), C := Finset.sum_le_sum fun i _ => hsup_le i
      _ = ((D - 1 : ℕ) : ℝ) * C := by simp
  have hDm1_cast : ((D - 1 : ℕ) : ℝ) + 1 = (D : ℝ) := by exact_mod_cast (show D - 1 + 1 = D by omega)
  have hDC_eq : ((D - 1 : ℕ) : ℝ) * C + C = (D : ℝ) * C := by rw [← hDm1_cast]; ring
  have ha_span : a ⟨0, by omega⟩ - a ⟨D - 1, by omega⟩ ≤ (D : ℝ) * C := by
    have : a ⟨0, by omega⟩ - a ⟨D - 1, by omega⟩ =
        (a ⟨0, by omega⟩ - b ⟨0, by omega⟩) +
        ((∑ i : Fin (D - 1), a ⟨i.1, by omega⟩) - (∑ i : Fin (D - 1), b ⟨i.1 + 1, by omega⟩)) +
        (∑ j : Fin D, b j) - (∑ i : Fin D, a i) := by linarith
    linarith
  have hb_span : b ⟨0, by omega⟩ - b ⟨D - 1, by omega⟩ ≤ (D : ℝ) * C := by
    have : b ⟨0, by omega⟩ - b ⟨D - 1, by omega⟩ =
        (a ⟨D - 1, by omega⟩ - b ⟨D - 1, by omega⟩) +
        ((∑ i : Fin (D - 1), a ⟨i.1, by omega⟩) - (∑ i : Fin (D - 1), b ⟨i.1 + 1, by omega⟩)) +
        (∑ j : Fin D, b j) - (∑ i : Fin D, a i) := by linarith
    linarith
  -- Since `a` is antitone with sum `0`, `a (D - 1) ≤ 0 ≤ a 0`, so `|a idx| ≤ a 0 - a (D - 1) ≤ D * C`!
  have ha_0_nn : 0 ≤ a ⟨0, by omega⟩ := by
    have : ∑ i : Fin D, a i ≤ (D : ℝ) * a ⟨0, by omega⟩ := by
      calc ∑ i : Fin D, a i ≤ ∑ _i : Fin D, a ⟨0, by omega⟩ := Finset.sum_le_sum fun i _ => ha_anti (Nat.zero_le _)
        _ = (D : ℝ) * a ⟨0, by omega⟩ := by simp
    nlinarith
  have ha_D_np : a ⟨D - 1, by omega⟩ ≤ 0 := by
    have : (D : ℝ) * a ⟨D - 1, by omega⟩ ≤ ∑ i : Fin D, a i := by
      calc (D : ℝ) * a ⟨D - 1, by omega⟩ = ∑ _i : Fin D, a ⟨D - 1, by omega⟩ := by simp
        _ ≤ ∑ i : Fin D, a i := Finset.sum_le_sum fun i _ => ha_anti (show i ≤ ⟨D - 1, by omega⟩ from Nat.le_pred_of_lt i.2)
    nlinarith
  have hb_0_nn : 0 ≤ b ⟨0, by omega⟩ := by
    have : ∑ j : Fin D, b j ≤ (D : ℝ) * b ⟨0, by omega⟩ := by
      calc ∑ j : Fin D, b j ≤ ∑ _j : Fin D, b ⟨0, by omega⟩ := Finset.sum_le_sum fun j _ => hb_anti (Nat.zero_le _)
        _ = (D : ℝ) * b ⟨0, by omega⟩ := by simp
    nlinarith
  have hb_D_np : b ⟨D - 1, by omega⟩ ≤ 0 := by
    have : (D : ℝ) * b ⟨D - 1, by omega⟩ ≤ ∑ j : Fin D, b j := by
      calc (D : ℝ) * b ⟨D - 1, by omega⟩ = ∑ _j : Fin D, b ⟨D - 1, by omega⟩ := by simp
        _ ≤ ∑ j : Fin D, b j := Finset.sum_le_sum fun j _ => hb_anti (show j ≤ ⟨D - 1, by omega⟩ from Nat.le_pred_of_lt j.2)
    nlinarith
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨idx, hidx⟩ := ha_surj i
    rw [← hidx, ← hsum_DC, abs_le]
    have h1 : a idx ≤ a ⟨0, by omega⟩ := ha_anti (Nat.zero_le _)
    have h2 : a ⟨D - 1, by omega⟩ ≤ a idx := ha_anti (Nat.le_pred_of_lt idx.2)
    constructor <;> linarith
  · obtain ⟨idx, hidx⟩ := hb_surj j
    rw [← hidx, ← hsum_DC, abs_le]
    have h1 : b idx ≤ b ⟨0, by omega⟩ := hb_anti (Nat.zero_le _)
    have h2 : b ⟨D - 1, by omega⟩ ≤ b idx := hb_anti (Nat.le_pred_of_lt idx.2)
    constructor <;> linarith

end NuclearTwoFiltration

/-! ## Section 3: Jacobi Complementary Minor Theorem, Gale Duality, and `DB_*(M) ≥ log(D + 1)` -/

section GaleDuality

/-- Complementary order embedding `Iᶜ : Fin k ↪o Fin (D + k)` of `I : Fin D ↪o Fin (D + k)`. -/
def complOrderEmb {D k : ℕ} (I : Fin D ↪o Fin (D + k)) : Fin k ↪o Fin (D + k) :=
  (Finset.univ \ Finset.image I Finset.univ).orderEmbOfFin (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ I.injective, Finset.card_univ, Fintype.card_fin]; omega)

/-- **Jacobi's Complementary Minor Theorem** over any field `L`:
For invertible `T : Mat_{D+k}(L)` and any `I : Fin D ↪o Fin (D + k)`,
`det (T_{I, 0..D-1}) = ± det(T) * det ((T⁻¹)_{D..D+k-1, Iᶜ})`. -/
theorem jacobi_complementary_minor_det {L : Type*} [Field L] {D k : ℕ}
    {T : Matrix (Fin (D + k)) (Fin (D + k)) L} (hT : IsUnit T.det)
    (I : Fin D ↪o Fin (D + k)) :
    ∃ s : ℤˣ,
      (T.submatrix I (Fin.castAddEmb k)).det =
        (s : L) * T.det * (T⁻¹.submatrix (Fin.natAddEmb D) (complOrderEmb I)).det := by
  classical
  let Ic := complOrderEmb I
  -- Build permutation `π : Equiv.Perm (Fin (D + k))` sending `Fin.castAdd k a ↦ I a` and `Fin.natAdd D b ↦ Ic b`!
  let f : Fin (D + k) → Fin (D + k) := fun x =>
    if hx : x.1 < D then I ⟨x.1, hx⟩ else Ic ⟨x.1 - D, by omega⟩
  have hf_inj : Function.Injective f := fun x y hxy => by
    have hdisj : ∀ (a : Fin D) (b : Fin k), I a ≠ Ic b := fun a b heq => by
      have hmem : Ic b ∈ Finset.univ \ Finset.image I Finset.univ := Finset.orderEmbOfFin_mem _ _ b
      exact (Finset.mem_sdiff.mp hmem).2 (heq ▸ Finset.mem_image_of_mem I (Finset.mem_univ a))
    dsimp only [f] at hxy
    split_ifs at hxy with hx hy hy
    · exact Fin.ext (@congrArg (Fin D) ℕ _ _ Fin.val (I.injective hxy))
    · exact absurd hxy (hdisj _ _)
    · exact absurd hxy.symm (hdisj _ _)
    · have h1 := congrArg Fin.val (Ic.injective hxy); dsimp at h1; exact Fin.ext (by omega)
  let π : Equiv.Perm (Fin (D + k)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  -- Set `S := T.submatrix π id`! Note `S.det = sign π * T.det`, `S⁻¹ = T⁻¹.submatrix id π`!
  let S : Matrix (Fin (D + k)) (Fin (D + k)) L := T.submatrix π id
  have hS_det : S.det = (Equiv.Perm.sign π : L) * T.det :=
    Matrix.det_permute π T
  have hS_unit : IsUnit S.det := by
    rw [hS_det]; refine IsUnit.mul ?_ hT
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  have hSinv : S⁻¹ = T⁻¹.submatrix id π := by
    have hmul : S * T⁻¹.submatrix id π = 1 := by
      ext p q; simp only [Matrix.mul_apply, S, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
      have h := congrFun (congrFun (Matrix.mul_nonsing_inv T hT) (π p)) (π q)
      simpa [Matrix.mul_apply, Matrix.one_apply, π.injective.eq_iff] using h
    calc S⁻¹ = S⁻¹ * (S * T⁻¹.submatrix id π) := by rw [hmul, Matrix.mul_one]
      _ = T⁻¹.submatrix id π := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hS_unit, Matrix.one_mul]
  -- Define block matrices using `finSumFinEquiv : Fin D ⊕ Fin k ≃ Fin (D + k)`:
  -- `Z_blk = fromBlocks S11 S12 0 1`, `S_blk = S.reindex finSumFinEquiv.symm finSumFinEquiv.symm`!
  let e := finSumFinEquiv (m := D) (n := k)
  let Sb : Matrix (Fin D ⊕ Fin k) (Fin D ⊕ Fin k) L := S.submatrix e e
  let Sbinv : Matrix (Fin D ⊕ Fin k) (Fin D ⊕ Fin k) L := S⁻¹.submatrix e e
  have hSb_mul : Sb * Sbinv = 1 := by
    ext p q; simp only [Matrix.mul_apply, Sb, Sbinv, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Fintype.sum_equiv e _ (fun r => S (e p) r * S⁻¹ r (e q)) (fun _ => rfl)]
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv S hS_unit) (e p)) (e q)
    simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h
  let Z : Matrix (Fin D ⊕ Fin k) (Fin D ⊕ Fin k) L :=
    Matrix.fromBlocks (Sb.submatrix Sum.inl Sum.inl) (Sb.submatrix Sum.inl Sum.inr) 0 1
  have hZ_mul : Z * Sbinv =
      Matrix.fromBlocks 1 0 (Sbinv.submatrix Sum.inr Sum.inl) (Sbinv.submatrix Sum.inr Sum.inr) := by
    ext p q
    rcases p with a | b <;> rcases q with c | d
    · -- Top-left `(inl a, inl c)` equals `(Sb * Sbinv) (inl a) (inl c) = 1 a c`!
      have h := congrFun (congrFun hSb_mul (Sum.inl a)) (Sum.inl c)
      rw [Matrix.mul_apply, Fintype.sum_sum_type] at h ⊢
      simpa [Z, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply] using h
    · -- Top-right `(inl a, inr d)` equals `(Sb * Sbinv) (inl a) (inr d) = 0`!
      have h := congrFun (congrFun hSb_mul (Sum.inl a)) (Sum.inr d)
      rw [Matrix.mul_apply, Fintype.sum_sum_type] at h ⊢
      simpa [Z, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply] using h
    · -- Bottom-left `(inr b, inl c)` equals `Sbinv (inr b) (inl c)`!
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [Z, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
    · -- Bottom-right `(inr b, inr d)` equals `Sbinv (inr b) (inr d)`!
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [Z, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  have hdet := congrArg Matrix.det hZ_mul
  dsimp only [Z] at hdet
  simp only [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, mul_one, one_mul] at hdet
  have hSbinv_det : Sbinv.det = S.det⁻¹ := by
    have h1 : Sbinv.det = S⁻¹.det := Matrix.det_reindex_self e.symm S⁻¹
    rw [h1, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  rw [hSbinv_det] at hdet
  -- Identify `Sb.submatrix Sum.inl Sum.inl = T.submatrix I (Fin.castAddEmb k)` and
  -- `Sbinv.submatrix Sum.inr Sum.inr = T⁻¹.submatrix (Fin.natAddEmb D) Ic`!
  have h11 : Sb.submatrix Sum.inl Sum.inl = T.submatrix I (Fin.castAddEmb k) := by
    ext a c
    simp only [Sb, S, Matrix.submatrix_apply, id_eq, e, finSumFinEquiv_apply_left,
      Fin.castAddEmb_apply, π, Equiv.ofBijective_apply, f, Fin.val_castAdd, a.2, ↓reduceDIte, Fin.eta]
  have h22 : Sbinv.submatrix Sum.inr Sum.inr = T⁻¹.submatrix (Fin.natAddEmb D) Ic := by
    ext b d
    have hnot : ¬ (Fin.natAdd D d).1 < D := by simp
    have hsub : (Fin.natAdd D d).1 - D = d.1 := by simp
    simp only [Sbinv, hSinv, Matrix.submatrix_apply, id_eq, e, finSumFinEquiv_apply_right,
      Fin.natAddEmb_apply, π, Equiv.ofBijective_apply, f, hnot, ↓reduceDIte]
    exact congrArg (T⁻¹ (Fin.natAdd D b)) (congrArg Ic (Fin.ext hsub))
  rw [h11, h22] at hdet
  refine ⟨Equiv.Perm.sign π, ?_⟩
  have hmulS : (T.submatrix I (Fin.castAddEmb k)).det = S.det * (T⁻¹.submatrix (Fin.natAddEmb D) Ic).det := by
    calc (T.submatrix I (Fin.castAddEmb k)).det
        = (T.submatrix I (Fin.castAddEmb k)).det * S.det⁻¹ * S.det := by
          rw [mul_assoc, inv_mul_cancel₀ hS_unit.ne_zero, mul_one]
      _ = S.det * (T⁻¹.submatrix (Fin.natAddEmb D) Ic).det := by rw [hdet, mul_comm]
  rw [hmulS, hS_det]

/-- Complementary Plücker archimedean volume ratio identity:
For invertible `T : Mat_{D+k}(ℂ)`, `gramDet (T_{•, 0..D-1}) = ‖T.det‖^2 * gramDet ((T⁻¹)_{D..D+k-1, •}ᵀ)`. -/
lemma jacobi_gramDet_ratio {D k : ℕ} {T : Matrix (Fin (D + k)) (Fin (D + k)) ℂ} (hT : IsUnit T.det) :
    gramDet (T.submatrix id (Fin.castAddEmb k)) =
      ‖T.det‖ ^ 2 * gramDet ((T⁻¹.submatrix (Fin.natAddEmb D) id)ᵀ) := by
  classical
  rw [gramDet_eq_sum_orderEmb_norm_sq, gramDet_eq_sum_orderEmb_norm_sq, Finset.mul_sum]
  -- Biject `Fin D ↪o Fin (D + k)` with `Fin k ↪o Fin (D + k)` via `complOrderEmb`!
  have hcard_c : ∀ {a b : ℕ} (J : Fin a ↪o Fin (a + b)), (Finset.univ \ Finset.image J Finset.univ).card = b := by
    intro a b J
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ J.injective,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]; omega
  let e : (Fin D ↪o Fin (D + k)) ≃ (Fin k ↪o Fin (D + k)) :=
    { toFun := complOrderEmb
      invFun := fun J => (Finset.univ \ Finset.image J Finset.univ).orderEmbOfFin (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ J.injective,
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]; omega)
      left_inv := fun I => by
        have hrg1 : Finset.image (complOrderEmb I) Finset.univ = Finset.univ \ Finset.image I Finset.univ := by
          ext x; rw [Finset.mem_image]; simp only [Finset.mem_univ, true_and]
          have hrg := Finset.range_orderEmbOfFin (Finset.univ \ Finset.image I Finset.univ) (hcard_c I)
          exact show x ∈ Set.range (complOrderEmb I) ↔ _ by dsimp only [complOrderEmb]; rw [hrg]; rfl
        have hcomp : Finset.univ \ (Finset.univ \ Finset.image I Finset.univ) = Finset.image I Finset.univ :=
          Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
        exact (Finset.orderEmbOfFin_unique' _ (fun a => by
          rw [hrg1, hcomp]; exact Finset.mem_image_of_mem I (Finset.mem_univ a))).symm
      right_inv := fun J => by
        have hcJ : (Finset.univ \ Finset.image J Finset.univ).card = D := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ J.injective,
            Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]; omega
        let invJ : Fin D ↪o Fin (D + k) := (Finset.univ \ Finset.image J Finset.univ).orderEmbOfFin hcJ
        have hrg1 : Finset.image invJ Finset.univ = Finset.univ \ Finset.image J Finset.univ := by
          ext x; rw [Finset.mem_image]; simp only [Finset.mem_univ, true_and]
          have hrg := Finset.range_orderEmbOfFin (Finset.univ \ Finset.image J Finset.univ) hcJ
          exact show x ∈ Set.range invJ ↔ _ by dsimp only [invJ]; rw [hrg]; rfl
        have hcomp : Finset.univ \ (Finset.univ \ Finset.image J Finset.univ) = Finset.image J Finset.univ :=
          Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
        exact (Finset.orderEmbOfFin_unique' _ (fun a => by
          change J a ∈ Finset.univ \ Finset.image invJ Finset.univ
          rw [hrg1, hcomp]; exact Finset.mem_image_of_mem J (Finset.mem_univ a))).symm }
  refine Fintype.sum_equiv e _ _ fun I => ?_
  have heI : e I = complOrderEmb I := rfl
  rw [heI]
  obtain ⟨s, hs⟩ := jacobi_complementary_minor_det hT I
  have hL : ((T.submatrix id (Fin.castAddEmb k)).submatrix I id).det = (T.submatrix I (Fin.castAddEmb k)).det := rfl
  have hR : (((T⁻¹.submatrix (Fin.natAddEmb D) id)ᵀ).submatrix (complOrderEmb I) id).det =
      (T⁻¹.submatrix (Fin.natAddEmb D) (complOrderEmb I)).det := by
    rw [← Matrix.det_transpose]; rfl
  rw [hL, hR, hs, norm_mul, norm_mul, mul_pow, mul_pow]
  have hs1 : ‖(s : ℂ)‖ = 1 := by rcases Int.units_eq_one_or s with h | h <;> simp [h]
  rw [hs1, one_pow, one_mul]

/-- Complementary Plücker non-archimedean exterior-norm ratio identity:
For invertible `T : Mat_{D+k}(L)` over `(L, v)`,
`extMaxNorm v (T_{•, 0..D-1}) = v T.det * extMaxNorm v ((T⁻¹)_{D..D+k-1, •}ᵀ)`. -/
lemma jacobi_extMaxNorm_ratio {L : Type*} [Field L] {v : AbsoluteValue L ℝ} {D k : ℕ}
    {T : Matrix (Fin (D + k)) (Fin (D + k)) L} (hT : IsUnit T.det) :
    extMaxNorm v (T.submatrix id (Fin.castAddEmb k)) =
      v T.det * extMaxNorm v ((T⁻¹.submatrix (Fin.natAddEmb D) id)ᵀ) := by
  classical
  have hv_pos : 0 < v T.det := v.pos hT.ne_zero
  -- Helper: any injective `I : Fin r ↪ Fin n` can be sorted to an order embedding `I0 : Fin r ↪o Fin n` with equal `v (det)`!
  have hsort_det : ∀ {r n : ℕ} (M : Matrix (Fin n) (Fin r) L) (I : Fin r ↪ Fin n),
      ∃ I0 : Fin r ↪o Fin n, v (M.submatrix I id).det = v (M.submatrix I0 id).det := by
    intro r n M I
    let S := Finset.image I Finset.univ
    have hcard : S.card = r := by rw [Finset.card_image_of_injective _ I.injective, Finset.card_univ, Fintype.card_fin]
    let I0 : Fin r ↪o Fin n := S.orderEmbOfFin hcard
    have hex : ∀ a : Fin r, ∃ b : Fin r, I0 b = I a := fun a => by
      have hrg := Finset.range_orderEmbOfFin S hcard
      exact Set.mem_range.mp (hrg.symm ▸ (Finset.mem_coe.mpr (Finset.mem_image_of_mem I (Finset.mem_univ a))))
    choose f hf using hex
    have hfinj : Function.Injective f := fun a b h => I.injective ((hf a).symm.trans (by rw [h]; exact hf b))
    let τ : Equiv.Perm (Fin r) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨I0, ?_⟩
    have hsub : M.submatrix I id = (M.submatrix I0 id).submatrix τ id := by
      ext a b; simp [Matrix.submatrix_apply, τ, hf a]
    rw [hsub, Matrix.det_permute, map_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  apply le_antisymm
  · rw [extMaxNorm_le_iff v _ (mul_nonneg hv_pos.le (extMaxNorm_nonneg v _))]
    intro I
    obtain ⟨I0, hI0⟩ := hsort_det (T.submatrix id (Fin.castAddEmb k)) I
    rw [hI0]
    obtain ⟨s, hs⟩ := jacobi_complementary_minor_det hT I0
    have hL : ((T.submatrix id (Fin.castAddEmb k)).submatrix I0 id).det = (T.submatrix I0 (Fin.castAddEmb k)).det := rfl
    have hR : (((T⁻¹.submatrix (Fin.natAddEmb D) id)ᵀ).submatrix (complOrderEmb I0) id).det =
        (T⁻¹.submatrix (Fin.natAddEmb D) (complOrderEmb I0)).det := by
      rw [← Matrix.det_transpose]; rfl
    rw [hL, hs, map_mul, map_mul]
    have hs1 : v (s : L) = 1 := by rcases Int.units_eq_one_or s with h | h <;> simp [h]
    rw [hs1, one_mul, ← hR]
    exact mul_le_mul_of_nonneg_left (minor_le_extMaxNorm v _ (complOrderEmb I0).toEmbedding) hv_pos.le
  · rw [← le_div_iff₀' hv_pos, extMaxNorm_le_iff v _ (div_nonneg (extMaxNorm_nonneg v _) hv_pos.le)]
    intro J
    obtain ⟨J0, hJ0⟩ := hsort_det ((T⁻¹.submatrix (Fin.natAddEmb D) id)ᵀ) J
    rw [hJ0, le_div_iff₀' hv_pos]
    have hcJ0 : (Finset.univ \ Finset.image J0 Finset.univ).card = D := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ J0.injective,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]; omega
    let I0 : Fin D ↪o Fin (D + k) := (Finset.univ \ Finset.image J0 Finset.univ).orderEmbOfFin hcJ0
    have hIc : complOrderEmb I0 = J0 := by
      have hrg1 : Finset.image I0 Finset.univ = Finset.univ \ Finset.image J0 Finset.univ := by
        ext x; rw [Finset.mem_image]; simp only [Finset.mem_univ, true_and]
        have hrg := Finset.range_orderEmbOfFin (Finset.univ \ Finset.image J0 Finset.univ) hcJ0
        exact show x ∈ Set.range I0 ↔ _ by dsimp only [I0]; rw [hrg]; rfl
      have hcomp : Finset.univ \ (Finset.univ \ Finset.image J0 Finset.univ) = Finset.image J0 Finset.univ :=
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)
      exact (Finset.orderEmbOfFin_unique' _ (fun a => by
        rw [hrg1, hcomp]; exact Finset.mem_image_of_mem J0 (Finset.mem_univ a))).symm
    obtain ⟨s, hs⟩ := jacobi_complementary_minor_det hT I0
    rw [hIc] at hs
    have hL : ((T.submatrix id (Fin.castAddEmb k)).submatrix I0 id).det = (T.submatrix I0 (Fin.castAddEmb k)).det := rfl
    have hR : (((T⁻¹.submatrix (Fin.natAddEmb D) id)ᵀ).submatrix J0 id).det =
        (T⁻¹.submatrix (Fin.natAddEmb D) J0).det := by
      rw [← Matrix.det_transpose]; rfl
    have hEq : v T.det * v (((T⁻¹.submatrix (Fin.natAddEmb D) id)ᵀ).submatrix J0 id).det =
        v ((T.submatrix id (Fin.castAddEmb k)).submatrix I0 id).det := by
      rw [hL, hR, hs, map_mul, map_mul]
      have hs1 : v (s : L) = 1 := by rcases Int.units_eq_one_or s with h | h <;> simp [h]
      rw [hs1, one_mul]
    rw [hEq]
    exact minor_le_extMaxNorm v _ I0.toEmbedding

/-- Full-rank factorization of any matrix `A : Mat_D(F)` over a field `F`:
`A = B * C` with `B : D × rk` injective (`toLin' B`) and `C : rk × D` surjective (`toLin' C`),
where `rk = A.rank`. -/
lemma exists_full_rank_factorization {F : Type*} [Field F] {D : ℕ} (A : Matrix (Fin D) (Fin D) F) :
    ∃ (B : Matrix (Fin D) (Fin A.rank) F) (C : Matrix (Fin A.rank) (Fin D) F),
      A = B * C ∧
      Function.Injective (Matrix.toLin' B) ∧
      Function.Surjective (Matrix.toLin' C) := by
  classical
  let rk := A.rank
  let Rsub : Submodule F (Fin D → F) := LinearMap.range (Matrix.toLin' A)
  have hfin : Module.finrank F Rsub = rk := rfl
  let b : Module.Basis (Fin rk) F Rsub := (Module.finBasis F Rsub).reindex (finCongr hfin)
  let B : Matrix (Fin D) (Fin rk) F := Matrix.of fun p a => (b a : Fin D → F) p
  let C : Matrix (Fin rk) (Fin D) F := Matrix.of fun a q =>
    b.repr ⟨A *ᵥ Pi.single q 1, ⟨Pi.single q 1, rfl⟩⟩ a
  refine ⟨B, C, ?_, ?_, ?_⟩
  · ext p q
    rw [Matrix.mul_apply]
    have hrep := b.sum_repr ⟨A *ᵥ Pi.single q 1, ⟨Pi.single q 1, rfl⟩⟩
    have hp := congrFun (congrArg Subtype.val hrep) p
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
      smul_eq_mul] at hp
    conv_rhs at hp => rw [Matrix.mulVec_single_one, Matrix.col_apply]
    rw [← hp]
    refine Finset.sum_congr rfl fun a _ => by simp only [B, C, Matrix.of_apply, mul_comm]
  · intro x y hxy
    have hli := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    have hdiff : ∑ a : Fin rk, (x a - y a) • b a = 0 := Subtype.ext <| by
      ext p; simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
        Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
      have h := congrFun hxy p
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at h
      have h1 : ∑ a : Fin rk, (x a - y a) * (b a : Fin D → F) p =
          (∑ a : Fin rk, B p a * x a) - ∑ a : Fin rk, B p a * y a := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by simp only [B, Matrix.of_apply]; ring
      rw [h1, h, sub_self]
    ext a; exact sub_eq_zero.mp (hli (fun a => x a - y a) hdiff a)
  · intro y
    have hmem : B *ᵥ y ∈ Rsub := by
      have hsum : B *ᵥ y = ∑ a : Fin rk, y a • (b a : Fin D → F) := by
        ext p; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          B, Matrix.of_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hsum]; exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (b a).2
    obtain ⟨x, hx⟩ := hmem
    refine ⟨x, ?_⟩
    have hBC : B *ᵥ (C *ᵥ x) = B *ᵥ y := by
      rw [Matrix.mulVec_mulVec]
      have hprod : B * C = A := by
        ext p q; rw [Matrix.mul_apply]
        have hrep := b.sum_repr ⟨A *ᵥ Pi.single q 1, ⟨Pi.single q 1, rfl⟩⟩
        have hp := congrFun (congrArg Subtype.val hrep) p
        simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
          smul_eq_mul] at hp
        conv_rhs at hp => rw [Matrix.mulVec_single_one, Matrix.col_apply]
        rw [← hp]; exact Finset.sum_congr rfl fun a _ => by simp only [B, C, Matrix.of_apply, mul_comm]
      rw [hprod]; exact hx
    -- Use injectivity of `toLin' B`!
    have hinj : Function.Injective (Matrix.toLin' B) := by
      intro x1 x2 hxy
      have hli := b.linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      have hdiff : ∑ a : Fin rk, (x1 a - x2 a) • b a = 0 := Subtype.ext <| by
        ext p; simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply]
        have h := congrFun hxy p
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at h
        have h1 : ∑ a : Fin rk, (x1 a - x2 a) * (b a : Fin D → F) p =
            (∑ a : Fin rk, B p a * x1 a) - ∑ a : Fin rk, B p a * x2 a := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by simp only [B, Matrix.of_apply]; ring
        rw [h1, h, sub_self]
      ext a; exact sub_eq_zero.mp (hli (fun a => x1 a - x2 a) hdiff a)
    exact hinj hBC

/-- Extending an injective `(D + k) × D` matrix `A` to an invertible `(D + k) × (D + k)` matrix `S`
whose first `D` columns equal `A`. -/
lemma exists_invertible_extension_left {F : Type*} [Field F] {D k : ℕ}
    (A : Matrix (Fin (D + k)) (Fin D) F) (hinj : Function.Injective (Matrix.toLin' A)) :
    ∃ S : Matrix (Fin (D + k)) (Fin (D + k)) F,
      IsUnit S.det ∧ S.submatrix id (Fin.castAddEmb k) = A := by
  classical
  let sub1 : Submodule F (Fin (D + k) → F) := LinearMap.range (Matrix.toLin' A)
  obtain ⟨sub2, hcompl⟩ := Submodule.exists_isCompl sub1
  have hfin1 : Module.finrank F sub1 = D := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hfin2 : Module.finrank F sub2 = k := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [hfin1, Module.finrank_fin_fun] at hadd; omega
  let b2 : Module.Basis (Fin k) F sub2 := (Module.finBasis F sub2).reindex (finCongr hfin2)
  let S : Matrix (Fin (D + k)) (Fin (D + k)) F := Matrix.of fun p q =>
    if hq : q.1 < D then A p ⟨q.1, hq⟩ else (b2 ⟨q.1 - D, by omega⟩ : Fin (D + k) → F) p
  have hS_inj : Function.Injective (Matrix.toLin' S) := by
    rw [injective_iff_map_eq_zero]; intro x hx
    let x1 : Fin D → F := fun a => x ⟨a.1, by omega⟩
    let x2 : Fin k → F := fun b => x ⟨D + b.1, by omega⟩
    have hsplit : S *ᵥ x = A *ᵥ x1 + ∑ b : Fin k, x2 b • (b2 b : Fin (D + k) → F) := by
      ext p
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin (D + k) => q.1 < D)]
      congr 1
      · refine Finset.sum_bij (fun q hq => (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : Fin D))
          (fun _ _ => Finset.mem_univ _) (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun a _ => ⟨⟨a.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
          (fun q hq => by simp [S, x1, (Finset.mem_filter.mp hq).2])
      · refine Finset.sum_bij (fun q hq => (⟨q.1 - D, by have := (Finset.mem_filter.mp hq).2; have := q.2; omega⟩ : Fin k))
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun b _ => ⟨⟨D + b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun q hq => by
            have hge : ¬ q.1 < D := (Finset.mem_filter.mp hq).2
            have hqeq : (⟨D + (q.1 - D), by omega⟩ : Fin (D + k)) = q := Fin.ext (by dsimp; omega)
            simp only [S, Matrix.of_apply, dif_neg hge, x2, hqeq]; ring)
    rw [Matrix.toLin'_apply, hsplit] at hx
    have hv1 : A *ᵥ x1 ∈ sub1 := ⟨x1, rfl⟩
    have hv2 : ∑ b : Fin k, x2 b • (b2 b : Fin (D + k) → F) ∈ sub2 :=
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (b2 b).2
    have h1 : A *ᵥ x1 = 0 := by
      have hmem : A *ᵥ x1 ∈ sub1 ⊓ sub2 := ⟨hv1, by
        have : A *ᵥ x1 = -(∑ b : Fin k, x2 b • (b2 b : Fin (D + k) → F)) := eq_neg_of_add_eq_zero_left hx
        rw [this]; exact Submodule.neg_mem _ hv2⟩
      rw [hcompl.inf_eq_bot] at hmem; exact hmem
    have h2 : ∑ b : Fin k, x2 b • (b2 b : Fin (D + k) → F) = 0 := by rw [h1, zero_add] at hx; exact hx
    have hx1 : x1 = 0 := hinj (by simpa [Matrix.toLin'_apply] using h1)
    have hx2 : x2 = 0 := by
      have hli := b2.linearIndependent; rw [Fintype.linearIndependent_iff] at hli
      ext b; exact hli x2 (Subtype.ext (by simpa [Submodule.coe_sum] using h2)) b
    ext q; by_cases hq : q.1 < D
    · exact congrFun hx1 ⟨q.1, hq⟩
    · have hqeq : (⟨D + (q.1 - D), by omega⟩ : Fin (D + k)) = q := Fin.ext (by dsimp; omega)
      simpa [x2, hqeq] using congrFun hx2 ⟨q.1 - D, by omega⟩
  have hS_unit : IsUnit S.det := isUnit_det_of_injective_toLin' hS_inj
  refine ⟨S, hS_unit, ?_⟩
  ext p a; simp [S, Fin.castAddEmb_apply, a.2]

/-- **Cramer Non-Archimedean Integral Factorization**:
Over a non-archimedean field `(L, v)`, any matrix `M' : Mat_D(L)` of rank `r` with all entries
having `v ≤ 1` factors as `M' = B' * A'` (`B' : D × r`, `A' : r × D`) with ALL entries of `B'`
and `A'` having `v ≤ 1`. -/
lemma exists_nonarch_integral_factorization {L : Type*} [Field L] {v : AbsoluteValue L ℝ}
    (hv : IsNonarchimedean v) {D : ℕ} (M' : Matrix (Fin D) (Fin D) L)
    (hM' : ∀ p q, v (M' p q) ≤ 1) :
    ∃ (B' : Matrix (Fin D) (Fin M'.rank) L) (A' : Matrix (Fin M'.rank) (Fin D) L),
      M' = B' * A' ∧ (∀ p a, v (B' p a) ≤ 1) ∧ (∀ a q, v (A' a q) ≤ 1) := by
  classical
  let r := M'.rank
  by_cases hr0 : r = 0
  · refine ⟨0, 0, ?_, fun _ _ => by simp, fun _ _ => by simp⟩
    have hbot : LinearMap.range (Matrix.toLin' M') = ⊥ := Submodule.finrank_eq_zero.mp hr0
    ext p q
    have hmem : M' *ᵥ Pi.single q 1 ∈ LinearMap.range (Matrix.toLin' M') := ⟨Pi.single q 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    simpa [Matrix.mulVec_single_one] using congrFun hmem p
  -- Factor `M' = B0 * A0` over `L`, pick maximal-norm `r × r` minor `(I0, J0)` of `M'`!
  obtain ⟨B0, A0, hM0, hB0_inj, hA0_surj⟩ := exists_full_rank_factorization M'
  -- First show `∃ (I, J) : (Fin r ↪ Fin D) × (Fin r ↪ Fin D), (M'.submatrix I J).det ≠ 0`!
  have hr_le : r ≤ D := by
    dsimp only [r]; rw [matrix_rank_eq_finrank_toLin]; simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range (Matrix.toLin' M'))
  have hB0_minor : ∃ I : Fin r ↪ Fin D, (B0.submatrix I id).det ≠ 0 := by
    have hne : extMaxNorm v B0 ≠ 0 := (extMaxNorm_pos_of_injective v hB0_inj).2.ne'
    obtain ⟨I, hI⟩ := exists_eq_extMaxNorm hr_le v B0
    exact ⟨I, fun h0 => hne (by rw [← hI, h0, map_zero])⟩
  have hA0_minor : ∃ J : Fin r ↪ Fin D, (A0.submatrix id J).det ≠ 0 := by
    have hA0T_inj : Function.Injective (Matrix.toLin' A0ᵀ) := by
      rw [injective_iff_map_eq_zero]; intro y hy
      ext a
      obtain ⟨x, hx⟩ := hA0_surj (Pi.single a 1)
      have hdot : y ⬝ᵥ (A0 *ᵥ x) = (A0ᵀ *ᵥ y) ⬝ᵥ x := by
        rw [dotProduct_mulVec, Matrix.mulVec_transpose]
      rw [Matrix.toLin'_apply] at hx hy
      rw [hx, hy, zero_dotProduct] at hdot
      simpa [dotProduct, Pi.single_apply] using hdot
    have hne : extMaxNorm v A0ᵀ ≠ 0 := (extMaxNorm_pos_of_injective v hA0T_inj).2.ne'
    obtain ⟨J, hJ⟩ := exists_eq_extMaxNorm hr_le v A0ᵀ
    refine ⟨J, fun h0 => hne ?_⟩
    rw [← hJ, ← Matrix.det_transpose]
    change v (A0.submatrix id J).det = 0; rw [h0, map_zero]
  -- Maximize `v (M'.submatrix I J).det` over all `(I, J) : (Fin r ↪ Fin D) × (Fin r ↪ Fin D)`!
  obtain ⟨I1, hI1⟩ := hB0_minor
  obtain ⟨J1, hJ1⟩ := hA0_minor
  have hne_pair : (Finset.univ : Finset ((Fin r ↪ Fin D) × (Fin r ↪ Fin D))).Nonempty :=
    ⟨(I1, J1), Finset.mem_univ _⟩
  obtain ⟨⟨I0, J0⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun p : (Fin r ↪ Fin D) × (Fin r ↪ Fin D) => v (M'.submatrix p.1 p.2).det) hne_pair
  have hdet_ne : (M'.submatrix I0 J0).det ≠ 0 := by
    have h1 : (M'.submatrix I1 J1).det ≠ 0 := by
      have hsub : M'.submatrix I1 J1 = B0.submatrix I1 id * A0.submatrix id J1 := by
        ext a b; simpa [Matrix.mul_apply] using congrFun (congrFun hM0 (I1 a)) (J1 b)
      rw [hsub, Matrix.det_mul]; exact mul_ne_zero hI1 hJ1
    have hpos : 0 < v (M'.submatrix I0 J0).det :=
      lt_of_lt_of_le (v.pos h1) (hmax (I1, J1) (Finset.mem_univ _))
    intro h0; rw [h0, map_zero] at hpos; exact lt_irrefl 0 hpos
  have hdet_u : IsUnit (M'.submatrix I0 J0).det := isUnit_iff_ne_zero.mpr hdet_ne
  -- Define `B' := M'.submatrix id J0 * (M'.submatrix I0 J0)⁻¹` and `A' := M'.submatrix I0 id`!
  let B' : Matrix (Fin D) (Fin r) L := M'.submatrix id J0 * (M'.submatrix I0 J0)⁻¹
  let A' : Matrix (Fin r) (Fin D) L := M'.submatrix I0 id
  refine ⟨B', A', ?_, ?_, fun a q => hM' (I0 a) q⟩
  · -- Prove `M' = B' * A'`! Since `M' = B0 * A0`, `M'.submatrix I0 J0 = B0_I0 * A0_J0` so `B0_I0, A0_J0` are invertible!
    have hsub : M'.submatrix I0 J0 = B0.submatrix I0 id * A0.submatrix id J0 := by
      ext a b; simpa [Matrix.mul_apply] using congrFun (congrFun hM0 (I0 a)) (J0 b)
    have hmul_det := congrArg Matrix.det hsub
    rw [Matrix.det_mul] at hmul_det
    have hB0_u : IsUnit (B0.submatrix I0 id).det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (hmul_det ▸ hdet_ne))
    have hA0_u : IsUnit (A0.submatrix id J0).det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (hmul_det ▸ hdet_ne))
    have hinv : (M'.submatrix I0 J0)⁻¹ = (A0.submatrix id J0)⁻¹ * (B0.submatrix I0 id)⁻¹ := by
      rw [hsub, Matrix.mul_inv_rev]
    have hB'_eq : B' = B0 * (B0.submatrix I0 id)⁻¹ := by
      have h1 : M'.submatrix id J0 = B0 * A0.submatrix id J0 := by
        ext p b; simpa [Matrix.mul_apply] using congrFun (congrFun hM0 p) (J0 b)
      dsimp only [B']; rw [h1, hinv, Matrix.mul_assoc, ← Matrix.mul_assoc (A0.submatrix id J0),
        Matrix.mul_nonsing_inv _ hA0_u, Matrix.one_mul]
    have hA'_eq : A' = B0.submatrix I0 id * A0 := by
      dsimp only [A']; ext a q; simpa [Matrix.mul_apply] using congrFun (congrFun hM0 (I0 a)) q
    rw [hB'_eq, hA'_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (B0.submatrix I0 id)⁻¹,
      Matrix.nonsing_inv_mul _ hB0_u, Matrix.one_mul, ← hM0]
  · -- Every entry `B' p a` is the ratio of an `r × r` minor (replacing row `a` of `I0` with `p`) to `det(M'_{I0, J0})`, hence `v ≤ 1`!
    intro p a
    have hdet_num : (M'.submatrix (Function.update I0 a p) J0).det = B' p a * (M'.submatrix I0 J0).det := by
      -- Since `(M'.submatrix (update I0 a p) J0) = (B'.submatrix (update I0 a p) id) * (M'.submatrix I0 J0)`,
      -- and `B'.submatrix I0 id = 1`, row `b ≠ a` is `e_b` while row `a` is row `p` of `B'`!
      have hB'_I0 : B'.submatrix I0 id = 1 := by
        have h1 : B'.submatrix I0 id = (M'.submatrix I0 J0) * (M'.submatrix I0 J0)⁻¹ := by
          dsimp only [B']; ext b c; simp [Matrix.mul_apply]
        rw [h1, Matrix.mul_nonsing_inv _ hdet_u]
      have hfac : M'.submatrix (Function.update I0 a p) J0 =
          B'.submatrix (Function.update I0 a p) id * M'.submatrix I0 J0 := by
        ext b c
        have hBM : B' * M'.submatrix I0 J0 = M'.submatrix id J0 := by
          dsimp only [B']; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet_u, Matrix.mul_one]
        have h := congrFun (congrFun hBM (Function.update I0 a p b)) c
        simpa [Matrix.mul_apply] using h.symm
      rw [hfac, Matrix.det_mul]
      congr 1
      -- Determinant of `1.updateRow a (B' p)` equals `B' p a`!
      have hupd : B'.submatrix (Function.update I0 a p) id = (1 : Matrix (Fin r) (Fin r) L).updateRow a (B' p) := by
        ext b c
        by_cases hba : b = a
        · subst hba; simp [Matrix.updateRow_self]
        · rw [Matrix.updateRow_ne hba]
          have h := congrFun (congrFun hB'_I0 b) c
          simpa [Matrix.submatrix_apply, Function.update_of_ne hba] using h
      rw [hupd, det_updateRow_one_eq]
    have hnum_le : v (M'.submatrix (Function.update I0 a p) J0).det ≤ v (M'.submatrix I0 J0).det := by
      by_cases hinj : Function.Injective (Function.update I0 a p)
      · exact hmax (⟨Function.update I0 a p, hinj⟩, J0) (Finset.mem_univ _)
      · have hex : ∃ b1 b2 : Fin r, b1 ≠ b2 ∧ Function.update I0 a p b1 = Function.update I0 a p b2 := by
          by_contra h; push Not at h
          exact hinj fun b1 b2 h12 => by_contra fun hne => h b1 b2 hne h12
        obtain ⟨b1, b2, hne, heq⟩ := hex
        have h0 : (M'.submatrix (Function.update I0 a p) J0).det = 0 :=
          Matrix.det_zero_of_row_eq hne (funext fun c => by simp [Matrix.submatrix_apply, heq])
        rw [h0, map_zero]; exact v.nonneg _
    rw [hdet_num, map_mul] at hnum_le
    have hpos := v.pos hdet_ne
    nlinarith

/-- **Cramer Primitive Non-Archimedean Normalization**:
For an injective `n × k` matrix `X` over `(L, v)` (`k ≤ n`), there exists `G ∈ GL_k(L)` such that
all entries of `X * G` have `v ≤ 1` and `extMaxNorm v (X * G) = 1`. -/
lemma exists_nonarch_primitive_right {L : Type*} [Field L] {v : AbsoluteValue L ℝ}
    (_hv : IsNonarchimedean v) {n k : ℕ} (X : Matrix (Fin n) (Fin k) L)
    (hinj : Function.Injective (Matrix.toLin' X)) :
    ∃ G : Matrix (Fin k) (Fin k) L,
      IsUnit G.det ∧ (∀ p a, v ((X * G) p a) ≤ 1) ∧ extMaxNorm v (X * G) = 1 := by
  obtain ⟨hk_le, hpos⟩ := extMaxNorm_pos_of_injective v hinj
  obtain ⟨_, G, hG_u, _, hXG_norm, hXG_ent⟩ := exists_max_pivot_basis hk_le hpos
  exact ⟨G, hG_u, hXG_ent, hXG_norm⟩

/-- **Archimedean Column-Isometry Normalization**:
For an injective `n × k` complex matrix `X`, there exists `G ∈ GL_k(ℂ)` such that
`(X * G)ᴴ * (X * G) = 1` (hence `frobNormSq (X * G) = k` and `gramDet (X * G) = 1`). -/
lemma exists_arch_col_isometry {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℂ)
    (hinj : Function.Injective (Matrix.toLin' X)) :
    ∃ G : Matrix (Fin k) (Fin k) ℂ,
      IsUnit G.det ∧ (X * G)ᴴ * (X * G) = 1 ∧ frobNormSq (X * G) = (k : ℝ) ∧ gramDet (X * G) = 1 := by
  have hpd : (Xᴴ * X).PosDef := posDef_conjTranspose_mul_self_of_injective hinj
  obtain ⟨G, hG_unit, _, hG_eq, _, _⟩ := exists_inv_sqrt_of_posDef hpd
  have horth : (X * G)ᴴ * (X * G) = 1 := by
    calc (X * G)ᴴ * (X * G) = Gᴴ * (Xᴴ * X) * G := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := hG_eq
  refine ⟨G, hG_unit, horth, ?_, ?_⟩
  · rw [frobNormSq_eq_trace_re, horth, Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
  · unfold gramDet; rw [horth, Matrix.det_one, Complex.one_re]

/-- **Trace AM–GM Gram Determinant Bound**:
For any `A : Matrix (Fin n) (Fin D) ℂ` with `1 ≤ D` and `(Aᴴ * A).trace.re ≤ D`, `gramDet A ≤ 1`. -/
lemma gramDet_le_one_of_trace_le_dim {n D : ℕ} (hD : 1 ≤ D) (A : Matrix (Fin n) (Fin D) ℂ)
    (htr : (Aᴴ * A).trace.re ≤ (D : ℝ)) :
    gramDet A ≤ 1 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  let hpsd := Matrix.posSemidef_conjTranspose_mul_self A
  have hdet_eq : gramDet A = ∏ r : Fin D, hpsd.isHermitian.eigenvalues r := by
    unfold gramDet
    rw [hpsd.isHermitian.det_eq_prod_eigenvalues]
    exact re_prod_ofReal _
  have htr_eq : (Aᴴ * A).trace.re = ∑ r : Fin D, hpsd.isHermitian.eigenvalues r := by
    rw [hpsd.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
  rw [hdet_eq]
  have ham := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin D))
    (fun _ => (1 : ℝ) / (D : ℝ)) hpsd.isHermitian.eigenvalues
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hDpos.ne'])
    (fun r _ => hpsd.eigenvalues_nonneg r)
  have hL : ∏ r : Fin D, (hpsd.isHermitian.eigenvalues r) ^ ((1 : ℝ) / (D : ℝ)) =
      (∏ r : Fin D, hpsd.isHermitian.eigenvalues r) ^ ((1 : ℝ) / (D : ℝ)) :=
    (finset_prod_rpow_eq Finset.univ _ (fun r _ => hpsd.eigenvalues_nonneg r) _).symm
  have hR : ∑ r : Fin D, (1 : ℝ) / (D : ℝ) * hpsd.isHermitian.eigenvalues r ≤ 1 := by
    rw [← Finset.mul_sum, ← htr_eq]
    calc (1 : ℝ) / (D : ℝ) * (Aᴴ * A).trace.re ≤ (1 : ℝ) / (D : ℝ) * (D : ℝ) :=
          mul_le_mul_of_nonneg_left htr (by positivity)
      _ = 1 := by field_simp [hDpos.ne']
  rw [hL] at ham
  have hle1 : (∏ r : Fin D, hpsd.isHermitian.eigenvalues r) ^ ((1 : ℝ) / (D : ℝ)) ≤ 1 := ham.trans hR
  have hprod_nn : 0 ≤ ∏ r : Fin D, hpsd.isHermitian.eigenvalues r :=
    Finset.prod_nonneg fun r _ => hpsd.eigenvalues_nonneg r
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hprod_nn _) hle1 hDpos.le
  rw [← Real.rpow_mul hprod_nn, one_div_mul_cancel hDpos.ne', Real.rpow_one, Real.one_rpow] at hpow
  exact hpow

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1600000 in
/-- **Gale Duality Nuclear Transfer Theorem**:
Given any strictly full tuple `M : ι → Mat_D(K)` (`D ≥ 2`) with rank sum `R = ∑ i, (M i).rank`
and excess `k = R - D ≥ 1`, there exists a complementary tuple `N : ι → Mat_k(K)` such that:
1. `∀ i, (N i).rank = (M i).rank`,
2. `2 ≤ k → IsStrictlyFull N`, and
3. for EVERY finite-contractive `P : AdelicPair K D` with `∀ v, ∑ i, nucNorm (P.archOp v (M i)) ≤ D`,
   there exists a finite-contractive `P_dual : AdelicPair K k` for `N` with
   `∀ v, ∑ i, nucNorm (P_dual.archOp v (N i)) ≤ k` and
   `deg P_dual.metricF ⊤ - deg P_dual.metricE ⊤ ≤ deg P.metricF ⊤ - deg P.metricE ⊤`. -/
theorem galeDual_nuclear_transfer {D : ℕ} (hD : 2 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M) :
    let R : ℕ := ∑ i : ι, (M i).rank
    let k : ℕ := R - D
    ∃ N : ι → Matrix (Fin k) (Fin k) K,
      (∀ i : ι, (N i).rank = (M i).rank) ∧
      (2 ≤ k → IsStrictlyFull N) ∧
      (∀ P : AdelicPair K D, P.IsFinContractive M →
        (∀ v : InfinitePlace K, ∑ i : ι, nucNorm (P.archOp v (M i)) ≤ (D : ℝ)) →
        ∃ P_dual : AdelicPair K k, P_dual.IsFinContractive N ∧
          (∀ v : InfinitePlace K, ∑ i : ι, nucNorm (P_dual.archOp v (N i)) ≤ (k : ℝ)) ∧
          deg P_dual.metricF ⊤ - deg P_dual.metricE ⊤ ≤ deg P.metricF ⊤ - deg P.metricE ⊤) := by
  classical
  intro R k
  have hR_ge : D + 1 ≤ R := sum_rank_ge_dim_add_one hstrict hD
  have hDk : D + k = R := by omega
  have hk_pos : 1 ≤ k := by omega
  -- Step 1: Factor each `M i = B_i * A_i` through `Fin (M i).rank`, and index `W := Σ i, Fin (M i).rank ≃ Fin (D + k)`!
  have hfac : ∀ i : ι, ∃ (Bi : Matrix (Fin D) (Fin (M i).rank) K) (Ai : Matrix (Fin (M i).rank) (Fin D) K),
      M i = Bi * Ai ∧ Function.Injective (Matrix.toLin' Bi) ∧ Function.Surjective (Matrix.toLin' Ai) :=
    fun i => exists_full_rank_factorization (M i)
  choose B_sl A_sl hM_fac hB_inj hA_surj using hfac
  let Widx := Σ i : ι, Fin (M i).rank
  have hWcard : Fintype.card Widx = D + k := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hDk.symm
  let eW : Widx ≃ Fin (D + k) := Fintype.equivFinOfCardEq hWcard
  -- Stacked matrix `A_mat : (D + k) × D` and concatenated matrix `B_mat : D × (D + k)`!
  let A_mat : Matrix (Fin (D + k)) (Fin D) K := Matrix.of fun w q =>
    let p := eW.symm w; A_sl p.1 p.2 q
  let B_mat : Matrix (Fin D) (Fin (D + k)) K := Matrix.of fun p w =>
    let q := eW.symm w; B_sl q.1 p q.2
  have hA_mat_apply : ∀ (i : ι) (a : Fin (M i).rank) (q : Fin D), A_mat (eW ⟨i, a⟩) q = A_sl i a q := fun i a q => by
    dsimp only [A_mat, Matrix.of_apply]; rw [eW.symm_apply_apply]
  have hB_mat_apply : ∀ (p : Fin D) (i : ι) (a : Fin (M i).rank), B_mat p (eW ⟨i, a⟩) = B_sl i p a := fun p i a => by
    dsimp only [B_mat, Matrix.of_apply]; rw [eW.symm_apply_apply]
  have hA_inj : Function.Injective (Matrix.toLin' A_mat) := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hMx : ∀ i : ι, M i *ᵥ x = 0 := fun i => by
      have hAi : A_sl i *ᵥ x = 0 := by
        ext a
        have hw := congrFun hx (eW ⟨i, a⟩)
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hA_mat_apply] using hw
      rw [hM_fac i, ← Matrix.mulVec_mulVec, hAi, Matrix.mulVec_zero]
    have hmem : x ∈ ⨅ i : ι, LinearMap.ker (Matrix.toLin' (M i)) := by
      rw [Submodule.mem_iInf]; intro i; simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hMx i
    rw [iInf_ker_eq_bot_of_isFull hstrict.1] at hmem; exact hmem
  have hBT_inj : Function.Injective (Matrix.toLin' B_matᵀ) := by
    rw [injective_iff_map_eq_zero]; intro y hy
    have hMT : ∀ i : ι, (M i)ᵀ *ᵥ y = 0 := fun i => by
      have hBi : (B_sl i)ᵀ *ᵥ y = 0 := by
        ext a
        have hw := congrFun hy (eW ⟨i, a⟩)
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hB_mat_apply] using hw
      rw [hM_fac i, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hBi, Matrix.mulVec_zero]
    have hfullT : IsFull (fun i : ι => (M i)ᵀ) := (isStrictlyFull_transpose_of_isStrictlyFull hstrict).1
    have hmem : y ∈ ⨅ i : ι, LinearMap.ker (Matrix.toLin' (M i)ᵀ) := by
      rw [Submodule.mem_iInf]; intro i; simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hMT i
    rw [iInf_ker_eq_bot_of_isFull hfullT] at hmem; exact hmem
  -- Extend `A_mat` and `B_matᵀ` to invertible `(D + k) × (D + k)` matrices `S_A` and `S_B`!
  obtain ⟨S_A, hSA_u, hSA_left⟩ := exists_invertible_extension_left A_mat hA_inj
  obtain ⟨S_B, hSB_u, hSB_left⟩ := exists_invertible_extension_left B_matᵀ hBT_inj
  -- Define `C_mat : k × (D + k) := S_A⁻¹[D..D+k-1, •]` (so `ker C_mat = im A_mat`)
  -- and `L_mat : (D + k) × k := (S_B⁻¹[D..D+k-1, •])ᵀ` (so `im L_mat = ker B_mat`)!
  let C_mat : Matrix (Fin k) (Fin (D + k)) K := S_A⁻¹.submatrix (Fin.natAddEmb D) id
  let L_mat : Matrix (Fin (D + k)) (Fin k) K := (S_B⁻¹.submatrix (Fin.natAddEmb D) id)ᵀ
  -- Slice blocks `C_sl i : k × r_i`, `L_sl i : r_i × k`, and dual tuple `N i := C_sl i * L_sl i`!
  let C_sl : ∀ i : ι, Matrix (Fin k) (Fin (M i).rank) K := fun i =>
    Matrix.of fun b a => C_mat b (eW ⟨i, a⟩)
  let L_sl : ∀ i : ι, Matrix (Fin (M i).rank) (Fin k) K := fun i =>
    Matrix.of fun a b => L_mat (eW ⟨i, a⟩) b
  let N : ι → Matrix (Fin k) (Fin k) K := fun i => C_sl i * L_sl i
  -- Exactness properties: `ker C_mat = range A_mat`, `range L_mat = ker B_mat`, `C_mat` surj, `L_mat` inj!
  have hCA_zero : C_mat * A_mat = 0 := by
    ext b q
    rw [← hSA_left]
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul S_A hSA_u) (Fin.natAdd D b)) (Fin.castAdd k q)
    have hne : Fin.natAdd D b ≠ Fin.castAdd k q := fun heq => by
      have := congrArg Fin.val heq; simp at this; omega
    rw [Matrix.one_apply_ne hne] at h
    simpa [C_mat, Matrix.mul_apply, Matrix.submatrix_apply] using h
  have hBL_zero : B_mat * L_mat = 0 := by
    ext p b
    have h1 : (S_B⁻¹ * S_B) (Fin.natAdd D b) (Fin.castAdd k p) = 0 := by
      rw [Matrix.nonsing_inv_mul S_B hSB_u, Matrix.one_apply_ne]
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    rw [Matrix.zero_apply, ← h1, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hSBw : S_B w (Fin.castAdd k p) = B_mat p w := by
      have := congrFun (congrFun hSB_left w) p
      simpa [Matrix.submatrix_apply, Fin.castAddEmb_apply] using this
    rw [hSBw]; simp only [L_mat, Matrix.transpose_apply, Matrix.submatrix_apply, Fin.natAddEmb_apply, id_eq]; ring
  have hC_surj : Function.Surjective (Matrix.toLin' C_mat) := fun y => by
    let z : Fin (D + k) → K := fun idx => if h : idx.1 < D then 0 else y ⟨idx.1 - D, by omega⟩
    refine ⟨S_A *ᵥ z, ?_⟩
    ext b
    have h := congrFun (by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S_A hSA_u, Matrix.one_mulVec] :
      (S_A⁻¹ *ᵥ (S_A *ᵥ z)) = z) (Fin.natAdd D b)
    have hL : (Matrix.toLin' C_mat) (S_A *ᵥ z) b = (S_A⁻¹ *ᵥ (S_A *ᵥ z)) (Fin.natAdd D b) := rfl
    rw [hL, h]; simp [z]
  have hL_inj : Function.Injective (Matrix.toLin' L_mat) := by
    rw [injective_iff_map_eq_zero]; intro y hy
    have h1 : S_Bᵀ *ᵥ (L_mat *ᵥ y) = 0 := by rw [Matrix.toLin'_apply] at hy; rw [hy, Matrix.mulVec_zero]
    have h2 : (S_Bᵀ * L_mat) *ᵥ y = 0 := by rwa [Matrix.mulVec_mulVec] at h1
    ext b
    have hb := congrFun h2 (Fin.natAdd D b)
    have hprod : ∀ c : Fin k, (S_Bᵀ * L_mat) (Fin.natAdd D b) c = if b = c then 1 else 0 := fun c => by
      have h := congrFun (congrFun (Matrix.nonsing_inv_mul S_B hSB_u) (Fin.natAdd D c)) (Fin.natAdd D b)
      have heq : (S_Bᵀ * L_mat) (Fin.natAdd D b) c = (S_B⁻¹ * S_B) (Fin.natAdd D c) (Fin.natAdd D b) := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [L_mat, Matrix.transpose_apply, Matrix.submatrix_apply, Fin.natAddEmb_apply, id_eq]; ring
      rw [heq, h, Matrix.one_apply]
      by_cases hbc : b = c
      · subst hbc; simp
      · have hne : Fin.natAdd D c ≠ Fin.natAdd D b := fun he => hbc (Fin.ext (by have := congrArg Fin.val he; simp at this; omega))
        simp [hbc, hne]
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hb
    simp_rw [hprod] at hb
    rw [Finset.sum_eq_single b] at hb
    · simpa using hb
    · intro c _ hc; simp [Ne.symm hc]
    · intro hm; exact absurd (Finset.mem_univ b) hm
  have hkerC_eq_imA : LinearMap.ker (Matrix.toLin' C_mat) = LinearMap.range (Matrix.toLin' A_mat) := by
    apply (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hCA_zero, Matrix.zero_mulVec]
    · have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' C_mat)
      have hrg : LinearMap.range (Matrix.toLin' C_mat) = ⊤ := LinearMap.range_eq_top.mpr hC_surj
      rw [hrg, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
      rw [LinearMap.finrank_range_of_inj hA_inj, Module.finrank_fin_fun]; omega
  have hB_surj : Function.Surjective (Matrix.toLin' B_mat) := by
    have hrg : LinearMap.range (Matrix.toLin' B_mat) = ⊤ := by
      have hperp : dotPerp (LinearMap.range (Matrix.toLin' B_mat)) = ⊥ := by
        ext y; simp only [mem_dotPerp, Submodule.mem_bot, LinearMap.mem_range, Matrix.toLin'_apply]
        constructor
        · intro hy
          have hBTy : B_matᵀ *ᵥ y = 0 := by
            ext w
            have h1 := hy (B_mat *ᵥ Pi.single w 1) ⟨Pi.single w 1, rfl⟩
            rw [dotProduct_mulVec, ← Matrix.mulVec_transpose] at h1
            simpa [dotProduct, Pi.single_apply] using h1
          exact hBT_inj (by simpa [Matrix.toLin'_apply] using hBTy)
        · rintro rfl _ _; simp
      rw [← dotPerp_dotPerp (LinearMap.range (Matrix.toLin' B_mat)), hperp]
      ext x; simp [mem_dotPerp]
    exact LinearMap.range_eq_top.mp hrg
  have himL_eq_kerB : LinearMap.range (Matrix.toLin' L_mat) = LinearMap.ker (Matrix.toLin' B_mat) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hBL_zero, Matrix.zero_mulVec]
    · have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' B_mat)
      have hrg : LinearMap.range (Matrix.toLin' B_mat) = ⊤ := LinearMap.range_eq_top.mpr hB_surj
      rw [hrg, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
      rw [LinearMap.finrank_range_of_inj hL_inj, Module.finrank_fin_fun]; omega
  -- Helper: strict fullness implies `⋂_{j ≠ i} ker (M j) = ⊥` (and symmetrically for `Mᵀ`)!
  have hker_del : ∀ (M' : ι → Matrix (Fin D) (Fin D) K) (hs : IsStrictlyFull M') (i : ι) (x : Fin D → K),
      (∀ j : ι, j ≠ i → M' j *ᵥ x = 0) → x = 0 := by
    intro M' hs i x hx
    by_contra hne
    let U : Submodule K (Fin D → K) := K ∙ x
    have hUdim : Module.finrank K U = 1 := finrank_span_singleton hne
    have hUne0 : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hUdim; omega
    have hUnetop : U ≠ ⊤ := fun h => by rw [h, finrank_top, Module.finrank_fin_fun] at hUdim; omega
    have hgt := hs.2 U hUne0 hUnetop
    have himg_le : imageSpan M' U ≤ Submodule.map (Matrix.toLin' (M' i)) U := by
      unfold imageSpan; rw [iSup_le_iff]; intro j
      by_cases hji : j = i
      · subst hji; exact le_rfl
      · rintro _ ⟨u, hu, rfl⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        simp only [map_smul, Matrix.toLin'_apply, hx j hji, smul_zero, Submodule.zero_mem]
    have hle1 : Module.finrank K (imageSpan M' U) ≤ 1 :=
      (Submodule.finrank_mono himg_le).trans ((Submodule.finrank_map_le _ _).trans hUdim.le)
    omega
  -- Blockwise injectivity of `C_sl i` and surjectivity of `L_sl i`, hence `(N i).rank = (M i).rank`!
  have hCsl_inj : ∀ i : ι, Function.Injective (Matrix.toLin' (C_sl i)) := fun i => by
    rw [injective_iff_map_eq_zero]; intro w hw
    let z : Fin (D + k) → K := fun idx =>
      let p := eW.symm idx; if h : p.1 = i then w (h ▸ p.2) else 0
    have hz_eq : ∀ a : Fin (M i).rank, z (eW ⟨i, a⟩) = w a := fun a => by
      dsimp only [z]; rw [eW.symm_apply_apply]; simp
    have hz_ne : ∀ {j : ι}, j ≠ i → ∀ a : Fin (M j).rank, z (eW ⟨j, a⟩) = 0 := fun hji a => by
      dsimp only [z]; rw [eW.symm_apply_apply]; exact dif_neg hji
    have hCz : C_mat *ᵥ z = 0 := by
      ext b; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← Fintype.sum_equiv eW (fun p : Widx => C_mat b (eW p) * z (eW p)) (fun idx => C_mat b idx * z idx) (fun _ => rfl)]
      rw [Fintype.sum_sigma, Finset.sum_eq_single i]
      · have h0 := congrFun hw b
        rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
        rw [← h0]; refine Finset.sum_congr rfl fun a _ => by simp [hz_eq, C_sl]
      · intro j _ hji; exact Finset.sum_eq_zero fun a _ => by rw [hz_ne hji, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hz_mem : z ∈ LinearMap.range (Matrix.toLin' A_mat) := by
      rw [← hkerC_eq_imA, LinearMap.mem_ker, Matrix.toLin'_apply]; exact hCz
    obtain ⟨x, hx⟩ := hz_mem
    have hMx : ∀ j : ι, j ≠ i → M j *ᵥ x = 0 := fun j hji => by
      have hAj : A_sl j *ᵥ x = 0 := by
        ext a
        have h1 := congrFun hx (eW ⟨j, a⟩)
        rw [hz_ne hji] at h1
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hA_mat_apply] using h1
      rw [hM_fac j, ← Matrix.mulVec_mulVec, hAj, Matrix.mulVec_zero]
    have hx0 : x = 0 := hker_del M hstrict i x hMx
    ext a
    have h1 := congrFun hx (eW ⟨i, a⟩)
    rw [hx0, map_zero, hz_eq] at h1
    exact h1.symm
  have hLsl_surj : ∀ i : ι, Function.Surjective (Matrix.toLin' (L_sl i)) := fun i => by
    -- Show `(L_sl i)ᵀ` is injective!
    have hLT_inj : Function.Injective (Matrix.toLin' (L_sl i)ᵀ) := by
      rw [injective_iff_map_eq_zero]; intro w hw
      let z : Fin (D + k) → K := fun idx =>
        let p := eW.symm idx; if h : p.1 = i then w (h ▸ p.2) else 0
      have hz_eq : ∀ a : Fin (M i).rank, z (eW ⟨i, a⟩) = w a := fun a => by
        dsimp only [z]; rw [eW.symm_apply_apply]; simp
      have hz_ne : ∀ {j : ι}, j ≠ i → ∀ a : Fin (M j).rank, z (eW ⟨j, a⟩) = 0 := fun hji a => by
        dsimp only [z]; rw [eW.symm_apply_apply]; exact dif_neg hji
      have hz_perp : z ∈ dotPerp (LinearMap.range (Matrix.toLin' L_mat)) := by
        rw [mem_dotPerp]; rintro _ ⟨u, rfl⟩
        rw [Matrix.toLin'_apply, dotProduct_mulVec, dotProduct_comm]
        have hLz : L_matᵀ *ᵥ z = 0 := by
          ext b; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
          rw [← Fintype.sum_equiv eW (fun p : Widx => L_matᵀ b (eW p) * z (eW p)) (fun idx => L_matᵀ b idx * z idx) (fun _ => rfl)]
          rw [Fintype.sum_sigma, Finset.sum_eq_single i]
          · have h0 := congrFun hw b
            rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
            rw [← h0]; refine Finset.sum_congr rfl fun a _ => by simp [hz_eq, L_sl]
          · intro j _ hji; exact Finset.sum_eq_zero fun a _ => by rw [hz_ne hji, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        rw [← Matrix.mulVec_transpose, hLz, dotProduct_zero]
      -- `dotPerp (range L_mat) = dotPerp (ker B_mat) = range B_matᵀ`!
      have hdot_eq : dotPerp (LinearMap.ker (Matrix.toLin' B_mat)) = LinearMap.range (Matrix.toLin' B_matᵀ) := by
        apply (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
        · rintro _ ⟨y, rfl⟩
          rw [mem_dotPerp]; intro v hv
          rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
          rw [Matrix.toLin'_apply, dotProduct_comm, dotProduct_mulVec, Matrix.vecMul_transpose, hv, zero_dotProduct]
        · have h1 := finrank_add_finrank_dotPerp (LinearMap.ker (Matrix.toLin' B_mat))
          have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' B_mat)
          rw [LinearMap.range_eq_top.mpr hB_surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h2
          rw [LinearMap.finrank_range_of_inj hBT_inj, Module.finrank_fin_fun]; omega
      rw [himL_eq_kerB, hdot_eq] at hz_perp
      obtain ⟨y, hy⟩ := hz_perp
      have hMT : ∀ j : ι, j ≠ i → (M j)ᵀ *ᵥ y = 0 := fun j hji => by
        have hBj : (B_sl j)ᵀ *ᵥ y = 0 := by
          ext a
          have h1 := congrFun hy (eW ⟨j, a⟩)
          rw [hz_ne hji] at h1
          simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hB_mat_apply] using h1
        rw [hM_fac j, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hBj, Matrix.mulVec_zero]
      have hy0 : y = 0 := hker_del (fun j => (M j)ᵀ) (isStrictlyFull_transpose_of_isStrictlyFull hstrict) i y hMT
      ext a
      have h1 := congrFun hy (eW ⟨i, a⟩)
      rw [hy0, map_zero, hz_eq] at h1
      exact h1.symm
    have hrg : LinearMap.range (Matrix.toLin' (L_sl i)) = ⊤ := by
      have hperp : dotPerp (LinearMap.range (Matrix.toLin' (L_sl i))) = ⊥ := by
        ext w; simp only [mem_dotPerp, Submodule.mem_bot, LinearMap.mem_range, Matrix.toLin'_apply]
        constructor
        · intro hw
          have hLw : (L_sl i)ᵀ *ᵥ w = 0 := by
            ext b
            have h1 := hw (L_sl i *ᵥ Pi.single b 1) ⟨Pi.single b 1, rfl⟩
            rw [dotProduct_mulVec, ← Matrix.mulVec_transpose] at h1
            simpa [dotProduct, Pi.single_apply] using h1
          exact hLT_inj (by simpa [Matrix.toLin'_apply] using hLw)
        · rintro rfl _ _; simp
      rw [← dotPerp_dotPerp (LinearMap.range (Matrix.toLin' (L_sl i))), hperp]
      ext x; simp [mem_dotPerp]
    exact LinearMap.range_eq_top.mp hrg
  have hrk_N : ∀ i : ι, (N i).rank = (M i).rank := fun i => by
    rw [matrix_rank_eq_finrank_toLin]; dsimp only [N]
    rw [Matrix.toLin'_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (hLsl_surj i)),
      LinearMap.finrank_range_of_inj (hCsl_inj i), Module.finrank_fin_fun]
  -- Step 2: Dual strict fullness for `2 ≤ k`!
  have hN_strict : 2 ≤ k → IsStrictlyFull N := fun hk2 => by
    -- Helper: for any proper nonzero `U : Submodule K (Fin k → K)`, `finrank U < finrank (imageSpan N U)`!
    have hprop : ∀ U : Submodule K (Fin k → K), U ≠ ⊥ → U ≠ ⊤ →
        Module.finrank K U < Module.finrank K (imageSpan N U) := by
      intro U hU0 hUtop
      let ι_blk : ∀ i : ι, (Fin (M i).rank → K) →ₗ[K] (Fin (D + k) → K) := fun i =>
        { toFun := fun w idx => let p := eW.symm idx; if h : p.1 = i then w (h ▸ p.2) else 0
          map_add' := fun w1 w2 => by ext idx; dsimp; split_ifs <;> simp
          map_smul' := fun c w => by ext idx; dsimp; split_ifs <;> simp }
      have hι_eq : ∀ (i : ι) (w : Fin (M i).rank → K) (a : Fin (M i).rank),
          ι_blk i w (eW ⟨i, a⟩) = w a := fun i w a => by
        dsimp only [ι_blk, LinearMap.coe_mk, AddHom.coe_mk]; rw [eW.symm_apply_apply]; simp
      have hι_ne : ∀ {i j : ι}, j ≠ i → ∀ (w : Fin (M j).rank → K) (a : Fin (M i).rank),
          ι_blk j w (eW ⟨i, a⟩) = 0 := fun hji w a => by
        dsimp only [ι_blk, LinearMap.coe_mk, AddHom.coe_mk]; rw [eW.symm_apply_apply]; exact dif_neg (Ne.symm hji)
      let S : Submodule K (Fin (D + k) → K) :=
        ⨆ i : ι, Submodule.map (ι_blk i) (Submodule.map (Matrix.toLin' (L_sl i)) U)
      -- (a) `imageSpan N U = map C_mat S`!
      have hCS : Submodule.map (Matrix.toLin' C_mat) S = imageSpan N U := by
        dsimp only [S]; rw [Submodule.map_iSup]; unfold imageSpan
        refine iSup_congr fun i => ?_
        rw [← Submodule.map_comp, ← Submodule.map_comp]
        congr 1; apply LinearMap.ext; intro u; ext b
        simp only [LinearMap.comp_apply, Matrix.toLin'_apply, N, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [← Fintype.sum_equiv eW (fun p : Widx => C_mat b (eW p) * (ι_blk i (L_sl i *ᵥ u)) (eW p))
          (fun idx => C_mat b idx * (ι_blk i (L_sl i *ᵥ u)) idx) (fun _ => rfl)]
        rw [Fintype.sum_sigma, Finset.sum_eq_single i]
        · have hR : ∑ x : Fin k, (∑ a : Fin (M i).rank, C_sl i b a * L_sl i a x) * u x =
              ∑ a : Fin (M i).rank, C_sl i b a * ∑ x : Fin k, L_sl i a x * u x := by
            simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
          rw [hR]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [hι_eq]; simp [C_sl, Matrix.mulVec, dotProduct]
        · intro j _ hji; exact Finset.sum_eq_zero fun a _ => by rw [hι_ne (Ne.symm hji), mul_zero]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      -- (b) `map L_mat U ≤ S`!
      have hLU_le : Submodule.map (Matrix.toLin' L_mat) U ≤ S := by
        rintro _ ⟨u, hu, rfl⟩
        have hdecomp : L_mat *ᵥ u = ∑ i : ι, ι_blk i (L_sl i *ᵥ u) := by
          ext idx; simp only [Finset.sum_apply]
          rw [Finset.sum_eq_single (eW.symm idx).1]
          · have hidx : eW ⟨(eW.symm idx).1, (eW.symm idx).2⟩ = idx := by rw [Sigma.eta, eW.apply_symm_apply]
            simp only [ι_blk, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceDIte, Matrix.mulVec, dotProduct, L_sl,
              Matrix.of_apply, hidx]
          · intro j _ hji; simp [ι_blk, Ne.symm hji]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [Matrix.toLin'_apply, hdecomp]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.mem_iSup_of_mem i ⟨L_sl i *ᵥ u, ⟨u, hu, rfl⟩, rfl⟩
      have hU_le_kerB : Module.finrank K U ≤ Module.finrank K ↥(S ⊓ LinearMap.ker (Matrix.toLin' B_mat)) := by
        have h1 : Submodule.map (Matrix.toLin' L_mat) U ≤ S ⊓ LinearMap.ker (Matrix.toLin' B_mat) :=
          le_inf hLU_le (by rw [← himL_eq_kerB, ← Submodule.map_top]; exact Submodule.map_mono le_top)
        calc Module.finrank K U = Module.finrank K (Submodule.map (Matrix.toLin' L_mat) U) :=
              (finrank_map_eq_of_inj hL_inj U).symm
          _ ≤ Module.finrank K ↥(S ⊓ LinearMap.ker (Matrix.toLin' B_mat)) := Submodule.finrank_mono h1
      -- (c) Rank-nullity identity: `finrank (map C_mat S) + finrank (S ⊓ range A_mat) = finrank S = finrank (map B_mat S) + finrank (S ⊓ ker B_mat)`!
      have hrnC : Module.finrank K (Submodule.map (Matrix.toLin' C_mat) S) +
          Module.finrank K ↥(S ⊓ LinearMap.range (Matrix.toLin' A_mat)) = Module.finrank K S := by
        let φ := (Matrix.toLin' C_mat).domRestrict S
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        have hrg : LinearMap.range φ = Submodule.map (Matrix.toLin' C_mat) S := by ext y; simp [φ, Submodule.mem_map]
        have hker : Module.finrank K (LinearMap.ker φ) = Module.finrank K ↥(S ⊓ LinearMap.range (Matrix.toLin' A_mat)) := by
          rw [← hkerC_eq_imA]
          have heq : LinearMap.ker φ = Submodule.comap S.subtype (S ⊓ LinearMap.ker (Matrix.toLin' C_mat)) := by
            ext ⟨x, hx⟩; simp [φ, hx]
          rw [heq]; exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)
        rw [hrg, hker] at hrn; exact hrn
      have hrnB : Module.finrank K (Submodule.map (Matrix.toLin' B_mat) S) +
          Module.finrank K ↥(S ⊓ LinearMap.ker (Matrix.toLin' B_mat)) = Module.finrank K S := by
        let φ := (Matrix.toLin' B_mat).domRestrict S
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        have hrg : LinearMap.range φ = Submodule.map (Matrix.toLin' B_mat) S := by ext y; simp [φ, Submodule.mem_map]
        have hker : Module.finrank K (LinearMap.ker φ) = Module.finrank K ↥(S ⊓ LinearMap.ker (Matrix.toLin' B_mat)) := by
          have heq : LinearMap.ker φ = Submodule.comap S.subtype (S ⊓ LinearMap.ker (Matrix.toLin' B_mat)) := by
            ext ⟨x, hx⟩; simp [φ, hx]
          rw [heq]; exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)
        rw [hrg, hker] at hrn; exact hrn
      -- (d) Let `V := comap A_mat S`: `finrank V = finrank (S ⊓ range A_mat)` and `imageSpan M V ≤ map B_mat S`!
      let V : Submodule K (Fin D → K) := Submodule.comap (Matrix.toLin' A_mat) S
      have hV_dim : Module.finrank K V = Module.finrank K ↥(S ⊓ LinearMap.range (Matrix.toLin' A_mat)) := by
        have hmap : Submodule.map (Matrix.toLin' A_mat) V = S ⊓ LinearMap.range (Matrix.toLin' A_mat) := by
          ext z; simp only [V, Submodule.mem_map, Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_range]
          exact ⟨fun ⟨x, hx, hxz⟩ => ⟨hxz ▸ hx, x, hxz⟩, fun ⟨hzS, x, hxz⟩ => ⟨x, hxz.symm ▸ hzS, hxz⟩⟩
        rw [← hmap, finrank_map_eq_of_inj hA_inj V]
      -- Graded projection property: if `z ∈ S`, then for every `i`, its `i`-th block lies in `map (L_sl i) U`!
      have hS_proj : ∀ z ∈ S, ∀ i : ι, (fun a : Fin (M i).rank => z (eW ⟨i, a⟩)) ∈ Submodule.map (Matrix.toLin' (L_sl i)) U := by
        intro z hz i
        let π_i : (Fin (D + k) → K) →ₗ[K] (Fin (M i).rank → K) :=
          { toFun := fun v a => v (eW ⟨i, a⟩)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hle : Submodule.map π_i S ≤ Submodule.map (Matrix.toLin' (L_sl i)) U := by
          dsimp only [S]; rw [Submodule.map_iSup, iSup_le_iff]; intro j
          rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          by_cases hji : j = i
          · subst hji
            have heq : π_i (ι_blk j w) = w := by ext a; exact hι_eq j w a
            rwa [heq]
          · have h0 : π_i (ι_blk j w) = 0 := by ext a; exact hι_ne hji w a
            rw [h0]; exact Submodule.zero_mem _
        exact hle ⟨z, hz, rfl⟩
      have hMV_le : imageSpan M V ≤ Submodule.map (Matrix.toLin' B_mat) S := by
        unfold imageSpan; rw [iSup_le_iff]; intro i
        rintro _ ⟨v, hv, rfl⟩
        have hblk : (fun a : Fin (M i).rank => (A_mat *ᵥ v) (eW ⟨i, a⟩)) ∈ Submodule.map (Matrix.toLin' (L_sl i)) U :=
          hS_proj (A_mat *ᵥ v) hv i
        have hAv_eq : (fun a : Fin (M i).rank => (A_mat *ᵥ v) (eW ⟨i, a⟩)) = A_sl i *ᵥ v := by
          ext a; simp [Matrix.mulVec, dotProduct, hA_mat_apply]
        rw [hAv_eq] at hblk
        have hι_mem : ι_blk i (A_sl i *ᵥ v) ∈ S := Submodule.mem_iSup_of_mem i ⟨A_sl i *ᵥ v, hblk, rfl⟩
        refine ⟨ι_blk i (A_sl i *ᵥ v), hι_mem, ?_⟩
        ext p
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
        conv_rhs => rw [hM_fac i, ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        rw [← Fintype.sum_equiv eW (fun q : Widx => B_mat p (eW q) * (ι_blk i (A_sl i *ᵥ v)) (eW q))
          (fun idx => B_mat p idx * (ι_blk i (A_sl i *ᵥ v)) idx) (fun _ => rfl)]
        rw [Fintype.sum_sigma, Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun a _ => by rw [hB_mat_apply, hι_eq]; rfl
        · intro j _ hji; exact Finset.sum_eq_zero fun a _ => by rw [hι_ne (Ne.symm hji), mul_zero]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      -- Three cases on `V`:
      by_cases hV0 : V = ⊥
      · -- Case `V = ⊥`: `finrank (S ⊓ range A_mat) = 0`, so we just need `0 < finrank (map B_mat S)`!
        have hV0_dim : Module.finrank K ↥(S ⊓ LinearMap.range (Matrix.toLin' A_mat)) = 0 := by
          rw [← hV_dim, hV0, finrank_bot]
        have hBS_pos : 0 < Module.finrank K (Submodule.map (Matrix.toLin' B_mat) S) := by
          by_contra h0; push Not at h0
          have hbot : Submodule.map (Matrix.toLin' B_mat) S = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
          obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
          have hLu0 : L_mat *ᵥ u = 0 := by
            ext idx
            let i := (eW.symm idx).1
            let a := (eW.symm idx).2
            have hmem : ι_blk i (L_sl i *ᵥ u) ∈ S := Submodule.mem_iSup_of_mem i ⟨L_sl i *ᵥ u, ⟨u, hu, rfl⟩, rfl⟩
            have hB0 : B_mat *ᵥ (ι_blk i (L_sl i *ᵥ u)) = 0 := by
              have h1 : B_mat *ᵥ (ι_blk i (L_sl i *ᵥ u)) ∈ Submodule.map (Matrix.toLin' B_mat) S := ⟨_, hmem, rfl⟩
              rwa [hbot, Submodule.mem_bot] at h1
            have hBi0 : B_sl i *ᵥ (L_sl i *ᵥ u) = 0 := by
              ext p
              have h1 := congrFun hB0 p
              rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
              rw [← Fintype.sum_equiv eW (fun q : Widx => B_mat p (eW q) * (ι_blk i (L_sl i *ᵥ u)) (eW q))
                (fun j => B_mat p j * (ι_blk i (L_sl i *ᵥ u)) j) (fun _ => rfl), Fintype.sum_sigma, Finset.sum_eq_single i] at h1
              · simpa [hB_mat_apply, hι_eq, Matrix.mulVec, dotProduct] using h1
              · intro j _ hji; exact Finset.sum_eq_zero fun c _ => by rw [hι_ne (Ne.symm hji), mul_zero]
              · intro hm; exact absurd (Finset.mem_univ i) hm
            have hLi0 : L_sl i *ᵥ u = 0 := hB_inj i (by simpa [Matrix.toLin'_apply] using hBi0)
            have h2 := congrFun hLi0 a
            simpa [L_sl, i, a, eW.apply_symm_apply, Matrix.mulVec, dotProduct] using h2
          exact hu0 (hL_inj (by simpa [Matrix.toLin'_apply] using hLu0))
        rw [← hCS]; omega
      · by_cases hVtop : V = ⊤
        · -- Case `V = ⊤`: `range A_mat ≤ S` forces `map (L_sl i) U = ⊤` for all `i`, so `S = ⊤`, `imageSpan N U = ⊤`!
          have hS_top : S = ⊤ := by
            rw [eq_top_iff]; intro z _
            have hz_decomp : z = ∑ i : ι, ι_blk i (fun a => z (eW ⟨i, a⟩)) := by
              ext idx; simp only [Finset.sum_apply]
              rw [Finset.sum_eq_single (eW.symm idx).1]
              · simp [ι_blk, eW.apply_symm_apply]
              · intro j _ hji; simp [ι_blk, Ne.symm hji]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [hz_decomp]
            refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨_, ?_, rfl⟩
            obtain ⟨x, hx⟩ := hA_surj i (fun a => z (eW ⟨i, a⟩))
            have hxV : x ∈ V := hVtop.symm ▸ Submodule.mem_top
            have hblk := hS_proj (A_mat *ᵥ x) hxV i
            have hAv_eq : (fun a : Fin (M i).rank => (A_mat *ᵥ x) (eW ⟨i, a⟩)) = A_sl i *ᵥ x := by
              ext a; simp [Matrix.mulVec, dotProduct, hA_mat_apply]
            rw [hAv_eq] at hblk; rwa [← hx]
          rw [← hCS, hS_top, Submodule.map_top, LinearMap.range_eq_top.mpr hC_surj, finrank_top, Module.finrank_fin_fun]
          exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hUtop) |>.trans_eq (by rw [finrank_top, Module.finrank_fin_fun])
        · -- Case `V ≠ ⊥ ∧ V ≠ ⊤`: strict fullness of `M` on `V`!
          have hgt := hstrict.2 V hV0 hVtop
          have hle := Submodule.finrank_mono hMV_le
          rw [← hCS]; omega
    -- Deduce `IsFull N` from `hprop` + `imageSpan N ⊤ = ⊤`!
    refine ⟨fun U => ?_, hprop⟩
    by_cases h0 : U = ⊥
    · subst h0; simp
    · by_cases ht : U = ⊤
      · subst ht
        have himg_top : imageSpan N ⊤ = ⊤ := by
          rw [eq_top_iff]; intro y _
          obtain ⟨z, hz⟩ := hC_surj y
          have hz_decomp : z = ∑ i : ι, (fun idx => let p := eW.symm idx; if h : p.1 = i then z (eW ⟨i, h ▸ p.2⟩) else 0) := by
            ext idx; simp only [Finset.sum_apply]
            rw [Finset.sum_eq_single (eW.symm idx).1]
            · simp [eW.apply_symm_apply]
            · intro j _ hji; simp [Ne.symm hji]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          have hy_sum : y = ∑ i : ι, C_sl i *ᵥ (fun a => z (eW ⟨i, a⟩)) := by
            rw [← hz, Matrix.toLin'_apply]
            ext b; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
            rw [← Fintype.sum_equiv eW (fun p : Widx => C_mat b (eW p) * z (eW p))
              (fun idx => C_mat b idx * z idx) (fun _ => rfl), Fintype.sum_sigma]
            rfl
          rw [hy_sum]
          refine Submodule.sum_mem _ fun i _ => ?_
          obtain ⟨u, hu⟩ := hLsl_surj i (fun a => z (eW ⟨i, a⟩))
          unfold imageSpan
          refine Submodule.mem_iSup_of_mem i ⟨u, Submodule.mem_top, ?_⟩
          dsimp only [N]; rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]; rw [Matrix.toLin'_apply] at hu; rw [hu]
        rw [himg_top]
      · exact (hprop U h0 ht).le
  -- Step 3: Local transfer of any nuclear-normalized `P : AdelicPair K D` to `P_dual : AdelicPair K k`!
  refine ⟨N, hrk_N, hN_strict, fun P hfin hnuc => ?_⟩
  -- Helper: unique block-change matrix `R ∈ GL_r(L)` for two full-rank factorizations `B1 * A1 = B2 * A2`!
  have hblk_change : ∀ {L : Type} [Field L] {r : ℕ}
      (B1 B2 : Matrix (Fin D) (Fin r) L) (A1 A2 : Matrix (Fin r) (Fin D) L),
      Function.Injective (Matrix.toLin' B1) → Function.Surjective (Matrix.toLin' A1) →
      B1 * A1 = B2 * A2 →
      ∃ R : Matrix (Fin r) (Fin r) L, IsUnit R.det ∧ A2 = R * A1 ∧ B2 = B1 * R⁻¹ := by
    intro L _ r B1 B2 A1 A2 hB1_inj hA1_surj heq
    -- Left inverse `B1_L : r × D` (`B1_L * B1 = 1`) and right inverse `A1_R : D × r` (`A1 * A1_R = 1`)!
    obtain ⟨B1_L_lin, hB1_L⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' B1) (LinearMap.ker_eq_bot.mpr hB1_inj)
    obtain ⟨A1_R_lin, hA1_R⟩ := LinearMap.exists_rightInverse_of_surjective (Matrix.toLin' A1) (LinearMap.range_eq_top.mpr hA1_surj)
    let B1_L : Matrix (Fin r) (Fin D) L := LinearMap.toMatrix' B1_L_lin
    let A1_R : Matrix (Fin D) (Fin r) L := LinearMap.toMatrix' A1_R_lin
    have hBL : B1_L * B1 = 1 := by
      have h1 : Matrix.toLin' (B1_L * B1) = LinearMap.id := by
        rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hB1_L]
      exact Matrix.toLin'.injective (by simpa [Matrix.toLin'_one] using h1)
    have hAR : A1 * A1_R = 1 := by
      have h1 : Matrix.toLin' (A1 * A1_R) = LinearMap.id := by
        rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hA1_R]
      exact Matrix.toLin'.injective (by simpa [Matrix.toLin'_one] using h1)
    let R : Matrix (Fin r) (Fin r) L := A2 * A1_R
    let Q : Matrix (Fin r) (Fin r) L := B1_L * B2
    have hQR : Q * R = 1 := by
      dsimp only [Q, R]
      calc B1_L * B2 * (A2 * A1_R) = B1_L * (B2 * A2) * A1_R := by simp only [Matrix.mul_assoc]
        _ = B1_L * (B1 * A1) * A1_R := by rw [heq]
        _ = (B1_L * B1) * (A1 * A1_R) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hBL, hAR, Matrix.mul_one]
    have hRu : IsUnit R.det := by
      have h := congrArg Matrix.det hQR; rw [Matrix.det_mul, Matrix.det_one] at h
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h)
    have hQ_eq : Q = R⁻¹ := by
      calc Q = Q * (R * R⁻¹) := by rw [Matrix.mul_nonsing_inv R hRu, Matrix.mul_one]
        _ = R⁻¹ := by rw [← Matrix.mul_assoc, hQR, Matrix.one_mul]
    have hRQ : R * Q = 1 := by rw [hQ_eq, Matrix.mul_nonsing_inv R hRu]
    refine ⟨R, hRu, ?_, ?_⟩
    · calc A2 = (R * Q) * A2 := by rw [hRQ, Matrix.one_mul]
        _ = R * (B1_L * (B2 * A2)) := by dsimp only [Q]; simp only [Matrix.mul_assoc]
        _ = R * ((B1_L * B1) * A1) := by rw [← heq]; simp only [Matrix.mul_assoc]
        _ = R * A1 := by rw [hBL, Matrix.one_mul]
    · calc B2 = B2 * (R * Q) := by rw [hRQ, Matrix.mul_one]
        _ = ((B2 * A2) * A1_R) * Q := by dsimp only [R]; simp only [Matrix.mul_assoc]
        _ = (B1 * (A1 * A1_R)) * Q := by rw [← heq]; simp only [Matrix.mul_assoc]
        _ = B1 * R⁻¹ := by rw [hAR, Matrix.mul_one, hQ_eq]
  -- Helper: assemble block-diagonal `R_blk` from `R_sl : ∀ i, Matrix (Fin (M i).rank) (Fin (M i).rank) L`!
  let mkRblk : ∀ {L : Type} [Field L],
      (∀ i : ι, Matrix (Fin (M i).rank) (Fin (M i).rank) L) → Matrix (Fin (D + k)) (Fin (D + k)) L :=
    fun R_sl => Matrix.of fun w1 w2 =>
      let p1 := eW.symm w1; let p2 := eW.symm w2
      if h : p1.1 = p2.1 then R_sl p1.1 p1.2 (h ▸ p2.2) else 0
  have hmkRblk_eq : ∀ {L : Type} [Field L] (R_sl : ∀ i : ι, Matrix (Fin (M i).rank) (Fin (M i).rank) L)
      (i : ι) (a b : Fin (M i).rank), mkRblk R_sl (eW ⟨i, a⟩) (eW ⟨i, b⟩) = R_sl i a b := by
    intro L _ R_sl i a b
    dsimp only [mkRblk, Matrix.of_apply]; rw [eW.symm_apply_apply, eW.symm_apply_apply]; simp
  have hmkRblk_ne : ∀ {L : Type} [Field L] (R_sl : ∀ i : ι, Matrix (Fin (M i).rank) (Fin (M i).rank) L)
      {i j : ι} (hij : i ≠ j) (a : Fin (M i).rank) (b : Fin (M j).rank),
      mkRblk R_sl (eW ⟨i, a⟩) (eW ⟨j, b⟩) = 0 := by
    intro L _ R_sl i j hij a b
    dsimp only [mkRblk, Matrix.of_apply]; rw [eW.symm_apply_apply, eW.symm_apply_apply]; exact dif_neg hij
  have hmkRblk_mul : ∀ {L : Type} [Field L]
      (R1 R2 : ∀ i : ι, Matrix (Fin (M i).rank) (Fin (M i).rank) L),
      mkRblk R1 * mkRblk R2 = mkRblk (fun i => R1 i * R2 i) := by
    intro L _ R1 R2; ext w1 w2
    obtain ⟨⟨i1, a1⟩, rfl⟩ := eW.surjective w1
    obtain ⟨⟨i2, a2⟩, rfl⟩ := eW.surjective w2
    rw [Matrix.mul_apply, ← Fintype.sum_equiv eW (fun p : Widx => mkRblk R1 (eW ⟨i1, a1⟩) (eW p) * mkRblk R2 (eW p) (eW ⟨i2, a2⟩)) _ (fun _ => rfl), Fintype.sum_sigma]
    by_cases h12 : i1 = i2
    · subst h12
      rw [hmkRblk_eq (fun i => R1 i * R2 i) i1 a1 a2, Finset.sum_eq_single i1]
      · rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun c _ => by rw [hmkRblk_eq R1 i1 a1 c, hmkRblk_eq R2 i1 c a2]
      · intro j _ hj; exact Finset.sum_eq_zero fun c _ => by rw [hmkRblk_ne R1 (Ne.symm hj) a1 c, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ i1) hm
    · rw [hmkRblk_ne (fun i => R1 i * R2 i) h12 a1 a2]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases h1 : i1 = j
      · subst h1; rw [hmkRblk_ne R2 h12 c a2, mul_zero]
      · rw [hmkRblk_ne R1 h1 a1 c, zero_mul]
  have hmkRblk_one : ∀ {L : Type} [Field L],
      mkRblk (L := L) (fun _ => 1) = 1 := by
    intro L _; ext w1 w2
    obtain ⟨⟨i1, a1⟩, rfl⟩ := eW.surjective w1
    obtain ⟨⟨i2, a2⟩, rfl⟩ := eW.surjective w2
    by_cases h12 : i1 = i2
    · subst h12
      rw [hmkRblk_eq (fun _ => 1) i1 a1 a2, Matrix.one_apply, Matrix.one_apply]
      by_cases ha : a1 = a2
      · subst ha; simp
      · have hne : eW ⟨i1, a1⟩ ≠ eW ⟨i1, a2⟩ := fun h => ha (eq_of_heq (Sigma.mk.inj (eW.injective h)).2)
        simp [ha, hne]
    · rw [hmkRblk_ne (fun _ => 1) h12 a1 a2, Matrix.one_apply_ne]
      intro h; exact h12 (congrArg Sigma.fst (eW.injective h))
  have hmkRblk_unit : ∀ {L : Type} [Field L]
      (R_sl : ∀ i : ι, Matrix (Fin (M i).rank) (Fin (M i).rank) L),
      (∀ i, IsUnit (R_sl i).det) →
      IsUnit (mkRblk R_sl).det ∧ (mkRblk R_sl)⁻¹ = mkRblk (fun i => (R_sl i)⁻¹) := by
    intro L _ R_sl hRu
    have hmul : mkRblk R_sl * mkRblk (fun i => (R_sl i)⁻¹) = 1 := by
      rw [hmkRblk_mul R_sl (fun i => (R_sl i)⁻¹)]
      have h1 : (fun i => R_sl i * (R_sl i)⁻¹) = fun _ => 1 := funext fun i => Matrix.mul_nonsing_inv (R_sl i) (hRu i)
      rw [h1, hmkRblk_one]
    have hu : IsUnit (mkRblk R_sl).det := by
      have h := congrArg Matrix.det hmul; rw [Matrix.det_mul, Matrix.det_one] at h
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h)
    refine ⟨hu, ?_⟩
    calc (mkRblk R_sl)⁻¹ = (mkRblk R_sl)⁻¹ * (mkRblk R_sl * mkRblk (fun i => (R_sl i)⁻¹)) := by rw [hmul, Matrix.mul_one]
      _ = mkRblk (fun i => (R_sl i)⁻¹) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  -- Helper: injectivity/surjectivity of mapped `B_sl i` and `A_sl i` under any field hom `f : K →+* L`!
  have hB_inj_map : ∀ {L : Type} [Field L] (f : K →+* L) (i : ι), Function.Injective (Matrix.toLin' ((B_sl i).map f)) :=
    fun f i => injective_toLin_map f (hB_inj i)
  have hA_surj_map : ∀ {L : Type} [Field L] (f : K →+* L) (i : ι), Function.Surjective (Matrix.toLin' ((A_sl i).map f)) := by
    intro L _ f i
    obtain ⟨A1_R_lin, hA1_R⟩ := LinearMap.exists_rightInverse_of_surjective (Matrix.toLin' (A_sl i)) (LinearMap.range_eq_top.mpr (hA_surj i))
    let A1_R : Matrix (Fin D) (Fin (M i).rank) K := LinearMap.toMatrix' A1_R_lin
    have hAR : A_sl i * A1_R = 1 := by
      have h1 : Matrix.toLin' (A_sl i * A1_R) = LinearMap.id := by
        rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hA1_R]
      exact Matrix.toLin'.injective (by simpa [Matrix.toLin'_one] using h1)
    have hAR_L : (A_sl i).map f * A1_R.map f = 1 := by
      rw [← Matrix.map_mul, hAR, Matrix.map_one f (map_zero f) (map_one f)]
    intro y; refine ⟨A1_R.map f *ᵥ y, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hAR_L, Matrix.one_mulVec]
  -- Helper: rank preservation under `f : K →+* L` and invertible left/right multiplication!
  have hrank_map_mul : ∀ {L : Type} [Field L] (f : K →+* L) {H G : Matrix (Fin D) (Fin D) L}
      (hH : IsUnit H.det) (hG : IsUnit G.det) (i : ι),
      (H * (M i).map f * G).rank = (M i).rank := by
    intro L _ f H G hH hG i
    have hfac_L : H * (M i).map f * G = (H * (B_sl i).map f) * ((A_sl i).map f * G) := by
      conv_lhs => rw [hM_fac i]
      rw [Matrix.map_mul]; simp only [Matrix.mul_assoc]
    have hB'_inj : Function.Injective (Matrix.toLin' (H * (B_sl i).map f)) := by
      rw [Matrix.toLin'_mul]; exact (mulVec_injective_of_isUnit_det hH).comp (hB_inj_map f i)
    have hA'_surj : Function.Surjective (Matrix.toLin' ((A_sl i).map f * G)) := by
      rw [Matrix.toLin'_mul]; exact (hA_surj_map f i).comp (mulVec_surjective_of_isUnit_det hG)
    rw [matrix_rank_eq_finrank_toLin, hfac_L, Matrix.toLin'_mul,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hA'_surj),
      LinearMap.finrank_range_of_inj hB'_inj, Module.finrank_fin_fun]
  -- Helper: `C_mat_L * R_blk⁻¹` transposed and `R_blk * L_mat_L` are injective!
  have hCL_inj : ∀ {L : Type} [Field L] (f : K →+* L) {R_blk : Matrix (Fin (D + k)) (Fin (D + k)) L}
      (hR : IsUnit R_blk.det),
      Function.Injective (Matrix.toLin' (C_mat.map f * R_blk⁻¹)ᵀ) ∧
      Function.Injective (Matrix.toLin' (R_blk * L_mat.map f)) := by
    intro L _ f R_blk hR
    have hSA_L : IsUnit (S_A.map f).det := by rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff f f.injective).mpr hSA_u.ne_zero)
    have hSB_L : IsUnit (S_B.map f).det := by rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff f f.injective).mpr hSB_u.ne_zero)
    have hC_inj_L : Function.Injective (Matrix.toLin' (C_mat.map f)ᵀ) := by
      have hCT_inj : Function.Injective (Matrix.toLin' C_matᵀ) := by
        rw [injective_iff_map_eq_zero]; intro y hy; ext b
        obtain ⟨z, hz⟩ := hC_surj (Pi.single b 1)
        have hdot : y ⬝ᵥ (C_mat *ᵥ z) = (C_matᵀ *ᵥ y) ⬝ᵥ z := by
          rw [dotProduct_mulVec, Matrix.mulVec_transpose]
        rw [Matrix.toLin'_apply] at hz hy; rw [hz, hy, zero_dotProduct] at hdot
        simpa [dotProduct, Pi.single_apply] using hdot
      have hmap : (C_mat.map f)ᵀ = C_matᵀ.map f := rfl
      rw [hmap]; exact injective_toLin_map f hCT_inj
    have hL_inj_L : Function.Injective (Matrix.toLin' (L_mat.map f)) := injective_toLin_map f hL_inj
    have hRinvT : IsUnit (R_blk⁻¹)ᵀ.det := by
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hR.ne_zero)
    refine ⟨?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.toLin'_mul]
      exact (mulVec_injective_of_isUnit_det hRinvT).comp hC_inj_L
    · rw [Matrix.toLin'_mul]
      exact (mulVec_injective_of_isUnit_det hR).comp hL_inj_L
  -- Constant `c_rat := S_A.det * S_B.det ∈ Kˣ`!
  let c_rat : K := S_A.det * S_B.det
  have hc_ne : c_rat ≠ 0 := mul_ne_zero hSA_u.ne_zero hSB_u.ne_zero
  -- **Step 3A: Archimedean local dual frames `(H'_v, G'_v)` at every `v : InfinitePlace K`!**
  have harch_dual : ∀ v : InfinitePlace K,
      ∃ (H' G' : Matrix (Fin k) (Fin k) ℂ),
        IsUnit H'.det ∧ IsUnit G'.det ∧
        (∑ i : ι, nucNorm (H' * (N i).map v.embedding * G')) ≤ (k : ℝ) ∧
        v c_rat * ‖(P.archH v).det * (P.archG v).det‖ ≤ ‖H'.det * G'.det‖ := by
    intro v
    have hH := P.archH_unit v; have hG := P.archG_unit v
    -- Compact SVD factorization of each `P.archOp v (M i)` reindexed to `Fin (M i).rank`!
    have hsvdf : ∀ i : ι, ∃ (B' : Matrix (Fin D) (Fin (M i).rank) ℂ) (A' : Matrix (Fin (M i).rank) (Fin D) ℂ),
        P.archOp v (M i) = B' * A' ∧ (B' * B'ᴴ).trace.re = nucNorm (P.archOp v (M i)) ∧
        (A'ᴴ * A').trace.re = nucNorm (P.archOp v (M i)) := fun i => by
      obtain ⟨B0, A0, hfac0, htrB, htrA⟩ := exists_compact_svd_fac (P.archOp v (M i))
      have hrk : (P.archOp v (M i)).rank = (M i).rank := hrank_map_mul v.embedding hH hG i
      let e := finCongr hrk
      refine ⟨B0.submatrix id e.symm, A0.submatrix e.symm id, ?_, ?_, ?_⟩
      · conv_lhs => rw [hfac0]
        ext p q; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
        exact Fintype.sum_equiv e _ _ fun _ => by simp
      · rw [← htrB]; congr 2; ext p q; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
        exact (Fintype.sum_equiv e _ _ fun _ => by simp).symm
      · rw [← htrA]; congr 2; ext p q; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
        exact (Fintype.sum_equiv e _ _ fun _ => by simp).symm
    choose B'_sl A'_sl hM'_fac htrB' htrA' using hsvdf
    -- Extract block change `R_sl i ∈ GL_{r_i}(ℂ)` so `A'_sl i = R_sl i * A_sl_v i * G_v` and `B'_sl i = H_v * B_sl_v i * (R_sl i)⁻¹`!
    have hR_ex : ∀ i : ι, ∃ Ri : Matrix (Fin (M i).rank) (Fin (M i).rank) ℂ,
        IsUnit Ri.det ∧ A'_sl i = Ri * ((A_sl i).map v.embedding * P.archG v) ∧
        B'_sl i = (P.archH v * (B_sl i).map v.embedding) * Ri⁻¹ := fun i => by
      refine hblk_change (P.archH v * (B_sl i).map v.embedding) (B'_sl i)
        ((A_sl i).map v.embedding * P.archG v) (A'_sl i)
        (by rw [Matrix.toLin'_mul]; exact (mulVec_injective_of_isUnit_det hH).comp (hB_inj_map v.embedding i))
        (by rw [Matrix.toLin'_mul]; exact (hA_surj_map v.embedding i).comp (mulVec_surjective_of_isUnit_det hG)) ?_
      rw [← hM'_fac i]; unfold AdelicPair.archOp
      conv_rhs => rw [hM_fac i]
      rw [Matrix.map_mul]; simp only [Matrix.mul_assoc]
    choose R_sl hRu hA'_R hB'_R using hR_ex
    let R_blk : Matrix (Fin (D + k)) (Fin (D + k)) ℂ := mkRblk R_sl
    obtain ⟨hRblk_u, hRblk_inv⟩ := hmkRblk_unit R_sl hRu
    obtain ⟨hC_inj_v, hL_inj_v⟩ := hCL_inj v.embedding hRblk_u
    -- Choose `H'_v, G'_v ∈ GL_k(ℂ)` so `(C_mat_v * R_blk⁻¹)ᵀ * H'_vᵀ` and `R_blk * L_mat_v * G'_v` are column isometries!
    obtain ⟨H'T, hH'T_u, hC'orth, hC'frob, hC'gram⟩ := exists_arch_col_isometry (C_mat.map v.embedding * R_blk⁻¹)ᵀ hC_inj_v
    obtain ⟨G', hG'_u, hL'orth, hL'frob, hL'gram⟩ := exists_arch_col_isometry (R_blk * L_mat.map v.embedding) hL_inj_v
    let H' : Matrix (Fin k) (Fin k) ℂ := H'Tᵀ
    have hH'_u : IsUnit H'.det := by dsimp only [H']; rwa [Matrix.det_transpose]
    -- Bound `∑ i, nucNorm (H' * N_i_v * G') ≤ k` via `nucNorm_mul_le_frob` + Cauchy–Schwarz!
    let C'_mat : Matrix (Fin k) (Fin (D + k)) ℂ := H' * C_mat.map v.embedding * R_blk⁻¹
    let L'_mat : Matrix (Fin (D + k)) (Fin k) ℂ := R_blk * L_mat.map v.embedding * G'
    have hN'_eq : ∀ i : ι, H' * (N i).map v.embedding * G' =
        (Matrix.of fun b (a : Fin (M i).rank) => C'_mat b (eW ⟨i, a⟩)) *
        (Matrix.of fun (a : Fin (M i).rank) b => L'_mat (eW ⟨i, a⟩) b) := fun i => by
      have hCL_blk : C'_mat * L'_mat = H' * (C_mat.map v.embedding * L_mat.map v.embedding) * G' := by
        dsimp only [C'_mat, L'_mat]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc R_blk⁻¹ R_blk, Matrix.nonsing_inv_mul R_blk hRblk_u, Matrix.one_mul]
      -- Compute directly blockwise via `R_sl i` and `(R_sl i)⁻¹`!
      have hC'i : (Matrix.of fun b (a : Fin (M i).rank) => C'_mat b (eW ⟨i, a⟩)) =
          H' * (C_sl i).map v.embedding * (R_sl i)⁻¹ := by
        ext b a; dsimp only [C'_mat]; simp only [Matrix.of_apply]; rw [Matrix.mul_apply, Matrix.mul_apply]
        rw [hRblk_inv, ← Fintype.sum_equiv eW (fun p : Widx => (H' * C_mat.map v.embedding) b (eW p) * mkRblk (fun j => (R_sl j)⁻¹) (eW p) (eW ⟨i, a⟩)) _ (fun _ => rfl)]
        rw [Fintype.sum_sigma, Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun c _ => by
            rw [hmkRblk_eq (fun j => (R_sl j)⁻¹) i c a]
            congr 1
        · intro j _ hji; exact Finset.sum_eq_zero fun c _ => by rw [hmkRblk_ne (fun j => (R_sl j)⁻¹) hji c a, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      have hL'i : (Matrix.of fun (a : Fin (M i).rank) b => L'_mat (eW ⟨i, a⟩) b) =
          R_sl i * (L_sl i).map v.embedding * G' := by
        ext a b; dsimp only [L'_mat]; simp only [Matrix.of_apply]
        rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_assoc, Matrix.mul_apply]
        rw [← Fintype.sum_equiv eW (fun p : Widx => R_blk (eW ⟨i, a⟩) (eW p) * (L_mat.map v.embedding * G') (eW p) b) _ (fun _ => rfl)]
        rw [Fintype.sum_sigma, Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun c _ => by
            dsimp only [R_blk]; rw [hmkRblk_eq R_sl i a c]
            congr 1
        · intro j _ hji; exact Finset.sum_eq_zero fun c _ => by dsimp only [R_blk]; rw [hmkRblk_ne _ (Ne.symm hji), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      rw [hC'i, hL'i]
      calc H' * (N i).map v.embedding * G'
          = H' * ((C_sl i).map v.embedding * (L_sl i).map v.embedding) * G' := by dsimp only [N]; rw [Matrix.map_mul]
        _ = (H' * (C_sl i).map v.embedding * (R_sl i)⁻¹) * (R_sl i * (L_sl i).map v.embedding * G') := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (R_sl i)⁻¹ (R_sl i), Matrix.nonsing_inv_mul _ (hRu i), Matrix.one_mul]
    have hnuc_dual : ∑ i : ι, nucNorm (H' * (N i).map v.embedding * G') ≤ (k : ℝ) := by
      let C'b := fun i : ι => Matrix.of fun b (a : Fin (M i).rank) => C'_mat b (eW ⟨i, a⟩)
      let L'b := fun i : ι => Matrix.of fun (a : Fin (M i).rank) b => L'_mat (eW ⟨i, a⟩) b
      have hstep : ∑ i : ι, nucNorm (H' * (N i).map v.embedding * G') ≤
          ∑ i : ι, Real.sqrt (frobNormSq (C'b i)) * Real.sqrt (frobNormSq (L'b i)) :=
        Finset.sum_le_sum fun i _ => by rw [hN'_eq i]; exact nucNorm_mul_le_frob (C'b i) (L'b i)
      refine hstep.trans ((Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _).trans ?_)
      have hsumC : ∑ i : ι, (Real.sqrt (frobNormSq (C'b i))) ^ 2 = (k : ℝ) := by
        simp_rw [Real.sq_sqrt (frobNormSq_nonneg _)]
        have htot : ∑ i : ι, frobNormSq (C'b i) = frobNormSq C'_mat := by
          unfold frobNormSq; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [C'b, Matrix.of_apply]
          rw [← Fintype.sum_sigma (fun p : Widx => ‖C'_mat b (eW p)‖ ^ 2)]
          exact Fintype.sum_equiv eW _ _ fun _ => rfl
        rw [htot]
        have hCT : C'_matᵀ = (C_mat.map v.embedding * R_blk⁻¹)ᵀ * H'T := by
          dsimp only [C'_mat, H']; rw [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]
        rw [← frobNormSq_transpose, hCT, hC'frob]
      have hsumL : ∑ i : ι, (Real.sqrt (frobNormSq (L'b i))) ^ 2 = (k : ℝ) := by
        simp_rw [Real.sq_sqrt (frobNormSq_nonneg _)]
        have htot : ∑ i : ι, frobNormSq (L'b i) = frobNormSq L'_mat := by
          unfold frobNormSq
          simp only [L'b, Matrix.of_apply]
          rw [← Fintype.sum_sigma (fun p : Widx => ∑ j : Fin k, ‖L'_mat (eW p) j‖ ^ 2)]
          exact Fintype.sum_equiv eW _ _ fun _ => rfl
        rw [htot]; exact hL'frob
      rw [hsumC, hsumL, Real.mul_self_sqrt (Nat.cast_nonneg k)]
    -- Apply `jacobi_gramDet_ratio` to `T1 := R_blk * S_A_v * diag(G_v, H'⁻¹)` and `T2 := (R_blk⁻¹)ᵀ * S_B_v * diag(H_vᵀ, (G'ᵀ)⁻¹)`!
    let blkDiag : ∀ (X : Matrix (Fin D) (Fin D) ℂ) (Y : Matrix (Fin k) (Fin k) ℂ),
        Matrix (Fin (D + k)) (Fin (D + k)) ℂ := fun X Y =>
      (Matrix.fromBlocks X 0 0 Y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    have hblkDiag_det : ∀ X Y, (blkDiag X Y).det = X.det * Y.det := fun X Y => by
      change (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks X 0 0 Y)).det = X.det * Y.det
      rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
    have hblkDiag_inv : ∀ {X : Matrix (Fin D) (Fin D) ℂ} {Y : Matrix (Fin k) (Fin k) ℂ},
        IsUnit X.det → IsUnit Y.det → (blkDiag X Y)⁻¹ = blkDiag X⁻¹ Y⁻¹ := by
      intro X Y hX hY
      have hmul : blkDiag X Y * blkDiag X⁻¹ Y⁻¹ = 1 := by
        ext p q; simp only [Matrix.mul_apply, blkDiag, Matrix.submatrix_apply, Matrix.one_apply]
        rw [← Fintype.sum_equiv finSumFinEquiv (fun x => Matrix.fromBlocks X 0 0 Y (finSumFinEquiv.symm p) x * Matrix.fromBlocks X⁻¹ 0 0 Y⁻¹ x (finSumFinEquiv.symm q)) _ (fun _ => by simp)]
        have heq := congrFun (congrFun (show Matrix.fromBlocks X 0 0 Y * Matrix.fromBlocks X⁻¹ 0 0 Y⁻¹ = 1 by
          rw [Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv X hX, Matrix.mul_nonsing_inv Y hY]
          simp [Matrix.fromBlocks_one]) (finSumFinEquiv.symm p)) (finSumFinEquiv.symm q)
        rw [Matrix.mul_apply] at heq
        exact heq.trans (by simp [Matrix.one_apply, finSumFinEquiv.symm.injective.eq_iff])
      have hu : IsUnit (blkDiag X Y).det := by rw [hblkDiag_det]; exact hX.mul hY
      calc (blkDiag X Y)⁻¹ = (blkDiag X Y)⁻¹ * (blkDiag X Y * blkDiag X⁻¹ Y⁻¹) := by rw [hmul, Matrix.mul_one]
        _ = blkDiag X⁻¹ Y⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    have hSA_v : IsUnit (S_A.map v.embedding).det := by
      rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hSA_u.ne_zero)
    have hSB_v : IsUnit (S_B.map v.embedding).det := by
      rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hSB_u.ne_zero)
    have hH'inv_u : IsUnit H'⁻¹.det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hH'_u.ne_zero)
    have hG'Tinv_u : IsUnit (G'ᵀ)⁻¹.det := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hG'_u.ne_zero)
    have hHT_u : IsUnit (P.archH v)ᵀ.det := by rwa [Matrix.det_transpose]
    have hRinvT_u : IsUnit (R_blk⁻¹)ᵀ.det := by
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact isUnit_iff_ne_zero.mpr (inv_ne_zero hRblk_u.ne_zero)
    let T1 : Matrix (Fin (D + k)) (Fin (D + k)) ℂ := R_blk * S_A.map v.embedding * blkDiag (P.archG v) H'⁻¹
    let T2 : Matrix (Fin (D + k)) (Fin (D + k)) ℂ := (R_blk⁻¹)ᵀ * S_B.map v.embedding * blkDiag (P.archH v)ᵀ (G'ᵀ)⁻¹
    have hT1_u : IsUnit T1.det := by
      dsimp only [T1]; rw [Matrix.det_mul, Matrix.det_mul, hblkDiag_det]; exact (hRblk_u.mul hSA_v).mul (hG.mul hH'inv_u)
    have hT2_u : IsUnit T2.det := by
      dsimp only [T2]; rw [Matrix.det_mul, Matrix.det_mul, hblkDiag_det]; exact (hRinvT_u.mul hSB_v).mul (hHT_u.mul hG'Tinv_u)
    -- Identify the left `D` columns and bottom `k` inverse rows of `T1` and `T2`!
    have hT1_left : T1.submatrix id (Fin.castAddEmb k) = R_blk * A_mat.map v.embedding * P.archG v := by
      ext w q; rw [Matrix.submatrix_apply, id_eq, Fin.castAddEmb_apply]; dsimp only [T1]; rw [Matrix.mul_apply, Matrix.mul_apply]
      rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
      have h0 : ∑ b : Fin k, (R_blk * S_A.map v.embedding) w (finSumFinEquiv (Sum.inr b)) *
          blkDiag (P.archG v) H'⁻¹ (finSumFinEquiv (Sum.inr b)) (Fin.castAdd k q) = 0 :=
        Finset.sum_eq_zero fun b _ => by
          have hsym : finSumFinEquiv.symm (Fin.castAdd k q) = Sum.inl q := by
            apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
          simp [blkDiag, hsym]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsym : finSumFinEquiv.symm (Fin.castAdd k q) = Sum.inl q := by
        apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
      simp only [blkDiag, Matrix.submatrix_apply, Equiv.symm_apply_apply, hsym, Matrix.fromBlocks_apply₁₁]
      congr 1; simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      have hSAa := congrFun (congrFun hSA_left r) a
      simp only [Matrix.submatrix_apply, id_eq, Fin.castAddEmb_apply] at hSAa
      simp only [finSumFinEquiv_apply_left, Matrix.map_apply, hSAa]
    have hT1_inv_bot : T1⁻¹.submatrix (Fin.natAddEmb D) id = C'_mat := by
      have hT1_inv : T1⁻¹ = blkDiag (P.archG v)⁻¹ H' * (S_A.map v.embedding)⁻¹ * R_blk⁻¹ := by
        dsimp only [T1]; rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hblkDiag_inv hG hH'inv_u, Matrix.nonsing_inv_nonsing_inv H' hH'_u]
        simp only [Matrix.mul_assoc]
      have hSAinv : (S_A.map v.embedding)⁻¹ = S_A⁻¹.map v.embedding := by
        have h1 : S_A.map v.embedding * S_A⁻¹.map v.embedding = 1 := by
          rw [← Matrix.map_mul, Matrix.mul_nonsing_inv S_A hSA_u, Matrix.map_one v.embedding (map_zero _) (map_one _)]
        calc (S_A.map v.embedding)⁻¹ = (S_A.map v.embedding)⁻¹ * (S_A.map v.embedding * S_A⁻¹.map v.embedding) := by rw [h1, Matrix.mul_one]
          _ = S_A⁻¹.map v.embedding := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSA_v, Matrix.one_mul]
      ext b w; rw [hT1_inv, hSAinv]
      simp only [Matrix.submatrix_apply, Fin.natAddEmb_apply, id_eq, C'_mat, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_; congr 1
      rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
      have hsym : finSumFinEquiv.symm (Fin.natAdd D b) = Sum.inr b := by
        apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
      have h0 : ∑ a : Fin D, blkDiag (P.archG v)⁻¹ H' (Fin.natAdd D b) (finSumFinEquiv (Sum.inl a)) *
          (S_A⁻¹.map v.embedding) (finSumFinEquiv (Sum.inl a)) r = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [blkDiag, hsym]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun c _ => by
        simp [blkDiag, hsym, C_mat, finSumFinEquiv_apply_right]
    have hT2_left : T2.submatrix id (Fin.castAddEmb k) = (R_blk⁻¹)ᵀ * (B_mat.map v.embedding)ᵀ * (P.archH v)ᵀ := by
      ext w p; rw [Matrix.submatrix_apply, id_eq, Fin.castAddEmb_apply]; dsimp only [T2]; rw [Matrix.mul_apply, Matrix.mul_apply]
      rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
      have hsym : finSumFinEquiv.symm (Fin.castAdd k p) = Sum.inl p := by
        apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
      have h0 : ∑ b : Fin k, ((R_blk⁻¹)ᵀ * S_B.map v.embedding) w (finSumFinEquiv (Sum.inr b)) *
          blkDiag (P.archH v)ᵀ (G'ᵀ)⁻¹ (finSumFinEquiv (Sum.inr b)) (Fin.castAdd k p) = 0 :=
        Finset.sum_eq_zero fun b _ => by simp [blkDiag, hsym]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [blkDiag, Matrix.submatrix_apply, Equiv.symm_apply_apply, hsym, Matrix.fromBlocks_apply₁₁]
      congr 1; simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      have hSBa := congrFun (congrFun hSB_left r) a
      simp only [Matrix.submatrix_apply, id_eq, Fin.castAddEmb_apply] at hSBa
      simp only [finSumFinEquiv_apply_left, Matrix.map_apply, hSBa, Matrix.transpose_apply]
    have hT2_inv_bot : (T2⁻¹.submatrix (Fin.natAddEmb D) id)ᵀ = L'_mat := by
      have hT2_inv : T2⁻¹ = blkDiag ((P.archH v)ᵀ)⁻¹ G'ᵀ * (S_B.map v.embedding)⁻¹ * R_blkᵀ := by
        dsimp only [T2]; rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hblkDiag_inv hHT_u hG'Tinv_u,
          Matrix.nonsing_inv_nonsing_inv G'ᵀ (by rwa [Matrix.det_transpose]),
          Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv R_blkᵀ (by rwa [Matrix.det_transpose])]
        simp only [Matrix.mul_assoc]
      have hSBinv : (S_B.map v.embedding)⁻¹ = S_B⁻¹.map v.embedding := by
        have h1 : S_B.map v.embedding * S_B⁻¹.map v.embedding = 1 := by
          rw [← Matrix.map_mul, Matrix.mul_nonsing_inv S_B hSB_u, Matrix.map_one v.embedding (map_zero _) (map_one _)]
        calc (S_B.map v.embedding)⁻¹ = (S_B.map v.embedding)⁻¹ * (S_B.map v.embedding * S_B⁻¹.map v.embedding) := by rw [h1, Matrix.mul_one]
          _ = S_B⁻¹.map v.embedding := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSB_v, Matrix.one_mul]
      ext w b; rw [Matrix.transpose_apply, Matrix.submatrix_apply, Fin.natAddEmb_apply, id_eq, hT2_inv, hSBinv]
      dsimp only [L'_mat]; conv_rhs => rw [Matrix.mul_assoc]
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Matrix.transpose_apply, mul_comm]; congr 1
      rw [Matrix.mul_apply, Matrix.mul_apply]
      rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
      have hsym : finSumFinEquiv.symm (Fin.natAdd D b) = Sum.inr b := by
        apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
      have h0 : ∑ a : Fin D, blkDiag ((P.archH v)ᵀ)⁻¹ G'ᵀ (Fin.natAdd D b) (finSumFinEquiv (Sum.inl a)) *
          (S_B⁻¹.map v.embedding) (finSumFinEquiv (Sum.inl a)) r = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [blkDiag, hsym]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun c _ => by
        have hsym_c : finSumFinEquiv.symm (Fin.natAdd D c) = Sum.inr c := by
          apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
        simp only [blkDiag, Matrix.submatrix_apply, finSumFinEquiv_apply_right, hsym, hsym_c,
          Matrix.fromBlocks_apply₂₂, L_mat, Matrix.transpose_apply, Matrix.map_apply, id_eq, Fin.natAddEmb_apply]
        ring
    -- Gram determinants of `T1_left` and `T2_left` are `≤ 1` by trace AM–GM (`∑ i, nucNorm ≤ D`)!
    have hgram1_le : gramDet (T1.submatrix id (Fin.castAddEmb k)) ≤ 1 := by
      refine gramDet_le_one_of_trace_le_dim (by omega) _ ?_
      rw [hT1_left]
      have htr_eq : ((R_blk * A_mat.map v.embedding * P.archG v)ᴴ * (R_blk * A_mat.map v.embedding * P.archG v)).trace.re =
          ∑ i : ι, ((A'_sl i)ᴴ * A'_sl i).trace.re := by
        have hblock : ∀ p : Widx, ∀ q : Fin D, (R_blk * A_mat.map v.embedding * P.archG v) (eW p) q = A'_sl p.1 p.2 q := fun ⟨i, a⟩ q => by
          rw [hA'_R i, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
          rw [← Fintype.sum_equiv eW (fun t : Widx => R_blk (eW ⟨i, a⟩) (eW t) * (A_mat.map v.embedding * P.archG v) (eW t) q) _ (fun _ => rfl)]
          rw [Fintype.sum_sigma, Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun c _ => by
              dsimp only [R_blk]; rw [hmkRblk_eq]
              congr 1; simp only [Matrix.mul_apply, Matrix.map_apply, hA_mat_apply]
          · intro j _ hji; exact Finset.sum_eq_zero fun c _ => by dsimp only [R_blk]; rw [hmkRblk_ne _ (Ne.symm hji), zero_mul]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        rw [← frobNormSq_eq_trace_re]; simp_rw [← frobNormSq_eq_trace_re]
        unfold frobNormSq; rw [← Fintype.sum_sigma (fun p : Widx => ∑ q : Fin D, ‖A'_sl p.1 p.2 q‖ ^ 2)]
        exact (Fintype.sum_equiv eW (fun p : Widx => ∑ q : Fin D, ‖A'_sl p.1 p.2 q‖ ^ 2) _ (fun p => by
          simp_rw [hblock p])).symm
      rw [htr_eq]; simp_rw [htrA']; exact hnuc v
    have hgram2_le : gramDet (T2.submatrix id (Fin.castAddEmb k)) ≤ 1 := by
      refine gramDet_le_one_of_trace_le_dim (by omega) _ ?_
      rw [hT2_left]
      have htr_eq : (((R_blk⁻¹)ᵀ * (B_mat.map v.embedding)ᵀ * (P.archH v)ᵀ)ᴴ * ((R_blk⁻¹)ᵀ * (B_mat.map v.embedding)ᵀ * (P.archH v)ᵀ)).trace.re =
          ∑ i : ι, (B'_sl i * (B'_sl i)ᴴ).trace.re := by
        have hblock : ∀ p : Widx, ∀ q : Fin D, ((R_blk⁻¹)ᵀ * (B_mat.map v.embedding)ᵀ * (P.archH v)ᵀ) (eW p) q = B'_sl p.1 q p.2 := fun ⟨i, a⟩ q => by
          have hT : ((R_blk⁻¹)ᵀ * (B_mat.map v.embedding)ᵀ * (P.archH v)ᵀ) (eW ⟨i, a⟩) q =
              (P.archH v * B_mat.map v.embedding * R_blk⁻¹) q (eW ⟨i, a⟩) := by
            have h1 : (P.archH v * B_mat.map v.embedding * R_blk⁻¹)ᵀ = (R_blk⁻¹)ᵀ * (B_mat.map v.embedding)ᵀ * (P.archH v)ᵀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
            rw [← h1, Matrix.transpose_apply]
          rw [hT, hB'_R i, Matrix.mul_apply, Matrix.mul_apply]
          rw [hRblk_inv, ← Fintype.sum_equiv eW (fun t : Widx => (P.archH v * B_mat.map v.embedding) q (eW t) * mkRblk (fun j => (R_sl j)⁻¹) (eW t) (eW ⟨i, a⟩)) _ (fun _ => rfl)]
          rw [Fintype.sum_sigma, Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun c _ => by
              rw [hmkRblk_eq (fun j => (R_sl j)⁻¹) i c a]
              congr 1; simp only [Matrix.mul_apply, Matrix.map_apply, hB_mat_apply]
          · intro j _ hji; exact Finset.sum_eq_zero fun c _ => by rw [hmkRblk_ne (fun j => (R_sl j)⁻¹) hji c a, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        rw [← frobNormSq_eq_trace_re]; simp_rw [← frobNormSq_eq_trace_mul_conjTranspose_re]
        unfold frobNormSq
        have hswap : ∑ i : ι, ∑ q : Fin D, ∑ a : Fin (M i).rank, ‖B'_sl i q a‖ ^ 2 =
            ∑ i : ι, ∑ a : Fin (M i).rank, ∑ q : Fin D, ‖B'_sl i q a‖ ^ 2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap, ← Fintype.sum_sigma (fun p : Widx => ∑ q : Fin D, ‖B'_sl p.1 q p.2‖ ^ 2)]
        exact (Fintype.sum_equiv eW (fun p : Widx => ∑ q : Fin D, ‖B'_sl p.1 q p.2‖ ^ 2) _ (fun p => by
          simp_rw [hblock p])).symm
      rw [htr_eq]; simp_rw [htrB']; exact hnuc v
    -- Combine `jacobi_gramDet_ratio` on `T1` and `T2`!
    have hj1 := jacobi_gramDet_ratio hT1_u
    have hj2 := jacobi_gramDet_ratio hT2_u
    have hCT_gram : gramDet ((T1⁻¹.submatrix (Fin.natAddEmb D) id)ᵀ) = 1 := by
      rw [hT1_inv_bot]
      have hCT : C'_matᵀ = (C_mat.map v.embedding * R_blk⁻¹)ᵀ * H'T := by
        dsimp only [C'_mat, H']; rw [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [hCT]; exact hC'gram
    have hL_gram : gramDet ((T2⁻¹.submatrix (Fin.natAddEmb D) id)ᵀ) = 1 := by
      rw [hT2_inv_bot]; exact hL'gram
    rw [hCT_gram, mul_one] at hj1; rw [hL_gram, mul_one] at hj2
    have hprod_le1 : ‖T1.det‖ ^ 2 * ‖T2.det‖ ^ 2 ≤ 1 := by
      rw [← hj1, ← hj2]
      calc gramDet (T1.submatrix id (Fin.castAddEmb k)) * gramDet (T2.submatrix id (Fin.castAddEmb k))
          ≤ 1 * 1 := mul_le_mul hgram1_le hgram2_le (gramDet_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hdet_prod : ‖T1.det‖ * ‖T2.det‖ = v c_rat * ‖(P.archH v).det * (P.archG v).det‖ / ‖H'.det * G'.det‖ := by
      dsimp only [T1, T2]
      simp only [Matrix.det_mul, hblkDiag_det, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
        det_map_eq, norm_mul, norm_inv]
      have hR_ne : ‖R_blk.det‖ ≠ 0 := norm_ne_zero_iff.mpr hRblk_u.ne_zero
      have hH'_ne : ‖H'.det‖ ≠ 0 := norm_ne_zero_iff.mpr hH'_u.ne_zero
      have hG'_ne : ‖G'.det‖ ≠ 0 := norm_ne_zero_iff.mpr hG'_u.ne_zero
      have hc_eq : v c_rat = ‖v.embedding S_A.det‖ * ‖v.embedding S_B.det‖ := by
        dsimp only [c_rat]; rw [map_mul, ← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq]
      rw [hc_eq]; field_simp [hR_ne, hH'_ne, hG'_ne]
    have hle1 : ‖T1.det‖ * ‖T2.det‖ ≤ 1 := by
      have hsq : (‖T1.det‖ * ‖T2.det‖) ^ 2 ≤ 1 := by rw [mul_pow]; exact hprod_le1
      nlinarith [mul_nonneg (norm_nonneg T1.det) (norm_nonneg T2.det)]
    rw [hdet_prod, div_le_one (norm_pos_iff.mpr (mul_ne_zero hH'_u.ne_zero hG'_u.ne_zero))] at hle1
    exact ⟨H', G', hH'_u, hG'_u, hnuc_dual, hle1⟩
  choose H'_inf G'_inf hH'_inf hG'_inf hnuc_dual_inf hdet_arch_le using harch_dual
  -- **Step 3B: Finite places `w < ∞`!**
  -- Collect finite bad set `S_bad_dual` containing `P.finSupp` and all places where `S_A, S_A⁻¹, S_B, S_B⁻¹` aren't unimodular integral!
  let badMat : ∀ {n : ℕ}, Matrix (Fin n) (Fin n) K → Finset (FinitePlace K) := fun A =>
    Finset.univ.biUnion fun p => Finset.univ.biUnion fun q =>
      if h : A p q = 0 then ∅ else ((FinitePlace.hasFiniteMulSupport h).toFinset)
  have hbadMat_le : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (w : FinitePlace K),
      w ∉ badMat A → ∀ p q, w (A p q) ≤ 1 := by
    intro n A w hw p q
    by_cases h0 : A p q = 0
    · rw [h0, map_zero]; exact zero_le_one
    · have hnot : w ∉ (FinitePlace.hasFiniteMulSupport h0).toFinset := fun hm =>
        hw (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, by rw [dif_neg h0]; exact hm⟩⟩)
      have h1 : w (A p q) = 1 := by
        by_contra hne
        exact hnot ((FinitePlace.hasFiniteMulSupport h0).mem_toFinset.mpr hne)
      exact h1.le
  let S_bad_dual : Finset (FinitePlace K) :=
    P.finSupp ∪ badMat S_A ∪ badMat S_A⁻¹ ∪ badMat S_B ∪ badMat S_B⁻¹ ∪ (FinitePlace.hasFiniteMulSupport hc_ne).toFinset
  have hgood_place : ∀ w : FinitePlace K, w ∉ S_bad_dual →
      P.finData w = none ∧ w c_rat = 1 ∧ (∀ i p q, w (N i p q) ≤ 1) := by
    intro w hw
    have hwP : w ∉ P.finSupp := fun h => hw (by simp [S_bad_dual, h])
    have hwSA : w ∉ badMat S_A⁻¹ := fun h => hw (by simp [S_bad_dual, h])
    have hwSB : w ∉ badMat S_B⁻¹ := fun h => hw (by simp [S_bad_dual, h])
    have hwc : w c_rat = 1 := by
      by_contra hne
      exact hw (by simp [S_bad_dual, (FinitePlace.hasFiniteMulSupport hc_ne).mem_toFinset.mpr hne])
    refine ⟨P.finData_none w hwP, hwc, fun i p q => ?_⟩
    have hC_le : ∀ a b, w (C_sl i a b) ≤ 1 := fun a b => hbadMat_le S_A⁻¹ w hwSA (Fin.natAdd D a) (eW ⟨i, b⟩)
    have hL_le : ∀ a b, w (L_sl i a b) ≤ 1 := fun a b => hbadMat_le S_B⁻¹ w hwSB (Fin.natAdd D b) (eW ⟨i, a⟩)
    have hN_le := mul_entries_le_one (fun x y => FinitePlace.add_le w x y) hC_le hL_le
    exact hN_le p q
  -- Local non-archimedean dual frame at any `w ∈ S_bad_dual`!
  have hfin_dual : ∀ w : FinitePlace K,
      ∃ (e : NonArchExt K w) (G' H' : Matrix (Fin k) (Fin k) e.L),
        IsUnit G'.det ∧ IsUnit H'.det ∧
        (∀ i p q, e.absVal ((H' * (N i).map e.emb * G') p q) ≤ 1) ∧
        w c_rat * (match P.finData w with | none => 1 | some ⟨eP, GP, HP⟩ => eP.absVal (HP.1.det * GP.1.det)) ≤
          e.absVal (H'.det * G'.det) := by
    intro w
    have hcore : ∀ (e : NonArchExt K w) (G H : Matrix (Fin D) (Fin D) e.L),
        IsUnit G.det → IsUnit H.det →
        (∀ i p q, e.absVal ((H * (M i).map e.emb * G) p q) ≤ 1) →
        ∃ (G' H' : Matrix (Fin k) (Fin k) e.L),
          IsUnit G'.det ∧ IsUnit H'.det ∧
          (∀ i p q, e.absVal ((H' * (N i).map e.emb * G') p q) ≤ 1) ∧
          w c_rat * e.absVal (H.det * G.det) ≤ e.absVal (H'.det * G'.det) := by
      intro e G H hG hH hcontr
      have hfac_w : ∀ i : ι, ∃ (B' : Matrix (Fin D) (Fin (M i).rank) e.L) (A' : Matrix (Fin (M i).rank) (Fin D) e.L),
          H * (M i).map e.emb * G = B' * A' ∧ (∀ p a, e.absVal (B' p a) ≤ 1) ∧ (∀ a q, e.absVal (A' a q) ≤ 1) := fun i => by
        obtain ⟨B0, A0, hf0, hB0, hA0⟩ := exists_nonarch_integral_factorization e.nonarch (H * (M i).map e.emb * G) (hcontr i)
        have hrk : (H * (M i).map e.emb * G).rank = (M i).rank := hrank_map_mul e.emb hH hG i
        let eqv := finCongr hrk
        refine ⟨B0.submatrix id eqv.symm, A0.submatrix eqv.symm id, ?_, fun p a => hB0 p _, fun a q => hA0 _ q⟩
        conv_lhs => rw [hf0]
        ext p q; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
        exact Fintype.sum_equiv eqv _ _ fun _ => by simp
      choose B'_sl A'_sl hM'_fac hB'_le hA'_le using hfac_w
      have hR_ex : ∀ i : ι, ∃ Ri : Matrix (Fin (M i).rank) (Fin (M i).rank) e.L,
          IsUnit Ri.det ∧ A'_sl i = Ri * ((A_sl i).map e.emb * G) ∧
          B'_sl i = (H * (B_sl i).map e.emb) * Ri⁻¹ := fun i => by
        refine hblk_change (H * (B_sl i).map e.emb) (B'_sl i) ((A_sl i).map e.emb * G) (A'_sl i)
          (by rw [Matrix.toLin'_mul]; exact (mulVec_injective_of_isUnit_det hH).comp (hB_inj_map e.emb i))
          (by rw [Matrix.toLin'_mul]; exact (hA_surj_map e.emb i).comp (mulVec_surjective_of_isUnit_det hG)) ?_
        rw [← hM'_fac i]; conv_rhs => rw [hM_fac i]
        rw [Matrix.map_mul]; simp only [Matrix.mul_assoc]
      choose R_sl hRu hA'_R hB'_R using hR_ex
      let R_blk : Matrix (Fin (D + k)) (Fin (D + k)) e.L := mkRblk R_sl
      obtain ⟨hRblk_u, hRblk_inv⟩ := hmkRblk_unit R_sl hRu
      obtain ⟨hC_inj_w, hL_inj_w⟩ := hCL_inj e.emb hRblk_u
      obtain ⟨H'T, hH'T_u, hC'_le, hC'_ext⟩ := exists_nonarch_primitive_right e.nonarch (C_mat.map e.emb * R_blk⁻¹)ᵀ hC_inj_w
      obtain ⟨G', hG'_u, hL'_le, hL'_ext⟩ := exists_nonarch_primitive_right e.nonarch (R_blk * L_mat.map e.emb) hL_inj_w
      let H' : Matrix (Fin k) (Fin k) e.L := H'Tᵀ
      have hH'_u : IsUnit H'.det := by dsimp only [H']; rwa [Matrix.det_transpose]
      let C'_mat : Matrix (Fin k) (Fin (D + k)) e.L := H' * C_mat.map e.emb * R_blk⁻¹
      let L'_mat : Matrix (Fin (D + k)) (Fin k) e.L := R_blk * L_mat.map e.emb * G'
      have hC'_ent : ∀ b idx, e.absVal (C'_mat b idx) ≤ 1 := fun b idx => by
        have hCT : C'_matᵀ = (C_mat.map e.emb * R_blk⁻¹)ᵀ * H'T := by
          dsimp only [C'_mat, H']; rw [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]
        have h := hC'_le idx b; rwa [← hCT, Matrix.transpose_apply] at h
      have hN'_contr : ∀ i p q, e.absVal ((H' * (N i).map e.emb * G') p q) ≤ 1 := fun i p q => by
        have hC'i : (Matrix.of fun b (a : Fin (M i).rank) => C'_mat b (eW ⟨i, a⟩)) =
            H' * (C_sl i).map e.emb * (R_sl i)⁻¹ := by
          ext b a; dsimp only [C'_mat]; simp only [Matrix.of_apply]; rw [Matrix.mul_apply, Matrix.mul_apply]
          rw [hRblk_inv, ← Fintype.sum_equiv eW (fun p : Widx => (H' * C_mat.map e.emb) b (eW p) * mkRblk (fun j => (R_sl j)⁻¹) (eW p) (eW ⟨i, a⟩)) _ (fun _ => rfl)]
          rw [Fintype.sum_sigma, Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun c _ => by
              rw [hmkRblk_eq (fun j => (R_sl j)⁻¹) i c a]
              congr 1
          · intro j _ hji; exact Finset.sum_eq_zero fun c _ => by rw [hmkRblk_ne (fun j => (R_sl j)⁻¹) hji c a, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        have hL'i : (Matrix.of fun (a : Fin (M i).rank) b => L'_mat (eW ⟨i, a⟩) b) =
            R_sl i * (L_sl i).map e.emb * G' := by
          ext a b; dsimp only [L'_mat]; simp only [Matrix.of_apply]
          rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_assoc, Matrix.mul_apply]
          rw [← Fintype.sum_equiv eW (fun p : Widx => R_blk (eW ⟨i, a⟩) (eW p) * (L_mat.map e.emb * G') (eW p) b) _ (fun _ => rfl)]
          rw [Fintype.sum_sigma, Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun c _ => by
              dsimp only [R_blk]; rw [hmkRblk_eq R_sl i a c]
              congr 1
          · intro j _ hji; exact Finset.sum_eq_zero fun c _ => by dsimp only [R_blk]; rw [hmkRblk_ne _ (Ne.symm hji), zero_mul]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        have hN'_eq : H' * (N i).map e.emb * G' =
            (Matrix.of fun b (a : Fin (M i).rank) => C'_mat b (eW ⟨i, a⟩)) *
            (Matrix.of fun (a : Fin (M i).rank) b => L'_mat (eW ⟨i, a⟩) b) := by
          rw [hC'i, hL'i]; dsimp only [N]; rw [Matrix.map_mul]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (R_sl i)⁻¹ (R_sl i), Matrix.nonsing_inv_mul _ (hRu i), Matrix.one_mul]
        rw [hN'_eq]
        exact mul_entries_le_one e.nonarch (fun b a => hC'_ent b (eW ⟨i, a⟩)) (fun a b => hL'_le (eW ⟨i, a⟩) b) p q
      -- Jacobi ratio at `w`!
      let blkDiag : ∀ (X : Matrix (Fin D) (Fin D) e.L) (Y : Matrix (Fin k) (Fin k) e.L),
          Matrix (Fin (D + k)) (Fin (D + k)) e.L := fun X Y =>
        (Matrix.fromBlocks X 0 0 Y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
      have hblkDiag_det : ∀ X Y, (blkDiag X Y).det = X.det * Y.det := fun X Y => by
        change (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks X 0 0 Y)).det = X.det * Y.det
        rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
      have hblkDiag_inv : ∀ {X : Matrix (Fin D) (Fin D) e.L} {Y : Matrix (Fin k) (Fin k) e.L},
          IsUnit X.det → IsUnit Y.det → (blkDiag X Y)⁻¹ = blkDiag X⁻¹ Y⁻¹ := by
        intro X Y hX hY
        have hmul : blkDiag X Y * blkDiag X⁻¹ Y⁻¹ = 1 := by
          ext p q; simp only [Matrix.mul_apply, blkDiag, Matrix.submatrix_apply, Matrix.one_apply]
          rw [← Fintype.sum_equiv finSumFinEquiv (fun x => Matrix.fromBlocks X 0 0 Y (finSumFinEquiv.symm p) x * Matrix.fromBlocks X⁻¹ 0 0 Y⁻¹ x (finSumFinEquiv.symm q)) _ (fun _ => by simp)]
          have heq := congrFun (congrFun (show Matrix.fromBlocks X 0 0 Y * Matrix.fromBlocks X⁻¹ 0 0 Y⁻¹ = 1 by
            rw [Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv X hX, Matrix.mul_nonsing_inv Y hY]
            simp [Matrix.fromBlocks_one]) (finSumFinEquiv.symm p)) (finSumFinEquiv.symm q)
          rw [Matrix.mul_apply] at heq
          exact heq.trans (by simp [Matrix.one_apply, finSumFinEquiv.symm.injective.eq_iff])
        have hu : IsUnit (blkDiag X Y).det := by rw [hblkDiag_det]; exact hX.mul hY
        calc (blkDiag X Y)⁻¹ = (blkDiag X Y)⁻¹ * (blkDiag X Y * blkDiag X⁻¹ Y⁻¹) := by rw [hmul, Matrix.mul_one]
          _ = blkDiag X⁻¹ Y⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      have hSA_w : IsUnit (S_A.map e.emb).det := by
        rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff e.emb e.emb.injective).mpr hSA_u.ne_zero)
      have hSB_w : IsUnit (S_B.map e.emb).det := by
        rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff e.emb e.emb.injective).mpr hSB_u.ne_zero)
      have hH'inv_u : IsUnit H'⁻¹.det := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hH'_u.ne_zero)
      have hG'Tinv_u : IsUnit (G'ᵀ)⁻¹.det := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Matrix.det_transpose]
        exact isUnit_iff_ne_zero.mpr (inv_ne_zero hG'_u.ne_zero)
      have hHT_u : IsUnit Hᵀ.det := by rwa [Matrix.det_transpose]
      have hRinvT_u : IsUnit (R_blk⁻¹)ᵀ.det := by
        rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact isUnit_iff_ne_zero.mpr (inv_ne_zero hRblk_u.ne_zero)
      let T1 : Matrix (Fin (D + k)) (Fin (D + k)) e.L := R_blk * S_A.map e.emb * blkDiag G H'⁻¹
      let T2 : Matrix (Fin (D + k)) (Fin (D + k)) e.L := (R_blk⁻¹)ᵀ * S_B.map e.emb * blkDiag Hᵀ (G'ᵀ)⁻¹
      have hT1_u : IsUnit T1.det := by
        dsimp only [T1]; rw [Matrix.det_mul, Matrix.det_mul, hblkDiag_det]; exact (hRblk_u.mul hSA_w).mul (hG.mul hH'inv_u)
      have hT2_u : IsUnit T2.det := by
        dsimp only [T2]; rw [Matrix.det_mul, Matrix.det_mul, hblkDiag_det]; exact (hRinvT_u.mul hSB_w).mul (hHT_u.mul hG'Tinv_u)
      have hT1_left : T1.submatrix id (Fin.castAddEmb k) = R_blk * A_mat.map e.emb * G := by
        ext w0 q; rw [Matrix.submatrix_apply, id_eq, Fin.castAddEmb_apply]; dsimp only [T1]; rw [Matrix.mul_apply, Matrix.mul_apply]
        rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
        have hsym : finSumFinEquiv.symm (Fin.castAdd k q) = Sum.inl q := by
          apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
        have h0 : ∑ b : Fin k, (R_blk * S_A.map e.emb) w0 (finSumFinEquiv (Sum.inr b)) *
            blkDiag G H'⁻¹ (finSumFinEquiv (Sum.inr b)) (Fin.castAdd k q) = 0 :=
          Finset.sum_eq_zero fun b _ => by simp [blkDiag, hsym]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [blkDiag, Matrix.submatrix_apply, Equiv.symm_apply_apply, hsym, Matrix.fromBlocks_apply₁₁]
        congr 1; simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        have hSAa := congrFun (congrFun hSA_left r) a
        simp only [Matrix.submatrix_apply, id_eq, Fin.castAddEmb_apply] at hSAa
        simp only [finSumFinEquiv_apply_left, Matrix.map_apply, hSAa]
      have hT1_inv_bot : T1⁻¹.submatrix (Fin.natAddEmb D) id = C'_mat := by
        have hT1_inv : T1⁻¹ = blkDiag G⁻¹ H' * (S_A.map e.emb)⁻¹ * R_blk⁻¹ := by
          dsimp only [T1]; rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hblkDiag_inv hG hH'inv_u, Matrix.nonsing_inv_nonsing_inv H' hH'_u]
          simp only [Matrix.mul_assoc]
        have hSAinv : (S_A.map e.emb)⁻¹ = S_A⁻¹.map e.emb := by
          have h1 : S_A.map e.emb * S_A⁻¹.map e.emb = 1 := by
            rw [← Matrix.map_mul, Matrix.mul_nonsing_inv S_A hSA_u, Matrix.map_one e.emb (map_zero _) (map_one _)]
          calc (S_A.map e.emb)⁻¹ = (S_A.map e.emb)⁻¹ * (S_A.map e.emb * S_A⁻¹.map e.emb) := by rw [h1, Matrix.mul_one]
            _ = S_A⁻¹.map e.emb := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSA_w, Matrix.one_mul]
        ext b w0; rw [hT1_inv, hSAinv]
        simp only [Matrix.submatrix_apply, Fin.natAddEmb_apply, id_eq, C'_mat, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_; congr 1
        rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
        have hsym : finSumFinEquiv.symm (Fin.natAdd D b) = Sum.inr b := by
          apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
        have h0 : ∑ a : Fin D, blkDiag G⁻¹ H' (Fin.natAdd D b) (finSumFinEquiv (Sum.inl a)) *
            (S_A⁻¹.map e.emb) (finSumFinEquiv (Sum.inl a)) r = 0 :=
          Finset.sum_eq_zero fun a _ => by simp [blkDiag, hsym]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun c _ => by simp [blkDiag, hsym, C_mat, finSumFinEquiv_apply_right]
      have hT2_left : T2.submatrix id (Fin.castAddEmb k) = (R_blk⁻¹)ᵀ * (B_mat.map e.emb)ᵀ * Hᵀ := by
        ext w0 p; rw [Matrix.submatrix_apply, id_eq, Fin.castAddEmb_apply]; dsimp only [T2]; rw [Matrix.mul_apply, Matrix.mul_apply]
        rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
        have hsym : finSumFinEquiv.symm (Fin.castAdd k p) = Sum.inl p := by
          apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_left]
        have h0 : ∑ b : Fin k, ((R_blk⁻¹)ᵀ * S_B.map e.emb) w0 (finSumFinEquiv (Sum.inr b)) *
            blkDiag Hᵀ (G'ᵀ)⁻¹ (finSumFinEquiv (Sum.inr b)) (Fin.castAdd k p) = 0 :=
          Finset.sum_eq_zero fun b _ => by simp [blkDiag, hsym]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [blkDiag, Matrix.submatrix_apply, Equiv.symm_apply_apply, hsym, Matrix.fromBlocks_apply₁₁]
        congr 1; simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        have hSBa := congrFun (congrFun hSB_left r) a
        simp only [Matrix.submatrix_apply, id_eq, Fin.castAddEmb_apply] at hSBa
        simp only [finSumFinEquiv_apply_left, Matrix.map_apply, hSBa, Matrix.transpose_apply]
      have hT2_inv_bot : (T2⁻¹.submatrix (Fin.natAddEmb D) id)ᵀ = L'_mat := by
        have hT2_inv : T2⁻¹ = blkDiag (Hᵀ)⁻¹ G'ᵀ * (S_B.map e.emb)⁻¹ * R_blkᵀ := by
          dsimp only [T2]; rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hblkDiag_inv hHT_u hG'Tinv_u,
            Matrix.nonsing_inv_nonsing_inv G'ᵀ (by rwa [Matrix.det_transpose]),
            Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv R_blkᵀ (by rwa [Matrix.det_transpose])]
          simp only [Matrix.mul_assoc]
        have hSBinv : (S_B.map e.emb)⁻¹ = S_B⁻¹.map e.emb := by
          have h1 : S_B.map e.emb * S_B⁻¹.map e.emb = 1 := by
            rw [← Matrix.map_mul, Matrix.mul_nonsing_inv S_B hSB_u, Matrix.map_one e.emb (map_zero _) (map_one _)]
          calc (S_B.map e.emb)⁻¹ = (S_B.map e.emb)⁻¹ * (S_B.map e.emb * S_B⁻¹.map e.emb) := by rw [h1, Matrix.mul_one]
            _ = S_B⁻¹.map e.emb := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSB_w, Matrix.one_mul]
        ext w0 b; rw [Matrix.transpose_apply, Matrix.submatrix_apply, Fin.natAddEmb_apply, id_eq, hT2_inv, hSBinv]
        dsimp only [L'_mat]; conv_rhs => rw [Matrix.mul_assoc]
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Matrix.transpose_apply, mul_comm]; congr 1
        rw [Matrix.mul_apply, Matrix.mul_apply]
        rw [← Fintype.sum_equiv finSumFinEquiv _ _ (fun _ => rfl), Fintype.sum_sum_type]
        have hsym : finSumFinEquiv.symm (Fin.natAdd D b) = Sum.inr b := by
          apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
        have h0 : ∑ a : Fin D, blkDiag (Hᵀ)⁻¹ G'ᵀ (Fin.natAdd D b) (finSumFinEquiv (Sum.inl a)) *
            (S_B⁻¹.map e.emb) (finSumFinEquiv (Sum.inl a)) r = 0 :=
          Finset.sum_eq_zero fun a _ => by simp [blkDiag, hsym]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun c _ => by
          have hsym_c : finSumFinEquiv.symm (Fin.natAdd D c) = Sum.inr c := by
            apply finSumFinEquiv.injective; simp [finSumFinEquiv_apply_right]
          simp only [blkDiag, Matrix.submatrix_apply, finSumFinEquiv_apply_right, hsym, hsym_c,
            Matrix.fromBlocks_apply₂₂, L_mat, Matrix.transpose_apply, Matrix.map_apply, id_eq, Fin.natAddEmb_apply]
          ring
      -- `extMaxNorm e.absVal (T1_left) ≤ 1` and `extMaxNorm e.absVal (T2_left) ≤ 1` since all entries have `e.absVal ≤ 1`!
      have hext1_le : extMaxNorm e.absVal (T1.submatrix id (Fin.castAddEmb k)) ≤ 1 := by
        rw [extMaxNorm_le_iff _ _ zero_le_one]; intro I
        refine det_le_one_of_entries_le_one e.nonarch fun a q => ?_
        rw [Matrix.submatrix_apply, id_eq, hT1_left]
        have hblock : (R_blk * A_mat.map e.emb * G) (I a) q = A'_sl (eW.symm (I a)).1 (eW.symm (I a)).2 q := by
          have h1 : I a = eW (eW.symm (I a)) := (eW.apply_symm_apply (I a)).symm
          conv_lhs => rw [h1]
          let i := (eW.symm (I a)).1; let c0 := (eW.symm (I a)).2
          rw [hA'_R i, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
          rw [← Fintype.sum_equiv eW (fun t : Widx => R_blk (eW ⟨i, c0⟩) (eW t) * (A_mat.map e.emb * G) (eW t) q) _ (fun _ => rfl)]
          rw [Fintype.sum_sigma, Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun c _ => by
              dsimp only [R_blk]; rw [hmkRblk_eq]
              congr 1; simp only [Matrix.mul_apply, Matrix.map_apply, hA_mat_apply]
          · intro j _ hji; exact Finset.sum_eq_zero fun c _ => by dsimp only [R_blk]; rw [hmkRblk_ne _ (Ne.symm hji), zero_mul]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        rw [hblock]; exact hA'_le _ _ _
      have hext2_le : extMaxNorm e.absVal (T2.submatrix id (Fin.castAddEmb k)) ≤ 1 := by
        rw [extMaxNorm_le_iff _ _ zero_le_one]; intro I
        refine det_le_one_of_entries_le_one e.nonarch fun a p => ?_
        rw [Matrix.submatrix_apply, id_eq, hT2_left]
        have hblock : ((R_blk⁻¹)ᵀ * (B_mat.map e.emb)ᵀ * Hᵀ) (I a) p = B'_sl (eW.symm (I a)).1 p (eW.symm (I a)).2 := by
          have hT : ((R_blk⁻¹)ᵀ * (B_mat.map e.emb)ᵀ * Hᵀ) (I a) p = (H * B_mat.map e.emb * R_blk⁻¹) p (I a) := by
            have h1 : (H * B_mat.map e.emb * R_blk⁻¹)ᵀ = (R_blk⁻¹)ᵀ * (B_mat.map e.emb)ᵀ * Hᵀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
            rw [← h1, Matrix.transpose_apply]
          rw [hT]
          have h1 : I a = eW (eW.symm (I a)) := (eW.apply_symm_apply (I a)).symm
          conv_lhs => rw [h1]
          rcases hp : eW.symm (I a) with ⟨i, c0⟩
          rw [hB'_R i, Matrix.mul_apply, Matrix.mul_apply]
          rw [hRblk_inv, ← Fintype.sum_equiv eW (fun t : Widx => (H * B_mat.map e.emb) p (eW t) * mkRblk (fun j => (R_sl j)⁻¹) (eW t) (eW ⟨i, c0⟩)) _ (fun _ => rfl)]
          rw [Fintype.sum_sigma, Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun c _ => by
              rw [hmkRblk_eq (fun j => (R_sl j)⁻¹) i c c0]
              congr 1; simp only [Matrix.mul_apply, Matrix.map_apply, hB_mat_apply]
          · intro j _ hji; exact Finset.sum_eq_zero fun c _ => by rw [hmkRblk_ne (fun j => (R_sl j)⁻¹) hji c c0, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ i) hm
        rw [hblock]; exact hB'_le _ _ _
      have hj1 := jacobi_extMaxNorm_ratio (v := e.absVal) hT1_u
      have hj2 := jacobi_extMaxNorm_ratio (v := e.absVal) hT2_u
      have hC'_ext1 : extMaxNorm e.absVal ((T1⁻¹.submatrix (Fin.natAddEmb D) id)ᵀ) = 1 := by
        rw [hT1_inv_bot]
        have hCT : C'_matᵀ = (C_mat.map e.emb * R_blk⁻¹)ᵀ * H'T := by
          dsimp only [C'_mat, H']; rw [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]
        rw [hCT]; exact hC'_ext
      have hL'_ext1 : extMaxNorm e.absVal ((T2⁻¹.submatrix (Fin.natAddEmb D) id)ᵀ) = 1 := by
        rw [hT2_inv_bot]; exact hL'_ext
      rw [hC'_ext1, mul_one] at hj1; rw [hL'_ext1, mul_one] at hj2
      have hprod_le1 : e.absVal T1.det * e.absVal T2.det ≤ 1 := by
        rw [← hj1, ← hj2]
        calc extMaxNorm e.absVal (T1.submatrix id (Fin.castAddEmb k)) * extMaxNorm e.absVal (T2.submatrix id (Fin.castAddEmb k))
            ≤ 1 * 1 := mul_le_mul hext1_le hext2_le (extMaxNorm_nonneg _ _) zero_le_one
          _ = 1 := one_mul 1
      have hdet_prod : e.absVal T1.det * e.absVal T2.det =
          w c_rat * e.absVal (H.det * G.det) / e.absVal (H'.det * G'.det) := by
        dsimp only [T1, T2]
        simp only [Matrix.det_mul, hblkDiag_det, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
          det_map_eq, map_mul, map_inv₀, e.extends_v]
        have hR_ne : e.absVal R_blk.det ≠ 0 := (e.absVal.pos hRblk_u.ne_zero).ne'
        have hH'_ne : e.absVal H'.det ≠ 0 := (e.absVal.pos hH'_u.ne_zero).ne'
        have hG'_ne : e.absVal G'.det ≠ 0 := (e.absVal.pos hG'_u.ne_zero).ne'
        have hc_eq : w c_rat = w S_A.det * w S_B.det := map_mul _ _ _
        rw [hc_eq]; field_simp [hR_ne, hH'_ne, hG'_ne]
      rw [hdet_prod, div_le_one (e.absVal.pos (mul_ne_zero hH'_u.ne_zero hG'_u.ne_zero))] at hprod_le1
      exact ⟨G', H', hG'_u, hH'_u, hN'_contr, hprod_le1⟩
    cases hfd : P.finData w with
    | none =>
      let I1 : Matrix (Fin D) (Fin D) (NonArchExt.trivial K w).L := 1
      have hcontr : ∀ i p q, (NonArchExt.trivial K w).absVal ((I1 * (M i).map (NonArchExt.trivial K w).emb * I1) p q) ≤ 1 := fun i p q => by
        have hfw := hfin i w; rw [hfd] at hfw
        rw [show I1 * (M i).map (NonArchExt.trivial K w).emb * I1 = (M i).map (NonArchExt.trivial K w).emb by
          dsimp only [I1]; rw [Matrix.one_mul, Matrix.mul_one]]
        rw [Matrix.map_apply, (NonArchExt.trivial K w).extends_v]
        exact hfw p q
      obtain ⟨G', H', hG', hH', hN', hdet'⟩ := hcore (NonArchExt.trivial K w) I1 I1 (by simp [I1]) (by simp [I1]) hcontr
      refine ⟨NonArchExt.trivial K w, G', H', hG', hH', hN', ?_⟩
      simpa [I1] using hdet'
    | some d =>
      rcases d with ⟨e, GP, HP⟩
      have hcontr : ∀ i p q, e.absVal ((HP.1 * (M i).map e.emb * GP.1) p q) ≤ 1 := fun i p q => by
        have hfw := hfin i w; rw [hfd] at hfw; exact hfw p q
      obtain ⟨G', H', hG', hH', hN', hdet'⟩ := hcore e GP.1 HP.1 GP.2 HP.2 hcontr
      exact ⟨e, G', H', hG', hH', hN', hdet'⟩
  choose e_fin G'_fin H'_fin hG'_fin hH'_fin hcontr_dual_fin hdet_fin_le using hfin_dual
  -- Assemble `P_dual : AdelicPair K k` with finite support `S_bad_dual`!
  let P_dual : AdelicPair K k :=
    { archG := G'_inf
      archH := H'_inf
      archG_unit := hG'_inf
      archH_unit := hH'_inf
      finSupp := S_bad_dual
      finData := fun w => if w ∈ S_bad_dual then some ⟨e_fin w, ⟨G'_fin w, hG'_fin w⟩, ⟨H'_fin w, hH'_fin w⟩⟩ else none
      finData_none := fun w hw => by simp [hw] }
  have hPdual_fin : P_dual.IsFinContractive N := fun i w => by
    dsimp only [P_dual]; split_ifs with hw
    · exact hcontr_dual_fin w i
    · exact (hgood_place w hw).2.2 i
  refine ⟨P_dual, hPdual_fin, hnuc_dual_inf, ?_⟩
  -- Step 3C: Compare `deg P_dual.metricF ⊤ - deg P_dual.metricE ⊤` with `deg P.metricF ⊤ - deg P.metricE ⊤` via `log_product_formula hc_ne`!
  rw [P_dual.deg_diff_eq, P.deg_diff_eq]
  have hpf := log_product_formula hc_ne
  -- Support of `w ↦ finWeight K * log (w c_rat)` is contained in `S_bad_dual`!
  have hsupp_c : Function.support (fun w : FinitePlace K => finWeight K * Real.log (w c_rat)) ⊆ (S_bad_dual : Set (FinitePlace K)) := by
    intro w hw; rw [Function.mem_support] at hw
    have hne1 : w c_rat ≠ 1 := fun h1 => hw (by rw [h1, Real.log_one, mul_zero])
    exact Finset.mem_coe.mpr (by simp [S_bad_dual, (FinitePlace.hasFiniteMulSupport hc_ne).mem_toFinset.mpr hne1])
  rw [finsum_eq_sum_of_support_subset _ hsupp_c] at hpf
  have harch_ineq :
      (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P_dual.archH v).det * (P_dual.archG v).det‖) ≤
      (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P.archH v).det * (P.archG v).det‖) -
      (∑ v : InfinitePlace K, infWeight v * Real.log (v c_rat)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have hp1 : 0 < v c_rat := infPlace_pos_of_ne_zero v hc_ne
    have hp2 : 0 < ‖(P.archH v).det * (P.archG v).det‖ :=
      norm_pos_iff.mpr (mul_ne_zero (P.archH_unit v).ne_zero (P.archG_unit v).ne_zero)
    have hlog := Real.log_le_log (mul_pos hp1 hp2) (hdet_arch_le v)
    rw [Real.log_mul hp1.ne' hp2.ne'] at hlog
    have := infWeight_nonneg v; nlinarith
  have hfin_ineq :
      (∑ w ∈ P_dual.finSupp, -finWeight K * Real.log (match P_dual.finData w with
        | none => 1 | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det))) ≤
      (∑ w ∈ P.finSupp, -finWeight K * Real.log (match P.finData w with
        | none => 1 | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det))) -
      (∑ w ∈ S_bad_dual, finWeight K * Real.log (w c_rat)) := by
    have hpad : ∑ w ∈ P.finSupp, -finWeight K * Real.log (match P.finData w with
          | none => 1 | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det)) =
        ∑ w ∈ S_bad_dual, -finWeight K * Real.log (match P.finData w with
          | none => 1 | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det)) :=
      Finset.sum_subset (fun w hw => by simp [S_bad_dual, hw]) fun w _ hw => by
        rw [P.finData_none w hw, Real.log_one, mul_zero]
    change (∑ w ∈ S_bad_dual, -finWeight K * Real.log (match P_dual.finData w with
        | none => 1 | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det))) ≤ _
    rw [hpad, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w hw => ?_
    dsimp only [P_dual]; rw [if_pos hw]
    have hp1 : 0 < w c_rat := FinitePlace.pos_iff.mpr hc_ne
    have hp2 : 0 < (match P.finData w with | none => 1 | some ⟨eP, GP, HP⟩ => eP.absVal (HP.1.det * GP.1.det)) := by
      cases hfd : P.finData w with
      | none => exact one_pos
      | some d => exact d.1.absVal.pos (mul_ne_zero d.2.2.2.ne_zero d.2.1.2.ne_zero)
    have hlog := Real.log_le_log (mul_pos hp1 hp2) (hdet_fin_le w)
    rw [Real.log_mul hp1.ne' hp2.ne'] at hlog
    have := finWeight_nonneg K; nlinarith
  have hcomb := add_le_add harch_ineq hfin_ineq
  have hR_eq : (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P.archH v).det * (P.archG v).det‖) -
      (∑ v : InfinitePlace K, infWeight v * Real.log (v c_rat)) +
      ((∑ w ∈ P.finSupp, -finWeight K * Real.log (match P.finData w with
        | none => 1 | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det))) -
       ∑ w ∈ S_bad_dual, finWeight K * Real.log (w c_rat)) =
      (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P.archH v).det * (P.archG v).det‖) +
      (∑ w ∈ P.finSupp, -finWeight K * Real.log (match P.finData w with
        | none => 1 | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det))) := by linarith [hpf]
  exact hcomb.trans hR_eq.le

/-- **Exact Minimum of Adelic Nuclear Capacity (`DB_*(M) ≥ log(D + 1)`)**:
For every number field `K`, dimension `D ≥ 2`, strictly full `M : ι → Mat_D(K)`, and EVERY
finite-contractive `P : AdelicPair K D` with `∑_i nucNorm (P.archOp v (M i)) ≤ D` at every
infinite place `v`, we have `Real.log (D + 1) ≤ deg P.metricF ⊤ - deg P.metricE ⊤`. -/
theorem strictlyFull_nuclear_deg_diff_ge_log_D_add_one {D : ℕ} (hD : 2 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M)
    (P : AdelicPair K D) (hfin : P.IsFinContractive M)
    (hnuc : ∀ v : InfinitePlace K, ∑ i : ι, nucNorm (P.archOp v (M i)) ≤ (D : ℝ)) :
    Real.log ((D + 1 : ℕ) : ℝ) ≤ deg P.metricF ⊤ - deg P.metricE ⊤ := by
  classical
  let R : ℕ := ∑ i : ι, (M i).rank
  let k : ℕ := R - D
  have hR_ge : D + 1 ≤ R := sum_rank_ge_dim_add_one hstrict hD
  have hk_pos : 1 ≤ k := by omega
  obtain ⟨N, hrk_N, hN_strict, htrans⟩ := galeDual_nuclear_transfer hD hstrict
  obtain ⟨P_dual, hPdual_fin, hPdual_nuc, hdeg_le⟩ := htrans P hfin hnuc
  have hR_N : ∑ i : ι, (N i).rank = R := Finset.sum_congr rfl fun i _ => hrk_N i
  have hcond : (k = 1 ∧ 1 ≤ ∑ i : ι, (N i).rank) ∨ (2 ≤ k ∧ IsStrictlyFull N) := by
    by_cases hk1 : k = 1
    · left; exact ⟨hk1, by omega⟩
    · right; exact ⟨by omega, hN_strict (by omega)⟩
  have hlb := nuclear_pair_deg_diff_ge_log_excess_add_one hk_pos hcond P_dual hPdual_fin hPdual_nuc
  have hsub : (∑ i : ι, (N i).rank) - k + 1 = D + 1 := by rw [hR_N]; omega
  rw [hsub] at hlb
  exact hlb.trans hdeg_le

/-- **Cauchy–Schwarz Frobenius-to-Nuclear Excess Bound**:
For every number field `K`, dimension `D ≥ 2`, and strictly full `M : ι → Mat_D(K)` with rank sum
`R = ∑ i, (M i).rank` and excess `k = R - D`,
`log (D + 1) - (D / 2) * log (1 + k / D) ≤ DB M`. -/
theorem strictlyFull_DB_ge_log_D_sub {D : ℕ} (hD : 2 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M) :
    let k : ℕ := (∑ i : ι, (M i).rank) - D
    Real.log ((D + 1 : ℕ) : ℝ) - ((D : ℝ) / 2) * Real.log (1 + (k : ℝ) / (D : ℝ)) ≤ DB M := by
  classical
  intro k
  let R : ℕ := ∑ i : ι, (M i).rank
  have hR_ge : D + 1 ≤ R := sum_rank_ge_dim_add_one hstrict hD
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : (1 : ℝ) + (k : ℝ) / (D : ℝ) = (R : ℝ) / (D : ℝ) := by
    have hk_cast : (k : ℝ) = (R : ℝ) - (D : ℝ) := Nat.cast_sub (by omega : D ≤ R)
    rw [hk_cast]; field_simp [hDpos.ne']; ring
  rw [hratio]
  refine DB_ge_of_balanced_pair_bound (by omega : 1 ≤ D) hstrict.1 fun P hfin hvert _ => ?_
  -- Rescale `P` at all infinite places by `c := (R / D)^(-1/4)` so `∑_i nucNorm ≤ D`!
  let α : ℝ := Real.sqrt ((R : ℝ) / (D : ℝ))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hRpos hDpos)
  let c : ℝ := (Real.sqrt α)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hα_pos)
  have hc_sq : c ^ 2 = α⁻¹ := by dsimp only [c]; rw [inv_pow, Real.sq_sqrt hα_pos.le]
  let P_nuc : AdelicPair K D :=
    { archG := fun v => (c : ℂ) • P.archG v
      archH := fun v => (c : ℂ) • P.archH v
      archG_unit := fun v => by
        rw [Matrix.det_smul, Fintype.card_fin]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero D (Complex.ofReal_ne_zero.mpr hc_pos.ne')) (P.archG_unit v).ne_zero)
      archH_unit := fun v => by
        rw [Matrix.det_smul, Fintype.card_fin]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero D (Complex.ofReal_ne_zero.mpr hc_pos.ne')) (P.archH_unit v).ne_zero)
      finSupp := P.finSupp
      finData := P.finData
      finData_none := P.finData_none }
  have hPnuc_fin : P_nuc.IsFinContractive M := hfin
  have hPnuc_bd : ∀ v : InfinitePlace K, ∑ i : ι, nucNorm (P_nuc.archOp v (M i)) ≤ (D : ℝ) := fun v => by
    have hop : ∀ i : ι, P_nuc.archOp v (M i) = ((c ^ 2 : ℝ) : ℂ) • P.archOp v (M i) := fun i => by
      dsimp only [AdelicPair.archOp, P_nuc]
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Complex.ofReal_pow]
    have hfrob_le : ∑ i : ι, frobNormSq (P.archOp v (M i)) ≤ (D : ℝ) := by
      have htr : ∑ i : ι, frobNormSq (P.archOp v (M i)) =
          ∑ r : Fin D, (star (Pi.single r (1 : ℂ)) ⬝ᵥ
            (∑ i : ι, (P.archOp v (M i))ᴴ * P.archOp v (M i)) *ᵥ Pi.single r (1 : ℂ)).re := by
        simp_rw [frobNormSq_eq_trace_re, ← Complex.re_sum, ← Matrix.trace_sum, Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun r _ => ?_; congr 1
        simp only [Matrix.diag_apply, Matrix.mulVec_single_one, dotProduct, Pi.star_apply, Pi.single_apply]
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hs; simp [hs]
        · intro hm; exact absurd (Finset.mem_univ r) hm
      rw [htr]
      calc ∑ r : Fin D, (star (Pi.single r (1 : ℂ)) ⬝ᵥ
              (∑ i : ι, (P.archOp v (M i))ᴴ * P.archOp v (M i)) *ᵥ Pi.single r (1 : ℂ)).re
          ≤ ∑ r : Fin D, (star (Pi.single r (1 : ℂ)) ⬝ᵥ Pi.single r (1 : ℂ)).re :=
            Finset.sum_le_sum fun r _ => hvert v (Pi.single r 1)
        _ = (D : ℝ) := by
            have h1 : ∀ r : Fin D, (star (Pi.single r (1 : ℂ)) ⬝ᵥ Pi.single r (1 : ℂ)).re = 1 := fun r => by
              rw [re_dotProduct_star_self, Finset.sum_eq_single r]
              · simp
              · intro s _ hs; simp [Pi.single_apply, hs]
              · intro hm; exact absurd (Finset.mem_univ r) hm
            simp [h1]
    have hrk_eq : ∀ i : ι, (P.archOp v (M i)).rank = (M i).rank := fun i => by
      obtain ⟨Bi, Ai, hfac, hBi, hAi⟩ := exists_full_rank_factorization (M i)
      have hB' : Function.Injective (Matrix.toLin' (P.archH v * Bi.map v.embedding)) := by
        rw [Matrix.toLin'_mul]; exact (mulVec_injective_of_isUnit_det (P.archH_unit v)).comp (injective_toLin_map v.embedding hBi)
      have hA' : Function.Surjective (Matrix.toLin' (Ai.map v.embedding * P.archG v)) := by
        obtain ⟨AR_lin, hAR_lin⟩ := LinearMap.exists_rightInverse_of_surjective (Matrix.toLin' Ai) (LinearMap.range_eq_top.mpr hAi)
        let AR : Matrix (Fin D) (Fin (M i).rank) K := LinearMap.toMatrix' AR_lin
        have hAR : Ai * AR = 1 := Matrix.toLin'.injective (by rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hAR_lin, Matrix.toLin'_one])
        have hAi_s : Function.Surjective (Matrix.toLin' (Ai.map v.embedding)) := fun y =>
          ⟨AR.map v.embedding *ᵥ y, by rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, hAR,
            Matrix.map_one v.embedding (map_zero _) (map_one _), Matrix.one_mulVec]⟩
        rw [Matrix.toLin'_mul]; exact hAi_s.comp (mulVec_surjective_of_isUnit_det (P.archG_unit v))
      have heq : P.archOp v (M i) = (P.archH v * Bi.map v.embedding) * (Ai.map v.embedding * P.archG v) := by
        unfold AdelicPair.archOp; conv_lhs => rw [hfac]
        rw [Matrix.map_mul]; simp only [Matrix.mul_assoc]
      rw [matrix_rank_eq_finrank_toLin, heq, Matrix.toLin'_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hA'),
        LinearMap.finrank_range_of_inj hB', Module.finrank_fin_fun]
    have hcs : ∑ i : ι, nucNorm (P.archOp v (M i)) ≤ Real.sqrt (R : ℝ) * Real.sqrt (D : ℝ) := by
      calc ∑ i : ι, nucNorm (P.archOp v (M i))
          ≤ ∑ i : ι, Real.sqrt ((M i).rank : ℝ) * Real.sqrt (frobNormSq (P.archOp v (M i))) :=
            Finset.sum_le_sum fun i _ => by rw [← hrk_eq i]; exact nucNorm_le_sqrt_rank_frob _
        _ ≤ Real.sqrt (∑ i : ι, (Real.sqrt ((M i).rank : ℝ)) ^ 2) *
            Real.sqrt (∑ i : ι, (Real.sqrt (frobNormSq (P.archOp v (M i)))) ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
        _ ≤ Real.sqrt (R : ℝ) * Real.sqrt (D : ℝ) := by
            simp_rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _)]
            have hRcast : ∑ i : ι, ((M i).rank : ℝ) = (R : ℝ) := by dsimp only [R]; push_cast; rfl
            rw [hRcast]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfrob_le) (Real.sqrt_nonneg _)
    have hsum_eq : ∑ i : ι, nucNorm (P_nuc.archOp v (M i)) = α⁻¹ * ∑ i : ι, nucNorm (P.archOp v (M i)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [hop i, nucNorm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c), hc_sq]
    rw [hsum_eq]
    calc α⁻¹ * ∑ i : ι, nucNorm (P.archOp v (M i))
        ≤ α⁻¹ * (Real.sqrt (R : ℝ) * Real.sqrt (D : ℝ)) := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hα_pos.le)
      _ = (D : ℝ) := by
          dsimp only [α]; rw [Real.sqrt_div hRpos.le]
          have hsD : Real.sqrt (D : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
          have hsR : Real.sqrt (R : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hRpos).ne'
          field_simp [hsD, hsR]; rw [Real.sq_sqrt hDpos.le]
  have hlb := strictlyFull_nuclear_deg_diff_ge_log_D_add_one hD hstrict P_nuc hPnuc_fin hPnuc_bd
  -- Compute `deg P_nuc.metricF ⊤ - deg P_nuc.metricE ⊤ = (deg P.metricF ⊤ - deg P.metricE ⊤) + (D / 2) * log (R / D)`!
  have hdeg_diff : deg P_nuc.metricF ⊤ - deg P_nuc.metricE ⊤ =
      (deg P.metricF ⊤ - deg P.metricE ⊤) + ((D : ℝ) / 2) * Real.log ((R : ℝ) / (D : ℝ)) := by
    rw [P_nuc.deg_diff_eq, P.deg_diff_eq]
    have harch_eq : ∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P_nuc.archH v).det * (P_nuc.archG v).det‖ =
        (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P.archH v).det * (P.archG v).det‖) +
          ((D : ℝ) / 2) * Real.log ((R : ℝ) / (D : ℝ)) := by
      have hterm : ∀ v : InfinitePlace K,
          -infWeight v * Real.log ‖(P_nuc.archH v).det * (P_nuc.archG v).det‖ =
          -infWeight v * Real.log ‖(P.archH v).det * (P.archG v).det‖ +
            infWeight v * (((D : ℝ) / 2) * Real.log ((R : ℝ) / (D : ℝ))) := fun v => by
        have hdet : ‖(P_nuc.archH v).det * (P_nuc.archG v).det‖ = α⁻¹ ^ D * ‖(P.archH v).det * (P.archG v).det‖ := by
          dsimp only [P_nuc]; rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin]
          rw [show (c : ℂ) ^ D * (P.archH v).det * ((c : ℂ) ^ D * (P.archG v).det) =
              ((c ^ 2 : ℝ) : ℂ) ^ D * ((P.archH v).det * (P.archG v).det) by rw [Complex.ofReal_pow]; ring]
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c), hc_sq]
        have hp1 : 0 < α⁻¹ ^ D := pow_pos (inv_pos.mpr hα_pos) D
        have hp2 : 0 < ‖(P.archH v).det * (P.archG v).det‖ :=
          norm_pos_iff.mpr (mul_ne_zero (P.archH_unit v).ne_zero (P.archG_unit v).ne_zero)
        rw [hdet, Real.log_mul hp1.ne' hp2.ne', Real.log_pow, Real.log_inv]
        dsimp only [α]; rw [Real.log_sqrt (div_pos hRpos hDpos).le]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
    rw [harch_eq]; dsimp only [P_nuc]; ring
  linarith

open Classical in
/-- **Exact Minimum for Uniform-Rank Strictly-Full Tuples (`r_i ≡ k`, `D = k (m_nz - 1)`)**:
If every nonzero slice of a strictly full tuple `M : ι → Mat_D(K)` (`D ≥ 2`) has rank equal to the
excess `k = R - D`, let `m_nz` be the number of nonzero slices (so `D = k * (m_nz - 1)` and `2 ≤ m_nz`).
Then `k * (log m_nz - ((m_nz - 1) / 2) * log (1 + 1 / (m_nz - 1))) ≤ DB M`. -/
theorem strictlyFull_uniform_rank_k_DB_ge {D : ℕ} (hD : 2 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hstrict : IsStrictlyFull M)
    (hunif : ∀ i : ι, M i ≠ 0 → (M i).rank = (∑ j : ι, (M j).rank) - D) :
    let k : ℕ := (∑ j : ι, (M j).rank) - D
    let m_nz : ℕ := (Finset.univ.filter fun i : ι => M i ≠ 0).card
    (k : ℝ) * (Real.log (m_nz : ℝ) - (((m_nz - 1 : ℕ) : ℝ) / 2) * Real.log (1 + 1 / ((m_nz - 1 : ℕ) : ℝ))) ≤ DB M := by
  classical
  intro k m_nz
  let R : ℕ := ∑ j : ι, (M j).rank
  have hR_ge : D + 1 ≤ R := sum_rank_ge_dim_add_one hstrict hD
  have hk_pos : 1 ≤ k := by omega
  let S_nz : Finset ι := Finset.univ.filter fun i : ι => M i ≠ 0
  have hR_eq : R = m_nz * k := by
    dsimp only [R]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι => M i ≠ 0)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : ι => ¬ M i ≠ 0), (M i).rank = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hMi : M i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
        rw [hMi, matrix_rank_eq_finrank_toLin]; simp
    rw [h0, add_zero]
    calc ∑ i ∈ S_nz, (M i).rank = ∑ _i ∈ S_nz, k := Finset.sum_congr rfl fun i hi => hunif i (Finset.mem_filter.mp hi).2
      _ = m_nz * k := by simp [m_nz, S_nz]
  have hm_ge2 : 2 ≤ m_nz := by
    by_contra hlt; push Not at hlt
    have : m_nz * k ≤ 1 * k := Nat.mul_le_mul_right k (by omega)
    omega
  have hD_eq : D = (m_nz - 1) * k := by
    have : (m_nz - 1) * k + k = m_nz * k := by
      have hm1 : (m_nz - 1) + 1 = m_nz := by omega
      rw [← add_one_mul, hm1]
    omega
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkpos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m_nz : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m_nz - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- First prove the nuclear lower bound `k * log m_nz ≤ deg P_nuc.metricF ⊤ - deg P_nuc.metricE ⊤` via Gale dual `N`!
  obtain ⟨N, hrk_N, _, htrans⟩ := galeDual_nuclear_transfer hD hstrict
  have hPnuc_lb : ∀ P_nuc : AdelicPair K D, P_nuc.IsFinContractive M →
      (∀ v : InfinitePlace K, ∑ i : ι, nucNorm (P_nuc.archOp v (M i)) ≤ (D : ℝ)) →
      (k : ℝ) * Real.log (m_nz : ℝ) ≤ deg P_nuc.metricF ⊤ - deg P_nuc.metricE ⊤ := by
    intro P_nuc hfin_n hnuc_n
    obtain ⟨Pd, hPd_fin, hPd_nuc, hPd_deg⟩ := htrans P_nuc hfin_n hnuc_n
    -- For every `i ∈ S_nz`, `(N i).rank = k`, so `(N i).det ≠ 0`!
    have hN_det_ne : ∀ i ∈ S_nz, (N i).det ≠ 0 := fun i hi => by
      have hrk : (N i).rank = k := (hrk_N i).trans (hunif i (Finset.mem_filter.mp hi).2)
      have htop : LinearMap.range (Matrix.toLin' (N i)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact hrk)
      have hsurj : Function.Surjective (Matrix.toLin' (N i)) := LinearMap.range_eq_top.mp htop
      have hinj : Function.Injective (Matrix.toLin' (N i)) := LinearMap.injective_iff_surjective.mpr hsurj
      have hu : IsUnit (N i).det := isUnit_det_of_injective_toLin' hinj
      exact hu.ne_zero
    -- Let `P0 := Pd.normalizeDegZero`: `deg E0 = deg F0 = 0`, `∑_v n_v ∑_i nucNorm ≤ k * exp (x_d / k)`!
    let P0 := Pd.normalizeDegZero
    have hE0 := Pd.normalizeDegZero_degE hk_pos
    have hF0 := Pd.normalizeDegZero_degF hk_pos
    have hfin0 := Pd.normalizeDegZero_isFinContractive hPd_fin
    have hen0 := Pd.normalizeDegZero_nuc_energy_le hk_pos hPd_nuc
    -- For each `i ∈ S_nz`, `k ≤ ∑_v n_v nucNorm (P0.archOp v (N i))` by `nucNorm_det_amgm` + Jensen + product formula!
    have hslice_ge_k : ∀ i ∈ S_nz, (k : ℝ) ≤ ∑ v : InfinitePlace K, infWeight v * nucNorm (P0.archOp v (N i)) := fun i hi => by
      have hne := hN_det_ne i hi
      have harch_pos : ∀ v : InfinitePlace K, 0 < ‖(P0.archOp v (N i)).det‖ ^ ((1 : ℝ) / (k : ℝ)) := fun v => by
        refine Real.rpow_pos_of_pos (norm_pos_iff.mpr ?_) _
        unfold AdelicPair.archOp; rw [Matrix.det_mul, Matrix.det_mul, det_map_eq]
        exact mul_ne_zero (mul_ne_zero (P0.archH_unit v).ne_zero ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hne)) (P0.archG_unit v).ne_zero
      have hlog_sum : 0 ≤ ∑ v : InfinitePlace K, infWeight v * Real.log (‖(P0.archOp v (N i)).det‖ ^ ((1 : ℝ) / (k : ℝ))) := by
        have hpf := log_product_formula hne
        have hdiff0 : deg P0.metricF ⊤ - deg P0.metricE ⊤ = 0 := by rw [hF0, hE0, sub_zero]
        rw [P0.deg_diff_eq] at hdiff0
        let finTerm : ℝ := ∑ w ∈ P0.finSupp, -finWeight K *
          Real.log (match P0.finData w with
            | none => 1 | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det))
        have hdiff0' : (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P0.archH v).det * (P0.archG v).det‖) + finTerm = 0 := by
          rw [← hdiff0]; congr 1
          refine Finset.sum_congr rfl fun w _ => ?_
          cases P0.finData w <;> rfl
        have harch_eq : ∑ v : InfinitePlace K, infWeight v * Real.log ‖(P0.archOp v (N i)).det‖ =
            (∑ v : InfinitePlace K, infWeight v * Real.log (v (N i).det)) -
              ∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P0.archH v).det * (P0.archG v).det‖ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hdet : ‖(P0.archOp v (N i)).det‖ = ‖(P0.archH v).det * (P0.archG v).det‖ * v (N i).det := by
            unfold AdelicPair.archOp; rw [Matrix.det_mul, Matrix.det_mul, det_map_eq, norm_mul, norm_mul,
              InfinitePlace.norm_embedding_eq, norm_mul]; ring
          rw [hdet, Real.log_mul (norm_pos_iff.mpr (mul_ne_zero (P0.archH_unit v).ne_zero (P0.archG_unit v).ne_zero)).ne'
            (infPlace_pos_of_ne_zero v hne).ne']
          ring
        have hfin_le : ∑ᶠ w : FinitePlace K, finWeight K * Real.log (w (N i).det) ≤ finTerm := by
          dsimp only [finTerm]
          have hsupp : (Function.support fun w : FinitePlace K => finWeight K * Real.log (w (N i).det)).Finite :=
            (FinitePlace.hasFiniteMulSupport hne).subset fun w hw => fun h1 =>
              (Function.mem_support.mp hw) (by dsimp only at h1 ⊢; rw [h1, Real.log_one, mul_zero])
          let Sfin := P0.finSupp ∪ hsupp.toFinset
          rw [finsum_eq_sum_of_support_subset _ (fun w hw => Finset.mem_coe.mpr (Finset.mem_union_right _ (hsupp.mem_toFinset.mpr hw)))]
          have hpad : ∑ w ∈ P0.finSupp, -finWeight K * Real.log (match P0.finData w with
                | none => 1 | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det)) =
              ∑ w ∈ Sfin, -finWeight K * Real.log (match P0.finData w with
                | none => 1 | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det)) :=
            Finset.sum_subset Finset.subset_union_left fun w _ hw => by rw [P0.finData_none w hw, Real.log_one, mul_zero]
          rw [hpad]; refine Finset.sum_le_sum fun w _ => ?_
          have hfw := hfin0 i w
          cases hfd : P0.finData w with
          | none =>
            rw [hfd] at hfw; simp only [Real.log_one, mul_zero]
            have hle1 : w (N i).det ≤ 1 := det_le_one_of_entries_le_one (fun x y => FinitePlace.add_le w x y) hfw
            exact mul_nonpos_of_nonneg_of_nonpos (finWeight_nonneg K) (Real.log_nonpos (FinitePlace.pos_iff.mpr hne).le hle1)
          | some d =>
            rcases d with ⟨e, G, H⟩; rw [hfd] at hfw
            have hdet_le1 := det_le_one_of_entries_le_one e.nonarch hfw
            rw [Matrix.det_mul, Matrix.det_mul, det_map_eq, map_mul, map_mul, e.extends_v] at hdet_le1
            have hcontr : e.absVal (H.1.det * G.1.det) * w (N i).det ≤ 1 := by
              rw [map_mul]; linarith
            have hp1 : 0 < e.absVal (H.1.det * G.1.det) := e.absVal.pos (mul_ne_zero H.2.ne_zero G.2.ne_zero)
            have hp2 : 0 < w (N i).det := FinitePlace.pos_iff.mpr hne
            have hlog := Real.log_le_log (mul_pos hp1 hp2) hcontr
            rw [Real.log_mul hp1.ne' hp2.ne', Real.log_one] at hlog
            have := finWeight_nonneg K; nlinarith
        have h0 : 0 ≤ ∑ v : InfinitePlace K, infWeight v * Real.log ‖(P0.archOp v (N i)).det‖ := by
          linarith [hpf, hdiff0', harch_eq, hfin_le]
        have hscale : ∑ v : InfinitePlace K, infWeight v * Real.log (‖(P0.archOp v (N i)).det‖ ^ ((1 : ℝ) / (k : ℝ))) =
            ((1 : ℝ) / (k : ℝ)) * ∑ v : InfinitePlace K, infWeight v * Real.log ‖(P0.archOp v (N i)).det‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          rw [Real.log_rpow (norm_pos_iff.mpr (by
            unfold AdelicPair.archOp; rw [Matrix.det_mul, Matrix.det_mul, det_map_eq]
            exact mul_ne_zero (mul_ne_zero (P0.archH_unit v).ne_zero ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hne)) (P0.archG_unit v).ne_zero))]; ring
        rw [hscale]; exact mul_nonneg (by positivity) h0
      have hj := weighted_jensen_log Finset.univ infWeight (fun v => ‖(P0.archOp v (N i)).det‖ ^ ((1 : ℝ) / (k : ℝ)))
        (fun v _ => infWeight_nonneg v) (sum_infWeight_eq_one K) (fun v _ => harch_pos v)
      have hsum_pos : 0 < ∑ v : InfinitePlace K, infWeight v * ‖(P0.archOp v (N i)).det‖ ^ ((1 : ℝ) / (k : ℝ)) := by
        have h1' : 0 < (1 : ℝ) := one_pos; rw [← sum_infWeight_eq_one K] at h1'
        obtain ⟨v0, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1'.ne'
        exact Finset.sum_pos' (fun v _ => mul_nonneg (infWeight_nonneg v) (harch_pos v).le)
          ⟨v0, Finset.mem_univ v0, mul_pos (infWeight_pos v0) (harch_pos v0)⟩
      have hge1 : 1 ≤ ∑ v : InfinitePlace K, infWeight v * ‖(P0.archOp v (N i)).det‖ ^ ((1 : ℝ) / (k : ℝ)) := by
        calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
          _ ≤ Real.exp (∑ v : InfinitePlace K, infWeight v * Real.log (‖(P0.archOp v (N i)).det‖ ^ ((1 : ℝ) / (k : ℝ)))) :=
              Real.exp_le_exp.mpr hlog_sum
          _ ≤ Real.exp (Real.log (∑ v : InfinitePlace K, infWeight v * ‖(P0.archOp v (N i)).det‖ ^ ((1 : ℝ) / (k : ℝ)))) :=
              Real.exp_le_exp.mpr hj
          _ = _ := Real.exp_log hsum_pos
      calc (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
        _ ≤ (k : ℝ) * ∑ v : InfinitePlace K, infWeight v * ‖(P0.archOp v (N i)).det‖ ^ ((1 : ℝ) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hge1 hkpos_r.le
        _ = ∑ v : InfinitePlace K, infWeight v * ((k : ℝ) * ‖(P0.archOp v (N i)).det‖ ^ ((1 : ℝ) / (k : ℝ))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
        _ ≤ ∑ v : InfinitePlace K, infWeight v * nucNorm (P0.archOp v (N i)) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (nucNorm_det_amgm hk_pos _) (infWeight_nonneg v)
    have hsum_ge : (m_nz : ℝ) * (k : ℝ) ≤ ∑ v : InfinitePlace K, infWeight v * ∑ i : ι, nucNorm (P0.archOp v (N i)) := by
      have hL : (m_nz : ℝ) * (k : ℝ) = ∑ _i ∈ S_nz, (k : ℝ) := by simp [m_nz, S_nz]
      have hR : ∑ v : InfinitePlace K, infWeight v * ∑ i : ι, nucNorm (P0.archOp v (N i)) =
          ∑ i : ι, ∑ v : InfinitePlace K, infWeight v * nucNorm (P0.archOp v (N i)) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hL, hR]
      refine (Finset.sum_le_sum fun i hi => hslice_ge_k i hi).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
        Finset.sum_nonneg fun v _ => mul_nonneg (infWeight_nonneg v) (nucNorm_nonneg _)
    have htot := hsum_ge.trans hen0
    have hmul_le : (m_nz : ℝ) ≤ Real.exp ((deg Pd.metricF ⊤ - deg Pd.metricE ⊤) / (k : ℝ)) := by
      have : (k : ℝ) * (m_nz : ℝ) ≤ (k : ℝ) * Real.exp ((deg Pd.metricF ⊤ - deg Pd.metricE ⊤) / (k : ℝ)) := by linarith
      exact le_of_mul_le_mul_left this hkpos_r
    have hlog := Real.log_le_log hm_pos hmul_le
    rw [Real.log_exp, le_div_iff₀ hkpos_r] at hlog
    linarith [hPd_deg]
  -- Now pass from balanced Frobenius `P` to `P_nuc` (identically to `strictlyFull_DB_ge_log_D_sub`)!
  refine DB_ge_of_balanced_pair_bound (by omega : 1 ≤ D) hstrict.1 fun P hfin hvert _ => ?_
  let α : ℝ := Real.sqrt ((R : ℝ) / (D : ℝ))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hRpos hDpos)
  let c : ℝ := (Real.sqrt α)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hα_pos)
  have hc_sq : c ^ 2 = α⁻¹ := by dsimp only [c]; rw [inv_pow, Real.sq_sqrt hα_pos.le]
  let P_nuc : AdelicPair K D :=
    { archG := fun v => (c : ℂ) • P.archG v
      archH := fun v => (c : ℂ) • P.archH v
      archG_unit := fun v => by
        rw [Matrix.det_smul, Fintype.card_fin]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero D (Complex.ofReal_ne_zero.mpr hc_pos.ne')) (P.archG_unit v).ne_zero)
      archH_unit := fun v => by
        rw [Matrix.det_smul, Fintype.card_fin]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero D (Complex.ofReal_ne_zero.mpr hc_pos.ne')) (P.archH_unit v).ne_zero)
      finSupp := P.finSupp
      finData := P.finData
      finData_none := P.finData_none }
  have hPnuc_bd : ∀ v : InfinitePlace K, ∑ i : ι, nucNorm (P_nuc.archOp v (M i)) ≤ (D : ℝ) := fun v => by
    have hop : ∀ i : ι, P_nuc.archOp v (M i) = ((c ^ 2 : ℝ) : ℂ) • P.archOp v (M i) := fun i => by
      dsimp only [AdelicPair.archOp, P_nuc]
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Complex.ofReal_pow]
    have hfrob_le : ∑ i : ι, frobNormSq (P.archOp v (M i)) ≤ (D : ℝ) := by
      have htr : ∑ i : ι, frobNormSq (P.archOp v (M i)) =
          ∑ r : Fin D, (star (Pi.single r (1 : ℂ)) ⬝ᵥ
            (∑ i : ι, (P.archOp v (M i))ᴴ * P.archOp v (M i)) *ᵥ Pi.single r (1 : ℂ)).re := by
        simp_rw [frobNormSq_eq_trace_re, ← Complex.re_sum, ← Matrix.trace_sum, Matrix.trace, Complex.re_sum]
        refine Finset.sum_congr rfl fun r _ => ?_; congr 1
        simp only [Matrix.diag_apply, Matrix.mulVec_single_one, dotProduct, Pi.star_apply, Pi.single_apply]
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hs; simp [hs]
        · intro hm; exact absurd (Finset.mem_univ r) hm
      rw [htr]
      calc ∑ r : Fin D, (star (Pi.single r (1 : ℂ)) ⬝ᵥ
              (∑ i : ι, (P.archOp v (M i))ᴴ * P.archOp v (M i)) *ᵥ Pi.single r (1 : ℂ)).re
          ≤ ∑ r : Fin D, (star (Pi.single r (1 : ℂ)) ⬝ᵥ Pi.single r (1 : ℂ)).re :=
            Finset.sum_le_sum fun r _ => hvert v (Pi.single r 1)
        _ = (D : ℝ) := by
            have h1 : ∀ r : Fin D, (star (Pi.single r (1 : ℂ)) ⬝ᵥ Pi.single r (1 : ℂ)).re = 1 := fun r => by
              rw [re_dotProduct_star_self, Finset.sum_eq_single r]
              · simp
              · intro s _ hs; simp [Pi.single_apply, hs]
              · intro hm; exact absurd (Finset.mem_univ r) hm
            simp [h1]
    have hrk_eq : ∀ i : ι, (P.archOp v (M i)).rank = (M i).rank := fun i => by
      obtain ⟨Bi, Ai, hfac, hBi, hAi⟩ := exists_full_rank_factorization (M i)
      have hB' : Function.Injective (Matrix.toLin' (P.archH v * Bi.map v.embedding)) := by
        rw [Matrix.toLin'_mul]; exact (mulVec_injective_of_isUnit_det (P.archH_unit v)).comp (injective_toLin_map v.embedding hBi)
      have hA' : Function.Surjective (Matrix.toLin' (Ai.map v.embedding * P.archG v)) := by
        obtain ⟨AR_lin, hAR_lin⟩ := LinearMap.exists_rightInverse_of_surjective (Matrix.toLin' Ai) (LinearMap.range_eq_top.mpr hAi)
        let AR : Matrix (Fin D) (Fin (M i).rank) K := LinearMap.toMatrix' AR_lin
        have hAR : Ai * AR = 1 := Matrix.toLin'.injective (by rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hAR_lin, Matrix.toLin'_one])
        have hAi_s : Function.Surjective (Matrix.toLin' (Ai.map v.embedding)) := fun y =>
          ⟨AR.map v.embedding *ᵥ y, by rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, hAR,
            Matrix.map_one v.embedding (map_zero _) (map_one _), Matrix.one_mulVec]⟩
        rw [Matrix.toLin'_mul]; exact hAi_s.comp (mulVec_surjective_of_isUnit_det (P.archG_unit v))
      have heq : P.archOp v (M i) = (P.archH v * Bi.map v.embedding) * (Ai.map v.embedding * P.archG v) := by
        unfold AdelicPair.archOp; conv_lhs => rw [hfac]
        rw [Matrix.map_mul]; simp only [Matrix.mul_assoc]
      rw [matrix_rank_eq_finrank_toLin, heq, Matrix.toLin'_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hA'),
        LinearMap.finrank_range_of_inj hB', Module.finrank_fin_fun]
    have hcs : ∑ i : ι, nucNorm (P.archOp v (M i)) ≤ Real.sqrt (R : ℝ) * Real.sqrt (D : ℝ) := by
      calc ∑ i : ι, nucNorm (P.archOp v (M i))
          ≤ ∑ i : ι, Real.sqrt ((M i).rank : ℝ) * Real.sqrt (frobNormSq (P.archOp v (M i))) :=
            Finset.sum_le_sum fun i _ => by rw [← hrk_eq i]; exact nucNorm_le_sqrt_rank_frob _
        _ ≤ Real.sqrt (∑ i : ι, (Real.sqrt ((M i).rank : ℝ)) ^ 2) *
            Real.sqrt (∑ i : ι, (Real.sqrt (frobNormSq (P.archOp v (M i)))) ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
        _ ≤ Real.sqrt (R : ℝ) * Real.sqrt (D : ℝ) := by
            simp_rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _)]
            have hRcast : ∑ i : ι, ((M i).rank : ℝ) = (R : ℝ) := by dsimp only [R]; push_cast; rfl
            rw [hRcast]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfrob_le) (Real.sqrt_nonneg _)
    have hsum_eq : ∑ i : ι, nucNorm (P_nuc.archOp v (M i)) = α⁻¹ * ∑ i : ι, nucNorm (P.archOp v (M i)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [hop i, nucNorm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c), hc_sq]
    rw [hsum_eq]
    calc α⁻¹ * ∑ i : ι, nucNorm (P.archOp v (M i))
        ≤ α⁻¹ * (Real.sqrt (R : ℝ) * Real.sqrt (D : ℝ)) := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hα_pos.le)
      _ = (D : ℝ) := by
          dsimp only [α]; rw [Real.sqrt_div hRpos.le]
          have hsD : Real.sqrt (D : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
          have hsR : Real.sqrt (R : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hRpos).ne'
          field_simp [hsD, hsR]; rw [Real.sq_sqrt hDpos.le]
  have hlb := hPnuc_lb P_nuc hfin hPnuc_bd
  have hdeg_diff : deg P_nuc.metricF ⊤ - deg P_nuc.metricE ⊤ =
      (deg P.metricF ⊤ - deg P.metricE ⊤) + ((D : ℝ) / 2) * Real.log ((R : ℝ) / (D : ℝ)) := by
    rw [P_nuc.deg_diff_eq, P.deg_diff_eq]
    have harch_eq : ∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P_nuc.archH v).det * (P_nuc.archG v).det‖ =
        (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(P.archH v).det * (P.archG v).det‖) +
          ((D : ℝ) / 2) * Real.log ((R : ℝ) / (D : ℝ)) := by
      have hterm : ∀ v : InfinitePlace K,
          -infWeight v * Real.log ‖(P_nuc.archH v).det * (P_nuc.archG v).det‖ =
          -infWeight v * Real.log ‖(P.archH v).det * (P.archG v).det‖ +
            infWeight v * (((D : ℝ) / 2) * Real.log ((R : ℝ) / (D : ℝ))) := fun v => by
        have hdet : ‖(P_nuc.archH v).det * (P_nuc.archG v).det‖ = α⁻¹ ^ D * ‖(P.archH v).det * (P.archG v).det‖ := by
          dsimp only [P_nuc]; rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin]
          rw [show (c : ℂ) ^ D * (P.archH v).det * ((c : ℂ) ^ D * (P.archG v).det) =
              ((c ^ 2 : ℝ) : ℂ) ^ D * ((P.archH v).det * (P.archG v).det) by rw [Complex.ofReal_pow]; ring]
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c), hc_sq]
        have hp1 : 0 < α⁻¹ ^ D := pow_pos (inv_pos.mpr hα_pos) D
        have hp2 : 0 < ‖(P.archH v).det * (P.archG v).det‖ :=
          norm_pos_iff.mpr (mul_ne_zero (P.archH_unit v).ne_zero (P.archG_unit v).ne_zero)
        rw [hdet, Real.log_mul hp1.ne' hp2.ne', Real.log_pow, Real.log_inv]
        dsimp only [α]; rw [Real.log_sqrt (div_pos hRpos hDpos).le]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
    rw [harch_eq]; dsimp only [P_nuc]; ring
  have hRD_eq : (R : ℝ) / (D : ℝ) = 1 + 1 / ((m_nz - 1 : ℕ) : ℝ) := by
    have hR_c : (R : ℝ) = (m_nz : ℝ) * (k : ℝ) := by exact_mod_cast hR_eq
    have hD_c : (D : ℝ) = ((m_nz - 1 : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hD_eq
    have hm_c : (m_nz : ℝ) = ((m_nz - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show m_nz = (m_nz - 1) + 1 by omega)
    rw [hR_c, hD_c, hm_c]; field_simp [hkpos_r.ne', hm1_pos.ne']
  have hD_cast : (D : ℝ) = ((m_nz - 1 : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast hD_eq
  rw [hRD_eq, hD_cast] at hdeg_diff
  linarith

end GaleDuality

end SharpOperatorGap
