import Mathlib.Tactic
import SharpOperatorGap.RealInequalities
import SharpOperatorGap.Algebraic
import SharpOperatorGap.NonArchMetric
import SharpOperatorGap.ArchMetric
import SharpOperatorGap.AdelicBundle
import SharpOperatorGap.SlopeProof
import SharpOperatorGap.MainTheorem

/-!
# Sharp Witnesses, Singular Minimum Witness, and Core Structural Lemmas (Theorems C & D)

This file formalizes:
1. **Exact sharpness of Theorem A in EVERY dimension `D ≥ 1` over EVERY number field `K`**:
   `sharpWitnessA hD : Fin 2 → Matrix (Fin D) (Fin D) K` (`M 0 = I_D`, `M 1 = E_{00}`) satisfies
   `IsFull`, `¬ SatisfiesF`, and **`DB (sharpWitnessA hD) = (Real.log 2) / 2`**.
2. **Exact sharpness of Theorem C (singular pencils) over EVERY number field `K`**:
   `skew3 : Fin 3 → Matrix (Fin 3) (Fin 3) K` (`E_{01}-E_{10}`, `E_{02}-E_{20}`, `E_{12}-E_{21}`)
   satisfies `IsStrictlyFull`, `∀ z, (∑ i, z i • skew3 i).det = 0` (identically singular pencil),
   `qArch v skew3 = √2` at every infinite place `v`, `qFin w skew3 = 1` at every finite place `w`
   (certified via the unimodular `6 × 6` blow-up `S_0 ⊗ U_0 + S_1 ⊗ U_1 + S_2 ⊗ U_2`), and
   **`DB skew3 = (3 / 2) * Real.log 2`**.
3. **Core analytic & combinatorial lemmas of Proof 2 and Theorems C & D**:
   - `binary_pencil_subset_prod_le` and `binary_pencil_subset_sum_sq_le` (the binary extremal-subset inequalities
     underlying Theorem D: `r_k r_l ≤ 2^{-|k-l|} h^d` and `r_k^2 + r_l^2 ≤ h^d`),
   - `sidon_no_four_cycle` (`3^a + 3^c = 3^b + 3^d → (a = b ∧ c = d) ∨ (a = d ∧ c = b)`),
   - `bipartite_forest_has_leaf` (rank-nullity proof of the terminal forest leaf contradiction
     in Proof 2),
   - `bipartite_girth6_circulation_l1_ge_six` (exact 6-block proof that every real circulation `f`
     with `f(u₀, v₀) ≥ 1` on a 4-cycle-free bipartite graph has `∑ |f| ≥ 6`, giving `2 DB ≥ 3 log 2`
     in Theorem C),
   - `free_lift_counterexample_1d` (for `(N, 1)` with `N ≥ 2`, `DB = (1/2) log(N^2 + 1)` while the
     archimedean free-lift deficit `log(1 + 1/N^2)` is `< (log 2)/2` and tends to `0`).
-/

namespace SharpOperatorGap

open Matrix Finset NumberField
open scoped ComplexOrder

section UpperTriInv

variable {K : Type*} [Field K] {D : ℕ}

/-- Determinant of an upper-triangular matrix equals the product of its diagonal entries. -/
lemma det_of_isUpperTri {A : Matrix (Fin D) (Fin D) K} (hA : IsUpperTri A) :
    A.det = ∏ i : Fin D, A i i := by
  have hbt : A.BlockTriangular id := fun i j hij => hA i j hij
  exact Matrix.det_of_upperTriangular hbt

/-- The inverse of an invertible upper-triangular matrix is upper-triangular. -/
lemma isUpperTri_nonsing_inv {A : Matrix (Fin D) (Fin D) K} (hA : IsUpperTri A)
    (hu : IsUnit A.det) : IsUpperTri A⁻¹ := by
  -- Show by induction on `k` that `A⁻¹` preserves `V_k = {v | ∀ i, k ≤ i.1 → v i = 0}`!
  intro r c hcr
  -- Equivalently, prove `∀ n, ∀ r c : Fin D, r.1 - c.1 = n → c < r → A⁻¹ r c = 0` or induct on `c.1` / `r.1`!
  -- Actually: induct downward on `r.1` (from `D - 1` down to `0`)!
  -- Look at `(A * A⁻¹) r c = 0` (since `r ≠ c`):
  -- `0 = ∑ k, A r k * A⁻¹ k c = A r r * A⁻¹ r c + ∑_{k > r} A r k * A⁻¹ k c` (since `A r k = 0` for `k < r`!).
  have hdiag_ne : ∀ i : Fin D, A i i ≠ 0 := by
    have hprod : (∏ i : Fin D, A i i) ≠ 0 := by rw [← det_of_isUpperTri hA]; exact hu.ne_zero
    exact fun i => (Finset.prod_ne_zero_iff.mp hprod) i (Finset.mem_univ i)
  have haux : ∀ m : ℕ, ∀ r c : Fin D, D - 1 - r.1 = m → c < r → A⁻¹ r c = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro r c hm hcr
      have hne : r ≠ c := ne_of_gt hcr
      have hmul : (A * A⁻¹) r c = 0 := by
        rw [Matrix.mul_nonsing_inv A hu, Matrix.one_apply, if_neg hne]
      rw [Matrix.mul_apply] at hmul
      have hsplit : ∑ k : Fin D, A r k * A⁻¹ k c = A r r * A⁻¹ r c := by
        rw [Finset.sum_eq_single r]
        · intro k _ hkr
          rcases lt_or_gt_of_ne hkr with hlt | hgt
          · rw [hA r k hlt, zero_mul]
          · have hck : c < k := lt_trans hcr hgt
            have hlt_m : D - 1 - k.1 < m := by omega
            rw [ih (D - 1 - k.1) hlt_m k c rfl hck, mul_zero]
        · intro h; exact absurd (Finset.mem_univ r) h
      rw [hsplit] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (hdiag_ne r)
  exact haux (D - 1 - r.1) r c rfl hcr

end UpperTriInv

section SharpWitnessA

variable {K : Type} [Field K] [NumberField K]

/-- Sharp Theorem A witness in dimension `D ≥ 1`: `M 0 = I_D`, `M 1 = E_{00}`. -/
def sharpWitnessA {D : ℕ} (hD : 1 ≤ D) : Fin 2 → Matrix (Fin D) (Fin D) K
  | 0 => 1
  | 1 => Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1

lemma sharpWitnessA_isFull {D : ℕ} (hD : 1 ≤ D) :
    IsFull (sharpWitnessA (K := K) hD) := by
  intro U
  have hle : U ≤ imageSpan (sharpWitnessA (K := K) hD) U := by
    calc U = Submodule.map (Matrix.toLin' (1 : Matrix (Fin D) (Fin D) K)) U := by
            ext v; simp [Matrix.toLin'_apply]
      _ = Submodule.map (Matrix.toLin' (sharpWitnessA (K := K) hD 0)) U := rfl
      _ ≤ imageSpan (sharpWitnessA (K := K) hD) U :=
            le_iSup (fun i => Submodule.map (Matrix.toLin' (sharpWitnessA (K := K) hD i)) U) (0 : Fin 2)
  exact Submodule.finrank_mono hle

lemma sharpWitnessA_not_satisfiesF {D : ℕ} (hD : 1 ≤ D) :
    ¬ SatisfiesF (sharpWitnessA (K := K) hD) := by
  rintro ⟨P, Q, hP, hQ, htri, hdiag⟩
  -- `A := P * M 0 * Q = P * Q` is invertible upper triangular, so all diagonal entries of `A` are nonzero.
  let A : Matrix (Fin D) (Fin D) K := P * sharpWitnessA (K := K) hD 0 * Q
  have hA_eq : A = P * Q := by simp [A, sharpWitnessA]
  have hA_unit : IsUnit A.det := by rw [hA_eq, Matrix.det_mul]; exact hP.mul hQ
  have hA_tri : IsUpperTri A := htri 0
  have hA_diag_ne : ∀ r : Fin D, A r r ≠ 0 := by
    have hprod : (∏ r : Fin D, A r r) ≠ 0 := by rw [← det_of_isUpperTri hA_tri]; exact hA_unit.ne_zero
    exact fun r => (Finset.prod_ne_zero_iff.mp hprod) r (Finset.mem_univ r)
  -- By uniqueness of the nonzero diagonal label in `(F)`, `B := P * M 1 * Q` has ZERO diagonal!
  let B : Matrix (Fin D) (Fin D) K := P * sharpWitnessA (K := K) hD 1 * Q
  have hB_tri : IsUpperTri B := htri 1
  have hB_diag_zero : ∀ r : Fin D, B r r = 0 := by
    intro r
    obtain ⟨i₀, hi₀_ne, hi₀_uniq⟩ := hdiag r
    have h0_eq : (0 : Fin 2) = i₀ := hi₀_uniq 0 (hA_diag_ne r)
    by_contra hne
    have h1_eq : (1 : Fin 2) = i₀ := hi₀_uniq 1 hne
    have : (0 : Fin 2) = 1 := h0_eq.trans h1_eq.symm
    exact absurd this (by decide)
  -- `A⁻¹ * B = Q⁻¹ * E_{00} * Q` is upper triangular with zero diagonal, so its trace is `0`!
  have hAinv_tri : IsUpperTri A⁻¹ := isUpperTri_nonsing_inv hA_tri hA_unit
  have htr0 : (A⁻¹ * B).trace = 0 := by
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Matrix.diag_apply, mul_diag_of_isUpperTri hAinv_tri hB_tri r, hB_diag_zero r, mul_zero]
  -- On the other hand, `A⁻¹ * B = Q⁻¹ * (M 1) * Q`, whose trace equals `trace (M 1) = 1`!
  have hAB_conj : A⁻¹ * B = Q⁻¹ * sharpWitnessA (K := K) hD 1 * Q := by
    have hAinv_eq : A⁻¹ = Q⁻¹ * P⁻¹ := by
      rw [hA_eq, Matrix.mul_inv_rev]
    calc A⁻¹ * B = (Q⁻¹ * P⁻¹) * (P * sharpWitnessA (K := K) hD 1 * Q) := by rw [hAinv_eq]
      _ = Q⁻¹ * (P⁻¹ * P) * sharpWitnessA (K := K) hD 1 * Q := by simp only [Matrix.mul_assoc]
      _ = Q⁻¹ * sharpWitnessA (K := K) hD 1 * Q := by rw [Matrix.nonsing_inv_mul P hP, Matrix.mul_one]
  have htr1 : (A⁻¹ * B).trace = 1 := by
    rw [hAB_conj, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv Q hQ, Matrix.one_mul]
    rw [Matrix.trace]
    let z0 : Fin D := ⟨0, by omega⟩
    rw [Finset.sum_eq_single z0]
    · simp [sharpWitnessA, Matrix.single, z0]
    · intro r _ hne
      simp [sharpWitnessA, Matrix.single]
      exact Ne.symm hne
    · intro h; exact absurd (Finset.mem_univ z0) h
  rw [htr0] at htr1
  exact zero_ne_one htr1

/-- **Sharpness of Theorem A**: for EVERY number field `K` and EVERY dimension `D ≥ 1`,
`DB (sharpWitnessA hD) = (Real.log 2) / 2`! -/
theorem sharpWitnessA_DB_eq {D : ℕ} (hD : 1 ≤ D) :
    DB (sharpWitnessA (K := K) hD) = (Real.log 2) / 2 := by
  let M := sharpWitnessA (K := K) hD
  have hfull := sharpWitnessA_isFull (K := K) hD
  have hnotF := sharpWitnessA_not_satisfiesF (K := K) hD
  have hlb : (Real.log 2) / 2 ≤ DB M := (sharp_operator_capacity_gap hD hfull).2 hnotF
  apply le_antisymm _ hlb
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  let z0 : Fin D := ⟨0, by omega⟩
  -- Step 1: At every finite place `w`, all entries of `M` are `0` or `1`, so `qFin w M ≤ 1`.
  have hfin_le1 : ∀ w : FinitePlace K, qFin w M ≤ 1 := by
    intro w
    have hnotbad : w ∉ badEntryPlaces M := by
      intro hmem
      unfold badEntryPlaces at hmem
      rw [Set.Finite.mem_toFinset] at hmem
      rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp hi with ⟨p, hp⟩
      rcases Set.mem_iUnion.mp hp with ⟨q, hgt⟩
      change 1 < w (M i p q) at hgt
      fin_cases i
      · simp only [M, sharpWitnessA, Matrix.one_apply] at hgt
        split_ifs at hgt <;> simp at hgt <;> linarith
      · simp only [M, sharpWitnessA, Matrix.single, Matrix.of_apply] at hgt
        split_ifs at hgt <;> simp at hgt <;> linarith
    exact qFin_le_one_of_not_mem_badEntryPlaces M hnotbad
  have hfin_sum_le0 : ∑' w : FinitePlace K, finWeight K * Real.log (qFin w M) ≤ 0 := by
    have hle : ∀ w : FinitePlace K, finWeight K * Real.log (qFin w M) ≤ 0 := fun w =>
      mul_nonpos_of_nonneg_of_nonpos (finWeight_nonneg K)
        (Real.log_nonpos (qFin_pos hD hfull w).le (hfin_le1 w))
    have h0 : ∑' w : FinitePlace K, (0 : ℝ) = 0 := tsum_zero
    rw [← h0]
    exact (summable_finWeight_log_qFin hD hfull).tsum_le_tsum hle summable_zero
  -- Step 2: At every infinite place `v`, test `H = diag(1, √2, ..., √2)` and `G = 1`!
  have harch_le : ∀ v : InfinitePlace K, qArch v M ≤ (2 : ℝ) ^ ((1 : ℝ) / (2 * (D : ℝ))) := by
    intro v
    let H : Matrix (Fin D) (Fin D) ℂ :=
      Matrix.diagonal fun p : Fin D => if p = z0 then (1 : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)
    have hH_unit : IsUnit H.det := by
      rw [Matrix.det_diagonal]
      refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p _ => ?_)
      split_ifs
      · exact one_ne_zero
      · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
    have hG_unit : IsUnit (1 : Matrix (Fin D) (Fin D) ℂ).det := by rw [Matrix.det_one]; exact isUnit_one
    have hq := qArch_le v M hH_unit hG_unit
    unfold archObj at hq
    -- Compute `∑ i, frobNormSq (H * M_i * 1) = 2 * D`!
    have hM0_map : (M 0).map v.embedding = (1 : Matrix (Fin D) (Fin D) ℂ) := by
      ext p q; simp [M, sharpWitnessA, Matrix.one_apply]
    have hM1_map : (M 1).map v.embedding = Matrix.single z0 z0 (1 : ℂ) := by
      ext p q; simp [M, sharpWitnessA, Matrix.single, z0]
    have hfrob0 : frobNormSq (H * (M 0).map v.embedding * 1) = (2 * (D : ℝ) - 1) := by
      rw [hM0_map, Matrix.mul_one, Matrix.mul_one]
      unfold frobNormSq
      have hdiag : ∀ p : Fin D, ∑ q : Fin D, ‖H p q‖ ^ 2 = if p = z0 then 1 else 2 := fun p => by
        rw [Finset.sum_eq_single p]
        · dsimp only [H]; rw [Matrix.diagonal_apply_eq]
          split_ifs
          · simp
          · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two]
        · intro q _ hne; dsimp only [H]; rw [Matrix.diagonal_apply_ne _ (Ne.symm hne), norm_zero, zero_pow (by norm_num)]
        · intro h; exact absurd (Finset.mem_univ p) h
      simp_rw [hdiag]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      simp only [↓reduceIte]
      have herase : ∑ p ∈ Finset.univ.erase z0, (if p = z0 then (1 : ℝ) else 2) = 2 * ((D : ℝ) - 1) := by
        have h1 : ∑ p ∈ Finset.univ.erase z0, (if p = z0 then (1 : ℝ) else 2) =
            ∑ _ ∈ Finset.univ.erase z0, (2 : ℝ) :=
          Finset.sum_congr rfl fun p hp => if_neg (Finset.mem_erase.mp hp).1
        rw [h1, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ z0),
            Finset.card_univ, Fintype.card_fin]
        have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := Nat.cast_sub hD
        rw [hcast]; ring
      rw [herase]; ring
    have hfrob1 : frobNormSq (H * (M 1).map v.embedding * 1) = 1 := by
      rw [hM1_map, Matrix.mul_one]
      have hprod : H * Matrix.single z0 z0 (1 : ℂ) = Matrix.single z0 z0 (1 : ℂ) := by
        ext p q
        simp only [H, Matrix.diagonal_mul, Matrix.single]
        by_cases hp : p = z0
        · subst hp; simp
        · simp [hp, Ne.symm hp]
      rw [hprod]
      unfold frobNormSq
      rw [Finset.sum_eq_single z0]
      · rw [Finset.sum_eq_single z0]
        · simp [Matrix.single]
        · intro q _ hq; simp [Matrix.single, Ne.symm hq]
        · intro h; exact absurd (Finset.mem_univ z0) h
      · intro p _ hp
        exact Finset.sum_eq_zero fun q _ => by simp [Matrix.single, Ne.symm hp]
      · intro h; exact absurd (Finset.mem_univ z0) h
    have hfrob_tot : ∑ i : Fin 2, frobNormSq (H * (M i).map v.embedding * 1) = 2 * (D : ℝ) := by
      rw [Fin.sum_univ_two, hfrob0, hfrob1]; ring
    -- Compute `‖H.det * 1.det‖ = (√2) ^ (D - 1)`!
    have hdet : ‖H.det * (1 : Matrix (Fin D) (Fin D) ℂ).det‖ = (Real.sqrt 2) ^ (D - 1) := by
      rw [Matrix.det_one, mul_one, Matrix.det_diagonal, norm_prod]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z0)]
      simp only [↓reduceIte, norm_one, one_mul]
      have herase : ∏ p ∈ Finset.univ.erase z0, ‖if p = z0 then (1 : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)‖ =
          ∏ _ ∈ Finset.univ.erase z0, Real.sqrt 2 := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [if_neg (Finset.mem_erase.mp hp).1, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ z0),
          Finset.card_univ, Fintype.card_fin]
    -- Combine: `√(2D / D) * ((√2)^(D - 1))^(-1/D) = 2^(1/(2D))`!
    have hobj_eq : Real.sqrt ((∑ i : Fin 2, frobNormSq (H * (M i).map v.embedding * 1)) / (D : ℝ)) *
        ‖H.det * (1 : Matrix (Fin D) (Fin D) ℂ).det‖ ^ (-(1 : ℝ) / (D : ℝ)) =
        (2 : ℝ) ^ ((1 : ℝ) / (2 * (D : ℝ))) := by
      rw [hfrob_tot, mul_div_cancel_right₀ _ hDpos.ne', hdet]
      have hrt2 : Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 2
      rw [hrt2, ← Real.rpow_natCast _ (D - 1), ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      congr 1
      have hcast : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := Nat.cast_sub hD
      rw [hcast]
      field_simp [hDpos.ne']
      ring
    rwa [hobj_eq] at hq
  -- Step 3: Sum over all infinite places!
  unfold DB
  have harch_sum : ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M) ≤
      (1 / (2 * (D : ℝ))) * Real.log 2 := by
    have h1 : ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M) ≤
        ∑ v : InfinitePlace K, infWeight v * ((1 / (2 * (D : ℝ))) * Real.log 2) := by
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (infWeight_nonneg v)
      have hlog := Real.log_le_log (qArch_pos hD hfull v) (harch_le v)
      rwa [Real.log_rpow two_pos] at hlog
    rw [← Finset.sum_mul, sum_infWeight_eq_one, one_mul] at h1
    exact h1
  have hmul := mul_le_mul_of_nonneg_left (add_le_add harch_sum hfin_sum_le0) hDpos.le
  have hR : (D : ℝ) * ((1 / (2 * (D : ℝ))) * Real.log 2 + 0) = (Real.log 2) / 2 := by
    field_simp [hDpos.ne']; ring
  linarith

end SharpWitnessA

section Skew3Witness

variable {K : Type} [Field K] [NumberField K]

/-- The `3 × 3` skew-symmetric triple `(E_{01}-E_{10}, E_{02}-E_{20}, E_{12}-E_{21})`. -/
def skew3 {R : Type*} [Ring R] : Fin 3 → Matrix (Fin 3) (Fin 3) R
  | 0 => Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]
  | 1 => Matrix.of ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]]
  | 2 => Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]]

/-- Every linear combination of `skew3` has zero determinant (identically singular pencil). -/
theorem skew3_singular_pencil {R : Type*} [CommRing R] (z : Fin 3 → R) :
    (∑ i : Fin 3, z i • skew3 (R := R) i).det = 0 := by
  rw [Matrix.det_fin_three]
  simp [Fin.sum_univ_three, skew3]
  ring

/-- `skew3` is strictly full over any field `K` (of any characteristic). -/
theorem skew3_isStrictlyFull {F : Type*} [Field F] : IsStrictlyFull (skew3 (R := F)) := by
  -- First show `∀ x ≠ 0, 2 ≤ finrank (imageSpan skew3 (span {x}))`!
  have hdim1 : ∀ x : Fin 3 → F, x ≠ 0 →
      2 ≤ Module.finrank F (imageSpan (skew3 (R := F)) (Submodule.span F {x})) := by
    intro x hx
    -- Pick two slices whose images on `x` are linearly independent!
    have hex : ∃ i j : Fin 3, LinearIndependent F ![skew3 (R := F) i *ᵥ x, skew3 (R := F) j *ᵥ x] := by
      by_cases hx0 : x 0 ≠ 0
      · refine ⟨0, 1, Fintype.linearIndependent_iff.mpr fun g hg => ?_⟩
        have h1 := congrFun hg 1
        have h2 := congrFun hg 2
        simp [Fin.sum_univ_two, skew3, dotProduct, Fin.sum_univ_three] at h1 h2
        intro k; fin_cases k
        · exact h1.resolve_right hx0
        · exact h2.resolve_right hx0
      · by_cases hx1 : x 1 ≠ 0
        · refine ⟨0, 2, Fintype.linearIndependent_iff.mpr fun g hg => ?_⟩
          have h0 := congrFun hg 0
          have h2 := congrFun hg 2
          simp [Fin.sum_univ_two, skew3, dotProduct, Fin.sum_univ_three] at h0 h2
          intro k; fin_cases k
          · exact h0.resolve_right hx1
          · exact h2.resolve_right hx1
        · push Not at hx0 hx1
          have hx2 : x 2 ≠ 0 := by
            intro h2; apply hx; ext k; fin_cases k <;> assumption
          refine ⟨1, 2, Fintype.linearIndependent_iff.mpr fun g hg => ?_⟩
          have h0 := congrFun hg 0
          have h1 := congrFun hg 1
          simp [Fin.sum_univ_two, skew3, dotProduct, Fin.sum_univ_three] at h0 h1
          intro k; fin_cases k
          · exact h0.resolve_right hx2
          · exact h1.resolve_right hx2
    obtain ⟨i, j, hli⟩ := hex
    have hmem : ∀ k : Fin 2, (![skew3 (R := F) i *ᵥ x, skew3 (R := F) j *ᵥ x] k) ∈
        imageSpan (skew3 (R := F)) (Submodule.span F {x}) := by
      intro k; fin_cases k
      · exact le_iSup (fun l => Submodule.map (Matrix.toLin' (skew3 (R := F) l)) (Submodule.span F {x})) i
          ⟨x, Submodule.mem_span_singleton_self x, rfl⟩
      · exact le_iSup (fun l => Submodule.map (Matrix.toLin' (skew3 (R := F) l)) (Submodule.span F {x})) j
          ⟨x, Submodule.mem_span_singleton_self x, rfl⟩
    have hspan_le : Submodule.span F (Set.range ![skew3 (R := F) i *ᵥ x, skew3 (R := F) j *ᵥ x]) ≤
        imageSpan (skew3 (R := F)) (Submodule.span F {x}) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩; exact hmem k
    have hcard : Module.finrank F (Submodule.span F (Set.range ![skew3 (R := F) i *ᵥ x, skew3 (R := F) j *ᵥ x])) = 2 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    rw [← hcard]
    exact Submodule.finrank_mono hspan_le
  -- Also show `∀ U, finrank U = 2 → imageSpan skew3 U = ⊤`!
  have hdim2 : ∀ U : Submodule F (Fin 3 → F), Module.finrank F U = 2 →
      imageSpan (skew3 (R := F)) U = ⊤ := by
    intro U hU2
    -- Every `x ∈ U` is orthogonal (`dotProduct`) to `skew3 i *ᵥ x`? Wait: if `imageSpan skew3 U ≠ ⊤`,
    -- there exists `w ≠ 0` such that `w ⬝ᵥ (skew3 i *ᵥ u) = 0` for all `i, u ∈ U`, i.e., `skew3 i *ᵥ w ∈ U^⊥`!
    -- Since `dim(span {skew3 i *ᵥ w}) ≥ 2` while `dim(U^⊥) = 3 - 2 = 1`, contradiction!
    by_contra hne
    let V := imageSpan (skew3 (R := F)) U
    have hVlt : Module.finrank F V < 3 := by
      have hle : Module.finrank F V ≤ 3 := by
        have := Submodule.finrank_le V; rwa [Module.finrank_pi, Fintype.card_fin] at this
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact absurd (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, Fintype.card_fin]; exact heq)) hne
      · exact hlt
    have hperp_dim : 1 ≤ Module.finrank F (dotPerp V) := by
      have := finrank_add_finrank_dotPerp V; omega
    obtain ⟨w, hw_mem, hw_ne⟩ : ∃ w ∈ dotPerp V, w ≠ 0 := by
      have hnebot : dotPerp V ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hperp_dim; omega
      exact Submodule.exists_mem_ne_zero_of_ne_bot hnebot
    -- Show `imageSpan skew3 (span {w}) ≤ dotPerp U` (because `(skew3 i)ᵀ = -skew3 i`)!
    have hsub : imageSpan (skew3 (R := F)) (Submodule.span F {w}) ≤ dotPerp U := by
      refine iSup_le fun i => ?_
      rintro y ⟨z, hz, rfl⟩
      change z ∈ Submodule.span F {w} at hz
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      intro u hu
      have hskewT : (skew3 (R := F) i)ᵀ = -skew3 (R := F) i := by
        fin_cases i <;> (ext p q; fin_cases p <;> fin_cases q <;> simp [skew3])
      have hmemV : skew3 (R := F) i *ᵥ u ∈ V :=
        le_iSup (fun l => Submodule.map (Matrix.toLin' (skew3 (R := F) l)) U) i ⟨u, hu, rfl⟩
      have h0 : w ⬝ᵥ (skew3 (R := F) i *ᵥ u) = 0 := hw_mem _ hmemV
      change (skew3 (R := F) i *ᵥ (c • w)) ⬝ᵥ u = 0
      rw [dotProduct_comm, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have hcomm : u ⬝ᵥ (skew3 (R := F) i *ᵥ w) = -(w ⬝ᵥ (skew3 (R := F) i *ᵥ u)) := by
        calc u ⬝ᵥ (skew3 (R := F) i *ᵥ w)
            = (u ᵥ* skew3 (R := F) i) ⬝ᵥ w := Matrix.dotProduct_mulVec u (skew3 (R := F) i) w
          _ = w ⬝ᵥ ((skew3 (R := F) i)ᵀ *ᵥ u) := by rw [dotProduct_comm, Matrix.mulVec_transpose]
          _ = w ⬝ᵥ (-(skew3 (R := F) i *ᵥ u)) := by rw [hskewT, Matrix.neg_mulVec]
          _ = -(w ⬝ᵥ (skew3 (R := F) i *ᵥ u)) := dotProduct_neg _ _
      rw [hcomm, h0, neg_zero, mul_zero]
    have h2 : 2 ≤ Module.finrank F (dotPerp U) :=
      (hdim1 w hw_ne).trans (Submodule.finrank_mono hsub)
    have hperpU := finrank_add_finrank_dotPerp U
    omega
  -- Combine `finrank U ∈ {0, 1, 2, 3}` for both `IsFull` and `IsStrictlyFull`!
  have hfull : IsFull (skew3 (R := F)) := by
    intro U
    have hle : Module.finrank F U ≤ 3 := by
      have := Submodule.finrank_le U; rwa [Module.finrank_pi, Fintype.card_fin] at this
    by_cases h0 : Module.finrank F U = 0
    · omega
    · by_cases h1 : Module.finrank F U = 1
      · obtain ⟨x, hxU, hxne⟩ : ∃ x ∈ U, x ≠ 0 :=
          Submodule.exists_mem_ne_zero_of_ne_bot (fun hb => by rw [hb, finrank_bot] at h1; omega)
        have hsp : Submodule.span F {x} ≤ U := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxU)
        have hmono : imageSpan (skew3 (R := F)) (Submodule.span F {x}) ≤ imageSpan (skew3 (R := F)) U :=
          iSup_mono fun i => Submodule.map_mono hsp
        have := (hdim1 x hxne).trans (Submodule.finrank_mono hmono)
        omega
      · by_cases h2 : Module.finrank F U = 2
        · rw [hdim2 U h2, finrank_top, Module.finrank_pi, Fintype.card_fin]; omega
        · have h3 : Module.finrank F U = 3 := by omega
          have htop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, Fintype.card_fin]; exact h3)
          -- Pick any 2D subspace `W ≤ ⊤`!
          let e0 : Fin 3 → F := Pi.single (0 : Fin 3) (1 : F)
          let e1 : Fin 3 → F := Pi.single (1 : Fin 3) (1 : F)
          let W : Submodule F (Fin 3 → F) := Submodule.span F (Set.range ![e0, e1])
          have hW2 : Module.finrank F W = 2 := by
            have hli : LinearIndependent F ![e0, e1] :=
              Fintype.linearIndependent_iff.mpr fun g hg k => by
                fin_cases k
                · have hk := congrFun hg 0; simp [Fin.sum_univ_two, e0, e1] at hk; exact hk
                · have hk := congrFun hg 1; simp [Fin.sum_univ_two, e0, e1] at hk; exact hk
            rw [finrank_span_eq_card hli, Fintype.card_fin]
          have htop_le : (⊤ : Submodule F (Fin 3 → F)) ≤ imageSpan (skew3 (R := F)) U :=
            calc (⊤ : Submodule F (Fin 3 → F)) = imageSpan (skew3 (R := F)) W := (hdim2 W hW2).symm
              _ ≤ imageSpan (skew3 (R := F)) U := by rw [htop]; exact iSup_mono fun i => Submodule.map_mono le_top
          have := Submodule.finrank_mono htop_le
          rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at this
          omega
  refine ⟨hfull, fun U hU0 hUtop => ?_⟩
  have hpos : 0 < Module.finrank F U := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hU0)
  have hlt3 : Module.finrank F U < 3 := by
    have hle : Module.finrank F U ≤ 3 := by
      have := Submodule.finrank_le U; rwa [Module.finrank_pi, Fintype.card_fin] at this
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact absurd (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, Fintype.card_fin]; exact heq)) hUtop
    · exact hlt
  by_cases h1 : Module.finrank F U = 1
  · obtain ⟨x, hxU, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
    have hsp : Submodule.span F {x} ≤ U := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxU)
    have hmono : imageSpan (skew3 (R := F)) (Submodule.span F {x}) ≤ imageSpan (skew3 (R := F)) U :=
      iSup_mono fun i => Submodule.map_mono hsp
    have := (hdim1 x hxne).trans (Submodule.finrank_mono hmono)
    omega
  · have h2 : Module.finrank F U = 2 := by omega
    rw [hdim2 U h2, finrank_top, Module.finrank_pi, Fintype.card_fin]; omega

/-- Trace identity for `skew3`: `∑_i ‖H S_i G‖_F^2 = tr(Hᴴ H) tr((G Gᴴ)ᵀ) - tr(Hᴴ H (G Gᴴ)ᵀ)`. -/
lemma skew3_frob_trace_identity (H G : Matrix (Fin 3) (Fin 3) ℂ) :
    ((∑ i : Fin 3, frobNormSq (H * skew3 (R := ℂ) i * G)) : ℂ) =
      (Hᴴ * H).trace * ((G * Gᴴ)ᵀ).trace - ((Hᴴ * H) * (G * Gᴴ)ᵀ).trace := by
  have hterm : ∀ i : Fin 3, (frobNormSq (H * skew3 (R := ℂ) i * G) : ℂ) =
      ∑ r : Fin 3, ∑ c : Fin 3,
        (starRingEnd ℂ) ((H * skew3 (R := ℂ) i * G) r c) * (H * skew3 (R := ℂ) i * G) r c := fun i => by
    unfold frobNormSq
    push_cast
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Complex.conj_mul']
  simp_rw [hterm]
  simp only [Fin.sum_univ_three, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, skew3,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.star_def, map_add, map_mul, map_zero, map_one, map_neg]
  ring

/-- Lower bound on the `skew3` Frobenius sum via spectral decomposition + Hadamard + 6-term AM–GM:
`6 * (‖det(H G)‖^2)^{1/3} ≤ ∑_i ‖H S_i G‖_F^2`. -/
lemma skew3_frob_lower_bound (H G : Matrix (Fin 3) (Fin 3) ℂ) (hH : IsUnit H.det) (hG : IsUnit G.det) :
    6 * (‖H.det * G.det‖ ^ 2) ^ ((1 : ℝ) / 3) ≤
      ∑ i : Fin 3, frobNormSq (H * skew3 (R := ℂ) i * G) := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Hᴴ * H
  let BT : Matrix (Fin 3) (Fin 3) ℂ := (G * Gᴴ)ᵀ
  have htr_id : ((∑ i : Fin 3, frobNormSq (H * skew3 (R := ℂ) i * G)) : ℂ) =
      A.trace * BT.trace - (A * BT).trace := skew3_frob_trace_identity H G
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
  let U : Matrix (Fin 3) (Fin 3) ℂ := (hA_pd.isHermitian.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
  let lam : Fin 3 → ℝ := hA_pd.isHermitian.eigenvalues
  have hlam_pos : ∀ a : Fin 3, 0 < lam a := fun a => hA_pd.eigenvalues_pos a
  have hU_unit : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA_pd.isHermitian.eigenvectorUnitary
  have hU_unit' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA_pd.isHermitian.eigenvectorUnitary
  have hU_det : ‖U.det‖ = 1 := by
    have h1 : ‖U.det‖ ^ 2 = 1 := by
      have := congrArg Matrix.det hU_unit
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at this
      have hre := congrArg Complex.re this
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg U.det]
  have hA_diag : Uᴴ * A * U = Matrix.diagonal (fun a => (lam a : ℂ)) := by
    have hsp := spectral_theorem_eq hA_pd.isHermitian
    calc Uᴴ * A * U = Uᴴ * (U * Matrix.diagonal (fun a => (lam a : ℂ)) * Uᴴ) * U := by
            conv_lhs => rw [hsp]
      _ = (Uᴴ * U) * Matrix.diagonal (fun a => (lam a : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun a => (lam a : ℂ)) := by rw [hU_unit, Matrix.one_mul, Matrix.mul_one]
  have hprod_lam : ∏ a : Fin 3, lam a = ‖H.det‖ ^ 2 := by
    have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M.det.re) hA_diag
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_diagonal] at h1
    have hdetA : A.det = ((‖H.det‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [A]; rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hdetU : (star U.det) * A.det * U.det = ((‖U.det‖ ^ 2 * ‖H.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [hdetA]
      have : star U.det * ((‖H.det‖ ^ 2 : ℝ) : ℂ) * U.det = (star U.det * U.det) * ((‖H.det‖ ^ 2 : ℝ) : ℂ) := by ring
      rw [this, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [hdetU, hU_det, one_pow, one_mul, Complex.ofReal_re, re_prod_ofReal] at h1
    exact h1.symm
  let X : Matrix (Fin 3) (Fin 3) ℂ := G.map (starRingEnd ℂ)
  let Y : Matrix (Fin 3) (Fin 3) ℂ := Xᴴ * U
  let C : Matrix (Fin 3) (Fin 3) ℂ := Uᴴ * BT * U
  have hBT_eq : BT = X * Xᴴ := by
    ext p q
    simp only [BT, X, Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, Complex.star_def, Complex.conj_conj]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hC_eq : C = Yᴴ * Y := by
    dsimp only [C, Y]
    rw [hBT_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hY_det : gramDet Y = ‖G.det‖ ^ 2 := by
    unfold gramDet
    rw [← hC_eq]
    dsimp only [C]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    have hdetBT : BT.det = ((‖G.det‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [BT]
      rw [Matrix.det_transpose, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
          mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]
    have hdetU : star U.det * BT.det * U.det = ((‖U.det‖ ^ 2 * ‖G.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [hdetBT]
      have : star U.det * ((‖G.det‖ ^ 2 : ℝ) : ℂ) * U.det = (star U.det * U.det) * ((‖G.det‖ ^ 2 : ℝ) : ℂ) := by ring
      rw [this, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [hdetU, hU_det, one_pow, one_mul, Complex.ofReal_re]
  have hY_unit : IsUnit Y.det := by
    have hpos : 0 < ‖Y.det‖ ^ 2 := by
      have h1 : (Yᴴ * Y).det = ((‖Y.det‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      have h2 := congrArg Complex.re h1
      rw [Complex.ofReal_re] at h2
      change gramDet Y = ‖Y.det‖ ^ 2 at h2
      rw [← h2, hY_det]
      exact sq_pos_of_pos (norm_pos_iff.mpr hG.ne_zero)
    exact isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (by nlinarith [norm_nonneg Y.det]))
  let d : Fin 3 → ℝ := fun b => (C b b).re
  have hd_pos : ∀ b : Fin 3, 0 < d b := by
    intro b
    let eb : Fin 3 → ℂ := Pi.single b (1 : ℂ)
    have heb_ne : eb ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [eb] using congrFun h0 b)
    have hYeb_ne : Y *ᵥ eb ≠ 0 := fun h0 => heb_ne (by
      calc eb = (Y⁻¹ * Y) *ᵥ eb := by rw [Matrix.nonsing_inv_mul Y hY_unit, Matrix.one_mulVec]
        _ = Y⁻¹ *ᵥ (Y *ᵥ eb) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero])
    have hcb_eq : (star eb ⬝ᵥ (Yᴴ * Y) *ᵥ eb).re = d b := by
      have h1 : star eb ⬝ᵥ (Yᴴ * Y) *ᵥ eb = C b b := by
        rw [← hC_eq]
        dsimp only [eb]
        rw [Matrix.mulVec_single, dotProduct, Finset.sum_eq_single b]
        · simp
        · intro k _ hk; simp [Pi.single_apply, hk]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [h1]
    rw [← hcb_eq, dotProduct_conjTranspose_mul_self, re_dotProduct_star_self]
    obtain ⟨r, hr⟩ : ∃ r, (Y *ᵥ eb) r ≠ 0 := by
      by_contra hall; push Not at hall; exact hYeb_ne (by ext r; exact hall r)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨r, Finset.mem_univ r, sq_pos_of_pos (norm_pos_iff.mpr hr)⟩
  have hhadamard : ‖G.det‖ ^ 2 ≤ ∏ b : Fin 3, d b := by
    let Dinv : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun b => (((Real.sqrt (d b))⁻¹ : ℝ) : ℂ)
    let Y' : Matrix (Fin 3) (Fin 3) ℂ := Y * Dinv
    have hdiag1 : ∀ b : Fin 3, ((Y'ᴴ * Y') b b).re ≤ 1 := by
      intro b
      have h1 : Y'ᴴ * Y' = Dinvᴴ * C * Dinv := by
        dsimp only [Y']
        calc (Y * Dinv)ᴴ * (Y * Dinv) = Dinvᴴ * (Yᴴ * Y) * Dinv := by
                rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
          _ = Dinvᴴ * C * Dinv := by rw [← hC_eq]
      rw [h1]
      have hDinvH : Dinvᴴ = Dinv := by
        ext p q; simp [Dinv, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        split_ifs with h1 h2 <;> simp_all
      rw [hDinvH]
      dsimp only [Dinv]
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      have hre : ((((Real.sqrt (d b))⁻¹ : ℝ) : ℂ) * C b b * (((Real.sqrt (d b))⁻¹ : ℝ) : ℂ)).re =
          (Real.sqrt (d b))⁻¹ * d b * (Real.sqrt (d b))⁻¹ := by
        simp [d, Complex.mul_re]
      rw [hre]
      have hsq : (Real.sqrt (d b))⁻¹ * d b * (Real.sqrt (d b))⁻¹ = 1 := by
        calc (Real.sqrt (d b))⁻¹ * d b * (Real.sqrt (d b))⁻¹
            = d b / (Real.sqrt (d b)) ^ 2 := by ring
          _ = d b / d b := by rw [Real.sq_sqrt (hd_pos b).le]
          _ = 1 := div_self (hd_pos b).ne'
      rw [hsq]
    have hle1 := gramDet_le_one_of_diag_le_one Y' hdiag1
    rw [gramDet_mul_right Y Dinv, hY_det] at hle1
    have hdetD : ‖Dinv.det‖ ^ 2 = (∏ b : Fin 3, d b)⁻¹ := by
      rw [Matrix.det_diagonal, norm_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          inv_pow, Real.sq_sqrt (hd_pos b).le]
    rw [hdetD] at hle1
    have hprod_pos : 0 < ∏ b : Fin 3, d b := Finset.prod_pos fun b _ => hd_pos b
    have h2 := mul_le_mul_of_nonneg_right hle1 hprod_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hprod_pos.ne', mul_one, one_mul] at h2
  have hfrob_sum_eq : ∑ i : Fin 3, frobNormSq (H * skew3 (R := ℂ) i * G) =
      lam 0 * d 1 + lam 0 * d 2 + lam 1 * d 0 + lam 1 * d 2 + lam 2 * d 0 + lam 2 * d 1 := by
    have htrA : A.trace = (Uᴴ * A * U).trace := by
      rw [Matrix.trace_mul_cycle, hU_unit', Matrix.one_mul]
    have htrBT : BT.trace = C.trace := by
      dsimp only [C]; rw [Matrix.trace_mul_cycle, hU_unit', Matrix.one_mul]
    have htrABT : (A * BT).trace = ((Uᴴ * A * U) * C).trace := by
      have h1 : (Uᴴ * A * U) * C = Uᴴ * (A * BT) * U := by
        dsimp only [C]
        calc Uᴴ * A * U * (Uᴴ * BT * U) = Uᴴ * A * (U * Uᴴ) * BT * U := by simp only [Matrix.mul_assoc]
          _ = Uᴴ * (A * BT) * U := by rw [hU_unit', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [h1]
      conv_rhs => rw [Matrix.trace_mul_cycle, hU_unit', Matrix.one_mul]
    have hre := congrArg Complex.re htr_id
    rw [← Complex.ofReal_sum, Complex.ofReal_re, htrA, htrBT, htrABT, hA_diag] at hre
    rw [hre]
    have htr1 : (Matrix.diagonal (fun a : Fin 3 => (lam a : ℂ))).trace =
        ((lam 0 + lam 1 + lam 2 : ℝ) : ℂ) := by
      simp [Matrix.trace, Fin.sum_univ_three]
    have htr2 : C.trace = C 0 0 + C 1 1 + C 2 2 := by
      simp [Matrix.trace, Fin.sum_univ_three]
    have htr3 : (Matrix.diagonal (fun a : Fin 3 => (lam a : ℂ)) * C).trace =
        (lam 0 : ℂ) * C 0 0 + (lam 1 : ℂ) * C 1 1 + (lam 2 : ℂ) * C 2 2 := by
      simp [Matrix.trace, Fin.sum_univ_three, Matrix.diagonal_mul]
    rw [htr1, htr2, htr3]
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, d]
    ring
  let terms : Fin 6 → ℝ :=
    ![lam 0 * d 1, lam 0 * d 2, lam 1 * d 0, lam 1 * d 2, lam 2 * d 0, lam 2 * d 1]
  have ht_pos : ∀ k : Fin 6, 0 < terms k := fun k => by
    fin_cases k <;> exact mul_pos (hlam_pos _) (hd_pos _)
  have hsum_terms : ∑ k : Fin 6, terms k = ∑ i : Fin 3, frobNormSq (H * skew3 (R := ℂ) i * G) := by
    rw [hfrob_sum_eq]
    simp [Fin.sum_univ_six, terms]
  have hprod_terms : ∏ k : Fin 6, terms k = (∏ a : Fin 3, lam a) ^ 2 * (∏ b : Fin 3, d b) ^ 2 := by
    simp [Fin.prod_univ_six, Fin.prod_univ_three, terms]
    ring
  set S := ∑ k : Fin 6, terms k
  have hS_pos : 0 < S := Finset.sum_pos (fun k _ => ht_pos k) ⟨0, Finset.mem_univ 0⟩
  have ham := am_gm_log_sum Finset.univ ⟨0, Finset.mem_univ 0⟩ terms (fun k _ => ht_pos k) hS_pos le_rfl
  rw [Finset.card_univ, Fintype.card_fin] at ham
  have hlog_prod : ∑ k : Fin 6, Real.log (terms k) = Real.log (∏ k : Fin 6, terms k) :=
    (Real.log_prod fun k _ => (ht_pos k).ne').symm
  rw [hlog_prod, hprod_terms] at ham
  have hHG_sq_pos : 0 < ‖H.det * G.det‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero))
  have hprod_ge : (‖H.det * G.det‖ ^ 2) ^ 2 ≤ (∏ a : Fin 3, lam a) ^ 2 * (∏ b : Fin 3, d b) ^ 2 := by
    rw [hprod_lam, norm_mul, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hhadamard 2) (sq_nonneg _)
  have hlog_ge : Real.log ((‖H.det * G.det‖ ^ 2) ^ 2) ≤
      Real.log ((∏ a : Fin 3, lam a) ^ 2 * (∏ b : Fin 3, d b) ^ 2) :=
    Real.log_le_log (sq_pos_of_pos hHG_sq_pos) hprod_ge
  have h6log : Real.log (6 * (‖H.det * G.det‖ ^ 2) ^ ((1 : ℝ) / 3)) ≤ Real.log S := by
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hHG_sq_pos _).ne',
        Real.log_rpow hHG_sq_pos]
    rw [Real.log_div (by norm_num) hS_pos.ne'] at ham
    rw [Real.log_pow] at hlog_ge
    push_cast at ham hlog_ge
    linarith
  have hexp := Real.exp_le_exp.mpr h6log
  rw [Real.exp_log (mul_pos (by norm_num) (Real.rpow_pos_of_pos hHG_sq_pos _)),
      Real.exp_log hS_pos] at hexp
  rwa [← hsum_terms]

/-- Exact archimedean local capacity `qArch v skew3 = √2` at every infinite place `v`. -/
theorem skew3_qArch_eq (v : InfinitePlace K) : qArch v (skew3 (R := K)) = Real.sqrt 2 := by
  have hmap : ∀ i : Fin 3, (skew3 (R := K) i).map v.embedding = skew3 (R := ℂ) i := fun i => by
    fin_cases i <;> (ext p q; fin_cases p <;> fin_cases q <;> simp [skew3])
  apply le_antisymm
  · have h1 := qArch_le v (skew3 (R := K)) (H := 1) (G := 1)
      (by rw [Matrix.det_one]; exact isUnit_one) (by rw [Matrix.det_one]; exact isUnit_one)
    unfold archObj at h1
    have hfrob : ∑ i : Fin 3, frobNormSq ((1 : Matrix (Fin 3) (Fin 3) ℂ) * (skew3 (R := K) i).map v.embedding * 1) = 6 := by
      simp_rw [hmap, Matrix.one_mul, Matrix.mul_one]
      simp [Fin.sum_univ_three, frobNormSq, skew3]
      norm_num
    rw [hfrob, Matrix.det_one, mul_one, norm_one, Real.one_rpow, mul_one] at h1
    norm_num at h1
    exact h1
  · refine (le_qArch_iff v (skew3 (R := K)) (Real.sqrt 2)).mpr fun H G hH hG => ?_
    unfold archObj
    simp_rw [hmap]
    have hfrob_ge := skew3_frob_lower_bound H G hH hG
    have hHG_pos : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
    have hdiv : 2 * (‖H.det * G.det‖ ^ ((2 : ℝ) / 3)) ≤
        (∑ i : Fin 3, frobNormSq (H * skew3 (R := ℂ) i * G)) / ((3 : ℕ) : ℝ) := by
      have hpow : (‖H.det * G.det‖ ^ 2) ^ ((1 : ℝ) / 3) = ‖H.det * G.det‖ ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hHG_pos.le]; congr 1; norm_num
      rw [hpow] at hfrob_ge
      rw [Nat.cast_ofNat]
      linarith
    have hrt := Real.sqrt_le_sqrt hdiv
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow (‖H.det * G.det‖ ^ ((2 : ℝ) / 3)),
        ← Real.rpow_mul hHG_pos.le] at hrt
    have hmul := mul_le_mul_of_nonneg_right hrt (Real.rpow_nonneg hHG_pos.le (-(1 : ℝ) / (3 : ℕ)))
    have hcancel : ‖H.det * G.det‖ ^ ((2 : ℝ) / 3 * (1 / 2)) * ‖H.det * G.det‖ ^ (-(1 : ℝ) / (3 : ℕ)) = 1 := by
      rw [← Real.rpow_add hHG_pos]
      have : (2 : ℝ) / 3 * (1 / 2) + -(1 : ℝ) / ((3 : ℕ) : ℝ) = 0 := by norm_num
      rw [this, Real.rpow_zero]
    rwa [mul_assoc, hcancel, mul_one] at hmul

/-- Exact non-archimedean local capacity `qFin w skew3 = 1` at every finite place `w`, certified
by the unimodular `6 × 6` blow-up `S_0 ⊗ U_0 + S_1 ⊗ U_1 + S_2 ⊗ U_2`! -/
theorem skew3_qFin_eq (w : FinitePlace K) : qFin w (skew3 (R := K)) = 1 := by
  apply le_antisymm
  · -- Upper bound: all entries of `skew3` are `0, ±1`, so `w (skew3 i p q) ≤ 1`!
    have hnotbad : w ∉ badEntryPlaces (skew3 (R := K)) := by
      intro hmem
      unfold badEntryPlaces at hmem
      rw [Set.Finite.mem_toFinset] at hmem
      rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp hi with ⟨p, hp⟩
      rcases Set.mem_iUnion.mp hp with ⟨q, hgt⟩
      change 1 < w (skew3 (R := K) i p q) at hgt
      fin_cases i <;> fin_cases p <;> fin_cases q <;> simp [skew3] at hgt <;> linarith
    exact qFin_le_one_of_not_mem_badEntryPlaces (skew3 (R := K)) hnotbad
  · -- Lower bound via the `6 × 6` unimodular blow-up `B = S_0 ⊗ U_0 + S_1 ⊗ U_1 + S_2 ⊗ U_2`!
    refine (le_qFin_iff w (skew3 (R := K)) 1).mpr fun e H G hH hG => ?_
    -- Define `U_0 = [[1, 1], [0, 1]]`, `U_1 = [[1, 0], [1, 1]]`, `U_2 = I_2` over `e.L`!
    let U : Fin 3 → Matrix (Fin 2) (Fin 2) e.L
      | 0 => Matrix.of ![![1, 1], ![0, 1]]
      | 1 => Matrix.of ![![1, 0], ![1, 1]]
      | 2 => Matrix.of ![![1, 0], ![0, 1]]
    let eq6 : Fin 3 × Fin 2 ≃ Fin 6 := finProdFinEquiv
    -- Define the `6 × 6` lifted matrix `B` and the block-diagonal `H6 = H ⊗ I_2`, `G6 = G ⊗ I_2`!
    let B : Matrix (Fin 6) (Fin 6) e.L := Matrix.of fun r c =>
      let ⟨r1, r2⟩ := eq6.symm r
      let ⟨c1, c2⟩ := eq6.symm c
      ∑ i : Fin 3, ((skew3 (R := K) i).map e.emb r1 c1) * U i r2 c2
    let H6 : Matrix (Fin 6) (Fin 6) e.L := Matrix.of fun r c =>
      let ⟨r1, r2⟩ := eq6.symm r
      let ⟨c1, c2⟩ := eq6.symm c
      if r2 = c2 then H r1 c1 else 0
    let G6 : Matrix (Fin 6) (Fin 6) e.L := Matrix.of fun r c =>
      let ⟨r1, r2⟩ := eq6.symm r
      let ⟨c1, c2⟩ := eq6.symm c
      if r2 = c2 then G r1 c1 else 0
    -- Step A: `e.absVal B.det = 1` (certified via explicit integer inverse `B_int * B_int_inv = 1`!)
    have hB_det_abs : e.absVal B.det = 1 := by
      let B_int : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun r c =>
        let ⟨r1, r2⟩ := eq6.symm r
        let ⟨c1, c2⟩ := eq6.symm c
        ∑ i : Fin 3, (skew3 (R := ℤ) i r1 c1) *
          (match i with
            | 0 => (Matrix.of ![![(1 : ℤ), 1], ![0, 1]]) r2 c2
            | 1 => (Matrix.of ![![(1 : ℤ), 0], ![1, 1]]) r2 c2
            | 2 => (Matrix.of ![![(1 : ℤ), 0], ![0, 1]]) r2 c2)
      let B_int_inv : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of
        ![![-1, 0, 1, 0, -1, -1],
          ![0, 1, -1, -1, 0, 1],
          ![1, 0, -1, 0, 0, 1],
          ![1, -1, 0, 1, 1, -1],
          ![-1, 1, 1, -1, -1, 0],
          ![0, 1, -1, 0, 0, 1]]
      have hB_map : B = B_int.map (Int.castRingHom e.L) := by
        ext r c
        have h1 : ∀ i : Fin 3, ((skew3 (R := K) i).map e.emb (eq6.symm r).1 (eq6.symm c).1) *
            U i (eq6.symm r).2 (eq6.symm c).2 =
            ((skew3 (R := ℤ) i (eq6.symm r).1 (eq6.symm c).1 : ℤ) : e.L) *
            ((match i with
              | 0 => (Matrix.of ![![(1 : ℤ), 1], ![0, 1]]) (eq6.symm r).2 (eq6.symm c).2
              | 1 => (Matrix.of ![![(1 : ℤ), 0], ![1, 1]]) (eq6.symm r).2 (eq6.symm c).2
              | 2 => (Matrix.of ![![(1 : ℤ), 0], ![0, 1]]) (eq6.symm r).2 (eq6.symm c).2 : ℤ) : e.L) := by
          intro i
          generalize (eq6.symm r).1 = r1; generalize (eq6.symm c).1 = c1
          generalize (eq6.symm r).2 = r2; generalize (eq6.symm c).2 = c2
          fin_cases i <;> fin_cases r1 <;> fin_cases c1 <;> fin_cases r2 <;> fin_cases c2 <;>
            simp [skew3, U]
        simp only [B, B_int, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul]
        exact Finset.sum_congr rfl fun i _ => h1 i
      have hB_mul_inv : B_int * B_int_inv = 1 := by decide
      have hdet_mul : B_int.det * B_int_inv.det = 1 := by
        rw [← Matrix.det_mul, hB_mul_inv, Matrix.det_one]
      have hB_int_unit : B_int.det = 1 ∨ B_int.det = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_mul |>.elim
        (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      have hdet_map : (B_int.map (Int.castRingHom e.L)).det = Int.castRingHom e.L B_int.det :=
        (RingHom.map_det (Int.castRingHom e.L) B_int).symm
      rw [hB_map, hdet_map]
      rcases hB_int_unit with h1 | h1
      · rw [h1, map_one, map_one]
      · rw [h1, map_neg, map_one, e.absVal.map_neg, map_one]
    -- Step B: `H6.det = H.det ^ 2` and `G6.det = G.det ^ 2` (conjugate by swapping `Fin 3 × Fin 2` to `Fin 2 × Fin 3`!)
    have hkron_det : ∀ M : Matrix (Fin 3) (Fin 3) e.L,
        (Matrix.of fun r c : Fin 6 =>
          if (eq6.symm r).2 = (eq6.symm c).2 then M (eq6.symm r).1 (eq6.symm c).1 else 0).det = M.det ^ 2 := by
      intro M
      let eSwap : Fin 3 ⊕ Fin 3 ≃ Fin 6 :=
        { toFun := fun s => match s with | Sum.inl a => eq6 (a, 0) | Sum.inr a => eq6 (a, 1)
          invFun := fun k => if (eq6.symm k).2 = 0 then Sum.inl (eq6.symm k).1 else Sum.inr (eq6.symm k).1
          left_inv := fun s => by rcases s with a | a <;> fin_cases a <;> decide
          right_inv := fun k => by fin_cases k <;> decide }
      let M6 : Matrix (Fin 6) (Fin 6) e.L := Matrix.of fun r c : Fin 6 =>
        if (eq6.symm r).2 = (eq6.symm c).2 then M (eq6.symm r).1 (eq6.symm c).1 else 0
      have hsub : M6.submatrix eSwap eSwap = Matrix.fromBlocks M 0 0 M := by
        ext s t; cases s <;> cases t <;> simp [M6, eSwap]
      change M6.det = M.det ^ 2
      rw [← Matrix.det_reindex_self eSwap.symm M6, Matrix.reindex_apply, Equiv.symm_symm, hsub,
          Matrix.det_fromBlocks_zero₂₁, sq]
    have hH6_det : H6.det = H.det ^ 2 := hkron_det H
    have hG6_det : G6.det = G.det ^ 2 := hkron_det G
    -- Step C: Entrywise ultrametric bound on `H6 * B * G6`!
    let T := tupleMaxEntry e.absVal (fun i => H * (skew3 (R := K) i).map e.emb * G)
    have hT_nn : 0 ≤ T := tupleMaxEntry_nonneg _ _
    have hHBG_ent : ∀ r c : Fin 6, e.absVal ((H6 * B * G6) r c) ≤ T := by
      intro r c
      rcases hr : eq6.symm r with ⟨r1, r2⟩
      rcases hc : eq6.symm c with ⟨c1, c2⟩
      have hmul_eq : (H6 * B * G6) r c =
          ∑ i : Fin 3, ((H * (skew3 (R := K) i).map e.emb * G) r1 c1) * U i r2 c2 := by
        simp only [Matrix.mul_apply, H6, B, G6, Matrix.of_apply, hr, hc]
        rw [← Equiv.sum_comp eq6, Fintype.sum_prod_type]
        simp only [Equiv.symm_apply_apply]
        have h1 : ∀ a : Fin 3, ∑ b : Fin 2,
            (∑ x : Fin 6, (if r2 = (eq6.symm x).2 then H r1 (eq6.symm x).1 else 0) *
              ∑ i : Fin 3, (skew3 (R := K) i).map e.emb (eq6.symm x).1 a * U i (eq6.symm x).2 b) *
            (if b = c2 then G a c1 else 0) =
            (∑ x : Fin 6, (if r2 = (eq6.symm x).2 then H r1 (eq6.symm x).1 else 0) *
              ∑ i : Fin 3, (skew3 (R := K) i).map e.emb (eq6.symm x).1 a * U i (eq6.symm x).2 c2) * G a c1 := by
          intro a
          rw [Finset.sum_eq_single c2]
          · simp
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ c2) h
        simp_rw [h1]
        have h2 : ∀ a : Fin 3,
            (∑ x : Fin 6, (if r2 = (eq6.symm x).2 then H r1 (eq6.symm x).1 else 0) *
              ∑ i : Fin 3, (skew3 (R := K) i).map e.emb (eq6.symm x).1 a * U i (eq6.symm x).2 c2) =
            ∑ d : Fin 3, H r1 d * ∑ i : Fin 3, (skew3 (R := K) i).map e.emb d a * U i r2 c2 := by
          intro a
          rw [← Equiv.sum_comp eq6, Fintype.sum_prod_type]
          simp only [Equiv.symm_apply_apply]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_eq_single r2]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact absurd (Finset.mem_univ r2) h
        simp_rw [h2, Finset.mul_sum, Finset.sum_mul]
        have hswap : ∀ a : Fin 3, ∑ d : Fin 3, ∑ i : Fin 3,
            H r1 d * ((skew3 (R := K) i).map e.emb d a * U i r2 c2) * G a c1 =
            ∑ i : Fin 3, (∑ d : Fin 3, H r1 d * (skew3 (R := K) i).map e.emb d a) * G a c1 * U i r2 c2 := fun a => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by ring
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
      rw [hmul_eq]
      have hna : IsNonarchimedean e.absVal := e.nonarch
      obtain ⟨i₀, _, hi₀⟩ := hna.finset_image_add_of_nonempty
        (fun i : Fin 3 => (H * (skew3 (R := K) i).map e.emb * G) r1 c1 * U i r2 c2)
        ⟨0, Finset.mem_univ 0⟩
      refine hi₀.trans ?_
      rw [map_mul]
      have hU_le1 : e.absVal (U i₀ r2 c2) ≤ 1 := by
        fin_cases i₀ <;> fin_cases r2 <;> fin_cases c2 <;> simp [U]
      calc e.absVal ((H * (skew3 (R := K) i₀).map e.emb * G) r1 c1) * e.absVal (U i₀ r2 c2)
          ≤ T * 1 := mul_le_mul (entry_le_tupleMaxEntry e.absVal (fun i => H * (skew3 (R := K) i).map e.emb * G) i₀ r1 c1)
              hU_le1 (e.absVal.nonneg _) hT_nn
        _ = T := mul_one T
    -- Step D: `e.absVal ((H6 * B * G6).det) = e.absVal (H.det * G.det)^2 ≤ T^6`!
    have hdet_le : e.absVal (H.det * G.det) ^ 2 ≤ T ^ 6 := by
      have hdet_eq : e.absVal ((H6 * B * G6).det) = e.absVal (H.det * G.det) ^ 2 := by
        rw [Matrix.det_mul, Matrix.det_mul, hH6_det, hG6_det, map_mul, map_mul,
            hB_det_abs, mul_one, ← map_mul, ← mul_pow, map_pow]
      rw [← hdet_eq, Matrix.det_apply]
      have hna : IsNonarchimedean e.absVal := e.nonarch
      obtain ⟨σ, _, hσ⟩ := hna.finset_image_add_of_nonempty
        (fun σ : Equiv.Perm (Fin 6) => Equiv.Perm.sign σ • ∏ r : Fin 6, (H6 * B * G6) (σ r) r)
        ⟨1, Finset.mem_univ 1⟩
      refine hσ.trans ?_
      have hsign : e.absVal (Equiv.Perm.sign σ • ∏ r : Fin 6, (H6 * B * G6) (σ r) r) =
          e.absVal (∏ r : Fin 6, (H6 * B * G6) (σ r) r) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
        · rw [h1, one_smul]
        · rw [h1, Units.neg_smul, one_smul, e.absVal.map_neg]
      rw [hsign, map_prod]
      calc ∏ r : Fin 6, e.absVal ((H6 * B * G6) (σ r) r)
          ≤ ∏ _ : Fin 6, T := Finset.prod_le_prod₀ (fun r _ => e.absVal.nonneg _) (fun r _ => hHBG_ent (σ r) r)
        _ = T ^ 6 := by simp
    -- Take 6th roots: `1 ≤ T * e.absVal (H.det * G.det)^{-1/3} = finObj`!
    unfold finObj
    change 1 ≤ T * e.absVal (H.det * G.det) ^ (-(1 : ℝ) / ((3 : ℕ) : ℝ))
    have hHG_pos : 0 < e.absVal (H.det * G.det) := e.absVal.pos (mul_ne_zero hH.ne_zero hG.ne_zero)
    have hT_pos : 0 < T := by
      by_contra hle0; push Not at hle0
      have h0 : T = 0 := le_antisymm hle0 hT_nn
      rw [h0, zero_pow (by norm_num)] at hdet_le
      nlinarith [sq_pos_of_pos hHG_pos]
    have hpow_le : e.absVal (H.det * G.det) ^ ((1 : ℝ) / 3) ≤ T := by
      have h1 : (e.absVal (H.det * G.det) ^ ((1 : ℝ) / 3)) ^ 6 = e.absVal (H.det * G.det) ^ 2 := by
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hHG_pos.le]
        have : ((1 : ℝ) / 3) * (6 : ℕ) = (2 : ℕ) := by norm_num
        rw [this, Real.rpow_natCast]
      have h6 : (e.absVal (H.det * G.det) ^ ((1 : ℝ) / 3)) ^ 6 ≤ T ^ 6 := by rwa [h1]
      exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) hT_nn h6
    have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hHG_pos.le (-(1 : ℝ) / (3 : ℕ)))
    have hcancel : e.absVal (H.det * G.det) ^ ((1 : ℝ) / 3) * e.absVal (H.det * G.det) ^ (-(1 : ℝ) / (3 : ℕ)) = 1 := by
      rw [← Real.rpow_add hHG_pos]
      have : (1 : ℝ) / 3 + -(1 : ℝ) / ((3 : ℕ) : ℝ) = 0 := by norm_num
      rw [this, Real.rpow_zero]
    rwa [hcancel] at hmul

/-- **Exact Sharpness of Theorem C**: over EVERY number field `K`,
`DB (skew3 (R := K)) = (3 / 2) * Real.log 2`! -/
theorem skew3_DB_eq : DB (skew3 (R := K)) = (3 / 2 : ℝ) * Real.log 2 := by
  unfold DB
  simp_rw [skew3_qArch_eq, skew3_qFin_eq, Real.log_one, mul_zero, tsum_zero, add_zero]
  rw [← Finset.sum_mul, sum_infWeight_eq_one, one_mul, Real.log_sqrt zero_le_two]
  push_cast
  ring

end Skew3Witness

section Proof2AndTheoremCDLemmas

/-! ### Core Analytic & Combinatorial Lemmas of Proof 2 and Theorems C & D -/

/-- **Binary Pencil Extremal Subset Product Bound (core of Theorem D / Lemma 1)**:
For `d ≥ 1` and `a, b : Fin d → ℂ`, let `h = (1/d) ∑_j (‖a_j‖^2 + ‖b_j‖^2)`.
For any two subsets `S₁, S₂ ⊆ Fin d` with `|S₁| = k`, `|S₂| = l`,
`(∏_{j ∈ S₁} ‖a_j‖ ∏_{j ∉ S₁} ‖b_j‖) * (∏_{j ∈ S₂} ‖a_j‖ ∏_{j ∉ S₂} ‖b_j‖) ≤ 2^{-|k - l|} h^d`! -/
theorem binary_pencil_subset_prod_le {d : ℕ} (hd : 1 ≤ d) (a b : Fin d → ℂ)
    (S₁ S₂ : Finset (Fin d)) :
    (∏ j ∈ S₁, ‖a j‖) * (∏ j ∈ S₁ᶜ, ‖b j‖) * ((∏ j ∈ S₂, ‖a j‖) * (∏ j ∈ S₂ᶜ, ‖b j‖)) ≤
      (1 / 2 : ℝ) ^ (Int.natAbs ((S₁.card : ℤ) - (S₂.card : ℤ))) *
        ((∑ j : Fin d, (‖a j‖ ^ 2 + ‖b j‖ ^ 2)) / (d : ℝ)) ^ d := by
  classical
  -- Step 1: Bound `∏_j (‖a j‖^2 + ‖b j‖^2) ≤ ((1/d) ∑_j (‖a j‖^2 + ‖b j‖^2))^d` via AM–GM!
  have hprod_le_h : ∏ j : Fin d, (‖a j‖ ^ 2 + ‖b j‖ ^ 2) ≤
      ((∑ j : Fin d, (‖a j‖ ^ 2 + ‖b j‖ ^ 2)) / (d : ℝ)) ^ d := by
    by_cases hzero : ∃ j : Fin d, ‖a j‖ ^ 2 + ‖b j‖ ^ 2 = 0
    · obtain ⟨j₀, hj₀⟩ := hzero
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀]
      exact pow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Nat.cast_nonneg d)) d
    · push Not at hzero
      have hpos : ∀ j : Fin d, 0 < ‖a j‖ ^ 2 + ‖b j‖ ^ 2 := fun j =>
        lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm (hzero j))
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      set S := ∑ j : Fin d, (‖a j‖ ^ 2 + ‖b j‖ ^ 2)
      have hS_pos : 0 < S := Finset.sum_pos (fun j _ => hpos j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have ham := am_gm_log_sum Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j => ‖a j‖ ^ 2 + ‖b j‖ ^ 2) (fun j _ => hpos j) hS_pos le_rfl
      rw [Finset.card_univ, Fintype.card_fin] at ham
      have hlog_prod : ∑ j : Fin d, Real.log (‖a j‖ ^ 2 + ‖b j‖ ^ 2) =
          Real.log (∏ j : Fin d, (‖a j‖ ^ 2 + ‖b j‖ ^ 2)) :=
        (Real.log_prod fun j _ => (hpos j).ne').symm
      rw [hlog_prod, Real.log_div hd_pos.ne' hS_pos.ne'] at ham
      have hlog_le : Real.log (∏ j : Fin d, (‖a j‖ ^ 2 + ‖b j‖ ^ 2)) ≤ Real.log ((S / (d : ℝ)) ^ d) := by
        rw [Real.log_pow, Real.log_div hS_pos.ne' hd_pos.ne']
        linarith
      have hexp := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (Finset.prod_pos fun j _ => hpos j),
           Real.exp_log (pow_pos (div_pos hS_pos hd_pos) d)] at hexp
  -- Step 2: Combine the two products coordinatewise over `j : Fin d`!
  let f : Fin d → ℝ := fun j =>
    (if j ∈ S₁ then ‖a j‖ else ‖b j‖) * (if j ∈ S₂ then ‖a j‖ else ‖b j‖)
  have hLHS_eq : (∏ j ∈ S₁, ‖a j‖) * (∏ j ∈ S₁ᶜ, ‖b j‖) *
      ((∏ j ∈ S₂, ‖a j‖) * (∏ j ∈ S₂ᶜ, ‖b j‖)) = ∏ j : Fin d, f j := by
    have h1 : (∏ j ∈ S₁, ‖a j‖) * (∏ j ∈ S₁ᶜ, ‖b j‖) = ∏ j : Fin d, if j ∈ S₁ then ‖a j‖ else ‖b j‖ := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S₁)]
      congr 1
      · refine Finset.prod_congr (by ext j; simp) fun j hj => by simp at hj; rw [if_pos hj]
      · refine Finset.prod_congr (by ext j; simp) fun j hj => by simp at hj; rw [if_neg hj]
    have h2 : (∏ j ∈ S₂, ‖a j‖) * (∏ j ∈ S₂ᶜ, ‖b j‖) = ∏ j : Fin d, if j ∈ S₂ then ‖a j‖ else ‖b j‖ := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S₂)]
      congr 1
      · refine Finset.prod_congr (by ext j; simp) fun j hj => by simp at hj; rw [if_pos hj]
      · refine Finset.prod_congr (by ext j; simp) fun j hj => by simp at hj; rw [if_neg hj]
    rw [h1, h2, ← Finset.prod_mul_distrib]
  -- Step 3: On symmetric difference `Δ = (S₁ \ S₂) ∪ (S₂ \ S₁)`, `f j ≤ (1/2) (‖a j‖^2 + ‖b j‖^2)`; elsewhere `f j ≤ ‖a j‖^2 + ‖b j‖^2`!
  let Δ : Finset (Fin d) := (S₁ \ S₂) ∪ (S₂ \ S₁)
  have hf_le : ∀ j : Fin d, f j ≤ (if j ∈ Δ then (1 / 2 : ℝ) else 1) * (‖a j‖ ^ 2 + ‖b j‖ ^ 2) := by
    intro j
    dsimp only [f, Δ]
    by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂
    · simp only [h1, h2, ↓reduceIte, Finset.mem_union, Finset.mem_sdiff, not_true_eq_false,
        and_false, or_self, one_mul]
      nlinarith [sq_nonneg ‖b j‖]
    · simp only [h1, h2, ↓reduceIte, Finset.mem_union, Finset.mem_sdiff, not_false_eq_true,
        and_self, true_or]
      nlinarith [sq_nonneg (‖a j‖ - ‖b j‖)]
    · simp only [h1, h2, ↓reduceIte, Finset.mem_union, Finset.mem_sdiff, not_false_eq_true,
        and_self, or_true]
      nlinarith [sq_nonneg (‖a j‖ - ‖b j‖)]
    · simp only [h1, h2, ↓reduceIte, Finset.mem_union, Finset.mem_sdiff, false_and, or_self, one_mul]
      nlinarith [sq_nonneg ‖a j‖]
  have hcard_le : Int.natAbs ((S₁.card : ℤ) - (S₂.card : ℤ)) ≤ Δ.card := by
    have hdisj : Disjoint (S₁ \ S₂) (S₂ \ S₁) := Finset.disjoint_left.mpr fun j hj1 hj2 =>
      (Finset.mem_sdiff.mp hj1).2 (Finset.mem_sdiff.mp hj2).1
    have hΔ_card : Δ.card = (S₁ \ S₂).card + (S₂ \ S₁).card := Finset.card_union_of_disjoint hdisj
    have h1 : S₁.card = (S₁ ∩ S₂).card + (S₁ \ S₂).card := by
      rw [add_comm]; exact (Finset.card_sdiff_add_card_inter S₁ S₂).symm
    have h2 : S₂.card = (S₁ ∩ S₂).card + (S₂ \ S₁).card := by
      rw [Finset.inter_comm, add_comm]; exact (Finset.card_sdiff_add_card_inter S₂ S₁).symm
    omega
  have hprod_half : ∏ j : Fin d, (if j ∈ Δ then (1 / 2 : ℝ) else 1) = (1 / 2 : ℝ) ^ Δ.card := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1; exact Finset.card_eq_of_equiv (Equiv.subtypeEquivRight fun j => by simp)
  have hhalf_pow : (1 / 2 : ℝ) ^ Δ.card ≤ (1 / 2 : ℝ) ^ (Int.natAbs ((S₁.card : ℤ) - (S₂.card : ℤ))) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard_le
  rw [hLHS_eq]
  calc ∏ j : Fin d, f j
      ≤ ∏ j : Fin d, (if j ∈ Δ then (1 / 2 : ℝ) else 1) * (‖a j‖ ^ 2 + ‖b j‖ ^ 2) :=
          Finset.prod_le_prod₀ (fun j _ => by dsimp only [f]; split_ifs <;> positivity) (fun j _ => hf_le j)
    _ = (∏ j : Fin d, if j ∈ Δ then (1 / 2 : ℝ) else 1) * ∏ j : Fin d, (‖a j‖ ^ 2 + ‖b j‖ ^ 2) :=
          Finset.prod_mul_distrib
    _ = (1 / 2 : ℝ) ^ Δ.card * ∏ j : Fin d, (‖a j‖ ^ 2 + ‖b j‖ ^ 2) := by rw [hprod_half]
    _ ≤ (1 / 2 : ℝ) ^ (Int.natAbs ((S₁.card : ℤ) - (S₂.card : ℤ))) *
          ((∑ j : Fin d, (‖a j‖ ^ 2 + ‖b j‖ ^ 2)) / (d : ℝ)) ^ d :=
        mul_le_mul hhalf_pow hprod_le_h (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

/-- **Binary Pencil Sum-of-Squares Bound (core of Theorem D, Eq. (2))**:
For any two DISTINCT subsets `S₁ ≠ S₂` of `Fin d`,
`(∏_{j ∈ S₁} ‖a_j‖ ∏_{j ∉ S₁} ‖b_j‖)^2 + (∏_{j ∈ S₂} ‖a_j‖ ∏_{j ∉ S₂} ‖b_j‖)^2 ≤ h^d`! -/
theorem binary_pencil_subset_sum_sq_le {d : ℕ} (hd : 1 ≤ d) (a b : Fin d → ℂ)
    {S₁ S₂ : Finset (Fin d)} (hne : S₁ ≠ S₂) :
    ((∏ j ∈ S₁, ‖a j‖) * (∏ j ∈ S₁ᶜ, ‖b j‖)) ^ 2 +
      ((∏ j ∈ S₂, ‖a j‖) * (∏ j ∈ S₂ᶜ, ‖b j‖)) ^ 2 ≤
      ((∑ j : Fin d, (‖a j‖ ^ 2 + ‖b j‖ ^ 2)) / (d : ℝ)) ^ d := by
  classical
  -- Expand `∏ j, (‖a j‖^2 + ‖b j‖^2) = ∑_{S ⊆ univ} (∏_{j ∈ S} ‖a j‖^2) * (∏_{j ∉ S} ‖b j‖^2)`!
  have hexpand : ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
      (∏ j ∈ S, ‖a j‖ ^ 2) * (∏ j ∈ Finset.univ \ S, ‖b j‖ ^ 2) =
      ∏ j : Fin d, (‖a j‖ ^ 2 + ‖b j‖ ^ 2) := (Finset.prod_add (fun j => ‖a j‖ ^ 2) (fun j => ‖b j‖ ^ 2) Finset.univ).symm
  have hsub : ({S₁, S₂} : Finset (Finset (Fin d))) ⊆ (Finset.univ : Finset (Fin d)).powerset :=
    Finset.insert_subset (Finset.mem_powerset.mpr (Finset.subset_univ _))
      (Finset.singleton_subset_iff.mpr (Finset.mem_powerset.mpr (Finset.subset_univ _)))
  have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun S => (∏ j ∈ S, ‖a j‖ ^ 2) * (∏ j ∈ Finset.univ \ S, ‖b j‖ ^ 2))
    hsub fun S _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) (Finset.prod_nonneg fun _ _ => sq_nonneg _)
  rw [Finset.sum_pair hne, hexpand] at hsum_ge
  have hterm : ∀ S : Finset (Fin d),
      ((∏ j ∈ S, ‖a j‖) * (∏ j ∈ Sᶜ, ‖b j‖)) ^ 2 =
      (∏ j ∈ S, ‖a j‖ ^ 2) * (∏ j ∈ Finset.univ \ S, ‖b j‖ ^ 2) := fun S => by
    rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    have hc : Sᶜ = Finset.univ \ S := by ext j; simp
    rw [hc]
  rw [hterm S₁, hterm S₂]
  -- Reuse the AM–GM inequality from `binary_pencil_subset_prod_le` (with `S₁ = S₂`? No, prove directly via `am_gm_log_sum`!).
  have hprod_le : ∏ j : Fin d, (‖a j‖ ^ 2 + ‖b j‖ ^ 2) ≤
      ((∑ j : Fin d, (‖a j‖ ^ 2 + ‖b j‖ ^ 2)) / (d : ℝ)) ^ d := by
    by_cases hzero : ∃ j : Fin d, ‖a j‖ ^ 2 + ‖b j‖ ^ 2 = 0
    · obtain ⟨j₀, hj₀⟩ := hzero
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀]
      exact pow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Nat.cast_nonneg d)) d
    · push Not at hzero
      have hpos : ∀ j : Fin d, 0 < ‖a j‖ ^ 2 + ‖b j‖ ^ 2 := fun j =>
        lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm (hzero j))
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      set S := ∑ j : Fin d, (‖a j‖ ^ 2 + ‖b j‖ ^ 2)
      have hS_pos : 0 < S := Finset.sum_pos (fun j _ => hpos j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have ham := am_gm_log_sum Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j => ‖a j‖ ^ 2 + ‖b j‖ ^ 2) (fun j _ => hpos j) hS_pos le_rfl
      rw [Finset.card_univ, Fintype.card_fin] at ham
      have hlog_prod : ∑ j : Fin d, Real.log (‖a j‖ ^ 2 + ‖b j‖ ^ 2) =
          Real.log (∏ j : Fin d, (‖a j‖ ^ 2 + ‖b j‖ ^ 2)) :=
        (Real.log_prod fun j _ => (hpos j).ne').symm
      rw [hlog_prod, Real.log_div hd_pos.ne' hS_pos.ne'] at ham
      have hlog_le : Real.log (∏ j : Fin d, (‖a j‖ ^ 2 + ‖b j‖ ^ 2)) ≤ Real.log ((S / (d : ℝ)) ^ d) := by
        rw [Real.log_pow, Real.log_div hS_pos.ne' hd_pos.ne']
        linarith
      have hexp := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (Finset.prod_pos fun j _ => hpos j),
           Real.exp_log (pow_pos (div_pos hS_pos hd_pos) d)] at hexp
  exact hsum_ge.trans hprod_le

/-- **Sidon Property of `w_i = 3^i` (Girth `≥ 6` Lemma for Theorem C)**:
No nontrivial 4-cycle equation `3^a + 3^c = 3^b + 3^d` holds in `ℕ`. -/
theorem sidon_no_four_cycle {a b c d : ℕ} (h : 3 ^ a + 3 ^ c = 3 ^ b + 3 ^ d) :
    (a = b ∧ c = d) ∨ (a = d ∧ c = b) := by
  -- Proof by strong induction on `a + b + c + d`, checking `mod 3`!
  have hgen : ∀ n a b c d : ℕ, a + b + c + d ≤ n → 3 ^ a + 3 ^ c = 3 ^ b + 3 ^ d →
      (a = b ∧ c = d) ∨ (a = d ∧ c = b) := by
    intro n
    induction n with
    | zero =>
      intro a b c d hle _; left; omega
    | succ n ih =>
      intro a b c d hle heq
      -- Case split on whether each exponent is `0` or `≥ 1`!
      by_cases ha : a = 0 <;> by_cases hc : c = 0 <;> by_cases hb : b = 0 <;> by_cases hd : d = 0
      · left; omega
      · subst ha hc hb; simp at heq
        have : 3 ≤ 3 ^ d := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ d))
        omega
      · subst ha hc hd; simp at heq
        have : 3 ≤ 3 ^ b := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ b))
        omega
      · subst ha hc; simp at heq
        have h1 : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
        have h2 : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
        have h3 : 3 ∣ 2 := by rw [show (2 : ℕ) = 3 ^ b + 3 ^ d by omega]; exact dvd_add h1 h2
        omega
      · subst ha hb hd; simp at heq
        have : 3 ≤ 3 ^ c := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ c))
        omega
      · subst ha hb; left; refine ⟨rfl, ?_⟩
        have hpow : 3 ^ c = 3 ^ d := by omega
        exact Nat.pow_right_injective (by norm_num) hpow
      · subst ha hd; right; refine ⟨rfl, ?_⟩
        have hpow : 3 ^ c = 3 ^ b := by omega
        exact Nat.pow_right_injective (by norm_num) hpow
      · subst ha
        have h1 : 3 ∣ 3 ^ c := dvd_pow_self 3 (by omega)
        have h2 : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
        have h3 : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
        have h4 : 3 ∣ 1 + 3 ^ c := by rw [show 1 + 3 ^ c = 3 ^ b + 3 ^ d by simpa using heq]; exact dvd_add h2 h3
        have h5 : 3 ∣ 1 := (Nat.dvd_add_left h1).mp h4
        omega
      · subst hc hb hd; simp at heq
        have : 3 ≤ 3 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ a))
        omega
      · subst hc hb; right; refine ⟨?_, rfl⟩
        have hpow : 3 ^ a = 3 ^ d := by omega
        exact Nat.pow_right_injective (by norm_num) hpow
      · subst hc hd; left; refine ⟨?_, rfl⟩
        have hpow : 3 ^ a = 3 ^ b := by omega
        exact Nat.pow_right_injective (by norm_num) hpow
      · subst hc
        have h1 : 3 ∣ 3 ^ a := dvd_pow_self 3 (by omega)
        have h2 : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
        have h3 : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
        have h4 : 3 ∣ 3 ^ a + 1 := by rw [show 3 ^ a + 1 = 3 ^ b + 3 ^ d by simpa using heq]; exact dvd_add h2 h3
        have h5 : 3 ∣ 1 := (Nat.dvd_add_right h1).mp h4
        omega
      · subst hb hd
        have h1 : 3 ∣ 3 ^ a := dvd_pow_self 3 (by omega)
        have h2 : 3 ∣ 3 ^ c := dvd_pow_self 3 (by omega)
        have h3 : 3 ∣ 2 := by rw [show (2 : ℕ) = 3 ^ a + 3 ^ c by simpa using heq.symm]; exact dvd_add h1 h2
        omega
      · subst hb
        have h1 : 3 ∣ 3 ^ a := dvd_pow_self 3 (by omega)
        have h2 : 3 ∣ 3 ^ c := dvd_pow_self 3 (by omega)
        have h3 : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
        have h4 : 3 ∣ 1 + 3 ^ d := by rw [show 1 + 3 ^ d = 3 ^ a + 3 ^ c by simpa using heq.symm]; exact dvd_add h1 h2
        have h5 : 3 ∣ 1 := (Nat.dvd_add_left h3).mp h4
        omega
      · subst hd
        have h1 : 3 ∣ 3 ^ a := dvd_pow_self 3 (by omega)
        have h2 : 3 ∣ 3 ^ c := dvd_pow_self 3 (by omega)
        have h3 : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
        have h4 : 3 ∣ 3 ^ b + 1 := by rw [show 3 ^ b + 1 = 3 ^ a + 3 ^ c by simpa using heq.symm]; exact dvd_add h1 h2
        have h5 : 3 ∣ 1 := (Nat.dvd_add_right h3).mp h4
        omega
      · -- All 4 exponents are `≥ 1`: divide by `3` and apply IH!
        obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
        obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
        obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
        have heq' : 3 ^ a' + 3 ^ c' = 3 ^ b' + 3 ^ d' := by
          simp only [pow_succ] at heq; omega
        rcases ih a' b' c' d' (by omega) heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
  exact hgen (a + b + c + d) a b c d le_rfl h

/-- **Terminal Bipartite Forest Leaf Lemma (Proof 2, Section 7)**:
Suppose a nonempty finite edge set `E` maps to bipartite endpoints `(u e, v e) ∈ U × V` and
admits integer weight vectors `a : U → (E → ℤ)`, `b : V → (E → ℤ)` satisfying
`a (u e) + b (v e) = e_e` (the `e`-th unit basis vector). Then some active vertex in `U` or `V`
has degree `1` (pure rank-nullity proof!). -/
theorem bipartite_forest_has_leaf {E U V : Type*} [Fintype E] [Fintype U] [Fintype V]
    [DecidableEq E] [DecidableEq U] [DecidableEq V] [Nonempty E]
    (u : E → U) (v : E → V)
    (a : U → (E → ℤ)) (b : V → (E → ℤ))
    (hgrad : ∀ e : E, a (u e) + b (v e) = Pi.single e 1) :
    (∃ x : U, (Finset.univ.filter fun e : E => u e = x).card = 1) ∨
    (∃ y : V, (Finset.univ.filter fun e : E => v e = y).card = 1) := by
  let U₀ : Finset U := Finset.univ.image u
  let V₀ : Finset V := Finset.univ.image v
  -- Linear map `Φ : (U₀ → ℚ) × (V₀ → ℚ) →ₗ[ℚ] (E → ℚ)` sending `(α, β) ↦ (e ↦ α(u e) + β(v e))`!
  let Φ : ((U₀ → ℚ) × (V₀ → ℚ)) →ₗ[ℚ] (E → ℚ) :=
    { toFun := fun p e => p.1 ⟨u e, Finset.mem_image_of_mem u (Finset.mem_univ e)⟩ +
                         p.2 ⟨v e, Finset.mem_image_of_mem v (Finset.mem_univ e)⟩
      map_add' := fun p q => by ext e; simp; ring
      map_smul' := fun c p => by ext e; simp; ring }
  -- `Φ` is surjective (every basis vector `Pi.single e₀ 1` is hit by `(a · e₀, b · e₀)`)!
  have hsurj : LinearMap.range Φ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    have hy : y = ∑ e₀ : E, y e₀ • Pi.single e₀ (1 : ℚ) := by
      ext e; simp [Finset.sum_apply, Pi.single_apply]
    rw [hy]
    refine Submodule.sum_mem _ fun e₀ _ => Submodule.smul_mem _ _ ?_
    refine ⟨(fun x => (a x.1 e₀ : ℚ), fun z => (b z.1 e₀ : ℚ)), ?_⟩
    ext e
    have h1 := congrFun (hgrad e) e₀
    simp only [Pi.add_apply, Pi.single_apply] at h1
    change (a (u e) e₀ : ℚ) + (b (v e) e₀ : ℚ) = Pi.single (M := fun _ => ℚ) e₀ (1 : ℚ) e
    rw [← Int.cast_add, h1, Pi.single_apply]
    by_cases he : e = e₀
    · subst he; simp
    · simp [he, Ne.symm he]
  -- `ker Φ ≠ ⊥` (contains `(1, -1)` since `U₀, V₀` are nonempty)!
  have hker_pos : 1 ≤ Module.finrank ℚ (LinearMap.ker Φ) := by
    obtain ⟨e₀⟩ := ‹Nonempty E›
    have hne : ((fun _ : U₀ => (1 : ℚ)), (fun _ : V₀ => (-1 : ℚ))) ≠ 0 := by
      intro h0
      have := congrFun (congrArg Prod.fst h0) ⟨u e₀, Finset.mem_image_of_mem u (Finset.mem_univ e₀)⟩
      norm_num at this
    have hmem : ((fun _ : U₀ => (1 : ℚ)), (fun _ : V₀ => (-1 : ℚ))) ∈ LinearMap.ker Φ := by
      rw [LinearMap.mem_ker]; ext e; simp [Φ]
    have hnebot : LinearMap.ker Φ ≠ ⊥ := fun hbot => hne ((Submodule.mem_bot ℚ).mp (hbot ▸ hmem))
    exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hnebot)
  -- Rank-nullity gives `|E| + 1 ≤ |U₀| + |V₀|`!
  have hcard_lt : Fintype.card E + 1 ≤ U₀.card + V₀.card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hsurj, finrank_top, Module.finrank_pi, Module.finrank_prod,
        Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at hrn
    omega
  -- If every active vertex had degree `≥ 2`, then `2 * |U₀| ≤ |E|` and `2 * |V₀| ≤ |E|`, contradiction!
  by_contra hno
  push Not at hno
  have hU_ge2 : ∀ x ∈ U₀, 2 ≤ (Finset.univ.filter fun e : E => u e = x).card := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
    have hpos : 0 < (Finset.univ.filter fun e' : E => u e' = u e).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩
    have hne1 := hno.1 (u e)
    omega
  have hV_ge2 : ∀ y ∈ V₀, 2 ≤ (Finset.univ.filter fun e : E => v e = y).card := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨e, _, rfl⟩
    have hpos : 0 < (Finset.univ.filter fun e' : E => v e' = v e).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩
    have hne1 := hno.2 (v e)
    omega
  have hsumU : ∑ x ∈ U₀, (Finset.univ.filter fun e : E => u e = x).card = Fintype.card E := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e; simp [U₀]
    · intro x₁ _ x₂ _ hne; exact Finset.disjoint_filter.mpr fun e _ h1 h2 => hne (h1.symm.trans h2)
  have hsumV : ∑ y ∈ V₀, (Finset.univ.filter fun e : E => v e = y).card = Fintype.card E := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e; simp [V₀]
    · intro y₁ _ y₂ _ hne; exact Finset.disjoint_filter.mpr fun e _ h1 h2 => hne (h1.symm.trans h2)
  have h2U : 2 * U₀.card ≤ Fintype.card E := by
    calc 2 * U₀.card = ∑ _ ∈ U₀, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ U₀, (Finset.univ.filter fun e : E => u e = x).card := Finset.sum_le_sum hU_ge2
      _ = Fintype.card E := hsumU
  have h2V : 2 * V₀.card ≤ Fintype.card E := by
    calc 2 * V₀.card = ∑ _ ∈ V₀, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ V₀, (Finset.univ.filter fun e : E => v e = y).card := Finset.sum_le_sum hV_ge2
      _ = Fintype.card E := hsumV
  omega

/-- **Circulation `ℓ¹ ≥ 6` Bound on 4-Cycle-Free Bipartite Graphs (core of Theorem C)**:
If `E ⊆ U × V` has no 4-cycles and `f : U → V → ℝ` is supported on `E`, has zero row and column
sums, and satisfies `|f u₀ v₀| = c` at some `(u₀, v₀) ∈ E`, then `∑_{u, v} |f u v| ≥ 6 * |f u₀ v₀|`!
Proved via the elementary `3 × 3` block-partition identity
`[[+c, -c, 0], [-c, 0, +c], [0, +c, -c]]`. -/
theorem bipartite_girth6_circulation_l1_ge_six {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V]
    (E : U → V → Prop) [DecidableRel E]
    (hno4 : ∀ u₁ u₂ : U, ∀ v₁ v₂ : V, E u₁ v₁ → E u₁ v₂ → E u₂ v₂ → E u₂ v₁ → u₁ = u₂ ∨ v₁ = v₂)
    (f : U → V → ℝ)
    (hsupp : ∀ u v, ¬ E u v → f u v = 0)
    (hrow : ∀ u : U, ∑ v : V, f u v = 0)
    (hcol : ∀ v : V, ∑ u : U, f u v = 0)
    (u₀ : U) (v₀ : V) (hE0 : E u₀ v₀) :
    6 * |f u₀ v₀| ≤ ∑ u : U, ∑ v : V, |f u v| := by
  let U₀ : Finset U := {u₀}
  let U₁ : Finset U := Finset.univ.filter fun u => u ≠ u₀ ∧ E u v₀
  let U₂ : Finset U := Finset.univ.filter fun u => u ≠ u₀ ∧ ¬ E u v₀
  let V₀ : Finset V := {v₀}
  let V₁ : Finset V := Finset.univ.filter fun v => v ≠ v₀ ∧ E u₀ v
  let V₂ : Finset V := Finset.univ.filter fun v => v ≠ v₀ ∧ ¬ E u₀ v
  -- Partition `univ : Finset U = U₀ ⊔ U₁ ⊔ U₂` and `univ : Finset V = V₀ ⊔ V₁ ⊔ V₂`!
  have hU_part : ∀ g : U → ℝ, ∑ u : U, g u = g u₀ + (∑ u ∈ U₁, g u) + ∑ u ∈ U₂, g u := fun g => by
    have hdisj12 : Disjoint U₁ U₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
    have hdisj0 : Disjoint U₀ (U₁ ∪ U₂) := Finset.disjoint_left.mpr fun u hu0 hu12 => by
      rw [Finset.mem_singleton] at hu0; subst hu0
      rcases Finset.mem_union.mp hu12 with h1 | h2
      · exact (Finset.mem_filter.mp h1).2.1 rfl
      · exact (Finset.mem_filter.mp h2).2.1 rfl
    have hunion : (Finset.univ : Finset U) = U₀ ∪ (U₁ ∪ U₂) := by
      ext u; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        true_and, U₀, U₁, U₂, true_iff]; tauto
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj0, Finset.sum_union hdisj12, Finset.sum_singleton, add_assoc]
  have hV_part : ∀ g : V → ℝ, ∑ v : V, g v = g v₀ + (∑ v ∈ V₁, g v) + ∑ v ∈ V₂, g v := fun g => by
    have hdisj12 : Disjoint V₁ V₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
    have hdisj0 : Disjoint V₀ (V₁ ∪ V₂) := Finset.disjoint_left.mpr fun v hv0 hv12 => by
      rw [Finset.mem_singleton] at hv0; subst hv0
      rcases Finset.mem_union.mp hv12 with h1 | h2
      · exact (Finset.mem_filter.mp h1).2.1 rfl
      · exact (Finset.mem_filter.mp h2).2.1 rfl
    have hunion : (Finset.univ : Finset V) = V₀ ∪ (V₁ ∪ V₂) := by
      ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        true_and, V₀, V₁, V₂, true_iff]; tauto
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj0, Finset.sum_union hdisj12, Finset.sum_singleton, add_assoc]
  -- Three zero blocks!
  have hz_02 : ∀ v ∈ V₂, f u₀ v = 0 := fun v hv => hsupp u₀ v (Finset.mem_filter.mp hv).2.2
  have hz_20 : ∀ u ∈ U₂, f u v₀ = 0 := fun u hu => hsupp u v₀ (Finset.mem_filter.mp hu).2.2
  have hz_11 : ∀ u ∈ U₁, ∀ v ∈ V₁, f u v = 0 := fun u hu v hv => by
    apply hsupp u v
    intro hEuv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    rcases hno4 u₀ u v₀ v hE0 hv'.2 hEuv hu'.2 with heq | heq
    · exact hu'.1 heq.symm
    · exact hv'.1 heq.symm
  -- Compute the 6 nonzero signed block sums!
  set c := f u₀ v₀
  have hs_01 : ∑ v ∈ V₁, f u₀ v = -c := by
    have h0 := hrow u₀; rw [hV_part] at h0
    have h2 : ∑ v ∈ V₂, f u₀ v = 0 := Finset.sum_eq_zero hz_02
    linarith
  have hs_10 : ∑ u ∈ U₁, f u v₀ = -c := by
    have h0 := hcol v₀; rw [hU_part] at h0
    have h2 : ∑ u ∈ U₂, f u v₀ = 0 := Finset.sum_eq_zero hz_20
    linarith
  have hs_12 : ∑ u ∈ U₁, ∑ v ∈ V₂, f u v = c := by
    have hrow1 : ∀ u ∈ U₁, ∑ v ∈ V₂, f u v = -f u v₀ := fun u hu => by
      have h0 := hrow u; rw [hV_part] at h0
      have h1 : ∑ v ∈ V₁, f u v = 0 := Finset.sum_eq_zero fun v hv => hz_11 u hu v hv
      linarith
    rw [Finset.sum_congr rfl hrow1, Finset.sum_neg_distrib, hs_10, neg_neg]
  have hs_21 : ∑ u ∈ U₂, ∑ v ∈ V₁, f u v = c := by
    rw [Finset.sum_comm]
    have hcol1 : ∀ v ∈ V₁, ∑ u ∈ U₂, f u v = -f u₀ v := fun v hv => by
      have h0 := hcol v; rw [hU_part] at h0
      have h1 : ∑ u ∈ U₁, f u v = 0 := Finset.sum_eq_zero fun u hu => hz_11 u hu v hv
      linarith
    rw [Finset.sum_congr rfl hcol1, Finset.sum_neg_distrib, hs_01, neg_neg]
  have hs_22 : ∑ u ∈ U₂, ∑ v ∈ V₂, f u v = -c := by
    have hrow2 : ∀ u ∈ U₂, ∑ v ∈ V₂, f u v = -(∑ v ∈ V₁, f u v) := fun u hu => by
      have h0 := hrow u; rw [hV_part] at h0
      rw [hz_20 u hu] at h0; linarith
    rw [Finset.sum_congr rfl hrow2, Finset.sum_neg_distrib, hs_21]
  -- Apply the triangle inequality to each of the 6 disjoint blocks!
  have hb_01 : |c| ≤ ∑ v ∈ V₁, |f u₀ v| := by
    calc |c| = |-c| := (abs_neg c).symm
      _ = |∑ v ∈ V₁, f u₀ v| := by rw [hs_01]
      _ ≤ ∑ v ∈ V₁, |f u₀ v| := Finset.abs_sum_le_sum_abs _ _
  have hb_10 : |c| ≤ ∑ u ∈ U₁, |f u v₀| := by
    calc |c| = |-c| := (abs_neg c).symm
      _ = |∑ u ∈ U₁, f u v₀| := by rw [hs_10]
      _ ≤ ∑ u ∈ U₁, |f u v₀| := Finset.abs_sum_le_sum_abs _ _
  have hb_12 : |c| ≤ ∑ u ∈ U₁, ∑ v ∈ V₂, |f u v| := by
    calc |c| = |∑ u ∈ U₁, ∑ v ∈ V₂, f u v| := by rw [hs_12]
      _ ≤ ∑ u ∈ U₁, |∑ v ∈ V₂, f u v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ U₁, ∑ v ∈ V₂, |f u v| := Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
  have hb_21 : |c| ≤ ∑ u ∈ U₂, ∑ v ∈ V₁, |f u v| := by
    calc |c| = |∑ u ∈ U₂, ∑ v ∈ V₁, f u v| := by rw [hs_21]
      _ ≤ ∑ u ∈ U₂, |∑ v ∈ V₁, f u v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ U₂, ∑ v ∈ V₁, |f u v| := Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
  have hb_22 : |c| ≤ ∑ u ∈ U₂, ∑ v ∈ V₂, |f u v| := by
    calc |c| = |-c| := (abs_neg c).symm
      _ = |∑ u ∈ U₂, ∑ v ∈ V₂, f u v| := by rw [hs_22]
      _ ≤ ∑ u ∈ U₂, |∑ v ∈ V₂, f u v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ U₂, ∑ v ∈ V₂, |f u v| := Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
  -- Expand the total `ℓ¹` sum into the `3 × 3` partition!
  have htot : ∑ u : U, ∑ v : V, |f u v| =
      |c| + (∑ v ∈ V₁, |f u₀ v|) + (∑ v ∈ V₂, |f u₀ v|) +
      ((∑ u ∈ U₁, |f u v₀|) + (∑ u ∈ U₁, ∑ v ∈ V₁, |f u v|) + (∑ u ∈ U₁, ∑ v ∈ V₂, |f u v|)) +
      ((∑ u ∈ U₂, |f u v₀|) + (∑ u ∈ U₂, ∑ v ∈ V₁, |f u v|) + (∑ u ∈ U₂, ∑ v ∈ V₂, |f u v|)) := by
    rw [hU_part (fun u => ∑ v : V, |f u v|)]
    simp_rw [hV_part (fun v => |f _ v|), Finset.sum_add_distrib]
    rfl
  rw [htot]
  have hnn1 : 0 ≤ ∑ v ∈ V₂, |f u₀ v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnn2 : 0 ≤ ∑ u ∈ U₁, ∑ v ∈ V₁, |f u v| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnn3 : 0 ≤ ∑ u ∈ U₂, |f u v₀| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

/-- **Counterexample to an Unconditional Free-Lift Deficit Lower Bound**:
For every integer `N ≥ 2`, the 1D tuple `(N, 1)` over any number field `K` has
`DB = (1/2) log(N^2 + 1)`, while the archimedean free-lift deficit `log(1 + 1/N^2)` is
strictly smaller than `(log 2) / 2` (and vanishes as `N → ∞`). -/
theorem free_lift_counterexample_1d {K : Type} [Field K] [NumberField K] (N : ℕ) (hN : 2 ≤ N) :
    let M : Fin 2 → Matrix (Fin 1) (Fin 1) K := ![Matrix.of ![![(N : K)]], 1]
    DB M = (1 / 2 : ℝ) * Real.log ((N : ℝ) ^ 2 + 1) ∧
    Real.log (1 + 1 / (N : ℝ) ^ 2) < (Real.log 2) / 2 := by
  intro M
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  constructor
  · -- Compute `qArch v M = √(N^2 + 1)` and `qFin w M = 1`!
    have harch_eq : ∀ v : InfinitePlace K, qArch v M = Real.sqrt ((N : ℝ) ^ 2 + 1) := by
      intro v
      have hM0 : M 0 0 0 = (N : K) := rfl
      have hM1 : M 1 0 0 = (1 : K) := rfl
      have hval : ∀ H G : Matrix (Fin 1) (Fin 1) ℂ, IsUnit H.det → IsUnit G.det →
          archObj v M H G = Real.sqrt ((N : ℝ) ^ 2 + 1) := by
        intro H G hH hG
        unfold archObj
        have hdet : ‖H.det * G.det‖ = ‖H 0 0 * G 0 0‖ := by simp [Matrix.det_fin_one]
        have hHG_pos : 0 < ‖H 0 0 * G 0 0‖ := by
          rw [← hdet]; exact norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
        have hfrob : ∑ i : Fin 2, frobNormSq (H * (M i).map v.embedding * G) =
            ‖H 0 0 * G 0 0‖ ^ 2 * ((N : ℝ) ^ 2 + 1) := by
          rw [Fin.sum_univ_two]
          have h0 : frobNormSq (H * (M 0).map v.embedding * G) = ‖H 0 0 * G 0 0‖ ^ 2 * (N : ℝ) ^ 2 := by
            unfold frobNormSq
            simp only [Fin.sum_univ_one, Matrix.mul_apply, Matrix.map_apply, hM0, map_natCast]
            have : H 0 0 * (N : ℂ) * G 0 0 = (H 0 0 * G 0 0) * ((N : ℝ) : ℂ) := by push_cast; ring
            rw [this, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hN_pos.le]
          have h1 : frobNormSq (H * (M 1).map v.embedding * G) = ‖H 0 0 * G 0 0‖ ^ 2 := by
            unfold frobNormSq
            simp only [Fin.sum_univ_one, Matrix.mul_apply, Matrix.map_apply, hM1, map_one, mul_one]
          rw [h0, h1]; ring
        rw [hfrob, hdet, Nat.cast_one, div_one, neg_div, div_one, Real.rpow_neg_one,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hHG_pos.le]
        field_simp [hHG_pos.ne']
      apply le_antisymm
      · exact (qArch_le v M (H := 1) (G := 1) (by rw [Matrix.det_one]; exact isUnit_one)
          (by rw [Matrix.det_one]; exact isUnit_one)).trans
          (hval 1 1 (by rw [Matrix.det_one]; exact isUnit_one) (by rw [Matrix.det_one]; exact isUnit_one)).le
      · exact (le_qArch_iff v M _).mpr fun H G hH hG => (hval H G hH hG).ge
    have hfin_eq : ∀ w : FinitePlace K, qFin w M = 1 := by
      intro w
      have hM0 : M 0 0 0 = (N : K) := rfl
      have hM1 : M 1 0 0 = (1 : K) := rfl
      have hwN : w (N : K) ≤ 1 := by
        have hnat : ∀ k : ℕ, w (k : K) ≤ 1 := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Nat.cast_succ]
            exact ((NonArchExt.trivial K w).nonarch (k : K) 1).trans (max_le ih (by simp))
        exact hnat N
      have hval : ∀ (e : NonArchExt K w) (H G : Matrix (Fin 1) (Fin 1) e.L), IsUnit H.det → IsUnit G.det →
          finObj w M e H G = 1 := by
        intro e H G hH hG
        unfold finObj
        have hdet : e.absVal (H.det * G.det) = e.absVal (H 0 0 * G 0 0) := by simp [Matrix.det_fin_one]
        have hHG_pos : 0 < e.absVal (H 0 0 * G 0 0) := by
          rw [← hdet]; exact e.absVal.pos (mul_ne_zero hH.ne_zero hG.ne_zero)
        have hmax_eq : tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G) = e.absVal (H 0 0 * G 0 0) := by
          apply le_antisymm
          · rw [tupleMaxEntry_le_iff _ _ hHG_pos.le]
            intro i p q; fin_cases p; fin_cases q
            simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply]
            change e.absVal (H 0 0 * e.emb (M i 0 0) * G 0 0) ≤ e.absVal (H 0 0 * G 0 0)
            have : H 0 0 * e.emb (M i 0 0) * G 0 0 = (H 0 0 * G 0 0) * e.emb (M i 0 0) := by ring
            rw [this, map_mul, e.extends_v]
            fin_cases i
            · change e.absVal (H 0 0 * G 0 0) * w (M 0 0 0) ≤ e.absVal (H 0 0 * G 0 0)
              rw [hM0]; exact (mul_le_mul_of_nonneg_left hwN hHG_pos.le).trans (mul_one _).le
            · change e.absVal (H 0 0 * G 0 0) * w (M 1 0 0) ≤ e.absVal (H 0 0 * G 0 0)
              rw [hM1, map_one, mul_one]
          · have h1 := entry_le_tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G) 1 0 0
            simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, hM1, map_one, mul_one] at h1
            exact h1
        rw [hmax_eq, hdet, Nat.cast_one, neg_div, div_one, Real.rpow_neg_one, mul_inv_cancel₀ hHG_pos.ne']
      apply le_antisymm
      · exact (qFin_le w M (NonArchExt.trivial K w) (H := 1) (G := 1)
          (by rw [Matrix.det_one]; exact isUnit_one) (by rw [Matrix.det_one]; exact isUnit_one)).trans
          (hval (NonArchExt.trivial K w) 1 1 (by rw [Matrix.det_one]; exact isUnit_one)
            (by rw [Matrix.det_one]; exact isUnit_one)).le
      · exact (le_qFin_iff w M 1).mpr fun e H G hH hG => (hval e H G hH hG).ge
    unfold DB
    simp_rw [harch_eq, hfin_eq, Real.log_one, mul_zero, tsum_zero, add_zero,
      ← Finset.sum_mul, sum_infWeight_eq_one, one_mul, Real.log_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2 + 1)]
    push_cast; ring
  · -- `(1 + 1/N^2)^2 ≤ (5/4)^2 = 25/16 < 2`, so `log(1 + 1/N^2) < (log 2)/2`!
    have hsq_lt : (1 + 1 / (N : ℝ) ^ 2) ^ 2 < 2 := by
      have hinv : 1 / (N : ℝ) ^ 2 ≤ 1 / 4 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]
        nlinarith
      have hpos : 0 ≤ 1 + 1 / (N : ℝ) ^ 2 := by positivity
      have hle : 1 + 1 / (N : ℝ) ^ 2 ≤ 5 / 4 := by linarith
      nlinarith
    have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (1 + 1 / (N : ℝ) ^ 2) ^ 2) hsq_lt
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith

end Proof2AndTheoremCDLemmas

/-! ## Section 4: Exact Dimension-2 Strictly-Full Minimum (`DB ≥ log 2` and Sharp Witness)

Every strictly full `2 × 2` tuple `M` over any number field `K` satisfies `DB M ≥ log 2`,
strictly improving Theorem B's uniform bound `log (3/2)` at `D = 2`. Equality holds over every
number field `K` for `M = (E_{00}, E_{11}, [[1,1],[1,1]])`. -/
section Dim2ExactMinimum

/-- `2 × 2` determinant of two vectors in `Fin 2 → R`. -/
def det2 {R : Type*} [CommRing R] (u v : Fin 2 → R) : R :=
  u 0 * v 1 - u 1 * v 0

/-- Any rank-1 `2 × 2` matrix over a field factors as an outer product `u ⊗ v`. -/
private lemma exists_rank_one_factor {K : Type*} [Field K] {A : Matrix (Fin 2) (Fin 2) K}
    (hrk : Module.finrank K (LinearMap.range (Matrix.toLin' A)) = 1) :
    ∃ u v : Fin 2 → K, A = Matrix.of (fun r c => u r * v c) := by
  have hne : (LinearMap.range (Matrix.toLin' A)) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hrk; omega
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hspan_le : Submodule.span K {u} ≤ LinearMap.range (Matrix.toLin' A) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem)
  have hspan_eq : Submodule.span K {u} = LinearMap.range (Matrix.toLin' A) :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton hu_ne, hrk])
  have hcol : ∀ c : Fin 2, ∃ s : K, s • u = A *ᵥ Pi.single c 1 := by
    intro c
    have hmem : A *ᵥ Pi.single c 1 ∈ Submodule.span K {u} := by
      rw [hspan_eq]
      exact ⟨Pi.single c 1, rfl⟩
    exact Submodule.mem_span_singleton.mp hmem
  choose v hv using hcol
  refine ⟨u, v, ?_⟩
  ext r c
  have hrc := congrFun (hv c) r
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, op_smul_eq_smul, one_smul,
    Matrix.col_apply] at hrc
  simpa [Matrix.of_apply, mul_comm] using hrc.symm

/-- Lagrange/Cauchy–Binet bound for three vectors in `ℂ²`:
`∑_{r<s} ‖det2 (a r) (a s)‖² ≤ (∑_k ‖a k‖²)² / 4`. -/
private lemma three_vec2_det_sq_sum_le (a : Fin 3 → Fin 2 → ℂ) :
    ‖det2 (a 0) (a 1)‖ ^ 2 + ‖det2 (a 0) (a 2)‖ ^ 2 + ‖det2 (a 1) (a 2)‖ ^ 2 ≤
      (∑ k : Fin 3, (‖a k 0‖ ^ 2 + ‖a k 1‖ ^ 2)) ^ 2 / 4 := by
  let P : ℝ := ∑ k : Fin 3, ‖a k 0‖ ^ 2
  let Q : ℝ := ∑ k : Fin 3, ‖a k 1‖ ^ 2
  let R : ℂ := ∑ k : Fin 3, a k 0 * starRingEnd ℂ (a k 1)
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have hid_C : ((‖det2 (a 0) (a 1)‖ ^ 2 + ‖det2 (a 0) (a 2)‖ ^ 2 +
      ‖det2 (a 1) (a 2)‖ ^ 2 + ‖R‖ ^ 2 : ℝ) : ℂ) = ((P * Q : ℝ) : ℂ) := by
    simp only [Complex.ofReal_add, Complex.ofReal_mul, P, Q, R, Fin.sum_univ_three, det2,
      hnorm_sq, map_add, map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hid : ‖det2 (a 0) (a 1)‖ ^ 2 + ‖det2 (a 0) (a 2)‖ ^ 2 + ‖det2 (a 1) (a 2)‖ ^ 2 +
      ‖R‖ ^ 2 = P * Q := Complex.ofReal_injective hid_C
  have hPQ : P + Q = ∑ k : Fin 3, (‖a k 0‖ ^ 2 + ‖a k 1‖ ^ 2) := by
    simp only [P, Q, Finset.sum_add_distrib]
  have hR_nn : 0 ≤ ‖R‖ ^ 2 := sq_nonneg _
  rw [← hPQ]
  nlinarith [sq_nonneg (P - Q)]

/-- Elementary 3-term AM–GM in polynomial form: `27 * x * y * z ≤ (x + y + z)^3` for `x, y, z ≥ 0`. -/
private lemma am_gm_three_cube {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
  let a := x ^ ((1 : ℝ) / 3)
  let b := y ^ ((1 : ℝ) / 3)
  let c := z ^ ((1 : ℝ) / 3)
  have ha : 0 ≤ a := Real.rpow_nonneg hx _
  have hb : 0 ≤ b := Real.rpow_nonneg hy _
  have hc : 0 ≤ c := Real.rpow_nonneg hz _
  have ha3 : a ^ 3 = x := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hb3 : b ^ 3 = y := by
    dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  have hc3 : c ^ 3 = z := by
    dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num
  have h1 : 3 * (a * b * c) ≤ x + y + z := by
    rw [← ha3, ← hb3, ← hc3]
    have hfact : a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c) =
        (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by ring
    have hnn : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by positivity
    linarith
  have hpow := pow_le_pow_left₀ (by positivity) h1 3
  have hL : (3 * (a * b * c)) ^ 3 = 27 * (x * y * z) := by
    calc (3 * (a * b * c)) ^ 3 = 27 * (a ^ 3 * b ^ 3 * c ^ 3) := by ring
      _ = 27 * (x * y * z) := by rw [ha3, hb3, hc3]
  linarith

/-- Archimedean local lower bound for 3 rank-1 slices in `M_2(K)`:
`8 * ‖v (c₀₁ * c₀₂ * c₁₂)‖ ≤ (qArch v M)^6`. -/
private lemma three_rank1_arch_sixth_le {K : Type} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (M : ι → Matrix (Fin 2) (Fin 2) K)
    (idx : Fin 3 → ι) (hinj : Function.Injective idx)
    (u v : Fin 3 → Fin 2 → K)
    (hfac : ∀ k, M (idx k) = Matrix.of (fun r c => u k r * v k c))
    (hu_ne : ∀ k, u k ≠ 0) (hv_ne : ∀ k, v k ≠ 0) (w : InfinitePlace K) :
    8 * ‖w.embedding ((det2 (u 0) (u 1) * det2 (v 0) (v 1)) *
      (det2 (u 0) (u 2) * det2 (v 0) (v 2)) *
      (det2 (u 1) (u 2) * det2 (v 1) (v 2)))‖ ≤ (qArch w M) ^ 6 := by
  classical
  set C : K := (det2 (u 0) (u 1) * det2 (v 0) (v 1)) *
    (det2 (u 0) (u 2) * det2 (v 0) (v 2)) *
    (det2 (u 1) (u 2) * det2 (v 1) (v 2))
  have hobj_bound : ∀ H G : Matrix (Fin 2) (Fin 2) ℂ, IsUnit H.det → IsUnit G.det →
      (8 * ‖w.embedding C‖) ^ ((1 : ℝ) / 6) ≤ archObj w M H G := by
    intro H G hH hG
    have hdet_pos : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
    let x : Fin 3 → Fin 2 → ℂ := fun k => H *ᵥ (fun r => w.embedding (u k r))
    let y : Fin 3 → Fin 2 → ℂ := fun k => Gᵀ *ᵥ (fun c => w.embedding (v k c))
    have hmul_eq : ∀ k r c, (H * (M (idx k)).map w.embedding * G) r c = x k r * y k c := by
      intro k r c
      simp only [x, y, hfac k, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_mul, Fin.sum_univ_two]
      ring
    have hnx_pos : ∀ k, 0 < Real.sqrt (‖x k 0‖ ^ 2 + ‖x k 1‖ ^ 2) := by
      intro k
      refine Real.sqrt_pos.mpr ?_
      have hx_ne : x k ≠ 0 := by
        intro hx0
        have hu_map_ne : (fun r => w.embedding (u k r)) ≠ 0 := by
          intro h0; apply hu_ne k; ext r
          exact w.embedding.injective (by simpa using congrFun h0 r)
        have hinv := congrArg (fun z => H⁻¹ *ᵥ z) hx0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hinv
        exact hu_map_ne hinv
      by_contra hle; push Not at hle
      have h0 : ‖x k 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x k 0‖, sq_nonneg ‖x k 1‖]
      have h1 : ‖x k 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x k 0‖, sq_nonneg ‖x k 1‖]
      apply hx_ne; ext r; fin_cases r
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hny_pos : ∀ k, 0 < Real.sqrt (‖y k 0‖ ^ 2 + ‖y k 1‖ ^ 2) := by
      intro k
      refine Real.sqrt_pos.mpr ?_
      have hy_ne : y k ≠ 0 := by
        intro hy0
        have hv_map_ne : (fun c => w.embedding (v k c)) ≠ 0 := by
          intro h0; apply hv_ne k; ext c
          exact w.embedding.injective (by simpa using congrFun h0 c)
        have hG_T : IsUnit Gᵀ.det := by rwa [Matrix.det_transpose]
        have hinv := congrArg (fun z => Gᵀ⁻¹ *ᵥ z) hy0
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG_T, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hinv
        exact hv_map_ne hinv
      by_contra hle; push Not at hle
      have h0 : ‖y k 0‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y k 0‖, sq_nonneg ‖y k 1‖]
      have h1 : ‖y k 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖y k 0‖, sq_nonneg ‖y k 1‖]
      apply hy_ne; ext c; fin_cases c
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    let nx : Fin 3 → ℝ := fun k => Real.sqrt (‖x k 0‖ ^ 2 + ‖x k 1‖ ^ 2)
    let ny : Fin 3 → ℝ := fun k => Real.sqrt (‖y k 0‖ ^ 2 + ‖y k 1‖ ^ 2)
    let s : Fin 3 → ℝ := fun k => Real.sqrt (ny k / nx k)
    have hs_pos : ∀ k, 0 < s k := fun k => Real.sqrt_pos.mpr (div_pos (hny_pos k) (hnx_pos k))
    let a : Fin 3 → Fin 2 → ℂ := fun k r => (s k : ℂ) * x k r
    let b : Fin 3 → Fin 2 → ℂ := fun k c => ((s k)⁻¹ : ℂ) * y k c
    let t : Fin 3 → ℝ := fun k => nx k * ny k
    have ht_pos : ∀ k, 0 < t k := fun k => mul_pos (hnx_pos k) (hny_pos k)
    have ha_norm : ∀ k, ‖a k 0‖ ^ 2 + ‖a k 1‖ ^ 2 = t k := by
      intro k
      have h1 : ‖(s k : ℂ)‖ ^ 2 = ny k / nx k := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hs_pos k).le, Real.sq_sqrt (div_nonneg (hny_pos k).le (hnx_pos k).le)]
      have h2 : ‖x k 0‖ ^ 2 + ‖x k 1‖ ^ 2 = nx k ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm
      simp only [a, norm_mul, mul_pow, h1]
      rw [← mul_add, h2]
      dsimp only [t]; field_simp [(hnx_pos k).ne']
    have hb_norm : ∀ k, ‖b k 0‖ ^ 2 + ‖b k 1‖ ^ 2 = t k := by
      intro k
      have h1 : ‖((s k)⁻¹ : ℂ)‖ ^ 2 = nx k / ny k := by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hs_pos k).le, inv_pow,
          Real.sq_sqrt (div_nonneg (hny_pos k).le (hnx_pos k).le), inv_div]
      have h2 : ‖y k 0‖ ^ 2 + ‖y k 1‖ ^ 2 = ny k ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm
      simp only [b, norm_mul, mul_pow, h1]
      rw [← mul_add, h2]
      dsimp only [t]; field_simp [(hny_pos k).ne']
    have hfrob_k : ∀ k, frobNormSq (H * (M (idx k)).map w.embedding * G) = t k ^ 2 := by
      intro k
      unfold frobNormSq
      simp only [Fin.sum_univ_two, hmul_eq, norm_mul, mul_pow]
      have hx2 : ‖x k 0‖ ^ 2 + ‖x k 1‖ ^ 2 = nx k ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have hy2 : ‖y k 0‖ ^ 2 + ‖y k 1‖ ^ 2 = ny k ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have hfac_eq : ‖x k 0‖ ^ 2 * ‖y k 0‖ ^ 2 + ‖x k 0‖ ^ 2 * ‖y k 1‖ ^ 2 +
          (‖x k 1‖ ^ 2 * ‖y k 0‖ ^ 2 + ‖x k 1‖ ^ 2 * ‖y k 1‖ ^ 2) =
          (‖x k 0‖ ^ 2 + ‖x k 1‖ ^ 2) * (‖y k 0‖ ^ 2 + ‖y k 1‖ ^ 2) := by ring
      rw [hfac_eq, hx2, hy2]; dsimp only [t]; ring
    let h := (∑ i : ι, frobNormSq (H * (M i).map w.embedding * G)) / 2
    have ht_sum_le : t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 ≤ 2 * h := by
      dsimp only [h]
      have hsub : ∑ k : Fin 3, frobNormSq (H * (M (idx k)).map w.embedding * G) ≤
          ∑ i : ι, frobNormSq (H * (M i).map w.embedding * G) := by
        rw [← Finset.sum_image (f := fun i => frobNormSq (H * (M i).map w.embedding * G))
          (fun a _ b _ hab => hinj hab)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => frobNormSq_nonneg _)
      simp only [Fin.sum_univ_three, hfrob_k] at hsub
      linarith
    have htsq : (t 0 + t 1 + t 2) ^ 2 ≤ 6 * h := by
      nlinarith [sq_nonneg (t 0 - t 1), sq_nonneg (t 0 - t 2), sq_nonneg (t 1 - t 2)]
    have hSA : ‖det2 (a 0) (a 1)‖ ^ 2 + ‖det2 (a 0) (a 2)‖ ^ 2 + ‖det2 (a 1) (a 2)‖ ^ 2 ≤
        3 * h / 2 := by
      have h1 := three_vec2_det_sq_sum_le a
      simp only [ha_norm, Fin.sum_univ_three] at h1
      linarith
    have hSB : ‖det2 (b 0) (b 1)‖ ^ 2 + ‖det2 (b 0) (b 2)‖ ^ 2 + ‖det2 (b 1) (b 2)‖ ^ 2 ≤
        3 * h / 2 := by
      have h1 := three_vec2_det_sq_sum_le b
      simp only [hb_norm, Fin.sum_univ_three] at h1
      linarith
    have hpair_eq : ∀ p q : Fin 3, det2 (a p) (a q) * det2 (b p) (b q) =
        H.det * G.det * w.embedding (det2 (u p) (u q) * det2 (v p) (v q)) := by
      intro p q
      have hsp : (s p : ℂ) * ((s p)⁻¹ : ℂ) = 1 := by
        norm_cast; exact mul_inv_cancel₀ (hs_pos p).ne'
      have hsq : (s q : ℂ) * ((s q)⁻¹ : ℂ) = 1 := by
        norm_cast; exact mul_inv_cancel₀ (hs_pos q).ne'
      have h1 : det2 (a p) (a q) * det2 (b p) (b q) = det2 (x p) (x q) * det2 (y p) (y q) := by
        have hstep : det2 (a p) (a q) * det2 (b p) (b q) =
            ((s p : ℂ) * ((s p)⁻¹ : ℂ)) * ((s q : ℂ) * ((s q)⁻¹ : ℂ)) *
              (det2 (x p) (x q) * det2 (y p) (y q)) := by
          simp only [det2, a, b]; ring
        rw [hstep, hsp, hsq, one_mul, one_mul]
      rw [h1]
      simp only [det2, x, y, Matrix.det_fin_two, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Fin.sum_univ_two, map_mul, map_sub]
      ring
    set d01 := ‖det2 (a 0) (a 1)‖ * ‖det2 (b 0) (b 1)‖
    set d02 := ‖det2 (a 0) (a 2)‖ * ‖det2 (b 0) (b 2)‖
    set d12 := ‖det2 (a 1) (a 2)‖ * ‖det2 (b 1) (b 2)‖
    have hsum_d : d01 + d02 + d12 ≤ 3 * h / 2 := by
      have h01 : 2 * d01 ≤ ‖det2 (a 0) (a 1)‖ ^ 2 + ‖det2 (b 0) (b 1)‖ ^ 2 := by
        dsimp only [d01]; nlinarith [sq_nonneg (‖det2 (a 0) (a 1)‖ - ‖det2 (b 0) (b 1)‖)]
      have h02 : 2 * d02 ≤ ‖det2 (a 0) (a 2)‖ ^ 2 + ‖det2 (b 0) (b 2)‖ ^ 2 := by
        dsimp only [d02]; nlinarith [sq_nonneg (‖det2 (a 0) (a 2)‖ - ‖det2 (b 0) (b 2)‖)]
      have h12 : 2 * d12 ≤ ‖det2 (a 1) (a 2)‖ ^ 2 + ‖det2 (b 1) (b 2)‖ ^ 2 := by
        dsimp only [d12]; nlinarith [sq_nonneg (‖det2 (a 1) (a 2)‖ - ‖det2 (b 1) (b 2)‖)]
      linarith
    have hprod_le : 8 * (d01 * d02 * d12) ≤ h ^ 3 := by
      have ham := am_gm_three_cube (x := d01) (y := d02) (z := d12) (by positivity) (by positivity) (by positivity)
      have hh_nn : 0 ≤ h := by
        dsimp only [h]; exact div_nonneg (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _) (by norm_num)
      have hcube := pow_le_pow_left₀ (by positivity) hsum_d 3
      nlinarith
    have hprod_eq : d01 * d02 * d12 = ‖H.det * G.det‖ ^ 3 * ‖w.embedding C‖ := by
      have h01 : d01 = ‖H.det * G.det‖ * ‖w.embedding (det2 (u 0) (u 1) * det2 (v 0) (v 1))‖ := by
        dsimp only [d01]; rw [← norm_mul, hpair_eq 0 1, norm_mul]
      have h02 : d02 = ‖H.det * G.det‖ * ‖w.embedding (det2 (u 0) (u 2) * det2 (v 0) (v 2))‖ := by
        dsimp only [d02]; rw [← norm_mul, hpair_eq 0 2, norm_mul]
      have h12 : d12 = ‖H.det * G.det‖ * ‖w.embedding (det2 (u 1) (u 2) * det2 (v 1) (v 2))‖ := by
        dsimp only [d12]; rw [← norm_mul, hpair_eq 1 2, norm_mul]
      rw [h01, h02, h12]; dsimp only [C]; simp only [map_mul, norm_mul]; ring
    rw [hprod_eq] at hprod_le
    have harch_nn : 0 ≤ archObj w M H G := by
      unfold archObj; exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    have harch6 : (archObj w M H G) ^ 6 = h ^ 3 / ‖H.det * G.det‖ ^ 3 := by
      have hh_nn : 0 ≤ h := by
        dsimp only [h]; exact div_nonneg (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _) (by norm_num)
      unfold archObj
      rw [mul_pow]
      have hsq : (Real.sqrt ((∑ i : ι, frobNormSq (H * (M i).map w.embedding * G)) / ((2 : ℕ) : ℝ))) ^ 6 = h ^ 3 := by
        have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
        rw [hcast]
        calc (Real.sqrt h) ^ 6 = ((Real.sqrt h) ^ 2) ^ 3 := by ring
          _ = h ^ 3 := by rw [Real.sq_sqrt hh_nn]
      have hdet6 : (‖H.det * G.det‖ ^ (-(1 : ℝ) / ((2 : ℕ) : ℝ))) ^ 6 = (‖H.det * G.det‖ ^ 3)⁻¹ := by
        rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hdet_pos.le]
        have hexp : -(1 : ℝ) / ((2 : ℕ) : ℝ) * (6 : ℕ) = (-3 : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg hdet_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hsq, hdet6, div_eq_mul_inv]
    have h8_le : 8 * ‖w.embedding C‖ ≤ (archObj w M H G) ^ 6 := by
      rw [harch6, le_div_iff₀ (pow_pos hdet_pos 3)]
      linarith
    have hrpow := Real.rpow_le_rpow (by positivity) h8_le (show (0 : ℝ) ≤ (1 : ℝ) / 6 by norm_num)
    rwa [← Real.rpow_natCast (archObj w M H G) 6, ← Real.rpow_mul harch_nn,
      show ((6 : ℕ) : ℝ) * ((1 : ℝ) / 6) = 1 by norm_num, Real.rpow_one] at hrpow
  have hq_ge : (8 * ‖w.embedding C‖) ^ ((1 : ℝ) / 6) ≤ qArch w M :=
    (le_qArch_iff w M _).mpr hobj_bound
  have hpow6 := pow_le_pow_left₀ (by positivity) hq_ge 6
  rwa [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity),
    show ((1 : ℝ) / 6) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hpow6

/-- Non-archimedean local lower bound for 3 rank-1 slices in `M_2(K)`:
`w (c₀₁ * c₀₂ * c₁₂) ≤ (qFin w M)^6`. -/
private lemma three_rank1_fin_sixth_le {K : Type} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] (M : ι → Matrix (Fin 2) (Fin 2) K)
    (idx : Fin 3 → ι)
    (u v : Fin 3 → Fin 2 → K)
    (hfac : ∀ k, M (idx k) = Matrix.of (fun r c => u k r * v k c))
    (w : FinitePlace K) :
    w ((det2 (u 0) (u 1) * det2 (v 0) (v 1)) *
      (det2 (u 0) (u 2) * det2 (v 0) (v 2)) *
      (det2 (u 1) (u 2) * det2 (v 1) (v 2))) ≤ (qFin w M) ^ 6 := by
  set C : K := (det2 (u 0) (u 1) * det2 (v 0) (v 1)) *
    (det2 (u 0) (u 2) * det2 (v 0) (v 2)) *
    (det2 (u 1) (u 2) * det2 (v 1) (v 2))
  have hobj_bound : ∀ (e : NonArchExt K w) (H G : Matrix (Fin 2) (Fin 2) e.L),
      IsUnit H.det → IsUnit G.det → (w C) ^ ((1 : ℝ) / 6) ≤ finObj w M e H G := by
    intro e H G hH hG
    set S := tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G)
    have hS_nn : 0 ≤ S := tupleMaxEntry_nonneg _ _
    have hdet_pos : 0 < e.absVal (H.det * G.det) := e.absVal.pos (mul_ne_zero hH.ne_zero hG.ne_zero)
    have hpair : ∀ p q : Fin 3,
        e.absVal (H.det * G.det) * w (det2 (u p) (u q) * det2 (v p) (v q)) ≤ S ^ 2 := by
      intro p q
      let X := H * (M (idx p)).map e.emb * G
      let Y := H * (M (idx q)).map e.emb * G
      have hid : H.det * G.det * e.emb (det2 (u p) (u q) * det2 (v p) (v q)) =
          X 0 0 * Y 1 1 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1 + X 1 1 * Y 0 0 := by
        simp only [X, Y, hfac p, hfac q, det2, Matrix.det_fin_two, Matrix.mul_apply,
          Matrix.map_apply, Matrix.of_apply, Fin.sum_univ_two, map_mul, map_sub]
        ring
      have hX_le : ∀ r c, e.absVal (X r c) ≤ S := fun r c =>
        entry_le_tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G) (idx p) r c
      have hY_le : ∀ r c, e.absVal (Y r c) ≤ S := fun r c =>
        entry_le_tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G) (idx q) r c
      have hterm : ∀ r₁ c₁ r₂ c₂, e.absVal (X r₁ c₁ * Y r₂ c₂) ≤ S ^ 2 := fun r₁ c₁ r₂ c₂ => by
        rw [map_mul, sq]
        exact mul_le_mul (hX_le r₁ c₁) (hY_le r₂ c₂) (e.absVal.nonneg _) hS_nn
      have hna : IsNonarchimedean e.absVal := e.nonarch
      have hsub_le : ∀ a b : e.L, e.absVal (a - b) ≤ max (e.absVal a) (e.absVal b) := fun a b => by
        rw [sub_eq_add_neg]; simpa [e.absVal.map_neg] using hna a (-b)
      rw [← e.extends_v, ← map_mul, hid]
      exact (hna _ _).trans (max_le
        ((hsub_le _ _).trans (max_le
          ((hsub_le _ _).trans (max_le (hterm 0 0 1 1) (hterm 0 1 1 0)))
          (hterm 1 0 0 1)))
        (hterm 1 1 0 0))
    have hmul3 : e.absVal (H.det * G.det) ^ 3 * w C ≤ S ^ 6 := by
      have h1 := hpair 0 1
      have h2 := hpair 0 2
      have h3 := hpair 1 2
      have hprod := mul_le_mul (mul_le_mul h1 h2 (mul_nonneg hdet_pos.le (w.val.nonneg _)) (sq_nonneg S))
        h3 (mul_nonneg hdet_pos.le (w.val.nonneg _)) (by positivity)
      have hL : (e.absVal (H.det * G.det) * w (det2 (u 0) (u 1) * det2 (v 0) (v 1))) *
          (e.absVal (H.det * G.det) * w (det2 (u 0) (u 2) * det2 (v 0) (v 2))) *
          (e.absVal (H.det * G.det) * w (det2 (u 1) (u 2) * det2 (v 1) (v 2))) =
          e.absVal (H.det * G.det) ^ 3 * w C := by
        dsimp only [C]; simp only [map_mul]; ring
      have hR : S ^ 2 * S ^ 2 * S ^ 2 = S ^ 6 := by ring
      linarith
    have hfin_nn : 0 ≤ finObj w M e H G := by
      unfold finObj; exact mul_nonneg hS_nn (Real.rpow_nonneg hdet_pos.le _)
    have hfin6 : (finObj w M e H G) ^ 6 = S ^ 6 / e.absVal (H.det * G.det) ^ 3 := by
      unfold finObj
      rw [mul_pow, ← Real.rpow_natCast (e.absVal (H.det * G.det) ^ (-(1 : ℝ) / ((2 : ℕ) : ℝ))) 6,
        ← Real.rpow_mul hdet_pos.le]
      have hexp : -(1 : ℝ) / ((2 : ℕ) : ℝ) * (6 : ℕ) = (-3 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hdet_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, div_eq_mul_inv]
    have hwC_le : w C ≤ (finObj w M e H G) ^ 6 := by
      rw [hfin6, le_div_iff₀ (pow_pos hdet_pos 3)]
      linarith
    have hrpow := Real.rpow_le_rpow (w.val.nonneg _) hwC_le (show (0 : ℝ) ≤ (1 : ℝ) / 6 by norm_num)
    rwa [← Real.rpow_natCast (finObj w M e H G) 6, ← Real.rpow_mul hfin_nn,
      show ((6 : ℕ) : ℝ) * ((1 : ℝ) / 6) = 1 by norm_num, Real.rpow_one] at hrpow
  have hq_ge : (w C) ^ ((1 : ℝ) / 6) ≤ qFin w M :=
    (le_qFin_iff w M _).mpr hobj_bound
  have hwC_nn : (0 : ℝ) ≤ w C := w.val.nonneg C
  have hpow6 := pow_le_pow_left₀ (Real.rpow_nonneg hwC_nn _) hq_ge 6
  rwa [← Real.rpow_natCast ((w C) ^ ((1 : ℝ) / 6)) 6, ← Real.rpow_mul hwC_nn,
    show ((1 : ℝ) / 6) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hpow6

/-- **Exact Dimension-2 Strictly-Full Minimum (`DB M ≥ log 2`)**:
Over every number field `K`, every strictly full `2 × 2` tuple `M` satisfies `DB M ≥ Real.log 2`,
strictly strengthening Theorem B's uniform bound `log (3/2)` at `D = 2`. -/
theorem dim2_strictlyFull_DB_ge_log_two {K : Type} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] {M : ι → Matrix (Fin 2) (Fin 2) K}
    (hstrict : IsStrictlyFull M) :
    Real.log 2 ≤ DB M := by
  classical
  set R := ∑ i : ι, Module.finrank K (LinearMap.range (Matrix.toLin' (M i)))
  by_cases hR4 : 4 ≤ R
  · -- Total rank ≥ 4: unstable source/target gives ≥ log 2, semistable both gives 4 exp(-x) ≤ 2!
    exact DB_ge_of_balanced_pair_bound (by omega) hstrict.1 fun P hfin hvert hhoriz =>
      dim2_rank_ge4_pair_bound hstrict hR4 P hfin hvert hhoriz
  · -- Total rank ≤ 3: strict fullness forces R = 3 with exactly 3 nonzero rank-1 slices!
    have hR3_ge : 3 ≤ R := sum_rank_ge_dim_add_one hstrict (by omega)
    have hR_eq : R = 3 := by omega
    have hrk_le1 : ∀ i : ι, Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) ≤ 1 := by
      intro i
      have hge := sum_rank_ge_dim_add_rank hstrict (by omega) i
      omega
    let S : Finset ι := Finset.univ.filter fun i =>
      Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) = 1
    have hS_card : S.card = 3 := by
      have hsum_eq : R = S.card := by
        dsimp only [R, S]
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hle := hrk_le1 i
        split_ifs with h1
        · exact h1
        · omega
      omega
    have hzero_outside : ∀ i : ι, i ∉ S → M i = 0 := by
      intro i hi
      have hne1 : Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) ≠ 1 := by
        simpa [S] using hi
      have hrk0 : Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) = 0 := by
        have := hrk_le1 i; omega
      have hbot : LinearMap.range (Matrix.toLin' (M i)) = ⊥ :=
        Submodule.finrank_eq_zero.mp hrk0
      ext r c
      have hmem : M i *ᵥ Pi.single c 1 ∈ LinearMap.range (Matrix.toLin' (M i)) :=
        ⟨Pi.single c 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hrc := congrFun hmem r
      simpa [Matrix.mulVec_single] using hrc
    -- Enumerate the 3 rank-1 slices via `Fin 3 ≃ S`!
    let eS : Fin 3 ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
    let idx : Fin 3 → ι := fun k => (eS k).1
    have hidx_inj : Function.Injective idx := fun a b hab => eS.injective (Subtype.ext hab)
    have hidx_rk : ∀ k : Fin 3, Module.finrank K (LinearMap.range (Matrix.toLin' (M (idx k)))) = 1 :=
      fun k => (Finset.mem_filter.mp (eS k).2).2
    have hfac_ex : ∀ k : Fin 3, ∃ uv : (Fin 2 → K) × (Fin 2 → K),
        M (idx k) = Matrix.of (fun r c => uv.1 r * uv.2 c) := fun k => by
      obtain ⟨u, v, huv⟩ := exists_rank_one_factor (hidx_rk k)
      exact ⟨(u, v), huv⟩
    choose uv huv using hfac_ex
    let u : Fin 3 → Fin 2 → K := fun k => (uv k).1
    let v : Fin 3 → Fin 2 → K := fun k => (uv k).2
    have hfac : ∀ k, M (idx k) = Matrix.of (fun r c => u k r * v k c) := huv
    have hu_ne : ∀ k, u k ≠ 0 := fun k hu0 => by
      have hM0 : M (idx k) = 0 := by rw [hfac k, hu0]; ext r c; simp
      have hrk := hidx_rk k
      rw [hM0, map_zero, LinearMap.range_zero, finrank_bot] at hrk; omega
    have hv_ne : ∀ k, v k ≠ 0 := fun k hv0 => by
      have hM0 : M (idx k) = 0 := by rw [hfac k, hv0]; ext r c; simp
      have hrk := hidx_rk k
      rw [hM0, map_zero, LinearMap.range_zero, finrank_bot] at hrk; omega
    -- Strict fullness forces every pair `v p, v q` (and `u p, u q`) to be linearly independent!
    have hdet_v_ne : ∀ p q : Fin 3, p ≠ q → det2 (v p) (v q) ≠ 0 := by
      intro p q hpq hdet0
      -- Pick a nonzero vector `x` orthogonal to `v p`: `x = ![v p 1, -v p 0]`!
      let x : Fin 2 → K := ![v p 1, -(v p 0)]
      have hx_ne : x ≠ 0 := by
        intro hx0; apply hv_ne p; ext c; fin_cases c
        · have := congrFun hx0 1; simp [x] at this; exact this
        · have := congrFun hx0 0; simp [x] at this; exact this
      have hvp_x : v p 0 * x 0 + v p 1 * x 1 = 0 := by simp [x]; ring
      have hvq_x : v q 0 * x 0 + v q 1 * x 1 = 0 := by
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hdef : det2 (v p) (v q) = v p 0 * v q 1 - v p 1 * v q 0 := rfl
        linear_combination hdef - hdet0
      have h3 : ∀ a b : Fin 3, a ≠ b → ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by decide
      obtain ⟨k, hkp, hkq⟩ := h3 p q hpq
      let U : Submodule K (Fin 2 → K) := Submodule.span K {x}
      have hU_dim : Module.finrank K U = 1 := finrank_span_singleton hx_ne
      have hU_ne_bot : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hU_dim; omega
      have hU_ne_top : U ≠ ⊤ := fun h => by
        rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hU_dim; omega
      have him_le : imageSpan M U ≤ Submodule.span K {u k} := by
        rw [imageSpan, iSup_le_iff]
        intro i
        rw [Submodule.map_le_iff_le_comap, Submodule.span_le, Set.singleton_subset_iff,
          SetLike.mem_coe, Submodule.mem_comap]
        by_cases hiS : i ∈ S
        · obtain ⟨j, hj⟩ : ∃ j : Fin 3, idx j = i := ⟨eS.symm ⟨i, hiS⟩, by simp [idx]⟩
          rw [← hj]
          have hmul : Matrix.toLin' (M (idx j)) x = (v j 0 * x 0 + v j 1 * x 1) • u j := by
            ext r; simp only [Matrix.toLin'_apply, hfac j, Matrix.mulVec, dotProduct,
              Matrix.of_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]; ring
          rw [hmul]
          by_cases hjp : j = p
          · rw [hjp, hvp_x, zero_smul]; exact Submodule.zero_mem _
          · by_cases hjq : j = q
            · rw [hjq, hvq_x, zero_smul]; exact Submodule.zero_mem _
            · have hjk : j = k := by fin_cases p <;> fin_cases q <;> fin_cases k <;> fin_cases j <;> omega
              rw [hjk]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        · rw [hzero_outside i hiS, map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
      have him_le1 : Module.finrank K (imageSpan M U) ≤ 1 :=
        (Submodule.finrank_mono him_le).trans (finrank_span_singleton (hu_ne k)).le
      have hlt := hstrict.2 U hU_ne_bot hU_ne_top
      omega
    -- Same argument on the strictly full transpose tuple `Mᵀ` gives `det2 (u p) (u q) ≠ 0`!
    have hdet_u_ne : ∀ p q : Fin 3, p ≠ q → det2 (u p) (u q) ≠ 0 := by
      intro p q hpq hdet0
      have hstrict_T := isStrictlyFull_transpose_of_isStrictlyFull hstrict
      let x : Fin 2 → K := ![u p 1, -(u p 0)]
      have hx_ne : x ≠ 0 := by
        intro hx0; apply hu_ne p; ext r; fin_cases r
        · have := congrFun hx0 1; simp [x] at this; exact this
        · have := congrFun hx0 0; simp [x] at this; exact this
      have hup_x : u p 0 * x 0 + u p 1 * x 1 = 0 := by simp [x]; ring
      have huq_x : u q 0 * x 0 + u q 1 * x 1 = 0 := by
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hdef : det2 (u p) (u q) = u p 0 * u q 1 - u p 1 * u q 0 := rfl
        linear_combination hdef - hdet0
      have h3 : ∀ a b : Fin 3, a ≠ b → ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by decide
      obtain ⟨k, hkp, hkq⟩ := h3 p q hpq
      let U : Submodule K (Fin 2 → K) := Submodule.span K {x}
      have hU_dim : Module.finrank K U = 1 := finrank_span_singleton hx_ne
      have hU_ne_bot : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hU_dim; omega
      have hU_ne_top : U ≠ ⊤ := fun h => by
        rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hU_dim; omega
      have him_le : imageSpan (fun i => (M i)ᵀ) U ≤ Submodule.span K {v k} := by
        rw [imageSpan, iSup_le_iff]
        intro i
        rw [Submodule.map_le_iff_le_comap, Submodule.span_le, Set.singleton_subset_iff,
          SetLike.mem_coe, Submodule.mem_comap]
        by_cases hiS : i ∈ S
        · obtain ⟨j, hj⟩ : ∃ j : Fin 3, idx j = i := ⟨eS.symm ⟨i, hiS⟩, by simp [idx]⟩
          rw [← hj]
          have hmul : Matrix.toLin' (M (idx j))ᵀ x = (u j 0 * x 0 + u j 1 * x 1) • v j := by
            ext c; simp only [Matrix.toLin'_apply, hfac j, Matrix.mulVec, dotProduct,
              Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]; ring
          rw [hmul]
          by_cases hjp : j = p
          · rw [hjp, hup_x, zero_smul]; exact Submodule.zero_mem _
          · by_cases hjq : j = q
            · rw [hjq, huq_x, zero_smul]; exact Submodule.zero_mem _
            · have hjk : j = k := by fin_cases p <;> fin_cases q <;> fin_cases k <;> fin_cases j <;> omega
              rw [hjk]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        · rw [hzero_outside i hiS, Matrix.transpose_zero, map_zero, LinearMap.zero_apply]
          exact Submodule.zero_mem _
      have him_le1 : Module.finrank K (imageSpan (fun i => (M i)ᵀ) U) ≤ 1 :=
        (Submodule.finrank_mono him_le).trans (finrank_span_singleton (hv_ne k)).le
      have hlt := hstrict_T.2 U hU_ne_bot hU_ne_top
      omega
    -- Apply `three_rank1_arch_sixth_le`, `three_rank1_fin_sixth_le`, and `log_product_formula`!
    set C : K := (det2 (u 0) (u 1) * det2 (v 0) (v 1)) *
      (det2 (u 0) (u 2) * det2 (v 0) (v 2)) *
      (det2 (u 1) (u 2) * det2 (v 1) (v 2))
    have hC_ne : C ≠ 0 :=
      mul_ne_zero (mul_ne_zero
        (mul_ne_zero (hdet_u_ne 0 1 (by decide)) (hdet_v_ne 0 1 (by decide)))
        (mul_ne_zero (hdet_u_ne 0 2 (by decide)) (hdet_v_ne 0 2 (by decide))))
        (mul_ne_zero (hdet_u_ne 1 2 (by decide)) (hdet_v_ne 1 2 (by decide)))
    have harch_log : ∀ w : InfinitePlace K,
        infWeight w * (3 * Real.log 2 + Real.log ‖w.embedding C‖) ≤
          6 * (infWeight w * Real.log (qArch w M)) := by
      intro w
      have hpos : 0 < 8 * ‖w.embedding C‖ :=
        mul_pos (by norm_num) (norm_pos_iff.mpr (map_ne_zero_iff _ w.embedding.injective |>.mpr hC_ne))
      have hle := Real.log_le_log hpos (three_rank1_arch_sixth_le M idx hidx_inj u v hfac hu_ne hv_ne w)
      rw [Real.log_mul (by norm_num) (norm_pos_iff.mpr (map_ne_zero_iff _ w.embedding.injective |>.mpr hC_ne)).ne',
        show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_pow] at hle
      push_cast at hle
      have hmul := mul_le_mul_of_nonneg_left hle (infWeight_nonneg w)
      linarith
    have hfin_log : ∀ w : FinitePlace K,
        finWeight K * Real.log (w C) ≤ 6 * (finWeight K * Real.log (qFin w M)) := by
      intro w
      have hpos : 0 < w C := FinitePlace.pos_iff.mpr hC_ne
      have hle := Real.log_le_log hpos (three_rank1_fin_sixth_le M idx u v hfac w)
      rw [Real.log_pow] at hle
      push_cast at hle
      have hmul := mul_le_mul_of_nonneg_left hle (finWeight_nonneg K)
      linarith
    have hsum_arch := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => harch_log w
    have hfin_supp : (Function.support (fun w : FinitePlace K => finWeight K * Real.log (w C))).Finite := by
      refine (FinitePlace.hasFiniteMulSupport hC_ne).subset fun w hw => ?_
      rw [Function.mem_support] at hw
      intro h1; exact hw (by dsimp only at h1; rw [h1, Real.log_one, mul_zero])
    have hfin_summable : Summable (fun w : FinitePlace K => finWeight K * Real.log (w C)) :=
      summable_of_ne_finset_zero (s := hfin_supp.toFinset) fun w hw => by
        by_contra hne
        exact hw (hfin_supp.mem_toFinset.mpr hne)
    have hsum_fin := Summable.tsum_le_tsum hfin_log hfin_summable
      ((summable_finWeight_log_qFin (by omega) hstrict.1).mul_left 6)
    rw [tsum_eq_finsum hfin_supp] at hsum_fin
    conv_rhs at hsum_fin => rw [tsum_mul_left]
    rw [← Finset.mul_sum] at hsum_arch
    have harch_split : ∑ w : InfinitePlace K, infWeight w * (3 * Real.log 2 + Real.log ‖w.embedding C‖) =
        3 * Real.log 2 + ∑ w : InfinitePlace K, infWeight w * Real.log (w C) := by
      have : ∀ w : InfinitePlace K, infWeight w * (3 * Real.log 2 + Real.log ‖w.embedding C‖) =
          infWeight w * (3 * Real.log 2) + infWeight w * Real.log (w C) := fun w => by
        rw [NumberField.InfinitePlace.norm_embedding_eq]; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
    rw [harch_split] at hsum_arch
    have hprod_zero := log_product_formula hC_ne
    have hDB_eq : DB M = 2 * ((∑ w : InfinitePlace K, infWeight w * Real.log (qArch w M)) +
        ∑' w : FinitePlace K, finWeight K * Real.log (qFin w M)) := by
      unfold DB; norm_num
    linarith

/-- The sharp `2 × 2` strictly full witness `M = (E_{00}, E_{11}, [[1,1],[1,1]])` over `K`. -/
def strictWitness2 (K : Type*) [CommRing K] : Fin 3 → Matrix (Fin 2) (Fin 2) K :=
  ![Matrix.of ![![1, 0], ![0, 0]], Matrix.of ![![0, 0], ![0, 1]], Matrix.of ![![1, 1], ![1, 1]]]

theorem strictWitness2_isStrictlyFull (K : Type*) [Field K] :
    IsStrictlyFull (strictWitness2 K) := by
  have h1 : ∀ x : Fin 2 → K, x ≠ 0 → imageSpan (strictWitness2 K) (Submodule.span K {x}) = ⊤ := by
    intro x hx
    rw [eq_top_iff]
    intro y _
    have hmem : ∀ i : Fin 3, (strictWitness2 K i) *ᵥ x ∈ imageSpan (strictWitness2 K) (Submodule.span K {x}) :=
      fun i => Submodule.mem_iSup_of_mem i ⟨x, Submodule.subset_span rfl, rfl⟩
    have hm0 : ![x 0, 0] ∈ imageSpan (strictWitness2 K) (Submodule.span K {x}) := by
      convert hmem 0 using 1; ext r; fin_cases r <;> simp [strictWitness2, Matrix.mulVec, dotProduct]
    have hm1 : ![0, x 1] ∈ imageSpan (strictWitness2 K) (Submodule.span K {x}) := by
      convert hmem 1 using 1; ext r; fin_cases r <;> simp [strictWitness2, Matrix.mulVec, dotProduct]
    have hm2 : ![x 0 + x 1, x 0 + x 1] ∈ imageSpan (strictWitness2 K) (Submodule.span K {x}) := by
      convert hmem 2 using 1; ext r; fin_cases r <;> simp [strictWitness2, Matrix.mulVec, dotProduct]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h1 => hx (by ext r; fin_cases r <;> assumption)
      rw [hx0, zero_add] at hm2
      have he1 : ![(0 : K), 1] ∈ imageSpan (strictWitness2 K) (Submodule.span K {x}) := by
        convert Submodule.smul_mem _ (x 1)⁻¹ hm1 using 1
        ext r; fin_cases r <;> simp [hx1]
      have he0 : ![(1 : K), 0] ∈ imageSpan (strictWitness2 K) (Submodule.span K {x}) := by
        convert Submodule.sub_mem _ (Submodule.smul_mem _ (x 1)⁻¹ hm2) he1 using 1
        ext r; fin_cases r <;> simp [hx1]
      convert Submodule.add_mem _ (Submodule.smul_mem _ (y 0) he0) (Submodule.smul_mem _ (y 1) he1) using 1
      ext r; fin_cases r <;> simp
    · by_cases hx1 : x 1 = 0
      · rw [hx1, add_zero] at hm2
        have he0 : ![(1 : K), 0] ∈ imageSpan (strictWitness2 K) (Submodule.span K {x}) := by
          convert Submodule.smul_mem _ (x 0)⁻¹ hm0 using 1
          ext r; fin_cases r <;> simp [hx0]
        have he1 : ![(0 : K), 1] ∈ imageSpan (strictWitness2 K) (Submodule.span K {x}) := by
          convert Submodule.sub_mem _ (Submodule.smul_mem _ (x 0)⁻¹ hm2) he0 using 1
          ext r; fin_cases r <;> simp [hx0]
        convert Submodule.add_mem _ (Submodule.smul_mem _ (y 0) he0) (Submodule.smul_mem _ (y 1) he1) using 1
        ext r; fin_cases r <;> simp
      · have he0 : ![(1 : K), 0] ∈ imageSpan (strictWitness2 K) (Submodule.span K {x}) := by
          convert Submodule.smul_mem _ (x 0)⁻¹ hm0 using 1
          ext r; fin_cases r <;> simp [hx0]
        have he1 : ![(0 : K), 1] ∈ imageSpan (strictWitness2 K) (Submodule.span K {x}) := by
          convert Submodule.smul_mem _ (x 1)⁻¹ hm1 using 1
          ext r; fin_cases r <;> simp [hx1]
        convert Submodule.add_mem _ (Submodule.smul_mem _ (y 0) he0) (Submodule.smul_mem _ (y 1) he1) using 1
        ext r; fin_cases r <;> simp
  have hne_top_eq : ∀ U : Submodule K (Fin 2 → K), U ≠ ⊥ → imageSpan (strictWitness2 K) U = ⊤ := by
    intro U hU
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    rw [eq_top_iff, ← h1 x hx0]
    exact iSup_mono fun i => Submodule.map_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxU))
  refine ⟨fun U => ?_, fun U hbot htop => ?_⟩
  · by_cases hU : U = ⊥
    · rw [hU, finrank_bot]; exact Nat.zero_le _
    · rw [hne_top_eq U hU, finrank_top]; exact Submodule.finrank_le U
  · rw [hne_top_eq U hbot, finrank_top, Module.finrank_pi, Fintype.card_fin]
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
    simpa [finrank_top, Module.finrank_pi, Fintype.card_fin] using hlt

/-- **Exact Sharpness at `D = 2`**: over every number field `K`,
`DB (strictWitness2 K) = Real.log 2`. -/
theorem strictWitness2_DB_eq_log_two (K : Type) [Field K] [NumberField K] :
    DB (strictWitness2 K) = Real.log 2 := by
  apply le_antisymm
  · -- Upper bound: `qArch v ≤ √2` via `H = [[1, -1/2], [0, √3/2]], G = Hᵀ`, and `qFin w ≤ 1` via `1, 1`!
    have harch_ub : ∀ v : InfinitePlace K, qArch v (strictWitness2 K) ≤ Real.sqrt 2 := by
      intro v
      let s : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
      let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -(1 / 2 : ℂ)], ![0, s]]
      let G : Matrix (Fin 2) (Fin 2) ℂ := Hᵀ
      have hs_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
      have hH_det : H.det = s := by simp [H, Matrix.det_fin_two]
      have hG_det : G.det = s := by simp [G, Matrix.det_transpose, hH_det]
      have hH_unit : IsUnit H.det := by
        rw [hH_det, isUnit_iff_ne_zero]; exact Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hG_unit : IsUnit G.det := by
        rw [hG_det, isUnit_iff_ne_zero]; exact Complex.ofReal_ne_zero.mpr hs_pos.ne'
      refine (qArch_le v (strictWitness2 K) hH_unit hG_unit).trans_eq ?_
      unfold archObj
      have hdet_norm : ‖H.det * G.det‖ = 3 / 4 := by
        rw [hH_det, hG_det, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      have hs_norm : ‖s‖ ^ 2 = 3 / 4 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      have hM0_map : (strictWitness2 K 0).map v.embedding = Matrix.of ![![(1 : ℂ), 0], ![0, 0]] := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [strictWitness2]
      have hM1_map : (strictWitness2 K 1).map v.embedding = Matrix.of ![![(0 : ℂ), 0], ![0, 1]] := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [strictWitness2]
      have hM2_map : (strictWitness2 K 2).map v.embedding = Matrix.of ![![(1 : ℂ), 1], ![1, 1]] := by
        ext r c; fin_cases r <;> fin_cases c <;> simp [strictWitness2]
      have hP0 : H * (strictWitness2 K 0).map v.embedding * G = Matrix.of ![![(1 : ℂ), 0], ![0, 0]] := by
        rw [hM0_map]; ext r c; fin_cases r <;> fin_cases c <;>
          simp [H, G, Matrix.mul_apply, Fin.sum_univ_two]
      have hP1 : H * (strictWitness2 K 1).map v.embedding * G =
          Matrix.of ![![(1 / 4 : ℂ), -(1 / 2 : ℂ) * s], ![-(1 / 2 : ℂ) * s, s * s]] := by
        rw [hM1_map]; ext r c; fin_cases r <;> fin_cases c <;>
          (simp only [H, G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.transpose_apply, Fin.zero_eta, Fin.mk_one,
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
      have hP2 : H * (strictWitness2 K 2).map v.embedding * G =
          Matrix.of ![![(1 / 4 : ℂ), (1 / 2 : ℂ) * s], ![(1 / 2 : ℂ) * s, s * s]] := by
        rw [hM2_map]; ext r c; fin_cases r <;> fin_cases c <;>
          (simp only [H, G, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.transpose_apply, Fin.zero_eta, Fin.mk_one,
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
      have hf0 : frobNormSq (H * (strictWitness2 K 0).map v.embedding * G) = 1 := by
        rw [hP0]; unfold frobNormSq; simp [Fin.sum_univ_two]
      have hf1 : frobNormSq (H * (strictWitness2 K 1).map v.embedding * G) = 1 := by
        rw [hP1]; unfold frobNormSq
        simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num [norm_mul, mul_pow, hs_norm]
      have hf2 : frobNormSq (H * (strictWitness2 K 2).map v.embedding * G) = 1 := by
        rw [hP2]; unfold frobNormSq
        simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num [norm_mul, mul_pow, hs_norm]
      rw [Fin.sum_univ_three, hf0, hf1, hf2, hdet_norm]
      have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hcast, show (1 + 1 + 1 : ℝ) / 2 = 3 / 2 by norm_num]
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, ← Real.sqrt_mul (by norm_num)]
      norm_num
    have hfin_ub : ∀ w : FinitePlace K, qFin w (strictWitness2 K) ≤ 1 := by
      intro w
      refine (qFin_le w (strictWitness2 K) (NonArchExt.trivial K w) (H := 1) (G := 1)
        (by rw [Matrix.det_one]; exact isUnit_one) (by rw [Matrix.det_one]; exact isUnit_one)).trans ?_
      unfold finObj
      simp only [Matrix.det_one, mul_one, map_one, Real.one_rpow, mul_one]
      rw [tupleMaxEntry_le_iff _ _ zero_le_one]
      intro i p q
      simp only [Matrix.one_mul, Matrix.map_apply]
      change w (strictWitness2 K i p q) ≤ 1
      fin_cases i <;> fin_cases p <;> fin_cases q <;> simp [strictWitness2]
    have hfull := (strictWitness2_isStrictlyFull K).1
    unfold DB
    have harch_sum : ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v (strictWitness2 K)) ≤
        Real.log (Real.sqrt 2) := by
      calc ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v (strictWitness2 K))
          ≤ ∑ v : InfinitePlace K, infWeight v * Real.log (Real.sqrt 2) :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
              (Real.log_le_log (qArch_pos (by omega) hfull v) (harch_ub v)) (infWeight_nonneg v)
        _ = Real.log (Real.sqrt 2) := by rw [← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
    have hfin_sum : ∑' w : FinitePlace K, finWeight K * Real.log (qFin w (strictWitness2 K)) ≤ 0 := by
      refine Summable.tsum_le_tsum ?_ (summable_finWeight_log_qFin (by omega) hfull) summable_zero |>.trans (by simp)
      intro w
      exact mul_nonpos_of_nonneg_of_nonpos (finWeight_nonneg K)
        (Real.log_nonpos (qFin_pos (by omega) hfull w).le (hfin_ub w))
    rw [Real.log_sqrt (by norm_num)] at harch_sum
    push_cast
    linarith
  · exact dim2_strictlyFull_DB_ge_log_two (strictWitness2_isStrictlyFull K)

end Dim2ExactMinimum

end SharpOperatorGap
