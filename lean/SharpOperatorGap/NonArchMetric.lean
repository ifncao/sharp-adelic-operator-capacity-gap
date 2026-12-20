import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Tactic
import SharpOperatorGap.Algebraic

/-!
# Non-Archimedean Exterior Max Norms and the Max-Pivot Lemma

For any field `L` equipped with a non-archimedean absolute value `v : AbsoluteValue L ℝ`,
we define the exterior maximum norm `extMaxNorm v B` of a `D × r` matrix `B` as the
maximum of `v (det B_I)` over all `r`-element injections `I : Fin r ↪ Fin D`.

Using a single elementary pivot normalization (multiplying `B` on the right by `B_{I₀}⁻¹`
for a maximizing minor `I₀`), we prove without DVR/Smith-form machinery:
- `extMaxNorm_mul_right`: multiplicative covariance under right `GL_r(L)` changes
- `exists_max_pivot_basis`: every full-rank `B` admits `B' = B * C` with all entries `≤ 1`
  and `extMaxNorm v B' = 1`
- `exists_flag_max_pivot`: flag-adapted max-pivot bases for `U' ≤ U`
- `nonarch_quotient_contractive`: quotient exterior contractivity for contractive `T`
- `nonarch_submodular`: `‖I‖ * ‖S‖ ≤ ‖U‖ * ‖V‖`
-/

namespace SharpOperatorGap

open Matrix Finset NNReal

section NonArchExt

variable {L : Type*} [Field L]

/-- Nonnegative-real exterior max norm of a `D × r` matrix `B`: maximum of `v (det B_I)`
over all injections `I : Fin r ↪ Fin D`. -/
noncomputable def extMaxNormNN {D r : ℕ} (v : AbsoluteValue L ℝ)
    (B : Matrix (Fin D) (Fin r) L) : ℝ≥0 :=
  Finset.univ.sup fun I : Fin r ↪ Fin D =>
    ⟨v (B.submatrix I id).det, v.nonneg _⟩

/-- Real-valued exterior max norm of a `D × r` matrix `B`. -/
noncomputable def extMaxNorm {D r : ℕ} (v : AbsoluteValue L ℝ)
    (B : Matrix (Fin D) (Fin r) L) : ℝ :=
  (extMaxNormNN v B : ℝ)

lemma extMaxNorm_nonneg {D r : ℕ} (v : AbsoluteValue L ℝ) (B : Matrix (Fin D) (Fin r) L) :
    0 ≤ extMaxNorm v B :=
  (extMaxNormNN v B).coe_nonneg

lemma minor_le_extMaxNorm {D r : ℕ} (v : AbsoluteValue L ℝ) (B : Matrix (Fin D) (Fin r) L)
    (I : Fin r ↪ Fin D) :
    v (B.submatrix I id).det ≤ extMaxNorm v B := by
  exact_mod_cast (Finset.le_sup (f := fun J : Fin r ↪ Fin D =>
    (⟨v (B.submatrix J id).det, v.nonneg _⟩ : ℝ≥0)) (Finset.mem_univ I))

lemma extMaxNorm_le_iff {D r : ℕ} (v : AbsoluteValue L ℝ) (B : Matrix (Fin D) (Fin r) L)
    {c : ℝ} (hc : 0 ≤ c) :
    extMaxNorm v B ≤ c ↔ ∀ I : Fin r ↪ Fin D, v (B.submatrix I id).det ≤ c := by
  unfold extMaxNorm extMaxNormNN
  have : ((Finset.univ.sup fun I : Fin r ↪ Fin D =>
      (⟨v (B.submatrix I id).det, v.nonneg _⟩ : ℝ≥0) : ℝ≥0) : ℝ) ≤ (⟨c, hc⟩ : ℝ≥0) ↔
      (Finset.univ.sup fun I : Fin r ↪ Fin D =>
      (⟨v (B.submatrix I id).det, v.nonneg _⟩ : ℝ≥0)) ≤ ⟨c, hc⟩ :=
    NNReal.coe_le_coe
  simpa [Finset.sup_le_iff, Subtype.mk_le_mk] using this

lemma exists_eq_extMaxNorm {D r : ℕ} (hr : r ≤ D) (v : AbsoluteValue L ℝ)
    (B : Matrix (Fin D) (Fin r) L) :
    ∃ I : Fin r ↪ Fin D, v (B.submatrix I id).det = extMaxNorm v B := by
  have hne : (Finset.univ : Finset (Fin r ↪ Fin D)).Nonempty :=
    ⟨Fin.castLEEmb hr, Finset.mem_univ _⟩
  obtain ⟨I, _, hI⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun J : Fin r ↪ Fin D => (⟨v (B.submatrix J id).det, v.nonneg _⟩ : ℝ≥0))
  refine ⟨I, ?_⟩
  unfold extMaxNorm extMaxNormNN
  exact (congrArg (fun x : ℝ≥0 => (x : ℝ)) hI).symm

/-- Right multiplication by `C : Matrix (Fin r) (Fin r) L` scales `extMaxNorm` by `v (det C)`. -/
theorem extMaxNorm_mul_right {D r : ℕ} (v : AbsoluteValue L ℝ)
    (B : Matrix (Fin D) (Fin r) L) (C : Matrix (Fin r) (Fin r) L) :
    extMaxNorm v (B * C) = extMaxNorm v B * v C.det := by
  have hsub : ∀ I : Fin r ↪ Fin D,
      ((B * C).submatrix I id).det = (B.submatrix I id).det * C.det := by
    intro I
    have : (B * C).submatrix I id = B.submatrix I id * C := by
      ext i j; simp [Matrix.mul_apply]
    rw [this, Matrix.det_mul]
  by_cases hC : v C.det = 0
  · have hle : extMaxNorm v (B * C) ≤ 0 := by
      rw [extMaxNorm_le_iff v _ le_rfl]
      intro I
      rw [hsub I, map_mul, hC, mul_zero]
    rw [hC, mul_zero]
    exact le_antisymm hle (extMaxNorm_nonneg v _)
  · have hCpos : 0 < v C.det := lt_of_le_of_ne (v.nonneg _) (Ne.symm hC)
    refine le_antisymm ?_ ?_
    · rw [extMaxNorm_le_iff v _ (mul_nonneg (extMaxNorm_nonneg v B) hCpos.le)]
      intro I
      rw [hsub I, map_mul]
      exact mul_le_mul_of_nonneg_right (minor_le_extMaxNorm v B I) hCpos.le
    · rw [← le_div_iff₀ hCpos, extMaxNorm_le_iff v B (div_nonneg (extMaxNorm_nonneg v _) hCpos.le)]
      intro I
      rw [le_div_iff₀ hCpos, ← map_mul, ← hsub I]
      exact minor_le_extMaxNorm v (B * C) I

/-- For a square matrix `A` with all entries `≤ 1` under a non-archimedean absolute value,
`v (det A) ≤ 1`. -/
theorem det_le_one_of_entries_le_one {r : ℕ} {v : AbsoluteValue L ℝ}
    (hv : IsNonarchimedean v) {A : Matrix (Fin r) (Fin r) L}
    (hA : ∀ i j, v (A i j) ≤ 1) : v A.det ≤ 1 := by
  rw [Matrix.det_apply]
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin r))).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨σ, _, hσ⟩ := hv.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm (Fin r) => Equiv.Perm.sign σ • ∏ i : Fin r, A (σ i) i) hne
  refine hσ.trans ?_
  have hsign : v (Equiv.Perm.sign σ • ∏ i : Fin r, A (σ i) i) =
      v (∏ i : Fin r, A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · simp [h1]
    · simp [h1]
  rw [hsign, map_prod]
  have hprod : ∀ s : Finset (Fin r), (∏ i ∈ s, v (A (σ i) i)) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      calc v (A (σ a) a) * ∏ i ∈ s, v (A (σ i) i) ≤ 1 * 1 :=
            mul_le_mul (hA (σ a) a) ih (Finset.prod_nonneg fun i _ => v.nonneg _) zero_le_one
        _ = 1 := one_mul 1
  exact hprod Finset.univ

/-- If all entries of `B` have `v (B i j) ≤ 1`, then `extMaxNorm v B ≤ 1`. -/
theorem extMaxNorm_le_one_of_entries_le_one {D r : ℕ} {v : AbsoluteValue L ℝ}
    (hv : IsNonarchimedean v) {B : Matrix (Fin D) (Fin r) L}
    (hB : ∀ i j, v (B i j) ≤ 1) : extMaxNorm v B ≤ 1 := by
  rw [extMaxNorm_le_iff v B zero_le_one]
  intro I
  exact det_le_one_of_entries_le_one hv fun i j => hB (I i) j

/-- Entrywise contractivity: if `T` and `B` have all entries `≤ 1`, so does `T * B`. -/
theorem mul_entries_le_one {D m r : ℕ} {v : AbsoluteValue L ℝ}
    (hv : IsNonarchimedean v) {T : Matrix (Fin D) (Fin m) L} {B : Matrix (Fin m) (Fin r) L}
    (hT : ∀ i k, v (T i k) ≤ 1) (hB : ∀ k j, v (B k j) ≤ 1) :
    ∀ i j, v ((T * B) i j) ≤ 1 := by
  intro i j
  rw [Matrix.mul_apply]
  by_cases hm : m = 0
  · subst hm; simp
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨k, _, hk⟩ := hv.finset_image_add_of_nonempty (fun k : Fin m => T i k * B k j) hne
    refine hk.trans ?_
    rw [map_mul]
    calc v (T i k) * v (B k j) ≤ 1 * 1 :=
          mul_le_mul (hT i k) (hB k j) (v.nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- **Max-Pivot Lemma**: If `extMaxNorm v B > 0` (`r ≤ D`), multiplying `B` on the right
by `(B_{I₀})⁻¹` for a maximizing minor `I₀` gives `B' = B * C` with `B'_{I₀} = 1`,
`extMaxNorm v B' = 1`, and **every entry** `v (B' p j) ≤ 1`. -/
theorem exists_max_pivot_basis {D r : ℕ} (hr : r ≤ D) {v : AbsoluteValue L ℝ}
    {B : Matrix (Fin D) (Fin r) L} (hpos : 0 < extMaxNorm v B) :
    ∃ (I₀ : Fin r ↪ Fin D) (C : Matrix (Fin r) (Fin r) L),
      IsUnit C.det ∧
      (B * C).submatrix I₀ id = 1 ∧
      extMaxNorm v (B * C) = 1 ∧
      (∀ p j, v ((B * C) p j) ≤ 1) := by
  obtain ⟨I₀, hI₀⟩ := exists_eq_extMaxNorm hr v B
  set M₀ := B.submatrix I₀ id
  have hdet_pos : 0 < v M₀.det := hI₀.symm ▸ hpos
  have hdet_ne : M₀.det ≠ 0 := by
    intro h0; rw [h0, map_zero] at hdet_pos; exact lt_irrefl 0 hdet_pos
  have hunit : IsUnit M₀.det := isUnit_iff_ne_zero.mpr hdet_ne
  let C := M₀⁻¹
  have hC_unit : IsUnit C.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hdet_ne)
  have hBC_I₀ : (B * C).submatrix I₀ id = 1 := by
    have : (B * C).submatrix I₀ id = M₀ * C := by
      ext i j; simp [M₀, Matrix.mul_apply]
    rw [this, Matrix.mul_nonsing_inv M₀ hunit]
  have hBC_norm : extMaxNorm v (B * C) = 1 := by
    rw [extMaxNorm_mul_right, ← hI₀, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀]
    exact mul_inv_cancel₀ hdet_pos.ne'
  refine ⟨I₀, C, hC_unit, hBC_I₀, hBC_norm, ?_⟩
  intro p j
  by_cases hp : p ∈ Set.range I₀
  · rcases hp with ⟨i, rfl⟩
    have hval : (B * C) (I₀ i) j = (1 : Matrix (Fin r) (Fin r) L) i j :=
      congrFun (congrFun hBC_I₀ i) j
    rw [hval]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · -- Replace `I₀ j` by `p` to form a new injection `I' : Fin r ↪ Fin D`!
    let I' : Fin r ↪ Fin D :=
      ⟨fun i => if i = j then p else I₀ i, by
        intro a b hab
        dsimp only at hab
        by_cases ha : a = j <;> by_cases hb : b = j
        · rw [ha, hb]
        · simp only [ha, hb, ↓reduceIte] at hab
          exact absurd ⟨b, hab.symm⟩ hp
        · simp only [ha, hb, ↓reduceIte] at hab
          exact absurd ⟨a, hab⟩ hp
        · simp only [ha, hb, ↓reduceIte] at hab
          exact I₀.injective hab⟩
    have hI'_eq : ∀ k : Fin r, I' k = if k = j then p else I₀ k := fun _ => rfl
    have hdet_I' : ((B * C).submatrix I' id).det = (B * C) p j := by
      rw [Matrix.det_apply]
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
      · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
        rw [Finset.prod_eq_single j]
        · simp only [Matrix.submatrix_apply, id_eq, hI'_eq, ↓reduceIte]
        · intro k _ hkj
          have hk : ((B * C).submatrix I' id) k k = (1 : Matrix (Fin r) (Fin r) L) k k := by
            have : I' k = I₀ k := by rw [hI'_eq, ite_eq_right_iff]; intro h; exact absurd h hkj
            simpa [Matrix.submatrix_apply, this] using congrFun (congrFun hBC_I₀ k) k
          rw [hk, Matrix.one_apply_eq]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro σ _ hσ
        have hex2 : ∃ i : Fin r, σ i ≠ j ∧ σ i ≠ i := by
          by_contra hall
          push Not at hall
          apply hσ
          apply Equiv.ext
          intro a
          change σ a = a
          by_cases ha : a = j
          · subst ha
            by_contra hne
            exact hne (hall a hne)
          · have hσinv : σ (σ.symm a) ≠ j := by
              rw [σ.apply_symm_apply]; exact ha
            have h1 := hall (σ.symm a) hσinv
            have h2 : a = σ.symm a := by simpa [σ.apply_symm_apply] using h1
            calc σ a = σ (σ.symm a) := congrArg σ h2
              _ = a := σ.apply_symm_apply a
        obtain ⟨i, hσi_j, hσi_ne⟩ := hex2
        have hzero : ((B * C).submatrix I' id) (σ i) i = 0 := by
          have : I' (σ i) = I₀ (σ i) := by
            rw [hI'_eq, ite_eq_right_iff]; intro h; exact absurd h hσi_j
          have h1 : ((B * C).submatrix I' id) (σ i) i = (1 : Matrix (Fin r) (Fin r) L) (σ i) i := by
            simpa [Matrix.submatrix_apply, this] using congrFun (congrFun hBC_I₀ (σ i)) i
          rw [h1, Matrix.one_apply_ne hσi_ne]
        have hprod : (∏ k : Fin r, ((B * C).submatrix I' id) (σ k) k) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hzero
        rw [hprod, smul_zero]
      · intro h; exact absurd (Finset.mem_univ 1) h
    rw [← hdet_I', ← hBC_norm]
    exact minor_le_extMaxNorm v (B * C) I'

/-- Maximum entry norm `max_{i,j} v (A i j)` of a matrix over a valued field. -/
noncomputable def maxEntryNorm {m n : ℕ} (v : AbsoluteValue L ℝ) (A : Matrix (Fin m) (Fin n) L) : ℝ :=
  (((Finset.univ : Finset (Fin m × Fin n)).sup fun p => (⟨v (A p.1 p.2), v.nonneg _⟩ : ℝ≥0) : ℝ≥0) : ℝ)

lemma maxEntryNorm_nonneg {m n : ℕ} (v : AbsoluteValue L ℝ) (A : Matrix (Fin m) (Fin n) L) :
    0 ≤ maxEntryNorm v A :=
  NNReal.coe_nonneg _

lemma entry_le_maxEntryNorm {m n : ℕ} (v : AbsoluteValue L ℝ) (A : Matrix (Fin m) (Fin n) L)
    (i : Fin m) (j : Fin n) : v (A i j) ≤ maxEntryNorm v A := by
  unfold maxEntryNorm
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun p : Fin m × Fin n =>
    (⟨v (A p.1 p.2), v.nonneg _⟩ : ℝ≥0)) (Finset.mem_univ (i, j)))

lemma maxEntryNorm_le_iff {m n : ℕ} (v : AbsoluteValue L ℝ) (A : Matrix (Fin m) (Fin n) L)
    {c : ℝ} (hc : 0 ≤ c) :
    maxEntryNorm v A ≤ c ↔ ∀ i j, v (A i j) ≤ c := by
  unfold maxEntryNorm
  have : ((Finset.univ.sup fun p : Fin m × Fin n =>
      (⟨v (A p.1 p.2), v.nonneg _⟩ : ℝ≥0) : ℝ≥0) : ℝ) ≤ (⟨c, hc⟩ : ℝ≥0) ↔
      (Finset.univ.sup fun p : Fin m × Fin n =>
      (⟨v (A p.1 p.2), v.nonneg _⟩ : ℝ≥0)) ≤ ⟨c, hc⟩ :=
    NNReal.coe_le_coe
  simpa [Finset.sup_le_iff, Subtype.mk_le_mk, Prod.forall] using this

lemma det_le_pow_of_entries_le {r : ℕ} {v : AbsoluteValue L ℝ}
    (hv : IsNonarchimedean v) {A : Matrix (Fin r) (Fin r) L} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i j, v (A i j) ≤ c) : v A.det ≤ c ^ r := by
  rw [Matrix.det_apply]
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin r))).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨σ, _, hσ⟩ := hv.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm (Fin r) => Equiv.Perm.sign σ • ∏ i : Fin r, A (σ i) i) hne
  refine hσ.trans ?_
  have hsign : v (Equiv.Perm.sign σ • ∏ i : Fin r, A (σ i) i) = v (∏ i : Fin r, A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  rw [hsign, map_prod]
  have hprod : ∀ s : Finset (Fin r), (∏ i ∈ s, v (A (σ i) i)) ≤ c ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hA (σ a) a) ih (Finset.prod_nonneg fun i _ => v.nonneg _) hc
  simpa using hprod Finset.univ

lemma mul_entries_le {D m r : ℕ} {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {T : Matrix (Fin D) (Fin m) L} {B : Matrix (Fin m) (Fin r) L} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hT : ∀ i k, v (T i k) ≤ c₁) (hB : ∀ k j, v (B k j) ≤ c₂) :
    ∀ i j, v ((T * B) i j) ≤ c₁ * c₂ := by
  intro i j
  rw [Matrix.mul_apply]
  by_cases hm : m = 0
  · subst hm; simp [mul_nonneg hc₁ hc₂]
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨k, _, hk⟩ := hv.finset_image_add_of_nonempty (fun k : Fin m => T i k * B k j) hne
    refine hk.trans ?_
    rw [map_mul]
    exact mul_le_mul (hT i k) (hB k j) (v.nonneg _) hc₁

/-- If `B` has `r ≤ D` and `extMaxNorm v B > 0`, then `extMaxNorm v (A * B) ≤ (maxEntryNorm v A)^r * extMaxNorm v B`. -/
theorem extMaxNorm_mul_left_le {D r : ℕ} (hr : r ≤ D) {v : AbsoluteValue L ℝ}
    (hv : IsNonarchimedean v) (A : Matrix (Fin D) (Fin D) L) (B : Matrix (Fin D) (Fin r) L)
    (hpos : 0 < extMaxNorm v B) :
    extMaxNorm v (A * B) ≤ (maxEntryNorm v A) ^ r * extMaxNorm v B := by
  obtain ⟨_, C, hC, _, hBC_norm, hBC_ent⟩ := exists_max_pivot_basis hr hpos
  have hC_pos : 0 < v C.det := by
    have h1 : extMaxNorm v B * v C.det = 1 := by rw [← extMaxNorm_mul_right, hBC_norm]
    have hne : v C.det ≠ 0 := by intro h0; rw [h0, mul_zero] at h1; norm_num at h1
    exact lt_of_le_of_ne (v.nonneg _) (Ne.symm hne)
  have hC_val : v C.det = (extMaxNorm v B)⁻¹ := by
    have h1 : extMaxNorm v B * v C.det = 1 := by rw [← extMaxNorm_mul_right, hBC_norm]
    exact eq_inv_of_mul_eq_one_right h1
  have hABC_ent : ∀ i j, v ((A * (B * C)) i j) ≤ maxEntryNorm v A := by
    intro i j
    simpa [mul_one] using mul_entries_le hv (maxEntryNorm_nonneg v A) zero_le_one
      (fun a k => entry_le_maxEntryNorm v A a k) hBC_ent i j
  have hABC_norm : extMaxNorm v (A * (B * C)) ≤ (maxEntryNorm v A) ^ r := by
    rw [extMaxNorm_le_iff v _ (pow_nonneg (maxEntryNorm_nonneg v A) r)]
    intro I
    exact det_le_pow_of_entries_le hv (maxEntryNorm_nonneg v A) (fun i j => hABC_ent (I i) j)
  rw [← Matrix.mul_assoc, extMaxNorm_mul_right, hC_val] at hABC_norm
  have hmul := mul_le_mul_of_nonneg_right hABC_norm hpos.le
  rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
  exact hmul

/-- Full column rank (`Function.Injective (Matrix.toLin' B)`) implies `r ≤ D` and `0 < extMaxNorm v B`. -/
theorem extMaxNorm_pos_of_injective {D r : ℕ} (v : AbsoluteValue L ℝ)
    {B : Matrix (Fin D) (Fin r) L} (hinj : Function.Injective (Matrix.toLin' B)) :
    r ≤ D ∧ 0 < extMaxNorm v B := by
  have hrD : r ≤ D := by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_pi] using hle
  -- The rows of `B` span `Fin r → L`, because any vector orthogonal to all rows lies in `ker (toLin' B) = ⊥`.
  have hspan : Submodule.span L (Set.range (fun i : Fin D => B i)) = ⊤ := by
    by_contra hne
    set S := Submodule.span L (Set.range (fun i : Fin D => B i))
    have hlt : Module.finrank L S < r := by
      have hle : Module.finrank L S ≤ r := by simpa using Submodule.finrank_le S
      refine lt_of_le_of_ne hle fun heq => hne (Submodule.eq_top_of_finrank_eq (by simpa using heq))
    have hperp := finrank_add_finrank_dotPerp S
    have hperp_pos : 0 < Module.finrank L (dotPerp S) := by omega
    have hperp_ne : dotPerp S ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hperp_pos; omega
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp_ne
    have hBx : B *ᵥ x = 0 := by
      ext i
      have hrow : B i ∈ S := Submodule.subset_span ⟨i, rfl⟩
      have hdot := hx_mem (B i) hrow
      rw [dotProduct_comm] at hdot
      exact hdot
    have h0 : Matrix.toLin' B x = Matrix.toLin' B 0 := by simp [Matrix.toLin'_apply, hBx]
    exact hx_ne (hinj h0)
  -- Extract a basis of `Fin r → L` consisting of rows of `B`!
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent L (Set.range (fun i : Fin D => B i))
  have hs_top : Submodule.span L s = ⊤ := hs_span.trans hspan
  have hfin : s.Finite := (Set.finite_range _).subset hs_sub
  let _ : Fintype s := hfin.fintype
  let b : Module.Basis s L (Fin r → L) := Module.Basis.mk hs_li (by rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hs_top])
  have hcard : Fintype.card s = Fintype.card (Fin r) := by
    have h1 := Module.finrank_eq_card_basis b
    simp only [Module.finrank_pi, Fintype.card_fin] at h1 ⊢
    exact h1.symm
  let e : Fin r ≃ s := (Fintype.equivOfCardEq hcard).symm
  have hchoose : ∀ j : Fin r, ∃ i : Fin D, B i = (e j).1 := fun j => hs_sub (e j).2
  choose f hf using hchoose
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 : (e a).1 = (e b).1 := by rw [← hf a, ← hf b, hab]
    exact e.injective (Subtype.ext h1)
  let I : Fin r ↪ Fin D := ⟨f, hf_inj⟩
  have hrows_li : LinearIndependent L (fun j : Fin r => (B.submatrix I id) j) := by
    have heq : (fun j : Fin r => (B.submatrix I id) j) = fun j => (e j).1 := by
      funext j; ext k; exact congrFun (hf j) k
    rw [heq]
    exact hs_li.comp e e.injective
  -- Rows of `B.submatrix I id` are linearly independent, so its determinant is nonzero!
  have hdet_ne : (B.submatrix I id).det ≠ 0 := by
    intro h0
    have hker : LinearMap.ker (Matrix.toLin' (B.submatrix I id)ᵀ) ≠ ⊥ := by
      intro hbot
      have hinjT : Function.Injective (Matrix.toLin' (B.submatrix I id)ᵀ) :=
        LinearMap.ker_eq_bot.mp hbot
      have hsurjT : Function.Surjective (Matrix.toLin' (B.submatrix I id)ᵀ) :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinjT
      let eT := LinearEquiv.ofBijective (Matrix.toLin' (B.submatrix I id)ᵀ) ⟨hinjT, hsurjT⟩
      let M_inv := LinearMap.toMatrix' eT.symm.toLinearMap
      have hmul : (B.submatrix I id)ᵀ * M_inv = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
        exact LinearMap.ext fun x => eT.apply_symm_apply x
      have hdet := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, Matrix.det_one] at hdet
      exact zero_ne_one hdet
    obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hlin : ∑ j : Fin r, c j • (B.submatrix I id) j = 0 := by
      ext k
      have hck := congrFun (LinearMap.mem_ker.mp hc_ker) k
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hck
    have hc0 : ∀ j, c j = 0 := Fintype.linearIndependent_iff.mp hrows_li c hlin
    exact hc_ne (funext hc0)
  have hpos : 0 < v (B.submatrix I id).det := v.pos hdet_ne
  exact ⟨hrD, lt_of_lt_of_le hpos (minor_le_extMaxNorm v B I)⟩

/-- Horizontal concatenation `[B₁ | B₂]` of `D × r₁` and `D × r₂` matrices. -/
def concatCols {D r₁ r₂ : ℕ} (B₁ : Matrix (Fin D) (Fin r₁) L) (B₂ : Matrix (Fin D) (Fin r₂) L) :
    Matrix (Fin D) (Fin (r₁ + r₂)) L :=
  fun i j => match finSumFinEquiv.symm j with
    | Sum.inl a => B₁ i a
    | Sum.inr b => B₂ i b

lemma concatCols_apply_inl {D r₁ r₂ : ℕ} (B₁ : Matrix (Fin D) (Fin r₁) L)
    (B₂ : Matrix (Fin D) (Fin r₂) L) (i : Fin D) (a : Fin r₁) :
    concatCols B₁ B₂ i (finSumFinEquiv (Sum.inl a)) = B₁ i a := by
  simp [concatCols]

lemma concatCols_apply_inr {D r₁ r₂ : ℕ} (B₁ : Matrix (Fin D) (Fin r₁) L)
    (B₂ : Matrix (Fin D) (Fin r₂) L) (i : Fin D) (b : Fin r₂) :
    concatCols B₁ B₂ i (finSumFinEquiv (Sum.inr b)) = B₂ i b := by
  simp [concatCols]

lemma mul_concatCols {m D r₁ r₂ : ℕ} (T : Matrix (Fin m) (Fin D) L)
    (B₁ : Matrix (Fin D) (Fin r₁) L) (B₂ : Matrix (Fin D) (Fin r₂) L) :
    T * concatCols B₁ B₂ = concatCols (T * B₁) (T * B₂) := by
  ext i j
  obtain ⟨s, rfl⟩ : ∃ s, finSumFinEquiv s = j := ⟨finSumFinEquiv.symm j, finSumFinEquiv.apply_symm_apply j⟩
  cases s with
  | inl a =>
    rw [concatCols_apply_inl, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [concatCols_apply_inl]
  | inr b =>
    rw [concatCols_apply_inr, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [concatCols_apply_inr]

lemma concatCols_mul_block {D r₁ r₂ : ℕ}
    (B₁ : Matrix (Fin D) (Fin r₁) L) (B₂ : Matrix (Fin D) (Fin r₂) L)
    (C₁ : Matrix (Fin r₁) (Fin r₁) L) (C₁₂ : Matrix (Fin r₁) (Fin r₂) L)
    (C₂ : Matrix (Fin r₂) (Fin r₂) L) :
    concatCols B₁ B₂ * blockSplitMatrix rfl C₁ C₁₂ C₂ =
      concatCols (B₁ * C₁) (B₁ * C₁₂ + B₂ * C₂) := by
  ext i j
  obtain ⟨s, rfl⟩ : ∃ s, finSumFinEquiv s = j := ⟨finSumFinEquiv.symm j, finSumFinEquiv.apply_symm_apply j⟩
  rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  have he : blockSplitEquiv (rfl : r₁ + r₂ = r₁ + r₂) = finSumFinEquiv := by
    ext x; simp [blockSplitEquiv]
  cases s with
  | inl a =>
    rw [concatCols_apply_inl, Matrix.mul_apply]
    have h0 : ∑ b : Fin r₂, concatCols B₁ B₂ i (finSumFinEquiv (Sum.inr b)) *
        blockSplitMatrix rfl C₁ C₁₂ C₂ (finSumFinEquiv (Sum.inr b)) (finSumFinEquiv (Sum.inl a)) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← he, blockSplitMatrix_apply_inr_inl, mul_zero]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [concatCols_apply_inl, ← he, blockSplitMatrix_apply_inl_inl]
  | inr b =>
    rw [concatCols_apply_inr, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [concatCols_apply_inl, ← he, blockSplitMatrix_apply_inl_inr]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [concatCols_apply_inr, ← he, blockSplitMatrix_apply_inr_inr]

/-- **Flag Max-Pivot Lemma**: Given `[B₁ | B₂]` with `r₁ + r₂ ≤ D`, `extMaxNorm v B₁ > 0`, and
`extMaxNorm v [B₁ | B₂] > 0`, there is a block-upper-triangular change of basis `(C₁, C₁₂, C₂)`
normalizing BOTH `B₁' = B₁ * C₁` and `B₂' = B₁ * C₁₂ + B₂ * C₂` to have all entries `≤ 1`,
`extMaxNorm v B₁' = 1`, `extMaxNorm v [B₁' | B₂'] = 1`, and
`v C₂.det = extMaxNorm v B₁ / extMaxNorm v [B₁ | B₂]`. -/
theorem exists_flag_max_pivot {D r₁ r₂ : ℕ} (hr : r₁ + r₂ ≤ D) {v : AbsoluteValue L ℝ}
    (hv : IsNonarchimedean v)
    {B₁ : Matrix (Fin D) (Fin r₁) L} {B₂ : Matrix (Fin D) (Fin r₂) L}
    (h1 : 0 < extMaxNorm v B₁) (h12 : 0 < extMaxNorm v (concatCols B₁ B₂)) :
    ∃ (I₁ : Fin r₁ ↪ Fin D) (C₁ : Matrix (Fin r₁) (Fin r₁) L)
      (C₁₂ : Matrix (Fin r₁) (Fin r₂) L) (C₂ : Matrix (Fin r₂) (Fin r₂) L),
      IsUnit C₁.det ∧ IsUnit C₂.det ∧
      (B₁ * C₁).submatrix I₁ id = 1 ∧
      (∀ p j, v ((B₁ * C₁) p j) ≤ 1) ∧
      (∀ p j, v ((B₁ * C₁₂ + B₂ * C₂) p j) ≤ 1) ∧
      extMaxNorm v (B₁ * C₁) = 1 ∧
      extMaxNorm v (concatCols (B₁ * C₁) (B₁ * C₁₂ + B₂ * C₂)) = 1 ∧
      v C₁.det = (extMaxNorm v B₁)⁻¹ ∧
      v C₂.det = extMaxNorm v B₁ / extMaxNorm v (concatCols B₁ B₂) := by
  obtain ⟨I₁, C₁, hC₁, hB₁'_I₁, hB₁'_norm, hB₁'_ent⟩ := exists_max_pivot_basis (by omega) h1
  set B₁' := B₁ * C₁
  set Z : Matrix (Fin r₁) (Fin r₂) L := -(B₂.submatrix I₁ id)
  set B₂_t := B₁' * Z + B₂
  -- `B₂_t` vanishes on rows `I₁`.
  have hB₂t_I₁ : B₂_t.submatrix I₁ id = 0 := by
    ext i j
    have hmul : (B₁' * Z).submatrix I₁ id = B₁'.submatrix I₁ id * Z := by
      ext a b; simp [Matrix.mul_apply]
    change (B₁' * Z) (I₁ i) j + B₂ (I₁ i) j = 0
    have h1' : (B₁' * Z) (I₁ i) j = (B₁'.submatrix I₁ id * Z) i j := by
      simpa using congrFun (congrFun hmul i) j
    rw [h1', hB₁'_I₁, Matrix.one_mul]
    simp [Z]
  -- `[B₁' | B₂_t]` has positive `extMaxNorm` since it differs from `[B₁ | B₂]` by an invertible block matrix.
  have h12t_pos : 0 < extMaxNorm v (concatCols B₁' B₂_t) := by
    have heq : concatCols B₁' B₂_t = concatCols B₁ B₂ * blockSplitMatrix rfl C₁ (C₁ * Z) 1 := by
      rw [concatCols_mul_block, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [heq, extMaxNorm_mul_right, blockSplitMatrix_det, Matrix.det_one, mul_one]
    exact mul_pos h12 (v.pos hC₁.ne_zero)
  -- Therefore `B₂_t` has injective `toLin'`, hence `0 < extMaxNorm v B₂_t`!
  have hB₂t_inj : Function.Injective (Matrix.toLin' B₂_t) := by
    intro x y hxy
    have h0 : B₂_t *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
    let w : Fin (r₁ + r₂) → L := fun j => match finSumFinEquiv.symm j with
      | Sum.inl _ => 0
      | Sum.inr b => (x - y) b
    have hBw : concatCols B₁' B₂_t *ᵥ w = 0 := by
      ext p
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      have hz1 : ∑ a : Fin r₁, concatCols B₁' B₂_t p (finSumFinEquiv (Sum.inl a)) *
          w (finSumFinEquiv (Sum.inl a)) = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [w]
      rw [hz1, zero_add]
      have h2' : ∑ b : Fin r₂, concatCols B₁' B₂_t p (finSumFinEquiv (Sum.inr b)) *
          w (finSumFinEquiv (Sum.inr b)) = (B₂_t *ᵥ (x - y)) p := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [concatCols_apply_inr]; simp [w]
      rw [h2', h0]
    obtain ⟨I₀, hI₀⟩ := exists_eq_extMaxNorm hr v (concatCols B₁' B₂_t)
    have hdet_ne : ((concatCols B₁' B₂_t).submatrix I₀ id).det ≠ 0 := by
      intro hd; rw [hd, map_zero] at hI₀; linarith
    have hsub_w : (concatCols B₁' B₂_t).submatrix I₀ id *ᵥ w = 0 := by
      ext k; exact congrFun hBw (I₀ k)
    have hw0 : w = 0 := by
      have h1' := congrArg (((concatCols B₁' B₂_t).submatrix I₀ id)⁻¹ *ᵥ ·) hsub_w
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h1'
      exact h1'
    ext b
    have := congrFun hw0 (finSumFinEquiv (Sum.inr b))
    simp only [w, Equiv.symm_apply_apply, Pi.zero_apply, Pi.sub_apply, sub_eq_zero] at this
    exact this
  have hB₂t_pos : 0 < extMaxNorm v B₂_t := (extMaxNorm_pos_of_injective v hB₂t_inj).2
  obtain ⟨I₂, C₂, hC₂, hB₂'_I₂, _, hB₂'_ent⟩ := exists_max_pivot_basis (by omega) hB₂t_pos
  set B₂' := B₂_t * C₂
  have hB₂'_eq : B₂' = B₁ * (C₁ * Z * C₂) + B₂ * C₂ := by
    simp [B₂', B₂_t, B₁', Matrix.add_mul, Matrix.mul_assoc]
  have hB₂'_I₁ : B₂'.submatrix I₁ id = 0 := by
    have hmul : (B₂_t * C₂).submatrix I₁ id = B₂_t.submatrix I₁ id * C₂ := by
      ext i j; simp [Matrix.mul_apply]
    rw [hmul, hB₂t_I₁, Matrix.zero_mul]
  have hdisj : ∀ (a : Fin r₁) (b : Fin r₂), I₁ a ≠ I₂ b := by
    intro a b heq
    have h0 : B₂' (I₁ a) b = 0 := congrFun (congrFun hB₂'_I₁ a) b
    have h1' : B₂' (I₂ b) b = 1 := by
      simpa [Matrix.one_apply] using congrFun (congrFun hB₂'_I₂ b) b
    rw [heq, h1'] at h0
    exact one_ne_zero h0
  let I : Fin (r₁ + r₂) ↪ Fin D :=
    ⟨fun j => match finSumFinEquiv.symm j with
      | Sum.inl a => I₁ a
      | Sum.inr b => I₂ b, by
      intro x y hxy
      obtain ⟨sx, rfl⟩ : ∃ sx, finSumFinEquiv sx = x := ⟨finSumFinEquiv.symm x, finSumFinEquiv.apply_symm_apply x⟩
      obtain ⟨sy, rfl⟩ : ∃ sy, finSumFinEquiv sy = y := ⟨finSumFinEquiv.symm y, finSumFinEquiv.apply_symm_apply y⟩
      simp only [Equiv.symm_apply_apply] at hxy
      cases sx with
      | inl a₁ =>
        cases sy with
        | inl a₂ => rw [I₁.injective hxy]
        | inr b₂ => exact absurd hxy (hdisj a₁ b₂)
      | inr b₁ =>
        cases sy with
        | inl a₂ => exact absurd hxy.symm (hdisj a₂ b₁)
        | inr b₂ => rw [I₂.injective hxy]⟩
  have hdet_I : ((concatCols B₁' B₂').submatrix I id).det = 1 := by
    let Msub := ((concatCols B₁' B₂').submatrix I id).reindex finSumFinEquiv.symm finSumFinEquiv.symm
    have hMsub : Msub = Matrix.fromBlocks (1 : Matrix (Fin r₁) (Fin r₁) L) 0
        (B₁'.submatrix I₂ id) (1 : Matrix (Fin r₂) (Fin r₂) L) := by
      ext sr sc
      simp only [Msub, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, id_eq]
      cases sr with
      | inl a =>
        cases sc with
        | inl a' =>
          have hI : I (finSumFinEquiv (Sum.inl a)) = I₁ a := by
            change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inl a)) with
              | Sum.inl x => I₁ x | Sum.inr y => I₂ y) = I₁ a
            rw [Equiv.symm_apply_apply]
          rw [hI, concatCols_apply_inl, Matrix.fromBlocks_apply₁₁]
          exact congrFun (congrFun hB₁'_I₁ a) a'
        | inr b' =>
          have hI : I (finSumFinEquiv (Sum.inl a)) = I₁ a := by
            change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inl a)) with
              | Sum.inl x => I₁ x | Sum.inr y => I₂ y) = I₁ a
            rw [Equiv.symm_apply_apply]
          rw [hI, concatCols_apply_inr, Matrix.fromBlocks_apply₁₂]
          exact congrFun (congrFun hB₂'_I₁ a) b'
      | inr b =>
        cases sc with
        | inl a' =>
          have hI : I (finSumFinEquiv (Sum.inr b)) = I₂ b := by
            change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inr b)) with
              | Sum.inl x => I₁ x | Sum.inr y => I₂ y) = I₂ b
            rw [Equiv.symm_apply_apply]
          rw [hI, concatCols_apply_inl, Matrix.fromBlocks_apply₂₁]; rfl
        | inr b' =>
          have hI : I (finSumFinEquiv (Sum.inr b)) = I₂ b := by
            change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inr b)) with
              | Sum.inl x => I₁ x | Sum.inr y => I₂ y) = I₂ b
            rw [Equiv.symm_apply_apply]
          rw [hI, concatCols_apply_inr, Matrix.fromBlocks_apply₂₂]
          exact congrFun (congrFun hB₂'_I₂ b) b'
    have hdet1 : Msub.det = ((concatCols B₁' B₂').submatrix I id).det := Matrix.det_reindex_self _ _
    rw [← hdet1, hMsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have h12'_norm : extMaxNorm v (concatCols B₁' B₂') = 1 := by
    refine le_antisymm ?_ ?_
    · refine extMaxNorm_le_one_of_entries_le_one hv fun p j => ?_
      obtain ⟨s, rfl⟩ : ∃ s, finSumFinEquiv s = j := ⟨finSumFinEquiv.symm j, finSumFinEquiv.apply_symm_apply j⟩
      cases s with
      | inl a => rw [concatCols_apply_inl]; exact hB₁'_ent p a
      | inr b => rw [concatCols_apply_inr]; exact hB₂'_ent p b
    · have hle := minor_le_extMaxNorm v (concatCols B₁' B₂') I
      rwa [hdet_I, map_one] at hle
  have hC₁_val : v C₁.det = (extMaxNorm v B₁)⁻¹ := by
    have h := extMaxNorm_mul_right v B₁ C₁
    rw [hB₁'_norm] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have hC₂_val : v C₂.det = extMaxNorm v B₁ / extMaxNorm v (concatCols B₁ B₂) := by
    have hmul : concatCols B₁' B₂' = concatCols B₁ B₂ * blockSplitMatrix rfl C₁ (C₁ * Z * C₂) C₂ := by
      rw [concatCols_mul_block, ← hB₂'_eq]
    have h := extMaxNorm_mul_right v (concatCols B₁ B₂) (blockSplitMatrix rfl C₁ (C₁ * Z * C₂) C₂)
    rw [← hmul, h12'_norm, blockSplitMatrix_det, map_mul, hC₁_val] at h
    have h12_ne : extMaxNorm v (concatCols B₁ B₂) ≠ 0 := h12.ne'
    have h1_ne : extMaxNorm v B₁ ≠ 0 := h1.ne'
    field_simp [h12_ne, h1_ne] at h ⊢
    linarith
  refine ⟨I₁, C₁, C₁ * Z * C₂, C₂, hC₁, hC₂, hB₁'_I₁, hB₁'_ent, ?_, hB₁'_norm, ?_, hC₁_val, hC₂_val⟩
  · intro p j; rw [← hB₂'_eq]; exact hB₂'_ent p j
  · rw [← hB₂'_eq]; exact h12'_norm

/-- **Non-Archimedean Quotient Contractivity**:
If `T` has all entries `≤ 1`, `T * B_K = W₁ * X` (so `T(K) ⊆ W'`), and `W₁`, `B_K`, `[B_K | B_Q]`
have positive exterior norms, then
`‖[W₁ | T * B_Q]‖_v * ‖B_K‖_v ≤ ‖W₁‖_v * ‖[B_K | B_Q]‖_v`. -/
theorem nonarch_quotient_contractive {D s₁ r₁ k : ℕ} (hs₁ : s₁ ≤ D) (hr : r₁ + k ≤ D)
    {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {T : Matrix (Fin D) (Fin D) L} (hT : ∀ i j, v (T i j) ≤ 1)
    {W₁ : Matrix (Fin D) (Fin s₁) L} (hW₁ : 0 < extMaxNorm v W₁)
    {B_K : Matrix (Fin D) (Fin r₁) L} (hBK : 0 < extMaxNorm v B_K)
    {B_Q : Matrix (Fin D) (Fin k) L} (hBKQ : 0 < extMaxNorm v (concatCols B_K B_Q))
    {X : Matrix (Fin s₁) (Fin r₁) L} (hTK : T * B_K = W₁ * X) :
    extMaxNorm v (concatCols W₁ (T * B_Q)) * extMaxNorm v B_K ≤
      extMaxNorm v W₁ * extMaxNorm v (concatCols B_K B_Q) := by
  obtain ⟨_, D₁, hD₁, _, hW₁'_norm, hW₁'_ent⟩ := exists_max_pivot_basis hs₁ hW₁
  obtain ⟨_, C₁, C₁₂, C₂, _, _, _, _, hBQ'_ent, _, _, _, hC₂_val⟩ :=
    exists_flag_max_pivot hr hv hBK hBKQ
  set W₁' := W₁ * D₁
  set B_Q' := B_K * C₁₂ + B_Q * C₂
  have hD₁_val : v D₁.det = (extMaxNorm v W₁)⁻¹ := by
    have h := extMaxNorm_mul_right v W₁ D₁
    rw [hW₁'_norm] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  -- All entries of `T * B_Q'` are `≤ 1`, so all entries of `[W₁' | T * B_Q']` are `≤ 1`!
  have hTBQ'_ent : ∀ p j, v ((T * B_Q') p j) ≤ 1 := mul_entries_le_one hv hT hBQ'_ent
  have hnorm_le_one : extMaxNorm v (concatCols W₁' (T * B_Q')) ≤ 1 := by
    refine extMaxNorm_le_one_of_entries_le_one hv fun p j => ?_
    obtain ⟨s, rfl⟩ : ∃ s, finSumFinEquiv s = j := ⟨finSumFinEquiv.symm j, finSumFinEquiv.apply_symm_apply j⟩
    cases s with
    | inl a => rw [concatCols_apply_inl]; exact hW₁'_ent p a
    | inr b => rw [concatCols_apply_inr]; exact hTBQ'_ent p b
  -- Express `[W₁' | T * B_Q'] = [W₁ | T * B_Q] * block(D₁, X * C₁₂, C₂)`!
  have hfac : concatCols W₁' (T * B_Q') =
      concatCols W₁ (T * B_Q) * blockSplitMatrix rfl D₁ (X * C₁₂) C₂ := by
    rw [concatCols_mul_block]
    congr 1
    calc T * (B_K * C₁₂ + B_Q * C₂)
        = (T * B_K) * C₁₂ + (T * B_Q) * C₂ := by rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = W₁ * (X * C₁₂) + (T * B_Q) * C₂ := by rw [hTK, Matrix.mul_assoc]
  rw [hfac, extMaxNorm_mul_right, blockSplitMatrix_det, map_mul, hD₁_val, hC₂_val] at hnorm_le_one
  have hW₁_pos := hW₁
  have hBKQ_pos := hBKQ
  have hmul := mul_le_mul_of_nonneg_right hnorm_le_one (mul_pos hW₁_pos hBKQ_pos).le
  have hsimp : extMaxNorm v (concatCols W₁ (T * B_Q)) *
      ((extMaxNorm v W₁)⁻¹ * (extMaxNorm v B_K / extMaxNorm v (concatCols B_K B_Q))) *
      (extMaxNorm v W₁ * extMaxNorm v (concatCols B_K B_Q)) =
      extMaxNorm v (concatCols W₁ (T * B_Q)) * extMaxNorm v B_K := by
    field_simp [hW₁_pos.ne', hBKQ_pos.ne']
  rw [hsimp, one_mul] at hmul
  exact hmul

/-- **Non-Archimedean Submodularity**:
`‖B_I‖_v * ‖[B_I | B_U | B_V]‖_v ≤ ‖[B_I | B_U]‖_v * ‖[B_I | B_V]‖_v`. -/
theorem nonarch_submodular {D r₀ r₁ r₂ : ℕ} (hU : r₀ + r₁ ≤ D) (hV : r₀ + r₂ ≤ D)
    {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    {B_I : Matrix (Fin D) (Fin r₀) L} (hI : 0 < extMaxNorm v B_I)
    {B_U : Matrix (Fin D) (Fin r₁) L} (hIU : 0 < extMaxNorm v (concatCols B_I B_U))
    {B_V : Matrix (Fin D) (Fin r₂) L} (hIV : 0 < extMaxNorm v (concatCols B_I B_V)) :
    extMaxNorm v B_I * extMaxNorm v (concatCols (concatCols B_I B_U) B_V) ≤
      extMaxNorm v (concatCols B_I B_U) * extMaxNorm v (concatCols B_I B_V) := by
  obtain ⟨_, C_I, C_IU, C_U, _, _, _, hBI'_ent, hBU'_ent, _, _, hCI_val, hCU_val⟩ :=
    exists_flag_max_pivot hU hv hI hIU
  obtain ⟨_, _, C_IV, C_V, _, _, _, _, hBV'_ent, _, _, _, hCV_val⟩ :=
    exists_flag_max_pivot hV hv hI hIV
  set B_I' := B_I * C_I
  set B_U' := B_I * C_IU + B_U * C_U
  set B_V' := B_I * C_IV + B_V * C_V
  -- Every entry of `[B_I' | B_U' | B_V']` has `v ≤ 1`, so its exterior norm is `≤ 1`!
  have hnorm_le_one : extMaxNorm v (concatCols (concatCols B_I' B_U') B_V') ≤ 1 := by
    refine extMaxNorm_le_one_of_entries_le_one hv fun p j => ?_
    obtain ⟨s, rfl⟩ : ∃ s, finSumFinEquiv s = j := ⟨finSumFinEquiv.symm j, finSumFinEquiv.apply_symm_apply j⟩
    cases s with
    | inl ab =>
      rw [concatCols_apply_inl]
      obtain ⟨t, rfl⟩ : ∃ t, finSumFinEquiv t = ab := ⟨finSumFinEquiv.symm ab, finSumFinEquiv.apply_symm_apply ab⟩
      cases t with
      | inl a => rw [concatCols_apply_inl]; exact hBI'_ent p a
      | inr b => rw [concatCols_apply_inr]; exact hBU'_ent p b
    | inr c =>
      rw [concatCols_apply_inr]; exact hBV'_ent p c
  -- Factor `[B_I' | B_U' | B_V'] = [B_I | B_U | B_V] * block(block(C_I, C_IU, C_U), [C_IV; 0], C_V)`!
  let M_left : Matrix (Fin (r₀ + r₁)) (Fin (r₀ + r₁)) L := blockSplitMatrix rfl C_I C_IU C_U
  let M_top : Matrix (Fin (r₀ + r₁)) (Fin r₂) L := fun idx j =>
    match finSumFinEquiv.symm idx with
    | Sum.inl a => C_IV a j
    | Sum.inr _ => 0
  have hfac : concatCols (concatCols B_I' B_U') B_V' =
      concatCols (concatCols B_I B_U) B_V * blockSplitMatrix rfl M_left M_top C_V := by
    rw [concatCols_mul_block]
    congr 1
    · exact (concatCols_mul_block B_I B_U C_I C_IU C_U).symm
    · have hmul : concatCols B_I B_U * M_top = B_I * C_IV := by
        ext p j
        rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        have hz : ∑ b : Fin r₁, concatCols B_I B_U p (finSumFinEquiv (Sum.inr b)) *
            M_top (finSumFinEquiv (Sum.inr b)) j = 0 :=
          Finset.sum_eq_zero fun b _ => by simp [M_top]
        rw [hz, add_zero]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [concatCols_apply_inl]
        have hMt : M_top (finSumFinEquiv (Sum.inl a)) j = C_IV a j := by
          dsimp only [M_top]; rw [Equiv.symm_apply_apply]
        rw [hMt]
      rw [hmul]
  rw [hfac, extMaxNorm_mul_right, blockSplitMatrix_det, blockSplitMatrix_det,
      map_mul, map_mul, hCI_val, hCU_val, hCV_val] at hnorm_le_one
  have hmul := mul_le_mul_of_nonneg_right hnorm_le_one (mul_pos hIU hIV).le
  have hsimp : extMaxNorm v (concatCols (concatCols B_I B_U) B_V) *
      ((extMaxNorm v B_I)⁻¹ * (extMaxNorm v B_I / extMaxNorm v (concatCols B_I B_U)) *
        (extMaxNorm v B_I / extMaxNorm v (concatCols B_I B_V))) *
      (extMaxNorm v (concatCols B_I B_U) * extMaxNorm v (concatCols B_I B_V)) =
      extMaxNorm v B_I * extMaxNorm v (concatCols (concatCols B_I B_U) B_V) := by
    field_simp [hI.ne', hIU.ne', hIV.ne']
  rw [hsimp, one_mul] at hmul
  exact hmul

/-- **Non-Archimedean Duality Identity**:
For `G ∈ GL_D(L)`, `M_B : D × r`, `M_P : D × s`, `N : D × s` (`r + s = D`) with
`M_Bᵀ * M_P = 0`, `IsUnit [M_B | N].det`, and `IsUnit (M_Pᵀ * N).det`,
`‖(G⁻¹)ᵀ * M_P‖_v * v(det G) * v(det [M_B | N]) = ‖G * M_B‖_v * v(det (M_Pᵀ * N))`. -/
theorem nonarch_dual_perp {D r s : ℕ} (hrs : r + s = D) {v : AbsoluteValue L ℝ}
    (hv : IsNonarchimedean v)
    {G : Matrix (Fin D) (Fin D) L} (hG : IsUnit G.det)
    {M_B : Matrix (Fin D) (Fin r) L} {M_P N : Matrix (Fin D) (Fin s) L}
    (horth : M_Bᵀ * M_P = 0)
    (hMN : IsUnit ((concatCols M_B N).submatrix id (finCongr hrs).symm).det)
    (hPN : IsUnit (M_Pᵀ * N).det) :
    extMaxNorm v (G⁻¹ᵀ * M_P) * v G.det * v ((concatCols M_B N).submatrix id (finCongr hrs).symm).det =
      extMaxNorm v (G * M_B) * v (M_Pᵀ * N).det := by
  -- First note `G * M_B` has full column rank `r`, hence `0 < extMaxNorm v (G * M_B)`.
  have hGMB_inj : Function.Injective (Matrix.toLin' (G * M_B)) := by
    intro x y hxy
    have h0 : M_B *ᵥ (x - y) = 0 := by
      have h1 : G *ᵥ (M_B *ᵥ (x - y)) = 0 := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_sub, sub_eq_zero]; exact hxy
      have h2 := congrArg (G⁻¹ *ᵥ ·) h1
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hG, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    let w : Fin D → L := fun j => match (blockSplitEquiv hrs).symm j with
      | Sum.inl a => (x - y) a
      | Sum.inr _ => 0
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
        have hcol' : ((concatCols M_B N).submatrix id (finCongr hrs).symm) p (blockSplitEquiv hrs (Sum.inl a)) =
            M_B p a := by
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
  have hGMB_pos : 0 < extMaxNorm v (G * M_B) := (extMaxNorm_pos_of_injective v hGMB_inj).2
  obtain ⟨I₀, C₁, hC₁, hB'_I₀, hB'_norm, hB'_ent⟩ := exists_max_pivot_basis (by omega) hGMB_pos
  set B' := G * M_B * C₁
  have hC₁_val : v C₁.det = (extMaxNorm v (G * M_B))⁻¹ := by
    have h := extMaxNorm_mul_right v (G * M_B) C₁
    rw [hB'_norm] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  let S_comp : Finset (Fin D) := Finset.univ \ (Finset.univ.image I₀)
  have hS_card : S_comp.card = s := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ I₀.injective, Finset.card_univ, Fintype.card_fin]
    omega
  let eJ : Fin s ≃ S_comp := (Fintype.equivOfCardEq (by simp [hS_card])).symm
  let J₀ : Fin s ↪ Fin D := ⟨fun b => (eJ b).1, fun b₁ b₂ h => eJ.injective (Subtype.ext h)⟩
  have hIJ_disj : ∀ a b, I₀ a ≠ J₀ b := by
    intro a b heq
    have hmem : J₀ b ∈ S_comp := (eJ b).2
    rw [Finset.mem_sdiff] at hmem
    exact hmem.2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, heq⟩)
  let σ : Fin r ⊕ Fin s ≃ Fin D :=
    Equiv.ofBijective (Sum.elim I₀ J₀) (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [hrs]⟩
      rintro (a₁ | b₁) (a₂ | b₂) h
      · exact congrArg Sum.inl (I₀.injective h)
      · exact absurd h (hIJ_disj a₁ b₂)
      · exact absurd h.symm (hIJ_disj a₂ b₁)
      · exact congrArg Sum.inr (J₀.injective h))
  let W' : Matrix (Fin D) (Fin s) L := fun p b =>
    match σ.symm p with
    | Sum.inl a => -(B' (J₀ b) a)
    | Sum.inr b' => if b' = b then 1 else 0
  have hW'_I₀ : ∀ a b, W' (I₀ a) b = -(B' (J₀ b) a) := fun a b => by
    have hσ : σ.symm (I₀ a) = Sum.inl a := σ.symm_apply_eq.mpr rfl
    dsimp only [W']; rw [hσ]
  have hW'_J₀ : W'.submatrix J₀ id = 1 := by
    ext b' b
    have hσ : σ.symm (J₀ b') = Sum.inr b' := σ.symm_apply_eq.mpr rfl
    change (match σ.symm (J₀ b') with | Sum.inl a => -(B' (J₀ b) a) | Sum.inr b' => if b' = b then 1 else 0) =
      (1 : Matrix (Fin s) (Fin s) L) b' b
    rw [hσ, Matrix.one_apply]
  have hW'_norm : extMaxNorm v W' = 1 := by
    refine le_antisymm ?_ ?_
    · refine extMaxNorm_le_one_of_entries_le_one hv fun p b => ?_
      dsimp only [W']
      cases σ.symm p with
      | inl a => rw [v.map_neg]; exact hB'_ent (J₀ b) a
      | inr b' => by_cases h : b' = b <;> simp [h]
    · have hle := minor_le_extMaxNorm v W' J₀
      rwa [hW'_J₀, Matrix.det_one, map_one] at hle
  have hB'W' : B'ᵀ * W' = 0 := by
    ext a b
    rw [Matrix.mul_apply, ← Equiv.sum_comp σ, Fintype.sum_sum_type]
    have h1' : ∑ a' : Fin r, B'ᵀ a (I₀ a') * W' (I₀ a') b = -(B' (J₀ b) a) := by
      rw [Finset.sum_eq_single a]
      · have hdiag : B' (I₀ a) a = 1 := by
          simpa [Matrix.one_apply] using congrFun (congrFun hB'_I₀ a) a
        rw [Matrix.transpose_apply, hdiag, one_mul, hW'_I₀]
      · intro a' _ hne
        have h0 : B' (I₀ a') a = 0 := by
          have := congrFun (congrFun hB'_I₀ a') a
          simpa [Matrix.one_apply, hne] using this
        rw [Matrix.transpose_apply, h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ a) h
    have h2' : ∑ b' : Fin s, B'ᵀ a (J₀ b') * W' (J₀ b') b = B' (J₀ b) a := by
      rw [Finset.sum_eq_single b]
      · have h1'' : W' (J₀ b) b = 1 := by
          simpa [Matrix.one_apply] using congrFun (congrFun hW'_J₀ b) b
        rw [Matrix.transpose_apply, h1'', mul_one]
      · intro b' _ hne
        have h0 : W' (J₀ b') b = 0 := by
          have := congrFun (congrFun hW'_J₀ b') b
          simpa [Matrix.one_apply, hne] using this
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ b) h
    change (∑ a' : Fin r, B'ᵀ a (I₀ a') * W' (I₀ a') b) +
        (∑ b' : Fin s, B'ᵀ a (J₀ b') * W' (J₀ b') b) = 0
    rw [h1', h2', neg_add_cancel]
  set P' := G⁻¹ᵀ * M_P
  set C₂ : Matrix (Fin s) (Fin s) L := P'.submatrix J₀ id
  have hB'P' : B'ᵀ * P' = 0 := by
    calc B'ᵀ * P' = C₁ᵀ * (M_Bᵀ * (Gᵀ * G⁻¹ᵀ) * M_P) := by
          simp [B', P', Matrix.transpose_mul, Matrix.mul_assoc]
      _ = C₁ᵀ * (M_Bᵀ * M_P) := by
          rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul G hG, Matrix.transpose_one, Matrix.mul_one]
      _ = 0 := by rw [horth, Matrix.mul_zero]
  have hP'_eq : P' = W' * C₂ := by
    ext p b
    obtain ⟨sp, rfl⟩ : ∃ sp, σ sp = p := ⟨σ.symm p, σ.apply_symm_apply p⟩
    cases sp with
    | inr b' =>
      change P' (J₀ b') b = (W' * C₂) (J₀ b') b
      have hmul : (W' * C₂).submatrix J₀ id = W'.submatrix J₀ id * C₂ := by
        ext i j; simp [Matrix.mul_apply]
      have h1' : (W' * C₂) (J₀ b') b = (W'.submatrix J₀ id * C₂) b' b := by
        simpa using congrFun (congrFun hmul b') b
      rw [h1', hW'_J₀, Matrix.one_mul]; rfl
    | inl a =>
      change P' (I₀ a) b = (W' * C₂) (I₀ a) b
      have h0 : (B'ᵀ * P') a b = 0 := congrFun (congrFun hB'P' a) b
      rw [Matrix.mul_apply, ← Equiv.sum_comp σ, Fintype.sum_sum_type] at h0
      have hsum1 : ∑ a' : Fin r, B'ᵀ a (I₀ a') * P' (I₀ a') b = P' (I₀ a) b := by
        rw [Finset.sum_eq_single a]
        · have hd : B' (I₀ a) a = 1 := by
            simpa [Matrix.one_apply] using congrFun (congrFun hB'_I₀ a) a
          rw [Matrix.transpose_apply, hd, one_mul]
        · intro a' _ hne
          have hz : B' (I₀ a') a = 0 := by
            have := congrFun (congrFun hB'_I₀ a') a; simpa [Matrix.one_apply, hne] using this
          rw [Matrix.transpose_apply, hz, zero_mul]
        · intro h; exact absurd (Finset.mem_univ a) h
      have hsum2 : ∑ b' : Fin s, B'ᵀ a (J₀ b') * P' (J₀ b') b = -(W' * C₂) (I₀ a) b := by
        rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Matrix.transpose_apply, hW'_I₀, neg_mul, neg_neg]; rfl
      change (∑ a' : Fin r, B'ᵀ a (I₀ a') * P' (I₀ a') b) +
          (∑ b' : Fin s, B'ᵀ a (J₀ b') * P' (J₀ b') b) = 0 at h0
      rw [hsum1, hsum2, add_neg_eq_zero] at h0
      exact h0
  have hP'_norm : extMaxNorm v P' = v C₂.det := by
    rw [hP'_eq, extMaxNorm_mul_right, hW'_norm, one_mul]
  let L_mat : Matrix (Fin r ⊕ Fin s) (Fin D) L := fun sr p =>
    match sr with
    | Sum.inl a => if p = I₀ a then 1 else 0
    | Sum.inr b => W' p b
  let R_mat : Matrix (Fin D) (Fin r ⊕ Fin s) L := fun p sc =>
    match sc with
    | Sum.inl a => B' p a
    | Sum.inr b => (G * N) p b
  have hL_det : (L_mat.submatrix id σ).det = 1 := by
    have hform : L_mat.submatrix id σ =
        Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) L) 0 (-(B'.submatrix J₀ id)) (1 : Matrix (Fin s) (Fin s) L) := by
      ext sr sc
      cases sr with
      | inl a =>
        cases sc with
        | inl a' =>
          change (if I₀ a' = I₀ a then (1 : L) else 0) = (1 : Matrix (Fin r) (Fin r) L) a a'
          by_cases ha : a = a'
          · subst ha; simp [Matrix.one_apply]
          · have hne : I₀ a' ≠ I₀ a := fun heq => ha (I₀.injective heq).symm
            simp [Matrix.one_apply, ha, hne]
        | inr b' =>
          change (if J₀ b' = I₀ a then (1 : L) else 0) = 0
          simp [(hIJ_disj a b').symm]
      | inr b =>
        cases sc with
        | inl a' =>
          change W' (I₀ a') b = -(B' (J₀ b) a')
          exact hW'_I₀ a' b
        | inr b' =>
          change W' (J₀ b') b = (1 : Matrix (Fin s) (Fin s) L) b b'
          have h1' : W' (J₀ b') b = (1 : Matrix (Fin s) (Fin s) L) b' b := congrFun (congrFun hW'_J₀ b') b
          rw [h1']
          by_cases hb : b = b'
          · subst hb; simp [Matrix.one_apply]
          · simp [Matrix.one_apply, hb, Ne.symm hb]
    rw [hform, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hLR : L_mat * R_mat = Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) L)
      ((G * N).submatrix I₀ id) 0 (W'ᵀ * (G * N)) := by
    ext sr sc
    cases sr with
    | inl a =>
      cases sc with
      | inl a' =>
        rw [Matrix.mul_apply]
        rw [Finset.sum_eq_single (I₀ a)]
        · have hd : B' (I₀ a) a' = (1 : Matrix (Fin r) (Fin r) L) a a' := congrFun (congrFun hB'_I₀ a) a'
          simpa [L_mat, R_mat] using hd
        · intro p _ hne; simp [L_mat, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      | inr b' =>
        rw [Matrix.mul_apply, Finset.sum_eq_single (I₀ a)]
        · simp [L_mat, R_mat]
        · intro p _ hne; simp [L_mat, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    | inr b =>
      cases sc with
      | inl a' =>
        have h0 : (B'ᵀ * W') a' b = 0 := congrFun (congrFun hB'W' a') b
        rw [Matrix.mul_apply] at h0 ⊢
        rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, ← h0]
        exact Finset.sum_congr rfl fun k _ => mul_comm (W' k b) (B' k a')
      | inr b' =>
        rw [Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.mul_apply]
        rfl
  have hLR_det : (W'ᵀ * (G * N)).det = (R_mat.submatrix σ id).det := by
    have hmul : L_mat * R_mat = L_mat.submatrix id σ * R_mat.submatrix σ id := by
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp σ]
      rfl
    have hdet := congrArg Matrix.det hmul
    rw [hLR, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
        Matrix.det_mul, hL_det, one_mul] at hdet
    exact hdet
  have hR_det : v (R_mat.submatrix σ id).det =
      v G.det * v ((concatCols M_B N).submatrix id (finCongr hrs).symm).det * v C₁.det := by
    let eD : Fin r ⊕ Fin s ≃ Fin D := blockSplitEquiv hrs
    let R_D : Matrix (Fin D) (Fin D) L := R_mat.submatrix id eD.symm
    have hRD_eq : R_D = G * ((concatCols M_B N).submatrix id (finCongr hrs).symm) *
        blockSplitMatrix hrs C₁ 0 1 := by
      ext p q
      obtain ⟨sq, rfl⟩ : ∃ sq, eD sq = q := ⟨eD.symm q, eD.apply_symm_apply q⟩
      rw [Matrix.mul_apply, ← Equiv.sum_comp eD, Fintype.sum_sum_type]
      cases sq with
      | inl a =>
        have hz : ∑ b : Fin s, (G * (concatCols M_B N).submatrix id (finCongr hrs).symm) p (eD (Sum.inr b)) *
            blockSplitMatrix hrs C₁ 0 (1 : Matrix (Fin s) (Fin s) L) (eD (Sum.inr b)) (eD (Sum.inl a)) = 0 :=
          Finset.sum_eq_zero fun b _ => by rw [blockSplitMatrix_apply_inr_inl, mul_zero]
        rw [hz, add_zero]
        have hRD_l : R_D p (eD (Sum.inl a)) = (G * M_B * C₁) p a := by
          dsimp only [R_D]; rw [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
        rw [hRD_l]
        rw [Matrix.mul_apply]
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
            blockSplitMatrix hrs C₁ 0 (1 : Matrix (Fin s) (Fin s) L) (eD (Sum.inl a)) (eD (Sum.inr b)) = 0 :=
          Finset.sum_eq_zero fun a _ => by rw [blockSplitMatrix_apply_inl_inr]; simp
        rw [hz, zero_add]
        rw [Finset.sum_eq_single b]
        · rw [blockSplitMatrix_apply_inr_inr, Matrix.one_apply_eq, mul_one]
          have hRD_r : R_D p (eD (Sum.inr b)) = (G * N) p b := by
            dsimp only [R_D]; rw [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
          rw [hRD_r]
          rw [Matrix.mul_apply, Matrix.mul_apply]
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
    let τ : Equiv.Perm (Fin D) := eD.symm.trans σ
    have hperm : (R_mat.submatrix σ id).reindex eD eD = R_D.submatrix τ id := by
      ext i j; simp [R_D, τ]
    have hdet_eq : v (R_mat.submatrix σ id).det = v R_D.det := by
      have h1' : (R_mat.submatrix σ id).det = (R_D.submatrix τ id).det := by
        rw [← Matrix.det_reindex_self eD, hperm]
      rw [h1', Matrix.det_permute, map_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hsg | hsg <;> simp [hsg]
    rw [hdet_eq, hRD_eq, Matrix.det_mul, Matrix.det_mul, blockSplitMatrix_det, Matrix.det_one,
        mul_one, map_mul, map_mul]
  -- Finally relate `M_Pᵀ * N = C₂ᵀ * (W'ᵀ * (G * N))`!
  have hPN_eq : M_Pᵀ * N = C₂ᵀ * (W'ᵀ * (G * N)) := by
    calc M_Pᵀ * N = M_Pᵀ * ((G⁻¹ * G) * N) := by rw [Matrix.nonsing_inv_mul G hG, Matrix.one_mul]
      _ = P'ᵀ * (G * N) := by simp [P', Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (W' * C₂)ᵀ * (G * N) := by rw [hP'_eq]
      _ = C₂ᵀ * (W'ᵀ * (G * N)) := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
  have hPN_det : v (M_Pᵀ * N).det = v C₂.det * v (W'ᵀ * (G * N)).det := by
    rw [hPN_eq, Matrix.det_mul, Matrix.det_transpose, map_mul]
  rw [hLR_det, hR_det, hC₁_val] at hPN_det
  rw [hP'_norm]
  have hpos := hGMB_pos
  have hcalc := congrArg (extMaxNorm v (G * M_B) * ·) hPN_det
  have hrhs : extMaxNorm v (G * M_B) *
      (v C₂.det * (v G.det * v ((concatCols M_B N).submatrix id (finCongr hrs).symm).det *
        (extMaxNorm v (G * M_B))⁻¹)) =
      v C₂.det * v G.det * v ((concatCols M_B N).submatrix id (finCongr hrs).symm).det := by
    field_simp [hpos.ne']
  rw [hrhs] at hcalc
  exact hcalc.symm

/-- **Non-Archimedean Block Lower Bound**:
Given `M_i = blockSplitMatrix h (A_i) (C_i) (B_i)` and any `G, H ∈ GL_D(L)`, there exist
`G₁, H₁ ∈ GL_{D₁}(L)` and `G₂, H₂ ∈ GL_{D₂}(L)` with
`v (H₁.det * G₁.det) * v (H₂.det * G₂.det) = v (H.det * G.det)` and
`maxEntryNorm v (H₁ * A i * G₁) ≤ maxEntryNorm v (H * M i * G)` and
`maxEntryNorm v (H₂ * B i * G₂) ≤ maxEntryNorm v (H * M i * G)`. -/
theorem nonarch_block_lower_bound {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D) {ι : Type*}
    {v : AbsoluteValue L ℝ} (hv : IsNonarchimedean v)
    (A : ι → Matrix (Fin D₁) (Fin D₁) L) (C : ι → Matrix (Fin D₁) (Fin D₂) L)
    (B : ι → Matrix (Fin D₂) (Fin D₂) L)
    {G H : Matrix (Fin D) (Fin D) L} (hG : IsUnit G.det) (hH : IsUnit H.det) :
    ∃ (G₁ H₁ : Matrix (Fin D₁) (Fin D₁) L) (G₂ H₂ : Matrix (Fin D₂) (Fin D₂) L),
      IsUnit G₁.det ∧ IsUnit H₁.det ∧ IsUnit G₂.det ∧ IsUnit H₂.det ∧
      v (H₁.det * G₁.det) * v (H₂.det * G₂.det) = v (H.det * G.det) ∧
      (∀ i, maxEntryNorm v (H₁ * A i * G₁) ≤
        maxEntryNorm v (H * blockSplitMatrix h (A i) (C i) (B i) * G)) ∧
      (∀ i, maxEntryNorm v (H₂ * B i * G₂) ≤
        maxEntryNorm v (H * blockSplitMatrix h (A i) (C i) (B i) * G)) := by
  -- Helper: given any `X ∈ GL_D(L)`, construct `U ∈ GL_D(L)` with all entries of `U` and `U⁻¹` `≤ 1`,
  -- `v U.det = 1`, and `U⁻¹ * X` block upper triangular (preserving the first `D₁` coordinates)!
  have hex_tri : ∀ X : Matrix (Fin D) (Fin D) L, IsUnit X.det →
      ∃ (U : Matrix (Fin D) (Fin D) L)
        (X₁ : Matrix (Fin D₁) (Fin D₁) L) (X₁₂ : Matrix (Fin D₁) (Fin D₂) L)
        (X₂ : Matrix (Fin D₂) (Fin D₂) L),
        IsUnit U.det ∧ v U.det = 1 ∧
        (∀ p q, v (U p q) ≤ 1) ∧ (∀ p q, v (U⁻¹ p q) ≤ 1) ∧
        U⁻¹ * X = blockSplitMatrix h X₁ X₁₂ X₂ := by
    intro X hX
    set e := blockSplitEquiv h
    let X₀ : Matrix (Fin D) (Fin D₁) L := fun p a => X p (e (Sum.inl a))
    have hX₀_inj : Function.Injective (Matrix.toLin' X₀) := by
      intro x y hxy
      let w : Fin D → L := fun q => match e.symm q with | Sum.inl a => (x - y) a | Sum.inr _ => 0
      have hXw : X *ᵥ w = 0 := by
        ext p
        rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
        have hz : ∑ b : Fin D₂, X p (e (Sum.inr b)) * w (e (Sum.inr b)) = 0 :=
          Finset.sum_eq_zero fun b _ => by simp [w]
        rw [hz, add_zero]
        have h1' : ∑ a : Fin D₁, X p (e (Sum.inl a)) * w (e (Sum.inl a)) = (X₀ *ᵥ (x - y)) p := by
          rw [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun a _ => by simp [w, X₀]
        have hxy0 : X₀ *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hxy
        rw [h1', hxy0]
      have hw0 : w = 0 := by
        have := congrArg (X⁻¹ *ᵥ ·) hXw
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul X hX, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      ext a
      have := congrFun hw0 (e (Sum.inl a))
      simp only [w, Equiv.symm_apply_apply, Pi.zero_apply, Pi.sub_apply, sub_eq_zero] at this
      exact this
    have hX₀_pos : 0 < extMaxNorm v X₀ := (extMaxNorm_pos_of_injective v hX₀_inj).2
    obtain ⟨I₀, C₀, hC₀, hB'_I₀, _, hB'_ent⟩ := exists_max_pivot_basis (by omega) hX₀_pos
    set B' := X₀ * C₀
    let S_comp : Finset (Fin D) := Finset.univ \ (Finset.univ.image I₀)
    have hS_card : S_comp.card = D₂ := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ I₀.injective, Finset.card_univ, Fintype.card_fin]
      omega
    let eJ : Fin D₂ ≃ S_comp := (Fintype.equivOfCardEq (by simp [hS_card])).symm
    let J₀ : Fin D₂ ↪ Fin D := ⟨fun b => (eJ b).1, fun b₁ b₂ h' => eJ.injective (Subtype.ext h')⟩
    have hIJ_disj : ∀ a b, I₀ a ≠ J₀ b := by
      intro a b heq
      have hmem : J₀ b ∈ S_comp := (eJ b).2
      rw [Finset.mem_sdiff] at hmem
      exact hmem.2 (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, heq⟩)
    let σ : Fin D₁ ⊕ Fin D₂ ≃ Fin D :=
      Equiv.ofBijective (Sum.elim I₀ J₀) (by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [h]⟩
        rintro (a₁ | b₁) (a₂ | b₂) heq
        · exact congrArg Sum.inl (I₀.injective heq)
        · exact absurd heq (hIJ_disj a₁ b₂)
        · exact absurd heq.symm (hIJ_disj a₂ b₁)
        · exact congrArg Sum.inr (J₀.injective heq))
    let U : Matrix (Fin D) (Fin D) L := fun p q =>
      match e.symm q with
      | Sum.inl a => B' p a
      | Sum.inr b => if p = J₀ b then 1 else 0
    have hU_ent : ∀ p q, v (U p q) ≤ 1 := by
      intro p q
      dsimp only [U]
      cases e.symm q with
      | inl a => exact hB'_ent p a
      | inr b => by_cases h' : p = J₀ b <;> simp [h']
    have hU_sub : U.submatrix σ e = Matrix.fromBlocks (1 : Matrix (Fin D₁) (Fin D₁) L) 0
        (B'.submatrix J₀ id) (1 : Matrix (Fin D₂) (Fin D₂) L) := by
      ext sr sc
      rw [Matrix.submatrix_apply]
      cases sr with
      | inl a =>
        cases sc with
        | inl a' =>
          rw [Matrix.fromBlocks_apply₁₁]
          change (match e.symm (e (Sum.inl a')) with | Sum.inl x => B' (I₀ a) x | Sum.inr y => if I₀ a = J₀ y then 1 else 0) = _
          rw [Equiv.symm_apply_apply]
          exact congrFun (congrFun hB'_I₀ a) a'
        | inr b' =>
          rw [Matrix.fromBlocks_apply₁₂]
          change (match e.symm (e (Sum.inr b')) with | Sum.inl x => B' (I₀ a) x | Sum.inr y => if I₀ a = J₀ y then 1 else 0) = 0
          rw [Equiv.symm_apply_apply]
          simp [hIJ_disj a b']
      | inr b =>
        cases sc with
        | inl a' =>
          rw [Matrix.fromBlocks_apply₂₁]
          change (match e.symm (e (Sum.inl a')) with | Sum.inl x => B' (J₀ b) x | Sum.inr y => if J₀ b = J₀ y then 1 else 0) = _
          rw [Equiv.symm_apply_apply]; rfl
        | inr b' =>
          rw [Matrix.fromBlocks_apply₂₂]
          change (match e.symm (e (Sum.inr b')) with | Sum.inl x => B' (J₀ b) x | Sum.inr y => if J₀ b = J₀ y then 1 else 0) =
            (1 : Matrix (Fin D₂) (Fin D₂) L) b b'
          rw [Equiv.symm_apply_apply]
          simp [Matrix.one_apply, J₀.injective.eq_iff]
    let τ : Equiv.Perm (Fin D) := e.symm.trans σ
    have hU_det_val : v U.det = 1 := by
      have hperm : (U.submatrix σ e).reindex e e = U.submatrix τ id := by ext i j; simp [τ]
      have h1' : (U.submatrix σ e).det = (U.submatrix τ id).det := by
        rw [← Matrix.det_reindex_self e, hperm]
      rw [hU_sub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one,
          Matrix.det_permute] at h1'
      have h2 := congrArg v h1'.symm
      rw [map_mul, map_one] at h2
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hsg | hsg <;> simpa [hsg] using h2
    have hU : IsUnit U.det := isUnit_iff_ne_zero.mpr fun h0 => by
      rw [h0, map_zero] at hU_det_val; norm_num at hU_det_val
    let Uinv : Matrix (Fin D) (Fin D) L :=
      (Matrix.fromBlocks (1 : Matrix (Fin D₁) (Fin D₁) L) 0 (-(B'.submatrix J₀ id))
        (1 : Matrix (Fin D₂) (Fin D₂) L)).submatrix e.symm σ.symm
    have hUinv_mul : Uinv * U = 1 := by
      ext i j
      obtain ⟨si, rfl⟩ : ∃ si, e si = i := ⟨e.symm i, e.apply_symm_apply i⟩
      obtain ⟨sj, rfl⟩ : ∃ sj, e sj = j := ⟨e.symm j, e.apply_symm_apply j⟩
      rw [Matrix.mul_apply, ← Equiv.sum_comp σ]
      let M₁ : Matrix (Fin D₁ ⊕ Fin D₂) (Fin D₁ ⊕ Fin D₂) L :=
        Matrix.fromBlocks (1 : Matrix (Fin D₁) (Fin D₁) L) 0 (-(B'.submatrix J₀ id))
          (1 : Matrix (Fin D₂) (Fin D₂) L)
      have h1' : (M₁ * U.submatrix σ e) si sj = (1 : Matrix (Fin D₁ ⊕ Fin D₂) (Fin D₁ ⊕ Fin D₂) L) si sj := by
        rw [hU_sub]
        have hprod : M₁ * Matrix.fromBlocks (1 : Matrix (Fin D₁) (Fin D₁) L) 0 (B'.submatrix J₀ id)
            (1 : Matrix (Fin D₂) (Fin D₂) L) = 1 := by
          simp only [M₁, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
            Matrix.one_mul, add_zero, zero_add, neg_add_cancel, Matrix.fromBlocks_one]
        rw [hprod]
      simpa [Uinv, M₁, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using h1'
    have hUinv_eq : U⁻¹ = Uinv := by
      calc U⁻¹ = 1 * U⁻¹ := (Matrix.one_mul _).symm
        _ = (Uinv * U) * U⁻¹ := by rw [hUinv_mul]
        _ = Uinv * (U * U⁻¹) := Matrix.mul_assoc _ _ _
        _ = Uinv := by rw [Matrix.mul_nonsing_inv U hU, Matrix.mul_one]
    have hUinv_ent : ∀ p q, v (U⁻¹ p q) ≤ 1 := by
      intro p q
      rw [hUinv_eq]
      dsimp only [Uinv, Matrix.submatrix_apply]
      cases e.symm p with
      | inl a =>
        cases σ.symm q with
        | inl a' => by_cases h' : a = a' <;> simp [h']
        | inr b' => simp
      | inr b =>
        cases σ.symm q with
        | inl a' => simp [hB'_ent]
        | inr b' => by_cases h' : b = b' <;> simp [h']
    -- Check `U⁻¹ * X` is block upper triangular (lower-left block is `0`)!
    have hLL : ∀ (b : Fin D₂) (a : Fin D₁), (U⁻¹ * X) (e (Sum.inr b)) (e (Sum.inl a)) = 0 := by
      intro b a
      -- Notice `X₀ = B' * C₀⁻¹`, and column `e (inl a')` of `U` is column `a'` of `B'`, so `U⁻¹ * B' = [I_{D₁}; 0]`!
      have hcol : ∀ a', U *ᵥ Pi.single (e (Sum.inl a')) 1 = fun p => B' p a' := fun a' => by
        ext p; rw [Matrix.mulVec_single_one]; change U p (e (Sum.inl a')) = B' p a'; simp [U]
      have hUX₀ : ∀ a', (U⁻¹ *ᵥ (fun p => B' p a')) (e (Sum.inr b)) = 0 := fun a' => by
        rw [← hcol a', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul U hU, Matrix.one_mulVec,
            Pi.single_eq_of_ne (fun heq => Sum.inr_ne_inl (e.injective heq))]
      have hX₀_eq : (fun p => X p (e (Sum.inl a))) = ∑ a' : Fin D₁, C₀⁻¹ a' a • (fun p => B' p a') := by
        have h1' : X₀ = B' * C₀⁻¹ := by
          simp only [B', Matrix.mul_assoc, Matrix.mul_nonsing_inv C₀ hC₀, Matrix.mul_one]
        ext p
        have h2' := congrFun (congrFun h1' p) a
        simpa [X₀, Matrix.mul_apply, Finset.sum_apply, mul_comm] using h2'
      have hcolX : (U⁻¹ * X) (e (Sum.inr b)) (e (Sum.inl a)) =
          (U⁻¹ *ᵥ (fun p => X p (e (Sum.inl a)))) (e (Sum.inr b)) := by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hcolX, hX₀_eq, Matrix.mulVec_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun a' _ => by
        rw [Matrix.mulVec_smul, Pi.smul_apply, hUX₀ a', smul_zero]
    let X₁ : Matrix (Fin D₁) (Fin D₁) L := fun r c => (U⁻¹ * X) (e (Sum.inl r)) (e (Sum.inl c))
    let X₁₂ : Matrix (Fin D₁) (Fin D₂) L := fun r c => (U⁻¹ * X) (e (Sum.inl r)) (e (Sum.inr c))
    let X₂ : Matrix (Fin D₂) (Fin D₂) L := fun r c => (U⁻¹ * X) (e (Sum.inr r)) (e (Sum.inr c))
    refine ⟨U, X₁, X₁₂, X₂, hU, hU_det_val, hU_ent, hUinv_ent, ?_⟩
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
  -- Apply `hex_tri` to `H` (giving `U_H⁻¹ * H = block(H₁, H₁₂, H₂)`) and to `G⁻¹` (giving `U_G⁻¹ * G⁻¹ = block(...)`,
  -- hence `G * U_G = block(G₁, G₁₂, G₂)`)!
  obtain ⟨U_H, H₁, H₁₂, H₂, hUH, hUH_det, _, hUHinv_ent, hUH_block⟩ := hex_tri H hH
  have hGinv : IsUnit G⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hG.ne_zero)
  obtain ⟨U_G, K₁, K₁₂, K₂, hUG, hUG_det, hUG_ent, _, hUG_block⟩ := hex_tri G⁻¹ hGinv
  have hH_block_det : IsUnit H₁.det ∧ IsUnit H₂.det := by
    have hdet : (U_H⁻¹ * H).det = H₁.det * H₂.det := by rw [hUH_block, blockSplitMatrix_det]
    have hu : IsUnit (H₁.det * H₂.det) := by
      rw [← hdet, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact (isUnit_iff_ne_zero.mpr (inv_ne_zero hUH.ne_zero)).mul hH
    exact ⟨isUnit_of_mul_isUnit_left hu, isUnit_of_mul_isUnit_right hu⟩
  have hK_block_det : IsUnit K₁.det ∧ IsUnit K₂.det := by
    have hdet : (U_G⁻¹ * G⁻¹).det = K₁.det * K₂.det := by rw [hUG_block, blockSplitMatrix_det]
    have hu : IsUnit (K₁.det * K₂.det) := by
      rw [← hdet, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact (isUnit_iff_ne_zero.mpr (inv_ne_zero hUG.ne_zero)).mul hGinv
    exact ⟨isUnit_of_mul_isUnit_left hu, isUnit_of_mul_isUnit_right hu⟩
  let G₁ := K₁⁻¹
  let G₂ := K₂⁻¹
  let G₁₂ := -(K₁⁻¹ * K₁₂ * K₂⁻¹)
  have hG₁ : IsUnit G₁.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hK_block_det.1.ne_zero)
  have hG₂ : IsUnit G₂.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hK_block_det.2.ne_zero)
  have hGUG_block : G * U_G = blockSplitMatrix h G₁ G₁₂ G₂ := by
    have hmul : blockSplitMatrix h K₁ K₁₂ K₂ * blockSplitMatrix h G₁ G₁₂ G₂ = 1 := by
      rw [blockSplitMatrix_mul]
      have h1' : K₁ * G₁ = 1 := Matrix.mul_nonsing_inv K₁ hK_block_det.1
      have h2' : K₂ * G₂ = 1 := Matrix.mul_nonsing_inv K₂ hK_block_det.2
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
    calc G * U_G = (G * U_G) * 1 := (Matrix.mul_one _).symm
      _ = (G * U_G) * (blockSplitMatrix h K₁ K₁₂ K₂ * blockSplitMatrix h G₁ G₁₂ G₂) := by rw [hmul]
      _ = ((G * U_G) * (U_G⁻¹ * G⁻¹)) * blockSplitMatrix h G₁ G₁₂ G₂ := by
          rw [← hUG_block, ← Matrix.mul_assoc]
      _ = blockSplitMatrix h G₁ G₁₂ G₂ := by
          have hinv2 : (G * U_G) * (U_G⁻¹ * G⁻¹) = 1 := by
            calc (G * U_G) * (U_G⁻¹ * G⁻¹) = G * (U_G * U_G⁻¹) * G⁻¹ := by simp [Matrix.mul_assoc]
              _ = G * G⁻¹ := by rw [Matrix.mul_nonsing_inv U_G hUG, Matrix.mul_one]
              _ = 1 := Matrix.mul_nonsing_inv G hG
          rw [hinv2, Matrix.one_mul]
  have hdet_prod : v (H₁.det * G₁.det) * v (H₂.det * G₂.det) = v (H.det * G.det) := by
    have hH_det : v H₁.det * v H₂.det = v H.det := by
      have h1' := congrArg (fun M => v M.det) hUH_block
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', map_mul, map_inv₀,
          hUH_det, inv_one, one_mul, blockSplitMatrix_det, map_mul] at h1'
      exact h1'.symm
    have hG_det : v G₁.det * v G₂.det = v G.det := by
      have h1' := congrArg (fun M => v M.det) hGUG_block
      rw [Matrix.det_mul, map_mul, hUG_det, mul_one, blockSplitMatrix_det, map_mul] at h1'
      exact h1'.symm
    simp only [map_mul]
    calc v H₁.det * v G₁.det * (v H₂.det * v G₂.det)
        = (v H₁.det * v H₂.det) * (v G₁.det * v G₂.det) := by ring
      _ = v H.det * v G.det := by rw [hH_det, hG_det]
  have hblock_norm : ∀ i,
      U_H⁻¹ * (H * blockSplitMatrix h (A i) (C i) (B i) * G) * U_G =
        blockSplitMatrix h (H₁ * A i * G₁)
          (H₁ * A i * G₁₂ + (H₁ * C i + H₁₂ * B i) * G₂) (H₂ * B i * G₂) := by
    intro i
    calc U_H⁻¹ * (H * blockSplitMatrix h (A i) (C i) (B i) * G) * U_G
        = (U_H⁻¹ * H) * blockSplitMatrix h (A i) (C i) (B i) * (G * U_G) := by simp [Matrix.mul_assoc]
      _ = blockSplitMatrix h H₁ H₁₂ H₂ * blockSplitMatrix h (A i) (C i) (B i) *
            blockSplitMatrix h G₁ G₁₂ G₂ := by rw [hUH_block, hGUG_block]
      _ = blockSplitMatrix h (H₁ * A i * G₁)
            (H₁ * A i * G₁₂ + (H₁ * C i + H₁₂ * B i) * G₂) (H₂ * B i * G₂) := by
            simp [blockSplitMatrix_mul]
  have hent_le : ∀ i p q,
      v ((U_H⁻¹ * (H * blockSplitMatrix h (A i) (C i) (B i) * G) * U_G) p q) ≤
        maxEntryNorm v (H * blockSplitMatrix h (A i) (C i) (B i) * G) := by
    intro i p q
    set M' := H * blockSplitMatrix h (A i) (C i) (B i) * G
    have h1' : ∀ r c, v ((U_H⁻¹ * M') r c) ≤ maxEntryNorm v M' := fun r c => by
      simpa [one_mul] using mul_entries_le hv zero_le_one (maxEntryNorm_nonneg v M')
        hUHinv_ent (fun a b => entry_le_maxEntryNorm v M' a b) r c
    simpa [mul_one] using mul_entries_le hv (maxEntryNorm_nonneg v M') zero_le_one
      h1' hUG_ent p q
  refine ⟨G₁, H₁, G₂, H₂, hG₁, hH_block_det.1, hG₂, hH_block_det.2, hdet_prod, ?_, ?_⟩
  · intro i
    rw [maxEntryNorm_le_iff v _ (maxEntryNorm_nonneg v _)]
    intro r c
    have hle := hent_le i (blockSplitEquiv h (Sum.inl r)) (blockSplitEquiv h (Sum.inl c))
    rwa [hblock_norm i, blockSplitMatrix_apply_inl_inl] at hle
  · intro i
    rw [maxEntryNorm_le_iff v _ (maxEntryNorm_nonneg v _)]
    intro r c
    have hle := hent_le i (blockSplitEquiv h (Sum.inr r)) (blockSplitEquiv h (Sum.inr c))
    rwa [hblock_norm i, blockSplitMatrix_apply_inr_inr] at hle

end NonArchExt

end SharpOperatorGap
