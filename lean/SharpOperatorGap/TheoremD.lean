import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import SharpOperatorGap.RealInequalities
import SharpOperatorGap.Algebraic
import SharpOperatorGap.ArchMetric

/-!
# Theorem D (Two-Vertex Determinant Pencil Bounds) & All-Vertices Sum-of-Squares Inequalities

This file formalizes:
1. **Regularized finite-grid vertex Jensen lemma** (`finite_grid_vertex_jensen`):
   avoids multidimensional Haar measure completely by averaging `log (‖f(z)‖ + ε)` over the
   finite `M`-th roots-of-unity grid `μ_M^m` using pigeonhole radius separation and the
   cyclotomic product identity `∏_{k < M} (1 - a ζ^k) = 1 - a^M`.
2. **Simultaneous unitary triangularization of nonsingular binary complex pencils**
   (`exists_unitary_triang_binary`), cyclic product factorization, and **Theorem D**:
   - `det_pencil_vertex_prod_le`: `‖c_α‖ * ‖c_β‖ ≤ (1/2)^δ * H(B)^d` (`δ = (1/2) ‖α - β‖_1`);
   - `det_pencil_vertex_sum_sq_le`: `‖c_α‖^2 + ‖c_β‖^2 ≤ H(B)^d` for distinct vertices `α ≠ β`.
3. **All-vertices sum-of-squares inequalities (Theorem D')**:
   - `all_vertices_coeff_le_gram_at_most_two_partial`: `‖c_α‖^2 ≤ q_α` when at most 2 slices are
     partially used (`0 < α_i < rank B_i`);
   - `all_vertices_sum_sq_le_dim_le_two`: unconditional all-vertices bound for `d ≤ 2` (all `m`);
   - `all_vertices_dim3_layer_ineq`: `d = 3` rank-2 anchor layer inequality via `∧^2 C` nuclear norm;
   - `all_vertices_sum_sq_le_dim3_squarefree` and `all_vertices_sum_sq_le_dim3_m3`;
   - `all_vertices_coeffwise_obstruction_3x3`: explicit `3 × 3` triple with `|c_{111}|^2 = 4 > 2 = q_{111}`
     and `H^3 = 8`.
-/

namespace SharpOperatorGap

open Matrix Finset
open scoped ComplexOrder

/-! ## Section 1: Determinant Pencil Definitions & Regularized Finite-Grid Vertex Jensen -/

section FiniteGridVertexJensen

/-- The determinant polynomial `det (∑_i X_i • B_i)` in `MvPolynomial (Fin m) ℂ`. -/
noncomputable def detPencilPoly {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  Matrix.det (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • (B i).map MvPolynomial.C)

/-- Pointwise evaluation `det (∑_i z_i • B_i)`. -/
noncomputable def detPencilEval {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (z : Fin m → ℂ) : ℂ :=
  Matrix.det (∑ i : Fin m, z i • B i)

lemma eval_detPencilPoly {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℂ) (z : Fin m → ℂ) :
    MvPolynomial.eval z (detPencilPoly B) = detPencilEval B z := by
  unfold detPencilPoly detPencilEval
  rw [RingHom.map_det]
  congr 1
  ext r c
  simp [Matrix.sum_apply, map_sum, map_mul]

/-- Average squared Frobenius energy `H(B) = (1/d) ∑_i ‖B_i‖_F^2`. -/
noncomputable def avgFrobEnergy {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (∑ i : Fin m, frobNormSq (B i)) / (d : ℝ)

lemma avgFrobEnergy_nonneg {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ avgFrobEnergy B :=
  div_nonneg (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _) (Nat.cast_nonneg d)

/-- `α` is an exposed (Newton-polytope) vertex of `f : MvPolynomial (Fin m) ℂ`:
`f.coeff α ≠ 0` and some integer linear functional `u : Fin m → ℤ` attains its strict maximum
on `f.support` at `α`. -/
def IsExposedVertex {m : ℕ} (f : MvPolynomial (Fin m) ℂ) (α : Fin m →₀ ℕ) : Prop :=
  f.coeff α ≠ 0 ∧
    ∃ u : Fin m → ℤ, ∀ γ ∈ f.support, γ ≠ α →
      ∑ i : Fin m, u i * (γ i : ℤ) < ∑ i : Fin m, u i * (α i : ℤ)

/-- Half `ℓ^1`-distance `(1/2) ∑_i |α_i - β_i|` between two exponent vectors. -/
noncomputable def l1HalfDist {m : ℕ} (α β : Fin m →₀ ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin m, |(α i : ℝ) - (β i : ℝ)|

/-- Every monomial in `detPencilPoly B` has total degree `d`. -/
lemma detPencilPoly_degree_eq {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    {α : Fin m →₀ ℕ} (hα : α ∈ (detPencilPoly B).support) :
    ∑ i : Fin m, α i = d := by
  classical
  have hmem_add : ∀ {p q : MvPolynomial (Fin m) ℂ} {k : ℕ},
      (∀ γ ∈ p.support, ∑ i : Fin m, γ i = k) →
      (∀ γ ∈ q.support, ∑ i : Fin m, γ i = k) →
      ∀ γ ∈ (p + q).support, ∑ i : Fin m, γ i = k := fun hp hq γ hγ => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hγ) with h | h
    · exact hp γ h
    · exact hq γ h
  have hmem_sum : ∀ {ι : Type} (s : Finset ι) (g : ι → MvPolynomial (Fin m) ℂ) (k : ℕ),
      (∀ a ∈ s, ∀ γ ∈ (g a).support, ∑ i : Fin m, γ i = k) →
      ∀ γ ∈ (∑ a ∈ s, g a).support, ∑ i : Fin m, γ i = k := by
    intro ι s g k hg
    induction s using Finset.cons_induction with
    | empty => intro γ hγ; simp at hγ
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact hmem_add (hg a (Finset.mem_cons_self a s))
        (ih fun b hb => hg b (Finset.mem_cons_of_mem hb))
  have hmem_mul : ∀ (p q : MvPolynomial (Fin m) ℂ) {k₁ k₂ : ℕ},
      (∀ γ ∈ p.support, ∑ i : Fin m, γ i = k₁) →
      (∀ γ ∈ q.support, ∑ i : Fin m, γ i = k₂) →
      ∀ γ ∈ (p * q).support, ∑ i : Fin m, γ i = k₁ + k₂ := fun p q _ _ hp hq γ hγ => by
    rcases Finset.mem_add.mp (MvPolynomial.support_mul p q hγ) with ⟨γ₁, hγ₁, γ₂, hγ₂, rfl⟩
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
    rw [hp γ₁ hγ₁, hq γ₂ hγ₂]
  have hmem_prod : ∀ (s : Finset (Fin d)) (g : Fin d → MvPolynomial (Fin m) ℂ),
      (∀ r ∈ s, ∀ γ ∈ (g r).support, ∑ i : Fin m, γ i = 1) →
      ∀ γ ∈ (∏ r ∈ s, g r).support, ∑ i : Fin m, γ i = s.card := by
    intro s g hg
    induction s using Finset.cons_induction with
    | empty =>
      intro γ hγ
      rw [Finset.prod_empty, MvPolynomial.support_one] at hγ
      have h1 : γ = 0 := Finset.mem_singleton.mp hγ
      subst h1; simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.card_cons, add_comm]
      exact hmem_mul _ _ (hg a (Finset.mem_cons_self a s))
        (ih fun r hr => hg r (Finset.mem_cons_of_mem hr))
  have hentry : ∀ r c : Fin d, ∀ γ ∈
      ((∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • (B i).map MvPolynomial.C) r c).support,
      ∑ i : Fin m, γ i = 1 := by
    intro r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    refine hmem_sum Finset.univ _ 1 fun j _ γ hγ => ?_
    have hmul := hmem_mul _ _ (k₁ := 1) (k₂ := 0)
      (fun γ₁ hγ₁ => by
        have h1 : γ₁ = Finsupp.single j 1 := by
          rw [MvPolynomial.support_X] at hγ₁; exact Finset.mem_singleton.mp hγ₁
        subst h1; simp [Finsupp.single_apply])
      (fun γ₂ hγ₂ => by
        have h2 : γ₂ = 0 := by
          by_contra hne
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, if_neg (Ne.symm hne)] at hγ₂
          exact hγ₂ rfl
        subst h2; simp)
      γ hγ
    simpa using hmul
  unfold detPencilPoly at hα
  rw [Matrix.det_apply] at hα
  refine hmem_sum Finset.univ _ d (fun σ _ γ hγ => ?_) α hα
  have hsmul : ∀ γ ∈ ((Equiv.Perm.sign σ : ℤ) •
      ∏ r : Fin d, (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • (B i).map MvPolynomial.C) (σ r) r).support,
      ∑ i : Fin m, γ i = d := by
    intro γ hγ
    have hmem_p : γ ∈ (∏ r : Fin d,
        (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • (B i).map MvPolynomial.C) (σ r) r).support := by
      rw [MvPolynomial.mem_support_iff] at hγ ⊢
      intro h0; apply hγ
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
      · simp only [Units.val_one, one_zsmul]; exact h0
      · simp only [Units.val_neg, Units.val_one, neg_smul, one_zsmul, MvPolynomial.coeff_neg, neg_eq_zero]; exact h0
    have hres := hmem_prod Finset.univ _ (fun r _ => hentry (σ r) r) γ hmem_p
    simpa using hres
  exact hsmul γ hγ

/-- `k`-th `M`-th root of unity `exp (2 π i k / M)`. -/
noncomputable def rootOfUnity (M : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ))

lemma norm_rootOfUnity (M : ℕ) (k : ℤ) : ‖rootOfUnity M k‖ = 1 := by
  unfold rootOfUnity
  have harg : (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) =
      (((2 * Real.pi * (k : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma rootOfUnity_add (M : ℕ) (a b : ℤ) :
    rootOfUnity M (a + b) = rootOfUnity M a * rootOfUnity M b := by
  unfold rootOfUnity
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

lemma rootOfUnity_neg (M : ℕ) (a : ℤ) :
    rootOfUnity M (-a) = (rootOfUnity M a)⁻¹ := by
  unfold rootOfUnity
  rw [← Complex.exp_neg]
  congr 1; push_cast; ring

lemma rootOfUnity_star (M : ℕ) (a : ℤ) :
    star (rootOfUnity M a) = rootOfUnity M (-a) := by
  unfold rootOfUnity
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

lemma rootOfUnity_pow (M : ℕ) (a : ℤ) (n : ℕ) :
    rootOfUnity M a ^ n = rootOfUnity M (a * (n : ℤ)) := by
  unfold rootOfUnity
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma rootOfUnity_zpow (M : ℕ) (a b : ℤ) :
    rootOfUnity M a ^ b = rootOfUnity M (a * b) := by
  unfold rootOfUnity
  rw [← Complex.exp_int_mul]
  congr 1; push_cast; ring

lemma rootOfUnity_period {M : ℕ} (hM : 0 < M) (a : ℤ) :
    rootOfUnity M (a + M) = rootOfUnity M a := by
  rw [rootOfUnity_add]
  have h1 : rootOfUnity M M = 1 := by
    unfold rootOfUnity
    have hM' : ((M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hsimp : 2 * ↑Real.pi * Complex.I * ↑(M : ℤ) / ↑M = 2 * ↑Real.pi * Complex.I := by
      push_cast; field_simp [hM']
    rw [hsimp, Complex.exp_two_pi_mul_I]
  rw [h1, mul_one]

lemma rootOfUnity_mod {M : ℕ} (hM : 0 < M) (a : ℤ) :
    rootOfUnity M (a % (M : ℤ)) = rootOfUnity M a := by
  have hdiv : a = a % (M : ℤ) + (M : ℤ) * (a / (M : ℤ)) := by
    have := Int.emod_add_mul_ediv a (M : ℤ); linarith
  conv_rhs => rw [hdiv, rootOfUnity_add]
  have h1 : rootOfUnity M ((M : ℤ) * (a / (M : ℤ))) = 1 := by
    rw [← rootOfUnity_zpow]
    have hM1 : rootOfUnity M M = 1 := by
      unfold rootOfUnity
      have hM' : ((M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hsimp : 2 * ↑Real.pi * Complex.I * ↑(M : ℤ) / ↑M = 2 * ↑Real.pi * Complex.I := by
        push_cast; field_simp [hM']
      rw [hsimp, Complex.exp_two_pi_mul_I]
    rw [hM1, _root_.one_zpow]
  rw [h1, mul_one]

lemma rootOfUnity_fin_inj {M : ℕ} (hM : 0 < M) :
    Function.Injective (fun k : Fin M => rootOfUnity M (k.1 : ℤ)) := by
  intro a b hab
  dsimp only at hab
  have hratio : rootOfUnity M ((a.1 : ℤ) - (b.1 : ℤ)) = 1 := by
    rw [sub_eq_add_neg, rootOfUnity_add, rootOfUnity_neg, hab, mul_inv_cancel₀]
    unfold rootOfUnity; exact Complex.exp_ne_zero _
  unfold rootOfUnity at hratio
  rw [Complex.exp_eq_one_iff] at hratio
  obtain ⟨n, hn⟩ := hratio
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hmul : (((a.1 : ℤ) - (b.1 : ℤ) : ℤ) : ℂ) = ((n * (M : ℤ) : ℤ) : ℂ) := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (((a.1 : ℤ) - (b.1 : ℤ) : ℤ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (M : ℂ)) := by
      have h2 := congrArg (· * (M : ℂ)) hn
      rw [div_mul_cancel₀ _ hM'] at h2
      push_cast at h2 ⊢
      linear_combination h2
    have hc : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
    push_cast at h1 ⊢
    exact mul_left_cancel₀ hc h1
  have hint : (a.1 : ℤ) - (b.1 : ℤ) = n * (M : ℤ) := Int.cast_injective hmul
  have haM : (a.1 : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr a.2
  have hbM : (b.1 : ℤ) < (M : ℤ) := Int.ofNat_lt.mpr b.2
  have hn0 : n = 0 := by nlinarith
  rw [hn0, zero_mul] at hint
  exact Fin.ext (by omega)

lemma sum_rootOfUnity_eq_zero {M : ℕ} (hM : 0 < M) {r : ℤ} (hr : ¬ ((M : ℤ) ∣ r)) :
    ∑ k : Fin M, rootOfUnity M (r * (k.1 : ℤ)) = 0 := by
  let ζ := rootOfUnity M r
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    unfold ζ rootOfUnity at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hc : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
    have h2 := congrArg (· * (M : ℂ)) hn
    rw [div_mul_cancel₀ _ hM'] at h2
    have h3 : (r : ℂ) = ((M : ℤ) * n : ℤ) := by
      apply mul_left_cancel₀ hc; push_cast; linear_combination h2
    have hint : r = (M : ℤ) * n := Int.cast_injective h3
    exact hr ⟨n, hint⟩
  have hgeom : (∑ k : Fin M, rootOfUnity M (r * (k.1 : ℤ))) * (ζ - 1) = 0 := by
    have hrew : ∀ k : Fin M, rootOfUnity M (r * (k.1 : ℤ)) = ζ ^ k.1 := fun k => (rootOfUnity_pow M r k.1).symm
    simp_rw [hrew, Fin.sum_univ_eq_sum_range (fun n => ζ ^ n) M, geom_sum_mul]
    have hζM : ζ ^ M = 1 := by
      dsimp only [ζ]; rw [rootOfUnity_pow]
      have hdiv : r * (M : ℤ) = (M : ℤ) * r := mul_comm _ _
      rw [hdiv, ← rootOfUnity_zpow]
      have hM1 : rootOfUnity M M = 1 := by
        unfold rootOfUnity
        have hM' : ((M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        have hsimp : 2 * ↑Real.pi * Complex.I * ↑(M : ℤ) / ↑M = 2 * ↑Real.pi * Complex.I := by
          push_cast; field_simp [hM']
        rw [hsimp, Complex.exp_two_pi_mul_I]
      rw [hM1, _root_.one_zpow]
    rw [hζM, sub_self]
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne1)

/-- Cyclotomic product identity: `∏_{k < M} (1 - a * ζ^k) = 1 - a^M` for `M ≥ 1` and `a : ℂ`. -/
lemma prod_one_sub_mul_rootOfUnity {M : ℕ} (hM : 0 < M) (a : ℂ) :
    ∏ k : Fin M, (1 - a * rootOfUnity M (k.1 : ℤ)) = 1 - a ^ M := by
  by_cases ha : a = 0
  · subst ha; simp [zero_pow hM.ne']
  -- Show `X^M - 1 = ∏_{k : Fin M} (X - ζ^k)` in `Polynomial ℂ`, then evaluate at `a⁻¹`!
  let p : Polynomial ℂ := Polynomial.X ^ M - 1
  let q : Polynomial ℂ := ∏ k : Fin M, (Polynomial.X - Polynomial.C (rootOfUnity M (k.1 : ℤ)))
  have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C 1 hM.ne'
  have hq_monic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _
  have hp_deg : p.natDegree = M := by
    rw [show p = Polynomial.X ^ M - Polynomial.C (1 : ℂ) by simp [p]]
    exact Polynomial.natDegree_X_pow_sub_C (1 : ℂ)
  have hq_deg : q.natDegree = M := by
    dsimp only [q]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => Polynomial.monic_X_sub_C _]
    simp [Polynomial.natDegree_X_sub_C]
  have hdvd : q ∣ p := by
    refine Finset.prod_dvd_of_coprime ?_ fun k _ => ?_
    · intro i _ j _ hij
      exact Polynomial.pairwise_coprime_X_sub_C (rootOfUnity_fin_inj hM) hij
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [rootOfUnity_pow, mul_comm]
      have h1 : rootOfUnity M ((M : ℤ) * (k.1 : ℤ)) = 1 := by
        rw [← rootOfUnity_zpow]
        have hM1 : rootOfUnity M M = 1 := by
          unfold rootOfUnity
          have hM' : ((M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
          have hsimp : 2 * ↑Real.pi * Complex.I * ↑(M : ℤ) / ↑M = 2 * ↑Real.pi * Complex.I := by
            push_cast; field_simp [hM']
          rw [hsimp, Complex.exp_two_pi_mul_I]
        rw [hM1, _root_.one_zpow]
      rw [h1, sub_self]
  have hpq : p = q := by
    obtain ⟨r, hr⟩ := hdvd
    have hr_ne : r ≠ 0 := fun h0 => by rw [h0, mul_zero] at hr; exact hp_monic.ne_zero hr
    have hdeg_r : r.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hr
      rw [Polynomial.natDegree_mul hq_monic.ne_zero hr_ne, hp_deg, hq_deg] at h1; omega
    have hr_eq : r = Polynomial.C r.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg_r]
      exact Polynomial.eq_C_of_natDegree_eq_zero hdeg_r
    have hlc : r.leadingCoeff = 1 := by
      have h1 := congrArg Polynomial.leadingCoeff hr
      rw [Polynomial.leadingCoeff_mul, hp_monic.leadingCoeff, hq_monic.leadingCoeff, one_mul] at h1
      exact h1.symm
    rw [hr, hr_eq, hlc, map_one, mul_one]
  have heval := congrArg (Polynomial.eval a⁻¹) hpq
  simp only [p, q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C] at heval
  calc ∏ k : Fin M, (1 - a * rootOfUnity M (k.1 : ℤ))
      = ∏ k : Fin M, (a * (a⁻¹ - rootOfUnity M (k.1 : ℤ))) :=
          Finset.prod_congr rfl fun k _ => by rw [mul_sub, mul_inv_cancel₀ ha]
    _ = a ^ M * ∏ k : Fin M, (a⁻¹ - rootOfUnity M (k.1 : ℤ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = a ^ M * (a⁻¹ ^ M - 1) := by rw [← heval]
    _ = 1 - a ^ M := by rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ ha, one_pow]

/-- Pigeonhole good-radius lemma: given at most `L` bad real numbers and `0 < δ < 1`, there exists
`r ∈ [1 - δ, 1]` at distance at least `δ / (2 * (L + 1))` from every bad number! -/
lemma exists_good_radius (S : Finset ℝ) (L : ℕ) (hcard : S.card ≤ L)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ r ∈ Set.Icc (1 - δ) 1, ∀ a ∈ S, δ / (2 * ((L + 1 : ℕ) : ℝ)) ≤ |r - a| := by
  let ρ : ℝ := δ / (2 * ((L + 1 : ℕ) : ℝ))
  have hL1 : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ_pos : 0 < ρ := by positivity
  let grid : Fin (L + 1) → ℝ := fun j => 1 - δ + (j.1 : ℝ) * (δ / ((L + 1 : ℕ) : ℝ))
  -- Each bad point `a ∈ S` can lie within `< ρ` of AT MOST ONE grid point `grid j`!
  let badIdx : Finset (Fin (L + 1)) := Finset.univ.filter fun j => ∃ a ∈ S, |grid j - a| < ρ
  have hbad_card : badIdx.card ≤ S.card := by
    -- Choose for each `j ∈ badIdx` a witness `f j ∈ S`; `f` is injective on `badIdx`!
    classical
    have hex : ∀ j : Fin (L + 1), j ∈ badIdx → ∃ a ∈ S, |grid j - a| < ρ :=
      fun j hj => (Finset.mem_filter.mp hj).2
    let f : Fin (L + 1) → ℝ := fun j => if h : j ∈ badIdx then Classical.choose (hex j h) else 0
    have hf_mem : ∀ j ∈ badIdx, f j ∈ S ∧ |grid j - f j| < ρ := fun j hj => by
      dsimp only [f]; rw [dif_pos hj]; exact Classical.choose_spec (hex j hj)
    have hf_inj : Set.InjOn f (badIdx : Set (Fin (L + 1))) := by
      intro j₁ hj₁ j₂ hj₂ hfeq
      have h1 := (hf_mem j₁ hj₁).2
      have h2 := (hf_mem j₂ hj₂).2
      rw [hfeq] at h1
      have hdist : |grid j₁ - grid j₂| < 2 * ρ := by
        have htri := abs_sub_le (grid j₁) (f j₂) (grid j₂)
        rw [abs_sub_comm (f j₂) (grid j₂)] at htri
        linarith
      have h2ρ : 2 * ρ = δ / ((L + 1 : ℕ) : ℝ) := by dsimp only [ρ]; field_simp [hL1.ne']
      rw [h2ρ] at hdist
      have hgrid_diff : |grid j₁ - grid j₂| = |(j₁.1 : ℝ) - (j₂.1 : ℝ)| * (δ / ((L + 1 : ℕ) : ℝ)) := by
        dsimp only [grid]
        have : 1 - δ + ↑j₁.1 * (δ / ↑(L + 1)) - (1 - δ + ↑j₂.1 * (δ / ↑(L + 1))) =
            ((j₁.1 : ℝ) - (j₂.1 : ℝ)) * (δ / ((L + 1 : ℕ) : ℝ)) := by ring
        rw [this, abs_mul, abs_of_pos (div_pos hδ0 hL1)]
      rw [hgrid_diff] at hdist
      have hlt1 : |(j₁.1 : ℝ) - (j₂.1 : ℝ)| < 1 := by
        have hpos := div_pos hδ0 hL1
        nlinarith
      by_contra hne
      have hge1 : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
        · have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast h
          rw [abs_of_neg (by linarith)]; linarith
        · have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]; linarith
      linarith
    calc badIdx.card = (badIdx.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ S.card := Finset.card_le_card fun a ha => by
          rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
          exact (hf_mem j hj).1
  have hlt : badIdx.card < (Finset.univ : Finset (Fin (L + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨grid j₀, ⟨?_, ?_⟩, fun a ha => ?_⟩
  · dsimp only [grid]; have : 0 ≤ (j₀.1 : ℝ) * (δ / ((L + 1 : ℕ) : ℝ)) := by positivity
    linarith
  · dsimp only [grid]
    have hj_le : (j₀.1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast j₀.2.le
    have hmul : (j₀.1 : ℝ) * (δ / ((L + 1 : ℕ) : ℝ)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ hL1]; nlinarith
    linarith
  · by_contra hlt_ρ; push Not at hlt_ρ
    exact hj₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ⟨a, ha, hlt_ρ⟩⟩)

/-- **Regularized finite-grid vertex Jensen lemma**:
for any polynomial `f : MvPolynomial (Fin m) ℂ`, exposed vertex `α` of `f`, and `ε > 0`,
there exist `L : ℕ` and `M₀ : ℕ` (`1 ≤ M₀`) such that for all `M ≥ M₀`,
`log ‖f.coeff α‖ - L * log 2 / M ≤ (1 / M^m) ∑_{g : Fin m → Fin M} log (‖f(ζ^{g})‖ + ε)`. -/
theorem finite_grid_vertex_jensen {m : ℕ} (f : MvPolynomial (Fin m) ℂ) {α : Fin m →₀ ℕ}
    (hvert : IsExposedVertex f α) {ε : ℝ} (hε : 0 < ε) :
    ∃ L M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      Real.log ‖f.coeff α‖ - (L : ℝ) * Real.log 2 / (M : ℝ) ≤
        (1 / ((M : ℝ) ^ m)) *
          ∑ g : Fin m → Fin M,
            Real.log (‖MvPolynomial.eval (fun i => rootOfUnity M (g i).1) f‖ + ε) := by
  classical
  rcases hvert with ⟨hcα_ne, u, hu⟩
  let uα : ℤ := ∑ i : Fin m, u i * (α i : ℤ)
  let gap : (Fin m →₀ ℕ) → ℕ := fun γ => (uα - ∑ i : Fin m, u i * (γ i : ℤ)).toNat
  have hgap_nonneg : ∀ γ ∈ f.support, 0 ≤ uα - ∑ i : Fin m, u i * (γ i : ℤ) := fun γ hγ => by
    by_cases h : γ = α
    · subst h; simp [uα]
    · linarith [hu γ hγ h]
  have hgap_cast : ∀ γ ∈ f.support, ((gap γ : ℕ) : ℤ) = uα - ∑ i : Fin m, u i * (γ i : ℤ) :=
    fun γ hγ => Int.toNat_of_nonneg (hgap_nonneg γ hγ)
  have hgap_α : gap α = 0 := by simp [gap, uα]
  have hgap_pos : ∀ γ ∈ f.support, γ ≠ α → 0 < gap γ := fun γ hγ hne => by
    have hlt := hu γ hγ hne
    have hcast := hgap_cast γ hγ
    omega
  let L : ℕ := f.support.sup gap
  let C_f : ℝ := ∑ γ ∈ f.support, ‖f.coeff γ‖
  have hCf_nn : 0 ≤ C_f := Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- Choose `δ ∈ (0, 1/2]` so that `L * C_f * δ ≤ ε`!
  let δ : ℝ := min (1 / 2) (ε / ((L : ℝ) * C_f + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_bound : (L : ℝ) * C_f * δ ≤ ε := by
    have h1 : δ ≤ ε / ((L : ℝ) * C_f + 1) := min_le_right _ _
    have hden : 0 < (L : ℝ) * C_f + 1 := by positivity
    have h2 : δ * ((L : ℝ) * C_f + 1) ≤ ε := (le_div_iff₀ hden).mp h1
    nlinarith
  -- Separation constant `η = δ / (4 * (L + 1)) ∈ (0, 1/2]` so for any root `a`, `|1 - r / ‖a‖| ≥ η`!
  let ρ : ℝ := δ / (2 * ((L + 1 : ℕ) : ℝ))
  have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ_pos : 0 < ρ := by positivity
  let η : ℝ := min (1 / 2) (ρ / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  -- Find `M₀ ≥ 1` so BOTH `(1 - η)^M₀ ≤ 1/2` AND `2 ≤ (1 + η)^M₀`!
  obtain ⟨M₁, hM₁⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (show 1 - η < 1 by linarith)
  obtain ⟨M₂, hM₂⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    (show (1 + η)⁻¹ < 1 by rw [inv_lt_one_iff₀]; right; linarith)
  let M₀ : ℕ := max 1 (max M₁ M₂)
  refine ⟨L, M₀, le_max_left _ _, fun M hM => ?_⟩
  have hM_pos : 0 < M := lt_of_lt_of_le (by omega) (le_trans (le_max_left _ _) hM)
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hpow_le_half : (1 - η) ^ M ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by linarith) (by linarith)
      (le_trans (le_trans (le_max_left M₁ M₂) (le_max_right 1 _)) hM)).trans hM₁.le
  have hpow_ge_two : (2 : ℝ) ≤ (1 + η) ^ M := by
    have hinv : ((1 + η)⁻¹) ^ M < 1 / 2 :=
      (pow_le_pow_of_le_one (by positivity)
        (show (1 + η)⁻¹ ≤ 1 by rw [inv_le_one_iff₀]; right; linarith)
        (le_trans (le_trans (le_max_right M₁ M₂) (le_max_right 1 _)) hM)).trans_lt hM₂
    rw [inv_pow] at hinv
    have hpos : 0 < (1 + η) ^ M := pow_pos (by linarith) M
    have h1 := (inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)).mp hinv
    linarith
  have hpow_sep : ∀ x : ℝ, 0 ≤ x → η ≤ |1 - x| → (1 / 2 : ℝ) ≤ |1 - x ^ M| := by
    intro x hx hsep
    by_cases hx1 : x ≤ 1
    · have hle : x ≤ 1 - η := by rw [abs_of_nonneg (by linarith)] at hsep; linarith
      have hxM : x ^ M ≤ 1 / 2 := (pow_le_pow_left₀ hx hle M).trans hpow_le_half
      rw [abs_of_nonneg (by linarith)]; linarith
    · push Not at hx1
      have hge : 1 + η ≤ x := by rw [abs_of_neg (by linarith)] at hsep; linarith
      have hxM : 2 ≤ x ^ M := hpow_ge_two.trans (pow_le_pow_left₀ (by linarith) hge M)
      rw [abs_of_neg (by linarith)]; linarith
  -- For EVERY fixed unit-torus point `z : Fin m → ℂ` (`‖z i‖ = 1`), prove the 1D `M`-grid lower bound!
  have h1D : ∀ z : Fin m → ℂ, (∀ i : Fin m, ‖z i‖ = 1) →
      Real.log ‖f.coeff α‖ - (L : ℝ) * Real.log 2 / (M : ℝ) ≤
        (1 / (M : ℝ)) * ∑ k : Fin M,
          Real.log (‖MvPolynomial.eval (fun i => rootOfUnity M (-u i * (k.1 : ℤ)) * z i) f‖ + ε) := by
    intro z hz
    -- Build the univariate polynomial `p(t) = ∑_{γ ∈ f.support} (f.coeff γ * ∏_i z_i^{γ_i}) * t^{gap γ}`!
    let p : Polynomial ℂ :=
      ∑ γ ∈ f.support, Polynomial.C (f.coeff γ * ∏ i : Fin m, z i ^ γ i) * Polynomial.X ^ gap γ
    have hp_eval : ∀ t : ℂ, p.eval t =
        ∑ γ ∈ f.support, (f.coeff γ * ∏ i : Fin m, z i ^ γ i) * t ^ gap γ := fun t => by
      change Polynomial.evalRingHom t p = _
      dsimp only [p]
      rw [map_sum]
      refine Finset.sum_congr rfl fun γ _ => by
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
    have hp0_norm : ‖p.eval 0‖ = ‖f.coeff α‖ := by
      rw [hp_eval, Finset.sum_eq_single α]
      · rw [hgap_α, pow_zero, mul_one, norm_mul, norm_prod]
        simp [hz]
      · intro γ hγ hne; rw [zero_pow (hgap_pos γ hγ hne).ne', mul_zero]
      · intro h; exact absurd (MvPolynomial.mem_support_iff.mpr hcα_ne) h
    have hp_ne0 : p ≠ 0 := by
      intro h0; rw [h0, Polynomial.eval_zero, norm_zero] at hp0_norm
      exact hcα_ne (norm_eq_zero.mp hp0_norm.symm)
    have hp_deg : p.natDegree ≤ L := by
      refine (Polynomial.natDegree_sum_le f.support _).trans (Finset.sup_le fun γ hγ => ?_)
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      exact Finset.le_sup hγ
    -- On `t = rootOfUnity M k`, `‖p.eval t‖ = ‖f(ζ^{-u_i k} z_i)‖`!
    have hp_torus_norm : ∀ k : Fin M,
        ‖p.eval (rootOfUnity M (k.1 : ℤ))‖ =
          ‖MvPolynomial.eval (fun i => rootOfUnity M (-u i * (k.1 : ℤ)) * z i) f‖ := by
      intro k
      rw [hp_eval, MvPolynomial.eval_eq']
      have hfactor : ∑ γ ∈ f.support, (f.coeff γ * ∏ i : Fin m, z i ^ γ i) * rootOfUnity M (k.1 : ℤ) ^ gap γ =
          rootOfUnity M (uα * (k.1 : ℤ)) *
            ∑ γ ∈ f.support, f.coeff γ * ∏ i : Fin m, (rootOfUnity M (-u i * (k.1 : ℤ)) * z i) ^ γ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun γ hγ => ?_
        simp_rw [mul_pow]
        rw [Finset.prod_mul_distrib]
        have hprod_ζ : ∏ i : Fin m, rootOfUnity M (-u i * (k.1 : ℤ)) ^ γ i =
            rootOfUnity M (-(∑ i : Fin m, u i * (γ i : ℤ)) * (k.1 : ℤ)) := by
          have hterm : ∀ i : Fin m, rootOfUnity M (-u i * (k.1 : ℤ)) ^ γ i =
              rootOfUnity M (-(u i * (γ i : ℤ)) * (k.1 : ℤ)) := fun i => by
            rw [rootOfUnity_pow]; congr 1; ring
          simp_rw [hterm]
          have hprod_add : ∀ s : Finset (Fin m), ∏ i ∈ s, rootOfUnity M (-(u i * (γ i : ℤ)) * (k.1 : ℤ)) =
              rootOfUnity M (∑ i ∈ s, (-(u i * (γ i : ℤ)) * (k.1 : ℤ))) := by
            intro s
            induction s using Finset.cons_induction with
            | empty =>
              simp [rootOfUnity]
            | cons a s ha ih =>
              rw [Finset.prod_cons, Finset.sum_cons, ih, rootOfUnity_add]
          rw [hprod_add Finset.univ]
          congr 1; rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]
        rw [hprod_ζ, rootOfUnity_pow]
        have hexp : rootOfUnity M ((k.1 : ℤ) * (gap γ : ℤ)) =
            rootOfUnity M (uα * (k.1 : ℤ)) * rootOfUnity M (-(∑ i : Fin m, u i * (γ i : ℤ)) * (k.1 : ℤ)) := by
          rw [← rootOfUnity_add, hgap_cast γ hγ]; congr 1; ring
        rw [hexp]; ring
      rw [hfactor, norm_mul, norm_rootOfUnity, one_mul]
    -- Radial continuity: for `r ∈ [1 - δ, 1]` and `‖ζ‖ = 1`, `‖p.eval (r * ζ)‖ ≤ ‖p.eval ζ‖ + ε`!
    have hp_radial : ∀ r ∈ Set.Icc (1 - δ) 1, ∀ ζ : ℂ, ‖ζ‖ = 1 →
        ‖p.eval ((r : ℂ) * ζ)‖ ≤ ‖p.eval ζ‖ + ε := by
      intro r ⟨hr0, hr1⟩ ζ hζ
      have hdiff : ‖p.eval ((r : ℂ) * ζ) - p.eval ζ‖ ≤ (L : ℝ) * C_f * δ := by
        rw [hp_eval, hp_eval, ← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ γ ∈ f.support,
            ‖(f.coeff γ * ∏ i : Fin m, z i ^ γ i) * ((r : ℂ) * ζ) ^ gap γ -
              (f.coeff γ * ∏ i : Fin m, z i ^ γ i) * ζ ^ gap γ‖ ≤ (L : ℝ) * ‖f.coeff γ‖ * δ := by
          intro γ hγ
          have hsub : (f.coeff γ * ∏ i : Fin m, z i ^ γ i) * ((r : ℂ) * ζ) ^ gap γ -
              (f.coeff γ * ∏ i : Fin m, z i ^ γ i) * ζ ^ gap γ =
              f.coeff γ * (∏ i : Fin m, z i ^ γ i) * ζ ^ gap γ * (((r : ℂ) ^ gap γ) - 1) := by
            rw [mul_pow]; ring
          rw [hsub, norm_mul, norm_mul, norm_mul, norm_prod, norm_pow, hζ, one_pow, mul_one]
          have hzp : ∏ i : Fin m, ‖z i ^ γ i‖ = 1 := by
            refine Finset.prod_eq_one fun i _ => by rw [norm_pow, hz i, one_pow]
          rw [hzp, mul_one]
          have hr_pow : ‖((r : ℂ) ^ gap γ) - 1‖ ≤ (gap γ : ℝ) * (1 - r) := by
            have hcast : ((r : ℂ) ^ gap γ) - 1 = (((r ^ gap γ - 1 : ℝ)) : ℂ) := by push_cast; rfl
            rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by
              have : r ^ gap γ ≤ 1 := pow_le_one₀ (by linarith) hr1; linarith)]
            -- Induction: `1 - r^n ≤ n * (1 - r)` for `0 ≤ r ≤ 1`!
            have hind : ∀ n : ℕ, 1 - r ^ n ≤ (n : ℝ) * (1 - r) := by
              intro n; induction n with
              | zero => simp
              | succ n ih =>
                push_cast
                have hnn : 0 ≤ r ^ n := pow_nonneg (by linarith) n
                have hle1 : r ^ n ≤ 1 := pow_le_one₀ (by linarith) hr1
                nlinarith [pow_succ r n]
            linarith [hind (gap γ)]
          have hgap_le : (gap γ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Finset.le_sup hγ)
          have h1mr : 1 - r ≤ δ := by linarith
          calc ‖f.coeff γ‖ * ‖(r : ℂ) ^ gap γ - 1‖
              ≤ ‖f.coeff γ‖ * ((gap γ : ℝ) * (1 - r)) := mul_le_mul_of_nonneg_left hr_pow (norm_nonneg _)
            _ ≤ ‖f.coeff γ‖ * ((L : ℝ) * δ) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hgap_le h1mr (by linarith) (Nat.cast_nonneg L)) (norm_nonneg _)
            _ = (L : ℝ) * ‖f.coeff γ‖ * δ := by ring
        calc ∑ γ ∈ f.support, ‖(f.coeff γ * ∏ i : Fin m, z i ^ γ i) * ((r : ℂ) * ζ) ^ gap γ -
                (f.coeff γ * ∏ i : Fin m, z i ^ γ i) * ζ ^ gap γ‖
            ≤ ∑ γ ∈ f.support, (L : ℝ) * ‖f.coeff γ‖ * δ := Finset.sum_le_sum hterm
          _ = (L : ℝ) * C_f * δ := by
                dsimp only [C_f]; rw [← Finset.sum_mul, ← Finset.mul_sum]
      have htri := norm_le_norm_add_norm_sub' (p.eval ((r : ℂ) * ζ)) (p.eval ζ)
      linarith [hdiff.trans hδ_bound]
    -- Factor `p` over `ℂ` using `IsAlgClosed ℂ`: `p.roots` has card `p.natDegree ≤ L`!
    have hcard_roots : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree (p := p)
    have hroots_ne0 : ∀ a ∈ p.roots, a ≠ 0 := by
      intro a ha h0
      subst h0
      have hroot : p.eval 0 = 0 := Polynomial.IsRoot.def.mp ((Polynomial.mem_roots hp_ne0).mp ha)
      rw [hroot, norm_zero] at hp0_norm
      exact hcα_ne (norm_eq_zero.mp hp0_norm.symm)
    -- Pick a good radius `r_z ∈ [1 - δ, 1]` separated from `{‖a‖ : a ∈ p.roots}`!
    let S_roots : Finset ℝ := (p.roots.map norm).toFinset
    have hS_card : S_roots.card ≤ L := by
      calc S_roots.card ≤ (p.roots.map norm).card := Multiset.toFinset_card_le _
        _ = p.roots.card := Multiset.card_map _ _
        _ = p.natDegree := hcard_roots
        _ ≤ L := hp_deg
    obtain ⟨rz, hrz_mem, hrz_sep⟩ := exists_good_radius S_roots L hS_card hδ_pos
    have hrz_pos : 0 < rz := by linarith [hrz_mem.1]
    -- Show `p.eval t = p.eval 0 * (p.roots.map (fun a => 1 - a⁻¹ * t)).prod`!
    have hp_factor : ∀ t : ℂ, p.eval t = p.eval 0 * (p.roots.map (fun a => 1 - a⁻¹ * t)).prod := by
      have hpoly := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard_roots
      have h0 := congrArg (Polynomial.eval 0) hpoly
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, zero_sub] at h0
      intro t
      have ht := congrArg (Polynomial.eval t) hpoly
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X] at ht
      have hprod_eq : (p.roots.map fun a => t - a).prod =
          (p.roots.map fun a => -a).prod * (p.roots.map fun a => 1 - a⁻¹ * t).prod := by
        rw [← Multiset.prod_map_mul]
        congr 1
        refine Multiset.map_congr rfl fun a ha => ?_
        have ha0 := hroots_ne0 a ha
        field_simp [ha0]; ring
      rw [← ht, hprod_eq, ← mul_assoc, h0]
    -- Compute `∏_{k < M} ‖p.eval (rz * ζ^k)‖ ≥ ‖f.coeff α‖^M * (1/2)^L`!
    have hprod_lb : ‖f.coeff α‖ ^ M * ((1 / 2 : ℝ) ^ p.roots.card) ≤
        ∏ k : Fin M, ‖p.eval ((rz : ℂ) * rootOfUnity M (k.1 : ℤ))‖ := by
      have hprod_eq : ∏ k : Fin M, p.eval ((rz : ℂ) * rootOfUnity M (k.1 : ℤ)) =
          p.eval 0 ^ M * (p.roots.map fun a => 1 - (a⁻¹ * (rz : ℂ)) ^ M).prod := by
        calc ∏ k : Fin M, p.eval ((rz : ℂ) * rootOfUnity M (k.1 : ℤ))
            = ∏ k : Fin M, (p.eval 0 * (p.roots.map fun a => 1 - a⁻¹ * ((rz : ℂ) * rootOfUnity M (k.1 : ℤ))).prod) :=
                Finset.prod_congr rfl fun k _ => hp_factor _
          _ = p.eval 0 ^ M * ∏ k : Fin M, (p.roots.map fun a => 1 - a⁻¹ * ((rz : ℂ) * rootOfUnity M (k.1 : ℤ))).prod := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = p.eval 0 ^ M * (p.roots.map fun a => 1 - (a⁻¹ * (rz : ℂ)) ^ M).prod := by
                congr 1
                have hswap : ∀ s : Multiset ℂ,
                    ∏ k : Fin M, (s.map fun a => 1 - a⁻¹ * ((rz : ℂ) * rootOfUnity M (k.1 : ℤ))).prod =
                    (s.map fun a => 1 - (a⁻¹ * (rz : ℂ)) ^ M).prod := by
                  intro s
                  induction s using Multiset.induction_on with
                  | empty => simp
                  | cons a s ih =>
                    simp only [Multiset.map_cons, Multiset.prod_cons, Finset.prod_mul_distrib, ih]
                    congr 1
                    have hrew : ∀ k : Fin M, 1 - a⁻¹ * ((rz : ℂ) * rootOfUnity M (k.1 : ℤ)) =
                        1 - (a⁻¹ * (rz : ℂ)) * rootOfUnity M (k.1 : ℤ) := fun k => by ring
                    simp_rw [hrew]
                    exact prod_one_sub_mul_rootOfUnity hM_pos (a⁻¹ * (rz : ℂ))
                exact hswap p.roots
      have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih => rw [Multiset.prod_cons, norm_mul, ih, Multiset.map_cons, Multiset.prod_cons]
      rw [← norm_prod, hprod_eq, norm_mul, norm_pow, hp0_norm, hnorm_mprod]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) M)
      -- Each factor `‖1 - (a⁻¹ * rz)^M‖ ≥ 1/2`!
      have hfac : ∀ a ∈ p.roots, (1 / 2 : ℝ) ≤ ‖1 - (a⁻¹ * (rz : ℂ)) ^ M‖ := by
        intro a ha
        have ha0 := hroots_ne0 a ha
        have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
        have hx_eq : ‖(a⁻¹ * (rz : ℂ)) ^ M‖ = (rz / ‖a‖) ^ M := by
          rw [norm_pow, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hrz_pos.le,
            inv_mul_eq_div]
        have htri : |1 - (rz / ‖a‖) ^ M| ≤ ‖1 - (a⁻¹ * (rz : ℂ)) ^ M‖ := by
          rw [← hx_eq]
          have h1 := abs_norm_sub_norm_le (1 : ℂ) ((a⁻¹ * (rz : ℂ)) ^ M)
          simpa using h1
        refine (hpow_sep (rz / ‖a‖) (div_nonneg hrz_pos.le ha_pos.le) ?_).trans htri
        by_cases ha2 : ‖a‖ ≤ 2
        · have hsep := hrz_sep ‖a‖ (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem norm ha))
          have hdiv_ge : ρ / 2 ≤ |1 - rz / ‖a‖| := by
            have hrew : 1 - rz / ‖a‖ = (‖a‖ - rz) / ‖a‖ := by field_simp [ha_pos.ne']
            rw [hrew, abs_div, abs_of_pos ha_pos, abs_sub_comm]
            calc ρ / 2 = ρ / 2 := rfl
              _ ≤ ρ / ‖a‖ := div_le_div_of_nonneg_left hρ_pos.le ha_pos ha2
              _ ≤ |rz - ‖a‖| / ‖a‖ := div_le_div_of_nonneg_right hsep ha_pos.le
          exact (min_le_right _ _).trans hdiv_ge
        · push Not at ha2
          have hle_half : rz / ‖a‖ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ ha_pos two_pos]; linarith [hrz_mem.2]
          have hge_half : 1 / 2 ≤ |1 - rz / ‖a‖| := by
            rw [abs_of_nonneg (by linarith)]; linarith
          exact (min_le_left _ _).trans hge_half
      have hcard_map : (p.roots.map (fun a => ‖1 - (a⁻¹ * (rz : ℂ)) ^ M‖)).card = p.roots.card :=
        Multiset.card_map _ _
      have hprod_ge : ∀ s : Multiset ℂ, (∀ a ∈ s, (1 / 2 : ℝ) ≤ ‖1 - (a⁻¹ * (rz : ℂ)) ^ M‖) →
          (1 / 2 : ℝ) ^ s.card ≤ (s.map fun a => ‖1 - (a⁻¹ * (rz : ℂ)) ^ M‖).prod := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
          exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
            (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)) (by positivity) (norm_nonneg _)
      simpa only [Multiset.map_map, Function.comp_def] using hprod_ge p.roots hfac
    -- Take `log` of `hprod_lb` and apply `hp_radial` and `hp_torus_norm`!
    have hprod_le_eps : ∏ k : Fin M, ‖p.eval ((rz : ℂ) * rootOfUnity M (k.1 : ℤ))‖ ≤
        ∏ k : Fin M, (‖MvPolynomial.eval (fun i => rootOfUnity M (-u i * (k.1 : ℤ)) * z i) f‖ + ε) := by
      refine Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) fun k _ => ?_
      rw [← hp_torus_norm k]
      exact hp_radial rz hrz_mem _ (norm_rootOfUnity M (k.1 : ℤ))
    have hcα_pos : 0 < ‖f.coeff α‖ := norm_pos_iff.mpr hcα_ne
    have hLHS_pos : 0 < ‖f.coeff α‖ ^ M * (1 / 2 : ℝ) ^ p.roots.card := by positivity
    have hlog := Real.log_le_log hLHS_pos (hprod_lb.trans hprod_le_eps)
    rw [Real.log_mul (pow_pos hcα_pos M).ne' (by positivity), Real.log_pow, Real.log_pow,
      Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub,
      Real.log_prod fun k _ => (add_pos_of_nonneg_of_pos (norm_nonneg _) hε).ne'] at hlog
    have hcard_le : (p.roots.card : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (hcard_roots ▸ hp_deg)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hdiv := div_le_div_of_nonneg_right (show (M : ℝ) * Real.log ‖f.coeff α‖ - (L : ℝ) * Real.log 2 ≤
        ∑ k : Fin M, Real.log (‖MvPolynomial.eval (fun i => rootOfUnity M (-u i * (k.1 : ℤ)) * z i) f‖ + ε) by
      nlinarith) hM_real.le
    rw [sub_div, mul_div_cancel_left₀ _ hM_real.ne'] at hdiv
    refine hdiv.trans_eq ?_
    ring
  -- Average `h1D` over all `g : Fin m → Fin M` and use shift-bijectivity on `Fin m → Fin M`!
  have havg := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m → Fin M))) fun g _ =>
    h1D (fun i => rootOfUnity M (g i).1) (fun i => norm_rootOfUnity M (g i).1)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm] at havg
  -- For each `k : Fin M`, shifting `g i ↦ ((g i).1 - u i * k.1) mod M` is a bijection on `Fin m → Fin M`!
  have hshift : ∀ k : Fin M,
      ∑ g : Fin m → Fin M,
        Real.log (‖MvPolynomial.eval (fun i => rootOfUnity M (-u i * (k.1 : ℤ)) * rootOfUnity M (g i).1) f‖ + ε) =
      ∑ g : Fin m → Fin M,
        Real.log (‖MvPolynomial.eval (fun i => rootOfUnity M (g i).1) f‖ + ε) := by
    intro k
    let σ : (Fin m → Fin M) ≃ (Fin m → Fin M) :=
      Equiv.piCongrRight fun i =>
        { toFun := fun a => ⟨Int.toNat (((a.1 : ℤ) + u i * (k.1 : ℤ)) % (M : ℤ)), by
            have hlt := Int.emod_lt_of_pos ((a.1 : ℤ) + u i * (k.1 : ℤ)) (Int.natCast_pos.mpr hM_pos)
            have hnn := Int.emod_nonneg ((a.1 : ℤ) + u i * (k.1 : ℤ)) (Int.natCast_ne_zero.mpr hM_pos.ne')
            omega⟩
          invFun := fun a => ⟨Int.toNat (((a.1 : ℤ) - u i * (k.1 : ℤ)) % (M : ℤ)), by
            have hlt := Int.emod_lt_of_pos ((a.1 : ℤ) - u i * (k.1 : ℤ)) (Int.natCast_pos.mpr hM_pos)
            have hnn := Int.emod_nonneg ((a.1 : ℤ) - u i * (k.1 : ℤ)) (Int.natCast_ne_zero.mpr hM_pos.ne')
            omega⟩
          left_inv := fun a => by
            ext; dsimp only
            have hnn1 := Int.emod_nonneg ((a.1 : ℤ) + u i * (k.1 : ℤ)) (Int.natCast_ne_zero.mpr hM_pos.ne')
            rw [Int.toNat_of_nonneg hnn1, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_right,
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr a.2), Int.toNat_natCast]
          right_inv := fun a => by
            ext; dsimp only
            have hnn1 := Int.emod_nonneg ((a.1 : ℤ) - u i * (k.1 : ℤ)) (Int.natCast_ne_zero.mpr hM_pos.ne')
            rw [Int.toNat_of_nonneg hnn1, Int.emod_add_emod, sub_add_cancel,
              Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr a.2), Int.toNat_natCast] }
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine congrArg (fun x => Real.log (‖MvPolynomial.eval x f‖ + ε)) (funext fun i => ?_)
    have hσi : ((σ g i).1 : ℤ) = (((g i).1 : ℤ) + u i * (k.1 : ℤ)) % (M : ℤ) := by
      have hnn := Int.emod_nonneg (((g i).1 : ℤ) + u i * (k.1 : ℤ)) (Int.natCast_ne_zero.mpr hM_pos.ne')
      exact Int.toNat_of_nonneg hnn
    rw [hσi, rootOfUnity_mod hM_pos, ← rootOfUnity_add]
    congr 1; ring
  simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at havg
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hM_real.ne', one_mul] at havg
  have hMm_pos : (0 : ℝ) < (M : ℝ) ^ m := pow_pos hM_real m
  have hdiv := div_le_div_of_nonneg_right havg hMm_pos.le
  rw [Nat.cast_pow, mul_div_cancel_left₀ _ hMm_pos.ne'] at hdiv
  refine hdiv.trans_eq ?_
  ring

end FiniteGridVertexJensen

/-! ## Section 2: Unitary Triangularization of Binary Pencils & Theorem D -/

section UnitaryTriangAndTheoremD

/-- Helper: for any square complex matrix `U`, `Uᴴ * U = 1 → U * Uᴴ = 1`. -/
lemma unitary_right_of_left {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} (h : Uᴴ * U = 1) :
    U * Uᴴ = 1 := by
  have hu : IsUnit U.det := isUnit_iff_exists_inv.mpr
    ⟨Uᴴ.det, by rw [mul_comm, ← Matrix.det_mul, h, Matrix.det_one]⟩
  calc U * Uᴴ = U * Uᴴ * (U * U⁻¹) := by rw [Matrix.mul_nonsing_inv U hu, Matrix.mul_one]
    _ = U * (Uᴴ * U) * U⁻¹ := by simp only [Matrix.mul_assoc]
    _ = U * U⁻¹ := by rw [h, Matrix.mul_one]
    _ = 1 := Matrix.mul_nonsing_inv U hu

/-- Helper: any unit vector `u₀ : Fin (d + 1) → ℂ` (`dotProduct (star u₀) u₀ = 1`) is the
first column of a unitary matrix `U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ`. -/
lemma exists_unitary_with_first_col {d : ℕ} (u₀ : Fin (d + 1) → ℂ)
    (hu₀ : dotProduct (star u₀) u₀ = 1) :
    ∃ U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i : Fin (d + 1), U i 0 = u₀ i) := by
  let φ : (Fin (d + 1) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun w => dotProduct (star u₀) w
      map_add' := fun x y => dotProduct_add _ _ _
      map_smul' := fun c x => by simp [dotProduct_smul] }
  let W : Submodule ℂ (Fin (d + 1) → ℂ) := LinearMap.ker φ
  have hφ_surj : Function.Surjective φ := fun c => ⟨c • u₀, by
    change dotProduct (star u₀) (c • u₀) = c
    rw [dotProduct_smul, hu₀, smul_eq_mul, mul_one]⟩
  have hW_dim : Module.finrank ℂ W = d := by
    have hr := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin] at hr
    change 1 + Module.finrank ℂ W = d + 1 at hr
    omega
  let bW : Module.Basis (Fin d) ℂ W := (Module.finBasis ℂ W).reindex (finCongr hW_dim)
  let B_W : Matrix (Fin (d + 1)) (Fin d) ℂ := fun p j => (bW j : Fin (d + 1) → ℂ) p
  have hBW_inj : Function.Injective (Matrix.toLin' B_W) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy; rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hy
    have h0 : ∑ j : Fin d, y j • (bW j : W) = 0 := by
      apply Subtype.ext; ext p
      have hp := congrFun hy p; simpa [B_W, Matrix.mulVec, dotProduct, mul_comm] using hp
    exact funext (Fintype.linearIndependent_iff.mp bW.linearIndependent y h0)
  obtain ⟨C_W, _, hQW_orth_raw, _, _⟩ := exists_orthonormal_basis_cols hBW_inj
  obtain ⟨Q_W, hQW_def⟩ : ∃ Q_W : Matrix (Fin (d + 1)) (Fin d) ℂ, Q_W = B_W * C_W := ⟨_, rfl⟩
  have hQW_orth : Q_Wᴴ * Q_W = 1 := hQW_def ▸ hQW_orth_raw
  have hQW_mem : ∀ j : Fin d, dotProduct (star u₀) (fun p => Q_W p j) = 0 := by
    intro j
    have hcol : (fun p => Q_W p j) = ∑ k : Fin d, C_W k j • (bW k : Fin (d + 1) → ℂ) := by
      ext p; rw [hQW_def, Matrix.mul_apply]; simp [B_W, Finset.sum_apply, mul_comm]
    rw [hcol]
    change φ (∑ k : Fin d, C_W k j • (bW k : Fin (d + 1) → ℂ)) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, (bW k).2, smul_zero]
  let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := fun p q =>
    Fin.cases (u₀ p) (fun j => Q_W p j) q
  have hU_l : Uᴴ * U = 1 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c', rfl⟩
      · simp only [↓reduceIte]
        convert hu₀ using 1
        refine Finset.sum_congr rfl fun x _ => by
          rw [Matrix.conjTranspose_apply]; dsimp only [U]; simp
      · simp only [(Fin.succ_ne_zero c').symm, ↓reduceIte]
        convert hQW_mem c' using 1
        refine Finset.sum_congr rfl fun x _ => by
          rw [Matrix.conjTranspose_apply]; dsimp only [U]; simp
    · rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c', rfl⟩
      · simp only [Fin.succ_ne_zero, ↓reduceIte]
        have h0 := congrArg star (hQW_mem r')
        simp only [dotProduct, star_sum, star_mul', star_star, star_zero] at h0
        rw [← h0]
        refine Finset.sum_congr rfl fun x _ => by
          rw [Matrix.conjTranspose_apply]; dsimp only [U]; simp [mul_comm]
      · simp only [Fin.succ_inj]
        have hrc := congrFun (congrFun hQW_orth r') c'
        rw [Matrix.mul_apply, Matrix.one_apply] at hrc
        rw [← hrc]
        refine Finset.sum_congr rfl fun x _ => by
          rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]; dsimp only [U]; simp
  have hU_r : U * Uᴴ = 1 := unitary_right_of_left hU_l
  exact ⟨U, hU_l, hU_r, fun i => by simp [U]⟩

/-- Block-diagonal extension `diag(1, U₁)` of a `d × d` matrix to `(d + 1) × (d + 1)`. -/
def blockOne {d : ℕ} (U₁ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  fun r c =>
    Fin.cases
      (Fin.cases (1 : ℂ) (fun _ => 0) c)
      (fun r' => Fin.cases (0 : ℂ) (fun c' => U₁ r' c') c) r

lemma blockOne_conjTranspose {d : ℕ} (U₁ : Matrix (Fin d) (Fin d) ℂ) :
    (blockOne U₁)ᴴ = blockOne U₁ᴴ := by
  ext r c
  refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun c' => ?_) c <;>
    simp [blockOne, Matrix.conjTranspose_apply]

lemma blockOne_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    blockOne A * blockOne B = blockOne (A * B) := by
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun r' => ?_) r <;> refine Fin.cases ?_ (fun c' => ?_) c <;>
    simp [blockOne, Matrix.mul_apply]

lemma blockOne_one {d : ℕ} : blockOne (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext r c
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c', rfl⟩ <;>
    simp [blockOne, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- **Complex Schur triangularization**: every `M ∈ Mat_d(ℂ)` is unitarily similar to an
upper-triangular matrix (`IsUpperTri (Uᴴ * M * U)`). -/
theorem exists_unitary_schur : ∀ {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ),
    ∃ U : Matrix (Fin d) (Fin d) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ IsUpperTri (Uᴴ * M * U)
  | 0, _ => ⟨1, by simp, by simp, fun i => Fin.elim0 i⟩
  | d + 1, M => by
    -- Find an eigenvalue `λ : ℂ` as a root of `M.charpoly` using `IsAlgClosed ℂ`!
    have hdeg : M.charpoly.degree ≠ 0 := by
      rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root M.charpoly hdeg
    have hdet0 : (lam • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) - M).det = 0 := by
      have heval : Polynomial.eval lam M.charpoly = (lam • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) - M).det := by
        change Polynomial.evalRingHom lam M.charpoly = _
        rw [Matrix.charpoly, Matrix.charmatrix, RingHom.map_det]
        congr 1; ext r c
        by_cases hrc : r = c <;>
          simp [hrc, Matrix.diagonal_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
            Matrix.one_apply]
      rw [← heval]; exact Polynomial.IsRoot.def.mp hlam
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hMv : M *ᵥ v = lam • v := by
      have h1 : (lam • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)) *ᵥ v - M *ᵥ v = 0 := by
        rwa [Matrix.sub_mulVec] at hv_ker
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h1
      exact h1.symm
    -- Normalize `v` to unit vector `u₀`!
    have hv_norm_pos : 0 < ∑ i : Fin (d + 1), ‖v i‖ ^ 2 := by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := by
        by_contra h; push Not at h; exact hv_ne (funext h)
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
    let s : ℝ := Real.sqrt (∑ i : Fin (d + 1), ‖v i‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hv_norm_pos
    let u₀ : Fin (d + 1) → ℂ := ((s⁻¹ : ℝ) : ℂ) • v
    have hu₀_unit : dotProduct (star u₀) u₀ = 1 := by
      simp only [u₀, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      have hterm : ∀ i : Fin (d + 1), ((s⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (v i) * (((s⁻¹ : ℝ) : ℂ) * v i) =
          (((s⁻¹) ^ 2 * ‖v i‖ ^ 2 : ℝ) : ℂ) := fun i => by
        have h1 : ((s⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (v i) * (((s⁻¹ : ℝ) : ℂ) * v i) =
            (((s⁻¹ : ℝ) : ℂ) ^ 2) * ((starRingEnd ℂ) (v i) * v i) := by ring
        rw [h1, Complex.conj_mul']; push_cast; rfl
      have hsum : ∑ i : Fin (d + 1), ((s⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (v i) * (((s⁻¹ : ℝ) : ℂ) * v i) =
          (((s⁻¹) ^ 2 * ∑ i : Fin (d + 1), ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_congr rfl fun i _ => hterm i, ← Complex.ofReal_sum, ← Finset.mul_sum]
      rw [hsum]
      have hss : s ^ 2 = ∑ i : Fin (d + 1), ‖v i‖ ^ 2 := Real.sq_sqrt hv_norm_pos.le
      rw [← hss, inv_pow, inv_mul_cancel₀ (pow_pos hs_pos 2).ne', Complex.ofReal_one]
    have hMu₀ : M *ᵥ u₀ = lam • u₀ := by
      dsimp only [u₀]
      rw [Matrix.mulVec_smul, hMv, smul_comm]
    obtain ⟨U₀, hU₀_l, hU₀_r, hU₀_col0⟩ := exists_unitary_with_first_col u₀ hu₀_unit
    let M₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := U₀ᴴ * M * U₀
    have hM₁_col0 : ∀ i : Fin d, M₁ i.succ 0 = 0 := by
      intro i
      have hcol : M₁ *ᵥ Pi.single (0 : Fin (d + 1)) (1 : ℂ) = lam • Pi.single 0 1 := by
        have hU0e : U₀ *ᵥ Pi.single (0 : Fin (d + 1)) (1 : ℂ) = u₀ := by
          ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hU₀_col0 p]
        calc M₁ *ᵥ Pi.single 0 1 = U₀ᴴ *ᵥ (M *ᵥ (U₀ *ᵥ Pi.single 0 1)) := by
              dsimp only [M₁]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = U₀ᴴ *ᵥ (lam • u₀) := by rw [hU0e, hMu₀]
          _ = lam • (U₀ᴴ *ᵥ (U₀ *ᵥ Pi.single 0 1)) := by rw [Matrix.mulVec_smul, ← hU0e]
          _ = lam • ((U₀ᴴ * U₀) *ᵥ Pi.single 0 1) := by rw [Matrix.mulVec_mulVec]
          _ = lam • Pi.single 0 1 := by rw [hU₀_l, Matrix.one_mulVec]
      have hi := congrFun hcol i.succ
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Fin.succ_ne_zero] using hi
    let M' : Matrix (Fin d) (Fin d) ℂ := M₁.submatrix Fin.succ Fin.succ
    obtain ⟨U₁, hU₁_l, hU₁_r, hU₁_tri⟩ := exists_unitary_schur M'
    let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := U₀ * blockOne U₁
    have hU_l : Uᴴ * U = 1 := by
      dsimp only [U]
      rw [Matrix.conjTranspose_mul, blockOne_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc U₀ᴴ U₀, hU₀_l, Matrix.one_mul, blockOne_mul, hU₁_l, blockOne_one]
    have hU_r : U * Uᴴ = 1 := unitary_right_of_left hU_l
    refine ⟨U, hU_l, hU_r, fun r c hcr => ?_⟩
    have hmat_eq : Uᴴ * M * U = blockOne U₁ᴴ * M₁ * blockOne U₁ := by
      dsimp only [U, M₁]
      rw [Matrix.conjTranspose_mul, blockOne_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [hmat_eq]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · exact absurd hcr (not_lt.mpr (Fin.zero_le c))
    · rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c', rfl⟩
      · -- `(blockOne U₁ᴴ * M₁ * blockOne U₁) r'.succ 0 = ∑ k, U₁ᴴ r' k * M₁ k.succ 0 = 0`!
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [blockOne, Fin.cases_zero, Fin.cases_succ, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [blockOne, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
        exact Finset.sum_eq_zero fun k _ => by rw [hM₁_col0 k, mul_zero]
      · -- `(blockOne U₁ᴴ * M₁ * blockOne U₁) r'.succ c'.succ = (U₁ᴴ * M' * U₁) r' c' = 0`!
        have hlt' : c' < r' := Fin.succ_lt_succ_iff.mp hcr
        have hsub : (blockOne U₁ᴴ * M₁ * blockOne U₁) r'.succ c'.succ = (U₁ᴴ * M' * U₁) r' c' := by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [blockOne, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [blockOne, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          rfl
        rw [hsub]
        exact hU₁_tri r' c' hlt'

/-- **Complex unitary QR factorization**: every invertible `R₀ ∈ GL_d(ℂ)` admits a unitary `V`
(`Vᴴ * V = 1`, `V * Vᴴ = 1`) such that `Vᴴ * R₀` is upper triangular! -/
theorem exists_unitary_qr : ∀ {d : ℕ} (R₀ : Matrix (Fin d) (Fin d) ℂ), IsUnit R₀.det →
    ∃ V : Matrix (Fin d) (Fin d) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ IsUpperTri (Vᴴ * R₀)
  | 0, _, _ => ⟨1, by simp, by simp, fun i => Fin.elim0 i⟩
  | d + 1, R₀, hR₀ => by
    let v₀ : Fin (d + 1) → ℂ := fun p => R₀ p 0
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have hdet0 : R₀.det = 0 := Matrix.det_eq_zero_of_column_eq_zero 0 (fun p => congrFun h0 p)
      exact hR₀.ne_zero hdet0
    have hv_norm_pos : 0 < ∑ i : Fin (d + 1), ‖v₀ i‖ ^ 2 := by
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, v₀ i₀ ≠ 0 := by
        by_contra h; push Not at h; exact hv₀_ne (funext h)
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
    let s : ℝ := Real.sqrt (∑ i : Fin (d + 1), ‖v₀ i‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hv_norm_pos
    let u₀ : Fin (d + 1) → ℂ := ((s⁻¹ : ℝ) : ℂ) • v₀
    have hu₀_unit : dotProduct (star u₀) u₀ = 1 := by
      simp only [u₀, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      have hterm : ∀ i : Fin (d + 1), ((s⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (v₀ i) * (((s⁻¹ : ℝ) : ℂ) * v₀ i) =
          (((s⁻¹) ^ 2 * ‖v₀ i‖ ^ 2 : ℝ) : ℂ) := fun i => by
        have h1 : ((s⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (v₀ i) * (((s⁻¹ : ℝ) : ℂ) * v₀ i) =
            (((s⁻¹ : ℝ) : ℂ) ^ 2) * ((starRingEnd ℂ) (v₀ i) * v₀ i) := by ring
        rw [h1, Complex.conj_mul']; push_cast; rfl
      have hsum : ∑ i : Fin (d + 1), ((s⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (v₀ i) * (((s⁻¹ : ℝ) : ℂ) * v₀ i) =
          (((s⁻¹) ^ 2 * ∑ i : Fin (d + 1), ‖v₀ i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_congr rfl fun i _ => hterm i, ← Complex.ofReal_sum, ← Finset.mul_sum]
      rw [hsum]
      have hss : s ^ 2 = ∑ i : Fin (d + 1), ‖v₀ i‖ ^ 2 := Real.sq_sqrt hv_norm_pos.le
      rw [← hss, inv_pow, inv_mul_cancel₀ (pow_pos hs_pos 2).ne', Complex.ofReal_one]
    obtain ⟨V₀, hV₀_l, hV₀_r, hV₀_col0⟩ := exists_unitary_with_first_col u₀ hu₀_unit
    let R₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := V₀ᴴ * R₀
    have hR₁_col0 : ∀ i : Fin d, R₁ i.succ 0 = 0 := by
      intro i
      have hv_eq : v₀ = (s : ℂ) • u₀ := by
        ext p; dsimp only [u₀]; simp only [Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one, one_mul]
      have hcol : R₁ *ᵥ Pi.single (0 : Fin (d + 1)) (1 : ℂ) = (s : ℂ) • Pi.single 0 1 := by
        have hR0e : R₀ *ᵥ Pi.single (0 : Fin (d + 1)) (1 : ℂ) = v₀ := by
          ext p; simp [v₀, Matrix.mulVec, dotProduct, Pi.single_apply]
        have hV0e : V₀ *ᵥ Pi.single (0 : Fin (d + 1)) (1 : ℂ) = u₀ := by
          ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply, hV₀_col0 p]
        calc R₁ *ᵥ Pi.single 0 1 = V₀ᴴ *ᵥ (R₀ *ᵥ Pi.single 0 1) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = V₀ᴴ *ᵥ ((s : ℂ) • u₀) := by rw [hR0e, hv_eq]
          _ = (s : ℂ) • (V₀ᴴ *ᵥ (V₀ *ᵥ Pi.single 0 1)) := by rw [Matrix.mulVec_smul, ← hV0e]
          _ = (s : ℂ) • ((V₀ᴴ * V₀) *ᵥ Pi.single 0 1) := by rw [Matrix.mulVec_mulVec]
          _ = (s : ℂ) • Pi.single 0 1 := by rw [hV₀_l, Matrix.one_mulVec]
      have hi := congrFun hcol i.succ
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Fin.succ_ne_zero] using hi
    let R' : Matrix (Fin d) (Fin d) ℂ := R₁.submatrix Fin.succ Fin.succ
    have hR'_u : IsUnit R'.det := by
      have hdet1 : R₁.det = R₁ 0 0 * R'.det := by
        rw [Matrix.det_succ_column_zero R₁, Fin.sum_univ_succ]
        have hsum0 : ∑ i : Fin d, (-1 : ℂ) ^ (i.succ : ℕ) * R₁ i.succ 0 *
            (R₁.submatrix i.succ.succAbove Fin.succ).det = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hR₁_col0 i, mul_zero, zero_mul]
        rw [hsum0, add_zero, Fin.val_zero, pow_zero, one_mul]
        rfl
      have hV₀_det : IsUnit V₀ᴴ.det := by
        have h := congrArg Matrix.det hV₀_l
        rw [Matrix.det_mul, Matrix.det_one] at h
        exact isUnit_iff_exists_inv.mpr ⟨V₀.det, h⟩
      have hR₁_u : IsUnit R₁.det := by dsimp only [R₁]; rw [Matrix.det_mul]; exact hV₀_det.mul hR₀
      rw [hdet1] at hR₁_u
      exact isUnit_of_mul_isUnit_right hR₁_u
    obtain ⟨V₁, hV₁_l, hV₁_r, hV₁_tri⟩ := exists_unitary_qr R' hR'_u
    let V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := V₀ * blockOne V₁
    have hV_l : Vᴴ * V = 1 := by
      dsimp only [V]
      rw [Matrix.conjTranspose_mul, blockOne_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc V₀ᴴ V₀, hV₀_l, Matrix.one_mul, blockOne_mul, hV₁_l, blockOne_one]
    have hV_r : V * Vᴴ = 1 := unitary_right_of_left hV_l
    refine ⟨V, hV_l, hV_r, fun r c hcr => ?_⟩
    have hmat_eq : Vᴴ * R₀ = blockOne V₁ᴴ * R₁ := by
      dsimp only [V, R₁]; rw [Matrix.conjTranspose_mul, blockOne_conjTranspose, Matrix.mul_assoc]
    rw [hmat_eq]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · exact absurd hcr (not_lt.mpr (Fin.zero_le c))
    · rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c', rfl⟩
      · rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [blockOne, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
        exact Finset.sum_eq_zero fun k _ => by rw [hR₁_col0 k, mul_zero]
      · have hlt' : c' < r' := Fin.succ_lt_succ_iff.mp hcr
        have hsub : (blockOne V₁ᴴ * R₁) r'.succ c'.succ = (V₁ᴴ * R') r' c' := by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp only [blockOne, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          rfl
        rw [hsub]
        exact hV₁_tri r' c' hlt'

/-- **Simultaneous unitary triangularization of any nonsingular binary complex pencil**:
if `x₀ • A + y₀ • B` is invertible, there exist unitary matrices `V, U` such that
BOTH `Vᴴ * A * U` and `Vᴴ * B * U` are upper triangular! -/
theorem exists_unitary_triang_binary {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ)
    {x₀ y₀ : ℂ} (hC : IsUnit (x₀ • A + y₀ • B).det) :
    ∃ V U : Matrix (Fin d) (Fin d) ℂ,
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      IsUpperTri (Vᴴ * A * U) ∧ IsUpperTri (Vᴴ * B * U) := by
  by_cases hd0 : d = 0
  · subst hd0
    exact ⟨1, 1, by simp, by simp, by simp, by simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd0)
  let C := x₀ • A + y₀ • B
  by_cases hy0 : y₀ = 0
  · subst hy0
    have hC_eq : C = x₀ • A := by simp [C]
    have hx0 : x₀ ≠ 0 := by
      intro h0; subst h0
      simp only [zero_smul, add_zero, Matrix.det_zero] at hC
      exact not_isUnit_zero hC
    have hA_u : IsUnit A.det := by
      have h1 : C.det = x₀ ^ d * A.det := by rw [hC_eq, Matrix.det_smul, Fintype.card_fin]
      rw [h1] at hC
      exact isUnit_of_mul_isUnit_right hC
    obtain ⟨U, hU_l, hU_r, hT_tri⟩ := exists_unitary_schur (A⁻¹ * B)
    have hU_det : IsUnit U.det := by
      have h := congrArg Matrix.det hU_l; rw [Matrix.det_mul, Matrix.det_one] at h
      exact isUnit_iff_exists_inv.mpr ⟨Uᴴ.det, by rwa [mul_comm]⟩
    obtain ⟨V, hV_l, hV_r, hR_tri⟩ := exists_unitary_qr (A * U) (by rw [Matrix.det_mul]; exact hA_u.mul hU_det)
    refine ⟨V, U, hV_l, hV_r, hU_l, hU_r, ?_, ?_⟩
    · rwa [Matrix.mul_assoc]
    · have hB_eq : Vᴴ * B * U = (Vᴴ * (A * U)) * (Uᴴ * (A⁻¹ * B) * U) := by
        symm
        calc (Vᴴ * (A * U)) * (Uᴴ * (A⁻¹ * B) * U)
            = Vᴴ * A * (U * Uᴴ) * A⁻¹ * B * U := by simp only [Matrix.mul_assoc]
          _ = Vᴴ * (A * A⁻¹) * B * U := by rw [hU_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Vᴴ * B * U := by rw [Matrix.mul_nonsing_inv A hA_u, Matrix.mul_one]
      rw [hB_eq]
      exact isUpperTri_mul hR_tri hT_tri
  · obtain ⟨U, hU_l, hU_r, hT_tri⟩ := exists_unitary_schur (C⁻¹ * A)
    have hU_det : IsUnit U.det := by
      have h := congrArg Matrix.det hU_l; rw [Matrix.det_mul, Matrix.det_one] at h
      exact isUnit_iff_exists_inv.mpr ⟨Uᴴ.det, by rwa [mul_comm]⟩
    obtain ⟨V, hV_l, hV_r, hR_tri⟩ := exists_unitary_qr (C * U) (by rw [Matrix.det_mul]; exact hC.mul hU_det)
    have hA_eq : Vᴴ * A * U = (Vᴴ * (C * U)) * (Uᴴ * (C⁻¹ * A) * U) := by
      symm
      calc (Vᴴ * (C * U)) * (Uᴴ * (C⁻¹ * A) * U)
          = Vᴴ * C * (U * Uᴴ) * C⁻¹ * A * U := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * (C * C⁻¹) * A * U := by rw [hU_r, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Vᴴ * A * U := by rw [Matrix.mul_nonsing_inv C hC, Matrix.mul_one]
    have hA_tri : IsUpperTri (Vᴴ * A * U) := by
      rw [hA_eq]; exact isUpperTri_mul hR_tri hT_tri
    have hB_tri : IsUpperTri (Vᴴ * B * U) := by
      have hB_eq : Vᴴ * B * U = y₀⁻¹ • (Vᴴ * (C * U) - x₀ • (Vᴴ * A * U)) := by
        have hCB : B = y₀⁻¹ • (C - x₀ • A) := by
          dsimp only [C]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hy0, one_smul]
        conv_lhs => rw [hCB]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      rw [hB_eq]
      intro r c hcr
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hR_tri r c hcr, hA_tri r c hcr,
        mul_zero, sub_self]
    exact ⟨V, U, hV_l, hV_r, hU_l, hU_r, hA_tri, hB_tri⟩

/-! ### Section 2b: Cyclic Product Factorization & Theorem D -/

/-- Product of all `N`-th roots of unity: `∏_{r : Fin N} exp (2πi r / N) = -(-1)^N`. -/
lemma prod_rootOfUnity_fin {N : ℕ} (hN : 0 < N) :
    ∏ r : Fin N, rootOfUnity N (r.1 : ℤ) = -((-1 : ℂ) ^ N) := by
  unfold rootOfUnity
  rw [← Complex.exp_sum]
  have hsum_nat : ∑ r : Fin N, r.1 = N * (N - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun n => n) N, Finset.sum_range_id]
  have h2sum : 2 * (∑ r : Fin N, (r.1 : ℂ)) = (N : ℂ) * ((N - 1 : ℕ) : ℂ) := by
    have hnat : 2 * (∑ r : Fin N, r.1) = N * (N - 1) := by
      rw [hsum_nat, Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd]
    exact_mod_cast hnat
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have harg : ∑ r : Fin N, 2 * (Real.pi : ℂ) * Complex.I * (((r.1 : ℤ) : ℂ)) / (N : ℂ) =
      ((N - 1 : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    have hfactor : ∑ r : Fin N, 2 * (Real.pi : ℂ) * Complex.I * (((r.1 : ℤ) : ℂ)) / (N : ℂ) =
        ((Real.pi : ℂ) * Complex.I / (N : ℂ)) * (2 * ∑ r : Fin N, (r.1 : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by push_cast; ring
    rw [hfactor, h2sum]
    field_simp [hN_ne]
  rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hN1 : N = (N - 1) + 1 := by omega
  conv_rhs => rw [hN1, pow_succ]
  ring

/-- Homogeneous cyclotomic product identity: `∏_{r : Fin N} (b + a ζ^r) = b^N - (-a)^N`. -/
lemma prod_add_mul_rootOfUnity {N : ℕ} (hN : 0 < N) (a b : ℂ) :
    ∏ r : Fin N, (b + a * rootOfUnity N (r.1 : ℤ)) = b ^ N - (-a) ^ N := by
  by_cases hb : b = 0
  · subst hb
    rw [zero_pow hN.ne', zero_sub]
    simp only [zero_add, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_rootOfUnity_fin hN]
    rw [show (-a) ^ N = (-1 : ℂ) ^ N * a ^ N by rw [← mul_pow, neg_one_mul]]
    ring
  · have hrew : ∀ r : Fin N, b + a * rootOfUnity N (r.1 : ℤ) =
        b * (1 - (-a / b) * rootOfUnity N (r.1 : ℤ)) := fun r => by
      field_simp [hb]; ring
    simp_rw [hrew, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_one_sub_mul_rootOfUnity hN (-a / b)]
    rw [mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero N hb)]

/-- Uniform finite Jensen for `Real.log` via `weighted_jensen_log`. -/
private lemma avg_log_le_log_avg {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) :
    (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, Real.log (f i) ≤
      Real.log ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, f i) := by
  have hK : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := weighted_jensen_log (Finset.univ : Finset ι) (fun _ => 1 / (Fintype.card ι : ℝ)) f
    (fun _ _ => by positivity) (by simp [hK.ne']) (fun i _ => hf i)
  rwa [← Finset.mul_sum, ← Finset.mul_sum] at h

/-- Elementary AM-GM for nonnegative reals: `∏_{j : Fin d} x j ≤ ((∑ j, x j) / d) ^ d`. -/
lemma prod_le_avg_pow {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∏ j : Fin d, x j ≤ ((∑ j : Fin d, x j) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases h0 : ∃ j : Fin d, x j = 0
  · rcases h0 with ⟨j₀, hj₀⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hj₀]
    exact pow_nonneg (div_nonneg (Finset.sum_nonneg fun j _ => hx j) hd_pos.le) d
  · push Not at h0
    have hpos : ∀ j, 0 < x j := fun j => lt_of_le_of_ne (hx j) (Ne.symm (h0 j))
    have hsum_pos : 0 < ∑ j : Fin d, x j :=
      Finset.sum_pos (fun j _ => hpos j) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hprod_pos : 0 < ∏ j : Fin d, x j := Finset.prod_pos fun j _ => hpos j
    haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
    have hlog := avg_log_le_log_avg x hpos
    rw [Fintype.card_fin] at hlog
    rw [← Real.exp_log hprod_pos, ← Real.exp_log (pow_pos (div_pos hsum_pos hd_pos) d)]
    apply Real.exp_le_exp.mpr
    rw [Real.log_prod fun j _ => (hpos j).ne', Real.log_pow]
    have hmul := mul_le_mul_of_nonneg_left hlog hd_pos.le
    rw [← mul_assoc, mul_one_div_cancel hd_pos.ne', one_mul, one_div_mul_eq_div] at hmul
    exact hmul

/-- Binary subset-product bounds (pure `ℝ` version for Theorem D). -/
lemma binary_subset_bounds {d : ℕ} (hd : 1 ≤ d) (a b : Fin d → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    {S₁ S₂ : Finset (Fin d)} (hne : S₁.card ≠ S₂.card) :
    ((∏ j ∈ S₁, a j) * (∏ j ∈ S₁ᶜ, b j)) * ((∏ j ∈ S₂, a j) * (∏ j ∈ S₂ᶜ, b j)) ≤
      (1 / 2 : ℝ) ^ (Int.natAbs ((S₁.card : ℤ) - (S₂.card : ℤ))) *
        ((∑ j : Fin d, (a j ^ 2 + b j ^ 2)) / (d : ℝ)) ^ d ∧
    ((∏ j ∈ S₁, a j) * (∏ j ∈ S₁ᶜ, b j)) ^ 2 + ((∏ j ∈ S₂, a j) * (∏ j ∈ S₂ᶜ, b j)) ^ 2 ≤
      ((∑ j : Fin d, (a j ^ 2 + b j ^ 2)) / (d : ℝ)) ^ d := by
  have hprod_avg : ∏ j : Fin d, (a j ^ 2 + b j ^ 2) ≤
      ((∑ j : Fin d, (a j ^ 2 + b j ^ 2)) / (d : ℝ)) ^ d :=
    prod_le_avg_pow hd (fun j => a j ^ 2 + b j ^ 2) (fun j => by positivity)
  have hpart : ∀ S : Finset (Fin d),
      (∏ j ∈ S, a j) * (∏ j ∈ Sᶜ, b j) = ∏ j : Fin d, (if j ∈ S then a j else b j) := fun S => by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    congr 1
    · refine Finset.prod_congr (by ext j; simp) fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    · refine Finset.prod_congr (by ext j; simp) fun j hj => by simp [(Finset.mem_filter.mp hj).2]
  constructor
  · rw [hpart S₁, hpart S₂, ← Finset.prod_mul_distrib]
    let Δ : Finset (Fin d) := symmDiff S₁ S₂
    have hcard_le : Int.natAbs ((S₁.card : ℤ) - (S₂.card : ℤ)) ≤ Δ.card := by
      have h1 : S₁.card ≤ S₂.card + (S₁ \ S₂).card := by
        have := Finset.card_le_card (show S₁ ⊆ S₂ ∪ (S₁ \ S₂) from fun x hx => by
          by_cases hx2 : x ∈ S₂
          · exact Finset.mem_union_left _ hx2
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx2⟩))
        exact this.trans (Finset.card_union_le _ _)
      have h2 : S₂.card ≤ S₁.card + (S₂ \ S₁).card := by
        have := Finset.card_le_card (show S₂ ⊆ S₁ ∪ (S₂ \ S₁) from fun x hx => by
          by_cases hx1 : x ∈ S₁
          · exact Finset.mem_union_left _ hx1
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx1⟩))
        exact this.trans (Finset.card_union_le _ _)
      have hΔ : Δ.card = (S₁ \ S₂).card + (S₂ \ S₁).card := by
        dsimp only [Δ]; rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
      omega
    have hpt : ∀ j : Fin d,
        (if j ∈ S₁ then a j else b j) * (if j ∈ S₂ then a j else b j) ≤
          (if j ∈ Δ then (1 / 2 : ℝ) else 1) * (a j ^ 2 + b j ^ 2) := fun j => by
      by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂
      · have hnot : j ∉ Δ := by simp [Δ, Finset.mem_symmDiff, h1, h2]
        rw [if_pos h1, if_pos h2, if_neg hnot, one_mul]
        nlinarith [hb j]
      · have hmem : j ∈ Δ := by simp [Δ, Finset.mem_symmDiff, h1, h2]
        rw [if_pos h1, if_neg h2, if_pos hmem]
        nlinarith [sq_nonneg (a j - b j)]
      · have hmem : j ∈ Δ := by simp [Δ, Finset.mem_symmDiff, h1, h2]
        rw [if_neg h1, if_pos h2, if_pos hmem]
        nlinarith [sq_nonneg (a j - b j)]
      · have hnot : j ∉ Δ := by simp [Δ, Finset.mem_symmDiff, h1, h2]
        rw [if_neg h1, if_neg h2, if_neg hnot, one_mul]
        nlinarith [ha j]
    have hle1 : ∏ j : Fin d, ((if j ∈ S₁ then a j else b j) * (if j ∈ S₂ then a j else b j)) ≤
        ∏ j : Fin d, ((if j ∈ Δ then (1 / 2 : ℝ) else 1) * (a j ^ 2 + b j ^ 2)) :=
      Finset.prod_le_prod₀ (fun j _ => mul_nonneg (by split_ifs <;> [exact ha j; exact hb j])
        (by split_ifs <;> [exact ha j; exact hb j])) (fun j _ => hpt j)
    have hhalf : ∏ j : Fin d, (if j ∈ Δ then (1 / 2 : ℝ) else 1) = (1 / 2 : ℝ) ^ Δ.card := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 1; simp
    have hrew_rhs : ∏ j : Fin d, ((if j ∈ Δ then (1 / 2 : ℝ) else 1) * (a j ^ 2 + b j ^ 2)) =
        (1 / 2 : ℝ) ^ Δ.card * ∏ j : Fin d, (a j ^ 2 + b j ^ 2) := by
      rw [Finset.prod_mul_distrib, hhalf]
    rw [hrew_rhs] at hle1
    have hpow_mono : (1 / 2 : ℝ) ^ Δ.card ≤ (1 / 2 : ℝ) ^ (Int.natAbs ((S₁.card : ℤ) - (S₂.card : ℤ))) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard_le
    calc ∏ j : Fin d, ((if j ∈ S₁ then a j else b j) * (if j ∈ S₂ then a j else b j))
        ≤ (1 / 2 : ℝ) ^ Δ.card * ∏ j : Fin d, (a j ^ 2 + b j ^ 2) := hle1
      _ ≤ (1 / 2 : ℝ) ^ (Int.natAbs ((S₁.card : ℤ) - (S₂.card : ℤ))) *
            ((∑ j : Fin d, (a j ^ 2 + b j ^ 2)) / (d : ℝ)) ^ d :=
          mul_le_mul hpow_mono hprod_avg (Finset.prod_nonneg fun j _ => by positivity) (by positivity)
  · have hneS : S₁ ≠ S₂ := fun h => hne (congrArg Finset.card h)
    have hexpand : ∏ j : Fin d, (a j ^ 2 + b j ^ 2) =
        ∑ S : Finset (Fin d), ((∏ j ∈ S, a j ^ 2) * (∏ j ∈ Sᶜ, b j ^ 2)) :=
      Fintype.prod_add (fun j => a j ^ 2) (fun j => b j ^ 2)
    have hpair_le : ((∏ j ∈ S₁, a j) * (∏ j ∈ S₁ᶜ, b j)) ^ 2 + ((∏ j ∈ S₂, a j) * (∏ j ∈ S₂ᶜ, b j)) ^ 2 ≤
        ∑ S : Finset (Fin d), ((∏ j ∈ S, a j ^ 2) * (∏ j ∈ Sᶜ, b j ^ 2)) := by
      have hsq : ∀ S : Finset (Fin d), ((∏ j ∈ S, a j) * (∏ j ∈ Sᶜ, b j)) ^ 2 =
          (∏ j ∈ S, a j ^ 2) * (∏ j ∈ Sᶜ, b j ^ 2) := fun S => by
        rw [mul_pow, Finset.prod_pow, Finset.prod_pow]
      rw [hsq S₁, hsq S₂]
      calc (∏ j ∈ S₁, a j ^ 2) * (∏ j ∈ S₁ᶜ, b j ^ 2) + (∏ j ∈ S₂, a j ^ 2) * (∏ j ∈ S₂ᶜ, b j ^ 2)
          = ∑ S ∈ ({S₁, S₂} : Finset (Finset (Fin d))), ((∏ j ∈ S, a j ^ 2) * (∏ j ∈ Sᶜ, b j ^ 2)) := by
              rw [Finset.sum_pair hneS]
        _ ≤ ∑ S : Finset (Fin d), ((∏ j ∈ S, a j ^ 2) * (∏ j ∈ Sᶜ, b j ^ 2)) :=
              Finset.sum_le_univ_sum_of_nonneg fun S =>
                mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _)
                  (Finset.prod_nonneg fun _ _ => sq_nonneg _)
    exact hpair_le.trans (hexpand ▸ hprod_avg)

/-- Elementary log-sum-exp Jensen (geometric mean superadditivity):
for any finite nonempty `ι` and `u, v : ι → ℝ` with `u i > 0, v i > 0`,
`exp ((2 / |ι|) ∑ log u_i) + exp ((2 / |ι|) ∑ log v_i) ≤ exp ((1 / |ι|) ∑ log (u_i^2 + v_i^2))`. -/
lemma geom_mean_sum_sq_le {ι : Type*} [Fintype ι] [Nonempty ι] (u v : ι → ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    Real.exp ((2 / (Fintype.card ι : ℝ)) * ∑ i : ι, Real.log (u i)) +
    Real.exp ((2 / (Fintype.card ι : ℝ)) * ∑ i : ι, Real.log (v i)) ≤
    Real.exp ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, Real.log (u i ^ 2 + v i ^ 2)) := by
  have hK : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs : ∀ i : ι, 0 < u i ^ 2 + v i ^ 2 := fun i => add_pos (pow_pos (hu i) 2) (pow_pos (hv i) 2)
  have hrat : ∀ (f : ι → ℝ), (∀ i, 0 < f i) →
      Real.exp ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, Real.log (f i / (u i ^ 2 + v i ^ 2))) ≤
        (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (f i / (u i ^ 2 + v i ^ 2)) := fun f hf => by
    have h1 := avg_log_le_log_avg (fun i => f i / (u i ^ 2 + v i ^ 2)) (fun i => div_pos (hf i) (hs i))
    have hsum_pos : 0 < (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, f i / (u i ^ 2 + v i ^ 2) :=
      mul_pos (div_pos one_pos hK) (Finset.sum_pos (fun i _ => div_pos (hf i) (hs i)) Finset.univ_nonempty)
    rw [← Real.exp_log hsum_pos]
    exact Real.exp_le_exp.mpr h1
  have hA := hrat (fun i => u i ^ 2) (fun i => pow_pos (hu i) 2)
  have hB := hrat (fun i => v i ^ 2) (fun i => pow_pos (hv i) 2)
  have hsum1 : (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (u i ^ 2 / (u i ^ 2 + v i ^ 2)) +
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (v i ^ 2 / (u i ^ 2 + v i ^ 2)) = 1 := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hterm : ∀ i : ι, u i ^ 2 / (u i ^ 2 + v i ^ 2) + v i ^ 2 / (u i ^ 2 + v i ^ 2) = 1 := fun i => by
      rw [← add_div, div_self (hs i).ne']
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div, inv_mul_cancel₀ hK.ne']
  have hadd : Real.exp ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, Real.log (u i ^ 2 / (u i ^ 2 + v i ^ 2))) +
      Real.exp ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, Real.log (v i ^ 2 / (u i ^ 2 + v i ^ 2))) ≤ 1 := by
    linarith
  have hrew : ∀ (f : ι → ℝ), (∀ i, 0 < f i) →
      Real.exp ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, Real.log (f i ^ 2 / (u i ^ 2 + v i ^ 2))) *
        Real.exp ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, Real.log (u i ^ 2 + v i ^ 2)) =
      Real.exp ((2 / (Fintype.card ι : ℝ)) * ∑ i : ι, Real.log (f i)) := fun f hf => by
    rw [← Real.exp_add]
    congr 1
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hterm : ∀ i : ι, Real.log (f i ^ 2 / (u i ^ 2 + v i ^ 2)) + Real.log (u i ^ 2 + v i ^ 2) =
        2 * Real.log (f i) := fun i => by
      rw [Real.log_div (pow_pos (hf i) 2).ne' (hs i).ne', sub_add_cancel, Real.log_pow]; push_cast; rfl
    simp_rw [hterm, ← Finset.mul_sum]; ring
  have hmul := mul_le_mul_of_nonneg_right hadd
    (Real.exp_pos ((1 / (Fintype.card ι : ℝ)) * ∑ i : ι, Real.log (u i ^ 2 + v i ^ 2))).le
  rw [add_mul, one_mul, hrew u hu, hrew v hv] at hmul
  exact hmul

/-- Finite-grid phase orthogonality for squared Frobenius energy: for any `M ≥ 2`,
averaging `frobNormSq (∑ i ∈ S, ζ^{g i} • B i)` over `g : Fin m → Fin M` equals `∑ i ∈ S, frobNormSq (B i)`! -/
lemma grid_avg_frobNormSq {d m M : ℕ} (hM : 2 ≤ M) (S : Finset (Fin m))
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    ((M : ℝ) ^ m)⁻¹ * ∑ g : Fin m → Fin M, frobNormSq (∑ i ∈ S, rootOfUnity M (g i).1 • B i) =
      ∑ i ∈ S, frobNormSq (B i) := by
  have hM_pos : 0 < M := by omega
  have hMm_pos : (0 : ℝ) < (M : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hM_pos) m
  have hsum_eq : ∑ g : Fin m → Fin M, frobNormSq (∑ i ∈ S, rootOfUnity M (g i).1 • B i) =
      (M : ℝ) ^ m * ∑ i ∈ S, frobNormSq (B i) := by
    let Gmat : Fin m → Fin m → ℂ := fun i j => ∑ p : Fin d, ∑ q : Fin d, star (B i p q) * B j p q
    have hexp_gen : ∀ c : Fin m → ℂ,
        frobNormSq (∑ i ∈ S, c i • B i) =
          ∑ i ∈ S, ∑ j ∈ S, (star (c i) * c j * Gmat i j).re := by
      intro c
      unfold frobNormSq
      have hterm : ∀ p q : Fin d, ‖(∑ i ∈ S, c i • B i) p q‖ ^ 2 =
          ∑ i ∈ S, ∑ j ∈ S, (star (c i) * c j * (star (B i p q) * B j p q)).re := fun p q => by
        rw [← re_conj_mul_self]
        have hval : (∑ i ∈ S, c i • B i) p q = ∑ i ∈ S, c i * B i p q := by
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [hval, map_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        rw [map_mul]
        simp only [Complex.star_def]
        ring
      simp_rw [hterm]
      have hswap : ∑ p : Fin d, ∑ q : Fin d, ∑ i ∈ S, ∑ j ∈ S,
          (star (c i) * c j * (star (B i p q) * B j p q)).re =
          ∑ i ∈ S, ∑ j ∈ S, ∑ p : Fin d, ∑ q : Fin d,
          (star (c i) * c j * (star (B i p q) * B j p q)).re := by
        rw [← Fintype.sum_prod_type (f := fun pq : Fin d × Fin d =>
          ∑ i ∈ S, ∑ j ∈ S, (star (c i) * c j * (star (B i pq.1 pq.2) * B j pq.1 pq.2)).re)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Fintype.sum_prod_type _
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [Gmat]
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
    have hexp : ∀ g : Fin m → Fin M,
        frobNormSq (∑ i ∈ S, rootOfUnity M (g i).1 • B i) =
          ∑ i ∈ S, ∑ j ∈ S, (star (rootOfUnity M (g i).1) * rootOfUnity M (g j).1 * Gmat i j).re :=
      fun g => hexp_gen (fun i => rootOfUnity M (g i).1)
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ i ∈ S, ∑ g : Fin m → Fin M, ∑ j ∈ S,
        (star (rootOfUnity M (g i).1) * rootOfUnity M (g j).1 * Gmat i j).re =
        (M : ℝ) ^ m * frobNormSq (B i) := by
      intro i hi
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · have h1 : ∀ g : Fin m → Fin M, star (rootOfUnity M (g i).1) * rootOfUnity M (g i).1 = 1 := fun g => by
          rw [rootOfUnity_star, ← rootOfUnity_add, neg_add_cancel]
          unfold rootOfUnity; simp
        have hdiag : (Gmat i i).re = frobNormSq (B i) := by
          dsimp only [Gmat]; unfold frobNormSq
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Complex.star_def, re_conj_mul_self]
        simp_rw [h1, one_mul, hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
      · intro j _ hji
        rw [← Complex.re_sum, ← Finset.sum_mul]
        have hsum0 : ∑ g : Fin m → Fin M, star (rootOfUnity M (g i).1) * rootOfUnity M (g j).1 = 0 := by
          let e : (Fin M × ({k : Fin m // k ≠ j} → Fin M)) ≃ (Fin m → Fin M) :=
            { toFun := fun p k => if h : k = j then p.1 else p.2 ⟨k, h⟩
              invFun := fun g => (g j, fun k => g k.1)
              left_inv := fun ⟨a, rest⟩ => Prod.ext (by simp) (funext fun ⟨k, hk⟩ => by simp [hk])
              right_inv := fun g => funext fun k => by by_cases h : k = j <;> simp [h] }
          rw [← e.sum_comp, Fintype.sum_prod_type]
          have hrew : ∀ (a : Fin M) (rest : {k : Fin m // k ≠ j} → Fin M),
              star (rootOfUnity M (e (a, rest) i).1) * rootOfUnity M (e (a, rest) j).1 =
                star (rootOfUnity M (rest ⟨i, hji.symm⟩).1) * rootOfUnity M (1 * (a.1 : ℤ)) := fun a rest => by
            have hej : e (a, rest) j = a := by simp [e]
            have hei : e (a, rest) i = rest ⟨i, hji.symm⟩ := by simp [e, hji.symm]
            rw [hej, hei, one_mul]
          simp_rw [hrew]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun rest _ => ?_
          rw [← Finset.mul_sum, sum_rootOfUnity_eq_zero hM_pos (by
            rintro ⟨c, hc⟩
            have h1 : (M : ℤ) ∣ 1 := ⟨c, hc⟩
            have h2 := Int.le_of_dvd zero_lt_one h1
            omega), mul_zero]
        rw [hsum0, zero_mul, Complex.zero_re]
      · intro h; exact absurd hi h
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  rw [hsum_eq, inv_mul_cancel_left₀ hMm_pos.ne']

/-- Coefficient of a finite sum of polynomials. -/
private lemma poly_finset_sum_coeff {R : Type*} [Semiring R] {ι : Type*} (t : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) :
    (∑ x ∈ t, f x).coeff n = ∑ x ∈ t, (f x).coeff n := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]

/-- Elementary superadditivity `u^d + v^d ≤ (u + v)^d` for `u, v ≥ 0` and `d ≥ 1`. -/
private lemma pow_add_pow_le_add_pow {d : ℕ} (hd : 1 ≤ d) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ d + v ^ d ≤ (u + v) ^ d := by
  induction d with
  | zero => omega
  | succ r ih =>
    rcases r with _ | r
    · simp
    · have ih' := ih (by omega)
      have hmul := mul_le_mul_of_nonneg_right ih' (add_nonneg hu hv)
      rw [← pow_succ] at hmul
      nlinarith [pow_succ u (r + 1), pow_succ v (r + 1), pow_nonneg hu (r + 1), pow_nonneg hv (r + 1)]

/-- Total `J`-degree `∑ i ∈ J, γ i` of a monomial exponent `γ`. -/
def degOnSet {m : ℕ} (J : Finset (Fin m)) (γ : Fin m →₀ ℕ) : ℕ :=
  ∑ i ∈ J, γ i

/-- The `t^{N*s}`-slice of the `N`-th cyclic product `∏_{r : Fin N} P_J(ζ^r t, X)` in `MvPolynomial (Fin m) ℂ`. -/
noncomputable def cyclicSlicePoly {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (J : Finset (Fin m))
    (N s : ℕ) : MvPolynomial (Fin m) ℂ :=
  (∏ r : Fin N,
    ∑ γ ∈ P.support,
      Polynomial.C (MvPolynomial.monomial γ
        (P.coeff γ * rootOfUnity N ((r.1 : ℤ) * (degOnSet J γ : ℤ)))) *
        Polynomial.X ^ (degOnSet J γ)).coeff (N * s)

/-- Exposed vertex preservation under `cyclicSlicePoly`: if `α` is an exposed vertex of `P` with
`s = degOnSet J α`, then `N • α` is an exposed vertex of `cyclicSlicePoly P J N s` with
`‖(cyclicSlicePoly P J N s).coeff (N • α)‖ = ‖P.coeff α‖ ^ N`! -/
lemma cyclicSlicePoly_vertex {m : ℕ} {P : MvPolynomial (Fin m) ℂ} {J : Finset (Fin m)}
    {α : Fin m →₀ ℕ} (hα : IsExposedVertex P α) {N : ℕ} (hN : 1 ≤ N) :
    IsExposedVertex (cyclicSlicePoly P J N (degOnSet J α)) (N • α) ∧
      ‖(cyclicSlicePoly P J N (degOnSet J α)).coeff (N • α)‖ = ‖P.coeff α‖ ^ N := by
  classical
  rcases hα with ⟨hcα_ne, u, hu⟩
  let s := degOnSet J α
  -- Expand the product `∏ r : Fin N, ∑ γ ∈ P.support, ...` using `Fintype.prod_sum`!
  let term : Fin N → (Fin m →₀ ℕ) → Polynomial (MvPolynomial (Fin m) ℂ) := fun r γ =>
    Polynomial.C (MvPolynomial.monomial γ (P.coeff γ * rootOfUnity N ((r.1 : ℤ) * (degOnSet J γ : ℤ)))) *
      Polynomial.X ^ (degOnSet J γ)
  have hprod_eq : (∏ r : Fin N, ∑ γ ∈ P.support, term r γ) =
      ∑ φ ∈ Fintype.piFinset (fun _ : Fin N => P.support),
        Polynomial.C (MvPolynomial.monomial (∑ r : Fin N, φ r)
          (∏ r : Fin N, (P.coeff (φ r) * rootOfUnity N ((r.1 : ℤ) * (degOnSet J (φ r) : ℤ))))) *
          Polynomial.X ^ (∑ r : Fin N, degOnSet J (φ r)) := by
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    dsimp only [term]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    congr 2
    -- Show `∏ r, monomial (φ r) (c r) = monomial (∑ r, φ r) (∏ r, c r)`!
    have hmon : ∀ (t : Finset (Fin N)) (a : Fin N → (Fin m →₀ ℕ)) (c : Fin N → ℂ),
        ∏ r ∈ t, MvPolynomial.monomial (a r) (c r) =
          MvPolynomial.monomial (∑ r ∈ t, a r) (∏ r ∈ t, c r) := by
      intro t a c
      induction t using Finset.cons_induction with
      | empty => simp [MvPolynomial.monomial_zero']
      | cons r t hr ih =>
        rw [Finset.prod_cons, Finset.sum_cons, Finset.prod_cons, ih, MvPolynomial.monomial_mul_monomial]
    exact hmon Finset.univ _ _
  have hcoeff_formula : ∀ δ : Fin m →₀ ℕ,
      (cyclicSlicePoly P J N s).coeff δ =
        ∑ φ ∈ Fintype.piFinset (fun _ : Fin N => P.support),
          if ∑ r : Fin N, degOnSet J (φ r) = N * s ∧ ∑ r : Fin N, φ r = δ then
            ∏ r : Fin N, (P.coeff (φ r) * rootOfUnity N ((r.1 : ℤ) * (degOnSet J (φ r) : ℤ)))
          else 0 := by
    intro δ
    unfold cyclicSlicePoly
    change ((∏ r : Fin N, ∑ γ ∈ P.support, term r γ).coeff (N * s)).coeff δ = _
    rw [hprod_eq, poly_finset_sum_coeff, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hd : N * s = ∑ r : Fin N, degOnSet J (φ r)
    · rw [if_pos hd, MvPolynomial.coeff_monomial]
      by_cases hδ : ∑ r : Fin N, φ r = δ
      · rw [if_pos hδ, if_pos ⟨hd.symm, hδ⟩]
      · rw [if_neg hδ, if_neg (fun h => hδ h.2)]
    · rw [if_neg hd, if_neg (fun h => hd h.1.symm)]; simp
  -- Key uniqueness: for `φ ∈ piFinset`, `∑ i, u i * (∑ r, φ r i) ≤ N * ∑ i, u i * α i`, with equality iff `∀ r, φ r = α`!
  have hscore : ∀ φ ∈ Fintype.piFinset (fun _ : Fin N => P.support),
      ∑ i : Fin m, u i * ((∑ r : Fin N, φ r) i : ℤ) ≤ ∑ i : Fin m, u i * ((N • α) i : ℤ) ∧
      (∑ i : Fin m, u i * ((∑ r : Fin N, φ r) i : ℤ) = ∑ i : Fin m, u i * ((N • α) i : ℤ) →
        φ = fun _ => α) := by
    intro φ hφ
    have hmem : ∀ r : Fin N, φ r ∈ P.support := fun r => (Fintype.mem_piFinset.mp hφ) r
    have hrew_lhs : ∑ i : Fin m, u i * ((∑ r : Fin N, φ r) i : ℤ) =
        ∑ r : Fin N, ∑ i : Fin m, u i * (φ r i : ℤ) := by
      have happ : ∀ i : Fin m, (∑ r : Fin N, φ r) i = ∑ r : Fin N, φ r i := fun i => by
        have hgen : ∀ (t : Finset (Fin N)), (∑ r ∈ t, φ r) i = ∑ r ∈ t, φ r i := fun t => by
          induction t using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]
        exact hgen Finset.univ
      simp_rw [happ, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_comm
    have hrew_rhs : ∑ i : Fin m, u i * ((N • α) i : ℤ) =
        ∑ _r : Fin N, ∑ i : Fin m, u i * (α i : ℤ) := by
      simp_rw [Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew_lhs, hrew_rhs]
    have hle_r : ∀ r : Fin N, ∑ i : Fin m, u i * (φ r i : ℤ) ≤ ∑ i : Fin m, u i * (α i : ℤ) := fun r => by
      by_cases heq : φ r = α
      · rw [heq]
      · exact (hu (φ r) (hmem r) heq).le
    refine ⟨Finset.sum_le_sum fun r _ => hle_r r, fun heq => funext fun r => ?_⟩
    by_contra hne
    have hlt_r := hu (φ r) (hmem r) hne
    have hstrict := Finset.sum_lt_sum (fun r' _ => hle_r r') ⟨r, Finset.mem_univ r, hlt_r⟩
    omega
  -- Compute `(cyclicSlicePoly P J N s).coeff (N • α)`!
  have hconst_mem : (fun _ : Fin N => α) ∈ Fintype.piFinset (fun _ : Fin N => P.support) :=
    Fintype.mem_piFinset.mpr fun _ => MvPolynomial.mem_support_iff.mpr hcα_ne
  have hcoeff_Nα : (cyclicSlicePoly P J N s).coeff (N • α) =
      ∏ r : Fin N, (P.coeff α * rootOfUnity N ((r.1 : ℤ) * (s : ℤ))) := by
    rw [hcoeff_formula (N • α), Finset.sum_eq_single (fun _ : Fin N => α)]
    · have h1 : ∑ _r : Fin N, degOnSet J α = N * s := by
        simp [s, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have h2 : ∑ _r : Fin N, α = N • α := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [if_pos ⟨h1, h2⟩]
    · intro φ hφ hne
      rw [if_neg]
      rintro ⟨_, hsum⟩
      apply hne
      exact (hscore φ hφ).2 (by rw [hsum])
    · intro h; exact absurd hconst_mem h
  have hnorm_Nα : ‖(cyclicSlicePoly P J N s).coeff (N • α)‖ = ‖P.coeff α‖ ^ N := by
    rw [hcoeff_Nα, norm_prod]
    simp_rw [norm_mul, norm_rootOfUnity, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcNα_ne : (cyclicSlicePoly P J N s).coeff (N • α) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_Nα
    exact pow_ne_zero N (norm_ne_zero_iff.mpr hcα_ne) hnorm_Nα.symm
  refine ⟨⟨hcNα_ne, u, fun δ hδ hne => ?_⟩, hnorm_Nα⟩
  rw [MvPolynomial.mem_support_iff, hcoeff_formula δ] at hδ
  obtain ⟨φ, hφ, hφ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hδ
  have hcond : ∑ r : Fin N, degOnSet J (φ r) = N * s ∧ ∑ r : Fin N, φ r = δ := by
    by_contra hnot; exact hφ_ne (if_neg hnot)
  rcases hscore φ hφ with ⟨hle, heq_imp⟩
  rw [hcond.2] at hle heq_imp
  refine lt_of_le_of_ne hle fun heq => hne ?_
  have hφ_eq := heq_imp heq
  rw [← hcond.2, hφ_eq]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Pointwise bound on the cyclic slice polynomial `cyclicSlicePoly (detPencilPoly B) J N s`
evaluated at ANY unit-torus point `z : Fin m → ℂ` (`∀ i, ‖z i‖ = 1`):
there exist nonnegative `a, b : Fin d → ℝ` with `∑ j, (a j ^ 2 + b j ^ 2) ≤ frobNormSq A(z) + frobNormSq C(z)`
such that for EVERY `s ≤ d`,
`‖eval z (cyclicSlicePoly (detPencilPoly B) J N s)‖ ≤ (d.choose s) * sup_{|S|=s} (∏_{j∈S} a_j * ∏_{j∉S} b_j)^N`! -/
lemma cyclicSlicePoly_pointwise_bound {d m : ℕ} (hd : 1 ≤ d)
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ) (J : Finset (Fin m))
    {N : ℕ} (hN : 1 ≤ N) (z : Fin m → ℂ) :
    ∃ (a b : Fin d → ℝ),
      (∀ j, 0 ≤ a j) ∧ (∀ j, 0 ≤ b j) ∧
      ∑ j : Fin d, (a j ^ 2 + b j ^ 2) ≤
        frobNormSq (∑ i ∈ J, z i • B i) + frobNormSq (∑ i ∈ Jᶜ, z i • B i) ∧
      ∀ s : ℕ, s ≤ d →
        ∃ S : Finset (Fin d), S.card = s ∧
          ‖MvPolynomial.eval z (cyclicSlicePoly (detPencilPoly B) J N s)‖ ≤
            (Nat.choose d s : ℝ) * ((∏ j ∈ S, a j) * (∏ j ∈ Sᶜ, b j)) ^ N := by
  classical
  let P := detPencilPoly B
  let A : Matrix (Fin d) (Fin d) ℂ := ∑ i ∈ J, z i • B i
  let C : Matrix (Fin d) (Fin d) ℂ := ∑ i ∈ Jᶜ, z i • B i
  -- Identify `eval z (cyclicSlicePoly P J N s)` with the `(N*s)`-coeff of `∏ r, det (C + (ζ^r * X) • A)`!
  let F_z : Polynomial ℂ :=
    ∏ r : Fin N,
      (∑ γ ∈ P.support,
        Polynomial.C (MvPolynomial.eval z (MvPolynomial.monomial γ
          (P.coeff γ * rootOfUnity N ((r.1 : ℤ) * (degOnSet J γ : ℤ))))) *
          Polynomial.X ^ (degOnSet J γ))
  have hFz_coeff : ∀ s : ℕ, MvPolynomial.eval z (cyclicSlicePoly P J N s) = F_z.coeff (N * s) := by
    intro s
    unfold cyclicSlicePoly
    rw [← Polynomial.coeff_map (MvPolynomial.eval z)]
    apply congrArg (fun p : Polynomial ℂ => p.coeff (N * s))
    dsimp only [F_z]
    change Polynomial.mapRingHom (MvPolynomial.eval z) _ = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun γ _ => by
      change Polynomial.map (MvPolynomial.eval z) _ = _
      simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  have hFz_eval : ∀ t : ℂ, F_z.eval t =
      ∏ r : Fin N, (C + (rootOfUnity N (r.1 : ℤ) * t) • A).det := by
    intro t
    dsimp only [F_z]
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hev_sum : (∑ γ ∈ P.support,
        Polynomial.C (MvPolynomial.eval z (MvPolynomial.monomial γ
          (P.coeff γ * rootOfUnity N ((r.1 : ℤ) * (degOnSet J γ : ℤ))))) *
          Polynomial.X ^ degOnSet J γ).eval t =
        ∑ γ ∈ P.support,
          (Polynomial.C (MvPolynomial.eval z (MvPolynomial.monomial γ
            (P.coeff γ * rootOfUnity N ((r.1 : ℤ) * (degOnSet J γ : ℤ))))) *
            Polynomial.X ^ degOnSet J γ).eval t := by
      change Polynomial.evalRingHom t _ = _; rw [map_sum]; rfl
    rw [hev_sum]
    have hLHS : ∑ γ ∈ P.support,
        (Polynomial.C (MvPolynomial.eval z (MvPolynomial.monomial γ
          (P.coeff γ * rootOfUnity N ((r.1 : ℤ) * (degOnSet J γ : ℤ))))) *
          Polynomial.X ^ degOnSet J γ).eval t =
        MvPolynomial.eval (fun i => if i ∈ J then (rootOfUnity N (r.1 : ℤ) * t) * z i else z i) P := by
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        MvPolynomial.eval_monomial]
      have hsplit : ∏ i : Fin m, (if i ∈ J then (rootOfUnity N (r.1 : ℤ) * t) * z i else z i) ^ γ i =
          (rootOfUnity N (r.1 : ℤ) * t) ^ (degOnSet J γ) * ∏ i : Fin m, z i ^ γ i := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ J)]
        have h1 : ∏ i ∈ Finset.univ.filter (· ∈ J),
            (if i ∈ J then (rootOfUnity N (r.1 : ℤ) * t) * z i else z i) ^ γ i =
            (rootOfUnity N (r.1 : ℤ) * t) ^ (degOnSet J γ) * ∏ i ∈ J, z i ^ γ i := by
          have hfilt : Finset.univ.filter (· ∈ J) = J := by ext i; simp
          rw [hfilt]
          have hterm : ∀ i ∈ J, (if i ∈ J then (rootOfUnity N (r.1 : ℤ) * t) * z i else z i) ^ γ i =
              (rootOfUnity N (r.1 : ℤ) * t) ^ γ i * z i ^ γ i := fun i hi => by
            rw [if_pos hi, mul_pow]
          rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; rfl
        have h2 : ∏ i ∈ Finset.univ.filter (· ∉ J),
            (if i ∈ J then (rootOfUnity N (r.1 : ℤ) * t) * z i else z i) ^ γ i =
            ∏ i ∈ Jᶜ, z i ^ γ i := by
          have hfilt : Finset.univ.filter (· ∉ J) = Jᶜ := by ext i; simp
          rw [hfilt]
          refine Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.mem_compl.mp hi)]
        rw [h1, h2, mul_assoc, ← Finset.prod_union disjoint_compl_right, Finset.union_compl]
      rw [hsplit, mul_pow, rootOfUnity_pow, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      ring
    rw [hLHS, eval_detPencilPoly]
    unfold detPencilEval
    congr 1
    dsimp only [A, C]
    rw [Finset.smul_sum]
    have hsplit_mat : ∑ i : Fin m, (if i ∈ J then (rootOfUnity N (r.1 : ℤ) * t) * z i else z i) • B i =
        (∑ i ∈ Jᶜ, z i • B i) + ∑ i ∈ J, (rootOfUnity N (r.1 : ℤ) * t) • (z i • B i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J), add_comm]
      congr 1
      · refine Finset.sum_congr (by ext i; simp) fun i hi => by
          simp [Finset.mem_compl.mp hi]
      · refine Finset.sum_congr (by ext i; simp) fun i hi => by
          simp [hi, mul_smul]
    exact hsplit_mat
  -- Case split: is the binary pencil `C + t • A` identically singular, or nonsingular at some `t₀`?
  by_cases hsing : ∀ t : ℂ, (C + t • A).det = 0
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl,
        by simp; exact add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _), fun s hs => ?_⟩
    obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (show s ≤ (Finset.univ : Finset (Fin d)).card by simpa using hs)
    refine ⟨S, hS, ?_⟩
    have hFz0 : F_z = 0 := Polynomial.funext fun t => by
      rw [hFz_eval t, Polynomial.eval_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (hsing _)
    rw [hFz_coeff s, hFz0, Polynomial.coeff_zero, norm_zero]
    positivity
  · push Not at hsing
    obtain ⟨t₀, ht₀⟩ := hsing
    have hunit : IsUnit ((1 : ℂ) • C + t₀ • A).det := by rw [one_smul]; exact isUnit_iff_ne_zero.mpr ht₀
    obtain ⟨V, U, hVl, hVr, hUl, hUr, hC_tri, hA_tri⟩ := exists_unitary_triang_binary C A hunit
    let A' := Vᴴ * A * U
    let C' := Vᴴ * C * U
    let a : Fin d → ℝ := fun j => ‖A' j j‖
    let b : Fin d → ℝ := fun j => ‖C' j j‖
    have hdiag_le : ∀ X : Matrix (Fin d) (Fin d) ℂ, ∑ j : Fin d, ‖X j j‖ ^ 2 ≤ frobNormSq X := fun X => by
      unfold frobNormSq
      refine Finset.sum_le_sum fun j _ => ?_
      exact Finset.single_le_sum (f := fun q : Fin d => ‖X j q‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hunitary_frob : ∀ X : Matrix (Fin d) (Fin d) ℂ, frobNormSq (Vᴴ * X * U) = frobNormSq X := fun X => by
      have hV : frobNormSq (Vᴴ * X) = frobNormSq X := by
        rw [frobNormSq_eq_trace_re, frobNormSq_eq_trace_re, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, hVr, Matrix.one_mul]
      have hU : frobNormSq ((Vᴴ * X) * U) = frobNormSq (Vᴴ * X) := by
        rw [frobNormSq_eq_trace_re, frobNormSq_eq_trace_re]
        have htr : ((Vᴴ * X * U)ᴴ * (Vᴴ * X * U)).trace = ((Vᴴ * X)ᴴ * (Vᴴ * X)).trace := by
          calc ((Vᴴ * X * U)ᴴ * (Vᴴ * X * U)).trace
              = ((Vᴴ * X * U) * (Vᴴ * X * U)ᴴ).trace := Matrix.trace_mul_comm _ _
            _ = (Vᴴ * X * (U * Uᴴ) * (Vᴴ * X)ᴴ).trace := by
                  rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
            _ = ((Vᴴ * X) * (Vᴴ * X)ᴴ).trace := by rw [hUr, Matrix.mul_one]
            _ = ((Vᴴ * X)ᴴ * (Vᴴ * X)).trace := Matrix.trace_mul_comm _ _
        rw [htr]
      exact hU.trans hV
    have hsum_ab : ∑ j : Fin d, (a j ^ 2 + b j ^ 2) ≤ frobNormSq A + frobNormSq C := by
      rw [Finset.sum_add_distrib]
      exact add_le_add ((hdiag_le A').trans_eq (hunitary_frob A)) ((hdiag_le C').trans_eq (hunitary_frob C))
    refine ⟨a, b, fun _ => norm_nonneg _, fun _ => norm_nonneg _, hsum_ab, fun s hs => ?_⟩
    -- Compute `F_z` explicitly from the upper-triangular diagonal entries `A' j j, C' j j`!
    let ω : ℂ := V.det * Uᴴ.det
    have hω_norm : ‖ω‖ = 1 := by
      have hV1 : ‖V.det‖ = 1 := by
        have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => ‖M.det‖) hVl
        rw [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, Complex.star_def, Complex.norm_conj,
          Matrix.det_one, norm_one] at h
        nlinarith [norm_nonneg V.det]
      have hU1 : ‖Uᴴ.det‖ = 1 := by
        have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => ‖M.det‖) hUl
        rw [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, Complex.star_def, Complex.norm_conj,
          Matrix.det_one, norm_one] at h
        rw [Matrix.det_conjTranspose, Complex.star_def, Complex.norm_conj]
        nlinarith [norm_nonneg U.det]
      rw [show ω = V.det * Uᴴ.det from rfl, norm_mul, hV1, hU1, mul_one]
    have hdet_factor : ∀ u : ℂ, (C + u • A).det = ω * ∏ j : Fin d, (C' j j + u * A' j j) := by
      intro u
      have hmat : C + u • A = V * (C' + u • A') * Uᴴ := by
        dsimp only [A', C']
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        have h1 : V * (Vᴴ * C * U) * Uᴴ = C := by
          calc V * (Vᴴ * C * U) * Uᴴ = (V * Vᴴ) * C * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
            _ = C := by rw [hVr, hUr, Matrix.one_mul, Matrix.mul_one]
        have h2 : V * (Vᴴ * A * U) * Uᴴ = A := by
          calc V * (Vᴴ * A * U) * Uᴴ = (V * Vᴴ) * A * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
            _ = A := by rw [hVr, hUr, Matrix.one_mul, Matrix.mul_one]
        rw [h1, h2]
      have htri : (C' + u • A').BlockTriangular id := fun r c hcr => by
        dsimp only [A', C']
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hC_tri r c hcr, hA_tri r c hcr,
          mul_zero, add_zero]
      rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_of_isUpperTriangular htri]
      have hdiag : ∀ j : Fin d, (C' + u • A') j j = C' j j + u * A' j j := fun j => by simp
      simp_rw [hdiag]
      dsimp only [ω]; ring
    -- Therefore `F_z` equals the polynomial `C (ω^N) * ∏ j, (C (C' j j ^ N) - C ((-A' j j)^N) * X^N)`!
    let G_z : Polynomial ℂ :=
      Polynomial.C (ω ^ N) *
        ∏ j : Fin d, (Polynomial.C (C' j j ^ N) - Polynomial.C ((-A' j j) ^ N) * Polynomial.X ^ N)
    have hFz_eq_Gz : F_z = G_z := Polynomial.funext fun t => by
      rw [hFz_eval t]
      simp_rw [hdet_factor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.prod_comm]
      have hinner : ∀ j : Fin d, ∏ r : Fin N, (C' j j + rootOfUnity N (r.1 : ℤ) * t * A' j j) =
          C' j j ^ N - (-A' j j) ^ N * t ^ N := fun j => by
        have hrew : ∀ r : Fin N, C' j j + rootOfUnity N (r.1 : ℤ) * t * A' j j =
            C' j j + (t * A' j j) * rootOfUnity N (r.1 : ℤ) := fun r => by ring
        simp_rw [hrew]
        rw [prod_add_mul_rootOfUnity (by omega : 0 < N)]
        have : (-(t * A' j j)) ^ N = (-A' j j) ^ N * t ^ N := by rw [← mul_pow]; congr 1; ring
        rw [this]
      simp_rw [hinner]
      dsimp only [G_z]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by
        simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    -- Expand `G_z` by `Fintype.prod_add` and pick `S` of card `s` maximizing `∏_{j∈S} a j * ∏_{j∉S} b j`!
    have hGz_coeff : G_z.coeff (N * s) =
        ω ^ N * ∑ S ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun S => S.card = s),
          (∏ j ∈ S, (-((-A' j j) ^ N))) * (∏ j ∈ Sᶜ, (C' j j ^ N)) := by
      dsimp only [G_z]
      rw [Polynomial.coeff_C_mul]
      congr 1
      have hrew_prod : ∏ j : Fin d, (Polynomial.C (C' j j ^ N) - Polynomial.C ((-A' j j) ^ N) * Polynomial.X ^ N) =
          ∑ S : Finset (Fin d),
            Polynomial.C ((∏ j ∈ S, (-((-A' j j) ^ N))) * (∏ j ∈ Sᶜ, (C' j j ^ N))) *
              Polynomial.X ^ (N * S.card) := by
        have hsub : ∀ j : Fin d,
            Polynomial.C (C' j j ^ N) - Polynomial.C ((-A' j j) ^ N) * Polynomial.X ^ N =
              Polynomial.C (-((-A' j j) ^ N)) * Polynomial.X ^ N + Polynomial.C (C' j j ^ N) := fun j => by
          rw [map_neg, neg_mul, sub_eq_add_neg, add_comm]
        simp_rw [hsub]
        rw [Fintype.prod_add]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod, Finset.prod_const, ← pow_mul, map_mul]
        ring
      rw [hrew_prod]
      rw [poly_finset_sum_coeff Finset.univ (fun S : Finset (Fin d) =>
        Polynomial.C ((∏ j ∈ S, -(-A' j j) ^ N) * ∏ j ∈ Sᶜ, C' j j ^ N) * Polynomial.X ^ (N * S.card)) (N * s),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Polynomial.coeff_C_mul_X_pow]
      have hiff : N * s = N * S.card ↔ S.card = s := by
        constructor <;> intro h
        · exact (Nat.eq_of_mul_eq_mul_left (by omega : 0 < N) h).symm
        · rw [h]
      by_cases hc : S.card = s
      · rw [if_pos (hiff.mpr hc), if_pos hc]
      · rw [if_neg (mt hiff.mp hc), if_neg hc]
    -- Choose `S₀` maximizing `(∏ j ∈ S, a j) * (∏ j ∈ Sᶜ, b j)` over `{S | S.card = s}`!
    let fam : Finset (Finset (Fin d)) := Finset.univ.filter (fun S => S.card = s)
    have hfam_ne : fam.Nonempty := by
      obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (show s ≤ (Finset.univ : Finset (Fin d)).card by simpa using hs)
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩
    obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := fam.exists_max_image (fun S => (∏ j ∈ S, a j) * (∏ j ∈ Sᶜ, b j)) hfam_ne
    have hfam_card : fam.card = Nat.choose d s := by
      have : fam = Finset.powersetCard s (Finset.univ : Finset (Fin d)) := by
        ext S; simp [fam, Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    refine ⟨S₀, (Finset.mem_filter.mp hS₀_mem).2, ?_⟩
    rw [hFz_coeff s, hFz_eq_Gz, hGz_coeff, norm_mul, norm_pow, hω_norm, one_pow, one_mul]
    calc ‖∑ S ∈ fam, (∏ j ∈ S, -((-A' j j) ^ N)) * ∏ j ∈ Sᶜ, C' j j ^ N‖
        ≤ ∑ S ∈ fam, ‖(∏ j ∈ S, -((-A' j j) ^ N)) * ∏ j ∈ Sᶜ, C' j j ^ N‖ := norm_sum_le _ _
      _ ≤ ∑ _S ∈ fam, ((∏ j ∈ S₀, a j) * (∏ j ∈ S₀ᶜ, b j)) ^ N := by
            refine Finset.sum_le_sum fun S hS => ?_
            rw [norm_mul, norm_prod, norm_prod]
            simp_rw [norm_neg, norm_pow, norm_neg]
            have heq : (∏ j ∈ S, a j ^ N) * (∏ j ∈ Sᶜ, b j ^ N) = ((∏ j ∈ S, a j) * (∏ j ∈ Sᶜ, b j)) ^ N := by
              rw [mul_pow, Finset.prod_pow, Finset.prod_pow]
            change (∏ j ∈ S, a j ^ N) * (∏ j ∈ Sᶜ, b j ^ N) ≤ _
            rw [heq]
            exact pow_le_pow_left₀ (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (hS₀_max S hS) N
      _ = (Nat.choose d s : ℝ) * ((∏ j ∈ S₀, a j) * (∏ j ∈ S₀ᶜ, b j)) ^ N := by
            rw [Finset.sum_const, hfam_card, nsmul_eq_mul]

/-- Subadditivity of `rpow (1 / N)` for `N ≥ 1` and `x, y ≥ 0`:
`(x + y) ^ (1 / N) ≤ x ^ (1 / N) + y ^ (1 / N)`. -/
lemma add_rpow_inv_nat_le {N : ℕ} (hN : 1 ≤ N) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ ((1 : ℝ) / (N : ℝ)) ≤ x ^ ((1 : ℝ) / (N : ℝ)) + y ^ ((1 : ℝ) / (N : ℝ)) := by
  have hpow : ∀ (n : ℕ), 1 ≤ n → ∀ (u v : ℝ), 0 ≤ u → 0 ≤ v → u ^ n + v ^ n ≤ (u + v) ^ n := by
    intro n hn u v hu hv
    induction n with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · have ih' := ih (by omega)
        have huN : 0 ≤ u ^ (k + 1) := pow_nonneg hu _
        have hvN : 0 ≤ v ^ (k + 1) := pow_nonneg hv _
        have hmul := mul_le_mul_of_nonneg_right ih' (add_nonneg hu hv)
        rw [← pow_succ] at hmul
        nlinarith [pow_succ u (k + 1), pow_succ v (k + 1)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : x ^ ((1 : ℝ) / (N : ℝ)) + y ^ ((1 : ℝ) / (N : ℝ)) ≥ 0 :=
    add_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)
  refine le_of_pow_le_pow_left₀ (by omega : N ≠ 0) h2 ?_
  rw [← Real.rpow_natCast _ N, ← Real.rpow_mul (by linarith), one_div_mul_cancel hN_pos.ne', Real.rpow_one]
  have hxu : (x ^ ((1 : ℝ) / (N : ℝ))) ^ N = x := by
    rw [← Real.rpow_natCast _ N, ← Real.rpow_mul hx, one_div_mul_cancel hN_pos.ne', Real.rpow_one]
  have hyv : (y ^ ((1 : ℝ) / (N : ℝ))) ^ N = y := by
    rw [← Real.rpow_natCast _ N, ← Real.rpow_mul hy, one_div_mul_cancel hN_pos.ne', Real.rpow_one]
  calc x + y = (x ^ ((1 : ℝ) / (N : ℝ))) ^ N + (y ^ ((1 : ℝ) / (N : ℝ))) ^ N := by rw [hxu, hyv]
    _ ≤ (x ^ ((1 : ℝ) / (N : ℝ)) + y ^ ((1 : ℝ) / (N : ℝ))) ^ N :=
        hpow N hN _ _ (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)

set_option maxHeartbeats 800000 in
/-- **Theorem D (Part 1 — Pairwise product bound)**:
for any complex tuple `B : Fin m → Matrix (Fin d) (Fin d) ℂ` (`d ≥ 1`) and any two distinct
exposed vertices `α ≠ β` of `detPencilPoly B`,
`‖c_α‖ * ‖c_β‖ ≤ (1 / 2) ^ (l1HalfDist α β) * (avgFrobEnergy B) ^ d`. -/
theorem det_pencil_vertex_prod_le {d m : ℕ} (hd : 1 ≤ d)
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    {α β : Fin m →₀ ℕ} (hα : IsExposedVertex (detPencilPoly B) α)
    (hβ : IsExposedVertex (detPencilPoly B) β) (hne : α ≠ β) :
    ‖(detPencilPoly B).coeff α‖ * ‖(detPencilPoly B).coeff β‖ ≤
      (1 / 2 : ℝ) ^ (l1HalfDist α β) * (avgFrobEnergy B) ^ d := by
  classical
  let P := detPencilPoly B
  have hα_deg : ∑ i : Fin m, α i = d := detPencilPoly_degree_eq B (MvPolynomial.mem_support_iff.mpr hα.1)
  have hβ_deg : ∑ i : Fin m, β i = d := detPencilPoly_degree_eq B (MvPolynomial.mem_support_iff.mpr hβ.1)
  let J : Finset (Fin m) := Finset.univ.filter (fun i => β i < α i)
  let k : ℕ := degOnSet J α
  let ℓ : ℕ := degOnSet J β
  have hk_le : k ≤ d := by
    rw [← hα_deg]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hℓ_le : ℓ ≤ d := by
    rw [← hβ_deg]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  -- Show `ℓ < k` and `l1HalfDist α β = ((k - ℓ : ℕ) : ℝ)`!
  have hdiff_eq : (∑ i ∈ J, ((α i : ℝ) - (β i : ℝ))) = ∑ i ∈ Jᶜ, ((β i : ℝ) - (α i : ℝ)) := by
    have h0 : ∑ i : Fin m, ((α i : ℝ) - (β i : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hα_deg, hβ_deg, sub_self]
    have hsplit : ∑ i : Fin m, ((α i : ℝ) - (β i : ℝ)) =
        (∑ i ∈ J, ((α i : ℝ) - (β i : ℝ))) + ∑ i ∈ Jᶜ, ((α i : ℝ) - (β i : ℝ)) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hneg : ∑ i ∈ Jᶜ, ((β i : ℝ) - (α i : ℝ)) = -∑ i ∈ Jᶜ, ((α i : ℝ) - (β i : ℝ)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hk_gt_ℓ : ℓ < k := by
    by_contra hle; push Not at hle
    have hJ_empty : J = ∅ := by
      by_contra hneJ
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hneJ
      have hlt0 : β i₀ < α i₀ := (Finset.mem_filter.mp hi₀).2
      have hsum_lt : ∑ i ∈ J, β i < ∑ i ∈ J, α i :=
        Finset.sum_lt_sum (fun i hi => (Finset.mem_filter.mp hi).2.le) ⟨i₀, hi₀, hlt0⟩
      exact absurd hsum_lt (not_lt.mpr hle)
    have hle_all : ∀ i : Fin m, α i ≤ β i := fun i => by
      by_contra hgt; push Not at hgt
      have hi : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
      rw [hJ_empty] at hi; exact Finset.notMem_empty i hi
    apply hne
    ext i
    by_contra hnei
    have hlti : α i < β i := lt_of_le_of_ne (hle_all i) hnei
    have hsum_lt : ∑ j : Fin m, α j < ∑ j : Fin m, β j :=
      Finset.sum_lt_sum (fun j _ => hle_all j) ⟨i, Finset.mem_univ i, hlti⟩
    omega
  have hl1_eq : l1HalfDist α β = ((k - ℓ : ℕ) : ℝ) := by
    unfold l1HalfDist
    have hsplit : ∑ i : Fin m, |(α i : ℝ) - (β i : ℝ)| =
        (∑ i ∈ J, |(α i : ℝ) - (β i : ℝ)|) + ∑ i ∈ Jᶜ, |(α i : ℝ) - (β i : ℝ)| := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hpos_J : ∑ i ∈ J, |(α i : ℝ) - (β i : ℝ)| = ∑ i ∈ J, ((α i : ℝ) - (β i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => abs_of_pos (by
        have : (β i : ℝ) < (α i : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hi).2
        linarith)
    have hneg_Jc : ∑ i ∈ Jᶜ, |(α i : ℝ) - (β i : ℝ)| = ∑ i ∈ Jᶜ, ((β i : ℝ) - (α i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        have hnot : ¬ (β i < α i) := by
          intro h; exact Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have hle : (α i : ℝ) ≤ (β i : ℝ) := by exact_mod_cast (not_lt.mp hnot)
        rw [abs_of_nonpos (by linarith)]; ring
    rw [hsplit, hpos_J, hneg_Jc, ← hdiff_eq, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
      Nat.cast_sub hk_gt_ℓ.le]
    dsimp only [k, ℓ, degOnSet]; ring
  rw [hl1_eq, Real.rpow_natCast]
  -- Show `H = avgFrobEnergy B > 0` (otherwise all `B i = 0`, contradicting `P.coeff α ≠ 0` since `d ≥ 1`)!
  let H : ℝ := avgFrobEnergy B
  have hH_pos : 0 < H := by
    by_contra hle; push Not at hle
    have hH0 : H = 0 := le_antisymm hle (avgFrobEnergy_nonneg B)
    have hsum0 : ∑ i : Fin m, frobNormSq (B i) = 0 := by
      dsimp only [H, avgFrobEnergy] at hH0
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact (div_eq_zero_iff.mp hH0).resolve_right hd_ne
    have hB0 : ∀ i : Fin m, B i = 0 := fun i => by
      have hf0 : frobNormSq (B i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => frobNormSq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      ext p q
      have hp0 : ∑ q' : Fin d, ‖B i p q'‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hf0 p (Finset.mem_univ p)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hp0 q (Finset.mem_univ q)))
    have hP0 : detPencilPoly B = 0 := by
      unfold detPencilPoly
      have hmat0 : (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) •
          (B i).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin m) ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => by rw [hB0 i]; simp
      rw [hmat0]
      have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
      exact Matrix.det_zero
    exact hα.1 (by rw [hP0]; simp)
  have hcα_pos : 0 < ‖P.coeff α‖ := norm_pos_iff.mpr hα.1
  have hcβ_pos : 0 < ‖P.coeff β‖ := norm_pos_iff.mpr hβ.1
  have hC_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k - ℓ) := by positivity
  -- Prove the log inequality `log (‖c_α‖ * ‖c_β‖) ≤ log ((1/2)^(k-ℓ) * H^d)` via `le_of_forall_pos_le_add`!
  suffices hlog : Real.log (‖P.coeff α‖ * ‖P.coeff β‖) ≤
      Real.log ((1 / 2 : ℝ) ^ (k - ℓ) * H ^ d) by
    have h1 := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (mul_pos hcα_pos hcβ_pos), Real.exp_log (mul_pos hC_pos (pow_pos hH_pos d))] at h1
  refine le_of_forall_pos_le_add fun η hη => ?_
  -- Step 1: Choose `N ≥ 1` so `(log (C(d,k)) + log (C(d,ℓ))) / N ≤ η / 4`!
  let Bk : ℝ := (Nat.choose d k : ℝ)
  let Bℓ : ℝ := (Nat.choose d ℓ : ℝ)
  have hBk_ge1 : (1 : ℝ) ≤ Bk := show (1 : ℝ) ≤ (Nat.choose d k : ℝ) from by
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hk_le)
  have hBℓ_ge1 : (1 : ℝ) ≤ Bℓ := show (1 : ℝ) ≤ (Nat.choose d ℓ : ℝ) from by
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hℓ_le)
  have hBk_pos : 0 < Bk := by linarith
  have hBℓ_pos : 0 < Bℓ := by linarith
  let numN : ℝ := Real.log Bk + Real.log Bℓ
  have hnumN_nn : 0 ≤ numN := add_nonneg (Real.log_nonneg hBk_ge1) (Real.log_nonneg hBℓ_ge1)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (4 * numN / η))
  have hN_ge1 : 1 ≤ N := by
    have h1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast h1.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_err : numN / (N : ℝ) ≤ η / 4 := by
    have h1 : 4 * numN / η < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    rw [div_le_iff₀ hN_pos]
    have h2 := (div_lt_iff₀ hη).mp h1
    linarith
  -- Step 2: Uniform upper bound `H_max` on `h(z)` over `‖z i‖ = 1`!
  let Rsum : ℝ := ∑ i : Fin m, Real.sqrt (frobNormSq (B i))
  have hRsum_nn : 0 ≤ Rsum := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  let H_max : ℝ := 2 * (Rsum ^ 2 + 1) / (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_max_pos : 0 < H_max := by positivity
  have hh_le_max : ∀ z : Fin m → ℂ, (∀ i, ‖z i‖ = 1) →
      (frobNormSq (∑ i ∈ J, z i • B i) + frobNormSq (∑ i ∈ Jᶜ, z i • B i)) / (d : ℝ) ≤ H_max := by
    intro z hz
    have hfrob_sub : ∀ T : Finset (Fin m), frobNormSq (∑ i ∈ T, z i • B i) ≤ Rsum ^ 2 := fun T => by
      -- By triangle inequality on Frobenius norm: `‖∑_{i∈T} z_i B_i‖_F ≤ ∑_{i∈T} ‖B_i‖_F ≤ Rsum`!
      have htri_entry : ∀ p q : Fin d, ‖(∑ i ∈ T, z i • B i) p q‖ ≤ ∑ i ∈ T, ‖B i p q‖ := fun p q => by
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [norm_mul, hz i, one_mul])
      have hsq : frobNormSq (∑ i ∈ T, z i • B i) ≤
          ∑ i ∈ T, ∑ j ∈ T, Real.sqrt (frobNormSq (B i)) * Real.sqrt (frobNormSq (B j)) := by
        unfold frobNormSq
        have h1 : ∑ p : Fin d, ∑ q : Fin d, ‖(∑ i ∈ T, z i • B i) p q‖ ^ 2 ≤
            ∑ p : Fin d, ∑ q : Fin d, (∑ i ∈ T, ‖B i p q‖) ^ 2 :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
            pow_le_pow_left₀ (norm_nonneg _) (htri_entry p q) 2
        have h2 : ∑ p : Fin d, ∑ q : Fin d, (∑ i ∈ T, ‖B i p q‖) ^ 2 =
            ∑ i ∈ T, ∑ j ∈ T, ∑ p : Fin d, ∑ q : Fin d, ‖B i p q‖ * ‖B j p q‖ := by
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
          rw [← Fintype.sum_prod_type (f := fun pq : Fin d × Fin d =>
            ∑ i ∈ T, ∑ j ∈ T, ‖B i pq.1 pq.2‖ * ‖B j pq.1 pq.2‖)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Fintype.sum_prod_type _
        have h3 : ∀ i ∈ T, ∀ j ∈ T, ∑ p : Fin d, ∑ q : Fin d, ‖B i p q‖ * ‖B j p q‖ ≤
            Real.sqrt (frobNormSq (B i)) * Real.sqrt (frobNormSq (B j)) := fun i _ j _ => by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
            (fun pq => ‖B i pq.1 pq.2‖) (fun pq => ‖B j pq.1 pq.2‖)
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hcs
          have hnn : 0 ≤ ∑ p : Fin d, ∑ q : Fin d, ‖B i p q‖ * ‖B j p q‖ :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
          have hsq_le : (∑ p : Fin d, ∑ q : Fin d, ‖B i p q‖ * ‖B j p q‖) ^ 2 ≤
              (Real.sqrt (frobNormSq (B i)) * Real.sqrt (frobNormSq (B j))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _)]
            exact hcs
          exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hsq_le
        exact h1.trans (h2.trans_le (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h3 i hi j hj))
      calc frobNormSq (∑ i ∈ T, z i • B i)
          ≤ (∑ i ∈ T, Real.sqrt (frobNormSq (B i))) ^ 2 := by
              rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; exact hsq
        _ ≤ Rsum ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
              (Finset.sum_le_univ_sum_of_nonneg fun _ => Real.sqrt_nonneg _) 2
    dsimp only [H_max]
    exact div_le_div_of_nonneg_right (by linarith [hfrob_sub J, hfrob_sub Jᶜ]) hd_pos.le
  -- Step 3: Choose `ε > 0` so small that the regularization shift `τ` satisfies `d * log (H + τ) ≤ d * log H + η / 4`!
  let R_max : ℝ := H_max ^ ((d : ℝ) / 2)
  have hR_max_pos : 0 < R_max := Real.rpow_pos_of_pos hH_max_pos _
  let K_reg : ℝ := Bk * R_max ^ N + Bℓ * R_max ^ N + 1
  have hK_reg_pos : 0 < K_reg := by positivity
  let τ_target : ℝ := H * (Real.exp (η / (4 * (d : ℝ))) - 1)
  have hτ_pos : 0 < τ_target := mul_pos hH_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  let C_half : ℝ := (1 / 2 : ℝ) ^ (k - ℓ)
  let δ_target : ℝ := C_half * τ_target ^ d
  have hδ_pos : 0 < δ_target := mul_pos hC_pos (pow_pos hτ_pos d)
  let ε : ℝ := min 1 (δ_target ^ N * (Bk * Bℓ) / K_reg)
  have hε_pos : 0 < ε := lt_min one_pos (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_δ : (ε * K_reg / (Bk * Bℓ)) ^ ((1 : ℝ) / (N : ℝ)) ≤ δ_target := by
    have h1 : ε * K_reg / (Bk * Bℓ) ≤ δ_target ^ N := by
      have hle := min_le_right 1 (δ_target ^ N * (Bk * Bℓ) / K_reg)
      rw [div_le_iff₀ (mul_pos hBk_pos hBℓ_pos)]
      have h2 := mul_le_mul_of_nonneg_right hle hK_reg_pos.le
      rwa [div_mul_cancel₀ _ hK_reg_pos.ne'] at h2
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ))
    rwa [← Real.rpow_natCast δ_target N, ← Real.rpow_mul hδ_pos.le,
      mul_one_div_cancel hN_pos.ne', Real.rpow_one] at h2
  -- Step 4: Apply `finite_grid_vertex_jensen` to `G_{N, k}` and `G_{N, ℓ}` with this `ε > 0`!
  let Gk := cyclicSlicePoly P J N k
  let Gℓ := cyclicSlicePoly P J N ℓ
  have hv_k := cyclicSlicePoly_vertex (J := J) hα hN_ge1
  have hv_ℓ := cyclicSlicePoly_vertex (J := J) hβ hN_ge1
  obtain ⟨Lk, Mk, hMk_ge1, hgrid_k⟩ := finite_grid_vertex_jensen Gk hv_k.1 hε_pos
  obtain ⟨Lℓ, Mℓ, hMℓ_ge1, hgrid_ℓ⟩ := finite_grid_vertex_jensen Gℓ hv_ℓ.1 hε_pos
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (max 2 (max Mk Mℓ) : ℝ)
    (4 * ((Lk + Lℓ : ℕ) : ℝ) * Real.log 2 / ((N : ℝ) * η)))
  have hM_ge2 : 2 ≤ M := by
    have h1 : (2 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hM_gt
    exact_mod_cast h1.le
  have hM_ge_Mk : Mk ≤ M := by
    have h1 : (Mk : ℝ) < (M : ℝ) := lt_of_le_of_lt
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hM_gt
    exact_mod_cast h1.le
  have hM_ge_Mℓ : Mℓ ≤ M := by
    have h1 : (Mℓ : ℝ) < (M : ℝ) := lt_of_le_of_lt
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hM_gt
    exact_mod_cast h1.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_err : ((Lk : ℝ) * Real.log 2 / (M : ℝ) + (Lℓ : ℝ) * Real.log 2 / (M : ℝ)) / (N : ℝ) ≤ η / 4 := by
    have h1 : 4 * ((Lk + Lℓ : ℕ) : ℝ) * Real.log 2 / ((N : ℝ) * η) < (M : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hM_gt
    have h2 := (div_lt_iff₀ (mul_pos hN_pos hη)).mp h1
    have hrew : ((Lk : ℝ) * Real.log 2 / (M : ℝ) + (Lℓ : ℝ) * Real.log 2 / (M : ℝ)) / (N : ℝ) =
        ((Lk + Lℓ : ℕ) : ℝ) * Real.log 2 / ((M : ℝ) * (N : ℝ)) := by
      push_cast; field_simp [hM_pos.ne', hN_pos.ne']
    rw [hrew, div_le_iff₀ (mul_pos hM_pos hN_pos)]
    linarith
  -- Step 5: Pointwise bound at every grid point `g : Fin m → Fin M`!
  let z_grid : (Fin m → Fin M) → (Fin m → ℂ) := fun g i => rootOfUnity M (g i).1
  let h_grid : (Fin m → Fin M) → ℝ := fun g =>
    (frobNormSq (∑ i ∈ J, z_grid g i • B i) + frobNormSq (∑ i ∈ Jᶜ, z_grid g i • B i)) / (d : ℝ)
  have hpt_grid : ∀ g : Fin m → Fin M,
      (1 / (N : ℝ)) * (Real.log (‖MvPolynomial.eval (z_grid g) Gk‖ + ε) +
          Real.log (‖MvPolynomial.eval (z_grid g) Gℓ‖ + ε)) - numN / (N : ℝ) ≤
        Real.log C_half + (d : ℝ) * Real.log (h_grid g + τ_target) := by
    intro g
    have hzg_norm : ∀ i, ‖z_grid g i‖ = 1 := fun i => norm_rootOfUnity M (g i).1
    obtain ⟨a, b, ha, hb, hab_sum, hslice⟩ := cyclicSlicePoly_pointwise_bound hd B J hN_ge1 (z_grid g)
    obtain ⟨Sk, hSk, hGk_le⟩ := hslice k hk_le
    obtain ⟨Sℓ, hSℓ, hGℓ_le⟩ := hslice ℓ hℓ_le
    let rk : ℝ := (∏ j ∈ Sk, a j) * (∏ j ∈ Skᶜ, b j)
    let rℓ : ℝ := (∏ j ∈ Sℓ, a j) * (∏ j ∈ Sℓᶜ, b j)
    have hrk_nn : 0 ≤ rk := mul_nonneg (Finset.prod_nonneg fun _ _ => ha _) (Finset.prod_nonneg fun _ _ => hb _)
    have hrℓ_nn : 0 ≤ rℓ := mul_nonneg (Finset.prod_nonneg fun _ _ => ha _) (Finset.prod_nonneg fun _ _ => hb _)
    have hh_nn : 0 ≤ h_grid g := div_nonneg (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _)) hd_pos.le
    -- Show `rk ≤ R_max` and `rℓ ≤ R_max` via `rk^2 ≤ (∑(a^2+b^2)/d)^d ≤ H_max^d`!
    have hr_le_max : ∀ S : Finset (Fin d), (∏ j ∈ S, a j) * (∏ j ∈ Sᶜ, b j) ≤ R_max := fun S => by
      have hsq_le : ((∏ j ∈ S, a j) * (∏ j ∈ Sᶜ, b j)) ^ 2 ≤ H_max ^ d := by
        have h1 : ((∏ j ∈ S, a j) * (∏ j ∈ Sᶜ, b j)) ^ 2 ≤ ∏ j : Fin d, (a j ^ 2 + b j ^ 2) := by
          rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow,
            ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
          have hA : ∏ j ∈ S, a j ^ 2 ≤ ∏ j ∈ Finset.univ.filter (· ∈ S), (a j ^ 2 + b j ^ 2) := by
            have hf : Finset.univ.filter (· ∈ S) = S := by ext j; simp
            rw [hf]; exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ => by linarith [sq_nonneg (b j)])
          have hB : ∏ j ∈ Sᶜ, b j ^ 2 ≤ ∏ j ∈ Finset.univ.filter (· ∉ S), (a j ^ 2 + b j ^ 2) := by
            have hf : Finset.univ.filter (· ∉ S) = Sᶜ := by ext j; simp
            rw [hf]; exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ => by linarith [sq_nonneg (a j)])
          exact mul_le_mul hA hB (Finset.prod_nonneg fun _ _ => sq_nonneg _)
            (Finset.prod_nonneg fun _ _ => by positivity)
        have h2 := prod_le_avg_pow hd (fun j => a j ^ 2 + b j ^ 2) (fun j => by positivity)
        have h3 : (∑ j : Fin d, (a j ^ 2 + b j ^ 2)) / (d : ℝ) ≤ H_max :=
          (div_le_div_of_nonneg_right hab_sum hd_pos.le).trans (hh_le_max (z_grid g) hzg_norm)
        exact h1.trans (h2.trans (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hd_pos.le) h3 d))
      have hR_sq : R_max ^ 2 = H_max ^ d := by
        dsimp only [R_max]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hH_max_pos.le]
        push_cast
        rw [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
      exact le_of_pow_le_pow_left₀ two_ne_zero hR_max_pos.le (hsq_le.trans_eq hR_sq.symm)
    have hrk_max : rk ≤ R_max := hr_le_max Sk
    have hrℓ_max : rℓ ≤ R_max := hr_le_max Sℓ
    have hbin := (binary_subset_bounds hd a b ha hb (S₁ := Sk) (S₂ := Sℓ) (by rw [hSk, hSℓ]; omega)).1
    rw [hSk, hSℓ] at hbin
    have hnatAbs : Int.natAbs ((k : ℤ) - (ℓ : ℤ)) = k - ℓ := by omega
    rw [hnatAbs] at hbin
    have hrk_rℓ : rk * rℓ ≤ C_half * (h_grid g) ^ d := by
      have havg_le : (∑ j : Fin d, (a j ^ 2 + b j ^ 2)) / (d : ℝ) ≤ h_grid g :=
        div_le_div_of_nonneg_right hab_sum hd_pos.le
      exact hbin.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hd_pos.le) havg_le d) hC_pos.le)
    -- Bound `((‖eval Gk‖ + ε) * (‖eval Gℓ‖ + ε) / (Bk * Bℓ)) ^ (1/N)`!
    have hprod_eps : ((‖MvPolynomial.eval (z_grid g) Gk‖ + ε) *
        (‖MvPolynomial.eval (z_grid g) Gℓ‖ + ε) / (Bk * Bℓ)) ^ ((1 : ℝ) / (N : ℝ)) ≤
        C_half * (h_grid g + τ_target) ^ d := by
      have h1 : (‖MvPolynomial.eval (z_grid g) Gk‖ + ε) * (‖MvPolynomial.eval (z_grid g) Gℓ‖ + ε) ≤
          (Bk * Bℓ) * (rk * rℓ) ^ N + ε * K_reg := by
        have hmul := mul_le_mul (add_le_add_right hGk_le ε) (add_le_add_right hGℓ_le ε)
          (by positivity) (by positivity)
        have hpow_k : rk ^ N ≤ R_max ^ N := pow_le_pow_left₀ hrk_nn hrk_max N
        have hpow_ℓ : rℓ ^ N ≤ R_max ^ N := pow_le_pow_left₀ hrℓ_nn hrℓ_max N
        have hextra : ε * (Bk * rk ^ N + Bℓ * rℓ ^ N + ε) ≤ ε * K_reg :=
          mul_le_mul_of_nonneg_left (by dsimp only [K_reg]; nlinarith) hε_pos.le
        have hid : (Bk * rk ^ N + ε) * (Bℓ * rℓ ^ N + ε) =
            (Bk * Bℓ) * (rk * rℓ) ^ N + ε * (Bk * rk ^ N + Bℓ * rℓ ^ N + ε) := by
          rw [mul_pow]; ring
        linarith
      have h2 : (‖MvPolynomial.eval (z_grid g) Gk‖ + ε) * (‖MvPolynomial.eval (z_grid g) Gℓ‖ + ε) / (Bk * Bℓ) ≤
          (rk * rℓ) ^ N + ε * K_reg / (Bk * Bℓ) := by
        rw [div_le_iff₀ (mul_pos hBk_pos hBℓ_pos)]
        have hrew : ((rk * rℓ) ^ N + ε * K_reg / (Bk * Bℓ)) * (Bk * Bℓ) =
            (Bk * Bℓ) * (rk * rℓ) ^ N + ε * K_reg := by
          rw [add_mul, div_mul_cancel₀ _ (mul_pos hBk_pos hBℓ_pos).ne']; ring
        rw [hrew]; exact h1
      have h3 := (Real.rpow_le_rpow (by positivity) h2 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ))).trans
        (add_rpow_inv_nat_le hN_ge1 (pow_nonneg (mul_nonneg hrk_nn hrℓ_nn) N) (by positivity))
      have hcancel : ((rk * rℓ) ^ N) ^ ((1 : ℝ) / (N : ℝ)) = rk * rℓ := by
        rw [← Real.rpow_natCast _ N, ← Real.rpow_mul (mul_nonneg hrk_nn hrℓ_nn),
          mul_one_div_cancel hN_pos.ne', Real.rpow_one]
      rw [hcancel] at h3
      have h4 : C_half * (h_grid g) ^ d + δ_target ≤ C_half * (h_grid g + τ_target) ^ d := by
        dsimp only [δ_target]
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (pow_add_pow_le_add_pow hd hh_nn hτ_pos.le) hC_pos.le
      exact h3.trans ((add_le_add hrk_rℓ hε_δ).trans h4)
    have hnum_k_pos : 0 < ‖MvPolynomial.eval (z_grid g) Gk‖ + ε := add_pos_of_nonneg_of_pos (norm_nonneg _) hε_pos
    have hnum_ℓ_pos : 0 < ‖MvPolynomial.eval (z_grid g) Gℓ‖ + ε := add_pos_of_nonneg_of_pos (norm_nonneg _) hε_pos
    have hquot_pos : 0 < (‖MvPolynomial.eval (z_grid g) Gk‖ + ε) * (‖MvPolynomial.eval (z_grid g) Gℓ‖ + ε) / (Bk * Bℓ) :=
      div_pos (mul_pos hnum_k_pos hnum_ℓ_pos) (mul_pos hBk_pos hBℓ_pos)
    have hlog_pt := Real.log_le_log (Real.rpow_pos_of_pos hquot_pos _) hprod_eps
    rw [Real.log_rpow hquot_pos, Real.log_div (mul_pos hnum_k_pos hnum_ℓ_pos).ne' (mul_pos hBk_pos hBℓ_pos).ne',
      Real.log_mul hnum_k_pos.ne' hnum_ℓ_pos.ne', Real.log_mul hBk_pos.ne' hBℓ_pos.ne',
      Real.log_mul hC_pos.ne' (pow_pos (add_pos_of_nonneg_of_pos hh_nn hτ_pos) d).ne',
      Real.log_pow, Real.log_pow] at hlog_pt
    dsimp only [numN, C_half]
    rw [Real.log_pow]
    have hrew_pt : (1 / (N : ℝ)) * (Real.log (‖MvPolynomial.eval (z_grid g) Gk‖ + ε) +
        Real.log (‖MvPolynomial.eval (z_grid g) Gℓ‖ + ε) - (Real.log Bk + Real.log Bℓ)) =
        (1 / (N : ℝ)) * (Real.log (‖MvPolynomial.eval (z_grid g) Gk‖ + ε) +
          Real.log (‖MvPolynomial.eval (z_grid g) Gℓ‖ + ε)) - (Real.log Bk + Real.log Bℓ) / (N : ℝ) := by
      ring
    rw [hrew_pt] at hlog_pt
    exact hlog_pt
  -- Step 6: Average `hpt_grid` over `g : Fin m → Fin M`, apply `hgrid_k`, `hgrid_ℓ`, and Jensen `weighted_jensen_log`!
  have havg_pt := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m → Fin M))) fun g _ => hpt_grid g
  have hMm_pos : (0 : ℝ) < (M : ℝ) ^ m := pow_pos hM_pos m
  have hcard_grid : ((Finset.univ : Finset (Fin m → Fin M)).card : ℝ) = (M : ℝ) ^ m := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have hdiv_pt := mul_le_mul_of_nonneg_left havg_pt (inv_nonneg.mpr hMm_pos.le)
  -- Simplify LHS average using `hgrid_k M hM_ge_Mk` and `hgrid_ℓ M hM_ge_Mℓ`:
  have hgk := hgrid_k M hM_ge_Mk
  have hgℓ := hgrid_ℓ M hM_ge_Mℓ
  rw [hv_k.2, Real.log_pow] at hgk
  rw [hv_ℓ.2, Real.log_pow] at hgℓ
  have hLHS_ge : Real.log (‖P.coeff α‖ * ‖P.coeff β‖) -
      ((Lk : ℝ) * Real.log 2 / (M : ℝ) + (Lℓ : ℝ) * Real.log 2 / (M : ℝ)) / (N : ℝ) -
      numN / (N : ℝ) ≤
      ((M : ℝ) ^ m)⁻¹ * ∑ g : Fin m → Fin M,
        ((1 / (N : ℝ)) * (Real.log (‖MvPolynomial.eval (z_grid g) Gk‖ + ε) +
          Real.log (‖MvPolynomial.eval (z_grid g) Gℓ‖ + ε)) - numN / (N : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_grid,
      ← Finset.mul_sum, Finset.sum_add_distrib, mul_sub, inv_mul_cancel_left₀ hMm_pos.ne']
    have hadd_g := add_le_add hgk hgℓ
    have hmul_N := mul_le_mul_of_nonneg_left hadd_g (div_nonneg zero_le_one hN_pos.le)
    rw [Real.log_mul hcα_pos.ne' hcβ_pos.ne']
    have hrew : (1 / (N : ℝ)) * ((N : ℝ) * Real.log ‖P.coeff α‖ - (Lk : ℝ) * Real.log 2 / (M : ℝ) +
        ((N : ℝ) * Real.log ‖P.coeff β‖ - (Lℓ : ℝ) * Real.log 2 / (M : ℝ))) =
        Real.log ‖P.coeff α‖ + Real.log ‖P.coeff β‖ -
          ((Lk : ℝ) * Real.log 2 / (M : ℝ) + (Lℓ : ℝ) * Real.log 2 / (M : ℝ)) / (N : ℝ) := by
      field_simp [hN_pos.ne']; ring
    have hrew_rhs : (1 / (N : ℝ)) * (1 / (M : ℝ) ^ m * ∑ g : Fin m → Fin M, Real.log (‖MvPolynomial.eval (z_grid g) Gk‖ + ε) +
        1 / (M : ℝ) ^ m * ∑ g : Fin m → Fin M, Real.log (‖MvPolynomial.eval (z_grid g) Gℓ‖ + ε)) =
        ((M : ℝ) ^ m)⁻¹ * (1 / (N : ℝ) * ((∑ g : Fin m → Fin M, Real.log (‖MvPolynomial.eval (z_grid g) Gk‖ + ε)) +
          ∑ g : Fin m → Fin M, Real.log (‖MvPolynomial.eval (z_grid g) Gℓ‖ + ε))) := by
      ring
    linarith
  -- Simplify RHS average using Jensen `am_gm_log_sum` and `grid_avg_frobNormSq`!
  have havg_h : ((M : ℝ) ^ m)⁻¹ * ∑ g : Fin m → Fin M, h_grid g = H := by
    dsimp only [h_grid, H, avgFrobEnergy]
    simp_rw [add_div]
    rw [Finset.sum_add_distrib, mul_add]
    have hdiv_pull : ∀ T : Finset (Fin m),
        ((M : ℝ) ^ m)⁻¹ * ∑ g : Fin m → Fin M, frobNormSq (∑ i ∈ T, z_grid g i • B i) / (d : ℝ) =
          (∑ i ∈ T, frobNormSq (B i)) / (d : ℝ) := fun T => by
      rw [← Finset.sum_div, ← mul_div_assoc, grid_avg_frobNormSq hM_ge2 T B]
    rw [hdiv_pull J, hdiv_pull Jᶜ, ← add_div, ← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hRHS_le : ((M : ℝ) ^ m)⁻¹ * ∑ g : Fin m → Fin M, (Real.log C_half + (d : ℝ) * Real.log (h_grid g + τ_target)) ≤
      Real.log C_half + (d : ℝ) * Real.log (H + τ_target) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_grid, ← Finset.mul_sum,
      mul_add, inv_mul_cancel_left₀ hMm_pos.ne']
    haveI : Nonempty (Fin m → Fin M) := ⟨fun _ => ⟨0, by omega⟩⟩
    have hjensen := avg_log_le_log_avg (fun g : Fin m → Fin M => h_grid g + τ_target)
      (fun g => add_pos_of_nonneg_of_pos
        (div_nonneg (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _)) hd_pos.le) hτ_pos)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at hjensen
    have hsum_τ : (1 / (M : ℝ) ^ m) * ∑ g : Fin m → Fin M, (h_grid g + τ_target) = H + τ_target := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_grid,
        one_div, mul_add, havg_h, inv_mul_cancel_left₀ hMm_pos.ne']
    rw [hsum_τ] at hjensen
    have hmul_d := mul_le_mul_of_nonneg_left hjensen hd_pos.le
    have hrew : ((M : ℝ) ^ m)⁻¹ * ((d : ℝ) * ∑ g : Fin m → Fin M, Real.log (h_grid g + τ_target)) =
        (d : ℝ) * (1 / (M : ℝ) ^ m * ∑ g : Fin m → Fin M, Real.log (h_grid g + τ_target)) := by ring
    linarith
  have hτ_log : (d : ℝ) * Real.log (H + τ_target) = (d : ℝ) * Real.log H + η / 4 := by
    have hfact : H + τ_target = H * Real.exp (η / (4 * (d : ℝ))) := by dsimp only [τ_target]; ring
    rw [hfact, Real.log_mul hH_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    field_simp [hd_pos.ne']
  have hC_log : Real.log C_half = ((k - ℓ : ℕ) : ℝ) * Real.log (1 / 2) := by
    dsimp only [C_half]; rw [Real.log_pow]
  rw [Real.log_mul hC_pos.ne' (pow_pos hH_pos d).ne', Real.log_pow, Real.log_pow]
  have hcomb : Real.log (‖P.coeff α‖ * ‖P.coeff β‖) -
      ((Lk : ℝ) * Real.log 2 / (M : ℝ) + (Lℓ : ℝ) * Real.log 2 / (M : ℝ)) / (N : ℝ) -
      numN / (N : ℝ) ≤ Real.log C_half + (d : ℝ) * Real.log (H + τ_target) :=
    hLHS_ge.trans (hdiv_pt.trans hRHS_le)
  linarith [hcomb, hτ_log, hC_log, hM_err, hN_err]

set_option maxHeartbeats 800000 in
/-- **Theorem D (Part 2 — Pairwise sum-of-squares bound)**:
for any complex tuple `B : Fin m → Matrix (Fin d) (Fin d) ℂ` (`d ≥ 1`) and any two distinct
exposed vertices `α ≠ β` of `detPencilPoly B`,
`‖c_α‖ ^ 2 + ‖c_β‖ ^ 2 ≤ (avgFrobEnergy B) ^ d`. -/
theorem det_pencil_vertex_sum_sq_le {d m : ℕ} (hd : 1 ≤ d)
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    {α β : Fin m →₀ ℕ} (hα : IsExposedVertex (detPencilPoly B) α)
    (hβ : IsExposedVertex (detPencilPoly B) β) (hne : α ≠ β) :
    ‖(detPencilPoly B).coeff α‖ ^ 2 + ‖(detPencilPoly B).coeff β‖ ^ 2 ≤
      (avgFrobEnergy B) ^ d := by
  classical
  let P := detPencilPoly B
  have hα_deg : ∑ i : Fin m, α i = d := detPencilPoly_degree_eq B (MvPolynomial.mem_support_iff.mpr hα.1)
  have hβ_deg : ∑ i : Fin m, β i = d := detPencilPoly_degree_eq B (MvPolynomial.mem_support_iff.mpr hβ.1)
  let J : Finset (Fin m) := Finset.univ.filter (fun i => β i < α i)
  let k : ℕ := degOnSet J α
  let ℓ : ℕ := degOnSet J β
  have hk_le : k ≤ d := by
    rw [← hα_deg]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hℓ_le : ℓ ≤ d := by
    rw [← hβ_deg]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hk_gt_ℓ : ℓ < k := by
    by_contra hle; push Not at hle
    have hJ_empty : J = ∅ := by
      by_contra hneJ
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hneJ
      have hlt0 : β i₀ < α i₀ := (Finset.mem_filter.mp hi₀).2
      have hsum_lt : ∑ i ∈ J, β i < ∑ i ∈ J, α i :=
        Finset.sum_lt_sum (fun i hi => (Finset.mem_filter.mp hi).2.le) ⟨i₀, hi₀, hlt0⟩
      exact absurd hsum_lt (not_lt.mpr hle)
    have hle_all : ∀ i : Fin m, α i ≤ β i := fun i => by
      by_contra hgt; push Not at hgt
      have hi : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
      rw [hJ_empty] at hi; exact Finset.notMem_empty i hi
    apply hne; ext i
    by_contra hnei
    have hlti : α i < β i := lt_of_le_of_ne (hle_all i) hnei
    have hsum_lt : ∑ j : Fin m, α j < ∑ j : Fin m, β j :=
      Finset.sum_lt_sum (fun j _ => hle_all j) ⟨i, Finset.mem_univ i, hlti⟩
    omega
  let H : ℝ := avgFrobEnergy B
  have hH_pos : 0 < H := by
    by_contra hle; push Not at hle
    have hH0 : H = 0 := le_antisymm hle (avgFrobEnergy_nonneg B)
    have hsum0 : ∑ i : Fin m, frobNormSq (B i) = 0 := by
      dsimp only [H, avgFrobEnergy] at hH0
      exact (div_eq_zero_iff.mp hH0).resolve_right (Nat.cast_ne_zero.mpr (by omega))
    have hB0 : ∀ i : Fin m, B i = 0 := fun i => by
      have hf0 : frobNormSq (B i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => frobNormSq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      ext p q
      have hp0 : ∑ q' : Fin d, ‖B i p q'‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hf0 p (Finset.mem_univ p)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hp0 q (Finset.mem_univ q)))
    have hP0 : detPencilPoly B = 0 := by
      unfold detPencilPoly
      have hmat0 : (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) •
          (B i).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin m) ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => by rw [hB0 i]; simp
      rw [hmat0]
      have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
      exact Matrix.det_zero
    exact hα.1 (by rw [hP0]; simp)
  have hcα_pos : 0 < ‖P.coeff α‖ := norm_pos_iff.mpr hα.1
  have hcβ_pos : 0 < ‖P.coeff β‖ := norm_pos_iff.mpr hβ.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  suffices hlog : Real.log (‖P.coeff α‖ ^ 2 + ‖P.coeff β‖ ^ 2) ≤ (d : ℝ) * Real.log H by
    have h1 := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by positivity), ← Real.log_pow, Real.exp_log (pow_pos hH_pos d)] at h1
    exact h1
  refine le_of_forall_pos_le_add fun η hη => ?_
  let Bk : ℝ := (Nat.choose d k : ℝ)
  let Bℓ : ℝ := (Nat.choose d ℓ : ℝ)
  have hBk_ge1 : (1 : ℝ) ≤ Bk := show (1 : ℝ) ≤ (Nat.choose d k : ℝ) from by
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hk_le)
  have hBℓ_ge1 : (1 : ℝ) ≤ Bℓ := show (1 : ℝ) ≤ (Nat.choose d ℓ : ℝ) from by
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hℓ_le)
  have hBk_pos : 0 < Bk := by linarith
  have hBℓ_pos : 0 < Bℓ := by linarith
  let Bmax : ℝ := max Bk Bℓ
  have hBmax_ge1 : 1 ≤ Bmax := le_trans hBk_ge1 (le_max_left _ _)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (8 * Real.log Bmax / η))
  have hN_ge1 : 1 ≤ N := by
    have h1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_gt
    exact_mod_cast h1.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_err : 2 * Real.log Bmax / (N : ℝ) ≤ η / 4 := by
    have h1 : 8 * Real.log Bmax / η < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_gt
    rw [div_le_iff₀ hN_pos]
    have h2 := (div_lt_iff₀ hη).mp h1
    linarith
  -- Uniform bound `H_max` on `h(z)` and `R_max = H_max^(d/2)`!
  let Rsum : ℝ := ∑ i : Fin m, Real.sqrt (frobNormSq (B i))
  let H_max : ℝ := 2 * (Rsum ^ 2 + 1) / (d : ℝ)
  have hH_max_pos : 0 < H_max := by positivity
  let R_max : ℝ := H_max ^ ((d : ℝ) / 2)
  have hR_max_pos : 0 < R_max := Real.rpow_pos_of_pos hH_max_pos _
  let τ_target : ℝ := H * (Real.exp (η / (4 * (d : ℝ))) - 1)
  have hτ_pos : 0 < τ_target := mul_pos hH_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
  -- For `x = (‖G_s‖ + ε) / B_s ≤ r_s^N + ε`: `x^(1/N) ≤ r_s + ε^(1/N)`, so
  -- `(x_k^(1/N))^2 + (x_ℓ^(1/N))^2 ≤ (r_k^2 + r_ℓ^2) + 2 ε^(1/N) (2 R_max + 1)` (when `ε ≤ 1`)!
  let K_sq : ℝ := 2 * (2 * R_max + 1)
  have hK_sq_pos : 0 < K_sq := by positivity
  let δ_target : ℝ := τ_target ^ d
  have hδ_pos : 0 < δ_target := pow_pos hτ_pos d
  let ε : ℝ := min 1 ((δ_target / K_sq) ^ N)
  have hε_pos : 0 < ε := lt_min one_pos (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_root : ε ^ ((1 : ℝ) / (N : ℝ)) * K_sq ≤ δ_target := by
    have h1 := Real.rpow_le_rpow hε_pos.le (min_le_right 1 ((δ_target / K_sq) ^ N))
      (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ))
    rw [← Real.rpow_natCast _ N, ← Real.rpow_mul (div_nonneg hδ_pos.le hK_sq_pos.le),
      mul_one_div_cancel hN_pos.ne', Real.rpow_one] at h1
    exact (mul_le_mul_of_nonneg_right h1 hK_sq_pos.le).trans_eq (div_mul_cancel₀ _ hK_sq_pos.ne')
  -- Apply `finite_grid_vertex_jensen` to `Gk, Gℓ`!
  let Gk := cyclicSlicePoly P J N k
  let Gℓ := cyclicSlicePoly P J N ℓ
  have hv_k := cyclicSlicePoly_vertex (J := J) hα hN_ge1
  have hv_ℓ := cyclicSlicePoly_vertex (J := J) hβ hN_ge1
  obtain ⟨Lk, Mk, _, hgrid_k⟩ := finite_grid_vertex_jensen Gk hv_k.1 hε_pos
  obtain ⟨Lℓ, Mℓ, _, hgrid_ℓ⟩ := finite_grid_vertex_jensen Gℓ hv_ℓ.1 hε_pos
  let Lmax : ℕ := max Lk Lℓ
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (max 2 (max Mk Mℓ) : ℝ)
    (8 * (Lmax : ℝ) * Real.log 2 / ((N : ℝ) * η)))
  have hM_ge2 : 2 ≤ M := by
    have h1 : (2 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hM_gt
    exact_mod_cast h1.le
  have hM_ge_Mk : Mk ≤ M := by
    have h1 : (Mk : ℝ) < (M : ℝ) := lt_of_le_of_lt
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hM_gt
    exact_mod_cast h1.le
  have hM_ge_Mℓ : Mℓ ≤ M := by
    have h1 : (Mℓ : ℝ) < (M : ℝ) := lt_of_le_of_lt
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hM_gt
    exact_mod_cast h1.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_err : 2 * (Lmax : ℝ) * Real.log 2 / ((N : ℝ) * (M : ℝ)) ≤ η / 4 := by
    have h1 : 8 * (Lmax : ℝ) * Real.log 2 / ((N : ℝ) * η) < (M : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hM_gt
    have h2 := (div_lt_iff₀ (mul_pos hN_pos hη)).mp h1
    rw [div_le_iff₀ (mul_pos hN_pos hM_pos)]
    linarith
  let z_grid : (Fin m → Fin M) → (Fin m → ℂ) := fun g i => rootOfUnity M (g i).1
  let h_grid : (Fin m → Fin M) → ℝ := fun g =>
    (frobNormSq (∑ i ∈ J, z_grid g i • B i) + frobNormSq (∑ i ∈ Jᶜ, z_grid g i • B i)) / (d : ℝ)
  let uk : (Fin m → Fin M) → ℝ := fun g => ((‖MvPolynomial.eval (z_grid g) Gk‖ + ε) / Bk) ^ ((1 : ℝ) / (N : ℝ))
  let vℓ : (Fin m → Fin M) → ℝ := fun g => ((‖MvPolynomial.eval (z_grid g) Gℓ‖ + ε) / Bℓ) ^ ((1 : ℝ) / (N : ℝ))
  have huk_pos : ∀ g, 0 < uk g := fun g => Real.rpow_pos_of_pos (by positivity) _
  have hvℓ_pos : ∀ g, 0 < vℓ g := fun g => Real.rpow_pos_of_pos (by positivity) _
  have hpt_sq : ∀ g : Fin m → Fin M, uk g ^ 2 + vℓ g ^ 2 ≤ (h_grid g + τ_target) ^ d := by
    intro g
    have hzg_norm : ∀ i, ‖z_grid g i‖ = 1 := fun i => norm_rootOfUnity M (g i).1
    obtain ⟨a, b, ha, hb, hab_sum, hslice⟩ := cyclicSlicePoly_pointwise_bound hd B J hN_ge1 (z_grid g)
    obtain ⟨Sk, hSk, hGk_le⟩ := hslice k hk_le
    obtain ⟨Sℓ, hSℓ, hGℓ_le⟩ := hslice ℓ hℓ_le
    let rk : ℝ := (∏ j ∈ Sk, a j) * (∏ j ∈ Skᶜ, b j)
    let rℓ : ℝ := (∏ j ∈ Sℓ, a j) * (∏ j ∈ Sℓᶜ, b j)
    have hrk_nn : 0 ≤ rk := mul_nonneg (Finset.prod_nonneg fun _ _ => ha _) (Finset.prod_nonneg fun _ _ => hb _)
    have hrℓ_nn : 0 ≤ rℓ := mul_nonneg (Finset.prod_nonneg fun _ _ => ha _) (Finset.prod_nonneg fun _ _ => hb _)
    have hh_nn : 0 ≤ h_grid g := div_nonneg (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _)) hd_pos.le
    have hh_max : h_grid g ≤ H_max := by
      have hfrob_sub : ∀ T : Finset (Fin m), frobNormSq (∑ i ∈ T, z_grid g i • B i) ≤ Rsum ^ 2 := fun T => by
        have htri_entry : ∀ p q : Fin d, ‖(∑ i ∈ T, z_grid g i • B i) p q‖ ≤ ∑ i ∈ T, ‖B i p q‖ := fun p q => by
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [norm_mul, hzg_norm i, one_mul])
        have h1 : frobNormSq (∑ i ∈ T, z_grid g i • B i) ≤ ∑ p : Fin d, ∑ q : Fin d, (∑ i ∈ T, ‖B i p q‖) ^ 2 :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
            pow_le_pow_left₀ (norm_nonneg _) (htri_entry p q) 2
        have h2 : ∑ p : Fin d, ∑ q : Fin d, (∑ i ∈ T, ‖B i p q‖) ^ 2 =
            ∑ i ∈ T, ∑ j ∈ T, ∑ p : Fin d, ∑ q : Fin d, ‖B i p q‖ * ‖B j p q‖ := by
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
          rw [← Fintype.sum_prod_type (f := fun pq : Fin d × Fin d =>
            ∑ i ∈ T, ∑ j ∈ T, ‖B i pq.1 pq.2‖ * ‖B j pq.1 pq.2‖)]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Fintype.sum_prod_type _
        have h3 : ∀ i ∈ T, ∀ j ∈ T, ∑ p : Fin d, ∑ q : Fin d, ‖B i p q‖ * ‖B j p q‖ ≤
            Real.sqrt (frobNormSq (B i)) * Real.sqrt (frobNormSq (B j)) := fun i _ j _ => by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
            (fun pq => ‖B i pq.1 pq.2‖) (fun pq => ‖B j pq.1 pq.2‖)
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hcs
          exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (by rw [mul_pow, Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _)]; exact hcs)
        have hsq := h1.trans (h2.trans_le (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h3 i hi j hj))
        calc frobNormSq (∑ i ∈ T, z_grid g i • B i)
            ≤ (∑ i ∈ T, Real.sqrt (frobNormSq (B i))) ^ 2 := by
                rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; exact hsq
          _ ≤ Rsum ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
                (Finset.sum_le_univ_sum_of_nonneg fun _ => Real.sqrt_nonneg _) 2
      dsimp only [h_grid, H_max]
      exact div_le_div_of_nonneg_right (by linarith [hfrob_sub J, hfrob_sub Jᶜ]) hd_pos.le
    have hr_le_max : ∀ S : Finset (Fin d), (∏ j ∈ S, a j) * (∏ j ∈ Sᶜ, b j) ≤ R_max := fun S => by
      have hsq_le : ((∏ j ∈ S, a j) * (∏ j ∈ Sᶜ, b j)) ^ 2 ≤ H_max ^ d := by
        have h1 : ((∏ j ∈ S, a j) * (∏ j ∈ Sᶜ, b j)) ^ 2 ≤ ∏ j : Fin d, (a j ^ 2 + b j ^ 2) := by
          rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow,
            ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
          have hA : ∏ j ∈ S, a j ^ 2 ≤ ∏ j ∈ Finset.univ.filter (· ∈ S), (a j ^ 2 + b j ^ 2) := by
            have hf : Finset.univ.filter (· ∈ S) = S := by ext j; simp
            rw [hf]; exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ => by linarith [sq_nonneg (b j)])
          have hB : ∏ j ∈ Sᶜ, b j ^ 2 ≤ ∏ j ∈ Finset.univ.filter (· ∉ S), (a j ^ 2 + b j ^ 2) := by
            have hf : Finset.univ.filter (· ∉ S) = Sᶜ := by ext j; simp
            rw [hf]; exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun j _ => by linarith [sq_nonneg (a j)])
          exact mul_le_mul hA hB (Finset.prod_nonneg fun _ _ => sq_nonneg _)
            (Finset.prod_nonneg fun _ _ => by positivity)
        have h2 := prod_le_avg_pow hd (fun j => a j ^ 2 + b j ^ 2) (fun j => by positivity)
        have h3 : (∑ j : Fin d, (a j ^ 2 + b j ^ 2)) / (d : ℝ) ≤ H_max :=
          (div_le_div_of_nonneg_right hab_sum hd_pos.le).trans hh_max
        exact h1.trans (h2.trans (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hd_pos.le) h3 d))
      have hR_sq : R_max ^ 2 = H_max ^ d := by
        dsimp only [R_max]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hH_max_pos.le]
        push_cast
        rw [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
      exact le_of_pow_le_pow_left₀ two_ne_zero hR_max_pos.le (hsq_le.trans_eq hR_sq.symm)
    have huk_le : uk g ≤ rk + ε ^ ((1 : ℝ) / (N : ℝ)) := by
      have hdiv : (‖MvPolynomial.eval (z_grid g) Gk‖ + ε) / Bk ≤ rk ^ N + ε := by
        rw [div_le_iff₀ hBk_pos, add_mul]
        nlinarith
      have h1 := (Real.rpow_le_rpow (by positivity) hdiv (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ))).trans
        (add_rpow_inv_nat_le hN_ge1 (pow_nonneg hrk_nn N) hε_pos.le)
      rwa [← Real.rpow_natCast rk N, ← Real.rpow_mul hrk_nn, mul_one_div_cancel hN_pos.ne', Real.rpow_one] at h1
    have hvℓ_le : vℓ g ≤ rℓ + ε ^ ((1 : ℝ) / (N : ℝ)) := by
      have hdiv : (‖MvPolynomial.eval (z_grid g) Gℓ‖ + ε) / Bℓ ≤ rℓ ^ N + ε := by
        rw [div_le_iff₀ hBℓ_pos, add_mul]
        nlinarith
      have h1 := (Real.rpow_le_rpow (by positivity) hdiv (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ))).trans
        (add_rpow_inv_nat_le hN_ge1 (pow_nonneg hrℓ_nn N) hε_pos.le)
      rwa [← Real.rpow_natCast rℓ N, ← Real.rpow_mul hrℓ_nn, mul_one_div_cancel hN_pos.ne', Real.rpow_one] at h1
    have hε1 : ε ^ ((1 : ℝ) / (N : ℝ)) ≤ 1 := Real.rpow_le_one hε_pos.le hε_le1 (by positivity)
    have hbin := (binary_subset_bounds hd a b ha hb (S₁ := Sk) (S₂ := Sℓ) (by rw [hSk, hSℓ]; omega)).2
    have hrk_rℓ_sq : rk ^ 2 + rℓ ^ 2 ≤ (h_grid g) ^ d := by
      have havg_le : (∑ j : Fin d, (a j ^ 2 + b j ^ 2)) / (d : ℝ) ≤ h_grid g :=
        div_le_div_of_nonneg_right hab_sum hd_pos.le
      exact hbin.trans (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hd_pos.le) havg_le d)
    have hsq_exp : uk g ^ 2 + vℓ g ^ 2 ≤ rk ^ 2 + rℓ ^ 2 + ε ^ ((1 : ℝ) / (N : ℝ)) * K_sq := by
      set e := ε ^ ((1 : ℝ) / (N : ℝ))
      have he_nn : 0 ≤ e := Real.rpow_nonneg hε_pos.le _
      have he_sq : e ^ 2 ≤ e := by
        rw [sq]; exact (mul_le_mul_of_nonneg_left hε1 he_nn).trans_eq (mul_one e)
      have hrk_m : rk ≤ R_max := hr_le_max Sk
      have hrℓ_m : rℓ ≤ R_max := hr_le_max Sℓ
      have hk2 : uk g ^ 2 ≤ rk ^ 2 + e * (2 * R_max + 1) := by
        have h1 : uk g ^ 2 ≤ (rk + e) ^ 2 := pow_le_pow_left₀ (huk_pos g).le huk_le 2
        have h2 : 2 * rk * e ≤ 2 * R_max * e := mul_le_mul_of_nonneg_right (by linarith) he_nn
        linarith [show (rk + e) ^ 2 = rk ^ 2 + 2 * rk * e + e ^ 2 from by ring]
      have hℓ2 : vℓ g ^ 2 ≤ rℓ ^ 2 + e * (2 * R_max + 1) := by
        have h1 : vℓ g ^ 2 ≤ (rℓ + e) ^ 2 := pow_le_pow_left₀ (hvℓ_pos g).le hvℓ_le 2
        have h2 : 2 * rℓ * e ≤ 2 * R_max * e := mul_le_mul_of_nonneg_right (by linarith) he_nn
        linarith [show (rℓ + e) ^ 2 = rℓ ^ 2 + 2 * rℓ * e + e ^ 2 from by ring]
      dsimp only [K_sq]
      linarith
    have hpd : (h_grid g) ^ d + δ_target ≤ (h_grid g + τ_target) ^ d := by
      dsimp only [δ_target]
      exact pow_add_pow_le_add_pow hd hh_nn hτ_pos.le
    linarith
  -- Apply `geom_mean_sum_sq_le` to `uk, vℓ` over `Fin m → Fin M`!
  haveI : Nonempty (Fin m → Fin M) := ⟨fun _ => ⟨0, by omega⟩⟩
  have hgm := geom_mean_sum_sq_le uk vℓ huk_pos hvℓ_pos
  have hcard_grid : (Fintype.card (Fin m → Fin M) : ℝ) = (M : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  rw [hcard_grid] at hgm
  -- Lower bound `∑ log (uk g)` and `∑ log (vℓ g)` using `hgrid_k` and `hgrid_ℓ`!
  have hMm_pos : (0 : ℝ) < (M : ℝ) ^ m := pow_pos hM_pos m
  have hsum_uk : Real.log ‖P.coeff α‖ - (Lmax : ℝ) * Real.log 2 / ((N : ℝ) * (M : ℝ)) -
      Real.log Bmax / (N : ℝ) ≤ (1 / (M : ℝ) ^ m) * ∑ g : Fin m → Fin M, Real.log (uk g) := by
    have hgk := hgrid_k M hM_ge_Mk
    rw [hv_k.2, Real.log_pow] at hgk
    have hterm : ∀ g : Fin m → Fin M, Real.log (uk g) =
        (1 / (N : ℝ)) * (Real.log (‖MvPolynomial.eval (z_grid g) Gk‖ + ε) - Real.log Bk) := fun g => by
      dsimp only [uk]; rw [Real.log_rpow (by positivity), Real.log_div (by positivity) hBk_pos.ne']
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    have hBk_le : Real.log Bk ≤ Real.log Bmax := Real.log_le_log hBk_pos (le_max_left _ _)
    have hLk_le : (Lk : ℝ) ≤ (Lmax : ℝ) := by exact_mod_cast (le_max_left Lk Lℓ)
    have hdiv_g := mul_le_mul_of_nonneg_left hgk (div_nonneg zero_le_one hN_pos.le)
    have hrew1 : 1 / (N : ℝ) * ((N : ℝ) * Real.log ‖P.coeff α‖ - (Lk : ℝ) * Real.log 2 / (M : ℝ)) =
        Real.log ‖P.coeff α‖ - (Lk : ℝ) * Real.log 2 / ((N : ℝ) * (M : ℝ)) := by
      field_simp [hN_pos.ne', hM_pos.ne']
    have hrew2 : 1 / (M : ℝ) ^ m * (1 / (N : ℝ) * ((∑ g : Fin m → Fin M,
        Real.log (‖MvPolynomial.eval (z_grid g) Gk‖ + ε)) - (M : ℝ) ^ m * Real.log Bk)) =
        1 / (N : ℝ) * (1 / (M : ℝ) ^ m * ∑ g : Fin m → Fin M, Real.log (‖MvPolynomial.eval (z_grid g) Gk‖ + ε)) -
          Real.log Bk / (N : ℝ) := by
      field_simp [hMm_pos.ne', hN_pos.ne']
    have hL_mono : (Lk : ℝ) * Real.log 2 / ((N : ℝ) * (M : ℝ)) ≤ (Lmax : ℝ) * Real.log 2 / ((N : ℝ) * (M : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hLk_le (Real.log_nonneg (by norm_num))) (by positivity)
    have hB_mono : Real.log Bk / (N : ℝ) ≤ Real.log Bmax / (N : ℝ) :=
      div_le_div_of_nonneg_right hBk_le hN_pos.le
    linarith
  have hsum_vℓ : Real.log ‖P.coeff β‖ - (Lmax : ℝ) * Real.log 2 / ((N : ℝ) * (M : ℝ)) -
      Real.log Bmax / (N : ℝ) ≤ (1 / (M : ℝ) ^ m) * ∑ g : Fin m → Fin M, Real.log (vℓ g) := by
    have hgℓ := hgrid_ℓ M hM_ge_Mℓ
    rw [hv_ℓ.2, Real.log_pow] at hgℓ
    have hterm : ∀ g : Fin m → Fin M, Real.log (vℓ g) =
        (1 / (N : ℝ)) * (Real.log (‖MvPolynomial.eval (z_grid g) Gℓ‖ + ε) - Real.log Bℓ) := fun g => by
      dsimp only [vℓ]; rw [Real.log_rpow (by positivity), Real.log_div (by positivity) hBℓ_pos.ne']
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    have hBℓ_le : Real.log Bℓ ≤ Real.log Bmax := Real.log_le_log hBℓ_pos (le_max_right _ _)
    have hLℓ_le : (Lℓ : ℝ) ≤ (Lmax : ℝ) := by exact_mod_cast (le_max_right Lk Lℓ)
    have hdiv_g := mul_le_mul_of_nonneg_left hgℓ (div_nonneg zero_le_one hN_pos.le)
    have hrew1 : 1 / (N : ℝ) * ((N : ℝ) * Real.log ‖P.coeff β‖ - (Lℓ : ℝ) * Real.log 2 / (M : ℝ)) =
        Real.log ‖P.coeff β‖ - (Lℓ : ℝ) * Real.log 2 / ((N : ℝ) * (M : ℝ)) := by
      field_simp [hN_pos.ne', hM_pos.ne']
    have hrew2 : 1 / (M : ℝ) ^ m * (1 / (N : ℝ) * ((∑ g : Fin m → Fin M,
        Real.log (‖MvPolynomial.eval (z_grid g) Gℓ‖ + ε)) - (M : ℝ) ^ m * Real.log Bℓ)) =
        1 / (N : ℝ) * (1 / (M : ℝ) ^ m * ∑ g : Fin m → Fin M, Real.log (‖MvPolynomial.eval (z_grid g) Gℓ‖ + ε)) -
          Real.log Bℓ / (N : ℝ) := by
      field_simp [hMm_pos.ne', hN_pos.ne']
    have hL_mono : (Lℓ : ℝ) * Real.log 2 / ((N : ℝ) * (M : ℝ)) ≤ (Lmax : ℝ) * Real.log 2 / ((N : ℝ) * (M : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hLℓ_le (Real.log_nonneg (by norm_num))) (by positivity)
    have hB_mono : Real.log Bℓ / (N : ℝ) ≤ Real.log Bmax / (N : ℝ) :=
      div_le_div_of_nonneg_right hBℓ_le hN_pos.le
    linarith
  let shift : ℝ := 2 * (Lmax : ℝ) * Real.log 2 / ((N : ℝ) * (M : ℝ)) + 2 * Real.log Bmax / (N : ℝ)
  have hLHS_exp : Real.exp (-shift) * (‖P.coeff α‖ ^ 2 + ‖P.coeff β‖ ^ 2) ≤
      Real.exp ((2 / (M : ℝ) ^ m) * ∑ g : Fin m → Fin M, Real.log (uk g)) +
      Real.exp ((2 / (M : ℝ) ^ m) * ∑ g : Fin m → Fin M, Real.log (vℓ g)) := by
    rw [mul_add]
    have hA : Real.exp (-shift) * ‖P.coeff α‖ ^ 2 ≤
        Real.exp ((2 / (M : ℝ) ^ m) * ∑ g : Fin m → Fin M, Real.log (uk g)) := by
      rw [← Real.exp_log (pow_pos hcα_pos 2), ← Real.exp_add, Real.log_pow]
      apply Real.exp_le_exp.mpr
      dsimp only [shift]; push_cast
      have h2 := mul_le_mul_of_nonneg_left hsum_uk (by norm_num : (0 : ℝ) ≤ 2)
      have hshift : -(2 * (Lmax : ℝ) * Real.log 2 / ((N : ℝ) * (M : ℝ)) + 2 * Real.log Bmax / (N : ℝ)) +
          2 * Real.log ‖P.coeff α‖ =
          2 * (Real.log ‖P.coeff α‖ - (Lmax : ℝ) * Real.log 2 / ((N : ℝ) * (M : ℝ)) - Real.log Bmax / (N : ℝ)) := by ring
      have h2eq : 2 * (1 / (M : ℝ) ^ m * ∑ g : Fin m → Fin M, Real.log (uk g)) =
          2 / (M : ℝ) ^ m * ∑ g : Fin m → Fin M, Real.log (uk g) := by ring
      rw [hshift, ← h2eq]
      exact h2
    have hB : Real.exp (-shift) * ‖P.coeff β‖ ^ 2 ≤
        Real.exp ((2 / (M : ℝ) ^ m) * ∑ g : Fin m → Fin M, Real.log (vℓ g)) := by
      rw [← Real.exp_log (pow_pos hcβ_pos 2), ← Real.exp_add, Real.log_pow]
      apply Real.exp_le_exp.mpr
      dsimp only [shift]; push_cast
      have h2 := mul_le_mul_of_nonneg_left hsum_vℓ (by norm_num : (0 : ℝ) ≤ 2)
      have hshift : -(2 * (Lmax : ℝ) * Real.log 2 / ((N : ℝ) * (M : ℝ)) + 2 * Real.log Bmax / (N : ℝ)) +
          2 * Real.log ‖P.coeff β‖ =
          2 * (Real.log ‖P.coeff β‖ - (Lmax : ℝ) * Real.log 2 / ((N : ℝ) * (M : ℝ)) - Real.log Bmax / (N : ℝ)) := by ring
      have h2eq : 2 * (1 / (M : ℝ) ^ m * ∑ g : Fin m → Fin M, Real.log (vℓ g)) =
          2 / (M : ℝ) ^ m * ∑ g : Fin m → Fin M, Real.log (vℓ g) := by ring
      rw [hshift, ← h2eq]
      exact h2
    exact add_le_add hA hB
  -- Upper bound the RHS of `hgm` using `hpt_sq`, `am_gm_log_sum`, and `grid_avg_frobNormSq`!
  have hRHS_log : (1 / (M : ℝ) ^ m) * ∑ g : Fin m → Fin M, Real.log (uk g ^ 2 + vℓ g ^ 2) ≤
      (d : ℝ) * Real.log (H + τ_target) := by
    have h1 : (1 / (M : ℝ) ^ m) * ∑ g : Fin m → Fin M, Real.log (uk g ^ 2 + vℓ g ^ 2) ≤
        (1 / (M : ℝ) ^ m) * ((d : ℝ) * ∑ g : Fin m → Fin M, Real.log (h_grid g + τ_target)) := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hMm_pos.le)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun g _ => ?_
      have hlg := Real.log_le_log (add_pos (pow_pos (huk_pos g) 2) (pow_pos (hvℓ_pos g) 2)) (hpt_sq g)
      rwa [Real.log_pow] at hlg
    have hjensen := avg_log_le_log_avg (fun g : Fin m → Fin M => h_grid g + τ_target)
      (fun g => add_pos_of_nonneg_of_pos
        (div_nonneg (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _)) hd_pos.le) hτ_pos)
    have hcard_univ_eq : ((Finset.univ : Finset (Fin m → Fin M)).card : ℝ) = (M : ℝ) ^ m := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at hjensen
    have havg_h : ((M : ℝ) ^ m)⁻¹ * ∑ g : Fin m → Fin M, h_grid g = H := by
      dsimp only [h_grid, H, avgFrobEnergy]
      simp_rw [add_div]
      rw [Finset.sum_add_distrib, mul_add]
      have hdiv_pull : ∀ T : Finset (Fin m),
          ((M : ℝ) ^ m)⁻¹ * ∑ g : Fin m → Fin M, frobNormSq (∑ i ∈ T, z_grid g i • B i) / (d : ℝ) =
            (∑ i ∈ T, frobNormSq (B i)) / (d : ℝ) := fun T => by
        rw [← Finset.sum_div, ← mul_div_assoc, grid_avg_frobNormSq hM_ge2 T B]
      rw [hdiv_pull J, hdiv_pull Jᶜ, ← add_div, ← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hsum_τ : (1 / (M : ℝ) ^ m) * ∑ g : Fin m → Fin M, (h_grid g + τ_target) = H + τ_target := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_univ_eq,
        one_div, mul_add, havg_h, inv_mul_cancel_left₀ hMm_pos.ne']
    rw [hsum_τ] at hjensen
    have hmul_d := mul_le_mul_of_nonneg_left hjensen hd_pos.le
    linarith
  have hcomb : Real.exp (-shift) * (‖P.coeff α‖ ^ 2 + ‖P.coeff β‖ ^ 2) ≤
      Real.exp ((d : ℝ) * Real.log (H + τ_target)) :=
    (hLHS_exp.trans hgm).trans (Real.exp_le_exp.mpr hRHS_log)
  have hlog_c := Real.log_le_log (by positivity) hcomb
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_exp] at hlog_c
  have hτ_log : (d : ℝ) * Real.log (H + τ_target) = (d : ℝ) * Real.log H + η / 4 := by
    have hfact : H + τ_target = H * Real.exp (η / (4 * (d : ℝ))) := by dsimp only [τ_target]; ring
    rw [hfact, Real.log_mul hH_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    field_simp [hd_pos.ne']
  dsimp only [shift] at hlog_c
  linarith

end UnitaryTriangAndTheoremD

/-! ## Section 3: All-Vertices Sum-of-Squares Inequalities (Theorem D')

We formalize:
1. `gramPencilPoly`, `gramCoeff`, and the exact Cauchy–Binet formula `gramCoeff_eq_sum_submatrix`,
   giving `gramCoeff_nonneg`, `sum_gramCoeff_le_avgFrobEnergy_pow`, and unitary invariance.
2. `all_vertices_coeff_le_gram_at_most_two_partial`: `‖c_α‖^2 ≤ q_α` whenever an exposed vertex `α`
   has at most two partially used slices (`0 < α_i < rank B_i`).
3. `all_vertices_sum_sq_le_dim_le_two`: unconditional all-vertices bound for `d ≤ 2` (all `m`).
4. `all_vertices_dim3_layer_ineq`: `d = 3` rank-2 anchor layer inequality via the exact `2 × 2`
   factorization `C = L * X` and trace/determinant AM–GM.
5. `all_vertices_sum_sq_le_dim3_squarefree` and `all_vertices_sum_sq_le_dim3_m3`.
6. `all_vertices_coeffwise_obstruction_3x3`: explicit `3 × 3` triple with
   `‖c_{111}‖^2 = 4 > 2 = q_{111}` and `H^3 = 8`.
-/

section AllVerticesBounds

/-- The Gram pencil determinant polynomial `det (∑_i X_i • (B_iᴴ * B_i))` in `MvPolynomial (Fin m) ℂ`. -/
noncomputable def gramPencilPoly {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  Matrix.det (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • ((B i)ᴴ * B i).map MvPolynomial.C)

/-- The real coefficient `q_α = Re ([X^α] det (∑_i X_i B_iᴴ B_i))`. -/
noncomputable def gramCoeff {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (α : Fin m →₀ ℕ) : ℝ :=
  ((gramPencilPoly B).coeff α).re

/-- The finite set of all exposed vertices of a multivariate polynomial `P`. -/
noncomputable def exposedVertices {m : ℕ} (P : MvPolynomial (Fin m) ℂ) : Finset (Fin m →₀ ℕ) :=
  letI := Classical.decPred (IsExposedVertex P)
  P.support.filter (IsExposedVertex P)

lemma mem_exposedVertices_iff {m : ℕ} {P : MvPolynomial (Fin m) ℂ} {α : Fin m →₀ ℕ} :
    α ∈ exposedVertices P ↔ IsExposedVertex P α := by
  classical
  unfold exposedVertices
  simp only [Finset.mem_filter, MvPolynomial.mem_support_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- Label histogram of a finite subset `I ⊆ Fin m × Fin d`: counts how many rows of label `i` lie in `I`. -/
noncomputable def rowHist {d m : ℕ} (I : Finset (Fin m × Fin d)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (I.filter fun p => p.1 = i).card)

lemma rowHist_apply {d m : ℕ} (I : Finset (Fin m × Fin d)) (i : Fin m) :
    rowHist I i = (I.filter fun p => p.1 = i).card := by
  simp [rowHist]

lemma sum_rowHist {d m : ℕ} (I : Finset (Fin m × Fin d)) :
    ∑ i : Fin m, rowHist I i = I.card := by
  simp_rw [rowHist_apply]
  have h := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := I) (t := (Finset.univ : Finset (Fin m)))
    (fun p _ => Finset.mem_univ p.1)
  exact h.symm

/-- Monomial `∏_{p ∈ I} X_{p.1}` equals `monomial (rowHist I) 1`. -/
lemma prod_X_fst_eq_monomial_rowHist {d m : ℕ} (I : Finset (Fin m × Fin d)) :
    (∏ p ∈ I, (MvPolynomial.X p.1 : MvPolynomial (Fin m) ℂ)) = MvPolynomial.monomial (rowHist I) 1 := by
  classical
  induction I using Finset.cons_induction with
  | empty =>
    have h0 : rowHist (∅ : Finset (Fin m × Fin d)) = 0 := by
      ext i; simp [rowHist_apply]
    rw [Finset.prod_empty, h0, MvPolynomial.monomial_zero', map_one]
  | cons a s ha ih =>
    rw [Finset.prod_cons, ih]
    have hhist : rowHist (Finset.cons a s ha) = Finsupp.single a.1 1 + rowHist s := by
      ext i
      rw [Finsupp.add_apply, rowHist_apply, rowHist_apply, Finsupp.single_apply]
      rw [Finset.cons_eq_insert, Finset.filter_insert]
      by_cases h : a.1 = i
      · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1)]
        omega
      · rw [if_neg h, if_neg h]; omega
    rw [hhist, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]

/-- Stacked `(m * d) × d` matrix whose `(finProdFinEquiv (i, r))`-th row is row `r` of `B i`. -/
def stackMat {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin (m * d)) (Fin d) ℂ :=
  Matrix.of fun k c => B (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 c

/-- Label histogram of a subset `I ⊆ Fin (m * d)` under `finProdFinEquiv.symm`. -/
noncomputable def idxHist {d m : ℕ} (I : Finset (Fin (m * d))) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (I.filter fun k => (finProdFinEquiv.symm k).1 = i).card)

lemma idxHist_apply {d m : ℕ} (I : Finset (Fin (m * d))) (i : Fin m) :
    idxHist I i = (I.filter fun k => (finProdFinEquiv.symm k).1 = i).card := by
  simp [idxHist]

lemma sum_idxHist {d m : ℕ} (I : Finset (Fin (m * d))) :
    ∑ i : Fin m, idxHist I i = I.card := by
  simp_rw [idxHist_apply]
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun k : Fin (m * d) => (finProdFinEquiv.symm k).1)
    (s := I) (t := (Finset.univ : Finset (Fin m)))
    (fun k _ => Finset.mem_univ _)
  exact h.symm

lemma prod_X_idx_eq_monomial_idxHist {d m : ℕ} (I : Finset (Fin (m * d))) :
    (∏ k ∈ I, (MvPolynomial.X (finProdFinEquiv.symm k).1 : MvPolynomial (Fin m) ℂ)) =
      MvPolynomial.monomial (idxHist I) 1 := by
  classical
  induction I using Finset.cons_induction with
  | empty =>
    have h0 : idxHist (∅ : Finset (Fin (m * d))) = 0 := by
      ext i; simp [idxHist_apply]
    rw [Finset.prod_empty, h0, MvPolynomial.monomial_zero', map_one]
  | cons a s ha ih =>
    rw [Finset.prod_cons, ih]
    have hhist : idxHist (Finset.cons a s ha) = Finsupp.single (finProdFinEquiv.symm a).1 1 + idxHist s := by
      ext i
      rw [Finsupp.add_apply, idxHist_apply, idxHist_apply, Finsupp.single_apply]
      rw [Finset.cons_eq_insert, Finset.filter_insert]
      by_cases h : (finProdFinEquiv.symm a).1 = i
      · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1)]
        omega
      · rw [if_neg h, if_neg h]; omega
    rw [hhist, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]

/-- Helper: evaluating a finite sum of `Finsupp`s pointwise. -/
private lemma finsupp_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) :
    (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

/-- Clean Cauchy–Binet formula for `det (A * diag(w) * B)` indexed by `I ∈ Finset.powersetCard d univ`. -/
lemma det_mul_diag_mul_cauchy_binet {R : Type*} [CommRing R] {d : ℕ}
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Matrix (Fin d) ι R) (w : ι → R) (B : Matrix ι (Fin d) R) :
    (A * Matrix.diagonal w * B).det =
      ∑ I ∈ (Finset.univ : Finset ι).powersetCard d,
        if hI : I.card = d then
          (∏ k ∈ I, w k) *
            (A.submatrix id (I.orderEmbOfFin hI)).det *
            (B.submatrix (I.orderEmbOfFin hI) id).det
        else 0 := by
  classical
  -- Step 1: Expand `(A * diag w * B).det` using multilinearity in the rows (sum over `f : Fin d → ι`)!
  have hrow_sum : ∀ r c : Fin d, (A * Matrix.diagonal w * B) r c =
      ∑ k : ι, A r k * w k * B k c := fun r c => by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal]
  have hdet_fun : (A * Matrix.diagonal w * B).det =
      ∑ f : Fin d → ι, (∏ r : Fin d, A r (f r) * w (f r)) * (Matrix.of fun r c => B (f r) c).det := by
    have hM : A * Matrix.diagonal w * B =
        Matrix.of fun r c => ∑ k : ι, (A r k * w k) * B k c := by
      ext r c; exact hrow_sum r c
    rw [hM, Matrix.det_apply]
    have hterm_σ : ∀ σ : Equiv.Perm (Fin d),
        Equiv.Perm.sign σ • ∏ i : Fin d, (Matrix.of fun r c => ∑ k : ι, A r k * w k * B k c) (σ i) i =
        ∑ f : Fin d → ι, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i : Fin d, (A (σ i) (f i) * w (f i) * B (f i) i) := fun σ => by
      simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, Fintype.prod_sum, Finset.mul_sum]
    -- Wait: rows are `σ i` and cols are `i`, so reindex `f` by `σ`! Even simpler: transpose `A * diag w * B`?
    -- Actually, reindexing `i = σ⁻¹ r` puts `A r (f r) * w (f r) * B (f r) (σ⁻¹ r)`!
    have hterm_σ' : ∀ σ : Equiv.Perm (Fin d),
        Equiv.Perm.sign σ • ∏ i : Fin d, (Matrix.of fun r c => ∑ k : ι, A r k * w k * B k c) (σ i) i =
        ∑ f : Fin d → ι, ((Equiv.Perm.sign σ⁻¹ : ℤ) : R) *
          (∏ r : Fin d, A r (f r) * w (f r)) * (∏ r : Fin d, B (f r) (σ⁻¹ r)) := fun σ => by
      rw [hterm_σ σ, Equiv.Perm.sign_inv]
      refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl ι)) _ _ fun f => ?_
      have hprod : ∏ i : Fin d, (A (σ i) (f i) * w (f i) * B (f i) i) =
          ∏ r : Fin d, (A r (f (σ.symm r)) * w (f (σ.symm r)) * B (f (σ.symm r)) (σ.symm r)) :=
        Fintype.prod_equiv σ
          (fun i => A (σ i) (f i) * w (f i) * B (f i) i)
          (fun r => A r (f (σ.symm r)) * w (f (σ.symm r)) * B (f (σ.symm r)) (σ.symm r))
          (fun i => by simp)
      rw [hprod, Finset.prod_mul_distrib, mul_assoc]; rfl
    simp_rw [hterm_σ']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Matrix.det_transpose (Matrix.of fun r c => B (f r) c), Matrix.det_apply, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin d))) _ _ fun σ => ?_
    simp only [Equiv.inv_apply, Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]; ring
  rw [hdet_fun]
  -- Step 2: Non-injective `f` contribute 0 because `Matrix.of fun r c => B (f r) c` has two equal rows!
  have hnoninj : ∀ f : Fin d → ι, ¬ Function.Injective f →
      (∏ r : Fin d, A r (f r) * w (f r)) * (Matrix.of fun r c => B (f r) c).det = 0 := fun f hni => by
    have hex : ∃ r₁ r₂ : Fin d, r₁ ≠ r₂ ∧ f r₁ = f r₂ := by
      by_contra hall; push Not at hall
      exact hni fun r₁ r₂ h => by by_contra hne; exact hall r₁ r₂ hne h
    obtain ⟨r₁, r₂, hne, hfeq⟩ := hex
    have hdet0 : (Matrix.of fun r c => B (f r) c).det = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun c => by simp [hfeq])
    rw [hdet0, mul_zero]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun f : Fin d → ι => Function.Injective f)]
  have hzero_tail : ∑ f ∈ Finset.univ.filter (fun f : Fin d → ι => ¬ Function.Injective f),
      (∏ r : Fin d, A r (f r) * w (f r)) * (Matrix.of fun r c => B (f r) c).det = 0 :=
    Finset.sum_eq_zero fun f hf => hnoninj f (Finset.mem_filter.mp hf).2
  rw [hzero_tail, add_zero]
  -- Step 3: Group injective `f : Fin d → ι` by their image `I = Finset.image f univ ∈ powersetCard d univ`!
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin d → ι => Finset.image f Finset.univ)
    (t := (Finset.univ : Finset ι).powersetCard d)
    (fun f hf => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_univ, Fintype.card_fin]⟩)]
  refine Finset.sum_congr rfl fun I hI_mem => ?_
  have hI : I.card = d := (Finset.mem_powersetCard.mp hI_mem).2
  rw [dif_pos hI]
  let emb : Fin d ↪o ι := I.orderEmbOfFin hI
  -- Biject `{f | Injective f ∧ image f univ = I}` with `Equiv.Perm (Fin d)` via `τ ↦ emb ∘ τ`!
  have hbij : (Finset.univ.filter fun f : Fin d → ι => Function.Injective f).filter
      (fun f => Finset.image f Finset.univ = I) =
      Finset.image (fun τ : Equiv.Perm (Fin d) => fun r => emb (τ r)) Finset.univ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hinj, himg⟩
      have hmemI : ∀ r : Fin d, f r ∈ I := fun r => himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ r)
      have hemb_bij : ∀ x ∈ I, ∃! j : Fin d, emb j = x := fun x hx => by
        have hrange : Set.range emb = (I : Set ι) := Finset.range_orderEmbOfFin I hI
        obtain ⟨j, hj⟩ := hrange.ge hx
        exact ⟨j, hj, fun j' hj' => emb.injective (hj'.trans hj.symm)⟩
      let gfun : Fin d → Fin d := fun r => Classical.choose (hemb_bij (f r) (hmemI r))
      have hgfun : ∀ r : Fin d, emb (gfun r) = f r := fun r =>
        (Classical.choose_spec (hemb_bij (f r) (hmemI r))).1
      have hg_inj : Function.Injective gfun := fun r₁ r₂ h =>
        hinj (by rw [← hgfun r₁, ← hgfun r₂, h])
      let τ : Equiv.Perm (Fin d) := Equiv.ofBijective gfun (Finite.injective_iff_bijective.mp hg_inj)
      refine ⟨τ, funext fun r => hgfun r⟩
    · rintro ⟨τ, rfl⟩
      refine ⟨emb.injective.comp τ.injective, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hrange : Set.range emb = (I : Set ι) := Finset.range_orderEmbOfFin I hI
      constructor
      · rintro ⟨r, rfl⟩; exact hrange.le ⟨τ r, rfl⟩
      · intro hx; obtain ⟨j, rfl⟩ := hrange.ge hx; exact ⟨τ.symm j, by simp⟩
  rw [hbij, Finset.sum_image (fun τ₁ _ τ₂ _ h => Equiv.ext fun r => emb.injective (congrFun h r))]
  -- For each `τ : Equiv.Perm (Fin d)`:
  -- `∏ r, A r (emb (τ r)) * w (emb (τ r)) = (∏ k ∈ I, w k) * ∏ r, A r (emb (τ r))` and
  -- `det (B (emb (τ r)) c) = sign τ * det (B (emb r) c)`!
  have hterm : ∀ τ : Equiv.Perm (Fin d),
      (∏ r : Fin d, A r (emb (τ r)) * w (emb (τ r))) *
          (Matrix.of fun r c => B (emb (τ r)) c).det =
        (∏ k ∈ I, w k) *
          (((Equiv.Perm.sign τ : ℤ) : R) * ∏ r : Fin d, A r (emb (τ r))) *
          (B.submatrix emb id).det := fun τ => by
    have hprod_w : ∏ r : Fin d, w (emb (τ r)) = ∏ k ∈ I, w k := by
      rw [Fintype.prod_equiv τ _ (fun j => w (emb j)) (fun _ => rfl)]
      have himg_emb : Finset.image emb Finset.univ = I := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        have hrange : Set.range emb = (I : Set ι) := Finset.range_orderEmbOfFin I hI
        exact ⟨fun ⟨j, hj⟩ => hrange.le ⟨j, hj⟩, fun hx => hrange.ge hx⟩
      rw [← himg_emb, Finset.prod_image (fun j₁ _ j₂ _ h => emb.injective h)]
    have hprod_split : ∏ r : Fin d, A r (emb (τ r)) * w (emb (τ r)) =
        (∏ r : Fin d, A r (emb (τ r))) * ∏ k ∈ I, w k := by
      rw [Finset.prod_mul_distrib, hprod_w]
    have hdet_perm : (Matrix.of fun r c => B (emb (τ r)) c).det =
        ((Equiv.Perm.sign τ : ℤ) : R) * (B.submatrix emb id).det := by
      have hsub : (Matrix.of fun r c => B (emb (τ r)) c) = (B.submatrix emb id).submatrix τ id := by
        ext r c; rfl
      rw [hsub, Matrix.det_permute]
    rw [hprod_split, hdet_perm]; ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  rw [← Matrix.det_transpose (A.submatrix id emb), Matrix.det_apply]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]

/-- Exact Cauchy–Binet formula for `gramCoeff B α`:
`q_α` is the sum of `‖det (stackMat B)_I‖^2` over all `d`-element subsets `I ⊆ Fin (m * d)`
with `idxHist I = α`, and its imaginary part vanishes identically. -/
theorem gramCoeff_eq_sum_submatrix {d m : ℕ}
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ) (α : Fin m →₀ ℕ) :
    ((gramPencilPoly B).coeff α).im = 0 ∧
    gramCoeff B α =
      ∑ I ∈ ((Finset.univ : Finset (Fin (m * d))).powersetCard d).filter (fun I => idxHist I = α),
        if hI : I.card = d then
          ‖((stackMat B).submatrix (I.orderEmbOfFin hI) id).det‖ ^ 2
        else 0 := by
  classical
  let S := stackMat B
  let w : Fin (m * d) → MvPolynomial (Fin m) ℂ := fun k => MvPolynomial.X (finProdFinEquiv.symm k).1
  have hmat_eq : ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • ((B i)ᴴ * B i).map MvPolynomial.C =
      (Sᴴ).map MvPolynomial.C * Matrix.diagonal w * S.map MvPolynomial.C := by
    apply Matrix.ext; intro p q
    symm
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.map_apply, Matrix.conjTranspose_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      smul_eq_mul, map_sum, map_mul, S, stackMat, Matrix.of_apply, w, Equiv.symm_apply_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hcb : gramPencilPoly B =
      ∑ I ∈ (Finset.univ : Finset (Fin (m * d))).powersetCard d,
        if hI : I.card = d then
          MvPolynomial.monomial (idxHist I)
            ((‖(S.submatrix (I.orderEmbOfFin hI) id).det‖ ^ 2 : ℝ) : ℂ)
        else 0 := by
    unfold gramPencilPoly
    rw [hmat_eq, det_mul_diag_mul_cauchy_binet]
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs with hI
    · let Cmap : ℂ →+* MvPolynomial (Fin m) ℂ := MvPolynomial.C
      have hA_det : (((Sᴴ).map Cmap).submatrix id (I.orderEmbOfFin hI)).det =
          Cmap (star (S.submatrix (I.orderEmbOfFin hI) id).det) := by
        have hsub : ((Sᴴ).map Cmap).submatrix id (I.orderEmbOfFin hI) =
            Cmap.mapMatrix ((S.submatrix (I.orderEmbOfFin hI) id)ᴴ) := by
          apply Matrix.ext; intro r c; simp [Matrix.conjTranspose_apply]
        rw [hsub, ← RingHom.map_det Cmap, Matrix.det_conjTranspose]
      have hB_det : ((S.map Cmap).submatrix (I.orderEmbOfFin hI) id).det =
          Cmap (S.submatrix (I.orderEmbOfFin hI) id).det := by
        have hsub : (S.map Cmap).submatrix (I.orderEmbOfFin hI) id =
            Cmap.mapMatrix (S.submatrix (I.orderEmbOfFin hI) id) := by
          apply Matrix.ext; intro r c; simp
        rw [hsub, ← RingHom.map_det Cmap]
      have hstar_mul : star (S.submatrix (I.orderEmbOfFin hI) id).det *
          (S.submatrix (I.orderEmbOfFin hI) id).det =
          ((‖(S.submatrix (I.orderEmbOfFin hI) id).det‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hA_det, hB_det, mul_assoc, ← map_mul, hstar_mul, prod_X_idx_eq_monomial_idxHist,
        mul_comm, MvPolynomial.C_mul_monomial, mul_one]
    · rfl
  have hcoeff : (gramPencilPoly B).coeff α =
      ∑ I ∈ ((Finset.univ : Finset (Fin (m * d))).powersetCard d).filter (fun I => idxHist I = α),
        if hI : I.card = d then
          ((‖(S.submatrix (I.orderEmbOfFin hI) id).det‖ ^ 2 : ℝ) : ℂ)
        else 0 := by
    rw [hcb, MvPolynomial.coeff_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs with hI hα hα
    · rw [MvPolynomial.coeff_monomial, if_pos hα]
    · rw [MvPolynomial.coeff_monomial, if_neg hα]
    · simp
    · simp
  constructor
  · rw [hcoeff, Complex.im_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    split_ifs with hI
    · exact Complex.ofReal_im _
    · exact Complex.zero_im
  · unfold gramCoeff
    rw [hcoeff, Complex.re_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs with hI
    · exact Complex.ofReal_re _
    · exact Complex.zero_re

lemma gramCoeff_nonneg {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℂ) (α : Fin m →₀ ℕ) :
    0 ≤ gramCoeff B α := by
  rw [(gramCoeff_eq_sum_submatrix B α).2]
  exact Finset.sum_nonneg fun I _ => by split_ifs <;> positivity

lemma gramCoeff_eq_zero_of_sum_ne {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    {α : Fin m →₀ ℕ} (hne : ∑ i : Fin m, α i ≠ d) :
    gramCoeff B α = 0 := by
  rw [(gramCoeff_eq_sum_submatrix B α).2]
  refine Finset.sum_eq_zero fun I hI => ?_
  have hmem := Finset.mem_filter.mp hI
  have hcard : I.card = d := (Finset.mem_powersetCard.mp hmem.1).2
  have hsum : ∑ i : Fin m, α i = d := by rw [← hmem.2, sum_idxHist, hcard]
  exact absurd hsum hne

lemma gramPencilPoly_unitary {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    {U W : Matrix (Fin d) (Fin d) ℂ}
    (hUl : Uᴴ * U = 1) (hWl : Wᴴ * W = 1) (_hWr : W * Wᴴ = 1) :
    gramPencilPoly (fun i => Uᴴ * B i * W) = gramPencilPoly B := by
  unfold gramPencilPoly
  have hUr : U * Uᴴ = 1 := unitary_right_of_left hUl
  have hterm : ∀ i : Fin m, (Uᴴ * B i * W)ᴴ * (Uᴴ * B i * W) = Wᴴ * ((B i)ᴴ * B i) * W := fun i => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul]
  let Cmap : ℂ →+* MvPolynomial (Fin m) ℂ := MvPolynomial.C
  have hsum : ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) •
        ((Uᴴ * B i * W)ᴴ * (Uᴴ * B i * W)).map Cmap =
      (Wᴴ).map Cmap *
        (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • ((B i)ᴴ * B i).map Cmap) *
        W.map Cmap := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hterm i, Matrix.map_mul, Matrix.map_mul, Matrix.mul_smul, Matrix.smul_mul]
  change (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) •
      ((Uᴴ * B i * W)ᴴ * (Uᴴ * B i * W)).map Cmap).det =
    (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • ((B i)ᴴ * B i).map Cmap).det
  rw [hsum, Matrix.det_mul, Matrix.det_mul]
  have hdWh : ((Wᴴ).map Cmap).det = Cmap Wᴴ.det := (RingHom.map_det Cmap Wᴴ).symm
  have hdW : (W.map Cmap).det = Cmap W.det := (RingHom.map_det Cmap W).symm
  have hWW : Wᴴ.det * W.det = 1 := by rw [← Matrix.det_mul, hWl, Matrix.det_one]
  rw [hdWh, hdW]
  set P := (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • ((B i)ᴴ * B i).map Cmap).det
  calc Cmap Wᴴ.det * P * Cmap W.det
      = (Cmap Wᴴ.det * Cmap W.det) * P := by ring
    _ = Cmap (Wᴴ.det * W.det) * P := by rw [map_mul]
    _ = P := by rw [hWW, map_one, one_mul]

lemma gramCoeff_unitary {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    {U W : Matrix (Fin d) (Fin d) ℂ}
    (hUl : Uᴴ * U = 1) (hWl : Wᴴ * W = 1) (hWr : W * Wᴴ = 1) (α : Fin m →₀ ℕ) :
    gramCoeff (fun i => Uᴴ * B i * W) α = gramCoeff B α := by
  unfold gramCoeff; rw [gramPencilPoly_unitary B hUl hWl hWr]

lemma detPencilPoly_unitary_eq {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (U W : Matrix (Fin d) (Fin d) ℂ) :
    detPencilPoly (fun i => Uᴴ * B i * W) = MvPolynomial.C (Uᴴ.det * W.det) * detPencilPoly B := by
  unfold detPencilPoly
  let Cmap : ℂ →+* MvPolynomial (Fin m) ℂ := MvPolynomial.C
  have hsum : ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • (Uᴴ * B i * W).map Cmap =
      (Uᴴ).map Cmap *
        (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • (B i).map Cmap) *
        W.map Cmap := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_smul, Matrix.smul_mul]
  change (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • (Uᴴ * B i * W).map Cmap).det =
    Cmap (Uᴴ.det * W.det) * (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • (B i).map Cmap).det
  rw [hsum, Matrix.det_mul, Matrix.det_mul]
  have hdUh : ((Uᴴ).map Cmap).det = Cmap Uᴴ.det := (RingHom.map_det Cmap Uᴴ).symm
  have hdW : (W.map Cmap).det = Cmap W.det := (RingHom.map_det Cmap W).symm
  rw [hdUh, hdW, map_mul]; ring

lemma detPencilPoly_unitary_norm {d m : ℕ} (B : Fin m → Matrix (Fin d) (Fin d) ℂ)
    {U W : Matrix (Fin d) (Fin d) ℂ}
    (hUl : Uᴴ * U = 1) (hWl : Wᴴ * W = 1) (α : Fin m →₀ ℕ) :
    ‖(detPencilPoly (fun i => Uᴴ * B i * W)).coeff α‖ = ‖(detPencilPoly B).coeff α‖ := by
  rw [detPencilPoly_unitary_eq, MvPolynomial.coeff_C_mul, norm_mul, norm_mul]
  have hnU : ‖Uᴴ.det‖ = 1 := by
    have h1 := congrArg (fun z : ℂ => ‖z‖) (by rw [← Matrix.det_mul, hUl, Matrix.det_one] : Uᴴ.det * U.det = 1)
    rw [norm_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.norm_conj, norm_one] at h1
    have hU1 : ‖U.det‖ = 1 := by nlinarith [norm_nonneg U.det]
    rw [Matrix.det_conjTranspose, Complex.star_def, Complex.norm_conj, hU1]
  have hnW : ‖W.det‖ = 1 := by
    have h1 := congrArg (fun z : ℂ => ‖z‖) (by rw [← Matrix.det_mul, hWl, Matrix.det_one] : Wᴴ.det * W.det = 1)
    rw [norm_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.norm_conj, norm_one] at h1
    nlinarith [norm_nonneg W.det]
  rw [hnU, hnW, one_mul, one_mul]

/-- The sum of all Gram coefficients `q_α` is bounded by `(avgFrobEnergy B) ^ d`. -/
theorem sum_gramCoeff_le_avgFrobEnergy_pow {d m : ℕ} (hd : 1 ≤ d)
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    ∑ α ∈ (gramPencilPoly B).support, gramCoeff B α ≤ (avgFrobEnergy B) ^ d := by
  have heval : MvPolynomial.eval (fun _ : Fin m => (1 : ℂ)) (gramPencilPoly B) =
      (∑ i : Fin m, (B i)ᴴ * B i).det := by
    unfold gramPencilPoly
    rw [RingHom.map_det]
    congr 1; ext p q
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      map_sum, map_mul, smul_eq_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, one_mul]
  have hsum_eq : ∑ α ∈ (gramPencilPoly B).support, gramCoeff B α =
      ((∑ i : Fin m, (B i)ᴴ * B i).det).re := by
    rw [← heval, MvPolynomial.eval_eq']
    simp only [one_pow, Finset.prod_const_one, mul_one, Complex.re_sum]
    rfl
  rw [hsum_eq]
  let S : Matrix (Fin d) (Fin d) ℂ := ∑ i : Fin m, (B i)ᴴ * B i
  have hS_herm : S.IsHermitian := by
    dsimp only [S]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  -- Spectral theorem on `S` (PSD!): `det S = ∏ ev ≤ (∑ ev / d)^d = (avgFrobEnergy B)^d`!
  let U : Matrix (Fin d) (Fin d) ℂ := (hS_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let ev : Fin d → ℝ := hS_herm.eigenvalues
  have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hS_herm.eigenvectorUnitary.2
  have hUr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hS_herm.eigenvectorUnitary.2
  have hspec : S = U * Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ := spectral_theorem_eq hS_herm
  have hev_nn : ∀ p : Fin d, 0 ≤ ev p := fun p => by
    let u : Fin d → ℂ := fun r => U r p
    have hun : star u ⬝ᵥ u = 1 := by
      have := congrFun (congrFun hUl p) p
      simpa [u, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Matrix.one_apply] using this
    have hSu : S *ᵥ u = (ev p : ℂ) • u := by
      ext r
      have h1 : S * U = U * Matrix.diagonal (fun q => (ev q : ℂ)) := by
        calc S * U = U * Matrix.diagonal (fun q => (ev q : ℂ)) * (Uᴴ * U) := by rw [hspec]; simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun q => (ev q : ℂ)) := by rw [hUl, Matrix.mul_one]
      have hmul := congrFun (congrFun h1 r) p
      rw [Matrix.mul_diagonal] at hmul
      simpa [u, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hmul
    have heq : (star u ⬝ᵥ S *ᵥ u).re = ev p := by
      rw [hSu, dotProduct_smul, hun, smul_eq_mul, mul_one, Complex.ofReal_re]
    rw [← heq]
    dsimp only [S]
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [dotProduct_conjTranspose_mul_self, re_dotProduct_star_self]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdet_eq : S.det.re = ∏ p : Fin d, ev p := by
    have h1 : S.det = ∏ p : Fin d, (ev p : ℂ) := by
      rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      have hUU : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hUr, Matrix.det_one]
      linear_combination (∏ p : Fin d, (ev p : ℂ)) * hUU
    rw [h1, ← Complex.ofReal_prod, Complex.ofReal_re]
  have htr_eq : ∑ p : Fin d, ev p = ∑ i : Fin m, frobNormSq (B i) := by
    have h1 : S.trace = ∑ p : Fin d, (ev p : ℂ) := by
      rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul, Matrix.trace_diagonal]
    have h2 : S.trace.re = ∑ p : Fin d, ev p := by
      rw [h1, Complex.re_sum]; simp_rw [Complex.ofReal_re]
    rw [← h2]
    dsimp only [S]
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => (frobNormSq_eq_trace_re (B i)).symm
  rw [hdet_eq]
  have ham := prod_le_avg_pow hd ev hev_nn
  rwa [htr_eq] at ham

/-- **Unitary adapted basis for any subspace `V ≤ (Fin d → ℂ)`**:
there exists a unitary matrix `U : Matrix (Fin d) (Fin d) ℂ` whose first `r = finrank ℂ V` columns
span `V` and whose remaining `d - r` columns are orthogonal to `V`. -/
lemma exists_unitary_of_submodule {d : ℕ} (V : Submodule ℂ (Fin d → ℂ)) :
    let r := Module.finrank ℂ V
    ∃ U : Matrix (Fin d) (Fin d) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ x ∈ V, ∀ j : Fin d, r ≤ j.1 → (Uᴴ *ᵥ x) j = 0) ∧
      (∀ j : Fin d, j.1 < r → (fun p => U p j) ∈ V) := by
  classical
  intro r
  let bV := Module.finBasis ℂ V
  let Bv : Matrix (Fin d) (Fin r) ℂ := Matrix.of fun p c => (bV c : Fin d → ℂ) p
  have hBv_range : LinearMap.range (Matrix.toLin' Bv) = V := by
    apply le_antisymm
    · rintro y ⟨c, rfl⟩
      have hdecomp : Matrix.toLin' Bv c = ∑ j : Fin r, c j • (bV j : Fin d → ℂ) := by
        ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Bv, mul_comm]
      rw [hdecomp]
      exact Submodule.sum_mem V fun j _ => V.smul_mem (c j) (bV j).2
    · intro v hv
      refine ⟨fun j => bV.repr ⟨v, hv⟩ j, ?_⟩
      ext p
      have hsum := bV.sum_repr ⟨v, hv⟩
      have hval := congrArg (fun x : V => (x : Fin d → ℂ) p) hsum
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
        Pi.smul_apply, smul_eq_mul] at hval
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Bv, mul_comm] using hval
  let S : Matrix (Fin d) (Fin d) ℂ := Bv * Bvᴴ
  have hS_herm : S.IsHermitian := by
    dsimp only [S]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  let U0 : Matrix (Fin d) (Fin d) ℂ := (hS_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let ev : Fin d → ℝ := hS_herm.eigenvalues
  have hU0l : U0ᴴ * U0 = 1 := Matrix.mem_unitaryGroup_iff'.mp hS_herm.eigenvectorUnitary.2
  have hU0r : U0 * U0ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hS_herm.eigenvectorUnitary.2
  have hspec : S = U0 * Matrix.diagonal (fun q => (ev q : ℂ)) * U0ᴴ := spectral_theorem_eq hS_herm
  have hcol_ev : ∀ j : Fin d, S *ᵥ (fun p => U0 p j) = (ev j : ℂ) • (fun p => U0 p j) := fun j => by
    ext p
    have h1 : S * U0 = U0 * Matrix.diagonal (fun q => (ev q : ℂ)) := by
      calc S * U0 = U0 * Matrix.diagonal (fun q => (ev q : ℂ)) * (U0ᴴ * U0) := by rw [hspec]; simp only [Matrix.mul_assoc]
        _ = U0 * Matrix.diagonal (fun q => (ev q : ℂ)) := by rw [hU0l, Matrix.mul_one]
    have hmul := congrFun (congrFun h1 p) j
    rw [Matrix.mul_diagonal] at hmul
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hmul
  -- `range S = range Bv = V`:
  have hS_range : LinearMap.range (Matrix.toLin' S) = V := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      rw [← hBv_range]; exact ⟨Bvᴴ *ᵥ x, by simp [S, Matrix.toLin'_apply, Matrix.mulVec_mulVec]⟩
    · -- `dim range S = d - dim ker S = d - dim ker Bvᴴ = dim range Bv = r`!
      have hker_eq : LinearMap.ker (Matrix.toLin' S) = LinearMap.ker (Matrix.toLin' Bvᴴ) := by
        ext x; simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
        constructor
        · intro hx
          have hnorm0 : (star (Bvᴴ *ᵥ x) ⬝ᵥ (Bvᴴ *ᵥ x)).re = 0 := by
            have h1 : star (Bvᴴ *ᵥ x) ⬝ᵥ (Bvᴴ *ᵥ x) = star x ⬝ᵥ (S *ᵥ x) := by
              dsimp only [S]
              calc star (Bvᴴ *ᵥ x) ⬝ᵥ (Bvᴴ *ᵥ x)
                  = ∑ j : Fin r, ∑ p : Fin d, star (star (Bv p j) * x p) * (Bvᴴ *ᵥ x) j := by
                      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
                        Complex.star_def, map_sum, Finset.sum_mul]
                _ = ∑ p : Fin d, star (x p) * ∑ j : Fin r, Bv p j * (Bvᴴ *ᵥ x) j := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun p _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j _ => by
                        simp only [Complex.star_def, map_mul, Complex.conj_conj]; ring
                _ = star x ⬝ᵥ ((Bv * Bvᴴ) *ᵥ x) := by
                      rw [← Matrix.mulVec_mulVec]; rfl
            rw [h1, hx, dotProduct_zero, Complex.zero_re]
          have hsum0 : ∑ j : Fin r, ‖(Bvᴴ *ᵥ x) j‖ ^ 2 = 0 := by
            rwa [re_dotProduct_star_self] at hnorm0
          ext j
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 j (Finset.mem_univ j)))
        · intro hx; dsimp only [S]; rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
      have hdim_range : Module.finrank ℂ (LinearMap.range (Matrix.toLin' S)) = r := by
        have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' S)
        have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' Bvᴴ)
        rw [hker_eq] at h1
        have hsurj : LinearMap.range (Matrix.toLin' Bvᴴ) = ⊤ := by
          -- `Bv` is injective ⇒ `Bvᴴ` is surjective (prove `finrank range Bvᴴ = r` via `Bvᴴ * Bv`!)
          have hker_Bv : LinearMap.ker (Matrix.toLin' (Bvᴴ * Bv)) = ⊥ := by
            rw [Submodule.eq_bot_iff]; intro c hc
            have hnorm0 : (star (Bv *ᵥ c) ⬝ᵥ (Bv *ᵥ c)).re = 0 := by
              have h1 : star (Bv *ᵥ c) ⬝ᵥ (Bv *ᵥ c) = star c ⬝ᵥ ((Bvᴴ * Bv) *ᵥ c) := by
                calc star (Bv *ᵥ c) ⬝ᵥ (Bv *ᵥ c)
                    = ∑ p : Fin d, ∑ j : Fin r, star (Bv p j * c j) * (Bv *ᵥ c) p := by
                        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, Finset.sum_mul]
                  _ = ∑ j : Fin r, star (c j) * ∑ p : Fin d, star (Bv p j) * (Bv *ᵥ c) p := by
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun j _ => ?_
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun p _ => by
                          simp only [Complex.star_def, map_mul]; ring
                  _ = star c ⬝ᵥ ((Bvᴴ * Bv) *ᵥ c) := by
                        rw [← Matrix.mulVec_mulVec]; rfl
              rw [h1, show (Bvᴴ * Bv) *ᵥ c = 0 from hc, dotProduct_zero, Complex.zero_re]
            rw [re_dotProduct_star_self] at hnorm0
            have hBvc0 : Bv *ᵥ c = 0 := by
              ext p; exact norm_eq_zero.mp (sq_eq_zero_iff.mp
                ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hnorm0 p (Finset.mem_univ p)))
            have hlin : ∑ j : Fin r, c j • bV j = 0 := by
              apply Subtype.ext; ext p
              have := congrFun hBvc0 p
              simpa [Bv, Matrix.mulVec, dotProduct, Submodule.coe_sum, Finset.sum_apply,
                Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm] using this
            have hzero := Fintype.linearIndependent_iff.mp bV.linearIndependent c hlin
            ext j; exact hzero j
          have hrange_BvBv : LinearMap.range (Matrix.toLin' (Bvᴴ * Bv)) = ⊤ := by
            have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (Bvᴴ * Bv))
            rw [hker_Bv, finrank_bot, add_zero] at hrn
            exact Submodule.eq_top_of_finrank_eq hrn
          rw [eq_top_iff, ← hrange_BvBv]
          rintro y ⟨c, rfl⟩; exact ⟨Bv *ᵥ c, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]⟩
        rw [hsurj, finrank_top, Module.finrank_fin_fun] at h2
        omega
      have hsub : LinearMap.range (Matrix.toLin' S) ≤ V := by
        rintro y ⟨x, rfl⟩
        rw [← hBv_range]; exact ⟨Bvᴴ *ᵥ x, by simp [S, Matrix.toLin'_apply, Matrix.mulVec_mulVec]⟩
      exact (Submodule.eq_of_le_of_finrank_eq hsub hdim_range).ge
  -- Count `posSet = {j : Fin d | ev j ≠ 0}`: its cardinality equals `finrank range S = r`!
  let posSet : Finset (Fin d) := Finset.univ.filter (fun j => ev j ≠ 0)
  have hpos_card : posSet.card = r := by
    have hU0h_unit : IsUnit U0ᴴ.det := isUnit_iff_ne_zero.mpr fun h0 => by
      have h1 := congrArg Matrix.det hU0r; rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
      exact one_ne_zero h1.symm
    have hU0_inj : Function.Injective (Matrix.toLin' U0) := fun x y hxy => by
      have := congrArg (U0ᴴ *ᵥ ·) hxy
      simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hU0l] using this
    have hdim_diag : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (Matrix.diagonal (fun q => (ev q : ℂ))))) = r := by
      have hrange_eq : LinearMap.range (Matrix.toLin' S) =
          Submodule.map (Matrix.toLin' U0) (LinearMap.range (Matrix.toLin' (Matrix.diagonal (fun q => (ev q : ℂ))))) := by
        have hsurj : LinearMap.range (Matrix.toLin' U0ᴴ) = ⊤ := by
          rw [Submodule.eq_top_iff']; intro y; exact ⟨U0 *ᵥ y, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hU0l]⟩
        rw [hspec, Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.range_comp, hsurj, Submodule.map_top,
          LinearMap.range_comp]
      have h1 := (Submodule.equivMapOfInjective (Matrix.toLin' U0) hU0_inj
        (LinearMap.range (Matrix.toLin' (Matrix.diagonal (fun q => (ev q : ℂ)))))).finrank_eq
      rw [← hrange_eq, hS_range] at h1
      exact h1
    let eR : LinearMap.range (Matrix.toLin' (Matrix.diagonal (fun q => (ev q : ℂ)))) ≃ₗ[ℂ] (posSet → ℂ) :=
      { toFun := fun ⟨y, _⟩ j => y j.1
        invFun := fun f => ⟨fun q => if hq : q ∈ posSet then f ⟨q, hq⟩ else 0,
          ⟨fun q => if hq : q ∈ posSet then (ev q : ℂ)⁻¹ * f ⟨q, hq⟩ else 0, by
            ext q; simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
            by_cases hq : q ∈ posSet
            · have hne : (ev q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp hq).2
              simp [hq, mul_inv_cancel_left₀ hne]
            · simp [hq]⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun ⟨y, hy⟩ => by
          obtain ⟨x, rfl⟩ := hy
          ext q; simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
          by_cases hq : q ∈ posSet
          · simp [hq]
          · have h0 : ev q = 0 := by simpa [posSet] using hq
            simp [hq, h0]
        right_inv := fun f => by ext ⟨q, hq⟩; simp [hq] }
    have h2 := LinearEquiv.finrank_eq eR
    rw [hdim_diag, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h2
    exact h2.symm
  -- Permute columns of `U0` so `posSet` occupies indices `0, …, r - 1` and `posSetᶜ` occupies `r, …, d - 1`!
  have hle_d : r ≤ d := by
    have := Submodule.finrank_le V; simpa using this
  have hcompl_card : posSetᶜ.card = d - r := by
    have := Finset.card_add_card_compl posSet
    rw [Fintype.card_fin, hpos_card] at this; omega
  obtain ⟨ePos⟩ := Fintype.truncEquivFinOfCardEq (show Fintype.card posSet = r by rw [Fintype.card_coe, hpos_card])
  obtain ⟨eZero⟩ := Fintype.truncEquivFinOfCardEq (show Fintype.card (posSetᶜ : Finset (Fin d)) = d - r by rw [Fintype.card_coe, hcompl_card])
  let eSum : Fin d ≃ Fin r ⊕ Fin (d - r) :=
    (finCongr (show d = r + (d - r) by omega)).trans finSumFinEquiv.symm
  let σ : Equiv.Perm (Fin d) :=
    { toFun := fun j => match eSum j with
        | Sum.inl a => (ePos.symm a).1
        | Sum.inr b => (eZero.symm b).1
      invFun := fun q => if hq : q ∈ posSet then eSum.symm (Sum.inl (ePos ⟨q, hq⟩))
        else eSum.symm (Sum.inr (eZero ⟨q, Finset.mem_compl.mpr hq⟩))
      left_inv := fun j => by
        dsimp only
        cases h : eSum j with
        | inl a =>
          have hm : (ePos.symm a).1 ∈ posSet := (ePos.symm a).2
          rw [dif_pos hm]
          have heta : (⟨(ePos.symm a).1, hm⟩ : posSet) = ePos.symm a := Subtype.ext rfl
          rw [heta, Equiv.apply_symm_apply, ← h, Equiv.symm_apply_apply]
        | inr b =>
          have hm : (eZero.symm b).1 ∉ posSet := Finset.mem_compl.mp (eZero.symm b).2
          rw [dif_neg hm]
          have heta : (⟨(eZero.symm b).1, Finset.mem_compl.mpr hm⟩ : (posSetᶜ : Finset (Fin d))) = eZero.symm b :=
            Subtype.ext rfl
          rw [heta, Equiv.apply_symm_apply, ← h, Equiv.symm_apply_apply]
      right_inv := fun q => by
        by_cases hq : q ∈ posSet
        · simp [hq]
        · simp [hq] }
  let U : Matrix (Fin d) (Fin d) ℂ := U0.submatrix id σ
  have hUl : Uᴴ * U = 1 := by
    ext a b
    have h := congrFun (congrFun hU0l (σ a)) (σ b)
    simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, σ.injective.eq_iff] using h
  have hUr : U * Uᴴ = 1 := by
    ext a b
    have h := congrFun (congrFun hU0r a) b
    rw [Matrix.mul_apply] at h ⊢
    calc ∑ k : Fin d, U a k * Uᴴ k b
        = ∑ k : Fin d, U0 a (σ k) * U0ᴴ (σ k) b := rfl
      _ = ∑ k : Fin d, U0 a k * U0ᴴ k b :=
          Fintype.sum_equiv σ (fun k => U0 a (σ k) * U0ᴴ (σ k) b) (fun k => U0 a k * U0ᴴ k b) (fun _ => rfl)
      _ = (1 : Matrix (Fin d) (Fin d) ℂ) a b := h
  have hσ_lt : ∀ j : Fin d, j.1 < r → σ j ∈ posSet := fun j hj => by
    change (match eSum j with | Sum.inl a => (ePos.symm a).1 | Sum.inr b => (eZero.symm b).1) ∈ posSet
    have he : eSum j = Sum.inl ⟨j.1, hj⟩ := by
      apply eSum.symm.injective
      ext; simp [eSum, finSumFinEquiv_apply_left]
    rw [he]; exact (ePos.symm ⟨j.1, hj⟩).2
  have hσ_ge : ∀ j : Fin d, r ≤ j.1 → σ j ∉ posSet := fun j hj => by
    change (match eSum j with | Sum.inl a => (ePos.symm a).1 | Sum.inr b => (eZero.symm b).1) ∉ posSet
    have hjd := j.2
    have he : eSum j = Sum.inr ⟨j.1 - r, by omega⟩ := by
      apply eSum.symm.injective
      ext; simp [eSum, finSumFinEquiv_apply_right]; omega
    rw [he]; exact Finset.mem_compl.mp (eZero.symm ⟨j.1 - r, by omega⟩).2
  refine ⟨U, hUl, hUr, fun x hx j hj => ?_, fun j hj => ?_⟩
  · -- `σ j ∉ posSet` ⇒ `ev (σ j) = 0` ⇒ `S *ᵥ u = 0` ⇒ `Bvᴴ *ᵥ u = 0` ⇒ `star u ⬝ᵥ x = 0`!
    have hev0 : ev (σ j) = 0 := by simpa [posSet] using hσ_ge j hj
    have hSu0 : S *ᵥ (fun p => U0 p (σ j)) = 0 := by rw [hcol_ev (σ j), hev0]; simp
    have hBvu0 : Bvᴴ *ᵥ (fun p => U0 p (σ j)) = 0 := by
      have hnorm0 : (star (Bvᴴ *ᵥ (fun p => U0 p (σ j))) ⬝ᵥ (Bvᴴ *ᵥ (fun p => U0 p (σ j)))).re = 0 := by
        have h1 : star (Bvᴴ *ᵥ (fun p => U0 p (σ j))) ⬝ᵥ (Bvᴴ *ᵥ (fun p => U0 p (σ j))) =
            star (fun p => U0 p (σ j)) ⬝ᵥ (S *ᵥ (fun p => U0 p (σ j))) := by
          dsimp only [S]
          calc star (Bvᴴ *ᵥ (fun p => U0 p (σ j))) ⬝ᵥ (Bvᴴ *ᵥ (fun p => U0 p (σ j)))
              = ∑ a : Fin r, ∑ p : Fin d, star (star (Bv p a) * U0 p (σ j)) * (Bvᴴ *ᵥ (fun p => U0 p (σ j))) a := by
                  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
                    Complex.star_def, map_sum, Finset.sum_mul]
            _ = ∑ p : Fin d, star (U0 p (σ j)) * ∑ a : Fin r, Bv p a * (Bvᴴ *ᵥ (fun p => U0 p (σ j))) a := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => by
                    simp only [Complex.star_def, map_mul, Complex.conj_conj]; ring
            _ = star (fun p => U0 p (σ j)) ⬝ᵥ ((Bv * Bvᴴ) *ᵥ (fun p => U0 p (σ j))) := by
                  rw [← Matrix.mulVec_mulVec]; rfl
        rw [h1, hSu0, dotProduct_zero, Complex.zero_re]
      have hsum0 : ∑ a : Fin r, ‖(Bvᴴ *ᵥ (fun p => U0 p (σ j))) a‖ ^ 2 = 0 := by
        rwa [re_dotProduct_star_self] at hnorm0
      ext a; exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 a (Finset.mem_univ a)))
    rw [← hBv_range] at hx; obtain ⟨c, rfl⟩ := hx
    change ∑ p : Fin d, star (U0 p (σ j)) * (Bv *ᵥ c) p = 0
    have hcalc : ∑ p : Fin d, star (U0 p (σ j)) * (Bv *ᵥ c) p =
        ∑ a : Fin r, star ((Bvᴴ *ᵥ (fun p => U0 p (σ j))) a) * c a := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def,
        map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => by
        simp only [Complex.conj_conj]; ring
    rw [hcalc, hBvu0]; simp
  · -- `σ j ∈ posSet` ⇒ `ev (σ j) ≠ 0` ⇒ `u = (ev (σ j))⁻¹ • (S *ᵥ u) ∈ range S = V`!
    have hev_ne : (ev (σ j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Finset.mem_filter.mp (hσ_lt j hj)).2
    have hu_eq : (fun p => U p j) = (ev (σ j) : ℂ)⁻¹ • (S *ᵥ (fun p => U0 p (σ j))) := by
      rw [hcol_ev (σ j), smul_smul, inv_mul_cancel₀ hev_ne, one_smul]; rfl
    rw [hu_eq, ← hS_range]
    exact (LinearMap.range _).smul_mem _ ⟨fun p => U0 p (σ j), rfl⟩

/-- **Rank bound on subset degree in `detPencilPoly`**:
for any subset `S : Finset (Fin m)` and exponent `α : Fin m →₀ ℕ`,
if `finrank (⨆ i ∈ S, range (B i)) < ∑ i ∈ S, α i` OR
`finrank (⨆ i ∈ S, range (B i)ᴴ) < ∑ i ∈ S, α i`, then `(detPencilPoly B).coeff α = 0`. -/
lemma detPencilPoly_coeff_eq_zero_of_lt_degOnSet {d m : ℕ}
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ) (S : Finset (Fin m)) (α : Fin m →₀ ℕ)
    (hlt : Module.finrank ℂ (↥(⨆ i ∈ S, LinearMap.range (Matrix.toLin' (B i)) :
        Submodule ℂ (Fin d → ℂ))) < ∑ i ∈ S, α i ∨
      Module.finrank ℂ (↥(⨆ i ∈ S, LinearMap.range (Matrix.toLin' (B i)ᴴ) :
        Submodule ℂ (Fin d → ℂ))) < ∑ i ∈ S, α i) :
    (detPencilPoly B).coeff α = 0 := by
  classical
  -- Prove the target-space case, and reduce the source-space case via transpose + conjugate!
  have htarget : ∀ (C : Fin m → Matrix (Fin d) (Fin d) ℂ),
      Module.finrank ℂ (↥(⨆ i ∈ S, LinearMap.range (Matrix.toLin' (C i)) :
        Submodule ℂ (Fin d → ℂ))) < ∑ i ∈ S, α i → (detPencilPoly C).coeff α = 0 := by
    intro C hltC
    let V : Submodule ℂ (Fin d → ℂ) := ⨆ i ∈ S, LinearMap.range (Matrix.toLin' (C i))
    let r := Module.finrank ℂ V
    obtain ⟨U, hUl, _, hUorth, _⟩ := exists_unitary_of_submodule V
    let C' : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i => Uᴴ * C i * 1
    have hC'_bot : ∀ i ∈ S, ∀ p q : Fin d, r ≤ p.1 → C' i p q = 0 := fun i hi p q hp => by
      have hcol : (fun k => C i k q) ∈ V :=
        Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
          ⟨Pi.single q (1 : ℂ), by ext k; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]⟩)
      have h0 := hUorth (fun k => C i k q) hcol p hp
      simpa [C', Matrix.mul_one, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h0
    -- By unitary invariance it suffices to prove `(detPencilPoly C').coeff α = 0`!
    suffices h0 : (detPencilPoly C').coeff α = 0 by
      have hn := detPencilPoly_unitary_norm C hUl (by simp : (1 : Matrix (Fin d) (Fin d) ℂ)ᴴ * 1 = 1) α
      rw [h0, norm_zero] at hn
      exact norm_eq_zero.mp hn.symm
    -- Expand `detPencilPoly C'` via `Matrix.det_apply`: every summand `∏ p, (∑ i, X_i * C' i p (σ p))`
    -- has `S`-degree at most `r` because rows `p.1 ≥ r` have ZERO `S`-terms!
    unfold detPencilPoly
    rw [Matrix.det_apply, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul,
      show (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin m) ℂ)) = MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) by simp,
      MvPolynomial.coeff_C_mul]
    suffices hprod0 : (∏ p : Fin d, (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) •
        (C' i).map MvPolynomial.C) (σ p) p).coeff α = 0 by
      rw [hprod0, mul_zero]
    -- Rewrite each factor as `∑ i, MvPolynomial.monomial (Finsupp.single i 1) (C' i (σ p) p)` and expand `Fintype.prod_sum`!
    have hfac : ∀ p : Fin d, (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) •
        (C' i).map MvPolynomial.C) (σ p) p =
        ∑ i : Fin m, MvPolynomial.monomial (Finsupp.single i 1) (C' i (σ p) p) := fun p => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => by
        rw [MvPolynomial.X, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
    simp_rw [hfac, Fintype.prod_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun f _ => ?_
    have hpm : ∏ p : Fin d, MvPolynomial.monomial (Finsupp.single (f p) 1) (C' (f p) (σ p) p) =
        MvPolynomial.monomial (∑ p : Fin d, Finsupp.single (f p) 1) (∏ p : Fin d, C' (f p) (σ p) p) := by
      have hgen : ∀ s : Finset (Fin d),
          ∏ p ∈ s, MvPolynomial.monomial (Finsupp.single (f p) 1) (C' (f p) (σ p) p) =
            MvPolynomial.monomial (∑ p ∈ s, Finsupp.single (f p) 1) (∏ p ∈ s, C' (f p) (σ p) p) := fun s => by
        induction s using Finset.cons_induction with
        | empty => simp [MvPolynomial.monomial_zero']
        | cons a s ha ih =>
          rw [Finset.prod_cons, ih, MvPolynomial.monomial_mul_monomial, Finset.sum_cons, Finset.prod_cons]
      exact hgen Finset.univ
    rw [hpm, MvPolynomial.coeff_monomial]
    split_ifs with hα_eq
    · -- Since `∑ i ∈ S, α i > r`, some `p` has `f p ∈ S` AND `(σ p).1 ≥ r`, forcing `C' (f p) (σ p) p = 0`!
      have hcard_S : (Finset.univ.filter fun p : Fin d => f p ∈ S).card = ∑ i ∈ S, α i := by
        have hsum_f : ∀ i : Fin m, (∑ p : Fin d, Finsupp.single (f p) 1) i =
            (Finset.univ.filter fun p : Fin d => f p = i).card := fun i => by
          rw [finsupp_sum_apply]
          simp_rw [Finsupp.single_apply, Finset.sum_boole]; simp
        calc (Finset.univ.filter fun p : Fin d => f p ∈ S).card
            = ∑ i ∈ S, (Finset.univ.filter fun p : Fin d => f p = i).card := by
                rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ.filter fun p : Fin d => f p ∈ S)
                  (t := S) (fun p hp => (Finset.mem_filter.mp hp).2)]
                refine Finset.sum_congr rfl fun i hi => by
                  congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
          _ = ∑ i ∈ S, α i := Finset.sum_congr rfl fun i _ => by rw [← hsum_f i, hα_eq]
      have hr_le_d : r ≤ d := by simpa [r, Module.finrank_fin_fun] using Submodule.finrank_le V
      have hcard_lt : (Finset.univ.filter fun p : Fin d => (σ p).1 < r).card ≤ r := by
        have hinj : (Finset.univ.filter fun p : Fin d => (σ p).1 < r).card =
            (Finset.univ.filter fun q : Fin d => q.1 < r).card := by
          refine Finset.card_bij (fun p _ => σ p) (fun p hp => by simpa using hp)
            (fun p₁ _ p₂ _ h => σ.injective h) (fun q hq => ⟨σ.symm q, by simpa using hq, by simp⟩)
        rw [hinj]
        have hsub : Finset.univ.filter (fun q : Fin d => q.1 < r) ⊆
            Finset.image (fun a : Fin r => (⟨a.1, lt_of_lt_of_le a.2 hr_le_d⟩ : Fin d)) Finset.univ := by
          intro q hq
          have hqr : q.1 < r := (Finset.mem_filter.mp hq).2
          exact Finset.mem_image.mpr ⟨⟨q.1, hqr⟩, Finset.mem_univ _, rfl⟩
        exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
      have hex_p : ∃ p : Fin d, f p ∈ S ∧ r ≤ (σ p).1 := by
        by_contra hno; push Not at hno
        have hsub : (Finset.univ.filter fun p : Fin d => f p ∈ S) ⊆
            (Finset.univ.filter fun p : Fin d => (σ p).1 < r) :=
          fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ p, hno p (Finset.mem_filter.mp hp).2⟩
        have := Finset.card_le_card hsub
        have hr_lt : r < ∑ i ∈ S, α i := hltC
        omega
      obtain ⟨p0, hp0S, hp0r⟩ := hex_p
      exact Finset.prod_eq_zero (Finset.mem_univ p0) (hC'_bot (f p0) hp0S (σ p0) p0 hp0r)
    · rfl
  rcases hlt with h1 | h2
  · exact htarget B h1
  · -- Source-space case: apply `htarget` to `B' i := (B i)ᴴ` (since `(detPencilPoly B').coeff α = star ((detPencilPoly B).coeff α)`)!
    have h0 := htarget (fun i => (B i)ᴴ) h2
    have hconj : (detPencilPoly (fun i => (B i)ᴴ)).coeff α = star ((detPencilPoly B).coeff α) := by
      have hpoly : detPencilPoly (fun i => (B i)ᴴ) = MvPolynomial.map (starRingEnd ℂ) (detPencilPoly B) := by
        unfold detPencilPoly
        rw [← Matrix.det_transpose]
        let Cmap : ℂ →+* MvPolynomial (Fin m) ℂ := MvPolynomial.C
        let fStar : MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin m) ℂ := MvPolynomial.map (starRingEnd ℂ)
        have hT : (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • ((B i)ᴴ).map Cmap)ᵀ =
            fStar.mapMatrix (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • (B i).map Cmap) := by
          apply Matrix.ext; intro p q
          simp [Matrix.transpose_apply, Matrix.sum_apply, Matrix.conjTranspose_apply, map_sum, map_mul, Cmap, fStar]
        rw [hT, ← RingHom.map_det fStar]
      rw [hpoly, MvPolynomial.coeff_map]; rfl
    rw [hconj] at h0
    simpa using congrArg star h0

/-- **Hadamard determinant inequality for unit-column matrices**:
if every column of `V : Matrix (Fin n) (Fin n) ℂ` has squared Euclidean norm `≤ 1`,
then `‖V.det‖ ^ 2 ≤ 1`. -/
lemma norm_det_sq_le_one_of_col_norm_le_one {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ)
    (hcol : ∀ c : Fin n, ∑ r : Fin n, ‖V r c‖ ^ 2 ≤ 1) :
    ‖V.det‖ ^ 2 ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_ge1 : 1 ≤ n := by omega
    have hgram := sum_gramCoeff_le_avgFrobEnergy_pow hn_ge1 (fun _ : Fin 1 => V)
    -- Wait: simpler! `det (Vᴴ * V) ≤ (Tr(Vᴴ * V) / n)^n ≤ 1^n = 1` directly via `spectral_theorem_eq`!
    let S : Matrix (Fin n) (Fin n) ℂ := Vᴴ * V
    have hS_herm : S.IsHermitian := by
      dsimp only [S]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    let U : Matrix (Fin n) (Fin n) ℂ := (hS_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    let ev : Fin n → ℝ := hS_herm.eigenvalues
    have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hS_herm.eigenvectorUnitary.2
    have hUr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hS_herm.eigenvectorUnitary.2
    have hspec : S = U * Matrix.diagonal (fun p => (ev p : ℂ)) * Uᴴ := spectral_theorem_eq hS_herm
    have hev_nn : ∀ p : Fin n, 0 ≤ ev p := fun p => by
      let u : Fin n → ℂ := fun r => U r p
      have hun : star u ⬝ᵥ u = 1 := by
        have := congrFun (congrFun hUl p) p
        simpa [u, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply, Matrix.one_apply] using this
      have hSu : S *ᵥ u = (ev p : ℂ) • u := by
        ext r
        have h1 : S * U = U * Matrix.diagonal (fun q => (ev q : ℂ)) := by
          calc S * U = U * Matrix.diagonal (fun q => (ev q : ℂ)) * (Uᴴ * U) := by rw [hspec]; simp only [Matrix.mul_assoc]
            _ = U * Matrix.diagonal (fun q => (ev q : ℂ)) := by rw [hUl, Matrix.mul_one]
        have hmul := congrFun (congrFun h1 r) p
        rw [Matrix.mul_diagonal] at hmul
        simpa [u, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hmul
      have heq : (star u ⬝ᵥ S *ᵥ u).re = ev p := by
        rw [hSu, dotProduct_smul, hun, smul_eq_mul, mul_one, Complex.ofReal_re]
      rw [← heq]; dsimp only [S]
      rw [dotProduct_conjTranspose_mul_self, re_dotProduct_star_self]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hdet_eq : ‖V.det‖ ^ 2 = ∏ p : Fin n, ev p := by
      have h1 : S.det = ∏ p : Fin n, (ev p : ℂ) := by
        rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
        have hUU : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hUr, Matrix.det_one]
        linear_combination (∏ p : Fin n, (ev p : ℂ)) * hUU
      have h2 : S.det = ((‖V.det‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [S]
        rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      have h3 := congrArg Complex.re (h2.symm.trans h1)
      rw [Complex.ofReal_re, ← Complex.ofReal_prod, Complex.ofReal_re] at h3
      exact h3
    have htr_le : ∑ p : Fin n, ev p ≤ (n : ℝ) := by
      have h1 : S.trace = ∑ p : Fin n, (ev p : ℂ) := by
        rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUl, Matrix.one_mul, Matrix.trace_diagonal]
      have h2 : ∑ p : Fin n, ev p = ∑ c : Fin n, ∑ r : Fin n, ‖V r c‖ ^ 2 := by
        have hre := congrArg Complex.re h1
        rw [Complex.re_sum] at hre
        simp_rw [Complex.ofReal_re] at hre
        rw [← hre]
        dsimp only [S, Matrix.trace, Matrix.diag]
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun r _ => by
          rw [Matrix.conjTranspose_apply, Complex.star_def, re_conj_mul_self]
      rw [h2]
      calc ∑ c : Fin n, ∑ r : Fin n, ‖V r c‖ ^ 2
          ≤ ∑ _c : Fin n, (1 : ℝ) := Finset.sum_le_sum fun c _ => hcol c
        _ = (n : ℝ) := by simp
    rw [hdet_eq]
    have ham := prod_le_avg_pow hn_ge1 ev hev_nn
    have havg_le1 : (∑ p : Fin n, ev p) / (n : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by omega))).mpr htr_le
    exact ham.trans ((pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => hev_nn _)
      (Nat.cast_nonneg n)) havg_le1 n).trans (by simp))

/-- **Fully-used block inequality**: if `∑ i, rank (A i) = r` and `α i = rank (A i)` for all `i`,
then `‖(detPencilPoly A).coeff α‖ ^ 2 ≤ gramCoeff A α`. -/
lemma fully_used_coeff_sq_le_gram {r k : ℕ}
    (A : Fin k → Matrix (Fin r) (Fin r) ℂ)
    (hsum_rk : ∑ i : Fin k, Module.finrank ℂ (LinearMap.range (Matrix.toLin' (A i))) = r) :
    let α : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm
      (fun i => Module.finrank ℂ (LinearMap.range (Matrix.toLin' (A i))))
    ‖(detPencilPoly A).coeff α‖ ^ 2 ≤ gramCoeff A α := by
  classical
  intro α
  let rk : Fin k → ℕ := fun i => Module.finrank ℂ (LinearMap.range (Matrix.toLin' (A i)))
  -- Factor each `A i = V i * X i` where `V i : Fin r × Fin (rk i)` has orthonormal columns!
  have hfac : ∀ i : Fin k, ∃ (Vi : Matrix (Fin r) (Fin (rk i)) ℂ) (Xi : Matrix (Fin (rk i)) (Fin r) ℂ),
      Viᴴ * Vi = 1 ∧ A i = Vi * Xi := fun i => by
    obtain ⟨Ui, hUil, hUir, hUiorth, _⟩ := exists_unitary_of_submodule (LinearMap.range (Matrix.toLin' (A i)))
    have hrk_le : rk i ≤ r := by
      have := Submodule.finrank_le (LinearMap.range (Matrix.toLin' (A i))); simpa [rk] using this
    let Vi : Matrix (Fin r) (Fin (rk i)) ℂ := Matrix.of fun p a => Ui p ⟨a.1, lt_of_lt_of_le a.2 hrk_le⟩
    let Xi : Matrix (Fin (rk i)) (Fin r) ℂ := Viᴴ * A i
    refine ⟨Vi, Xi, ?_, ?_⟩
    · ext a b
      have h := congrFun (congrFun hUil ⟨a.1, lt_of_lt_of_le a.2 hrk_le⟩) ⟨b.1, lt_of_lt_of_le b.2 hrk_le⟩
      simpa [Vi, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.ext_iff] using h
    · -- `Vi * Viᴴ * A i = Ui * Uiᴴ * A i = A i` because rows `≥ rk i` of `Uiᴴ * A i` vanish!
      have hbot0 : ∀ j : Fin r, rk i ≤ j.1 → ∀ c : Fin r, (Uiᴴ * A i) j c = 0 := fun j hj c => by
        have hcol : (fun p => A i p c) ∈ LinearMap.range (Matrix.toLin' (A i)) :=
          ⟨Pi.single c (1 : ℂ), by ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hUiorth _ hcol j hj
      calc A i = Ui * (Uiᴴ * A i) := by rw [← Matrix.mul_assoc, hUir, Matrix.one_mul]
        _ = Vi * Xi := by
            ext p c
            rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin r => j.1 < rk i)]
            have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin r => ¬ j.1 < rk i),
                Ui p j * (Uiᴴ * A i) j c = 0 :=
              Finset.sum_eq_zero fun j hj => by
                rw [hbot0 j (by have := (Finset.mem_filter.mp hj).2; omega) c, mul_zero]
            rw [htail, add_zero, Matrix.mul_apply]
            refine Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (rk i) → ℕ) h))
              (fun a _ => ⟨⟨a.1, lt_of_lt_of_le a.2 hrk_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
              (fun j _ => by simp only [Xi, Vi, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply])
  choose V X hV_iso hA_eq using hfac
  -- Concatenate `V i` horizontally into `V0 : Matrix (Fin r) (Fin r) ℂ` and stack `X i` vertically into `X0`!
  let idxType := Σ i : Fin k, Fin (rk i)
  have hcard_idx : Fintype.card idxType = r := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hsum_rk
  let eIdx : idxType ≃ Fin r := Fintype.equivFinOfCardEq hcard_idx
  let V0 : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun p q => V (eIdx.symm q).1 p (eIdx.symm q).2
  let X0 : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun p q => X (eIdx.symm p).1 (eIdx.symm p).2 q
  let D_X : Matrix (Fin r) (Fin r) (MvPolynomial (Fin k) ℂ) :=
    Matrix.diagonal fun q => MvPolynomial.X (eIdx.symm q).1
  have hprod_X : ∏ q : Fin r, (MvPolynomial.X (eIdx.symm q).1 : MvPolynomial (Fin k) ℂ) =
      MvPolynomial.monomial α 1 := by
    rw [Fintype.prod_equiv eIdx.symm (fun q => (MvPolynomial.X (eIdx.symm q).1 : MvPolynomial (Fin k) ℂ))
      (fun x : (i : Fin k) × Fin (rk i) => (MvPolynomial.X x.1 : MvPolynomial (Fin k) ℂ)) (fun _ => rfl)]
    rw [Fintype.prod_sigma]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hα_eq : α = ∑ i : Fin k, Finsupp.single i (rk i) := by
      ext i; rw [finsupp_sum_apply, Finset.sum_eq_single i]
      · simp [α, Finsupp.equivFunOnFinite_symm_apply_apply, rk]
      · intro j _ hne; simp [Finsupp.single_apply, hne]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hα_eq]
    have hgen : ∀ s : Finset (Fin k),
        ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) ^ (rk i) =
          MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i (rk i)) 1 := fun s => by
      induction s using Finset.cons_induction with
      | empty => simp [MvPolynomial.monomial_zero']
      | cons a s ha ih =>
        rw [Finset.prod_cons, ih, Finset.sum_cons, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, one_mul]
    exact hgen Finset.univ
  let Cmap : ℂ →+* MvPolynomial (Fin k) ℂ := MvPolynomial.C
  -- `detPencilPoly A = C (V0.det * X0.det) * monomial α 1`:
  have hdetA : detPencilPoly A = MvPolynomial.monomial α (V0.det * X0.det) := by
    unfold detPencilPoly
    have hmat : ∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) • (A i).map Cmap =
        V0.map Cmap * D_X * X0.map Cmap := by
      apply Matrix.ext; intro p q
      symm
      dsimp only [D_X]
      rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
      rw [← eIdx.sum_comp, Fintype.sum_sigma, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, V0, X0, Matrix.of_apply, Equiv.symm_apply_apply]
      rw [hA_eq i, Matrix.mul_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by
        have hia : eIdx.symm (eIdx ⟨i, a⟩) = ⟨i, a⟩ := Equiv.symm_apply_apply eIdx ⟨i, a⟩
        rw [hia, map_mul]; ring
    change (∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) • (A i).map Cmap).det = _
    have hdV0 : (V0.map Cmap).det = Cmap V0.det := (RingHom.map_det Cmap V0).symm
    have hdX0 : (X0.map Cmap).det = Cmap X0.det := (RingHom.map_det Cmap X0).symm
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hdV0, hdX0, hprod_X]
    rw [mul_assoc, mul_comm (MvPolynomial.monomial α 1), ← mul_assoc, ← map_mul,
      MvPolynomial.C_mul_monomial, mul_one]
  -- `gramPencilPoly A = C (‖X0.det‖^2) * monomial α 1`:
  have hgramA : gramPencilPoly A = MvPolynomial.monomial α ((‖X0.det‖ ^ 2 : ℝ) : ℂ) := by
    unfold gramPencilPoly
    have hAi_gram : ∀ i : Fin k, (A i)ᴴ * A i = (X i)ᴴ * X i := fun i => by
      rw [hA_eq i, Matrix.conjTranspose_mul]
      calc (X i)ᴴ * (V i)ᴴ * (V i * X i)
          = (X i)ᴴ * ((V i)ᴴ * V i) * X i := by simp only [Matrix.mul_assoc]
        _ = (X i)ᴴ * X i := by rw [hV_iso i, Matrix.mul_one]
    have hmat : ∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) • ((A i)ᴴ * A i).map Cmap =
        (X0ᴴ).map Cmap * D_X * X0.map Cmap := by
      apply Matrix.ext; intro p q
      symm
      dsimp only [D_X]
      rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
      rw [← eIdx.sum_comp, Fintype.sum_sigma, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.conjTranspose_apply, smul_eq_mul, X0, Matrix.of_apply,
        Equiv.symm_apply_apply]
      rw [hAi_gram i, Matrix.mul_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by
        have hia : eIdx.symm (eIdx ⟨i, a⟩) = ⟨i, a⟩ := Equiv.symm_apply_apply eIdx ⟨i, a⟩
        rw [hia, Matrix.conjTranspose_apply, map_mul]; ring
    change (∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) • ((A i)ᴴ * A i).map Cmap).det = _
    have hdX0h : ((X0ᴴ).map Cmap).det = Cmap X0ᴴ.det := (RingHom.map_det Cmap X0ᴴ).symm
    have hdX0 : (X0.map Cmap).det = Cmap X0.det := (RingHom.map_det Cmap X0).symm
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hdX0h, hdX0, hprod_X, Matrix.det_conjTranspose]
    have hsq : star X0.det * X0.det = ((‖X0.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_assoc, mul_comm (MvPolynomial.monomial α 1), ← mul_assoc, ← map_mul, hsq,
      MvPolynomial.C_mul_monomial, mul_one]
  -- Extract coefficients and apply Hadamard `‖V0.det‖^2 ≤ 1`!
  have hV0_col : ∀ q : Fin r, ∑ p : Fin r, ‖V0 p q‖ ^ 2 ≤ 1 := fun q => by
    have h1 := congrFun (congrFun (hV_iso (eIdx.symm q).1) (eIdx.symm q).2) (eIdx.symm q).2
    have hre := congrArg Complex.re h1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.re_sum, Complex.one_re, Complex.star_def, re_conj_mul_self] at hre
    simpa [V0, Matrix.of_apply] using hre.le
  have hV0_det : ‖V0.det‖ ^ 2 ≤ 1 := norm_det_sq_le_one_of_col_norm_le_one V0 hV0_col
  rw [hdetA, MvPolynomial.coeff_monomial, if_pos rfl, norm_mul, mul_pow]
  unfold gramCoeff
  rw [hgramA, MvPolynomial.coeff_monomial, if_pos rfl, Complex.ofReal_re]
  nlinarith [sq_nonneg ‖X0.det‖]

/-- **Binary endpoint inequality**: for a `2`-tuple `(C₀, C₁)` in `M_d(ℂ)` and any endpoint `k`
of the support of `det (x C₀ + y C₁)` (either `k` is maximal or minimal among nonzero monomials),
`‖coeff (k, d - k)‖ ^ 2 ≤ gramCoeff C (k, d - k)`. -/
lemma binary_endpoint_coeff_sq_le_gram {d : ℕ} (hd : 1 ≤ d)
    (C : Fin 2 → Matrix (Fin d) (Fin d) ℂ) {k : ℕ} (hk : k ≤ d)
    (hend : (∀ k' : ℕ, k' ≤ d → k < k' →
        (detPencilPoly C).coeff (Finsupp.single 0 k' + Finsupp.single 1 (d - k')) = 0) ∨
      (∀ k' : ℕ, k' < k →
        (detPencilPoly C).coeff (Finsupp.single 0 k' + Finsupp.single 1 (d - k')) = 0)) :
    let α : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (d - k)
    ‖(detPencilPoly C).coeff α‖ ^ 2 ≤ gramCoeff C α := by
  classical
  intro α
  by_cases hc0 : (detPencilPoly C).coeff α = 0
  · rw [hc0, norm_zero, zero_pow two_ne_zero]; exact gramCoeff_nonneg C α
  · -- First prove the maximal-`k` case; the minimal-`k` case follows by swapping `0 ↔ 1`!
    have hmax_case : ∀ (D : Fin 2 → Matrix (Fin d) (Fin d) ℂ) (k0 : ℕ) (hk0 : k0 ≤ d),
        let α0 : Fin 2 →₀ ℕ := Finsupp.single 0 k0 + Finsupp.single 1 (d - k0)
        (detPencilPoly D).coeff α0 ≠ 0 →
        (∀ k' : ℕ, k' ≤ d → k0 < k' →
          (detPencilPoly D).coeff (Finsupp.single 0 k' + Finsupp.single 1 (d - k')) = 0) →
        ‖(detPencilPoly D).coeff α0‖ ^ 2 ≤ gramCoeff D α0 := by
      intro D k0 hk0 α0 hD_ne hD_max
      -- Since `(detPencilPoly D).coeff α0 ≠ 0`, `∃ z0 z1 : ℂ, det (z0 • D 0 + z1 • D 1) ≠ 0`!
      have hnonsing : ∃ z0 z1 : ℂ, (z0 • D 0 + z1 • D 1).det ≠ 0 := by
        -- Specialize `detPencilPoly D` to univariate `p(t) := det(t • D 0 + 1 • D 1)`:
        -- its `t^k0` coefficient equals `(detPencilPoly D).coeff α0 ≠ 0`!
        let p : Polynomial ℂ :=
          MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℂ)] (detPencilPoly D)
        have hp_coeff : p.coeff k0 = (detPencilPoly D).coeff α0 := by
          dsimp only [p]
          conv_lhs => rw [MvPolynomial.as_sum (detPencilPoly D), map_sum, ← Polynomial.lcoeff_apply, map_sum]
          simp_rw [Polynomial.lcoeff_apply]
          rw [Finset.sum_eq_single α0]
          · have hα0_0 : α0 0 = k0 := by simp [α0, Finsupp.single_apply]
            simp only [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
              Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, one_pow, mul_one, hα0_0, Polynomial.coeff_C_mul_X_pow, ite_true]
          · intro β hβ hne
            have hdeg := detPencilPoly_degree_eq D hβ
            rw [Fin.sum_univ_two] at hdeg
            have hβ0_ne : β 0 ≠ k0 := fun h0 => hne (by
              ext i; fin_cases i
              · simp [α0, h0]
              · simp [α0]; omega)
            simp only [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
              Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.head_cons, one_pow, mul_one,
              Polynomial.coeff_C_mul_X_pow, if_neg hβ0_ne.symm]
          · intro hnot; exact absurd (MvPolynomial.mem_support_iff.mpr hD_ne) hnot
        have hp_ne : p ≠ 0 := fun h0 => hD_ne (by rw [← hp_coeff, h0, Polynomial.coeff_zero])
        obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset p.roots.toFinset
        have hpt_ne : p.eval t ≠ 0 := fun h0 => ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr h0))
        have hp_eval : p.eval t = (t • D 0 + (1 : ℂ) • D 1).det := by
          dsimp only [p]
          have h1 : (Polynomial.evalRingHom t) (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℂ)] (detPencilPoly D)) =
              MvPolynomial.eval ![t, (1 : ℂ)] (detPencilPoly D) := by
            rw [MvPolynomial.as_sum (detPencilPoly D), map_sum, map_sum, map_sum]
            refine Finset.sum_congr rfl fun β _ => ?_
            simp [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_two]
          rw [← Polynomial.coe_evalRingHom, h1, eval_detPencilPoly]
          dsimp only [detPencilEval]; rw [Fin.sum_univ_two]; simp
        exact ⟨t, 1, hp_eval ▸ hpt_ne⟩
      obtain ⟨z0, z1, hdet_ne⟩ := hnonsing
      -- Simultaneous unitary triangularization (`exists_unitary_triang_binary` from Section 2)!
      obtain ⟨U, V, hUl, hUr, hVl, hVr, htri0, htri1⟩ :=
        exists_unitary_triang_binary (D 0) (D 1) (isUnit_iff_ne_zero.mpr hdet_ne)
      let D' : Fin 2 → Matrix (Fin d) (Fin d) ℂ := fun i => Uᴴ * D i * V
      rw [← detPencilPoly_unitary_norm D hUl hVl α0, ← gramCoeff_unitary D hUl hVl hVr α0]
      let a : Fin d → ℂ := fun j => D' 0 j j
      let b : Fin d → ℂ := fun j => D' 1 j j
      -- Compute `detPencilPoly D'` explicitly as `∏ j, (X 0 * C (a j) + X 1 * C (b j))`!
      have hdetD' : detPencilPoly D' =
          ∏ j : Fin d, (MvPolynomial.X 0 * MvPolynomial.C (a j) + MvPolynomial.X 1 * MvPolynomial.C (b j)) := by
        unfold detPencilPoly
        let Cmap : ℂ →+* MvPolynomial (Fin 2) ℂ := MvPolynomial.C
        have htri_sum : (∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) •
            (D' i).map Cmap).BlockTriangular id := by
          intro p q hpq
          rw [Matrix.sum_apply, Fin.sum_univ_two]
          simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
          have h0 : D' 0 p q = 0 := htri0 p q (show q < p from hpq)
          have h1 : D' 1 p q = 0 := htri1 p q (show q < p from hpq)
          rw [h0, h1, map_zero, mul_zero, mul_zero, add_zero]
        change (∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) • (D' i).map Cmap).det = _
        rw [Matrix.det_of_upperTriangular htri_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Matrix.sum_apply, Fin.sum_univ_two]
        simp [a, b, smul_eq_mul, Cmap]
      -- Let `S0 = {j | a j ≠ 0}`: since every `j` has `(a j ≠ 0 ∨ b j ≠ 0)` (otherwise `detPencilPoly D' = 0`),
      -- the unique highest `X 0`-degree term is `S0.card`, so `k0 = S0.card` and `[α0] = ∏_{j ∈ S0} a j * ∏_{j ∉ S0} b j`!
      let S0 : Finset (Fin d) := Finset.univ.filter (fun j => a j ≠ 0)
      have hne_both : ∀ j : Fin d, a j ≠ 0 ∨ b j ≠ 0 := fun j => by
        by_contra h0; push Not at h0
        have hP0 : detPencilPoly D' = 0 := by
          rw [hdetD']; exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h0.1, h0.2]; simp)
        have h0c : (detPencilPoly D').coeff α0 = 0 := by rw [hP0]; simp
        have hn := detPencilPoly_unitary_norm D hUl hVl α0
        rw [show (fun i => Uᴴ * D i * V) = D' from rfl, h0c, norm_zero] at hn
        exact hD_ne (norm_eq_zero.mp hn.symm)
      have hcoeff_sum : ∀ s : ℕ, s ≤ d →
          (detPencilPoly D').coeff (Finsupp.single 0 s + Finsupp.single 1 (d - s)) =
            ∑ T ∈ (Finset.univ : Finset (Fin d)).powersetCard s,
              (∏ j ∈ T, a j) * (∏ j ∈ Tᶜ, b j) := fun s hs => by
        rw [hdetD', Finset.prod_add, MvPolynomial.coeff_sum]
        have hterm : ∀ T : Finset (Fin d),
            ((∏ j ∈ T, (MvPolynomial.X 0 * MvPolynomial.C (a j) : MvPolynomial (Fin 2) ℂ)) *
              ∏ j ∈ Tᶜ, (MvPolynomial.X 1 * MvPolynomial.C (b j) : MvPolynomial (Fin 2) ℂ)).coeff
              (Finsupp.single 0 s + Finsupp.single 1 (d - s)) =
            if T.card = s then (∏ j ∈ T, a j) * ∏ j ∈ Tᶜ, b j else 0 := fun T => by
          have h1 : ∏ j ∈ T, (MvPolynomial.X 0 * MvPolynomial.C (a j) : MvPolynomial (Fin 2) ℂ) =
              MvPolynomial.monomial (Finsupp.single 0 T.card) (∏ j ∈ T, a j) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod,
              MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
          have h2 : ∏ j ∈ Tᶜ, (MvPolynomial.X 1 * MvPolynomial.C (b j) : MvPolynomial (Fin 2) ℂ) =
              MvPolynomial.monomial (Finsupp.single 1 Tᶜ.card) (∏ j ∈ Tᶜ, b j) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod,
              MvPolynomial.X_pow_eq_monomial, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
          rw [h1, h2, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
          have hcompl : Tᶜ.card = d - T.card := by
            have := Finset.card_add_card_compl T; rw [Fintype.card_fin] at this; omega
          split_ifs with heq hc hc
          · rfl
          · exfalso; apply hc
            have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
            simp at h0; exact h0
          · exfalso; apply heq; rw [hcompl, hc]
          · rfl
        have hcompl_eq : ∀ T : Finset (Fin d), Finset.univ \ T = Tᶜ := fun T => by ext x; simp
        simp_rw [hcompl_eq]
        trans ∑ T ∈ (Finset.univ : Finset (Fin d)).powerset,
          if T.card = s then (∏ j ∈ T, a j) * ∏ j ∈ Tᶜ, b j else 0
        · exact Finset.sum_congr rfl fun T _ => hterm T
        · rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext T; simp [Finset.mem_powersetCard]
      -- At `s = S0.card`, the ONLY contributing `T` is `T = S0` (since any other `T` has `∃ j ∈ T, a j = 0`),
      -- and its value is nonzero (since `∀ j ∈ S0, a j ≠ 0` and `∀ j ∈ S0ᶜ, b j ≠ 0`)!
      have hS0_le : S0.card ≤ d := by simpa using Finset.card_le_univ S0
      have hS0_coeff : (detPencilPoly D').coeff (Finsupp.single 0 S0.card + Finsupp.single 1 (d - S0.card)) =
          (∏ j ∈ S0, a j) * (∏ j ∈ S0ᶜ, b j) := by
        rw [hcoeff_sum S0.card hS0_le]
        rw [Finset.sum_eq_single S0]
        · intro T hT hTne
          have hTcard : T.card = S0.card := (Finset.mem_powersetCard.mp hT).2
          have hex : ∃ j ∈ T, j ∉ S0 := by
            by_contra hall; push Not at hall
            exact hTne (Finset.eq_of_subset_of_card_le hall hTcard.ge)
          obtain ⟨j, hjT, hjS⟩ := hex
          have haj0 : a j = 0 := by simpa [S0] using hjS
          rw [Finset.prod_eq_zero hjT haj0, zero_mul]
        · intro h; exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩) h
      have hS0_ne : (detPencilPoly D').coeff (Finsupp.single 0 S0.card + Finsupp.single 1 (d - S0.card)) ≠ 0 := by
        rw [hS0_coeff]
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj => (Finset.mem_filter.mp hj).2)
          (Finset.prod_ne_zero_iff.mpr fun j hj => (hne_both j).resolve_left (by simpa [S0] using hj))
      have hk0_eq : k0 = S0.card := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h0 := hD_max S0.card hS0_le hlt
          have hn := detPencilPoly_unitary_norm D hUl hVl (Finsupp.single 0 S0.card + Finsupp.single 1 (d - S0.card))
          rw [show (fun i => Uᴴ * D i * V) = D' from rfl, h0, norm_zero] at hn
          exact hS0_ne (norm_eq_zero.mp hn)
        · -- If `S0.card < k0`, every `T` of card `k0` contains some `j ∉ S0` (with `a j = 0`), so coeff `α0` = 0!
          have h0 : (detPencilPoly D').coeff α0 = 0 := by
            rw [hcoeff_sum k0 hk0]
            refine Finset.sum_eq_zero fun T hT => ?_
            have hTcard : T.card = k0 := (Finset.mem_powersetCard.mp hT).2
            have hex : ∃ j ∈ T, j ∉ S0 := by
              by_contra hall; push Not at hall
              have := Finset.card_le_card hall; omega
            obtain ⟨j, hjT, hjS⟩ := hex
            rw [Finset.prod_eq_zero hjT (by simpa [S0] using hjS), zero_mul]
          have hn := detPencilPoly_unitary_norm D hUl hVl α0
          rw [show (fun i => Uᴴ * D i * V) = D' from rfl, h0, norm_zero] at hn
          exact hD_ne (norm_eq_zero.mp hn.symm)
      -- Now select the SINGLE triangular submatrix `I_tri ⊆ Fin (2 * d)` choosing row `(0, j)` for `j ∈ S0`
      -- and row `(1, j)` for `j ∉ S0`!
      let pick : Fin d → Fin (2 * d) := fun j => finProdFinEquiv (if j ∈ S0 then 0 else 1, j)
      have hpick_inj : Function.Injective pick := fun j₁ j₂ h => by
        have := congrArg Prod.snd (finProdFinEquiv.injective h); exact this
      let I_tri : Finset (Fin (2 * d)) := Finset.image pick Finset.univ
      have hI_card : I_tri.card = d := by
        rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_fin]
      have hI_hist : idxHist I_tri = α0 := by
        ext i; rw [idxHist_apply]
        match i with
        | 0 =>
          have hfilt : I_tri.filter (fun q => (finProdFinEquiv.symm q).1 = 0) = Finset.image pick S0 := by
            ext q; simp only [I_tri, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨j, rfl⟩, h0⟩
              have hj : j ∈ S0 := by by_contra hnot; simp [pick, hnot] at h0
              exact ⟨j, hj, rfl⟩
            · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, by simp [pick, hj]⟩
          rw [hfilt, Finset.card_image_of_injective _ hpick_inj, ← hk0_eq]
          simp [α0]
        | 1 =>
          have hfilt : I_tri.filter (fun q => (finProdFinEquiv.symm q).1 = 1) = Finset.image pick S0ᶜ := by
            ext q; simp only [I_tri, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨⟨j, rfl⟩, h1⟩
              have hj : j ∉ S0 := by intro hm; simp [pick, hm] at h1
              exact ⟨j, Finset.mem_compl.mpr hj, rfl⟩
            · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, by simp [pick, Finset.mem_compl.mp hj]⟩
          rw [hfilt, Finset.card_image_of_injective _ hpick_inj]
          have hcompl : S0ᶜ.card = d - k0 := by
            have := Finset.card_add_card_compl S0; rw [Fintype.card_fin, ← hk0_eq] at this; omega
          rw [hcompl]; simp [α0]
      -- The submatrix `(stackMat D').submatrix (I_tri.orderEmbOfFin hI_card) id` is a row permutation of
      -- `M_tri := Matrix.of fun j c => D' (if j ∈ S0 then 0 else 1) j c`, which is UPPER TRIANGULAR!
      let M_tri : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun j c => D' (if j ∈ S0 then 0 else 1) j c
      have hM_tri_det : M_tri.det = (∏ j ∈ S0, a j) * (∏ j ∈ S0ᶜ, b j) := by
        have htri : M_tri.BlockTriangular id := fun p q hpq => by
          dsimp only [M_tri, Matrix.of_apply]
          split_ifs
          · exact htri0 p q hpq
          · exact htri1 p q hpq
        rw [Matrix.det_of_upperTriangular htri]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S0)]
        have h1 : ∏ j ∈ Finset.univ.filter (· ∈ S0), M_tri j j = ∏ j ∈ S0, a j := by
          have hf : Finset.univ.filter (· ∈ S0) = S0 := by ext j; simp
          rw [hf]; refine Finset.prod_congr rfl fun j hj => by simp [M_tri, hj, a]
        have h2 : ∏ j ∈ Finset.univ.filter (· ∉ S0), M_tri j j = ∏ j ∈ S0ᶜ, b j := by
          have hf : Finset.univ.filter (· ∉ S0) = S0ᶜ := by ext j; simp
          rw [hf]; refine Finset.prod_congr rfl fun j hj => by simp [M_tri, Finset.mem_compl.mp hj, b]
        rw [h1, h2]
      have hsub_norm : ‖((stackMat D').submatrix (I_tri.orderEmbOfFin hI_card) id).det‖ = ‖M_tri.det‖ := by
        -- Find permutation `τ : Equiv.Perm (Fin d)` with `I_tri.orderEmbOfFin hI_card (τ j) = pick j`!
        let emb := I_tri.orderEmbOfFin hI_card
        have hrange : Set.range emb = (I_tri : Set (Fin (2 * d))) := Finset.range_orderEmbOfFin I_tri hI_card
        have hbij : ∀ j : Fin d, ∃! r : Fin d, emb r = pick j := fun j => by
          obtain ⟨r, hr⟩ := hrange.ge (Finset.mem_image_of_mem pick (Finset.mem_univ j))
          exact ⟨r, hr, fun r' hr' => emb.injective (hr'.trans hr.symm)⟩
        let fτ : Fin d → Fin d := fun j => Classical.choose (hbij j)
        have hfτ : ∀ j : Fin d, emb (fτ j) = pick j := fun j => (Classical.choose_spec (hbij j)).1
        have hfτ_inj : Function.Injective fτ := fun j₁ j₂ h => hpick_inj (by rw [← hfτ j₁, ← hfτ j₂, h])
        let τ : Equiv.Perm (Fin d) := Equiv.ofBijective fτ (Finite.injective_iff_bijective.mp hfτ_inj)
        have hperm : M_tri = ((stackMat D').submatrix emb id).submatrix τ id := by
          ext j c; simp only [M_tri, stackMat, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
          change D' (if j ∈ S0 then 0 else 1) j c = D' (finProdFinEquiv.symm (emb (fτ j))).1 (finProdFinEquiv.symm (emb (fτ j))).2 c
          rw [hfτ j]; simp [pick]
        rw [hperm, Matrix.det_permute, norm_mul]
        have hsign : ‖((Equiv.Perm.sign τ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
        rw [hsign, one_mul]
      -- Single term `I_tri` in the nonnegative Cauchy–Binet sum for `gramCoeff D' α0`!
      rw [(gramCoeff_eq_sum_submatrix D' α0).2]
      have hmem_filt : I_tri ∈ ((Finset.univ : Finset (Fin (2 * d))).powersetCard d).filter (fun I => idxHist I = α0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI_card⟩, hI_hist⟩
      have hsingle := Finset.single_le_sum (f := fun I : Finset (Fin (2 * d)) =>
        if hI : I.card = d then ‖((stackMat D').submatrix (I.orderEmbOfFin hI) id).det‖ ^ 2 else 0)
        (fun I _ => by split_ifs <;> positivity) hmem_filt
      rw [dif_pos hI_card, hsub_norm, hM_tri_det] at hsingle
      have hα0_eq : α0 = Finsupp.single 0 S0.card + Finsupp.single 1 (d - S0.card) := by
        dsimp only [α0]; rw [hk0_eq]
      rw [show (detPencilPoly D').coeff α0 = (∏ j ∈ S0, a j) * (∏ j ∈ S0ᶜ, b j) by rw [hα0_eq, hS0_coeff]]
      exact hsingle
    rcases hend with hmax | hmin
    · exact hmax_case C k hk hc0 hmax
    · -- Swap labels `0 ↔ 1` via `swap : Equiv.Perm (Fin 2)`!
      let Cswap : Fin 2 → Matrix (Fin d) (Fin d) ℂ := fun i => C (Equiv.swap 0 1 i)
      let αswap : Fin 2 →₀ ℕ := Finsupp.single 0 (d - k) + Finsupp.single 1 (d - (d - k))
      have hswap_det : ∀ s : ℕ, s ≤ d →
          (detPencilPoly Cswap).coeff (Finsupp.single 0 s + Finsupp.single 1 (d - s)) =
          (detPencilPoly C).coeff (Finsupp.single 0 (d - s) + Finsupp.single 1 s) := fun s hs => by
        have hren : detPencilPoly Cswap = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (detPencilPoly C) := by
          unfold detPencilPoly
          let fRen : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ :=
            (MvPolynomial.rename (R := ℂ) (Equiv.swap (0 : Fin 2) 1)).toRingHom
          have hmap := RingHom.map_det fRen
            (∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) • (C i).map MvPolynomial.C)
          change _ = fRen _
          rw [hmap]
          congr 1; ext p q
          simp only [fRen, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, MvPolynomial.rename_X,
            MvPolynomial.rename_C, smul_eq_mul, Cswap]
          rw [Fin.sum_univ_two, Fin.sum_univ_two, add_comm]
          simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
        rw [hren]
        have hcomp := MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1)
          (Equiv.swap (0 : Fin 2) 1).injective (detPencilPoly C)
          (Finsupp.single 0 (d - s) + Finsupp.single 1 s)
        have hmap : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) (Finsupp.single 0 (d - s) + Finsupp.single 1 s) =
            Finsupp.single 0 s + Finsupp.single 1 (d - s) := by
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
            Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
        rwa [hmap] at hcomp
      have hswap_gram : gramCoeff Cswap αswap = gramCoeff C α := by
        have hren : gramPencilPoly Cswap = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (gramPencilPoly C) := by
          unfold gramPencilPoly
          let fRen : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin 2) ℂ :=
            (MvPolynomial.rename (R := ℂ) (Equiv.swap (0 : Fin 2) 1)).toRingHom
          have hmap := RingHom.map_det fRen
            (∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) • ((C i)ᴴ * C i).map MvPolynomial.C)
          change _ = fRen _
          rw [hmap]
          congr 1; ext p q
          simp only [fRen, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, MvPolynomial.rename_X,
            MvPolynomial.rename_C, smul_eq_mul, Cswap]
          rw [Fin.sum_univ_two, Fin.sum_univ_two, add_comm]
          simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
        unfold gramCoeff; rw [hren]
        have hcomp := MvPolynomial.coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1)
          (Equiv.swap (0 : Fin 2) 1).injective (gramPencilPoly C) α
        have hmap : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) α = αswap := by
          dsimp only [α, αswap]
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
            Equiv.swap_apply_left, Equiv.swap_apply_right, Nat.sub_sub_self hk, add_comm]
        rw [← hmap, hcomp]
      have hswap_c0 : (detPencilPoly Cswap).coeff αswap = (detPencilPoly C).coeff α := by
        dsimp only [αswap, α]
        rw [Nat.sub_sub_self hk]
        have h := hswap_det (d - k) (Nat.sub_le d k)
        rwa [Nat.sub_sub_self hk] at h
      have hswap_max : ∀ k' : ℕ, k' ≤ d → d - k < k' →
          (detPencilPoly Cswap).coeff (Finsupp.single 0 k' + Finsupp.single 1 (d - k')) = 0 := fun k' hk' hgt => by
        rw [hswap_det k' hk']
        have hlt : d - k' < k := by omega
        have h := hmin (d - k') hlt
        rwa [Nat.sub_sub_self hk'] at h
      rw [← hswap_c0, ← hswap_gram]
      exact hmax_case Cswap (d - k) (Nat.sub_le d k) (hswap_c0.symm ▸ hc0) hswap_max

set_option maxHeartbeats 800000 in
/-- **Theorem D'(1) (At most two partially used slices)**:
if `α` is an exposed vertex of `detPencilPoly B` (`d ≥ 1`) with at most two partially used slices
(`0 < α i < rank (B i)`), then `‖(detPencilPoly B).coeff α‖ ^ 2 ≤ gramCoeff B α`. -/
theorem all_vertices_coeff_le_gram_at_most_two_partial {d m : ℕ} (hd : 1 ≤ d)
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ) {α : Fin m →₀ ℕ}
    (hα : IsExposedVertex (detPencilPoly B) α)
    (hpart : (Finset.univ.filter fun i : Fin m =>
      0 < α i ∧ α i < Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i)))).card ≤ 2) :
    ‖(detPencilPoly B).coeff α‖ ^ 2 ≤ gramCoeff B α := by
  classical
  let rk : Fin m → ℕ := fun i => Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i)))
  have hα_deg : ∑ i : Fin m, α i = d := detPencilPoly_degree_eq B (MvPolynomial.mem_support_iff.mpr hα.1)
  -- No index can have `rk i < α i` (since `coeff α ≠ 0`)!
  have hle_rk : ∀ i : Fin m, α i ≤ rk i := fun i => by
    by_contra hgt; push Not at hgt
    have hdim_i : Module.finrank ℂ (↥(⨆ j ∈ ({i} : Finset (Fin m)),
        LinearMap.range (Matrix.toLin' (B j)) : Submodule ℂ (Fin d → ℂ))) = rk i := by
      have heq : (⨆ j ∈ ({i} : Finset (Fin m)), LinearMap.range (Matrix.toLin' (B j))) =
          LinearMap.range (Matrix.toLin' (B i)) := by simp
      rw [heq]
    have h0 := detPencilPoly_coeff_eq_zero_of_lt_degOnSet B {i} α (Or.inl (by simp [hdim_i, hgt]))
    exact hα.1 h0
  let F : Finset (Fin m) := Finset.univ.filter fun i => 0 < α i ∧ α i = rk i
  let P : Finset (Fin m) := Finset.univ.filter fun i => 0 < α i ∧ α i < rk i
  have hFP_disj : Disjoint F P := Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
  have hα_zero_out : ∀ i : Fin m, i ∉ F → i ∉ P → α i = 0 := fun i hF hP => by
    by_contra hpos
    have h0 : 0 < α i := Nat.pos_of_ne_zero hpos
    have hle := hle_rk i
    by_cases heq : α i = rk i
    · exact hF (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0, heq⟩)
    · exact hP (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0, lt_of_le_of_ne hle heq⟩)
  let rF : ℕ := ∑ i ∈ F, rk i
  let d' : ℕ := ∑ i ∈ P, α i
  have hrF_sum : ∑ i ∈ F, α i = rF := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2.2
  have hsum_split : rF + d' = d := by
    rw [← hrF_sum, ← hα_deg, ← Finset.sum_union hFP_disj]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hnot =>
      hα_zero_out i (fun h => hnot (Finset.mem_union_left P h)) (fun h => hnot (Finset.mem_union_right F h))
  -- Target and source frozen spaces `V_tgt, V_src` both have dimension `rF`!
  let V_tgt : Submodule ℂ (Fin d → ℂ) := ⨆ i ∈ F, LinearMap.range (Matrix.toLin' (B i))
  let V_src : Submodule ℂ (Fin d → ℂ) := ⨆ i ∈ F, LinearMap.range (Matrix.toLin' (B i)ᴴ)
  have hVtgt_dim : Module.finrank ℂ V_tgt = rF := by
    have hle : Module.finrank ℂ V_tgt ≤ rF := by
      have hgen : ∀ S : Finset (Fin m), Module.finrank ℂ (↥(⨆ i ∈ S, LinearMap.range (Matrix.toLin' (B i)) :
          Submodule ℂ (Fin d → ℂ))) ≤ ∑ i ∈ S, rk i := fun S => by
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, show (⨆ i ∈ Finset.cons a s ha, LinearMap.range (Matrix.toLin' (B i))) =
            LinearMap.range (Matrix.toLin' (B a)) ⊔ (⨆ i ∈ s, LinearMap.range (Matrix.toLin' (B i))) by
            rw [Finset.cons_eq_insert, Finset.iSup_insert]]
          have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (Matrix.toLin' (B a)))
            (⨆ i ∈ s, LinearMap.range (Matrix.toLin' (B i)))
          dsimp only [rk] at *; omega
      exact hgen F
    have hge : rF ≤ Module.finrank ℂ V_tgt := by
      by_contra hlt; push Not at hlt
      exact hα.1 (detPencilPoly_coeff_eq_zero_of_lt_degOnSet B F α (Or.inl (by rwa [hrF_sum])))
    omega
  have hVsrc_dim : Module.finrank ℂ V_src = rF := by
    have hrk_h : ∀ i : Fin m, Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i)ᴴ)) = rk i := fun i => by
      -- `rank Bᴴ = rank B` via `ker (Bᴴ * B) = ker B` and `rank (Bᴴ * B) ≤ rank Bᴴ` (and symmetric)!
      have hle_dir : ∀ M : Matrix (Fin d) (Fin d) ℂ,
          Module.finrank ℂ (LinearMap.range (Matrix.toLin' M)) ≤
            Module.finrank ℂ (LinearMap.range (Matrix.toLin' Mᴴ)) := fun M => by
        have hker : LinearMap.ker (Matrix.toLin' (Mᴴ * M)) = LinearMap.ker (Matrix.toLin' M) := by
          ext x; simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
          constructor
          · intro hx
            have hnorm0 : (star (M *ᵥ x) ⬝ᵥ (M *ᵥ x)).re = 0 := by
              rw [← dotProduct_conjTranspose_mul_self, hx, dotProduct_zero, Complex.zero_re]
            rw [re_dotProduct_star_self] at hnorm0
            ext p; exact norm_eq_zero.mp (sq_eq_zero_iff.mp
              ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hnorm0 p (Finset.mem_univ p)))
          · intro hx; rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
        have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (Mᴴ * M))
        have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' M)
        rw [hker] at h1
        have hsub : LinearMap.range (Matrix.toLin' (Mᴴ * M)) ≤ LinearMap.range (Matrix.toLin' Mᴴ) := by
          rintro y ⟨x, rfl⟩; exact ⟨M *ᵥ x, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]⟩
        have h3 := Submodule.finrank_mono hsub
        omega
      have hle2 := hle_dir (B i)ᴴ
      rw [Matrix.conjTranspose_conjTranspose] at hle2
      exact le_antisymm hle2 (hle_dir (B i))
    have hle : Module.finrank ℂ V_src ≤ rF := by
      have hgen : ∀ S : Finset (Fin m), Module.finrank ℂ (↥(⨆ i ∈ S, LinearMap.range (Matrix.toLin' (B i)ᴴ) :
          Submodule ℂ (Fin d → ℂ))) ≤ ∑ i ∈ S, rk i := fun S => by
        induction S using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, show (⨆ i ∈ Finset.cons a s ha, LinearMap.range (Matrix.toLin' (B i)ᴴ)) =
            LinearMap.range (Matrix.toLin' (B a)ᴴ) ⊔ (⨆ i ∈ s, LinearMap.range (Matrix.toLin' (B i)ᴴ)) by
            rw [Finset.cons_eq_insert, Finset.iSup_insert]]
          have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (Matrix.toLin' (B a)ᴴ))
            (⨆ i ∈ s, LinearMap.range (Matrix.toLin' (B i)ᴴ))
          have := hrk_h a; omega
      exact hgen F
    have hge : rF ≤ Module.finrank ℂ V_src := by
      by_contra hlt; push Not at hlt
      exact hα.1 (detPencilPoly_coeff_eq_zero_of_lt_degOnSet B F α (Or.inr (by rwa [hrF_sum])))
    omega
  -- Choose unitary `U` adapted to `V_tgt` and `W` adapted to `V_src`, pass to `B' i = Uᴴ * B i * W`!
  obtain ⟨U, hUl, hUr, hUorth, _⟩ := exists_unitary_of_submodule V_tgt
  obtain ⟨W, hWl, hWr, hWorth, _⟩ := exists_unitary_of_submodule V_src
  rw [hVtgt_dim] at hUorth
  rw [hVsrc_dim] at hWorth
  let B' : Fin m → Matrix (Fin d) (Fin d) ℂ := fun i => Uᴴ * B i * W
  rw [← detPencilPoly_unitary_norm B hUl hWl α, ← gramCoeff_unitary B hUl hWl hWr α]
  -- For every `i ∈ F`, `B' i p q = 0` whenever `rF ≤ p.1 ∨ rF ≤ q.1`!
  have hB'_F_zero : ∀ i ∈ F, ∀ p q : Fin d, (rF ≤ p.1 ∨ rF ≤ q.1) → B' i p q = 0 := fun i hi p q hpq => by
    rcases hpq with hp | hq
    · have hcol : (B i *ᵥ (fun k => W k q)) ∈ V_tgt :=
        Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ⟨fun k => W k q, rfl⟩)
      have h0 := hUorth _ hcol p hp
      have heq : B' i p q = (Uᴴ *ᵥ (B i *ᵥ (fun k => W k q))) p := by
        simp only [B', Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.mul_assoc]
      rwa [heq]
    · have hrow : ((B i)ᴴ *ᵥ (fun k => U k p)) ∈ V_src :=
        Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ⟨fun k => U k p, rfl⟩)
      have h0 := hWorth _ hrow q hq
      have heq : star (B' i p q) = (Wᴴ *ᵥ ((B i)ᴴ *ᵥ (fun k => U k p))) q := by
        have h1 : (B' i)ᴴ = Wᴴ * (B i)ᴴ * U := by
          dsimp only [B']; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        have h2 : (B' i)ᴴ q p = (Wᴴ *ᵥ ((B i)ᴴ *ᵥ (fun k => U k p))) q := by
          rw [h1, Matrix.mulVec_mulVec]
          simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        simpa [Matrix.conjTranspose_apply] using h2
      have hst : star (B' i p q) = 0 := heq.trans h0
      simpa using congrArg star hst
  -- Extract the top-left `rF × rF` block tuple `A_F : Fin F.card → Matrix (Fin rF) (Fin rF) ℂ`
  -- and the bottom-right `d' × d'` block tuple `C_P : Fin P.card → Matrix (Fin d') (Fin d') ℂ`!
  let eF : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let eP : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let inclF : Fin rF → Fin d := fun a => ⟨a.1, by omega⟩
  let inclP : Fin d' → Fin d := fun b => ⟨rF + b.1, by omega⟩
  let A_F : Fin F.card → Matrix (Fin rF) (Fin rF) ℂ := fun a => (B' (eF a).1).submatrix inclF inclF
  let C_P : Fin P.card → Matrix (Fin d') (Fin d') ℂ := fun b => (B' (eP b).1).submatrix inclP inclP
  let α_F : Fin F.card →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun a => α (eF a).1)
  let α_P : Fin P.card →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun b => α (eP b).1)
  -- Step 1: Coefficient factorization `coeff B' α = coeff A_F α_F * coeff C_P α_P` (and for ALL `β_P` with `∑ β_P = d'`)!
  have hcoeff_split : ∀ (β_P : Fin P.card →₀ ℕ), (∑ b : Fin P.card, β_P b = d') →
      let β_full : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (fun i => if hi : i ∈ F then α i else if hp : i ∈ P then β_P (eP.symm ⟨i, hp⟩) else 0)
      (detPencilPoly B').coeff β_full =
        (detPencilPoly A_F).coeff α_F * (detPencilPoly C_P).coeff β_P := by
    intro β_P hβ_deg β_full
    -- Block-triangular Leibniz expansion! Every permutation `σ` contributing to `β_full` must send
    -- all `rF` indices `< rF` to `< rF` (because every `i ∈ F` only lives in `< rF × < rF`, and `∑_{i∈F} β_full i = rF`)!
    have hcoeff_leibniz : ∀ {n k : ℕ} (M : Fin k → Matrix (Fin n) (Fin n) ℂ) (γ : Fin k →₀ ℕ),
        (detPencilPoly M).coeff γ =
          ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin k => (∑ p : Fin n, Finsupp.single (f p) 1) = γ),
              ∏ p : Fin n, M (f p) (σ p) p := fun {n k} M γ => by
      unfold detPencilPoly
      rw [Matrix.det_apply, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul,
        show (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k) ℂ)) = MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) by simp,
        MvPolynomial.coeff_C_mul]
      congr 1
      have hfac : ∀ p : Fin n, (∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℂ) •
          (M i).map MvPolynomial.C) (σ p) p =
          ∑ i : Fin k, MvPolynomial.monomial (Finsupp.single i 1) (M i (σ p) p) := fun p => by
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ => by
          rw [MvPolynomial.X, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
      simp_rw [hfac, Fintype.prod_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hpm : ∏ p : Fin n, MvPolynomial.monomial (Finsupp.single (f p) 1) (M (f p) (σ p) p) =
          MvPolynomial.monomial (∑ p : Fin n, Finsupp.single (f p) 1) (∏ p : Fin n, M (f p) (σ p) p) := by
        have hgen : ∀ s : Finset (Fin n),
            ∏ p ∈ s, MvPolynomial.monomial (Finsupp.single (f p) 1) (M (f p) (σ p) p) =
              MvPolynomial.monomial (∑ p ∈ s, Finsupp.single (f p) 1) (∏ p ∈ s, M (f p) (σ p) p) := fun s => by
          induction s using Finset.cons_induction with
          | empty => simp [MvPolynomial.monomial_zero']
          | cons a s ha ih =>
            rw [Finset.prod_cons, ih, MvPolynomial.monomial_mul_monomial, Finset.sum_cons, Finset.prod_cons]
        exact hgen Finset.univ
      rw [hpm, MvPolynomial.coeff_monomial]
    rw [hcoeff_leibniz B' β_full, hcoeff_leibniz A_F α_F, hcoeff_leibniz C_P β_P]
    -- Biject nonzero `(σ, f)` terms with `(σ_F, σ_P)` × `(f_F, f_P)`!
    let splitEquiv : Fin rF ⊕ Fin d' ≃ Fin d := finSumFinEquiv.trans (finCongr hsum_split)
    have hsplit_inl : ∀ a : Fin rF, splitEquiv (Sum.inl a) = inclF a := fun a => by
      ext; simp [splitEquiv, inclF]
    have hsplit_inr : ∀ b : Fin d', splitEquiv (Sum.inr b) = inclP b := fun b => by
      ext; simp [splitEquiv, inclP]
    let pairPerm : Equiv.Perm (Fin rF) × Equiv.Perm (Fin d') → Equiv.Perm (Fin d) :=
      fun ⟨σ1, σ2⟩ => splitEquiv.symm.trans ((Equiv.sumCongr σ1 σ2).trans splitEquiv)
    have hpairPerm_inj : Function.Injective pairPerm := fun ⟨σ1, σ2⟩ ⟨τ1, τ2⟩ h => by
      refine Prod.ext (Equiv.ext fun a => ?_) (Equiv.ext fun b => ?_)
      · have := congrArg (fun e : Equiv.Perm (Fin d) => splitEquiv.symm (e (splitEquiv (Sum.inl a)))) h
        simpa [pairPerm] using this
      · have := congrArg (fun e : Equiv.Perm (Fin d) => splitEquiv.symm (e (splitEquiv (Sum.inr b)))) h
        simpa [pairPerm] using this
    have hpairPerm_sign : ∀ σ1 : Equiv.Perm (Fin rF), ∀ σ2 : Equiv.Perm (Fin d'),
        Equiv.Perm.sign (pairPerm (σ1, σ2)) = Equiv.Perm.sign σ1 * Equiv.Perm.sign σ2 := fun σ1 σ2 => by
      dsimp only [pairPerm]
      have hconj : (splitEquiv.symm.trans ((Equiv.sumCongr σ1 σ2).trans splitEquiv)) =
          Equiv.permCongr splitEquiv (Equiv.sumCongr σ1 σ2) := by
        ext x; simp [Equiv.permCongr_apply]
      rw [hconj, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
    -- If `σ` is NOT in `range pairPerm`, then every `f` with histogram `β_full` gives product `0`!
    have hzero_outside : ∀ σ : Equiv.Perm (Fin d), σ ∉ Finset.image pairPerm Finset.univ →
        ∑ f ∈ Finset.univ.filter (fun f : Fin d → Fin m => (∑ p : Fin d, Finsupp.single (f p) 1) = β_full),
          ∏ p : Fin d, B' (f p) (σ p) p = 0 := fun σ hnot => by
      refine Finset.sum_eq_zero fun f hf => ?_
      have hfeq := (Finset.mem_filter.mp hf).2
      have hcard_F : (Finset.univ.filter fun p : Fin d => f p ∈ F).card = rF := by
        have hsum_f : ∀ i : Fin m, (∑ p : Fin d, Finsupp.single (f p) 1) i =
            (Finset.univ.filter fun p : Fin d => f p = i).card := fun i => by
          rw [finsupp_sum_apply]; simp_rw [Finsupp.single_apply, Finset.sum_boole]; simp
        calc (Finset.univ.filter fun p : Fin d => f p ∈ F).card
            = ∑ i ∈ F, (Finset.univ.filter fun p : Fin d => f p = i).card := by
                rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ.filter fun p : Fin d => f p ∈ F)
                  (t := F) (fun p hp => (Finset.mem_filter.mp hp).2)]
                refine Finset.sum_congr rfl fun i hi => by
                  congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
          _ = ∑ i ∈ F, α i := Finset.sum_congr rfl fun i hi => by
                rw [← hsum_f i, hfeq]; simp [β_full, hi]
          _ = rF := hrF_sum
      -- If some `p` with `f p ∈ F` has `rF ≤ p.1 ∨ rF ≤ (σ p).1`, product is 0!
      by_cases hex : ∃ p : Fin d, f p ∈ F ∧ (rF ≤ (σ p).1 ∨ rF ≤ p.1)
      · obtain ⟨p0, hp0F, hp0⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ p0) (hB'_F_zero (f p0) hp0F (σ p0) p0 hp0)
      · -- Otherwise `{p | f p ∈ F} = {p | p.1 < rF}` AND `σ` preserves `{p | p.1 < rF}`, so `σ ∈ image pairPerm`!
        push Not at hex
        have hsub : (Finset.univ.filter fun p : Fin d => f p ∈ F) ⊆
            (Finset.univ.filter fun p : Fin d => p.1 < rF) :=
          fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ p, (hex p (Finset.mem_filter.mp hp).2).2⟩
        have hcard_lt : (Finset.univ.filter fun p : Fin d => p.1 < rF).card = rF := by
          have himg : Finset.univ.filter (fun p : Fin d => p.1 < rF) = Finset.image inclF Finset.univ := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h => ⟨⟨p.1, h⟩, rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact a.2⟩
          rw [himg, Finset.card_image_of_injective Finset.univ (f := inclF)
              (fun a b h => Fin.ext (by simpa [inclF] using congrArg Fin.val h)),
            Finset.card_univ, Fintype.card_fin]
        have heq_set : (Finset.univ.filter fun p : Fin d => f p ∈ F) =
            (Finset.univ.filter fun p : Fin d => p.1 < rF) :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hcard_F, hcard_lt])
        have hσ_pres : ∀ p : Fin d, p.1 < rF → (σ p).1 < rF := fun p hp => by
          have hmem : p ∈ Finset.univ.filter (fun p : Fin d => f p ∈ F) := by rw [heq_set]; simpa using hp
          exact (hex p (Finset.mem_filter.mp hmem).2).1
        have hσ_pres_ge : ∀ p : Fin d, rF ≤ p.1 → rF ≤ (σ p).1 := fun p hp => by
          by_contra hlt; push Not at hlt
          -- Since `σ` injects `{q | q.1 < rF}` into `{q | q.1 < rF}`, it is surjective onto it, contradicting `σ p < rF`!
          have himg : Finset.image σ (Finset.univ.filter fun q : Fin d => q.1 < rF) =
              Finset.univ.filter fun q : Fin d => q.1 < rF :=
            Finset.eq_of_subset_of_card_le
              (fun q hq => by
                obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ_pres q0 (Finset.mem_filter.mp hq0).2⟩)
              (by rw [Finset.card_image_of_injective _ σ.injective])
          have hmem : σ p ∈ Finset.image σ (Finset.univ.filter fun q : Fin d => q.1 < rF) := by
            rw [himg]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          obtain ⟨q0, hq0, hσeq⟩ := Finset.mem_image.mp hmem
          have hpeq := σ.injective hσeq
          have := (Finset.mem_filter.mp hq0).2; omega
        let σ1 : Equiv.Perm (Fin rF) :=
          Equiv.ofBijective (fun a => ⟨(σ (inclF a)).1, hσ_pres (inclF a) a.2⟩)
            (Finite.injective_iff_bijective.mp fun a b h => by
              have hval : (σ (inclF a)).1 = (σ (inclF b)).1 := congrArg (fun x : Fin rF => x.1) h
              have h1 : σ (inclF a) = σ (inclF b) := Fin.ext hval
              have h2 : inclF a = inclF b := σ.injective h1
              exact Fin.ext (by simpa [inclF] using congrArg Fin.val h2))
        let σ2 : Equiv.Perm (Fin d') :=
          Equiv.ofBijective (fun b => ⟨(σ (inclP b)).1 - rF, by
            have := hσ_pres_ge (inclP b) (by simp [inclP]); have := (σ (inclP b)).2; omega⟩)
            (Finite.injective_iff_bijective.mp fun b₁ b₂ h => Fin.ext (by
              have hge1 := hσ_pres_ge (inclP b₁) (by simp [inclP])
              have hge2 := hσ_pres_ge (inclP b₂) (by simp [inclP])
              have hval : (σ (inclP b₁)).1 = (σ (inclP b₂)).1 := by
                have := congrArg (fun x : Fin d' => x.1) h; dsimp at this; omega
              have := congrArg Fin.val (σ.injective (Fin.ext hval)); simp [inclP] at this; exact this))
        exfalso; apply hnot
        refine Finset.mem_image.mpr ⟨(σ1, σ2), Finset.mem_univ _, Equiv.ext fun p => ?_⟩
        obtain ⟨sp, rfl⟩ := splitEquiv.surjective p
        cases sp with
        | inl a =>
          dsimp only [pairPerm]
          rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
            hsplit_inl, hsplit_inl]
          exact Fin.ext rfl
        | inr b =>
          have hge := hσ_pres_ge (inclP b) (by simp [inclP])
          dsimp only [pairPerm]
          rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr,
            hsplit_inr, hsplit_inr]
          apply Fin.ext
          change rF + ((σ (inclP b)).1 - rF) = (σ (inclP b)).1
          omega
    -- Restrict outer sum over `σ` to `image pairPerm univ`!
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.image pairPerm Finset.univ))
      (fun σ _ hnot => by rw [hzero_outside σ hnot, mul_zero])]
    rw [Finset.sum_image (fun x _ y _ h => hpairPerm_inj h), Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ2 _ => ?_
    rw [hpairPerm_sign, Units.val_mul, Int.cast_mul]
    have hfactor : ∀ (c1 c2 s1 s2 : ℂ), (c1 * c2) * (s1 * s2) = c1 * s1 * (c2 * s2) := fun _ _ _ _ => by ring
    rw [← hfactor]
    congr 1
    -- Finally biject the contributing `f : Fin d → Fin m` (histogram `β_full` with `f (inclF a) ∈ F` and `f (inclP b) ∈ P`)
    -- with pairs `(f1, f2)` (`f1 : Fin rF → Fin F.card`, `f2 : Fin d' → Fin P.card`)!
    let S1 := Finset.univ.filter (fun f1 : Fin rF → Fin F.card => (∑ a : Fin rF, Finsupp.single (f1 a) 1) = α_F)
    let S2 := Finset.univ.filter (fun f2 : Fin d' → Fin P.card => (∑ b : Fin d', Finsupp.single (f2 b) 1) = β_P)
    let combineF : (Fin rF → Fin F.card) × (Fin d' → Fin P.card) → (Fin d → Fin m) :=
      fun ⟨f1, f2⟩ p => match splitEquiv.symm p with
        | Sum.inl a => (eF (f1 a)).1
        | Sum.inr b => (eP (f2 b)).1
    have hcomb_inj : Function.Injective combineF := fun ⟨f1, f2⟩ ⟨g1, g2⟩ h => by
      refine Prod.ext (funext fun a => eF.injective (Subtype.ext ?_)) (funext fun b => eP.injective (Subtype.ext ?_))
      · have := congrFun h (splitEquiv (Sum.inl a)); simpa [combineF] using this
      · have := congrFun h (splitEquiv (Sum.inr b)); simpa [combineF] using this
    have hcomb_mem : ∀ p ∈ S1 ×ˢ S2,
        combineF p ∈ Finset.univ.filter (fun f : Fin d → Fin m => (∑ q : Fin d, Finsupp.single (f q) 1) = β_full) := by
      rintro ⟨f1, f2⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hf1, hf2⟩
      have h1 := (Finset.mem_filter.mp hf1).2
      have h2 := (Finset.mem_filter.mp hf2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext i
      rw [finsupp_sum_apply, ← splitEquiv.sum_comp, Fintype.sum_sum_type]
      simp only [combineF, Equiv.symm_apply_apply, β_full, Finsupp.equivFunOnFinite_symm_apply_apply]
      by_cases hiF : i ∈ F
      · rw [dif_pos hiF]
        have hP0 : ∑ b : Fin d', (Finsupp.single (eP (f2 b)).1 1) i = 0 :=
          Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne (fun h =>
            Finset.disjoint_left.mp hFP_disj hiF (h ▸ (eP (f2 b)).2))
        rw [hP0, add_zero]
        have h1i := congrArg (fun g : Fin F.card →₀ ℕ => g (eF.symm ⟨i, hiF⟩)) h1
        rw [finsupp_sum_apply] at h1i
        simp only [α_F, Finsupp.equivFunOnFinite_symm_apply_apply, Equiv.apply_symm_apply] at h1i
        rw [← h1i]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Finsupp.single_apply]
        by_cases ha : f1 a = eF.symm ⟨i, hiF⟩
        · have heq : (eF (f1 a)).1 = i := by rw [ha]; simp
          rw [if_pos heq, if_pos ha]
        · have hne : (eF (f1 a)).1 ≠ i := fun h => ha (by apply eF.injective; exact Subtype.ext (by simpa using h))
          rw [if_neg hne, if_neg ha]
      · rw [dif_neg hiF]
        have hF0 : ∑ a : Fin rF, (Finsupp.single (eF (f1 a)).1 1) i = 0 :=
          Finset.sum_eq_zero fun a _ => Finsupp.single_eq_of_ne (fun h => hiF (h ▸ (eF (f1 a)).2))
        rw [hF0, zero_add]
        by_cases hiP : i ∈ P
        · rw [dif_pos hiP]
          have h2i := congrArg (fun g : Fin P.card →₀ ℕ => g (eP.symm ⟨i, hiP⟩)) h2
          rw [finsupp_sum_apply] at h2i
          rw [← h2i]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [Finsupp.single_apply]
          by_cases hb : f2 b = eP.symm ⟨i, hiP⟩
          · have heq : (eP (f2 b)).1 = i := by rw [hb]; simp
            rw [if_pos heq, if_pos hb]
          · have hne : (eP (f2 b)).1 ≠ i := fun h => hb (by apply eP.injective; exact Subtype.ext (by simpa using h))
            rw [if_neg hne, if_neg hb]
        · rw [dif_neg hiP]
          exact Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne (fun h => hiP (h ▸ (eP (f2 b)).2))
    have hzero_f : ∀ f ∈ Finset.univ.filter (fun f : Fin d → Fin m => (∑ q : Fin d, Finsupp.single (f q) 1) = β_full),
        f ∉ Finset.image combineF (S1 ×ˢ S2) →
        ∏ q : Fin d, B' (f q) (pairPerm (σ1, σ2) q) q = 0 := fun f hf hnot => by
      have hfeq := (Finset.mem_filter.mp hf).2
      by_cases hex : ∃ q : Fin d, f q ∈ F ∧ rF ≤ q.1
      · obtain ⟨q0, hq0F, hq0r⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ q0) (hB'_F_zero (f q0) hq0F _ q0 (Or.inr hq0r))
      · push Not at hex
        -- Every `q` with `f q ∈ F` has `q.1 < rF`, and there are `rF` of them, so `{q | f q ∈ F} = {q | q.1 < rF}`!
        have hcard_F : (Finset.univ.filter fun q : Fin d => f q ∈ F).card = rF := by
          have hsum_f : ∀ i : Fin m, (∑ q : Fin d, Finsupp.single (f q) 1) i =
              (Finset.univ.filter fun q : Fin d => f q = i).card := fun i => by
            rw [finsupp_sum_apply]; simp_rw [Finsupp.single_apply, Finset.sum_boole]; simp
          calc (Finset.univ.filter fun q : Fin d => f q ∈ F).card
              = ∑ i ∈ F, (Finset.univ.filter fun q : Fin d => f q = i).card := by
                  rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ.filter fun q : Fin d => f q ∈ F)
                    (t := F) (fun q hq => (Finset.mem_filter.mp hq).2)]
                  refine Finset.sum_congr rfl fun i hi => by
                    congr 1; ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩
            _ = ∑ i ∈ F, α i := Finset.sum_congr rfl fun i hi => by rw [← hsum_f i, hfeq]; simp [β_full, hi]
            _ = rF := hrF_sum
        have hcard_lt : (Finset.univ.filter fun q : Fin d => q.1 < rF).card = rF := by
          have himg : Finset.univ.filter (fun q : Fin d => q.1 < rF) = Finset.image inclF Finset.univ := by
            ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            exact ⟨fun h => ⟨⟨q.1, h⟩, rfl⟩, fun ⟨a, ha⟩ => by rw [← ha]; exact a.2⟩
          rw [himg, Finset.card_image_of_injective Finset.univ (f := inclF)
              (fun a b h => Fin.ext (by simpa [inclF] using congrArg Fin.val h)),
            Finset.card_univ, Fintype.card_fin]
        have heq_set : (Finset.univ.filter fun q : Fin d => f q ∈ F) =
            (Finset.univ.filter fun q : Fin d => q.1 < rF) :=
          Finset.eq_of_subset_of_card_le
            (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ q, hex q (Finset.mem_filter.mp hq).2⟩)
            (by rw [hcard_F, hcard_lt])
        have hf_inF : ∀ a : Fin rF, f (inclF a) ∈ F := fun a => by
          have : inclF a ∈ Finset.univ.filter (fun q : Fin d => f q ∈ F) := by rw [heq_set]; simp [inclF]
          exact (Finset.mem_filter.mp this).2
        have hf_inP : ∀ b : Fin d', f (inclP b) ∈ P := fun b => by
          have hnotF : f (inclP b) ∉ F := fun hm => by
            have : inclP b ∈ Finset.univ.filter (fun q : Fin d => q.1 < rF) := by
              rw [← heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
            have hlt := (Finset.mem_filter.mp this).2
            dsimp only [inclP] at hlt; omega
          have hpos : 0 < β_full (f (inclP b)) := by
            rw [← hfeq, finsupp_sum_apply]
            have h1 : 1 ≤ ∑ q : Fin d, (Finsupp.single (f q) 1) (f (inclP b)) := by
              have := Finset.single_le_sum (f := fun q : Fin d => (Finsupp.single (f q) 1) (f (inclP b)))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ (inclP b))
              simpa using this
            omega
          by_contra hnotP
          simp [β_full, hnotF, hnotP] at hpos
        let f1 : Fin rF → Fin F.card := fun a => eF.symm ⟨f (inclF a), hf_inF a⟩
        let f2 : Fin d' → Fin P.card := fun b => eP.symm ⟨f (inclP b), hf_inP b⟩
        have hf_eq_comb : combineF (f1, f2) = f := funext fun q => by
          obtain ⟨sq, rfl⟩ := splitEquiv.surjective q
          cases sq with
          | inl a =>
            simp only [combineF, Equiv.symm_apply_apply, f1, Equiv.apply_symm_apply]
            rw [hsplit_inl]
          | inr b =>
            simp only [combineF, Equiv.symm_apply_apply, f2, Equiv.apply_symm_apply]
            rw [hsplit_inr]
        have hf1_mem : f1 ∈ S1 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          ext a
          have hfi := congrArg (fun g : Fin m →₀ ℕ => g (eF a).1) hfeq
          rw [finsupp_sum_apply, ← splitEquiv.sum_comp, Fintype.sum_sum_type] at hfi
          simp only [β_full, Finsupp.equivFunOnFinite_symm_apply_apply, (eF a).2, dite_true] at hfi
          have hP0 : ∑ b : Fin d', (Finsupp.single (f (splitEquiv (Sum.inr b))) 1) (eF a).1 = 0 :=
            Finset.sum_eq_zero fun b _ => Finsupp.single_eq_of_ne (fun h =>
              Finset.disjoint_left.mp hFP_disj (eF a).2 (h ▸ (hsplit_inr b ▸ hf_inP b)))
          rw [hP0, add_zero] at hfi
          rw [finsupp_sum_apply, show α_F a = α (eF a).1 by simp [α_F], ← hfi]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [hsplit_inl a']; simp only [Finsupp.single_apply, f1]
          by_cases h : eF.symm ⟨f (inclF a'), hf_inF a'⟩ = a
          · have heq : f (inclF a') = (eF a).1 := by
              have := congrArg (fun x => (eF x).1) h; simpa using this
            rw [if_pos h, if_pos heq]
          · have hne : f (inclF a') ≠ (eF a).1 := fun heq => h (by apply eF.injective; exact Subtype.ext (by simpa using heq))
            rw [if_neg h, if_neg hne]
        have hf2_mem : f2 ∈ S2 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          ext b
          have hfi := congrArg (fun g : Fin m →₀ ℕ => g (eP b).1) hfeq
          rw [finsupp_sum_apply, ← splitEquiv.sum_comp, Fintype.sum_sum_type] at hfi
          have hnotF : (eP b).1 ∉ F := fun hm => Finset.disjoint_left.mp hFP_disj hm (eP b).2
          simp only [β_full, Finsupp.equivFunOnFinite_symm_apply_apply, hnotF, dite_false, (eP b).2, dite_true,
            Subtype.coe_eta, Equiv.symm_apply_apply] at hfi
          have hF0 : ∑ a : Fin rF, (Finsupp.single (f (splitEquiv (Sum.inl a))) 1) (eP b).1 = 0 :=
            Finset.sum_eq_zero fun a _ => Finsupp.single_eq_of_ne (fun h =>
              hnotF (h ▸ (hsplit_inl a ▸ hf_inF a)))
          rw [hF0, zero_add] at hfi
          rw [finsupp_sum_apply, ← hfi]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [hsplit_inr b']; simp only [Finsupp.single_apply, f2]
          by_cases h : eP.symm ⟨f (inclP b'), hf_inP b'⟩ = b
          · have heq : f (inclP b') = (eP b).1 := by
              have := congrArg (fun x => (eP x).1) h; simpa using this
            rw [if_pos h, if_pos heq]
          · have hne : f (inclP b') ≠ (eP b).1 := fun heq => h (by apply eP.injective; exact Subtype.ext (by simpa using heq))
            rw [if_neg h, if_neg hne]
        exact absurd (Finset.mem_image.mpr ⟨(f1, f2), Finset.mem_product.mpr ⟨hf1_mem, hf2_mem⟩, hf_eq_comb⟩) hnot
    rw [← Finset.sum_subset (Finset.image_subset_iff.mpr hcomb_mem) hzero_f]
    rw [Finset.sum_image (fun x _ y _ h => hcomb_inj h), Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f2 _ => ?_
    rw [← splitEquiv.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => by
        have hp : pairPerm (σ1, σ2) (splitEquiv (Sum.inl a)) = splitEquiv (Sum.inl (σ1 a)) := by
          dsimp only [pairPerm]; rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
        have hc : combineF (f1, f2) (splitEquiv (Sum.inl a)) = (eF (f1 a)).1 := by
          dsimp only [combineF]; rw [Equiv.symm_apply_apply]
        rw [hp, hc, hsplit_inl, hsplit_inl]; rfl
    · refine Finset.prod_congr rfl fun b _ => by
        have hp : pairPerm (σ1, σ2) (splitEquiv (Sum.inr b)) = splitEquiv (Sum.inr (σ2 b)) := by
          dsimp only [pairPerm]; rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]; rfl
        have hc : combineF (f1, f2) (splitEquiv (Sum.inr b)) = (eP (f2 b)).1 := by
          dsimp only [combineF]; rw [Equiv.symm_apply_apply]
        rw [hp, hc, hsplit_inr, hsplit_inr]; rfl
  -- Specialize `hcoeff_split` to `β_P = α_P`:
  have hαP_deg : ∑ b : Fin P.card, α_P b = d' := by
    dsimp only [α_P, d']
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    rw [Fintype.sum_equiv eP (fun b => α (eP b).1) (fun x : P => α x.1) (fun _ => rfl), Finset.sum_coe_sort P]
  have hα_full_eq : (Finsupp.equivFunOnFinite.symm (fun i =>
      if hi : i ∈ F then α i else if hp : i ∈ P then α_P (eP.symm ⟨i, hp⟩) else 0) : Fin m →₀ ℕ) = α := by
    ext i
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, α_P]
    split_ifs with h1 h2
    · rfl
    · simp
    · exact (hα_zero_out i h1 h2).symm
  have hcoeff_α : (detPencilPoly B').coeff α = (detPencilPoly A_F).coeff α_F * (detPencilPoly C_P).coeff α_P := by
    have h := hcoeff_split α_P hαP_deg
    dsimp only at h
    rwa [hα_full_eq] at h
  -- Step 2: Block-lower-triangular Gram inequality `gramCoeff A_F α_F * gramCoeff C_P α_P ≤ gramCoeff B' α`!
  have hgram_split : gramCoeff A_F α_F * gramCoeff C_P α_P ≤ gramCoeff B' α := by
    rw [(gramCoeff_eq_sum_submatrix A_F α_F).2, (gramCoeff_eq_sum_submatrix C_P α_P).2,
      (gramCoeff_eq_sum_submatrix B' α).2]
    let TF := ((Finset.univ : Finset (Fin (F.card * rF))).powersetCard rF).filter (fun I => idxHist I = α_F)
    let TP := ((Finset.univ : Finset (Fin (P.card * d'))).powersetCard d').filter (fun I => idxHist I = α_P)
    let TB := ((Finset.univ : Finset (Fin (m * d))).powersetCard d).filter (fun I => idxHist I = α)
    let mapF : Fin (F.card * rF) ↪ Fin (m * d) :=
      ⟨fun k => finProdFinEquiv ((eF (finProdFinEquiv.symm k).1).1, inclF (finProdFinEquiv.symm k).2),
        fun k₁ k₂ h => by
          have h1 := finProdFinEquiv.injective h
          have ha : (finProdFinEquiv.symm k₁).1 = (finProdFinEquiv.symm k₂).1 :=
            eF.injective (Subtype.ext (congrArg Prod.fst h1))
          have hb : (finProdFinEquiv.symm k₁).2 = (finProdFinEquiv.symm k₂).2 :=
            Fin.ext (congrArg (fun p : Fin m × Fin d => p.2.1) h1)
          exact finProdFinEquiv.symm.injective (Prod.ext ha hb)⟩
    let mapP : Fin (P.card * d') ↪ Fin (m * d) :=
      ⟨fun k => finProdFinEquiv ((eP (finProdFinEquiv.symm k).1).1, inclP (finProdFinEquiv.symm k).2),
        fun k₁ k₂ h => by
          have h1 := finProdFinEquiv.injective h
          have ha : (finProdFinEquiv.symm k₁).1 = (finProdFinEquiv.symm k₂).1 :=
            eP.injective (Subtype.ext (congrArg Prod.fst h1))
          have hb : (finProdFinEquiv.symm k₁).2 = (finProdFinEquiv.symm k₂).2 := by
            have := congrArg (fun p : Fin m × Fin d => p.2.1) h1; simp [inclP] at this; exact Fin.ext this
          exact finProdFinEquiv.symm.injective (Prod.ext ha hb)⟩
    have hdisj_maps : ∀ (I1 : Finset (Fin (F.card * rF))) (I2 : Finset (Fin (P.card * d'))),
        Disjoint (I1.map mapF) (I2.map mapP) := fun I1 I2 =>
      Finset.disjoint_left.mpr fun k hk1 hk2 => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hk1
        obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hk2
        have h1 : (eP (finProdFinEquiv.symm b).1).1 = (eF (finProdFinEquiv.symm a).1).1 :=
          congrArg Prod.fst (finProdFinEquiv.injective hb)
        exact Finset.disjoint_left.mp hFP_disj (eF (finProdFinEquiv.symm a).1).2
          (by rw [← h1]; exact (eP (finProdFinEquiv.symm b).1).2)
    let joinI : Finset (Fin (F.card * rF)) × Finset (Fin (P.card * d')) → Finset (Fin (m * d)) :=
      fun ⟨I1, I2⟩ => I1.map mapF ∪ I2.map mapP
    have hjoin_inj : Function.Injective joinI := fun ⟨I1, I2⟩ ⟨J1, J2⟩ h => by
      refine Prod.ext ?_ ?_
      · ext a
        have hmem : mapF a ∈ joinI (I1, I2) ↔ mapF a ∈ joinI (J1, J2) := by rw [h]
        have hnot1 : mapF a ∉ I2.map mapP := fun hm =>
          Finset.disjoint_left.mp (hdisj_maps {a} I2) (by simp) hm
        have hnot2 : mapF a ∉ J2.map mapP := fun hm =>
          Finset.disjoint_left.mp (hdisj_maps {a} J2) (by simp) hm
        simpa [joinI, hnot1, hnot2] using hmem
      · ext b
        have hmem : mapP b ∈ joinI (I1, I2) ↔ mapP b ∈ joinI (J1, J2) := by rw [h]
        have hnot1 : mapP b ∉ I1.map mapF := fun hm =>
          Finset.disjoint_right.mp (hdisj_maps I1 {b}) (by simp) hm
        have hnot2 : mapP b ∉ J1.map mapF := fun hm =>
          Finset.disjoint_right.mp (hdisj_maps J1 {b}) (by simp) hm
        simpa [joinI, hnot1, hnot2] using hmem
    have hjoin_mem : ∀ p ∈ TF ×ˢ TP, joinI p ∈ TB := by
      rintro ⟨I1, I2⟩ hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      have hc1 : I1.card = rF := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).2
      have hc2 : I2.card = d' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
      have hh1 : idxHist I1 = α_F := (Finset.mem_filter.mp h1).2
      have hh2 : idxHist I2 = α_P := (Finset.mem_filter.mp h2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint (hdisj_maps I1 I2), Finset.card_map, Finset.card_map, hc1, hc2, hsum_split]
      · ext i; rw [idxHist_apply, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (hdisj_maps I1 I2))]
        by_cases hiF : i ∈ F
        · have hP0 : ((I2.map mapP).filter fun k => (finProdFinEquiv.symm k).1 = i).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k hk hki => by
              obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hk
              simp [mapP] at hki
              exact Finset.disjoint_left.mp hFP_disj hiF (hki ▸ (eP _).2))
          rw [hP0, add_zero]
          have hbij : ((I1.map mapF).filter fun k => (finProdFinEquiv.symm k).1 = i) =
              (I1.filter fun k => (finProdFinEquiv.symm k).1 = eF.symm ⟨i, hiF⟩).map mapF := by
            ext k; simp only [Finset.mem_filter, Finset.mem_map]
            constructor
            · rintro ⟨⟨a, ha, rfl⟩, hki⟩
              refine ⟨a, ⟨ha, ?_⟩, rfl⟩
              simp [mapF] at hki; apply eF.injective; exact Subtype.ext (by simpa using hki)
            · rintro ⟨a, ⟨ha, hka⟩, rfl⟩
              refine ⟨⟨a, ha, rfl⟩, ?_⟩
              have h1 : (finProdFinEquiv.symm (mapF a)).1 = (eF (finProdFinEquiv.symm a).1).1 := by
                change (finProdFinEquiv.symm (finProdFinEquiv
                  ((eF (finProdFinEquiv.symm a).1).1, inclF (finProdFinEquiv.symm a).2))).1 = _
                rw [Equiv.symm_apply_apply]
              rw [h1, hka, Equiv.apply_symm_apply]
          rw [hbij, Finset.card_map, ← idxHist_apply, hh1]; simp [α_F]
        · have hF0 : ((I1.map mapF).filter fun k => (finProdFinEquiv.symm k).1 = i).card = 0 :=
            Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k hk hki => by
              obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hk
              simp [mapF] at hki; exact hiF (hki ▸ (eF _).2))
          rw [hF0, zero_add]
          by_cases hiP : i ∈ P
          · have hbij : ((I2.map mapP).filter fun k => (finProdFinEquiv.symm k).1 = i) =
                (I2.filter fun k => (finProdFinEquiv.symm k).1 = eP.symm ⟨i, hiP⟩).map mapP := by
              ext k; simp only [Finset.mem_filter, Finset.mem_map]
              constructor
              · rintro ⟨⟨b, hb, rfl⟩, hki⟩
                refine ⟨b, ⟨hb, ?_⟩, rfl⟩
                simp [mapP] at hki; apply eP.injective; exact Subtype.ext (by simpa using hki)
              · rintro ⟨b, ⟨hb, hkb⟩, rfl⟩
                refine ⟨⟨b, hb, rfl⟩, ?_⟩
                have h1 : (finProdFinEquiv.symm (mapP b)).1 = (eP (finProdFinEquiv.symm b).1).1 := by
                  change (finProdFinEquiv.symm (finProdFinEquiv
                    ((eP (finProdFinEquiv.symm b).1).1, inclP (finProdFinEquiv.symm b).2))).1 = _
                  rw [Equiv.symm_apply_apply]
                rw [h1, hkb, Equiv.apply_symm_apply]
            rw [hbij, Finset.card_map, ← idxHist_apply, hh2]; simp [α_P]
          · have hP0 : ((I2.map mapP).filter fun k => (finProdFinEquiv.symm k).1 = i).card = 0 :=
              Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k hk hki => by
                obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hk
                simp [mapP] at hki; exact hiP (hki ▸ (eP _).2))
            rw [hP0, hα_zero_out i hiF hiP]
    -- For each `(I1, I2) ∈ TF ×ˢ TP`, the submatrix `(stackMat B')_{joinI (I1, I2)}` is a row permutation of
    -- a block lower-triangular matrix with diagonal blocks `(stackMat A_F)_{I1}` and `(stackMat C_P)_{I2}`!
    have hdet_prod : ∀ p ∈ TF ×ˢ TP,
        (if h1 : p.1.card = rF then ‖((stackMat A_F).submatrix (p.1.orderEmbOfFin h1) id).det‖ ^ 2 else 0) *
        (if h2 : p.2.card = d' then ‖((stackMat C_P).submatrix (p.2.orderEmbOfFin h2) id).det‖ ^ 2 else 0) =
        if hJ : (joinI p).card = d then ‖((stackMat B').submatrix ((joinI p).orderEmbOfFin hJ) id).det‖ ^ 2 else 0 := by
      rintro ⟨I1, I2⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hm1, hm2⟩
      have h1 : I1.card = rF := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hm1).1).2
      have h2 : I2.card = d' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hm2).1).2
      have hJ : (joinI (I1, I2)).card = d := by
        dsimp only [joinI]
        rw [Finset.card_union_of_disjoint (hdisj_maps I1 I2), Finset.card_map, Finset.card_map, h1, h2, hsum_split]
      rw [dif_pos h1, dif_pos h2, dif_pos hJ]
      -- Build the block lower-triangular matrix `Mblk` with rows `mapF (emb1 a)` then `mapP (emb2 b)`:
      let splitEquiv : Fin rF ⊕ Fin d' ≃ Fin d := finSumFinEquiv.trans (finCongr hsum_split)
      let emb1 := I1.orderEmbOfFin h1
      let emb2 := I2.orderEmbOfFin h2
      let embJ := (joinI (I1, I2)).orderEmbOfFin hJ
      let pickRow : Fin d → Fin (m * d) := fun q => match splitEquiv.symm q with
        | Sum.inl a => mapF (emb1 a)
        | Sum.inr b => mapP (emb2 b)
      have hpick_mem : ∀ q : Fin d, pickRow q ∈ joinI (I1, I2) := fun q => by
        dsimp only [pickRow, joinI]
        cases splitEquiv.symm q with
        | inl a => exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨emb1 a, Finset.orderEmbOfFin_mem _ _ _, rfl⟩)
        | inr b => exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨emb2 b, Finset.orderEmbOfFin_mem _ _ _, rfl⟩)
      have hpick_inj : Function.Injective pickRow := fun q₁ q₂ h => by
        apply splitEquiv.symm.injective
        cases h1s : splitEquiv.symm q₁ <;> cases h2s : splitEquiv.symm q₂
        · simp only [pickRow, h1s, h2s] at h
          rw [emb1.injective (mapF.injective h)]
        · exfalso; simp only [pickRow, h1s, h2s] at h
          have hmem : mapF (emb1 _) ∈ I2.map mapP := h ▸ Finset.mem_map.mpr ⟨emb2 _, Finset.orderEmbOfFin_mem _ _ _, rfl⟩
          exact Finset.disjoint_left.mp (hdisj_maps I1 I2)
            (Finset.mem_map.mpr ⟨emb1 _, Finset.orderEmbOfFin_mem _ _ _, rfl⟩) hmem
        · exfalso; simp only [pickRow, h1s, h2s] at h
          have hmem : mapP (emb2 _) ∈ I1.map mapF := h ▸ Finset.mem_map.mpr ⟨emb1 _, Finset.orderEmbOfFin_mem _ _ _, rfl⟩
          exact Finset.disjoint_right.mp (hdisj_maps I1 I2)
            (Finset.mem_map.mpr ⟨emb2 _, Finset.orderEmbOfFin_mem _ _ _, rfl⟩) hmem
        · simp only [pickRow, h1s, h2s] at h
          rw [emb2.injective (mapP.injective h)]
      have hrangeJ : Set.range embJ = (joinI (I1, I2) : Set (Fin (m * d))) := Finset.range_orderEmbOfFin _ hJ
      have hbij : ∀ q : Fin d, ∃! t : Fin d, embJ t = pickRow q := fun q => by
        obtain ⟨t, ht⟩ := hrangeJ.ge (hpick_mem q)
        exact ⟨t, ht, fun t' ht' => embJ.injective (ht'.trans ht.symm)⟩
      let τ : Equiv.Perm (Fin d) :=
        Equiv.ofBijective (fun q => Classical.choose (hbij q))
          (Finite.injective_iff_bijective.mp fun q₁ q₂ h => hpick_inj (by
            rw [← (Classical.choose_spec (hbij q₁)).1, ← (Classical.choose_spec (hbij q₂)).1, h]))
      let Mblk : Matrix (Fin d) (Fin d) ℂ := ((stackMat B').submatrix embJ id).submatrix τ id
      have hMblk_norm : ‖Mblk.det‖ = ‖((stackMat B').submatrix embJ id).det‖ := by
        dsimp only [Mblk]
        rw [Matrix.det_permute, norm_mul]
        have hs : ‖((Equiv.Perm.sign τ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
        rw [hs, one_mul]
      -- Show `Mblkᵀ = blockSplitMatrix hsum_split ((stackMat A_F).submatrix emb1 id)ᵀ C_top ((stackMat C_P).submatrix emb2 id)ᵀ`!
      have hMblk_det : Mblk.det =
          ((stackMat A_F).submatrix emb1 id).det * ((stackMat C_P).submatrix emb2 id).det := by
        rw [← Matrix.det_transpose Mblk]
        let D1 := ((stackMat A_F).submatrix emb1 id)ᵀ
        let D2 := ((stackMat C_P).submatrix emb2 id)ᵀ
        let Ctop : Matrix (Fin rF) (Fin d') ℂ :=
          Matrix.of fun a b => Mblk (splitEquiv (Sum.inr b)) (splitEquiv (Sum.inl a))
        have hM_eq : Mblkᵀ = blockSplitMatrix hsum_split D1 Ctop D2 := by
          ext p q
          obtain ⟨sp, rfl⟩ := (blockSplitEquiv hsum_split).surjective p
          obtain ⟨sq, rfl⟩ := (blockSplitEquiv hsum_split).surjective q
          have hMblk_apply : ∀ u v : Fin d, Mblk u v = stackMat B' (pickRow u) v := fun u v => by
            simp only [Mblk, Matrix.submatrix_apply, id_eq]
            change stackMat B' (embJ (Classical.choose (hbij u))) v = stackMat B' (pickRow u) v
            rw [(Classical.choose_spec (hbij u)).1]
          cases sp with
          | inl a =>
            cases sq with
            | inl a' =>
              have hblk : blockSplitMatrix hsum_split D1 Ctop D2
                  (blockSplitEquiv hsum_split (Sum.inl a)) (blockSplitEquiv hsum_split (Sum.inl a')) = D1 a a' := by
                dsimp only [blockSplitMatrix]
                rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
                  Matrix.fromBlocks_apply₁₁]
              rw [hblk, Matrix.transpose_apply, hMblk_apply]
              have hpr : pickRow (blockSplitEquiv hsum_split (Sum.inl a')) = mapF (emb1 a') := by
                dsimp only [pickRow]
                change (match splitEquiv.symm (splitEquiv (Sum.inl a')) with
                  | Sum.inl x => mapF (emb1 x) | Sum.inr y => mapP (emb2 y)) = mapF (emb1 a')
                rw [Equiv.symm_apply_apply]
              rw [hpr]
              change B' (finProdFinEquiv.symm (finProdFinEquiv ((eF (finProdFinEquiv.symm (emb1 a')).1).1,
                  inclF (finProdFinEquiv.symm (emb1 a')).2))).1
                (finProdFinEquiv.symm (finProdFinEquiv ((eF (finProdFinEquiv.symm (emb1 a')).1).1,
                  inclF (finProdFinEquiv.symm (emb1 a')).2))).2 (blockSplitEquiv hsum_split (Sum.inl a)) =
                B' (eF (finProdFinEquiv.symm (emb1 a')).1).1 (inclF (finProdFinEquiv.symm (emb1 a')).2) (inclF a)
              rw [Equiv.symm_apply_apply]
              congr 1
            | inr b =>
              have hblk : blockSplitMatrix hsum_split D1 Ctop D2
                  (blockSplitEquiv hsum_split (Sum.inl a)) (blockSplitEquiv hsum_split (Sum.inr b)) = Ctop a b := by
                dsimp only [blockSplitMatrix]
                rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
                  Matrix.fromBlocks_apply₁₂]
              rw [hblk]; rfl
          | inr b =>
            cases sq with
            | inl a =>
              have hblk : blockSplitMatrix hsum_split D1 Ctop D2
                  (blockSplitEquiv hsum_split (Sum.inr b)) (blockSplitEquiv hsum_split (Sum.inl a)) = 0 := by
                dsimp only [blockSplitMatrix]
                rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
                  Matrix.fromBlocks_apply₂₁]; rfl
              rw [hblk, Matrix.transpose_apply, hMblk_apply]
              have hpr : pickRow (blockSplitEquiv hsum_split (Sum.inl a)) = mapF (emb1 a) := by
                dsimp only [pickRow]
                change (match splitEquiv.symm (splitEquiv (Sum.inl a)) with
                  | Sum.inl x => mapF (emb1 x) | Sum.inr y => mapP (emb2 y)) = mapF (emb1 a)
                rw [Equiv.symm_apply_apply]
              rw [hpr]
              change B' (finProdFinEquiv.symm (finProdFinEquiv ((eF (finProdFinEquiv.symm (emb1 a)).1).1,
                  inclF (finProdFinEquiv.symm (emb1 a)).2))).1
                (finProdFinEquiv.symm (finProdFinEquiv ((eF (finProdFinEquiv.symm (emb1 a)).1).1,
                  inclF (finProdFinEquiv.symm (emb1 a)).2))).2 (blockSplitEquiv hsum_split (Sum.inr b)) = 0
              rw [Equiv.symm_apply_apply]
              have hq_ge : rF ≤ (blockSplitEquiv hsum_split (Sum.inr b)).1 := by
                simp [blockSplitEquiv, finSumFinEquiv_apply_right]
              exact hB'_F_zero (eF (finProdFinEquiv.symm (emb1 a)).1).1 (eF (finProdFinEquiv.symm (emb1 a)).1).2
                (inclF (finProdFinEquiv.symm (emb1 a)).2) (blockSplitEquiv hsum_split (Sum.inr b)) (Or.inr hq_ge)
            | inr b' =>
              have hblk : blockSplitMatrix hsum_split D1 Ctop D2
                  (blockSplitEquiv hsum_split (Sum.inr b)) (blockSplitEquiv hsum_split (Sum.inr b')) = D2 b b' := by
                dsimp only [blockSplitMatrix]
                rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
                  Matrix.fromBlocks_apply₂₂]
              rw [hblk, Matrix.transpose_apply, hMblk_apply]
              have hpr : pickRow (blockSplitEquiv hsum_split (Sum.inr b')) = mapP (emb2 b') := by
                dsimp only [pickRow]
                change (match splitEquiv.symm (splitEquiv (Sum.inr b')) with
                  | Sum.inl x => mapF (emb1 x) | Sum.inr y => mapP (emb2 y)) = mapP (emb2 b')
                rw [Equiv.symm_apply_apply]
              rw [hpr]
              change B' (finProdFinEquiv.symm (finProdFinEquiv ((eP (finProdFinEquiv.symm (emb2 b')).1).1,
                  inclP (finProdFinEquiv.symm (emb2 b')).2))).1
                (finProdFinEquiv.symm (finProdFinEquiv ((eP (finProdFinEquiv.symm (emb2 b')).1).1,
                  inclP (finProdFinEquiv.symm (emb2 b')).2))).2 (blockSplitEquiv hsum_split (Sum.inr b)) =
                B' (eP (finProdFinEquiv.symm (emb2 b')).1).1 (inclP (finProdFinEquiv.symm (emb2 b')).2) (inclP b)
              rw [Equiv.symm_apply_apply]
              congr 1
        rw [hM_eq, blockSplitMatrix_det, Matrix.det_transpose, Matrix.det_transpose]
      rw [← hMblk_norm, hMblk_det, norm_mul, mul_pow]
    calc (∑ I1 ∈ TF, if h1 : I1.card = rF then ‖((stackMat A_F).submatrix (I1.orderEmbOfFin h1) id).det‖ ^ 2 else 0) *
         (∑ I2 ∈ TP, if h2 : I2.card = d' then ‖((stackMat C_P).submatrix (I2.orderEmbOfFin h2) id).det‖ ^ 2 else 0)
        = ∑ p ∈ TF ×ˢ TP,
            (if h1 : p.1.card = rF then ‖((stackMat A_F).submatrix (p.1.orderEmbOfFin h1) id).det‖ ^ 2 else 0) *
            (if h2 : p.2.card = d' then ‖((stackMat C_P).submatrix (p.2.orderEmbOfFin h2) id).det‖ ^ 2 else 0) := by
          rw [Finset.sum_product, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = ∑ p ∈ TF ×ˢ TP,
            if hJ : (joinI p).card = d then ‖((stackMat B').submatrix ((joinI p).orderEmbOfFin hJ) id).det‖ ^ 2 else 0 :=
          Finset.sum_congr rfl hdet_prod
      _ = ∑ J ∈ Finset.image joinI (TF ×ˢ TP),
            if hJ : J.card = d then ‖((stackMat B').submatrix (J.orderEmbOfFin hJ) id).det‖ ^ 2 else 0 :=
          (Finset.sum_image (f := fun J : Finset (Fin (m * d)) =>
            if hJ : J.card = d then ‖((stackMat B').submatrix (J.orderEmbOfFin hJ) id).det‖ ^ 2 else 0)
            fun x _ y _ h => hjoin_inj h).symm
      _ ≤ ∑ J ∈ TB, if hJ : J.card = d then ‖((stackMat B').submatrix (J.orderEmbOfFin hJ) id).det‖ ^ 2 else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hjoin_mem)
            (fun J _ _ => by split_ifs <;> positivity)
  -- Step 3: Bound the frozen block `A_F` using `fully_used_coeff_sq_le_gram`!
  have hF_bound : ‖(detPencilPoly A_F).coeff α_F‖ ^ 2 ≤ gramCoeff A_F α_F := by
    have hrk_AF : ∀ a : Fin F.card, Module.finrank ℂ (LinearMap.range (Matrix.toLin' (A_F a))) = rk (eF a).1 := fun a => by
      -- Since `B' (eF a).1` is zero outside the top-left `rF × rF` block `A_F a`, `rank (A_F a) = rank (B' (eF a).1) = rank (B (eF a).1)`!
      have hU_inj : Function.Injective (Matrix.toLin' Uᴴ) := fun x y hxy => by
        have := congrArg (U *ᵥ ·) hxy; simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hUr] using this
      have hW_surj : Function.Surjective (Matrix.toLin' W) := fun y =>
        ⟨Wᴴ *ᵥ y, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hWr]⟩
      have hrk_B' : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B' (eF a).1))) = rk (eF a).1 := by
        dsimp only [B', rk]
        rw [Matrix.toLin'_mul, Matrix.toLin'_mul, LinearMap.range_comp,
          LinearMap.range_eq_top.mpr hW_surj, Submodule.map_top, LinearMap.range_comp]
        exact (Submodule.equivMapOfInjective (Matrix.toLin' Uᴴ) hU_inj _).finrank_eq.symm
      rw [← hrk_B']
      let eR : LinearMap.range (Matrix.toLin' (A_F a)) ≃ₗ[ℂ] LinearMap.range (Matrix.toLin' (B' (eF a).1)) :=
        { toFun := fun ⟨y, hy⟩ => ⟨fun p => if hp : p.1 < rF then y ⟨p.1, hp⟩ else 0, by
            obtain ⟨x, rfl⟩ := hy
            refine ⟨fun q => if hq : q.1 < rF then x ⟨q.1, hq⟩ else 0, ?_⟩
            ext p
            simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
            by_cases hp : p.1 < rF
            · rw [dif_pos hp, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin d => q.1 < rF)]
              have htail : ∑ q ∈ Finset.univ.filter (fun q : Fin d => ¬ q.1 < rF),
                  B' (eF a).1 p q * (if hq : q.1 < rF then x ⟨q.1, hq⟩ else 0) = 0 :=
                Finset.sum_eq_zero fun q hq => by simp [(Finset.mem_filter.mp hq).2]
              rw [htail, add_zero]
              refine Finset.sum_bij (fun q hq => ⟨q.1, (Finset.mem_filter.mp hq).2⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin rF => x.1) h))
                (fun b _ => ⟨inclF b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
                (fun q hq => by
                  have hq' := (Finset.mem_filter.mp hq).2
                  simp [hq', A_F, inclF])
            · rw [dif_neg hp]
              exact Finset.sum_eq_zero fun q _ => by
                rw [hB'_F_zero (eF a).1 (eF a).2 p q (Or.inl (by omega)), zero_mul]⟩
          invFun := fun ⟨y, hy⟩ => ⟨fun b => y (inclF b), by
            obtain ⟨x, rfl⟩ := hy
            refine ⟨fun b => x (inclF b), ?_⟩
            ext b
            simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, A_F, Matrix.submatrix_apply]
            symm
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin d => q.1 < rF)]
            have htail : ∑ q ∈ Finset.univ.filter (fun q : Fin d => ¬ q.1 < rF),
                B' (eF a).1 (inclF b) q * x q = 0 :=
              Finset.sum_eq_zero fun q hq => by
                rw [hB'_F_zero (eF a).1 (eF a).2 (inclF b) q (Or.inr (by have := (Finset.mem_filter.mp hq).2; omega)), zero_mul]
            rw [htail, add_zero]
            refine Finset.sum_bij (fun q hq => ⟨q.1, (Finset.mem_filter.mp hq).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin rF => x.1) h))
              (fun b' _ => ⟨inclF b', Finset.mem_filter.mpr ⟨Finset.mem_univ _, b'.2⟩, rfl⟩)
              (fun q hq => rfl)⟩
          map_add' := fun ⟨x, _⟩ ⟨y, _⟩ => Subtype.ext (funext fun p => by
            change (if hp : p.1 < rF then (x + y) ⟨p.1, hp⟩ else 0) =
              (if hp : p.1 < rF then x ⟨p.1, hp⟩ else 0) + (if hp : p.1 < rF then y ⟨p.1, hp⟩ else 0)
            split_ifs <;> simp)
          map_smul' := fun c ⟨x, _⟩ => Subtype.ext (funext fun p => by
            change (if hp : p.1 < rF then (c • x) ⟨p.1, hp⟩ else 0) =
              c * (if hp : p.1 < rF then x ⟨p.1, hp⟩ else 0)
            split_ifs <;> simp)
          left_inv := fun ⟨y, _⟩ => Subtype.ext (funext fun b => by simp [inclF])
          right_inv := fun ⟨y, hy⟩ => Subtype.ext (funext fun p => by
            obtain ⟨x, rfl⟩ := hy
            by_cases hp : p.1 < rF
            · simp [hp, inclF]
            · simp only [hp, ↓reduceDIte, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
              symm; exact Finset.sum_eq_zero fun q _ => by
                rw [hB'_F_zero (eF a).1 (eF a).2 p q (Or.inl (by omega)), zero_mul]) }
      exact LinearEquiv.finrank_eq eR
    have hsum_AF : ∑ a : Fin F.card, Module.finrank ℂ (LinearMap.range (Matrix.toLin' (A_F a))) = rF := by
      simp_rw [hrk_AF]
      rw [Fintype.sum_equiv eF (fun a => rk (eF a).1) (fun x : F => rk x.1) (fun _ => rfl), Finset.sum_coe_sort F]
    have hαF_eq : α_F = Finsupp.equivFunOnFinite.symm
        (fun a : Fin F.card => Module.finrank ℂ (LinearMap.range (Matrix.toLin' (A_F a)))) := by
      ext a; simp only [α_F, Finsupp.equivFunOnFinite_symm_apply_apply, hrk_AF]
      exact (Finset.mem_filter.mp (eF a).2).2.2
    rw [hαF_eq]
    exact fully_used_coeff_sq_le_gram A_F hsum_AF
  -- Step 4: Bound the partial block `C_P` (`P.card ≤ 2`)!
  have hP_bound : ‖(detPencilPoly C_P).coeff α_P‖ ^ 2 ≤ gramCoeff C_P α_P := by
    have hPcard_le2 : P.card ≤ 2 := hpart
    by_cases hP0 : P.card = 0
    · -- `d' = 0`: both sides are `1`!
      have hd'0 : d' = 0 := by
        dsimp only [d']; rw [Finset.card_eq_zero.mp hP0, Finset.sum_empty]
      haveI : IsEmpty (Fin d') := by rw [hd'0]; infer_instance
      have hαP0 : α_P = 0 := by ext b; exact Fin.elim0 (hP0 ▸ b)
      rw [hαP0]
      unfold detPencilPoly gramCoeff gramPencilPoly
      simp [Matrix.det_isEmpty]
    · have hP_pos : 0 < P.card := Nat.pos_of_ne_zero hP0
      have hd'_pos : 1 ≤ d' := by
        obtain ⟨i0, hi0⟩ := Finset.card_pos.mp hP_pos
        have h1 : 1 ≤ α i0 := (Finset.mem_filter.mp hi0).2.1
        have h2 := Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) hi0
        dsimp only [d']; omega
      by_cases hP1 : P.card = 1
      · -- Single slice `C0`: `detPencilPoly C_P = C (det C0) * X_0^{d'}`, `gramPencilPoly C_P = C (‖det C0‖^2) * X_0^{d'}`!
        let b0 : Fin P.card := ⟨0, by omega⟩
        have hb0_uniq : ∀ b : Fin P.card, b = b0 := fun b => Fin.ext (by omega)
        have hαP_eq : α_P = Finsupp.single b0 d' := by
          ext b; rw [hb0_uniq b, Finsupp.single_eq_same]
          have h := hαP_deg
          rw [Finset.sum_eq_single b0 (fun b' _ hne => absurd (hb0_uniq b') hne)
            (fun hn => absurd (Finset.mem_univ b0) hn)] at h
          exact h
        let CmapP : ℂ →+* MvPolynomial (Fin P.card) ℂ := MvPolynomial.C
        have hdet1 : detPencilPoly C_P = MvPolynomial.monomial (Finsupp.single b0 d') (C_P b0).det := by
          unfold detPencilPoly
          rw [Finset.sum_eq_single b0 (fun b' _ hne => absurd (hb0_uniq b') hne)
            (fun hn => absurd (Finset.mem_univ b0) hn)]
          change ((MvPolynomial.X b0 : MvPolynomial (Fin P.card) ℂ) • CmapP.mapMatrix (C_P b0)).det = _
          rw [Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det CmapP, MvPolynomial.X_pow_eq_monomial,
            mul_comm, MvPolynomial.C_mul_monomial, mul_one]
        have hgram1 : gramPencilPoly C_P = MvPolynomial.monomial (Finsupp.single b0 d') ((‖(C_P b0).det‖ ^ 2 : ℝ) : ℂ) := by
          unfold gramPencilPoly
          rw [Finset.sum_eq_single b0 (fun b' _ hne => absurd (hb0_uniq b') hne)
            (fun hn => absurd (Finset.mem_univ b0) hn)]
          change ((MvPolynomial.X b0 : MvPolynomial (Fin P.card) ℂ) • CmapP.mapMatrix ((C_P b0)ᴴ * C_P b0)).det = _
          rw [Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det CmapP, Matrix.det_mul,
            Matrix.det_conjTranspose, Complex.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj,
            Complex.normSq_eq_norm_sq, MvPolynomial.X_pow_eq_monomial, mul_comm,
            MvPolynomial.C_mul_monomial, mul_one]
        rw [hαP_eq, hdet1, MvPolynomial.coeff_monomial, if_pos rfl]
        unfold gramCoeff; rw [hgram1, MvPolynomial.coeff_monomial, if_pos rfl, Complex.ofReal_re]
      · -- `P.card = 2`: `α_P` is an endpoint of `detPencilPoly C_P` (by extremality of `α`!), apply `binary_endpoint_coeff_sq_le_gram`!
        have hP2 : P.card = 2 := by omega
        let e2 : Fin 2 ≃ Fin P.card := finCongr hP2.symm
        let C2 : Fin 2 → Matrix (Fin d') (Fin d') ℂ := fun j => C_P (e2 j)
        let k0 : ℕ := α_P (e2 0)
        have hk0_le : k0 ≤ d' := by
          have := Finset.single_le_sum (f := fun b => α_P b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (e2 0))
          omega
        have hαP_k1 : α_P (e2 1) = d' - k0 := by
          have h := hαP_deg
          rw [← e2.sum_comp, Fin.sum_univ_two] at h; dsimp only [k0]; omega
        -- Relate `detPencilPoly C2` / `gramPencilPoly C2` to `detPencilPoly C_P` / `gramPencilPoly C_P` via `rename e2`!
        have hdet2 : ∀ s : ℕ, s ≤ d' →
            (detPencilPoly C2).coeff (Finsupp.single 0 s + Finsupp.single 1 (d' - s)) =
              (detPencilPoly C_P).coeff (Finsupp.single (e2 0) s + Finsupp.single (e2 1) (d' - s)) := fun s _ => by
          have hren : MvPolynomial.rename e2 (detPencilPoly C2) = detPencilPoly C_P := by
            unfold detPencilPoly
            let fRen : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin P.card) ℂ :=
              (MvPolynomial.rename (R := ℂ) e2).toRingHom
            change fRen _ = _
            rw [RingHom.map_det fRen]
            congr 1; apply Matrix.ext; intro p q
            simp only [fRen, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, MvPolynomial.rename_X,
              MvPolynomial.rename_C, smul_eq_mul, C2]
            exact Fintype.sum_equiv e2 _ _ fun _ => rfl
          rw [← hren]
          have hc := MvPolynomial.coeff_rename_mapDomain e2 e2.injective (detPencilPoly C2)
            (Finsupp.single 0 s + Finsupp.single 1 (d' - s))
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single] at hc
          exact hc.symm
        have hgram2 : gramCoeff C2 (Finsupp.single 0 k0 + Finsupp.single 1 (d' - k0)) = gramCoeff C_P α_P := by
          have hren : MvPolynomial.rename e2 (gramPencilPoly C2) = gramPencilPoly C_P := by
            unfold gramPencilPoly
            let fRen : MvPolynomial (Fin 2) ℂ →+* MvPolynomial (Fin P.card) ℂ :=
              (MvPolynomial.rename (R := ℂ) e2).toRingHom
            change fRen _ = _
            rw [RingHom.map_det fRen]
            congr 1; apply Matrix.ext; intro p q
            simp only [fRen, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply,
              AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, MvPolynomial.rename_X,
              MvPolynomial.rename_C, smul_eq_mul, C2]
            exact Fintype.sum_equiv e2 _ _ fun _ => rfl
          unfold gramCoeff; rw [← hren]
          have hα_rew : α_P = Finsupp.mapDomain e2 (Finsupp.single 0 k0 + Finsupp.single 1 (d' - k0)) := by
            rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
            ext b; obtain ⟨j, rfl⟩ := e2.surjective b
            fin_cases j
            · simp [k0, e2.injective.eq_iff]
            · simp [hαP_k1, e2.injective.eq_iff]
          rw [hα_rew, MvPolynomial.coeff_rename_mapDomain e2 e2.injective]
        have hα_rew_det : (detPencilPoly C2).coeff (Finsupp.single 0 k0 + Finsupp.single 1 (d' - k0)) =
            (detPencilPoly C_P).coeff α_P := by
          rw [hdet2 k0 hk0_le]
          congr 1; ext b; obtain ⟨j, rfl⟩ := e2.surjective b
          fin_cases j <;> simp [k0, hαP_k1, e2.injective.eq_iff]
        -- Extremality of `α` in `detPencilPoly B` implies `k0` is an endpoint of `detPencilPoly C2`!
        have hend : (∀ k' : ℕ, k' ≤ d' → k0 < k' →
            (detPencilPoly C2).coeff (Finsupp.single 0 k' + Finsupp.single 1 (d' - k')) = 0) ∨
          (∀ k' : ℕ, k' < k0 →
            (detPencilPoly C2).coeff (Finsupp.single 0 k' + Finsupp.single 1 (d' - k')) = 0) := by
          obtain ⟨hα_ne, w, hw⟩ := hα
          have hAF_ne : (detPencilPoly A_F).coeff α_F ≠ 0 := fun h0 => by
            rw [h0, zero_mul] at hcoeff_α
            have hn := detPencilPoly_unitary_norm B hUl hWl α
            rw [show (fun i => Uᴴ * B i * W) = B' from rfl, hcoeff_α, norm_zero] at hn
            exact hα_ne (norm_eq_zero.mp hn.symm)
          let i0 : Fin m := (eP (e2 0)).1
          let i1 : Fin m := (eP (e2 1)).1
          have hi0_ne_i1 : i0 ≠ i1 := fun h => by
            have := e2.injective (eP.injective (Subtype.ext h)); exact zero_ne_one this
          have hlift_zero : ∀ k' : ℕ, k' ≤ d' → k' ≠ k0 →
              ((k' : ℤ) - (k0 : ℤ)) * (w i0 - w i1) ≥ 0 →
              (detPencilPoly C2).coeff (Finsupp.single 0 k' + Finsupp.single 1 (d' - k')) = 0 := fun k' hk' hne hsign => by
            rw [hdet2 k' hk']
            let β_P : Fin P.card →₀ ℕ := Finsupp.single (e2 0) k' + Finsupp.single (e2 1) (d' - k')
            have hβ_deg : ∑ b : Fin P.card, β_P b = d' := by
              rw [← e2.sum_comp, Fin.sum_univ_two]; simp [β_P, e2.injective.eq_iff]; omega
            let β_full : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm
              (fun i => if hi : i ∈ F then α i else if hp : i ∈ P then β_P (eP.symm ⟨i, hp⟩) else 0)
            have hβ_ne_α : β_full ≠ α := fun h => hne (by
              have hi := congrArg (fun g : Fin m →₀ ℕ => g i0) h
              have hnotF : i0 ∉ F := fun hm => Finset.disjoint_left.mp hFP_disj hm (eP (e2 0)).2
              have hinP : i0 ∈ P := (eP (e2 0)).2
              have hsym : eP.symm ⟨i0, hinP⟩ = e2 0 := eP.symm_apply_apply (e2 0)
              simp only [β_full, Finsupp.equivFunOnFinite_symm_apply_apply, hnotF, dite_false, hinP,
                dite_true, hsym, β_P, Finsupp.add_apply, Finsupp.single_eq_same,
                Finsupp.single_apply, if_neg (fun h' => one_ne_zero (e2.injective h')), add_zero] at hi
              dsimp only [k0, α_P]; simp only [Finsupp.equivFunOnFinite_symm_apply_apply]; exact hi)
            by_contra hc_ne
            have hB'_ne : (detPencilPoly B').coeff β_full ≠ 0 := by
              rw [hcoeff_split β_P hβ_deg]; exact mul_ne_zero hAF_ne hc_ne
            have hB_ne : (detPencilPoly B).coeff β_full ≠ 0 := fun h0 => by
              have hn := detPencilPoly_unitary_norm B hUl hWl β_full
              rw [show (fun i => Uᴴ * B i * W) = B' from rfl, h0, norm_zero] at hn
              exact hB'_ne (norm_eq_zero.mp hn)
            have hstrict := hw β_full (MvPolynomial.mem_support_iff.mpr hB_ne) hβ_ne_α
            -- Compute `∑ i, w i * β_full i - ∑ i, w i * α i = (k' - k0) * (w i0 - w i1)` in `ℤ`!
            have hdiff_w : (∑ i : Fin m, w i * (β_full i : ℤ)) - (∑ i : Fin m, w i * (α i : ℤ)) =
                ((k' : ℤ) - (k0 : ℤ)) * (w i0 - w i1) := by
              rw [← Finset.sum_sub_distrib]
              have hterm_diff : ∀ i : Fin m, w i * (β_full i : ℤ) - w i * (α i : ℤ) =
                  if i = i0 then w i0 * ((k' : ℤ) - (k0 : ℤ))
                  else if i = i1 then w i1 * ((k0 : ℤ) - (k' : ℤ)) else 0 := fun i => by
                by_cases h0 : i = i0
                · subst h0; rw [if_pos rfl]
                  have hnotF : i0 ∉ F := fun hm => Finset.disjoint_left.mp hFP_disj hm (eP (e2 0)).2
                  have hinP : i0 ∈ P := (eP (e2 0)).2
                  have hsym : eP.symm ⟨i0, hinP⟩ = e2 0 := eP.symm_apply_apply (e2 0)
                  have hβi0 : β_full i0 = k' := by
                    simp [β_full, hnotF, hinP, hsym, β_P, e2.injective.eq_iff]
                  have hαi0 : α i0 = k0 := by simp [k0, α_P, i0]
                  rw [hβi0, hαi0]; ring
                · rw [if_neg h0]
                  by_cases h1 : i = i1
                  · subst h1; rw [if_pos rfl]
                    have hnotF : i1 ∉ F := fun hm => Finset.disjoint_left.mp hFP_disj hm (eP (e2 1)).2
                    have hinP : i1 ∈ P := (eP (e2 1)).2
                    have hsym : eP.symm ⟨i1, hinP⟩ = e2 1 := eP.symm_apply_apply (e2 1)
                    have hβi1 : β_full i1 = d' - k' := by
                      simp [β_full, hnotF, hinP, hsym, β_P, e2.injective.eq_iff]
                    have hαi1 : α i1 = d' - k0 := by
                      have := hαP_k1; simpa [α_P, i1] using this
                    rw [hβi1, hαi1, Int.ofNat_sub hk', Int.ofNat_sub hk0_le]; ring
                  · rw [if_neg h1]
                    have heq : β_full i = α i := by
                      dsimp only [β_full]; simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
                      split_ifs with hF hP
                      · rfl
                      · exfalso
                        have hb : eP.symm ⟨i, hP⟩ = e2 0 ∨ eP.symm ⟨i, hP⟩ = e2 1 := by
                          obtain ⟨j, hj⟩ := e2.surjective (eP.symm ⟨i, hP⟩)
                          fin_cases j
                          · left; exact hj.symm
                          · right; exact hj.symm
                        rcases hb with hb0 | hb1
                        · exact h0 (by have := congrArg (fun x => (eP x).1) hb0; simpa [i0] using this)
                        · exact h1 (by have := congrArg (fun x => (eP x).1) hb1; simpa [i1] using this)
                      · exact (hα_zero_out i hF hP).symm
                    rw [heq, sub_self]
              simp_rw [hterm_diff]
              have hsum2 : ∑ i : Fin m, (if i = i0 then w i0 * ((k' : ℤ) - (k0 : ℤ))
                  else if i = i1 then w i1 * ((k0 : ℤ) - (k' : ℤ)) else 0) =
                  w i0 * ((k' : ℤ) - (k0 : ℤ)) + w i1 * ((k0 : ℤ) - (k' : ℤ)) := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), if_pos rfl]
                congr 1
                rw [Finset.sum_eq_single i1]
                · rw [if_neg hi0_ne_i1.symm, if_pos rfl]
                · intro i hi hne
                  rw [if_neg (Finset.ne_of_mem_erase hi), if_neg hne]
                · intro h; exact absurd (Finset.mem_erase.mpr ⟨hi0_ne_i1.symm, Finset.mem_univ i1⟩) h
              rw [hsum2]; ring
            omega
          by_cases hwi : w i1 ≤ w i0
          · left; intro k' hk' hgt
            exact hlift_zero k' hk' (by omega)
              (mul_nonneg (by omega : 0 ≤ (k' : ℤ) - (k0 : ℤ)) (by omega : 0 ≤ w i0 - w i1))
          · right; intro k' hlt
            exact hlift_zero k' (by omega) (by omega)
              (mul_nonneg_of_nonpos_of_nonpos
                (by omega : (k' : ℤ) - (k0 : ℤ) ≤ 0) (by omega : w i0 - w i1 ≤ 0))
        rw [← hα_rew_det, ← hgram2]
        exact binary_endpoint_coeff_sq_le_gram hd'_pos C2 hk0_le hend
  -- Combine Steps 1–4!
  rw [hcoeff_α, norm_mul, mul_pow]
  exact (mul_le_mul hF_bound hP_bound (sq_nonneg _) (gramCoeff_nonneg A_F α_F)).trans hgram_split

/-- **Theorem D'(2a) (Dimension `d ≤ 2`, arbitrary `m`)**:
for every complex tuple `B : Fin m → Matrix (Fin d) (Fin d) ℂ` with `1 ≤ d ≤ 2`,
`∑ α ∈ exposedVertices (detPencilPoly B), ‖(detPencilPoly B).coeff α‖ ^ 2 ≤ (avgFrobEnergy B) ^ d`. -/
theorem all_vertices_sum_sq_le_dim_le_two {d m : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (B : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    ∑ α ∈ exposedVertices (detPencilPoly B), ‖(detPencilPoly B).coeff α‖ ^ 2 ≤
      (avgFrobEnergy B) ^ d := by
  classical
  have hterm : ∀ α ∈ exposedVertices (detPencilPoly B),
      ‖(detPencilPoly B).coeff α‖ ^ 2 ≤ gramCoeff B α := fun α hα => by
    have hv := mem_exposedVertices_iff.mp hα
    have hdeg := detPencilPoly_degree_eq B (MvPolynomial.mem_support_iff.mpr hv.1)
    refine all_vertices_coeff_le_gram_at_most_two_partial hd1 B hv ?_
    have hsub : (Finset.univ.filter fun i : Fin m =>
        0 < α i ∧ α i < Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i)))) ⊆
        (Finset.univ.filter fun i : Fin m => 0 < α i) :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
    have hcard_pos : (Finset.univ.filter fun i : Fin m => 0 < α i).card ≤ d := by
      calc (Finset.univ.filter fun i : Fin m => 0 < α i).card
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin m => 0 < α i), 1 := by simp
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => 0 < α i), α i :=
            Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i : Fin m, α i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = d := hdeg
    exact ((Finset.card_le_card hsub).trans hcard_pos).trans hd2
  have hsub_supp : exposedVertices (detPencilPoly B) ⊆ (gramPencilPoly B).support := by
    intro α hα
    have hle := hterm α hα
    have hpos : 0 < ‖(detPencilPoly B).coeff α‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (mem_exposedVertices_iff.mp hα).1) 2
    have hq_pos : 0 < gramCoeff B α := lt_of_lt_of_le hpos hle
    exact MvPolynomial.mem_support_iff.mpr fun h0 => by
      have : gramCoeff B α = 0 := by unfold gramCoeff; rw [h0, Complex.zero_re]
      linarith
  exact (Finset.sum_le_sum hterm).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg hsub_supp fun _ _ _ => gramCoeff_nonneg B _).trans
      (sum_gramCoeff_le_avgFrobEnergy_pow hd1 B))

/-! ### Section 3b: Dimension-3 Layer Inequality, Squarefree & `d = m = 3` Theorems, and `3 × 3` Obstruction -/

set_option maxHeartbeats 800000 in
/-- Exact SVD diagonalization of a rank-2 complex `3 × 3` matrix:
there exist unitaries `U, W` and positive reals `a, b > 0` such that
`Uᴴ * A * W = Matrix.diagonal ![a, b, 0]`. -/
lemma exists_svd_rank2_fin3 (A : Matrix (Fin 3) (Fin 3) ℂ)
    (hrk : Module.finrank ℂ (LinearMap.range (Matrix.toLin' A)) = 2) :
    ∃ (U W : Matrix (Fin 3) (Fin 3) ℂ) (a b : ℝ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ 0 < a ∧ 0 < b ∧
      Uᴴ * A * W = Matrix.diagonal ![(a : ℂ), (b : ℂ), 0] := by
  classical
  let S : Matrix (Fin 3) (Fin 3) ℂ := Aᴴ * A
  have hS_herm : S.IsHermitian := by
    dsimp only [S]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  let W0 : Matrix (Fin 3) (Fin 3) ℂ := (hS_herm.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℂ)
  let ev : Fin 3 → ℝ := hS_herm.eigenvalues
  have hW0l : W0ᴴ * W0 = 1 := Matrix.mem_unitaryGroup_iff'.mp hS_herm.eigenvectorUnitary.2
  have hW0r : W0 * W0ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hS_herm.eigenvectorUnitary.2
  have hspec : S = W0 * Matrix.diagonal (fun p => (ev p : ℂ)) * W0ᴴ := spectral_theorem_eq hS_herm
  have hW0_diag : W0ᴴ * S * W0 = Matrix.diagonal (fun p => (ev p : ℂ)) := by
    rw [hspec]
    calc W0ᴴ * (W0 * Matrix.diagonal (fun p => (ev p : ℂ)) * W0ᴴ) * W0
        = (W0ᴴ * W0) * Matrix.diagonal (fun p => (ev p : ℂ)) * (W0ᴴ * W0) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun p => (ev p : ℂ)) := by rw [hW0l, Matrix.one_mul, Matrix.mul_one]
  -- Nonnegativity of eigenvalues and exact count of zero eigenvalues (= 1, since `ker S = ker A` has dim `1`)!
  have hAW0_gram : (A * W0)ᴴ * (A * W0) = Matrix.diagonal (fun p => (ev p : ℂ)) := by
    rw [Matrix.conjTranspose_mul]
    calc W0ᴴ * Aᴴ * (A * W0) = W0ᴴ * S * W0 := by simp only [S, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun p => (ev p : ℂ)) := hW0_diag
  have hev_eq_norm : ∀ p : Fin 3, ev p = ∑ r : Fin 3, ‖(A * W0) r p‖ ^ 2 := fun p => by
    have h1 := congrFun (congrFun hAW0_gram p) p
    have hre := congrArg Complex.re h1
    rw [Matrix.diagonal_apply_eq, Complex.ofReal_re, Matrix.mul_apply, Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hev_nn : ∀ p : Fin 3, 0 ≤ ev p := fun p => by
    rw [hev_eq_norm p]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hker_eq : LinearMap.ker (Matrix.toLin' (A * W0)) =
      Submodule.span ℂ {v : Fin 3 → ℂ | ∃ p : Fin 3, ev p = 0 ∧ v = Pi.single p 1} := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx
      have hx_norm : ∀ p : Fin 3, ev p = 0 ∨ x p = 0 := by
        have hdot : star x ⬝ᵥ ((A * W0)ᴴ * (A * W0)) *ᵥ x = 0 := by
          rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, dotProduct_zero]
        rw [hAW0_gram] at hdot
        have hre := congrArg Complex.re hdot
        simp only [Complex.zero_re, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum] at hre
        have hsum0 : ∑ p : Fin 3, ev p * ‖x p‖ ^ 2 = 0 := by
          rw [← hre]; refine Finset.sum_congr rfl fun p _ => ?_
          rw [Complex.star_def]
          have h1 : (starRingEnd ℂ) (x p) * ((ev p : ℂ) * x p) = (ev p : ℂ) * ((starRingEnd ℂ) (x p) * x p) := by ring
          rw [h1, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
        intro p
        have hterm0 : ev p * ‖x p‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun q _ => mul_nonneg (hev_nn q) (sq_nonneg _)).mp hsum0 p (Finset.mem_univ p)
        rcases mul_eq_zero.mp hterm0 with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      have hx_sum : x = ∑ p : Fin 3, x p • Pi.single p (1 : ℂ) := by
        ext q; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx_sum]
      refine Submodule.sum_mem _ fun p _ => ?_
      rcases hx_norm p with hp0 | hxp0
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp0, rfl⟩)
      · rw [hxp0, zero_smul]; exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨p, hp0, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply]
      have hsum0 : ∑ r : Fin 3, ‖(A * W0) r p‖ ^ 2 = 0 := by rw [← hev_eq_norm p, hp0]
      ext r
      have hterm0 : ‖(A * W0) r p‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 r (Finset.mem_univ r)
      have h0 : (A * W0) r p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h0
  have hker_dim : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (A * W0))) = 1 := by
    have hrange_eq : LinearMap.range (Matrix.toLin' (A * W0)) = LinearMap.range (Matrix.toLin' A) := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩; exact ⟨W0 *ᵥ x, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec]⟩
      · rintro _ ⟨x, rfl⟩; exact ⟨W0ᴴ *ᵥ x, by simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hW0r]⟩
    have hrt := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (A * W0))
    rw [hrange_eq, hrk, Module.finrank_pi, Fintype.card_fin] at hrt; omega
  have hzero_card : (Finset.univ.filter fun p : Fin 3 => ev p = 0).card = 1 := by
    let S0 : Finset (Fin 3) := Finset.univ.filter fun p : Fin 3 => ev p = 0
    have hset : ({v : Fin 3 → ℂ | ∃ p : Fin 3, ev p = 0 ∧ v = Pi.single p 1} : Set (Fin 3 → ℂ)) =
        Set.range (fun p : S0 => (Pi.single p.1 (1 : ℂ) : Fin 3 → ℂ)) := by
      ext v; simp [S0, eq_comm]
    have hli : LinearIndependent ℂ (fun p : S0 => (Pi.single p.1 (1 : ℂ) : Fin 3 → ℂ)) := by
      rw [Fintype.linearIndependent_iff]; intro c hc p
      have hp := congrFun hc p.1
      rw [Finset.sum_apply, Finset.sum_eq_single p] at hp
      · simpa using hp
      · intro q _ hqp; simp [Pi.single_apply, show p.1 ≠ q.1 from fun h => hqp (Subtype.ext h.symm)]
      · intro hm; exact absurd (Finset.mem_univ p) hm
    have h1 := hker_dim
    rw [hker_eq, hset, finrank_span_eq_card hli, Fintype.card_coe] at h1
    exact h1
  obtain ⟨p0, hp0_sing⟩ := Finset.card_eq_one.mp hzero_card
  have hp0_mem : p0 ∈ Finset.univ.filter (fun p : Fin 3 => ev p = 0) := by
    rw [hp0_sing]; exact Finset.mem_singleton_self p0
  have hp0_zero : ev p0 = 0 := (Finset.mem_filter.mp hp0_mem).2
  have hother_pos : ∀ p : Fin 3, p ≠ p0 → 0 < ev p := fun p hp =>
    lt_of_le_of_ne (hev_nn p) fun h0 => hp (Finset.mem_singleton.mp (hp0_sing ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, h0.symm⟩))
  -- Permute columns of `W0` via `Equiv.swap p0 2` so the zero eigenvalue sits at index `2`!
  let σ : Equiv.Perm (Fin 3) := Equiv.swap p0 2
  let Pmat : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r c => if r = σ c then 1 else 0
  have hP_l : Pmatᴴ * Pmat = 1 := by
    ext r c; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Pmat, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ c)]
    · by_cases hrc : r = c
      · subst hrc; simp
      · rw [if_neg hrc, if_neg (fun h => hrc (σ.injective h.symm))]; simp
    · intro k _ hk; rw [if_neg hk, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hP_r : Pmat * Pmatᴴ = 1 := by
    ext r c; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Pmat, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ.symm c)]
    · rw [Equiv.apply_symm_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · rw [if_neg hrc]; simp
    · intro k _ hk
      have hck : c ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [hck]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  let W : Matrix (Fin 3) (Fin 3) ℂ := W0 * Pmat
  have hWl : Wᴴ * W = 1 := by
    rw [Matrix.conjTranspose_mul]
    calc Pmatᴴ * W0ᴴ * (W0 * Pmat) = Pmatᴴ * (W0ᴴ * W0) * Pmat := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW0l, Matrix.mul_one, hP_l]
  have hWr : W * Wᴴ = 1 := by
    rw [Matrix.conjTranspose_mul]
    calc W0 * Pmat * (Pmatᴴ * W0ᴴ) = W0 * (Pmat * Pmatᴴ) * W0ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP_r, Matrix.mul_one, hW0r]
  have hAW_col : ∀ r c : Fin 3, (A * W) r c = (A * W0) r (σ c) := fun r c => by
    rw [← Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single (σ c)]
    · simp [Pmat]
    · intro k _ hk; simp [Pmat, hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  let ev' : Fin 3 → ℝ := fun c => ev (σ c)
  have hev'0 : 0 < ev' 0 := hother_pos (σ 0) (fun h => by
    have h2 : σ 0 = σ 2 := by rw [h]; simp [σ]
    exact absurd (σ.injective h2) (by decide))
  have hev'1 : 0 < ev' 1 := hother_pos (σ 1) (fun h => by
    have h2 : σ 1 = σ 2 := by rw [h]; simp [σ]
    exact absurd (σ.injective h2) (by decide))
  have hev'2 : ev' 2 = 0 := by simp [ev', σ, hp0_zero]
  have hAW_gram : (A * W)ᴴ * (A * W) = Matrix.diagonal (fun c => (ev' c : ℂ)) := by
    ext r c
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    have hsum : ∑ k : Fin 3, (A * W)ᴴ r k * (A * W) k c = ((A * W0)ᴴ * (A * W0)) (σ r) (σ c) := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => by
        simp only [Matrix.conjTranspose_apply, hAW_col]
    rw [hsum, hAW0_gram, Matrix.diagonal_apply]
    simp [ev', σ.injective.eq_iff]
  let a : ℝ := Real.sqrt (ev' 0)
  let b : ℝ := Real.sqrt (ev' 1)
  have ha : 0 < a := Real.sqrt_pos.mpr hev'0
  have hb : 0 < b := Real.sqrt_pos.mpr hev'1
  -- Orthonormal first two columns `u0, u1`, completed by the complex cross product `u2`!
  let u0 : Fin 3 → ℂ := fun r => ((a⁻¹ : ℝ) : ℂ) * (A * W) r 0
  let u1 : Fin 3 → ℂ := fun r => ((b⁻¹ : ℝ) : ℂ) * (A * W) r 1
  let u2 : Fin 3 → ℂ := fun r => match r with
    | 0 => star (u0 1 * u1 2 - u0 2 * u1 1)
    | 1 => star (u0 2 * u1 0 - u0 0 * u1 2)
    | 2 => star (u0 0 * u1 1 - u0 1 * u1 0)
  have hu00 : star u0 ⬝ᵥ u0 = 1 := by
    have h0 := congrFun (congrFun hAW_gram 0) 0
    rw [Matrix.mul_apply, Matrix.diagonal_apply_eq] at h0
    have hsq : ((a : ℂ) ^ 2) = (ev' 0 : ℂ) := by exact_mod_cast Real.sq_sqrt hev'0.le
    have ha_ne : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    calc star u0 ⬝ᵥ u0
        = (((a⁻¹ : ℝ) : ℂ) ^ 2) * ∑ r : Fin 3, (A * W)ᴴ 0 r * (A * W) r 0 := by
            rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
            simp only [u0, Pi.star_apply, Matrix.conjTranspose_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
            ring
      _ = (((a⁻¹ : ℝ) : ℂ) ^ 2) * (a : ℂ) ^ 2 := by rw [h0, hsq]
      _ = 1 := by push_cast; field_simp [ha_ne]
  have hu11 : star u1 ⬝ᵥ u1 = 1 := by
    have h1 := congrFun (congrFun hAW_gram 1) 1
    rw [Matrix.mul_apply, Matrix.diagonal_apply_eq] at h1
    have hsq : ((b : ℂ) ^ 2) = (ev' 1 : ℂ) := by exact_mod_cast Real.sq_sqrt hev'1.le
    have hb_ne : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    calc star u1 ⬝ᵥ u1
        = (((b⁻¹ : ℝ) : ℂ) ^ 2) * ∑ r : Fin 3, (A * W)ᴴ 1 r * (A * W) r 1 := by
            rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
            simp only [u1, Pi.star_apply, Matrix.conjTranspose_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
            ring
      _ = (((b⁻¹ : ℝ) : ℂ) ^ 2) * (b : ℂ) ^ 2 := by rw [h1, hsq]
      _ = 1 := by push_cast; field_simp [hb_ne]
  have hu01 : star u0 ⬝ᵥ u1 = 0 := by
    have h01 := congrFun (congrFun hAW_gram 0) 1
    rw [Matrix.mul_apply, Matrix.diagonal_apply_ne _ (by decide)] at h01
    calc star u0 ⬝ᵥ u1
        = ((a⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ) * ∑ r : Fin 3, (A * W)ᴴ 0 r * (A * W) r 1 := by
            rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
            simp only [u0, u1, Pi.star_apply, Matrix.conjTranspose_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
            ring
      _ = 0 := by rw [h01, mul_zero]
  have hu10 : star u1 ⬝ᵥ u0 = 0 := by
    have h := congrArg star hu01
    rw [star_zero] at h
    rw [← h, dotProduct, dotProduct, star_sum]
    refine Finset.sum_congr rfl fun r _ => by simp [mul_comm]
  have hu02 : star u0 ⬝ᵥ u2 = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, u2, Complex.star_def, ← map_mul, ← map_add]
    have h0 : u0 0 * (u0 1 * u1 2 - u0 2 * u1 1) + u0 1 * (u0 2 * u1 0 - u0 0 * u1 2) +
        u0 2 * (u0 0 * u1 1 - u0 1 * u1 0) = 0 := by ring
    rw [h0, map_zero]
  have hu12 : star u1 ⬝ᵥ u2 = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, u2, Complex.star_def, ← map_mul, ← map_add]
    have h0 : u1 0 * (u0 1 * u1 2 - u0 2 * u1 1) + u1 1 * (u0 2 * u1 0 - u0 0 * u1 2) +
        u1 2 * (u0 0 * u1 1 - u0 1 * u1 0) = 0 := by ring
    rw [h0, map_zero]
  have hu22 : star u2 ⬝ᵥ u2 = 1 := by
    have hlag : star u2 ⬝ᵥ u2 = (star u0 ⬝ᵥ u0) * (star u1 ⬝ᵥ u1) - (star u0 ⬝ᵥ u1) * (star u1 ⬝ᵥ u0) := by
      simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, u2, star_star, star_sub, star_mul']
      ring
    rw [hlag, hu00, hu11, hu01, hu10]; ring
  let U : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun r c => match c with | 0 => u0 r | 1 => u1 r | 2 => u2 r
  have hu20 : star u2 ⬝ᵥ u0 = 0 := by
    have h := congrArg star hu02; rw [star_zero] at h
    rw [← h, dotProduct, dotProduct, star_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Pi.star_apply, Pi.star_apply, star_mul', star_star, mul_comm]
  have hu21 : star u2 ⬝ᵥ u1 = 0 := by
    have h := congrArg star hu12; rw [star_zero] at h
    rw [← h, dotProduct, dotProduct, star_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Pi.star_apply, Pi.star_apply, star_mul', star_star, mul_comm]
  have hUl : Uᴴ * U = 1 := by
    ext r c; rw [Matrix.mul_apply, Matrix.one_apply]
    fin_cases r <;> fin_cases c
    · simpa [U, dotProduct] using hu00
    · simpa [U, dotProduct] using hu01
    · simpa [U, dotProduct] using hu02
    · simpa [U, dotProduct] using hu10
    · simpa [U, dotProduct] using hu11
    · simpa [U, dotProduct] using hu12
    · simpa [U, dotProduct] using hu20
    · simpa [U, dotProduct] using hu21
    · simpa [U, dotProduct] using hu22
  have hUr : U * Uᴴ = 1 := mul_eq_one_comm.mp hUl
  have hcol2_zero : ∀ r : Fin 3, (A * W) r 2 = 0 := fun r => by
    have h2 := congrFun (congrFun hAW_gram 2) 2
    rw [Matrix.mul_apply, Matrix.diagonal_apply_eq, hev'2, Complex.ofReal_zero] at h2
    have hre := congrArg Complex.re h2
    rw [Complex.zero_re, Complex.re_sum] at hre
    have hsum0 : ∑ k : Fin 3, ‖(A * W) k 2‖ ^ 2 = 0 := by
      rw [← hre]; refine Finset.sum_congr rfl fun k _ => by
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 r (Finset.mem_univ r)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hAW_eq : A * W = U * Matrix.diagonal ![(a : ℂ), (b : ℂ), 0] := by
    ext r c; rw [Matrix.mul_diagonal]
    fin_cases c
    · simp only [U, Matrix.of_apply, Matrix.cons_val_zero, u0]
      have ha_ne : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      push_cast; field_simp [ha_ne]
    · simp only [U, Matrix.of_apply, Matrix.cons_val_one, Matrix.head_cons, u1]
      have hb_ne : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
      push_cast; field_simp [hb_ne]
    · change (A * W) r 2 = u2 r * (![(a : ℂ), (b : ℂ), 0] 2)
      have h20 : (![(a : ℂ), (b : ℂ), 0] : Fin 3 → ℂ) 2 = 0 := rfl
      rw [h20, mul_zero]
      exact hcol2_zero r
  refine ⟨U, W, a, b, hUl, hUr, hWl, hWr, ha, hb, ?_⟩
  rw [Matrix.mul_assoc, hAW_eq, ← Matrix.mul_assoc, hUl, Matrix.one_mul]

/-- Elementary `2 × 2` rank-2 matrix nuclear-norm inequality (proved without `∧^2 C` SVD):
for `L : Matrix (Fin m) (Fin 2) ℂ`, `X : Matrix (Fin 2) (Fin m) ℂ`, and `C := L * X`,
`∑ j, ∑ k, ‖C j k‖ ^ 2 + 2 * ∑ j, ∑ k ∈ Finset.univ.filter (j < ·), ‖C j j * C k k - C j k * C k j‖ ≤ (∑ j, ∑ r, ‖L j r‖ ^ 2) * (∑ r, ∑ k, ‖X r k‖ ^ 2)`. -/
lemma rank2_frob_add_two_minors_le {m : ℕ}
    (L : Matrix (Fin m) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin m) ℂ) :
    let C : Matrix (Fin m) (Fin m) ℂ := L * X
    (∑ j : Fin m, ∑ k : Fin m, ‖C j k‖ ^ 2) +
      2 * ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖C j j * C k k - C j k * C k j‖ ≤
      (∑ j : Fin m, ∑ r : Fin 2, ‖L j r‖ ^ 2) * (∑ r : Fin 2, ∑ k : Fin m, ‖X r k‖ ^ 2) := by
  classical
  intro C
  let G_L : Matrix (Fin 2) (Fin 2) ℂ := Lᴴ * L
  let GX : Matrix (Fin 2) (Fin 2) ℂ := X * Xᴴ
  have hG_L_herm : G_L.IsHermitian := by
    dsimp only [G_L]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hGX_herm : GX.IsHermitian := by
    dsimp only [GX]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  let U : Matrix (Fin 2) (Fin 2) ℂ := (hG_L_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  let lam : Fin 2 → ℝ := hG_L_herm.eigenvalues
  have hUl : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hG_L_herm.eigenvectorUnitary.2
  have hUr : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG_L_herm.eigenvectorUnitary.2
  have hspecL : G_L = U * Matrix.diagonal (fun p => (lam p : ℂ)) * Uᴴ := spectral_theorem_eq hG_L_herm
  have hlam_nn : ∀ p : Fin 2, 0 ≤ lam p := fun p => by
    have hdiag : Uᴴ * G_L * U = Matrix.diagonal (fun q => (lam q : ℂ)) := by
      rw [hspecL]
      calc Uᴴ * (U * Matrix.diagonal (fun q => (lam q : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal (fun q => (lam q : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun q => (lam q : ℂ)) := by rw [hUl, Matrix.one_mul, Matrix.mul_one]
    have h1 := congrFun (congrFun hdiag p) p
    have hre := congrArg Complex.re h1
    rw [Matrix.diagonal_apply_eq, Complex.ofReal_re] at hre
    have heq : (Uᴴ * G_L * U) p p = ((L * U)ᴴ * (L * U)) p p := by
      rw [Matrix.conjTranspose_mul]; simp only [G_L, Matrix.mul_assoc]
    rw [heq, Matrix.mul_apply, Complex.re_sum] at hre
    rw [← hre]; refine Finset.sum_nonneg fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  let H : Matrix (Fin 2) (Fin 2) ℂ := Uᴴ * GX * U
  have hH_herm : H.IsHermitian := by
    dsimp only [H]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hGX_herm.eq]; simp only [Matrix.mul_assoc]
  have hH_diag_nn : ∀ p : Fin 2, 0 ≤ (H p p).re := fun p => by
    have heq : H p p = ((Uᴴ * X) * (Uᴴ * X)ᴴ) p p := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [H, GX, Matrix.mul_assoc]
    rw [heq, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_nonneg _
  have hH_diag_im : ∀ p : Fin 2, (H p p).im = 0 := fun p => by
    have h := congrFun (congrFun hH_herm.eq p) p
    have him := congrArg Complex.im h
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at him; linarith
  -- Trace identities:
  have htrL : ∑ j : Fin m, ∑ r : Fin 2, ‖L j r‖ ^ 2 = lam 0 + lam 1 := by
    have h1 : (G_L.trace).re = ∑ j : Fin m, ∑ r : Fin 2, ‖L j r‖ ^ 2 := by
      rw [Matrix.trace]; simp_rw [Matrix.diag_apply]; rw [Complex.re_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show G_L r r = ∑ j : Fin m, Lᴴ r j * L j r from Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : G_L.trace = ((lam 0 + lam 1 : ℝ) : ℂ) := by
      rw [hspecL, Matrix.trace_mul_cycle, hUl, Matrix.one_mul, Matrix.trace_diagonal, Fin.sum_univ_two]; push_cast; ring
    rw [← h1, h2, Complex.ofReal_re]
  have htrX : ∑ r : Fin 2, ∑ k : Fin m, ‖X r k‖ ^ 2 = (H 0 0).re + (H 1 1).re := by
    have h1 : (GX.trace).re = ∑ r : Fin 2, ∑ k : Fin m, ‖X r k‖ ^ 2 := by
      rw [Matrix.trace]; simp_rw [Matrix.diag_apply]; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [show GX r r = ∑ k : Fin m, X r k * Xᴴ k r from Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => by
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : H.trace = GX.trace := by
      dsimp only [H]; rw [Matrix.trace_mul_cycle, hUr, Matrix.one_mul]
    rw [← h1, ← h2, Matrix.trace]; simp_rw [Matrix.diag_apply]; rw [Fin.sum_univ_two, Complex.add_re]
  have hfrobC : ∑ j : Fin m, ∑ k : Fin m, ‖C j k‖ ^ 2 = lam 0 * (H 0 0).re + lam 1 * (H 1 1).re := by
    have h1 : ((Cᴴ * C).trace).re = ∑ j : Fin m, ∑ k : Fin m, ‖C j k‖ ^ 2 := by
      rw [Matrix.trace]; simp_rw [Matrix.diag_apply]; rw [Complex.re_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (Cᴴ * C) k k = ∑ j : Fin m, Cᴴ k j * C j k from Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : (Cᴴ * C).trace = (Matrix.diagonal (fun p => (lam p : ℂ)) * H).trace := by
      have hCC : Cᴴ * C = Xᴴ * G_L * X := by
        dsimp only [C, G_L]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      calc (Cᴴ * C).trace = (Xᴴ * G_L * X).trace := by rw [hCC]
        _ = (X * Xᴴ * G_L).trace := Matrix.trace_mul_cycle Xᴴ G_L X
        _ = (G_L * GX).trace := Matrix.trace_mul_comm (X * Xᴴ) G_L
        _ = (U * Matrix.diagonal (fun p => (lam p : ℂ)) * Uᴴ * GX).trace := by rw [hspecL]
        _ = (U * (Matrix.diagonal (fun p => (lam p : ℂ)) * (Uᴴ * GX))).trace := by simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun p => (lam p : ℂ)) * (Uᴴ * GX) * U).trace := Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun p => (lam p : ℂ)) * H).trace := by simp only [H, Matrix.mul_assoc]
    rw [← h1, h2, Matrix.trace]; simp_rw [Matrix.diag_apply]
    rw [Fin.sum_univ_two, Matrix.diagonal_mul, Matrix.diagonal_mul,
      Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  -- `2 × 2` Lagrange identities for `G_L.det` and `GX.det`!
  have hdetL_eq : (G_L.det).re = ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k),
      ‖L j 0 * L k 1 - L j 1 * L k 0‖ ^ 2 := by
    have hdouble : 2 * (G_L.det).re = ∑ j : Fin m, ∑ k : Fin m, ‖L j 0 * L k 1 - L j 1 * L k 0‖ ^ 2 := by
      have hterm : ∀ j k : Fin m, ‖L j 0 * L k 1 - L j 1 * L k 0‖ ^ 2 =
          (‖L j 0‖ ^ 2 * ‖L k 1‖ ^ 2 + ‖L j 1‖ ^ 2 * ‖L k 0‖ ^ 2) -
            ((star (L j 0) * L j 1) * (star (L k 1) * L k 0) + (star (L j 1) * L j 0) * (star (L k 0) * L k 1)).re := fun j k => by
        have hs : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        have hexp : ((‖L j 0 * L k 1 - L j 1 * L k 0‖ ^ 2 : ℝ) : ℂ) =
            ((‖L j 0‖ ^ 2 * ‖L k 1‖ ^ 2 + ‖L j 1‖ ^ 2 * ‖L k 0‖ ^ 2 : ℝ) : ℂ) -
              ((star (L j 0) * L j 1) * (star (L k 1) * L k 0) + (star (L j 1) * L j 0) * (star (L k 0) * L k 1)) := by
          rw [← hs]
          simp only [star_sub, star_mul', Complex.ofReal_add, Complex.ofReal_mul, ← hs]
          ring
        have hre := congrArg Complex.re hexp
        rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hre
        exact hre
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      have hG_L00 : (G_L 0 0).re = ∑ j : Fin m, ‖L j 0‖ ^ 2 := by
        rw [show G_L 0 0 = ∑ j : Fin m, Lᴴ 0 j * L j 0 from Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hG_L11 : (G_L 1 1).re = ∑ j : Fin m, ‖L j 1‖ ^ 2 := by
        rw [show G_L 1 1 = ∑ j : Fin m, Lᴴ 1 j * L j 1 from Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hG_L00_im : (G_L 0 0).im = 0 := by
        have h := congrFun (congrFun hG_L_herm.eq 0) 0; have := congrArg Complex.im h
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this; linarith
      have hG_L11_im : (G_L 1 1).im = 0 := by
        have h := congrFun (congrFun hG_L_herm.eq 1) 1; have := congrArg Complex.im h
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this; linarith
      have hG_L01 : G_L 0 1 = ∑ j : Fin m, star (L j 0) * L j 1 := Matrix.mul_apply
      have hG_L10 : G_L 1 0 = ∑ j : Fin m, star (L j 1) * L j 0 := Matrix.mul_apply
      rw [Matrix.det_fin_two, Complex.sub_re, Complex.mul_re, hG_L00_im, hG_L11_im, hG_L00, hG_L11]
      have hsum_add : (∑ j : Fin m, (star (L j 0) * L j 1 * (∑ k : Fin m, star (L k 1) * L k 0) +
          star (L j 1) * L j 0 * (∑ k : Fin m, star (L k 0) * L k 1))).re =
          2 * (G_L 0 1 * G_L 1 0).re := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hG_L01, ← hG_L10,
          mul_comm (G_L 1 0) (G_L 0 1), Complex.add_re]; ring
      have hrew : (∑ j : Fin m, ∑ k : Fin m,
          (star (L j 0) * L j 1 * (star (L k 1) * L k 0) + star (L j 1) * L j 0 * (star (L k 0) * L k 1))).re =
          2 * (G_L 0 1 * G_L 1 0).re := by
        rw [← hsum_add]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hrew]; ring
    -- Split `∑_{j, k}` into `j < k` and `k < j` (diagonal `j = k` vanishes; symmetry gives `2 * ∑_{j < k}`)!
    have hsplit : ∑ j : Fin m, ∑ k : Fin m, ‖L j 0 * L k 1 - L j 1 * L k 0‖ ^ 2 =
        2 * ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖L j 0 * L k 1 - L j 1 * L k 0‖ ^ 2 := by
      have h1 : ∀ j : Fin m, ∑ k : Fin m, ‖L j 0 * L k 1 - L j 1 * L k 0‖ ^ 2 =
          (∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖L j 0 * L k 1 - L j 1 * L k 0‖ ^ 2) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin m => k < j), ‖L j 0 * L k 1 - L j 1 * L k 0‖ ^ 2) := fun j => by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m => j < k)]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun k : Fin m => ¬j < k)) (fun k : Fin m => k < j)]
        have hlt_eq : (Finset.univ.filter fun k : Fin m => ¬j < k).filter (fun k : Fin m => k < j) =
            Finset.univ.filter (fun k : Fin m => k < j) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨not_lt.mpr h.le, h⟩⟩
        have heq_zero : ∑ k ∈ (Finset.univ.filter fun k : Fin m => ¬j < k).filter (fun k : Fin m => ¬k < j),
            ‖L j 0 * L k 1 - L j 1 * L k 0‖ ^ 2 = 0 := Finset.sum_eq_zero fun k hk => by
          have hk' := Finset.mem_filter.mp hk
          have hkj : k = j := le_antisymm (not_lt.mp (Finset.mem_filter.mp hk'.1).2) (not_lt.mp hk'.2)
          subst hkj; simp [mul_comm]
        rw [hlt_eq, heq_zero, add_zero]
      simp_rw [h1, Finset.sum_add_distrib]
      have hswap : ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => k < j), ‖L j 0 * L k 1 - L j 1 * L k 0‖ ^ 2 =
          ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖L j 0 * L k 1 - L j 1 * L k 0‖ ^ 2 := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
          split_ifs
          · rw [← norm_neg]; congr 2; ring
          · rfl
      rw [hswap]; ring
    linarith
  have hdetX_eq : (GX.det).re = ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k),
      ‖X 0 j * X 1 k - X 1 j * X 0 k‖ ^ 2 := by
    have hdouble : 2 * (GX.det).re = ∑ j : Fin m, ∑ k : Fin m, ‖X 0 j * X 1 k - X 1 j * X 0 k‖ ^ 2 := by
      have hterm : ∀ j k : Fin m, ‖X 0 j * X 1 k - X 1 j * X 0 k‖ ^ 2 =
          (‖X 0 j‖ ^ 2 * ‖X 1 k‖ ^ 2 + ‖X 1 j‖ ^ 2 * ‖X 0 k‖ ^ 2) -
            ((X 0 j * star (X 1 j)) * (X 1 k * star (X 0 k)) + (X 1 j * star (X 0 j)) * (X 0 k * star (X 1 k))).re := fun j k => by
        have hs : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
          rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
        have hexp : ((‖X 0 j * X 1 k - X 1 j * X 0 k‖ ^ 2 : ℝ) : ℂ) =
            ((‖X 0 j‖ ^ 2 * ‖X 1 k‖ ^ 2 + ‖X 1 j‖ ^ 2 * ‖X 0 k‖ ^ 2 : ℝ) : ℂ) -
              ((X 0 j * star (X 1 j)) * (X 1 k * star (X 0 k)) + (X 1 j * star (X 0 j)) * (X 0 k * star (X 1 k))) := by
          rw [← hs]
          simp only [star_sub, star_mul', Complex.ofReal_add, Complex.ofReal_mul, ← hs]
          ring
        have hre := congrArg Complex.re hexp
        rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at hre
        exact hre
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Complex.re_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      have hGX00 : (GX 0 0).re = ∑ j : Fin m, ‖X 0 j‖ ^ 2 := by
        rw [show GX 0 0 = ∑ j : Fin m, X 0 j * Xᴴ j 0 from Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hGX11 : (GX 1 1).re = ∑ j : Fin m, ‖X 1 j‖ ^ 2 := by
        rw [show GX 1 1 = ∑ j : Fin m, X 1 j * Xᴴ j 1 from Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => by
          rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hGX00_im : (GX 0 0).im = 0 := by
        have h := congrFun (congrFun hGX_herm.eq 0) 0; have := congrArg Complex.im h
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this; linarith
      have hGX11_im : (GX 1 1).im = 0 := by
        have h := congrFun (congrFun hGX_herm.eq 1) 1; have := congrArg Complex.im h
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this; linarith
      have hGX01 : GX 0 1 = ∑ j : Fin m, X 0 j * star (X 1 j) := Matrix.mul_apply
      have hGX10 : GX 1 0 = ∑ j : Fin m, X 1 j * star (X 0 j) := Matrix.mul_apply
      rw [Matrix.det_fin_two, Complex.sub_re, Complex.mul_re, hGX00_im, hGX11_im, hGX00, hGX11]
      have hsum_add : (∑ j : Fin m, (X 0 j * star (X 1 j) * (∑ k : Fin m, X 1 k * star (X 0 k)) +
          X 1 j * star (X 0 j) * (∑ k : Fin m, X 0 k * star (X 1 k)))).re = 2 * (GX 0 1 * GX 1 0).re := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hGX01, ← hGX10,
          mul_comm (GX 1 0) (GX 0 1), Complex.add_re]; ring
      have hrew : (∑ j : Fin m, ∑ k : Fin m,
          (X 0 j * star (X 1 j) * (X 1 k * star (X 0 k)) + X 1 j * star (X 0 j) * (X 0 k * star (X 1 k)))).re =
          2 * (GX 0 1 * GX 1 0).re := by
        rw [← hsum_add]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hrew]; ring
    have hsplit : ∑ j : Fin m, ∑ k : Fin m, ‖X 0 j * X 1 k - X 1 j * X 0 k‖ ^ 2 =
        2 * ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖X 0 j * X 1 k - X 1 j * X 0 k‖ ^ 2 := by
      have h1 : ∀ j : Fin m, ∑ k : Fin m, ‖X 0 j * X 1 k - X 1 j * X 0 k‖ ^ 2 =
          (∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖X 0 j * X 1 k - X 1 j * X 0 k‖ ^ 2) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin m => k < j), ‖X 0 j * X 1 k - X 1 j * X 0 k‖ ^ 2) := fun j => by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m => j < k)]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun k : Fin m => ¬j < k)) (fun k : Fin m => k < j)]
        have hlt_eq : (Finset.univ.filter fun k : Fin m => ¬j < k).filter (fun k : Fin m => k < j) =
            Finset.univ.filter (fun k : Fin m => k < j) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨not_lt.mpr h.le, h⟩⟩
        have heq_zero : ∑ k ∈ (Finset.univ.filter fun k : Fin m => ¬j < k).filter (fun k : Fin m => ¬k < j),
            ‖X 0 j * X 1 k - X 1 j * X 0 k‖ ^ 2 = 0 := Finset.sum_eq_zero fun k hk => by
          have hk' := Finset.mem_filter.mp hk
          have hkj : k = j := le_antisymm (not_lt.mp (Finset.mem_filter.mp hk'.1).2) (not_lt.mp hk'.2)
          subst hkj; simp [mul_comm]
        rw [hlt_eq, heq_zero, add_zero]
      simp_rw [h1, Finset.sum_add_distrib]
      have hswap : ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => k < j), ‖X 0 j * X 1 k - X 1 j * X 0 k‖ ^ 2 =
          ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖X 0 j * X 1 k - X 1 j * X 0 k‖ ^ 2 := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
          split_ifs
          · rw [← norm_neg]; congr 2; ring
          · rfl
      rw [hswap]; ring
    linarith
  -- Bound `G_L.det` and `GX.det` by `lam 0 * lam 1` and `(H 0 0).re * (H 1 1).re`:
  have hdetL_val : (G_L.det).re = lam 0 * lam 1 := by
    have hdet : G_L.det = ((lam 0 * lam 1 : ℝ) : ℂ) := by
      rw [hspecL, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUr, Matrix.det_one, one_mul,
        Matrix.det_diagonal, Fin.prod_univ_two]; push_cast; ring
    rw [hdet, Complex.ofReal_re]
  have hdetX_le : (GX.det).re ≤ (H 0 0).re * (H 1 1).re := by
    have hdet : GX.det = H.det := by
      dsimp only [H]
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUl, Matrix.det_one, one_mul]
    rw [hdet, Matrix.det_fin_two, Complex.sub_re, Complex.mul_re, hH_diag_im 0, hH_diag_im 1]
    have h10 : H 1 0 = star (H 0 1) := congrFun (congrFun hH_herm.eq 1) 0 |>.symm
    have hprod_re : (H 0 1 * H 1 0).re = ‖H 0 1‖ ^ 2 := by
      rw [h10, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hprod_re]; nlinarith [sq_nonneg ‖H 0 1‖]
  -- `2 × 2` Cauchy–Binet + Cauchy–Schwarz + scalar AM–GM!
  have hminor_sum : 2 * ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖C j j * C k k - C j k * C k j‖ ≤
      lam 0 * (H 1 1).re + lam 1 * (H 0 0).re := by
    have hfac : ∀ j k : Fin m, ‖C j j * C k k - C j k * C k j‖ =
        ‖L j 0 * L k 1 - L j 1 * L k 0‖ * ‖X 0 j * X 1 k - X 1 j * X 0 k‖ := fun j k => by
      rw [← norm_mul]; congr 1
      simp only [C, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hcs : (∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖C j j * C k k - C j k * C k j‖) ^ 2 ≤
        (G_L.det).re * (GX.det).re := by
      let S_pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 < p.2
      have hrew : ∀ f : Fin m → Fin m → ℝ,
          ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), f j k = ∑ p ∈ S_pairs, f p.1 p.2 := fun f => by
        rw [Finset.sum_filter]
        simp_rw [Finset.sum_filter]
        exact (Fintype.sum_prod_type (fun p : Fin m × Fin m => if p.1 < p.2 then f p.1 p.2 else 0)).symm
      rw [hdetL_eq, hdetX_eq, hrew, hrew, hrew]
      simp_rw [hfac]
      exact Finset.sum_mul_sq_le_sq_mul_sq S_pairs
        (fun p => ‖L p.1 0 * L p.2 1 - L p.1 1 * L p.2 0‖)
        (fun p => ‖X 0 p.1 * X 1 p.2 - X 1 p.1 * X 0 p.2‖)
    have hnn_sum : 0 ≤ ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖C j j * C k k - C j k * C k j‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hnn_rhs : 0 ≤ lam 0 * (H 1 1).re + lam 1 * (H 0 0).re :=
      add_nonneg (mul_nonneg (hlam_nn 0) (hH_diag_nn 1)) (mul_nonneg (hlam_nn 1) (hH_diag_nn 0))
    have hsq_le : (2 * ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖C j j * C k k - C j k * C k j‖) ^ 2 ≤
        (lam 0 * (H 1 1).re + lam 1 * (H 0 0).re) ^ 2 := by
      calc (2 * ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖C j j * C k k - C j k * C k j‖) ^ 2
          = 4 * (∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖C j j * C k k - C j k * C k j‖) ^ 2 := by ring
        _ ≤ 4 * ((G_L.det).re * (GX.det).re) := by linarith
        _ ≤ 4 * ((lam 0 * lam 1) * ((H 0 0).re * (H 1 1).re)) := by
            rw [hdetL_val]; nlinarith [mul_nonneg (hlam_nn 0) (hlam_nn 1)]
        _ ≤ (lam 0 * (H 1 1).re + lam 1 * (H 0 0).re) ^ 2 := by nlinarith [sq_nonneg (lam 0 * (H 1 1).re - lam 1 * (H 0 0).re)]
    nlinarith
  rw [hfrobC, htrL, htrX]
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **Dimension-3 Degree-1 Layer Inequality (Theorem D' key lemma)**:
if `B : Fin m → Matrix (Fin 3) (Fin 3) ℂ` has a rank-2 slice `B i0` such that every monomial in
`(detPencilPoly B).support` has `α i0 ≤ 1`, then the sum of squared vertex coefficients in the
`α i0 = 1` layer is bounded by the sum of Gram coefficients in the `α i0 = 1` layer! -/
theorem all_vertices_dim3_layer_ineq {m : ℕ} (B : Fin m → Matrix (Fin 3) (Fin 3) ℂ)
    (i0 : Fin m)
    (hrk : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i0))) = 2)
    (hdeg1 : ∀ α ∈ (detPencilPoly B).support, α i0 ≤ 1) :
    ∑ α ∈ (exposedVertices (detPencilPoly B)).filter (fun α => α i0 = 1),
        ‖(detPencilPoly B).coeff α‖ ^ 2 ≤
      ∑ α ∈ (gramPencilPoly B).support.filter (fun α => α i0 = 1), gramCoeff B α := by
  classical
  -- Step 1: Unitary SVD reduction so `B' i0 = diag(a, b, 0)` with `a, b > 0`!
  obtain ⟨U, W, a, b, hUl, hUr, hWl, hWr, ha, hb, hdiag⟩ := exists_svd_rank2_fin3 (B i0) hrk
  let B' : Fin m → Matrix (Fin 3) (Fin 3) ℂ := fun i => Uᴴ * B i * W
  have hB'_i0 : B' i0 = Matrix.diagonal ![(a : ℂ), (b : ℂ), 0] := hdiag
  have hdet_norm : ∀ α, ‖(detPencilPoly B').coeff α‖ = ‖(detPencilPoly B).coeff α‖ := fun α =>
    detPencilPoly_unitary_norm B hUl hWl α
  have hgram_eq : gramPencilPoly B' = gramPencilPoly B := gramPencilPoly_unitary B hUl hWl hWr
  have hgram_coeff : ∀ α, gramCoeff B' α = gramCoeff B α := fun α => gramCoeff_unitary B hUl hWl hWr α
  have hsupp_eq : (detPencilPoly B').support = (detPencilPoly B).support := by
    ext α
    rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
    constructor <;> intro h h0 <;> apply h <;> exact norm_eq_zero.mp (by
      have := hdet_norm α; rw [h0, norm_zero] at this; linarith [norm_nonneg ((detPencilPoly B').coeff α), norm_nonneg ((detPencilPoly B).coeff α)])
  have hverts_eq : exposedVertices (detPencilPoly B') = exposedVertices (detPencilPoly B) := by
    ext α
    rw [mem_exposedVertices_iff, mem_exposedVertices_iff]
    simp only [IsExposedVertex, hsupp_eq]
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨fun h0 => hne (norm_eq_zero.mp (by rw [hdet_norm α, h0, norm_zero])), h⟩
    · rintro ⟨hne, h⟩
      refine ⟨fun h0 => hne (norm_eq_zero.mp (by rw [← hdet_norm α, h0, norm_zero])), h⟩
  rw [← hverts_eq, ← hgram_eq]
  simp_rw [← hdet_norm, ← hgram_coeff]
  -- Step 2: Show `B' j 2 2 = 0` for every `j : Fin m` (from vanishing of `[X i0^2 * X j]` in `detPencilPoly B'`)!
  let S : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin m) ℂ) :=
    ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℂ) • (B' i).map MvPolynomial.C
  have hdet_eq : detPencilPoly B' = S.det := rfl
  have hS_apply : ∀ r c : Fin 3, S r c = ∑ i : Fin m, MvPolynomial.C (B' i r c) * MvPolynomial.X i := fun r c => by
    simp only [S, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hB'_22 : ∀ j : Fin m, B' j 2 2 = 0 := fun j => by
    by_cases hj : j = i0
    · subst hj; rw [hB'_i0]; simp
    · let α0 : Fin m →₀ ℕ := Finsupp.single i0 2 + Finsupp.single j 1
      have hα0_zero : (detPencilPoly B').coeff α0 = 0 := by
        by_contra hne
        have hle := hdeg1 α0 (hsupp_eq ▸ MvPolynomial.mem_support_iff.mpr hne)
        simp [α0, hj] at hle
      -- Compute `(S.det).coeff α0 = a * b * B' j 2 2` via `Matrix.det_fin_three`!
      have hcoeff_prod : ∀ r1 c1 r2 c2 r3 c3 : Fin 3,
          (S r1 c1 * S r2 c2 * S r3 c3).coeff α0 =
            B' i0 r1 c1 * B' i0 r2 c2 * B' j r3 c3 +
            B' i0 r1 c1 * B' j r2 c2 * B' i0 r3 c3 +
            B' j r1 c1 * B' i0 r2 c2 * B' i0 r3 c3 := fun r1 c1 r2 c2 r3 c3 => by
        rw [hS_apply, hS_apply, hS_apply]
        have htri_expand : ((∑ i1 : Fin m, MvPolynomial.C (B' i1 r1 c1) * MvPolynomial.X i1) *
              (∑ i2 : Fin m, MvPolynomial.C (B' i2 r2 c2) * MvPolynomial.X i2) *
              (∑ i3 : Fin m, MvPolynomial.C (B' i3 r3 c3) * MvPolynomial.X i3)).coeff α0 =
            ∑ i1 : Fin m, ∑ i2 : Fin m, ∑ i3 : Fin m,
              (MvPolynomial.C (B' i1 r1 c1) * MvPolynomial.X i1 *
                (MvPolynomial.C (B' i2 r2 c2) * MvPolynomial.X i2) *
                (MvPolynomial.C (B' i3 r3 c3) * MvPolynomial.X i3)).coeff α0 := by
          rw [Finset.sum_mul, Finset.sum_mul, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun i1 _ => ?_
          rw [Finset.mul_sum (a := MvPolynomial.C (B' i1 r1 c1) * MvPolynomial.X i1), Finset.sum_mul, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun i2 _ => ?_
          rw [Finset.mul_sum, MvPolynomial.coeff_sum]
        rw [htri_expand]
        have hterm : ∀ i1 i2 i3 : Fin m,
            (MvPolynomial.C (B' i1 r1 c1) * MvPolynomial.X i1 *
              (MvPolynomial.C (B' i2 r2 c2) * MvPolynomial.X i2) *
              (MvPolynomial.C (B' i3 r3 c3) * MvPolynomial.X i3)).coeff α0 =
            if Finsupp.single i1 1 + Finsupp.single i2 1 + Finsupp.single i3 1 = α0
            then B' i1 r1 c1 * B' i2 r2 c2 * B' i3 r3 c3 else 0 := fun i1 i2 i3 => by
          have hmon : MvPolynomial.C (B' i1 r1 c1) * MvPolynomial.X i1 *
                (MvPolynomial.C (B' i2 r2 c2) * MvPolynomial.X i2) *
                (MvPolynomial.C (B' i3 r3 c3) * MvPolynomial.X i3) =
              MvPolynomial.monomial (Finsupp.single i1 1 + Finsupp.single i2 1 + Finsupp.single i3 1)
                (B' i1 r1 c1 * B' i2 r2 c2 * B' i3 r3 c3) := by
            have hX : ∀ k : Fin m, (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) = MvPolynomial.monomial (Finsupp.single k 1) 1 :=
              fun _ => rfl
            calc MvPolynomial.C (B' i1 r1 c1) * MvPolynomial.X i1 *
                  (MvPolynomial.C (B' i2 r2 c2) * MvPolynomial.X i2) *
                  (MvPolynomial.C (B' i3 r3 c3) * MvPolynomial.X i3)
                = MvPolynomial.C (B' i1 r1 c1 * B' i2 r2 c2 * B' i3 r3 c3) *
                  (MvPolynomial.X i1 * MvPolynomial.X i2 * MvPolynomial.X i3) := by
                    simp only [map_mul]; ring
              _ = MvPolynomial.C (B' i1 r1 c1 * B' i2 r2 c2 * B' i3 r3 c3) *
                  MvPolynomial.monomial (Finsupp.single i1 1 + Finsupp.single i2 1 + Finsupp.single i3 1) 1 := by
                    rw [hX i1, hX i2, hX i3, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
              _ = _ := by rw [MvPolynomial.C_mul_monomial, mul_one]
          rw [hmon, MvPolynomial.coeff_monomial]
        simp_rw [hterm]
        have hcond : ∀ i1 i2 i3 : Fin m,
            Finsupp.single i1 1 + Finsupp.single i2 1 + Finsupp.single i3 1 = α0 ↔
              (i1 = i0 ∧ i2 = i0 ∧ i3 = j) ∨ (i1 = i0 ∧ i2 = j ∧ i3 = i0) ∨ (i1 = j ∧ i2 = i0 ∧ i3 = i0) := fun i1 i2 i3 => by
          constructor
          · intro h
            have hmem : ∀ x, x ∈ ({i1, i2, i3} : Finset (Fin m)) → x = i0 ∨ x = j := fun x hx => by
              by_contra hne; push Not at hne
              have hval := congrArg (fun f : Fin m →₀ ℕ => f x) h
              simp only [α0, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hne.1), if_neg (Ne.symm hne.2),
                add_zero] at hval
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> (split_ifs at hval <;> omega)
            have hi1 := hmem i1 (by simp); have hi2 := hmem i2 (by simp); have hi3 := hmem i3 (by simp)
            have hj_cnt := congrArg (fun f : Fin m →₀ ℕ => f j) h
            simp only [α0, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hj), if_pos rfl, zero_add] at hj_cnt
            rcases hi1 with rfl | rfl <;> rcases hi2 with rfl | rfl <;> rcases hi3 with rfl | rfl <;>
              simp [hj, Ne.symm hj] at hj_cnt ⊢
          · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
              (ext x; simp only [α0, Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> omega)
        -- Evaluate the triple sum explicitly over the 3 distinct matching triples!
        have hsum3 : ∀ f : Fin m → Fin m → Fin m → ℂ,
            (∑ i1 : Fin m, ∑ i2 : Fin m, ∑ i3 : Fin m,
              if Finsupp.single i1 1 + Finsupp.single i2 1 + Finsupp.single i3 1 = α0 then f i1 i2 i3 else 0) =
            f i0 i0 j + f i0 j i0 + f j i0 i0 := fun f => by
          rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
          let p1 : (Fin m × Fin m) × Fin m := ((i0, i0), j)
          let p2 : (Fin m × Fin m) × Fin m := ((i0, j), i0)
          let p3 : (Fin m × Fin m) × Fin m := ((j, i0), i0)
          have h12 : p1 ≠ p2 := fun h => hj (by simpa [p1, p2] using congrArg Prod.snd h)
          have h13 : p1 ≠ p3 := fun h => hj (by simpa [p1, p3] using congrArg Prod.snd h)
          have h23 : p2 ≠ p3 := fun h => hj (by simpa [p2, p3] using (congrArg (fun x => x.1.1) h).symm)
          have hsupp_f : ∀ p : (Fin m × Fin m) × Fin m, p ∉ ({p1, p2, p3} : Finset _) →
              (if Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1 + Finsupp.single p.2 1 = α0 then f p.1.1 p.1.2 p.2 else 0) = 0 := fun p hp => by
            rw [if_neg]; intro h
            rcases (hcond p.1.1 p.1.2 p.2).mp h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · exact hp (by simp [p1, Prod.ext_iff, h1, h2, h3])
            · exact hp (by simp [p2, Prod.ext_iff, h1, h2, h3])
            · exact hp (by simp [p3, Prod.ext_iff, h1, h2, h3])
          rw [← Finset.sum_subset (Finset.subset_univ {p1, p2, p3}) (fun p _ hp => hsupp_f p hp)]
          rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
          simp only [p1, p2, p3, (hcond i0 i0 j).mpr (Or.inl ⟨rfl, rfl, rfl⟩),
            (hcond i0 j i0).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
            (hcond j i0 i0).mpr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), ↓reduceIte]
          ring
        exact hsum3 fun i1 i2 i3 => B' i1 r1 c1 * B' i2 r2 c2 * B' i3 r3 c3
      rw [hdet_eq, Matrix.det_fin_three] at hα0_zero
      simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, hcoeff_prod, hB'_i0, Matrix.diagonal_apply] at hα0_zero
      norm_num at hα0_zero
      rcases hα0_zero with (ha0 | hb0) | h22
      · exact absurd ha0 ha.ne'
      · exact absurd hb0 hb.ne'
      · exact h22
  -- Step 3: Factor `[X i0] detPencilPoly B'` via `L' : m × 2`, `X' : 2 × m`, `C := L' * X'`!
  let L' : Matrix (Fin m) (Fin 2) ℂ := Matrix.of fun j r =>
    if j = i0 then 0 else match r with | 0 => B' j 0 2 | 1 => B' j 1 2
  let X' : Matrix (Fin 2) (Fin m) ℂ := Matrix.of fun r k =>
    if k = i0 then 0 else match r with | 0 => (b : ℂ) * B' k 2 0 | 1 => (a : ℂ) * B' k 2 1
  let C : Matrix (Fin m) (Fin m) ℂ := L' * X'
  -- Exact evaluation of `(detPencilPoly B').coeff α` for every `α` with `α i0 = 1` and total degree `3`:
  have hS_det_coeff : ∀ j k : Fin m, j ≠ i0 → k ≠ i0 →
      (detPencilPoly B').coeff (Finsupp.single i0 1 + Finsupp.single j 1 + Finsupp.single k 1) =
        if j = k then -C j j else -(C j k + C k j) := fun j k hj hk => by
    let α1 : Fin m →₀ ℕ := Finsupp.single i0 1 + Finsupp.single j 1 + Finsupp.single k 1
    have hcoeff_prod : ∀ r1 c1 r2 c2 r3 c3 : Fin 3,
        (S r1 c1 * S r2 c2 * S r3 c3).coeff α1 =
          if j = k then
            B' i0 r1 c1 * B' j r2 c2 * B' j r3 c3 +
            B' j r1 c1 * B' i0 r2 c2 * B' j r3 c3 +
            B' j r1 c1 * B' j r2 c2 * B' i0 r3 c3
          else
            B' i0 r1 c1 * B' j r2 c2 * B' k r3 c3 +
            B' i0 r1 c1 * B' k r2 c2 * B' j r3 c3 +
            B' j r1 c1 * B' i0 r2 c2 * B' k r3 c3 +
            B' j r1 c1 * B' k r2 c2 * B' i0 r3 c3 +
            B' k r1 c1 * B' i0 r2 c2 * B' j r3 c3 +
            B' k r1 c1 * B' j r2 c2 * B' i0 r3 c3 := fun r1 c1 r2 c2 r3 c3 => by
      rw [hS_apply, hS_apply, hS_apply]
      have htri_expand : ((∑ i1 : Fin m, MvPolynomial.C (B' i1 r1 c1) * MvPolynomial.X i1) *
            (∑ i2 : Fin m, MvPolynomial.C (B' i2 r2 c2) * MvPolynomial.X i2) *
            (∑ i3 : Fin m, MvPolynomial.C (B' i3 r3 c3) * MvPolynomial.X i3)).coeff α1 =
          ∑ i1 : Fin m, ∑ i2 : Fin m, ∑ i3 : Fin m,
            (MvPolynomial.C (B' i1 r1 c1) * MvPolynomial.X i1 *
              (MvPolynomial.C (B' i2 r2 c2) * MvPolynomial.X i2) *
              (MvPolynomial.C (B' i3 r3 c3) * MvPolynomial.X i3)).coeff α1 := by
        rw [Finset.sum_mul, Finset.sum_mul, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun i1 _ => ?_
        rw [Finset.mul_sum (a := MvPolynomial.C (B' i1 r1 c1) * MvPolynomial.X i1), Finset.sum_mul, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun i2 _ => ?_
        rw [Finset.mul_sum, MvPolynomial.coeff_sum]
      rw [htri_expand]
      have hterm : ∀ i1 i2 i3 : Fin m,
          (MvPolynomial.C (B' i1 r1 c1) * MvPolynomial.X i1 *
            (MvPolynomial.C (B' i2 r2 c2) * MvPolynomial.X i2) *
            (MvPolynomial.C (B' i3 r3 c3) * MvPolynomial.X i3)).coeff α1 =
          if Finsupp.single i1 1 + Finsupp.single i2 1 + Finsupp.single i3 1 = α1
          then B' i1 r1 c1 * B' i2 r2 c2 * B' i3 r3 c3 else 0 := fun i1 i2 i3 => by
        have hmon : MvPolynomial.C (B' i1 r1 c1) * MvPolynomial.X i1 *
              (MvPolynomial.C (B' i2 r2 c2) * MvPolynomial.X i2) *
              (MvPolynomial.C (B' i3 r3 c3) * MvPolynomial.X i3) =
            MvPolynomial.monomial (Finsupp.single i1 1 + Finsupp.single i2 1 + Finsupp.single i3 1)
              (B' i1 r1 c1 * B' i2 r2 c2 * B' i3 r3 c3) := by
          have hX : ∀ l : Fin m, (MvPolynomial.X l : MvPolynomial (Fin m) ℂ) = MvPolynomial.monomial (Finsupp.single l 1) 1 :=
            fun _ => rfl
          calc MvPolynomial.C (B' i1 r1 c1) * MvPolynomial.X i1 *
                (MvPolynomial.C (B' i2 r2 c2) * MvPolynomial.X i2) *
                (MvPolynomial.C (B' i3 r3 c3) * MvPolynomial.X i3)
              = MvPolynomial.C (B' i1 r1 c1 * B' i2 r2 c2 * B' i3 r3 c3) *
                (MvPolynomial.X i1 * MvPolynomial.X i2 * MvPolynomial.X i3) := by
                  simp only [map_mul]; ring
            _ = MvPolynomial.C (B' i1 r1 c1 * B' i2 r2 c2 * B' i3 r3 c3) *
                MvPolynomial.monomial (Finsupp.single i1 1 + Finsupp.single i2 1 + Finsupp.single i3 1) 1 := by
                  rw [hX i1, hX i2, hX i3, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
            _ = _ := by rw [MvPolynomial.C_mul_monomial, mul_one]
        rw [hmon, MvPolynomial.coeff_monomial]
      simp_rw [hterm]
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      by_cases hjk : j = k
      · subst hjk; rw [if_pos rfl]
        let p1 : (Fin m × Fin m) × Fin m := ((i0, j), j)
        let p2 : (Fin m × Fin m) × Fin m := ((j, i0), j)
        let p3 : (Fin m × Fin m) × Fin m := ((j, j), i0)
        have h12 : p1 ≠ p2 := fun h => hj (congrArg (fun x => x.1.1) h).symm
        have h13 : p1 ≠ p3 := fun h => hj (congrArg (fun x => x.1.1) h).symm
        have h23 : p2 ≠ p3 := fun h => hj (congrArg (fun x => x.1.2) h).symm
        have hcond : ∀ p : (Fin m × Fin m) × Fin m,
            Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1 + Finsupp.single p.2 1 = α1 ↔ p ∈ ({p1, p2, p3} : Finset _) := fun p => by
          constructor
          · intro h
            have hmem : ∀ x, x ∈ ({p.1.1, p.1.2, p.2} : Finset (Fin m)) → x = i0 ∨ x = j := fun x hx => by
              by_contra hne; push Not at hne
              have hval := congrArg (fun f : Fin m →₀ ℕ => f x) h
              simp only [α1, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hne.1), if_neg (Ne.symm hne.2),
                add_zero] at hval
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> (split_ifs at hval <;> omega)
            have hi0_cnt := congrArg (fun f : Fin m →₀ ℕ => f i0) h
            simp only [α1, Finsupp.add_apply, Finsupp.single_apply, if_pos rfl, if_neg hj, add_zero] at hi0_cnt
            rcases hmem p.1.1 (by simp) with h1 | h1 <;> rcases hmem p.1.2 (by simp) with h2 | h2 <;>
              rcases hmem p.2 (by simp) with h3 | h3
            all_goals simp [p1, p2, p3, Prod.ext_iff, h1, h2, h3, hj, Ne.symm hj] at hi0_cnt ⊢
          · intro hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl <;> dsimp only [α1, p1, p2, p3] <;> abel
        rw [← Finset.sum_subset (Finset.subset_univ {p1, p2, p3}) (fun p _ hp => if_neg (mt (hcond p).mp hp))]
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
        simp only [(hcond p1).mpr (by simp), (hcond p2).mpr (by simp), (hcond p3).mpr (by simp), ↓reduceIte, p1, p2, p3]
        ring
      · rw [if_neg hjk]
        let S6 : Finset ((Fin m × Fin m) × Fin m) :=
          {((i0, j), k), ((i0, k), j), ((j, i0), k), ((j, k), i0), ((k, i0), j), ((k, j), i0)}
        have hcond : ∀ p : (Fin m × Fin m) × Fin m,
            Finsupp.single p.1.1 1 + Finsupp.single p.1.2 1 + Finsupp.single p.2 1 = α1 ↔ p ∈ S6 := fun p => by
          constructor
          · intro h
            have hmem : ∀ x, x ∈ ({p.1.1, p.1.2, p.2} : Finset (Fin m)) → x = i0 ∨ x = j ∨ x = k := fun x hx => by
              by_contra hne; push Not at hne
              have hval := congrArg (fun f : Fin m →₀ ℕ => f x) h
              simp only [α1, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hne.1), if_neg (Ne.symm hne.2.1),
                if_neg (Ne.symm hne.2.2), add_zero] at hval
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> (split_ifs at hval <;> omega)
            have hi0_cnt := congrArg (fun f : Fin m →₀ ℕ => f i0) h
            have hj_cnt := congrArg (fun f : Fin m →₀ ℕ => f j) h
            simp only [α1, Finsupp.add_apply, Finsupp.single_apply, if_pos rfl, if_neg hj, if_neg hk,
              if_neg (Ne.symm hj), if_neg (Ne.symm hjk), add_zero, zero_add] at hi0_cnt hj_cnt
            rcases hmem p.1.1 (by simp) with h1 | h1 | h1 <;>
              rcases hmem p.1.2 (by simp) with h2 | h2 | h2 <;>
              rcases hmem p.2 (by simp) with h3 | h3 | h3
            all_goals simp [S6, Prod.ext_iff, h1, h2, h3, hj, hk, hjk, Ne.symm hj, Ne.symm hk, Ne.symm hjk] at hi0_cnt hj_cnt ⊢
          · intro hp; simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [α1] <;> abel
        rw [← Finset.sum_subset (Finset.subset_univ S6) (fun p _ hp => if_neg (mt (hcond p).mp hp))]
        have hnot1 : ((i0, j), k) ∉ ({((i0, k), j), ((j, i0), k), ((j, k), i0), ((k, i0), j), ((k, j), i0)} : Finset _) := by
          simp [Prod.ext_iff, hj, hk, hjk, Ne.symm hj, Ne.symm hk, Ne.symm hjk]
        have hnot2 : ((i0, k), j) ∉ ({((j, i0), k), ((j, k), i0), ((k, i0), j), ((k, j), i0)} : Finset _) := by
          simp [Prod.ext_iff, hj, hk, hjk, Ne.symm hj, Ne.symm hk, Ne.symm hjk]
        have hnot3 : ((j, i0), k) ∉ ({((j, k), i0), ((k, i0), j), ((k, j), i0)} : Finset _) := by
          simp [Prod.ext_iff, hj, hk, hjk, Ne.symm hj, Ne.symm hk, Ne.symm hjk]
        have hnot4 : ((j, k), i0) ∉ ({((k, i0), j), ((k, j), i0)} : Finset _) := by
          simp [Prod.ext_iff, hj, hk, hjk, Ne.symm hj, Ne.symm hk, Ne.symm hjk]
        have hnot5 : ((k, i0), j) ∉ ({((k, j), i0)} : Finset _) := by
          simp [Prod.ext_iff, hj, hk, hjk, Ne.symm hj, Ne.symm hk, Ne.symm hjk]
        have hc1 : Finsupp.single i0 1 + Finsupp.single j 1 + Finsupp.single k 1 = α1 := (hcond ((i0, j), k)).mpr (by simp [S6])
        have hc2 : Finsupp.single i0 1 + Finsupp.single k 1 + Finsupp.single j 1 = α1 := (hcond ((i0, k), j)).mpr (by simp [S6])
        have hc3 : Finsupp.single j 1 + Finsupp.single i0 1 + Finsupp.single k 1 = α1 := (hcond ((j, i0), k)).mpr (by simp [S6])
        have hc4 : Finsupp.single j 1 + Finsupp.single k 1 + Finsupp.single i0 1 = α1 := (hcond ((j, k), i0)).mpr (by simp [S6])
        have hc5 : Finsupp.single k 1 + Finsupp.single i0 1 + Finsupp.single j 1 = α1 := (hcond ((k, i0), j)).mpr (by simp [S6])
        have hc6 : Finsupp.single k 1 + Finsupp.single j 1 + Finsupp.single i0 1 = α1 := (hcond ((k, j), i0)).mpr (by simp [S6])
        dsimp only [S6]
        rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_insert hnot3,
          Finset.sum_insert hnot4, Finset.sum_insert hnot5, Finset.sum_singleton]
        rw [if_pos hc1, if_pos hc2, if_pos hc3, if_pos hc4, if_pos hc5, if_pos hc6]
        ring
    change (detPencilPoly B').coeff α1 = if j = k then -C j j else -(C j k + C k j)
    rw [hdet_eq, Matrix.det_fin_three]
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, hcoeff_prod, hB'_i0, Matrix.diagonal_apply,
      hB'_22, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.vecHead, zero_mul, mul_zero, add_zero, zero_add]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, C, Matrix.mul_apply, Fin.sum_univ_two, L', X',
        Matrix.of_apply, hj]
      ring
    · simp only [hjk, ↓reduceIte, C, Matrix.mul_apply, Fin.sum_univ_two, L', X',
        Matrix.of_apply, hj, hk]
      ring
  -- Step 4: Bound `∑_{α ∈ V1} ‖c_α‖^2 ≤ ∑_{j,k} ‖C j k‖^2 + 2 ∑_{j<k} ‖C j j * C k k - C j k * C k j‖`!
  let V1 : Finset (Fin m →₀ ℕ) := (exposedVertices (detPencilPoly B')).filter fun α => α i0 = 1
  -- Map each `α ∈ V1` to a diagonal `j` (`j ≠ i0`) or a strict pair `j < k` (`j ≠ i0, k ≠ i0`)!
  let αDiag : Fin m → (Fin m →₀ ℕ) := fun j => Finsupp.single i0 1 + Finsupp.single j 1 + Finsupp.single j 1
  let αPair : Fin m × Fin m → (Fin m →₀ ℕ) := fun p => Finsupp.single i0 1 + Finsupp.single p.1 1 + Finsupp.single p.2 1
  have hV1_sub : V1 ⊆ (Finset.univ.filter (fun j : Fin m => j ≠ i0)).image αDiag ∪
      (Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2 ∧ p.1 ≠ i0 ∧ p.2 ≠ i0)).image αPair := by
    intro α hα
    have hα_v := (Finset.mem_filter.mp hα).1
    have hα_i0 : α i0 = 1 := (Finset.mem_filter.mp hα).2
    have hdeg := detPencilPoly_degree_eq B' (MvPolynomial.mem_support_iff.mpr (mem_exposedVertices_iff.mp hα_v).1)
    have hrest : ∑ i ∈ Finset.univ.erase i0, α i = 2 := by
      have := Finset.add_sum_erase Finset.univ (fun i => α i) (Finset.mem_univ i0)
      omega
    -- Since `∑_{i ≠ i0} α i = 2`, either some `j ≠ i0` has `α j = 2`, or two distinct `j < k` have `α j = α k = 1`!
    by_cases h2 : ∃ j ∈ Finset.univ.erase i0, α j = 2
    · obtain ⟨j, hj_mem, hj2⟩ := h2
      have hj : j ≠ i0 := Finset.ne_of_mem_erase hj_mem
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, ?_⟩)
      ext x
      by_cases hx0 : x = i0
      · subst hx0; simp [αDiag, hα_i0, hj]
      · by_cases hxj : x = j
        · subst hxj; simp [αDiag, hj2, Ne.symm hj]
        · have hx_in : x ∈ (Finset.univ.erase i0).erase j := Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩⟩
          have hsum0 : ∑ i ∈ (Finset.univ.erase i0).erase j, α i = 0 := by
            have := Finset.add_sum_erase (Finset.univ.erase i0) (fun i => α i) hj_mem; omega
          have hx_zero : α x = 0 := (Finset.sum_eq_zero_iff.mp hsum0) x hx_in
          simp [αDiag, hx_zero, hx0, hxj, Ne.symm hx0, Ne.symm hxj]
    · push Not at h2
      have hle1 : ∀ i ∈ Finset.univ.erase i0, α i ≤ 1 := fun i hi => by
        have hle2 : α i ≤ 2 := hrest ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        have hne2 := h2 i hi; omega
      let S1 := (Finset.univ.erase i0).filter fun i => α i = 1
      have hS1_card : S1.card = 2 := by
        have hsum : ∑ i ∈ Finset.univ.erase i0, α i = S1.card := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i0) (fun i => α i = 1)]
          have h0 : ∑ i ∈ (Finset.univ.erase i0).filter (fun i => α i ≠ 1), α i = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have h1 := hle1 i (Finset.mem_filter.mp hi).1
              have h2' := (Finset.mem_filter.mp hi).2; omega
          rw [h0, add_zero]
          calc ∑ i ∈ S1, α i = ∑ _i ∈ S1, 1 := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
            _ = S1.card := by simp
        omega
      obtain ⟨j, k, hj_ne_k, hS1_eq⟩ := Finset.card_eq_two.mp hS1_card
      have hj_in : j ∈ S1 := by rw [hS1_eq]; simp
      have hk_in : k ∈ S1 := by rw [hS1_eq]; simp
      have hj_ne : j ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj_in).1
      have hk_ne : k ≠ i0 := Finset.ne_of_mem_erase (Finset.mem_filter.mp hk_in).1
      have hj1 : α j = 1 := (Finset.mem_filter.mp hj_in).2
      have hk1 : α k = 1 := (Finset.mem_filter.mp hk_in).2
      have hmk : ∀ a b : Fin m, a < b → a ≠ i0 → b ≠ i0 → α a = 1 → α b = 1 →
          αPair (a, b) = α := fun a b hab ha_ne hb_ne ha1 hb1 => by
        ext x
        by_cases hx0 : x = i0
        · subst hx0; simp [αPair, hα_i0, ha_ne, hb_ne]
        · by_cases hxa : x = a
          · subst hxa; simp [αPair, ha1, Ne.symm ha_ne, hab.ne']
          · by_cases hxb : x = b
            · subst hxb; simp [αPair, hb1, Ne.symm hb_ne, hab.ne]
            · have hx_zero : α x = 0 := by
                have hx_in : x ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩
                have hx_notS1 : x ∉ S1 := by
                  intro hm
                  have h1 : x = j ∨ x = k := by rw [hS1_eq] at hm; simpa using hm
                  have hab_set : ({a, b} : Finset (Fin m)) ⊆ S1 := by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ _⟩, ha1⟩
                    · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ _⟩, hb1⟩
                  have heq_set : ({a, b} : Finset (Fin m)) = S1 :=
                    Finset.eq_of_subset_of_card_le hab_set (by rw [hS1_card, Finset.card_pair hab.ne])
                  rw [← heq_set] at hm; simp [hxa, hxb] at hm
                have hne1 : α x ≠ 1 := fun h1 => hx_notS1 (Finset.mem_filter.mpr ⟨hx_in, h1⟩)
                have := hle1 x hx_in; omega
              simp [αPair, hx_zero, hx0, hxa, hxb, Ne.symm hx0, Ne.symm hxa, Ne.symm hxb]
      rcases lt_or_gt_of_ne hj_ne_k with hlt | hgt
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, k),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hj_ne, hk_ne⟩, hmk j k hlt hj_ne hk_ne hj1 hk1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k, j),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hk_ne, hj_ne⟩, hmk k j hgt hk_ne hj_ne hk1 hj1⟩)
  -- Vertex midpoint rule: if `αPair (j, k) ∈ V1`, then `C j j = 0 ∨ C k k = 0`!
  have hvertex_mid : ∀ j k : Fin m, j < k → j ≠ i0 → k ≠ i0 → αPair (j, k) ∈ V1 →
      C j j = 0 ∨ C k k = 0 := fun j k hjk hj hk hmem => by
    by_contra hboth; push Not at hboth
    have hv := mem_exposedVertices_iff.mp (Finset.mem_filter.mp hmem).1
    obtain ⟨_, w, hw⟩ := hv
    have hdj_ne : (detPencilPoly B').coeff (αDiag j) ≠ 0 := by
      rw [hS_det_coeff j j hj hj, if_pos rfl]; exact neg_ne_zero.mpr hboth.1
    have hdk_ne : (detPencilPoly B').coeff (αDiag k) ≠ 0 := by
      rw [hS_det_coeff k k hk hk, if_pos rfl]; exact neg_ne_zero.mpr hboth.2
    have hne_j : αDiag j ≠ αPair (j, k) := fun h => by
      have := congrArg (fun f : Fin m →₀ ℕ => f k) h
      simp [αDiag, αPair, hk, hjk.ne, hjk.ne', Ne.symm hk] at this
    have hne_k : αDiag k ≠ αPair (j, k) := fun h => by
      have := congrArg (fun f : Fin m →₀ ℕ => f j) h
      simp [αDiag, αPair, hj, hjk.ne, hjk.ne', Ne.symm hj] at this
    have h1 := hw (αDiag j) (MvPolynomial.mem_support_iff.mpr hdj_ne) hne_j
    have h2 := hw (αDiag k) (MvPolynomial.mem_support_iff.mpr hdk_ne) hne_k
    have hsum_w : (∑ i : Fin m, w i * (αDiag j i : ℤ)) + (∑ i : Fin m, w i * (αDiag k i : ℤ)) =
        2 * ∑ i : Fin m, w i * (αPair (j, k) i : ℤ) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcoord : (αDiag j i : ℤ) + (αDiag k i : ℤ) = 2 * (αPair (j, k) i : ℤ) := by
        simp only [αDiag, αPair, Finsupp.add_apply, Finsupp.single_apply]; push_cast; split_ifs <;> ring
      linear_combination w i * hcoord
    linarith
  have hV1_le_C : ∑ α ∈ V1, ‖(detPencilPoly B').coeff α‖ ^ 2 ≤
      (∑ j : Fin m, ∑ k : Fin m, ‖C j k‖ ^ 2) +
        2 * ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖C j j * C k k - C j k * C k j‖ := by
    let SD := (Finset.univ.filter fun j : Fin m => j ≠ i0).image αDiag
    let SP := (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ p.1 ≠ i0 ∧ p.2 ≠ i0).image αPair
    have hdisj_DP : Disjoint SD SP := by
      rw [Finset.disjoint_left]; intro α h1 h2
      rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hab, heq⟩
      have hfj := (Finset.mem_filter.mp hj).2
      have hfab := (Finset.mem_filter.mp hab).2
      have hval := congrArg (fun f : Fin m →₀ ℕ => f j) heq
      simp only [αDiag, αPair, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hfj), if_pos rfl] at hval
      by_cases hja : a = j <;> by_cases hjb : b = j
      · exact hfab.1.ne (hja.trans hjb.symm)
      · simp [hja, hjb] at hval
      · simp [hja, hjb] at hval
      · simp [hja, hjb] at hval
    have hsplit_V1 : ∑ α ∈ V1, ‖(detPencilPoly B').coeff α‖ ^ 2 =
        (∑ α ∈ V1 ∩ SD, ‖(detPencilPoly B').coeff α‖ ^ 2) + ∑ α ∈ V1 ∩ SP, ‖(detPencilPoly B').coeff α‖ ^ 2 := by
      rw [← Finset.sum_union (Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj_DP))]
      congr 1; rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hV1_sub]
    have hdiag_le : ∑ α ∈ V1 ∩ SD, ‖(detPencilPoly B').coeff α‖ ^ 2 ≤ ∑ j : Fin m, ‖C j j‖ ^ 2 := by
      calc ∑ α ∈ V1 ∩ SD, ‖(detPencilPoly B').coeff α‖ ^ 2
          ≤ ∑ α ∈ SD, ‖(detPencilPoly B').coeff α‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => sq_nonneg _
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i0), ‖(detPencilPoly B').coeff (αDiag j)‖ ^ 2 := by
              refine Finset.sum_image fun j1 hj1 j2 hj2 heq => ?_
              have hj1' := (Finset.mem_filter.mp hj1).2
              have hval := congrArg (fun f : Fin m →₀ ℕ => f j1) heq
              simp only [αDiag, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hj1'), if_pos rfl] at hval
              by_contra hne; simp [Ne.symm hne] at hval
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≠ i0), ‖C j j‖ ^ 2 :=
              Finset.sum_congr rfl fun j hj => by
                have hj' := (Finset.mem_filter.mp hj).2
                rw [hS_det_coeff j j hj' hj', if_pos rfl, norm_neg]
        _ ≤ ∑ j : Fin m, ‖C j j‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hpair_le : ∑ α ∈ V1 ∩ SP, ‖(detPencilPoly B').coeff α‖ ^ 2 ≤
        (∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), (‖C j k‖ ^ 2 + ‖C k j‖ ^ 2)) +
          2 * ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖C j j * C k k - C j k * C k j‖ := by
      let Pset := Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2 ∧ p.1 ≠ i0 ∧ p.2 ≠ i0
      have hinjP : Set.InjOn αPair (Pset : Set (Fin m × Fin m)) := by
        intro p1 hp1 p2 hp2 heq
        have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
        have hval1 := congrArg (fun f : Fin m →₀ ℕ => f p1.1) heq
        have hval2 := congrArg (fun f : Fin m →₀ ℕ => f p1.2) heq
        simp only [αPair, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm h1.2.1), if_neg (Ne.symm h1.2.2),
          if_pos rfl, if_neg h1.1.ne, if_neg h1.1.ne'] at hval1 hval2
        have hp1_in : p1.1 = p2.1 ∨ p1.1 = p2.2 := by
          by_contra h; push Not at h; simp [Ne.symm h.1, Ne.symm h.2] at hval1
        have hp2_in : p1.2 = p2.1 ∨ p1.2 = p2.2 := by
          by_contra h; push Not at h; simp [Ne.symm h.1, Ne.symm h.2] at hval2
        refine Prod.ext ?_ ?_
        · rcases hp1_in with h | h
          · exact h
          · rcases hp2_in with h' | h'
            · have hlt : p2.2 < p2.1 := by rw [← h, ← h']; exact h1.1
              exact absurd hlt (lt_asymm h2.1)
            · exact absurd (h.trans h'.symm) h1.1.ne
        · rcases hp2_in with h' | h'
          · rcases hp1_in with h | h
            · exact absurd (h.trans h'.symm) h1.1.ne
            · have hlt : p2.2 < p2.1 := by rw [← h, ← h']; exact h1.1
              exact absurd hlt (lt_asymm h2.1)
          · exact h'
      have hV1P_eq : ∑ α ∈ V1 ∩ SP, ‖(detPencilPoly B').coeff α‖ ^ 2 =
          ∑ p ∈ Pset, if αPair p ∈ V1 then ‖(detPencilPoly B').coeff (αPair p)‖ ^ 2 else 0 := by
        have hinter : V1 ∩ SP = SP.filter (· ∈ V1) := by ext x; simp [and_comm]
        rw [hinter, Finset.sum_filter]
        exact Finset.sum_image hinjP
      have hterm_le : ∀ p ∈ Pset,
          (if αPair p ∈ V1 then ‖(detPencilPoly B').coeff (αPair p)‖ ^ 2 else 0) ≤
            (‖C p.1 p.2‖ ^ 2 + ‖C p.2 p.1‖ ^ 2) + 2 * ‖C p.1 p.1 * C p.2 p.2 - C p.1 p.2 * C p.2 p.1‖ := fun p hp => by
        have hpf := (Finset.mem_filter.mp hp).2
        split_ifs with hmem
        · rw [hS_det_coeff p.1 p.2 hpf.2.1 hpf.2.2, if_neg hpf.1.ne, norm_neg]
          have hmid := hvertex_mid p.1 p.2 hpf.1 hpf.2.1 hpf.2.2 hmem
          have hprod0 : C p.1 p.1 * C p.2 p.2 = 0 := by rcases hmid with h | h <;> simp [h]
          rw [hprod0, zero_sub, norm_neg, norm_mul]
          have htri := norm_add_le (C p.1 p.2) (C p.2 p.1)
          have hsq : ‖C p.1 p.2 + C p.2 p.1‖ ^ 2 ≤ (‖C p.1 p.2‖ + ‖C p.2 p.1‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith
        · positivity
      calc ∑ α ∈ V1 ∩ SP, ‖(detPencilPoly B').coeff α‖ ^ 2
          = ∑ p ∈ Pset, if αPair p ∈ V1 then ‖(detPencilPoly B').coeff (αPair p)‖ ^ 2 else 0 := hV1P_eq
        _ ≤ ∑ p ∈ Pset, ((‖C p.1 p.2‖ ^ 2 + ‖C p.2 p.1‖ ^ 2) + 2 * ‖C p.1 p.1 * C p.2 p.2 - C p.1 p.2 * C p.2 p.1‖) :=
              Finset.sum_le_sum hterm_le
        _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
              ((‖C p.1 p.2‖ ^ 2 + ‖C p.2 p.1‖ ^ 2) + 2 * ‖C p.1 p.1 * C p.2 p.2 - C p.1 p.2 * C p.2 p.1‖) :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.1⟩)
                (fun _ _ _ => by positivity)
        _ = (∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), (‖C j k‖ ^ 2 + ‖C k j‖ ^ 2)) +
              2 * ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖C j j * C k k - C j k * C k j‖ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              congr 1
              · rw [Finset.sum_filter]; simp_rw [Finset.sum_filter]; exact Fintype.sum_prod_type _
              · congr 1; rw [Finset.sum_filter]; simp_rw [Finset.sum_filter]; exact Fintype.sum_prod_type _
    have hfrob_split : ∑ j : Fin m, ∑ k : Fin m, ‖C j k‖ ^ 2 =
        (∑ j : Fin m, ‖C j j‖ ^ 2) +
          ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), (‖C j k‖ ^ 2 + ‖C k j‖ ^ 2) := by
      have h1 : ∀ j : Fin m, ∑ k : Fin m, ‖C j k‖ ^ 2 =
          ‖C j j‖ ^ 2 + (∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖C j k‖ ^ 2) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin m => k < j), ‖C j k‖ ^ 2 := fun j => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j) (fun k : Fin m => j < k)]
        have hlt1 : (Finset.univ.erase j).filter (fun k : Fin m => j < k) = Finset.univ.filter (fun k : Fin m => j < k) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
          exact ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
        have hlt2 : (Finset.univ.erase j).filter (fun k : Fin m => ¬j < k) = Finset.univ.filter (fun k : Fin m => k < j) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
          exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h.2) h.1, fun h => ⟨h.ne, not_lt.mpr h.le⟩⟩
        rw [hlt1, hlt2, add_assoc]
      simp_rw [h1, Finset.sum_add_distrib]
      have hswap : ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => k < j), ‖C j k‖ ^ 2 =
          ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), ‖C k j‖ ^ 2 := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      rw [hswap]; linarith
    linarith
  -- Step 5: Match `(∑ ‖L'‖^2) * (∑ ‖X'‖^2)` to `4 * (m - 1)^2` disjoint Cauchy–Binet triples in the `α i0 = 1` layer!
  have hLX_le_gram : (∑ j : Fin m, ∑ r : Fin 2, ‖L' j r‖ ^ 2) * (∑ r : Fin 2, ∑ k : Fin m, ‖X' r k‖ ^ 2) ≤
      ∑ α ∈ (gramPencilPoly B').support.filter (fun α => α i0 = 1), gramCoeff B' α := by
    let TIdx := {j : Fin m // j ≠ i0} × {k : Fin m // k ≠ i0} × Fin 2 × Fin 2
    let mkTriple : TIdx → Finset (Fin (m * 3)) := fun ⟨j, k, r0, r1⟩ =>
      {finProdFinEquiv (i0, Fin.castSucc r0), finProdFinEquiv (j.1, Fin.castSucc r1), finProdFinEquiv (k.1, 2)}
    have htriple_card : ∀ t : TIdx, (mkTriple t).card = 3 := fun ⟨j, k, r0, r1⟩ => by
      dsimp only [mkTriple]
      have h12 : finProdFinEquiv (i0, Fin.castSucc r0) ≠ finProdFinEquiv (j.1, Fin.castSucc r1) :=
        fun h => j.2 (congrArg Prod.fst (finProdFinEquiv.injective h)).symm
      have h13 : finProdFinEquiv (i0, Fin.castSucc r0) ≠ finProdFinEquiv (k.1, (2 : Fin 3)) :=
        fun h => k.2 (congrArg Prod.fst (finProdFinEquiv.injective h)).symm
      have h23 : finProdFinEquiv (j.1, Fin.castSucc r1) ≠ finProdFinEquiv (k.1, (2 : Fin 3)) := fun h => by
        have h2 := congrArg Prod.snd (finProdFinEquiv.injective h)
        have hlt : (Fin.castSucc r1).1 < 2 := r1.2
        have hval := congrArg Fin.val h2; dsimp at hval; omega
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    have htriple_inj : Function.Injective mkTriple := fun ⟨j1, k1, r01, r11⟩ ⟨j2, k2, r02, r12⟩ heq => by
      have hmem1 : finProdFinEquiv (i0, Fin.castSucc r01) ∈ mkTriple ⟨j2, k2, r02, r12⟩ := by rw [← heq]; simp [mkTriple]
      have hr0 : r01 = r02 := by
        simp only [mkTriple, Finset.mem_insert, Finset.mem_singleton, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq] at hmem1
        rcases hmem1 with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact Fin.castSucc_injective 2 h
        · exact absurd h.symm j2.2
        · exact absurd h.symm k2.2
      have hmem3 : finProdFinEquiv (k1.1, (2 : Fin 3)) ∈ mkTriple ⟨j2, k2, r02, r12⟩ := by rw [← heq]; simp [mkTriple]
      have hk : k1 = k2 := by
        simp only [mkTriple, Finset.mem_insert, Finset.mem_singleton, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq] at hmem3
        rcases hmem3 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h k1.2
        · have hval := congrArg Fin.val h; have := r12.2; dsimp at hval; omega
        · exact Subtype.ext h
      have hmem2 : finProdFinEquiv (j1.1, Fin.castSucc r11) ∈ mkTriple ⟨j2, k2, r02, r12⟩ := by rw [← heq]; simp [mkTriple]
      have hjr : j1 = j2 ∧ r11 = r12 := by
        simp only [mkTriple, Finset.mem_insert, Finset.mem_singleton, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq] at hmem2
        rcases hmem2 with ⟨h, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩
        · exact absurd h j1.2
        · exact ⟨Subtype.ext h1, Fin.castSucc_injective 2 h2⟩
        · have hval := congrArg Fin.val h2; have := r11.2; dsimp at hval; omega
      cases hr0; cases hk; cases hjr.1; cases hjr.2; rfl
    have htriple_hist_i0 : ∀ t : TIdx, idxHist (mkTriple t) i0 = 1 := fun ⟨j, k, r0, r1⟩ => by
      unfold idxHist
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      have hfilt : (mkTriple ⟨j, k, r0, r1⟩).filter (fun x => (finProdFinEquiv.symm x).1 = i0) =
          {finProdFinEquiv (i0, Fin.castSucc r0)} := by
        ext x
        simp only [mkTriple, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hx⟩
          · rfl
          · rw [Equiv.symm_apply_apply] at hx; exact absurd hx j.2
          · rw [Equiv.symm_apply_apply] at hx; exact absurd hx k.2
        · rintro rfl; exact ⟨Or.inl rfl, by rw [Equiv.symm_apply_apply]⟩
      rw [hfilt, Finset.card_singleton]
    have htriple_det : ∀ t : TIdx,
        ‖((stackMat B').submatrix ((mkTriple t).orderEmbOfFin (htriple_card t)) id).det‖ ^ 2 =
          ‖L' t.1.1 t.2.2.2‖ ^ 2 * ‖X' (if t.2.2.1 = 0 then 1 else 0) t.2.1.1‖ ^ 2 := fun ⟨j, k, r0, r1⟩ => by
      let I := mkTriple ⟨j, k, r0, r1⟩
      let x0 := finProdFinEquiv (i0, Fin.castSucc r0)
      let x1 := finProdFinEquiv (j.1, Fin.castSucc r1)
      let x2 := finProdFinEquiv (k.1, (2 : Fin 3))
      let rowArr : Fin 3 → Fin (m * 3) := fun p => match p with | 0 => x0 | 1 => x1 | 2 => x2
      let M_ord : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun p q => stackMat B' (rowArr p) q
      have hsurj_arr : ∀ x ∈ I, ∃ p : Fin 3, rowArr p = x := fun x hx => by
        simp only [I, mkTriple, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      have hex_σ : ∃ σ : Equiv.Perm (Fin 3), ∀ p : Fin 3, I.orderEmbOfFin (htriple_card ⟨j, k, r0, r1⟩) p = rowArr (σ p) := by
        have hf : ∀ p : Fin 3, ∃ q : Fin 3, rowArr q = I.orderEmbOfFin (htriple_card ⟨j, k, r0, r1⟩) p := fun p =>
          hsurj_arr _ (Finset.orderEmbOfFin_mem I _ p)
        choose f hf using hf
        have hfinj : Function.Injective f := fun p1 p2 h =>
          (I.orderEmbOfFin _).injective ((hf p1).symm.trans (by rw [h]; exact hf p2))
        exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hfinj), fun p => (hf p).symm⟩
      obtain ⟨σ, hσ⟩ := hex_σ
      have hsub_eq : (stackMat B').submatrix (I.orderEmbOfFin (htriple_card ⟨j, k, r0, r1⟩)) id = M_ord.submatrix σ id := by
        ext p q; simp [Matrix.submatrix_apply, M_ord, hσ p]
      have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsub_eq, Matrix.det_permute, norm_mul, hsign, one_mul]
      have hM_det : M_ord.det = (if r0 = 0 then -((a : ℂ) * B' j.1 (Fin.castSucc r1) 2 * B' k.1 2 1)
          else (b : ℂ) * B' j.1 (Fin.castSucc r1) 2 * B' k.1 2 0) := by
        rw [Matrix.det_fin_three]
        have h0 : ∀ q, M_ord 0 q = B' i0 (Fin.castSucc r0) q := fun q => by
          dsimp only [M_ord, rowArr, x0, stackMat]; rw [Matrix.of_apply, Matrix.of_apply, Equiv.symm_apply_apply]
        have h1 : ∀ q, M_ord 1 q = B' j.1 (Fin.castSucc r1) q := fun q => by
          dsimp only [M_ord, rowArr, x1, stackMat]; rw [Matrix.of_apply, Matrix.of_apply, Equiv.symm_apply_apply]
        have h2 : ∀ q, M_ord 2 q = B' k.1 2 q := fun q => by
          dsimp only [M_ord, rowArr, x2, stackMat]; rw [Matrix.of_apply, Matrix.of_apply, Equiv.symm_apply_apply]
        simp only [h0, h1, h2, hB'_i0, Matrix.diagonal_apply, hB'_22]
        fin_cases r0 <;> simp <;> ring
      rw [hM_det]
      fin_cases r0 <;> fin_cases r1 <;>
        simp [L', X', j.2, k.2, norm_neg, norm_mul, mul_pow, mul_comm, mul_left_comm, mul_assoc]
    -- Sum `htriple_det` over `TIdx` and inject into the `α i0 = 1` slice of Cauchy–Binet!
    have hlhs_eq : (∑ j : Fin m, ∑ r : Fin 2, ‖L' j r‖ ^ 2) * (∑ r : Fin 2, ∑ k : Fin m, ‖X' r k‖ ^ 2) =
        ∑ t : TIdx, ‖((stackMat B').submatrix ((mkTriple t).orderEmbOfFin (htriple_card t)) id).det‖ ^ 2 := by
      simp_rw [htriple_det]
      have hL_sum : ∑ j : Fin m, ∑ r : Fin 2, ‖L' j r‖ ^ 2 =
          ∑ j : {j : Fin m // j ≠ i0}, ∑ r1 : Fin 2, ‖L' j.1 r1‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => j ≠ i0)]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬j ≠ i0), ∑ r : Fin 2, ‖L' j r‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have heq : j = i0 := not_not.mp (Finset.mem_filter.mp hj).2
            subst heq; simp [L']
        rw [h0, add_zero]
        exact (Finset.sum_subtype (Finset.univ.filter fun j : Fin m => j ≠ i0)
          (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) (fun j => ∑ r : Fin 2, ‖L' j r‖ ^ 2))
      have hX_sum : ∑ r : Fin 2, ∑ k : Fin m, ‖X' r k‖ ^ 2 =
          ∑ k : {k : Fin m // k ≠ i0}, ∑ r0 : Fin 2, ‖X' (if r0 = 0 then 1 else 0) k.1‖ ^ 2 := by
        rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m => k ≠ i0)]
        have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin m => ¬k ≠ i0), ∑ r : Fin 2, ‖X' r k‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun k hk => by
            have heq : k = i0 := not_not.mp (Finset.mem_filter.mp hk).2
            subst heq; simp [X']
        rw [h0, add_zero]
        rw [Finset.sum_subtype (Finset.univ.filter fun k : Fin m => k ≠ i0) (p := fun k : Fin m => k ≠ i0)
          (fun x => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) (fun k => ∑ r : Fin 2, ‖X' r k‖ ^ 2)]
        refine Finset.sum_congr rfl fun k _ => by simp [Fin.sum_univ_two, add_comm]
      rw [hL_sum, hX_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hprod_sum : ∑ j : {j : Fin m // j ≠ i0}, ∑ k : {k : Fin m // k ≠ i0}, ∑ r0 : Fin 2, ∑ r1 : Fin 2,
            ‖L' j.1 r1‖ ^ 2 * ‖X' (if r0 = 0 then 1 else 0) k.1‖ ^ 2 =
          ∑ t : TIdx, ‖L' t.1.1 t.2.2.2‖ ^ 2 * ‖X' (if t.2.2.1 = 0 then 1 else 0) t.2.1.1‖ ^ 2 := by
        rw [Fintype.sum_prod_type (f := fun t : TIdx => ‖L' t.1.1 t.2.2.2‖ ^ 2 * ‖X' (if t.2.2.1 = 0 then 1 else 0) t.2.1.1‖ ^ 2)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.sum_prod_type]
      rw [← hprod_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun r0 _ => Finset.sum_mul _ _ _
    rw [hlhs_eq]
    -- Every `mkTriple t` lies in the `α i0 = 1` Cauchy–Binet fiber of `gramCoeff B'`!
    let allI := ((Finset.univ : Finset (Fin (m * 3))).powersetCard 3).filter fun I => idxHist I i0 = 1
    have hsub_all : Finset.univ.image mkTriple ⊆ allI := by
      intro I hI
      rcases Finset.mem_image.mp hI with ⟨t, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, htriple_card t⟩, htriple_hist_i0 t⟩
    have hsum_all_eq : ∑ I ∈ allI, (if hI : I.card = 3 then ‖((stackMat B').submatrix (I.orderEmbOfFin hI) id).det‖ ^ 2 else 0) =
        ∑ α ∈ (gramPencilPoly B').support.filter (fun α => α i0 = 1), gramCoeff B' α := by
      let Aset := allI.image idxHist
      have hfib : ∑ I ∈ allI, (if hI : I.card = 3 then ‖((stackMat B').submatrix (I.orderEmbOfFin hI) id).det‖ ^ 2 else 0) =
          ∑ α ∈ Aset, gramCoeff B' α := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := idxHist) (fun I hI => Finset.mem_image_of_mem idxHist hI)]
        refine Finset.sum_congr rfl fun α hα => ?_
        rw [(gramCoeff_eq_sum_submatrix B' α).2]
        have hα1 : α i0 = 1 := by
          rcases Finset.mem_image.mp hα with ⟨I, hI, rfl⟩; exact (Finset.mem_filter.mp hI).2
        congr 1; ext I
        simp only [allI, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2 ▸ hα1⟩, h2⟩⟩
      rw [hfib]
      -- Terms with `gramCoeff B' α = 0` drop out, leaving exactly `(gramPencilPoly B').support.filter (α i0 = 1)`!
      symm
      refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
      · intro α hα
        have hsupp := (Finset.mem_filter.mp hα).1
        have hα1 := (Finset.mem_filter.mp hα).2
        have hq_ne : gramCoeff B' α ≠ 0 := fun h0 => by
          have him := (gramCoeff_eq_sum_submatrix B' α).1
          exact MvPolynomial.mem_support_iff.mp hsupp (Complex.ext h0 him)
        rw [(gramCoeff_eq_sum_submatrix B' α).2] at hq_ne
        obtain ⟨I, hI, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq_ne
        have hIf := Finset.mem_filter.mp hI
        exact Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr ⟨hIf.1, hIf.2 ▸ hα1⟩, hIf.2⟩
      · intro α hα
        have hnot := (Finset.mem_sdiff.mp hα).2
        have hα1 : α i0 = 1 := by
          rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hα).1 with ⟨I, hI, rfl⟩; exact (Finset.mem_filter.mp hI).2
        have hnot_supp : α ∉ (gramPencilPoly B').support := fun hs => hnot (Finset.mem_filter.mpr ⟨hs, hα1⟩)
        unfold gramCoeff; rw [MvPolynomial.notMem_support_iff.mp hnot_supp, Complex.zero_re]
    calc ∑ t : TIdx, ‖((stackMat B').submatrix ((mkTriple t).orderEmbOfFin (htriple_card t)) id).det‖ ^ 2
        = ∑ I ∈ Finset.univ.image mkTriple,
            if hI : I.card = 3 then ‖((stackMat B').submatrix (I.orderEmbOfFin hI) id).det‖ ^ 2 else 0 := by
            rw [Finset.sum_image (fun _ _ _ _ h => htriple_inj h)]
            exact Finset.sum_congr rfl fun t _ => by rw [dif_pos (htriple_card t)]
      _ ≤ ∑ I ∈ allI, if hI : I.card = 3 then ‖((stackMat B').submatrix (I.orderEmbOfFin hI) id).det‖ ^ 2 else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_all fun _ _ _ => by split_ifs <;> positivity
      _ = ∑ α ∈ (gramPencilPoly B').support.filter (fun α => α i0 = 1), gramCoeff B' α := hsum_all_eq
  exact hV1_le_C.trans ((rank2_frob_add_two_minors_le L' X').trans hLX_le_gram)

/-- **Theorem D'(2c) (Dimension `d = 3`, squarefree determinant pencil, arbitrary `m`)**:
if every monomial in `(detPencilPoly B).support` is squarefree (`∀ i, α i ≤ 1`), then
`∑ α ∈ exposedVertices (detPencilPoly B), ‖(detPencilPoly B).coeff α‖ ^ 2 ≤ (avgFrobEnergy B) ^ 3`. -/
theorem all_vertices_sum_sq_le_dim3_squarefree {m : ℕ}
    (B : Fin m → Matrix (Fin 3) (Fin 3) ℂ)
    (hsqf : ∀ α ∈ (detPencilPoly B).support, ∀ i : Fin m, α i ≤ 1) :
    ∑ α ∈ exposedVertices (detPencilPoly B), ‖(detPencilPoly B).coeff α‖ ^ 2 ≤
      (avgFrobEnergy B) ^ 3 := by
  classical
  let V := exposedVertices (detPencilPoly B)
  -- Helper: `(detPencilPoly B).coeff (Finsupp.single i 3) = (B i).det`!
  have hpure_coeff : ∀ i : Fin m, (detPencilPoly B).coeff (Finsupp.single i 3) = (B i).det := fun i => by
    let ev : MvPolynomial (Fin m) ℂ →+* ℂ := MvPolynomial.eval (fun j => if j = i then 1 else 0)
    have hev_det : ev (detPencilPoly B) = (B i).det := by
      unfold detPencilPoly
      rw [RingHom.map_det ev]; congr 1; ext r c
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        map_sum, map_mul, ev, MvPolynomial.eval_X, MvPolynomial.eval_C]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hev_supp : ev (detPencilPoly B) = (detPencilPoly B).coeff (Finsupp.single i 3) := by
      rw [MvPolynomial.eval_eq']
      have hterm0 : ∀ β ∈ (detPencilPoly B).support, β ≠ Finsupp.single i 3 →
          (detPencilPoly B).coeff β * ∏ l : Fin m, (if l = i then (1 : ℂ) else 0) ^ β l = 0 := fun β hβ hne => by
        have hdeg := detPencilPoly_degree_eq B hβ
        have hex : ∃ j : Fin m, j ≠ i ∧ 0 < β j := by
          by_contra hall; push Not at hall
          have hβi : β i = 3 := by
            have hsum := Finset.add_sum_erase Finset.univ (fun j => β j) (Finset.mem_univ i)
            have h0 : ∑ j ∈ Finset.univ.erase i, β j = 0 :=
              Finset.sum_eq_zero fun j hj => Nat.eq_zero_of_le_zero (hall j (Finset.ne_of_mem_erase hj))
            omega
          exact hne (by
            ext j; by_cases hj : j = i
            · subst hj; simp [hβi]
            · simp [hj, Nat.eq_zero_of_le_zero (hall j hj)])
        obtain ⟨j, hji, hjpos⟩ := hex
        have hprod0 : ∏ l : Fin m, (if l = i then (1 : ℂ) else 0) ^ β l = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, zero_pow hjpos.ne'])
        rw [hprod0, mul_zero]
      by_cases hmem : Finsupp.single i 3 ∈ (detPencilPoly B).support
      · rw [Finset.sum_eq_single (Finsupp.single i 3) hterm0 (fun hm => absurd hmem hm)]
        have hprod : ∏ l : Fin m, (if l = i then (1 : ℂ) else 0) ^ (Finsupp.single i 3) l = 1 :=
          Finset.prod_eq_one fun l _ => by
            by_cases hl : l = i
            · subst hl; simp
            · simp [hl, Ne.symm hl]
        rw [hprod, mul_one]
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        exact Finset.sum_eq_zero fun β hβ => hterm0 β hβ (fun h => hmem (h ▸ hβ))
    exact hev_supp.symm.trans hev_det
  -- Layer-by-layer inequality for EVERY `i : Fin m`!
  have hlayer : ∀ i : Fin m,
      ∑ α ∈ V.filter (fun α => α i = 1), ‖(detPencilPoly B).coeff α‖ ^ 2 ≤
        ∑ α ∈ (gramPencilPoly B).support.filter (fun α => α i = 1), gramCoeff B α := fun i => by
    set rk := Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i)))
    have hrk_le : rk ≤ 3 := by
      have := Submodule.finrank_le (LinearMap.range (Matrix.toLin' (B i)))
      simpa [Module.finrank_pi, Fintype.card_fin] using this
    have hrk_ne3 : rk ≠ 3 := fun h3 => by
      have hsurj : LinearMap.range (Matrix.toLin' (B i)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [show Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i))) = 3 from h3,
          Module.finrank_pi, Fintype.card_fin])
      have hker : LinearMap.ker (Matrix.toLin' (B i)) = ⊥ := by
        have hrt := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (B i))
        rw [hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin] at hrt
        exact Submodule.finrank_eq_zero.mp (by omega)
      have hdet_ne : (B i).det ≠ 0 := by
        intro h0
        obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        have hmem : v ∈ LinearMap.ker (Matrix.toLin' (B i)) := hv_ker
        rw [hker, Submodule.mem_bot] at hmem; exact hv_ne hmem
      have hmem : Finsupp.single i 3 ∈ (detPencilPoly B).support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hpure_coeff i]; exact hdet_ne)
      have hle := hsqf (Finsupp.single i 3) hmem i
      simp at hle
    have hcases : rk = 0 ∨ rk = 1 ∨ rk = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · -- `rk = 0`: `B i = 0`, so `V.filter (α i = 1) = ∅`!
      have hemp : V.filter (fun α => α i = 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro α hα hα1
        have hne := (mem_exposedVertices_iff.mp hα).1
        have hzero := detPencilPoly_coeff_eq_zero_of_lt_degOnSet B {i} α (by
          left
          have hsum_set : ∑ j ∈ ({i} : Finset (Fin m)), α j = 1 := by simp [hα1]
          have hsp : (⨆ j ∈ ({i} : Finset (Fin m)), LinearMap.range (Matrix.toLin' (B j))) =
              LinearMap.range (Matrix.toLin' (B i)) := by simp
          rw [hsum_set, hsp]; dsimp only [rk] at h0; omega)
        exact hne hzero
      rw [hemp, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ => gramCoeff_nonneg B _
    · -- `rk = 1`: every `α ∈ V.filter (α i = 1)` uses `i` fully (`α i = 1 = rk`), leaving `≤ 2` partial slices!
      have hterm : ∀ α ∈ V.filter (fun α => α i = 1), ‖(detPencilPoly B).coeff α‖ ^ 2 ≤ gramCoeff B α := fun α hα => by
        have hαv := (Finset.mem_filter.mp hα).1
        have hα1 := (Finset.mem_filter.mp hα).2
        have hv := mem_exposedVertices_iff.mp hαv
        have hdeg := detPencilPoly_degree_eq B (MvPolynomial.mem_support_iff.mpr hv.1)
        refine all_vertices_coeff_le_gram_at_most_two_partial (by omega) B hv ?_
        have hsub : (Finset.univ.filter fun j : Fin m =>
            0 < α j ∧ α j < Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B j)))) ⊆
            (Finset.univ.erase i).filter (fun j : Fin m => 0 < α j) := fun j hj => by
          have hjf := (Finset.mem_filter.mp hj).2
          have hji : j ≠ i := fun heq => by subst heq; dsimp only [rk] at h1; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjf.1⟩
        have hcard : ((Finset.univ.erase i).filter fun j : Fin m => 0 < α j).card ≤ 2 := by
          calc ((Finset.univ.erase i).filter fun j : Fin m => 0 < α j).card
              = ∑ _j ∈ (Finset.univ.erase i).filter (fun j : Fin m => 0 < α j), 1 := by simp
            _ ≤ ∑ j ∈ (Finset.univ.erase i).filter (fun j : Fin m => 0 < α j), α j :=
                Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
            _ ≤ ∑ j ∈ Finset.univ.erase i, α j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
            _ = 2 := by have := Finset.add_sum_erase Finset.univ (fun j => α j) (Finset.mem_univ i); omega
        exact (Finset.card_le_card hsub).trans hcard
      have hsub_supp : V.filter (fun α => α i = 1) ⊆ (gramPencilPoly B).support.filter (fun α => α i = 1) := fun α hα => by
        have hαf := Finset.mem_filter.mp hα
        have hpos : 0 < gramCoeff B α := lt_of_lt_of_le
          (pow_pos (norm_pos_iff.mpr (mem_exposedVertices_iff.mp hαf.1).1) 2) (hterm α hα)
        refine Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr fun h0 => ?_, hαf.2⟩
        have : gramCoeff B α = 0 := by unfold gramCoeff; rw [h0, Complex.zero_re]
        linarith
      exact (Finset.sum_le_sum hterm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_supp fun _ _ _ => gramCoeff_nonneg B _)
    · -- `rk = 2`: directly `all_vertices_dim3_layer_ineq`!
      exact all_vertices_dim3_layer_ineq B i h2 (fun α hα => hsqf α hα i)
  -- Double-count over `i : Fin m`: every `α ∈ V` appears in EXACTLY 3 layers, every `α ∈ supp(gram)` in `≤ 3` layers!
  have hlhs_3 : 3 * ∑ α ∈ V, ‖(detPencilPoly B).coeff α‖ ^ 2 =
      ∑ i : Fin m, ∑ α ∈ V.filter (fun α => α i = 1), ‖(detPencilPoly B).coeff α‖ ^ 2 := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hdeg := detPencilPoly_degree_eq B (MvPolynomial.mem_support_iff.mpr (mem_exposedVertices_iff.mp hα).1)
    have hle1 := hsqf α (MvPolynomial.mem_support_iff.mpr (mem_exposedVertices_iff.mp hα).1)
    have hcnt : (Finset.univ.filter fun i : Fin m => α i = 1).card = 3 := by
      have hsum : ∑ i : Fin m, α i = (Finset.univ.filter fun i : Fin m => α i = 1).card := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => α i = 1)]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => α i ≠ 1), α i = 0 :=
          Finset.sum_eq_zero fun i hi => by have := hle1 i; have := (Finset.mem_filter.mp hi).2; omega
        rw [h0, add_zero]
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin m => α i = 1), α i
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin m => α i = 1), 1 := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
          _ = _ := by simp
      omega
    rw [← Finset.sum_filter, Finset.sum_const, hcnt, nsmul_eq_mul]; norm_num
  have hrhs_3 : ∑ i : Fin m, ∑ α ∈ (gramPencilPoly B).support.filter (fun α => α i = 1), gramCoeff B α ≤
      3 * ∑ α ∈ (gramPencilPoly B).support, gramCoeff B α := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun α hα => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hdeg_g : ∑ i : Fin m, α i = 3 := by
      have hq_ne : gramCoeff B α ≠ 0 := fun h0 =>
        MvPolynomial.mem_support_iff.mp hα (Complex.ext h0 (gramCoeff_eq_sum_submatrix B α).1)
      rw [(gramCoeff_eq_sum_submatrix B α).2] at hq_ne
      obtain ⟨I, hI, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq_ne
      have hIf := Finset.mem_filter.mp hI
      have hsum_I : ∑ i : Fin m, idxHist I i = I.card := by
        unfold idxHist
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        exact (Finset.card_eq_sum_card_fiberwise (f := fun x => (finProdFinEquiv.symm x).1)
          (fun _ _ => Finset.mem_univ _)).symm
      rw [← hIf.2, hsum_I, (Finset.mem_powersetCard.mp hIf.1).2]
    have hcnt_le : ((Finset.univ.filter fun i : Fin m => α i = 1).card : ℝ) ≤ 3 := by
      have hnat : (Finset.univ.filter fun i : Fin m => α i = 1).card ≤ 3 := by
        calc (Finset.univ.filter fun i : Fin m => α i = 1).card
            = ∑ i ∈ Finset.univ.filter (fun i : Fin m => α i = 1), α i := by
                symm; calc ∑ i ∈ Finset.univ.filter (fun i : Fin m => α i = 1), α i
                    = ∑ _i ∈ Finset.univ.filter (fun i : Fin m => α i = 1), 1 :=
                        Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
                  _ = _ := by simp
          _ ≤ ∑ i : Fin m, α i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
          _ = 3 := hdeg_g
      exact_mod_cast hnat
    exact mul_le_mul_of_nonneg_right hcnt_le (gramCoeff_nonneg B α)
  have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlayer i
  have hgram_bd := sum_gramCoeff_le_avgFrobEnergy_pow (by omega : 1 ≤ 3) B
  linarith

/-- **Theorem D'(2b) (Unconditional `d = m = 3` all-vertices inequality)**:
for EVERY triple `B : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ` of `3 × 3` complex matrices,
`∑ α ∈ exposedVertices (detPencilPoly B), ‖(detPencilPoly B).coeff α‖ ^ 2 ≤ (avgFrobEnergy B) ^ 3`. -/
theorem all_vertices_sum_sq_le_dim3_m3 (B : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ α ∈ exposedVertices (detPencilPoly B), ‖(detPencilPoly B).coeff α‖ ^ 2 ≤
      (avgFrobEnergy B) ^ 3 := by
  classical
  let V := exposedVertices (detPencilPoly B)
  let α111 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  have hα111_val : ∀ i : Fin 3, α111 i = 1 := fun i => by fin_cases i <;> simp [α111]
  -- Every vertex `α ≠ α111` has at most 2 positive coordinates, hence `≤ 2` partial slices!
  have hother : ∀ α ∈ V, α ≠ α111 → ‖(detPencilPoly B).coeff α‖ ^ 2 ≤ gramCoeff B α := fun α hα hne => by
    have hv := mem_exposedVertices_iff.mp hα
    have hdeg := detPencilPoly_degree_eq B (MvPolynomial.mem_support_iff.mpr hv.1)
    refine all_vertices_coeff_le_gram_at_most_two_partial (by omega) B hv ?_
    have hex0 : ∃ j : Fin 3, α j = 0 := by
      by_contra hall; push Not at hall
      have hge1 : ∀ j : Fin 3, 1 ≤ α j := fun j => Nat.pos_of_ne_zero (hall j)
      have hsum : α 0 + α 1 + α 2 = 3 := by simpa [Fin.sum_univ_three] using hdeg
      have heq1 : ∀ j : Fin 3, α j = 1 := fun j => by
        have h0 := hge1 0; have h1 := hge1 1; have h2 := hge1 2; fin_cases j <;> (dsimp; omega)
      exact hne (by ext j; rw [heq1 j, hα111_val j])
    obtain ⟨j0, hj0⟩ := hex0
    have hsub : (Finset.univ.filter fun i : Fin 3 =>
        0 < α i ∧ α i < Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i)))) ⊆ Finset.univ.erase j0 := fun i hi => by
      have hpos := (Finset.mem_filter.mp hi).2.1
      exact Finset.mem_erase.mpr ⟨fun heq => by subst heq; omega, Finset.mem_univ i⟩
    have hcard : (Finset.univ.erase j0).card = 2 := by simp [Finset.card_erase_of_mem]
    exact hcard ▸ Finset.card_le_card hsub
  -- Case 1: `α111 ∉ V` or `α111` has `≤ 2` partial slices → direct termwise bound!
  by_cases hspec : α111 ∈ V ∧ ∀ i : Fin 3, 2 ≤ Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i)))
  · -- Case 2: `α111 ∈ V` and all 3 slices have rank `≥ 2`! Pick `i0` maximizing an exposing weight `w` of `α111`!
    obtain ⟨h111_V, hrk_ge2⟩ := hspec
    obtain ⟨_, w, hw⟩ := mem_exposedVertices_iff.mp h111_V
    obtain ⟨i0, _, hi0_max⟩ := Finset.univ.exists_max_image w (Finset.univ_nonempty)
    -- Every `β ∈ supp(detPencilPoly B)` has `β i0 ≤ 1`!
    have hdeg1 : ∀ β ∈ (detPencilPoly B).support, β i0 ≤ 1 := fun β hβ => by
      by_contra hge2; push Not at hge2
      have hne : β ≠ α111 := fun h => by rw [h, hα111_val i0] at hge2; omega
      have hlt := hw β hβ hne
      have hdeg := detPencilPoly_degree_eq B hβ
      -- `∑ i, w i * β i - ∑ i, w i * α111 i = ∑_{i ≠ i0} (w i0 - w i) * (1 - β i)`?
      -- Even simpler: `∑ i, (w i0 - w i) * β i ≤ ∑ i, (w i0 - w i) * 1` since `β i0 ≥ 2` and `∑ β = 3`!
      have hdiff : ∑ i : Fin 3, w i * (β i : ℤ) ≥ ∑ i : Fin 3, w i * (α111 i : ℤ) := by
        have hsum_β : (β 0 : ℤ) + (β 1 : ℤ) + (β 2 : ℤ) = 3 := by
          have : β 0 + β 1 + β 2 = 3 := by simpa [Fin.sum_univ_three] using hdeg
          exact_mod_cast this
        have hmax0 := hi0_max 0 (Finset.mem_univ 0)
        have hmax1 := hi0_max 1 (Finset.mem_univ 1)
        have hmax2 := hi0_max 2 (Finset.mem_univ 2)
        have hge2' : (2 : ℤ) ≤ (β i0 : ℤ) := by exact_mod_cast hge2
        have h0nn : (0 : ℤ) ≤ (β 0 : ℤ) := Nat.cast_nonneg _
        have h1nn : (0 : ℤ) ≤ (β 1 : ℤ) := Nat.cast_nonneg _
        have h2nn : (0 : ℤ) ≤ (β 2 : ℤ) := Nat.cast_nonneg _
        simp only [Fin.sum_univ_three, hα111_val, Nat.cast_one, mul_one]
        fin_cases i0
        · change (2 : ℤ) ≤ (β 0 : ℤ) at hge2'
          change w 1 ≤ w 0 at hmax1; change w 2 ≤ w 0 at hmax2
          have h1le : (β 1 : ℤ) ≤ 1 := by omega
          have h2le : (β 2 : ℤ) ≤ 1 := by omega
          have hm1 : 0 ≤ (w 0 - w 1) * (1 - (β 1 : ℤ)) :=
            mul_nonneg (sub_nonneg.mpr hmax1) (sub_nonneg.mpr h1le)
          have hm2 : 0 ≤ (w 0 - w 2) * (1 - (β 2 : ℤ)) :=
            mul_nonneg (sub_nonneg.mpr hmax2) (sub_nonneg.mpr h2le)
          have hid : w 0 * (β 0 : ℤ) + w 1 * (β 1 : ℤ) + w 2 * (β 2 : ℤ) - (w 0 + w 1 + w 2) =
              (w 0 - w 1) * (1 - (β 1 : ℤ)) + (w 0 - w 2) * (1 - (β 2 : ℤ)) := by
            linear_combination w 0 * hsum_β
          linarith
        · change (2 : ℤ) ≤ (β 1 : ℤ) at hge2'
          change w 0 ≤ w 1 at hmax0; change w 2 ≤ w 1 at hmax2
          have h0le : (β 0 : ℤ) ≤ 1 := by omega
          have h2le : (β 2 : ℤ) ≤ 1 := by omega
          have hm0 : 0 ≤ (w 1 - w 0) * (1 - (β 0 : ℤ)) :=
            mul_nonneg (sub_nonneg.mpr hmax0) (sub_nonneg.mpr h0le)
          have hm2 : 0 ≤ (w 1 - w 2) * (1 - (β 2 : ℤ)) :=
            mul_nonneg (sub_nonneg.mpr hmax2) (sub_nonneg.mpr h2le)
          have hid : w 0 * (β 0 : ℤ) + w 1 * (β 1 : ℤ) + w 2 * (β 2 : ℤ) - (w 0 + w 1 + w 2) =
              (w 1 - w 0) * (1 - (β 0 : ℤ)) + (w 1 - w 2) * (1 - (β 2 : ℤ)) := by
            linear_combination w 1 * hsum_β
          linarith
        · change (2 : ℤ) ≤ (β 2 : ℤ) at hge2'
          change w 0 ≤ w 2 at hmax0; change w 1 ≤ w 2 at hmax1
          have h0le : (β 0 : ℤ) ≤ 1 := by omega
          have h1le : (β 1 : ℤ) ≤ 1 := by omega
          have hm0 : 0 ≤ (w 2 - w 0) * (1 - (β 0 : ℤ)) :=
            mul_nonneg (sub_nonneg.mpr hmax0) (sub_nonneg.mpr h0le)
          have hm1 : 0 ≤ (w 2 - w 1) * (1 - (β 1 : ℤ)) :=
            mul_nonneg (sub_nonneg.mpr hmax1) (sub_nonneg.mpr h1le)
          have hid : w 0 * (β 0 : ℤ) + w 1 * (β 1 : ℤ) + w 2 * (β 2 : ℤ) - (w 0 + w 1 + w 2) =
              (w 2 - w 0) * (1 - (β 0 : ℤ)) + (w 2 - w 1) * (1 - (β 1 : ℤ)) := by
            linear_combination w 2 * hsum_β
          linarith
      linarith
    -- Also `rank (B i0) = 2` (since `(B i0).det = coeff (single i0 3) = 0`)!
    have hrk_i0 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i0))) = 2 := by
      have hrk_le : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i0))) ≤ 3 := by
        have := Submodule.finrank_le (LinearMap.range (Matrix.toLin' (B i0)))
        simpa [Module.finrank_pi, Fintype.card_fin] using this
      have hrk_ne3 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i0))) ≠ 3 := fun h3 => by
        have hsurj : LinearMap.range (Matrix.toLin' (B i0)) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [h3, Module.finrank_pi, Fintype.card_fin])
        have hker : LinearMap.ker (Matrix.toLin' (B i0)) = ⊥ := by
          have hrt := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (B i0))
          rw [hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin] at hrt
          exact Submodule.finrank_eq_zero.mp (by omega)
        have hdet_ne : (B i0).det ≠ 0 := fun h0 => by
          obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
          have hmem : v ∈ LinearMap.ker (Matrix.toLin' (B i0)) := hv_ker
          rw [hker, Submodule.mem_bot] at hmem; exact hv_ne hmem
        -- Evaluate `detPencilPoly B` at `e_{i0}` to see `coeff (single i0 3) = (B i0).det ≠ 0`!
        let ev : MvPolynomial (Fin 3) ℂ →+* ℂ := MvPolynomial.eval (fun j => if j = i0 then 1 else 0)
        have hev_det : ev (detPencilPoly B) = (B i0).det := by
          unfold detPencilPoly
          rw [RingHom.map_det ev]; congr 1; ext r c
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            map_sum, map_mul, ev, MvPolynomial.eval_X, MvPolynomial.eval_C]
          rw [Finset.sum_eq_single i0]
          · simp
          · intro j _ hji; simp [hji]
          · intro hm; exact absurd (Finset.mem_univ i0) hm
        have h0_ev : ev (detPencilPoly B) = 0 := by
          rw [MvPolynomial.eval_eq']; refine Finset.sum_eq_zero fun β hβ => ?_
          have hle1 := hdeg1 β hβ
          have hdeg := detPencilPoly_degree_eq B hβ
          have hex : ∃ j : Fin 3, j ≠ i0 ∧ 0 < β j := by
            by_contra hall; push Not at hall
            have hsum := Finset.add_sum_erase Finset.univ (fun j => β j) (Finset.mem_univ i0)
            have h0 : ∑ j ∈ Finset.univ.erase i0, β j = 0 :=
              Finset.sum_eq_zero fun j hj => Nat.eq_zero_of_le_zero (hall j (Finset.ne_of_mem_erase hj))
            omega
          obtain ⟨j, hji, hjpos⟩ := hex
          have hprod0 : ∏ l : Fin 3, (if l = i0 then (1 : ℂ) else 0) ^ β l = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, zero_pow hjpos.ne'])
          rw [hprod0, mul_zero]
        exact hdet_ne (hev_det.symm.trans h0_ev)
      have := hrk_ge2 i0; omega
    -- Split `V` into `α i0 = 1` (bounded by `all_vertices_dim3_layer_ineq`) and `α i0 ≠ 1` (termwise `hother`)!
    rw [← Finset.sum_filter_add_sum_filter_not V (fun α => α i0 = 1)]
    have hpart1 := all_vertices_dim3_layer_ineq B i0 hrk_i0 hdeg1
    have hpart2 : ∑ α ∈ V.filter (fun α => α i0 ≠ 1), ‖(detPencilPoly B).coeff α‖ ^ 2 ≤
        ∑ α ∈ (gramPencilPoly B).support.filter (fun α => α i0 ≠ 1), gramCoeff B α := by
      have hterm : ∀ α ∈ V.filter (fun α => α i0 ≠ 1), ‖(detPencilPoly B).coeff α‖ ^ 2 ≤ gramCoeff B α := fun α hα =>
        hother α (Finset.mem_filter.mp hα).1 (fun heq => (Finset.mem_filter.mp hα).2 (heq ▸ hα111_val i0))
      have hsub : V.filter (fun α => α i0 ≠ 1) ⊆ (gramPencilPoly B).support.filter (fun α => α i0 ≠ 1) := fun α hα => by
        have hαf := Finset.mem_filter.mp hα
        have hpos : 0 < gramCoeff B α := lt_of_lt_of_le
          (pow_pos (norm_pos_iff.mpr (mem_exposedVertices_iff.mp hαf.1).1) 2) (hterm α hα)
        refine Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr fun h0 => ?_, hαf.2⟩
        have : gramCoeff B α = 0 := by unfold gramCoeff; rw [h0, Complex.zero_re]
        linarith
      exact (Finset.sum_le_sum hterm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => gramCoeff_nonneg B _)
    have hgram_split : (∑ α ∈ (gramPencilPoly B).support.filter (fun α => α i0 = 1), gramCoeff B α) +
        (∑ α ∈ (gramPencilPoly B).support.filter (fun α => α i0 ≠ 1), gramCoeff B α) =
        ∑ α ∈ (gramPencilPoly B).support, gramCoeff B α :=
      Finset.sum_filter_add_sum_filter_not (gramPencilPoly B).support (fun α => α i0 = 1) (gramCoeff B)
    linarith [sum_gramCoeff_le_avgFrobEnergy_pow (by omega : 1 ≤ 3) B]
  · -- Case 1: every `α ∈ V` satisfies `‖c_α‖^2 ≤ gramCoeff B α`!
    have hall_le : ∀ α ∈ V, ‖(detPencilPoly B).coeff α‖ ^ 2 ≤ gramCoeff B α := fun α hα => by
      by_cases h111 : α = α111
      · subst h111
        have hex_le1 : ∃ i : Fin 3, Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i))) ≤ 1 := by
          by_contra hno; push Not at hno
          exact hspec ⟨hα, fun i => hno i⟩
        obtain ⟨i1, hi1⟩ := hex_le1
        refine all_vertices_coeff_le_gram_at_most_two_partial (by omega) B (mem_exposedVertices_iff.mp hα) ?_
        have hsub : (Finset.univ.filter fun i : Fin 3 =>
            0 < α111 i ∧ α111 i < Module.finrank ℂ (LinearMap.range (Matrix.toLin' (B i)))) ⊆ Finset.univ.erase i1 := fun i hi => by
          have hlt := (Finset.mem_filter.mp hi).2.2
          exact Finset.mem_erase.mpr ⟨fun heq => by subst heq; rw [hα111_val i] at hlt; omega, Finset.mem_univ i⟩
        have hcard : (Finset.univ.erase i1).card = 2 := by simp [Finset.card_erase_of_mem]
        exact hcard ▸ Finset.card_le_card hsub
      · exact hother α hα h111
    have hsub : V ⊆ (gramPencilPoly B).support := fun α hα => by
      have hpos : 0 < gramCoeff B α := lt_of_lt_of_le
        (pow_pos (norm_pos_iff.mpr (mem_exposedVertices_iff.mp hα).1) 2) (hall_le α hα)
      exact MvPolynomial.mem_support_iff.mpr fun h0 => by
        have : gramCoeff B α = 0 := by unfold gramCoeff; rw [h0, Complex.zero_re]
        linarith
    exact (Finset.sum_le_sum hall_le).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => gramCoeff_nonneg B _).trans
        (sum_gramCoeff_le_avgFrobEnergy_pow (by omega : 1 ≤ 3) B))

/-- **Exact `3 × 3` Coefficientwise Obstruction (Theorem D'(3))**:
the triple `A = diag(1,1,0)`, `B = E_{02} + E_{21}`, `C = E_{12} + E_{20}` has
`det(x A + y B + z C) = -2 x y z`, so `(1,1,1)` is an exposed vertex with
`|c_{1,1,1}|^2 = 4 > 2 = q_{1,1,1}`, while `H^3 = 8` (refuting the naive coefficientwise
inequality `|c_α|^2 ≤ q_α` when 3 slices are partially used!). -/
theorem all_vertices_coeffwise_obstruction_3x3 :
    ∃ B : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ,
      let α : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
      IsExposedVertex (detPencilPoly B) α ∧
      ‖(detPencilPoly B).coeff α‖ ^ 2 = 4 ∧
      gramCoeff B α = 2 ∧
      (avgFrobEnergy B) ^ 3 = 8 := by
  let B0 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
  let B1 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 0; 0, 1, 0]
  let B2 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 1; 1, 0, 0]
  let B : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := ![B0, B1, B2]
  let α : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  refine ⟨B, ?_⟩
  dsimp only
  have hdet_eq : detPencilPoly B = MvPolynomial.monomial α (-2 : ℂ) := by
    unfold detPencilPoly
    have hmat : (∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) • (B i).map MvPolynomial.C) =
        !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] := by
      apply Matrix.ext; intro r c
      fin_cases r <;> fin_cases c <;>
        simp [Fin.sum_univ_three, B, B0, B1, B2]
    rw [hmat, Matrix.det_fin_three]
    have hX : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) = MvPolynomial.monomial (Finsupp.single i 1) 1 :=
      fun _ => rfl
    have hdet_simp : (!![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 0 0 *
          !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 1 1 *
          !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 2 2 -
        !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 0 0 *
          !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 1 2 *
          !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 2 1 -
        !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 0 1 *
          !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 1 0 *
          !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 2 2 +
        !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 0 1 *
          !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 1 2 *
          !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 2 0 +
        !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 0 2 *
          !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 1 0 *
          !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 2 1 -
        !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 0 2 *
          !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 1 1 *
          !![(MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ), 0, MvPolynomial.X 1;
           0, MvPolynomial.X 0, MvPolynomial.X 2;
           MvPolynomial.X 2, MvPolynomial.X 1, 0] 2 0) =
        MvPolynomial.C (-2 : ℂ) * (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) := by
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
        Matrix.vecHead, map_neg, map_ofNat]
      ring
    rw [hdet_simp, hX 0, hX 1, hX 2, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      one_mul, one_mul, MvPolynomial.C_mul_monomial, mul_one]
  have hgram_eq : gramPencilPoly B =
      (MvPolynomial.X 0 + MvPolynomial.X 2) * (MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.X 1 + MvPolynomial.X 2) := by
    unfold gramPencilPoly
    have hG0 : B0ᴴ * B0 = !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [B0, Matrix.mul_apply, Fin.sum_univ_three]
    have hG1 : B1ᴴ * B1 = !![0, 0, 0; 0, 1, 0; 0, 0, 1] := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [B1, Matrix.mul_apply, Fin.sum_univ_three]
    have hG2 : B2ᴴ * B2 = !![1, 0, 0; 0, 0, 0; 0, 0, 1] := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [B2, Matrix.mul_apply, Fin.sum_univ_three]
    have hmatG : (∑ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) • ((B i)ᴴ * B i).map MvPolynomial.C) =
        !![(MvPolynomial.X 0 + MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ), 0, 0;
           0, MvPolynomial.X 0 + MvPolynomial.X 1, 0;
           0, 0, MvPolynomial.X 1 + MvPolynomial.X 2] := by
      rw [Fin.sum_univ_three]
      simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, hG0, hG1, hG2]
      apply Matrix.ext; intro r c
      fin_cases r <;> fin_cases c <;> simp
    rw [hmatG, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons,
      Matrix.vecHead]
    ring
  have hcoeff_det : (detPencilPoly B).coeff α = -2 := by rw [hdet_eq, MvPolynomial.coeff_monomial, if_pos rfl]
  have hvis : IsExposedVertex (detPencilPoly B) α := by
    refine ⟨by rw [hcoeff_det]; norm_num, fun _ => 0, fun β hβ hne => ?_⟩
    exfalso; rw [hdet_eq, MvPolynomial.support_monomial, if_neg (by norm_num)] at hβ
    exact hne (Finset.mem_singleton.mp hβ)
  have hnorm_det : ‖(detPencilPoly B).coeff α‖ ^ 2 = 4 := by
    rw [hcoeff_det, norm_neg]; norm_num
  have hgram_val : gramCoeff B α = 2 := by
    unfold gramCoeff
    rw [hgram_eq]
    have hexp : (MvPolynomial.X 0 + MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ) *
          (MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.X 1 + MvPolynomial.X 2) =
        MvPolynomial.X 0 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 0 * MvPolynomial.X 0 * MvPolynomial.X 2 +
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 1 +
        MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 2 +
        MvPolynomial.X 1 * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 2 +
        (2 : ℂ) • (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) := by
      rw [Algebra.smul_def, map_ofNat]; ring
    have hmon3 : ∀ i j k : Fin 3,
        (MvPolynomial.X i : MvPolynomial (Fin 3) ℂ) * MvPolynomial.X j * MvPolynomial.X k =
          MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) 1 := fun i j k => by
      have hX : ∀ l : Fin 3, (MvPolynomial.X l : MvPolynomial (Fin 3) ℂ) = MvPolynomial.monomial (Finsupp.single l 1) 1 :=
        fun _ => rfl
      rw [hX i, hX j, hX k, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul, one_mul]
    rw [hexp]
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_smul, smul_eq_mul, hmon3, MvPolynomial.coeff_monomial]
    have hne1 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 0 1 + Finsupp.single 1 1 ≠ α := fun h => by
      have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp [α] at this
    have hne2 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 0 1 + Finsupp.single 2 1 ≠ α := fun h => by
      have := congrArg (fun f : Fin 3 →₀ ℕ => f 0) h; simp [α] at this
    have hne3 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 1 1 ≠ α := fun h => by
      have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp [α] at this
    have hne4 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 + Finsupp.single 2 1 ≠ α := fun h => by
      have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) h; simp [α] at this
    have hne5 : Finsupp.single (1 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1 ≠ α := fun h => by
      have := congrArg (fun f : Fin 3 →₀ ℕ => f 1) h; simp [α] at this
    have hne6 : Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1 + Finsupp.single 2 1 ≠ α := fun h => by
      have := congrArg (fun f : Fin 3 →₀ ℕ => f 2) h; simp [α] at this
    rw [if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4, if_neg hne5, if_neg hne6, if_pos rfl]
    norm_num
  have havg : (avgFrobEnergy B) ^ 3 = 8 := by
    unfold avgFrobEnergy frobNormSq
    simp only [Fin.sum_univ_three, B, B0, B1, B2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one]
    norm_num
  exact ⟨hvis, hnorm_det, hgram_val, havg⟩

end AllVerticesBounds

end SharpOperatorGap
