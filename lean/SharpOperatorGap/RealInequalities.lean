import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Order
import Mathlib.Tactic

/-!
# Elementary Analytic Inequalities for the Sharp Operator-Capacity Gap

Self-contained proofs of the real inequalities used in the Harder--Narasimhan
adelic slope proof of the sharp all-dimensional operator-capacity gap
`DB(M) = 0 ∨ DB(M) ≥ (log 2) / 2`.
-/

namespace SharpOperatorGap

open Real Finset

/-- AM--GM in logarithmic form: if `s` is a nonempty finite set of positive reals with sum `≤ r`,
then `-(1/2) ∑ log a_t ≥ (|s|/2) log (|s|/r)`. -/
theorem am_gm_log_sum {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (a : α → ℝ) (ha : ∀ t ∈ s, 0 < a t) {r : ℝ} (hr : 0 < r)
    (hsum : ∑ t ∈ s, a t ≤ r) :
    ((s.card : ℝ) / 2) * Real.log ((s.card : ℝ) / r) ≤ -(1 / 2) * ∑ t ∈ s, Real.log (a t) := by
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hstep : ∀ t ∈ s, Real.log (a t) + Real.log ((s.card : ℝ) / r) ≤
      ((s.card : ℝ) / r) * a t - 1 := by
    intro t ht
    have hpos : 0 < (s.card : ℝ) / r := div_pos hcard hr
    have hprod : 0 < ((s.card : ℝ) / r) * a t := mul_pos hpos (ha t ht)
    have hlog := Real.log_le_sub_one_of_pos hprod
    rw [Real.log_mul hpos.ne' (ha t ht).ne'] at hlog
    linarith
  have htot := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at htot
  have hmul : ((s.card : ℝ) / r) * ∑ t ∈ s, a t ≤ s.card := by
    calc ((s.card : ℝ) / r) * ∑ t ∈ s, a t
        ≤ ((s.card : ℝ) / r) * r := mul_le_mul_of_nonneg_left hsum (div_pos hcard hr).le
      _ = s.card := div_mul_cancel₀ _ hr.ne'
  linarith

/-- Finite weighted Jensen inequality for `Real.log`. -/
theorem weighted_jensen_log {β : Type*} (s : Finset β) (w a : β → ℝ)
    (hw : ∀ b ∈ s, 0 ≤ w b) (hw_sum : ∑ b ∈ s, w b = 1)
    (ha : ∀ b ∈ s, 0 < a b) :
    ∑ b ∈ s, w b * Real.log (a b) ≤ Real.log (∑ b ∈ s, w b * a b) := by
  have hS_pos : 0 < ∑ b ∈ s, w b * a b := by
    by_contra hle
    push Not at hle
    have hzero : ∀ b ∈ s, w b * a b = 0 := by
      have hge : 0 ≤ ∑ b ∈ s, w b * a b :=
        Finset.sum_nonneg fun b hb => mul_nonneg (hw b hb) (ha b hb).le
      have heq : ∑ b ∈ s, w b * a b = 0 := le_antisymm hle hge
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b hb =>
        mul_nonneg (hw b hb) (ha b hb).le).mp heq
    have hw0 : ∀ b ∈ s, w b = 0 := fun b hb =>
      (mul_eq_zero.mp (hzero b hb)).resolve_right (ha b hb).ne'
    have : ∑ b ∈ s, w b = 0 := Finset.sum_eq_zero hw0
    linarith
  set S := ∑ b ∈ s, w b * a b
  have hstep : ∀ b ∈ s, w b * (Real.log (a b) - Real.log S) ≤ w b * (a b / S - 1) := by
    intro b hb
    have hpos : 0 < a b / S := div_pos (ha b hb) hS_pos
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (ha b hb).ne' hS_pos.ne'] at hlog
    exact mul_le_mul_of_nonneg_left hlog (hw b hb)
  have htot := Finset.sum_le_sum hstep
  have hL : ∑ b ∈ s, w b * (Real.log (a b) - Real.log S) =
      (∑ b ∈ s, w b * Real.log (a b)) - Real.log S := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
  have hR : ∑ b ∈ s, w b * (a b / S - 1) = 0 := by
    have : ∑ b ∈ s, w b * (a b / S - 1) = (∑ b ∈ s, w b * a b) / S - ∑ b ∈ s, w b := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div]
    rw [this, hw_sum, div_self hS_pos.ne', sub_self]
  linarith

/-- For every positive integer `r`, `1 / 2 < ((r + 1) / 2) * log ((r + 1) / r)`. -/
theorem half_lt_unstable_penalty (r : ℕ) (hr : 1 ≤ r) :
    (1 : ℝ) / 2 < (((r + 1 : ℕ) : ℝ) / 2) * Real.log (((r + 1 : ℕ) : ℝ) / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr1_pos : (0 : ℝ) < (r + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hratio_pos : (0 : ℝ) < (r : ℝ) / ((r + 1 : ℕ) : ℝ) := div_pos hr_pos hr1_pos
  have hratio_ne : (r : ℝ) / ((r + 1 : ℕ) : ℝ) ≠ 1 :=
    ((div_lt_one hr1_pos).mpr (by exact_mod_cast (show r < r + 1 by omega))).ne
  have hlog := Real.log_lt_sub_one_of_pos hratio_pos hratio_ne
  rw [Real.log_div hr_pos.ne' hr1_pos.ne'] at hlog
  have hlog' : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) < Real.log (((r + 1 : ℕ) : ℝ) / (r : ℝ)) := by
    rw [Real.log_div hr1_pos.ne' hr_pos.ne']
    have hsub : (r : ℝ) / ((r + 1 : ℕ) : ℝ) - 1 = -(1 / ((r + 1 : ℕ) : ℝ)) := by
      push_cast
      field_simp
      ring
    linarith
  have hmul := mul_lt_mul_of_pos_left hlog' (by positivity : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) / 2)
  have hcancel : (((r + 1 : ℕ) : ℝ) / 2) * (1 / ((r + 1 : ℕ) : ℝ)) = 1 / 2 := by
    field_simp
  linarith

/-- Monotonicity of `s ↦ (s/2) log (s/r)` for `s ≥ r + 1 ≥ 2`. -/
theorem unstable_penalty_mono_s {r s : ℕ} (hr : 1 ≤ r) (hs : r + 1 ≤ s) :
    (((r + 1 : ℕ) : ℝ) / 2) * Real.log (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ≤
      ((s : ℝ) / 2) * Real.log ((s : ℝ) / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr1_pos : (0 : ℝ) < (r + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hs_ge : ((r + 1 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs
  have hlog_ge : 0 ≤ Real.log (((r + 1 : ℕ) : ℝ) / (r : ℝ)) :=
    Real.log_nonneg ((one_le_div hr_pos).mpr (by exact_mod_cast (show r ≤ r + 1 by omega)))
  have hlog_mono : Real.log (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ≤ Real.log ((s : ℝ) / (r : ℝ)) :=
    Real.log_le_log (div_pos hr1_pos hr_pos) (div_le_div_of_nonneg_right hs_ge hr_pos.le)
  exact mul_le_mul (by linarith) hlog_mono hlog_ge (by positivity)

/-- Bernoulli step: `(1 + 1/D)^D ≤ (1 + 1/(D+1))^(D+1)` for every `D ≥ 1`. -/
theorem one_add_inv_pow_mono (D : ℕ) (hD : 1 ≤ D) :
    (1 + 1 / (D : ℝ)) ^ D ≤ (1 + 1 / ((D + 1 : ℕ) : ℝ)) ^ (D + 1) := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hD1_pos : (0 : ℝ) < (D + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hL : 1 + 1 / (D : ℝ) = ((D + 1 : ℕ) : ℝ) / (D : ℝ) := by
    push_cast; field_simp
  have hR : 1 + 1 / ((D + 1 : ℕ) : ℝ) = ((D + 2 : ℕ) : ℝ) / ((D + 1 : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rw [hL, hR, pow_succ]
  have hpos_L : 0 < (((D + 1 : ℕ) : ℝ) / (D : ℝ)) ^ D := by positivity
  rw [← one_le_div hpos_L, ← div_mul_eq_mul_div, ← div_pow]
  have hratio : (((D + 2 : ℕ) : ℝ) / ((D + 1 : ℕ) : ℝ)) / (((D + 1 : ℕ) : ℝ) / (D : ℝ)) =
      1 + (-1 / ((D + 1 : ℕ) : ℝ) ^ 2) := by
    push_cast; field_simp; ring
  rw [hratio]
  have hge_neg2 : (-2 : ℝ) ≤ -1 / ((D + 1 : ℕ) : ℝ) ^ 2 := by
    have hsq : (1 : ℝ) ≤ ((D + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (D + 1 : ℕ) := by exact_mod_cast (show 1 ≤ D + 1 by omega)
      nlinarith
    have : 1 / ((D + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ hsq (by positivity)
    rw [neg_div]
    linarith
  have hbern := one_add_mul_le_pow hge_neg2 D
  have hprod : 1 ≤ (1 + (D : ℝ) * (-1 / ((D + 1 : ℕ) : ℝ) ^ 2)) *
      (((D + 2 : ℕ) : ℝ) / ((D + 1 : ℕ) : ℝ)) := by
    have hD1_cast : ((D + 1 : ℕ) : ℝ) = (D : ℝ) + 1 := by push_cast; rfl
    have hD2_cast : ((D + 2 : ℕ) : ℝ) = (D : ℝ) + 2 := by push_cast; rfl
    rw [hD1_cast, hD2_cast]
    have hden : (0 : ℝ) < ((D : ℝ) + 1) ^ 3 := by positivity
    have hrew : (1 + (D : ℝ) * (-1 / ((D : ℝ) + 1) ^ 2)) * (((D : ℝ) + 2) / ((D : ℝ) + 1)) =
        (((D : ℝ) + 1) ^ 3 + 1) / ((D : ℝ) + 1) ^ 3 := by
      field_simp; ring
    rw [hrew, one_le_div hden]
    linarith
  have hnonneg : 0 ≤ ((D + 2 : ℕ) : ℝ) / ((D + 1 : ℕ) : ℝ) := by positivity
  calc (1 : ℝ) ≤ (1 + (D : ℝ) * (-1 / ((D + 1 : ℕ) : ℝ) ^ 2)) *
          (((D + 2 : ℕ) : ℝ) / ((D + 1 : ℕ) : ℝ)) := hprod
    _ ≤ (1 + -1 / ((D + 1 : ℕ) : ℝ) ^ 2) ^ D *
          (((D + 2 : ℕ) : ℝ) / ((D + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right hbern hnonneg

/-- For `1 ≤ D₁ ≤ D₂`, `(D₁ / 2) * log (1 + 1 / D₁) ≤ (D₂ / 2) * log (1 + 1 / D₂)`. -/
theorem semistable_bound_mono {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁) (hle : D₁ ≤ D₂) :
    ((D₁ : ℝ) / 2) * Real.log (1 + 1 / (D₁ : ℝ)) ≤
      ((D₂ : ℝ) / 2) * Real.log (1 + 1 / (D₂ : ℝ)) := by
  have hpow : ∀ n, D₁ ≤ n → (1 + 1 / (D₁ : ℝ)) ^ D₁ ≤ (1 + 1 / (n : ℝ)) ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      exact ih.trans (one_add_inv_pow_mono k (le_trans hD₁ hk))
  have hD₁_pos : (0 : ℝ) < 1 + 1 / (D₁ : ℝ) := by positivity
  have hD₂_pos : (0 : ℝ) < 1 + 1 / (D₂ : ℝ) := by positivity
  have hlog := Real.log_le_log (pow_pos hD₁_pos D₁) (hpow D₂ hle)
  rw [Real.log_pow, Real.log_pow] at hlog
  linarith

/-- For every `D ≥ 1`, `(log 2) / 2 ≤ (D / 2) * log (1 + 1 / D)`. -/
theorem half_log_two_le_semistable_bound (D : ℕ) (hD : 1 ≤ D) :
    Real.log 2 / 2 ≤ ((D : ℝ) / 2) * Real.log (1 + 1 / (D : ℝ)) := by
  have h := semistable_bound_mono (le_refl 1) hD
  rw [one_div]
  norm_num at h
  linarith

/-- For every `D ≥ 2`, `log (3 / 2) ≤ (D / 2) * log (1 + 1 / D)`. -/
theorem log_three_halves_le_semistable_bound (D : ℕ) (hD : 2 ≤ D) :
    Real.log (3 / 2) ≤ ((D : ℝ) / 2) * Real.log (1 + 1 / (D : ℝ)) := by
  have h := semistable_bound_mono (by omega : 1 ≤ 2) hD
  rw [one_div]
  norm_num at h
  linarith

/-- Strict inequality `(D / 2) * log (1 + 1 / D) < 1 / 2` for every `D ≥ 1`. -/
theorem semistable_bound_lt_half (D : ℕ) (hD : 1 ≤ D) :
    ((D : ℝ) / 2) * Real.log (1 + 1 / (D : ℝ)) < 1 / 2 := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hpos : (0 : ℝ) < 1 + 1 / (D : ℝ) := by positivity
  have hne : 1 + 1 / (D : ℝ) ≠ 1 := by
    have : 0 < 1 / (D : ℝ) := div_pos one_pos hD_pos
    linarith
  have hlog := Real.log_lt_sub_one_of_pos hpos hne
  have hmul := mul_lt_mul_of_pos_left hlog (by positivity : (0 : ℝ) < (D : ℝ) / 2)
  have hcancel : ((D : ℝ) / 2) * (1 + 1 / (D : ℝ) - 1) = 1 / 2 := by
    field_simp; ring
  linarith

/-- `(log 2) / 2 < log (3 / 2) < 1 / 2`. -/
theorem half_log_two_lt_log_three_halves : Real.log 2 / 2 < Real.log (3 / 2) := by
  have h2 : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
  have hlog := Real.log_lt_log (by norm_num) h2
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Summation by parts for nonincreasing slopes `a` and dominating cumulative ranks `S ≥ R`. -/
theorem summation_by_parts_nonneg : ∀ (p : ℕ) (R S a : ℕ → ℝ),
    R 0 = 0 → S 0 = 0 → R p = S p →
    (∀ j, j < p → R j ≤ S j) →
    (∀ j, j + 1 < p → a (j + 1) ≤ a j) →
    ∑ j ∈ Finset.range p, (R (j + 1) - R j) * a j ≤
      ∑ j ∈ Finset.range p, (S (j + 1) - S j) * a j
  | 0, _, _, _, _, _, _, _, _ => by simp
  | 1, R, S, a, hR0, hS0, hEq, _, _ => by
      simp [hR0, hS0, hEq]
  | p + 2, R, S, a, hR0, hS0, hEq, hle, hdec => by
      -- Induct by peeling off the last term `p + 1` after modifying `R, S` at `p + 1`?
      -- Even simpler: prove the exact algebraic identity by induction on `p`!
      have hid : ∀ n : ℕ,
          ∑ j ∈ Finset.range (n + 1), ((S (j + 1) - S j) - (R (j + 1) - R j)) * a j =
            (S (n + 1) - R (n + 1)) * a n - (S 0 - R 0) * a 0 +
              ∑ j ∈ Finset.range n, (S (j + 1) - R (j + 1)) * (a j - a (j + 1)) := by
        intro n
        induction n with
        | zero => simp; ring
        | succ k ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
          ring
      have hdiff : ∑ j ∈ Finset.range (p + 2), (S (j + 1) - S j) * a j -
          ∑ j ∈ Finset.range (p + 2), (R (j + 1) - R j) * a j =
          ∑ j ∈ Finset.range (p + 2), ((S (j + 1) - S j) - (R (j + 1) - R j)) * a j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have hspec := hid (p + 1)
      rw [hEq, sub_self, zero_mul, hR0, hS0, sub_self, zero_mul, sub_zero, zero_add] at hspec
      have hnonneg : 0 ≤ ∑ j ∈ Finset.range (p + 1),
          (S (j + 1) - R (j + 1)) * (a j - a (j + 1)) := by
        refine Finset.sum_nonneg fun j hj => ?_
        rw [Finset.mem_range] at hj
        have h1 : 0 ≤ S (j + 1) - R (j + 1) := sub_nonneg.mpr (hle (j + 1) (by omega))
        have h2 : 0 ≤ a j - a (j + 1) := sub_nonneg.mpr (hdec j (by omega))
        exact mul_nonneg h1 h2
      linarith

end SharpOperatorGap
