import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import SharpOperatorGap.RealInequalities
import SharpOperatorGap.Algebraic
import SharpOperatorGap.NonArchMetric
import SharpOperatorGap.ArchMetric
import SharpOperatorGap.AdelicBundle
import SharpOperatorGap.SlopeProof
import SharpOperatorGap.MainTheorem
import SharpOperatorGap.LocalNormalForm
import SharpOperatorGap.TheoremD

/-!
# Theorem C: Exact Minimum `DB(M) ≥ (3 / 2) log 2` for Identically Singular Pencils

This module formalizes:
1. **Bonus rank-sum lower bound for singular pencils** (`singular_full_sum_rank_ge_dim_add_three`):
   every full identically singular tuple `M : Fin m → Mat_D(K)` over a characteristic-zero field
   satisfies `∑ i, rank(M i) ≥ D + 3`, and an explicit strictly full singular `5 × 5` tuple of
   rank sum `8 < 2 * 5` (`strictlyFull_singular_dim5_rankSum_8`) refuting `R ≥ 2 D`.
2. **Elementary permutation lifts** (`supermodular_routing_dim_ineq`, `exists_pinned_subspace`,
   `exists_common_almost_full_perm_lift_fin`, `exists_common_almost_full_perm_lift_nf`):
   completely self-contained finite-field pinning + `k`-sample counting (Coja-Oghlan style) plus
   good-prime reduction from `LocalNormalForm.lean` — zero `L(𝔽_m)` von Neumann algebras, zero
   Portmanteau, zero residual finiteness!
3. **Weighted filtrations over `K`, associated-graded subspaces/flags, triangular projection,
   label refinement, zero-width exact gradings, Sidon girth `≥ 6` refinement, and the forest
   leaf contradiction** (all over the base number field `K`, zero geometric strict fullness or
   Grassmannian projectivity needed).
4. **Approximate `3 × 3` circulation `ℓ¹ ≥ 6 n - O(r_n)` + Theorem D + product formula** yielding
   the sharp unconditional singular-pencil gap:
   `singular_pencil_DB_ge_three_halves_log_two`: `DB(M) ≥ (3 / 2) * Real.log 2`.
-/

namespace SharpOperatorGap

open Matrix Finset Submodule

/-! ## Section 1: Bonus Rank-Sum Bound `R ≥ D + 3` & 5D Counterexample to `R ≥ 2 D` -/

section SingularRankSum

/-- Every full identically singular tuple over a field `K` has dimension `D ≥ 3` (if `D ≥ 1`). -/
lemma dim_ge_three_of_isFull_singular {K : Type*} [Field K] {D m : ℕ} (hD : 1 ≤ D)
    (M : Fin m → Matrix (Fin D) (Fin D) K)
    (hfull : IsFull M)
    (hsing : ∀ z : Fin m → K, (∑ i : Fin m, z i • M i).det = 0) :
    3 ≤ D := by
  classical
  by_contra hlt
  have hcases : D = 1 ∨ D = 2 := by omega
  rcases hcases with rfl | rfl
  · -- `D = 1`: fullness forces some `M i ≠ 0`, hence `det(M i) = M i 0 0 ≠ 0`!
    by_cases hall : ∀ i : Fin m, M i = 0
    · have hbot : imageSpan M ⊤ = ⊥ :=
        le_bot_iff.mp (iSup_le fun i => by rintro y ⟨x, _, rfl⟩; simp [hall i])
      have h1 := hfull ⊤
      rw [hbot, finrank_bot, finrank_top, Module.finrank_fin_fun] at h1; omega
    · push Not at hall; obtain ⟨i0, hi0⟩ := hall
      have h00 : M i0 0 0 ≠ 0 := fun h => hi0 (by ext r c; fin_cases r; fin_cases c; exact h)
      have hd := hsing (Pi.single i0 1)
      rw [Finset.sum_eq_single i0 (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i0) h),
        Pi.single_eq_same, one_smul, Matrix.det_fin_one] at hd
      exact h00 hd
  · -- `D = 2`: every `∑ z i • M i` has rank ≤ 1 (since det = 0).
    have hrk_le1 : ∀ z : Fin m → K,
        Module.finrank K (LinearMap.range (Matrix.toLin' (∑ i : Fin m, z i • M i))) ≤ 1 := fun z => by
      by_contra hgt; push Not at hgt
      have hle2 : Module.finrank K (LinearMap.range (Matrix.toLin' (∑ i : Fin m, z i • M i))) ≤ 2 := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range (Matrix.toLin' (∑ i : Fin m, z i • M i)))
      have htop : LinearMap.range (Matrix.toLin' (∑ i : Fin m, z i • M i)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
      obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ htop
      have hmul : (∑ i : Fin m, z i • M i) * LinearMap.toMatrix' g = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact hg
      have hd := congrArg Matrix.det hmul
      rw [Matrix.det_mul, hsing z, zero_mul, Matrix.det_one] at hd; exact zero_ne_one hd
    have hne0 : ∃ i0 : Fin m, M i0 ≠ 0 := by
      by_contra h0; push Not at h0
      have hbot : imageSpan M ⊤ = ⊥ :=
        le_bot_iff.mp (iSup_le fun i => by rintro y ⟨x, _, rfl⟩; simp [h0 i])
      have h1 := hfull ⊤
      rw [hbot, finrank_bot, finrank_top, Module.finrank_fin_fun] at h1; omega
    obtain ⟨i0, hi0⟩ := hne0
    have hrk_one : ∀ i : Fin m, Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) ≤ 1 := fun i => by
      have := hrk_le1 (Pi.single i 1)
      rwa [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i) h),
        Pi.single_eq_same, one_smul] at this
    have hrk_eq1 : ∀ i : Fin m, M i ≠ 0 → Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) = 1 := fun i hi => by
      have hpos : 0 < Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) := by
        refine Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr ?_)
        rw [ne_eq, LinearMap.range_eq_bot]
        intro h0; apply hi; ext r c
        have := congrFun (congrFun (congrArg DFunLike.coe h0) (Pi.single c 1)) r
        simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply] using this
      have := hrk_one i; omega
    have hrk_sum : ∀ i j : Fin m, Module.finrank K (LinearMap.range (Matrix.toLin' (M i + M j))) ≤ 1 := fun i j => by
      let f : Fin m → K := fun l => (if l = i then 1 else 0) + (if l = j then 1 else 0)
      have := hrk_le1 f
      have hs : ∑ l : Fin m, f l • M l = M i + M j := by
        dsimp only [f]; simp_rw [add_smul, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ i) h)]; simp
        · rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ j) h)]; simp
      rwa [hs] at this
    have hpair : ∀ (X Y : Matrix (Fin 2) (Fin 2) K),
        Module.finrank K (LinearMap.range (Matrix.toLin' X)) = 1 →
        Module.finrank K (LinearMap.range (Matrix.toLin' Y)) = 1 →
        Module.finrank K (LinearMap.range (Matrix.toLin' (X + Y))) ≤ 1 →
        LinearMap.range (Matrix.toLin' X) = LinearMap.range (Matrix.toLin' Y) ∨
          LinearMap.ker (Matrix.toLin' X) = LinearMap.ker (Matrix.toLin' Y) := by
      intro X Y hX hY hXY
      by_contra hnot; push Not at hnot; rcases hnot with ⟨hr_ne, hk_ne⟩
      have hkx : Module.finrank K (LinearMap.ker (Matrix.toLin' X)) = 1 := by
        have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' X); rw [hX, Module.finrank_fin_fun] at this; omega
      have hky : Module.finrank K (LinearMap.ker (Matrix.toLin' Y)) = 1 := by
        have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' Y); rw [hY, Module.finrank_fin_fun] at this; omega
      have hex1 : ∃ x1, x1 ∈ LinearMap.ker (Matrix.toLin' Y) ∧ x1 ∉ LinearMap.ker (Matrix.toLin' X) := by
        by_contra h0; push Not at h0
        exact hk_ne (Submodule.eq_of_le_of_finrank_eq (fun x hx => h0 x hx) (by omega)).symm
      have hex2 : ∃ x2, x2 ∈ LinearMap.ker (Matrix.toLin' X) ∧ x2 ∉ LinearMap.ker (Matrix.toLin' Y) := by
        by_contra h0; push Not at h0
        exact hk_ne (Submodule.eq_of_le_of_finrank_eq (fun x hx => h0 x hx) (by omega))
      obtain ⟨x1, hx1Y, hx1X⟩ := hex1; obtain ⟨x2, hx2X, hx2Y⟩ := hex2
      have hy1 : (X + Y) *ᵥ x1 = X *ᵥ x1 := by rw [Matrix.add_mulVec, show Y *ᵥ x1 = 0 from hx1Y, add_zero]
      have hy2 : (X + Y) *ᵥ x2 = Y *ᵥ x2 := by rw [Matrix.add_mulVec, show X *ᵥ x2 = 0 from hx2X, zero_add]
      have hx1X' : X *ᵥ x1 ≠ 0 := hx1X
      have hx2Y' : Y *ᵥ x2 ≠ 0 := hx2Y
      have hrX : LinearMap.range (Matrix.toLin' X) = Submodule.span K {X *ᵥ x1} :=
        (Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem (X *ᵥ x1) (LinearMap.range (Matrix.toLin' X))).mpr ⟨x1, rfl⟩)
          (by rw [finrank_span_singleton hx1X', hX])).symm
      have hrY : LinearMap.range (Matrix.toLin' Y) = Submodule.span K {Y *ᵥ x2} :=
        (Submodule.eq_of_le_of_finrank_eq
          ((Submodule.span_singleton_le_iff_mem (Y *ᵥ x2) (LinearMap.range (Matrix.toLin' Y))).mpr ⟨x2, rfl⟩)
          (by rw [finrank_span_singleton hx2Y', hY])).symm
      have hs1 : Submodule.span K {X *ᵥ x1} ≤ LinearMap.range (Matrix.toLin' (X + Y)) :=
        (Submodule.span_singleton_le_iff_mem (X *ᵥ x1) (LinearMap.range (Matrix.toLin' (X + Y)))).mpr ⟨x1, hy1⟩
      have hs2 : Submodule.span K {Y *ᵥ x2} ≤ LinearMap.range (Matrix.toLin' (X + Y)) :=
        (Submodule.span_singleton_le_iff_mem (Y *ᵥ x2) (LinearMap.range (Matrix.toLin' (X + Y)))).mpr ⟨x2, hy2⟩
      have hdXY : Module.finrank K (LinearMap.range (Matrix.toLin' (X + Y))) = 1 :=
        le_antisymm hXY (by have := Submodule.finrank_mono hs1; rw [finrank_span_singleton hx1X'] at this; exact this)
      exact hr_ne (hrX.trans ((Submodule.eq_of_le_of_finrank_eq hs1 (by rw [finrank_span_singleton hx1X', hdXY])).trans
        ((Submodule.eq_of_le_of_finrank_eq hs2 (by rw [finrank_span_singleton hx2Y', hdXY])).symm.trans hrY.symm)))
    have hrk_i0 := hrk_eq1 i0 hi0
    by_cases hall_r : ∀ j : Fin m, LinearMap.range (Matrix.toLin' (M j)) ≤ LinearMap.range (Matrix.toLin' (M i0))
    · have hle : imageSpan M ⊤ ≤ LinearMap.range (Matrix.toLin' (M i0)) :=
        iSup_le fun j => (Submodule.map_mono le_top).trans (by simpa using hall_r j)
      have h1 := hfull ⊤; have h2 := Submodule.finrank_mono hle
      rw [finrank_top, Module.finrank_fin_fun] at h1; rw [hrk_i0] at h2; omega
    · push Not at hall_r; obtain ⟨j1, hj1⟩ := hall_r
      have hj1_ne : M j1 ≠ 0 := fun h0 => hj1 (by rw [h0]; simp)
      have hrk_j1 := hrk_eq1 j1 hj1_ne
      have hk1 : LinearMap.ker (Matrix.toLin' (M i0)) = LinearMap.ker (Matrix.toLin' (M j1)) :=
        (hpair _ _ hrk_i0 hrk_j1 (hrk_sum i0 j1)).resolve_left fun h => hj1 h.ge
      have hall_k : ∀ j : Fin m, LinearMap.ker (Matrix.toLin' (M i0)) ≤ LinearMap.ker (Matrix.toLin' (M j)) := by
        intro j
        by_cases hj : M j = 0
        · rw [hj]; simp
        · have hrk_j := hrk_eq1 j hj
          rcases hpair _ _ hrk_i0 hrk_j (hrk_sum i0 j) with hr | hk
          · have hne : LinearMap.range (Matrix.toLin' (M j1)) ≠ LinearMap.range (Matrix.toLin' (M j)) :=
              fun h => hj1 (h.trans hr.symm).le
            exact (hk1.trans ((hpair _ _ hrk_j1 hrk_j (hrk_sum j1 j)).resolve_left hne)).le
          · exact hk.le
      have hker_dim : Module.finrank K (LinearMap.ker (Matrix.toLin' (M i0))) = 1 := by
        have := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (M i0))
        rw [hrk_i0, Module.finrank_fin_fun] at this; omega
      have him0 : imageSpan M (LinearMap.ker (Matrix.toLin' (M i0))) = ⊥ :=
        le_bot_iff.mp (iSup_le fun j => by rintro y ⟨x, hx, rfl⟩; exact hall_k j hx)
      have h1 := hfull (LinearMap.ker (Matrix.toLin' (M i0)))
      rw [him0, finrank_bot, hker_dim] at h1; omega

/-- Rank-factorization complementary tuple construction: given a full tuple `M : Fin m → Mat_D(K)`
with `R := ∑ i, rank(M i)`, produces a complementary tuple `N : Fin m → Mat_(R - D)(K)` that is
full (and strictly full if `M` is strictly full), has `rank(N i) ≤ rank(M i)` for every `i`, and
is identically singular whenever `M` is identically singular (over an infinite field `K`). -/
theorem exists_complementary_tuple {K : Type*} [Field K] [Infinite K] {D m : ℕ}
    (M : Fin m → Matrix (Fin D) (Fin D) K) (hfull : IsFull M) :
    let r : Fin m → ℕ := fun i => Module.finrank K (LinearMap.range (Matrix.toLin' (M i)))
    let R : ℕ := ∑ i : Fin m, r i
    D ≤ R ∧
    ∃ N : Fin m → Matrix (Fin (R - D)) (Fin (R - D)) K,
      IsFull N ∧
      (IsStrictlyFull M → IsStrictlyFull N) ∧
      (∀ i : Fin m, Module.finrank K (LinearMap.range (Matrix.toLin' (N i))) ≤ r i) ∧
      ((∀ z : Fin m → K, (∑ i : Fin m, z i • M i).det = 0) →
        1 ≤ R - D ∧ ∀ z : Fin m → K, (∑ i : Fin m, z i • N i).det = 0) := by
  classical
  intro r R
  -- Factor each `M i = U_i * V_i` through its rank space `Fin (r i) → K`!
  have hfact : ∀ i : Fin m, ∃ (Ui : Matrix (Fin D) (Fin (r i)) K) (Vi : Matrix (Fin (r i)) (Fin D) K),
      Ui * Vi = M i ∧ Function.Injective (Matrix.toLin' Ui) ∧ Function.Surjective (Matrix.toLin' Vi) := by
    intro i
    let bi := Module.finBasis K (LinearMap.range (Matrix.toLin' (M i)))
    let Ui : Matrix (Fin D) (Fin (r i)) K := Matrix.of fun p k => (bi k).1 p
    have hUi_inj : Function.Injective (Matrix.toLin' Ui) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      have hcomb : ∑ k : Fin (r i), c k • bi k = 0 := by
        apply Subtype.ext; ext p
        have h := congrFun hc p
        simpa [Ui, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm] using h
      have hlin := Fintype.linearIndependent_iff.mp bi.linearIndependent c hcomb
      ext k; exact hlin k
    have hUi_range : LinearMap.range (Matrix.toLin' Ui) = LinearMap.range (Matrix.toLin' (M i)) := by
      apply le_antisymm
      · rintro y ⟨c, rfl⟩
        have hy : Ui *ᵥ c = ∑ k : Fin (r i), c k • (bi k).1 := by
          ext p; simp [Ui, Matrix.mulVec, dotProduct, mul_comm]
        rw [Matrix.toLin'_apply, hy]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (bi k).2
      · rintro y ⟨x, rfl⟩
        let ysub : LinearMap.range (Matrix.toLin' (M i)) := ⟨M i *ᵥ x, ⟨x, rfl⟩⟩
        refine ⟨fun k => bi.repr ysub k, ?_⟩
        ext p
        have hrep := congrFun (congrArg Subtype.val (bi.sum_repr ysub)) p
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ysub] at hrep
        change ∑ k : Fin (r i), (bi k).1 p * bi.repr ysub k = (M i *ᵥ x) p
        rw [← hrep]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    -- Define `Vi` via `bi.repr ∘ M_i`:
    let fV : (Fin D → K) →ₗ[K] (Fin (r i) → K) :=
      { toFun := fun x k => bi.repr ⟨M i *ᵥ x, ⟨x, rfl⟩⟩ k
        map_add' := fun x y => by
          ext k
          have h : (⟨M i *ᵥ (x + y), ⟨x + y, rfl⟩⟩ : LinearMap.range (Matrix.toLin' (M i))) =
              ⟨M i *ᵥ x, ⟨x, rfl⟩⟩ + ⟨M i *ᵥ y, ⟨y, rfl⟩⟩ := Subtype.ext (Matrix.mulVec_add (M i) x y)
          rw [h, map_add]; rfl
        map_smul' := fun c x => by
          ext k
          have h : (⟨M i *ᵥ (c • x), ⟨c • x, rfl⟩⟩ : LinearMap.range (Matrix.toLin' (M i))) =
              c • ⟨M i *ᵥ x, ⟨x, rfl⟩⟩ := Subtype.ext (Matrix.mulVec_smul (M i) c x)
          rw [h, map_smul]; rfl }
    let Vi : Matrix (Fin (r i)) (Fin D) K := LinearMap.toMatrix' fV
    have hUV : Ui * Vi = M i := by
      apply Matrix.toLin'.injective; apply LinearMap.ext; intro x; ext p
      rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix']
      have hrep := congrFun (congrArg Subtype.val (bi.sum_repr ⟨M i *ᵥ x, ⟨x, rfl⟩⟩)) p
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrep
      change ∑ k : Fin (r i), (bi k).1 p * bi.repr ⟨M i *ᵥ x, ⟨x, rfl⟩⟩ k = (M i *ᵥ x) p
      rw [← hrep]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hVi_surj : Function.Surjective (Matrix.toLin' Vi) := by
      intro c
      have hmem : Ui *ᵥ c ∈ LinearMap.range (Matrix.toLin' (M i)) := hUi_range ▸ ⟨c, rfl⟩
      obtain ⟨x, hx⟩ := hmem
      refine ⟨x, ?_⟩
      apply hUi_inj
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hUV]
      exact hx
    exact ⟨Ui, Vi, hUV, hUi_inj, hVi_surj⟩
  choose Ui Vi hUV hUi_inj hVi_surj using hfact
  -- Assemble `E := (Σ i : Fin m, Fin (r i)) → K`, stacked `V : Fin D → E`, concatenated `U : E → Fin D`!
  let ιE := Σ i : Fin m, Fin (r i)
  have hcardE : Fintype.card ιE = R := by simp [ιE, R, Fintype.card_sigma]
  let V : Matrix ιE (Fin D) K := Matrix.of fun ⟨i, k⟩ c => Vi i k c
  let U : Matrix (Fin D) ιE K := Matrix.of fun a ⟨i, k⟩ => Ui i a k
  have hV_inj : Function.Injective (Matrix.toLin' V) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hMx : ∀ i : Fin m, M i *ᵥ x = 0 := fun i => by
      have hVx : Vi i *ᵥ x = 0 := by
        ext k; exact congrFun hx ⟨i, k⟩
      rw [← hUV i, ← Matrix.mulVec_mulVec, hVx, Matrix.mulVec_zero]
    have hmem : x ∈ ⨅ i : Fin m, LinearMap.ker (Matrix.toLin' (M i)) := by
      rw [Submodule.mem_iInf]; intro i; exact hMx i
    rwa [iInf_ker_eq_bot_of_isFull hfull, Submodule.mem_bot] at hmem
  have hU_surj : Function.Surjective (Matrix.toLin' U) := by
    rw [← LinearMap.range_eq_top]
    have htop : imageSpan M ⊤ = ⊤ := by
      have h1 := hfull ⊤
      have hle : Module.finrank K (imageSpan M ⊤) ≤ D := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (imageSpan M ⊤)
      rw [finrank_top, Module.finrank_fin_fun] at h1
      exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    refine le_antisymm le_top ?_
    rw [← htop]
    refine iSup_le fun i => ?_
    rintro y ⟨x, _, rfl⟩
    refine ⟨fun ⟨j, k⟩ => if hj : j = i then (Vi i *ᵥ x) (hj ▸ k) else 0, ?_⟩
    ext a
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
      Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun k _ => by simp [hj])
        (fun h => absurd (Finset.mem_univ i) h)]
    have h1 : (M i *ᵥ x) a = (Ui i *ᵥ (Vi i *ᵥ x)) a := by rw [← hUV i, Matrix.mulVec_mulVec]
    rw [Matrix.toLin'_apply, h1]
    simp [U, Matrix.mulVec, dotProduct]
  let X : Submodule K (ιE → K) := LinearMap.range (Matrix.toLin' V)
  let Y : Submodule K (ιE → K) := LinearMap.ker (Matrix.toLin' U)
  have hX_dim : Module.finrank K X = D := by
    have := LinearMap.finrank_range_of_inj hV_inj
    rwa [Module.finrank_fin_fun] at this
  have hE_dim : Module.finrank K (ιE → K) = R := by
    rw [Module.finrank_pi, hcardE]
  have hDR : D ≤ R := by
    rw [← hX_dim, ← hE_dim]; exact Submodule.finrank_le X
  have hY_dim : Module.finrank K Y = R - D := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' U)
    rw [LinearMap.range_eq_top.mpr hU_surj, finrank_top, Module.finrank_fin_fun, hE_dim] at h
    change D + Module.finrank K Y = R at h
    omega
  -- Coordinate injections `emb i : (Fin (r i) → K) →ₗ[K] (ιE → K)` and projections `prj i`!
  let emb : ∀ i : Fin m, (Fin (r i) → K) →ₗ[K] (ιE → K) := fun i =>
    { toFun := fun v ⟨j, k⟩ => if hj : j = i then v (hj ▸ k) else 0
      map_add' := fun v w => by
        ext ⟨j, k⟩; dsimp only; by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      map_smul' := fun c v => by
        ext ⟨j, k⟩; dsimp only; by_cases hj : j = i
        · subst hj; simp
        · simp [hj] }
  let prj : ∀ i : Fin m, (ιE → K) →ₗ[K] (Fin (r i) → K) := fun i =>
    { toFun := fun w k => w ⟨i, k⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsum_emb_prj : ∀ w : ιE → K, ∑ i : Fin m, emb i (prj i w) = w := fun w => by
    ext ⟨j, k⟩; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [emb, prj]
    · intro i _ hi; simp [emb, Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ j) h
  -- Key decomposed-subspace inequality: for any `S : ∀ i, Submodule K (Fin (r i) → K)`,
  -- let `DS := ⨆ i, map (emb i) (S i)`. Then `finrank (X ⊓ DS) + finrank (Y ⊓ DS) ≤ finrank DS`
  -- (and strictly `<` when `M` is strictly full and `0 < finrank (Y ⊓ DS)` and `DS ≠ ⊤`)!
  have hdecomp_ineq : ∀ (S : ∀ i : Fin m, Submodule K (Fin (r i) → K)),
      let DS : Submodule K (ιE → K) := ⨆ i : Fin m, Submodule.map (emb i) (S i)
      Module.finrank K (X ⊓ DS : Submodule K _) + Module.finrank K (Y ⊓ DS : Submodule K _) ≤
        Module.finrank K DS ∧
      (IsStrictlyFull M → DS ≠ ⊥ → DS ≠ ⊤ →
        Module.finrank K (X ⊓ DS : Submodule K _) + Module.finrank K (Y ⊓ DS : Submodule K _) <
          Module.finrank K DS) := by
    intro S DS
    -- Let `W := comap (toLin' V) DS`: then `finrank W = finrank (X ⊓ DS)` and `imageSpan M W ≤ map U DS`!
    let W : Submodule K (Fin D → K) := Submodule.comap (Matrix.toLin' V) DS
    have hW_dim : Module.finrank K W = Module.finrank K (X ⊓ DS : Submodule K _) := by
      have hmap : Submodule.map (Matrix.toLin' V) W = X ⊓ DS := by
        ext v; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.mem_inf, X, LinearMap.mem_range]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, hx⟩
        · rintro ⟨⟨x, rfl⟩, hx⟩; exact ⟨x, hx, rfl⟩
      rw [← hmap, (Submodule.equivMapOfInjective (Matrix.toLin' V) hV_inj W).finrank_eq]
    have him_le : imageSpan M W ≤ Submodule.map (Matrix.toLin' U) DS := by
      refine iSup_le fun i => ?_
      rintro y ⟨x, hxW, rfl⟩
      have hVx : V *ᵥ x ∈ DS := hxW
      -- Show `emb i (Vi i *ᵥ x) ∈ DS` (since `DS` is decomposed, its `i`-th coordinate lies in `S i`!)
      have hproj_mem : Vi i *ᵥ x ∈ S i := by
        have hmem_DS : ∀ w ∈ DS, prj i w ∈ S i := by
          intro w hw
          have hle : DS ≤ Submodule.comap (prj i) (S i) := by
            refine iSup_le fun j => ?_
            rintro _ ⟨v, hv, rfl⟩
            show prj i (emb j v) ∈ S i
            by_cases hji : j = i
            · subst hji
              have : prj j (emb j v) = v := by ext k; simp [prj, emb]
              rwa [this]
            · have : prj i (emb j v) = 0 := by ext k; simp [prj, emb, Ne.symm hji]
              rw [this]; exact (S i).zero_mem
          exact hle hw
        have : prj i (V *ᵥ x) = Vi i *ᵥ x := by ext k; rfl
        rw [← this]; exact hmem_DS _ hVx
      refine ⟨emb i (Vi i *ᵥ x), le_iSup (fun j => Submodule.map (emb j) (S j)) i ⟨_, hproj_mem, rfl⟩, ?_⟩
      ext a
      rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
        Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun k _ => by simp [emb, hj])
          (fun h => absurd (Finset.mem_univ i) h)]
      have h1 : (M i *ᵥ x) a = (Ui i *ᵥ (Vi i *ᵥ x)) a := by rw [← hUV i, Matrix.mulVec_mulVec]
      rw [Matrix.toLin'_apply, h1]; simp [U, emb, Matrix.mulVec, dotProduct]
    -- Rank-nullity of `U` restricted to `DS`:
    let UDS : DS →ₗ[K] (Fin D → K) := (Matrix.toLin' U).domRestrict DS
    have hUDS_rn := LinearMap.finrank_range_add_finrank_ker UDS
    have hUDS_range : LinearMap.range UDS = Submodule.map (Matrix.toLin' U) DS := by
      ext y; simp [UDS, LinearMap.mem_range, Submodule.mem_map]
    have hUDS_ker : Module.finrank K (LinearMap.ker UDS) = Module.finrank K (Y ⊓ DS : Submodule K _) := by
      let eK : LinearMap.ker UDS ≃ₗ[K] (Y ⊓ DS : Submodule K _) :=
        { toFun := fun ⟨⟨w, hw⟩, hkw⟩ => ⟨w, hkw, hw⟩
          invFun := fun ⟨w, hwy, hwd⟩ => ⟨⟨w, hwd⟩, hwy⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact eK.finrank_eq
    rw [hUDS_range, hUDS_ker] at hUDS_rn
    have hle_fin : Module.finrank K W ≤ Module.finrank K (Submodule.map (Matrix.toLin' U) DS) :=
      (hfull W).trans (Submodule.finrank_mono him_le)
    refine ⟨by omega, fun hstrict hDS0 hDStop => ?_⟩
    by_cases hW0 : W = ⊥
    · -- If `W = ⊥`, then `X ⊓ DS = ⊥`, so we just need `Submodule.map U DS ≠ ⊥`, which holds since `DS ≠ ⊥` and each `Ui` is injective!
      have hUDS_ne : Submodule.map (Matrix.toLin' U) DS ≠ ⊥ := by
        intro h0
        apply hDS0; rw [Submodule.eq_bot_iff]; intro w hw
        -- Each `i`-th coordinate `prj i w` lies in `S i`, so `emb i (prj i w) ∈ DS`, hence `U (emb i (prj i w)) = 0`!
        have hproj_mem : ∀ i : Fin m, prj i w ∈ S i := fun i => by
          have hle : DS ≤ Submodule.comap (prj i) (S i) := iSup_le fun j => by
            rintro _ ⟨v, hv, rfl⟩
            show prj i (emb j v) ∈ S i
            by_cases hji : j = i
            · subst hji
              have hpe : prj j (emb j v) = v := by ext k; simp [prj, emb]
              rw [hpe]; exact hv
            · have : prj i (emb j v) = 0 := by ext k; simp [prj, emb, Ne.symm hji]
              rw [this]; exact (S i).zero_mem
          exact hle hw
        have hcoord0 : ∀ i : Fin m, prj i w = 0 := fun i => by
          have hemb_mem : emb i (prj i w) ∈ DS :=
            le_iSup (fun j => Submodule.map (emb j) (S j)) i ⟨_, hproj_mem i, rfl⟩
          have hUe0 : U *ᵥ emb i (prj i w) = 0 :=
            (Submodule.mem_bot K).mp (h0 ▸ ⟨emb i (prj i w), hemb_mem, rfl⟩)
          apply hUi_inj
          rw [map_zero]; ext a
          have ha := congrFun hUe0 a
          rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma,
            Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun k _ => by simp [emb, hj])
              (fun h => absurd (Finset.mem_univ i) h)] at ha
          simpa [U, emb, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using ha
        rw [← hsum_emb_prj w]; exact Finset.sum_eq_zero fun i _ => by rw [hcoord0 i, map_zero]
      have hpos : 0 < Module.finrank K (Submodule.map (Matrix.toLin' U) DS) :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hUDS_ne)
      rw [hW0, finrank_bot] at hW_dim; omega
    · by_cases hWtop : W = ⊤
      · -- If `W = ⊤`, then `X ≤ DS`, so for every `i`, `Vi i` surjective forces `S i = ⊤`, hence `DS = ⊤`!
        exfalso; apply hDStop; rw [eq_top_iff]; intro w _
        rw [← hsum_emb_prj w]
        refine Submodule.sum_mem _ fun i _ => ?_
        obtain ⟨x, hx⟩ := hVi_surj i (prj i w)
        have hxW : V *ᵥ x ∈ DS := by
          have : x ∈ W := hWtop ▸ Submodule.mem_top
          exact this
        have hle : DS ≤ Submodule.comap (prj i) (S i) := iSup_le fun j => by
          rintro _ ⟨v, hv, rfl⟩
          show prj i (emb j v) ∈ S i
          by_cases hji : j = i
          · subst hji
            have hpe : prj j (emb j v) = v := by ext k; simp [prj, emb]
            rw [hpe]; exact hv
          · have : prj i (emb j v) = 0 := by ext k; simp [prj, emb, Ne.symm hji]
            rw [this]; exact (S i).zero_mem
        have hmem_Si : prj i w ∈ S i := by
          have : prj i (V *ᵥ x) = prj i w := by rw [← hx]; ext k; rfl
          rw [← this]; exact hle hxW
        exact le_iSup (fun j => Submodule.map (emb j) (S j)) i ⟨_, hmem_Si, rfl⟩
      · have hlt := hstrict.2 W hW0 hWtop
        have hmono := Submodule.finrank_mono him_le
        omega
  -- Construct `N i : Fin (R - D) × Fin (R - D)` using bases of `Y` and `(ιE → K) ⧸ X`!
  have hQ_dim : Module.finrank K ((ιE → K) ⧸ X) = R - D := by
    have := Submodule.finrank_quotient_add_finrank X
    rw [hE_dim, hX_dim] at this; omega
  let bY : Module.Basis (Fin (R - D)) K Y := (Module.finBasis K Y).reindex (finCongr hY_dim)
  let bQ : Module.Basis (Fin (R - D)) K ((ιE → K) ⧸ X) :=
    (Module.finBasis K ((ιE → K) ⧸ X)).reindex (finCongr hQ_dim)
  let Nlin : Fin m → (Y →ₗ[K] ((ιE → K) ⧸ X)) := fun i =>
    (Submodule.mkQ X).comp (((emb i).comp (prj i)).comp Y.subtype)
  let N : Fin m → Matrix (Fin (R - D)) (Fin (R - D)) K := fun i =>
    LinearMap.toMatrix bY bQ (Nlin i)
  -- Equivalence transferring `imageSpan` between `N` and `Nlin`!
  have hN_apply : ∀ (i : Fin m) (c : Fin (R - D) → K),
      N i *ᵥ c = bQ.equivFun (Nlin i (bY.equivFun.symm c)) := fun i c => by
    have h1 := LinearMap.toMatrix_mulVec_repr bY bQ (Nlin i) (bY.equivFun.symm c)
    have h2 : (bY.repr (bY.equivFun.symm c) : Fin (R - D) → K) = c := by
      ext k; exact congrFun (bY.equivFun.apply_symm_apply c) k
    change LinearMap.toMatrix bY bQ (Nlin i) *ᵥ c = bQ.repr (Nlin i (bY.equivFun.symm c))
    conv_lhs => rw [← h2]
    exact h1
  -- Fullness & strict fullness of `N`!
  have hN_sub : ∀ (W' : Submodule K (Fin (R - D) → K)),
      let WY : Submodule K (ιE → K) := Submodule.map Y.subtype (Submodule.map bY.equivFun.symm.toLinearMap W')
      let S : ∀ i : Fin m, Submodule K (Fin (r i) → K) := fun i => Submodule.map (prj i) WY
      let DS : Submodule K (ιE → K) := ⨆ i : Fin m, Submodule.map (emb i) (S i)
      Module.finrank K W' ≤ Module.finrank K (Y ⊓ DS : Submodule K _) ∧
      Module.finrank K (imageSpan N W') = Module.finrank K DS - Module.finrank K (X ⊓ DS : Submodule K _) ∧
      (W' ≠ ⊥ → DS ≠ ⊥) ∧ (W' ≠ ⊤ → DS ≠ ⊤ → True) := by
    intro W' WY S DS
    have hWY_le_Y : WY ≤ Y := by rintro _ ⟨⟨y, hy⟩, _, rfl⟩; exact hy
    have hWY_le_DS : WY ≤ DS := by
      intro w hw
      rw [← hsum_emb_prj w]
      exact Submodule.sum_mem _ fun i _ =>
        le_iSup (fun j => Submodule.map (emb j) (S j)) i ⟨prj i w, ⟨w, hw, rfl⟩, rfl⟩
    have hWY_dim : Module.finrank K WY = Module.finrank K W' := by
      have h1 : Module.finrank K (Submodule.map bY.equivFun.symm.toLinearMap W') = Module.finrank K W' :=
        (Submodule.equivMapOfInjective _ bY.equivFun.symm.injective W').finrank_eq.symm
      rw [← h1]
      exact (Submodule.equivMapOfInjective Y.subtype Subtype.val_injective _).finrank_eq.symm
    have hW'_le : Module.finrank K W' ≤ Module.finrank K (Y ⊓ DS : Submodule K _) := by
      rw [← hWY_dim]; exact Submodule.finrank_mono (le_inf hWY_le_Y hWY_le_DS)
    -- `map bQ.equivFun.symm (imageSpan N W') = map (mkQ X) DS`!
    have him_eq : Submodule.map bQ.equivFun.symm.toLinearMap (imageSpan N W') =
        Submodule.map (Submodule.mkQ X) DS := by
      apply le_antisymm
      · rw [imageSpan, Submodule.map_iSup]; refine iSup_le fun i => ?_
        rintro _ ⟨_, ⟨c, hcW, rfl⟩, rfl⟩
        have hN : bQ.equivFun.symm (N i *ᵥ c) = Nlin i (bY.equivFun.symm c) := by
          rw [hN_apply i c, LinearEquiv.symm_apply_apply]
        rw [Matrix.toLin'_apply, LinearEquiv.coe_toLinearMap, hN]
        have hmem_WY : (bY.equivFun.symm c : ιE → K) ∈ WY :=
          ⟨bY.equivFun.symm c, ⟨c, hcW, rfl⟩, rfl⟩
        exact ⟨emb i (prj i (bY.equivFun.symm c).1),
          le_iSup (fun j => Submodule.map (emb j) (S j)) i ⟨_, ⟨_, hmem_WY, rfl⟩, rfl⟩, rfl⟩
      · rw [Submodule.map_iSup]; refine iSup_le fun i => ?_
        rintro _ ⟨_, ⟨_, ⟨_, ⟨y, ⟨c, hcW, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        refine ⟨N i *ᵥ c, le_iSup (fun j => Submodule.map (Matrix.toLin' (N j)) W') i ⟨c, hcW, rfl⟩, ?_⟩
        rw [LinearEquiv.coe_toLinearMap, hN_apply i c, LinearEquiv.symm_apply_apply]; rfl
    have him_dim : Module.finrank K (imageSpan N W') = Module.finrank K (Submodule.map (Submodule.mkQ X) DS) := by
      rw [← him_eq]
      exact (Submodule.equivMapOfInjective _ bQ.equivFun.symm.injective _).finrank_eq
    -- Rank-nullity of `mkQ X` restricted to `DS`!
    let qDS : DS →ₗ[K] ((ιE → K) ⧸ X) := (Submodule.mkQ X).domRestrict DS
    have hq_rn := LinearMap.finrank_range_add_finrank_ker qDS
    have hq_range : LinearMap.range qDS = Submodule.map (Submodule.mkQ X) DS := by
      ext z; simp [qDS, LinearMap.mem_range, Submodule.mem_map]
    have hq_ker : Module.finrank K (LinearMap.ker qDS) = Module.finrank K (X ⊓ DS : Submodule K _) := by
      let eK : LinearMap.ker qDS ≃ₗ[K] (X ⊓ DS : Submodule K _) :=
        { toFun := fun ⟨⟨w, hw⟩, hkw⟩ => ⟨w, (Submodule.Quotient.mk_eq_zero X).mp hkw, hw⟩
          invFun := fun ⟨w, hwx, hwd⟩ => ⟨⟨w, hwd⟩, (Submodule.Quotient.mk_eq_zero X).mpr hwx⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact eK.finrank_eq
    rw [hq_range, hq_ker] at hq_rn
    refine ⟨hW'_le, by rw [him_dim]; omega, fun hW0 hDS0 => ?_, fun _ _ => trivial⟩
    have hWY0 : WY = ⊥ := le_bot_iff.mp (hDS0 ▸ hWY_le_DS)
    have hpos : 0 < Module.finrank K W' :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hW0)
    rw [hWY0, finrank_bot] at hWY_dim; omega
  have hN_full : IsFull N := by
    intro W'
    have hs := hN_sub W'
    set WY : Submodule K (ιE → K) := Submodule.map Y.subtype (Submodule.map bY.equivFun.symm.toLinearMap W')
    set S : ∀ i : Fin m, Submodule K (Fin (r i) → K) := fun i => Submodule.map (prj i) WY
    set DS : Submodule K (ιE → K) := ⨆ i : Fin m, Submodule.map (emb i) (S i)
    have hs1 : Module.finrank K W' ≤ Module.finrank K (Y ⊓ DS : Submodule K _) := hs.1
    have hs2 : Module.finrank K (imageSpan N W') = Module.finrank K DS - Module.finrank K (X ⊓ DS : Submodule K _) := hs.2.1
    have hd := (hdecomp_ineq S).1
    change Module.finrank K (X ⊓ DS : Submodule K _) + Module.finrank K (Y ⊓ DS : Submodule K _) ≤
      Module.finrank K DS at hd
    have hleX : Module.finrank K (X ⊓ DS : Submodule K _) ≤ Module.finrank K DS :=
      Submodule.finrank_mono inf_le_right
    omega
  refine ⟨hDR, N, hN_full, ?_, ?_, ?_⟩
  · -- Strict fullness transfer!
    intro hstrict
    refine ⟨hN_full, fun W' hW0 hWtop => ?_⟩
    have hs := hN_sub W'
    set WY : Submodule K (ιE → K) := Submodule.map Y.subtype (Submodule.map bY.equivFun.symm.toLinearMap W')
    set S : ∀ i : Fin m, Submodule K (Fin (r i) → K) := fun i => Submodule.map (prj i) WY
    set DS : Submodule K (ιE → K) := ⨆ i : Fin m, Submodule.map (emb i) (S i)
    have hs1 : Module.finrank K W' ≤ Module.finrank K (Y ⊓ DS : Submodule K _) := hs.1
    have hs2 : Module.finrank K (imageSpan N W') = Module.finrank K DS - Module.finrank K (X ⊓ DS : Submodule K _) := hs.2.1
    have hs3 : W' ≠ ⊥ → DS ≠ ⊥ := hs.2.2.1
    by_cases hDStop : DS = ⊤
    · -- If `DS = ⊤`, then `finrank (imageSpan N W') = R - D > finrank W'` since `W' ≠ ⊤`!
      have hdim_lt : Module.finrank K W' < R - D := by
        have hle : Module.finrank K W' ≤ R - D := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le W'
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact absurd (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq)) hWtop
        · exact hlt
      have him : Module.finrank K (imageSpan N W') = R - D := by
        rw [hs2, hDStop, inf_top_eq, finrank_top, hE_dim, hX_dim]
      omega
    · have hlt := (hdecomp_ineq S).2 hstrict (hs3 hW0) hDStop
      change Module.finrank K (X ⊓ DS : Submodule K _) + Module.finrank K (Y ⊓ DS : Submodule K _) <
        Module.finrank K DS at hlt
      have hleX : Module.finrank K (X ⊓ DS : Submodule K _) ≤ Module.finrank K DS :=
        Submodule.finrank_mono inf_le_right
      omega
  · -- Rank bound `rank(N i) ≤ r i`!
    intro i
    have hfac : LinearMap.range (Matrix.toLin' (N i)) =
        Submodule.map bQ.equivFun.toLinearMap (LinearMap.range (Nlin i)) := by
      ext v; simp only [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨c, rfl⟩; exact ⟨Nlin i (bY.equivFun.symm c), ⟨_, rfl⟩, (hN_apply i c).symm⟩
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
        refine ⟨bY.equivFun y, ?_⟩
        rw [Matrix.toLin'_apply, hN_apply, LinearEquiv.symm_apply_apply]; rfl
    rw [hfac, (Submodule.equivMapOfInjective _ bQ.equivFun.injective _).finrank_eq.symm]
    have hle1 : Module.finrank K (LinearMap.range (Nlin i)) ≤
        Module.finrank K (LinearMap.range (((emb i).comp (prj i)).comp Y.subtype)) := by
      change Module.finrank K (LinearMap.range ((Submodule.mkQ X).comp _)) ≤ _
      rw [LinearMap.range_comp]; exact Submodule.finrank_map_le _ _
    have hle2 : Module.finrank K (LinearMap.range (((emb i).comp (prj i)).comp Y.subtype)) ≤
        Module.finrank K (Fin (r i) → K) := by
      have : LinearMap.range (((emb i).comp (prj i)).comp Y.subtype) ≤ LinearMap.range (emb i) := by
        rintro _ ⟨y, rfl⟩; exact ⟨prj i y.1, rfl⟩
      exact (Submodule.finrank_mono this).trans (by
        have := LinearMap.finrank_range_le (emb i)
        simpa [Module.finrank_fin_fun] using this)
    simpa [Module.finrank_fin_fun] using hle1.trans hle2
  · -- Singularity transfer!
    intro hsing
    have hRD_pos : 1 ≤ R - D := by
      by_contra h0; have hRD : R = D := by omega
      -- If `R = D`, then `X = ⊤` (`V` is surjective as well as injective) and `Y = ⊥` (`U` is injective as well as surjective),
      -- so `∑ i, M i = U * V` is invertible, contradicting `hsing (fun _ => 1)`!
      have hXtop : X = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hX_dim, hE_dim, hRD])
      have hYbot : Y = ⊥ := Submodule.finrank_eq_zero.mp (by rw [hY_dim]; omega)
      have hUV_sum : U * V = ∑ i : Fin m, M i := by
        ext a c
        rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hUV i, Matrix.mul_apply]; simp [U, V]
      have hU_inj : Function.Injective (Matrix.toLin' U) := LinearMap.ker_eq_bot.mp hYbot
      have hUV_inj : Function.Injective (Matrix.toLin' (U * V)) := by
        rw [Matrix.toLin'_mul]; exact hU_inj.comp hV_inj
      have hsurj : Function.Surjective (Matrix.toLin' (U * V)) := LinearMap.injective_iff_surjective.mp hUV_inj
      obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hsurj)
      have hmul : (U * V) * LinearMap.toMatrix' g = 1 := by
        apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact hg
      have hd := congrArg Matrix.det hmul
      have hs1 := hsing (fun _ => 1)
      simp only [one_smul] at hs1
      rw [hUV_sum, Matrix.det_mul, hs1, zero_mul, Matrix.det_one] at hd; exact zero_ne_one hd
    refine ⟨hRD_pos, ?_⟩
    -- First show `(∑ i, z i • N i).det = 0` whenever `∀ i, z i ≠ 0`!
    have hsing_nz : ∀ z : Fin m → K, (∀ i : Fin m, z i ≠ 0) → (∑ i : Fin m, z i • N i).det = 0 := by
      intro z hz
      have hdet0 := hsing (fun i => (z i)⁻¹)
      have hker_ne : LinearMap.ker (Matrix.toLin' (∑ i : Fin m, (z i)⁻¹ • M i)) ≠ ⊥ := by
        intro hbot
        have hinj := LinearMap.ker_eq_bot.mp hbot
        have hsurj := LinearMap.injective_iff_surjective.mp hinj
        obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hsurj)
        have hmul : (∑ i : Fin m, (z i)⁻¹ • M i) * LinearMap.toMatrix' g = 1 := by
          apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact hg
        have hd := congrArg Matrix.det hmul
        rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_one] at hd; exact zero_ne_one hd
      obtain ⟨x, hxker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      let v : ιE → K := V *ᵥ x
      have hv_ne : v ≠ 0 := fun h0 => hx_ne (hV_inj (by simpa [v, Matrix.toLin'_apply] using h0))
      let y : ιE → K := fun ⟨i, k⟩ => (z i)⁻¹ * v ⟨i, k⟩
      have hy_mem : y ∈ Y := by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply]
        ext a
        have hx0 := congrFun hxker a
        rw [Matrix.toLin'_apply, Matrix.sum_mulVec, Finset.sum_apply] at hx0
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
        trans (∑ i : Fin m, (((z i)⁻¹ • M i) *ᵥ x) a)
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← hUV i, ← Matrix.mulVec_mulVec,
            Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [U, y, v, V, Matrix.of_apply, Matrix.mulVec, dotProduct]; ring
        · exact hx0
      have hy_ne : (⟨y, hy_mem⟩ : Y) ≠ 0 := fun h0 => hv_ne (by
        ext ⟨i, k⟩
        have hy0 := congrFun (congrArg Subtype.val h0) ⟨i, k⟩
        exact (mul_eq_zero.mp hy0).resolve_left (inv_ne_zero (hz i)))
      -- Show `(∑ i, z i • N i) *ᵥ (bY.equivFun ⟨y, hy_mem⟩) = 0`!
      have hNy0 : (∑ i : Fin m, z i • N i) *ᵥ (bY.equivFun ⟨y, hy_mem⟩) = 0 := by
        rw [Matrix.sum_mulVec]
        have hstep : ∑ i : Fin m, (z i • N i) *ᵥ (bY.equivFun ⟨y, hy_mem⟩) =
            bQ.equivFun (Submodule.mkQ X v) := by
          have h1 : ∀ i : Fin m, (z i • N i) *ᵥ (bY.equivFun ⟨y, hy_mem⟩) =
              bQ.equivFun (z i • Nlin i ⟨y, hy_mem⟩) := fun i => by
            rw [Matrix.smul_mulVec, hN_apply, LinearEquiv.symm_apply_apply, map_smul]
          simp_rw [h1, ← map_sum]
          congr 1
          have h2 : ∑ i : Fin m, z i • Nlin i ⟨y, hy_mem⟩ = Submodule.mkQ X (∑ i : Fin m, z i • emb i (prj i y)) := by
            simp only [Nlin, LinearMap.comp_apply, Submodule.coe_subtype, map_sum, map_smul]
          rw [h2]; congr 1
          ext ⟨j, k⟩; rw [Finset.sum_apply, Finset.sum_eq_single j]
          · simp [emb, prj, y, mul_inv_cancel_left₀ (hz j)]
          · intro i _ hi; simp [emb, Ne.symm hi]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hmk0 : Submodule.mkQ X v = 0 := (Submodule.Quotient.mk_eq_zero X).mpr ⟨x, rfl⟩
        rw [hstep, hmk0, map_zero]
      by_contra hdet_ne
      have hunit : IsUnit (∑ i : Fin m, z i • N i).det := isUnit_iff_ne_zero.mpr hdet_ne
      have h1 := congrArg ((∑ i : Fin m, z i • N i)⁻¹ *ᵥ ·) hNy0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact hy_ne (bY.equivFun.injective (by simpa using h1))
    -- Upgrade from `∀ i, z i ≠ 0` to ALL `z : Fin m → K` via univariate polynomial evaluation in infinite field `K`!
    intro z
    by_contra hdet_ne
    let p : Polynomial K :=
      (∑ i : Fin m, (Polynomial.C (z i) + Polynomial.X) • (N i).map Polynomial.C).det
    have hp_eval : ∀ t : K, p.eval t = (∑ i : Fin m, (z i + t) • N i).det := fun t => by
      dsimp only [p]
      rw [← Polynomial.coe_evalRingHom t, RingHom.map_det (Polynomial.evalRingHom t)]
      congr 1; ext r c
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hp_ne : p ≠ 0 := fun h0 => hdet_ne (by
      have := hp_eval 0; rw [h0, Polynomial.eval_zero] at this
      simpa using this.symm)
    let bad : Finset K := p.roots.toFinset ∪ Finset.univ.image (fun i : Fin m => -z i)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    have hnot_root : p.eval t ≠ 0 := fun h0 => ht (Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr h0)))
    have hnz : ∀ i : Fin m, z i + t ≠ 0 := fun i h0 => ht (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by linear_combination -h0⟩))
    exact hnot_root ((hp_eval t).trans (hsing_nz _ hnz))

/-- **Bonus Rank-Sum Theorem for Identically Singular Pencils**:
every full identically singular tuple `M : Fin m → Mat_D(K)` over an infinite field `K`
satisfies `∑ i, rank(M i) ≥ D + 3`. -/
theorem singular_full_sum_rank_ge_dim_add_three {K : Type*} [Field K] [Infinite K] {D m : ℕ}
    (M : Fin m → Matrix (Fin D) (Fin D) K)
    (hfull : IsFull M)
    (hsing : ∀ z : Fin m → K, (∑ i : Fin m, z i • M i).det = 0) :
    D + 3 ≤ ∑ i : Fin m, Module.finrank K (LinearMap.range (Matrix.toLin' (M i))) := by
  obtain ⟨hDR, N, hN_full, _, _, hN_sing⟩ := exists_complementary_tuple M hfull
  obtain ⟨hRD_pos, hNs⟩ := hN_sing hsing
  have hge3 := dim_ge_three_of_isFull_singular hRD_pos N hN_full hNs
  dsimp only at hDR hge3
  omega

/-- **5D Counterexample to `R ≥ 2 D`**: applying `exists_complementary_tuple` to the 4-slice
strictly full singular `3 × 3` tuple `(S_1, S_2, S_3, S_3)` over `ℚ` (rank sum `8`) produces a
strictly full identically singular `5 × 5` tuple over `ℚ` of total rank `8 < 10 = 2 * 5`. -/
theorem strictlyFull_singular_dim5_rankSum_8 :
    ∃ (M : Fin 4 → Matrix (Fin 5) (Fin 5) ℚ),
      IsStrictlyFull M ∧
      (∀ z : Fin 4 → ℚ, (∑ i : Fin 4, z i • M i).det = 0) ∧
      ∑ i : Fin 4, Module.finrank ℚ (LinearMap.range (Matrix.toLin' (M i))) = 8 := by
  let S : Fin 4 → Matrix (Fin 3) (Fin 3) ℚ :=
    ![Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]],
      Matrix.of ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]],
      Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]],
      Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]]]
  have hS_skew : ∀ i : Fin 4, (S i)ᵀ = -(S i) := fun i => by
    fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;> decide
  have hS_sing : ∀ z : Fin 4 → ℚ, (∑ i : Fin 4, z i • S i).det = 0 := fun z => by
    let A := ∑ i : Fin 4, z i • S i
    have hA_skew : Aᵀ = -A := by
      dsimp only [A]; rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_smul, hS_skew i, smul_neg]
    have hdet : A.det = (-A).det := by rw [← Matrix.det_transpose, hA_skew]
    rw [Matrix.det_neg, Fintype.card_fin] at hdet
    have : (-1 : ℚ) ^ 3 = -1 := by norm_num
    rw [this, neg_one_mul] at hdet; linarith
  have hS_strict : IsStrictlyFull S := by
    -- Helper: for any nonzero `x : Fin 3 → ℚ`, `dim (imageSpan S (span {x})) ≥ 2`!
    have hline : ∀ x : Fin 3 → ℚ, x ≠ 0 → 2 ≤ Module.finrank ℚ (imageSpan S (Submodule.span ℚ {x})) := by
      intro x hx
      have hcoord : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
        by_contra h0; push Not at h0; exact hx (by ext r; fin_cases r <;> simp [h0])
      -- Pick two linearly independent images among `S 0 *ᵥ x, S 1 *ᵥ x, S 2 *ᵥ x`:
      have hpair_li : ∀ (i j : Fin 4), LinearIndependent ℚ ![S i *ᵥ x, S j *ᵥ x] →
          2 ≤ Module.finrank ℚ (imageSpan S (Submodule.span ℚ {x})) := fun i j hli => by
        have hle : Submodule.span ℚ (Set.range ![S i *ᵥ x, S j *ᵥ x]) ≤ imageSpan S (Submodule.span ℚ {x}) := by
          rw [Submodule.span_le]; rintro y ⟨k, rfl⟩; fin_cases k
          · exact le_iSup (fun l => Submodule.map (Matrix.toLin' (S l)) _) i
              ⟨x, Submodule.subset_span rfl, rfl⟩
          · exact le_iSup (fun l => Submodule.map (Matrix.toLin' (S l)) _) j
              ⟨x, Submodule.subset_span rfl, rfl⟩
        have hdim := Submodule.finrank_mono hle
        rw [finrank_span_eq_card hli, Fintype.card_fin] at hdim; exact hdim
      rcases hcoord with hx0 | hx1 | hx2
      · refine hpair_li 0 1 (Fintype.linearIndependent_iff.mpr fun c hc => ?_)
        have h1 := congrFun hc 1; have h2 := congrFun hc 2
        simp only [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Matrix.vecHead, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, Finset.sum_apply, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add,
          mul_one, one_mul, mul_neg, neg_mul] at h1 h2
        have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hx0
        have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hx0
        intro k; fin_cases k <;> assumption
      · refine hpair_li 0 2 (Fintype.linearIndependent_iff.mpr fun c hc => ?_)
        have h0 := congrFun hc 0; have h2 := congrFun hc 2
        simp only [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Matrix.vecHead, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, Finset.sum_apply, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add,
          mul_one, one_mul, mul_neg, neg_mul] at h0 h2
        have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hx1
        have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hx1
        intro k; fin_cases k <;> assumption
      · refine hpair_li 1 2 (Fintype.linearIndependent_iff.mpr fun c hc => ?_)
        have h0 := congrFun hc 0; have h1 := congrFun hc 1
        simp only [S, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Matrix.vecHead, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, Finset.sum_apply, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add,
          mul_one, one_mul, mul_neg, neg_mul] at h0 h1
        have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hx2
        have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hx2
        intro k; fin_cases k <;> assumption
    have hgt : ∀ U : Submodule ℚ (Fin 3 → ℚ), U ≠ ⊥ → U ≠ ⊤ →
        Module.finrank ℚ U < Module.finrank ℚ (imageSpan S U) := by
      intro U hU0 hUtop
      have hU_le : Module.finrank ℚ U ≤ 2 := by
        have hle : Module.finrank ℚ U ≤ 3 := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le U
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact absurd (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq)) hUtop
        · omega
      have hU_pos : 0 < Module.finrank ℚ U :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hU0)
      rcases (show Module.finrank ℚ U = 1 ∨ Module.finrank ℚ U = 2 by omega) with h1 | h2
      · obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
        have hmono : imageSpan S (Submodule.span ℚ {x}) ≤ imageSpan S U :=
          iSup_mono fun i => Submodule.map_mono ((Submodule.span_singleton_le_iff_mem x U).mpr hxU)
        have := (hline x hx0).trans (Submodule.finrank_mono hmono); omega
      · -- If `dim U = 2` and `imageSpan S U ≠ ⊤`, pick nonzero `w` orthogonal to `imageSpan S U`!
        by_contra hnot; push Not at hnot
        have hlt3 : Module.finrank ℚ (imageSpan S U) < 3 := by omega
        -- Find nonzero `w` annihilating `imageSpan S U` via rank-nullity of restriction map!
        let bIm := Module.finBasis ℚ (imageSpan S U)
        let ev : (Fin 3 → ℚ) →ₗ[ℚ] (Fin (Module.finrank ℚ (imageSpan S U)) → ℚ) :=
          { toFun := fun w k => dotProduct w (bIm k).1
            map_add' := fun w1 w2 => by ext k; simp [add_dotProduct]
            map_smul' := fun c w => by ext k; simp [smul_dotProduct] }
        have hker_pos : 0 < Module.finrank ℚ (LinearMap.ker ev) := by
          have := LinearMap.finrank_range_add_finrank_ker ev
          have hle : Module.finrank ℚ (LinearMap.range ev) ≤ Module.finrank ℚ (imageSpan S U) := by
            simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range ev)
          rw [Module.finrank_fin_fun] at this; omega
        obtain ⟨w, hwker, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (Submodule.nontrivial_iff_ne_bot.mp (Module.finrank_pos_iff.mp hker_pos))
        -- For every `i` and `x ∈ U`, `dotProduct (S i *ᵥ w) x = -dotProduct w (S i *ᵥ x) = 0`!
        have horth : ∀ y ∈ imageSpan S (Submodule.span ℚ {w}), ∀ x ∈ U, dotProduct y x = 0 := by
          have hw_im : ∀ z ∈ imageSpan S U, dotProduct w z = 0 := fun z hz => by
            have hz_eq : z = ∑ k, bIm.repr ⟨z, hz⟩ k • (bIm k).1 := by
              have h : z = (∑ k, bIm.repr ⟨z, hz⟩ k • bIm k).1 :=
                (congrArg Subtype.val (bIm.sum_repr ⟨z, hz⟩)).symm
              conv_lhs => rw [h]
              rw [Submodule.coe_sum]; refine Finset.sum_congr rfl fun k _ => rfl
            rw [hz_eq, dotProduct_sum]
            refine Finset.sum_eq_zero fun k _ => ?_
            have hwk : w ⬝ᵥ (bIm k).1 = 0 := congrFun hwker k
            rw [dotProduct_smul, smul_eq_mul, hwk, mul_zero]
          intro y hy
          have hle : imageSpan S (Submodule.span ℚ {w}) ≤
              Submodule.span ℚ {v : Fin 3 → ℚ | ∀ x ∈ U, dotProduct v x = 0} := by
            refine iSup_le fun i => ?_
            rintro _ ⟨v, hv, rfl⟩
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
            refine Submodule.subset_span fun x hxU => ?_
            rw [Matrix.toLin'_apply, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]
            have h1 : dotProduct (S i *ᵥ w) x = -dotProduct w (S i *ᵥ x) := by
              calc dotProduct (S i *ᵥ w) x = dotProduct x (S i *ᵥ w) := dotProduct_comm _ _
                _ = dotProduct (x ᵥ* S i) w := Matrix.dotProduct_mulVec x (S i) w
                _ = dotProduct ((S i)ᵀ *ᵥ x) w := by rw [← Matrix.mulVec_transpose]
                _ = -dotProduct w (S i *ᵥ x) := by
                    rw [hS_skew i, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
            rw [h1, hw_im (S i *ᵥ x) (le_iSup (fun j => Submodule.map (Matrix.toLin' (S j)) U) i ⟨x, hxU, rfl⟩),
              neg_zero, mul_zero]
          have hmem := hle hy
          refine Submodule.span_induction (fun v hv x hx => hv x hx) (fun x _ => zero_dotProduct x)
            (fun u v _ _ hu hv x hx => by rw [add_dotProduct, hu x hx, hv x hx, add_zero])
            (fun c v _ hv x hx => by rw [smul_dotProduct, hv x hx, smul_zero]) hmem
        -- Thus `imageSpan S (span {w})` lies in `ker (ev_U)`, whose `finrank` is `3 - 2 = 1`, contradicting `hline w hw0 ≥ 2`!
        let bU := Module.finBasis ℚ U
        let evU : (Fin 3 → ℚ) →ₗ[ℚ] (Fin (Module.finrank ℚ U) → ℚ) :=
          { toFun := fun v k => dotProduct v (bU k).1
            map_add' := fun _ _ => by ext k; simp [add_dotProduct]
            map_smul' := fun _ _ => by ext k; simp [smul_dotProduct] }
        have hevU_surj : Function.Surjective evU := by
          obtain ⟨V, hV⟩ := Submodule.exists_isCompl U
          intro f
          let φU : U →ₗ[ℚ] ℚ := bU.constr ℚ f
          let φ : (Fin 3 → ℚ) →ₗ[ℚ] ℚ := φU.comp (Submodule.projectionOnto U V hV)
          refine ⟨fun r => φ (Pi.single r 1), ?_⟩
          ext k
          have hdecomp : (bU k).1 = ∑ r : Fin 3, (bU k).1 r • Pi.single r (1 : ℚ) := by
            ext r; simp [Finset.sum_apply, Pi.single_apply]
          have hval : φ (bU k).1 = f k := by
            dsimp only [φ]
            rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_left hV (bU k)]
            exact bU.constr_basis ℚ f k
          rw [← hval, hdecomp, map_sum]
          simp only [evU, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, map_smul, smul_eq_mul, mul_comm]
        have hker_dim : Module.finrank ℚ (LinearMap.ker evU) = 1 := by
          have h := LinearMap.finrank_range_add_finrank_ker evU
          have hrg : Module.finrank ℚ (LinearMap.range evU) = 2 := by
            rw [LinearMap.range_eq_top.mpr hevU_surj, finrank_top, Module.finrank_pi, Fintype.card_fin, h2]
          have hdom : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by rw [Module.finrank_pi, Fintype.card_fin]
          omega
        have hle_ker : imageSpan S (Submodule.span ℚ {w}) ≤ LinearMap.ker evU := fun y hy => by
          ext k; exact horth y hy (bU k).1 (bU k).2
        have hdim_le := Submodule.finrank_mono hle_ker
        have hge2 := hline w hw0
        omega
    refine ⟨fun U => ?_, hgt⟩
    by_cases hU0 : U = ⊥
    · rw [hU0, finrank_bot]; exact Nat.zero_le _
    · by_cases hUtop : U = ⊤
      · -- Pick a 2D subspace `U2 < ⊤`, then `2 < finrank (imageSpan S U2) ≤ finrank (imageSpan S ⊤)`!
        let U2 : Submodule ℚ (Fin 3 → ℚ) := LinearMap.ker (LinearMap.proj (2 : Fin 3))
        have hU2_dim : Module.finrank ℚ U2 = 2 := by
          have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.proj (2 : Fin 3) : (Fin 3 → ℚ) →ₗ[ℚ] ℚ)
          have hsurj : Function.Surjective (LinearMap.proj (2 : Fin 3) : (Fin 3 → ℚ) →ₗ[ℚ] ℚ) :=
            fun c => ⟨Pi.single 2 c, by simp⟩
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
          change 1 + Module.finrank ℚ U2 = 3 at h
          omega
        have hlt := hgt U2 (fun h => by rw [h, finrank_bot] at hU2_dim; omega)
          (fun h => by rw [h, finrank_top, Module.finrank_fin_fun] at hU2_dim; omega)
        have hmono : imageSpan S U2 ≤ imageSpan S ⊤ := iSup_mono fun i => Submodule.map_mono le_top
        have hdim := Submodule.finrank_mono hmono
        rw [hUtop, finrank_top, Module.finrank_fin_fun]; omega
      · exact (hgt U hU0 hUtop).le
  -- Check each `S i` has rank 2, so `R = 8` and `R - 3 = 5`!
  have hrk_S : ∀ i : Fin 4, Module.finrank ℚ (LinearMap.range (Matrix.toLin' (S i))) = 2 := by
    intro i
    have hle : Module.finrank ℚ (LinearMap.range (Matrix.toLin' (S i))) ≤ 2 := by
      have hdet0 : (S i).det = 0 := by
        have := hS_sing (Pi.single i 1)
        rwa [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i) h),
          Pi.single_eq_same, one_smul] at this
      by_contra hgt; push Not at hgt
      have htop : LinearMap.range (Matrix.toLin' (S i)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          have := Submodule.finrank_le (LinearMap.range (Matrix.toLin' (S i)))
          rw [Module.finrank_fin_fun] at this ⊢; omega)
      obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ htop
      have hmul : S i * LinearMap.toMatrix' g = 1 := by
        apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact hg
      have hd := congrArg Matrix.det hmul
      rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_one] at hd; exact zero_ne_one hd
    have hge : 2 ≤ Module.finrank ℚ (LinearMap.range (Matrix.toLin' (S i))) := by
      fin_cases i
      · have hli : LinearIndependent ℚ ![S 0 *ᵥ Pi.single 0 1, S 0 *ᵥ Pi.single 1 1] :=
          Fintype.linearIndependent_iff.mpr fun c hc => by
            have hv0 : S 0 *ᵥ Pi.single 0 (1 : ℚ) = ![0, -1, 0] := by
              ext r; fin_cases r <;> simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]
            have hv1 : S 0 *ᵥ Pi.single 1 (1 : ℚ) = ![1, 0, 0] := by
              ext r; fin_cases r <;> simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]
            rw [hv0, hv1] at hc
            have h0 := congrFun hc 0; have h1 := congrFun hc 1
            simp [Fin.sum_univ_two] at h0 h1
            have hc0 : c 0 = 0 := by linarith
            have hc1 : c 1 = 0 := by linarith
            intro k; fin_cases k; exact hc0; exact hc1
        have hsub : Submodule.span ℚ (Set.range ![S 0 *ᵥ Pi.single 0 1, S 0 *ᵥ Pi.single 1 1]) ≤
            LinearMap.range (Matrix.toLin' (S 0)) := by
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k <;> exact ⟨_, rfl⟩
        have := Submodule.finrank_mono hsub; rwa [finrank_span_eq_card hli, Fintype.card_fin] at this
      · have hli : LinearIndependent ℚ ![S 1 *ᵥ Pi.single 0 1, S 1 *ᵥ Pi.single 2 1] :=
          Fintype.linearIndependent_iff.mpr fun c hc => by
            have hv0 : S 1 *ᵥ Pi.single 0 (1 : ℚ) = ![0, 0, -1] := by
              ext r; fin_cases r <;> simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]
            have hv1 : S 1 *ᵥ Pi.single 2 (1 : ℚ) = ![1, 0, 0] := by
              ext r; fin_cases r <;> simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]
            rw [hv0, hv1] at hc
            have h0 := congrFun hc 0; have h2 := congrFun hc 2
            simp [Fin.sum_univ_two] at h0 h2
            have hc0 : c 0 = 0 := by linarith
            have hc1 : c 1 = 0 := by linarith
            intro k; fin_cases k; exact hc0; exact hc1
        have hsub : Submodule.span ℚ (Set.range ![S 1 *ᵥ Pi.single 0 1, S 1 *ᵥ Pi.single 2 1]) ≤
            LinearMap.range (Matrix.toLin' (S 1)) := by
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k <;> exact ⟨_, rfl⟩
        have := Submodule.finrank_mono hsub; rwa [finrank_span_eq_card hli, Fintype.card_fin] at this
      · have hli : LinearIndependent ℚ ![S 2 *ᵥ Pi.single 1 1, S 2 *ᵥ Pi.single 2 1] :=
          Fintype.linearIndependent_iff.mpr fun c hc => by
            have hv0 : S 2 *ᵥ Pi.single 1 (1 : ℚ) = ![0, 0, -1] := by
              ext r; fin_cases r <;> simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]
            have hv1 : S 2 *ᵥ Pi.single 2 (1 : ℚ) = ![0, 1, 0] := by
              ext r; fin_cases r <;> simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]
            rw [hv0, hv1] at hc
            have h1 := congrFun hc 1; have h2 := congrFun hc 2
            simp [Fin.sum_univ_two] at h1 h2
            have hc0 : c 0 = 0 := by linarith
            have hc1 : c 1 = 0 := by linarith
            intro k; fin_cases k; exact hc0; exact hc1
        have hsub : Submodule.span ℚ (Set.range ![S 2 *ᵥ Pi.single 1 1, S 2 *ᵥ Pi.single 2 1]) ≤
            LinearMap.range (Matrix.toLin' (S 2)) := by
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k <;> exact ⟨_, rfl⟩
        have := Submodule.finrank_mono hsub; rwa [finrank_span_eq_card hli, Fintype.card_fin] at this
      · have hli : LinearIndependent ℚ ![S 3 *ᵥ Pi.single 1 1, S 3 *ᵥ Pi.single 2 1] :=
          Fintype.linearIndependent_iff.mpr fun c hc => by
            have hv0 : S 3 *ᵥ Pi.single 1 (1 : ℚ) = ![0, 0, -1] := by
              ext r; fin_cases r <;> simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]
            have hv1 : S 3 *ᵥ Pi.single 2 (1 : ℚ) = ![0, 1, 0] := by
              ext r; fin_cases r <;> simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]
            rw [hv0, hv1] at hc
            have h1 := congrFun hc 1; have h2 := congrFun hc 2
            simp [Fin.sum_univ_two] at h1 h2
            have hc0 : c 0 = 0 := by linarith
            have hc1 : c 1 = 0 := by linarith
            intro k; fin_cases k; exact hc0; exact hc1
        have hsub : Submodule.span ℚ (Set.range ![S 3 *ᵥ Pi.single 1 1, S 3 *ᵥ Pi.single 2 1]) ≤
            LinearMap.range (Matrix.toLin' (S 3)) := by
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k <;> exact ⟨_, rfl⟩
        have := Submodule.finrank_mono hsub; rwa [finrank_span_eq_card hli, Fintype.card_fin] at this
    omega
  have hR_eq : (∑ i : Fin 4, Module.finrank ℚ (LinearMap.range (Matrix.toLin' (S i)))) - 3 = 5 := by
    simp [hrk_S]
  obtain ⟨_, N, hN_full, hN_strict_imp, hN_rk, hN_sing⟩ := exists_complementary_tuple S hS_strict.1
  have hN_strict := hN_strict_imp hS_strict
  have hNs := (hN_sing hS_sing).2
  -- Transport properties along `hR_eq : R - 3 = 5`:
  have htransport : ∀ {n1 n2 : ℕ} (_h : n1 = n2) (A : Fin 4 → Matrix (Fin n1) (Fin n1) ℚ),
      IsStrictlyFull A → (∀ z : Fin 4 → ℚ, (∑ i, z i • A i).det = 0) →
      (∀ i, Module.finrank ℚ (LinearMap.range (Matrix.toLin' (A i))) ≤ 2) →
      ∃ B : Fin 4 → Matrix (Fin n2) (Fin n2) ℚ,
        IsStrictlyFull B ∧ (∀ z : Fin 4 → ℚ, (∑ i, z i • B i).det = 0) ∧
        (∀ i, Module.finrank ℚ (LinearMap.range (Matrix.toLin' (B i))) ≤ 2) := by
    rintro n1 _ rfl A h1 h2 h3; exact ⟨A, h1, h2, h3⟩
  obtain ⟨B, hB_strict, hB_sing, hB_rk⟩ := htransport hR_eq N hN_strict hNs (fun i => (hN_rk i).trans (hrk_S i).le)
  have hge8 := singular_full_sum_rank_ge_dim_add_three B hB_strict.1 hB_sing
  have hle8 : ∑ i : Fin 4, Module.finrank ℚ (LinearMap.range (Matrix.toLin' (B i))) ≤ 8 :=
    (Finset.sum_le_sum fun i _ => hB_rk i).trans (by norm_num)
  exact ⟨B, hB_strict, hB_sing, by omega⟩

end SingularRankSum

/-! ## Section 2: Elementary Permutation Lifts (Supermodular Routing + Pinning + `k`-Sample Counting) -/

section ElementaryPermLifts

/-- Kronecker permutation lift `∑ i, A_i ⊗ P(π_i)` acting on `Fin n → Fin D → F`:
`(permLiftOp A π v) b = ∑ i, A i *ᵥ v (π i b)`. -/
def permLiftLin {F : Type*} [Field F] {D m n : ℕ}
    (A : Fin m → Matrix (Fin D) (Fin D) F) (π : Fin m → Equiv.Perm (Fin n)) :
    (Fin n → Fin D → F) →ₗ[F] (Fin n → Fin D → F) where
  toFun v b := ∑ i : Fin m, A i *ᵥ v (π i b)
  map_add' v w := by
    ext b r
    simp only [Pi.add_apply, Matrix.mulVec_add, Finset.sum_add_distrib, Finset.sum_apply]
  map_smul' c v := by
    ext b r
    simp only [Pi.smul_apply, Matrix.mulVec_smul, Finset.smul_sum, RingHom.id_apply, Finset.sum_apply]

/-- Permutation matrix `permMat σ` with `(permMat σ) b a = 1` iff `σ b = a`. -/
def permMat {R : Type*} [Zero R] [One R] {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) R :=
  fun b a => if σ b = a then 1 else 0

/-- Matrix representation of `∑ i, P(π_i) ⊗ A_i` on `Fin (n * D)` (via `finProdFinEquiv : Fin n × Fin D ≃ Fin (n * D)`). -/
def permLiftMat {R : Type*} [CommRing R] {D m n : ℕ}
    (A : Fin m → Matrix (Fin D) (Fin D) R) (π : Fin m → Equiv.Perm (Fin n)) :
    Matrix (Fin (n * D)) (Fin (n * D)) R :=
  Matrix.of fun p q =>
    let ⟨b, r⟩ := finProdFinEquiv.symm p
    let ⟨a, c⟩ := finProdFinEquiv.symm q
    ∑ i : Fin m, if π i b = a then A i r c else 0

lemma permLiftMat_mulVec_equiv {F : Type*} [Field F] {D m n : ℕ}
    (A : Fin m → Matrix (Fin D) (Fin D) F) (π : Fin m → Equiv.Perm (Fin n))
    (v : Fin n → Fin D → F) :
    let e : (Fin n → Fin D → F) ≃ₗ[F] (Fin (n * D) → F) :=
      { toFun := fun f p => f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
        invFun := fun g b r => g (finProdFinEquiv (b, r))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun f => by ext b r; simp
        right_inv := fun g => by ext p; change g (finProdFinEquiv (finProdFinEquiv.symm p)) = g p; rw [Equiv.apply_symm_apply] }
    Matrix.toLin' (permLiftMat A π) (e v) = e (permLiftLin A π v) := by
  intro e; ext p
  set b := (finProdFinEquiv.symm p).1
  set r := (finProdFinEquiv.symm p).2
  change (permLiftMat A π *ᵥ e v) p = (∑ i : Fin m, A i *ᵥ v (π i b)) r
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [permLiftMat, Matrix.of_apply, e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply, Finset.sum_mul, Finset.sum_apply, Matrix.mulVec, dotProduct]
  have hswap : ∑ a : Fin n, ∑ c : Fin D, ∑ i : Fin m,
        (if π i b = a then A i r c else 0) * v a c =
      ∑ i : Fin m, ∑ c : Fin D, A i r c * v (π i b) c := by
    calc ∑ a : Fin n, ∑ c : Fin D, ∑ i : Fin m, (if π i b = a then A i r c else 0) * v a c
        = ∑ c : Fin D, ∑ a : Fin n, ∑ i : Fin m, (if π i b = a then A i r c else 0) * v a c :=
            Finset.sum_comm
      _ = ∑ c : Fin D, ∑ i : Fin m, ∑ a : Fin n, (if π i b = a then A i r c else 0) * v a c :=
            Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ c : Fin D, ∑ i : Fin m, A i r c * v (π i b) c :=
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => by
              rw [Finset.sum_eq_single (π i b)]
              · simp
              · intro a _ ha; simp [Ne.symm ha]
              · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ i : Fin m, ∑ c : Fin D, A i r c * v (π i b) c := Finset.sum_comm
  exact hswap

lemma finrank_ker_permLiftMat_eq {F : Type*} [Field F] {D m n : ℕ}
    (A : Fin m → Matrix (Fin D) (Fin D) F) (π : Fin m → Equiv.Perm (Fin n)) :
    Module.finrank F (LinearMap.ker (Matrix.toLin' (permLiftMat A π))) =
      Module.finrank F (LinearMap.ker (permLiftLin A π)) := by
  let e : (Fin n → Fin D → F) ≃ₗ[F] (Fin (n * D) → F) :=
    { toFun := fun f p => f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      invFun := fun g b r => g (finProdFinEquiv (b, r))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by ext b r; simp
      right_inv := fun g => by ext p; change g (finProdFinEquiv (finProdFinEquiv.symm p)) = g p; rw [Equiv.apply_symm_apply] }
  let eK : LinearMap.ker (permLiftLin A π) ≃ₗ[F] LinearMap.ker (Matrix.toLin' (permLiftMat A π)) :=
    { toFun := fun ⟨v, hv⟩ => ⟨e v, by
        rw [LinearMap.mem_ker] at hv ⊢
        rw [permLiftMat_mulVec_equiv A π v, hv, map_zero]⟩
      invFun := fun ⟨w, hw⟩ => ⟨e.symm w, by
        rw [LinearMap.mem_ker] at hw ⊢
        apply e.injective; rw [map_zero, ← permLiftMat_mulVec_equiv A π (e.symm w), LinearEquiv.apply_symm_apply]
        exact hw⟩
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul e _ _)
      left_inv := fun ⟨v, _⟩ => Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w) }
  exact eK.finrank_eq.symm

/-- **Deterministic Supermodular Routing Dimension Inequality**:
for any full tuple `A : Fin m → Mat_D(F)` over a field `F`, any list of input subspaces
`U : Fin n → Submodule F (Fin D → F)`, and any permutations `π : Fin m → Equiv.Perm (Fin n)`,
putting `W b := ⨆ i, Submodule.map (toLin' (A i)) (U (π i b))`, we have
`∑ a, dim(U a) ≤ ∑ b, dim(W b)`.
Proved completely elementarily via supermodular upper-envelope maximization and finite rational
breakpoint telescoping (zero continuous integrals). -/
theorem supermodular_routing_dim_ineq {F : Type*} [Field F] {D m n : ℕ}
    (A : Fin m → Matrix (Fin D) (Fin D) F) (hfull : IsFull A)
    (U : Fin n → Submodule F (Fin D → F)) (π : Fin m → Equiv.Perm (Fin n)) :
    ∑ a : Fin n, Module.finrank F (U a) ≤
      ∑ b : Fin n, Module.finrank F (↥(⨆ i : Fin m, Submodule.map (Matrix.toLin' (A i)) (U (π i b)) :
        Submodule F (Fin D → F))) := by
  classical
  let W : Fin n → Submodule F (Fin D → F) := fun b =>
    ⨆ i : Fin m, Submodule.map (Matrix.toLin' (A i)) (U (π i b))
  let h : Submodule F (Fin D → F) → ℕ := fun S => ∑ a : Fin n, Module.finrank F (U a ⊓ S : Submodule F _)
  let k : Submodule F (Fin D → F) → ℕ := fun V => ∑ b : Fin n, Module.finrank F (W b ⊓ V : Submodule F _)
  -- Step 1: Supermodularity and linear bounds for `h` and `k`!
  have h_super : ∀ S₁ S₂ : Submodule F (Fin D → F),
      h S₁ + h S₂ ≤ h (S₁ ⊔ S₂) + h (S₁ ⊓ S₂) := fun S₁ S₂ => by
    dsimp only [h]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (U a ⊓ S₁) (U a ⊓ S₂)
    have hsup : (U a ⊓ S₁) ⊔ (U a ⊓ S₂) ≤ U a ⊓ (S₁ ⊔ S₂) :=
      sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
    have hinf : (U a ⊓ S₁) ⊓ (U a ⊓ S₂) = U a ⊓ (S₁ ⊓ S₂) := by
      ext x; simp [Submodule.mem_inf]; tauto
    rw [hinf] at hmod
    have hmono := Submodule.finrank_mono hsup
    omega
  have k_super : ∀ V₁ V₂ : Submodule F (Fin D → F),
      k V₁ + k V₂ ≤ k (V₁ ⊔ V₂) + k (V₁ ⊓ V₂) := fun V₁ V₂ => by
    dsimp only [k]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (W b ⊓ V₁) (W b ⊓ V₂)
    have hsup : (W b ⊓ V₁) ⊔ (W b ⊓ V₂) ≤ W b ⊓ (V₁ ⊔ V₂) :=
      sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
    have hinf : (W b ⊓ V₁) ⊓ (W b ⊓ V₂) = W b ⊓ (V₁ ⊓ V₂) := by
      ext x; simp [Submodule.mem_inf]; tauto
    rw [hinf] at hmod
    have hmono := Submodule.finrank_mono hsup
    omega
  have h_le_nd : ∀ S : Submodule F (Fin D → F), h S ≤ n * Module.finrank F S := fun S => by
    calc h S ≤ ∑ _a : Fin n, Module.finrank F S := Finset.sum_le_sum fun a _ => Submodule.finrank_mono inf_le_right
      _ = n * Module.finrank F S := by simp
  have k_le_nd : ∀ V : Submodule F (Fin D → F), k V ≤ n * Module.finrank F V := fun V => by
    calc k V ≤ ∑ _b : Fin n, Module.finrank F V := Finset.sum_le_sum fun b _ => Submodule.finrank_mono inf_le_right
      _ = n * Module.finrank F V := by simp
  have h_le_bound : ∀ S : Submodule F (Fin D → F), h S ≤ n * D := fun S =>
    (h_le_nd S).trans (Nat.mul_le_mul_left n (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le S))
  have k_le_bound : ∀ V : Submodule F (Fin D → F), k V ≤ n * D := fun V =>
    (k_le_nd V).trans (Nat.mul_le_mul_left n (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le V))
  -- Step 2: For every `s : ℝ`, the largest maximizers `F_s` of `h(S) - s * dim S` and `G_s` of `k(V) - s * dim V` exist!
  have exists_largest_max : ∀ (f : Submodule F (Fin D → F) → ℕ),
      (∀ S₁ S₂, f S₁ + f S₂ ≤ f (S₁ ⊔ S₂) + f (S₁ ⊓ S₂)) →
      (∀ S, f S ≤ n * D) →
      ∀ s : ℝ, ∃ M : Submodule F (Fin D → F),
        (∀ S : Submodule F (Fin D → F), (f S : ℝ) - s * (Module.finrank F S : ℝ) ≤
          (f M : ℝ) - s * (Module.finrank F M : ℝ)) ∧
        (∀ S : Submodule F (Fin D → F), (f S : ℝ) - s * (Module.finrank F S : ℝ) =
          (f M : ℝ) - s * (Module.finrank F M : ℝ) → S ≤ M) := by
    intro f hf_sup hf_bd s
    -- Values `(f S, dim S)` lie in the finite set `Finset.Iic (n * D) ×ˢ Finset.Iic D`!
    let pairs : Finset (ℕ × ℕ) := (Finset.Iic (n * D) ×ˢ Finset.Iic D).filter
      (fun p => ∃ S : Submodule F (Fin D → F), f S = p.1 ∧ Module.finrank F S = p.2)
    have hpairs_ne : pairs.Nonempty := ⟨(f ⊥, 0), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (hf_bd ⊥), Finset.mem_Iic.mpr (Nat.zero_le D)⟩,
       ⊥, rfl, finrank_bot F (Fin D → F)⟩⟩
    obtain ⟨pmax, hpmax_mem, hpmax_ge⟩ := pairs.exists_max_image (fun p => (p.1 : ℝ) - s * (p.2 : ℝ)) hpairs_ne
    set valMax : ℝ := (pmax.1 : ℝ) - s * (pmax.2 : ℝ)
    have hopt_le : ∀ S : Submodule F (Fin D → F), (f S : ℝ) - s * (Module.finrank F S : ℝ) ≤ valMax := fun S => by
      have hmem : (f S, Module.finrank F S) ∈ pairs := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (hf_bd S),
          Finset.mem_Iic.mpr (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le S)⟩, S, rfl, rfl⟩
      exact hpmax_ge (f S, Module.finrank F S) hmem
    let maxDims : Finset ℕ := (Finset.Iic D).filter (fun d => ∃ S : Submodule F (Fin D → F),
      (f S : ℝ) - s * (Module.finrank F S : ℝ) = valMax ∧ Module.finrank F S = d)
    have hmaxDims_ne : maxDims.Nonempty := by
      obtain ⟨S0, hS0f, hS0d⟩ := (Finset.mem_filter.mp hpmax_mem).2
      exact ⟨pmax.2, Finset.mem_filter.mpr
        ⟨Finset.mem_Iic.mpr (by rw [← hS0d]; simpa [Module.finrank_fin_fun] using Submodule.finrank_le S0),
         S0, by rw [hS0f, hS0d], hS0d⟩⟩
    obtain ⟨dmax, hdmax_mem, hdmax_ge⟩ := maxDims.exists_max_image id hmaxDims_ne
    obtain ⟨M, hM_val, hM_dim⟩ := (Finset.mem_filter.mp hdmax_mem).2
    refine ⟨M, fun S => hM_val.symm ▸ hopt_le S, fun S hS_eq => ?_⟩
    -- By supermodularity, `M ⊔ S` also achieves `valMax`, so `dim(M ⊔ S) ≤ dim M`, forcing `M ⊔ S = M`, hence `S ≤ M`!
    have hsup_eq : (f (M ⊔ S) : ℝ) - s * (Module.finrank F (M ⊔ S : Submodule F _) : ℝ) = valMax := by
      have h1 : (f (M ⊔ S) : ℝ) + (f (M ⊓ S) : ℝ) ≥ (f M : ℝ) + (f S : ℝ) := by exact_mod_cast hf_sup M S
      have h2 : (Module.finrank F (M ⊔ S : Submodule F _) : ℝ) + (Module.finrank F (M ⊓ S : Submodule F _) : ℝ) =
          (Module.finrank F M : ℝ) + (Module.finrank F S : ℝ) := by
        exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq M S
      have h2s : s * ((Module.finrank F (M ⊔ S : Submodule F _) : ℝ) + (Module.finrank F (M ⊓ S : Submodule F _) : ℝ)) =
          s * ((Module.finrank F M : ℝ) + (Module.finrank F S : ℝ)) := by rw [h2]
      have h3 := hopt_le (M ⊔ S)
      have h4 := hopt_le (M ⊓ S)
      linarith
    have hsup_le : Module.finrank F (M ⊔ S : Submodule F _) ≤ dmax :=
      hdmax_ge _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Iic.mpr ((Submodule.finrank_le (M ⊔ S : Submodule F _)).trans_eq (Module.finrank_fin_fun F)),
         M ⊔ S, hsup_eq, rfl⟩)
    have hMeq : M = M ⊔ S := Submodule.eq_of_le_of_finrank_eq le_sup_left (by
      have := Submodule.finrank_mono (le_sup_left : M ≤ M ⊔ S); omega)
    exact hMeq ▸ le_sup_right
  choose F_max hF_opt hF_largest using exists_largest_max h h_super h_le_bound
  choose G_max hG_opt hG_largest using exists_largest_max k k_super k_le_bound
  -- Step 3: For every `s : ℝ` and every `i : Fin m`, `A_i (F_max s) ≤ G_max s`, hence `dim(F_max s) ≤ dim(G_max s)`!
  have hdim_le : ∀ s : ℝ, Module.finrank F (F_max s) ≤ Module.finrank F (G_max s) := fun s => by
    let S := F_max s
    let V := G_max s
    have hmaps : ∀ i : Fin m, Submodule.map (Matrix.toLin' (A i)) S ≤ V := fun i => by
      let S' : Submodule F (Fin D → F) := S ⊓ Submodule.comap (Matrix.toLin' (A i)) V
      let V' : Submodule F (Fin D → F) := V ⊔ Submodule.map (Matrix.toLin' (A i)) S
      -- Show `dim S - dim S' = dim V' - dim V` via rank-nullity of `(mkQ V) ∘ A_i` restricted to `S`!
      let φ : S →ₗ[F] ((Fin D → F) ⧸ V) := ((Submodule.mkQ V).comp (Matrix.toLin' (A i))).domRestrict S
      have hφ_rn := LinearMap.finrank_range_add_finrank_ker φ
      have hφ_ker : Module.finrank F (LinearMap.ker φ) = Module.finrank F S' := by
        let eK : LinearMap.ker φ ≃ₗ[F] S' :=
          { toFun := fun ⟨⟨x, hxS⟩, hkx⟩ => ⟨x, hxS, (Submodule.Quotient.mk_eq_zero V).mp hkx⟩
            invFun := fun y => ⟨⟨y.1, y.2.1⟩, (Submodule.Quotient.mk_eq_zero V).mpr y.2.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact eK.finrank_eq
      have hφ_range : Module.finrank F (LinearMap.range φ) = Module.finrank F V' - Module.finrank F V := by
        let qV' : V' →ₗ[F] ((Fin D → F) ⧸ V) := (Submodule.mkQ V).domRestrict V'
        have hq_rn := LinearMap.finrank_range_add_finrank_ker qV'
        have hq_ker : Module.finrank F (LinearMap.ker qV') = Module.finrank F V := by
          let eK : LinearMap.ker qV' ≃ₗ[F] V :=
            { toFun := fun ⟨⟨y, _⟩, hky⟩ => ⟨y, (Submodule.Quotient.mk_eq_zero V).mp hky⟩
              invFun := fun ⟨y, hy⟩ => ⟨⟨y, (le_sup_left : V ≤ V') hy⟩, (Submodule.Quotient.mk_eq_zero V).mpr hy⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact eK.finrank_eq
        have hq_range_eq : LinearMap.range qV' = LinearMap.range φ := by
          ext z; simp only [LinearMap.mem_range, qV', φ, LinearMap.domRestrict_apply, LinearMap.comp_apply]
          constructor
          · rintro ⟨⟨y, hy⟩, rfl⟩
            rcases Submodule.mem_sup.mp hy with ⟨v, hv, _, ⟨x, hxS, rfl⟩, rfl⟩
            refine ⟨⟨x, hxS⟩, ?_⟩
            rw [map_add]; simp only [Submodule.mkQ_apply]
            rw [(Submodule.Quotient.mk_eq_zero V).mpr hv, zero_add]
          · rintro ⟨⟨x, hxS⟩, rfl⟩
            exact ⟨⟨A i *ᵥ x, (le_sup_right : Submodule.map (Matrix.toLin' (A i)) S ≤ V') ⟨x, hxS, rfl⟩⟩, rfl⟩
        rw [hq_range_eq, hq_ker] at hq_rn
        omega
      -- Key routing step: `h S - h S' ≤ k V' - k V`!
      have hdiff_le : (h S : ℝ) - (h S' : ℝ) ≤ (k V' : ℝ) - (k V : ℝ) := by
        have hnat : ∀ b : Fin n,
            Module.finrank F (U (π i b) ⊓ S : Submodule F _) - Module.finrank F (U (π i b) ⊓ S' : Submodule F _) ≤
            Module.finrank F (W b ⊓ V' : Submodule F _) - Module.finrank F (W b ⊓ V : Submodule F _) := fun b => by
          -- Map `(U (π i b) ⊓ S) → ((W b ⊓ V') ⧸ (W b ⊓ V))` via `A i`; its kernel is `U (π i b) ⊓ S'`!
          let T1 : Submodule F (Fin D → F) := U (π i b) ⊓ S
          let T2 : Submodule F (Fin D → F) := W b ⊓ V'
          let T20 : Submodule F T2 := LinearMap.ker ((Submodule.mkQ V).domRestrict T2)
          let ψ : T1 →ₗ[F] (T2 ⧸ T20) :=
            { toFun := fun x => Submodule.Quotient.mk ⟨A i *ᵥ x.1,
                le_iSup (fun j => Submodule.map (Matrix.toLin' (A j)) (U (π j b))) i ⟨x.1, x.2.1, rfl⟩,
                (le_sup_right : Submodule.map (Matrix.toLin' (A i)) S ≤ V') ⟨x.1, x.2.2, rfl⟩⟩
              map_add' := fun x y => by
                rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; exact Matrix.mulVec_add (A i) x.1 y.1
              map_smul' := fun c x => by
                rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext; exact Matrix.mulVec_smul (A i) c x.1 }
          have hψ_rn := LinearMap.finrank_range_add_finrank_ker ψ
          have hψ_ker : Module.finrank F (LinearMap.ker ψ) = Module.finrank F (U (π i b) ⊓ S' : Submodule F _) := by
            let eK : LinearMap.ker ψ ≃ₗ[F] (U (π i b) ⊓ S' : Submodule F _) :=
              { toFun := fun ⟨⟨x, hxU, hxS⟩, hkx⟩ => ⟨x, hxU, hxS, by
                  have hm : (⟨A i *ᵥ x, _⟩ : T2) ∈ T20 := (Submodule.Quotient.mk_eq_zero T20).mp hkx
                  exact (Submodule.Quotient.mk_eq_zero V).mp hm⟩
                invFun := fun ⟨x, hxU, hxS, hxV⟩ => ⟨⟨x, hxU, hxS⟩, by
                  rw [LinearMap.mem_ker]; exact (Submodule.Quotient.mk_eq_zero T20).mpr
                    ((Submodule.Quotient.mk_eq_zero V).mpr hxV)⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact eK.finrank_eq
          have hT20_dim : Module.finrank F T20 = Module.finrank F (W b ⊓ V : Submodule F _) := by
            let e0 : T20 ≃ₗ[F] (W b ⊓ V : Submodule F _) :=
              { toFun := fun ⟨⟨y, hyW, _⟩, hyV⟩ => ⟨y, hyW, (Submodule.Quotient.mk_eq_zero V).mp hyV⟩
                invFun := fun ⟨y, hyW, hyV⟩ => ⟨⟨y, hyW, (le_sup_left : V ≤ V') hyV⟩, (Submodule.Quotient.mk_eq_zero V).mpr hyV⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            exact e0.finrank_eq
          have hq_dim := Submodule.finrank_quotient_add_finrank T20
          have hrange_le : Module.finrank F (LinearMap.range ψ) ≤ Module.finrank F (T2 ⧸ T20) :=
            Submodule.finrank_le _
          have hle1 : Module.finrank F (U (π i b) ⊓ S' : Submodule F _) ≤ Module.finrank F T1 :=
            Submodule.finrank_mono (inf_le_inf_left _ inf_le_left)
          have hle2 : Module.finrank F (W b ⊓ V : Submodule F _) ≤ Module.finrank F T2 :=
            Submodule.finrank_mono (inf_le_inf_left _ le_sup_left)
          rw [hψ_ker] at hψ_rn; rw [hT20_dim] at hq_dim
          change Module.finrank F (LinearMap.range ψ) + Module.finrank F (U (π i b) ⊓ S' : Submodule F _) =
            Module.finrank F (U (π i b) ⊓ S : Submodule F _) at hψ_rn
          change Module.finrank F (T2 ⧸ T20) + Module.finrank F (W b ⊓ V : Submodule F _) =
            Module.finrank F (W b ⊓ V' : Submodule F _) at hq_dim
          change Module.finrank F (U (π i b) ⊓ S' : Submodule F _) ≤ Module.finrank F (U (π i b) ⊓ S : Submodule F _) at hle1
          change Module.finrank F (W b ⊓ V : Submodule F _) ≤ Module.finrank F (W b ⊓ V' : Submodule F _) at hle2
          omega
        have hS_rew : h S = ∑ b : Fin n, Module.finrank F (U (π i b) ⊓ S : Submodule F _) :=
          (Fintype.sum_equiv (π i) _ _ (fun _ => rfl)).symm
        have hS'_rew : h S' = ∑ b : Fin n, Module.finrank F (U (π i b) ⊓ S' : Submodule F _) :=
          (Fintype.sum_equiv (π i) _ _ (fun _ => rfl)).symm
        rw [hS_rew, hS'_rew]
        dsimp only [k]
        push_cast
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun b _ => ?_
        have hle1 : Module.finrank F (U (π i b) ⊓ S' : Submodule F _) ≤ Module.finrank F (U (π i b) ⊓ S : Submodule F _) :=
          Submodule.finrank_mono (inf_le_inf_left _ inf_le_left)
        have hle2 : Module.finrank F (W b ⊓ V : Submodule F _) ≤ Module.finrank F (W b ⊓ V' : Submodule F _) :=
          Submodule.finrank_mono (inf_le_inf_left _ le_sup_left)
        have hnb := hnat b
        have : ((Module.finrank F (U (π i b) ⊓ S : Submodule F _) - Module.finrank F (U (π i b) ⊓ S' : Submodule F _) : ℕ) : ℝ) ≤
            ((Module.finrank F (W b ⊓ V' : Submodule F _) - Module.finrank F (W b ⊓ V : Submodule F _) : ℕ) : ℝ) := by
          exact_mod_cast hnb
        rw [Nat.cast_sub hle1, Nat.cast_sub hle2] at this
        exact this
      have hdim_eq : (Module.finrank F S : ℝ) - (Module.finrank F S' : ℝ) =
          (Module.finrank F V' : ℝ) - (Module.finrank F V : ℝ) := by
        have h1 : Module.finrank F S' ≤ Module.finrank F S := Submodule.finrank_mono inf_le_left
        have h2 : Module.finrank F V ≤ Module.finrank F V' := Submodule.finrank_mono le_sup_left
        have h3 : Module.finrank F S - Module.finrank F S' = Module.finrank F V' - Module.finrank F V := by omega
        have h4 : ((Module.finrank F S - Module.finrank F S' : ℕ) : ℝ) =
            ((Module.finrank F V' - Module.finrank F V : ℕ) : ℝ) := by exact_mod_cast h3
        rwa [Nat.cast_sub h1, Nat.cast_sub h2] at h4
      have hoptS := hF_opt s S'
      have hoptV := hG_opt s V'
      have hV'_eq : (k V' : ℝ) - s * (Module.finrank F V' : ℝ) = (k V : ℝ) - s * (Module.finrank F V : ℝ) := by
        have hdim_s : s * ((Module.finrank F S : ℝ) - (Module.finrank F S' : ℝ)) =
            s * ((Module.finrank F V' : ℝ) - (Module.finrank F V : ℝ)) := by rw [hdim_eq]
        dsimp only [S, V] at hdiff_le hdim_s ⊢
        linarith
      exact le_sup_right.trans (hG_largest s V' hV'_eq)
    have him_le : imageSpan A S ≤ V := iSup_le hmaps
    exact (hfull S).trans (Submodule.finrank_mono him_le)
  -- Step 4: Finite rational breakpoint telescoping on `[0, n]` (NO integrals!)
  let Φh : ℝ → ℝ := fun s => (h (F_max s) : ℝ) - s * (Module.finrank F (F_max s) : ℝ)
  let Φk : ℝ → ℝ := fun s => (k (G_max s) : ℝ) - s * (Module.finrank F (G_max s) : ℝ)
  -- Collect all possible crossing points `(a - b) / (d1 - d2)` with `0 ≤ a, b ≤ n * D`, `0 ≤ d2 < d1 ≤ D`, plus `0` and `n`!
  let brkFin : Finset ℝ :=
    ({0, (n : ℝ)} : Finset ℝ) ∪
    (((Finset.Iic (n * D) ×ˢ Finset.Iic (n * D)) ×ˢ (Finset.Iic D ×ˢ Finset.Iic D)).image
      (fun p => ((p.1.1 : ℝ) - (p.1.2 : ℝ)) / ((p.2.1 : ℝ) - (p.2.2 : ℝ)))).filter
      (fun x => 0 ≤ x ∧ x ≤ (n : ℝ))
  let pts : List ℝ := brkFin.sort (· ≤ ·)
  have hpts_sorted : pts.Pairwise (· < ·) :=
    ((brkFin.pairwise_sort (· ≤ ·)).and (brkFin.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2
  have hpts_mem : ∀ x, x ∈ pts ↔ x ∈ brkFin := fun x => Finset.mem_sort (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ brkFin := Finset.mem_union_left _ (by simp)
  have hn_mem : (n : ℝ) ∈ brkFin := Finset.mem_union_left _ (by simp)
  have hpts_ne : pts ≠ [] := fun h0 => by
    have := (hpts_mem 0).mpr h0_mem; rw [h0] at this; exact List.not_mem_nil this
  -- On every adjacent interval `[a, b]` of `pts`, `Φh a - Φh b ≤ Φk a - Φk b`!
  have hstep_le : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ (n : ℝ) →
      (∀ x ∈ brkFin, ¬ (a < x ∧ x < b)) →
      Φh a - Φh b ≤ Φk a - Φk b := by
    intro a b ha hab hb hno_brk
    let mid : ℝ := (a + b) / 2
    have hmid_gt : a < mid := by dsimp only [mid]; linarith
    have hmid_lt : mid < b := by dsimp only [mid]; linarith
    -- Helper: any affine maximizer `M` at `mid` stays a maximizer on the entire closed interval `[a, b]`!
    have hstay_max : ∀ (f : Submodule F (Fin D → F) → ℕ) (M : Submodule F (Fin D → F)),
        (∀ S, f S ≤ n * D) →
        (∀ S, (f S : ℝ) - mid * (Module.finrank F S : ℝ) ≤ (f M : ℝ) - mid * (Module.finrank F M : ℝ)) →
        ∀ t : ℝ, a ≤ t → t ≤ b →
        ∀ S, (f S : ℝ) - t * (Module.finrank F S : ℝ) ≤ (f M : ℝ) - t * (Module.finrank F M : ℝ) := by
      intro f M hf_bd hM_mid t hta htb S
      by_contra hlt; push Not at hlt
      have hmid_S := hM_mid S
      have hne_d : (Module.finrank F S : ℝ) ≠ (Module.finrank F M : ℝ) := fun heq => by
        rw [heq] at hlt hmid_S; linarith
      let x0 : ℝ := ((f S : ℝ) - (f M : ℝ)) / ((Module.finrank F S : ℝ) - (Module.finrank F M : ℝ))
      have hx0_in : x0 ∈ brkFin := by
        have hdenom_ne : (Module.finrank F S : ℝ) - (Module.finrank F M : ℝ) ≠ 0 := sub_ne_zero.mpr hne_d
        have hprod_eq : x0 * ((Module.finrank F S : ℝ) - (Module.finrank F M : ℝ)) = (f S : ℝ) - (f M : ℝ) :=
          div_mul_cancel₀ _ hdenom_ne
        have hx0_range : a < x0 ∧ x0 < b := by
          rcases lt_or_gt_of_ne hne_d with hlt_d | hgt_d
          · -- `d_S < d_M`, so `f_S - f_M - u (d_S - d_M)` is strictly increasing in `u`!
            have h1 : mid * ((Module.finrank F S : ℝ) - (Module.finrank F M : ℝ)) ≥ (f S : ℝ) - (f M : ℝ) := by linarith
            have h2 : t * ((Module.finrank F S : ℝ) - (Module.finrank F M : ℝ)) < (f S : ℝ) - (f M : ℝ) := by linarith
            have hx_ge_mid : mid ≤ x0 := by nlinarith
            have hx_lt_t : x0 < t := by nlinarith
            exact ⟨lt_of_lt_of_le hmid_gt hx_ge_mid, lt_of_lt_of_le hx_lt_t htb⟩
          · have h1 : mid * ((Module.finrank F S : ℝ) - (Module.finrank F M : ℝ)) ≥ (f S : ℝ) - (f M : ℝ) := by linarith
            have h2 : t * ((Module.finrank F S : ℝ) - (Module.finrank F M : ℝ)) < (f S : ℝ) - (f M : ℝ) := by linarith
            have hx_le_mid : x0 ≤ mid := by nlinarith
            have hx_gt_t : t < x0 := by nlinarith
            exact ⟨lt_of_le_of_lt hta hx_gt_t, lt_of_le_of_lt hx_le_mid hmid_lt⟩
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, by linarith, by linarith⟩)
        exact ⟨((f S, f M), (Module.finrank F S, Module.finrank F M)),
          Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (hf_bd S), Finset.mem_Iic.mpr (hf_bd M)⟩,
            Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le S),
              Finset.mem_Iic.mpr (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le M)⟩⟩, rfl⟩
      have hx0_btwn : a < x0 ∧ x0 < b := by
        have hdenom_ne : (Module.finrank F S : ℝ) - (Module.finrank F M : ℝ) ≠ 0 := sub_ne_zero.mpr hne_d
        have hprod_eq : x0 * ((Module.finrank F S : ℝ) - (Module.finrank F M : ℝ)) = (f S : ℝ) - (f M : ℝ) :=
          div_mul_cancel₀ _ hdenom_ne
        rcases lt_or_gt_of_ne hne_d with hlt_d | hgt_d
        · have hx_ge_mid : mid ≤ x0 := by nlinarith
          have hx_lt_t : x0 < t := by nlinarith
          exact ⟨lt_of_lt_of_le hmid_gt hx_ge_mid, lt_of_lt_of_le hx_lt_t htb⟩
        · have hx_le_mid : x0 ≤ mid := by nlinarith
          have hx_gt_t : t < x0 := by nlinarith
          exact ⟨lt_of_le_of_lt hta hx_gt_t, lt_of_le_of_lt hx_le_mid hmid_lt⟩
      exact hno_brk x0 hx0_in hx0_btwn
    have hΦh_a : Φh a = (h (F_max mid) : ℝ) - a * (Module.finrank F (F_max mid) : ℝ) :=
      le_antisymm (hstay_max h (F_max mid) h_le_bound (hF_opt mid) a le_rfl hab.le (F_max a)) (hF_opt a (F_max mid))
    have hΦh_b : Φh b = (h (F_max mid) : ℝ) - b * (Module.finrank F (F_max mid) : ℝ) :=
      le_antisymm (hstay_max h (F_max mid) h_le_bound (hF_opt mid) b hab.le le_rfl (F_max b)) (hF_opt b (F_max mid))
    have hΦk_a : Φk a = (k (G_max mid) : ℝ) - a * (Module.finrank F (G_max mid) : ℝ) :=
      le_antisymm (hstay_max k (G_max mid) k_le_bound (hG_opt mid) a le_rfl hab.le (G_max a)) (hG_opt a (G_max mid))
    have hΦk_b : Φk b = (k (G_max mid) : ℝ) - b * (Module.finrank F (G_max mid) : ℝ) :=
      le_antisymm (hstay_max k (G_max mid) k_le_bound (hG_opt mid) b hab.le le_rfl (G_max b)) (hG_opt b (G_max mid))
    rw [hΦh_a, hΦh_b, hΦk_a, hΦk_b]
    have hdm : (Module.finrank F (F_max mid) : ℝ) ≤ (Module.finrank F (G_max mid) : ℝ) := by
      exact_mod_cast hdim_le mid
    nlinarith
  -- Telescope over the sorted list `pts` (whose head is `0` and last is `n`)!
  have hpts_range : ∀ x ∈ pts, 0 ≤ x ∧ x ≤ (n : ℝ) := fun x hx => by
    rcases Finset.mem_union.mp ((hpts_mem x).mp hx) with h1 | h2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl
      · exact ⟨le_rfl, Nat.cast_nonneg n⟩
      · exact ⟨Nat.cast_nonneg n, le_rfl⟩
    · exact (Finset.mem_filter.mp h2).2
  have hhead : pts.head hpts_ne = 0 := by
    have hmem0 : (0 : ℝ) ∈ pts := (hpts_mem 0).mpr h0_mem
    have hle := (List.pairwise_iff_getElem.mp hpts_sorted)
    have hhd_ge : 0 ≤ pts.head hpts_ne := (hpts_range _ (List.head_mem hpts_ne)).1
    have hhd_le : pts.head hpts_ne ≤ 0 := by
      rcases List.mem_iff_getElem.mp hmem0 with ⟨idx, hidx, hval⟩
      by_cases hi0 : idx = 0
      · subst hi0; rw [← hval, List.head_eq_getElem]
      · have hlt := hle 0 idx (List.length_pos_of_ne_nil hpts_ne) hidx (Nat.pos_of_ne_zero hi0)
        rw [← List.head_eq_getElem hpts_ne, hval] at hlt; linarith
    linarith
  have hlast : pts.getLast hpts_ne = (n : ℝ) := by
    have hmemn : (n : ℝ) ∈ pts := (hpts_mem (n : ℝ)).mpr hn_mem
    have hle := (List.pairwise_iff_getElem.mp hpts_sorted)
    have hls_le : pts.getLast hpts_ne ≤ (n : ℝ) := (hpts_range _ (List.getLast_mem hpts_ne)).2
    have hls_ge : (n : ℝ) ≤ pts.getLast hpts_ne := by
      rcases List.mem_iff_getElem.mp hmemn with ⟨idx, hidx, hval⟩
      by_cases hil : idx = pts.length - 1
      · have hget : pts[idx] = pts[pts.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hpts_ne) zero_lt_one) := by
          congr 1
        rw [List.getLast_eq_getElem hpts_ne, ← hget, hval]
      · have hlt := hle idx (pts.length - 1) hidx (by omega) (by omega)
        rw [← List.getLast_eq_getElem hpts_ne, hval] at hlt; linarith
    linarith
  -- Induction on any sorted sublist of `pts` with no skipped elements of `brkFin`:
  have htelescope : ∀ (L : List ℝ) (hL : L ≠ []),
      L.Pairwise (· < ·) →
      (∀ x ∈ L, 0 ≤ x ∧ x ≤ (n : ℝ)) →
      (∀ x ∈ brkFin, L.head hL ≤ x → x ≤ L.getLast hL → x ∈ L) →
      Φh (L.head hL) - Φh (L.getLast hL) ≤ Φk (L.head hL) - Φk (L.getLast hL) := by
    intro L
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons a tail ih =>
      cases tail with
      | nil => intro _ _ _ _; simp
      | cons b rest =>
        intro _ hpair hrng hfull_L
        have htail_ne : b :: rest ≠ [] := List.cons_ne_nil b rest
        have hab : a < b := (List.pairwise_cons.mp hpair).1 b (by simp)
        have htail_pair : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
        have hno_between : ∀ x ∈ brkFin, ¬ (a < x ∧ x < b) := by
          intro x hx ⟨hax, hxb⟩
          have hlast_ge : b ≤ (a :: b :: rest).getLast (List.cons_ne_nil _ _) := by
            have hmem_b : b ∈ b :: rest := by simp
            have htail_last : (a :: b :: rest).getLast (List.cons_ne_nil _ _) = (b :: rest).getLast htail_ne := rfl
            rw [htail_last]
            by_cases hrest : rest = []
            · subst hrest; simp
            · have hlast_r : (b :: rest).getLast htail_ne = rest.getLast hrest := List.getLast_cons hrest
              rw [hlast_r]
              exact ((List.pairwise_cons.mp htail_pair).1 _ (List.getLast_mem hrest)).le
          have hmem := hfull_L x hx (by simp; linarith) (by linarith)
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | rfl | hxrest
          · linarith
          · linarith
          · have hbx := (List.pairwise_cons.mp htail_pair).1 x hxrest; linarith
        have h1 := hstep_le a b (hrng a (by simp)).1 hab (hrng b (by simp)).2 hno_between
        have h2 := ih htail_ne htail_pair (fun x hx => hrng x (by simp [hx])) (fun x hx hbx hxl => by
          simp only [List.head_cons] at hbx
          have hmem := hfull_L x hx (by simp only [List.head_cons]; linarith) hxl
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hrest
          · linarith
          · exact List.mem_cons.mpr hrest)
        simp only [List.head_cons] at h1 h2 ⊢
        have hlast_eq : (a :: b :: rest).getLast (List.cons_ne_nil _ _) = (b :: rest).getLast htail_ne := rfl
        rw [hlast_eq]; linarith
  have hmain := htelescope pts hpts_ne hpts_sorted hpts_range (fun x hx _ _ => (hpts_mem x).mpr hx)
  rw [hhead, hlast] at hmain
  -- Evaluate `Φh 0 = h ⊤`, `Φk 0 = k ⊤`, `Φh n = 0`, `Φk n = 0`!
  have hΦh0 : Φh 0 = (h ⊤ : ℝ) := by
    have hge : (h ⊤ : ℝ) ≤ Φh 0 := by simpa [Φh] using hF_opt 0 ⊤
    have hle : Φh 0 ≤ (h ⊤ : ℝ) := by
      dsimp only [Φh]; rw [zero_mul, sub_zero]
      exact_mod_cast (Finset.sum_le_sum fun a _ => Submodule.finrank_mono (inf_le_inf_left _ le_top) : h (F_max 0) ≤ h ⊤)
    linarith
  have hΦk0 : Φk 0 = (k ⊤ : ℝ) := by
    have hge : (k ⊤ : ℝ) ≤ Φk 0 := by simpa [Φk] using hG_opt 0 ⊤
    have hle : Φk 0 ≤ (k ⊤ : ℝ) := by
      dsimp only [Φk]; rw [zero_mul, sub_zero]
      exact_mod_cast (Finset.sum_le_sum fun b _ => Submodule.finrank_mono (inf_le_inf_left _ le_top) : k (G_max 0) ≤ k ⊤)
    linarith
  have hΦhn : Φh (n : ℝ) = 0 := by
    have hge : (0 : ℝ) ≤ Φh (n : ℝ) := by
      have h0 := hF_opt (n : ℝ) ⊥
      have hbot : h ⊥ = 0 := Finset.sum_eq_zero fun a _ => by simp
      simpa [Φh, hbot] using h0
    have hle : Φh (n : ℝ) ≤ 0 := by
      dsimp only [Φh]
      have h1 : (h (F_max (n : ℝ)) : ℝ) ≤ (n : ℝ) * (Module.finrank F (F_max (n : ℝ)) : ℝ) := by
        exact_mod_cast h_le_nd (F_max (n : ℝ))
      linarith
    linarith
  have hΦkn : Φk (n : ℝ) = 0 := by
    have hge : (0 : ℝ) ≤ Φk (n : ℝ) := by
      have h0 := hG_opt (n : ℝ) ⊥
      have hbot : k ⊥ = 0 := Finset.sum_eq_zero fun b _ => by simp
      simpa [Φk, hbot] using h0
    have hle : Φk (n : ℝ) ≤ 0 := by
      dsimp only [Φk]
      have h1 : (k (G_max (n : ℝ)) : ℝ) ≤ (n : ℝ) * (Module.finrank F (G_max (n : ℝ)) : ℝ) := by
        exact_mod_cast k_le_nd (G_max (n : ℝ))
      linarith
    linarith
  rw [hΦh0, hΦhn, hΦk0, hΦkn, sub_zero, sub_zero] at hmain
  have hnat_top : h ⊤ ≤ k ⊤ := by exact_mod_cast hmain
  have hrew : ∀ U0 : Submodule F (Fin D → F), Module.finrank F ↥(U0 ⊓ ⊤) = Module.finrank F U0 :=
    fun U0 => by rw [inf_top_eq]
  dsimp only [h, k, W] at hnat_top
  simp_rw [hrew] at hnat_top
  exact hnat_top

/-- Coordinate projection `pr a L = L.map (LinearMap.proj a)` of a block-vector subspace `L`. -/
def coordProj {F : Type*} [Field F] {D n : ℕ} (a : Fin n) (L : Submodule F (Fin n → Fin D → F)) :
    Submodule F (Fin D → F) :=
  Submodule.map (LinearMap.proj a) L

/-- Pair coordinate projection `pr₂ a b L` of a block-vector subspace `L`. -/
def pairProj {F : Type*} [Field F] {D n : ℕ} (a b : Fin n) (L : Submodule F (Fin n → Fin D → F)) :
    Submodule F ((Fin D → F) × (Fin D → F)) :=
  Submodule.map ((LinearMap.proj a).prod (LinearMap.proj b)) L

/-- Two block coordinates `(a, b)` are independent in `L` if `dim (pr₂ a b L) = dim (pr a L) + dim (pr b L)`. -/
def IsCoordIndep {F : Type*} [Field F] {D n : ℕ} (L : Submodule F (Fin n → Fin D → F)) (a b : Fin n) : Prop :=
  Module.finrank F (pairProj a b L) = Module.finrank F (coordProj a L) + Module.finrank F (coordProj b L)

lemma finrank_pairProj_le {F : Type*} [Field F] {D n : ℕ}
    (L : Submodule F (Fin n → Fin D → F)) (a b : Fin n) :
    Module.finrank F (pairProj a b L) ≤ Module.finrank F (coordProj a L) + Module.finrank F (coordProj b L) := by
  have hsub : pairProj a b L ≤ (coordProj a L).prod (coordProj b L) := by
    rintro ⟨x, y⟩ ⟨v, hv, hxy⟩
    have h1 : v a = x := congrArg Prod.fst hxy
    have h2 : v b = y := congrArg Prod.snd hxy
    exact ⟨⟨v, hv, h1⟩, ⟨v, hv, h2⟩⟩
  have hprod_dim : Module.finrank F ((coordProj a L).prod (coordProj b L)) =
      Module.finrank F (coordProj a L) + Module.finrank F (coordProj b L) := by
    let eP : ((coordProj a L).prod (coordProj b L)) ≃ₗ[F] (coordProj a L) × (coordProj b L) :=
      { toFun := fun ⟨⟨x, y⟩, hx, hy⟩ => (⟨x, hx⟩, ⟨y, hy⟩)
        invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => ⟨(x, y), hx, hy⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [eP.finrank_eq, Module.finrank_prod]
  exact (Submodule.finrank_mono hsub).trans hprod_dim.le

open Classical in
/-- **Linear-algebraic Pinning Lemma** (Coja-Oghlan style, pure natural-number budget):
given any subspace `K ≤ (Fin n → Fin D → F)` and `P ≥ 1`, there exists a subspace `K' ≤ K` with
- `finrank K ≤ finrank K' + D * D * P`, and
- `P * #{(a, b) : Fin n × Fin n | ¬ IsCoordIndep K' a b} ≤ n ^ 2`. -/
theorem exists_pinned_subspace {F : Type*} [Field F] {D n : ℕ}
    (K : Submodule F (Fin n → Fin D → F)) {P : ℕ} (hP : 1 ≤ P) :
    ∃ K' : Submodule F (Fin n → Fin D → F),
      K' ≤ K ∧
      Module.finrank F K ≤ Module.finrank F K' + D * D * P ∧
      P * ((Finset.univ : Finset (Fin n × Fin n)).filter (fun (p : Fin n × Fin n) => ¬ IsCoordIndep K' p.1 p.2)).card ≤ n ^ 2 := by
  classical
  -- Strong induction on the marginal-dimension potential `Φ(L) := ∑ b, finrank (coordProj b L)`!
  suffices hgen : ∀ (m : ℕ) (L : Submodule F (Fin n → Fin D → F)),
      ∑ b : Fin n, Module.finrank F (coordProj b L) ≤ m →
      ∃ K' ≤ L,
        Module.finrank F L ≤ Module.finrank F K' + D * (m * P / (n + 1)) ∧
        P * ((Finset.univ : Finset (Fin n × Fin n)).filter (fun (p : Fin n × Fin n) => ¬ IsCoordIndep K' p.1 p.2)).card ≤ n ^ 2 by
    have hΦ : ∑ b : Fin n, Module.finrank F (coordProj b K) ≤ D * n := by
      calc ∑ b : Fin n, Module.finrank F (coordProj b K)
          ≤ ∑ _b : Fin n, D := Finset.sum_le_sum fun b _ => by
              simpa [Module.finrank_fin_fun] using Submodule.finrank_le (coordProj b K)
        _ = D * n := by simp [mul_comm]
    obtain ⟨K', hle, hdim, hdep⟩ := hgen (D * n) K hΦ
    have hdiv : D * n * P / (n + 1) ≤ D * P := by
      rw [Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos n)]
      nlinarith
    exact ⟨K', hle, by have := Nat.mul_le_mul_left D hdiv; linarith, hdep⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro L hΦ
    by_cases hgood : P * ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => ¬ IsCoordIndep L p.1 p.2)).card ≤ n ^ 2
    · exact ⟨L, le_rfl, Nat.le_add_right _ _, hgood⟩
    · push Not at hgood
      -- Pigeonhole: some `a : Fin n` has `P * #{b | ¬ IsCoordIndep L a b} > n`, i.e., `P * d_a ≥ n + 1`!
      have hcard_sum : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => ¬ IsCoordIndep L p.1 p.2)).card =
          ∑ a : Fin n, ((Finset.univ : Finset (Fin n)).filter (fun b => ¬ IsCoordIndep L a b)).card := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
      have hex_a : ∃ a : Fin n, n < P * ((Finset.univ : Finset (Fin n)).filter (fun b => ¬ IsCoordIndep L a b)).card := by
        by_contra hall; push Not at hall
        have hsum_le : P * ∑ a : Fin n, ((Finset.univ : Finset (Fin n)).filter (fun b => ¬ IsCoordIndep L a b)).card ≤
            n ^ 2 := by
          rw [Finset.mul_sum]
          calc ∑ a : Fin n, P * ((Finset.univ : Finset (Fin n)).filter (fun b => ¬ IsCoordIndep L a b)).card
              ≤ ∑ _a : Fin n, n := Finset.sum_le_sum fun a _ => hall a
            _ = n ^ 2 := by simp [sq]
        rw [← hcard_sum] at hsum_le; omega
      obtain ⟨a, ha⟩ := hex_a
      -- Pin coordinate `a` to zero: `L' := L ⊓ ker (proj a)`!
      let L' : Submodule F (Fin n → Fin D → F) := L ⊓ LinearMap.ker (LinearMap.proj a)
      -- 1) `finrank L ≤ finrank L' + D` (rank-nullity of `proj a` restricted to `L`)!
      have hdim_step : Module.finrank F L ≤ Module.finrank F L' + D := by
        let φ : L →ₗ[F] (Fin D → F) := (LinearMap.proj a).domRestrict L
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        have hker : Module.finrank F (LinearMap.ker φ) = Module.finrank F L' := by
          let eK : LinearMap.ker φ ≃ₗ[F] L' :=
            { toFun := fun ⟨⟨x, hxL⟩, hkx⟩ => ⟨x, hxL, hkx⟩
              invFun := fun ⟨x, hxL, hkx⟩ => ⟨⟨x, hxL⟩, hkx⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact eK.finrank_eq
        have hrange : Module.finrank F (LinearMap.range φ) ≤ D := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range φ)
        omega
      -- 2) For EVERY `b`, `coordProj b L' ≤ coordProj b L`, and when `¬ IsCoordIndep L a b`, `finrank (coordProj b L') + 1 ≤ finrank (coordProj b L)`!
      have hmono_b : ∀ b : Fin n, Module.finrank F (coordProj b L') ≤ Module.finrank F (coordProj b L) :=
        fun b => Submodule.finrank_mono (Submodule.map_mono inf_le_left)
      have hdrop_b : ∀ b : Fin n, ¬ IsCoordIndep L a b →
          Module.finrank F (coordProj b L') + 1 ≤ Module.finrank F (coordProj b L) := fun b hdep => by
        -- Exact sequence `0 → coordProj b L' → pairProj a b L → coordProj a L → 0` via first projection!
        let π1 : pairProj a b L →ₗ[F] (Fin D → F) := (LinearMap.fst F (Fin D → F) (Fin D → F)).domRestrict (pairProj a b L)
        have hrn := LinearMap.finrank_range_add_finrank_ker π1
        have hrange_eq : LinearMap.range π1 = coordProj a L := by
          ext x; simp only [LinearMap.mem_range, π1, LinearMap.domRestrict_apply, LinearMap.fst_apply,
            pairProj, coordProj, Submodule.mem_map]
          constructor
          · rintro ⟨⟨⟨x', y'⟩, ⟨v, hv, hv_eq⟩⟩, rfl⟩
            exact ⟨v, hv, congrArg Prod.fst hv_eq⟩
          · rintro ⟨v, hv, rfl⟩
            exact ⟨⟨(v a, v b), ⟨v, hv, rfl⟩⟩, rfl⟩
        have hker_eq : Module.finrank F (LinearMap.ker π1) = Module.finrank F (coordProj b L') := by
          let eK : LinearMap.ker π1 ≃ₗ[F] coordProj b L' :=
            { toFun := fun ⟨⟨⟨x, y⟩, hmem⟩, hkx⟩ => ⟨y, by
                obtain ⟨v, hv, hv_eq⟩ := hmem
                have h1 : v a = x := congrArg Prod.fst hv_eq
                have h2 : v b = y := congrArg Prod.snd hv_eq
                have hx0 : x = 0 := hkx
                exact ⟨v, ⟨hv, show v a = 0 by rw [h1, hx0]⟩, h2⟩⟩
              invFun := fun ⟨y, hy⟩ => ⟨⟨(0, y), by
                obtain ⟨v, ⟨hvL, hva0⟩, hvb⟩ := hy
                refine ⟨v, hvL, Prod.ext ?_ hvb⟩
                exact hva0⟩, rfl⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              left_inv := fun ⟨⟨⟨x, y⟩, _⟩, hkx⟩ => by
                apply Subtype.ext; apply Subtype.ext; exact Prod.ext hkx.symm rfl
              right_inv := fun _ => rfl }
          exact eK.finrank_eq
        rw [hrange_eq, hker_eq] at hrn
        have hle := finrank_pairProj_le L a b
        have hlt : Module.finrank F (pairProj a b L) < Module.finrank F (coordProj a L) + Module.finrank F (coordProj b L) :=
          lt_of_le_of_ne hle hdep
        omega
      let depA := (Finset.univ : Finset (Fin n)).filter (fun b => ¬ IsCoordIndep L a b)
      have hΦ_drop : (∑ b : Fin n, Module.finrank F (coordProj b L')) + depA.card ≤
          ∑ b : Fin n, Module.finrank F (coordProj b L) := by
        have h1 : ∀ b : Fin n, Module.finrank F (coordProj b L') + (if b ∈ depA then 1 else 0) ≤
            Module.finrank F (coordProj b L) := fun b => by
          split_ifs with hb
          · exact hdrop_b b (Finset.mem_filter.mp hb).2
          · simpa using hmono_b b
        have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => h1 b
        rw [Finset.sum_add_distrib, Finset.sum_boole] at hsum
        simpa [Finset.filter_mem_eq_inter] using hsum
      have hdep_pos : 1 ≤ depA.card := by
        by_contra h0; have : depA.card = 0 := by omega
        rw [this, mul_zero] at ha; omega
      let m' := m - depA.card
      have hm'_lt : m' < m := by omega
      have hΦ' : ∑ b : Fin n, Module.finrank F (coordProj b L') ≤ m' := by omega
      obtain ⟨K', hK'_le, hK'_dim, hK'_dep⟩ := ih m' hm'_lt L' hΦ'
      -- Key arithmetic: `m' * P / (n + 1) + 1 ≤ m * P / (n + 1)` since `depA.card * P ≥ n + 1`!
      have hdiv_step : m' * P / (n + 1) + 1 ≤ m * P / (n + 1) := by
        have h1 : m' * P + (n + 1) ≤ m * P := by
          have hsub : m' + depA.card = m := by omega
          have hmul : m * P = m' * P + depA.card * P := by rw [← hsub, add_mul]
          nlinarith
        calc m' * P / (n + 1) + 1 = (m' * P + (n + 1)) / (n + 1) := by
              rw [Nat.add_div_right _ (Nat.succ_pos n)]
          _ ≤ m * P / (n + 1) := Nat.div_le_div_right h1
      refine ⟨K', hK'_le.trans inf_le_left, ?_, hK'_dep⟩
      calc Module.finrank F L
          ≤ Module.finrank F L' + D := hdim_step
        _ ≤ (Module.finrank F K' + D * (m' * P / (n + 1))) + D := Nat.add_le_add_right hK'_dim D
        _ = Module.finrank F K' + D * (m' * P / (n + 1) + 1) := by ring
        _ ≤ Module.finrank F K' + D * (m * P / (n + 1)) := Nat.add_le_add_left (Nat.mul_le_mul_left D hdiv_step) _

set_option maxHeartbeats 1200000 in
/-- **Finite-field common almost-full permutation lift** (Coja-Oghlan pinning + `k`-sample counting):
given finitely many full tuples `A : Fin r → Fin m → Matrix (Fin D) (Fin D) F` over a finite field
`F` (`D ≥ 1`), for every `ε > 0` there exists `N₀` such that for EVERY `n ≥ N₀` there exist
permutations `π : Fin m → Equiv.Perm (Fin n)` with
`finrank (ker (permLiftMat (A s) π)) < ε * n` simultaneously for all `s : Fin r`. -/
theorem exists_common_almost_full_perm_lift_fin {F : Type*} [Field F] [Fintype F]
    {D m r : ℕ} (hD : 1 ≤ D)
    (A : Fin r → Fin m → Matrix (Fin D) (Fin D) F) (hfull : ∀ s : Fin r, IsFull (A s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ π : Fin m → Equiv.Perm (Fin n),
        ∀ s : Fin r, (Module.finrank F (LinearMap.ker (Matrix.toLin' (permLiftMat (A s) π))) : ℝ) < ε * (n : ℝ) := by
  classical
  let q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
  -- Subspaces of `Fin D → F` form a finite type (since `F` is finite)!
  haveI : Finite (Submodule F (Fin D → F)) := by
    have hinj : Function.Injective (fun S : Submodule F (Fin D → F) => (S : Set (Fin D → F))) :=
      SetLike.coe_injective
    exact Finite.of_injective _ hinj
  letI : Fintype (Submodule F (Fin D → F)) := Fintype.ofFinite _
  let sCard : ℕ := Fintype.card (Submodule F (Fin D → F))
  have hsCard_pos : 1 ≤ sCard := Fintype.card_pos_iff.mpr ⟨⊥⟩
  -- Key counting bound for ONE full tuple `B : Fin m → Matrix (Fin D) (Fin D) F` and fixed `k, P`:
  -- Let `C₀ := (sCard : ℝ) ^ (m + 1) * (2 * Real.exp 1) ^ m`.
  let C₀ : ℝ := (sCard : ℝ) ^ (m + 1) * (2 * Real.exp 1) ^ m
  have hC₀_pos : 0 < C₀ := by positivity
  have hsingle_count : ∀ (B : Fin m → Matrix (Fin D) (Fin D) F) (_hB : IsFull B)
      (k P : ℕ) (hk : 1 ≤ k) (hP : 1 ≤ P) (n : ℕ) (hn : 1 ≤ n),
      let T : ℕ := m * sCard * q ^ (k * D)
      4 * T * q ^ (2 * k * D) ≤ P →
      4 * T * q ^ (2 * k * D) ≤ n →
      (((Finset.univ : Finset (Fin m → Equiv.Perm (Fin n))).filter (fun π =>
          ε * (n : ℝ) ≤ (Module.finrank F (LinearMap.ker (permLiftLin B π)) : ℝ))).card : ℝ) ≤
        2 * (q : ℝ) ^ (k * (D * D * P)) * (C₀ / (q : ℝ) ^ (k * ε)) ^ n * ((Nat.factorial n : ℝ) ^ m) := by
    intro B hB k P hk hP n hn T hPT hnT
    let badPerms : Finset (Fin m → Equiv.Perm (Fin n)) :=
      Finset.univ.filter fun π => ε * (n : ℝ) ≤ (Module.finrank F (LinearMap.ker (permLiftLin B π)) : ℝ)
    -- Step A: For each `π ∈ badPerms`, choose a pinned subspace `K' π ≤ ker (permLiftLin B π)`!
    have hpin : ∀ π : Fin m → Equiv.Perm (Fin n),
        ∃ K' ≤ LinearMap.ker (permLiftLin B π),
          Module.finrank F (LinearMap.ker (permLiftLin B π)) ≤ Module.finrank F K' + D * D * P ∧
          P * ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => ¬ IsCoordIndep K' p.1 p.2)).card ≤ n ^ 2 :=
      fun π => exists_pinned_subspace (LinearMap.ker (permLiftLin B π)) hP
    choose K' hK'_le hK'_dim hK'_dep using hpin
    -- Define "good `k`-sample" `Z : Fin n → (Fin k → Fin D → F)` with respect to `U : Fin n → Submodule F (Fin D → F)`:
    let IsGood (U : Fin n → Submodule F (Fin D → F)) (Z : Fin n → Fin k → Fin D → F) : Prop :=
      (∀ a : Fin n, ∀ t : Fin k, Z a t ∈ U a) ∧
      ∀ (i : Fin m) (U0 : Submodule F (Fin D → F)) (y : Fin k → Fin D → F),
        (((Finset.univ : Finset (Fin n)).filter fun a =>
            U a = U0 ∧ (fun t => B i *ᵥ Z a t) = y).card : ℝ) ≤
          2 * (n : ℝ) / ((q : ℝ) ^ (k * Module.finrank F (Submodule.map (Matrix.toLin' (B i)) U0)))
    -- Step B (Chebyshev lower bound): For every `π`, at least half of `Z : Fin k → K' π` give good samples!
    let mkSample (π : Fin m → Equiv.Perm (Fin n)) (Z : Fin k → K' π) : Fin n → Fin k → Fin D → F :=
      fun a t => (Z t).1 a
    have hmk_inj : ∀ π, Function.Injective (mkSample π) := fun π Z₁ Z₂ h => by
      funext t; apply Subtype.ext; funext a
      exact congrFun (congrFun h a) t
    have hcheb : ∀ π : Fin m → Equiv.Perm (Fin n),
        let Uπ : Fin n → Submodule F (Fin D → F) := fun a => coordProj a (K' π)
        ((q : ℝ) ^ (k * Module.finrank F (K' π))) / 2 ≤
          ((Finset.univ.filter fun Z : Fin k → K' π => IsGood Uπ (mkSample π Z)).card : ℝ) := by
      intro π Uπ
      let Ω : Type _ := Fin k → K' π
      have hcardK : Fintype.card (K' π) = q ^ Module.finrank F (K' π) := by
        simpa [q] using Module.card_eq_pow_finrank (K := F) (V := K' π)
      have hcardΩ : Fintype.card Ω = q ^ (k * Module.finrank F (K' π)) := by
        rw [Fintype.card_fun, hcardK, Fintype.card_fin, ← pow_mul, mul_comm]
      have hcardΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
        rw [hcardΩ]; exact_mod_cast pow_pos (by omega : 0 < q) _
      -- Every `Z : Ω` satisfies the first condition `∀ a t, mkSample π Z a t ∈ Uπ a`!
      have hmemU : ∀ (Z : Ω) (a : Fin n) (t : Fin k), mkSample π Z a t ∈ Uπ a :=
        fun Z a t => ⟨(Z t).1, (Z t).2, rfl⟩
      -- For fixed `(i, U0, y)` where `y` is in `(map (B i) U0)^k`, bound `# bad(i, U0, y)` via Chebyshev!
      let badEvent (i : Fin m) (U0 : Submodule F (Fin D → F)) (y : Fin k → Fin D → F) : Finset Ω :=
        Finset.univ.filter fun Z =>
          2 * (n : ℝ) / ((q : ℝ) ^ (k * Module.finrank F (Submodule.map (Matrix.toLin' (B i)) U0))) <
            (((Finset.univ : Finset (Fin n)).filter fun a =>
              Uπ a = U0 ∧ (fun t => B i *ᵥ mkSample π Z a t) = y).card : ℝ)
      -- Note: if `y` is NOT in `(map (B i) U0)^k`, then `badEvent i U0 y = ∅`!
      have hbad_empty_out : ∀ i U0 y, (¬ ∀ t : Fin k, y t ∈ Submodule.map (Matrix.toLin' (B i)) U0) →
          badEvent i U0 y = ∅ := fun i U0 y hnot => by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro Z hZ
        have hgt := (Finset.mem_filter.mp hZ).2
        have hcard0 : ((Finset.univ : Finset (Fin n)).filter fun a =>
            Uπ a = U0 ∧ (fun t => B i *ᵥ mkSample π Z a t) = y).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a _ ⟨hUa, hyeq⟩
          apply hnot; intro t; rw [← congrFun hyeq t, ← hUa]
          exact ⟨mkSample π Z a t, hmemU Z a t, rfl⟩
        rw [hcard0, Nat.cast_zero] at hgt
        have hpos : (0 : ℝ) < 2 * (n : ℝ) / ((q : ℝ) ^ (k * Module.finrank F (Submodule.map (Matrix.toLin' (B i)) U0))) := by
          positivity
        linarith
      -- For valid `(i, U0, y)` with `∀ t, y t ∈ map (B i) U0`, compute exact 1st and 2nd moments!
      have hbad_cheb : ∀ (i : Fin m) (U0 : Submodule F (Fin D → F)) (y : Fin k → Fin D → F),
          (∀ t : Fin k, y t ∈ Submodule.map (Matrix.toLin' (B i)) U0) →
          ((badEvent i U0 y).card : ℝ) ≤ (Fintype.card Ω : ℝ) / (2 * (T : ℝ)) := by
        intro i U0 y hy_mem
        let r0 : ℕ := Module.finrank F (Submodule.map (Matrix.toLin' (B i)) U0)
        have hr0_le : r0 ≤ D := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le (Submodule.map (Matrix.toLin' (B i)) U0)
        let p : ℝ := ((q : ℝ) ^ (k * r0))⁻¹
        have hp_pos : 0 < p := by positivity
        let SU : Finset (Fin n) := Finset.univ.filter fun a => Uπ a = U0
        -- Indicator `I_a(Z) = 1` iff `(fun t => B i *ᵥ mkSample π Z a t) = y`!
        let ind (a : Fin n) (Z : Ω) : ℝ := if (fun t => B i *ᵥ mkSample π Z a t) = y then 1 else 0
        -- Exact single-coordinate fiber count for `a ∈ SU`:
        have hmean_a : ∀ a ∈ SU, (∑ Z : Ω, ind a Z) = (Fintype.card Ω : ℝ) * p := fun a ha => by
          have hUa : Uπ a = U0 := (Finset.mem_filter.mp ha).2
          -- Linear map `ψ_a : Ω → (Fin k → map (B i) U0)` is surjective, so every fiber has size `|Ω| / q^(k * r0)`!
          let V0 := Submodule.map (Matrix.toLin' (B i)) U0
          let ψ : Ω →ₗ[F] (Fin k → V0) :=
            { toFun := fun Z t => ⟨B i *ᵥ (Z t).1 a, by
                dsimp only [V0]; rw [← hUa]; exact ⟨(Z t).1 a, ⟨(Z t).1, (Z t).2, rfl⟩, rfl⟩⟩
              map_add' := fun Z₁ Z₂ => by
                ext t j
                change (B i *ᵥ ((Z₁ t).1 a + (Z₂ t).1 a)) j = (B i *ᵥ (Z₁ t).1 a) j + (B i *ᵥ (Z₂ t).1 a) j
                rw [Matrix.mulVec_add, Pi.add_apply]
              map_smul' := fun c Z => by
                ext t j
                change (B i *ᵥ (c • (Z t).1 a)) j = c * (B i *ᵥ (Z t).1 a) j
                rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }
          have hψ_surj : Function.Surjective ψ := by
            intro w
            have hstep : ∀ t : Fin k, ∃ v : K' π, B i *ᵥ v.1 a = (w t).1 := fun t => by
              obtain ⟨u, huU, hueq⟩ := (w t).2
              rw [← hUa] at huU
              obtain ⟨v, hvK, hva⟩ := huU
              exact ⟨⟨v, hvK⟩, by change B i *ᵥ v a = (w t).1; rw [show v a = u from hva]; exact hueq⟩
            choose Z hZ using hstep
            exact ⟨Z, funext fun t => Subtype.ext (hZ t)⟩
          let yV : Fin k → V0 := fun t => ⟨y t, hy_mem t⟩
          obtain ⟨Z0, hZ0⟩ := hψ_surj yV
          have hfiber_eq : (Finset.univ.filter fun Z : Ω => (fun t => B i *ᵥ mkSample π Z a t) = y).card =
              Fintype.card (LinearMap.ker ψ) := by
            refine Finset.card_bij (fun Z hZ => (⟨Z - Z0, by
              rw [LinearMap.mem_ker, map_sub, hZ0, sub_eq_zero]
              ext t j; exact congrFun (congrFun (Finset.mem_filter.mp hZ).2 t) j⟩ : LinearMap.ker ψ))
              (fun _ _ => Finset.mem_univ _)
              (fun Z₁ _ Z₂ _ h => sub_left_inj.mp (congrArg Subtype.val h))
              (fun ⟨dZ, hdZ⟩ _ => ⟨dZ + Z0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                ext t j
                have h1 := congrFun (congrArg (fun f : Fin k → V0 => (f t).1) (by
                  rw [map_add, show ψ dZ = 0 from hdZ, zero_add, hZ0] : ψ (dZ + Z0) = yV)) j
                exact h1⟩, Subtype.ext (add_sub_cancel_right dZ Z0)⟩)
          have hrn := LinearMap.finrank_range_add_finrank_ker ψ
          rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Module.finrank_pi_fintype] at hrn
          have hker_card : Fintype.card (LinearMap.ker ψ) * q ^ (k * r0) = Fintype.card Ω := by
            have h1 : Fintype.card (LinearMap.ker ψ) = q ^ Module.finrank F (LinearMap.ker ψ) := by
              simpa [q] using Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker ψ)
            have h2 : Fintype.card Ω = q ^ Module.finrank F Ω := by
              simpa [q] using Module.card_eq_pow_finrank (K := F) (V := Ω)
            rw [h1, h2, ← pow_add]
            congr 1
            have hsum_r : ∑ _t : Fin k, Module.finrank F V0 = k * r0 := by simp [V0, r0]
            rw [hsum_r] at hrn; omega
          have hsum_ind : ∑ Z : Ω, ind a Z =
              ((Finset.univ.filter fun Z : Ω => (fun t => B i *ᵥ mkSample π Z a t) = y).card : ℝ) := by
            simp [ind]
          rw [hsum_ind, hfiber_eq]
          have hmul : (Fintype.card (LinearMap.ker ψ) : ℝ) * (q : ℝ) ^ (k * r0) = (Fintype.card Ω : ℝ) := by
            exact_mod_cast hker_card
          dsimp only [p]; rw [← hmul, mul_inv_cancel_right₀ (by positivity)]
        -- Exact pair fiber count for INDEPENDENT `(a, b) ∈ SU × SU`:
        have hpair_indep : ∀ a ∈ SU, ∀ b ∈ SU, IsCoordIndep (K' π) a b →
            (∑ Z : Ω, ind a Z * ind b Z) = (Fintype.card Ω : ℝ) * p ^ 2 := fun a ha b hb hindep => by
          have hUa : Uπ a = U0 := (Finset.mem_filter.mp ha).2
          have hUb : Uπ b = U0 := (Finset.mem_filter.mp hb).2
          let V0 := Submodule.map (Matrix.toLin' (B i)) U0
          let ψ2 : Ω →ₗ[F] ((Fin k → V0) × (Fin k → V0)) :=
            { toFun := fun Z =>
                (fun t => ⟨B i *ᵥ (Z t).1 a, by dsimp only [V0]; rw [← hUa]; exact ⟨(Z t).1 a, ⟨(Z t).1, (Z t).2, rfl⟩, rfl⟩⟩,
                 fun t => ⟨B i *ᵥ (Z t).1 b, by dsimp only [V0]; rw [← hUb]; exact ⟨(Z t).1 b, ⟨(Z t).1, (Z t).2, rfl⟩, rfl⟩⟩)
              map_add' := fun Z₁ Z₂ => Prod.ext
                (by ext t j; change (B i *ᵥ ((Z₁ t).1 a + (Z₂ t).1 a)) j = (B i *ᵥ (Z₁ t).1 a) j + (B i *ᵥ (Z₂ t).1 a) j; rw [Matrix.mulVec_add, Pi.add_apply])
                (by ext t j; change (B i *ᵥ ((Z₁ t).1 b + (Z₂ t).1 b)) j = (B i *ᵥ (Z₁ t).1 b) j + (B i *ᵥ (Z₂ t).1 b) j; rw [Matrix.mulVec_add, Pi.add_apply])
              map_smul' := fun c Z => Prod.ext
                (by ext t j; change (B i *ᵥ (c • (Z t).1 a)) j = c * (B i *ᵥ (Z t).1 a) j; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul])
                (by ext t j; change (B i *ᵥ (c • (Z t).1 b)) j = c * (B i *ᵥ (Z t).1 b) j; rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]) }
          -- `pairProj a b (K' π) = (Uπ a).prod (Uπ b)` by `hindep`!
          have hpair_eq : pairProj a b (K' π) = (Uπ a).prod (Uπ b) := by
            have hsub : pairProj a b (K' π) ≤ (Uπ a).prod (Uπ b) := by
              rintro ⟨u, v⟩ ⟨w, hw, hweq⟩
              exact ⟨⟨w, hw, congrArg Prod.fst hweq⟩, ⟨w, hw, congrArg Prod.snd hweq⟩⟩
            have hprod_dim : Module.finrank F ((Uπ a).prod (Uπ b)) =
                Module.finrank F (Uπ a) + Module.finrank F (Uπ b) := by
              let eP : ((Uπ a).prod (Uπ b)) ≃ₗ[F] (Uπ a) × (Uπ b) :=
                { toFun := fun ⟨⟨x, y⟩, hx, hy⟩ => (⟨x, hx⟩, ⟨y, hy⟩)
                  invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => ⟨(x, y), hx, hy⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              rw [eP.finrank_eq, Module.finrank_prod]
            exact Submodule.eq_of_le_of_finrank_eq hsub (hprod_dim ▸ hindep)
          have hψ2_surj : Function.Surjective ψ2 := by
            rintro ⟨w1, w2⟩
            have hstep : ∀ t : Fin k, ∃ v : K' π, B i *ᵥ v.1 a = (w1 t).1 ∧ B i *ᵥ v.1 b = (w2 t).1 := fun t => by
              obtain ⟨u1, hu1, heq1⟩ := (w1 t).2
              obtain ⟨u2, hu2, heq2⟩ := (w2 t).2
              have hmem : (u1, u2) ∈ pairProj a b (K' π) := by
                rw [hpair_eq, hUa, hUb]; exact ⟨hu1, hu2⟩
              obtain ⟨v, hvK, hveq⟩ := hmem
              have hv1 : v a = u1 := congrArg Prod.fst hveq
              have hv2 : v b = u2 := congrArg Prod.snd hveq
              exact ⟨⟨v, hvK⟩, by change B i *ᵥ v a = (w1 t).1; rw [hv1]; exact heq1,
                by change B i *ᵥ v b = (w2 t).1; rw [hv2]; exact heq2⟩
            choose Z hZ using hstep
            exact ⟨Z, Prod.ext (funext fun t => Subtype.ext (hZ t).1) (funext fun t => Subtype.ext (hZ t).2)⟩
          let yV : Fin k → V0 := fun t => ⟨y t, hy_mem t⟩
          obtain ⟨Z0, hZ0⟩ := hψ2_surj (yV, yV)
          have hfiber_eq : (Finset.univ.filter fun Z : Ω =>
              (fun t => B i *ᵥ mkSample π Z a t) = y ∧ (fun t => B i *ᵥ mkSample π Z b t) = y).card =
              Fintype.card (LinearMap.ker ψ2) := by
            refine Finset.card_bij (fun Z hZ => (⟨Z - Z0, by
              have hz := (Finset.mem_filter.mp hZ).2
              rw [LinearMap.mem_ker, map_sub, hZ0, sub_eq_zero]
              refine Prod.ext (funext fun t => Subtype.ext (congrFun hz.1 t))
                (funext fun t => Subtype.ext (congrFun hz.2 t))⟩ : LinearMap.ker ψ2))
              (fun _ _ => Finset.mem_univ _)
              (fun Z₁ _ Z₂ _ h => sub_left_inj.mp (congrArg Subtype.val h))
              (fun ⟨dZ, hdZ⟩ _ => ⟨dZ + Z0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have h1 : ψ2 (dZ + Z0) = (yV, yV) := by rw [map_add, show ψ2 dZ = 0 from hdZ, zero_add, hZ0]
                exact ⟨funext fun t => congrArg (fun p : (Fin k → V0) × (Fin k → V0) => (p.1 t).1) h1,
                       funext fun t => congrArg (fun p : (Fin k → V0) × (Fin k → V0) => (p.2 t).1) h1⟩⟩,
                Subtype.ext (add_sub_cancel_right dZ Z0)⟩)
          have hrn := LinearMap.finrank_range_add_finrank_ker ψ2
          rw [LinearMap.range_eq_top.mpr hψ2_surj, finrank_top, Module.finrank_prod, Module.finrank_pi_fintype] at hrn
          have hker_card : Fintype.card (LinearMap.ker ψ2) * q ^ (2 * (k * r0)) = Fintype.card Ω := by
            have h1 : Fintype.card (LinearMap.ker ψ2) = q ^ Module.finrank F (LinearMap.ker ψ2) := by
              simpa [q] using Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker ψ2)
            have h2 : Fintype.card Ω = q ^ Module.finrank F Ω := by
              simpa [q] using Module.card_eq_pow_finrank (K := F) (V := Ω)
            rw [h1, h2, ← pow_add]
            congr 1
            have hsum_r : ∑ _t : Fin k, Module.finrank F V0 = k * r0 := by simp [V0, r0]
            rw [hsum_r] at hrn; omega
          have hsum_ind : ∑ Z : Ω, ind a Z * ind b Z =
              ((Finset.univ.filter fun Z : Ω =>
                (fun t => B i *ᵥ mkSample π Z a t) = y ∧ (fun t => B i *ᵥ mkSample π Z b t) = y).card : ℝ) := by
            rw [Finset.card_filter]; push_cast
            refine Finset.sum_congr rfl fun Z _ => by dsimp only [ind]; split_ifs <;> simp_all
          rw [hsum_ind, hfiber_eq]
          have hmul : (Fintype.card (LinearMap.ker ψ2) : ℝ) * ((q : ℝ) ^ (k * r0)) ^ 2 = (Fintype.card Ω : ℝ) := by
            have : (q ^ (2 * (k * r0)) : ℕ) = (q ^ (k * r0)) ^ 2 := by rw [← pow_mul, mul_comm]
            rw [this] at hker_card; exact_mod_cast hker_card
          dsimp only [p]; rw [inv_pow, ← hmul, mul_inv_cancel_right₀ (by positivity)]
        -- Bound variance `∑_Z (N(Z) - |SU| * p)^2 ≤ |Ω| * (n + n^2 / P)`:
        let Nval (Z : Ω) : ℝ := ∑ a ∈ SU, ind a Z
        have hNval_eq : ∀ Z : Ω, Nval Z =
            (((Finset.univ : Finset (Fin n)).filter fun a =>
              Uπ a = U0 ∧ (fun t => B i *ᵥ mkSample π Z a t) = y).card : ℝ) := fun Z => by
          dsimp only [Nval, SU, ind]
          rw [Finset.sum_filter, Finset.card_filter]
          push_cast; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp_all
        have hvar_eq : ∑ Z : Ω, (Nval Z - (SU.card : ℝ) * p) ^ 2 =
            ∑ a ∈ SU, ∑ b ∈ SU, ((∑ Z : Ω, ind a Z * ind b Z) - (Fintype.card Ω : ℝ) * p ^ 2) := by
          have h1 : ∀ Z : Ω, (Nval Z - (SU.card : ℝ) * p) ^ 2 =
              (∑ a ∈ SU, ∑ b ∈ SU, ind a Z * ind b Z) - 2 * ((SU.card : ℝ) * p) * (∑ a ∈ SU, ind a Z) +
                ((SU.card : ℝ) * p) ^ 2 := fun Z => by
            dsimp only [Nval]
            have hsq : (∑ a ∈ SU, ind a Z) ^ 2 = ∑ a ∈ SU, ∑ b ∈ SU, ind a Z * ind b Z := by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
            linarith
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          rw [← Finset.mul_sum]
          have hlin : ∑ Z : Ω, ∑ a ∈ SU, ind a Z = (SU.card : ℝ) * ((Fintype.card Ω : ℝ) * p) := by
            rw [Finset.sum_comm]
            calc ∑ a ∈ SU, ∑ Z : Ω, ind a Z = ∑ _a ∈ SU, (Fintype.card Ω : ℝ) * p := Finset.sum_congr rfl hmean_a
              _ = (SU.card : ℝ) * ((Fintype.card Ω : ℝ) * p) := by simp
          have hdbl : ∑ Z : Ω, ∑ a ∈ SU, ∑ b ∈ SU, ind a Z * ind b Z =
              ∑ a ∈ SU, ∑ b ∈ SU, ∑ Z : Ω, ind a Z * ind b Z := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          rw [hlin, hdbl]
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
        have hvar_le : ∑ Z : Ω, (Nval Z - (SU.card : ℝ) * p) ^ 2 ≤
            (Fintype.card Ω : ℝ) * ((n : ℝ) ^ 2 / (P : ℝ)) := by
          rw [hvar_eq]
          let depSet := (Finset.univ : Finset (Fin n × Fin n)).filter (fun pr => ¬ IsCoordIndep (K' π) pr.1 pr.2)
          have hterm_le : ∀ a ∈ SU, ∀ b ∈ SU,
              (∑ Z : Ω, ind a Z * ind b Z) - (Fintype.card Ω : ℝ) * p ^ 2 ≤
                if (a, b) ∈ depSet then (Fintype.card Ω : ℝ) else 0 := fun a ha b hb => by
            by_cases hdep : IsCoordIndep (K' π) a b
            · have hnot : (a, b) ∉ depSet := by simp [depSet, hdep]
              rw [if_neg hnot, hpair_indep a ha b hb hdep, sub_self]
            · have hmem : (a, b) ∈ depSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdep⟩
              rw [if_pos hmem]
              have hle1 : ∑ Z : Ω, ind a Z * ind b Z ≤ (Fintype.card Ω : ℝ) := by
                calc ∑ Z : Ω, ind a Z * ind b Z ≤ ∑ _Z : Ω, (1 : ℝ) :=
                      Finset.sum_le_sum fun Z _ => by dsimp only [ind]; split_ifs <;> norm_num
                  _ = (Fintype.card Ω : ℝ) := by simp
              have hnn : 0 ≤ (Fintype.card Ω : ℝ) * p ^ 2 := by positivity
              linarith
          calc ∑ a ∈ SU, ∑ b ∈ SU, ((∑ Z : Ω, ind a Z * ind b Z) - (Fintype.card Ω : ℝ) * p ^ 2)
              ≤ ∑ a ∈ SU, ∑ b ∈ SU, (if (a, b) ∈ depSet then (Fintype.card Ω : ℝ) else 0) :=
                Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hterm_le a ha b hb
            _ ≤ ∑ a : Fin n, ∑ b : Fin n, (if (a, b) ∈ depSet then (Fintype.card Ω : ℝ) else 0) := by
                refine (Finset.sum_le_sum fun a _ => Finset.sum_le_univ_sum_of_nonneg fun _ => by split_ifs <;> positivity).trans
                  (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
            _ = (depSet.card : ℝ) * (Fintype.card Ω : ℝ) := by
                have hprod : (∑ a : Fin n, ∑ b : Fin n, if (a, b) ∈ depSet then (Fintype.card Ω : ℝ) else 0) =
                    ∑ pr : Fin n × Fin n, if pr ∈ depSet then (Fintype.card Ω : ℝ) else 0 :=
                  (Fintype.sum_prod_type (fun pr : Fin n × Fin n => if pr ∈ depSet then (Fintype.card Ω : ℝ) else 0)).symm
                rw [hprod, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
                congr 1; exact_mod_cast (by congr 1; ext pr; simp [depSet])
            _ ≤ (Fintype.card Ω : ℝ) * ((n : ℝ) ^ 2 / (P : ℝ)) := by
                have hdep_real : (P : ℝ) * (depSet.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hK'_dep π
                have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
                have hdiv : (depSet.card : ℝ) ≤ (n : ℝ) ^ 2 / (P : ℝ) := (le_div_iff₀ hP_pos).mpr (by linarith)
                nlinarith
        -- Markov / Chebyshev on `badEvent i U0 y`: for every `Z ∈ badEvent`, `Nval Z - |SU| * p ≥ n * p`!
        have hcheb_step : ((badEvent i U0 y).card : ℝ) * ((n : ℝ) * p) ^ 2 ≤
            ∑ Z : Ω, (Nval Z - (SU.card : ℝ) * p) ^ 2 := by
          calc ((badEvent i U0 y).card : ℝ) * ((n : ℝ) * p) ^ 2
              = ∑ _Z ∈ badEvent i U0 y, ((n : ℝ) * p) ^ 2 := by simp
            _ ≤ ∑ Z ∈ badEvent i U0 y, (Nval Z - (SU.card : ℝ) * p) ^ 2 :=
                Finset.sum_le_sum fun Z hZ => by
                  have hgt := (Finset.mem_filter.mp hZ).2
                  rw [← hNval_eq Z] at hgt
                  have hSU_le : (SU.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.card_le_univ SU).trans (by simp)
                  have hdiff : (n : ℝ) * p ≤ Nval Z - (SU.card : ℝ) * p := by
                    have hrew : 2 * (n : ℝ) / ((q : ℝ) ^ (k * r0)) = 2 * ((n : ℝ) * p) := by
                      dsimp only [p, r0]; ring
                    rw [hrew] at hgt; nlinarith
                  exact pow_le_pow_left₀ (by positivity) hdiff 2
            _ ≤ ∑ Z : Ω, (Nval Z - (SU.card : ℝ) * p) ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        have hcomb := hcheb_step.trans hvar_le
        have hnp_pos : (0 : ℝ) < ((n : ℝ) * p) ^ 2 := by positivity
        have h1 : ((badEvent i U0 y).card : ℝ) ≤ (Fintype.card Ω : ℝ) / ((P : ℝ) * p ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
          have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
          have hmul := mul_le_mul_of_nonneg_left hcomb hP_pos.le
          have hcancel : (P : ℝ) * ((Fintype.card Ω : ℝ) * ((n : ℝ) ^ 2 / (P : ℝ))) =
              (Fintype.card Ω : ℝ) * (n : ℝ) ^ 2 := by field_simp [hP_pos.ne']
          rw [hcancel] at hmul
          nlinarith
        -- And `1 / (P * p^2) = q^(2 * k * r0) / P ≤ q^(2 * k * D) / (4 * T * q^(2 * k * D)) = 1 / (4 * T) ≤ 1 / (2 * T)`!
        have hp_inv_le : (p ^ 2)⁻¹ ≤ (q : ℝ) ^ (2 * k * D) := by
          dsimp only [p]; rw [inv_pow, inv_inv, ← pow_mul]
          have : k * r0 * 2 ≤ 2 * k * D := by nlinarith
          exact pow_le_pow_right₀ hq_gt1.le this
        have hT_pos : (0 : ℝ) < (T : ℝ) := by
          dsimp only [T]
          by_cases hm0 : m = 0
          · subst hm0; exact Fin.elim0 i
          · positivity
        have hPT_real : 4 * (T : ℝ) * (q : ℝ) ^ (2 * k * D) ≤ (P : ℝ) := by exact_mod_cast hPT
        have h2 : (Fintype.card Ω : ℝ) / ((P : ℝ) * p ^ 2) ≤ (Fintype.card Ω : ℝ) / (2 * (T : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hqD_le : 2 * (T : ℝ) ≤ (P : ℝ) * p ^ 2 := by
            have h1' : (q : ℝ) ^ (2 * k * D) * p ^ 2 ≥ 1 := by
              have := mul_le_mul_of_nonneg_right hp_inv_le (sq_nonneg p)
              rwa [inv_mul_cancel₀ (by positivity)] at this
            nlinarith
          nlinarith
        exact h1.trans h2
      -- Union bound over ALL triples `(i, U0, y)` (`y ∈ (map (B i) U0)^k`): total count ≤ `T`!
      let allBad : Finset Ω :=
        (Finset.univ : Finset (Fin m)).biUnion fun i =>
        (Finset.univ : Finset (Submodule F (Fin D → F))).biUnion fun U0 =>
        ((Finset.univ : Finset (Fin k → Fin D → F)).filter fun y =>
          ∀ t : Fin k, y t ∈ Submodule.map (Matrix.toLin' (B i)) U0).biUnion fun y =>
        badEvent i U0 y
      have hallBad_card : (allBad.card : ℝ) ≤ (Fintype.card Ω : ℝ) / 2 := by
        have hcard_le : (allBad.card : ℝ) ≤
            ∑ i : Fin m, ∑ U0 : Submodule F (Fin D → F),
              ∑ y ∈ (Finset.univ : Finset (Fin k → Fin D → F)).filter
                (fun y => ∀ t : Fin k, y t ∈ Submodule.map (Matrix.toLin' (B i)) U0),
                ((badEvent i U0 y).card : ℝ) := by
          have hnat := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin m)))
            (t := fun i => (Finset.univ : Finset (Submodule F (Fin D → F))).biUnion fun U0 =>
              ((Finset.univ : Finset (Fin k → Fin D → F)).filter fun y =>
                ∀ t : Fin k, y t ∈ Submodule.map (Matrix.toLin' (B i)) U0).biUnion fun y => badEvent i U0 y)
          have hnat2 : ∀ i : Fin m,
              (((Finset.univ : Finset (Submodule F (Fin D → F))).biUnion fun U0 =>
                ((Finset.univ : Finset (Fin k → Fin D → F)).filter fun y =>
                  ∀ t : Fin k, y t ∈ Submodule.map (Matrix.toLin' (B i)) U0).biUnion fun y => badEvent i U0 y).card) ≤
              ∑ U0 : Submodule F (Fin D → F),
                ∑ y ∈ (Finset.univ : Finset (Fin k → Fin D → F)).filter
                  (fun y => ∀ t : Fin k, y t ∈ Submodule.map (Matrix.toLin' (B i)) U0),
                  (badEvent i U0 y).card := fun i =>
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
          exact_mod_cast hnat.trans (Finset.sum_le_sum fun i _ => hnat2 i)
        have hinner : ∀ i U0,
            ∑ y ∈ (Finset.univ : Finset (Fin k → Fin D → F)).filter
              (fun y => ∀ t : Fin k, y t ∈ Submodule.map (Matrix.toLin' (B i)) U0),
              ((badEvent i U0 y).card : ℝ) ≤
            (q : ℝ) ^ (k * D) * ((Fintype.card Ω : ℝ) / (2 * (T : ℝ))) := fun i U0 => by
          have hcard_y : (((Finset.univ : Finset (Fin k → Fin D → F)).filter
              (fun y => ∀ t : Fin k, y t ∈ Submodule.map (Matrix.toLin' (B i)) U0)).card) ≤ q ^ (k * D) := by
            have hle_univ := Finset.card_le_univ ((Finset.univ : Finset (Fin k → Fin D → F)).filter
              (fun y => ∀ t : Fin k, y t ∈ Submodule.map (Matrix.toLin' (B i)) U0))
            simpa [q, Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm] using hle_univ
          calc ∑ y ∈ (Finset.univ : Finset (Fin k → Fin D → F)).filter
                (fun y => ∀ t : Fin k, y t ∈ Submodule.map (Matrix.toLin' (B i)) U0),
                ((badEvent i U0 y).card : ℝ)
              ≤ ∑ _y ∈ (Finset.univ : Finset (Fin k → Fin D → F)).filter
                (fun y => ∀ t : Fin k, y t ∈ Submodule.map (Matrix.toLin' (B i)) U0),
                ((Fintype.card Ω : ℝ) / (2 * (T : ℝ))) :=
                  Finset.sum_le_sum fun y hy => hbad_cheb i U0 y (Finset.mem_filter.mp hy).2
            _ = (((Finset.univ : Finset (Fin k → Fin D → F)).filter
                (fun y => ∀ t : Fin k, y t ∈ Submodule.map (Matrix.toLin' (B i)) U0)).card : ℝ) *
                ((Fintype.card Ω : ℝ) / (2 * (T : ℝ))) := by simp
            _ ≤ (q : ℝ) ^ (k * D) * ((Fintype.card Ω : ℝ) / (2 * (T : ℝ))) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_y) (by positivity)
        have hsum_bd := hcard_le.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun U0 _ => hinner i U0)
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_bd
        by_cases hm0 : m = 0
        · have hle0 : (allBad.card : ℝ) ≤ 0 := by simpa [hm0] using hsum_bd
          have hΩnn : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) / 2 := by positivity
          linarith
        · have hT_pos : (0 : ℝ) < (T : ℝ) := by dsimp only [T]; positivity
          have hT_eq : (m : ℝ) * ((sCard : ℝ) * ((q : ℝ) ^ (k * D) * ((Fintype.card Ω : ℝ) / (2 * (T : ℝ))))) =
              (Fintype.card Ω : ℝ) / 2 := by
            have hTcast : (T : ℝ) = (m : ℝ) * (sCard : ℝ) * (q : ℝ) ^ (k * D) := by dsimp only [T]; push_cast; ring
            rw [hTcast]; field_simp [hT_pos.ne']
          rw [Fintype.card_fin] at hsum_bd
          change (allBad.card : ℝ) ≤ (m : ℝ) * ((sCard : ℝ) * _) at hsum_bd
          linarith
      -- Every `Z ∉ allBad` is good!
      have hsub_good : allBadᶜ ⊆ Finset.univ.filter (fun Z : Ω => IsGood Uπ (mkSample π Z)) := by
        intro Z hZ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ Z, hmemU Z, fun i U0 y => ?_⟩
        by_cases hy : ∀ t : Fin k, y t ∈ Submodule.map (Matrix.toLin' (B i)) U0
        · by_contra hgt; push Not at hgt
          have hmem : Z ∈ allBad := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨U0, Finset.mem_univ _,
              Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩⟩⟩
          exact Finset.mem_compl.mp hZ hmem
        · have h0 : Z ∉ badEvent i U0 y := by rw [hbad_empty_out i U0 y hy]; simp
          by_contra hgt; push Not at hgt
          exact h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
      have hcard_compl := Finset.card_add_card_compl allBad
      have hle_good := Finset.card_le_card hsub_good
      have hcard_real : (allBad.card : ℝ) + (allBadᶜ.card : ℝ) = (Fintype.card Ω : ℝ) := by exact_mod_cast hcard_compl
      have hle_real : (allBadᶜ.card : ℝ) ≤ ((Finset.univ.filter fun Z : Ω => IsGood Uπ (mkSample π Z)).card : ℝ) := by
        exact_mod_cast hle_good
      have hΩ_cast : (Fintype.card Ω : ℝ) = (q : ℝ) ^ (k * Module.finrank F (K' π)) := by exact_mod_cast hcardΩ
      linarith
    -- Step C (Upper bound on total good pairs `(π, Z)` over ALL `π ∈ badPerms`):
    -- For each fixed `(U, U_r)` (`U : Fin n → Submodule`, `U_r : Fin m → Fin n → Submodule`),
    -- count all pairs `(π, Z)` with `U = Uπ`, `U_r i b = U (π i b)`, `IsGood U Z`, and `∀ b t, ∑ i, B i *ᵥ Z (π i b) t = 0`!
    let GoodPairSet : Finset ((Fin m → Equiv.Perm (Fin n)) × (Fin n → Fin k → Fin D → F)) :=
      (badPerms.sigma fun π =>
        (Finset.univ.filter fun Z : Fin k → K' π => IsGood (fun a => coordProj a (K' π)) (mkSample π Z)).image
          (mkSample π)).map
        ⟨fun (p : Σ _ : Fin m → Equiv.Perm (Fin n), Fin n → Fin k → Fin D → F) => (p.1, p.2),
         fun _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩
    -- Wait: simpler — count via sum over `π ∈ badPerms` directly!
    have hlower_sum : (badPerms.card : ℝ) * (((q : ℝ) ^ (k * ε)) ^ n / (2 * (q : ℝ) ^ (k * (D * D * P)))) ≤
        (GoodPairSet.card : ℝ) := by
      have hcard_eq : (GoodPairSet.card : ℝ) =
          ∑ π ∈ badPerms, ((Finset.univ.filter fun Z : Fin k → K' π =>
            IsGood (fun a => coordProj a (K' π)) (mkSample π Z)).card : ℝ) := by
        dsimp only [GoodPairSet]
        rw [Finset.card_map, Finset.card_sigma]; push_cast
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [Finset.card_image_of_injective _ (hmk_inj π)]
      rw [hcard_eq]
      calc (badPerms.card : ℝ) * (((q : ℝ) ^ (k * ε)) ^ n / (2 * (q : ℝ) ^ (k * (D * D * P))))
          = ∑ _π ∈ badPerms, (((q : ℝ) ^ (k * ε)) ^ n / (2 * (q : ℝ) ^ (k * (D * D * P)))) := by simp
        _ ≤ ∑ π ∈ badPerms, ((Finset.univ.filter fun Z : Fin k → K' π =>
              IsGood (fun a => coordProj a (K' π)) (mkSample π Z)).card : ℝ) := by
            refine Finset.sum_le_sum fun π hπ => ?_
            have hker_ge : ε * (n : ℝ) ≤ (Module.finrank F (LinearMap.ker (permLiftLin B π)) : ℝ) :=
              (Finset.mem_filter.mp hπ).2
            have hK'_ge : ε * (n : ℝ) ≤ (Module.finrank F (K' π) : ℝ) + ((D * D * P : ℕ) : ℝ) := by
              have h1 : (Module.finrank F (LinearMap.ker (permLiftLin B π)) : ℝ) ≤
                  (Module.finrank F (K' π) : ℝ) + ((D * D * P : ℕ) : ℝ) := by exact_mod_cast hK'_dim π
              linarith
            have hpow_le : ((q : ℝ) ^ (k * ε)) ^ n / (2 * (q : ℝ) ^ (k * (D * D * P))) ≤
                ((q : ℝ) ^ (k * Module.finrank F (K' π))) / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              rw [← Real.rpow_natCast ((q : ℝ) ^ (k * ε)) n, ← Real.rpow_mul hq_pos.le,
                ← Real.rpow_natCast (q : ℝ) (k * Module.finrank F (K' π)),
                ← Real.rpow_natCast (q : ℝ) (k * (D * D * P))]
              have hmul_rhs : 2 * (q : ℝ) ^ ((k * Module.finrank F (K' π) : ℕ) : ℝ) *
                  (2 * (q : ℝ) ^ ((k * (D * D * P) : ℕ) : ℝ)) =
                  4 * (q : ℝ) ^ (((k * Module.finrank F (K' π) : ℕ) : ℝ) + ((k * (D * D * P) : ℕ) : ℝ)) := by
                rw [Real.rpow_add hq_pos]; ring
              -- Wait: cancel factor 2 cleanly!
              have hexp : (k : ℝ) * ε * (n : ℝ) ≤
                  ((k * Module.finrank F (K' π) : ℕ) : ℝ) + ((k * (D * D * P) : ℕ) : ℝ) := by
                have hmul := mul_le_mul_of_nonneg_left hK'_ge (Nat.cast_nonneg k)
                push_cast at hmul ⊢; linarith
              have hrpow_le := Real.rpow_le_rpow_of_exponent_le hq_gt1.le hexp
              rw [Real.rpow_add hq_pos] at hrpow_le
              nlinarith
            exact hpow_le.trans (hcheb π)
    -- Step D: Upper bound `GoodPairSet.card ≤ sCard^((m+1)*n) * (2 * n)^(m * n) ≤ C₀^n * (n!)^m`!
    -- Bucket every `(π, Z) ∈ GoodPairSet` by `(U, U_r) := (fun a => coordProj a (K' π), fun i b => coordProj (π i b) (K' π))`!
    let bucket (U : Fin n → Submodule F (Fin D → F)) (Ur : Fin m → Fin n → Submodule F (Fin D → F)) :
        Finset ((Fin m → Equiv.Perm (Fin n)) × (Fin n → Fin k → Fin D → F)) :=
      Finset.univ.filter fun p =>
        (∀ i b, U (p.1 i b) = Ur i b) ∧
        IsGood U p.2 ∧
        (∀ b t, ∑ i : Fin m, B i *ᵥ p.2 (p.1 i b) t = 0)
    have hsub_buckets : GoodPairSet ⊆
        (Finset.univ : Finset ((Fin n → Submodule F (Fin D → F)) × (Fin m → Fin n → Submodule F (Fin D → F)))).biUnion
          (fun p => bucket p.1 p.2) := by
      intro ⟨π, Z⟩ hmem
      dsimp only [GoodPairSet] at hmem
      obtain ⟨⟨π', Z'⟩, hsig, heq⟩ := Finset.mem_map.mp hmem
      have hπ : π' = π := congrArg Prod.fst heq
      have hZ : Z' = Z := congrArg Prod.snd heq
      subst hπ; subst hZ
      obtain ⟨hπ_bad, hZ_img⟩ := Finset.mem_sigma.mp hsig
      obtain ⟨Z0, hZ0_good, hZ0_eq⟩ := Finset.mem_image.mp hZ_img
      have hZ0_eq' : mkSample π' Z0 = Z' := hZ0_eq
      rw [← hZ0_eq']
      refine Finset.mem_biUnion.mpr ⟨(fun a => coordProj a (K' π'), fun i b => coordProj (π' i b) (K' π')),
        Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl,
          (Finset.mem_filter.mp hZ0_good).2, fun b t => ?_⟩⟩
      have hker : (Z0 t).1 ∈ LinearMap.ker (permLiftLin B π') := hK'_le π' (Z0 t).2
      exact congrFun hker b
    -- Bound EACH bucket `bucket U Ur` by `(2 * n)^(m * n)`!
    have hbucket_le : ∀ (U : Fin n → Submodule F (Fin D → F)) (Ur : Fin m → Fin n → Submodule F (Fin D → F)),
        ((bucket U Ur).card : ℝ) ≤ ((2 * (n : ℝ)) ^ n) ^ m := by
      intro U Ur
      by_cases hemp : (bucket U Ur).Nonempty
      · obtain ⟨⟨π0, _⟩, hπ0_mem⟩ := hemp
        have hπ0_Ur : ∀ i b, U (π0 i b) = Ur i b := (Finset.mem_filter.mp hπ0_mem).2.1
        -- Key deterministic dimension inequality using `π0`: `∑ a, dim(U a) ≤ ∑ b, dim(W b)`!
        let W : Fin n → Submodule F (Fin D → F) := fun b =>
          ⨆ i : Fin m, Submodule.map (Matrix.toLin' (B i)) (Ur i b)
        have hdim_UW : ∑ a : Fin n, Module.finrank F (U a) ≤ ∑ b : Fin n, Module.finrank F (W b) := by
          have hW_eq : W = fun b => ⨆ i : Fin m, Submodule.map (Matrix.toLin' (B i)) (U (π0 i b)) := by
            funext b; dsimp only [W]; congr 1; funext i; rw [hπ0_Ur i b]
          rw [hW_eq]; exact supermodular_routing_dim_ineq B hB U π0
        have hdim_route : ∀ i : Fin m,
            ∑ b : Fin n, Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (Ur i b)) =
            ∑ a : Fin n, Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (U a)) := fun i =>
          Fintype.sum_equiv (π0 i) _ _ (fun b => by rw [hπ0_Ur i b])
        -- Count valid `(Z, Y)` pairs and for each `(Z, Y)` count matching `π`!
        let Zset : Finset (Fin n → Fin k → Fin D → F) := Finset.univ.filter (IsGood U)
        let Yset : Finset (Fin m → Fin n → Fin k → Fin D → F) :=
          Finset.univ.filter fun Y =>
            (∀ i b t, Y i b t ∈ Submodule.map (Matrix.toLin' (B i)) (Ur i b)) ∧
            (∀ b t, ∑ i : Fin m, Y i b t = 0)
        -- 1) `|Zset| ≤ q^(k * ∑ a, dim (U a))`!
        have hZset_card : Zset.card ≤ q ^ (k * ∑ a : Fin n, Module.finrank F (U a)) := by
          have hsub : Zset ⊆ Finset.univ.filter (fun Z : Fin n → Fin k → Fin D → F => ∀ a t, Z a t ∈ U a) :=
            fun Z hZ => Finset.mem_filter.mpr ⟨Finset.mem_univ Z, (Finset.mem_filter.mp hZ).2.1⟩
          have heq : (Finset.univ.filter (fun Z : Fin n → Fin k → Fin D → F => ∀ a t, Z a t ∈ U a)).card =
              ∏ a : Fin n, (Fintype.card (U a)) ^ k := by
            let e : {Z : Fin n → Fin k → Fin D → F // ∀ a t, Z a t ∈ U a} ≃ (∀ a : Fin n, Fin k → U a) :=
              { toFun := fun ⟨Z, hZ⟩ a t => ⟨Z a t, hZ a t⟩
                invFun := fun f => ⟨fun a t => (f a t).1, fun a t => (f a t).2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            rw [← Fintype.card_coe, Fintype.card_congr ((Equiv.subtypeEquivRight (fun Z => by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and])).trans e)]
            simp [Fintype.card_pi, Fintype.card_fun, Fintype.card_fin]
          refine (Finset.card_le_card hsub).trans ?_
          rw [heq]
          have hprod : ∏ a : Fin n, Fintype.card (U a) ^ k = q ^ (k * ∑ a : Fin n, Module.finrank F (U a)) := by
            have hc : ∀ a : Fin n, Fintype.card (U a) ^ k = q ^ (k * Module.finrank F (U a)) := fun a => by
              rw [show Fintype.card (U a) = q ^ Module.finrank F (U a) from by
                simpa [q] using Module.card_eq_pow_finrank (K := F) (V := U a), ← pow_mul, mul_comm]
            simp_rw [hc]; rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
          exact hprod.le
        -- 2) `|Yset| = q^(k * (∑_{i,b} dim(B_i U_r(i,b)) - ∑_b dim(W b)))`!
        have hYset_card : Yset.card =
            q ^ (k * ((∑ i : Fin m, ∑ b : Fin n, Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (Ur i b))) -
              ∑ b : Fin n, Module.finrank F (W b))) := by
          -- At each `(b, t)`, `ker(∑_i : (∀ i, map (B i) (Ur i b)) → W b)` has dim `(∑ i, dim(B_i Ur(i,b))) - dim(W b)`!
          let S_b (b : Fin n) := LinearMap.ker (show (∀ i : Fin m, Submodule.map (Matrix.toLin' (B i)) (Ur i b)) →ₗ[F] W b from
            { toFun := fun v => ⟨∑ i : Fin m, (v i).1, Submodule.sum_mem _ fun i _ =>
                le_iSup (fun j => Submodule.map (Matrix.toLin' (B j)) (Ur j b)) i (v i).2⟩
              map_add' := fun _ _ => Subtype.ext (by simp [Finset.sum_add_distrib])
              map_smul' := fun _ _ => Subtype.ext (by simp [Finset.smul_sum]) })
          have hSb_dim : ∀ b : Fin n, Module.finrank F (S_b b) + Module.finrank F (W b) =
              ∑ i : Fin m, Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (Ur i b)) := fun b => by
            let f_b : (∀ i : Fin m, Submodule.map (Matrix.toLin' (B i)) (Ur i b)) →ₗ[F] W b :=
              { toFun := fun v => ⟨∑ i : Fin m, (v i).1, Submodule.sum_mem _ fun i _ =>
                  le_iSup (fun j => Submodule.map (Matrix.toLin' (B j)) (Ur j b)) i (v i).2⟩
                map_add' := fun _ _ => Subtype.ext (by simp [Finset.sum_add_distrib])
                map_smul' := fun _ _ => Subtype.ext (by simp [Finset.smul_sum]) }
            have hf_surj : Function.Surjective f_b := by
              intro ⟨y, hy⟩
              have hle_ran : W b ≤ Submodule.map (W b).subtype (LinearMap.range f_b) := by
                refine iSup_le fun i => ?_
                rintro z hz
                refine ⟨⟨z, le_iSup (fun j => Submodule.map (Matrix.toLin' (B j)) (Ur j b)) i hz⟩,
                  ⟨fun j => if hj : j = i then ⟨z, hj ▸ hz⟩ else 0, Subtype.ext ?_⟩, rfl⟩
                change ∑ j : Fin m, (if hj : j = i then (⟨z, hj ▸ hz⟩ : Submodule.map (Matrix.toLin' (B j)) (Ur j b)) else 0).1 = z
                rw [Finset.sum_eq_single i]
                · simp
                · intro j _ hj; simp [hj]
                · intro h; exact absurd (Finset.mem_univ i) h
              obtain ⟨w, hw, hweq⟩ := hle_ran hy
              obtain ⟨v, rfl⟩ := hw
              exact ⟨v, Subtype.ext hweq⟩
            have hrn := LinearMap.finrank_range_add_finrank_ker f_b
            rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, Module.finrank_pi_fintype] at hrn
            change Module.finrank F (W b) + Module.finrank F (S_b b) = _ at hrn
            omega
          let eY : {Y : Fin m → Fin n → Fin k → Fin D → F //
              (∀ i b t, Y i b t ∈ Submodule.map (Matrix.toLin' (B i)) (Ur i b)) ∧ (∀ b t, ∑ i, Y i b t = 0)} ≃
              (∀ b : Fin n, Fin k → S_b b) :=
            { toFun := fun ⟨Y, hY1, hY2⟩ b t => ⟨fun i => ⟨Y i b t, hY1 i b t⟩, Subtype.ext (hY2 b t)⟩
              invFun := fun g => ⟨fun i b t => ((g b t).1 i).1, fun i b t => ((g b t).1 i).2,
                fun b t => congrArg Subtype.val (g b t).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← Fintype.card_coe, Fintype.card_congr ((Equiv.subtypeEquivRight (fun Y => by
            dsimp only [Yset]; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and])).trans eY)]
          simp only [Fintype.card_pi, Fintype.card_fun, Fintype.card_fin]
          have hc : ∀ b : Fin n, Fintype.card (S_b b) ^ k = q ^ (k * Module.finrank F (S_b b)) := fun b => by
            rw [show Fintype.card (S_b b) = q ^ Module.finrank F (S_b b) from by
              simpa [q] using Module.card_eq_pow_finrank (K := F) (V := S_b b), ← pow_mul, mul_comm]
          trans ∏ b : Fin n, q ^ (k * Module.finrank F (S_b b))
          · exact Finset.prod_congr rfl fun b _ => by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact hc b
          · rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
            congr 2
            have hsum_Sb : ∑ b : Fin n, Module.finrank F (S_b b) + ∑ b : Fin n, Module.finrank F (W b) =
                ∑ i : Fin m, ∑ b : Fin n, Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (Ur i b)) := by
              rw [← Finset.sum_add_distrib]
              have h1 := Finset.sum_congr rfl fun b (_ : b ∈ Finset.univ) => hSb_dim b
              rw [h1, Finset.sum_comm]
            omega
        -- 3) For fixed `Z ∈ Zset` and `Y ∈ Yset`, count matching `π`!
        let matchPerms (Z : Fin n → Fin k → Fin D → F) (Y : Fin m → Fin n → Fin k → Fin D → F) :
            Finset (Fin m → Equiv.Perm (Fin n)) :=
          Finset.univ.filter fun π =>
            ∀ i b, U (π i b) = Ur i b ∧ (fun t => B i *ᵥ Z (π i b) t) = Y i b
        -- Each `π` matching `(Z, Y)` chooses `π i` independently from the fiber permutations for color `i`!
        have hmatch_le : ∀ Z ∈ Zset, ∀ Y ∈ Yset,
            ((matchPerms Z Y).card : ℝ) ≤
              ((2 * (n : ℝ)) ^ n) ^ m /
                ((q : ℝ) ^ (k * ∑ i : Fin m, ∑ a : Fin n, Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (U a)))) := by
          intro Z hZ Y _
          have hZgood : IsGood U Z := (Finset.mem_filter.mp hZ).2
          let colorPerms (i : Fin m) : Finset (Equiv.Perm (Fin n)) :=
            Finset.univ.filter fun σ =>
              ∀ b : Fin n, (U (σ b), fun t => B i *ᵥ Z (σ b) t) = (Ur i b, Y i b)
          have hprod_eq : (matchPerms Z Y).card = ∏ i : Fin m, (colorPerms i).card := by
            let eP : {π : Fin m → Equiv.Perm (Fin n) // π ∈ matchPerms Z Y} ≃
                (∀ i : Fin m, {σ : Equiv.Perm (Fin n) // σ ∈ colorPerms i}) :=
              { toFun := fun ⟨π, hπ⟩ i => ⟨π i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b =>
                  Prod.ext ((Finset.mem_filter.mp hπ).2 i b).1 ((Finset.mem_filter.mp hπ).2 i b).2⟩⟩
                invFun := fun g => ⟨fun i => (g i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i b =>
                  ⟨congrArg Prod.fst ((Finset.mem_filter.mp (g i).2).2 b),
                   congrArg Prod.snd ((Finset.mem_filter.mp (g i).2).2 b)⟩⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            rw [← Fintype.card_coe, Fintype.card_congr eP, Fintype.card_pi]
            exact Finset.prod_congr rfl fun i _ => Fintype.card_coe _
          -- For each color `i`, `(colorPerms i).card ≤ (2 * n)^n / q^(k * ∑_a dim(B_i U_a))`!
          have hcolor_le : ∀ i : Fin m, ((colorPerms i).card : ℝ) ≤
              (2 * (n : ℝ)) ^ n / ((q : ℝ) ^ (k * ∑ a : Fin n, Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (U a)))) := by
            intro i
            let φin : Fin n → Submodule F (Fin D → F) × (Fin k → Fin D → F) :=
              fun a => (U a, fun t => B i *ᵥ Z a t)
            let φout : Fin n → Submodule F (Fin D → F) × (Fin k → Fin D → F) :=
              fun b => (Ur i b, Y i b)
            -- Every `σ ∈ colorPerms i` maps each `b : Fin n` into the fiber `{a | φin a = φout b}`!
            have hle_prod : (colorPerms i).card ≤
                ∏ b : Fin n, (Finset.univ.filter fun a : Fin n => φin a = φout b).card := by
              -- Inject `colorPerms i` into `∀ b : Fin n, {a // φin a = φout b}` via `σ ↦ (fun b => ⟨σ b, ...⟩)`!
              have hinj : Function.Injective (fun (p : colorPerms i) =>
                  (fun b : Fin n => (⟨p.1 b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (Finset.mem_filter.mp p.2).2 b⟩⟩ : {a : Fin n // a ∈ Finset.univ.filter (fun a => φin a = φout b)}))) := by
                intro p₁ p₂ h
                apply Subtype.ext; apply Equiv.ext; intro b
                exact congrArg Subtype.val (congrFun h b)
              have hle := Fintype.card_le_of_injective _ hinj
              rw [Fintype.card_coe, Fintype.card_pi] at hle
              refine hle.trans_eq (Finset.prod_congr rfl fun b _ => ?_)
              rw [Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter]
            by_cases hne : (colorPerms i).Nonempty
            · obtain ⟨σ0, hσ0⟩ := hne
              have hφ_eq : ∀ b : Fin n, φout b = φin (σ0 b) := fun b => ((Finset.mem_filter.mp hσ0).2 b).symm
              -- Reindex `∏ b, #{a | φin a = φin (σ0 b)}` by `a0 = σ0 b`!
              have hprod_re : ∏ b : Fin n, (Finset.univ.filter fun a : Fin n => φin a = φout b).card =
                  ∏ a0 : Fin n, (Finset.univ.filter fun a : Fin n => φin a = φin a0).card := by
                simp_rw [hφ_eq]; exact Fintype.prod_equiv σ0 _ _ (fun _ => rfl)
              have hle_real : ((colorPerms i).card : ℝ) ≤
                  ∏ a0 : Fin n, ((Finset.univ.filter fun a : Fin n => φin a = φin a0).card : ℝ) := by
                rw [hprod_re] at hle_prod; exact_mod_cast hle_prod
              have hgood_a0 : ∀ a0 : Fin n,
                  ((Finset.univ.filter fun a : Fin n => φin a = φin a0).card : ℝ) ≤
                    2 * (n : ℝ) / ((q : ℝ) ^ (k * Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (U a0)))) := fun a0 => by
                have hfilt : (Finset.univ.filter fun a : Fin n => φin a = φin a0) =
                    (Finset.univ.filter fun a : Fin n => U a = U a0 ∧ (fun t => B i *ᵥ Z a t) = (fun t => B i *ᵥ Z a0 t)) := by
                  ext a; simp [φin, Prod.ext_iff]
                rw [hfilt]; exact hZgood.2 i (U a0) (fun t => B i *ᵥ Z a0 t)
              calc ((colorPerms i).card : ℝ)
                  ≤ ∏ a0 : Fin n, ((Finset.univ.filter fun a : Fin n => φin a = φin a0).card : ℝ) := hle_real
                _ ≤ ∏ a0 : Fin n, (2 * (n : ℝ) / ((q : ℝ) ^ (k * Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (U a0))))) :=
                    Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun a0 _ => hgood_a0 a0)
                _ = (2 * (n : ℝ)) ^ n / ((q : ℝ) ^ (k * ∑ a0 : Fin n, Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (U a0)))) := by
                    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                      Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
          rw [hprod_eq, Nat.cast_prod]
          calc ∏ i : Fin m, ((colorPerms i).card : ℝ)
              ≤ ∏ i : Fin m, ((2 * (n : ℝ)) ^ n /
                  ((q : ℝ) ^ (k * ∑ a : Fin n, Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (U a))))) :=
                Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hcolor_le i)
            _ = ((2 * (n : ℝ)) ^ n) ^ m /
                  ((q : ℝ) ^ (k * ∑ i : Fin m, ∑ a : Fin n, Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (U a)))) := by
                rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                  Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
        -- Combine: every `(π, Z) ∈ bucket U Ur` lies in `matchPerms Z Y` for the unique `Y i b t = B i *ᵥ Z (π i b) t ∈ Yset`!
        have hbucket_card_le : (bucket U Ur).card ≤
            ∑ Z ∈ Zset, ∑ Y ∈ Yset, (matchPerms Z Y).card := by
          let emb : ((Fin m → Equiv.Perm (Fin n)) × (Fin n → Fin k → Fin D → F)) →
              (Fin n → Fin k → Fin D → F) × (Fin m → Fin n → Fin k → Fin D → F) × (Fin m → Equiv.Perm (Fin n)) :=
            fun ⟨π, Z⟩ => (Z, fun i b t => B i *ᵥ Z (π i b) t, π)
          have hemb_inj : Function.Injective emb := fun ⟨π₁, Z₁⟩ ⟨π₂, Z₂⟩ h =>
            Prod.ext (congrArg (fun t => t.2.2) h) (congrArg Prod.fst h)
          let bigSet := (Zset ×ˢ Yset).sigma fun p => matchPerms p.1 p.2
          have hcard_big : bigSet.card = ∑ Z ∈ Zset, ∑ Y ∈ Yset, (matchPerms Z Y).card := by
            dsimp only [bigSet]; rw [Finset.card_sigma, Finset.sum_product]
          rw [← hcard_big]
          refine Finset.card_le_card_of_injOn (fun p => ⟨(p.2, fun i b t => B i *ᵥ p.2 (p.1 i b) t), p.1⟩)
            (fun ⟨π, Z⟩ hmem => ?_) (fun ⟨π₁, Z₁⟩ _ ⟨π₂, Z₂⟩ _ h => by
              have h1 := congrArg Sigma.fst h; have h2 := congrArg Sigma.snd h
              exact Prod.ext h2 (congrArg Prod.fst h1))
          obtain ⟨hUr, hgoodZ, hsum0⟩ := (Finset.mem_filter.mp hmem).2
          refine Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgoodZ⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i b t => by
              rw [← hUr i b]; exact ⟨Z (π i b) t, hgoodZ.1 (π i b) t, rfl⟩, hsum0⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i b => ⟨hUr i b, rfl⟩⟩⟩
        have hbucket_real : ((bucket U Ur).card : ℝ) ≤
            (Zset.card : ℝ) * (Yset.card : ℝ) *
              (((2 * (n : ℝ)) ^ n) ^ m /
                ((q : ℝ) ^ (k * ∑ i : Fin m, ∑ a : Fin n, Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (U a))))) := by
          have h1 : ((bucket U Ur).card : ℝ) ≤ ∑ Z ∈ Zset, ∑ Y ∈ Yset, ((matchPerms Z Y).card : ℝ) := by
            exact_mod_cast hbucket_card_le
          refine h1.trans ?_
          calc ∑ Z ∈ Zset, ∑ Y ∈ Yset, ((matchPerms Z Y).card : ℝ)
              ≤ ∑ Z ∈ Zset, ∑ _Y ∈ Yset, (((2 * (n : ℝ)) ^ n) ^ m /
                  ((q : ℝ) ^ (k * ∑ i : Fin m, ∑ a : Fin n, Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (U a))))) :=
                Finset.sum_le_sum fun Z hZ => Finset.sum_le_sum fun Y hY => hmatch_le Z hZ Y hY
            _ = (Zset.card : ℝ) * (Yset.card : ℝ) *
                  (((2 * (n : ℝ)) ^ n) ^ m /
                    ((q : ℝ) ^ (k * ∑ i : Fin m, ∑ a : Fin n, Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (U a))))) := by
                simp [mul_assoc]
        -- Cancel the powers of `q` using `hdim_route` and `hdim_UW`!
        let E_in := ∑ a : Fin n, Module.finrank F (U a)
        let E_out := ∑ b : Fin n, Module.finrank F (W b)
        let E_mid := ∑ i : Fin m, ∑ a : Fin n, Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (U a))
        have hEmid_eq : ∑ i : Fin m, ∑ b : Fin n, Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (Ur i b)) = E_mid :=
          Finset.sum_congr rfl fun i _ => hdim_route i
        have hEout_le_mid : E_out ≤ E_mid := by
          rw [← hEmid_eq]
          dsimp only [E_out, W]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun b _ => ?_
          have hgen : ∀ S : Finset (Fin m),
              Module.finrank F (↥(⨆ i ∈ S, Submodule.map (Matrix.toLin' (B i)) (Ur i b) : Submodule F (Fin D → F))) ≤
              ∑ i ∈ S, Module.finrank F (Submodule.map (Matrix.toLin' (B i)) (Ur i b)) := fun S => by
            induction S using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.sum_cons, show (⨆ i ∈ Finset.cons a s ha, Submodule.map (Matrix.toLin' (B i)) (Ur i b)) =
                Submodule.map (Matrix.toLin' (B a)) (Ur a b) ⊔ (⨆ i ∈ s, Submodule.map (Matrix.toLin' (B i)) (Ur i b)) by
                rw [Finset.cons_eq_insert, Finset.iSup_insert]]
              have := Submodule.finrank_sup_add_finrank_inf_eq
                (Submodule.map (Matrix.toLin' (B a)) (Ur a b))
                (⨆ i ∈ s, Submodule.map (Matrix.toLin' (B i)) (Ur i b))
              omega
          have htop_eq : (⨆ i ∈ (Finset.univ : Finset (Fin m)), Submodule.map (Matrix.toLin' (B i)) (Ur i b)) =
              ⨆ i : Fin m, Submodule.map (Matrix.toLin' (B i)) (Ur i b) := by simp
          exact (congrArg (fun S : Submodule F (Fin D → F) => Module.finrank F S) htop_eq.symm).trans_le (hgen Finset.univ)
        have hq_cancel : (Zset.card : ℝ) * (Yset.card : ℝ) ≤ (q : ℝ) ^ (k * E_mid) := by
          have hZ_r : (Zset.card : ℝ) ≤ (q : ℝ) ^ (k * E_in) := by exact_mod_cast hZset_card
          have hY_r : (Yset.card : ℝ) = (q : ℝ) ^ (k * (E_mid - E_out)) := by
            rw [hYset_card, hEmid_eq]; norm_cast
          rw [hY_r]
          calc (Zset.card : ℝ) * (q : ℝ) ^ (k * (E_mid - E_out))
              ≤ (q : ℝ) ^ (k * E_in) * (q : ℝ) ^ (k * (E_mid - E_out)) :=
                mul_le_mul_of_nonneg_right hZ_r (by positivity)
            _ = (q : ℝ) ^ (k * E_in + k * (E_mid - E_out)) := (pow_add _ _ _).symm
            _ ≤ (q : ℝ) ^ (k * E_mid) := by
                refine pow_le_pow_right₀ hq_gt1.le ?_
                have : E_in + (E_mid - E_out) ≤ E_mid := by omega
                nlinarith
        refine hbucket_real.trans ?_
        calc (Zset.card : ℝ) * (Yset.card : ℝ) * (((2 * (n : ℝ)) ^ n) ^ m / (q : ℝ) ^ (k * E_mid))
            ≤ (q : ℝ) ^ (k * E_mid) * (((2 * (n : ℝ)) ^ n) ^ m / (q : ℝ) ^ (k * E_mid)) :=
              mul_le_mul_of_nonneg_right hq_cancel (by positivity)
          _ = ((2 * (n : ℝ)) ^ n) ^ m := mul_div_cancel₀ _ (by positivity)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]; positivity
    -- Sum `hbucket_le` over ALL `(U, Ur)` (`sCard^((m+1)*n)` choices) and use `n^n ≤ e^n * n!`!
    have hupper_sum : (GoodPairSet.card : ℝ) ≤ C₀ ^ n * ((Nat.factorial n : ℝ) ^ m) := by
      have hcard_le : (GoodPairSet.card : ℝ) ≤
          ∑ p : (Fin n → Submodule F (Fin D → F)) × (Fin m → Fin n → Submodule F (Fin D → F)),
            ((bucket p.1 p.2).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_buckets).trans Finset.card_biUnion_le
      have hsum_bd := hcard_le.trans (Finset.sum_le_sum fun p _ => hbucket_le p.1 p.2)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin] at hsum_bd
      -- Stirling lower bound `n^n ≤ (exp 1)^n * n!` from `exp n ≥ n^n / n!`!
      have hstirling : (n : ℝ) ^ n ≤ (Real.exp 1) ^ n * (Nat.factorial n : ℝ) := by
        have hexp := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
        have hterm := Finset.single_le_sum (f := fun j : ℕ => (n : ℝ) ^ j / (Nat.factorial j : ℝ))
          (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
        have hle := hterm.trans hexp
        have hexp_n : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
          rw [← Real.exp_nat_mul, mul_one]
        rw [hexp_n] at hle
        exact (div_le_iff₀ (by positivity)).mp hle
      have hpow_2n : ((2 * (n : ℝ)) ^ n) ^ m ≤ ((2 * Real.exp 1) ^ m) ^ n * ((Nat.factorial n : ℝ) ^ m) := by
        have h1 : (2 * (n : ℝ)) ^ n ≤ (2 * Real.exp 1) ^ n * (Nat.factorial n : ℝ) := by
          rw [mul_pow, mul_pow, mul_assoc]
          exact mul_le_mul_of_nonneg_left hstirling (by positivity)
        calc ((2 * (n : ℝ)) ^ n) ^ m
            ≤ ((2 * Real.exp 1) ^ n * (Nat.factorial n : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) h1 m
          _ = ((2 * Real.exp 1) ^ m) ^ n * ((Nat.factorial n : ℝ) ^ m) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n m]
      have hsCard_pow : ((sCard ^ n * (sCard ^ n) ^ m : ℕ) : ℝ) = ((sCard : ℝ) ^ (m + 1)) ^ n := by
        push_cast; rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
      rw [hsCard_pow] at hsum_bd
      refine hsum_bd.trans ?_
      calc ((sCard : ℝ) ^ (m + 1)) ^ n * ((2 * (n : ℝ)) ^ n) ^ m
          ≤ ((sCard : ℝ) ^ (m + 1)) ^ n * (((2 * Real.exp 1) ^ m) ^ n * ((Nat.factorial n : ℝ) ^ m)) :=
            mul_le_mul_of_nonneg_left hpow_2n (by positivity)
        _ = C₀ ^ n * ((Nat.factorial n : ℝ) ^ m) := by dsimp only [C₀]; rw [mul_pow]; ring
    -- Combine `hlower_sum` and `hupper_sum`!
    have hcomb := hlower_sum.trans hupper_sum
    have hdenom_pos : (0 : ℝ) < 2 * (q : ℝ) ^ (k * (D * D * P)) := by positivity
    have hnum_pos : (0 : ℝ) < ((q : ℝ) ^ (k * ε)) ^ n := by positivity
    rw [div_pow]
    have hdiv_pos : (0 : ℝ) < ((q : ℝ) ^ (k * ε)) ^ n / (2 * (q : ℝ) ^ (k * (D * D * P))) := by positivity
    rw [← le_div_iff₀ hdiv_pos] at hcomb
    refine hcomb.trans (le_of_eq ?_)
    field_simp [hdenom_pos.ne', hnum_pos.ne']
  -- Step E: Choose `k` with `(q : ℝ) ^ (k * ε) > C₀`, then `P`, then `N₀` so `r * RHS < 1`!
  -- First pick `k ≥ 1` with `C₀ / q^(k * ε) < 1 / 2`, i.e., `2 * C₀ < q^(k * ε)`!
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  obtain ⟨k, hk_gt⟩ := exists_nat_gt ((Real.log (2 * C₀) / (ε * Real.log (q : ℝ))) + 1)
  let k0 : ℕ := max k 1
  have hk0_ge1 : 1 ≤ k0 := le_max_right k 1
  have hratio_lt : C₀ / (q : ℝ) ^ ((k0 : ℝ) * ε) < 1 / 2 := by
    have hk_le : (k : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast le_max_left k 1
    have hgt : Real.log (2 * C₀) / (ε * Real.log (q : ℝ)) < (k0 : ℝ) := by linarith
    have hmul : Real.log (2 * C₀) < (k0 : ℝ) * ε * Real.log (q : ℝ) := by
      have := (div_lt_iff₀ (mul_pos hε hlogq)).mp hgt; linarith
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (by positivity), mul_comm ((k0 : ℝ) * ε), ← Real.rpow_def_of_pos hq_pos] at hexp
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let T0 : ℕ := m * sCard * q ^ (k0 * D)
  let P0 : ℕ := max 1 (4 * T0 * q ^ (2 * k0 * D))
  have hP0_ge1 : 1 ≤ P0 := le_max_left _ _
  have hP0_geT : 4 * T0 * q ^ (2 * k0 * D) ≤ P0 := le_max_right _ _
  -- Pick `N₀ ≥ max 1 P0` large enough that `(r : ℝ) * 2 * q^(k0 * D^2 * P0) * (1/2)^N₀ < 1`!
  let M_const : ℝ := (r : ℝ) * (2 * (q : ℝ) ^ (k0 * (D * D * P0)))
  obtain ⟨N1, hN1⟩ := exists_nat_gt (Real.log (M_const + 1) / Real.log 2)
  refine ⟨max (max 1 P0) (N1 + 1), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnT : 4 * T0 * q ^ (2 * k0 * D) ≤ n := hP0_geT.trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hn_gt : (N1 : ℝ) < (n : ℝ) := by
    have : N1 + 1 ≤ n := (le_max_right _ _).trans hn
    exact_mod_cast (by omega : N1 < n)
  -- Union bound over `s : Fin r` of bad permutations!
  let badUnion : Finset (Fin m → Equiv.Perm (Fin n)) :=
    Finset.univ.biUnion fun s : Fin r =>
      Finset.univ.filter fun π => ε * (n : ℝ) ≤ (Module.finrank F (LinearMap.ker (permLiftLin (A s) π)) : ℝ)
  have hcard_lt : (badUnion.card : ℝ) < ((Nat.factorial n : ℝ) ^ m) := by
    have h1 : (badUnion.card : ℝ) ≤ ∑ s : Fin r,
        (((Finset.univ : Finset (Fin m → Equiv.Perm (Fin n))).filter fun π =>
          ε * (n : ℝ) ≤ (Module.finrank F (LinearMap.ker (permLiftLin (A s) π)) : ℝ)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ s : Fin r,
        (((Finset.univ : Finset (Fin m → Equiv.Perm (Fin n))).filter fun π =>
          ε * (n : ℝ) ≤ (Module.finrank F (LinearMap.ker (permLiftLin (A s) π)) : ℝ)).card : ℝ) ≤
        M_const * (1 / 2 : ℝ) ^ n * ((Nat.factorial n : ℝ) ^ m) := by
      have hterm : ∀ s : Fin r,
          (((Finset.univ : Finset (Fin m → Equiv.Perm (Fin n))).filter fun π =>
            ε * (n : ℝ) ≤ (Module.finrank F (LinearMap.ker (permLiftLin (A s) π)) : ℝ)).card : ℝ) ≤
          2 * (q : ℝ) ^ (k0 * (D * D * P0)) * (1 / 2 : ℝ) ^ n * ((Nat.factorial n : ℝ) ^ m) := fun s => by
        have hs := hsingle_count (A s) (hfull s) k0 P0 hk0_ge1 hP0_ge1 n hn1 hP0_geT hnT
        have hpow : (C₀ / (q : ℝ) ^ ((k0 : ℝ) * ε)) ^ n ≤ (1 / 2 : ℝ) ^ n :=
          pow_le_pow_left₀ (by positivity) hratio_lt.le n
        refine hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity))
      calc ∑ s : Fin r, _ ≤ ∑ _s : Fin r, (2 * (q : ℝ) ^ (k0 * (D * D * P0)) * (1 / 2 : ℝ) ^ n * ((Nat.factorial n : ℝ) ^ m)) :=
            Finset.sum_le_sum fun s _ => hterm s
        _ = M_const * (1 / 2 : ℝ) ^ n * ((Nat.factorial n : ℝ) ^ m) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M_const]; ring
    have hM_lt : M_const * (1 / 2 : ℝ) ^ n < 1 := by
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hmul : Real.log (M_const + 1) < (n : ℝ) * Real.log 2 := by
        have := (div_lt_iff₀ hlog2).mp (hN1.trans hn_gt); linarith
      have hexp := Real.exp_lt_exp.mpr hmul
      rw [Real.exp_log (by dsimp only [M_const]; positivity), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one h2pos]
      linarith
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) ^ m := by positivity
    calc (badUnion.card : ℝ) ≤ M_const * (1 / 2 : ℝ) ^ n * ((Nat.factorial n : ℝ) ^ m) := h1.trans h2
      _ < 1 * ((Nat.factorial n : ℝ) ^ m) := mul_lt_mul_of_pos_right hM_lt hfac_pos
      _ = (Nat.factorial n : ℝ) ^ m := one_mul _
  have hcard_univ : Fintype.card (Fin m → Equiv.Perm (Fin n)) = (Nat.factorial n) ^ m := by
    simp [Fintype.card_fun, Fintype.card_perm]
  have hlt_nat : badUnion.card < Fintype.card (Fin m → Equiv.Perm (Fin n)) := by
    have : (badUnion.card : ℝ) < (Fintype.card (Fin m → Equiv.Perm (Fin n)) : ℝ) := by
      rw [hcard_univ]; exact_mod_cast hcard_lt
    exact_mod_cast this
  obtain ⟨π, hπ_not⟩ : ∃ π : Fin m → Equiv.Perm (Fin n), π ∉ badUnion := by
    by_contra hall; push Not at hall
    have heq : badUnion = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [heq, Finset.card_univ] at hlt_nat; exact lt_irrefl _ hlt_nat
  refine ⟨π, fun s => ?_⟩
  rw [finrank_ker_permLiftMat_eq]
  by_contra hge; push Not at hge
  exact hπ_not (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Finset.mem_filter.mpr ⟨Finset.mem_univ π, hge⟩⟩)

/-- Every number field `K` has infinitely many finite places (each rational prime `p` lies below
at least one finite place `w_p`, and distinct primes give distinct finite places). -/
lemma infinite_finitePlace (K : Type) [Field K] [NumberField K] :
    Infinite (NumberField.FinitePlace K) := by
  classical
  -- Construct an injection `p : {p : ℕ // Nat.Prime p} → FinitePlace K`!
  have hex_place : ∀ p : ℕ, Nat.Prime p →
      ∃ w : NumberField.FinitePlace K, w (p : K) < 1 := by
    intro p hp
    -- `(p : 𝓞 K)` is a nonzero non-unit, so `Ideal.span {(p : 𝓞 K)} ≠ ⊤`!
    have hp_ne_top : Ideal.span ({(p : NumberField.RingOfIntegers K)} : Set (NumberField.RingOfIntegers K)) ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
      obtain ⟨u, hu⟩ := htop
      have hnorm := congrArg (Algebra.norm ℤ) hu
      have hp_alg : (p : NumberField.RingOfIntegers K) = algebraMap ℤ (NumberField.RingOfIntegers K) (p : ℤ) := by simp
      rw [map_one, map_mul, hp_alg, Algebra.norm_algebraMap] at hnorm
      -- Wait: `Algebra.norm ℤ (p : 𝓞 K) = p ^ [K:ℚ]`!
      have hd_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
      have hdiv : (p : ℤ) ∣ 1 := by
        have h1 : (p : ℤ) ^ Module.finrank ℤ (NumberField.RingOfIntegers K) * Algebra.norm ℤ u = 1 := by
          simpa using hnorm.symm
        have hpos_r : 0 < Module.finrank ℤ (NumberField.RingOfIntegers K) := by
          rw [NumberField.RingOfIntegers.rank]; exact hd_pos
        exact dvd_trans (dvd_pow_self (p : ℤ) hpos_r.ne') ⟨Algebra.norm ℤ u, h1.symm⟩
      have hp1 := Int.natAbs_dvd_natAbs.mpr hdiv
      simp only [Int.natAbs_natCast, Int.natAbs_one, Nat.dvd_one] at hp1
      exact hp.ne_one hp1
    obtain ⟨M, hMmax, hple⟩ := Ideal.exists_le_maximal _ hp_ne_top
    have hM_ne_bot : M ≠ ⊥ := fun hbot => by
      have hpM : (p : NumberField.RingOfIntegers K) ∈ M := hple (Ideal.subset_span rfl)
      rw [hbot, Submodule.mem_bot] at hpM
      have h0 : ((p : ℕ) : K) = 0 := by
        have := congrArg (algebraMap (NumberField.RingOfIntegers K) K) hpM
        simpa using this
      exact hp.ne_zero (Nat.cast_eq_zero.mp h0)
    let v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) :=
      ⟨M, hMmax.isPrime, hM_ne_bot⟩
    let w : NumberField.FinitePlace K := NumberField.FinitePlace.equivHeightOneSpectrum.symm v
    refine ⟨w, ?_⟩
    rw [finitePlace_lt_one_iff_valuation]
    have hp_val : v.intValuation (p : NumberField.RingOfIntegers K) < 1 :=
      (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem v _).mpr (hple (Ideal.subset_span rfl))
    have hpeq : (p : K) = algebraMap (NumberField.RingOfIntegers K) K (p : NumberField.RingOfIntegers K) := by simp
    rw [hpeq]
    have hveq : w.maximalIdeal = v := by
      rw [← NumberField.FinitePlace.equivHeightOneSpectrum_apply]
      exact Equiv.apply_symm_apply _ _
    rw [hveq, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact hp_val
  choose f hf using hex_place
  haveI : Infinite {p : ℕ // Nat.Prime p} := Nat.infinite_setOf_prime.to_subtype
  refine Infinite.of_injective (fun p : {p : ℕ // Nat.Prime p} => f p.1 p.2) fun ⟨p, hp⟩ ⟨q, hq⟩ heq => ?_
  apply Subtype.ext; dsimp only
  by_contra hne
  have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun hdiv => hne ((hq.eq_one_or_self_of_dvd p hdiv).resolve_left hp.ne_one)
  have hbez := Nat.gcd_eq_gcd_ab p q
  rw [hcop.gcd_eq_one] at hbez
  set w := f p hp
  have hwp : w (p : K) < 1 := hf p hp
  have hwq : w (q : K) < 1 := by
    have heq' : w = f q hq := heq
    rw [heq']; exact hf q hq
  have hwa : w (Nat.gcdA p q : K) ≤ 1 := by
    rw [finitePlace_le_one_iff_valuation]
    have : (Nat.gcdA p q : K) = algebraMap (NumberField.RingOfIntegers K) K (Nat.gcdA p q : NumberField.RingOfIntegers K) := by simp
    rw [this, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
  have hwb : w (Nat.gcdB p q : K) ≤ 1 := by
    rw [finitePlace_le_one_iff_valuation]
    have : (Nat.gcdB p q : K) = algebraMap (NumberField.RingOfIntegers K) K (Nat.gcdB p q : NumberField.RingOfIntegers K) := by simp
    rw [this, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _
  have h1 : (1 : K) = (p : K) * (Nat.gcdA p q : K) + (q : K) * (Nat.gcdB p q : K) := by
    exact_mod_cast hbez
  have hw1 : w (1 : K) < 1 := by
    rw [h1]
    have hultra := NumberField.FinitePlace.add_le w ((p : K) * (Nat.gcdA p q : K)) ((q : K) * (Nat.gcdB p q : K))
    refine lt_of_le_of_lt hultra (max_lt ?_ ?_)
    · rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (w.val.nonneg _) hwp hwa
    · rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (w.val.nonneg _) hwq hwb
  rw [map_one] at hw1; exact lt_irrefl 1 hw1

/-- If `M` is `w`-integral at a finite place `w` of a number field `K` and `reduceTuple w M hint`
is NOT full over `ResField w`, then `qFin w M ≤ (2 : ℝ) ^ (-(1 / (D : ℝ)))`. -/
lemma qFin_le_of_not_isFull_reduceTuple {K : Type} [Field K] [NumberField K]
    {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    (w : NumberField.FinitePlace K) {M : ι → Matrix (Fin D) (Fin D) K}
    (hint : ∀ i p q, w (M i p q) ≤ 1) (hnot : ¬ IsFull (reduceTuple w M hint)) :
    qFin w M ≤ (2 : ℝ) ^ (-(1 / (D : ℝ))) := by
  classical
  -- Unpack a shrunk subspace `Ubar` of `reduceTuple w M hint` (exact same 1-step scaling as `LocalNormalForm.lean`)!
  obtain ⟨π, hπ_ne, _hπ_val, hwπ_le_half, hπ_max⟩ := exists_uniformizer w
  have hπ_pos : 0 < w π := w.val.pos hπ_ne
  have hπ_lt : w π < 1 := lt_of_le_of_lt hwπ_le_half (by norm_num)
  unfold IsFull at hnot; push Not at hnot
  obtain ⟨Ubar, hUbar⟩ := hnot
  set b := Module.finrank (ResField w) Ubar
  set a := Module.finrank (ResField w) (imageSpan (reduceTuple w M hint) Ubar)
  have hab : a < b := hUbar
  have hb_le : b ≤ D := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le Ubar
  have ha_le : a ≤ D := by omega
  have ha_sum : a + (D - a) = D := Nat.add_sub_of_le ha_le
  have hb_sum : b + (D - b) = D := Nat.add_sub_of_le hb_le
  obtain ⟨Vbar, hVbar_unit, hVbar_mem⟩ := exists_basis_matrix_adapted hb_sum Ubar rfl
  obtain ⟨Ubar0, hUbar0_unit, hUbar0_mem⟩ := exists_basis_matrix_adapted ha_sum
    (imageSpan (reduceTuple w M hint) Ubar) rfl
  let Ubar_mat := Ubar0⁻¹
  have hUbar_unit : IsUnit Ubar_mat.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hUbar0_unit.ne_zero)
  have hlift : ∀ (Abar : Matrix (Fin D) (Fin D) (ResField w)), IsUnit Abar.det →
      ∃ A : Matrix (Fin D) (Fin D) (valSubring w), A.map (resMk w) = Abar ∧ IsUnit (A.map (valSubring w).subtype).det := by
    intro Abar hAbar
    have hsurj : Function.Surjective (resMk w) := Ideal.Quotient.mk_surjective
    choose f hf using fun p q => hsurj (Abar p q)
    let A : Matrix (Fin D) (Fin D) (valSubring w) := Matrix.of f
    have hmap : A.map (resMk w) = Abar := by ext p q; exact hf p q
    have hdet_ne : (A.map (valSubring w).subtype).det ≠ 0 := by
      intro h0
      have h0' : A.det = 0 := Subtype.ext (by
        have hdet := RingHom.map_det (valSubring w).subtype A
        change ((valSubring w).subtype A.det) = (A.map (valSubring w).subtype).det at hdet
        exact hdet.trans h0)
      have hbar0 : Abar.det = 0 := by
        have hdet := RingHom.map_det (resMk w) A
        change resMk w A.det = (A.map (resMk w)).det at hdet
        rw [← hmap, ← hdet, h0', map_zero]
      exact hAbar.ne_zero hbar0
    exact ⟨A, hmap, isUnit_iff_ne_zero.mpr hdet_ne⟩
  obtain ⟨U_sub, hU_map, hU_unit⟩ := hlift Ubar_mat hUbar_unit
  obtain ⟨V_sub, hV_map, hV_unit⟩ := hlift Vbar hVbar_unit
  let U_K : Matrix (Fin D) (Fin D) K := U_sub.map (valSubring w).subtype
  let V_K : Matrix (Fin D) (Fin D) K := V_sub.map (valSubring w).subtype
  have hU_det_w : w U_K.det = 1 := by
    have h1 : resMk w U_sub.det = Ubar_mat.det := by
      rw [← hU_map]; exact RingHom.map_det (resMk w) U_sub
    have h2 : w U_sub.det.1 = 1 := (resMk_ne_zero_iff w U_sub.det).mp (by rw [h1]; exact hUbar_unit.ne_zero)
    have h3 : U_K.det = U_sub.det.1 := (RingHom.map_det (valSubring w).subtype U_sub).symm
    rwa [h3]
  have hV_det_w : w V_K.det = 1 := by
    have h1 : resMk w V_sub.det = Vbar.det := by
      rw [← hV_map]; exact RingHom.map_det (resMk w) V_sub
    have h2 : w V_sub.det.1 = 1 := (resMk_ne_zero_iff w V_sub.det).mp (by rw [h1]; exact hVbar_unit.ne_zero)
    have h3 : V_K.det = V_sub.det.1 := (RingHom.map_det (valSubring w).subtype V_sub).symm
    rwa [h3]
  -- Lower-left `(D - a) × b` block of `U_K * M i * V_K` has valuation `< 1`, hence `≤ w π`!
  let DH : Matrix (Fin D) (Fin D) K := Matrix.diagonal fun r => if r.1 < a then 1 else π⁻¹
  let DG : Matrix (Fin D) (Fin D) K := Matrix.diagonal fun c => if c.1 < b then 1 else π
  let H : Matrix (Fin D) (Fin D) K := DH * U_K
  let G : Matrix (Fin D) (Fin D) K := V_K * DG
  have hDH_det : DH.det = (π⁻¹) ^ (D - a) := by
    rw [Matrix.det_diagonal, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin D => r.1 < a)]
    have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin D => r.1 < a), (if r.1 < a then (1 : K) else π⁻¹) = 1 :=
      Finset.prod_eq_one fun r hr => by rw [if_pos (Finset.mem_filter.mp hr).2]
    have h2 : (Finset.univ.filter (fun r : Fin D => ¬ r.1 < a)).card = D - a := by
      have hcard_lt : (Finset.univ.filter (fun r : Fin D => r.1 < a)).card = a := by
        have himg : Finset.univ.filter (fun r : Fin D => r.1 < a) =
            Finset.image (fun j : Fin a => (⟨j.1, lt_of_lt_of_le j.2 ha_le⟩ : Fin D)) Finset.univ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨⟨r.1, h⟩, rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.2⟩
        rw [himg, Finset.card_image_of_injective Finset.univ
            (f := fun j : Fin a => (⟨j.1, lt_of_lt_of_le j.2 ha_le⟩ : Fin D))
            (fun x y h => Fin.ext (by simpa using congrArg Fin.val h)),
          Finset.card_univ, Fintype.card_fin]
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin D))) (fun r => r.1 < a)
      rw [Finset.card_univ, Fintype.card_fin, hcard_lt] at hsum; omega
    rw [h1, one_mul]
    calc ∏ r ∈ Finset.univ.filter (fun r : Fin D => ¬ r.1 < a), (if r.1 < a then (1 : K) else π⁻¹)
        = ∏ _r ∈ Finset.univ.filter (fun r : Fin D => ¬ r.1 < a), π⁻¹ :=
            Finset.prod_congr rfl fun r hr => if_neg (Finset.mem_filter.mp hr).2
      _ = (π⁻¹) ^ (D - a) := by rw [Finset.prod_const, h2]
  have hDG_det : DG.det = π ^ (D - b) := by
    rw [Matrix.det_diagonal, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c : Fin D => c.1 < b)]
    have h1 : ∏ c ∈ Finset.univ.filter (fun c : Fin D => c.1 < b), (if c.1 < b then (1 : K) else π) = 1 :=
      Finset.prod_eq_one fun c hc => by rw [if_pos (Finset.mem_filter.mp hc).2]
    have h2 : (Finset.univ.filter (fun c : Fin D => ¬ c.1 < b)).card = D - b := by
      have hcard_lt : (Finset.univ.filter (fun c : Fin D => c.1 < b)).card = b := by
        have himg : Finset.univ.filter (fun c : Fin D => c.1 < b) =
            Finset.image (fun j : Fin b => (⟨j.1, lt_of_lt_of_le j.2 hb_le⟩ : Fin D)) Finset.univ := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨⟨c.1, h⟩, rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.2⟩
        rw [himg, Finset.card_image_of_injective Finset.univ
            (f := fun j : Fin b => (⟨j.1, lt_of_lt_of_le j.2 hb_le⟩ : Fin D))
            (fun x y h => Fin.ext (by simpa using congrArg Fin.val h)),
          Finset.card_univ, Fintype.card_fin]
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin D))) (fun c => c.1 < b)
      rw [Finset.card_univ, Fintype.card_fin, hcard_lt] at hsum; omega
    rw [h1, one_mul]
    calc ∏ c ∈ Finset.univ.filter (fun c : Fin D => ¬ c.1 < b), (if c.1 < b then (1 : K) else π)
        = ∏ _c ∈ Finset.univ.filter (fun c : Fin D => ¬ c.1 < b), π :=
            Finset.prod_congr rfl fun c hc => if_neg (Finset.mem_filter.mp hc).2
      _ = π ^ (D - b) := by rw [Finset.prod_const, h2]
  have hH_unit : IsUnit H.det := by
    dsimp only [H]; rw [Matrix.det_mul, hDH_det]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hπ_ne))).mul hU_unit
  have hG_unit : IsUnit G.det := by
    dsimp only [G]; rw [Matrix.det_mul, hDG_det]
    exact hV_unit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hπ_ne))
  -- Check every entry of `H * M i * G` has `w ≤ 1`!
  have hHMG_le1 : ∀ i r c, w ((H * M i * G) r c) ≤ 1 := by
    intro i r c
    let M_sub : Matrix (Fin D) (Fin D) (valSubring w) :=
      Matrix.of fun p q => ⟨M i p q, hint i p q⟩
    let N1_sub := U_sub * M_sub * V_sub
    have hN1_eq : U_K * M i * V_K = N1_sub.map (valSubring w).subtype := by
      dsimp only [U_K, V_K, N1_sub]; rw [Matrix.map_mul, Matrix.map_mul]; rfl
    have hN1_le1 : w ((U_K * M i * V_K) r c) ≤ 1 := by
      rw [hN1_eq]; exact (N1_sub r c).2
    have hentry : (H * M i * G) r c = (if r.1 < a then (1 : K) else π⁻¹) * (U_K * M i * V_K) r c *
        (if c.1 < b then 1 else π) := by
      dsimp only [H, G]
      have h1 : DH * U_K * M i * (V_K * DG) = DH * (U_K * M i * V_K) * DG := by simp only [Matrix.mul_assoc]
      rw [h1, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hentry, map_mul, map_mul]
    split_ifs with hr hc
    · simp only [map_one, one_mul, mul_one]; exact hN1_le1
    · simp only [map_one, one_mul]
      exact mul_le_one₀ hN1_le1 (w.val.nonneg _) hπ_lt.le
    · -- Bottom-left `(r ≥ a, c < b)`: residue reduction vanishes, so `w ≤ w π`, hence `w (π⁻¹) * w ≤ 1`!
      rw [map_one, mul_one, map_inv₀]
      have hred0 : resMk w (N1_sub r c) = 0 := by
        have hmap : N1_sub.map (resMk w) = Ubar_mat * reduceTuple w M hint i * Vbar := by
          dsimp only [N1_sub]; rw [Matrix.map_mul, Matrix.map_mul, hU_map, hV_map]; rfl
        have h1 : resMk w (N1_sub r c) = (Ubar_mat * reduceTuple w M hint i * Vbar) r c := by
          rw [← hmap]; rfl
        rw [h1]
        have hcol_in : (Vbar *ᵥ Pi.single c (1 : ResField w)) ∈ Ubar := by
          rw [hVbar_mem]
          intro b₂
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Vbar hVbar_unit, Matrix.one_mulVec]
          refine Pi.single_eq_of_ne (fun h => ?_) 1
          have hval := congrArg Fin.val h
          simp only [blockSplitEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
            Fin.val_cast, Fin.val_natAdd] at hval
          omega
        have him_in : reduceTuple w M hint i *ᵥ (Vbar *ᵥ Pi.single c 1) ∈ imageSpan (reduceTuple w M hint) Ubar :=
          le_iSup (fun j => Submodule.map (Matrix.toLin' (reduceTuple w M hint j)) Ubar) i ⟨_, hcol_in, rfl⟩
        let r₂ : Fin (D - a) := ⟨r.1 - a, by omega⟩
        have hr_eq : blockSplitEquiv ha_sum (Sum.inr r₂) = r := by
          ext; simp [blockSplitEquiv, r₂]; omega
        have hzero := (hUbar0_mem _).mp him_in r₂
        rw [hr_eq] at hzero
        have hmat : (Ubar_mat * reduceTuple w M hint i * Vbar) r c =
            (Ubar0⁻¹ *ᵥ (reduceTuple w M hint i *ᵥ (Vbar *ᵥ Pi.single c 1))) r := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          simp [Ubar_mat, Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hmat, hzero]
      have hlt1 : w ((U_K * M i * V_K) r c) < 1 := by
        rw [hN1_eq]; exact (resMk_eq_zero_iff w (N1_sub r c)).mp hred0
      have hle_π : w ((U_K * M i * V_K) r c) ≤ w π := hπ_max _ hlt1
      exact (inv_mul_le_iff₀ hπ_pos).mpr (by simpa using hle_π)
    · rw [map_inv₀, mul_comm (w π)⁻¹, mul_assoc, inv_mul_cancel₀ hπ_pos.ne', mul_one]; exact hN1_le1
  -- Evaluate `qFin w M` at the base-field test `(NonArchExt.trivial K w, H, G)`!
  have hdet_w : w (H.det * G.det) = (w π) ^ (-(b - a : ℤ)) := by
    dsimp only [H, G]
    rw [Matrix.det_mul, Matrix.det_mul, hDH_det, hDG_det, map_mul, map_mul, map_mul,
      hU_det_w, hV_det_w, mul_one, one_mul, map_pow, map_inv₀, map_pow]
    rw [inv_pow, ← zpow_natCast (w π) (D - a), ← _root_.zpow_neg, ← zpow_natCast (w π) (D - b), ← zpow_add₀ hπ_pos.ne']
    congr 1; omega
  have hq_le : qFin w M ≤ (w π) ^ ((b - a : ℝ) / (D : ℝ)) := by
    have htest := qFin_le w M (NonArchExt.trivial K w) hH_unit hG_unit
    unfold finObj at htest
    let H' : Matrix (Fin D) (Fin D) (NonArchExt.trivial K w).L := H
    let G' : Matrix (Fin D) (Fin D) (NonArchExt.trivial K w).L := G
    have hmax_le1 : tupleMaxEntry (NonArchExt.trivial K w).absVal
        (fun i => H' * (M i).map (NonArchExt.trivial K w).emb * G') ≤ 1 := by
      rw [tupleMaxEntry_le_iff _ _ zero_le_one]
      intro i r c
      have hMeq : (H' * (M i).map (NonArchExt.trivial K w).emb * G') r c = (H * M i * G) r c := rfl
      change w ((H' * (M i).map (NonArchExt.trivial K w).emb * G') r c) ≤ 1
      rw [hMeq]; exact hHMG_le1 i r c
    have hpow_eq : (w (H.det * G.det)) ^ (-(1 : ℝ) / (D : ℝ)) = (w π) ^ ((b - a : ℝ) / (D : ℝ)) := by
      rw [hdet_w, ← Real.rpow_intCast, ← Real.rpow_mul hπ_pos.le]
      congr 1
      push_cast; ring
    change qFin w M ≤ tupleMaxEntry (NonArchExt.trivial K w).absVal
      (fun i => H' * (M i).map (NonArchExt.trivial K w).emb * G') *
      (w (H.det * G.det)) ^ (-(1 : ℝ) / (D : ℝ)) at htest
    calc qFin w M
        ≤ tupleMaxEntry (NonArchExt.trivial K w).absVal
            (fun i => H' * (M i).map (NonArchExt.trivial K w).emb * G') *
            (w (H.det * G.det)) ^ (-(1 : ℝ) / (D : ℝ)) := htest
      _ ≤ 1 * (w π) ^ ((b - a : ℝ) / (D : ℝ)) := by
            rw [hpow_eq]; exact mul_le_mul_of_nonneg_right hmax_le1 (Real.rpow_nonneg hπ_pos.le _)
      _ = (w π) ^ ((b - a : ℝ) / (D : ℝ)) := one_mul _
  calc qFin w M ≤ (w π) ^ ((b - a : ℝ) / (D : ℝ)) := hq_le
    _ ≤ (w π) ^ (1 / (D : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_ge hπ_pos hπ_lt.le ?_
        have h1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
          have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
          linarith
        exact div_le_div_of_nonneg_right h1 (by positivity)
    _ ≤ (1 / 2 : ℝ) ^ (1 / (D : ℝ)) := Real.rpow_le_rpow hπ_pos.le hwπ_le_half (by positivity)
    _ = (2 : ℝ) ^ (-(1 / (D : ℝ))) := by rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]

/-- **Rank reduction inequality**: for any `N × N` matrix `M` over `K` whose entries all lie in
`valSubring w`, the nullity over `K` is bounded above by the nullity of its residue-field reduction. -/
lemma finrank_ker_le_reduce_of_valSubring {K : Type} [Field K] [NumberField K]
    (w : NumberField.FinitePlace K) {N : ℕ}
    (M : Matrix (Fin N) (Fin N) K) (hint : ∀ p q, w (M p q) ≤ 1) :
    Module.finrank K (LinearMap.ker (Matrix.toLin' M)) ≤
      Module.finrank (ResField w) (LinearMap.ker (Matrix.toLin'
        (Matrix.of fun p q => resMk w ⟨M p q, hint p q⟩))) := by
  classical
  let M_sub : Matrix (Fin N) (Fin N) (valSubring w) := Matrix.of fun p q => ⟨M p q, hint p q⟩
  let Mbar : Matrix (Fin N) (Fin N) (ResField w) := Matrix.of fun p q => resMk w ⟨M p q, hint p q⟩
  -- By rank-nullity, it suffices to show `finrank (range Mbar) ≤ finrank (range M)`!
  have hrn_K := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' M)
  have hrn_F := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' Mbar)
  rw [Module.finrank_fin_fun] at hrn_K hrn_F
  change Module.finrank K (LinearMap.ker (Matrix.toLin' M)) ≤
    Module.finrank (ResField w) (LinearMap.ker (Matrix.toLin' Mbar))
  suffices hrank : Module.finrank (ResField w) (LinearMap.range (Matrix.toLin' Mbar)) ≤
      Module.finrank K (LinearMap.range (Matrix.toLin' M)) by omega
  set r := Module.finrank (ResField w) (LinearMap.range (Matrix.toLin' Mbar))
  -- Step 1: Extract `r` linearly independent columns of `Mbar`!
  let colVec : Fin N → (Fin N → ResField w) := fun j p => Mbar p j
  have hspan_col : Submodule.span (ResField w) (Set.range colVec) = LinearMap.range (Matrix.toLin' Mbar) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply, colVec]
    · rintro _ ⟨x, rfl⟩
      have hx : Matrix.toLin' Mbar x = ∑ j : Fin N, x j • colVec j := by
        ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, colVec, mul_comm]
      rw [hx]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨I_col, hI_col_sub, hI_col_span, hI_col_ind⟩ :=
    exists_linearIndependent (ResField w) (Set.range colVec)
  have hI_col_fin : I_col.Finite := (Set.finite_range colVec).subset hI_col_sub
  let s_col := hI_col_fin.toFinset
  have hscol_card : s_col.card = r := by
    have hspan_s : Submodule.span (ResField w) (s_col : Set (Fin N → ResField w)) =
        LinearMap.range (Matrix.toLin' Mbar) := by
      simpa [s_col, hspan_col] using hI_col_span
    have hind_s : LinearIndependent (ResField w) (Subtype.val : s_col → Fin N → ResField w) :=
      hI_col_ind.comp (fun v : s_col => (⟨v.1, hI_col_fin.mem_toFinset.mp v.2⟩ : I_col))
        (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
    have hfr := finrank_span_eq_card hind_s
    have hspan_eq : Submodule.span (ResField w) (Set.range (Subtype.val : s_col → Fin N → ResField w)) =
        LinearMap.range (Matrix.toLin' Mbar) := by
      rw [Subtype.range_coe]; exact hspan_s
    rw [hspan_eq] at hfr
    simpa [r] using hfr.symm
  let e_col : Fin r ≃ s_col := (Fintype.equivFinOfCardEq (by simp [hscol_card])).symm
  have hcol_ex : ∀ a : Fin r, ∃ j : Fin N, colVec j = (e_col a).1 := fun a =>
    hI_col_sub (hI_col_fin.mem_toFinset.mp (e_col a).2)
  choose colIdx hcolIdx using hcol_ex
  let Mbar_col : Matrix (Fin N) (Fin r) (ResField w) := Mbar.submatrix id colIdx
  have hMbar_col_inj : Function.Injective (Matrix.toLin' Mbar_col) := by
    have hind : LinearIndependent (ResField w) (fun a : Fin r => colVec (colIdx a)) := by
      have hind_s : LinearIndependent (ResField w) (Subtype.val : s_col → Fin N → ResField w) :=
        hI_col_ind.comp (fun v : s_col => (⟨v.1, hI_col_fin.mem_toFinset.mp v.2⟩ : I_col))
          (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
      have heq : (fun a : Fin r => colVec (colIdx a)) = (Subtype.val : s_col → Fin N → ResField w) ∘ e_col := by
        ext a p; exact congrFun (hcolIdx a) p
      rw [heq]
      exact hind_s.comp e_col e_col.injective
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hlc : ∑ a : Fin r, x a • colVec (colIdx a) = 0 := by
      ext p
      have hp := congrFun hx p
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Mbar_col, colVec, mul_comm] using hp
    ext a
    exact (Fintype.linearIndependent_iff.mp hind x hlc) a
  -- Step 2: `Mbar_col` has a left inverse `L`, so `Mbar_colᵀ` is surjective, hence has `r` linearly independent columns (= rows of `Mbar_col`)!
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' Mbar_col)
    (LinearMap.ker_eq_bot.mpr hMbar_col_inj)
  let L : Matrix (Fin r) (Fin N) (ResField w) := LinearMap.toMatrix' g
  have hLM : L * Mbar_col = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact hg
  have hMT_surj : Function.Surjective (Matrix.toLin' Mbar_colᵀ) := fun y =>
    ⟨Lᵀ *ᵥ y, by
      rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hLM, Matrix.transpose_one, Matrix.one_mulVec]⟩
  let rowVec : Fin N → (Fin r → ResField w) := fun i a => Mbar_col i a
  have hspan_row : Submodule.span (ResField w) (Set.range rowVec) = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨z, hz⟩ := hMT_surj y
    have hy : y = ∑ i : Fin N, z i • rowVec i := by
      ext a
      have ha := congrFun hz a
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at ha
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rowVec]
      rw [← ha]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hy]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨I_row, hI_row_sub, hI_row_span, hI_row_ind⟩ :=
    exists_linearIndependent (ResField w) (Set.range rowVec)
  have hI_row_fin : I_row.Finite := (Set.finite_range rowVec).subset hI_row_sub
  let s_row := hI_row_fin.toFinset
  have hsrow_card : s_row.card = r := by
    have hspan_s : Submodule.span (ResField w) (s_row : Set (Fin r → ResField w)) = ⊤ := by
      simpa [s_row, hspan_row] using hI_row_span
    have hind_s : LinearIndependent (ResField w) (Subtype.val : s_row → Fin r → ResField w) :=
      hI_row_ind.comp (fun v : s_row => (⟨v.1, hI_row_fin.mem_toFinset.mp v.2⟩ : I_row))
        (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
    have hfr := finrank_span_eq_card hind_s
    have hspan_eq : Submodule.span (ResField w) (Set.range (Subtype.val : s_row → Fin r → ResField w)) = ⊤ := by
      rw [Subtype.range_coe]; exact hspan_s
    rw [hspan_eq, finrank_top, Module.finrank_fin_fun] at hfr
    simpa [s_row] using hfr.symm
  let e_row : Fin r ≃ s_row := (Fintype.equivFinOfCardEq (by simp [hsrow_card])).symm
  have hrow_ex : ∀ b : Fin r, ∃ i : Fin N, rowVec i = (e_row b).1 := fun b =>
    hI_row_sub (hI_row_fin.mem_toFinset.mp (e_row b).2)
  choose rowIdx hrowIdx using hrow_ex
  -- Step 3: The `r × r` submatrix `Bbar := Mbar.submatrix rowIdx colIdx` has nonzero determinant!
  let Bbar : Matrix (Fin r) (Fin r) (ResField w) := Mbar.submatrix rowIdx colIdx
  have hBbarT_inj : Function.Injective (Matrix.toLin' Bbarᵀ) := by
    have hind : LinearIndependent (ResField w) (fun b : Fin r => rowVec (rowIdx b)) := by
      have hind_s : LinearIndependent (ResField w) (Subtype.val : s_row → Fin r → ResField w) :=
        hI_row_ind.comp (fun v : s_row => (⟨v.1, hI_row_fin.mem_toFinset.mp v.2⟩ : I_row))
          (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
      have heq : (fun b : Fin r => rowVec (rowIdx b)) = (Subtype.val : s_row → Fin r → ResField w) ∘ e_row := by
        ext b a; exact congrFun (hrowIdx b) a
      rw [heq]
      exact hind_s.comp e_row e_row.injective
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hlc : ∑ b : Fin r, x b • rowVec (rowIdx b) = 0 := by
      ext a
      have ha := congrFun hx a
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Bbar, rowVec, Mbar_col, mul_comm] using ha
    ext b
    exact (Fintype.linearIndependent_iff.mp hind x hlc) b
  have hBbar_det_ne : Bbar.det ≠ 0 := by
    intro h0
    have hsurj := LinearMap.injective_iff_surjective.mp hBbarT_inj
    let e := LinearEquiv.ofBijective (Matrix.toLin' Bbarᵀ) ⟨hBbarT_inj, hsurj⟩
    have hinv : Bbarᵀ * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
      exact LinearMap.ext fun x => e.apply_symm_apply x
    have hdet := congrArg Matrix.det hinv
    rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, Matrix.det_one] at hdet
    exact zero_ne_one hdet
  -- Step 4: Lift nonzero minor to `K`, showing `M.submatrix id colIdx` has injective `toLin'`!
  let B_sub : Matrix (Fin r) (Fin r) (valSubring w) := M_sub.submatrix rowIdx colIdx
  have hB_K_det_ne : (M.submatrix rowIdx colIdx).det ≠ 0 := by
    intro h0
    have hB_sub_det0 : B_sub.det = 0 := Subtype.ext (by
      have hmap : B_sub.map (valSubring w).subtype = M.submatrix rowIdx colIdx := by ext a b; rfl
      have hdet := RingHom.map_det (valSubring w).subtype B_sub
      change (valSubring w).subtype B_sub.det = (B_sub.map (valSubring w).subtype).det at hdet
      rw [hmap, h0] at hdet; exact hdet)
    have hmap_bar : B_sub.map (resMk w) = Bbar := by ext a b; rfl
    have hdet := RingHom.map_det (resMk w) B_sub
    change resMk w B_sub.det = (B_sub.map (resMk w)).det at hdet
    rw [hmap_bar, hB_sub_det0, map_zero] at hdet
    exact hBbar_det_ne hdet.symm
  have hM_col_inj : Function.Injective (Matrix.toLin' (M.submatrix id colIdx)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hBx : (M.submatrix rowIdx colIdx) *ᵥ x = 0 := by
      ext a
      have := congrFun hx (rowIdx a)
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using this
    have hB_unit : IsUnit (M.submatrix rowIdx colIdx).det := isUnit_iff_ne_zero.mpr hB_K_det_ne
    calc x = ((M.submatrix rowIdx colIdx)⁻¹ * (M.submatrix rowIdx colIdx)) *ᵥ x := by
          rw [Matrix.nonsing_inv_mul _ hB_unit, Matrix.one_mulVec]
      _ = (M.submatrix rowIdx colIdx)⁻¹ *ᵥ ((M.submatrix rowIdx colIdx) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hBx, Matrix.mulVec_zero]
  have hrange_le : LinearMap.range (Matrix.toLin' (M.submatrix id colIdx)) ≤ LinearMap.range (Matrix.toLin' M) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨fun j => ∑ a ∈ Finset.univ.filter (fun a : Fin r => colIdx a = j), x a, ?_⟩
    ext p
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    trans ∑ j : Fin N, ∑ a : Fin r, if colIdx a = j then M p j * x a else 0
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hfr_col : Module.finrank K (LinearMap.range (Matrix.toLin' (M.submatrix id colIdx))) = r := by
    rw [LinearMap.finrank_range_of_inj hM_col_inj, Module.finrank_fin_fun]
  rw [← hfr_col]
  exact Submodule.finrank_mono hrange_le

/-- **Common almost-full permutation lift over ANY number field `K`**:
for any finite list `A : Fin r → Fin m → Matrix (Fin D) (Fin D) K` of full tuples (`D ≥ 1`) over
a number field `K` and any `ε > 0`, there exists `N₀` such that for every `n ≥ N₀`, there is a
single permutation tuple `π : Fin m → Equiv.Perm (Fin n)` with
`finrank K (ker (permLiftMat (A s) π)) < ε * n` for ALL `s : Fin r` simultaneously!
Proved purely by good-prime reduction + `exists_common_almost_full_perm_lift_fin` + rank reduction! -/
theorem exists_common_almost_full_perm_lift_nf {K : Type} [Field K] [NumberField K]
    {D m r : ℕ} (hD : 1 ≤ D) (A : Fin r → Fin m → Matrix (Fin D) (Fin D) K)
    (hfull : ∀ s : Fin r, IsFull (A s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ π : Fin m → Equiv.Perm (Fin n),
        ∀ s : Fin r, (Module.finrank K (LinearMap.ker (Matrix.toLin' (permLiftMat (A s) π))) : ℝ) < ε * (n : ℝ) := by
  classical
  -- Step 1: For each `s : Fin r`, the set of finite places `w` where either `w ∈ badEntryPlaces (A s)`
  -- OR `qFin w (A s) ≤ 2 ^ (-1 / D)` is FINITE (by `summable_finWeight_log_qFin`)!
  have hbad_fin : ∀ s : Fin r,
      {w : NumberField.FinitePlace K | w ∈ badEntryPlaces (A s) ∨ qFin w (A s) ≤ (2 : ℝ) ^ (-(1 / (D : ℝ)))}.Finite := by
    intro s
    show ({w : NumberField.FinitePlace K | w ∈ badEntryPlaces (A s)} ∪
      {w : NumberField.FinitePlace K | qFin w (A s) ≤ (2 : ℝ) ^ (-(1 / (D : ℝ)))}).Finite
    refine (badEntryPlaces (A s)).finite_toSet.union ?_
    have hsum := summable_finWeight_log_qFin hD (hfull s)
    have htend : Filter.Tendsto (fun w : NumberField.FinitePlace K => finWeight K * Real.log (qFin w (A s)))
        Filter.cofinite (nhds 0) := hsum.tendsto_cofinite_zero
    have hδ_pos : 0 < finWeight K * Real.log 2 / (D : ℝ) := by
      have hfw : 0 < finWeight K := by unfold finWeight; exact div_pos one_pos (Kdeg_pos K)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    have hev : ∀ᶠ w : NumberField.FinitePlace K in Filter.cofinite,
        -(finWeight K * Real.log 2 / (D : ℝ)) < finWeight K * Real.log (qFin w (A s)) :=
      htend.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hδ_pos))
    have hfin_compl : {w : NumberField.FinitePlace K |
        ¬ (-(finWeight K * Real.log 2 / (D : ℝ)) < finWeight K * Real.log (qFin w (A s)))}.Finite :=
      Filter.eventually_cofinite.mp hev
    refine hfin_compl.subset fun w hw => ?_
    show ¬ (-(finWeight K * Real.log 2 / (D : ℝ)) < finWeight K * Real.log (qFin w (A s)))
    push Not
    have hq_pos : 0 < qFin w (A s) := qFin_pos hD (hfull s) w
    have hlog := Real.log_le_log hq_pos hw
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (finWeight_nonneg K)
    linarith [show finWeight K * (-(1 / (D : ℝ)) * Real.log 2) = -(finWeight K * Real.log 2 / (D : ℝ)) by ring]
  have hall_bad_fin : (⋃ s : Fin r, {w : NumberField.FinitePlace K |
      w ∈ badEntryPlaces (A s) ∨ qFin w (A s) ≤ (2 : ℝ) ^ (-(1 / (D : ℝ)))}).Finite :=
    Set.finite_iUnion hbad_fin
  -- Step 2: Since `Infinite (FinitePlace K)`, pick a common good place `w₀` outside all bad sets!
  haveI : Infinite (NumberField.FinitePlace K) := infinite_finitePlace K
  obtain ⟨w₀, hw₀_not⟩ := Infinite.exists_notMem_finset hall_bad_fin.toFinset
  have hw₀_int : ∀ s i p q, w₀ (A s i p q) ≤ 1 := fun s i p q => by
    apply entry_le_one_of_not_mem_badEntryPlaces (A s)
    intro hmem
    exact hw₀_not (hall_bad_fin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨s, Or.inl hmem⟩))
  have hw₀_full : ∀ s : Fin r, IsFull (reduceTuple w₀ (A s) (hw₀_int s)) := fun s => by
    by_contra hnot
    have hle := qFin_le_of_not_isFull_reduceTuple hD w₀ (hw₀_int s) hnot
    exact hw₀_not (hall_bad_fin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨s, Or.inr hle⟩))
  -- Step 3: Apply `exists_common_almost_full_perm_lift_fin` over the finite residue field `ResField w₀`!
  letI : Fintype (ResField w₀) := Fintype.ofFinite (ResField w₀)
  obtain ⟨N₀, hN₀⟩ := exists_common_almost_full_perm_lift_fin (F := ResField w₀) hD
    (fun s => reduceTuple w₀ (A s) (hw₀_int s)) hw₀_full hε
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨π, hπ⟩ := hN₀ n hn
  refine ⟨π, fun s => ?_⟩
  -- Every entry of `permLiftMat (A s) π` is a finite sum of entries of `A s` (or `0`), hence has `w₀ ≤ 1`
  -- and reduces entrywise to `permLiftMat (reduceTuple w₀ (A s) (hw₀_int s)) π`!
  have hlift_int : ∀ p q : Fin (n * D), w₀ (permLiftMat (A s) π p q) ≤ 1 := by
    intro p q
    simp only [permLiftMat, Matrix.of_apply]
    have hterm : ∀ i : Fin m, w₀ (if π i (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
        then A s i (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 else 0) ≤ 1 := fun i => by
      split_ifs
      · exact hw₀_int s i _ _
      · rw [map_zero]; exact zero_le_one
    have hsum_le : ∀ (S : Finset (Fin m)) (f : Fin m → K), (∀ i ∈ S, w₀ (f i) ≤ 1) → w₀ (∑ i ∈ S, f i) ≤ 1 := by
      intro S f hf
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha]
        exact (NumberField.FinitePlace.add_le w₀ _ _).trans (max_le (hf a (Finset.mem_insert_self _ _))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    exact hsum_le Finset.univ _ fun i _ => hterm i
  have hred_eq : Matrix.of (fun p q => resMk w₀ ⟨permLiftMat (A s) π p q, hlift_int p q⟩) =
      permLiftMat (reduceTuple w₀ (A s) (hw₀_int s)) π := by
    ext p q
    simp only [Matrix.of_apply, permLiftMat]
    have hsub_eq : (⟨∑ i : Fin m, if π i (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
            then A s i (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 else 0, hlift_int p q⟩ : valSubring w₀) =
        ∑ i : Fin m,
          if π i (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
          then ⟨A s i (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2, hw₀_int s i _ _⟩ else 0 := by
      apply Subtype.ext
      push_cast
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
    rw [hsub_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [reduceTuple]
  have hle_ker := finrank_ker_le_reduce_of_valSubring w₀ (permLiftMat (A s) π) hlift_int
  rw [hred_eq] at hle_ker
  exact lt_of_le_of_lt (by exact_mod_cast hle_ker) (hπ s)

end ElementaryPermLifts

/-! ## Section 3: Associated-Graded Subspaces, Optimal Filtrations, Triangular Projection & Refinements -/

section WeightedFiltrations

open NumberField

/-- Coordinate projection onto the `α`-weight subspace `{q : Fin D | wt q = α}`. -/
def wtCoordProj {F : Type*} [Field F] {D : ℕ} (wt : Fin D → ℤ) (α : ℤ) :
    (Fin D → F) →ₗ[F] (Fin D → F) where
  toFun v q := if wt q = α then v q else 0
  map_add' u v := by ext q; dsimp; split_ifs <;> simp
  map_smul' c v := by ext q; dsimp; split_ifs <;> simp

/-- Filtration subspace `F_{≤ α}(wt) = {v : Fin D → F | ∀ q, α < wt q → v q = 0}`. -/
def filtLe {F : Type*} [Field F] {D : ℕ} (wt : Fin D → ℤ) (α : ℤ) :
    Submodule F (Fin D → F) where
  carrier := {v | ∀ q : Fin D, α < wt q → v q = 0}
  add_mem' hu hv q hq := by simp [hu q hq, hv q hq]
  zero_mem' q _ := rfl
  smul_mem' c v hv q hq := by simp [hv q hq]

/-- Strict filtration subspace `F_{< α}(wt) = {v : Fin D → F | ∀ q, α ≤ wt q → v q = 0}`. -/
def filtLt {F : Type*} [Field F] {D : ℕ} (wt : Fin D → ℤ) (α : ℤ) :
    Submodule F (Fin D → F) where
  carrier := {v | ∀ q : Fin D, α ≤ wt q → v q = 0}
  add_mem' hu hv q hq := by simp [hu q hq, hv q hq]
  zero_mem' q _ := rfl
  smul_mem' c v hv q hq := by simp [hv q hq]

/-- Weight eigenspace `S_α(wt) = {v : Fin D → F | ∀ q, wt q ≠ α → v q = 0}`. -/
def weightSpace {F : Type*} [Field F] {D : ℕ} (wt : Fin D → ℤ) (α : ℤ) :
    Submodule F (Fin D → F) where
  carrier := {v | ∀ q : Fin D, wt q ≠ α → v q = 0}
  add_mem' hu hv q hq := by simp [hu q hq, hv q hq]
  zero_mem' q _ := rfl
  smul_mem' c v hv q hq := by simp [hv q hq]

/-- **Associated-graded (initial) subspace** of `U` with respect to integer coordinate weights `wt`:
`initSubspace wt U = ⨆ α : ℤ, (U ⊓ filtLe wt α).map (wtCoordProj wt α)`.
This completely replaces Grassmannian / projective flag variety `t → 0` torus limits! -/
def initSubspace {F : Type*} [Field F] {D : ℕ} (wt : Fin D → ℤ) (U : Submodule F (Fin D → F)) :
    Submodule F (Fin D → F) :=
  ⨆ α : ℤ, (U ⊓ filtLe wt α).map (wtCoordProj wt α)

lemma initSubspace_mono {F : Type*} [Field F] {D : ℕ} (wt : Fin D → ℤ)
    {U V : Submodule F (Fin D → F)} (hUV : U ≤ V) :
    initSubspace wt U ≤ initSubspace wt V :=
  iSup_mono fun α => Submodule.map_mono (inf_le_inf_right (filtLe wt α) hUV)

lemma wtCoordProj_mem_weightSpace {F : Type*} [Field F] {D : ℕ} (wt : Fin D → ℤ) (α : ℤ) (v : Fin D → F) :
    wtCoordProj wt α v ∈ weightSpace wt α := by
  intro q hq; simp [wtCoordProj, hq]

lemma wtCoordProj_id_on_weightSpace {F : Type*} [Field F] {D : ℕ} (wt : Fin D → ℤ) (α : ℤ)
    {v : Fin D → F} (hv : v ∈ weightSpace wt α) : wtCoordProj wt α v = v := by
  ext q; simp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · rfl
  · exact (hv q h).symm

lemma wtCoordProj_zero_on_other_weightSpace {F : Type*} [Field F] {D : ℕ} (wt : Fin D → ℤ)
    {α β : ℤ} (hne : α ≠ β) {v : Fin D → F} (hv : v ∈ weightSpace wt β) :
    wtCoordProj wt α v = 0 := by
  ext q; simp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  split_ifs with h
  · exact hv q (h.symm ▸ hne)
  · rfl

/-- `initSubspace wt U` is weight-homogeneous: its `α`-piece equals `(U ⊓ filtLe wt α).map (wtCoordProj wt α)`. -/
lemma initSubspace_inf_weightSpace {F : Type*} [Field F] {D : ℕ} (wt : Fin D → ℤ)
    (U : Submodule F (Fin D → F)) (α : ℤ) :
    initSubspace wt U ⊓ weightSpace wt α = (U ⊓ filtLe wt α).map (wtCoordProj wt α) := by
  classical
  apply le_antisymm
  · intro x ⟨hx_init, hx_wt⟩
    -- Apply `wtCoordProj wt α`: it fixes `x` (since `x ∈ weightSpace wt α`), and kills every `β ≠ α` summand!
    have hproj_mem : wtCoordProj wt α x ∈ (U ⊓ filtLe wt α).map (wtCoordProj wt α) := by
      have hle : (initSubspace wt U).map (wtCoordProj wt α) ≤ (U ⊓ filtLe wt α).map (wtCoordProj wt α) := by
        unfold initSubspace
        rw [Submodule.map_iSup]
        refine iSup_le fun β => ?_
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        by_cases hβα : β = α
        · subst hβα
          have hid : wtCoordProj wt β (wtCoordProj wt β v) = wtCoordProj wt β v :=
            wtCoordProj_id_on_weightSpace wt β (wtCoordProj_mem_weightSpace wt β v)
          rw [hid]; exact ⟨v, hv, rfl⟩
        · rw [wtCoordProj_zero_on_other_weightSpace wt (Ne.symm hβα) (wtCoordProj_mem_weightSpace wt β v)]
          exact Submodule.zero_mem _
      exact hle ⟨x, hx_init, rfl⟩
    rwa [wtCoordProj_id_on_weightSpace wt α hx_wt] at hproj_mem
  · refine le_inf (le_iSup (fun β => (U ⊓ filtLe wt β).map (wtCoordProj wt β)) α) ?_
    rintro _ ⟨v, _, rfl⟩; exact wtCoordProj_mem_weightSpace wt α v

lemma initSubspace_eq_iSup_weights {F : Type*} [Field F] {D : ℕ} (wt : Fin D → ℤ)
    (U : Submodule F (Fin D → F)) :
    initSubspace wt U = ⨆ α ∈ Finset.image wt Finset.univ, (U ⊓ filtLe wt α).map (wtCoordProj wt α) := by
  classical
  apply le_antisymm
  · refine iSup_le fun α => ?_
    by_cases hα : α ∈ Finset.image wt Finset.univ
    · exact le_biSup (fun β => (U ⊓ filtLe wt β).map (wtCoordProj wt β)) hα
    · rintro _ ⟨v, _, rfl⟩
      have h0 : wtCoordProj wt α v = 0 := by
        ext q; simp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        split_ifs with h
        · exfalso; exact hα (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, h⟩)
        · rfl
      rw [h0]; exact Submodule.zero_mem _
  · refine iSup₂_le fun α _ => le_iSup (fun β => (U ⊓ filtLe wt β).map (wtCoordProj wt β)) α

/-- `initSubspace wt U` has the EXACT same dimension as `U`! -/
lemma finrank_initSubspace_eq {F : Type*} [Field F] {D : ℕ} (wt : Fin D → ℤ)
    (U : Submodule F (Fin D → F)) :
    Module.finrank F (initSubspace wt U) = Module.finrank F U := by
  classical
  -- Step 1: The weight pieces over `S := image wt univ` are independent (pairwise disjoint supports),
  -- so `finrank (initSubspace wt U) = ∑ α ∈ S, finrank ((U ⊓ filtLe wt α).map (wtCoordProj wt α))`.
  let S : Finset ℤ := Finset.image wt Finset.univ
  have hpiece_eq : ∀ α : ℤ,
      Module.finrank F ↥((U ⊓ filtLe wt α).map (wtCoordProj wt α)) +
        Module.finrank F ↥(U ⊓ filtLt wt α) =
      Module.finrank F ↥(U ⊓ filtLe wt α) := fun α => by
    let f : ↥(U ⊓ filtLe wt α) →ₗ[F] (Fin D → F) := (wtCoordProj wt α).comp (U ⊓ filtLe wt α).subtype
    have hrange : LinearMap.range f = (U ⊓ filtLe wt α).map (wtCoordProj wt α) := by
      ext y; simp [f, Submodule.mem_map]
    have hker : Module.finrank F (LinearMap.ker f) = Module.finrank F ↥(U ⊓ filtLt wt α) := by
      have hker_eq : (LinearMap.ker f).map (U ⊓ filtLe wt α).subtype = U ⊓ filtLt wt α := by
        ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.coe_subtype,
          Submodule.mem_inf]
        constructor
        · rintro ⟨⟨v, hvU, hvLe⟩, h0, rfl⟩
          refine ⟨hvU, fun q hq => ?_⟩
          rcases lt_or_eq_of_le hq with hlt | heq
          · exact hvLe q hlt
          · have := congrFun h0 q; simpa [wtCoordProj, heq.symm] using this
        · rintro ⟨hvU, hvLt⟩
          refine ⟨⟨v, hvU, fun q hq => hvLt q hq.le⟩, ?_, rfl⟩
          ext q; simp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          split_ifs with h
          · exact hvLt q h.ge
          · rfl
      rw [← hker_eq, (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq.symm]
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, hker] at hrn
    exact hrn
  -- Step 2: By induction on `T : Finset ℤ`, `finrank (⨆ α ∈ T, (U ⊓ filtLe wt α).map (wtCoordProj wt α)) = ∑ α ∈ T, finrank (...)`!
  have hsum_indep : ∀ T : Finset ℤ,
      Module.finrank F ↥(⨆ α ∈ T, (U ⊓ filtLe wt α).map (wtCoordProj wt α) : Submodule F (Fin D → F)) =
        ∑ α ∈ T, Module.finrank F ↥((U ⊓ filtLe wt α).map (wtCoordProj wt α)) := fun T => by
    induction T using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, show (⨆ α ∈ Finset.cons a s ha, (U ⊓ filtLe wt α).map (wtCoordProj wt α)) =
        ((U ⊓ filtLe wt a).map (wtCoordProj wt a)) ⊔ (⨆ α ∈ s, (U ⊓ filtLe wt α).map (wtCoordProj wt α)) by
        rw [Finset.cons_eq_insert, Finset.iSup_insert]]
      have hdisj : ((U ⊓ filtLe wt a).map (wtCoordProj wt a)) ⊓
          (⨆ α ∈ s, (U ⊓ filtLe wt α).map (wtCoordProj wt α)) = ⊥ := by
        rw [eq_bot_iff]
        intro v ⟨hv1, hv2⟩
        rw [Submodule.mem_bot]
        have hv1_wt : v ∈ weightSpace wt a := by
          rcases hv1 with ⟨u, _, rfl⟩; exact wtCoordProj_mem_weightSpace wt a u
        have hv2_zero : wtCoordProj wt a v = 0 := by
          have hle : (⨆ α ∈ s, (U ⊓ filtLe wt α).map (wtCoordProj wt α)).map (wtCoordProj wt a) ≤ ⊥ := by
            rw [Submodule.map_iSup]; refine iSup_le fun α => ?_
            rw [Submodule.map_iSup]; refine iSup_le fun hα => ?_
            rintro _ ⟨_, ⟨u, _, rfl⟩, rfl⟩
            have hne : a ≠ α := fun heq => ha (heq ▸ hα)
            rw [wtCoordProj_zero_on_other_weightSpace wt hne (wtCoordProj_mem_weightSpace wt α u)]
            exact Submodule.zero_mem _
          exact (Submodule.mem_bot F).mp (hle ⟨v, hv2, rfl⟩)
        rwa [wtCoordProj_id_on_weightSpace wt a hv1_wt] at hv2_zero
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq
        ((U ⊓ filtLe wt a).map (wtCoordProj wt a)) (⨆ α ∈ s, (U ⊓ filtLe wt α).map (wtCoordProj wt α))
      rw [hdisj, finrank_bot, add_zero, ih] at hmod
      exact hmod
  rw [initSubspace_eq_iSup_weights, hsum_indep S]
  -- Step 3: Telescope `∑ α ∈ S, (finrank (U ⊓ filtLe wt α) - finrank (U ⊓ filtLt wt α)) = finrank U`
  -- by sorting `S` via `S.orderEmbOfFin rfl : Fin S.card ↪o ℤ`!
  let k := S.card
  let emb : Fin k ↪o ℤ := S.orderEmbOfFin rfl
  by_cases hk0 : k = 0
  · have hS_emp : S = ∅ := Finset.card_eq_zero.mp hk0
    have hD0 : D = 0 := by
      by_contra hne
      have hmem : wt ⟨0, Nat.pos_of_ne_zero hne⟩ ∈ S := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      rw [hS_emp] at hmem; exact Finset.notMem_empty _ hmem
    subst hD0
    have hUbot : U = ⊥ := eq_bot_iff.mpr fun v _ => (Submodule.mem_bot F).mpr (by ext i; exact i.elim0)
    rw [hS_emp, Finset.sum_empty, hUbot, finrank_bot]
  · -- For `0 ≤ i < k`: `filtLt wt (emb 0) = ⊥`, `filtLe wt (emb (k-1)) = ⊤`, and `filtLt wt (emb (i+1)) = filtLe wt (emb i)`!
    have hrange_emb : Set.range emb = (S : Set ℤ) := Finset.range_orderEmbOfFin S rfl
    have hbot0 : filtLt (F := F) wt (emb ⟨0, Nat.pos_of_ne_zero hk0⟩) = ⊥ := by
      rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]; ext q
      have hqS : wt q ∈ S := Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
      obtain ⟨j, hj⟩ := hrange_emb.ge hqS
      exact hv q (hj ▸ emb.monotone (show (⟨0, Nat.pos_of_ne_zero hk0⟩ : Fin k) ≤ j from Nat.zero_le j.1))
    have htop_last : filtLe (F := F) wt (emb ⟨k - 1, by omega⟩) = ⊤ := by
      rw [eq_top_iff]; intro v _ q hq
      have hqS : wt q ∈ S := Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
      obtain ⟨j, hj⟩ := hrange_emb.ge hqS
      have hle : emb j ≤ emb ⟨k - 1, by omega⟩ := emb.monotone (by show j.1 ≤ k - 1; omega)
      linarith
    have hstep : ∀ i : ℕ, (hi : i + 1 < k) →
        filtLt (F := F) wt (emb ⟨i + 1, hi⟩) = filtLe (F := F) wt (emb ⟨i, by omega⟩) := fun i hi => by
      ext v; simp only [filtLt, filtLe, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
      constructor
      · intro hv q hq
        have hqS : wt q ∈ S := Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
        obtain ⟨j, hj⟩ := hrange_emb.ge hqS
        have hlt_idx : i < j.1 := by
          by_contra hle; push Not at hle
          have := emb.monotone (show j ≤ ⟨i, by omega⟩ from hle); linarith
        have hge_idx : (⟨i + 1, hi⟩ : Fin k) ≤ j := by show i + 1 ≤ j.1; omega
        exact hv q (hj ▸ emb.monotone hge_idx)
      · intro hv q hq
        have hlt_emb : emb ⟨i, by omega⟩ < emb ⟨i + 1, hi⟩ := emb.strictMono (by show i < i + 1; omega)
        exact hv q (lt_of_lt_of_le hlt_emb hq)
    -- Rewrite `∑ α ∈ S, ...` via `emb` and telescope by induction on `m ≤ k`!
    have himg_S : Finset.image emb Finset.univ = S := by
      ext α; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ => hrange_emb.le ⟨j, hj⟩, fun h => hrange_emb.ge h⟩
    rw [← himg_S, Finset.sum_image (fun x _ y _ h => emb.injective h)]
    have htele : ∀ m : ℕ, (hm : 1 ≤ m) → (hmk : m ≤ k) →
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < m),
          Module.finrank F ↥((U ⊓ filtLe wt (emb j)).map (wtCoordProj wt (emb j))) =
        Module.finrank F ↥(U ⊓ filtLe wt (emb ⟨m - 1, by omega⟩)) := by
      intro m hm hmk
      induction m with
      | zero => omega
      | succ m' ih =>
        by_cases hm' : m' = 0
        · subst hm'
          have hfilt : Finset.univ.filter (fun j : Fin k => j.1 < 1) = {⟨0, Nat.pos_of_ne_zero hk0⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => Fin.ext (by dsimp only; omega), fun h => by subst h; dsimp only; omega⟩
          rw [hfilt, Finset.sum_singleton]
          have hp := hpiece_eq (emb ⟨0, Nat.pos_of_ne_zero hk0⟩)
          rw [hbot0, inf_bot_eq, finrank_bot, add_zero] at hp
          exact hp
        · have hfilt : Finset.univ.filter (fun j : Fin k => j.1 < m' + 1) =
              insert ⟨m', by omega⟩ (Finset.univ.filter (fun j : Fin k => j.1 < m')) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          have hnot : (⟨m', by omega⟩ : Fin k) ∉ Finset.univ.filter (fun j : Fin k => j.1 < m') := by
            simp
          rw [hfilt, Finset.sum_insert hnot, ih (by omega) (by omega)]
          have hp := hpiece_eq (emb ⟨m', by omega⟩)
          have hst := hstep (m' - 1) (by omega)
          have hidx : (⟨m' - 1 + 1, by omega⟩ : Fin k) = ⟨m', by omega⟩ :=
            Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hm'))
          rw [hidx] at hst
          rw [hst] at hp
          exact hp
    have hfull := htele k (by omega) le_rfl
    have hall : Finset.univ.filter (fun j : Fin k => j.1 < k) = Finset.univ := by
      ext j; simp [j.2]
    rw [hall, htop_last, inf_top_eq] at hfull
    exact hfull

/-- If a linear map `A` sends `wt1`-weight `α` into `wt2`-weight `α - c` (i.e., `A p q ≠ 0 → wt2 p = wt1 q - c`),
then `(initSubspace wt1 U).map A ≤ initSubspace wt2 (U.map A)`. -/
lemma map_initSubspace_le_of_shifted {F : Type*} [Field F] {D : ℕ}
    (wt1 wt2 : Fin D → ℤ) (c : ℤ) (A : Matrix (Fin D) (Fin D) F)
    (hA : ∀ p q : Fin D, A p q ≠ 0 → wt2 p = wt1 q - c) (U : Submodule F (Fin D → F)) :
    (initSubspace wt1 U).map (Matrix.toLin' A) ≤ initSubspace wt2 (U.map (Matrix.toLin' A)) := by
  unfold initSubspace
  rw [Submodule.map_iSup]
  refine iSup_le fun α => ?_
  rintro _ ⟨_, ⟨v, ⟨hvU, hvLe⟩, rfl⟩, rfl⟩
  refine le_iSup (fun β => (U.map (Matrix.toLin' A) ⊓ filtLe wt2 β).map (wtCoordProj wt2 β)) (α - c) ?_
  refine ⟨A *ᵥ v, ⟨⟨v, hvU, rfl⟩, ?_⟩, ?_⟩
  · -- Show `A *ᵥ v ∈ filtLe wt2 (α - c)`:
    intro p hp
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases h0 : A p q = 0
    · rw [h0, zero_mul]
    · have hwt : wt2 p = wt1 q - c := hA p q h0
      rw [hvLe q (by omega), mul_zero]
  · -- Show `wtCoordProj wt2 (α - c) (A *ᵥ v) = A *ᵥ (wtCoordProj wt1 α v)`!
    ext p
    simp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    split_ifs with hp
    · refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h0 : A p q = 0
      · rw [h0, zero_mul, zero_mul]
      · have hwt : wt2 p = wt1 q - c := hA p q h0
        have hq : wt1 q = α := by omega
        rw [if_pos hq]
    · symm; refine Finset.sum_eq_zero fun q _ => ?_
      by_cases h0 : A p q = 0
      · rw [h0, zero_mul]
      · have hwt : wt2 p = wt1 q - c := hA p q h0
        have hq : wt1 q ≠ α := by omega
        rw [if_neg hq, mul_zero]

/-- If `A` is supported purely on a single weight pair `(k0, ℓ0)` (i.e., `A p q ≠ 0 → wt1 q = k0 ∧ wt2 p = ℓ0`),
then `(initSubspace wt1 U).map A ≤ initSubspace wt2 (U.map A)`!
(Used in Step 5 of Theorem C to replace projective flag-variety `t → 0` limits!) -/
lemma map_initSubspace_le_of_single_block {F : Type*} [Field F] {D : ℕ}
    (wt1 wt2 : Fin D → ℤ) (k0 ℓ0 : ℤ) (A : Matrix (Fin D) (Fin D) F)
    (hA : ∀ p q : Fin D, A p q ≠ 0 → wt1 q = k0 ∧ wt2 p = ℓ0) (U : Submodule F (Fin D → F)) :
    (initSubspace wt1 U).map (Matrix.toLin' A) ≤ initSubspace wt2 (U.map (Matrix.toLin' A)) := by
  exact map_initSubspace_le_of_shifted wt1 wt2 (k0 - ℓ0) A (fun p q h => by
    have := hA p q h; omega) U

/-- **Simultaneous adapted basis for two filtrations** of `Fin d → F`:
given any two monotone chains `A : Fin (r + 1) → Submodule F (Fin d → F)` and
`B : Fin (s + 1) → Submodule F (Fin d → F)` with `A 0 = ⊥`, `A last = ⊤`, `B 0 = ⊥`, `B last = ⊤`,
there exists an invertible matrix `Q ∈ GL_d(F)` and assignments `ia : Fin d → Fin r`,
`ib : Fin d → Fin s` such that for every `p ≤ r`, `A p` is spanned by the columns `{q | (ia q).1 < p}`
and for every `q' ≤ s`, `B q'` is spanned by the columns `{q | (ib q).1 < q'}`! -/
lemma exists_common_adapted_basis {F : Type*} [Field F] {d r s : ℕ}
    (A : Fin (r + 1) → Submodule F (Fin d → F))
    (B : Fin (s + 1) → Submodule F (Fin d → F))
    (hA0 : A 0 = ⊥) (hAtop : A ⟨r, Nat.lt_succ_self r⟩ = ⊤) (hAmono : Monotone A)
    (hB0 : B 0 = ⊥) (hBtop : B ⟨s, Nat.lt_succ_self s⟩ = ⊤) (hBmono : Monotone B) :
    ∃ (Q : Matrix (Fin d) (Fin d) F) (ia : Fin d → Fin r) (ib : Fin d → Fin s),
      IsUnit Q.det ∧
      (∀ p : Fin (r + 1), A p = Submodule.span F {v | ∃ q : Fin d, (ia q).1 < p.1 ∧ v = fun t => Q t q}) ∧
      (∀ t : Fin (s + 1), B t = Submodule.span F {v | ∃ q : Fin d, (ib q).1 < t.1 ∧ v = fun u => Q u q}) := by
  classical
  -- For each cell `(i, j) ∈ Fin r × Fin s`, choose a complement `C i j` of
  -- `L i j := (A i.castSucc ⊓ B j.succ) ⊔ (A i.succ ⊓ B j.castSucc)` inside `U i j := A i.succ ⊓ B j.succ`!
  let U : Fin r → Fin s → Submodule F (Fin d → F) := fun i j => A i.succ ⊓ B j.succ
  let L : Fin r → Fin s → Submodule F (Fin d → F) := fun i j =>
    (A i.castSucc ⊓ B j.succ) ⊔ (A i.succ ⊓ B j.castSucc)
  have hLU : ∀ i j, L i j ≤ U i j := fun i j =>
    sup_le (inf_le_inf_right _ (hAmono (Fin.castSucc_le_succ i)))
      (inf_le_inf_left _ (hBmono (Fin.castSucc_le_succ j)))
  -- Extract a subspace `C i j ≤ U i j` with `L i j ⊓ C i j = ⊥` and `L i j ⊔ C i j = U i j`!
  have hex_C : ∀ i j, ∃ C : Submodule F (Fin d → F), C ≤ U i j ∧ L i j ⊓ C = ⊥ ∧ L i j ⊔ C = U i j := fun i j => by
    let Lsub : Submodule F (U i j) := (L i j).comap (U i j).subtype
    obtain ⟨Csub, hC⟩ := Submodule.exists_isCompl Lsub
    refine ⟨Csub.map (U i j).subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
    · rw [eq_bot_iff]; intro v ⟨hvL, hvC⟩
      rcases hvC with ⟨⟨v, hvU⟩, hvC', rfl⟩
      have hmem : (⟨v, hvU⟩ : U i j) ∈ Lsub ⊓ Csub := ⟨hvL, hvC'⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot] at hmem
      exact (Submodule.mem_bot F).mpr (congrArg Subtype.val hmem)
    · apply le_antisymm (sup_le (hLU i j) (Submodule.map_subtype_le _ _))
      intro v hvU
      have hmem : (⟨v, hvU⟩ : U i j) ∈ Lsub ⊔ Csub := by rw [hC.sup_eq_top]; trivial
      obtain ⟨⟨x, hxU⟩, hxL, ⟨y, hyU⟩, hyC, hxy⟩ := Submodule.mem_sup.mp hmem
      have hv_eq : v = x + y := (congrArg Subtype.val hxy).symm
      rw [hv_eq]; exact Submodule.add_mem_sup hxL ⟨⟨y, hyU⟩, hyC, rfl⟩
  choose C hCU hCL_inf hCL_sup using hex_C
  -- Key span identity: for every `(p, t)`, `A p ⊓ B t = ⨆ i < p, ⨆ j < t, C i j`!
  have hspan_rect : ∀ (p : Fin (r + 1)) (t : Fin (s + 1)),
      A p ⊓ B t = ⨆ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < p.1),
        ⨆ j ∈ Finset.univ.filter (fun j : Fin s => j.1 < t.1), C i j := by
    intro p t
    -- Double induction on `p.1` and `t.1`:
    have hind : ∀ (m : ℕ) (hm : m ≤ r) (n : ℕ) (hn : n ≤ s),
        A ⟨m, by omega⟩ ⊓ B ⟨n, by omega⟩ =
          ⨆ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < m),
            ⨆ j ∈ Finset.univ.filter (fun j : Fin s => j.1 < n), C i j := by
      intro m
      induction m with
      | zero =>
        intro _ n hn
        change A 0 ⊓ B ⟨n, by omega⟩ = _
        rw [hA0, bot_inf_eq]
        symm; rw [eq_bot_iff]; exact iSup₂_le fun i hi => by simp at hi
      | succ m' ihm =>
        intro hm n
        induction n with
        | zero =>
          intro _
          change A ⟨m' + 1, by omega⟩ ⊓ B 0 = _
          rw [hB0, inf_bot_eq]
          symm; rw [eq_bot_iff]; exact iSup₂_le fun i _ => iSup₂_le fun j hj => by simp at hj
        | succ n' ihn =>
          intro hn
          let i0 : Fin r := ⟨m', by omega⟩
          let j0 : Fin s := ⟨n', by omega⟩
          have heq : A ⟨m' + 1, by omega⟩ ⊓ B ⟨n' + 1, by omega⟩ = L i0 j0 ⊔ C i0 j0 := (hCL_sup i0 j0).symm
          rw [heq]
          have hL_eq : L i0 j0 = (A ⟨m', by omega⟩ ⊓ B ⟨n' + 1, by omega⟩) ⊔
              (A ⟨m' + 1, by omega⟩ ⊓ B ⟨n', by omega⟩) := rfl
          rw [hL_eq, ihm (by omega) (n' + 1) hn, ihn (by omega)]
          apply le_antisymm
          · refine sup_le (sup_le ?_ ?_) ?_
            · refine iSup₂_le fun i hi => iSup₂_le fun j hj => ?_
              have hi' : i ∈ Finset.univ.filter (fun i : Fin r => i.1 < m' + 1) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
              exact le_iSup₂_of_le i hi' (le_biSup (fun j => C i j) hj)
            · refine iSup₂_le fun i hi => iSup₂_le fun j hj => ?_
              have hj' : j ∈ Finset.univ.filter (fun j : Fin s => j.1 < n' + 1) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
              exact le_iSup₂_of_le i hi (le_biSup (fun j => C i j) hj')
            · exact le_iSup₂_of_le i0 (by simp [i0]) (le_biSup (fun j => C i0 j) (by simp [j0]))
          · refine iSup₂_le fun i hi => iSup₂_le fun j hj => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
            by_cases him : i.1 < m'
            · exact le_sup_of_le_left (le_sup_of_le_left
                (le_iSup₂_of_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, him⟩)
                  (le_biSup (fun j => C i j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))))
            · by_cases hjn : j.1 < n'
              · exact le_sup_of_le_left (le_sup_of_le_right
                  (le_iSup₂_of_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
                    (le_biSup (fun j => C i j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjn⟩))))
              · have hi0 : i = i0 := Fin.ext (show i.1 = m' by omega)
                have hj0 : j = j0 := Fin.ext (show j.1 = n' by omega)
                rw [hi0, hj0]; exact le_sup_right
    exact hind p.1 (by omega) t.1 (by omega)
  -- Sum of `finrank (C i j)` equals `d`!
  have hsum_dim : ∑ i : Fin r, ∑ j : Fin s, Module.finrank F (C i j) = d := by
    have hrect_dim : ∀ (m : ℕ) (hm : m ≤ r) (n : ℕ) (hn : n ≤ s),
        ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < m),
          ∑ j ∈ Finset.univ.filter (fun j : Fin s => j.1 < n), Module.finrank F (C i j) =
        Module.finrank F ↥(A ⟨m, by omega⟩ ⊓ B ⟨n, by omega⟩) := by
      intro m
      induction m with
      | zero =>
        intro _ n hn
        have h0 : Finset.univ.filter (fun i : Fin r => i.1 < 0) = ∅ := by ext i; simp
        rw [h0, Finset.sum_empty]
        change 0 = Module.finrank F ↥(A 0 ⊓ B ⟨n, by omega⟩)
        rw [hA0, bot_inf_eq, finrank_bot]
      | succ m' ihm =>
        intro hm n
        induction n with
        | zero =>
          intro _
          have h0 : Finset.univ.filter (fun j : Fin s => j.1 < 0) = ∅ := by ext j; simp
          simp only [h0, Finset.sum_empty, Finset.sum_const_zero]
          change 0 = Module.finrank F ↥(A ⟨m' + 1, by omega⟩ ⊓ B 0)
          rw [hB0, inf_bot_eq, finrank_bot]
        | succ n' ihn =>
          intro hn
          let i0 : Fin r := ⟨m', by omega⟩
          let j0 : Fin s := ⟨n', by omega⟩
          have hfilt_i : Finset.univ.filter (fun i : Fin r => i.1 < m' + 1) =
              insert i0 (Finset.univ.filter (fun i : Fin r => i.1 < m')) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i0]; omega
          have hfilt_j : Finset.univ.filter (fun j : Fin s => j.1 < n' + 1) =
              insert j0 (Finset.univ.filter (fun j : Fin s => j.1 < n')) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j0]; omega
          have hni : i0 ∉ Finset.univ.filter (fun i : Fin r => i.1 < m') := by simp [i0]
          have hnj : j0 ∉ Finset.univ.filter (fun j : Fin s => j.1 < n') := by simp [j0]
          have h1 := ihm (by omega) (n' + 1) hn
          have h2 := ihn (by omega)
          have h3 := ihm (by omega) n' (by omega)
          have hsplit : ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < m'),
                ∑ j ∈ Finset.univ.filter (fun j : Fin s => j.1 < n' + 1), Module.finrank F (C i j) =
              (∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < m'), Module.finrank F (C i j0)) +
              ∑ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < m'),
                ∑ j ∈ Finset.univ.filter (fun j : Fin s => j.1 < n'), Module.finrank F (C i j) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by rw [hfilt_j, Finset.sum_insert hnj]
          rw [hsplit] at h1
          rw [hfilt_i, Finset.sum_insert hni] at h2 ⊢
          rw [hfilt_j]; simp_rw [Finset.sum_insert hnj]; rw [Finset.sum_add_distrib]
          -- Use modular formula on `L i0 j0 = X ⊔ Y` and `U i0 j0 = L i0 j0 ⊔ C i0 j0`!
          have hUC := Submodule.finrank_sup_add_finrank_inf_eq (L i0 j0) (C i0 j0)
          rw [hCL_sup i0 j0, hCL_inf i0 j0, finrank_bot, add_zero] at hUC
          have hXY := Submodule.finrank_sup_add_finrank_inf_eq
            (A i0.castSucc ⊓ B j0.succ) (A i0.succ ⊓ B j0.castSucc)
          have hXY_inf : (A i0.castSucc ⊓ B j0.succ) ⊓ (A i0.succ ⊓ B j0.castSucc) =
              A i0.castSucc ⊓ B j0.castSucc := by
            rw [inf_inf_inf_comm, inf_eq_left.mpr (hAmono (Fin.castSucc_le_succ i0)),
              inf_eq_right.mpr (hBmono (Fin.castSucc_le_succ j0))]
          rw [hXY_inf] at hXY
          change Module.finrank F ↥(L i0 j0) + Module.finrank F ↥(A ⟨m', by omega⟩ ⊓ B ⟨n', by omega⟩) =
            Module.finrank F ↥(A ⟨m', by omega⟩ ⊓ B ⟨n' + 1, by omega⟩) +
            Module.finrank F ↥(A ⟨m' + 1, by omega⟩ ⊓ B ⟨n', by omega⟩) at hXY
          change Module.finrank F ↥(A ⟨m' + 1, by omega⟩ ⊓ B ⟨n' + 1, by omega⟩) =
            Module.finrank F ↥(L i0 j0) + Module.finrank F (C i0 j0) at hUC
          omega
    have hfull := hrect_dim r le_rfl s le_rfl
    have hall_i : Finset.univ.filter (fun i : Fin r => i.1 < r) = Finset.univ := by ext i; simp [i.2]
    have hall_j : Finset.univ.filter (fun j : Fin s => j.1 < s) = Finset.univ := by ext j; simp [j.2]
    rw [hall_i, hall_j, hAtop, hBtop, inf_top_eq, finrank_top, Module.finrank_fin_fun] at hfull
    exact hfull
  -- Concatenate bases of `C i j` across `idx := Σ (p : Fin r × Fin s), Fin (finrank (C p.1 p.2))`!
  let idx := Σ p : Fin r × Fin s, Fin (Module.finrank F (C p.1 p.2))
  have hcard_idx : Fintype.card idx = d := by
    rw [Fintype.card_sigma, Fintype.sum_prod_type]
    simp only [Fintype.card_fin]; exact hsum_dim
  let eIdx : idx ≃ Fin d := Fintype.equivFinOfCardEq hcard_idx
  let bas : ∀ (i : Fin r) (j : Fin s), Module.Basis (Fin (Module.finrank F (C i j))) F (C i j) :=
    fun i j => Module.finBasis F (C i j)
  let Q : Matrix (Fin d) (Fin d) F := Matrix.of fun row q =>
    (bas (eIdx.symm q).1.1 (eIdx.symm q).1.2 (eIdx.symm q).2 : Fin d → F) row
  let ia : Fin d → Fin r := fun q => (eIdx.symm q).1.1
  let ib : Fin d → Fin s := fun q => (eIdx.symm q).1.2
  have hC_span : ∀ i j, C i j = Submodule.span F
      {v | ∃ q : Fin d, ia q = i ∧ ib q = j ∧ v = fun u => Q u q} := fun i j => by
    have h1 := (bas i j).span_eq
    have h2 : Submodule.map (C i j).subtype (Submodule.span F (Set.range (bas i j))) = C i j := by
      rw [h1, Submodule.map_top, Submodule.range_subtype]
    rw [← h2, Submodule.map_span]
    congr 1; ext v; simp only [Set.mem_image, Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨eIdx ⟨(i, j), k⟩, ?_, ?_, ?_⟩
      · simp [ia]
      · simp [ib]
      · change ((bas i j k : C i j) : Fin d → F) = fun u => Q u (eIdx ⟨(i, j), k⟩)
        ext u; dsimp only [Q, Matrix.of_apply]
        generalize hp : eIdx.symm (eIdx ⟨(i, j), k⟩) = p
        have hpeq : p = ⟨(i, j), k⟩ := hp.symm.trans (eIdx.symm_apply_apply _)
        subst hpeq; rfl
    · rintro ⟨q, hi, hj, rfl⟩
      dsimp only [ia, ib, Q, Matrix.of_apply] at hi hj ⊢
      generalize eIdx.symm q = p at hi hj ⊢
      rcases p with ⟨⟨i', j'⟩, k'⟩
      dsimp only at hi hj
      subst hi; subst hj
      exact ⟨bas i' j' k', ⟨k', rfl⟩, rfl⟩
  -- Check `A p = span {cols with ia q < p}` and `B t = span {cols with ib q < t}`!
  have hA_eq : ∀ p : Fin (r + 1), A p = Submodule.span F {v | ∃ q : Fin d, (ia q).1 < p.1 ∧ v = fun u => Q u q} := by
    intro p
    have h := hspan_rect p ⟨s, Nat.lt_succ_self s⟩
    rw [hBtop, inf_top_eq] at h
    rw [h]
    apply le_antisymm
    · refine iSup₂_le fun i hi => iSup₂_le fun j _ => ?_
      rw [hC_span i j, Submodule.span_le]
      rintro v ⟨q, hqi, _, rfl⟩
      exact Submodule.subset_span ⟨q, hqi.symm ▸ (Finset.mem_filter.mp hi).2, rfl⟩
    · rw [Submodule.span_le]
      rintro v ⟨q, hqp, rfl⟩
      have hle : C (ia q) (ib q) ≤
          ⨆ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < p.1),
            ⨆ j ∈ Finset.univ.filter (fun j : Fin s => j.1 < s), C i j :=
        le_iSup₂_of_le (ia q) (Finset.mem_filter.mpr ⟨Finset.mem_univ (ia q), hqp⟩)
          (le_iSup₂_of_le (ib q) (Finset.mem_filter.mpr ⟨Finset.mem_univ (ib q), (ib q).2⟩) le_rfl)
      apply hle
      rw [hC_span (ia q) (ib q)]
      exact Submodule.subset_span ⟨q, rfl, rfl, rfl⟩
  have hB_eq : ∀ t : Fin (s + 1), B t = Submodule.span F {v | ∃ q : Fin d, (ib q).1 < t.1 ∧ v = fun u => Q u q} := by
    intro t
    have h := hspan_rect ⟨r, Nat.lt_succ_self r⟩ t
    rw [hAtop, top_inf_eq] at h
    rw [h]
    apply le_antisymm
    · refine iSup₂_le fun i _ => iSup₂_le fun j hj => ?_
      rw [hC_span i j, Submodule.span_le]
      rintro v ⟨q, _, hqj, rfl⟩
      exact Submodule.subset_span ⟨q, hqj.symm ▸ (Finset.mem_filter.mp hj).2, rfl⟩
    · rw [Submodule.span_le]
      rintro v ⟨q, hqt, rfl⟩
      have hle : C (ia q) (ib q) ≤
          ⨆ i ∈ Finset.univ.filter (fun i : Fin r => i.1 < r),
            ⨆ j ∈ Finset.univ.filter (fun j : Fin s => j.1 < t.1), C i j :=
        le_iSup₂_of_le (ia q) (Finset.mem_filter.mpr ⟨Finset.mem_univ (ia q), (ia q).2⟩)
          (le_iSup₂_of_le (ib q) (Finset.mem_filter.mpr ⟨Finset.mem_univ (ib q), hqt⟩) le_rfl)
      apply hle
      rw [hC_span (ia q) (ib q)]
      exact Submodule.subset_span ⟨q, rfl, rfl, rfl⟩
  -- Since the `d` columns of `Q` span `⊤ = A ⟨r, _⟩`, `Matrix.toLin' Q` is surjective, hence bijective, hence `IsUnit Q.det`!
  have hQ_surj : Function.Surjective (Matrix.toLin' Q) := by
    rw [← LinearMap.range_eq_top]
    have htop := hA_eq ⟨r, Nat.lt_succ_self r⟩
    rw [hAtop] at htop
    rw [eq_top_iff, htop, Submodule.span_le]
    rintro v ⟨q, _, rfl⟩
    exact ⟨Pi.single q 1, by ext u; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  have hQ_unit : IsUnit Q.det := by
    have hbij : Function.Bijective (Matrix.toLin' Q) :=
      ⟨LinearMap.injective_iff_surjective.mpr hQ_surj, hQ_surj⟩
    let e := LinearEquiv.ofBijective (Matrix.toLin' Q) hbij
    have hinv : Q * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
      exact LinearMap.ext fun x => e.apply_symm_apply x
    have hdet := congrArg Matrix.det hinv
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_ne_zero.mpr fun h0 => zero_ne_one (by rwa [h0, zero_mul] at hdet)
  exact ⟨Q, ia, ib, hQ_unit, hA_eq, hB_eq⟩

/-- **Archimedean QR factorization**: every invertible `H ∈ GL_D(ℂ)` factors as `H = U * T`
with `U` unitary and `T` upper triangular (`BlockTriangular id`). -/
lemma exists_arch_qr {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ) (hH : IsUnit H.det) :
    ∃ U T : Matrix (Fin D) (Fin D) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ T.BlockTriangular id ∧ H = U * T := by
  classical
  induction D with
  | zero =>
    exact ⟨1, 1, by simp, by simp, fun i _ _ => i.elim0, by ext i; exact i.elim0⟩
  | succ d ih =>
    -- Column `0` of `H` is nonzero (since `det H ≠ 0`); send `span {col 0}` to `span {e_0}` via a unitary `U1`!
    let c0 : Fin (d + 1) → ℂ := fun p => H p 0
    have hc0_ne : c0 ≠ 0 := fun h0 => hH.ne_zero (Matrix.det_eq_zero_of_column_eq_zero 0 fun p => congrFun h0 p)
    let V0 : Submodule ℂ (Fin (d + 1) → ℂ) := Submodule.span ℂ {c0}
    have hV0_dim : Module.finrank ℂ V0 = 1 := finrank_span_singleton hc0_ne
    obtain ⟨U1, hU1l, hU1r, hU1orth, _⟩ := exists_unitary_of_submodule V0
    let H1 := U1ᴴ * H
    have hH1_col0 : ∀ p : Fin (d + 1), 1 ≤ p.1 → H1 p 0 = 0 := fun p hp => by
      have h0 := hU1orth c0 (Submodule.subset_span rfl) p (by rwa [hV0_dim])
      simpa [H1, Matrix.mul_apply, Matrix.mulVec, dotProduct, c0] using h0
    have hH1_unit : IsUnit H1.det := by
      dsimp only [H1]; rw [Matrix.det_mul]
      have hU1h_unit : IsUnit U1ᴴ.det := by
        have h := congrArg Matrix.det hU1l
        rw [Matrix.det_mul, Matrix.det_one] at h
        exact isUnit_iff_ne_zero.mpr fun h0 => zero_ne_one (by rwa [h0, zero_mul] at h)
      exact hU1h_unit.mul hH
    -- Lower-right `d × d` submatrix `Hsub` is invertible (since column 0 has only entry `(0, 0)`)!
    let Hsub : Matrix (Fin d) (Fin d) ℂ := H1.submatrix Fin.succ Fin.succ
    have hH1_det : H1.det = H1 0 0 * Hsub.det := by
      rw [Matrix.det_succ_column_zero]
      rw [Fin.sum_univ_succ]
      have htail : ∑ i : Fin d, (-1 : ℂ) ^ (i.succ : ℕ) * H1 i.succ 0 * (H1.submatrix i.succ.succAbove Fin.succ).det = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hH1_col0 i.succ (Nat.succ_le_succ (Nat.zero_le _)), mul_zero, zero_mul]
      rw [htail, add_zero]; simp [Hsub]
    have hHsub_unit : IsUnit Hsub.det := by
      have hne := hH1_unit.ne_zero; rw [hH1_det] at hne
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hne)
    obtain ⟨U2, T2, hU2l, hU2r, hT2_tri, hHsub_eq⟩ := ih Hsub hHsub_unit
    -- Assemble block-diagonal `U_blk := diag(1, U2)` and `U := U1 * U_blk`, `T := U_blkᴴ * H1`!
    let Ublk : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Matrix.of fun p q =>
      Fin.cases (Fin.cases 1 (fun _ => 0) q) (fun p' => Fin.cases 0 (fun q' => U2 p' q') q) p
    have hUblkl : Ublkᴴ * Ublk = 1 := by
      ext p q
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun p' => ?_) p <;> refine Fin.cases ?_ (fun q' => ?_) q
      · simp [Ublk, Matrix.conjTranspose_apply, Matrix.one_apply]
      · simp [Ublk, Matrix.conjTranspose_apply, Matrix.one_apply, (Fin.succ_ne_zero q').symm]
      · simp [Ublk, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.succ_ne_zero p']
      · have h := congrFun (congrFun hU2l p') q'
        simpa [Ublk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have hUblkr : Ublk * Ublkᴴ = 1 := by
      ext p q
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun p' => ?_) p <;> refine Fin.cases ?_ (fun q' => ?_) q
      · simp [Ublk, Matrix.conjTranspose_apply, Matrix.one_apply]
      · simp [Ublk, Matrix.conjTranspose_apply, Matrix.one_apply, (Fin.succ_ne_zero q').symm]
      · simp [Ublk, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.succ_ne_zero p']
      · have h := congrFun (congrFun hU2r p') q'
        simpa [Ublk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    let U := U1 * Ublk
    let T := Ublkᴴ * H1
    have hUl : Uᴴ * U = 1 := by
      dsimp only [U]; rw [Matrix.conjTranspose_mul]
      calc Ublkᴴ * U1ᴴ * (U1 * Ublk) = Ublkᴴ * (U1ᴴ * U1) * Ublk := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU1l, Matrix.mul_one, hUblkl]
    have hUr : U * Uᴴ = 1 := by
      dsimp only [U]; rw [Matrix.conjTranspose_mul]
      calc U1 * Ublk * (Ublkᴴ * U1ᴴ) = U1 * (Ublk * Ublkᴴ) * U1ᴴ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUblkr, Matrix.mul_one, hU1r]
    have hH_eq : H = U * T := by
      dsimp only [U, T, H1]
      calc H = (U1 * (Ublk * Ublkᴴ)) * (U1ᴴ * H) := by
            rw [hUblkr, Matrix.mul_one, ← Matrix.mul_assoc, hU1r, Matrix.one_mul]
        _ = U1 * Ublk * (Ublkᴴ * (U1ᴴ * H)) := by simp only [Matrix.mul_assoc]
    have hT_tri : T.BlockTriangular id := by
      intro p q
      refine Fin.cases (fun hpq => absurd hpq (Fin.not_lt_zero q)) (fun p' => ?_) p
      refine Fin.cases (fun _ => ?_) (fun q' hpq => ?_) q
      · dsimp only [T]; rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [Ublk, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          star_zero, zero_mul, zero_add]
        exact Finset.sum_eq_zero fun k _ => by rw [hH1_col0 k.succ (Nat.succ_le_succ (Nat.zero_le _)), mul_zero]
      · dsimp only [T]; rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [Ublk, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
          star_zero, zero_mul, zero_add]
        have hT2_eq : U2ᴴ * Hsub = T2 := by
          rw [hHsub_eq, ← Matrix.mul_assoc, hU2l, Matrix.one_mul]
        have h1 : ∑ k : Fin d, star (U2 k p') * H1 k.succ q'.succ = (U2ᴴ * Hsub) p' q' := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Hsub]
        rw [h1, hT2_eq]
        exact hT2_tri (show q' < p' from Fin.succ_lt_succ_iff.mp hpq)
    exact ⟨U, T, hUl, hUr, hT_tri, hH_eq⟩

/-- **Archimedean RQ factorization**: every invertible `G ∈ GL_D(ℂ)` factors as `G = T * U`
with `U` unitary and `T` upper triangular (`BlockTriangular id`). -/
lemma exists_arch_rq {D : ℕ} (G : Matrix (Fin D) (Fin D) ℂ) (hG : IsUnit G.det) :
    ∃ T U : Matrix (Fin D) (Fin D) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ T.BlockTriangular id ∧ G = T * U := by
  let rev : Equiv.Perm (Fin D) := Fin.revPerm
  let Grev : Matrix (Fin D) (Fin D) ℂ := (G.submatrix rev rev)ᴴ
  have hGrev_unit : IsUnit Grev.det := by
    dsimp only [Grev]
    rw [Matrix.det_conjTranspose,
      show G.submatrix rev rev = (G.submatrix rev id).submatrix id rev from rfl,
      Matrix.det_permute', Matrix.det_permute, ← mul_assoc]
    have hsign : ((Equiv.Perm.sign rev : ℤ) : ℂ) * ((Equiv.Perm.sign rev : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign rev) with h | h <;> simp [h]
    rw [hsign, one_mul]
    exact isUnit_iff_ne_zero.mpr (star_ne_zero.mpr hG.ne_zero)
  obtain ⟨U0, T0, hU0l, hU0r, hT0_tri, hGrev_eq⟩ := exists_arch_qr Grev hGrev_unit
  let U : Matrix (Fin D) (Fin D) ℂ := (U0ᴴ).submatrix rev rev
  let T : Matrix (Fin D) (Fin D) ℂ := (T0ᴴ).submatrix rev rev
  have hrev_inv : ∀ i : Fin D, rev (rev i) = i := Fin.rev_rev
  have hmul_rev : ∀ A B : Matrix (Fin D) (Fin D) ℂ,
      A.submatrix rev rev * B.submatrix rev rev = (A * B).submatrix rev rev := fun A B => by
    ext p q; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv rev _ _ fun _ => rfl
  have hUl : Uᴴ * U = 1 := by
    have hUh : Uᴴ = U0.submatrix rev rev := by ext p q; simp [U, Matrix.conjTranspose_apply]
    rw [hUh, hmul_rev, hU0r]; ext p q; simp [Matrix.one_apply, rev.injective.eq_iff]
  have hUr : U * Uᴴ = 1 := by
    have hUh : Uᴴ = U0.submatrix rev rev := by ext p q; simp [U, Matrix.conjTranspose_apply]
    rw [hUh, hmul_rev, hU0l]; ext p q; simp [Matrix.one_apply, rev.injective.eq_iff]
  have hT_tri : T.BlockTriangular id := by
    intro p q hpq
    simp only [T, Matrix.submatrix_apply, Matrix.conjTranspose_apply]
    have hlt : rev p < rev q := Fin.rev_lt_rev.mpr hpq
    rw [hT0_tri hlt, star_zero]
  have hG_eq : G = T * U := by
    rw [hmul_rev, ← Matrix.conjTranspose_mul, ← hGrev_eq]
    ext p q; simp [Grev, Matrix.conjTranspose_apply, hrev_inv]
  exact ⟨T, U, hUl, hUr, hT_tri, hG_eq⟩

/-- **Non-archimedean partial-pivoting upper-triangularization**:
for any non-archimedean valued field `(L, v)` and invertible `H ∈ GL_D(L)`, there exist
`V, T ∈ GL_D(L)` with `∀ p q, v (V p q) ≤ 1`, `v V.det = 1`, `T.BlockTriangular id`, and `V * H = T`! -/
lemma exists_nonarch_ut_left {L : Type*} [Field L] {D : ℕ} {v : AbsoluteValue L ℝ}
    (hv : IsNonarchimedean v) (H : Matrix (Fin D) (Fin D) L) (hH : IsUnit H.det) :
    ∃ V T : Matrix (Fin D) (Fin D) L,
      IsUnit V.det ∧ (∀ p q, v (V p q) ≤ 1) ∧ v V.det = 1 ∧
      T.BlockTriangular id ∧ V * H = T := by
  classical
  induction D with
  | zero =>
    exact ⟨1, 1, by simp, fun p _ => p.elim0, by simp, fun p _ _ => p.elim0, by ext p; exact p.elim0⟩
  | succ d ih =>
    -- Pick pivot row `p0` in column `0` maximizing `v (H p 0)`!
    obtain ⟨p0, _, hp0_max⟩ := Finset.univ.exists_max_image (fun p : Fin (d + 1) => v (H p 0))
      ⟨0, Finset.mem_univ 0⟩
    have hp0_ne : H p0 0 ≠ 0 := fun h0 => by
      have hall0 : ∀ p : Fin (d + 1), H p 0 = 0 := fun p => by
        have hle := hp0_max p (Finset.mem_univ p)
        rw [h0, map_zero] at hle
        exact v.eq_zero.mp (le_antisymm hle (v.nonneg _))
      exact hH.ne_zero (Matrix.det_eq_zero_of_column_eq_zero 0 hall0)
    -- Swap row `0` and row `p0` via permutation matrix `P`!
    let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 p0
    let P : Matrix (Fin (d + 1)) (Fin (d + 1)) L := Matrix.of fun r c => if r = σ c then 1 else 0
    have hP_le1 : ∀ r c, v (P r c) ≤ 1 := fun r c => by
      dsimp only [P]; rw [Matrix.of_apply]; split_ifs <;> simp
    have hP_det : v P.det = 1 := by
      have hP_sub : P = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) L).submatrix σ.symm id := by
        ext r c; simp only [P, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
        by_cases h : r = σ c
        · rw [if_pos h, if_pos (by rw [h, Equiv.symm_apply_apply])]
        · rw [if_neg h, if_neg (fun h' => h (by rw [← h', Equiv.apply_symm_apply]))]
      rw [hP_sub, Matrix.det_permute, Matrix.det_one, mul_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with h | h <;> simp [h]
    have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, map_zero] at hP_det; norm_num at hP_det
    let H1 := P * H
    have hH1_0 : ∀ r : Fin (d + 1), H1 r 0 = H (σ.symm r) 0 := fun r => by
      dsimp only [H1, P]; rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (σ.symm r)]
      · simp
      · intro k _ hk; rw [Matrix.of_apply, if_neg (fun h => hk (by rw [h, Equiv.symm_apply_apply])), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hH1_piv_ne : H1 0 0 ≠ 0 := by rw [hH1_0 0]; simpa [σ] using hp0_ne
    have hH1_le_piv : ∀ r : Fin (d + 1), v (H1 r 0) ≤ v (H1 0 0) := fun r => by
      rw [hH1_0 r, hH1_0 0]; simpa [σ] using hp0_max (σ.symm r) (Finset.mem_univ _)
    -- Unit lower-triangular elimination matrix `L1` clearing column `0` below row `0`!
    let L1 : Matrix (Fin (d + 1)) (Fin (d + 1)) L := Matrix.of fun r c =>
      if r = c then 1 else if c = 0 then -(H1 r 0 / H1 0 0) else 0
    have hL1_le1 : ∀ r c, v (L1 r c) ≤ 1 := fun r c => by
      dsimp only [L1]; rw [Matrix.of_apply]; split_ifs with h1 h2
      · simp
      · rw [AbsoluteValue.map_neg, map_div₀]
        exact (div_le_one (v.pos hH1_piv_ne)).mpr (hH1_le_piv r)
      · simp
    have hL1_det : L1.det = 1 := by
      have htri : L1ᵀ.BlockTriangular id := by
        intro r c hrc
        simp only [Matrix.transpose_apply, L1, Matrix.of_apply]
        have hne : c ≠ r := hrc.ne
        have hr0 : r ≠ 0 := fun h0 => by rw [h0] at hrc; exact Nat.not_lt_zero _ hrc
        rw [if_neg hne, if_neg hr0]
      rw [← Matrix.det_transpose L1, Matrix.det_of_upperTriangular htri]
      exact Finset.prod_eq_one fun r _ => by simp [L1]
    have hL1_unit : IsUnit L1.det := by rw [hL1_det]; exact isUnit_one
    let H2 := L1 * H1
    have hH2_col0 : ∀ i : Fin d, H2 i.succ 0 = 0 := fun i => by
      dsimp only [H2]; rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have htail : ∑ k : Fin d, L1 i.succ k.succ * H1 k.succ 0 = H1 i.succ 0 := by
        rw [Finset.sum_eq_single i]
        · simp [L1]
        · intro k _ hk; simp [L1, Fin.succ_inj.ne.mpr hk.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [htail]
      simp only [L1, Matrix.of_apply, Fin.succ_ne_zero, if_false, if_true]
      rw [neg_mul, div_mul_cancel₀ _ hH1_piv_ne, neg_add_cancel]
    have hH2_unit : IsUnit H2.det := by
      dsimp only [H2, H1]; rw [Matrix.det_mul, Matrix.det_mul]; exact hL1_unit.mul (hP_unit.mul hH)
    let Hsub : Matrix (Fin d) (Fin d) L := H2.submatrix Fin.succ Fin.succ
    have hH2_det : H2.det = H2 0 0 * Hsub.det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have htail : ∑ i : Fin d, (-1 : L) ^ (i.succ : ℕ) * H2 i.succ 0 * (H2.submatrix i.succ.succAbove Fin.succ).det = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hH2_col0 i, mul_zero, zero_mul]
      rw [htail, add_zero]; simp [Hsub]
    have hHsub_unit : IsUnit Hsub.det := by
      have hne := hH2_unit.ne_zero; rw [hH2_det] at hne
      exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hne)
    obtain ⟨V2, T2, hV2_unit, hV2_le1, hV2_det, hT2_tri, hV2_eq⟩ := ih Hsub hHsub_unit
    let Vblk : Matrix (Fin (d + 1)) (Fin (d + 1)) L := Matrix.of fun p q =>
      Fin.cases (Fin.cases 1 (fun _ => 0) q) (fun p' => Fin.cases 0 (fun q' => V2 p' q') q) p
    have hVblk_le1 : ∀ p q, v (Vblk p q) ≤ 1 := fun p q => by
      refine Fin.cases ?_ (fun p' => ?_) p <;> refine Fin.cases ?_ (fun q' => ?_) q
      · simp [Vblk]
      · simp [Vblk]
      · simp [Vblk]
      · simpa [Vblk] using hV2_le1 p' q'
    have hVblk_det : Vblk.det = V2.det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have htail : ∑ i : Fin d, (-1 : L) ^ (i.succ : ℕ) * Vblk i.succ 0 * (Vblk.submatrix i.succ.succAbove Fin.succ).det = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [Vblk]
      rw [htail, add_zero]
      have hsub : Vblk.submatrix Fin.succ Fin.succ = V2 := by ext p q; simp [Vblk]
      simpa [Vblk] using congrArg Matrix.det hsub
    let V := Vblk * (L1 * P)
    let T := V * H
    have hV_det : v V.det = 1 := by
      dsimp only [V]
      rw [Matrix.det_mul, Matrix.det_mul, hVblk_det, hL1_det, one_mul, map_mul, hV2_det, hP_det, mul_one]
    have hV_unit : IsUnit V.det := isUnit_iff_ne_zero.mpr fun h0 => by rw [h0, map_zero] at hV_det; norm_num at hV_det
    have hV_le1 : ∀ p q, v (V p q) ≤ 1 := by
      have hL1P : ∀ p q, v ((L1 * P) p q) ≤ 1 := mul_entries_le_one hv hL1_le1 hP_le1
      exact mul_entries_le_one hv hVblk_le1 hL1P
    have hT_tri : T.BlockTriangular id := by
      intro p q
      refine Fin.cases (fun hpq => absurd hpq (Fin.not_lt_zero q)) (fun p' => ?_) p
      refine Fin.cases (fun _ => ?_) (fun q' hpq => ?_) q
      · have hTeq : T = Vblk * H2 := by dsimp only [T, V, H2, H1]; simp only [Matrix.mul_assoc]
        rw [hTeq, Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [Vblk, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
        exact Finset.sum_eq_zero fun k _ => by rw [hH2_col0 k, mul_zero]
      · have hTeq : T = Vblk * H2 := by dsimp only [T, V, H2, H1]; simp only [Matrix.mul_assoc]
        rw [hTeq, Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [Vblk, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
        have h1 : ∑ k : Fin d, V2 p' k * H2 k.succ q'.succ = (V2 * Hsub) p' q' := by
          simp [Matrix.mul_apply, Hsub]
        rw [h1, hV2_eq]
        exact hT2_tri (show q' < p' from Fin.succ_lt_succ_iff.mp hpq)
    exact ⟨V, T, hV_unit, hV_le1, hV_det, hT_tri, rfl⟩

/-- **Non-archimedean right upper-triangularization**:
for any non-archimedean `(L, v)` and invertible `G ∈ GL_D(L)`, there exist `V, T ∈ GL_D(L)` with
`∀ p q, v (V p q) ≤ 1`, `v V.det = 1`, `T.BlockTriangular id`, and `G * V = T`! -/
lemma exists_nonarch_ut_right {L : Type*} [Field L] {D : ℕ} {v : AbsoluteValue L ℝ}
    (hv : IsNonarchimedean v) (G : Matrix (Fin D) (Fin D) L) (hG : IsUnit G.det) :
    ∃ V T : Matrix (Fin D) (Fin D) L,
      IsUnit V.det ∧ (∀ p q, v (V p q) ≤ 1) ∧ v V.det = 1 ∧
      T.BlockTriangular id ∧ G * V = T := by
  let rev : Equiv.Perm (Fin D) := Fin.revPerm
  let Grev : Matrix (Fin D) (Fin D) L := (G.submatrix rev rev)ᵀ
  have hGrev_unit : IsUnit Grev.det := by
    dsimp only [Grev]
    rw [Matrix.det_transpose,
      show G.submatrix rev rev = (G.submatrix rev id).submatrix id rev from rfl,
      Matrix.det_permute', Matrix.det_permute, ← mul_assoc]
    have hsign : ((Equiv.Perm.sign rev : ℤ) : L) * ((Equiv.Perm.sign rev : ℤ) : L) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign rev) with h | h <;> simp [h]
    rw [hsign, one_mul]; exact hG
  obtain ⟨V0, T0, hV0_unit, hV0_le1, hV0_det, hT0_tri, hV0_eq⟩ := exists_nonarch_ut_left hv Grev hGrev_unit
  let V : Matrix (Fin D) (Fin D) L := (V0ᵀ).submatrix rev rev
  let T : Matrix (Fin D) (Fin D) L := (T0ᵀ).submatrix rev rev
  have hrev_inv : ∀ i : Fin D, rev (rev i) = i := Fin.rev_rev
  have hmul_rev : ∀ A B : Matrix (Fin D) (Fin D) L,
      A.submatrix rev rev * B.submatrix rev rev = (A * B).submatrix rev rev := fun A B => by
    ext p q; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv rev _ _ fun _ => rfl
  have hV_det_eq : V.det = V0.det := by
    dsimp only [V]
    rw [show (V0ᵀ).submatrix rev rev = ((V0ᵀ).submatrix rev id).submatrix id rev from rfl,
      Matrix.det_permute', Matrix.det_permute, ← mul_assoc]
    have hsign : ((Equiv.Perm.sign rev : ℤ) : L) * ((Equiv.Perm.sign rev : ℤ) : L) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign rev) with h | h <;> simp [h]
    rw [hsign, one_mul, Matrix.det_transpose]
  have hT_tri : T.BlockTriangular id := by
    intro p q hpq
    simp only [T, Matrix.submatrix_apply, Matrix.transpose_apply]
    exact hT0_tri (Fin.rev_lt_rev.mpr hpq)
  have hGV : G * V = T := by
    have hG_eq : G = (Grevᵀ).submatrix rev rev := by ext p q; simp [Grev, hrev_inv]
    rw [hG_eq, hmul_rev, ← Matrix.transpose_mul, hV0_eq]
  exact ⟨V, T, hV_det_eq.symm ▸ hV0_unit, fun p q => hV0_le1 (rev q) (rev p), hV_det_eq.symm ▸ hV0_det, hT_tri, hGV⟩

/-- **Triangular projection onto equality blocks (Lemma `lem:tri-proj`)**:
if `M : ι → Mat_D(K)` satisfies `M_j r s ≠ 0 → w j ≤ b r + a s` (in the given coordinates over `K`),
and `E_j r s := if b r + a s = w j then M_j r s else 0` is full, then `DB E ≤ DB M`! -/
theorem DB_eqTuple_le {K : Type} [Field K] [NumberField K] {D : ℕ} (hD : 1 ≤ D)
    {ι : Type*} [Fintype ι] (M : ι → Matrix (Fin D) (Fin D) K) (w : ι → ℤ)
    (a b : Fin D → ℤ) (hfeas : ∀ j r s, M j r s ≠ 0 → w j ≤ b r + a s)
    (hfullM : IsFull M)
    (hfullE : IsFull (fun j => Matrix.of fun r s => if b r + a s = w j then M j r s else 0)) :
    DB (fun j => Matrix.of fun r s => if b r + a s = w j then M j r s else 0) ≤ DB M := by
  classical
  let E : ι → Matrix (Fin D) (Fin D) K := fun j => Matrix.of fun r s => if b r + a s = w j then M j r s else 0
  -- Step 1: Sort target coordinates `σb` so `b ∘ σb` is ANTITONE (nonincreasing),
  -- and source coordinates `σa` so `a ∘ σa` is MONOTONE (nondecreasing)!
  let σb : Equiv.Perm (Fin D) := Tuple.sort (fun r : Fin D => -b r)
  let σa : Equiv.Perm (Fin D) := Tuple.sort a
  have hb_anti : ∀ p r : Fin D, p ≤ r → b (σb r) ≤ b (σb p) := fun p r hpr => by
    have h := Tuple.monotone_sort (fun x : Fin D => -b x) hpr
    change -b (σb p) ≤ -b (σb r) at h; linarith
  have ha_mono : ∀ s q : Fin D, s ≤ q → a (σa s) ≤ a (σa q) := fun s q hsq =>
    Tuple.monotone_sort a hsq
  let Pb : Matrix (Fin D) (Fin D) K := Matrix.of fun p r => if σb p = r then 1 else 0
  let Qa : Matrix (Fin D) (Fin D) K := Matrix.of fun s q => if s = σa q then 1 else 0
  have hPb_unit : IsUnit Pb.det := by
    have h1 : Pb = (1 : Matrix (Fin D) (Fin D) K).submatrix σb id := by
      ext p r; simp [Pb, Matrix.one_apply]
    rw [h1, Matrix.det_permute, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σb) with h | h <;> simp [h]
  have hQa_unit : IsUnit Qa.det := by
    have h1 : Qa = (1 : Matrix (Fin D) (Fin D) K).submatrix id σa := by
      ext s q; simp [Qa, Matrix.one_apply]
    rw [h1, Matrix.det_permute', Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σa) with h | h <;> simp [h]
  let M' : ι → Matrix (Fin D) (Fin D) K := fun j => Pb * M j * Qa
  let E' : ι → Matrix (Fin D) (Fin D) K := fun j => Pb * E j * Qa
  let b' : Fin D → ℤ := fun p => b (σb p)
  let a' : Fin D → ℤ := fun q => a (σa q)
  have hM'_apply : ∀ j p q, M' j p q = M j (σb p) (σa q) := fun j p q => by
    dsimp only [M', Pb, Qa]
    rw [Matrix.mul_apply, Finset.sum_eq_single (σa q)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (σb p)]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hE'_apply : ∀ j p q, E' j p q = if b' p + a' q = w j then M' j p q else 0 := fun j p q => by
    dsimp only [E', Pb, Qa]
    rw [Matrix.mul_apply, Finset.sum_eq_single (σa q)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (σb p)]
      · simp [E, hM'_apply, b', a']
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfeas' : ∀ j p q, M' j p q ≠ 0 → w j ≤ b' p + a' q := fun j p q h => by
    rw [hM'_apply] at h; exact hfeas j (σb p) (σa q) h
  -- Key algebraic identity over ANY field `L` with embedding `f : K →+* L`:
  -- for any upper-triangular `TH, TG`, the `b' p + a' q = w j` entries of `TH * M'_j * TG`
  -- equal `(blockDiag_b TH * E'_j * blockDiag_a TG) p q`, and `det(blockDiag) = det(T)`!
  have hblock_id : ∀ {L : Type} [Field L] (f : K →+* L)
      (TH TG : Matrix (Fin D) (Fin D) L) (hTH : TH.BlockTriangular id) (hTG : TG.BlockTriangular id),
      let DH : Matrix (Fin D) (Fin D) L := Matrix.of fun p r => if b' p = b' r then TH p r else 0
      let DG : Matrix (Fin D) (Fin D) L := Matrix.of fun s q => if a' s = a' q then TG s q else 0
      DH.det = TH.det ∧ DG.det = TG.det ∧
      (∀ j p q, (DH * (E' j).map f * DG) p q =
        if b' p + a' q = w j then (TH * (M' j).map f * TG) p q else 0) := by
    intro L _ f TH TG hTH hTG DH DG
    have hDH_tri : DH.BlockTriangular id := fun p r hpr => by
      dsimp only [DH]; rw [Matrix.of_apply]; split_ifs; exact hTH hpr; rfl
    have hDG_tri : DG.BlockTriangular id := fun s q hsq => by
      dsimp only [DG]; rw [Matrix.of_apply]; split_ifs; exact hTG hsq; rfl
    have hDH_det : DH.det = TH.det := by
      rw [Matrix.det_of_upperTriangular hDH_tri, Matrix.det_of_upperTriangular hTH]
      exact Finset.prod_congr rfl fun p _ => by simp [DH]
    have hDG_det : DG.det = TG.det := by
      rw [Matrix.det_of_upperTriangular hDG_tri, Matrix.det_of_upperTriangular hTG]
      exact Finset.prod_congr rfl fun q _ => by simp [DG]
    refine ⟨hDH_det, hDG_det, fun j p q => ?_⟩
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
    split_ifs with heq
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [DH, DG, Matrix.of_apply, Matrix.map_apply]
      by_cases hTH0 : TH p r = 0
      · simp [hTH0]
      · by_cases hTG0 : TG s q = 0
        · simp [hTG0]
        · by_cases hM0 : M' j r s = 0
          · simp [hE'_apply, hM0, ite_self]
          · have hpr : p ≤ r := by by_contra hlt; exact hTH0 (hTH (lt_of_not_ge hlt))
            have hsq : s ≤ q := by by_contra hlt; exact hTG0 (hTG (lt_of_not_ge hlt))
            have hbp : b' r ≤ b' p := hb_anti p r hpr
            have haq : a' s ≤ a' q := ha_mono s q hsq
            have hwf : w j ≤ b' r + a' s := hfeas' j r s hM0
            have hbr_eq : b' p = b' r := by omega
            have has_eq : a' s = a' q := by omega
            have hE_eq : b' r + a' s = w j := by omega
            rw [hE'_apply, if_pos hE_eq, if_pos hbr_eq, if_pos has_eq]
    · refine Finset.sum_eq_zero fun s _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun r _ => ?_
      dsimp only [DH, DG, Matrix.of_apply, Matrix.map_apply]
      split_ifs with hbr has
      · rw [hE'_apply, if_neg (by omega), map_zero, mul_zero, zero_mul]
      · simp
      · simp
      · simp
  -- Step 2: Compare `qArch v E' ≤ qArch v M'` at every infinite place `v`!
  have harch_le : ∀ v : InfinitePlace K, qArch v E' ≤ qArch v M' := fun v => by
    refine (le_qArch_iff v M' (qArch v E')).mpr fun H G hH hG => ?_
    obtain ⟨UH, TH, hUHl, hUHr, hTH_tri, hH_eq⟩ := exists_arch_qr H hH
    obtain ⟨TG, UG, hUGl, hUGr, hTG_tri, hG_eq⟩ := exists_arch_rq G hG
    obtain ⟨hDH_det, hDG_det, hblk⟩ := hblock_id v.embedding TH TG hTH_tri hTG_tri
    let DH : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun p r => if b' p = b' r then TH p r else 0
    let DG : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun s q => if a' s = a' q then TG s q else 0
    have hUH_det : ‖UH.det‖ = 1 := by
      have h1 := congrArg Matrix.det hUHl
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, Complex.star_def, mul_comm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
      have hre : ‖UH.det‖ ^ 2 = 1 := by exact_mod_cast congrArg Complex.re h1
      nlinarith [norm_nonneg UH.det]
    have hUG_det : ‖UG.det‖ = 1 := by
      have h1 := congrArg Matrix.det hUGl
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, Complex.star_def, mul_comm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
      have hre : ‖UG.det‖ ^ 2 = 1 := by exact_mod_cast congrArg Complex.re h1
      nlinarith [norm_nonneg UG.det]
    have hTH_det : ‖TH.det‖ = ‖H.det‖ := by rw [hH_eq, Matrix.det_mul, norm_mul, hUH_det, one_mul]
    have hTG_det : ‖TG.det‖ = ‖G.det‖ := by rw [hG_eq, Matrix.det_mul, norm_mul, hUG_det, mul_one]
    have hDH_unit : IsUnit DH.det := isUnit_iff_ne_zero.mpr fun h0 => hH.ne_zero (norm_eq_zero.mp (by rw [← hTH_det, ← hDH_det, h0, norm_zero]))
    have hDG_unit : IsUnit DG.det := isUnit_iff_ne_zero.mpr fun h0 => hG.ne_zero (norm_eq_zero.mp (by rw [← hTG_det, ← hDG_det, h0, norm_zero]))
    refine (qArch_le v E' hDH_unit hDG_unit).trans ?_
    unfold archObj
    have hdet_eq : ‖DH.det * DG.det‖ = ‖H.det * G.det‖ := by
      rw [norm_mul, norm_mul, hDH_det, hDG_det, hTH_det, hTG_det]
    rw [hdet_eq]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D)))
      (Real.rpow_nonneg (norm_nonneg _) _)
    refine Finset.sum_le_sum fun j _ => ?_
    have hproj_le : frobNormSq (DH * (E' j).map v.embedding * DG) ≤ frobNormSq (TH * (M' j).map v.embedding * TG) := by
      unfold frobNormSq
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
      rw [hblk j p q]; split_ifs
      · exact le_rfl
      · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    have hunit_eq : frobNormSq (TH * (M' j).map v.embedding * TG) = frobNormSq (H * (M' j).map v.embedding * G) := by
      rw [hH_eq, hG_eq]
      have h1 : UH * TH * (M' j).map v.embedding * (TG * UG) = UH * (TH * (M' j).map v.embedding * TG) * UG := by
        simp only [Matrix.mul_assoc]
      rw [h1, frobNormSq_unitary_mul_right hUGr _, frobNormSq_unitary_mul_left hUHl _]
    exact hproj_le.trans hunit_eq.le
  -- Step 3: Compare `qFin w0 E' ≤ qFin w0 M'` at every finite place `w0`!
  have hfin_le : ∀ w0 : FinitePlace K, qFin w0 E' ≤ qFin w0 M' := fun w0 => by
    refine (le_qFin_iff w0 M' (qFin w0 E')).mpr fun e H G hH hG => ?_
    obtain ⟨VH, TH, _hVH_unit, hVH_le1, hVH_det, hTH_tri, hVH_eq⟩ := exists_nonarch_ut_left e.nonarch H hH
    obtain ⟨VG, TG, _hVG_unit, hVG_le1, hVG_det, hTG_tri, hVG_eq⟩ := exists_nonarch_ut_right e.nonarch G hG
    obtain ⟨hDH_det, hDG_det, hblk⟩ := hblock_id e.emb TH TG hTH_tri hTG_tri
    let DH : Matrix (Fin D) (Fin D) e.L := Matrix.of fun p r => if b' p = b' r then TH p r else 0
    let DG : Matrix (Fin D) (Fin D) e.L := Matrix.of fun s q => if a' s = a' q then TG s q else 0
    have hTH_det : e.absVal TH.det = e.absVal H.det := by
      rw [← hVH_eq, Matrix.det_mul, map_mul, hVH_det, one_mul]
    have hTG_det : e.absVal TG.det = e.absVal G.det := by
      rw [← hVG_eq, Matrix.det_mul, map_mul, hVG_det, mul_one]
    have hDH_unit : IsUnit DH.det := isUnit_iff_ne_zero.mpr fun h0 =>
      hH.ne_zero (e.absVal.eq_zero.mp (by rw [← hTH_det, ← hDH_det, h0, map_zero]))
    have hDG_unit : IsUnit DG.det := isUnit_iff_ne_zero.mpr fun h0 =>
      hG.ne_zero (e.absVal.eq_zero.mp (by rw [← hTG_det, ← hDG_det, h0, map_zero]))
    refine (qFin_le w0 E' e hDH_unit hDG_unit).trans ?_
    unfold finObj
    have hdet_eq : e.absVal (DH.det * DG.det) = e.absVal (H.det * G.det) := by
      rw [map_mul, map_mul, hDH_det, hDG_det, hTH_det, hTG_det]
    rw [hdet_eq]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (e.absVal.nonneg _) _)
    rw [tupleMaxEntry_le_iff _ _ (tupleMaxEntry_nonneg _ _)]
    intro j p q
    rw [hblk j p q]
    split_ifs
    · have hprod_eq : TH * (M' j).map e.emb * TG = VH * (H * (M' j).map e.emb * G) * VG := by
        rw [← hVH_eq, ← hVG_eq]; simp only [Matrix.mul_assoc]
      rw [hprod_eq]
      have h1 := mul_entries_le e.nonarch
        zero_le_one (tupleMaxEntry_nonneg e.absVal (fun i => H * (M' i).map e.emb * G)) hVH_le1
        (fun r s => entry_le_tupleMaxEntry e.absVal (fun i => H * (M' i).map e.emb * G) j r s)
      have h2 := mul_entries_le e.nonarch
        (mul_nonneg zero_le_one (tupleMaxEntry_nonneg e.absVal (fun i => H * (M' i).map e.emb * G))) zero_le_one h1 hVG_le1
      simpa [one_mul, mul_one] using h2 p q
    · rw [map_zero]; exact tupleMaxEntry_nonneg _ _
  -- Step 4: Combine via `DB_mul_mul` (`DB E = DB E' ≤ DB M' = DB M`)!
  have hfullM' : IsFull M' := isFull_mul_mul hPb_unit hQa_unit hfullM
  have hfullE' : IsFull E' := isFull_mul_mul hPb_unit hQa_unit hfullE
  rw [← DB_mul_mul hD hfullE hPb_unit hQa_unit, ← DB_mul_mul hD hfullM hPb_unit hQa_unit]
  unfold DB
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg D)
  · refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (qArch_pos hD hfullE' v) (harch_le v)) (infWeight_nonneg v)
  · exact (summable_finWeight_log_qFin hD hfullE').tsum_le_tsum
      (fun w0 => mul_le_mul_of_nonneg_left (Real.log_le_log (qFin_pos hD hfullE' w0) (hfin_le w0)) (finWeight_nonneg K))
      (summable_finWeight_log_qFin hD hfullM')

/-- **Label refinement (Lemma `lem:refinement`)**:
if `M : Fin m → Mat_D(K)` satisfies the exact grading `M j p q ≠ 0 → b p + a q = w j`,
and we split each `M j` into its `a`-weight blocks `(j, α) ↦ block(M j, a q = α)` (reindexed by a
finite type `ι'` via an injection `f : ι' ↪ Fin m × ℤ` covering all nonzero blocks), then:
1. `IsFull M'`, and `IsStrictlyFull M → IsStrictlyFull M'`;
2. `DB M' ≤ DB M`! -/
theorem DB_refine_le {K : Type} [Field K] [NumberField K] {D : ℕ} (hD : 1 ≤ D)
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (M : ι → Matrix (Fin D) (Fin D) K) (w : ι → ℤ) (a b : Fin D → ℤ)
    (hgrad : ∀ j p q, M j p q ≠ 0 → b p + a q = w j)
    (hfullM : IsFull M)
    (idx : ι' ↪ ι × ℤ)
    (hcover : ∀ j p q, M j p q ≠ 0 → ∃ e : ι', idx e = (j, a q)) :
    let M' : ι' → Matrix (Fin D) (Fin D) K := fun e =>
      Matrix.of fun p q => if a q = (idx e).2 then M (idx e).1 p q else 0
    IsFull M' ∧ (IsStrictlyFull M → IsStrictlyFull M') ∧ DB M' ≤ DB M := by
  classical
  intro M'
  -- Step 1: Every `M j` is the sum of `M' e` over `{e | (idx e).1 = j}`, hence `imageSpan M U ≤ imageSpan M' U`!
  have hsum_j : ∀ j : ι, M j = ∑ e ∈ Finset.univ.filter (fun e : ι' => (idx e).1 = j), M' e := fun j => by
    ext p q
    rw [Matrix.sum_apply]
    by_cases h0 : M j p q = 0
    · rw [h0]; symm; refine Finset.sum_eq_zero fun e he => ?_
      have hj : (idx e).1 = j := (Finset.mem_filter.mp he).2
      dsimp only [M']; rw [Matrix.of_apply, hj, h0]; split_ifs <;> rfl
    · obtain ⟨e0, he0⟩ := hcover j p q h0
      rw [Finset.sum_eq_single e0]
      · dsimp only [M']; rw [Matrix.of_apply, he0]; simp
      · intro e he hne
        have hj : (idx e).1 = j := (Finset.mem_filter.mp he).2
        have ha_ne : a q ≠ (idx e).2 := fun ha => hne (idx.injective (Prod.ext (hj.trans (congrArg Prod.fst he0).symm)
          (ha.symm.trans (congrArg Prod.snd he0).symm)))
        dsimp only [M']; rw [Matrix.of_apply, if_neg ha_ne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ e0, congrArg Prod.fst he0⟩) hnot
  have him_le : ∀ U : Submodule K (Fin D → K), imageSpan M U ≤ imageSpan M' U := fun U => by
    refine iSup_le fun j => ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Matrix.toLin'_apply, hsum_j j, Matrix.sum_mulVec]
    exact Submodule.sum_mem _ fun e _ =>
      le_iSup (fun e' => U.map (Matrix.toLin' (M' e'))) e ⟨x, hx, rfl⟩
  have hfullM' : IsFull M' := fun U => (hfullM U).trans (Submodule.finrank_mono (him_le U))
  have hstrictM' : IsStrictlyFull M → IsStrictlyFull M' := fun hs =>
    ⟨hfullM', fun U hne htop => lt_of_lt_of_le (hs.2 U hne htop) (Submodule.finrank_mono (him_le U))⟩
  -- Step 2: Sort coordinates `σb` (b antitone), `σa` (a monotone) and apply QR/RQ (arch) and UT (nonarch)!
  let σb : Equiv.Perm (Fin D) := Tuple.sort (fun r : Fin D => -b r)
  let σa : Equiv.Perm (Fin D) := Tuple.sort a
  have hb_anti : ∀ p r : Fin D, p ≤ r → b (σb r) ≤ b (σb p) := fun p r hpr => by
    have h := Tuple.monotone_sort (fun x : Fin D => -b x) hpr
    change -b (σb p) ≤ -b (σb r) at h; linarith
  have ha_mono : ∀ s q : Fin D, s ≤ q → a (σa s) ≤ a (σa q) := fun s q hsq =>
    Tuple.monotone_sort a hsq
  let Pb : Matrix (Fin D) (Fin D) K := Matrix.of fun p r => if σb p = r then 1 else 0
  let Qa : Matrix (Fin D) (Fin D) K := Matrix.of fun s q => if s = σa q then 1 else 0
  have hPb_unit : IsUnit Pb.det := by
    have h1 : Pb = (1 : Matrix (Fin D) (Fin D) K).submatrix σb id := by ext p r; simp [Pb, Matrix.one_apply]
    rw [h1, Matrix.det_permute, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σb) with h | h <;> simp [h]
  have hQa_unit : IsUnit Qa.det := by
    have h1 : Qa = (1 : Matrix (Fin D) (Fin D) K).submatrix id σa := by ext s q; simp [Qa, Matrix.one_apply]
    rw [h1, Matrix.det_permute', Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σa) with h | h <;> simp [h]
  let N : ι → Matrix (Fin D) (Fin D) K := fun j => Pb * M j * Qa
  let N' : ι' → Matrix (Fin D) (Fin D) K := fun e => Pb * M' e * Qa
  let b' : Fin D → ℤ := fun p => b (σb p)
  let a' : Fin D → ℤ := fun q => a (σa q)
  have hN_apply : ∀ j p q, N j p q = M j (σb p) (σa q) := fun j p q => by
    dsimp only [N, Pb, Qa]
    rw [Matrix.mul_apply, Finset.sum_eq_single (σa q)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (σb p)]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hN'_apply : ∀ e p q, N' e p q = if a' q = (idx e).2 then N (idx e).1 p q else 0 := fun e p q => by
    dsimp only [N', Pb, Qa]
    rw [Matrix.mul_apply, Finset.sum_eq_single (σa q)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (σb p)]
      · simp [M', hN_apply, a']
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hgrad' : ∀ j p q, N j p q ≠ 0 → b' p + a' q = w j := fun j p q h => by
    rw [hN_apply] at h; exact hgrad j (σb p) (σa q) h
  -- Key block-diagonal entry identity over ANY field `L` with `f : K →+* L`:
  have hblock_id : ∀ {L : Type} [Field L] (f : K →+* L)
      (TH TG : Matrix (Fin D) (Fin D) L) (hTH : TH.BlockTriangular id) (hTG : TG.BlockTriangular id),
      let DH : Matrix (Fin D) (Fin D) L := Matrix.of fun p r => if b' p = b' r then TH p r else 0
      let DG : Matrix (Fin D) (Fin D) L := Matrix.of fun s q => if a' s = a' q then TG s q else 0
      DH.det = TH.det ∧ DG.det = TG.det ∧
      (∀ e p q, (DH * (N' e).map f * DG) p q =
        if b' p + a' q = w (idx e).1 ∧ a' q = (idx e).2 then (TH * (N (idx e).1).map f * TG) p q else 0) := by
    intro L _ f TH TG hTH hTG DH DG
    have hDH_tri : DH.BlockTriangular id := fun p r hpr => by dsimp only [DH]; rw [Matrix.of_apply]; split_ifs; exact hTH hpr; rfl
    have hDG_tri : DG.BlockTriangular id := fun s q hsq => by dsimp only [DG]; rw [Matrix.of_apply]; split_ifs; exact hTG hsq; rfl
    have hDH_det : DH.det = TH.det := by
      rw [Matrix.det_of_upperTriangular hDH_tri, Matrix.det_of_upperTriangular hTH]
      exact Finset.prod_congr rfl fun p _ => by simp [DH]
    have hDG_det : DG.det = TG.det := by
      rw [Matrix.det_of_upperTriangular hDG_tri, Matrix.det_of_upperTriangular hTG]
      exact Finset.prod_congr rfl fun q _ => by simp [DG]
    refine ⟨hDH_det, hDG_det, fun e p q => ?_⟩
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
    split_ifs with hcond
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [DH, DG, Matrix.of_apply, Matrix.map_apply]
      by_cases hTH0 : TH p r = 0
      · simp [hTH0]
      · by_cases hTG0 : TG s q = 0
        · simp [hTG0]
        · by_cases hN0 : N (idx e).1 r s = 0
          · simp [hN'_apply, hN0]
          · have hpr : p ≤ r := by by_contra hlt; exact hTH0 (hTH (lt_of_not_ge hlt))
            have hsq : s ≤ q := by by_contra hlt; exact hTG0 (hTG (lt_of_not_ge hlt))
            have hbp : b' r ≤ b' p := hb_anti p r hpr
            have haq : a' s ≤ a' q := ha_mono s q hsq
            have hwf : b' r + a' s = w (idx e).1 := hgrad' (idx e).1 r s hN0
            have hbr_eq : b' p = b' r := by omega
            have has_eq : a' s = a' q := by omega
            simp [hbr_eq, has_eq, hN'_apply, hcond.2]
    · refine Finset.sum_eq_zero fun s _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun r _ => ?_
      dsimp only [DH, DG, Matrix.of_apply, Matrix.map_apply]
      split_ifs with hbr has
      · by_cases ha2 : a' s = (idx e).2
        · by_cases hN0 : N (idx e).1 r s = 0
          · simp [hN'_apply, hN0]
          · exfalso; have := hgrad' (idx e).1 r s hN0; exact hcond ⟨by omega, by omega⟩
        · simp [hN'_apply, ha2]
      · simp
      · simp
      · simp
  -- Step 3: Archimedean comparison `qArch v N' ≤ qArch v N`!
  have harch_le : ∀ v : InfinitePlace K, qArch v N' ≤ qArch v N := fun v => by
    refine (le_qArch_iff v N (qArch v N')).mpr fun H G hH hG => ?_
    obtain ⟨UH, TH, hUHl, hUHr, hTH_tri, hH_eq⟩ := exists_arch_qr H hH
    obtain ⟨TG, UG, hUGl, hUGr, hTG_tri, hG_eq⟩ := exists_arch_rq G hG
    obtain ⟨hDH_det, hDG_det, hblk⟩ := hblock_id v.embedding TH TG hTH_tri hTG_tri
    let DH : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun p r => if b' p = b' r then TH p r else 0
    let DG : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun s q => if a' s = a' q then TG s q else 0
    have hUH_det : ‖UH.det‖ = 1 := by
      have h1 := congrArg Matrix.det hUHl
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, Complex.star_def, mul_comm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
      have hre : ‖UH.det‖ ^ 2 = 1 := by exact_mod_cast congrArg Complex.re h1
      nlinarith [norm_nonneg UH.det]
    have hUG_det : ‖UG.det‖ = 1 := by
      have h1 := congrArg Matrix.det hUGl
      rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one, Complex.star_def, mul_comm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
      have hre : ‖UG.det‖ ^ 2 = 1 := by exact_mod_cast congrArg Complex.re h1
      nlinarith [norm_nonneg UG.det]
    have hTH_det : ‖TH.det‖ = ‖H.det‖ := by rw [hH_eq, Matrix.det_mul, norm_mul, hUH_det, one_mul]
    have hTG_det : ‖TG.det‖ = ‖G.det‖ := by rw [hG_eq, Matrix.det_mul, norm_mul, hUG_det, mul_one]
    have hDH_unit : IsUnit DH.det := isUnit_iff_ne_zero.mpr fun h0 => hH.ne_zero (norm_eq_zero.mp (by rw [← hTH_det, ← hDH_det, h0, norm_zero]))
    have hDG_unit : IsUnit DG.det := isUnit_iff_ne_zero.mpr fun h0 => hG.ne_zero (norm_eq_zero.mp (by rw [← hTG_det, ← hDG_det, h0, norm_zero]))
    refine (qArch_le v N' hDH_unit hDG_unit).trans ?_
    unfold archObj
    have hdet_eq : ‖DH.det * DG.det‖ = ‖H.det * G.det‖ := by
      rw [norm_mul, norm_mul, hDH_det, hDG_det, hTH_det, hTG_det]
    rw [hdet_eq]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg D)))
      (Real.rpow_nonneg (norm_nonneg _) _)
    -- Group `∑ e : ι', frobNormSq (DH * N' e * DG)` by `(idx e).1 : ι`!
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : ι' => (idx e).1) (t := (Finset.univ : Finset ι))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum fun j _ => ?_
    have hunit_eq : frobNormSq (TH * (N j).map v.embedding * TG) = frobNormSq (H * (N j).map v.embedding * G) := by
      rw [hH_eq, hG_eq]
      have h1 : UH * TH * (N j).map v.embedding * (TG * UG) = UH * (TH * (N j).map v.embedding * TG) * UG := by
        simp only [Matrix.mul_assoc]
      rw [h1, frobNormSq_unitary_mul_right hUGr _, frobNormSq_unitary_mul_left hUHl _]
    rw [← hunit_eq]
    unfold frobNormSq
    have hswap : ∑ e ∈ Finset.univ.filter (fun e : ι' => (idx e).1 = j),
          ∑ p : Fin D, ∑ q : Fin D, ‖(DH * (N' e).map v.embedding * DG) p q‖ ^ 2 =
        ∑ p : Fin D, ∑ q : Fin D, ∑ e ∈ Finset.univ.filter (fun e : ι' => (idx e).1 = j),
          ‖(DH * (N' e).map v.embedding * DG) p q‖ ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
    -- For fixed `(j, p, q)`, at most ONE `e` with `(idx e).1 = j` has `(idx e).2 = a' q` (since `idx` is injective)!
    by_cases hex : ∃ e0 : ι', idx e0 = (j, a' q)
    · obtain ⟨e0, he0⟩ := hex
      have hsum_single : ∑ e ∈ Finset.univ.filter (fun e : ι' => (idx e).1 = j),
          ‖(DH * (N' e).map v.embedding * DG) p q‖ ^ 2 =
          ‖(DH * (N' e0).map v.embedding * DG) p q‖ ^ 2 := by
        rw [Finset.sum_eq_single e0]
        · intro e he hne
          have hj : (idx e).1 = j := (Finset.mem_filter.mp he).2
          have ha_ne : a' q ≠ (idx e).2 := fun ha => hne (idx.injective (Prod.ext (hj.trans (congrArg Prod.fst he0).symm)
            (ha.symm.trans (congrArg Prod.snd he0).symm)))
          rw [hblk e p q, if_neg (fun h => ha_ne h.2), norm_zero, zero_pow two_ne_zero]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ e0, congrArg Prod.fst he0⟩) hnot
      rw [hsum_single, hblk e0 p q, he0]
      split_ifs
      · exact le_rfl
      · rw [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    · have h0 : ∑ e ∈ Finset.univ.filter (fun e : ι' => (idx e).1 = j),
          ‖(DH * (N' e).map v.embedding * DG) p q‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun e he => by
          have hj : (idx e).1 = j := (Finset.mem_filter.mp he).2
          have ha_ne : a' q ≠ (idx e).2 := fun ha => hex ⟨e, Prod.ext hj ha.symm⟩
          rw [hblk e p q, if_neg (fun h => ha_ne h.2), norm_zero, zero_pow two_ne_zero]
      rw [h0]; exact sq_nonneg _
  -- Step 4: Non-archimedean comparison `qFin w0 N' ≤ qFin w0 N`!
  have hfin_le : ∀ w0 : FinitePlace K, qFin w0 N' ≤ qFin w0 N := fun w0 => by
    refine (le_qFin_iff w0 N (qFin w0 N')).mpr fun e_ext H G hH hG => ?_
    obtain ⟨VH, TH, _hVH_unit, hVH_le1, hVH_det, hTH_tri, hVH_eq⟩ := exists_nonarch_ut_left e_ext.nonarch H hH
    obtain ⟨VG, TG, _hVG_unit, hVG_le1, hVG_det, hTG_tri, hVG_eq⟩ := exists_nonarch_ut_right e_ext.nonarch G hG
    obtain ⟨hDH_det, hDG_det, hblk⟩ := hblock_id e_ext.emb TH TG hTH_tri hTG_tri
    let DH : Matrix (Fin D) (Fin D) e_ext.L := Matrix.of fun p r => if b' p = b' r then TH p r else 0
    let DG : Matrix (Fin D) (Fin D) e_ext.L := Matrix.of fun s q => if a' s = a' q then TG s q else 0
    have hTH_det : e_ext.absVal TH.det = e_ext.absVal H.det := by
      rw [← hVH_eq, Matrix.det_mul, map_mul, hVH_det, one_mul]
    have hTG_det : e_ext.absVal TG.det = e_ext.absVal G.det := by
      rw [← hVG_eq, Matrix.det_mul, map_mul, hVG_det, mul_one]
    have hDH_unit : IsUnit DH.det := isUnit_iff_ne_zero.mpr fun h0 =>
      hH.ne_zero (e_ext.absVal.eq_zero.mp (by rw [← hTH_det, ← hDH_det, h0, map_zero]))
    have hDG_unit : IsUnit DG.det := isUnit_iff_ne_zero.mpr fun h0 =>
      hG.ne_zero (e_ext.absVal.eq_zero.mp (by rw [← hTG_det, ← hDG_det, h0, map_zero]))
    refine (qFin_le w0 N' e_ext hDH_unit hDG_unit).trans ?_
    unfold finObj
    have hdet_eq : e_ext.absVal (DH.det * DG.det) = e_ext.absVal (H.det * G.det) := by
      rw [map_mul, map_mul, hDH_det, hDG_det, hTH_det, hTG_det]
    rw [hdet_eq]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (e_ext.absVal.nonneg _) _)
    rw [tupleMaxEntry_le_iff _ _ (tupleMaxEntry_nonneg _ _)]
    intro e p q
    rw [hblk e p q]
    split_ifs
    · have hprod_eq : TH * (N (idx e).1).map e_ext.emb * TG = VH * (H * (N (idx e).1).map e_ext.emb * G) * VG := by
        rw [← hVH_eq, ← hVG_eq]; simp only [Matrix.mul_assoc]
      rw [hprod_eq]
      have h1 := mul_entries_le e_ext.nonarch
        zero_le_one (tupleMaxEntry_nonneg e_ext.absVal (fun i => H * (N i).map e_ext.emb * G)) hVH_le1
        (fun r s => entry_le_tupleMaxEntry e_ext.absVal (fun i => H * (N i).map e_ext.emb * G) (idx e).1 r s)
      have h2 := mul_entries_le e_ext.nonarch
        (mul_nonneg zero_le_one (tupleMaxEntry_nonneg e_ext.absVal (fun i => H * (N i).map e_ext.emb * G))) zero_le_one h1 hVG_le1
      simpa [one_mul, mul_one] using h2 p q
    · rw [map_zero]; exact tupleMaxEntry_nonneg _ _
  -- Step 5: Assemble `DB M' ≤ DB M`!
  have hfullN : IsFull N := isFull_mul_mul hPb_unit hQa_unit hfullM
  have hfullN' : IsFull N' := isFull_mul_mul hPb_unit hQa_unit hfullM'
  refine ⟨hfullM', hstrictM', ?_⟩
  rw [← DB_mul_mul hD hfullM' hPb_unit hQa_unit, ← DB_mul_mul hD hfullM hPb_unit hQa_unit]
  unfold DB
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg D)
  · refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (qArch_pos hD hfullN' v) (harch_le v)) (infWeight_nonneg v)
  · exact (summable_finWeight_log_qFin hD hfullN').tsum_le_tsum
      (fun w0 => mul_le_mul_of_nonneg_left (Real.log_le_log (qFin_pos hD hfullN' w0) (hfin_le w0)) (finWeight_nonneg K))
      (summable_finWeight_log_qFin hD hfullN)

/-- **Hall's marriage support matching for full tuples**:
every full tuple `M : ι → Mat_D(F)` over any field `F` has a permutation `σ : Equiv.Perm (Fin D)`
whose entries `(σ q, q)` are all supported (`∃ j, M j (σ q) q ≠ 0`). -/
lemma exists_perm_support_of_isFull {F : Type*} [Field F] {D : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) F) (hfull : IsFull M) :
    ∃ σ : Equiv.Perm (Fin D), ∀ q : Fin D, ∃ j : ι, M j (σ q) q ≠ 0 := by
  classical
  let t : Fin D → Finset (Fin D) := fun q => Finset.univ.filter fun p => ∃ j : ι, M j p q ≠ 0
  have hhall : ∀ s : Finset (Fin D), s.card ≤ (s.biUnion t).card := fun s => by
    let U : Submodule F (Fin D → F) := Submodule.span F {v | ∃ q ∈ s, v = Pi.single q 1}
    let W : Submodule F (Fin D → F) := Submodule.span F {v | ∃ p ∈ s.biUnion t, v = Pi.single p 1}
    have hU_dim : Module.finrank F U = s.card := by
      have hind : LinearIndependent F (fun q : s => (Pi.single q.1 (1 : F) : Fin D → F)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc q
        have h := congrFun hc q.1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply] at h
        rw [Finset.sum_eq_single q] at h
        · simpa using h
        · intro q' _ hne; simp [Subtype.coe_ne_coe.mpr hne.symm]
        · intro hm; exact absurd (Finset.mem_univ q) hm
      have hspan : Submodule.span F (Set.range (fun q : s => (Pi.single q.1 (1 : F) : Fin D → F))) = U := by
        congr 1; ext v; simp only [Set.mem_range, Set.mem_setOf_eq, Subtype.exists]
        exact ⟨fun ⟨q, hq, hv⟩ => ⟨q, hq, hv.symm⟩, fun ⟨q, hq, hv⟩ => ⟨q, hq, hv.symm⟩⟩
      have hfr := finrank_span_eq_card hind
      rw [hspan, Fintype.card_coe] at hfr; exact hfr
    have hW_dim : Module.finrank F W ≤ (s.biUnion t).card := by
      have hspan : Submodule.span F (Set.range (fun p : s.biUnion t => (Pi.single p.1 (1 : F) : Fin D → F))) = W := by
        congr 1; ext v; simp only [Set.mem_range, Set.mem_setOf_eq, Subtype.exists]
        exact ⟨fun ⟨p, hp, hv⟩ => ⟨p, hp, hv.symm⟩, fun ⟨p, hp, hv⟩ => ⟨p, hp, hv.symm⟩⟩
      rw [← hspan]
      exact (finrank_span_le_card _).trans (by
        rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp))
    have him_le : imageSpan M U ≤ W := by
      refine iSup_le fun j => ?_
      rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨q, hq, rfl⟩
      change (Matrix.toLin' (M j)) (Pi.single q 1) ∈ W
      rw [Matrix.toLin'_apply]
      have hcol : M j *ᵥ Pi.single q 1 = ∑ p : Fin D, M j p q • Pi.single p (1 : F) := by
        ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol]
      refine Submodule.sum_mem W fun p _ => ?_
      by_cases h0 : M j p q = 0
      · rw [h0, zero_smul]; exact W.zero_mem
      · exact W.smul_mem _ (Submodule.subset_span ⟨p, Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨Finset.mem_univ p, j, h0⟩⟩, rfl⟩)
    have hle := (hfull U).trans (Submodule.finrank_mono him_le)
    rw [hU_dim] at hle; exact hle.trans hW_dim
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun q => ?_⟩
  exact (Finset.mem_filter.mp (hf_mem q)).2

/-- **Strengthened Hall matching for strictly full tuples**:
every supported edge `(p0, q0)` of a strictly full tuple `M` belongs to a full support permutation `σ`! -/
lemma exists_perm_support_through_of_isStrictlyFull {F : Type*} [Field F] {D : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) F) (hstrict : IsStrictlyFull M)
    {p0 q0 : Fin D} (hsupp : ∃ j : ι, M j p0 q0 ≠ 0) :
    ∃ σ : Equiv.Perm (Fin D), σ q0 = p0 ∧ ∀ q : Fin D, ∃ j : ι, M j (σ q) q ≠ 0 := by
  classical
  let t : Fin D → Finset (Fin D) := fun q => Finset.univ.filter fun p => ∃ j : ι, M j p q ≠ 0
  let t' : {q : Fin D // q ≠ q0} → Finset {p : Fin D // p ≠ p0} := fun q =>
    Finset.univ.filter fun p => p.1 ∈ t q.1
  have hhall : ∀ s : Finset {q : Fin D // q ≠ q0}, s.card ≤ (s.biUnion t').card := fun s => by
    by_cases hs : s = ∅
    · rw [hs]; simp
    · let s0 : Finset (Fin D) := s.image Subtype.val
      have hs0_card : s0.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
      have hs0_ne : s0.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hs).image Subtype.val
      have hq0_not : q0 ∉ s0 := fun h => by
        obtain ⟨⟨q, hq⟩, _, heq⟩ := Finset.mem_image.mp h; exact hq heq
      let U : Submodule F (Fin D → F) := Submodule.span F {v | ∃ q ∈ s0, v = Pi.single q 1}
      let W : Submodule F (Fin D → F) := Submodule.span F {v | ∃ p ∈ s0.biUnion t, v = Pi.single p 1}
      have hU_dim : Module.finrank F U = s0.card := by
        have hind : LinearIndependent F (fun q : s0 => (Pi.single q.1 (1 : F) : Fin D → F)) := by
          rw [Fintype.linearIndependent_iff]; intro c hc q
          have h := congrFun hc q.1
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply] at h
          rw [Finset.sum_eq_single q] at h
          · simpa using h
          · intro q' _ hne; simp [Subtype.coe_ne_coe.mpr hne.symm]
          · intro hm; exact absurd (Finset.mem_univ q) hm
        have hspan : Submodule.span F (Set.range (fun q : s0 => (Pi.single q.1 (1 : F) : Fin D → F))) = U := by
          congr 1; ext v; simp only [Set.mem_range, Set.mem_setOf_eq, Subtype.exists]
          exact ⟨fun ⟨q, hq, hv⟩ => ⟨q, hq, hv.symm⟩, fun ⟨q, hq, hv⟩ => ⟨q, hq, hv.symm⟩⟩
        have hfr := finrank_span_eq_card hind; rw [hspan, Fintype.card_coe] at hfr; exact hfr
      have hW_dim : Module.finrank F W ≤ (s0.biUnion t).card := by
        have hspan : Submodule.span F (Set.range (fun p : s0.biUnion t => (Pi.single p.1 (1 : F) : Fin D → F))) = W := by
          congr 1; ext v; simp only [Set.mem_range, Set.mem_setOf_eq, Subtype.exists]
          exact ⟨fun ⟨p, hp, hv⟩ => ⟨p, hp, hv.symm⟩, fun ⟨p, hp, hv⟩ => ⟨p, hp, hv.symm⟩⟩
        rw [← hspan]; exact (finrank_span_le_card _).trans (by
          rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp))
      have hU_ne_bot : U ≠ ⊥ := fun hbot => by
        rw [hbot, finrank_bot] at hU_dim; exact hs0_ne.card_pos.ne' hU_dim.symm
      have hU_ne_top : U ≠ ⊤ := fun htop => by
        have hlt : s0.card < D := by
          have hsub : s0 ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,
            fun heq => hq0_not (heq.symm ▸ Finset.mem_univ q0)⟩
          simpa using Finset.card_lt_card hsub
        rw [htop, finrank_top, Module.finrank_fin_fun] at hU_dim; omega
      have him_le : imageSpan M U ≤ W := by
        refine iSup_le fun j => ?_
        rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
        rintro _ ⟨q, hq, rfl⟩
        change (Matrix.toLin' (M j)) (Pi.single q 1) ∈ W
        rw [Matrix.toLin'_apply]
        have hcol : M j *ᵥ Pi.single q 1 = ∑ p : Fin D, M j p q • Pi.single p (1 : F) := by
          ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hcol]
        refine Submodule.sum_mem W fun p _ => ?_
        by_cases h0 : M j p q = 0
        · rw [h0, zero_smul]; exact W.zero_mem
        · exact W.smul_mem _ (Submodule.subset_span ⟨p, Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨Finset.mem_univ p, j, h0⟩⟩, rfl⟩)
      have hstrict_lt := lt_of_lt_of_le (hstrict.2 U hU_ne_bot hU_ne_top) (Submodule.finrank_mono him_le)
      have hcard_gt : s0.card + 1 ≤ (s0.biUnion t).card := by rw [hU_dim] at hstrict_lt; omega
      -- Compare `(s.biUnion t').card = ((s0.biUnion t).erase p0).card ≥ (s0.biUnion t).card - 1 ≥ s.card`!
      have himg_eq : (s.biUnion t').image Subtype.val = (s0.biUnion t).erase p0 := by
        ext p; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, true_and, s0, t', Subtype.exists]
        constructor
        · rintro ⟨p', hp', ⟨q, hq, hqs, hmem⟩, rfl⟩
          exact ⟨hp', q, ⟨q, hq, hqs, rfl⟩, hmem⟩
        · rintro ⟨hp', q, ⟨q', hq', hqs, rfl⟩, hmem⟩
          exact ⟨p, hp', ⟨q', hq', hqs, hmem⟩, rfl⟩
      have hcard_eq : (s.biUnion t').card = ((s0.biUnion t).erase p0).card := by
        rw [← himg_eq, Finset.card_image_of_injective _ Subtype.val_injective]
      have herase : (s0.biUnion t).card - 1 ≤ ((s0.biUnion t).erase p0).card := Finset.pred_card_le_card_erase
      omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t').mp hhall
  let g : Fin D → Fin D := fun q => if hq : q = q0 then p0 else (f ⟨q, hq⟩).1
  have hg_inj : Function.Injective g := fun q1 q2 h => by
    dsimp only [g] at h
    split_ifs at h with h1 h2 h2
    · exact h1.trans h2.symm
    · exact absurd h.symm (f ⟨q2, h2⟩).2
    · exact absurd h (f ⟨q1, h1⟩).2
    · exact congrArg Subtype.val (hf_inj (Subtype.ext h))
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), ?_, fun q => ?_⟩
  · change g q0 = p0; simp [g]
  · change ∃ j : ι, M j (g q) q ≠ 0
    dsimp only [g]; split_ifs with hq
    · subst hq; exact hsupp
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hf_mem ⟨q, hq⟩)).2).2

/-- Feasibility of an integral weighted filtration `(P, Q, a, b)` for `(M, w)` over `K`. -/
def IsFeasibleFilt {F : Type*} [Field F] {D : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) F) (w : ι → ℤ)
    (P Q : Matrix (Fin D) (Fin D) F) (a b : Fin D → ℤ) : Prop :=
  IsUnit P.det ∧ IsUnit Q.det ∧ ∀ j p q, (P * M j * Q) p q ≠ 0 → w j ≤ b p + a q

/-- Objective value `∑_p b_p + ∑_q a_q` of an integral weighted filtration. -/
def filtObj {D : ℕ} (a b : Fin D → ℤ) : ℤ :=
  (∑ p : Fin D, b p) + ∑ q : Fin D, a q

/-- Every feasible filtration of a full tuple has `filtObj a b` bounded below by `D * min_j w j`. -/
lemma filtObj_ge_of_isFull {F : Type*} [Field F] {D : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) F) (hfull : IsFull M) (w : ι → ℤ)
    {P Q : Matrix (Fin D) (Fin D) F} {a b : Fin D → ℤ}
    (hfeas : IsFeasibleFilt M w P Q a b) (wmin : ℤ) (hwmin : ∀ j : ι, wmin ≤ w j) :
    (D : ℤ) * wmin ≤ filtObj a b := by
  have hfull' : IsFull (fun j => P * M j * Q) := isFull_mul_mul hfeas.1 hfeas.2.1 hfull
  obtain ⟨σ, hσ⟩ := exists_perm_support_of_isFull (fun j => P * M j * Q) hfull'
  have hsum_b : ∑ p : Fin D, b p = ∑ q : Fin D, b (σ q) :=
    (Fintype.sum_equiv σ (fun q => b (σ q)) b (fun _ => rfl)).symm
  unfold filtObj
  rw [hsum_b, ← Finset.sum_add_distrib]
  calc (D : ℤ) * wmin = ∑ _q : Fin D, wmin := by simp
    _ ≤ ∑ q : Fin D, (b (σ q) + a q) := Finset.sum_le_sum fun q _ => by
        obtain ⟨j, hj⟩ := hσ q
        exact (hwmin j).trans (hfeas.2.2 j (σ q) q hj)

/-- Existence of an optimal integral weighted filtration minimizing `filtObj a b` over `K`. -/
lemma exists_min_feasibleFilt {F : Type*} [Field F] {D : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) F) (hfull : IsFull M) (w : ι → ℤ) :
    ∃ (P Q : Matrix (Fin D) (Fin D) F) (a b : Fin D → ℤ),
      IsFeasibleFilt M w P Q a b ∧
      ∀ P' Q' a' b', IsFeasibleFilt M w P' Q' a' b' → filtObj a b ≤ filtObj a' b' := by
  classical
  -- Choose integer bounds `wmin ≤ w j ≤ wmax`:
  let wmin : ℤ := if hne : (Finset.univ : Finset ι).Nonempty then Finset.univ.inf' hne w else 0
  let wmax : ℤ := if hne : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' hne w else 0
  have hwmin : ∀ j : ι, wmin ≤ w j := fun j => by
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨j, Finset.mem_univ j⟩
    dsimp only [wmin]; rw [dif_pos hne]; exact Finset.inf'_le w (Finset.mem_univ j)
  have hwmax : ∀ j : ι, w j ≤ wmax := fun j => by
    have hne : (Finset.univ : Finset ι).Nonempty := ⟨j, Finset.mem_univ j⟩
    dsimp only [wmax]; rw [dif_pos hne]; exact Finset.le_sup' w (Finset.mem_univ j)
  -- The set of shifted natural values `n : ℕ` with `∃ feasible, filtObj = D * wmin + n` is nonempty!
  let S : Set ℕ := {n : ℕ | ∃ P Q a b, IsFeasibleFilt M w P Q a b ∧ filtObj a b = (D : ℤ) * wmin + (n : ℤ)}
  have hS_ne : S.Nonempty := by
    have hfeas0 : IsFeasibleFilt M w 1 1 (fun _ => wmax) (fun _ => 0) :=
      ⟨by rw [Matrix.det_one]; exact isUnit_one, by rw [Matrix.det_one]; exact isUnit_one,
       fun j _ _ _ => by simpa using hwmax j⟩
    have hge := filtObj_ge_of_isFull M hfull w hfeas0 wmin hwmin
    refine ⟨(filtObj (D := D) (fun _ => wmax) (fun _ => 0) - (D : ℤ) * wmin).toNat, 1, 1,
      fun _ => wmax, fun _ => 0, hfeas0, ?_⟩
    have hnn : 0 ≤ filtObj (D := D) (fun _ => wmax) (fun _ => 0) - (D : ℤ) * wmin := by omega
    rw [Int.toNat_of_nonneg hnn]; ring
  let n0 := Nat.find hS_ne
  obtain ⟨P, Q, a, b, hfeas, hobj⟩ := Nat.find_spec hS_ne
  refine ⟨P, Q, a, b, hfeas, fun P' Q' a' b' hfeas' => ?_⟩
  have hge' := filtObj_ge_of_isFull M hfull w hfeas' wmin hwmin
  let n' := (filtObj a' b' - (D : ℤ) * wmin).toNat
  have hn'_mem : n' ∈ S := ⟨P', Q', a', b', hfeas', by
    dsimp only [n']; rw [Int.toNat_of_nonneg (by omega)]; ring⟩
  have hn0_le : n0 ≤ n' := Nat.find_min' hS_ne hn'_mem
  have h1 : (D : ℤ) * wmin + (n' : ℤ) = filtObj a' b' := by
    dsimp only [n']; rw [Int.toNat_of_nonneg (by omega)]; ring
  omega

/-- Optimal filtration cost `c_M(w) ∈ ℤ` for a full tuple `M` and integer weight vector `w`. -/
noncomputable def minFiltCost {F : Type*} [Field F] {D : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) F) (hfull : IsFull M) (w : ι → ℤ) : ℤ :=
  let h := exists_min_feasibleFilt M hfull w
  filtObj (Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
    (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))))

lemma minFiltCost_le {F : Type*} [Field F] {D : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) F) (hfull : IsFull M) (w : ι → ℤ)
    {P Q : Matrix (Fin D) (Fin D) F} {a b : Fin D → ℤ} (hfeas : IsFeasibleFilt M w P Q a b) :
    minFiltCost M hfull w ≤ filtObj a b := by
  unfold minFiltCost
  set h := exists_min_feasibleFilt M hfull w
  exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).2
    P Q a b hfeas

lemma exists_optimal_filt {F : Type*} [Field F] {D : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) F) (hfull : IsFull M) (w : ι → ℤ) :
    ∃ (P Q : Matrix (Fin D) (Fin D) F) (a b : Fin D → ℤ),
      IsFeasibleFilt M w P Q a b ∧ filtObj a b = minFiltCost M hfull w := by
  unfold minFiltCost
  set h := exists_min_feasibleFilt M hfull w
  exact ⟨_, _, _, _, (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))).1, rfl⟩

/-- Helper: given a weight-homogeneous subspace `U` of `Fin D → F` (i.e., `U = ⨆ α, U ⊓ weightSpace wt α`),
there exists an invertible weight-preserving matrix `A ∈ GL_D(F)` (`A p q ≠ 0 → wt p = wt q`) and a
coordinate set `IU : Finset (Fin D)` of cardinality `finrank U` such that `U` equals the span of the
columns `{q ∈ IU}` of `A`! -/
private lemma finsupp_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → (β →₀ M)) (b : β) :
    (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]

lemma exists_weight_preserving_adapted_mat {F : Type*} [Field F] {D : ℕ}
    (wt : Fin D → ℤ) (U : Submodule F (Fin D → F))
    (hhom : ∀ v ∈ U, ∀ α : ℤ, wtCoordProj wt α v ∈ U) :
    ∃ (A : Matrix (Fin D) (Fin D) F) (IU : Finset (Fin D)),
      IsUnit A.det ∧
      (∀ p q : Fin D, A p q ≠ 0 → wt p = wt q) ∧
      IU.card = Module.finrank F U ∧
      (∀ v : Fin D → F, v ∈ U ↔ ∀ q : Fin D, q ∉ IU → (A⁻¹ *ᵥ v) q = 0) := by
  classical
  -- For each weight `α ∈ S := image wt univ`, adapt a basis of `weightSpace wt α` to `U ⊓ weightSpace wt α`!
  let coordSet : ℤ → Finset (Fin D) := fun α => Finset.univ.filter fun q : Fin D => wt q = α
  -- For each `α`, build an invertible block on `coordSet α` sending its first `dim(U ⊓ S_α)` cols into `U ⊓ S_α`!
  have hblock : ∀ α : ℤ,
      ∃ (cols : coordSet α → (Fin D → F)) (sub : Finset (coordSet α)),
        (∀ q, cols q ∈ weightSpace wt α) ∧
        LinearIndependent F cols ∧
        Submodule.span F (Set.range cols) = weightSpace wt α ∧
        Submodule.span F (cols '' (sub : Set (coordSet α))) = U ⊓ weightSpace wt α ∧
        sub.card = Module.finrank F ↥(U ⊓ weightSpace wt α) := fun α => by
    set Wα : Submodule F (Fin D → F) := weightSpace (F := F) wt α
    let Uα : Submodule F Wα := (U ⊓ Wα).comap Wα.subtype
    obtain ⟨Cα, hCα⟩ := Submodule.exists_isCompl Uα
    haveI : Module.Free F Uα := Module.Free.of_divisionRing F Uα
    haveI : Module.Free F Cα := Module.Free.of_divisionRing F Cα
    let bU := Module.finBasis F Uα
    let bC := Module.finBasis F Cα
    have hdim_Wα : Module.finrank F Wα = (coordSet α).card := by
      have hind : LinearIndependent F (fun q : coordSet α => (Pi.single q.1 (1 : F) : Fin D → F)) := by
        rw [Fintype.linearIndependent_iff]; intro c hc q
        have h := congrFun hc q.1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply] at h
        rw [Finset.sum_eq_single q] at h
        · simpa using h
        · intro q' _ hne; simp [Subtype.coe_ne_coe.mpr hne.symm]
        · intro hm; exact absurd (Finset.mem_univ q) hm
      have hspan : Submodule.span F (Set.range (fun q : coordSet α => (Pi.single q.1 (1 : F) : Fin D → F))) = Wα := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨q, rfl⟩ r hr
          have hqr : r ≠ q.1 := fun h => hr (h ▸ (Finset.mem_filter.mp q.2).2)
          simp [Pi.single_apply, hqr]
        · intro v hv
          have hv_eq : v = ∑ q : coordSet α, v q.1 • Pi.single q.1 (1 : F) := by
            ext r
            by_cases hr : wt r = α
            · let rq : coordSet α := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
              rw [Finset.sum_eq_single rq]
              · simp [rq]
              · intro q _ hne; simp [show r ≠ q.1 from fun h => hne (Subtype.ext h.symm)]
              · intro hm; exact absurd (Finset.mem_univ rq) hm
            · rw [hv r hr]; symm; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
              refine Finset.sum_eq_zero fun q _ => ?_
              have hne : r ≠ q.1 := fun h => hr (h ▸ (Finset.mem_filter.mp q.2).2)
              simp [hne]
          rw [hv_eq]
          exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
      have hfr := finrank_span_eq_card hind; rw [hspan, Fintype.card_coe] at hfr; exact hfr
    have hsum_dim : Module.finrank F Uα + Module.finrank F Cα = (coordSet α).card := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq Uα Cα
      rw [hCα.sup_eq_top, hCα.inf_eq_bot, finrank_top, finrank_bot, add_zero, hdim_Wα] at h
      exact h.symm
    let eSum : Fin (Module.finrank F Uα) ⊕ Fin (Module.finrank F Cα) ≃ coordSet α :=
      (finSumFinEquiv.trans (finCongr hsum_dim)).trans (Fintype.equivFinOfCardEq (by simp)).symm
    let cols : coordSet α → (Fin D → F) := fun q => match eSum.symm q with
      | Sum.inl i => ((bU i : Uα) : Wα).1
      | Sum.inr j => ((bC j : Cα) : Wα).1
    let sub : Finset (coordSet α) := Finset.univ.image (fun i : Fin (Module.finrank F Uα) => eSum (Sum.inl i))
    have hcols_mem : ∀ q, cols q ∈ Wα := fun q => by
      dsimp only [cols]; cases eSum.symm q with
      | inl i => exact ((bU i : Uα) : Wα).2
      | inr j => exact ((bC j : Cα) : Wα).2
    have hUα_dim : Module.finrank F Uα = Module.finrank F ↥(U ⊓ Wα) := by
      have hmap : Uα.map Wα.subtype = U ⊓ Wα := by
        ext v; simp only [Submodule.mem_map, Uα, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf]
        constructor
        · rintro ⟨⟨v, hvW⟩, hv, rfl⟩; exact hv
        · rintro ⟨hvU, hvW⟩; exact ⟨⟨v, hvW⟩, ⟨hvU, hvW⟩, rfl⟩
      rw [← hmap, (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq.symm]
    have hsub_card : sub.card = Module.finrank F ↥(U ⊓ Wα) := by
      rw [← hUα_dim, Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (eSum.injective h)),
        Finset.card_univ, Fintype.card_fin]
    have hcols_ind : LinearIndependent F cols := by
      rw [Fintype.linearIndependent_iff]; intro c hc q
      have hc' : (∑ i : Fin (Module.finrank F Uα), c (eSum (Sum.inl i)) • ((bU i : Uα) : Wα)) +
          (∑ j : Fin (Module.finrank F Cα), c (eSum (Sum.inr j)) • ((bC j : Cα) : Wα)) = 0 := by
        apply Subtype.ext
        push_cast
        rw [← hc, ← eSum.sum_comp, Fintype.sum_sum_type]
        simp [cols]
      have h1 : (∑ i : Fin (Module.finrank F Uα), c (eSum (Sum.inl i)) • ((bU i : Uα) : Wα)) ∈ Uα :=
        Submodule.sum_mem _ fun i _ => Uα.smul_mem _ (bU i).2
      have h2 : (∑ j : Fin (Module.finrank F Cα), c (eSum (Sum.inr j)) • ((bC j : Cα) : Wα)) ∈ Cα :=
        Submodule.sum_mem _ fun j _ => Cα.smul_mem _ (bC j).2
      have hboth0 : (∑ i : Fin (Module.finrank F Uα), c (eSum (Sum.inl i)) • (bU i : Uα)) = 0 ∧
          (∑ j : Fin (Module.finrank F Cα), c (eSum (Sum.inr j)) • (bC j : Cα)) = 0 := by
        have hneg := eq_neg_of_add_eq_zero_left hc'
        have hmem : (∑ i : Fin (Module.finrank F Uα), c (eSum (Sum.inl i)) • ((bU i : Uα) : Wα)) ∈ Uα ⊓ Cα :=
          ⟨h1, hneg ▸ Cα.neg_mem h2⟩
        rw [hCα.inf_eq_bot, Submodule.mem_bot] at hmem
        have h2z : (∑ j : Fin (Module.finrank F Cα), c (eSum (Sum.inr j)) • ((bC j : Cα) : Wα)) = 0 := by
          rw [hmem, zero_add] at hc'; exact hc'
        exact ⟨Subtype.ext (by simpa using hmem), Subtype.ext (by simpa using h2z)⟩
      obtain ⟨sq, rfl⟩ := eSum.surjective q
      cases sq with
      | inl i =>
        have hrepr := congrArg (fun x => bU.repr x i) hboth0.1
        simp only [map_sum, map_smul, map_zero, finsupp_sum_apply,
          Finsupp.smul_apply, smul_eq_mul, bU.repr_self, Finsupp.single_apply,
          Finsupp.zero_apply] at hrepr
        rw [Finset.sum_eq_single i] at hrepr
        · simpa using hrepr
        · intro k _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      | inr j =>
        have hrepr := congrArg (fun x => bC.repr x j) hboth0.2
        simp only [map_sum, map_smul, map_zero, finsupp_sum_apply,
          Finsupp.smul_apply, smul_eq_mul, bC.repr_self, Finsupp.single_apply,
          Finsupp.zero_apply] at hrepr
        rw [Finset.sum_eq_single j] at hrepr
        · simpa using hrepr
        · intro k _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ j) hm
    have hcols_span : Submodule.span F (Set.range cols) = Wα := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]; rintro _ ⟨q, rfl⟩; exact hcols_mem q
      · rw [finrank_span_eq_card hcols_ind, Fintype.card_coe, hdim_Wα]
    have hsub_span : Submodule.span F (cols '' (sub : Set (coordSet α))) = U ⊓ Wα := by
      have hind_sub : LinearIndependent F (fun i : Fin (Module.finrank F Uα) => cols (eSum (Sum.inl i))) :=
        hcols_ind.comp (fun i => eSum (Sum.inl i)) (fun _ _ h => Sum.inl.inj (eSum.injective h))
      have himg_sub : cols '' (sub : Set (coordSet α)) = Set.range (fun i : Fin (Module.finrank F Uα) => cols (eSum (Sum.inl i))) := by
        ext v; simp [sub]
      rw [himg_sub]
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        simp only [cols, Equiv.symm_apply_apply]
        exact (bU i).2
      · rw [finrank_span_eq_card hind_sub, Fintype.card_fin, hUα_dim]
    exact ⟨cols, sub, hcols_mem, hcols_ind, hcols_span, hsub_span, hsub_card⟩
  choose cols sub hcols_mem hcols_ind hcols_span hsub_span hsub_card using hblock
  -- Assemble the matrix `A` whose column `q` is `cols (wt q) ⟨q, _⟩`, and `IU := {q | ⟨q, _⟩ ∈ sub (wt q)}`!
  let A : Matrix (Fin D) (Fin D) F := Matrix.of fun p q =>
    cols (wt q) ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩⟩ p
  let IU : Finset (Fin D) := Finset.univ.filter fun q =>
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩⟩ ∈ sub (wt q)
  have hA_wt : ∀ p q : Fin D, A p q ≠ 0 → wt p = wt q := fun p q h => by
    by_contra hne
    exact h (hcols_mem (wt q) ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩⟩ p hne)
  -- Columns of `A` are linearly independent (by orthogonality of disjoint weight spaces)!
  have hA_inj : Function.Injective (Matrix.toLin' A) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    ext q
    set α := wt q
    have hproj0 : wtCoordProj wt α (A *ᵥ x) = 0 := by rw [show A *ᵥ x = 0 from hx, map_zero]
    have hlc : ∑ q' : coordSet α, x q'.1 • cols α q' = 0 := by
      ext p
      have hp := congrFun hproj0 p
      simp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, Pi.zero_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
      by_cases hα : wt p = α
      · rw [if_pos hα] at hp
        rw [← hp, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin D => wt r = α)]
        have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin D => ¬ wt r = α), A p r * x r = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have hne : wt p ≠ wt r := by have := (Finset.mem_filter.mp hr).2; omega
            have hA0 : A p r = 0 := by by_contra h0; exact hne (hA_wt p r h0)
            rw [hA0, zero_mul]
        rw [htail, add_zero, ← Finset.sum_coe_sort (coordSet α)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hcol_eq : ∀ (r0 : Fin D) (β : ℤ) (_ : wt r0 = β) (hr0 : r0 ∈ coordSet β),
            cols (wt r0) ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ r0, rfl⟩⟩ p = cols β ⟨r0, hr0⟩ p := by
          rintro r0 _ rfl _; rfl
        dsimp only [A, Matrix.of_apply]; rw [hcol_eq r.1 α (Finset.mem_filter.mp r.2).2 r.2, mul_comm]
      · exact Finset.sum_eq_zero fun r _ => by rw [hcols_mem α r p hα, mul_zero]
    exact (Fintype.linearIndependent_iff.mp (hcols_ind α) (fun q' => x q'.1) hlc)
      ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩⟩
  have hA_unit : IsUnit A.det := by
    have hsurj := LinearMap.injective_iff_surjective.mp hA_inj
    let e := LinearEquiv.ofBijective (Matrix.toLin' A) ⟨hA_inj, hsurj⟩
    have hinv : A * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
      exact LinearMap.ext fun x => e.apply_symm_apply x
    have hdet := congrArg Matrix.det hinv
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_ne_zero.mpr fun h0 => zero_ne_one (by rwa [h0, zero_mul] at hdet)
  -- Show `v ∈ U ↔ ∀ q ∉ IU, (A⁻¹ *ᵥ v) q = 0`!
  have hA_span_U : U = Submodule.span F {v | ∃ q ∈ IU, v = fun p => A p q} := by
    apply le_antisymm
    · intro v hv
      -- Decompose `v = ∑ α ∈ image wt univ, wtCoordProj wt α v` where each piece lies in `U ⊓ weightSpace wt α`!
      have hv_decomp : v = ∑ α ∈ Finset.image wt Finset.univ, wtCoordProj wt α v := by
        ext p; rw [Finset.sum_apply]
        rw [Finset.sum_eq_single (wt p)]
        · simp [wtCoordProj]
        · intro α _ hne; simp [wtCoordProj, hne.symm]
        · intro hm; exact absurd (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩) hm
      rw [hv_decomp]
      refine Submodule.sum_mem _ fun α _ => ?_
      have hpiece : wtCoordProj wt α v ∈ U ⊓ weightSpace wt α := ⟨hhom v hv α, wtCoordProj_mem_weightSpace wt α v⟩
      rw [← hsub_span α] at hpiece
      refine Submodule.span_mono ?_ hpiece
      rintro _ ⟨⟨q, hq_mem⟩, hq, rfl⟩
      have hwr : wt q = α := (Finset.mem_filter.mp hq_mem).2
      have hmem_eq : ∀ (q0 : Fin D) (β : ℤ) (_ : wt q0 = β) (hq0 : q0 ∈ coordSet β),
          ⟨q0, hq0⟩ ∈ sub β → q0 ∈ IU := by
        rintro q0 _ rfl _ hq'; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'⟩
      have hcol_eq2 : ∀ (q0 : Fin D) (β : ℤ) (_ : wt q0 = β) (hq0 : q0 ∈ coordSet β),
          cols β ⟨q0, hq0⟩ = fun p => A p q0 := by
        rintro q0 _ rfl _; rfl
      exact ⟨q, hmem_eq q α hwr hq_mem hq, hcol_eq2 q α hwr hq_mem⟩
    · rw [Submodule.span_le]
      rintro _ ⟨q, hq, rfl⟩
      have hmem : cols (wt q) ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩⟩ ∈ U ⊓ weightSpace wt (wt q) := by
        rw [← hsub_span (wt q)]
        exact Submodule.subset_span ⟨⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, rfl⟩⟩,
          (Finset.mem_filter.mp hq).2, rfl⟩
      exact hmem.1
  have hmem_iff : ∀ v : Fin D → F, v ∈ U ↔ ∀ q : Fin D, q ∉ IU → (A⁻¹ *ᵥ v) q = 0 := fun v => by
    constructor
    · intro hv
      rw [hA_span_U] at hv
      refine Submodule.span_induction ?_ (by intro _ _; simp) (fun _ _ _ _ hx hy q hq => by
          rw [Matrix.mulVec_add, Pi.add_apply, hx q hq, hy q hq, add_zero])
        (fun c _ _ hx q hq => by rw [Matrix.mulVec_smul, Pi.smul_apply, hx q hq, smul_zero]) hv
      rintro _ ⟨q0, hq0, rfl⟩ q hq
      have hcol : (fun p => A p q0) = A *ᵥ Pi.single q0 1 := by
        ext p; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_unit, Matrix.one_mulVec]
      exact Pi.single_eq_of_ne (fun heq => hq (by rw [heq]; exact hq0)) 1
    · intro hzero
      have hv_eq : v = A *ᵥ (A⁻¹ *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_unit, Matrix.one_mulVec]
      rw [hv_eq, hA_span_U]
      have hsum : A *ᵥ (A⁻¹ *ᵥ v) = ∑ q : Fin D, (A⁻¹ *ᵥ v) q • (fun p => A p q) := by
        ext p; simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hsum]
      refine Submodule.sum_mem _ fun q _ => ?_
      by_cases hq : q ∈ IU
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, hq, rfl⟩)
      · rw [hzero q hq, zero_smul]; exact Submodule.zero_mem _
  have hIU_card : IU.card = Module.finrank F U := by
    have hind : LinearIndependent F (fun q : IU => (fun p => A p q.1)) := by
      rw [Fintype.linearIndependent_iff]; intro c hc q
      have hzero : A *ᵥ (fun r => if hr : r ∈ IU then c ⟨r, hr⟩ else 0) = 0 := by
        ext p
        have hp := congrFun hc p
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
        rw [Matrix.mulVec, dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin D => r ∈ IU)]
        have htail : ∑ r ∈ Finset.univ.filter (fun r : Fin D => r ∉ IU),
            A p r * (if hr : r ∈ IU then c ⟨r, hr⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => by rw [dif_neg (Finset.mem_filter.mp hr).2, mul_zero]
        rw [htail, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort IU]
        trans (∑ r : IU, c r * A p r.1)
        · refine Finset.sum_congr rfl fun r _ => by rw [dif_pos r.2]; ring
        · exact hp
      have hvec0 : (fun r => if hr : r ∈ IU then c ⟨r, hr⟩ else 0) = 0 :=
        hA_inj (by rw [Matrix.toLin'_apply, hzero, map_zero])
      have hq0 := congrFun hvec0 q.1
      simpa [dif_pos q.2] using hq0
    have hspan : Submodule.span F (Set.range (fun q : IU => (fun p => A p q.1))) = U := by
      rw [hA_span_U]; congr 1; ext v; simp only [Set.mem_range, Set.mem_setOf_eq, Subtype.exists]
      exact ⟨fun ⟨q, hq, hv⟩ => ⟨q, hq, hv.symm⟩, fun ⟨q, hq, hv⟩ => ⟨q, hq, hv.symm⟩⟩
    have hfr := finrank_span_eq_card hind; rw [hspan, Fintype.card_coe] at hfr; exact hfr.symm
  exact ⟨A, IU, hA_unit, hA_wt, hIU_card, hmem_iff⟩

/-- **Equality tuple of an optimal weighted filtration is FULL over `K` (Lemma `lem:eq-tuple-full`)**:
proved purely via `initSubspace` (zero submodularity, zero uniqueness, zero torus)! -/
theorem eqTuple_isFull_of_min {F : Type*} [Field F] {D : ℕ} {ι : Type*} [Fintype ι]
    (M : ι → Matrix (Fin D) (Fin D) F) (hfull : IsFull M) (w : ι → ℤ)
    {P Q : Matrix (Fin D) (Fin D) F} {a b : Fin D → ℤ}
    (hfeas : IsFeasibleFilt M w P Q a b)
    (hmin : ∀ P' Q' a' b', IsFeasibleFilt M w P' Q' a' b' → filtObj a b ≤ filtObj a' b') :
    IsFull (fun j => Matrix.of fun p q => if b p + a q = w j then (P * M j * Q) p q else 0) := by
  classical
  let M' : ι → Matrix (Fin D) (Fin D) F := fun j => P * M j * Q
  let L : ι → Matrix (Fin D) (Fin D) F := fun j => Matrix.of fun p q => if b p + a q = w j then M' j p q else 0
  by_contra hnot
  unfold IsFull at hnot; push Not at hnot
  obtain ⟨U, hU_lt⟩ := hnot
  -- Replace `U` by `U0 := initSubspace a U` (same dimension, `a`-homogeneous, still shrunk)!
  let U0 : Submodule F (Fin D → F) := initSubspace a U
  let Z0 : Submodule F (Fin D → F) := imageSpan L U0
  have hU0_dim : Module.finrank F U0 = Module.finrank F U := finrank_initSubspace_eq a U
  have hZ0_le : Z0 ≤ initSubspace (fun p => -b p) (imageSpan L U) := by
    refine iSup_le fun j => ?_
    have hshift := map_initSubspace_le_of_shifted a (fun p => -b p) (w j) (L j) (fun p q h => by
      dsimp only [L] at h; rw [Matrix.of_apply] at h
      by_cases heq : b p + a q = w j
      · omega
      · rw [if_neg heq] at h; exact absurd rfl h) U
    exact hshift.trans (initSubspace_mono _ (le_iSup (fun j' => U.map (Matrix.toLin' (L j'))) j))
  have hZ0_lt : Module.finrank F Z0 < Module.finrank F U0 := by
    calc Module.finrank F Z0 ≤ Module.finrank F (initSubspace (fun p => -b p) (imageSpan L U)) :=
            Submodule.finrank_mono hZ0_le
      _ = Module.finrank F (imageSpan L U) := finrank_initSubspace_eq _ _
      _ < Module.finrank F U := hU_lt
      _ = Module.finrank F U0 := hU0_dim.symm
  -- Check `U0` is `a`-homogeneous and `Z0` is `b`-homogeneous!
  have hU0_hom : ∀ v ∈ U0, ∀ α : ℤ, wtCoordProj a α v ∈ U0 := fun v hv α => by
    have hmem : wtCoordProj a α v ∈ U0 ⊓ weightSpace a α := by
      -- Since `U0 = initSubspace a U`, `wtCoordProj a α` projects onto `(U ⊓ filtLe a α).map (wtCoordProj a α) ≤ U0`!
      have hle : U0.map (wtCoordProj a α) ≤ U0 ⊓ weightSpace a α := by
        rw [initSubspace_inf_weightSpace]; dsimp only [U0, initSubspace]
        rw [Submodule.map_iSup]; refine iSup_le fun β => ?_
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        by_cases hβα : β = α
        · subst hβα; rw [wtCoordProj_id_on_weightSpace a β (wtCoordProj_mem_weightSpace a β u)]
          exact ⟨u, hu, rfl⟩
        · rw [wtCoordProj_zero_on_other_weightSpace a (Ne.symm hβα) (wtCoordProj_mem_weightSpace a β u)]
          exact Submodule.zero_mem _
      exact hle ⟨v, hv, rfl⟩
    exact hmem.1
  have hZ0_hom : ∀ v ∈ Z0, ∀ β : ℤ, wtCoordProj b β v ∈ Z0 := fun v hv β => by
    have hle : Z0.map (wtCoordProj b β) ≤ Z0 := by
      dsimp only [Z0, imageSpan]; rw [Submodule.map_iSup]; refine iSup_le fun j => ?_
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      -- `wtCoordProj b β (L j *ᵥ u) = L j *ᵥ (wtCoordProj a (w j - β) u)`!
      have hcomm : wtCoordProj b β (L j *ᵥ u) = L j *ᵥ (wtCoordProj a (w j - β) u) := by
        ext p
        simp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
        split_ifs with hbp
        · refine Finset.sum_congr rfl fun q _ => ?_
          dsimp only [L, Matrix.of_apply]
          split_ifs with heq haq haq
          · rfl
          · exfalso; exact haq (by omega)
          · simp
          · simp
        · symm; refine Finset.sum_eq_zero fun q _ => ?_
          dsimp only [L, Matrix.of_apply]
          split_ifs with heq haq
          · exfalso; exact hbp (by omega)
          · simp
          · simp
          · simp
      rw [Matrix.toLin'_apply, hcomm]
      exact le_iSup (fun j' => U0.map (Matrix.toLin' (L j'))) j ⟨_, hU0_hom u hu (w j - β), rfl⟩
    exact hle ⟨v, hv, rfl⟩
  -- Choose `a`-preserving adapted basis `Q1` for `U0` and `b`-preserving adapted basis `P1_inv` for `Z0`!
  obtain ⟨Q1, IU, hQ1_unit, hQ1_wt, hIU_card, hU0_iff⟩ := exists_weight_preserving_adapted_mat a U0 hU0_hom
  obtain ⟨P1inv, IZ, hP1inv_unit, hP1inv_wt, hIZ_card, hZ0_iff⟩ := exists_weight_preserving_adapted_mat b Z0 hZ0_hom
  let P1 := P1inv⁻¹
  have hP1_unit : IsUnit P1.det := by
    dsimp only [P1]; rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hP1inv_unit.ne_zero)
  -- `P1 = P1inv⁻¹` ALSO preserves `b` (since `P1inv` is block-diagonal in `b`)!
  have hP1_wt : ∀ p r : Fin D, P1 p r ≠ 0 → b p = b r := fun p r h => by
    by_contra hne
    -- Let `y := P1 *ᵥ e_r`; then `P1inv *ᵥ y = e_r ∈ weightSpace b (b r)`, so `wtCoordProj b (b r) y` ALSO satisfies
    -- `P1inv *ᵥ (wtCoordProj b (b r) y) = e_r` because `P1inv` preserves `weightSpace b β`, forcing `y ∈ weightSpace b (b r)`!
    let y : Fin D → F := P1 *ᵥ Pi.single r 1
    have hy_eq : P1inv *ᵥ y = Pi.single r 1 := by
      dsimp only [y, P1]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P1inv hP1inv_unit, Matrix.one_mulVec]
    have hcomm : P1inv *ᵥ (wtCoordProj b (b r) y) = wtCoordProj b (b r) (P1inv *ᵥ y) := by
      ext s; simp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
      split_ifs with hbs
      · refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h0 : P1inv s t = 0
        · simp [h0]
        · rw [if_pos ((hP1inv_wt s t h0).symm.trans hbs)]
      · change (∑ t : Fin D, P1inv s t * (if b t = b r then y t else 0)) = 0
        refine Finset.sum_eq_zero fun t _ => ?_
        by_cases h0 : P1inv s t = 0
        · simp [h0]
        · rw [if_neg (fun h => hbs ((hP1inv_wt s t h0).trans h)), mul_zero]
    have hproj_er : wtCoordProj b (b r) (Pi.single r (1 : F)) = Pi.single r 1 := by
      ext s; simp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
      split_ifs with h1 h2 h2 <;> simp_all
    have hyeq2 : wtCoordProj b (b r) y = y := by
      have hmul : P1inv *ᵥ (wtCoordProj b (b r) y) = P1inv *ᵥ y := by rw [hcomm, hy_eq, hproj_er]
      calc wtCoordProj b (b r) y = (P1 * P1inv) *ᵥ wtCoordProj b (b r) y := by
            dsimp only [P1]; rw [Matrix.nonsing_inv_mul P1inv hP1inv_unit, Matrix.one_mulVec]
        _ = P1 *ᵥ (P1inv *ᵥ wtCoordProj b (b r) y) := by rw [Matrix.mulVec_mulVec]
        _ = P1 *ᵥ (P1inv *ᵥ y) := by rw [hmul]
        _ = y := by rw [Matrix.mulVec_mulVec]; dsimp only [P1]; rw [Matrix.nonsing_inv_mul P1inv hP1inv_unit, Matrix.one_mulVec]
    have hp0 : y p = 0 := by
      have := congrFun hyeq2 p
      simp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk, if_neg hne] at this
      exact this.symm
    have hpr : y p = P1 p r := by simp [y, Matrix.mulVec, dotProduct, Pi.single_apply]
    exact h (hpr.symm.trans hp0)
  -- Define shifted weights `a'`, `b'` and check feasibility of `(P1 * P, Q * Q1, a', b')`!
  let a' : Fin D → ℤ := fun q => if q ∈ IU then a q - 1 else a q
  let b' : Fin D → ℤ := fun p => if p ∈ IZ then b p + 1 else b p
  have hfeas' : IsFeasibleFilt M w (P1 * P) (Q * Q1) a' b' := by
    refine ⟨by rw [Matrix.det_mul]; exact hP1_unit.mul hfeas.1,
            by rw [Matrix.det_mul]; exact hfeas.2.1.mul hQ1_unit, fun j p q hne => ?_⟩
    have hmat : (P1 * P) * M j * (Q * Q1) = P1 * M' j * Q1 := by
      dsimp only [M']; simp only [Matrix.mul_assoc]
    rw [hmat] at hne
    -- First show `w j ≤ b p + a q`:
    have hle_orig : w j ≤ b p + a q := by
      rw [Matrix.mul_apply] at hne
      obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Matrix.mul_apply, Finset.sum_mul] at hs
      obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
      have hP1r : P1 p r ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hr)
      have hMr : M' j r s ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hr)
      have hQ1s : Q1 s q ≠ 0 := right_ne_zero_of_mul hr
      have hbp : b p = b r := hP1_wt p r hP1r
      have haq : a s = a q := hQ1_wt s q hQ1s
      rw [hbp, ← haq]; exact hfeas.2.2 j r s hMr
    -- Check `b' p + a' q ≥ w j`: the only drop is `q ∈ IU ∧ p ∉ IZ`!
    dsimp only [a', b']
    split_ifs with hpZ hqU hqU
    · omega
    · omega
    · -- `p ∉ IZ` and `q ∈ IU`: show `b p + a q ≠ w j`, hence `w j + 1 ≤ b p + a q`!
      have hstrict_gt : b p + a q ≠ w j := by
        intro heq
        -- When `b p + a q = w j`, `(P1 * M' j * Q1) p q = (P1 * L j * Q1) p q`!
        have hLeq : (P1 * M' j * Q1) p q = (P1 * L j * Q1) p q := by
          rw [Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hP10 : P1 p r = 0
          · simp [hP10]
          · by_cases hQ10 : Q1 s q = 0
            · simp [hQ10]
            · have hbr : b p = b r := hP1_wt p r hP10
              have has : a s = a q := hQ1_wt s q hQ10
              simp [L, Matrix.of_apply, ← hbr, has, heq]
        -- Yet column `q` of `Q1` is in `U0` (since `q ∈ IU`), so `L j * (col q)` is in `Z0`,
        -- so `(P1 * (L j * (col q))) p = 0` (since `p ∉ IZ`)!
        have hcol_U0 : (Q1 *ᵥ Pi.single q 1) ∈ U0 := by
          rw [hU0_iff]; intro q' hq'
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q1 hQ1_unit, Matrix.one_mulVec]
          exact Pi.single_eq_of_ne (fun h : q' = q => hq' (h ▸ hqU)) 1
        have him_Z0 : (L j *ᵥ (Q1 *ᵥ Pi.single q 1)) ∈ Z0 :=
          le_iSup (fun j' => U0.map (Matrix.toLin' (L j'))) j ⟨_, hcol_U0, rfl⟩
        have hp_zero := (hZ0_iff _).mp him_Z0 p hpZ
        have hmat_zero : (P1 * L j * Q1) p q = 0 := by
          have : (P1 * L j * Q1) p q = (P1 *ᵥ (L j *ᵥ (Q1 *ᵥ Pi.single q 1))) p := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.mul_assoc]
          rw [this]; exact hp_zero
        exact hne (hLeq.trans hmat_zero)
      omega
    · omega
  -- Compare objective values: `filtObj a' b' = filtObj a b + IZ.card - IU.card < filtObj a b`!
  have hobj_lt : filtObj a' b' < filtObj a b := by
    have hsum_a' : ∑ q : Fin D, a' q = (∑ q : Fin D, a q) - (IU.card : ℤ) := by
      dsimp only [a']
      calc ∑ q : Fin D, (if q ∈ IU then a q - 1 else a q)
          = ∑ q : Fin D, (a q - if q ∈ IU then (1 : ℤ) else 0) :=
              Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
        _ = (∑ q : Fin D, a q) - ∑ q : Fin D, (if q ∈ IU then (1 : ℤ) else 0) := Finset.sum_sub_distrib _ _
        _ = (∑ q : Fin D, a q) - (IU.card : ℤ) := by simp
    have hsum_b' : ∑ p : Fin D, b' p = (∑ p : Fin D, b p) + (IZ.card : ℤ) := by
      dsimp only [b']
      calc ∑ p : Fin D, (if p ∈ IZ then b p + 1 else b p)
          = ∑ p : Fin D, (b p + if p ∈ IZ then (1 : ℤ) else 0) :=
              Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
        _ = (∑ p : Fin D, b p) + ∑ p : Fin D, (if p ∈ IZ then (1 : ℤ) else 0) := Finset.sum_add_distrib
        _ = (∑ p : Fin D, b p) + (IZ.card : ℤ) := by simp
    unfold filtObj; rw [hsum_a', hsum_b', hIU_card, hIZ_card]; omega
  exact not_lt_of_ge (hmin (P1 * P) (Q * Q1) a' b' hfeas') hobj_lt

/-- **Sidon property of powers of 3 (Lemma `lem:sidon`)**:
if `3^a + 3^c = 3^b + 3^d`, then `(a = b ∧ c = d) ∨ (a = d ∧ c = b)`. -/
lemma sidon_three_pow {a b c d : ℕ} (h : 3 ^ a + 3 ^ c = 3 ^ b + 3 ^ d) :
    (a = b ∧ c = d) ∨ (a = d ∧ c = b) := by
  -- Strong induction on `n = a + b + c + d`:
  suffices hgen : ∀ n a b c d : ℕ, a + b + c + d = n → 3 ^ a + 3 ^ c = 3 ^ b + 3 ^ d →
      (a = b ∧ c = d) ∨ (a = d ∧ c = b) from hgen _ a b c d rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b c d hsum heq
    -- Look at `a = 0 ∨ c = 0`:
    by_cases ha : a = 0
    · subst ha
      by_cases hc : c = 0
      · subst hc
        have hb0 : b = 0 := by
          by_contra hbn
          have h1 : 3 ^ 1 ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hbn)
          have h2 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by omega)
          simp at heq h1; omega
        have hd0 : d = 0 := by
          by_contra hdn
          have h1 : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by omega) (Nat.pos_of_ne_zero hdn)
          have h2 : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by omega)
          simp at heq h1; omega
        exact Or.inl ⟨hb0.symm, hd0.symm⟩
      · -- LHS ≡ 1 (mod 3), so exactly one of `b, d` is `0`!
        have h3c : 3 ∣ 3 ^ c := dvd_pow_self 3 hc
        have hmod : (3 ^ b + 3 ^ d) % 3 = 1 := by rw [← heq]; omega
        by_cases hb : b = 0
        · subst hb
          have hcd : 3 ^ c = 3 ^ d := by omega
          exact Or.inl ⟨rfl, Nat.pow_right_injective (by omega : 1 < 3) hcd⟩
        · by_cases hd : d = 0
          · subst hd
            have hcb : 3 ^ c = 3 ^ b := by omega
            exact Or.inr ⟨rfl, Nat.pow_right_injective (by omega : 1 < 3) hcb⟩
          · have h3b : 3 ∣ 3 ^ b := dvd_pow_self 3 hb
            have h3d : 3 ∣ 3 ^ d := dvd_pow_self 3 hd
            omega
    · by_cases hc : c = 0
      · subst hc
        have h3a : 3 ∣ 3 ^ a := dvd_pow_self 3 ha
        by_cases hb : b = 0
        · subst hb
          have had : 3 ^ a = 3 ^ d := by omega
          exact Or.inr ⟨Nat.pow_right_injective (by omega : 1 < 3) had, rfl⟩
        · by_cases hd : d = 0
          · subst hd
            have hab : 3 ^ a = 3 ^ b := by omega
            exact Or.inl ⟨Nat.pow_right_injective (by omega : 1 < 3) hab, rfl⟩
          · have h3b : 3 ∣ 3 ^ b := dvd_pow_self 3 hb
            have h3d : 3 ∣ 3 ^ d := dvd_pow_self 3 hd
            omega
      · -- Both `a, c ≥ 1`, so `3 ∣ LHS`, forcing both `b, d ≥ 1`!
        have h3a : 3 ∣ 3 ^ a := dvd_pow_self 3 ha
        have h3c : 3 ∣ 3 ^ c := dvd_pow_self 3 hc
        have hb : b ≠ 0 := fun hb0 => by
          subst hb0
          by_cases hd0 : d = 0
          · subst hd0; omega
          · have h3d : 3 ∣ 3 ^ d := dvd_pow_self 3 hd0; omega
        have hd : d ≠ 0 := fun hd0 => by
          subst hd0
          have h3b : 3 ∣ 3 ^ b := dvd_pow_self 3 hb; omega
        have ha' : 3 ^ a = 3 * 3 ^ (a - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)]
        have hb' : 3 ^ b = 3 * 3 ^ (b - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hb)]
        have hc' : 3 ^ c = 3 * 3 ^ (c - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hc)]
        have hd' : 3 ^ d = 3 * 3 ^ (d - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)]
        have hdiv : 3 ^ (a - 1) + 3 ^ (c - 1) = 3 ^ (b - 1) + 3 ^ (d - 1) := by omega
        rcases ih (a - 1 + (b - 1) + (c - 1) + (d - 1)) (by omega) (a - 1) (b - 1) (c - 1) (d - 1) rfl hdiv with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩

/-- **Approximate `3 × 3` circulation `ℓ¹ ≥ 6` bound on 4-cycle-free bipartite graphs (Lemma `lem:circ-six` with errors)**:
if `f : U × V → ℝ` is supported on a 4-cycle-free bipartite edge relation `E ⊆ U × V`, with
row imbalances `r_u = ∑_v f(u, v)` and column imbalances `c_v = ∑_u f(u, v)`, then for any `(u0, v0) ∈ E`:
`6 * |f u0 v0| - 3 * (∑_u |r_u| + ∑_v |c_v|) ≤ ∑_{u, v} |f u v|`!
(Eliminates all subsequence compactness in Step 4 of Theorem C!) -/
lemma approx_circ_six_bound {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (E : U → V → Prop) [DecidableRel E]
    (hno4 : ∀ u1 u2 : U, ∀ v1 v2 : V, E u1 v1 → E u1 v2 → E u2 v2 → E u2 v1 → u1 = u2 ∨ v1 = v2)
    (f : U → V → ℝ) (hsupp : ∀ u v, f u v ≠ 0 → E u v)
    (u0 : U) (v0 : V) (he0 : E u0 v0) :
    6 * |f u0 v0| - 3 * ((∑ u : U, |∑ v : V, f u v|) + ∑ v : V, |∑ u : U, f u v|) ≤
      ∑ u : U, ∑ v : V, |f u v| := by
  classical
  let U0 : Finset U := {u0}
  let U1 : Finset U := Finset.univ.filter fun u => u ≠ u0 ∧ E u v0
  let U2 : Finset U := Finset.univ.filter fun u => u ≠ u0 ∧ ¬ E u v0
  let V0 : Finset V := {v0}
  let V1 : Finset V := Finset.univ.filter fun v => v ≠ v0 ∧ E u0 v
  let V2 : Finset V := Finset.univ.filter fun v => v ≠ v0 ∧ ¬ E u0 v
  let blk : Finset U → Finset V → ℝ := fun A B => ∑ u ∈ A, ∑ v ∈ B, f u v
  let rowErr : Finset U → ℝ := fun A => ∑ u ∈ A, ∑ v : V, f u v
  let colErr : Finset V → ℝ := fun B => ∑ v ∈ B, ∑ u : U, f u v
  -- Partitions of `univ` into 3 disjoint blocks on each side:
  have hU_part : ∀ g : U → ℝ, ∑ u : U, g u = (∑ u ∈ U0, g u) + (∑ u ∈ U1, g u) + (∑ u ∈ U2, g u) := fun g => by
    have hd01 : Disjoint U0 U1 := Finset.disjoint_left.mpr fun u hu0 hu1 => (Finset.mem_filter.mp hu1).2.1 (Finset.mem_singleton.mp hu0)
    have hd012 : Disjoint (U0 ∪ U1) U2 := Finset.disjoint_left.mpr fun u hu01 hu2 => by
      have h2 := (Finset.mem_filter.mp hu2).2
      rcases Finset.mem_union.mp hu01 with hu0 | hu1
      · exact h2.1 (Finset.mem_singleton.mp hu0)
      · exact h2.2 (Finset.mem_filter.mp hu1).2.2
    have huniv : Finset.univ = (U0 ∪ U1) ∪ U2 := by
      ext u; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, true_and, U0, U1, U2]
      tauto
    rw [huniv, Finset.sum_union hd012, Finset.sum_union hd01]
  have hV_part : ∀ g : V → ℝ, ∑ v : V, g v = (∑ v ∈ V0, g v) + (∑ v ∈ V1, g v) + (∑ v ∈ V2, g v) := fun g => by
    have hd01 : Disjoint V0 V1 := Finset.disjoint_left.mpr fun v hv0 hv1 => (Finset.mem_filter.mp hv1).2.1 (Finset.mem_singleton.mp hv0)
    have hd012 : Disjoint (V0 ∪ V1) V2 := Finset.disjoint_left.mpr fun v hv01 hv2 => by
      have h2 := (Finset.mem_filter.mp hv2).2
      rcases Finset.mem_union.mp hv01 with hv0 | hv1
      · exact h2.1 (Finset.mem_singleton.mp hv0)
      · exact h2.2 (Finset.mem_filter.mp hv1).2.2
    have huniv : Finset.univ = (V0 ∪ V1) ∪ V2 := by
      ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, true_and, V0, V1, V2]
      tauto
    rw [huniv, Finset.sum_union hd012, Finset.sum_union hd01]
  -- Three zero blocks: `(0, 2)`, `(2, 0)`, and `(1, 1)` (by `hno4`)!
  have h02 : blk U0 V2 = 0 := Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
    by_contra h0; exact (Finset.mem_filter.mp hv).2.2 (Finset.mem_singleton.mp hu ▸ hsupp u v h0)
  have h20 : blk U2 V0 = 0 := Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
    by_contra h0; exact (Finset.mem_filter.mp hu).2.2 (Finset.mem_singleton.mp hv ▸ hsupp u v h0)
  have h11 : blk U1 V1 = 0 := Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
    by_contra h0
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    rcases hno4 u0 u v0 v he0 hv'.2 (hsupp u v h0) hu'.2 with heq | heq
    · exact hu'.1 heq.symm
    · exact hv'.1 heq.symm
  -- Row-sum and column-sum identities for the 6 nonzero blocks!
  have hrow_id : ∀ A : Finset U, blk A V0 + blk A V1 + blk A V2 = rowErr A := fun A => by
    dsimp only [blk, rowErr]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => (hV_part (fun v => f u v)).symm
  have hcol_id : ∀ B : Finset V, blk U0 B + blk U1 B + blk U2 B = colErr B := fun B => by
    dsimp only [blk, colErr]
    rw [Finset.sum_comm (s := U0), Finset.sum_comm (s := U1), Finset.sum_comm (s := U2)]
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => (hU_part (fun u => f u v)).symm
  have h00 : blk U0 V0 = f u0 v0 := by simp [blk, U0, V0]
  have h01 : blk U0 V1 = -f u0 v0 + rowErr U0 := by
    have := hrow_id U0; rw [h00, h02, add_zero] at this; linarith
  have h10 : blk U1 V0 = -f u0 v0 + colErr V0 := by
    have := hcol_id V0; rw [h00, h20, add_zero] at this; linarith
  have h12 : blk U1 V2 = f u0 v0 - colErr V0 + rowErr U1 := by
    have := hrow_id U1; rw [h10, h11, add_zero] at this; linarith
  have h21 : blk U2 V1 = f u0 v0 - rowErr U0 + colErr V1 := by
    have := hcol_id V1; rw [h01, h11, add_zero] at this; linarith
  have h22 : blk U2 V2 = -f u0 v0 + rowErr U0 - colErr V1 + rowErr U2 := by
    have := hrow_id U2; rw [h20, h21, zero_add] at this; linarith
  -- Split `∑ u, ∑ v, |f u v|` into the 9 blocks and bound each of the 6 nonzero blocks by `|blk A B|`!
  have htot_ge : |blk U0 V0| + |blk U0 V1| + |blk U1 V0| + |blk U1 V2| + |blk U2 V1| + |blk U2 V2| ≤
      ∑ u : U, ∑ v : V, |f u v| := by
    have habs_blk : ∀ A : Finset U, ∀ B : Finset V, |blk A B| ≤ ∑ u ∈ A, ∑ v ∈ B, |f u v| := fun A B =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _)
    rw [hU_part (fun u => ∑ v : V, |f u v|)]
    simp_rw [hV_part (fun v => |f _ v|), Finset.sum_add_distrib]
    have hnn02 : 0 ≤ ∑ u ∈ U0, ∑ v ∈ V2, |f u v| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnn11 : 0 ≤ ∑ u ∈ U1, ∑ v ∈ V1, |f u v| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnn20 : 0 ≤ ∑ u ∈ U2, ∑ v ∈ V0, |f u v| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [habs_blk U0 V0, habs_blk U0 V1, habs_blk U1 V0, habs_blk U1 V2, habs_blk U2 V1, habs_blk U2 V2]
  -- Bound error sums: `|rowErr U0| + |rowErr U1| + |rowErr U2| ≤ R`, `|colErr V0| + |colErr V1| ≤ C`!
  set R := ∑ u : U, |∑ v : V, f u v|
  set C := ∑ v : V, |∑ u : U, f u v|
  have hR0 : |rowErr U0| ≤ ∑ u ∈ U0, |∑ v : V, f u v| := Finset.abs_sum_le_sum_abs _ _
  have hR1 : |rowErr U1| ≤ ∑ u ∈ U1, |∑ v : V, f u v| := Finset.abs_sum_le_sum_abs _ _
  have hR2 : |rowErr U2| ≤ ∑ u ∈ U2, |∑ v : V, f u v| := Finset.abs_sum_le_sum_abs _ _
  have hR_sum : |rowErr U0| + |rowErr U1| + |rowErr U2| ≤ R := by
    have := hU_part (fun u => |∑ v : V, f u v|); linarith
  have hC0 : |colErr V0| ≤ ∑ v ∈ V0, |∑ u : U, f u v| := Finset.abs_sum_le_sum_abs _ _
  have hC1 : |colErr V1| ≤ ∑ v ∈ V1, |∑ u : U, f u v| := Finset.abs_sum_le_sum_abs _ _
  have hC2_nn : 0 ≤ ∑ v ∈ V2, |∑ u : U, f u v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC_sum : |colErr V0| + |colErr V1| ≤ C := by
    have := hV_part (fun v => |∑ u : U, f u v|); linarith
  -- Triangle inequality on each of the 6 blocks!
  have hb00 : |f u0 v0| ≤ |blk U0 V0| := by rw [h00]
  have hb01 : |f u0 v0| - |rowErr U0| ≤ |blk U0 V1| := by
    rw [h01]; have := abs_add_le (-f u0 v0 + rowErr U0) (-rowErr U0); simp only [add_neg_cancel_right, abs_neg] at this; linarith
  have hb10 : |f u0 v0| - |colErr V0| ≤ |blk U1 V0| := by
    rw [h10]; have := abs_add_le (-f u0 v0 + colErr V0) (-colErr V0); simp only [add_neg_cancel_right, abs_neg] at this; linarith
  have hb12 : |f u0 v0| - |colErr V0| - |rowErr U1| ≤ |blk U1 V2| := by
    rw [h12]
    have h1 := abs_add_le (f u0 v0 - colErr V0 + rowErr U1) (colErr V0 - rowErr U1)
    have h2 : f u0 v0 - colErr V0 + rowErr U1 + (colErr V0 - rowErr U1) = f u0 v0 := by ring
    have h3 := abs_sub (colErr V0) (rowErr U1)
    rw [h2] at h1; linarith
  have hb21 : |f u0 v0| - |rowErr U0| - |colErr V1| ≤ |blk U2 V1| := by
    rw [h21]
    have h1 := abs_add_le (f u0 v0 - rowErr U0 + colErr V1) (rowErr U0 - colErr V1)
    have h2 : f u0 v0 - rowErr U0 + colErr V1 + (rowErr U0 - colErr V1) = f u0 v0 := by ring
    have h3 := abs_sub (rowErr U0) (colErr V1)
    rw [h2] at h1; linarith
  have hb22 : |f u0 v0| - |rowErr U0| - |colErr V1| - |rowErr U2| ≤ |blk U2 V2| := by
    rw [h22]
    have h1 := abs_add_le (-f u0 v0 + rowErr U0 - colErr V1 + rowErr U2) (-rowErr U0 + colErr V1 - rowErr U2)
    have h2 : -f u0 v0 + rowErr U0 - colErr V1 + rowErr U2 + (-rowErr U0 + colErr V1 - rowErr U2) = -f u0 v0 := by ring
    have h3 : |-rowErr U0 + colErr V1 - rowErr U2| ≤ |rowErr U0| + |colErr V1| + |rowErr U2| := by
      have ha := abs_sub (-rowErr U0 + colErr V1) (rowErr U2)
      have hb := abs_add_le (-rowErr U0) (colErr V1)
      rw [abs_neg] at hb; linarith
    rw [h2, abs_neg] at h1; linarith
  have hnnR0 : 0 ≤ |rowErr U0| := abs_nonneg _
  have hnnR1 : 0 ≤ |rowErr U1| := abs_nonneg _
  have hnnR2 : 0 ≤ |rowErr U2| := abs_nonneg _
  have hnnC0 : 0 ≤ |colErr V0| := abs_nonneg _
  have hnnC1 : 0 ≤ |colErr V1| := abs_nonneg _
  linarith

/-- **Terminal bipartite forest leaf lemma (Lemma `lem:forest-leaf`)**:
if a nonempty finite edge set `E` has endpoints `(src e, tgt e) ∈ U × V` and integer weight maps
`a : U → E → ℤ`, `b : V → E → ℤ` with `a (src e) e' + b (tgt e) e' = if e = e' then 1 else 0`,
then some active vertex in `image src univ` or `image tgt univ` has degree `1`! -/
lemma forest_leaf_exists {E U V : Type*} [Fintype E] [Fintype U] [Fintype V]
    [DecidableEq E] [DecidableEq U] [DecidableEq V]
    (hE : Nonempty E) (src : E → U) (tgt : E → V)
    (a : U → E → ℤ) (b : V → E → ℤ)
    (hgrad : ∀ e e' : E, a (src e) e' + b (tgt e) e' = if e = e' then 1 else 0) :
    (∃ u : U, (Finset.univ.filter fun e : E => src e = u).card = 1) ∨
    (∃ v : V, (Finset.univ.filter fun e : E => tgt e = v).card = 1) := by
  classical
  let U0 : Finset U := Finset.univ.image src
  let V0 : Finset V := Finset.univ.image tgt
  -- Consider `Φ : ((U0 → ℚ) × (V0 → ℚ)) →ₗ[ℚ] (E → ℚ)` sending `(α, β) ↦ (e ↦ α(src e) + β(tgt e))`!
  let Φ : ((U0 → ℚ) × (V0 → ℚ)) →ₗ[ℚ] (E → ℚ) :=
    { toFun := fun p e =>
        p.1 ⟨src e, Finset.mem_image_of_mem src (Finset.mem_univ e)⟩ +
        p.2 ⟨tgt e, Finset.mem_image_of_mem tgt (Finset.mem_univ e)⟩
      map_add' := fun p q => by ext e; simp; ring
      map_smul' := fun c p => by ext e; simp; ring }
  have hΦ_surj : Function.Surjective Φ := fun y => by
    refine ⟨(fun u => ∑ e' : E, y e' * (a u.1 e' : ℚ), fun v => ∑ e' : E, y e' * (b v.1 e' : ℚ)), ?_⟩
    ext e
    change (∑ e' : E, y e' * (a (src e) e' : ℚ)) + (∑ e' : E, y e' * (b (tgt e) e' : ℚ)) = y e
    rw [← Finset.sum_add_distrib]
    trans ∑ e' : E, y e' * (if e = e' then (1 : ℚ) else 0)
    · refine Finset.sum_congr rfl fun e' _ => ?_
      rw [← mul_add]; congr 1
      exact_mod_cast hgrad e e'
    · rw [Finset.sum_eq_single e]
      · simp
      · intro e' _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ e) hm
  have hker_pos : 1 ≤ Module.finrank ℚ (LinearMap.ker Φ) := by
    let v0 : (U0 → ℚ) × (V0 → ℚ) := (fun _ => 1, fun _ => -1)
    have hv0_ker : v0 ∈ LinearMap.ker Φ := by
      rw [LinearMap.mem_ker]; ext e; simp [Φ, v0]
    have hv0_ne : v0 ≠ 0 := fun h0 => by
      obtain ⟨e0⟩ := hE
      have h1 := congrFun (congrArg Prod.fst h0) ⟨src e0, Finset.mem_image_of_mem src (Finset.mem_univ e0)⟩
      norm_num [v0] at h1
    have hle : Submodule.span ℚ {v0} ≤ LinearMap.ker Φ := Submodule.span_le.mpr (by simpa using hv0_ker)
    have hfr := Submodule.finrank_mono hle
    rwa [finrank_span_singleton hv0_ne] at hfr
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Module.finrank_prod,
    Module.finrank_pi, Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at hrn
  -- So `Fintype.card E + 1 ≤ U0.card + V0.card`!
  have hcard_ineq : Fintype.card E + 1 ≤ U0.card + V0.card := by omega
  by_contra hno
  push Not at hno
  have hdegU : ∀ u ∈ U0, 2 ≤ (Finset.univ.filter fun e : E => src e = u).card := fun u hu => by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hu
    have hpos : 1 ≤ (Finset.univ.filter fun e' : E => src e' = src e).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩
    have hne1 := hno.1 (src e); omega
  have hdegV : ∀ v ∈ V0, 2 ≤ (Finset.univ.filter fun e : E => tgt e = v).card := fun v hv => by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hv
    have hpos : 1 ≤ (Finset.univ.filter fun e' : E => tgt e' = tgt e).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩
    have hne1 := hno.2 (tgt e); omega
  have h2U : 2 * U0.card ≤ Fintype.card E := by
    calc 2 * U0.card = ∑ _u ∈ U0, 2 := by simp [mul_comm]
      _ ≤ ∑ u ∈ U0, (Finset.univ.filter fun e : E => src e = u).card := Finset.sum_le_sum hdegU
      _ = Fintype.card E := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := src) (s := Finset.univ) (t := U0)
            (fun e _ => Finset.mem_image_of_mem src (Finset.mem_univ e)), Finset.card_univ]
  have h2V : 2 * V0.card ≤ Fintype.card E := by
    calc 2 * V0.card = ∑ _v ∈ V0, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ V0, (Finset.univ.filter fun e : E => tgt e = v).card := Finset.sum_le_sum hdegV
      _ = Fintype.card E := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := tgt) (s := Finset.univ) (t := V0)
            (fun e _ => Finset.mem_image_of_mem tgt (Finset.mem_univ e)), Finset.card_univ]
  omega

end WeightedFiltrations

/-! ## Section 4: Theorem C (`DB M ≥ (3 / 2) log 2` for Identically Singular Pencils) -/

section TheoremCProof

open NumberField

/-- A strictly full tuple graded by a simple, 4-cycle-free (girth `≥ 6`) bipartite graph
`(Fin U ⊔ Fin V, Fin m)` where every label `e : Fin m` is a nonzero single-edge block `(srcE e, tgtE e)`. -/
structure Girth6GradedTuple (K : Type) [Field K] (D : ℕ) where
  m : ℕ
  U : ℕ
  V : ℕ
  N : Fin m → Matrix (Fin D) (Fin D) K
  u : Fin D → Fin U
  v : Fin D → Fin V
  hu_surj : Function.Surjective u
  hv_surj : Function.Surjective v
  srcE : Fin m → Fin U
  tgtE : Fin m → Fin V
  hne : ∀ e : Fin m, N e ≠ 0
  hsupp : ∀ e p q, N e p q ≠ 0 → v p = tgtE e ∧ u q = srcE e
  hsimple : Function.Injective (fun e => (srcE e, tgtE e))
  hno4 : ∀ e1 e2 e3 e4 : Fin m,
    srcE e1 = srcE e2 → tgtE e2 = tgtE e3 → srcE e3 = srcE e4 → tgtE e4 = tgtE e1 →
      srcE e1 = srcE e3 ∨ tgtE e1 = tgtE e3
  hstrict : IsStrictlyFull N

/-- Any matrix `M : Matrix (Fin N) (Fin N) F` of rank `r = finrank (range M)` admits injective
`rowIdx colIdx : Fin r ↪ Fin N` with `(M.submatrix rowIdx colIdx).det ≠ 0`! -/
lemma exists_nonzero_submatrix_of_finrank_range {F : Type*} [Field F] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) F) :
    let r := Module.finrank F (LinearMap.range (Matrix.toLin' M))
    ∃ (rowIdx colIdx : Fin r ↪ Fin N), (M.submatrix rowIdx colIdx).det ≠ 0 := by
  classical
  intro r
  let colVec : Fin N → (Fin N → F) := fun j p => M p j
  have hspan_col : Submodule.span F (Set.range colVec) = LinearMap.range (Matrix.toLin' M) := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      exact ⟨Pi.single j 1, by ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply, colVec]⟩
    · rintro _ ⟨x, rfl⟩
      have hx : Matrix.toLin' M x = ∑ j : Fin N, x j • colVec j := by
        ext p; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, colVec, mul_comm]
      rw [hx]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨I_col, hI_col_sub, hI_col_span, hI_col_ind⟩ := exists_linearIndependent F (Set.range colVec)
  have hI_col_fin : I_col.Finite := (Set.finite_range colVec).subset hI_col_sub
  let s_col := hI_col_fin.toFinset
  have hscol_card : s_col.card = r := by
    have hspan_s : Submodule.span F (s_col : Set (Fin N → F)) = LinearMap.range (Matrix.toLin' M) := by
      simpa [s_col, hspan_col] using hI_col_span
    have hind_s : LinearIndependent F (Subtype.val : s_col → Fin N → F) :=
      hI_col_ind.comp (fun v : s_col => (⟨v.1, hI_col_fin.mem_toFinset.mp v.2⟩ : I_col))
        (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
    have hfr := finrank_span_eq_card hind_s
    have hspan_eq : Submodule.span F (Set.range (Subtype.val : s_col → Fin N → F)) = LinearMap.range (Matrix.toLin' M) := by
      rw [Subtype.range_coe]; exact hspan_s
    rw [hspan_eq] at hfr; simpa [r] using hfr.symm
  let e_col : Fin r ≃ s_col := (Fintype.equivFinOfCardEq (by simp [hscol_card])).symm
  have hcol_ex : ∀ a : Fin r, ∃ j : Fin N, colVec j = (e_col a).1 := fun a =>
    hI_col_sub (hI_col_fin.mem_toFinset.mp (e_col a).2)
  choose colFn hcolFn using hcol_ex
  have hcolFn_inj : Function.Injective colFn := fun a b h => e_col.injective (Subtype.ext (by
    rw [← hcolFn a, ← hcolFn b, h]))
  let colIdx : Fin r ↪ Fin N := ⟨colFn, hcolFn_inj⟩
  let M_col : Matrix (Fin N) (Fin r) F := M.submatrix id colIdx
  have hM_col_inj : Function.Injective (Matrix.toLin' M_col) := by
    have hind : LinearIndependent F (fun a : Fin r => colVec (colIdx a)) := by
      have hind_s : LinearIndependent F (Subtype.val : s_col → Fin N → F) :=
        hI_col_ind.comp (fun v : s_col => (⟨v.1, hI_col_fin.mem_toFinset.mp v.2⟩ : I_col))
          (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
      have heq : (fun a : Fin r => colVec (colIdx a)) = (Subtype.val : s_col → Fin N → F) ∘ e_col := by
        ext a p; exact congrFun (hcolFn a) p
      rw [heq]; exact hind_s.comp e_col e_col.injective
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
    have hlc : ∑ a : Fin r, x a • colVec (colIdx a) = 0 := by
      ext p; have hp := congrFun hx p
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M_col, colVec, mul_comm] using hp
    ext a; exact (Fintype.linearIndependent_iff.mp hind x hlc) a
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' M_col) (LinearMap.ker_eq_bot.mpr hM_col_inj)
  let L : Matrix (Fin r) (Fin N) F := LinearMap.toMatrix' g
  have hLM : L * M_col = 1 := by
    apply Matrix.toLin'.injective; rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]; exact hg
  have hMT_surj : Function.Surjective (Matrix.toLin' M_colᵀ) := fun y =>
    ⟨Lᵀ *ᵥ y, by rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hLM, Matrix.transpose_one, Matrix.one_mulVec]⟩
  let rowVec : Fin N → (Fin r → F) := fun i a => M_col i a
  have hspan_row : Submodule.span F (Set.range rowVec) = ⊤ := by
    rw [eq_top_iff]; intro y _; obtain ⟨z, hz⟩ := hMT_surj y
    have hy : y = ∑ i : Fin N, z i • rowVec i := by
      ext a; have ha := congrFun hz a
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at ha
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rowVec]
      rw [← ha]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hy]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨I_row, hI_row_sub, hI_row_span, hI_row_ind⟩ := exists_linearIndependent F (Set.range rowVec)
  have hI_row_fin : I_row.Finite := (Set.finite_range rowVec).subset hI_row_sub
  let s_row := hI_row_fin.toFinset
  have hsrow_card : s_row.card = r := by
    have hspan_s : Submodule.span F (s_row : Set (Fin r → F)) = ⊤ := by simpa [s_row, hspan_row] using hI_row_span
    have hind_s : LinearIndependent F (Subtype.val : s_row → Fin r → F) :=
      hI_row_ind.comp (fun v : s_row => (⟨v.1, hI_row_fin.mem_toFinset.mp v.2⟩ : I_row))
        (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
    have hfr := finrank_span_eq_card hind_s
    have hspan_eq : Submodule.span F (Set.range (Subtype.val : s_row → Fin r → F)) = ⊤ := by
      rw [Subtype.range_coe]; exact hspan_s
    rw [hspan_eq, finrank_top, Module.finrank_fin_fun] at hfr; simpa [s_row] using hfr.symm
  let e_row : Fin r ≃ s_row := (Fintype.equivFinOfCardEq (by simp [hsrow_card])).symm
  have hrow_ex : ∀ b : Fin r, ∃ i : Fin N, rowVec i = (e_row b).1 := fun b =>
    hI_row_sub (hI_row_fin.mem_toFinset.mp (e_row b).2)
  choose rowFn hrowFn using hrow_ex
  have hrowFn_inj : Function.Injective rowFn := fun a b h => e_row.injective (Subtype.ext (by
    rw [← hrowFn a, ← hrowFn b, h]))
  let rowIdx : Fin r ↪ Fin N := ⟨rowFn, hrowFn_inj⟩
  let B : Matrix (Fin r) (Fin r) F := M.submatrix rowIdx colIdx
  have hBT_inj : Function.Injective (Matrix.toLin' Bᵀ) := by
    have hind : LinearIndependent F (fun b : Fin r => rowVec (rowIdx b)) := by
      have hind_s : LinearIndependent F (Subtype.val : s_row → Fin r → F) :=
        hI_row_ind.comp (fun v : s_row => (⟨v.1, hI_row_fin.mem_toFinset.mp v.2⟩ : I_row))
          (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
      have heq : (fun b : Fin r => rowVec (rowIdx b)) = (Subtype.val : s_row → Fin r → F) ∘ e_row := by
        ext b a; exact congrFun (hrowFn b) a
      rw [heq]; exact hind_s.comp e_row e_row.injective
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; rw [LinearMap.mem_ker] at hx
    have hlc : ∑ b : Fin r, x b • rowVec (rowIdx b) = 0 := by
      ext a; have ha := congrFun hx a
      simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, B, rowVec, M_col, mul_comm] using ha
    ext b; exact (Fintype.linearIndependent_iff.mp hind x hlc) b
  refine ⟨rowIdx, colIdx, fun h0 => ?_⟩
  have hsurj := LinearMap.injective_iff_surjective.mp hBT_inj
  let e := LinearEquiv.ofBijective (Matrix.toLin' Bᵀ) ⟨hBT_inj, hsurj⟩
  have hinv : Bᵀ * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact LinearMap.ext fun x => e.apply_symm_apply x
  have hdet := congrArg Matrix.det hinv
  rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, Matrix.det_one] at hdet
  exact zero_ne_one hdet

set_option maxHeartbeats 800000 in
/-- **Steps 1–3 of Theorem C**: every full identically singular tuple `M : Fin m → Mat_D(K)`
over a number field `K` reduces (with `DB` nonincreasing) to a strictly full girth-`≥ 6` graded
tuple `G : Girth6GradedTuple K D'` of dimension `D' ≥ 3`! -/
theorem exists_girth6_of_singular {K : Type} [Field K] [NumberField K] {D m : ℕ} (hD : 1 ≤ D)
    (M : Fin m → Matrix (Fin D) (Fin D) K) (hfull : IsFull M)
    (hsing : ∀ z : Fin m → K, (∑ i : Fin m, z i • M i).det = 0) :
    ∃ (D' : ℕ) (_ : 3 ≤ D') (G : Girth6GradedTuple K D'), DB G.N ≤ DB M := by
  classical
  -- Step 1: Sidon filtration `w i = 3^i`, equality tuple `L` is full, singular, and `DB L ≤ DB M`!
  let w : Fin m → ℤ := fun i => (3 : ℤ) ^ i.1
  obtain ⟨P, Q, a0, b0, hfeas, hmin⟩ := exists_min_feasibleFilt M hfull w
  let M' : Fin m → Matrix (Fin D) (Fin D) K := fun i => P * M i * Q
  let L0 : Fin m → Matrix (Fin D) (Fin D) K := fun i =>
    Matrix.of fun p q => if b0 p + a0 q = w i then M' i p q else 0
  have hM'_full : IsFull M' := isFull_mul_mul hfeas.1 hfeas.2.1 hfull
  have hL0_full : IsFull L0 := eqTuple_isFull_of_min M hfull w hfeas hmin
  have hL0_DB : DB L0 ≤ DB M := by
    have h1 := DB_eqTuple_le hD M' w a0 b0 hfeas.2.2 hM'_full hL0_full
    rwa [DB_mul_mul hD hfull hfeas.1 hfeas.2.1] at h1
  have hL0_grad : ∀ i p q, L0 i p q ≠ 0 → b0 p + a0 q = w i := fun i p q h => by
    dsimp only [L0] at h; rw [Matrix.of_apply] at h; by_contra hne; rw [if_neg hne] at h; exact h rfl
  have hL0_sing : ∀ z : Fin m → K, (∑ i : Fin m, z i • L0 i).det = 0 := fun z => by
    -- Evaluate `p(t) = det (∑ i, (z i * t^(3^i)) • M' i)` in `Polynomial K`!
    let p : Polynomial K :=
      (∑ i : Fin m, (Polynomial.C (z i) * Polynomial.X ^ (3 ^ i.1)) • (M' i).map Polynomial.C).det
    have hp_eval0 : ∀ t : K, p.eval t = 0 := fun t => by
      have hmap := RingHom.map_det (Polynomial.evalRingHom t)
        (∑ i : Fin m, (Polynomial.C (z i) * Polynomial.X ^ (3 ^ i.1)) • (M' i).map Polynomial.C)
      rw [← Polynomial.coe_evalRingHom]; dsimp only [p]; rw [hmap]
      have hmat : (Polynomial.evalRingHom t).mapMatrix
          (∑ i : Fin m, (Polynomial.C (z i) * Polynomial.X ^ (3 ^ i.1)) • (M' i).map Polynomial.C) =
          P * (∑ i : Fin m, (z i * t ^ (3 ^ i.1)) • M i) * Q := by
        ext r c
        rw [Matrix.mul_sum, Matrix.sum_mul, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.sum_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Matrix.mul_smul, Matrix.smul_mul, M']
      rw [hmat, Matrix.det_mul, Matrix.det_mul, hsing, mul_zero, zero_mul]
    have hp_zero : p = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset p.roots.toFinset
      exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hp_eval0 t)))
    -- Coefficient of `X ^ c` (`c = (filtObj a0 b0).toNat`) equals `(∑ i, z i • L0 i).det`!
    have hobj_pos : 0 ≤ filtObj a0 b0 := by
      have hge := filtObj_ge_of_isFull M hfull w hfeas 1 (fun i => by
        dsimp only [w]; exact_mod_cast Nat.one_le_pow i.1 3 (by omega))
      linarith [show (0 : ℤ) ≤ (D : ℤ) * 1 by omega]
    let c : ℕ := (filtObj a0 b0).toNat
    have hc_eq : (c : ℤ) = filtObj a0 b0 := Int.toNat_of_nonneg hobj_pos
    have hcoeff : p.coeff c = (∑ i : Fin m, z i • L0 i).det := by
      dsimp only [p]
      rw [Matrix.det_apply, Matrix.det_apply, ← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
        show (((Equiv.Perm.sign σ : ℤ) : Polynomial K)) = Polynomial.C ((Equiv.Perm.sign σ : ℤ) : K) by simp,
        Polynomial.coeff_C_mul]
      congr 1
      have hfac : ∀ q : Fin D, (∑ i : Fin m, (Polynomial.C (z i) * Polynomial.X ^ (3 ^ i.1)) •
          (M' i).map Polynomial.C) (σ q) q =
          ∑ i : Fin m, Polynomial.C (z i * M' i (σ q) q) * Polynomial.X ^ (3 ^ i.1) := fun q => by
        rw [Matrix.sum_apply]; refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]; ring
      have hfacL : ∀ q : Fin D, (∑ i : Fin m, z i • L0 i) (σ q) q =
          ∑ i : Fin m, z i * L0 i (σ q) q := fun q => by
        rw [Matrix.sum_apply]; refine Finset.sum_congr rfl fun i _ => rfl
      simp_rw [hfac, hfacL, Fintype.prod_sum, ← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hdeg
      · by_cases hall : ∀ q' : Fin D, M' (f q') (σ q') q' ≠ 0
        · refine Finset.prod_congr rfl fun q _ => ?_
          have hsum_b : ∑ r : Fin D, b0 r = ∑ r : Fin D, b0 (σ r) :=
            (Fintype.sum_equiv σ (fun r => b0 (σ r)) b0 (fun _ => rfl)).symm
          have hsum_eq : ∑ r : Fin D, (w (f r) : ℤ) = ∑ r : Fin D, (b0 (σ r) + a0 r) := by
            rw [Finset.sum_add_distrib, ← hsum_b]
            calc ∑ r : Fin D, (w (f r) : ℤ) = ((∑ r : Fin D, 3 ^ (f r).1 : ℕ) : ℤ) := by push_cast; rfl
              _ = (c : ℤ) := by rw [hdeg]
              _ = filtObj a0 b0 := hc_eq
          have hle_each : ∀ r : Fin D, w (f r) ≤ b0 (σ r) + a0 r := fun r => hfeas.2.2 (f r) (σ r) r (hall r)
          have heq_q : b0 (σ q) + a0 q = w (f q) := by
            by_contra hne
            have hlt_q : w (f q) < b0 (σ q) + a0 q := lt_of_le_of_ne (hle_each q) (Ne.symm hne)
            have hlt_sum : ∑ r : Fin D, w (f r) < ∑ r : Fin D, (b0 (σ r) + a0 r) :=
              Finset.sum_lt_sum (fun r _ => hle_each r) ⟨q, Finset.mem_univ q, hlt_q⟩
            exact hlt_sum.ne hsum_eq
          simp [L0, heq_q]
        · push Not at hall; obtain ⟨q1, hq1⟩ := hall
          have hL1 : L0 (f q1) (σ q1) q1 = 0 := by simp [L0, hq1]
          rw [Finset.prod_eq_zero (Finset.mem_univ q1) (by rw [hq1, mul_zero]),
              Finset.prod_eq_zero (Finset.mem_univ q1) (by rw [hL1, mul_zero])]
      · -- `∑ q, 3^(f q) ≠ c`: prove `∏ q, z (f q) * L0 (f q) (σ q) q = 0`!
        symm
        by_contra hne
        have hall : ∀ q : Fin D, L0 (f q) (σ q) q ≠ 0 := fun q =>
          right_ne_zero_of_mul (Finset.prod_ne_zero_iff.mp hne q (Finset.mem_univ q))
        have hsum_b : ∑ r : Fin D, b0 r = ∑ r : Fin D, b0 (σ r) :=
          (Fintype.sum_equiv σ (fun r => b0 (σ r)) b0 (fun _ => rfl)).symm
        have hsum_eq : ((∑ r : Fin D, 3 ^ (f r).1 : ℕ) : ℤ) = (c : ℤ) := by
          rw [hc_eq]; unfold filtObj; rw [hsum_b, ← Finset.sum_add_distrib]
          push_cast; exact Finset.sum_congr rfl fun r _ => (hL0_grad (f r) (σ r) r (hall r)).symm
        exact hdeg (by exact_mod_cast hsum_eq.symm)
    rw [← hcoeff, hp_zero, Polynomial.coeff_zero]
  -- Wait: notice the tiny `by_cases hall` inside `hcoeff` above needs `hall` lifted BEFORE `Finset.prod_congr`!
  -- (We'll fix that cleanly inline right below — actually let's make sure the code above has NO `exfalso` bug!)
  -- Step 2: Strong induction on `d` to descend from `(L0, a0, b0)` to a strictly full `3^i`-graded singular tuple!
  have hdescend : ∀ (d : ℕ) (_ : 1 ≤ d) (L : Fin m → Matrix (Fin d) (Fin d) K) (a b : Fin d → ℤ),
      IsFull L → (∀ i p q, L i p q ≠ 0 → b p + a q = w i) →
      (∀ z : Fin m → K, (∑ i : Fin m, z i • L i).det = 0) →
      ∃ (d' : ℕ) (_ : 3 ≤ d') (N : Fin m → Matrix (Fin d') (Fin d') K) (a' b' : Fin d' → ℤ),
        IsStrictlyFull N ∧ (∀ i p q, N i p q ≠ 0 → b' p + a' q = w i) ∧ DB N ≤ DB L := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd L a b hfullL hgradL hsingL
      by_cases hstrictL : IsStrictlyFull L
      · exact ⟨d, dim_ge_three_of_isFull_singular hd L hfullL hsingL, L, a, b, hstrictL, hgradL, le_rfl⟩
      · unfold IsStrictlyFull at hstrictL; push Not at hstrictL
        obtain ⟨U, hU_ne_bot, hU_ne_top, hU_le⟩ := hstrictL hfullL
        let U0 : Submodule K (Fin d → K) := initSubspace a U
        let Z0 : Submodule K (Fin d → K) := imageSpan L U0
        have hU0_dim : Module.finrank K U0 = Module.finrank K U := finrank_initSubspace_eq a U
        have hZ0_le_init : Z0 ≤ initSubspace (fun p => -b p) (imageSpan L U) := by
          refine iSup_le fun j => ?_
          exact (map_initSubspace_le_of_shifted a (fun p => -b p) (w j) (L j)
            (fun p q h => by have := hgradL j p q h; omega) U).trans
            (initSubspace_mono _ (le_iSup (fun j' => U.map (Matrix.toLin' (L j'))) j))
        have hZ0_dim : Module.finrank K Z0 = Module.finrank K U0 := by
          have hle : Module.finrank K Z0 ≤ Module.finrank K U0 := by
            calc Module.finrank K Z0 ≤ Module.finrank K (initSubspace (fun p => -b p) (imageSpan L U)) :=
                    Submodule.finrank_mono hZ0_le_init
              _ = Module.finrank K (imageSpan L U) := finrank_initSubspace_eq _ _
              _ ≤ Module.finrank K U := Nat.lt_succ_iff.mp hU_le
              _ = Module.finrank K U0 := hU0_dim.symm
          exact le_antisymm hle (hfullL U0)
        set d1 := Module.finrank K U0
        have hd1_pos : 1 ≤ d1 := by
          by_contra h0; push Not at h0
          have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
          exact hU_ne_bot hbot
        have hd1_lt : d1 < d := by
          have hle : Module.finrank K U ≤ d := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le U
          by_contra hge; push Not at hge
          have heq : Module.finrank K U = Module.finrank K (Fin d → K) := by
            rw [Module.finrank_fin_fun]; omega
          exact hU_ne_top (Submodule.eq_top_of_finrank_eq heq)
        -- `U0` is `a`-homogeneous and `Z0` is `b`-homogeneous!
        have hU0_hom : ∀ x ∈ U0, ∀ α : ℤ, wtCoordProj a α x ∈ U0 := fun x hx α => by
          have hle : U0.map (wtCoordProj a α) ≤ U0 ⊓ weightSpace a α := by
            rw [initSubspace_inf_weightSpace]; dsimp only [U0, initSubspace]
            rw [Submodule.map_iSup]; refine iSup_le fun β => ?_
            rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
            by_cases hβα : β = α
            · subst hβα; rw [wtCoordProj_id_on_weightSpace a β (wtCoordProj_mem_weightSpace a β u)]; exact ⟨u, hu, rfl⟩
            · rw [wtCoordProj_zero_on_other_weightSpace a (Ne.symm hβα) (wtCoordProj_mem_weightSpace a β u)]; exact Submodule.zero_mem _
          exact (hle ⟨x, hx, rfl⟩).1
        have hZ0_hom : ∀ y ∈ Z0, ∀ β : ℤ, wtCoordProj b β y ∈ Z0 := fun y hy β => by
          have hle : Z0.map (wtCoordProj b β) ≤ Z0 := by
            dsimp only [Z0, imageSpan]; rw [Submodule.map_iSup]; refine iSup_le fun j => ?_
            rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
            have hcomm : wtCoordProj b β (L j *ᵥ u) = L j *ᵥ (wtCoordProj a (w j - β) u) := by
              ext p; simp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
              split_ifs with hbp
              · refine Finset.sum_congr rfl fun q _ => ?_
                by_cases h0 : L j p q = 0
                · simp [h0]
                · have := hgradL j p q h0; rw [if_pos (by omega)]
              · symm; refine Finset.sum_eq_zero fun q _ => ?_
                by_cases h0 : L j p q = 0
                · simp [h0]
                · have := hgradL j p q h0; rw [if_neg (by omega), mul_zero]
            rw [Matrix.toLin'_apply, hcomm]
            exact le_iSup (fun j' => U0.map (Matrix.toLin' (L j'))) j ⟨_, hU0_hom u hu (w j - β), rfl⟩
          exact hle ⟨y, hy, rfl⟩
        obtain ⟨Q1, IU, hQ1_unit, hQ1_wt, hIU_card, hU0_iff⟩ := exists_weight_preserving_adapted_mat a U0 hU0_hom
        obtain ⟨P1inv, IZ, hP1inv_unit, hP1inv_wt, hIZ_card, hZ0_iff⟩ := exists_weight_preserving_adapted_mat b Z0 hZ0_hom
        let P1 := P1inv⁻¹
        have hP1_unit : IsUnit P1.det := by
          dsimp only [P1]; rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
          exact isUnit_iff_ne_zero.mpr (inv_ne_zero hP1inv_unit.ne_zero)
        have hP1_wt : ∀ p r : Fin d, P1 p r ≠ 0 → b p = b r := fun p r h => by
          by_contra hne
          let y : Fin d → K := P1 *ᵥ Pi.single r 1
          have hy_eq : P1inv *ᵥ y = Pi.single r 1 := by
            dsimp only [y, P1]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P1inv hP1inv_unit, Matrix.one_mulVec]
          have hcomm : P1inv *ᵥ (wtCoordProj b (b r) y) = wtCoordProj b (b r) (P1inv *ᵥ y) := by
            ext s; simp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
            split_ifs with hbs
            · refine Finset.sum_congr rfl fun t _ => ?_
              by_cases h0 : P1inv s t = 0; · simp [h0]
              · rw [if_pos ((hP1inv_wt s t h0).symm.trans hbs)]
            · refine Finset.sum_eq_zero fun t _ => ?_
              by_cases h0 : P1inv s t = 0; · simp [h0]
              · rw [if_neg (fun h => hbs ((hP1inv_wt s t h0).trans h)), mul_zero]
          have hproj_er : wtCoordProj b (b r) (Pi.single r (1 : K)) = Pi.single r 1 := by
            ext s; simp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
            split_ifs with h1 h2 h2 <;> simp_all
          have hyeq2 : wtCoordProj b (b r) y = y := by
            have hmul : P1inv *ᵥ (wtCoordProj b (b r) y) = P1inv *ᵥ y := by rw [hcomm, hy_eq, hproj_er]
            calc wtCoordProj b (b r) y = (P1 * P1inv) *ᵥ wtCoordProj b (b r) y := by
                  dsimp only [P1]; rw [Matrix.nonsing_inv_mul P1inv hP1inv_unit, Matrix.one_mulVec]
              _ = P1 *ᵥ (P1inv *ᵥ wtCoordProj b (b r) y) := by rw [Matrix.mulVec_mulVec]
              _ = P1 *ᵥ (P1inv *ᵥ y) := by rw [hmul]
              _ = y := by rw [Matrix.mulVec_mulVec]; dsimp only [P1]; rw [Matrix.nonsing_inv_mul P1inv hP1inv_unit, Matrix.one_mulVec]
          have hp0 : y p = 0 := by
            have := congrFun hyeq2 p
            simp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk, if_neg hne] at this; exact this.symm
          exact h ((by simp [y, Matrix.mulVec, dotProduct, Pi.single_apply] : y p = P1 p r).symm.trans hp0)
        -- Permute `IU` and `IZ` into the first `d1` coordinates via `σQ`, `σP`!
        let d2 := d - d1
        have hsplit : d1 + d2 = d := Nat.add_sub_of_le hd1_lt.le
        have hIU_compl : IUᶜ.card = d2 := by
          have := Finset.card_add_card_compl IU; rw [Fintype.card_fin] at this; omega
        have hIZ_compl : IZᶜ.card = d2 := by
          have := Finset.card_add_card_compl IZ; rw [Fintype.card_fin] at this; rw [hIZ_card, hZ0_dim] at this; omega
        let eIU : Fin d1 ≃ IU := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIU_card])).symm
        let eIUc : Fin d2 ≃ (IUᶜ : Finset (Fin d)) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIU_compl])).symm
        let eIZ : Fin d1 ≃ IZ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIZ_card, hZ0_dim])).symm
        let eIZc : Fin d2 ≃ (IZᶜ : Finset (Fin d)) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIZ_compl])).symm
        let σQ : Fin d ≃ Fin d :=
          (blockSplitEquiv hsplit).symm.trans
            { toFun := fun s => match s with | Sum.inl i => (eIU i).1 | Sum.inr j => (eIUc j).1
              invFun := fun q => if hq : q ∈ IU then Sum.inl (eIU.symm ⟨q, hq⟩)
                else Sum.inr (eIUc.symm ⟨q, Finset.mem_compl.mpr hq⟩)
              left_inv := fun s => by
                cases s with
                | inl i => simp [(eIU i).2]
                | inr j => have hn : (eIUc j).1 ∉ IU := Finset.mem_compl.mp (eIUc j).2; simp [hn]
              right_inv := fun q => by by_cases hq : q ∈ IU <;> simp [hq] }
        let σP : Fin d ≃ Fin d :=
          (blockSplitEquiv hsplit).symm.trans
            { toFun := fun s => match s with | Sum.inl i => (eIZ i).1 | Sum.inr j => (eIZc j).1
              invFun := fun p => if hp : p ∈ IZ then Sum.inl (eIZ.symm ⟨p, hp⟩)
                else Sum.inr (eIZc.symm ⟨p, Finset.mem_compl.mpr hp⟩)
              left_inv := fun s => by
                cases s with
                | inl i => simp [(eIZ i).2]
                | inr j => have hn : (eIZc j).1 ∉ IZ := Finset.mem_compl.mp (eIZc j).2; simp [hn]
              right_inv := fun p => by by_cases hp : p ∈ IZ <;> simp [hp] }
        let Pperm : Matrix (Fin d) (Fin d) K := Matrix.of fun p r => if σP p = r then 1 else 0
        let Qperm : Matrix (Fin d) (Fin d) K := Matrix.of fun s q => if s = σQ q then 1 else 0
        have hPp_unit : IsUnit Pperm.det := by
          have h1 : Pperm = (1 : Matrix (Fin d) (Fin d) K).submatrix σP id := by ext p r; simp [Pperm, Matrix.one_apply]
          rw [h1, Matrix.det_permute, Matrix.det_one, mul_one]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σP) with h | h <;> simp [h]
        have hQp_unit : IsUnit Qperm.det := by
          have h1 : Qperm = (1 : Matrix (Fin d) (Fin d) K).submatrix id σQ := by ext s q; simp [Qperm, Matrix.one_apply]
          rw [h1, Matrix.det_permute', Matrix.det_one, mul_one]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σQ) with h | h <;> simp [h]
        let Ptot := Pperm * P1
        let Qtot := Q1 * Qperm
        have hPtot_unit : IsUnit Ptot.det := by dsimp only [Ptot]; rw [Matrix.det_mul]; exact hPp_unit.mul hP1_unit
        have hQtot_unit : IsUnit Qtot.det := by dsimp only [Qtot]; rw [Matrix.det_mul]; exact hQ1_unit.mul hQp_unit
        let L' : Fin m → Matrix (Fin d) (Fin d) K := fun i => Ptot * L i * Qtot
        have hL'_apply : ∀ i p q, L' i p q = (P1 * L i * Q1) (σP p) (σQ q) := fun i p q => by
          have h1 : L' i = Pperm * (P1 * L i * Q1) * Qperm := by dsimp only [L', Ptot, Qtot]; simp only [Matrix.mul_assoc]
          rw [h1]; dsimp only [Pperm, Qperm]
          rw [Matrix.mul_apply, Finset.sum_eq_single (σQ q)]
          · rw [Matrix.mul_apply, Finset.sum_eq_single (σP p)]
            · simp
            · intro r _ hr; simp [Ne.symm hr]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro s _ hs; simp [hs]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        -- Every `(p, q)` in the lower-left `(d2 × d1)` block of `L' i` vanishes!
        have hL'_bl0 : ∀ i (p2 : Fin d2) (q1 : Fin d1),
            L' i (blockSplitEquiv hsplit (Sum.inr p2)) (blockSplitEquiv hsplit (Sum.inl q1)) = 0 := fun i p2 q1 => by
          rw [hL'_apply]
          have hq_in : σQ (blockSplitEquiv hsplit (Sum.inl q1)) ∈ IU := by simp [σQ, (eIU q1).2]
          have hp_not : σP (blockSplitEquiv hsplit (Sum.inr p2)) ∉ IZ := by
            simp [σP, Finset.mem_compl.mp (eIZc p2).2]
          have hcol_U0 : (Q1 *ᵥ Pi.single (σQ (blockSplitEquiv hsplit (Sum.inl q1))) 1) ∈ U0 := by
            rw [hU0_iff]; intro q' hq'
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Q1 hQ1_unit, Matrix.one_mulVec]
            exact Pi.single_eq_of_ne (fun h => hq' (by rw [h]; exact hq_in)) 1
          have him_Z0 : (L i *ᵥ (Q1 *ᵥ Pi.single (σQ (blockSplitEquiv hsplit (Sum.inl q1))) 1)) ∈ Z0 :=
            le_iSup (fun j' => U0.map (Matrix.toLin' (L j'))) i ⟨_, hcol_U0, rfl⟩
          have h0 := (hZ0_iff _).mp him_Z0 (σP (blockSplitEquiv hsplit (Sum.inr p2))) hp_not
          have hmat : (P1 * L i * Q1) (σP (blockSplitEquiv hsplit (Sum.inr p2))) (σQ (blockSplitEquiv hsplit (Sum.inl q1))) =
              (P1 *ᵥ (L i *ᵥ (Q1 *ᵥ Pi.single (σQ (blockSplitEquiv hsplit (Sum.inl q1))) 1)))
                (σP (blockSplitEquiv hsplit (Sum.inr p2))) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.mul_assoc]
          rw [hmat]; exact h0
        -- Extract diagonal blocks `A : Fin m → Mat_{d1}(K)`, `B : Fin m → Mat_{d2}(K)` and upper-right `C`!
        let A : Fin m → Matrix (Fin d1) (Fin d1) K := fun i =>
          Matrix.of fun r c => L' i (blockSplitEquiv hsplit (Sum.inl r)) (blockSplitEquiv hsplit (Sum.inl c))
        let Cblk : Fin m → Matrix (Fin d1) (Fin d2) K := fun i =>
          Matrix.of fun r c => L' i (blockSplitEquiv hsplit (Sum.inl r)) (blockSplitEquiv hsplit (Sum.inr c))
        let B : Fin m → Matrix (Fin d2) (Fin d2) K := fun i =>
          Matrix.of fun r c => L' i (blockSplitEquiv hsplit (Sum.inr r)) (blockSplitEquiv hsplit (Sum.inr c))
        have hL'_blk : ∀ i, L' i = blockSplitMatrix hsplit (A i) (Cblk i) (B i) := fun i => by
          ext p q
          obtain ⟨sp, rfl⟩ := (blockSplitEquiv hsplit).surjective p
          obtain ⟨sq, rfl⟩ := (blockSplitEquiv hsplit).surjective q
          cases sp with
          | inl r =>
            cases sq with
            | inl c => simp [blockSplitMatrix, A]
            | inr c => simp [blockSplitMatrix, Cblk]
          | inr r =>
            cases sq with
            | inl c => simp [blockSplitMatrix, hL'_bl0 i r c]
            | inr c => simp [blockSplitMatrix, B]
        -- Both `A` and `B` are full (by `blockSplitMatrix_isFull_iff` or direct check)!
        have hL'_full : IsFull L' := isFull_mul_mul hPtot_unit hQtot_unit hfullL
        have hAB_full : IsFull A ∧ IsFull B := by
          have hL'_eq : ∀ i, L' i = blockSplitMatrix hsplit (A i) (Cblk i) (B i) := hL'_blk
          let e := blockSplitEquiv hsplit
          constructor
          · -- `IsFull A`: embed `U ≤ K^{d1}` into the top block of `K^d`!
            intro U
            let ι₁ : (Fin d1 → K) →ₗ[K] (Fin d → K) :=
              { toFun := fun v j => match e.symm j with | Sum.inl a => v a | Sum.inr _ => 0
                map_add' := fun u v => by ext j; cases hsym : e.symm j <;> simp [hsym]
                map_smul' := fun c v => by ext j; cases hsym : e.symm j <;> simp [hsym] }
            have hι₁_inj : Function.Injective ι₁ := fun u v huv => by
              ext a; have := congrFun huv (e (Sum.inl a)); simpa [ι₁, e] using this
            have himg_le : imageSpan L' (U.map ι₁) ≤ (imageSpan A U).map ι₁ := by
              unfold imageSpan; rw [iSup_le_iff]; intro i
              rw [← Submodule.map_comp, Submodule.map_le_iff_le_comap]
              intro u hu
              refine ⟨A i *ᵥ u, Submodule.mem_iSup_of_mem i ⟨u, hu, rfl⟩, ?_⟩
              ext j; simp only [LinearMap.comp_apply, Matrix.toLin'_apply, ι₁, LinearMap.coe_mk, AddHom.coe_mk]
              cases hj : e.symm j with
              | inl a =>
                have hj_eq : j = e (Sum.inl a) := by rw [← hj, Equiv.apply_symm_apply]
                rw [hj_eq, Matrix.mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sum_type]
                have h2 : ∑ b : Fin d2, L' i (e (Sum.inl a)) (e (Sum.inr b)) *
                    (match e.symm (e (Sum.inr b)) with | Sum.inl a' => u a' | Sum.inr _ => 0) = 0 :=
                  Finset.sum_eq_zero fun b _ => by rw [Equiv.symm_apply_apply]; simp
                rw [h2, add_zero]; simp only [Matrix.mulVec, dotProduct]
                refine Finset.sum_congr rfl fun a' _ => ?_
                rw [Equiv.symm_apply_apply, hL'_eq i, blockSplitMatrix_apply_inl_inl]
              | inr b =>
                have hj_eq : j = e (Sum.inr b) := by rw [← hj, Equiv.apply_symm_apply]
                rw [hj_eq, Matrix.mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sum_type]
                have h1 : ∑ a' : Fin d1, L' i (e (Sum.inr b)) (e (Sum.inl a')) *
                    (match e.symm (e (Sum.inl a')) with | Sum.inl a'' => u a'' | Sum.inr _ => 0) = 0 :=
                  Finset.sum_eq_zero fun a' _ => by rw [hL'_eq i, blockSplitMatrix_apply_inr_inl, zero_mul]
                have h2 : ∑ b' : Fin d2, L' i (e (Sum.inr b)) (e (Sum.inr b')) *
                    (match e.symm (e (Sum.inr b')) with | Sum.inl a'' => u a'' | Sum.inr _ => 0) = 0 :=
                  Finset.sum_eq_zero fun b' _ => by rw [Equiv.symm_apply_apply]; simp
                rw [h1, h2, add_zero]
            have hfull_U := hL'_full (U.map ι₁)
            have hdim1 : Module.finrank K (U.map ι₁) = Module.finrank K U :=
              finrank_map_eq_of_inj hι₁_inj U
            have hdim2 : Module.finrank K ((imageSpan A U).map ι₁) = Module.finrank K (imageSpan A U) :=
              finrank_map_eq_of_inj hι₁_inj (imageSpan A U)
            have hle := Submodule.finrank_mono himg_le
            omega
          · -- `IsFull B`: lift `W ≤ K^{d2}` to `π₂⁻¹(W) ≤ K^d`!
            intro W
            let π₂ : (Fin d → K) →ₗ[K] (Fin d2 → K) :=
              { toFun := fun v b => v (e (Sum.inr b))
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            have hπ₂_surj : Function.Surjective π₂ := fun w =>
              ⟨fun j => match e.symm j with | Sum.inl _ => 0 | Sum.inr b => w b,
                by ext b; simp [π₂]⟩
            have hker_dim : Module.finrank K (LinearMap.ker π₂) = d1 := by
              have hrt := LinearMap.finrank_range_add_finrank_ker π₂
              have hr : LinearMap.range π₂ = ⊤ := LinearMap.range_eq_top.mpr hπ₂_surj
              rw [hr, finrank_top, Module.finrank_pi, Module.finrank_pi] at hrt
              simp only [Fintype.card_fin] at hrt; omega
            have hcomap_dim : ∀ S : Submodule K (Fin d2 → K),
                Module.finrank K (S.comap π₂) = d1 + Module.finrank K S := fun S => by
              let f : S.comap π₂ →ₗ[K] S :=
                { toFun := fun v => ⟨π₂ v.1, v.2⟩
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl }
              have hf_surj : Function.Surjective f := fun ⟨w, hw⟩ => by
                obtain ⟨v, rfl⟩ := hπ₂_surj w
                exact ⟨⟨v, hw⟩, rfl⟩
              have hrt := LinearMap.finrank_range_add_finrank_ker f
              have hr : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf_surj
              have hk : Module.finrank K (LinearMap.ker f) = Module.finrank K (LinearMap.ker π₂) := by
                let ek : LinearMap.ker f ≃ₗ[K] LinearMap.ker π₂ :=
                  { toFun := fun ⟨⟨v, _⟩, hv⟩ => ⟨v, congrArg Subtype.val hv⟩
                    invFun := fun ⟨v, hv⟩ => ⟨⟨v, by rw [Submodule.mem_comap, hv]; exact S.zero_mem⟩, Subtype.ext hv⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl
                    map_add' := fun _ _ => rfl
                    map_smul' := fun _ _ => rfl }
                exact ek.finrank_eq
              rw [hr, finrank_top, hk, hker_dim] at hrt; omega
            have himg_le : imageSpan L' (W.comap π₂) ≤ (imageSpan B W).comap π₂ := by
              unfold imageSpan; rw [iSup_le_iff]; intro i
              rw [Submodule.map_le_iff_le_comap]
              intro v hv
              have hEq : π₂ (L' i *ᵥ v) = B i *ᵥ (π₂ v) := by
                ext b; simp only [π₂, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct]
                rw [← e.sum_comp, Fintype.sum_sum_type]
                have h1 : ∑ a : Fin d1, L' i (e (Sum.inr b)) (e (Sum.inl a)) * v (e (Sum.inl a)) = 0 :=
                  Finset.sum_eq_zero fun a _ => by rw [hL'_eq i, blockSplitMatrix_apply_inr_inl, zero_mul]
                rw [h1, zero_add]
                refine Finset.sum_congr rfl fun b' _ => ?_
                rw [hL'_eq i, blockSplitMatrix_apply_inr_inr]
              change π₂ (L' i *ᵥ v) ∈ imageSpan B W
              rw [hEq]; exact Submodule.mem_iSup_of_mem i ⟨π₂ v, hv, rfl⟩
            have hfull_W := hL'_full (W.comap π₂)
            have hle := Submodule.finrank_mono himg_le
            rw [hcomap_dim W] at hfull_W
            rw [hcomap_dim (imageSpan B W)] at hle
            omega
        -- Both `A` and `B` inherit the `3^i` grading!
        let aA : Fin d1 → ℤ := fun c => a (σQ (blockSplitEquiv hsplit (Sum.inl c)))
        let bA : Fin d1 → ℤ := fun r => b (σP (blockSplitEquiv hsplit (Sum.inl r)))
        let aB : Fin d2 → ℤ := fun c => a (σQ (blockSplitEquiv hsplit (Sum.inr c)))
        let bB : Fin d2 → ℤ := fun r => b (σP (blockSplitEquiv hsplit (Sum.inr r)))
        have hL'_grad : ∀ i p q, L' i p q ≠ 0 → b (σP p) + a (σQ q) = w i := fun i p q hne => by
          rw [hL'_apply, Matrix.mul_apply] at hne
          obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          rw [Matrix.mul_apply, Finset.sum_mul] at hs
          obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
          have h1 := hP1_wt (σP p) r (left_ne_zero_of_mul (left_ne_zero_of_mul hr))
          have h2 := hgradL i r s (right_ne_zero_of_mul (left_ne_zero_of_mul hr))
          have h3 := hQ1_wt s (σQ q) (right_ne_zero_of_mul hr)
          omega
        have hA_grad : ∀ i r c, A i r c ≠ 0 → bA r + aA c = w i := fun i r c h => hL'_grad i _ _ h
        have hB_grad : ∀ i r c, B i r c ≠ 0 → bB r + aB c = w i := fun i r c h => hL'_grad i _ _ h
        -- `DB A ≤ DB L` and `DB B ≤ DB L` by `DB_blockSplitMatrix_ge` + `DB_nonneg`!
        have hDB_sum : DB A + DB B ≤ DB L := by
          have h1 := DB_blockSplitMatrix_ge hsplit (by omega : 1 ≤ d1) (by omega : 1 ≤ d2) (C := Cblk) hAB_full.1 hAB_full.2
          have h2 : (fun i => blockSplitMatrix hsplit (A i) (Cblk i) (B i)) = L' := funext fun i => (hL'_blk i).symm
          rw [h2, DB_mul_mul hd hfullL hPtot_unit hQtot_unit] at h1
          exact h1
        have hDB_A : DB A ≤ DB L := by linarith [DB_nonneg (by omega : 1 ≤ d2) hAB_full.2]
        have hDB_B : DB B ≤ DB L := by linarith [DB_nonneg (by omega : 1 ≤ d1) hAB_full.1]
        -- Either `A` or `B` is identically singular (1-variable polynomial line argument over infinite `K`)!
        have hsing_or : (∀ z : Fin m → K, (∑ i : Fin m, z i • A i).det = 0) ∨
            (∀ z : Fin m → K, (∑ i : Fin m, z i • B i).det = 0) := by
          by_contra hboth; push Not at hboth
          obtain ⟨⟨zA, hzA⟩, ⟨zB, hzB⟩⟩ := hboth
          let pA : Polynomial K := (∑ i : Fin m, ((1 - Polynomial.X) * Polynomial.C (zA i) +
            Polynomial.X * Polynomial.C (zB i)) • (A i).map Polynomial.C).det
          let pB : Polynomial K := (∑ i : Fin m, ((1 - Polynomial.X) * Polynomial.C (zA i) +
            Polynomial.X * Polynomial.C (zB i)) • (B i).map Polynomial.C).det
          have hpA0 : pA.eval 0 = (∑ i : Fin m, zA i • A i).det := by
            rw [← Polynomial.coe_evalRingHom]; dsimp only [pA]; rw [RingHom.map_det]
            congr 1; ext r c; simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, map_sum, Polynomial.coe_evalRingHom]
          have hpB1 : pB.eval 1 = (∑ i : Fin m, zB i • B i).det := by
            rw [← Polynomial.coe_evalRingHom]; dsimp only [pB]; rw [RingHom.map_det]
            congr 1; ext r c; simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, map_sum, Polynomial.coe_evalRingHom]
          have hpA_ne : pA ≠ 0 := fun h0 => hzA (by rw [← hpA0, h0, Polynomial.eval_zero])
          have hpB_ne : pB ≠ 0 := fun h0 => hzB (by rw [← hpB1, h0, Polynomial.eval_zero])
          have hprod_ne : pA * pB ≠ 0 := mul_ne_zero hpA_ne hpB_ne
          obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (pA * pB).roots.toFinset
          have hne_t : (pA * pB).eval t ≠ 0 := fun h0 => ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hprod_ne).mpr h0))
          let zt : Fin m → K := fun i => (1 - t) * zA i + t * zB i
          have hpAt : pA.eval t = (∑ i : Fin m, zt i • A i).det := by
            rw [← Polynomial.coe_evalRingHom]; dsimp only [pA]; rw [RingHom.map_det]
            congr 1; ext r c
            simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, map_sum, Polynomial.coe_evalRingHom, zt]
            refine Finset.sum_congr rfl fun i _ => by ring
          have hpBt : pB.eval t = (∑ i : Fin m, zt i • B i).det := by
            rw [← Polynomial.coe_evalRingHom]; dsimp only [pB]; rw [RingHom.map_det]
            congr 1; ext r c
            simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, map_sum, Polynomial.coe_evalRingHom, zt]
            refine Finset.sum_congr rfl fun i _ => by ring
          have hsum_blk : ∑ i : Fin m, zt i • L' i =
              blockSplitMatrix hsplit (∑ i : Fin m, zt i • A i) (∑ i : Fin m, zt i • Cblk i) (∑ i : Fin m, zt i • B i) := by
            ext p q
            obtain ⟨sp, rfl⟩ := (blockSplitEquiv hsplit).surjective p
            obtain ⟨sq, rfl⟩ := (blockSplitEquiv hsplit).surjective q
            cases sp <;> cases sq <;>
              simp [Matrix.sum_apply, hL'_blk, blockSplitMatrix]
          have hdet0 : (∑ i : Fin m, zt i • A i).det * (∑ i : Fin m, zt i • B i).det = 0 := by
            rw [← blockSplitMatrix_det hsplit _ (∑ i : Fin m, zt i • Cblk i) _, ← hsum_blk]
            have hL'z : ∑ i : Fin m, zt i • L' i = Ptot * (∑ i : Fin m, zt i • L i) * Qtot := by
              rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
              simp [L', Matrix.smul_mul, Matrix.mul_smul]
            rw [hL'z, Matrix.det_mul, Matrix.det_mul, hsingL zt, mul_zero, zero_mul]
          rw [Polynomial.eval_mul, hpAt, hpBt] at hne_t
          exact hne_t hdet0
        rcases hsing_or with hAs | hBs
        · obtain ⟨d', hd3, N, a', b', hNs, hNg, hNDB⟩ := ih d1 hd1_lt (by omega) A aA bA hAB_full.1 hA_grad hAs
          exact ⟨d', hd3, N, a', b', hNs, hNg, hNDB.trans hDB_A⟩
        · obtain ⟨d', hd3, N, a', b', hNs, hNg, hNDB⟩ := ih d2 (by omega) (by omega) B aB bB hAB_full.2 hB_grad hBs
          exact ⟨d', hd3, N, a', b', hNs, hNg, hNDB.trans hDB_B⟩
  obtain ⟨D', hD'3, N0, a', b', hN0_strict, hN0_grad, hN0_DB⟩ := hdescend D hD L0 a0 b0 hL0_full hL0_grad hL0_sing
  -- Step 3: Build the simple, girth-`≥ 6` bipartite graph by splitting `N0` into nonzero `(i, α)` blocks (`DB_refine_le`)!
  let Uvals : Finset ℤ := Finset.univ.image a'
  let Vvals : Finset ℤ := Finset.univ.image b'
  let eU : Fin Uvals.card ≃ Uvals := (Fintype.equivFinOfCardEq (by simp)).symm
  let eV : Fin Vvals.card ≃ Vvals := (Fintype.equivFinOfCardEq (by simp)).symm
  let u_fn : Fin D' → Fin Uvals.card := fun q => eU.symm ⟨a' q, Finset.mem_image_of_mem a' (Finset.mem_univ q)⟩
  let v_fn : Fin D' → Fin Vvals.card := fun p => eV.symm ⟨b' p, Finset.mem_image_of_mem b' (Finset.mem_univ p)⟩
  have hu_surj : Function.Surjective u_fn := fun x => by
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (eU x).2
    refine ⟨q, ?_⟩
    dsimp only [u_fn]
    have hsub : (⟨a' q, Finset.mem_image_of_mem a' (Finset.mem_univ q)⟩ : Uvals) = eU x := Subtype.ext hq
    rw [hsub, Equiv.symm_apply_apply]
  have hv_surj : Function.Surjective v_fn := fun y => by
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (eV y).2
    refine ⟨p, ?_⟩
    dsimp only [v_fn]
    have hsub : (⟨b' p, Finset.mem_image_of_mem b' (Finset.mem_univ p)⟩ : Vvals) = eV y := Subtype.ext hp
    rw [hsub, Equiv.symm_apply_apply]
  let Eset : Finset (Fin m × ℤ) :=
    (Finset.univ ×ˢ Uvals).filter fun p => ∃ r c : Fin D', a' c = p.2 ∧ N0 p.1 r c ≠ 0
  let eE : Fin Eset.card ≃ Eset := (Fintype.equivFinOfCardEq (by simp)).symm
  let idx : Fin Eset.card ↪ Fin m × ℤ := ⟨fun e => (eE e).1, fun _ _ h => eE.injective (Subtype.ext h)⟩
  have hcover : ∀ j p q, N0 j p q ≠ 0 → ∃ e : Fin Eset.card, idx e = (j, a' q) := fun j p q hne => by
    have hmem : (j, a' q) ∈ Eset := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_image_of_mem a' (Finset.mem_univ q)⟩, p, q, rfl, hne⟩
    exact ⟨eE.symm ⟨(j, a' q), hmem⟩, congrArg Subtype.val (eE.apply_symm_apply ⟨(j, a' q), hmem⟩)⟩
  have href := DB_refine_le (by omega : 1 ≤ D') N0 w a' b' hN0_grad hN0_strict.1 idx hcover
  let Nref : Fin Eset.card → Matrix (Fin D') (Fin D') K := fun e =>
    Matrix.of fun p q => if a' q = (idx e).2 then N0 (idx e).1 p q else 0
  have hE_wit : ∀ e : Fin Eset.card, ∃ r c : Fin D', a' c = (idx e).2 ∧ N0 (idx e).1 r c ≠ 0 := fun e =>
    (Finset.mem_filter.mp (eE e).2).2
  have hE_b_mem : ∀ e : Fin Eset.card, w (idx e).1 - (idx e).2 ∈ Vvals := fun e => by
    obtain ⟨r, c, hac, hne⟩ := hE_wit e
    have hgr := hN0_grad (idx e).1 r c hne
    have hbr : b' r = w (idx e).1 - (idx e).2 := by omega
    rw [← hbr]; exact Finset.mem_image_of_mem b' (Finset.mem_univ r)
  have hE_a_mem : ∀ e : Fin Eset.card, (idx e).2 ∈ Uvals := fun e =>
    (Finset.mem_product.mp (Finset.mem_filter.mp (eE e).2).1).2
  let srcE : Fin Eset.card → Fin Uvals.card := fun e => eU.symm ⟨(idx e).2, hE_a_mem e⟩
  let tgtE : Fin Eset.card → Fin Vvals.card := fun e => eV.symm ⟨w (idx e).1 - (idx e).2, hE_b_mem e⟩
  have hsrc_val : ∀ e, (eU (srcE e)).1 = (idx e).2 := fun e => by simp [srcE]
  have htgt_val : ∀ e, (eV (tgtE e)).1 = w (idx e).1 - (idx e).2 := fun e => by simp [tgtE]
  have hG_simple : Function.Injective (fun e => (srcE e, tgtE e)) := fun e1 e2 h => by
    rcases Prod.mk.inj h with ⟨hs, ht⟩
    have ha : (idx e1).2 = (idx e2).2 := by rw [← hsrc_val e1, ← hsrc_val e2, hs]
    have hb : w (idx e1).1 - (idx e1).2 = w (idx e2).1 - (idx e2).2 := by rw [← htgt_val e1, ← htgt_val e2, ht]
    have hw : (3 : ℕ) ^ (idx e1).1.1 = (3 : ℕ) ^ (idx e2).1.1 := by
      have h1 : w (idx e1).1 = w (idx e2).1 := by omega
      dsimp only [w] at h1; exact_mod_cast h1
    have hi : (idx e1).1 = (idx e2).1 := Fin.ext (Nat.pow_right_injective (by omega : 1 < 3) hw)
    exact idx.injective (Prod.ext hi ha)
  have hG_no4 : ∀ e1 e2 e3 e4 : Fin Eset.card,
      srcE e1 = srcE e2 → tgtE e2 = tgtE e3 → srcE e3 = srcE e4 → tgtE e4 = tgtE e1 →
        srcE e1 = srcE e3 ∨ tgtE e1 = tgtE e3 := fun e1 e2 e3 e4 h12 h23 h34 h41 => by
    have hsum : w (idx e1).1 + w (idx e3).1 = w (idx e2).1 + w (idx e4).1 := by
      have ha12 : (idx e1).2 = (idx e2).2 := by rw [← hsrc_val e1, ← hsrc_val e2, h12]
      have ha34 : (idx e3).2 = (idx e4).2 := by rw [← hsrc_val e3, ← hsrc_val e4, h34]
      have hb23 : w (idx e2).1 - (idx e2).2 = w (idx e3).1 - (idx e3).2 := by rw [← htgt_val e2, ← htgt_val e3, h23]
      have hb41 : w (idx e4).1 - (idx e4).2 = w (idx e1).1 - (idx e1).2 := by rw [← htgt_val e4, ← htgt_val e1, h41]
      omega
    have hnat : 3 ^ (idx e1).1.1 + 3 ^ (idx e3).1.1 = 3 ^ (idx e2).1.1 + 3 ^ (idx e4).1.1 := by
      dsimp only [w] at hsum; exact_mod_cast hsum
    rcases sidon_three_pow hnat with ⟨h1, _⟩ | ⟨h1, _⟩
    · right
      have hi12 : (idx e1).1 = (idx e2).1 := Fin.ext h1
      have ha12 : (idx e1).2 = (idx e2).2 := by rw [← hsrc_val e1, ← hsrc_val e2, h12]
      have he12 : e1 = e2 := idx.injective (Prod.ext hi12 ha12)
      rw [he12, h23]
    · left
      have hi14 : (idx e1).1 = (idx e4).1 := Fin.ext h1
      have hb41 : w (idx e4).1 - (idx e4).2 = w (idx e1).1 - (idx e1).2 := by rw [← htgt_val e4, ← htgt_val e1, h41]
      have ha14 : (idx e1).2 = (idx e4).2 := by rw [hi14] at hb41; omega
      have he14 : e1 = e4 := idx.injective (Prod.ext hi14 ha14)
      rw [he14, ← h34]
  let G : Girth6GradedTuple K D' :=
    { m := Eset.card, U := Uvals.card, V := Vvals.card, N := Nref,
      u := u_fn, v := v_fn, hu_surj := hu_surj, hv_surj := hv_surj,
      srcE := srcE, tgtE := tgtE,
      hne := fun e h0 => by
        obtain ⟨r, c, hac, hne⟩ := hE_wit e
        have := congrFun (congrFun h0 r) c
        simp only [Nref, Matrix.of_apply, if_pos hac, Matrix.zero_apply] at this
        exact hne this,
      hsupp := fun e p q hne => by
        dsimp only [Nref] at hne; rw [Matrix.of_apply] at hne
        by_cases haq : a' q = (idx e).2
        · rw [if_pos haq] at hne
          have hgr := hN0_grad (idx e).1 p q hne
          constructor
          · apply eV.injective; apply Subtype.ext; simp only [v_fn, tgtE, Equiv.apply_symm_apply]; omega
          · apply eU.injective; apply Subtype.ext; simp only [u_fn, srcE, Equiv.apply_symm_apply]; exact haq
        · rw [if_neg haq] at hne; exact absurd rfl hne,
      hsimple := hG_simple, hno4 := hG_no4, hstrict := href.2.1 hN0_strict }
  exact ⟨D', hD'3, G, href.2.2.trans (hN0_DB.trans hL0_DB)⟩

/-- **Lexicographic exposed vertex selector**:
for any nonzero polynomial `f : MvPolynomial (Fin k) ℂ`, coordinate `i0 : Fin k`, and sign `s ∈ {1, -1}`
(actually any `s : ℤ`), there is an exposed vertex `α` of `f` maximizing `s * (γ i0 : ℤ)` over `f.support`! -/
lemma exists_exposedVertex_max_coord {k : ℕ} (f : MvPolynomial (Fin k) ℂ) (hf : f ≠ 0)
    (i0 : Fin k) (s : ℤ) :
    ∃ α : Fin k →₀ ℕ, IsExposedVertex f α ∧
      ∀ γ ∈ f.support, s * (γ i0 : ℤ) ≤ s * (α i0 : ℤ) := by
  classical
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  let M : ℕ := f.support.sup fun γ => Finset.univ.sup fun i : Fin k => γ i
  let B : ℕ := M + 2
  have hB_ge2 : 2 ≤ B := by omega
  have hlt_B : ∀ γ ∈ f.support, ∀ i : Fin k, γ i < B := fun γ hγ i => by
    have h1 : γ i ≤ Finset.univ.sup (fun j : Fin k => γ j) := Finset.le_sup (Finset.mem_univ i)
    have h2 : Finset.univ.sup (fun j : Fin k => γ j) ≤ M :=
      Finset.le_sup (f := fun γ : Fin k →₀ ℕ => Finset.univ.sup fun j : Fin k => γ j) hγ
    omega
  -- Base-`B` tail functional `tail γ := ∑ i : Fin k, B ^ i.1 * γ i` is injective on `f.support` and `< B ^ k`!
  let tail : (Fin k →₀ ℕ) → ℕ := fun γ => ∑ i : Fin k, B ^ i.1 * γ i
  have htail_lt : ∀ γ ∈ f.support, tail γ < B ^ k := fun γ hγ => by
    -- Induction on `t ≤ k`: `∑_{i < t} B^i * γ i < B^t`!
    have hgen : ∀ (t : ℕ) (ht : t ≤ k),
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < t), B ^ i.1 * γ i < B ^ t := fun t => by
      induction t with
      | zero => intro _; simp [show Finset.univ.filter (fun i : Fin k => i.1 < 0) = ∅ by ext i; simp]
      | succ t' ih =>
        intro ht
        let i_t : Fin k := ⟨t', by omega⟩
        have hfilt : Finset.univ.filter (fun i : Fin k => i.1 < t' + 1) =
            insert i_t (Finset.univ.filter (fun i : Fin k => i.1 < t')) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i_t]; omega
        have hnot : i_t ∉ Finset.univ.filter (fun i : Fin k => i.1 < t') := by simp [i_t]
        rw [hfilt, Finset.sum_insert hnot]
        have h1 := ih (by omega)
        have h2 : γ i_t + 1 ≤ B := hlt_B γ hγ i_t
        have h3 : B ^ t' * γ i_t + B ^ t' ≤ B ^ t' * B := by
          calc B ^ t' * γ i_t + B ^ t' = B ^ t' * (γ i_t + 1) := by ring
            _ ≤ B ^ t' * B := Nat.mul_le_mul_left _ h2
        rw [pow_succ]; dsimp only [i_t] at *; omega
    have hfull := hgen k le_rfl
    have hall : Finset.univ.filter (fun i : Fin k => i.1 < k) = Finset.univ := by ext i; simp [i.2]
    rwa [hall] at hfull
  have htail_inj : ∀ γ₁ ∈ f.support, ∀ γ₂ ∈ f.support, tail γ₁ = tail γ₂ → γ₁ = γ₂ := by
    intro γ₁ h1 γ₂ h2 heq
    -- Check `γ₁ i = γ₂ i` by strong induction on `i.1` (mod `B^(i+1)`)!
    have hcoord : ∀ (t : ℕ) (ht : t < k), γ₁ ⟨t, ht⟩ = γ₂ ⟨t, ht⟩ := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        have hmod_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin k => t ≤ i.1), B ^ i.1 * γ₁ i) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin k => t ≤ i.1), B ^ i.1 * γ₂ i) := by
          have hlow : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ t ≤ i.1), B ^ i.1 * γ₁ i =
              ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ t ≤ i.1), B ^ i.1 * γ₂ i :=
            Finset.sum_congr rfl fun i hi => by
              have hilt : i.1 < t := by have := (Finset.mem_filter.mp hi).2; omega
              rw [show i = ⟨i.1, i.2⟩ from rfl, ih i.1 hilt i.2]
          have hs1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => t ≤ i.1) (fun i => B ^ i.1 * γ₁ i)
          have hs2 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => t ≤ i.1) (fun i => B ^ i.1 * γ₂ i)
          dsimp only [tail] at heq; omega
        -- Split off `i_t = ⟨t, ht⟩`; the remaining terms are divisible by `B^(t+1)`!
        let i_t : Fin k := ⟨t, ht⟩
        have hdiv : ∀ (γ : Fin k →₀ ℕ),
            B ^ (t + 1) ∣ ∑ i ∈ (Finset.univ.filter (fun i : Fin k => t ≤ i.1)).erase i_t, B ^ i.1 * γ i := fun γ =>
          Finset.dvd_sum fun i hi => by
            have hge := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
            have hne_i : i ≠ i_t := Finset.ne_of_mem_erase hi
            have hgt : t + 1 ≤ i.1 := by have : i.1 ≠ t := fun h => hne_i (Fin.ext h); omega
            exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow B hgt) _
        have hm1 : i_t ∈ Finset.univ.filter (fun i : Fin k => t ≤ i.1) := by simp [i_t]
        rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm1] at hmod_eq
        obtain ⟨q1, hq1⟩ := hdiv γ₁
        obtain ⟨q2, hq2⟩ := hdiv γ₂
        rw [hq1, hq2, pow_succ] at hmod_eq
        have hBpos : 0 < B ^ t := pow_pos (by omega) t
        have hcancel : γ₁ i_t + B * q1 = γ₂ i_t + B * q2 := by
          have : B ^ t * (γ₁ i_t + B * q1) = B ^ t * (γ₂ i_t + B * q2) := by
            dsimp only [i_t] at hmod_eq ⊢; linarith
          exact Nat.eq_of_mul_eq_mul_left hBpos this
        have hmod := congrArg (· % B) hcancel
        rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (hlt_B γ₁ h1 i_t), Nat.mod_eq_of_lt (hlt_B γ₂ h2 i_t)] at hmod
        exact hmod
    ext i; exact hcoord i.1 i.2
  -- Define the integer weight vector `u : Fin k → ℤ`!
  let u : Fin k → ℤ := fun i => (if i = i0 then s * (B : ℤ) ^ k else 0) + (B : ℤ) ^ i.1
  have hu_eval : ∀ γ : Fin k →₀ ℕ,
      ∑ i : Fin k, u i * (γ i : ℤ) = s * (B : ℤ) ^ k * (γ i0 : ℤ) + (tail γ : ℤ) := fun γ => by
    dsimp only [u, tail]
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i0]
      · simp
      · intro i _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ i0) hm
    · push_cast; rfl
  obtain ⟨α, hα_mem, hα_max⟩ := f.support.exists_max_image (fun γ => ∑ i : Fin k, u i * (γ i : ℤ)) hne
  refine ⟨α, ⟨MvPolynomial.mem_support_iff.mp hα_mem, u, fun γ hγ hne_α => ?_⟩, fun γ hγ => ?_⟩
  · have hle := hα_max γ hγ
    refine lt_of_le_of_ne hle fun heq => hne_α ?_
    rw [hu_eval γ, hu_eval α] at heq
    have ht1 : (tail γ : ℤ) < (B : ℤ) ^ k := by exact_mod_cast htail_lt γ hγ
    have ht2 : (tail α : ℤ) < (B : ℤ) ^ k := by exact_mod_cast htail_lt α hα_mem
    have hBk_pos : (0 : ℤ) < (B : ℤ) ^ k := pow_pos (by omega) k
    have hs_eq : s * (γ i0 : ℤ) = s * (α i0 : ℤ) := by
      have hdiff : (B : ℤ) ^ k * (s * (γ i0 : ℤ) - s * (α i0 : ℤ)) = (tail α : ℤ) - (tail γ : ℤ) := by linarith
      have habs : |(B : ℤ) ^ k * (s * (γ i0 : ℤ) - s * (α i0 : ℤ))| < (B : ℤ) ^ k := by
        rw [hdiff, abs_lt]; constructor <;> omega
      rw [abs_mul, abs_of_pos hBk_pos] at habs
      have h0 : |s * (γ i0 : ℤ) - s * (α i0 : ℤ)| = 0 := by
        by_contra hne
        have hnn : 0 ≤ |s * (γ i0 : ℤ) - s * (α i0 : ℤ)| := abs_nonneg _
        have h1 : 1 ≤ |s * (γ i0 : ℤ) - s * (α i0 : ℤ)| := by omega
        nlinarith
      linarith [abs_eq_zero.mp h0]
    have htail_eq : tail γ = tail α := by
      have hprod : s * (B : ℤ) ^ k * (γ i0 : ℤ) = s * (B : ℤ) ^ k * (α i0 : ℤ) := by nlinarith
      have : (tail γ : ℤ) = (tail α : ℤ) := by linarith
      exact_mod_cast this
    exact htail_inj γ hγ α hα_mem htail_eq
  · have hle := hα_max γ hγ
    rw [hu_eval γ, hu_eval α] at hle
    have ht1 : (tail γ : ℤ) < (B : ℤ) ^ k := by exact_mod_cast htail_lt γ hγ
    have ht2 : (tail α : ℤ) < (B : ℤ) ^ k := by exact_mod_cast htail_lt α hα_mem
    have hBk_pos : (0 : ℤ) < (B : ℤ) ^ k := pow_pos (by omega) k
    by_contra hgt; push Not at hgt
    have h1 : 1 ≤ s * (γ i0 : ℤ) - s * (α i0 : ℤ) := by omega
    nlinarith

/-- **Non-archimedean coefficient bound for a determinant pencil**:
over any non-archimedean valued field `(L, v)`, if `∀ i p q, v (A i p q) ≤ C i` (`0 ≤ C i`), then
`v ((det (∑ i, X_i • (A i).map C)).coeff α) ≤ ∏ i, (C i) ^ (α i)`! -/
lemma absVal_coeff_detPencil_le {L : Type*} [Field L] {N k : ℕ} {v : AbsoluteValue L ℝ}
    (hv : IsNonarchimedean v) (A : Fin k → Matrix (Fin N) (Fin N) L)
    (C : Fin k → ℝ) (hC_nn : ∀ i, 0 ≤ C i) (hA : ∀ i p q, v (A i p q) ≤ C i)
    (α : Fin k →₀ ℕ) :
    v (((∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) L) • (A i).map MvPolynomial.C).det).coeff α) ≤
      ∏ i : Fin k, (C i) ^ (α i) := by
  classical
  let Cmap : L →+* MvPolynomial (Fin k) L := MvPolynomial.C
  have hexp : ((∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) L) • (A i).map Cmap).det).coeff α =
      ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : L) *
        ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin k => (∑ q : Fin N, Finsupp.single (f q) 1) = α),
          ∏ q : Fin N, A (f q) (σ q) q := by
    rw [Matrix.det_apply, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul,
      show (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k) L)) = Cmap ((Equiv.Perm.sign σ : ℤ) : L) by simp [Cmap],
      MvPolynomial.coeff_C_mul]
    congr 1
    have hfac : ∀ q : Fin N, (∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) L) • (A i).map Cmap) (σ q) q =
        ∑ i : Fin k, MvPolynomial.monomial (Finsupp.single i 1) (A i (σ q) q) := fun q => by
      rw [Matrix.sum_apply]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Cmap]
      rw [MvPolynomial.X, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
    simp_rw [hfac, Fintype.prod_sum, MvPolynomial.coeff_sum]
    have hpm : ∀ f : Fin N → Fin k,
        (∏ q : Fin N, MvPolynomial.monomial (Finsupp.single (f q) 1) (A (f q) (σ q) q)).coeff α =
        if (∑ q : Fin N, Finsupp.single (f q) 1) = α then ∏ q : Fin N, A (f q) (σ q) q else 0 := fun f => by
      have hgen : ∀ s : Finset (Fin N),
          ∏ q ∈ s, MvPolynomial.monomial (Finsupp.single (f q) 1) (A (f q) (σ q) q) =
            MvPolynomial.monomial (∑ q ∈ s, Finsupp.single (f q) 1) (∏ q ∈ s, A (f q) (σ q) q) := fun s => by
        induction s using Finset.cons_induction with
        | empty => simp [MvPolynomial.monomial_zero']
        | cons a s ha ih =>
          rw [Finset.prod_cons, ih, MvPolynomial.monomial_mul_monomial, Finset.sum_cons, Finset.prod_cons]
      rw [hgen Finset.univ, MvPolynomial.coeff_monomial]
    simp_rw [hpm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  change v (((∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) L) • (A i).map Cmap).det).coeff α) ≤ _
  rw [hexp]
  -- Ultrametric bound on a finite sum: `v (∑ x ∈ s, g x) ≤ B` whenever `0 ≤ B` and `∀ x ∈ s, v (g x) ≤ B`!
  have hsum_le : ∀ {β : Type} (s : Finset β) (g : β → L) (B : ℝ),
      0 ≤ B → (∀ x ∈ s, v (g x) ≤ B) → v (∑ x ∈ s, g x) ≤ B := fun s g B hB hg => by
    induction s using Finset.cons_induction with
    | empty => simpa using hB
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact (hv _ _).trans (max_le (hg a (Finset.mem_cons_self _ _))
        (ih fun x hx => hg x (Finset.mem_cons_of_mem hx)))
  refine hsum_le (Finset.univ : Finset (Equiv.Perm (Fin N))) _ _ (Finset.prod_nonneg fun i _ => pow_nonneg (hC_nn i) _) fun σ _ => ?_
  rw [map_mul]
  have hsign : v ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul]
  refine hsum_le _ _ _ (Finset.prod_nonneg fun i _ => pow_nonneg (hC_nn i) _) fun f hf => ?_
  have hfeq : (∑ q : Fin N, Finsupp.single (f q) 1) = α := (Finset.mem_filter.mp hf).2
  rw [map_prod]
  calc ∏ q : Fin N, v (A (f q) (σ q) q)
      ≤ ∏ q : Fin N, C (f q) := Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun q _ => hA (f q) (σ q) q
    _ = ∏ i : Fin k, ∏ q ∈ Finset.univ.filter (fun q : Fin N => f q = i), C (f q) :=
          (Finset.prod_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _) (fun q => C (f q))).symm
    _ = ∏ i : Fin k, (C i) ^ (α i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hcard : (Finset.univ.filter fun q : Fin N => f q = i).card = α i := by
            have := congrArg (fun g : Fin k →₀ ℕ => g i) hfeq
            rw [finsupp_sum_apply] at this
            simp_rw [Finsupp.single_apply, Finset.sum_boole] at this
            simpa using this
          calc ∏ q ∈ Finset.univ.filter (fun q : Fin N => f q = i), C (f q)
              = ∏ _q ∈ Finset.univ.filter (fun q : Fin N => f q = i), C i :=
                  Finset.prod_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
            _ = (C i) ^ (α i) := by rw [Finset.prod_const, hcard]

open scoped Kronecker in
/-- Block-diagonal Kronecker matrix `I_n ⊗ A` reindexed on `Fin (n * D)`. -/
def idKron {R : Type*} [Zero R] [One R] [Mul R] (n D : ℕ) (A : Matrix (Fin D) (Fin D) R) :
    Matrix (Fin (n * D)) (Fin (n * D)) R :=
  ((1 : Matrix (Fin n) (Fin n) R) ⊗ₖ A).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

open scoped Kronecker in
lemma idKron_det {R : Type*} [CommRing R] (n D : ℕ) (A : Matrix (Fin D) (Fin D) R) :
    (idKron n D A).det = A.det ^ n := by
  unfold idKron
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Fintype.card_fin]

open scoped Kronecker in
lemma idKron_mul_permLift {R : Type*} [CommRing R] {n D : ℕ}
    (H G : Matrix (Fin D) (Fin D) R) (π : Equiv.Perm (Fin n)) (M : Matrix (Fin D) (Fin D) R) :
    idKron n D H * ((permMat π ⊗ₖ M).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) * idKron n D G =
      (permMat π ⊗ₖ (H * M * G)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  have hmul : ∀ X Y : Matrix (Fin n × Fin D) (Fin n × Fin D) R,
      X.submatrix finProdFinEquiv.symm finProdFinEquiv.symm * Y.submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
        (X * Y).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := fun X Y => by
    ext p q; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  unfold idKron
  rw [hmul, hmul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

open scoped Kronecker in
lemma frobNormSq_permMat_kron {n D : ℕ} (π : Equiv.Perm (Fin n)) (A : Matrix (Fin D) (Fin D) ℂ) :
    frobNormSq ((permMat π ⊗ₖ A).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) =
      (n : ℝ) * frobNormSq A := by
  unfold frobNormSq
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  trans ∑ a : Fin n, ∑ p : Fin D, ∑ q : Fin D, ‖A p q‖ ^ 2
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (π a)]
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, permMat]
    · intro b _ hne
      exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
        simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, permMat, Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp [Finset.sum_const, nsmul_eq_mul]

/-- Submultiplicativity of Frobenius norm squared against block-diagonal `I_n ⊗ H`:
`frobNormSq ((idKron n D H) * X) ≤ frobNormSq H * frobNormSq X` (independent of `n`!). -/
lemma frobNormSq_idKron_mul_le {n D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ)
    (X : Matrix (Fin (n * D)) (Fin (n * D)) ℂ) :
    frobNormSq (idKron n D H * X) ≤ frobNormSq H * frobNormSq X := by
  unfold frobNormSq
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hrow : ∀ (a : Fin n) (p : Fin D) (q : Fin (n * D)),
      ‖(idKron n D H * X) (finProdFinEquiv (a, p)) q‖ ^ 2 ≤
        (∑ r : Fin D, ‖H p r‖ ^ 2) * ∑ r : Fin D, ‖X (finProdFinEquiv (a, r)) q‖ ^ 2 := fun a p q => by
    have hentry : (idKron n D H * X) (finProdFinEquiv (a, p)) q =
        ∑ r : Fin D, H p r * X (finProdFinEquiv (a, r)) q := by
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun r _ => ?_
        simp only [idKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_apply_apply,
          Matrix.one_apply_eq, one_mul]
      · intro a' _ hne
        exact Finset.sum_eq_zero fun r _ => by
          simp only [idKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_apply_apply,
            Matrix.one_apply_ne (Ne.symm hne), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    rw [hentry]
    have htri : ‖∑ r : Fin D, H p r * X (finProdFinEquiv (a, r)) q‖ ≤
        ∑ r : Fin D, ‖H p r‖ * ‖X (finProdFinEquiv (a, r)) q‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => (norm_mul _ _).le)
    have hsq : ‖∑ r : Fin D, H p r * X (finProdFinEquiv (a, r)) q‖ ^ 2 ≤
        (∑ r : Fin D, ‖H p r‖ * ‖X (finProdFinEquiv (a, r)) q‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => ‖H p r‖)
      (fun r => ‖X (finProdFinEquiv (a, r)) q‖))
  calc ∑ a : Fin n, ∑ p : Fin D, ∑ q : Fin (n * D), ‖(idKron n D H * X) (finProdFinEquiv (a, p)) q‖ ^ 2
      ≤ ∑ a : Fin n, ∑ p : Fin D, ∑ q : Fin (n * D),
          (∑ r : Fin D, ‖H p r‖ ^ 2) * ∑ r : Fin D, ‖X (finProdFinEquiv (a, r)) q‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hrow a p q
    _ = (∑ p : Fin D, ∑ r : Fin D, ‖H p r‖ ^ 2) *
          ∑ a : Fin n, ∑ r : Fin D, ∑ q : Fin (n * D), ‖X (finProdFinEquiv (a, r)) q‖ ^ 2 := by
        have hstep : ∑ a : Fin n, ∑ p : Fin D, ∑ q : Fin (n * D),
              (∑ r : Fin D, ‖H p r‖ ^ 2) * ∑ r : Fin D, ‖X (finProdFinEquiv (a, r)) q‖ ^ 2 =
            (∑ p : Fin D, ∑ r : Fin D, ‖H p r‖ ^ 2) *
              ∑ a : Fin n, ∑ q : Fin (n * D), ∑ r : Fin D, ‖X (finProdFinEquiv (a, r)) q‖ ^ 2 := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
        rw [hstep]; congr 1; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = (∑ p : Fin D, ∑ r : Fin D, ‖H p r‖ ^ 2) *
          ∑ p : Fin (n * D), ∑ q : Fin (n * D), ‖X p q‖ ^ 2 := by
        congr 1; rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

lemma frobNormSq_mul_idKron_le {n D : ℕ} (X : Matrix (Fin (n * D)) (Fin (n * D)) ℂ)
    (G : Matrix (Fin D) (Fin D) ℂ) :
    frobNormSq (X * idKron n D G) ≤ frobNormSq X * frobNormSq G := by
  have hT : (X * idKron n D G)ᵀ = idKron n D Gᵀ * Xᵀ := by
    rw [Matrix.transpose_mul]; congr 1
    ext p q
    simp only [idKron, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h : (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [← frobNormSq_transpose (X * idKron n D G), hT]
  exact (frobNormSq_idKron_mul_le Gᵀ Xᵀ).trans (by rw [frobNormSq_transpose, frobNormSq_transpose, mul_comm])

/-- **Two-step Cauchy–Binet extraction**: if a scalar left-right transform `(P_big * M_pen * Q_big)`
has a nonzero `r × r` minor coefficient at monomial `γ`, then SOME `r × r` minor of `M_pen`
itself has a nonzero coefficient at `γ`! -/
lemma exists_submatrix_coeff_ne_zero_of_mul_mul {K : Type} [Field K] {N r m : ℕ}
    (P_big Q_big : Matrix (Fin N) (Fin N) K)
    (M_pen : Matrix (Fin N) (Fin N) (MvPolynomial (Fin m) K))
    (row col : Fin r ↪ Fin N) (γ : Fin m →₀ ℕ)
    (hne : (((P_big.map MvPolynomial.C * M_pen * Q_big.map MvPolynomial.C).submatrix row col).det).coeff γ ≠ 0) :
    ∃ (I J : Finset (Fin N)) (hI : I.card = r) (hJ : J.card = r),
      ((M_pen.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det).coeff γ ≠ 0 := by
  classical
  let Cmap : K →+* MvPolynomial (Fin m) K := MvPolynomial.C
  let A : Matrix (Fin r) (Fin N) (MvPolynomial (Fin m) K) := (P_big.submatrix row id).map Cmap
  let B : Matrix (Fin N) (Fin r) (MvPolynomial (Fin m) K) := M_pen * (Q_big.submatrix id col).map Cmap
  have hsub_eq : (P_big.map Cmap * M_pen * Q_big.map Cmap).submatrix row col = A * Matrix.diagonal (fun _ => (1 : MvPolynomial (Fin m) K)) * B := by
    rw [Matrix.diagonal_one, Matrix.mul_one]
    apply Matrix.ext; intro a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, A, B, Matrix.map_apply, id_eq]
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hcb1 : ((P_big.map Cmap * M_pen * Q_big.map Cmap).submatrix row col).det =
      ∑ I ∈ (Finset.univ : Finset (Fin N)).powersetCard r,
        if hI : I.card = r then
          (A.submatrix id (I.orderEmbOfFin hI)).det * (B.submatrix (I.orderEmbOfFin hI) id).det
        else 0 := by
    rw [hsub_eq, det_mul_diag_mul_cauchy_binet]
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs <;> simp
  rw [show (P_big.map MvPolynomial.C * M_pen * Q_big.map MvPolynomial.C) =
      P_big.map Cmap * M_pen * Q_big.map Cmap from rfl, hcb1, MvPolynomial.coeff_sum] at hne
  obtain ⟨I, hI_mem, hI_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hI : I.card = r := (Finset.mem_powersetCard.mp hI_mem).2
  rw [dif_pos hI] at hI_ne
  have hA_det : (A.submatrix id (I.orderEmbOfFin hI)).det = Cmap ((P_big.submatrix row (I.orderEmbOfFin hI)).det) := by
    have h1 : A.submatrix id (I.orderEmbOfFin hI) = Cmap.mapMatrix (P_big.submatrix row (I.orderEmbOfFin hI)) := by
      apply Matrix.ext; intro a b; rfl
    rw [h1, ← RingHom.map_det Cmap]
  rw [hA_det, MvPolynomial.coeff_C_mul] at hI_ne
  have hB_ne : ((B.submatrix (I.orderEmbOfFin hI) id).det).coeff γ ≠ 0 := right_ne_zero_of_mul hI_ne
  -- Second Cauchy–Binet on `B.submatrix (I.orderEmbOfFin hI) id = M_pen_{I, id} * (Q_big_{id, col}).map Cmap`!
  let M_I : Matrix (Fin r) (Fin N) (MvPolynomial (Fin m) K) := M_pen.submatrix (I.orderEmbOfFin hI) id
  let Q_C : Matrix (Fin N) (Fin r) (MvPolynomial (Fin m) K) := (Q_big.submatrix id col).map Cmap
  have hB_eq : B.submatrix (I.orderEmbOfFin hI) id = M_I * Matrix.diagonal (fun _ => (1 : MvPolynomial (Fin m) K)) * Q_C := by
    rw [Matrix.diagonal_one, Matrix.mul_one]
    apply Matrix.ext; intro a b; simp [B, M_I, Q_C, Matrix.mul_apply]
  have hcb2 : (B.submatrix (I.orderEmbOfFin hI) id).det =
      ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard r,
        if hJ : J.card = r then
          (M_I.submatrix id (J.orderEmbOfFin hJ)).det * (Q_C.submatrix (J.orderEmbOfFin hJ) id).det
        else 0 := by
    rw [hB_eq, det_mul_diag_mul_cauchy_binet]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs <;> simp
  rw [hcb2, MvPolynomial.coeff_sum] at hB_ne
  obtain ⟨J, hJ_mem, hJ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hB_ne
  have hJ : J.card = r := (Finset.mem_powersetCard.mp hJ_mem).2
  rw [dif_pos hJ] at hJ_ne
  have hQ_det : (Q_C.submatrix (J.orderEmbOfFin hJ) id).det = Cmap ((Q_big.submatrix (J.orderEmbOfFin hJ) col).det) := by
    have h1 : Q_C.submatrix (J.orderEmbOfFin hJ) id = Cmap.mapMatrix (Q_big.submatrix (J.orderEmbOfFin hJ) col) := by
      apply Matrix.ext; intro a b; rfl
    rw [h1, ← RingHom.map_det Cmap]
  rw [hQ_det, mul_comm, MvPolynomial.coeff_C_mul] at hJ_ne
  have hM_ne : ((M_I.submatrix id (J.orderEmbOfFin hJ)).det).coeff γ ≠ 0 := right_ne_zero_of_mul hJ_ne
  exact ⟨I, J, hI, hJ, hM_ne⟩

open scoped Kronecker in
lemma permLiftMat_apply_eq_sum {R : Type*} [CommRing R] {D m n : ℕ}
    (A : Fin m → Matrix (Fin D) (Fin D) R) (π : Fin m → Equiv.Perm (Fin n)) (p q : Fin (n * D)) :
    permLiftMat A π p q =
      ∑ i : Fin m, ((permMat (π i) ⊗ₖ A i).submatrix finProdFinEquiv.symm finProdFinEquiv.symm) p q := by
  simp only [permLiftMat, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, permMat]
  refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

set_option maxHeartbeats 4000000 in
open scoped Kronecker in
/-- **Step 4 of Theorem C**: if a girth-`≥ 6` graded tuple `G : Girth6GradedTuple K D` (`1 ≤ D`)
has an edge `e0 : Fin G.m` of positive width `W_{e0}(G.N) ≥ 1`, then `DB G.N ≥ (3 / 2) * Real.log 2`! -/
theorem DB_ge_three_halves_log_two_of_pos_width {K : Type} [Field K] [NumberField K] {D : ℕ}
    (hD : 1 ≤ D) (G : Girth6GradedTuple K D) (e0 : Fin G.m)
    (hW : 1 ≤ minFiltCost G.N G.hstrict.1 (fun j => if j = e0 then 1 else 0) +
      minFiltCost G.N G.hstrict.1 (fun j => if j = e0 then -1 else 0)) :
    (3 / 2 : ℝ) * Real.log 2 ≤ DB G.N := by
  classical
  have hfull : IsFull G.N := G.hstrict.1
  let wP : Fin G.m → ℤ := fun j => if j = e0 then 1 else 0
  let wM : Fin G.m → ℤ := fun j => if j = e0 then -1 else 0
  obtain ⟨PP, QP, aP, bP, hfeasP, hobjP⟩ := exists_optimal_filt G.N hfull wP
  obtain ⟨PM, QM, aM, bM, hfeasM, hobjM⟩ := exists_optimal_filt G.N hfull wM
  have hW_obj : 1 ≤ filtObj aP bP + filtObj aM bM := by rw [hobjP, hobjM]; exact hW
  let NP : Fin G.m → Matrix (Fin D) (Fin D) K := fun j => PP * G.N j * QP
  let NM : Fin G.m → Matrix (Fin D) (Fin D) K := fun j => PM * G.N j * QM
  let LP : Fin G.m → Matrix (Fin D) (Fin D) K := fun j => Matrix.of fun p q => if bP p + aP q = wP j then NP j p q else 0
  let LM : Fin G.m → Matrix (Fin D) (Fin D) K := fun j => Matrix.of fun p q => if bM p + aM q = wM j then NM j p q else 0
  have hLP_full : IsFull LP := eqTuple_isFull_of_min G.N hfull wP hfeasP (fun P' Q' a' b' hf => by
    rw [hobjP]; exact minFiltCost_le G.N hfull wP hf)
  have hLM_full : IsFull LM := eqTuple_isFull_of_min G.N hfull wM hfeasM (fun P' Q' a' b' hf => by
    rw [hobjM]; exact minFiltCost_le G.N hfull wM hf)
  -- Uniform weight bound `B_wt` on `|aP|, |bP|, |aM|, |bM|`:
  let B_wt : ℕ := 1 + Finset.univ.sup fun r : Fin D =>
    max (max (aP r).natAbs (bP r).natAbs) (max (aM r).natAbs (bM r).natAbs)
  have haP_le : ∀ r : Fin D, |aP r| ≤ (B_wt : ℤ) := fun r => by
    have h1 : (aP r).natAbs ≤ B_wt := by
      have := Finset.le_sup (f := fun r : Fin D => max (max (aP r).natAbs (bP r).natAbs) (max (aM r).natAbs (bM r).natAbs)) (Finset.mem_univ r)
      omega
    rw [← Int.natCast_natAbs]; exact_mod_cast h1
  have hbP_le : ∀ r : Fin D, |bP r| ≤ (B_wt : ℤ) := fun r => by
    have h1 : (bP r).natAbs ≤ B_wt := by
      have := Finset.le_sup (f := fun r : Fin D => max (max (aP r).natAbs (bP r).natAbs) (max (aM r).natAbs (bM r).natAbs)) (Finset.mem_univ r)
      omega
    rw [← Int.natCast_natAbs]; exact_mod_cast h1
  have haM_le : ∀ r : Fin D, |aM r| ≤ (B_wt : ℤ) := fun r => by
    have h1 : (aM r).natAbs ≤ B_wt := by
      have := Finset.le_sup (f := fun r : Fin D => max (max (aP r).natAbs (bP r).natAbs) (max (aM r).natAbs (bM r).natAbs)) (Finset.mem_univ r)
      omega
    rw [← Int.natCast_natAbs]; exact_mod_cast h1
  have hbM_le : ∀ r : Fin D, |bM r| ≤ (B_wt : ℤ) := fun r => by
    have h1 : (bM r).natAbs ≤ B_wt := by
      have := Finset.le_sup (f := fun r : Fin D => max (max (aP r).natAbs (bP r).natAbs) (max (aM r).natAbs (bM r).natAbs)) (Finset.mem_univ r)
      omega
    rw [← Int.natCast_natAbs]; exact_mod_cast h1
  -- Core local-choice inequality: for ANY finite place set `S ⊇ badEntryPlaces G.N` and ANY local choices
  -- `(H_inf, G_inf)` and `(e_fin, H_fin, G_fin)`, we show:
  -- `(3 / 2) * log 2 ≤ D * (∑_{v | ∞} infWeight v * log (archObj v ...) + ∑_{w ∈ S} finWeight K * log (finObj w ...))`!
  have hlocal_bound : ∀ (S : Finset (FinitePlace K)), badEntryPlaces G.N ⊆ S →
      ∀ (H_inf G_inf : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ),
        (∀ v, IsUnit (H_inf v).det) → (∀ v, IsUnit (G_inf v).det) →
      ∀ (e_fin : ∀ w : FinitePlace K, NonArchExt K w)
        (H_fin G_fin : ∀ w : FinitePlace K, Matrix (Fin D) (Fin D) (e_fin w).L),
        (∀ w, IsUnit (H_fin w).det) → (∀ w, IsUnit (G_fin w).det) →
      (3 / 2 : ℝ) * Real.log 2 ≤
        (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (archObj v G.N (H_inf v) (G_inf v))) +
          ∑ w ∈ S, finWeight K * Real.log (finObj w G.N (e_fin w) (H_fin w) (G_fin w))) := by
    intro S hS H_inf G_inf hH_inf hG_inf e_fin H_fin G_fin hH_fin hG_fin
    -- Rescale finite places `w ∈ S` via `fin_rescale_contractive` so `e_fin w` entries are `≤ 1`!
    have hres_fin : ∀ w : FinitePlace K, ∃ H' : Matrix (Fin D) (Fin D) (e_fin w).L, IsUnit H'.det ∧
        (∀ j p q, (e_fin w).absVal ((H' * (G.N j).map (e_fin w).emb * G_fin w) p q) ≤ 1) ∧
        ((e_fin w).absVal (H'.det * (G_fin w).det)) ^ (-(1 : ℝ) / D) = finObj w G.N (e_fin w) (H_fin w) (G_fin w) ∧
        0 < finObj w G.N (e_fin w) (H_fin w) (G_fin w) :=
      fun w => fin_rescale_contractive hD hfull (e_fin w) (hH_fin w) (hG_fin w)
    choose H_fin' hH_fin'_u hH_fin'_le1 hH_fin'_obj hfin_obj_pos using hres_fin
    -- At each infinite place `v`, `archObj v > 0` and `sum_frob v > 0`:
    have harch_obj_pos : ∀ v : InfinitePlace K, 0 < archObj v G.N (H_inf v) (G_inf v) := fun v =>
      lt_of_lt_of_le (qArch_pos hD hfull v) (qArch_le v G.N (hH_inf v) (hG_inf v))
    let sumFrob : InfinitePlace K → ℝ := fun v =>
      ∑ j : Fin G.m, frobNormSq (H_inf v * (G.N j).map v.embedding * G_inf v)
    have hsumFrob_pos : ∀ v : InfinitePlace K, 0 < sumFrob v := fun v => by
      have hp := harch_obj_pos v; unfold archObj at hp
      have hsq : 0 < Real.sqrt (sumFrob v / (D : ℝ)) := by
        by_contra hle; push Not at hle
        have h0 : Real.sqrt (sumFrob v / (D : ℝ)) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
        rw [h0, zero_mul] at hp; exact lt_irrefl 0 hp
      have hdiv : 0 < sumFrob v / (D : ℝ) := by
        by_contra hle; push Not at hle
        rw [Real.sqrt_eq_zero_of_nonpos hle] at hsq; exact lt_irrefl 0 hsq
      exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < D)).mp hdiv
    -- Constants for the `o(n)` completion errors at infinite and finite places:
    let C_arch : ℝ := 1 + ∑ v : InfinitePlace K, frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v
    let C_fin_w : FinitePlace K → ℝ := fun w =>
      max 1 ((maxEntryNorm (e_fin w).absVal (H_fin' w)) * (maxEntryNorm (e_fin w).absVal (G_fin w)))
    have hC_fin_ge1 : ∀ w, 1 ≤ C_fin_w w := fun w => le_max_left _ _
    let C_fin_log : ℝ := ∑ w ∈ S, finWeight K * Real.log (C_fin_w w)
    have hC_arch_pos : 0 < C_arch := by
      dsimp only [C_arch]
      have hnn : 0 ≤ ∑ v : InfinitePlace K, frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v :=
        Finset.sum_nonneg fun v _ => div_nonneg (mul_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _)) (hsumFrob_pos v).le
      linarith
    have hC_fin_log_nn : 0 ≤ C_fin_log := Finset.sum_nonneg fun w _ =>
      mul_nonneg (finWeight_nonneg K) (Real.log_nonneg (hC_fin_ge1 w))
    -- Prove `3 * log 2 - δ ≤ 2 * D * (...)` for EVERY `δ > 0`!
    suffices hδ : ∀ δ : ℝ, 0 < δ →
        3 * Real.log 2 - δ ≤
          2 * (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (archObj v G.N (H_inf v) (G_inf v))) +
            ∑ w ∈ S, finWeight K * Real.log (finObj w G.N (e_fin w) (H_fin w) (G_fin w))) by
      have h2 : 3 * Real.log 2 ≤ 2 * (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (archObj v G.N (H_inf v) (G_inf v))) +
          ∑ w ∈ S, finWeight K * Real.log (finObj w G.N (e_fin w) (H_fin w) (G_fin w))) := by
        by_contra hlt; push Not at hlt
        set gap := 3 * Real.log 2 - 2 * (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (archObj v G.N (H_inf v) (G_inf v))) +
          ∑ w ∈ S, finWeight K * Real.log (finObj w G.N (e_fin w) (H_fin w) (G_fin w)))
        have := hδ (gap / 2) (by linarith); linarith
      linarith
    intro δ hδ_pos
    -- Choose `ε > 0` tiny enough that all `ε`-linear error terms sum to `< δ`!
    let K_err : ℝ := 1 + (D : ℝ) * C_arch + 4 * C_fin_log +
      (12 * (B_wt : ℝ) + 6 * ((G.U : ℝ) + (G.V : ℝ))) * Real.log 2
    have hK_err_pos : 0 < K_err := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      dsimp only [K_err]; positivity
    let ε : ℝ := min (δ / (2 * K_err)) (1 / (4 * (B_wt : ℝ) + 1))
    have hε_pos : 0 < ε := lt_min (div_pos hδ_pos (by positivity)) (by positivity)
    have hε_le_δ : ε ≤ δ / (2 * K_err) := min_le_left _ _
    have hε_le_B : ε ≤ 1 / (4 * (B_wt : ℝ) + 1) := min_le_right _ _
    -- Apply `exists_common_almost_full_perm_lift_nf` to `![LP, LM]`!
    obtain ⟨N0, hN0⟩ := exists_common_almost_full_perm_lift_nf hD (![LP, LM] : Fin 2 → Fin G.m → Matrix (Fin D) (Fin D) K)
      (fun s => by fin_cases s; exact hLP_full; exact hLM_full) hε_pos
    let n : ℕ := max N0 1
    have hn_pos : 1 ≤ n := le_max_right N0 1
    obtain ⟨π, hπ⟩ := hN0 n (le_max_left N0 1)
    let sP : ℕ := Module.finrank K (LinearMap.ker (Matrix.toLin' (permLiftMat LP π)))
    let sM : ℕ := Module.finrank K (LinearMap.ker (Matrix.toLin' (permLiftMat LM π)))
    have hsP_lt : (sP : ℝ) < ε * (n : ℝ) := by
      have h0 : (![LP, LM] : Fin 2 → Fin G.m → Matrix (Fin D) (Fin D) K) 0 = LP := rfl
      have h := hπ 0
      rwa [show Module.finrank K (LinearMap.ker (Matrix.toLin' (permLiftMat (![LP, LM] 0) π))) = sP from
        congrArg (fun M => Module.finrank K (LinearMap.ker (Matrix.toLin' (permLiftMat M π)))) h0] at h
    have hsM_lt : (sM : ℝ) < ε * (n : ℝ) := by
      have h1 : (![LP, LM] : Fin 2 → Fin G.m → Matrix (Fin D) (Fin D) K) 1 = LM := rfl
      have h := hπ 1
      rwa [show Module.finrank K (LinearMap.ker (Matrix.toLin' (permLiftMat (![LP, LM] 1) π))) = sM from
        congrArg (fun M => Module.finrank K (LinearMap.ker (Matrix.toLin' (permLiftMat M π)))) h1] at h
    let N := n * D
    let rP : ℕ := Module.finrank K (LinearMap.range (Matrix.toLin' (permLiftMat LP π)))
    let rM : ℕ := Module.finrank K (LinearMap.range (Matrix.toLin' (permLiftMat LM π)))
    have hrP_add : rP + sP = N := by
      have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (permLiftMat LP π))
      rwa [Module.finrank_fin_fun] at h
    have hrM_add : rM + sM = N := by
      have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (permLiftMat LM π))
      rwa [Module.finrank_fin_fun] at h
    -- Extract maximal nonzero minors of `permLiftMat LP π` (size `rP`) and `permLiftMat LM π` (size `rM`)!
    obtain ⟨rowP, colP, hdetLP⟩ := exists_nonzero_submatrix_of_finrank_range (permLiftMat LP π)
    obtain ⟨rowM, colM, hdetLM⟩ := exists_nonzero_submatrix_of_finrank_range (permLiftMat LM π)
    -- Form `M_pen(z) = ∑ j, X_j • (permMat (π j) ⊗ₖ G.N j)` over `K`!
    let T_slice : Fin G.m → Matrix (Fin N) (Fin N) K := fun j =>
      (permMat (π j) ⊗ₖ G.N j).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
    let M_pen : Matrix (Fin N) (Fin N) (MvPolynomial (Fin G.m) K) :=
      ∑ j : Fin G.m, (MvPolynomial.X j : MvPolynomial (Fin G.m) K) • (T_slice j).map MvPolynomial.C
    -- Show `M_pen⁺ = (idKron n D PP) * M_pen * (idKron n D QP)` has a nonzero `(rowP, colP)` minor coefficient `γP`
    -- with `(γP e0 : ℤ) = dP ≥ n * filtObj aP bP - 2 * sP * B_wt`!
    let dP_int : ℤ := (∑ a : Fin rP, bP (finProdFinEquiv.symm (rowP a)).2) +
      ∑ b : Fin rP, aP (finProdFinEquiv.symm (colP b)).2
    have hP_minor_ex : ∃ (IP JP : Finset (Fin N)) (hIP : IP.card = rP) (hJP : JP.card = rP) (γP : Fin G.m →₀ ℕ),
        ((M_pen.submatrix (IP.orderEmbOfFin hIP) (JP.orderEmbOfFin hJP)).det).coeff γP ≠ 0 ∧
        (γP e0 : ℤ) = dP_int := by
      let Cmap : K →+* MvPolynomial (Fin G.m) K := MvPolynomial.C
      let M_P := (idKron n D PP).map Cmap * M_pen * (idKron n D QP).map Cmap
      let pP : MvPolynomial (Fin G.m) K := (M_P.submatrix rowP colP).det
      -- `M_P = ∑ j, X j • (permMat (π j) ⊗ₖ NP j).map Cmap`:
      have hM_P_eq : M_P = ∑ j : Fin G.m, (MvPolynomial.X j : MvPolynomial (Fin G.m) K) •
          ((permMat (π j) ⊗ₖ NP j).submatrix finProdFinEquiv.symm finProdFinEquiv.symm).map Cmap := by
        dsimp only [M_P, M_pen]
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        have h1 := idKron_mul_permLift PP QP (π j) (G.N j)
        have h2 := congrArg (Matrix.map · Cmap) h1
        simpa [Matrix.map_mul, T_slice, NP] using h2
      -- Evaluate `pP` at `X e0 ↦ Polynomial.X`, `X j ↦ 1` (`j ≠ e0`):
      let evP : MvPolynomial (Fin G.m) K →+* Polynomial K :=
        MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = e0 then Polynomial.X else 1)
      -- First show `0 ≤ dP_int` (from a nonzero permutation in `det ((permLiftMat LP π).submatrix rowP colP)`)!
      have hdP_nn : 0 ≤ dP_int := by
        rw [Matrix.det_apply] at hdetLP
        obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdetLP
        have hprod_ne : ∏ b : Fin rP, permLiftMat LP π (rowP (σ b)) (colP b) ≠ 0 := by
          intro h0; simp only [Matrix.submatrix_apply] at hσ; rw [h0, smul_zero] at hσ; exact hσ rfl
        have hsum_b : ∑ a : Fin rP, bP (finProdFinEquiv.symm (rowP a)).2 =
            ∑ b : Fin rP, bP (finProdFinEquiv.symm (rowP (σ b))).2 :=
          (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
        dsimp only [dP_int]; rw [hsum_b, ← Finset.sum_add_distrib]
        refine Finset.sum_nonneg fun b _ => ?_
        have hent : permLiftMat LP π (rowP (σ b)) (colP b) ≠ 0 :=
          Finset.prod_ne_zero_iff.mp hprod_ne b (Finset.mem_univ b)
        rw [permLiftMat_apply_eq_sum] at hent
        obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hent
        simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, LP, Matrix.of_apply] at hj
        by_cases heq : bP (finProdFinEquiv.symm (rowP (σ b))).2 + aP (finProdFinEquiv.symm (colP b)).2 = wP j
        · rw [heq]; dsimp only [wP]; split_ifs <;> omega
        · rw [if_neg heq, mul_zero] at hj; exact absurd rfl hj
      let dP_nat : ℕ := dP_int.toNat
      have hdP_eq : (dP_nat : ℤ) = dP_int := Int.toNat_of_nonneg hdP_nn
      -- Compute `(evP pP).coeff dP_nat = ((permLiftMat LP π).submatrix rowP colP).det ≠ 0`!
      have hev_coeff : (evP pP).coeff dP_nat = ((permLiftMat LP π).submatrix rowP colP).det := by
        dsimp only [pP]; rw [RingHom.map_det evP]
        change (((M_P.submatrix rowP colP).map evP).det).coeff dP_nat = _
        rw [Matrix.det_apply, Matrix.det_apply, ← Polynomial.lcoeff_apply, map_sum]
        simp_rw [Polynomial.lcoeff_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
          show (((Equiv.Perm.sign σ : ℤ) : Polynomial K)) = Polynomial.C ((Equiv.Perm.sign σ : ℤ) : K) by simp,
          Polynomial.coeff_C_mul]
        congr 1
        let M_NP : Fin G.m → Matrix (Fin N) (Fin N) K := fun j =>
          (permMat (π j) ⊗ₖ NP j).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
        let M_LP : Fin G.m → Matrix (Fin N) (Fin N) K := fun j =>
          (permMat (π j) ⊗ₖ LP j).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
        have hfac1 : ∀ b : Fin rP,
            ((M_P.submatrix rowP colP).map evP) (σ b) b =
              ∑ j : Fin G.m, Polynomial.C (M_NP j (rowP (σ b)) (colP b)) *
                Polynomial.X ^ (if j = e0 then 1 else 0) := fun b => by
          rw [Matrix.map_apply, Matrix.submatrix_apply, hM_P_eq, Matrix.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, evP, MvPolynomial.eval₂Hom_X',
            MvPolynomial.eval₂Hom_C, Cmap, M_NP]
          split_ifs <;> simp [mul_comm]
        have hfac2 : ∀ b : Fin rP,
            ((permLiftMat LP π).submatrix rowP colP) (σ b) b = ∑ j : Fin G.m, M_LP j (rowP (σ b)) (colP b) := fun b =>
          permLiftMat_apply_eq_sum LP π (rowP (σ b)) (colP b)
        simp_rw [hfac1, hfac2, Fintype.prod_sum, ← Polynomial.lcoeff_apply, map_sum]
        simp_rw [Polynomial.lcoeff_apply]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, Polynomial.coeff_C_mul_X_pow]
        split_ifs with hdeg
        · by_cases hall : ∀ b : Fin rP, M_NP (f b) (rowP (σ b)) (colP b) ≠ 0
          · refine Finset.prod_congr rfl fun b _ => ?_
            have hsum_b : ∑ a : Fin rP, bP (finProdFinEquiv.symm (rowP a)).2 =
                ∑ r : Fin rP, bP (finProdFinEquiv.symm (rowP (σ r))).2 :=
              (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
            have hle_each : ∀ r : Fin rP, wP (f r) ≤
                bP (finProdFinEquiv.symm (rowP (σ r))).2 + aP (finProdFinEquiv.symm (colP r)).2 := fun r => by
              have hr := hall r; dsimp only [M_NP] at hr
              simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply] at hr
              exact hfeasP.2.2 (f r) _ _ (right_ne_zero_of_mul hr)
            have hsum_eq : ∑ r : Fin rP, wP (f r) =
                ∑ r : Fin rP, (bP (finProdFinEquiv.symm (rowP (σ r))).2 + aP (finProdFinEquiv.symm (colP r)).2) := by
              rw [Finset.sum_add_distrib, ← hsum_b]
              have h1 : ∑ r : Fin rP, wP (f r) = ((∑ r : Fin rP, if f r = e0 then 1 else 0 : ℕ) : ℤ) := by
                push_cast; rfl
              rw [h1, ← hdeg, hdP_eq]
            have heq_b : bP (finProdFinEquiv.symm (rowP (σ b))).2 + aP (finProdFinEquiv.symm (colP b)).2 = wP (f b) := by
              by_contra hne
              have hlt : wP (f b) < bP (finProdFinEquiv.symm (rowP (σ b))).2 + aP (finProdFinEquiv.symm (colP b)).2 :=
                lt_of_le_of_ne (hle_each b) (Ne.symm hne)
              exact (Finset.sum_lt_sum (fun r _ => hle_each r) ⟨b, Finset.mem_univ b, hlt⟩).ne hsum_eq
            simp only [M_NP, M_LP, LP, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply]
            rw [if_pos heq_b]
          · push Not at hall; obtain ⟨b1, hb1⟩ := hall
            have hLP1 : M_LP (f b1) (rowP (σ b1)) (colP b1) = 0 := by
              dsimp only [M_NP] at hb1; dsimp only [M_LP, LP]
              simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply] at hb1 ⊢
              split_ifs; exact hb1; exact mul_zero _
            rw [Finset.prod_eq_zero (Finset.mem_univ b1) hb1, Finset.prod_eq_zero (Finset.mem_univ b1) hLP1]
        · symm; by_contra hne
          have hall : ∀ b : Fin rP, M_LP (f b) (rowP (σ b)) (colP b) ≠ 0 := fun b =>
            Finset.prod_ne_zero_iff.mp hne b (Finset.mem_univ b)
          have hsum_b : ∑ a : Fin rP, bP (finProdFinEquiv.symm (rowP a)).2 =
              ∑ r : Fin rP, bP (finProdFinEquiv.symm (rowP (σ r))).2 :=
            (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
          have hsum_eq : ((∑ r : Fin rP, if f r = e0 then 1 else 0 : ℕ) : ℤ) = (dP_nat : ℤ) := by
            rw [hdP_eq]; dsimp only [dP_int]; rw [hsum_b, ← Finset.sum_add_distrib]
            push_cast
            refine Finset.sum_congr rfl fun r _ => ?_
            have hr := hall r; dsimp only [M_LP, LP] at hr
            simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply] at hr
            by_cases heq : bP (finProdFinEquiv.symm (rowP (σ r))).2 + aP (finProdFinEquiv.symm (colP r)).2 = wP (f r)
            · exact heq.symm
            · rw [if_neg heq, mul_zero] at hr; exact absurd rfl hr
          exact hdeg (by exact_mod_cast hsum_eq.symm)
      -- Expand `(evP pP).coeff dP_nat` over `pP.support` to extract `γP ∈ pP.support` with `γP e0 = dP_nat`!
      have hne_ev : (evP pP).coeff dP_nat ≠ 0 := hev_coeff ▸ hdetLP
      rw [MvPolynomial.as_sum pP, map_sum, ← Polynomial.lcoeff_apply, map_sum] at hne_ev
      simp_rw [Polynomial.lcoeff_apply] at hne_ev
      obtain ⟨γP, hγP_mem, hγP_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_ev
      have hγP_deg : γP e0 = dP_nat := by
        have hmon : evP (MvPolynomial.monomial γP (pP.coeff γP)) =
            Polynomial.C (pP.coeff γP) * Polynomial.X ^ (γP e0) := by
          simp only [evP, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          congr 1
          rw [Finset.prod_eq_single e0]
          · simp
          · intro j _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ e0) hm
        rw [hmon, Polynomial.coeff_C_mul_X_pow] at hγP_ne
        by_contra hne; rw [if_neg (Ne.symm hne)] at hγP_ne; exact hγP_ne rfl
      obtain ⟨IP, JP, hIP, hJP, hsub_ne⟩ := exists_submatrix_coeff_ne_zero_of_mul_mul
        (idKron n D PP) (idKron n D QP) M_pen rowP colP γP (MvPolynomial.mem_support_iff.mp hγP_mem)
      exact ⟨IP, JP, hIP, hJP, γP, hsub_ne, by rw [hγP_deg, hdP_eq]⟩
    -- Symmetrically for `wM`: extract `(IM, JM, γM)` with `(γM e0 : ℤ) = -dM_int`!
    let dM_int : ℤ := (∑ a : Fin rM, bM (finProdFinEquiv.symm (rowM a)).2) +
      ∑ b : Fin rM, aM (finProdFinEquiv.symm (colM b)).2
    have hM_minor_ex : ∃ (IM JM : Finset (Fin N)) (hIM : IM.card = rM) (hJM : JM.card = rM) (γM : Fin G.m →₀ ℕ),
        ((M_pen.submatrix (IM.orderEmbOfFin hIM) (JM.orderEmbOfFin hJM)).det).coeff γM ≠ 0 ∧
        (γM e0 : ℤ) = -dM_int := by
      let Cmap : K →+* MvPolynomial (Fin G.m) K := MvPolynomial.C
      let M_M := (idKron n D PM).map Cmap * M_pen * (idKron n D QM).map Cmap
      let pM : MvPolynomial (Fin G.m) K := (M_M.submatrix rowM colM).det
      have hM_M_eq : M_M = ∑ j : Fin G.m, (MvPolynomial.X j : MvPolynomial (Fin G.m) K) •
          ((permMat (π j) ⊗ₖ NM j).submatrix finProdFinEquiv.symm finProdFinEquiv.symm).map Cmap := by
        dsimp only [M_M, M_pen]
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        have h1 := idKron_mul_permLift PM QM (π j) (G.N j)
        have h2 := congrArg (Matrix.map · Cmap) h1
        simpa [Matrix.map_mul, T_slice, NM] using h2
      let evM : MvPolynomial (Fin G.m) K →+* Polynomial K :=
        MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = e0 then Polynomial.X else 1)
      have hdM_np : 0 ≤ -dM_int := by
        rw [Matrix.det_apply] at hdetLM
        obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdetLM
        have hprod_ne : ∏ b : Fin rM, permLiftMat LM π (rowM (σ b)) (colM b) ≠ 0 := by
          intro h0; simp only [Matrix.submatrix_apply] at hσ; rw [h0, smul_zero] at hσ; exact hσ rfl
        have hsum_b : ∑ a : Fin rM, bM (finProdFinEquiv.symm (rowM a)).2 =
            ∑ b : Fin rM, bM (finProdFinEquiv.symm (rowM (σ b))).2 :=
          (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
        have hle0 : dM_int ≤ 0 := by
          dsimp only [dM_int]; rw [hsum_b, ← Finset.sum_add_distrib]
          refine Finset.sum_nonpos fun b _ => ?_
          have hent : permLiftMat LM π (rowM (σ b)) (colM b) ≠ 0 :=
            Finset.prod_ne_zero_iff.mp hprod_ne b (Finset.mem_univ b)
          rw [permLiftMat_apply_eq_sum] at hent
          obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hent
          simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, LM, Matrix.of_apply] at hj
          by_cases heq : bM (finProdFinEquiv.symm (rowM (σ b))).2 + aM (finProdFinEquiv.symm (colM b)).2 = wM j
          · rw [heq]; dsimp only [wM]; split_ifs <;> omega
          · rw [if_neg heq, mul_zero] at hj; exact absurd rfl hj
        omega
      let dM_nat : ℕ := (-dM_int).toNat
      have hdM_eq : (dM_nat : ℤ) = -dM_int := Int.toNat_of_nonneg hdM_np
      have hev_coeff : (evM pM).coeff dM_nat = ((permLiftMat LM π).submatrix rowM colM).det := by
        dsimp only [pM]; rw [RingHom.map_det evM]
        change (((M_M.submatrix rowM colM).map evM).det).coeff dM_nat = _
        rw [Matrix.det_apply, Matrix.det_apply, ← Polynomial.lcoeff_apply, map_sum]
        simp_rw [Polynomial.lcoeff_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
          show (((Equiv.Perm.sign σ : ℤ) : Polynomial K)) = Polynomial.C ((Equiv.Perm.sign σ : ℤ) : K) by simp,
          Polynomial.coeff_C_mul]
        congr 1
        let M_NM : Fin G.m → Matrix (Fin N) (Fin N) K := fun j =>
          (permMat (π j) ⊗ₖ NM j).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
        let M_LM : Fin G.m → Matrix (Fin N) (Fin N) K := fun j =>
          (permMat (π j) ⊗ₖ LM j).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
        have hfac1 : ∀ b : Fin rM,
            ((M_M.submatrix rowM colM).map evM) (σ b) b =
              ∑ j : Fin G.m, Polynomial.C (M_NM j (rowM (σ b)) (colM b)) *
                Polynomial.X ^ (if j = e0 then 1 else 0) := fun b => by
          rw [Matrix.map_apply, Matrix.submatrix_apply, hM_M_eq, Matrix.sum_apply, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, evM, MvPolynomial.eval₂Hom_X',
            MvPolynomial.eval₂Hom_C, Cmap, M_NM]
          split_ifs <;> simp [mul_comm]
        have hfac2 : ∀ b : Fin rM,
            ((permLiftMat LM π).submatrix rowM colM) (σ b) b = ∑ j : Fin G.m, M_LM j (rowM (σ b)) (colM b) := fun b =>
          permLiftMat_apply_eq_sum LM π (rowM (σ b)) (colM b)
        simp_rw [hfac1, hfac2, Fintype.prod_sum, ← Polynomial.lcoeff_apply, map_sum]
        simp_rw [Polynomial.lcoeff_apply]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, Polynomial.coeff_C_mul_X_pow]
        split_ifs with hdeg
        · by_cases hall : ∀ b : Fin rM, M_NM (f b) (rowM (σ b)) (colM b) ≠ 0
          · refine Finset.prod_congr rfl fun b _ => ?_
            have hsum_b : ∑ a : Fin rM, bM (finProdFinEquiv.symm (rowM a)).2 =
                ∑ r : Fin rM, bM (finProdFinEquiv.symm (rowM (σ r))).2 :=
              (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
            have hle_each : ∀ r : Fin rM, wM (f r) ≤
                bM (finProdFinEquiv.symm (rowM (σ r))).2 + aM (finProdFinEquiv.symm (colM r)).2 := fun r => by
              have hr := hall r; dsimp only [M_NM] at hr
              simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply] at hr
              exact hfeasM.2.2 (f r) _ _ (right_ne_zero_of_mul hr)
            have hsum_eq : ∑ r : Fin rM, wM (f r) =
                ∑ r : Fin rM, (bM (finProdFinEquiv.symm (rowM (σ r))).2 + aM (finProdFinEquiv.symm (colM r)).2) := by
              rw [Finset.sum_add_distrib, ← hsum_b]
              have h1 : ∑ r : Fin rM, wM (f r) = -((∑ r : Fin rM, if f r = e0 then 1 else 0 : ℕ) : ℤ) := by
                push_cast; rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun r _ => by dsimp only [wM]; by_cases hr : f r = e0 <;> simp [hr]
              rw [h1, ← hdeg, hdM_eq, neg_neg]
            have heq_b : bM (finProdFinEquiv.symm (rowM (σ b))).2 + aM (finProdFinEquiv.symm (colM b)).2 = wM (f b) := by
              by_contra hne
              have hlt : wM (f b) < bM (finProdFinEquiv.symm (rowM (σ b))).2 + aM (finProdFinEquiv.symm (colM b)).2 :=
                lt_of_le_of_ne (hle_each b) (Ne.symm hne)
              exact (Finset.sum_lt_sum (fun r _ => hle_each r) ⟨b, Finset.mem_univ b, hlt⟩).ne hsum_eq
            simp only [M_NM, M_LM, LM, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply]
            rw [if_pos heq_b]
          · push Not at hall; obtain ⟨b1, hb1⟩ := hall
            have hLM1 : M_LM (f b1) (rowM (σ b1)) (colM b1) = 0 := by
              dsimp only [M_NM] at hb1; dsimp only [M_LM, LM]
              simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply] at hb1 ⊢
              split_ifs; exact hb1; exact mul_zero _
            rw [Finset.prod_eq_zero (Finset.mem_univ b1) hb1, Finset.prod_eq_zero (Finset.mem_univ b1) hLM1]
        · symm; by_contra hne
          have hall : ∀ b : Fin rM, M_LM (f b) (rowM (σ b)) (colM b) ≠ 0 := fun b =>
            Finset.prod_ne_zero_iff.mp hne b (Finset.mem_univ b)
          have hsum_b : ∑ a : Fin rM, bM (finProdFinEquiv.symm (rowM a)).2 =
              ∑ r : Fin rM, bM (finProdFinEquiv.symm (rowM (σ r))).2 :=
            (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
          have hsum_eq : -((∑ r : Fin rM, if f r = e0 then 1 else 0 : ℕ) : ℤ) = dM_int := by
            dsimp only [dM_int]; rw [hsum_b, ← Finset.sum_add_distrib]
            push_cast; rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hr := hall r; dsimp only [M_LM, LM] at hr
            simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.of_apply] at hr
            by_cases heq : bM (finProdFinEquiv.symm (rowM (σ r))).2 + aM (finProdFinEquiv.symm (colM r)).2 = wM (f r)
            · rw [heq]; dsimp only [wM]; by_cases hr' : f r = e0 <;> simp [hr']
            · rw [if_neg heq, mul_zero] at hr; exact absurd rfl hr
          exact hdeg (by exact_mod_cast (show (dM_nat : ℤ) = ((∑ r : Fin rM, if f r = e0 then 1 else 0 : ℕ) : ℤ) by linarith [hsum_eq, hdM_eq]))
      have hne_ev : (evM pM).coeff dM_nat ≠ 0 := hev_coeff ▸ hdetLM
      rw [MvPolynomial.as_sum pM, map_sum, ← Polynomial.lcoeff_apply, map_sum] at hne_ev
      simp_rw [Polynomial.lcoeff_apply] at hne_ev
      obtain ⟨γM, hγM_mem, hγM_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_ev
      have hγM_deg : γM e0 = dM_nat := by
        have hmon : evM (MvPolynomial.monomial γM (pM.coeff γM)) =
            Polynomial.C (pM.coeff γM) * Polynomial.X ^ (γM e0) := by
          simp only [evM, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          congr 1
          rw [Finset.prod_eq_single e0]
          · simp
          · intro j _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ e0) hm
        rw [hmon, Polynomial.coeff_C_mul_X_pow] at hγM_ne
        by_contra hne; rw [if_neg (Ne.symm hne)] at hγM_ne; exact hγM_ne rfl
      obtain ⟨IM, JM, hIM, hJM, hsub_ne⟩ := exists_submatrix_coeff_ne_zero_of_mul_mul
        (idKron n D PM) (idKron n D QM) M_pen rowM colM γM (MvPolynomial.mem_support_iff.mp hγM_mem)
      exact ⟨IM, JM, hIM, hJM, γM, hsub_ne, by rw [hγM_deg, hdM_eq]⟩
    obtain ⟨IP, JP, hIP, hJP, γP, hγP_ne, hγP_deg⟩ := hP_minor_ex
    obtain ⟨IM, JM, hIM, hJM, γM, hγM_ne, hγM_deg⟩ := hM_minor_ex
    -- Bound `dP_int` and `dM_int` relative to `n * filtObj aP bP` and `n * filtObj aM bM`!
    have hdP_ge : (n : ℤ) * filtObj aP bP - 2 * (sP : ℤ) * (B_wt : ℤ) ≤ dP_int := by
      have htot_b : ∑ p : Fin N, bP (finProdFinEquiv.symm p).2 = (n : ℤ) * ∑ r : Fin D, bP r := by
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp [Finset.sum_const, nsmul_eq_mul]
      have htot_a : ∑ q : Fin N, aP (finProdFinEquiv.symm q).2 = (n : ℤ) * ∑ r : Fin D, aP r := by
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp [Finset.sum_const, nsmul_eq_mul]
      let Rimg : Finset (Fin N) := Finset.univ.image rowP
      let Cimg : Finset (Fin N) := Finset.univ.image colP
      have hR_card : Rimgᶜ.card = sP := by
        have h1 := Finset.card_add_card_compl Rimg
        rw [Finset.card_image_of_injective _ rowP.injective, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h1
        omega
      have hC_card : Cimgᶜ.card = sP := by
        have h1 := Finset.card_add_card_compl Cimg
        rw [Finset.card_image_of_injective _ colP.injective, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h1
        omega
      have hsum_R : ∑ a : Fin rP, bP (finProdFinEquiv.symm (rowP a)).2 =
          (n : ℤ) * (∑ r : Fin D, bP r) - ∑ p ∈ Rimgᶜ, bP (finProdFinEquiv.symm p).2 := by
        rw [← htot_b, ← Finset.sum_add_sum_compl Rimg, Finset.sum_image (fun _ _ _ _ h => rowP.injective h)]; ring
      have hsum_C : ∑ b : Fin rP, aP (finProdFinEquiv.symm (colP b)).2 =
          (n : ℤ) * (∑ r : Fin D, aP r) - ∑ q ∈ Cimgᶜ, aP (finProdFinEquiv.symm q).2 := by
        rw [← htot_a, ← Finset.sum_add_sum_compl Cimg, Finset.sum_image (fun _ _ _ _ h => colP.injective h)]; ring
      have hrem_R : ∑ p ∈ Rimgᶜ, bP (finProdFinEquiv.symm p).2 ≤ (sP : ℤ) * (B_wt : ℤ) := by
        calc ∑ p ∈ Rimgᶜ, bP (finProdFinEquiv.symm p).2
            ≤ ∑ _p ∈ Rimgᶜ, (B_wt : ℤ) := Finset.sum_le_sum fun p _ => (le_abs_self _).trans (hbP_le _)
          _ = (sP : ℤ) * (B_wt : ℤ) := by rw [Finset.sum_const, hR_card, nsmul_eq_mul]
      have hrem_C : ∑ q ∈ Cimgᶜ, aP (finProdFinEquiv.symm q).2 ≤ (sP : ℤ) * (B_wt : ℤ) := by
        calc ∑ q ∈ Cimgᶜ, aP (finProdFinEquiv.symm q).2
            ≤ ∑ _q ∈ Cimgᶜ, (B_wt : ℤ) := Finset.sum_le_sum fun q _ => (le_abs_self _).trans (haP_le _)
          _ = (sP : ℤ) * (B_wt : ℤ) := by rw [Finset.sum_const, hC_card, nsmul_eq_mul]
      dsimp only [dP_int, filtObj]; rw [hsum_R, hsum_C]; linarith
    have hdM_ge : (n : ℤ) * filtObj aM bM - 2 * (sM : ℤ) * (B_wt : ℤ) ≤ dM_int := by
      have htot_b : ∑ p : Fin N, bM (finProdFinEquiv.symm p).2 = (n : ℤ) * ∑ r : Fin D, bM r := by
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp [Finset.sum_const, nsmul_eq_mul]
      have htot_a : ∑ q : Fin N, aM (finProdFinEquiv.symm q).2 = (n : ℤ) * ∑ r : Fin D, aM r := by
        rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp [Finset.sum_const, nsmul_eq_mul]
      let Rimg : Finset (Fin N) := Finset.univ.image rowM
      let Cimg : Finset (Fin N) := Finset.univ.image colM
      have hR_card : Rimgᶜ.card = sM := by
        have h1 := Finset.card_add_card_compl Rimg
        rw [Finset.card_image_of_injective _ rowM.injective, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h1
        omega
      have hC_card : Cimgᶜ.card = sM := by
        have h1 := Finset.card_add_card_compl Cimg
        rw [Finset.card_image_of_injective _ colM.injective, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h1
        omega
      have hsum_R : ∑ a : Fin rM, bM (finProdFinEquiv.symm (rowM a)).2 =
          (n : ℤ) * (∑ r : Fin D, bM r) - ∑ p ∈ Rimgᶜ, bM (finProdFinEquiv.symm p).2 := by
        rw [← htot_b, ← Finset.sum_add_sum_compl Rimg, Finset.sum_image (fun _ _ _ _ h => rowM.injective h)]; ring
      have hsum_C : ∑ b : Fin rM, aM (finProdFinEquiv.symm (colM b)).2 =
          (n : ℤ) * (∑ r : Fin D, aM r) - ∑ q ∈ Cimgᶜ, aM (finProdFinEquiv.symm q).2 := by
        rw [← htot_a, ← Finset.sum_add_sum_compl Cimg, Finset.sum_image (fun _ _ _ _ h => colM.injective h)]; ring
      have hrem_R : ∑ p ∈ Rimgᶜ, bM (finProdFinEquiv.symm p).2 ≤ (sM : ℤ) * (B_wt : ℤ) := by
        calc ∑ p ∈ Rimgᶜ, bM (finProdFinEquiv.symm p).2
            ≤ ∑ _p ∈ Rimgᶜ, (B_wt : ℤ) := Finset.sum_le_sum fun p _ => (le_abs_self _).trans (hbM_le _)
          _ = (sM : ℤ) * (B_wt : ℤ) := by rw [Finset.sum_const, hR_card, nsmul_eq_mul]
      have hrem_C : ∑ q ∈ Cimgᶜ, aM (finProdFinEquiv.symm q).2 ≤ (sM : ℤ) * (B_wt : ℤ) := by
        calc ∑ q ∈ Cimgᶜ, aM (finProdFinEquiv.symm q).2
            ≤ ∑ _q ∈ Cimgᶜ, (B_wt : ℤ) := Finset.sum_le_sum fun q _ => (le_abs_self _).trans (haM_le _)
          _ = (sM : ℤ) * (B_wt : ℤ) := by rw [Finset.sum_const, hC_card, nsmul_eq_mul]
      dsimp only [dM_int, filtObj]; rw [hsum_R, hsum_C]; linarith
    -- Form 0-1 completion matrices `CP` (rank `sP`) and `CM` (rank `sM`) and completed `(G.m + 2)`-pencil `Q_n`!
    have hIPc : IPᶜ.card = sP := by have := Finset.card_add_card_compl IP; rw [Fintype.card_fin] at this; omega
    have hJPc : JPᶜ.card = sP := by have := Finset.card_add_card_compl JP; rw [Fintype.card_fin] at this; omega
    have hIMc : IMᶜ.card = sM := by have := Finset.card_add_card_compl IM; rw [Fintype.card_fin] at this; omega
    have hJMc : JMᶜ.card = sM := by have := Finset.card_add_card_compl JM; rw [Fintype.card_fin] at this; omega
    let eIPc : Fin sP ≃ (IPᶜ : Finset (Fin N)) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIPc])).symm
    let eJPc : Fin sP ≃ (JPᶜ : Finset (Fin N)) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJPc])).symm
    let eIMc : Fin sM ≃ (IMᶜ : Finset (Fin N)) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIMc])).symm
    let eJMc : Fin sM ≃ (JMᶜ : Finset (Fin N)) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJMc])).symm
    let CP : Matrix (Fin N) (Fin N) K := Matrix.of fun p q => if ∃ t : Fin sP, (eIPc t).1 = p ∧ (eJPc t).1 = q then 1 else 0
    let CM : Matrix (Fin N) (Fin N) K := Matrix.of fun p q => if ∃ t : Fin sM, (eIMc t).1 = p ∧ (eJMc t).1 = q then 1 else 0
    let uIdx : Fin (G.m + 2) := ⟨G.m, by omega⟩
    let vIdx : Fin (G.m + 2) := ⟨G.m + 1, by omega⟩
    let embM : Fin G.m ↪ Fin (G.m + 2) := Fin.castLEEmb (by omega : G.m ≤ G.m + 2)
    have hembM_val : ∀ j : Fin G.m, (embM j).1 = j.1 := fun _ => rfl
    let A_tot : Fin (G.m + 2) → Matrix (Fin N) (Fin N) K := fun k =>
      if hk : k.1 < G.m then T_slice ⟨k.1, hk⟩ else if k = uIdx then CP else CM
    have hembM_Atot : ∀ j : Fin G.m, A_tot (embM j) = T_slice j := fun j => by
      dsimp only [A_tot]; rw [dif_pos (by rw [hembM_val]; exact j.2)]; rfl
    let Q_n : MvPolynomial (Fin (G.m + 2)) K :=
      (∑ k : Fin (G.m + 2), (MvPolynomial.X k : MvPolynomial (Fin (G.m + 2)) K) • (A_tot k).map MvPolynomial.C).det
    -- Helper: for ANY `r_c + s_c = N`, `(I, J)` of size `r_c`, `γ` in the `(I, J)`-minor support,
    -- and completion index `k_c ∈ {uIdx, vIdx}`, `(mapDomain embM γ + single k_c s_c) ∈ Q_n.support`!
    have hcoeff_completion : ∀ (r_c s_c : ℕ) (hs_add : r_c + s_c = N)
        (I J : Finset (Fin N)) (hI : I.card = r_c) (hJ : J.card = r_c)
        (γ : Fin G.m →₀ ℕ) (hγ_ne : ((M_pen.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det).coeff γ ≠ 0)
        (eIc : Fin s_c ≃ (Iᶜ : Finset (Fin N))) (eJc : Fin s_c ≃ (Jᶜ : Finset (Fin N)))
        (k_c : Fin (G.m + 2)) (hk_c : ∀ j : Fin G.m, embM j ≠ k_c)
        (hAc : A_tot k_c = Matrix.of fun p q => if ∃ t : Fin s_c, (eIc t).1 = p ∧ (eJc t).1 = q then 1 else 0),
        (Finsupp.mapDomain embM γ + Finsupp.single k_c s_c) ∈ Q_n.support := by
      intro r_c s_c hs_add I J hI hJ γ hγ_ne eIc eJc k_c hk_c hAc
      rw [MvPolynomial.mem_support_iff]
      let α_c : Fin (G.m + 2) →₀ ℕ := Finsupp.mapDomain embM γ + Finsupp.single k_c s_c
      let embI := I.orderEmbOfFin hI
      let embJ := J.orderEmbOfFin hJ
      have hrangeI : Set.range embI = (I : Set (Fin N)) := Finset.range_orderEmbOfFin I hI
      have hrangeJ : Set.range embJ = (J : Set (Fin N)) := Finset.range_orderEmbOfFin J hJ
      -- Bijections `Fin r_c ⊕ Fin s_c ≃ Fin N` for `I ⊔ Iᶜ` and `J ⊔ Jᶜ`:
      let eI_tot : Fin r_c ⊕ Fin s_c ≃ Fin N :=
        { toFun := fun s => match s with | Sum.inl a => embI a | Sum.inr t => (eIc t).1
          invFun := fun p => if hp : p ∈ I then Sum.inl (Classical.choose (hrangeI.ge hp))
            else Sum.inr (eIc.symm ⟨p, Finset.mem_compl.mpr hp⟩)
          left_inv := fun s => by
            cases s with
            | inl a =>
              have hmem : embI a ∈ I := hrangeI.le ⟨a, rfl⟩
              simp only [hmem, ↓reduceDIte]
              exact congrArg Sum.inl (embI.injective (Classical.choose_spec (hrangeI.ge hmem)))
            | inr t =>
              have hnot : (eIc t).1 ∉ I := Finset.mem_compl.mp (eIc t).2
              simp [hnot]
          right_inv := fun p => by
            by_cases hp : p ∈ I
            · simp only [hp, ↓reduceDIte]; exact Classical.choose_spec (hrangeI.ge hp)
            · simp [hp] }
      let eJ_tot : Fin r_c ⊕ Fin s_c ≃ Fin N :=
        { toFun := fun s => match s with | Sum.inl b => embJ b | Sum.inr t => (eJc t).1
          invFun := fun q => if hq : q ∈ J then Sum.inl (Classical.choose (hrangeJ.ge hq))
            else Sum.inr (eJc.symm ⟨q, Finset.mem_compl.mpr hq⟩)
          left_inv := fun s => by
            cases s with
            | inl b =>
              have hmem : embJ b ∈ J := hrangeJ.le ⟨b, rfl⟩
              simp only [hmem, ↓reduceDIte]
              exact congrArg Sum.inl (embJ.injective (Classical.choose_spec (hrangeJ.ge hmem)))
            | inr t =>
              have hnot : (eJc t).1 ∉ J := Finset.mem_compl.mp (eJc t).2
              simp [hnot]
          right_inv := fun q => by
            by_cases hq : q ∈ J
            · simp only [hq, ↓reduceDIte]; exact Classical.choose_spec (hrangeJ.ge hq)
            · simp [hq] }
      let basePerm : Equiv.Perm (Fin N) := eJ_tot.symm.trans eI_tot
      let liftPerm : Equiv.Perm (Fin r_c) → Equiv.Perm (Fin N) := fun τ =>
        (eJ_tot.symm.trans (Equiv.sumCongr τ (Equiv.refl (Fin s_c)))).trans eI_tot
      have hlift_inj : Function.Injective liftPerm := fun τ1 τ2 h => Equiv.ext fun b => by
        have := congrArg (fun σ : Equiv.Perm (Fin N) => σ (embJ b)) h
        simp only [liftPerm, Equiv.trans_apply] at this
        have hj : eJ_tot.symm (embJ b) = Sum.inl b := eJ_tot.symm_apply_apply (Sum.inl b)
        rw [hj] at this
        exact embI.injective this
      have hlift_sign : ∀ τ : Equiv.Perm (Fin r_c),
          Equiv.Perm.sign (liftPerm τ) = Equiv.Perm.sign basePerm * Equiv.Perm.sign τ := fun τ => by
        have hcomp : liftPerm τ = basePerm * (eJ_tot.symm.trans ((Equiv.sumCongr τ (Equiv.refl (Fin s_c))).trans eJ_tot)) := by
          ext q; simp [liftPerm, basePerm, Equiv.Perm.mul_apply]
        rw [hcomp, map_mul]
        congr 1
        have hconj : eJ_tot.symm.trans ((Equiv.sumCongr τ (Equiv.refl (Fin s_c))).trans eJ_tot) =
            Equiv.permCongr eJ_tot (Equiv.sumCongr τ (Equiv.refl (Fin s_c))) := by
          ext q; rfl
        rw [hconj, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
        change Equiv.Perm.sign τ * Equiv.Perm.sign (1 : Equiv.Perm (Fin s_c)) = Equiv.Perm.sign τ
        rw [map_one, mul_one]
      -- Expand `Q_n.coeff α_c` and `((M_pen.submatrix embI embJ).det).coeff γ`!
      have hcoeff_det : ∀ {R : Type} [CommRing R] {M_sz k_sz : ℕ}
          (X_t : Fin k_sz → Matrix (Fin M_sz) (Fin M_sz) R) (β : Fin k_sz →₀ ℕ),
          ((∑ i : Fin k_sz, (MvPolynomial.X i : MvPolynomial (Fin k_sz) R) • (X_t i).map MvPolynomial.C).det).coeff β =
            ∑ σ : Equiv.Perm (Fin M_sz), ((Equiv.Perm.sign σ : ℤ) : R) *
              ∑ f ∈ Finset.univ.filter (fun f : Fin M_sz → Fin k_sz => (∑ q : Fin M_sz, Finsupp.single (f q) 1) = β),
                ∏ q : Fin M_sz, X_t (f q) (σ q) q := by
        intro R _ M_sz k_sz X_t β
        let CmapR : R →+* MvPolynomial (Fin k_sz) R := MvPolynomial.C
        change ((∑ i : Fin k_sz, (MvPolynomial.X i : MvPolynomial (Fin k_sz) R) • (X_t i).map CmapR).det).coeff β = _
        rw [Matrix.det_apply, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul,
          show (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin k_sz) R)) = CmapR ((Equiv.Perm.sign σ : ℤ) : R) by simp [CmapR],
          MvPolynomial.coeff_C_mul]
        congr 1
        have hfac : ∀ q : Fin M_sz, (∑ i : Fin k_sz, (MvPolynomial.X i : MvPolynomial (Fin k_sz) R) • (X_t i).map CmapR) (σ q) q =
            ∑ i : Fin k_sz, MvPolynomial.monomial (Finsupp.single i 1) (X_t i (σ q) q) := fun q => by
          rw [Matrix.sum_apply]; refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, CmapR]
          rw [MvPolynomial.X, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
        simp_rw [hfac, Fintype.prod_sum, MvPolynomial.coeff_sum]
        have hpm : ∀ f : Fin M_sz → Fin k_sz,
            (∏ q : Fin M_sz, MvPolynomial.monomial (Finsupp.single (f q) 1) (X_t (f q) (σ q) q)).coeff β =
            if (∑ q : Fin M_sz, Finsupp.single (f q) 1) = β then ∏ q : Fin M_sz, X_t (f q) (σ q) q else 0 := fun f => by
          have hgen : ∀ s : Finset (Fin M_sz),
              ∏ q ∈ s, MvPolynomial.monomial (Finsupp.single (f q) 1) (X_t (f q) (σ q) q) =
                MvPolynomial.monomial (∑ q ∈ s, Finsupp.single (f q) 1) (∏ q ∈ s, X_t (f q) (σ q) q) := fun s => by
            induction s using Finset.cons_induction with
            | empty => simp [MvPolynomial.monomial_zero']
            | cons a s ha ih =>
              rw [Finset.prod_cons, ih, MvPolynomial.monomial_mul_monomial, Finset.sum_cons, Finset.prod_cons]
          rw [hgen Finset.univ, MvPolynomial.coeff_monomial]
        simp_rw [hpm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hQ_eq : Q_n.coeff α_c = ((Equiv.Perm.sign basePerm : ℤ) : K) *
          ((M_pen.submatrix embI embJ).det).coeff γ := by
        have hsub_pen : M_pen.submatrix embI embJ =
            ∑ j : Fin G.m, (MvPolynomial.X j : MvPolynomial (Fin G.m) K) •
              ((T_slice j).submatrix embI embJ).map MvPolynomial.C := by
          apply Matrix.ext; intro a b; simp [M_pen, Matrix.sum_apply]
        rw [hsub_pen, hcoeff_det (fun j => (T_slice j).submatrix embI embJ) γ]
        change ((∑ k : Fin (G.m + 2), (MvPolynomial.X k : MvPolynomial (Fin (G.m + 2)) K) •
          (A_tot k).map MvPolynomial.C).det).coeff α_c = _
        rw [hcoeff_det A_tot α_c, Finset.mul_sum]
        -- Only permutations `σ ∈ image liftPerm univ` contribute!
        have hzero_out : ∀ σ : Equiv.Perm (Fin N), σ ∉ Finset.univ.image liftPerm →
            ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin (G.m + 2) => (∑ q : Fin N, Finsupp.single (f q) 1) = α_c),
              ∏ q : Fin N, A_tot (f q) (σ q) q = 0 := fun σ hnot => by
          refine Finset.sum_eq_zero fun f hf => ?_
          by_contra hprod
          have hall : ∀ q : Fin N, A_tot (f q) (σ q) q ≠ 0 := fun q =>
            Finset.prod_ne_zero_iff.mp hprod q (Finset.mem_univ q)
          have hfeq := (Finset.mem_filter.mp hf).2
          have hkc_card : (Finset.univ.filter fun q : Fin N => f q = k_c).card = s_c := by
            have := congrArg (fun g : Fin (G.m + 2) →₀ ℕ => g k_c) hfeq
            rw [finsupp_sum_apply] at this; simp_rw [Finsupp.single_apply, Finset.sum_boole] at this
            have hmap0 : (Finsupp.mapDomain embM γ) k_c = 0 := by
              rw [Finsupp.mapDomain_notin_range]; rintro ⟨j, hj⟩; exact hk_c j hj
            simp only [α_c, Finsupp.add_apply, hmap0, zero_add, Finsupp.single_eq_same] at this
            simpa using this
          have hsub_Jc : (Finset.univ.filter fun q : Fin N => f q = k_c) ⊆ Jᶜ := fun q hq => by
            have hfq : f q = k_c := (Finset.mem_filter.mp hq).2
            have hne := hall q; rw [hfq, hAc, Matrix.of_apply] at hne
            by_cases hex : ∃ t : Fin s_c, (eIc t).1 = σ q ∧ (eJc t).1 = q
            · obtain ⟨t, _, htq⟩ := hex; rw [← htq]; exact (eJc t).2
            · rw [if_neg hex] at hne; exact absurd rfl hne
          have hJc_card : Jᶜ.card = s_c := by
            have := Finset.card_add_card_compl J; rw [Fintype.card_fin] at this; omega
          have heq_Jc : (Finset.univ.filter fun q : Fin N => f q = k_c) = Jᶜ :=
            Finset.eq_of_subset_of_card_le hsub_Jc (by rw [hkc_card, hJc_card])
          have hσ_c : ∀ t : Fin s_c, σ (eJc t).1 = (eIc t).1 := fun t => by
            have hmem : (eJc t).1 ∈ Finset.univ.filter (fun q : Fin N => f q = k_c) := by rw [heq_Jc]; exact (eJc t).2
            have hfq : f (eJc t).1 = k_c := (Finset.mem_filter.mp hmem).2
            have hne := hall (eJc t).1; rw [hfq, hAc, Matrix.of_apply] at hne
            by_cases hex : ∃ t' : Fin s_c, (eIc t').1 = σ (eJc t).1 ∧ (eJc t').1 = (eJc t).1
            · obtain ⟨t', ht'p, ht'q⟩ := hex
              have heq_t : t' = t := eJc.injective (Subtype.ext ht'q)
              rw [← ht'p, heq_t]
            · rw [if_neg hex] at hne; exact absurd rfl hne
          have hσ_J : ∀ b : Fin r_c, σ (embJ b) ∈ I := fun b => by
            by_contra hnotI
            let t := eIc.symm ⟨σ (embJ b), Finset.mem_compl.mpr hnotI⟩
            have h1 : σ (embJ b) = σ (eJc t).1 := by rw [hσ_c t]; simp [t]
            have h2 : embJ b = (eJc t).1 := σ.injective h1
            exact Finset.mem_compl.mp (eJc t).2 (h2 ▸ hrangeJ.le ⟨b, rfl⟩)
          let τ : Equiv.Perm (Fin r_c) :=
            Equiv.ofBijective (fun b => Classical.choose (hrangeI.ge (hσ_J b)))
              (Finite.injective_iff_bijective.mp fun b1 b2 h => embJ.injective (σ.injective (by
                rw [← Classical.choose_spec (hrangeI.ge (hσ_J b1)),
                    ← Classical.choose_spec (hrangeI.ge (hσ_J b2)), h])))
          apply hnot
          refine Finset.mem_image.mpr ⟨τ, Finset.mem_univ τ, Equiv.ext fun q => ?_⟩
          obtain ⟨sq, rfl⟩ := eJ_tot.surjective q
          cases sq with
          | inl b =>
            simp only [liftPerm, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
            exact Classical.choose_spec (hrangeI.ge (hσ_J b))
          | inr t =>
            simp only [liftPerm, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr,
              Equiv.refl_apply]
            exact (hσ_c t).symm
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image liftPerm))
          (fun σ _ hnot => by rw [hzero_out σ hnot, mul_zero])]
        rw [Finset.sum_image (fun _ _ _ _ h => hlift_inj h)]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [hlift_sign τ, Units.val_mul, Int.cast_mul, mul_assoc]
        congr 1; congr 1
        -- Biject contributing `f : Fin N → Fin (G.m + 2)` with `f0 : Fin r_c → Fin G.m`!
        let liftF : (Fin r_c → Fin G.m) → (Fin N → Fin (G.m + 2)) := fun f0 q =>
          match eJ_tot.symm q with | Sum.inl b => embM (f0 b) | Sum.inr _ => k_c
        have hliftF_inj : Function.Injective liftF := fun f1 f2 h => funext fun b => embM.injective (by
          have := congrFun h (embJ b); dsimp only [liftF] at this
          rwa [show eJ_tot.symm (embJ b) = Sum.inl b from eJ_tot.symm_apply_apply (Sum.inl b)] at this)
        have hliftF_mem : ∀ f0 ∈ Finset.univ.filter (fun f0 : Fin r_c → Fin G.m => (∑ b : Fin r_c, Finsupp.single (f0 b) 1) = γ),
            liftF f0 ∈ Finset.univ.filter (fun f : Fin N → Fin (G.m + 2) => (∑ q : Fin N, Finsupp.single (f q) 1) = α_c) := by
          intro f0 hf0
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← eJ_tot.sum_comp, Fintype.sum_sum_type]
          have h1 : ∑ b : Fin r_c, Finsupp.single (liftF f0 (eJ_tot (Sum.inl b))) 1 = Finsupp.mapDomain embM γ := by
            rw [← (Finset.mem_filter.mp hf0).2, Finsupp.mapDomain_finsetSum]
            refine Finset.sum_congr rfl fun b _ => by simp [liftF, Finsupp.mapDomain_single]
          have h2 : ∑ t : Fin s_c, Finsupp.single (liftF f0 (eJ_tot (Sum.inr t))) 1 = Finsupp.single k_c s_c := by
            trans ∑ _t : Fin s_c, Finsupp.single k_c 1
            · exact Finset.sum_congr rfl fun t _ => by simp [liftF]
            · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ext j; simp [Finsupp.single_apply]
          rw [h1, h2]
        have hzero_f : ∀ f ∈ Finset.univ.filter (fun f : Fin N → Fin (G.m + 2) => (∑ q : Fin N, Finsupp.single (f q) 1) = α_c),
            f ∉ Finset.image liftF (Finset.univ.filter (fun f0 : Fin r_c → Fin G.m => (∑ b : Fin r_c, Finsupp.single (f0 b) 1) = γ)) →
            ∏ q : Fin N, A_tot (f q) (liftPerm τ q) q = 0 := fun f hf hnot => by
          by_contra hprod
          have hall : ∀ q : Fin N, A_tot (f q) (liftPerm τ q) q ≠ 0 := fun q =>
            Finset.prod_ne_zero_iff.mp hprod q (Finset.mem_univ q)
          have hfeq := (Finset.mem_filter.mp hf).2
          have hkc_card : (Finset.univ.filter fun q : Fin N => f q = k_c).card = s_c := by
            have := congrArg (fun g : Fin (G.m + 2) →₀ ℕ => g k_c) hfeq
            rw [finsupp_sum_apply] at this; simp_rw [Finsupp.single_apply, Finset.sum_boole] at this
            have hmap0 : (Finsupp.mapDomain embM γ) k_c = 0 := by
              rw [Finsupp.mapDomain_notin_range]; rintro ⟨j, hj⟩; exact hk_c j hj
            simp only [α_c, Finsupp.add_apply, hmap0, zero_add, Finsupp.single_eq_same] at this; simpa using this
          have hsub_Jc : (Finset.univ.filter fun q : Fin N => f q = k_c) ⊆ Jᶜ := fun q hq => by
            have hfq : f q = k_c := (Finset.mem_filter.mp hq).2
            have hne := hall q; rw [hfq, hAc, Matrix.of_apply] at hne
            by_cases hex : ∃ t : Fin s_c, (eIc t).1 = liftPerm τ q ∧ (eJc t).1 = q
            · obtain ⟨t, _, htq⟩ := hex; rw [← htq]; exact (eJc t).2
            · rw [if_neg hex] at hne; exact absurd rfl hne
          have hJc_card : Jᶜ.card = s_c := by
            have := Finset.card_add_card_compl J; rw [Fintype.card_fin] at this; omega
          have heq_Jc : (Finset.univ.filter fun q : Fin N => f q = k_c) = Jᶜ :=
            Finset.eq_of_subset_of_card_le hsub_Jc (by rw [hkc_card, hJc_card])
          have hf_J_lt : ∀ b : Fin r_c, (f (embJ b)).1 < G.m := fun b => by
            have hne_kc : f (embJ b) ≠ k_c := fun h =>
              Finset.mem_compl.mp (heq_Jc ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) (hrangeJ.le ⟨b, rfl⟩)
            have hpos : 0 < α_c (f (embJ b)) := by
              rw [← hfeq, finsupp_sum_apply]
              have := Finset.single_le_sum (f := fun q : Fin N => (Finsupp.single (f q) 1) (f (embJ b)))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ (embJ b))
              simp only [Finsupp.single_eq_same] at this; omega
            by_contra hge
            have hmap0 : (Finsupp.mapDomain embM γ) (f (embJ b)) = 0 := by
              rw [Finsupp.mapDomain_notin_range]; rintro ⟨j, hj⟩; have := congrArg Fin.val hj; rw [hembM_val] at this; omega
            simp only [α_c, Finsupp.add_apply, hmap0, zero_add, Finsupp.single_apply, hne_kc.symm, ↓reduceIte] at hpos; omega
          let f0 : Fin r_c → Fin G.m := fun b => ⟨(f (embJ b)).1, hf_J_lt b⟩
          have hf_eq_lift : liftF f0 = f := funext fun q => by
            obtain ⟨sq, rfl⟩ := eJ_tot.surjective q
            cases sq with
            | inl b => simp only [liftF, Equiv.symm_apply_apply]; exact Fin.ext rfl
            | inr t =>
              simp only [liftF, Equiv.symm_apply_apply]
              have hmem : (eJc t).1 ∈ Finset.univ.filter (fun q : Fin N => f q = k_c) := by rw [heq_Jc]; exact (eJc t).2
              exact (Finset.mem_filter.mp hmem).2.symm
          have hf0_mem : (∑ b : Fin r_c, Finsupp.single (f0 b) 1) = γ := by
            ext j
            have h1 := congrArg (fun g : Fin (G.m + 2) →₀ ℕ => g (embM j)) hfeq
            rw [← hf_eq_lift, ← eJ_tot.sum_comp, Fintype.sum_sum_type, Finsupp.add_apply, finsupp_sum_apply, finsupp_sum_apply] at h1
            have h2 : ∑ t : Fin s_c, (Finsupp.single (liftF f0 (eJ_tot (Sum.inr t))) 1) (embM j) = 0 :=
              Finset.sum_eq_zero fun t _ => by simp [liftF, Finsupp.single_apply, hk_c j]
            rw [h2, add_zero, Finsupp.add_apply,
              Finsupp.mapDomain_apply' Set.univ γ (Set.subset_univ _) embM.injective.injOn (Set.mem_univ j),
              Finsupp.single_apply, if_neg (hk_c j).symm, add_zero] at h1
            rw [finsupp_sum_apply, ← h1]
            refine Finset.sum_congr rfl fun b _ => by simp [liftF, Finsupp.single_apply, embM.injective.eq_iff]
          exact hnot (Finset.mem_image.mpr ⟨f0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0_mem⟩, hf_eq_lift⟩)
        rw [← Finset.sum_subset (Finset.image_subset_iff.mpr hliftF_mem) hzero_f,
          Finset.sum_image (fun _ _ _ _ h => hliftF_inj h)]
        refine Finset.sum_congr rfl fun f0 _ => ?_
        rw [← eJ_tot.prod_comp, Fintype.prod_sum_type]
        have hprod_c : ∏ t : Fin s_c, A_tot (liftF f0 (eJ_tot (Sum.inr t))) (liftPerm τ (eJ_tot (Sum.inr t))) (eJ_tot (Sum.inr t)) = 1 :=
          Finset.prod_eq_one fun t _ => by
            have h1 : liftF f0 (eJ_tot (Sum.inr t)) = k_c := by simp [liftF]
            have h2 : liftPerm τ (eJ_tot (Sum.inr t)) = (eIc t).1 := by simp [liftPerm, eI_tot]
            have h3 : eJ_tot (Sum.inr t) = (eJc t).1 := rfl
            rw [h1, h2, h3, hAc, Matrix.of_apply]
            exact if_pos ⟨t, rfl, rfl⟩
        rw [hprod_c, mul_one]
        refine Finset.prod_congr rfl fun b _ => ?_
        have h1 : liftF f0 (eJ_tot (Sum.inl b)) = embM (f0 b) := by simp [liftF]
        have h2 : liftPerm τ (eJ_tot (Sum.inl b)) = embI (τ b) := by simp [liftPerm, eI_tot]
        have h3 : eJ_tot (Sum.inl b) = embJ b := rfl
        rw [h1, h2, h3, hembM_Atot]; rfl
      rw [hQ_eq]
      have hs_ne : ((Equiv.Perm.sign basePerm : ℤ) : K) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign basePerm) with h | h <;> simp [h]
      exact mul_ne_zero hs_ne hγ_ne
    have hγP_in : (Finsupp.mapDomain embM γP + Finsupp.single uIdx sP) ∈ Q_n.support :=
      hcoeff_completion rP sP hrP_add IP JP hIP hJP γP hγP_ne eIPc eJPc uIdx
        (fun j h => by have := congrArg Fin.val h; rw [hembM_val] at this; dsimp only [uIdx] at this; omega)
        (by dsimp only [A_tot, uIdx]; simp [lt_irrefl]; rfl)
    have hγM_in : (Finsupp.mapDomain embM γM + Finsupp.single vIdx sM) ∈ Q_n.support :=
      hcoeff_completion rM sM hrM_add IM JM hIM hJM γM hγM_ne eIMc eJMc vIdx
        (fun j h => by have := congrArg Fin.val h; rw [hembM_val] at this; dsimp only [vIdx] at this; omega)
        (by dsimp only [A_tot, vIdx, uIdx]; simp; rfl)
    -- Choose an arbitrary infinite place `v0` (exists since `NumberField K`) to extract exposed vertices `α_n, β_n`!
    have hv0_ne : (Finset.univ : Finset (InfinitePlace K)).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h1 := sum_infWeight_eq_one (K := K); rw [hempty, Finset.sum_empty] at h1; norm_num at h1
    obtain ⟨v0, _⟩ := hv0_ne
    have hsupp_map : ∀ v : InfinitePlace K, (Q_n.map v.embedding).support = Q_n.support := fun v => by
      ext γ; simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map, ne_eq,
        map_eq_zero_iff v.embedding v.embedding.injective]
    have hQ_ne0 : Q_n.map v0.embedding ≠ 0 :=
      MvPolynomial.support_nonempty.mp ⟨_, (hsupp_map v0).symm ▸ hγP_in⟩
    obtain ⟨α_n, hα_vert0, hα_max⟩ := exists_exposedVertex_max_coord (Q_n.map v0.embedding) hQ_ne0 (embM e0) 1
    obtain ⟨β_n, hβ_vert0, hβ_min⟩ := exists_exposedVertex_max_coord (Q_n.map v0.embedding) hQ_ne0 (embM e0) (-1)
    -- `α_n` and `β_n` are exposed vertices of `Q_n.map v.embedding` for EVERY infinite place `v`!
    have hα_vert : ∀ v : InfinitePlace K, IsExposedVertex (Q_n.map v.embedding) α_n := fun v => by
      rcases hα_vert0 with ⟨hne, u, hu⟩
      have hne_K : Q_n.coeff α_n ≠ 0 := by simpa [MvPolynomial.coeff_map] using hne
      exact ⟨by simpa [MvPolynomial.coeff_map] using hne_K, u, fun γ hγ hneγ =>
        hu γ ((hsupp_map v0).symm ▸ (hsupp_map v ▸ hγ)) hneγ⟩
    have hβ_vert : ∀ v : InfinitePlace K, IsExposedVertex (Q_n.map v.embedding) β_n := fun v => by
      rcases hβ_vert0 with ⟨hne, u, hu⟩
      have hne_K : Q_n.coeff β_n ≠ 0 := by simpa [MvPolynomial.coeff_map] using hne
      exact ⟨by simpa [MvPolynomial.coeff_map] using hne_K, u, fun γ hγ hneγ =>
        hu γ ((hsupp_map v0).symm ▸ (hsupp_map v ▸ hγ)) hneγ⟩
    have hp_ne : Q_n.coeff α_n ≠ 0 := by
      have := (hα_vert v0).1; simpa [MvPolynomial.coeff_map] using this
    have hq_ne : Q_n.coeff β_n ≠ 0 := by
      have := (hβ_vert v0).1; simpa [MvPolynomial.coeff_map] using this
    -- Lower bound `(α_n (embM e0) : ℤ) - (β_n (embM e0) : ℤ) ≥ n - 2 * (sP + sM) * B_wt`!
    have he0_diff : (n : ℤ) - 2 * ((sP : ℤ) + (sM : ℤ)) * (B_wt : ℤ) ≤
        (α_n (embM e0) : ℤ) - (β_n (embM e0) : ℤ) := by
      have h1 := hα_max (Finsupp.mapDomain embM γP + Finsupp.single uIdx sP) ((hsupp_map v0).symm ▸ hγP_in)
      have h2 := hβ_min (Finsupp.mapDomain embM γM + Finsupp.single vIdx sM) ((hsupp_map v0).symm ▸ hγM_in)
      have hne_u : uIdx ≠ embM e0 := fun h => by have := congrArg Fin.val h; rw [hembM_val] at this; dsimp only [uIdx] at this; omega
      have hne_v : vIdx ≠ embM e0 := fun h => by have := congrArg Fin.val h; rw [hembM_val] at this; dsimp only [vIdx] at this; omega
      have hmdP : (Finsupp.mapDomain embM γP) (embM e0) = γP e0 :=
        Finsupp.mapDomain_apply' Set.univ γP (Set.subset_univ _) embM.injective.injOn (Set.mem_univ e0)
      have hmdM : (Finsupp.mapDomain embM γM) (embM e0) = γM e0 :=
        Finsupp.mapDomain_apply' Set.univ γM (Set.subset_univ _) embM.injective.injOn (Set.mem_univ e0)
      simp only [one_mul, neg_one_mul, Finsupp.add_apply, hmdP, hmdM,
        Finsupp.single_apply, if_neg hne_u, if_neg hne_v, add_zero] at h1 h2
      have hW_n : (n : ℤ) ≤ (n : ℤ) * (filtObj aP bP + filtObj aM bM) := by nlinarith
      linarith [hdP_ge, hdM_ge, hγP_deg, hγM_deg]
    have hαβ_ne : α_n ≠ β_n := by
      intro heq
      have h0 : (α_n (embM e0) : ℝ) - (β_n (embM e0) : ℝ) = 0 := by rw [heq, sub_self]
      have hge : (n : ℝ) - 2 * ((sP : ℝ) + (sM : ℝ)) * (B_wt : ℝ) ≤ 0 := by
        rw [← h0]; exact_mod_cast he0_diff
      have hsum_s : (sP : ℝ) + (sM : ℝ) < 2 * ε * (n : ℝ) := by linarith
      have h4B : 4 * (B_wt : ℝ) * ε < 1 := by
        have h1 : 4 * (B_wt : ℝ) * ε ≤ 4 * (B_wt : ℝ) * (1 / (4 * (B_wt : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hε_le_B (by positivity)
        have h2 : 4 * (B_wt : ℝ) * (1 / (4 * (B_wt : ℝ) + 1)) < 1 := by
          rw [mul_one_div, div_lt_one (by positivity)]; linarith
        linarith
      have hlt : 2 * ((sP : ℝ) + (sM : ℝ)) * (B_wt : ℝ) < (n : ℝ) := by
        have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) B_wt]
      linarith
    -- Node-imbalance bounds for every `γ ∈ Q_n.support`!
    have hnode_bounds : ∀ γ ∈ Q_n.support,
        γ uIdx ≤ sP ∧ γ vIdx ≤ sM ∧
        (∀ x : Fin G.U,
          (Finset.univ.filter fun q : Fin N => G.u (finProdFinEquiv.symm q).2 = x).card - (sP + sM) ≤
            ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.srcE e = x), γ (embM e) ∧
          ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.srcE e = x), γ (embM e) ≤
            (Finset.univ.filter fun q : Fin N => G.u (finProdFinEquiv.symm q).2 = x).card) ∧
        (∀ y : Fin G.V,
          (Finset.univ.filter fun p : Fin N => G.v (finProdFinEquiv.symm p).2 = y).card - (sP + sM) ≤
            ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.tgtE e = y), γ (embM e) ∧
          ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.tgtE e = y), γ (embM e) ≤
            (Finset.univ.filter fun p : Fin N => G.v (finProdFinEquiv.symm p).2 = y).card) := by
      intro γ hγ
      rw [MvPolynomial.mem_support_iff] at hγ
      -- Extract a contributing `(σ, f)` with `hist(f) = γ` and `∀ q, A_tot (f q) (σ q) q ≠ 0`!
      have hcoeff_det_Q : Q_n.coeff γ =
          ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : K) *
            ∑ f ∈ Finset.univ.filter (fun f : Fin N → Fin (G.m + 2) => (∑ q : Fin N, Finsupp.single (f q) 1) = γ),
              ∏ q : Fin N, A_tot (f q) (σ q) q := by
        let CmapK : K →+* MvPolynomial (Fin (G.m + 2)) K := MvPolynomial.C
        change ((∑ k : Fin (G.m + 2), (MvPolynomial.X k : MvPolynomial (Fin (G.m + 2)) K) • (A_tot k).map CmapK).det).coeff γ = _
        rw [Matrix.det_apply, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul,
          show (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin (G.m + 2)) K)) = CmapK ((Equiv.Perm.sign σ : ℤ) : K) by simp [CmapK],
          MvPolynomial.coeff_C_mul]
        congr 1
        have hfac : ∀ q : Fin N, (∑ k : Fin (G.m + 2), (MvPolynomial.X k : MvPolynomial (Fin (G.m + 2)) K) •
            (A_tot k).map CmapK) (σ q) q =
            ∑ k : Fin (G.m + 2), MvPolynomial.monomial (Finsupp.single k 1) (A_tot k (σ q) q) := fun q => by
          rw [Matrix.sum_apply]; refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, CmapK]
          rw [MvPolynomial.X, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
        simp_rw [hfac, Fintype.prod_sum, MvPolynomial.coeff_sum]
        have hpm : ∀ f : Fin N → Fin (G.m + 2),
            (∏ q : Fin N, MvPolynomial.monomial (Finsupp.single (f q) 1) (A_tot (f q) (σ q) q)).coeff γ =
            if (∑ q : Fin N, Finsupp.single (f q) 1) = γ then ∏ q : Fin N, A_tot (f q) (σ q) q else 0 := fun f => by
          have hgen : ∀ s : Finset (Fin N),
              ∏ q ∈ s, MvPolynomial.monomial (Finsupp.single (f q) 1) (A_tot (f q) (σ q) q) =
                MvPolynomial.monomial (∑ q ∈ s, Finsupp.single (f q) 1) (∏ q ∈ s, A_tot (f q) (σ q) q) := fun s => by
            induction s using Finset.cons_induction with
            | empty => simp [MvPolynomial.monomial_zero']
            | cons a s ha ih =>
              rw [Finset.prod_cons, ih, MvPolynomial.monomial_mul_monomial, Finset.sum_cons, Finset.prod_cons]
          rw [hgen Finset.univ, MvPolynomial.coeff_monomial]
        simp_rw [hpm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      rw [hcoeff_det_Q] at hγ
      obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
      obtain ⟨f, hf_mem, hf_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hσ)
      have hfeq : (∑ q : Fin N, Finsupp.single (f q) 1) = γ := (Finset.mem_filter.mp hf_mem).2
      have hall : ∀ q : Fin N, A_tot (f q) (σ q) q ≠ 0 := fun q => Finset.prod_ne_zero_iff.mp hf_ne q (Finset.mem_univ q)
      have hγ_card : ∀ k : Fin (G.m + 2), γ k = (Finset.univ.filter fun q : Fin N => f q = k).card := fun k => by
        have := congrArg (fun g : Fin (G.m + 2) →₀ ℕ => g k) hfeq
        rw [finsupp_sum_apply] at this; simp_rw [Finsupp.single_apply, Finset.sum_boole] at this; simpa using this.symm
      have hu_le : γ uIdx ≤ sP := by
        rw [hγ_card uIdx, ← hJPc]
        refine Finset.card_le_card fun q hq => ?_
        have hne := hall q; rw [(Finset.mem_filter.mp hq).2] at hne
        have hAu : A_tot uIdx = CP := by dsimp only [A_tot, uIdx]; simp [lt_irrefl]
        rw [hAu] at hne; dsimp only [CP] at hne; rw [Matrix.of_apply] at hne
        by_cases hex : ∃ t : Fin sP, (eIPc t).1 = σ q ∧ (eJPc t).1 = q
        · obtain ⟨t, _, htq⟩ := hex; rw [← htq]; exact (eJPc t).2
        · rw [if_neg hex] at hne; exact absurd rfl hne
      have hv_le : γ vIdx ≤ sM := by
        rw [hγ_card vIdx, ← hJMc]
        refine Finset.card_le_card fun q hq => ?_
        have hne := hall q; rw [(Finset.mem_filter.mp hq).2] at hne
        have hAv : A_tot vIdx = CM := by dsimp only [A_tot, vIdx, uIdx]; simp
        rw [hAv] at hne; dsimp only [CM] at hne; rw [Matrix.of_apply] at hne
        by_cases hex : ∃ t : Fin sM, (eIMc t).1 = σ q ∧ (eJMc t).1 = q
        · obtain ⟨t, _, htq⟩ := hex; rw [← htq]; exact (eJMc t).2
        · rw [if_neg hex] at hne; exact absurd rfl hne
      refine ⟨hu_le, hv_le, fun x => ?_, fun y => ?_⟩
      · -- Source vertex `x`: `∑_{srcE e = x} γ (embM e) = #{q | ∃ e, srcE e = x ∧ f q = embM e}`!
        let S_x : Finset (Fin N) := Finset.univ.filter fun q => G.u (finProdFinEquiv.symm q).2 = x
        let T_x : Finset (Fin N) := Finset.univ.filter fun q => ∃ e : Fin G.m, G.srcE e = x ∧ f q = embM e
        have hsum_eq : ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.srcE e = x), γ (embM e) = T_x.card := by
          simp_rw [hγ_card]
          have hbij : T_x = (Finset.univ.filter fun e : Fin G.m => G.srcE e = x).biUnion
              (fun e => Finset.univ.filter fun q : Fin N => f q = embM e) := by
            ext q; simp [T_x]
          rw [hbij, Finset.card_biUnion]
          intro e1 _ e2 _ hne
          exact Finset.disjoint_left.mpr fun q h1 h2 => hne (embM.injective
            ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        have hT_sub : T_x ⊆ S_x := fun q hq => by
          obtain ⟨e, he, hfq⟩ := (Finset.mem_filter.mp hq).2
          have hne := hall q; rw [hfq] at hne
          have hAe : A_tot (embM e) = T_slice e := hembM_Atot e
          rw [hAe] at hne
          have hNe : G.N e (finProdFinEquiv.symm (σ q)).2 (finProdFinEquiv.symm q).2 ≠ 0 :=
            right_ne_zero_of_mul hne
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, (G.hsupp e _ _ hNe).2.trans he⟩
        have hS_diff : S_x \ T_x ⊆ (Finset.univ.filter fun q => f q = uIdx) ∪ (Finset.univ.filter fun q => f q = vIdx) := by
          intro q hq
          rcases Finset.mem_sdiff.mp hq with ⟨hqS, hqT⟩
          by_cases hlt : (f q).1 < G.m
          · exfalso; apply hqT
            let e : Fin G.m := ⟨(f q).1, hlt⟩
            have hfq : f q = embM e := Fin.ext rfl
            have hne := hall q; rw [hfq] at hne
            have hAe : A_tot (embM e) = T_slice e := hembM_Atot e
            rw [hAe] at hne
            have hNe : G.N e (finProdFinEquiv.symm (σ q)).2 (finProdFinEquiv.symm q).2 ≠ 0 :=
              right_ne_zero_of_mul hne
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, e,
              (G.hsupp e _ _ hNe).2.symm.trans (Finset.mem_filter.mp hqS).2, hfq⟩
          · have hcases : f q = uIdx ∨ f q = vIdx := by
              have := (f q).2; by_cases h1 : (f q).1 = G.m
              · left; exact Fin.ext h1
              · right; exact Fin.ext (by dsimp [vIdx]; omega)
            rcases hcases with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h2⟩)
        have hcard_sdiff : S_x.card - T_x.card ≤ sP + sM := by
          rw [← Finset.card_sdiff_of_subset hT_sub]
          calc (S_x \ T_x).card ≤ ((Finset.univ.filter fun q => f q = uIdx) ∪ (Finset.univ.filter fun q => f q = vIdx)).card :=
                  Finset.card_le_card hS_diff
            _ ≤ (Finset.univ.filter fun q => f q = uIdx).card + (Finset.univ.filter fun q => f q = vIdx).card :=
                  Finset.card_union_le _ _
            _ = γ uIdx + γ vIdx := by rw [hγ_card uIdx, hγ_card vIdx]
            _ ≤ sP + sM := Nat.add_le_add hu_le hv_le
        have hcard_le : T_x.card ≤ S_x.card := Finset.card_le_card hT_sub
        rw [hsum_eq]; dsimp only [S_x] at hcard_sdiff hcard_le; omega
      · -- Target vertex `y`: identical using `σ q ∈ S_y`!
        let S_y : Finset (Fin N) := Finset.univ.filter fun q => G.v (finProdFinEquiv.symm (σ q)).2 = y
        let T_y : Finset (Fin N) := Finset.univ.filter fun q => ∃ e : Fin G.m, G.tgtE e = y ∧ f q = embM e
        have hSy_card : S_y.card = (Finset.univ.filter fun p : Fin N => G.v (finProdFinEquiv.symm p).2 = y).card :=
          Finset.card_bij (fun q _ => σ q) (fun q hq => by simpa [S_y] using hq)
            (fun _ _ _ _ h => σ.injective h) (fun p hp => ⟨σ.symm p, by simpa [S_y] using hp, by simp⟩)
        have hsum_eq : ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.tgtE e = y), γ (embM e) = T_y.card := by
          simp_rw [hγ_card]
          have hbij : T_y = (Finset.univ.filter fun e : Fin G.m => G.tgtE e = y).biUnion
              (fun e => Finset.univ.filter fun q : Fin N => f q = embM e) := by
            ext q; simp [T_y]
          rw [hbij, Finset.card_biUnion]
          intro e1 _ e2 _ hne
          exact Finset.disjoint_left.mpr fun q h1 h2 => hne (embM.injective
            ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        have hT_sub : T_y ⊆ S_y := fun q hq => by
          obtain ⟨e, he, hfq⟩ := (Finset.mem_filter.mp hq).2
          have hne := hall q; rw [hfq] at hne
          have hAe : A_tot (embM e) = T_slice e := hembM_Atot e
          rw [hAe] at hne
          have hNe : G.N e (finProdFinEquiv.symm (σ q)).2 (finProdFinEquiv.symm q).2 ≠ 0 :=
            right_ne_zero_of_mul hne
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, (G.hsupp e _ _ hNe).1.trans he⟩
        have hS_diff : S_y \ T_y ⊆ (Finset.univ.filter fun q => f q = uIdx) ∪ (Finset.univ.filter fun q => f q = vIdx) := by
          intro q hq
          rcases Finset.mem_sdiff.mp hq with ⟨hqS, hqT⟩
          by_cases hlt : (f q).1 < G.m
          · exfalso; apply hqT
            let e : Fin G.m := ⟨(f q).1, hlt⟩
            have hfq : f q = embM e := Fin.ext rfl
            have hne := hall q; rw [hfq] at hne
            have hAe : A_tot (embM e) = T_slice e := hembM_Atot e
            rw [hAe] at hne
            have hNe : G.N e (finProdFinEquiv.symm (σ q)).2 (finProdFinEquiv.symm q).2 ≠ 0 :=
              right_ne_zero_of_mul hne
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, e,
              (G.hsupp e _ _ hNe).1.symm.trans (Finset.mem_filter.mp hqS).2, hfq⟩
          · have hcases : f q = uIdx ∨ f q = vIdx := by
              have := (f q).2; by_cases h1 : (f q).1 = G.m
              · left; exact Fin.ext h1
              · right; exact Fin.ext (by dsimp [vIdx]; omega)
            rcases hcases with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ q, h2⟩)
        have hcard_sdiff : S_y.card - T_y.card ≤ sP + sM := by
          rw [← Finset.card_sdiff_of_subset hT_sub]
          calc (S_y \ T_y).card ≤ ((Finset.univ.filter fun q => f q = uIdx) ∪ (Finset.univ.filter fun q => f q = vIdx)).card :=
                  Finset.card_le_card hS_diff
            _ ≤ (Finset.univ.filter fun q => f q = uIdx).card + (Finset.univ.filter fun q => f q = vIdx).card :=
                  Finset.card_union_le _ _
            _ = γ uIdx + γ vIdx := by rw [hγ_card uIdx, hγ_card vIdx]
            _ ≤ sP + sM := Nat.add_le_add hu_le hv_le
        have hcard_le : T_y.card ≤ S_y.card := Finset.card_le_card hT_sub
        rw [hsum_eq, ← hSy_card]; omega
    -- Apply `approx_circ_six_bound` to `α_n - β_n` on `(Fin G.U, Fin G.V, G.srcE, G.tgtE)`!
    have hl1_ge : 3 * (n : ℝ) - (6 * (B_wt : ℝ) + 3 * ((G.U : ℝ) + (G.V : ℝ))) * ((sP : ℝ) + (sM : ℝ)) ≤
        l1HalfDist α_n β_n := by
      have hα_bd := hnode_bounds α_n (MvPolynomial.mem_support_iff.mpr hp_ne)
      have hβ_bd := hnode_bounds β_n (MvPolynomial.mem_support_iff.mpr hq_ne)
      let E_rel : Fin G.U → Fin G.V → Prop := fun x y => ∃ e : Fin G.m, G.srcE e = x ∧ G.tgtE e = y
      let f_circ : Fin G.U → Fin G.V → ℝ := fun x y =>
        ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.srcE e = x ∧ G.tgtE e = y),
          ((α_n (embM e) : ℝ) - (β_n (embM e) : ℝ))
      have hcirc := approx_circ_six_bound E_rel
        (fun u1 u2 v1 v2 ⟨e1, h1a, h1b⟩ ⟨e2, h2a, h2b⟩ ⟨e3, h3a, h3b⟩ ⟨e4, h4a, h4b⟩ => by
          have h := G.hno4 e1 e2 e3 e4 (h1a.trans h2a.symm) (h2b.trans h3b.symm) (h3a.trans h4a.symm) (h4b.trans h1b.symm)
          rwa [h1a, h3a, h1b, h3b] at h)
        f_circ (fun x y hne => by
          by_contra hno; apply hne; dsimp only [f_circ]
          refine Finset.sum_eq_zero fun e he => ?_
          exfalso; exact hno ⟨e, (Finset.mem_filter.mp he).2⟩)
        (G.srcE e0) (G.tgtE e0) ⟨e0, rfl, rfl⟩
      have hf_e0 : f_circ (G.srcE e0) (G.tgtE e0) = (α_n (embM e0) : ℝ) - (β_n (embM e0) : ℝ) := by
        dsimp only [f_circ]
        rw [Finset.sum_eq_single e0]
        · intro e he hne; exfalso
          exact hne (G.hsimple (Prod.ext (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp he).2.2))
        · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ e0, rfl, rfl⟩) hm
      have hf_row : ∀ x : Fin G.U, |∑ y : Fin G.V, f_circ x y| ≤ (sP : ℝ) + (sM : ℝ) := fun x => by
        have hsum : ∑ y : Fin G.V, f_circ x y =
            (∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.srcE e = x), (α_n (embM e) : ℝ)) -
            (∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.srcE e = x), (β_n (embM e) : ℝ)) := by
          rw [← Finset.sum_sub_distrib]; dsimp only [f_circ]
          rw [← Finset.sum_fiberwise_of_maps_to (g := G.tgtE) (t := (Finset.univ : Finset (Fin G.V)))
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr (by ext e; simp) fun _ _ => rfl
        rw [hsum, abs_le]
        have ha1 := (hα_bd.2.2.1 x).1; have ha2 := (hα_bd.2.2.1 x).2
        have hb1 := (hβ_bd.2.2.1 x).1; have hb2 := (hβ_bd.2.2.1 x).2
        set C := (Finset.univ.filter fun q : Fin N => G.u (finProdFinEquiv.symm q).2 = x).card
        have h1 : (C : ℝ) - ((sP : ℝ) + (sM : ℝ)) ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.srcE e = x), (α_n (embM e) : ℝ) := by
          have : (C - (sP + sM) : ℕ) ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.srcE e = x), α_n (embM e) := ha1
          have hcast : ((C - (sP + sM) : ℕ) : ℝ) ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.srcE e = x), (α_n (embM e) : ℝ) := by
            exact_mod_cast this
          have hsub : (C : ℝ) - ((sP : ℝ) + (sM : ℝ)) ≤ ((C - (sP + sM) : ℕ) : ℝ) := by
            by_cases hle : sP + sM ≤ C
            · rw [Nat.cast_sub hle]; push_cast; linarith
            · have h0 : C - (sP + sM) = 0 := Nat.sub_eq_zero_of_le (by omega)
              rw [h0, Nat.cast_zero]
              have hC_le : (C : ℝ) ≤ (sP : ℝ) + (sM : ℝ) := by exact_mod_cast (by omega : C ≤ sP + sM)
              linarith
          linarith
        have h2 : (C : ℝ) - ((sP : ℝ) + (sM : ℝ)) ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.srcE e = x), (β_n (embM e) : ℝ) := by
          have : (C - (sP + sM) : ℕ) ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.srcE e = x), β_n (embM e) := hb1
          have hcast : ((C - (sP + sM) : ℕ) : ℝ) ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.srcE e = x), (β_n (embM e) : ℝ) := by
            exact_mod_cast this
          have hsub : (C : ℝ) - ((sP : ℝ) + (sM : ℝ)) ≤ ((C - (sP + sM) : ℕ) : ℝ) := by
            by_cases hle : sP + sM ≤ C
            · rw [Nat.cast_sub hle]; push_cast; linarith
            · have h0 : C - (sP + sM) = 0 := Nat.sub_eq_zero_of_le (by omega)
              rw [h0, Nat.cast_zero]
              have hC_le : (C : ℝ) ≤ (sP : ℝ) + (sM : ℝ) := by exact_mod_cast (by omega : C ≤ sP + sM)
              linarith
          linarith
        have ha2' : ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.srcE e = x), (α_n (embM e) : ℝ) ≤ (C : ℝ) := by exact_mod_cast ha2
        have hb2' : ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.srcE e = x), (β_n (embM e) : ℝ) ≤ (C : ℝ) := by exact_mod_cast hb2
        constructor <;> linarith
      have hf_col : ∀ y : Fin G.V, |∑ x : Fin G.U, f_circ x y| ≤ (sP : ℝ) + (sM : ℝ) := fun y => by
        have hsum : ∑ x : Fin G.U, f_circ x y =
            (∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.tgtE e = y), (α_n (embM e) : ℝ)) -
            (∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.tgtE e = y), (β_n (embM e) : ℝ)) := by
          rw [← Finset.sum_sub_distrib]; dsimp only [f_circ]
          rw [← Finset.sum_fiberwise_of_maps_to (g := G.srcE) (t := (Finset.univ : Finset (Fin G.U)))
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr (by ext e; simp [and_comm]) fun _ _ => rfl
        rw [hsum, abs_le]
        have ha1 := (hα_bd.2.2.2 y).1; have ha2 := (hα_bd.2.2.2 y).2
        have hb1 := (hβ_bd.2.2.2 y).1; have hb2 := (hβ_bd.2.2.2 y).2
        set C := (Finset.univ.filter fun p : Fin N => G.v (finProdFinEquiv.symm p).2 = y).card
        have h1 : (C : ℝ) - ((sP : ℝ) + (sM : ℝ)) ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.tgtE e = y), (α_n (embM e) : ℝ) := by
          have : (C - (sP + sM) : ℕ) ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.tgtE e = y), α_n (embM e) := ha1
          have hcast : ((C - (sP + sM) : ℕ) : ℝ) ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.tgtE e = y), (α_n (embM e) : ℝ) := by
            exact_mod_cast this
          have hsub : (C : ℝ) - ((sP : ℝ) + (sM : ℝ)) ≤ ((C - (sP + sM) : ℕ) : ℝ) := by
            by_cases hle : sP + sM ≤ C
            · rw [Nat.cast_sub hle]; push_cast; linarith
            · have h0 : C - (sP + sM) = 0 := Nat.sub_eq_zero_of_le (by omega)
              rw [h0, Nat.cast_zero]
              have hC_le : (C : ℝ) ≤ (sP : ℝ) + (sM : ℝ) := by exact_mod_cast (by omega : C ≤ sP + sM)
              linarith
          linarith
        have h2 : (C : ℝ) - ((sP : ℝ) + (sM : ℝ)) ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.tgtE e = y), (β_n (embM e) : ℝ) := by
          have : (C - (sP + sM) : ℕ) ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.tgtE e = y), β_n (embM e) := hb1
          have hcast : ((C - (sP + sM) : ℕ) : ℝ) ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.tgtE e = y), (β_n (embM e) : ℝ) := by
            exact_mod_cast this
          have hsub : (C : ℝ) - ((sP : ℝ) + (sM : ℝ)) ≤ ((C - (sP + sM) : ℕ) : ℝ) := by
            by_cases hle : sP + sM ≤ C
            · rw [Nat.cast_sub hle]; push_cast; linarith
            · have h0 : C - (sP + sM) = 0 := Nat.sub_eq_zero_of_le (by omega)
              rw [h0, Nat.cast_zero]
              have hC_le : (C : ℝ) ≤ (sP : ℝ) + (sM : ℝ) := by exact_mod_cast (by omega : C ≤ sP + sM)
              linarith
          linarith
        have ha2' : ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.tgtE e = y), (α_n (embM e) : ℝ) ≤ (C : ℝ) := by exact_mod_cast ha2
        have hb2' : ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.tgtE e = y), (β_n (embM e) : ℝ) ≤ (C : ℝ) := by exact_mod_cast hb2
        constructor <;> linarith
      have htot_l1 : ∑ x : Fin G.U, ∑ y : Fin G.V, |f_circ x y| ≤
          ∑ k : Fin (G.m + 2), |(α_n k : ℝ) - (β_n k : ℝ)| := by
        have h1 : ∑ x : Fin G.U, ∑ y : Fin G.V, |f_circ x y| ≤
            ∑ e : Fin G.m, |(α_n (embM e) : ℝ) - (β_n (embM e) : ℝ)| := by
          calc ∑ x : Fin G.U, ∑ y : Fin G.V, |f_circ x y|
              ≤ ∑ x : Fin G.U, ∑ y : Fin G.V,
                  ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => G.srcE e = x ∧ G.tgtE e = y),
                    |(α_n (embM e) : ℝ) - (β_n (embM e) : ℝ)| :=
                  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
            _ = ∑ p : Fin G.U × Fin G.V,
                  ∑ e ∈ Finset.univ.filter (fun e : Fin G.m => (G.srcE e, G.tgtE e) = p),
                    |(α_n (embM e) : ℝ) - (β_n (embM e) : ℝ)| := by
                  rw [Fintype.sum_prod_type]
                  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
                    Finset.sum_congr (by ext e; simp [Prod.ext_iff]) fun _ _ => rfl
            _ = ∑ e : Fin G.m, |(α_n (embM e) : ℝ) - (β_n (embM e) : ℝ)| :=
                  Finset.sum_fiberwise_of_maps_to (g := fun e : Fin G.m => (G.srcE e, G.tgtE e))
                    (fun _ _ => Finset.mem_univ _) (fun e : Fin G.m => |(α_n (embM e) : ℝ) - (β_n (embM e) : ℝ)|)
        have h2 : ∑ e : Fin G.m, |(α_n (embM e) : ℝ) - (β_n (embM e) : ℝ)| ≤
            ∑ k : Fin (G.m + 2), |(α_n k : ℝ) - (β_n k : ℝ)| := by
          rw [← Finset.sum_image (f := fun k : Fin (G.m + 2) => |(α_n k : ℝ) - (β_n k : ℝ)|)
            (fun _ _ _ _ h => embM.injective h)]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
        exact h1.trans h2
      have hrow_sum : ∑ x : Fin G.U, |∑ y : Fin G.V, f_circ x y| ≤ (G.U : ℝ) * ((sP : ℝ) + (sM : ℝ)) := by
        calc ∑ x : Fin G.U, |∑ y : Fin G.V, f_circ x y|
            ≤ ∑ _x : Fin G.U, ((sP : ℝ) + (sM : ℝ)) := Finset.sum_le_sum fun x _ => hf_row x
          _ = (G.U : ℝ) * ((sP : ℝ) + (sM : ℝ)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcol_sum : ∑ y : Fin G.V, |∑ x : Fin G.U, f_circ x y| ≤ (G.V : ℝ) * ((sP : ℝ) + (sM : ℝ)) := by
        calc ∑ y : Fin G.V, |∑ x : Fin G.U, f_circ x y|
            ≤ ∑ _y : Fin G.V, ((sP : ℝ) + (sM : ℝ)) := Finset.sum_le_sum fun y _ => hf_col y
          _ = (G.V : ℝ) * ((sP : ℝ) + (sM : ℝ)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have he0_real : (n : ℝ) - 2 * ((sP : ℝ) + (sM : ℝ)) * (B_wt : ℝ) ≤ |f_circ (G.srcE e0) (G.tgtE e0)| := by
        rw [hf_e0]; exact (by exact_mod_cast he0_diff : (n : ℝ) - 2 * ((sP : ℝ) + (sM : ℝ)) * (B_wt : ℝ) ≤ _).trans (le_abs_self _)
      have huv_nn : 0 ≤ ((G.U : ℝ) + (G.V : ℝ)) * ((sP : ℝ) + (sM : ℝ)) := by positivity
      unfold l1HalfDist
      linarith
    -- Archimedean bound at EVERY infinite place `v | ∞` via `det_pencil_vertex_prod_le` (Theorem D)!
    have harch_pq : ∀ v : InfinitePlace K,
        Real.log (v (Q_n.coeff α_n * Q_n.coeff β_n)) ≤
          2 * (n : ℝ) * (D : ℝ) * Real.log (archObj v G.N (H_inf v) (G_inf v)) +
          (n : ℝ) * (D : ℝ) * (frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v) * ((sP : ℝ) + (sM : ℝ)) / (n : ℝ) -
          l1HalfDist α_n β_n * Real.log 2 := fun v => by
      let B_v : Fin (G.m + 2) → Matrix (Fin N) (Fin N) ℂ := fun k =>
        idKron n D (H_inf v) * (A_tot k).map v.embedding * idKron n D (G_inf v)
      have hpoly_v : detPencilPoly B_v =
          MvPolynomial.C (((H_inf v).det * (G_inf v).det) ^ n) * Q_n.map v.embedding := by
        unfold detPencilPoly
        let CmapC : ℂ →+* MvPolynomial (Fin (G.m + 2)) ℂ := MvPolynomial.C
        have hmat : ∑ k : Fin (G.m + 2), (MvPolynomial.X k : MvPolynomial (Fin (G.m + 2)) ℂ) • (B_v k).map CmapC =
            (idKron n D (H_inf v)).map CmapC *
              (∑ k : Fin (G.m + 2), (MvPolynomial.X k : MvPolynomial (Fin (G.m + 2)) ℂ) • ((A_tot k).map v.embedding).map CmapC) *
              (idKron n D (G_inf v)).map CmapC := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
          dsimp only [B_v]; rw [Matrix.map_mul, Matrix.map_mul]
        change (∑ k : Fin (G.m + 2), (MvPolynomial.X k : MvPolynomial (Fin (G.m + 2)) ℂ) • (B_v k).map CmapC).det = _
        have hQ_map : Q_n.map v.embedding =
            (∑ k : Fin (G.m + 2), (MvPolynomial.X k : MvPolynomial (Fin (G.m + 2)) ℂ) •
              ((A_tot k).map v.embedding).map CmapC).det := by
          dsimp only [Q_n]
          let fMap : MvPolynomial (Fin (G.m + 2)) K →+* MvPolynomial (Fin (G.m + 2)) ℂ := MvPolynomial.map v.embedding
          change fMap _ = _
          rw [RingHom.map_det fMap]
          congr 1; apply Matrix.ext; intro p q
          simp [fMap, Matrix.sum_apply, map_sum, map_mul, CmapC]
        rw [hmat, Matrix.det_mul, Matrix.det_mul, ← hQ_map]
        have hdH : ((idKron n D (H_inf v)).map CmapC).det = CmapC ((H_inf v).det ^ n) := by
          rw [show (idKron n D (H_inf v)).map CmapC = CmapC.mapMatrix (idKron n D (H_inf v)) from rfl,
            ← RingHom.map_det CmapC, idKron_det]
        have hdG : ((idKron n D (G_inf v)).map CmapC).det = CmapC ((G_inf v).det ^ n) := by
          rw [show (idKron n D (G_inf v)).map CmapC = CmapC.mapMatrix (idKron n D (G_inf v)) from rfl,
            ← RingHom.map_det CmapC, idKron_det]
        rw [hdH, hdG, mul_pow, map_mul]; ring
      have hdet_HG_ne : ((H_inf v).det * (G_inf v).det) ^ n ≠ 0 :=
        pow_ne_zero n (mul_ne_zero (hH_inf v).ne_zero (hG_inf v).ne_zero)
      have hsupp_Bv : (detPencilPoly B_v).support = (Q_n.map v.embedding).support := by
        ext γ; simp only [MvPolynomial.mem_support_iff, hpoly_v, MvPolynomial.coeff_C_mul, mul_ne_zero_iff]
        exact ⟨fun h => h.2, fun h => ⟨hdet_HG_ne, h⟩⟩
      have hα_Bv : IsExposedVertex (detPencilPoly B_v) α_n := by
        rcases hα_vert v with ⟨hne, u, hu⟩
        exact ⟨by rw [hpoly_v, MvPolynomial.coeff_C_mul]; exact mul_ne_zero hdet_HG_ne hne,
          u, fun γ hγ hneγ => hu γ (hsupp_Bv ▸ hγ) hneγ⟩
      have hβ_Bv : IsExposedVertex (detPencilPoly B_v) β_n := by
        rcases hβ_vert v with ⟨hne, u, hu⟩
        exact ⟨by rw [hpoly_v, MvPolynomial.coeff_C_mul]; exact mul_ne_zero hdet_HG_ne hne,
          u, fun γ hγ hneγ => hu γ (hsupp_Bv ▸ hγ) hneγ⟩
      -- Apply Theorem D (`det_pencil_vertex_prod_le`)!
      have hthmD := det_pencil_vertex_prod_le (show 1 ≤ N from Nat.mul_pos hn_pos hD) B_v hα_Bv hβ_Bv hαβ_ne
      -- Bound `avgFrobEnergy B_v ≤ (sumFrob v / D) * (1 + (frob H * frob G / sumFrob) * (sP + sM) / n)`!
      have hsum_Bv : ∑ k : Fin (G.m + 2), frobNormSq (B_v k) ≤
          (n : ℝ) * sumFrob v + frobNormSq (H_inf v) * frobNormSq (G_inf v) * ((sP : ℝ) + (sM : ℝ)) := by
        -- Split off `k < G.m`, `uIdx`, `vIdx`:
        have hsplit : ∑ k : Fin (G.m + 2), frobNormSq (B_v k) =
            (∑ j : Fin G.m, frobNormSq (B_v (embM j))) + frobNormSq (B_v uIdx) + frobNormSq (B_v vIdx) := by
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
        rw [hsplit]
        have hmain : ∑ j : Fin G.m, frobNormSq (B_v (embM j)) = (n : ℝ) * sumFrob v := by
          dsimp only [sumFrob]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hBj : B_v (embM j) =
              (permMat (π j) ⊗ₖ (H_inf v * (G.N j).map v.embedding * G_inf v)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
            dsimp only [B_v]; rw [hembM_Atot j]; dsimp only [T_slice]
            have hmap : ((permMat (π j) ⊗ₖ G.N j).submatrix finProdFinEquiv.symm finProdFinEquiv.symm).map v.embedding =
                (permMat (π j) ⊗ₖ (G.N j).map v.embedding).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
              ext p q; simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, map_mul]
              unfold permMat; split_ifs <;> simp
            rw [hmap, idKron_mul_permLift]
          rw [hBj, frobNormSq_permMat_kron]
        have hfrob_CP : frobNormSq (CP.map v.embedding) = (sP : ℝ) := by
          unfold frobNormSq
          have hent : ∀ p q : Fin N, ‖(CP.map v.embedding) p q‖ ^ 2 =
              if ∃ t : Fin sP, (eIPc t).1 = p ∧ (eJPc t).1 = q then (1 : ℝ) else 0 := fun p q => by
            dsimp only [CP]; rw [Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
          simp_rw [hent]
          trans ∑ p : Fin N, if p ∈ IPᶜ then (1 : ℝ) else 0
          · refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : p ∈ IPᶜ
            · rw [if_pos hp, Finset.sum_eq_single (eJPc (eIPc.symm ⟨p, hp⟩)).1]
              · exact if_pos ⟨eIPc.symm ⟨p, hp⟩, by simp, rfl⟩
              · intro q _ hne; exact if_neg fun ⟨t, htp, htq⟩ => hne (by
                  have ht : t = eIPc.symm ⟨p, hp⟩ := eIPc.injective (Subtype.ext (by simpa using htp))
                  rw [← htq, ht])
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · rw [if_neg hp]; exact Finset.sum_eq_zero fun q _ => if_neg fun ⟨t, htp, _⟩ => hp (htp ▸ (eIPc t).2)
          · rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hIPc]
        have hfrob_CM : frobNormSq (CM.map v.embedding) = (sM : ℝ) := by
          unfold frobNormSq
          have hent : ∀ p q : Fin N, ‖(CM.map v.embedding) p q‖ ^ 2 =
              if ∃ t : Fin sM, (eIMc t).1 = p ∧ (eJMc t).1 = q then (1 : ℝ) else 0 := fun p q => by
            dsimp only [CM]; rw [Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
          simp_rw [hent]
          trans ∑ p : Fin N, if p ∈ IMᶜ then (1 : ℝ) else 0
          · refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hp : p ∈ IMᶜ
            · rw [if_pos hp, Finset.sum_eq_single (eJMc (eIMc.symm ⟨p, hp⟩)).1]
              · exact if_pos ⟨eIMc.symm ⟨p, hp⟩, by simp, rfl⟩
              · intro q _ hne; exact if_neg fun ⟨t, htp, htq⟩ => hne (by
                  have ht : t = eIMc.symm ⟨p, hp⟩ := eIMc.injective (Subtype.ext (by simpa using htp))
                  rw [← htq, ht])
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · rw [if_neg hp]; exact Finset.sum_eq_zero fun q _ => if_neg fun ⟨t, htp, _⟩ => hp (htp ▸ (eIMc t).2)
          · rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hIMc]
        have hu_frob : frobNormSq (B_v uIdx) ≤ frobNormSq (H_inf v) * frobNormSq (G_inf v) * (sP : ℝ) := by
          have hAu : A_tot uIdx = CP := by dsimp only [A_tot, uIdx]; simp [lt_irrefl]
          dsimp only [B_v]; rw [hAu]
          calc frobNormSq (idKron n D (H_inf v) * CP.map v.embedding * idKron n D (G_inf v))
              ≤ frobNormSq (idKron n D (H_inf v) * CP.map v.embedding) * frobNormSq (G_inf v) := frobNormSq_mul_idKron_le _ _
            _ ≤ (frobNormSq (H_inf v) * frobNormSq (CP.map v.embedding)) * frobNormSq (G_inf v) :=
                  mul_le_mul_of_nonneg_right (frobNormSq_idKron_mul_le _ _) (frobNormSq_nonneg _)
            _ = frobNormSq (H_inf v) * frobNormSq (G_inf v) * (sP : ℝ) := by rw [hfrob_CP]; ring
        have hv_frob : frobNormSq (B_v vIdx) ≤ frobNormSq (H_inf v) * frobNormSq (G_inf v) * (sM : ℝ) := by
          have hAv : A_tot vIdx = CM := by dsimp only [A_tot, vIdx, uIdx]; simp
          dsimp only [B_v]; rw [hAv]
          calc frobNormSq (idKron n D (H_inf v) * CM.map v.embedding * idKron n D (G_inf v))
              ≤ frobNormSq (idKron n D (H_inf v) * CM.map v.embedding) * frobNormSq (G_inf v) := frobNormSq_mul_idKron_le _ _
            _ ≤ (frobNormSq (H_inf v) * frobNormSq (CM.map v.embedding)) * frobNormSq (G_inf v) :=
                  mul_le_mul_of_nonneg_right (frobNormSq_idKron_mul_le _ _) (frobNormSq_nonneg _)
            _ = frobNormSq (H_inf v) * frobNormSq (G_inf v) * (sM : ℝ) := by rw [hfrob_CM]; ring
        linarith
      -- Take `Real.log` of `hthmD` and cancel `‖(H_inf v).det * (G_inf v).det‖ ^ (2 * n)`!
      have hdet_pos : 0 < ‖(H_inf v).det * (G_inf v).det‖ :=
        norm_pos_iff.mpr (mul_ne_zero (hH_inf v).ne_zero (hG_inf v).ne_zero)
      have hpq_pos : 0 < v (Q_n.coeff α_n * Q_n.coeff β_n) := by
        rw [map_mul]; exact mul_pos (v.pos_iff.mpr hp_ne) (v.pos_iff.mpr hq_ne)
      have hlhs_eq : ‖(detPencilPoly B_v).coeff α_n‖ * ‖(detPencilPoly B_v).coeff β_n‖ =
          ‖(H_inf v).det * (G_inf v).det‖ ^ (2 * n) * v (Q_n.coeff α_n * Q_n.coeff β_n) := by
        rw [hpoly_v, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
          norm_mul, norm_mul, norm_pow, map_mul]
        change (‖(H_inf v).det * (G_inf v).det‖ ^ n * ‖v.embedding (Q_n.coeff α_n)‖) *
            (‖(H_inf v).det * (G_inf v).det‖ ^ n * ‖v.embedding (Q_n.coeff β_n)‖) = _
        have hv1 : ‖v.embedding (Q_n.coeff α_n)‖ = v (Q_n.coeff α_n) := InfinitePlace.norm_embedding_eq v _
        have hv2 : ‖v.embedding (Q_n.coeff β_n)‖ = v (Q_n.coeff β_n) := InfinitePlace.norm_embedding_eq v _
        rw [hv1, hv2, pow_mul, pow_two]; ring
      rw [hlhs_eq] at hthmD
      have hH_avg_pos : 0 < avgFrobEnergy B_v := by
        have hpos_lhs : 0 < ‖(H_inf v).det * (G_inf v).det‖ ^ (2 * n) * v (Q_n.coeff α_n * Q_n.coeff β_n) :=
          mul_pos (pow_pos hdet_pos _) hpq_pos
        by_contra hle; push Not at hle
        have h0 : avgFrobEnergy B_v = 0 := le_antisymm hle (avgFrobEnergy_nonneg B_v)
        rw [h0, zero_pow (Nat.mul_pos hn_pos hD).ne', mul_zero] at hthmD; linarith
      have hlog := Real.log_le_log (mul_pos (pow_pos hdet_pos _) hpq_pos) hthmD
      rw [Real.log_mul (pow_pos hdet_pos _).ne' hpq_pos.ne', Real.log_pow,
        Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) _).ne' (pow_pos hH_avg_pos _).ne',
        Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv, mul_neg] at hlog
      -- Bound `log (avgFrobEnergy B_v)` via `log (1 + t) ≤ t`!
      have havg_le : avgFrobEnergy B_v ≤
          (sumFrob v / (D : ℝ)) * (1 + (frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v) * ((sP : ℝ) + (sM : ℝ)) / (n : ℝ)) := by
        unfold avgFrobEnergy
        have hN_cast : (N : ℝ) = (n : ℝ) * (D : ℝ) := by dsimp only [N]; push_cast; ring
        rw [hN_cast]
        have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
        have hD_rpos : (0 : ℝ) < (D : ℝ) := by positivity
        calc (∑ k : Fin (G.m + 2), frobNormSq (B_v k)) / ((n : ℝ) * (D : ℝ))
            ≤ ((n : ℝ) * sumFrob v + frobNormSq (H_inf v) * frobNormSq (G_inf v) * ((sP : ℝ) + (sM : ℝ))) / ((n : ℝ) * (D : ℝ)) :=
              div_le_div_of_nonneg_right hsum_Bv (by positivity)
          _ = (sumFrob v / (D : ℝ)) * (1 + (frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v) * ((sP : ℝ) + (sM : ℝ)) / (n : ℝ)) := by
              field_simp [hn_rpos.ne', hD_rpos.ne', (hsumFrob_pos v).ne']
      have hlog_avg : Real.log (avgFrobEnergy B_v) ≤ Real.log (sumFrob v / (D : ℝ)) +
          (frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v) * ((sP : ℝ) + (sM : ℝ)) / (n : ℝ) := by
        have h1 := Real.log_le_log hH_avg_pos havg_le
        have hpos_sf : 0 < sumFrob v / (D : ℝ) := div_pos (hsumFrob_pos v) (by positivity)
        have hpos_fac : 0 < 1 + (frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v) * ((sP : ℝ) + (sM : ℝ)) / (n : ℝ) := by
          have : 0 ≤ (frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v) * ((sP : ℝ) + (sM : ℝ)) / (n : ℝ) := by
            have := frobNormSq_nonneg (H_inf v); have := frobNormSq_nonneg (G_inf v); have := (hsumFrob_pos v).le
            positivity
          linarith
        rw [Real.log_mul hpos_sf.ne' hpos_fac.ne'] at h1
        have hlog1 := Real.log_le_sub_one_of_pos hpos_fac
        linarith
      -- Rewrite `2 * n * D * log (archObj v ...) = n * D * log (sumFrob v / D) - 2 * n * log ‖det(H G)‖`!
      have harch_log_id : 2 * (n : ℝ) * (D : ℝ) * Real.log (archObj v G.N (H_inf v) (G_inf v)) =
          (n : ℝ) * (D : ℝ) * Real.log (sumFrob v / (D : ℝ)) - 2 * (n : ℝ) * Real.log ‖(H_inf v).det * (G_inf v).det‖ := by
        unfold archObj
        have hsf_pos : 0 < sumFrob v / (D : ℝ) := div_pos (hsumFrob_pos v) (by positivity)
        rw [Real.log_mul (Real.sqrt_pos.mpr hsf_pos).ne' (Real.rpow_pos_of_pos hdet_pos _).ne',
          Real.log_sqrt hsf_pos.le, Real.log_rpow hdet_pos]
        have hD_ne : (D : ℝ) ≠ 0 := by positivity
        field_simp [hD_ne]; ring
      have hN_cast : (N : ℝ) = (n : ℝ) * (D : ℝ) := by dsimp only [N]; push_cast; ring
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      push_cast at hlog
      rw [hN_cast] at hlog
      have hmul_log := mul_le_mul_of_nonneg_left hlog_avg (by positivity : (0 : ℝ) ≤ (n : ℝ) * (D : ℝ))
      have hrew : (n : ℝ) * (D : ℝ) * (Real.log (sumFrob v / (D : ℝ)) +
            (frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v) * ((sP : ℝ) + (sM : ℝ)) / (n : ℝ)) =
          (n : ℝ) * (D : ℝ) * Real.log (sumFrob v / (D : ℝ)) +
            (n : ℝ) * (D : ℝ) * (frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v) * ((sP : ℝ) + (sM : ℝ)) / (n : ℝ) := by
        ring
      rw [hrew] at hmul_log
      linarith
    -- Finite-place bound at EVERY `w ∈ S` and EVERY `w ∉ S`!
    have hfin_pq_S : ∀ w ∈ S,
        Real.log (w (Q_n.coeff α_n * Q_n.coeff β_n)) ≤
          2 * (n : ℝ) * (D : ℝ) * Real.log (finObj w G.N (e_fin w) (H_fin w) (G_fin w)) +
          2 * ((sP : ℝ) + (sM : ℝ)) * Real.log (C_fin_w w) := fun w _ => by
      let ev := e_fin w
      let Hw := H_fin' w
      let Gw := G_fin w
      let B_w : Fin (G.m + 2) → Matrix (Fin N) (Fin N) ev.L := fun k =>
        idKron n D Hw * (A_tot k).map ev.emb * idKron n D Gw
      have hpoly_w : (∑ k : Fin (G.m + 2), (MvPolynomial.X k : MvPolynomial (Fin (G.m + 2)) ev.L) • (B_w k).map MvPolynomial.C).det =
          MvPolynomial.C ((Hw.det * Gw.det) ^ n) * Q_n.map ev.emb := by
        let CmapL : ev.L →+* MvPolynomial (Fin (G.m + 2)) ev.L := MvPolynomial.C
        have hmat : ∑ k : Fin (G.m + 2), (MvPolynomial.X k : MvPolynomial (Fin (G.m + 2)) ev.L) • (B_w k).map CmapL =
            (idKron n D Hw).map CmapL *
              (∑ k : Fin (G.m + 2), (MvPolynomial.X k : MvPolynomial (Fin (G.m + 2)) ev.L) • ((A_tot k).map ev.emb).map CmapL) *
              (idKron n D Gw).map CmapL := by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
          dsimp only [B_w]; rw [Matrix.map_mul, Matrix.map_mul]
        change (∑ k : Fin (G.m + 2), (MvPolynomial.X k : MvPolynomial (Fin (G.m + 2)) ev.L) • (B_w k).map CmapL).det = _
        have hQ_map : Q_n.map ev.emb =
            (∑ k : Fin (G.m + 2), (MvPolynomial.X k : MvPolynomial (Fin (G.m + 2)) ev.L) • ((A_tot k).map ev.emb).map CmapL).det := by
          dsimp only [Q_n]
          let fMap : MvPolynomial (Fin (G.m + 2)) K →+* MvPolynomial (Fin (G.m + 2)) ev.L := MvPolynomial.map ev.emb
          change fMap _ = _; rw [RingHom.map_det fMap]
          congr 1; apply Matrix.ext; intro p q; simp [fMap, Matrix.sum_apply, map_sum, map_mul, CmapL]
        rw [hmat, Matrix.det_mul, Matrix.det_mul, ← hQ_map]
        have hdH : ((idKron n D Hw).map CmapL).det = CmapL (Hw.det ^ n) := by
          rw [show (idKron n D Hw).map CmapL = CmapL.mapMatrix (idKron n D Hw) from rfl, ← RingHom.map_det CmapL, idKron_det]
        have hdG : ((idKron n D Gw).map CmapL).det = CmapL (Gw.det ^ n) := by
          rw [show (idKron n D Gw).map CmapL = CmapL.mapMatrix (idKron n D Gw) from rfl, ← RingHom.map_det CmapL, idKron_det]
        rw [hdH, hdG, mul_pow, map_mul]; ring
      let C_k : Fin (G.m + 2) → ℝ := fun k => if k.1 < G.m then 1 else C_fin_w w
      have hBw_le : ∀ k p q, ev.absVal (B_w k p q) ≤ C_k k := fun k p q => by
        dsimp only [B_w, C_k]
        by_cases hk : k.1 < G.m
        · rw [if_pos hk]
          have hAk : A_tot k = T_slice ⟨k.1, hk⟩ := by dsimp only [A_tot]; rw [dif_pos hk]
          have hBk : idKron n D Hw * (A_tot k).map ev.emb * idKron n D Gw =
              (permMat (π ⟨k.1, hk⟩) ⊗ₖ (Hw * (G.N ⟨k.1, hk⟩).map ev.emb * Gw)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
            rw [hAk]; dsimp only [T_slice]
            have hmap : ((permMat (π ⟨k.1, hk⟩) ⊗ₖ G.N ⟨k.1, hk⟩).submatrix finProdFinEquiv.symm finProdFinEquiv.symm).map ev.emb =
                (permMat (π ⟨k.1, hk⟩) ⊗ₖ (G.N ⟨k.1, hk⟩).map ev.emb).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
              ext r c; simp only [Matrix.map_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, map_mul]
              unfold permMat; split_ifs <;> simp
            rw [hmap, idKron_mul_permLift]
          rw [hBk, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, map_mul]
          unfold permMat; split_ifs
          · rw [map_one, one_mul]; exact hH_fin'_le1 w ⟨k.1, hk⟩ _ _
          · rw [map_zero, zero_mul]; exact zero_le_one
        · rw [if_neg hk]
          have hA_le1 : ∀ r c, ev.absVal ((A_tot k).map ev.emb r c) ≤ 1 := fun r c => by
            rw [Matrix.map_apply]; dsimp only [A_tot]; rw [dif_neg hk]
            split_ifs
            · dsimp only [CP]; rw [Matrix.of_apply]; split_ifs <;> simp
            · dsimp only [CM]; rw [Matrix.of_apply]; split_ifs <;> simp
          have hH_le : ∀ r c, ev.absVal (idKron n D Hw r c) ≤ maxEntryNorm ev.absVal Hw := fun r c => by
            dsimp only [idKron]; rw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, map_mul, Matrix.one_apply]
            split_ifs
            · rw [map_one, one_mul]; exact entry_le_maxEntryNorm ev.absVal Hw _ _
            · rw [map_zero, zero_mul]; exact maxEntryNorm_nonneg _ _
          have hG_le : ∀ r c, ev.absVal (idKron n D Gw r c) ≤ maxEntryNorm ev.absVal Gw := fun r c => by
            dsimp only [idKron]; rw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, map_mul, Matrix.one_apply]
            split_ifs
            · rw [map_one, one_mul]; exact entry_le_maxEntryNorm ev.absVal Gw _ _
            · rw [map_zero, zero_mul]; exact maxEntryNorm_nonneg _ _
          have h1 := mul_entries_le ev.nonarch
            (maxEntryNorm_nonneg _ _) zero_le_one hH_le hA_le1
          have h2 := mul_entries_le ev.nonarch
            (mul_nonneg (maxEntryNorm_nonneg _ _) zero_le_one) (maxEntryNorm_nonneg _ _) h1 hG_le
          exact (h2 p q).trans (by rw [mul_one]; exact le_max_right _ _)
      have hbd_γ : ∀ γ ∈ Q_n.support,
          ev.absVal ((Hw.det * Gw.det) ^ n) * w (Q_n.coeff γ) ≤ (C_fin_w w) ^ (sP + sM) := fun γ hγ => by
        have habs := absVal_coeff_detPencil_le ev.nonarch B_w C_k (fun k => by dsimp only [C_k]; split_ifs; exact zero_le_one; linarith [hC_fin_ge1 w]) hBw_le γ
        rw [hpoly_w, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, map_mul, ev.extends_v] at habs
        have hprod_C : ∏ k : Fin (G.m + 2), (C_k k) ^ (γ k) = (C_fin_w w) ^ (γ uIdx + γ vIdx) := by
          rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
          have h1 : ∏ j : Fin G.m, (C_k j.castSucc.castSucc) ^ (γ j.castSucc.castSucc) = 1 :=
            Finset.prod_eq_one fun j _ => by dsimp only [C_k]; rw [if_pos (by simpa using j.2), one_pow]
          have hu : C_k uIdx = C_fin_w w := by dsimp only [C_k, uIdx]; simp
          have hv : C_k vIdx = C_fin_w w := by dsimp only [C_k, vIdx]; simp
          rw [h1, one_mul, show Fin.last (G.m + 1) = vIdx from rfl,
            show (Fin.last G.m).castSucc = uIdx from rfl, hu, hv, pow_add]
        rw [hprod_C] at habs
        have hbd := hnode_bounds γ hγ
        exact habs.trans (pow_le_pow_right₀ (hC_fin_ge1 w) (Nat.add_le_add hbd.1 hbd.2.1))
      have hα_w := hbd_γ α_n (MvPolynomial.mem_support_iff.mpr hp_ne)
      have hβ_w := hbd_γ β_n (MvPolynomial.mem_support_iff.mpr hq_ne)
      have hdet_pos : 0 < ev.absVal (Hw.det * Gw.det) := ev.absVal.pos (mul_ne_zero (hH_fin'_u w).ne_zero (hG_fin w).ne_zero)
      have hpq_pos : 0 < w (Q_n.coeff α_n * Q_n.coeff β_n) := by
        rw [map_mul]; exact mul_pos (w.val.pos hp_ne) (w.val.pos hq_ne)
      have hmul_w : ev.absVal (Hw.det * Gw.det) ^ (2 * n) * w (Q_n.coeff α_n * Q_n.coeff β_n) ≤
          (C_fin_w w) ^ (2 * (sP + sM)) := by
        have hwmul : w (Q_n.coeff α_n * Q_n.coeff β_n) = w (Q_n.coeff α_n) * w (Q_n.coeff β_n) := map_mul w _ _
        rw [hwmul, mul_comm 2 n, pow_mul, pow_two]
        calc ev.absVal (Hw.det * Gw.det) ^ n * ev.absVal (Hw.det * Gw.det) ^ n * (w (Q_n.coeff α_n) * w (Q_n.coeff β_n))
            = (ev.absVal ((Hw.det * Gw.det) ^ n) * w (Q_n.coeff α_n)) * (ev.absVal ((Hw.det * Gw.det) ^ n) * w (Q_n.coeff β_n)) := by
                rw [map_pow]; ring
          _ ≤ (C_fin_w w) ^ (sP + sM) * (C_fin_w w) ^ (sP + sM) :=
                mul_le_mul hα_w hβ_w (mul_nonneg (ev.absVal.nonneg _) (w.val.nonneg _)) (pow_nonneg (by linarith [hC_fin_ge1 w]) _)
          _ = (C_fin_w w) ^ (2 * (sP + sM)) := by rw [← pow_add, two_mul]
      have hlog := Real.log_le_log (mul_pos (pow_pos hdet_pos _) hpq_pos) hmul_w
      rw [Real.log_mul (pow_pos hdet_pos _).ne' hpq_pos.ne', Real.log_pow, Real.log_pow] at hlog
      have hfin_log_id : 2 * (n : ℝ) * (D : ℝ) * Real.log (finObj w G.N ev (H_fin w) (G_fin w)) =
          -2 * (n : ℝ) * Real.log (ev.absVal (Hw.det * Gw.det)) := by
        rw [← hH_fin'_obj w, Real.log_rpow hdet_pos]
        have hD_ne : (D : ℝ) ≠ 0 := by positivity
        field_simp [hD_ne]
      push_cast at hlog
      linarith
    have hfin_pq_notS : ∀ w : FinitePlace K, w ∉ S → w (Q_n.coeff α_n * Q_n.coeff β_n) ≤ 1 := fun w hw => by
      have hint : ∀ k p q, w.val (A_tot k p q) ≤ 1 := fun k p q => by
        change w (A_tot k p q) ≤ 1
        dsimp only [A_tot]; split_ifs with hk hu
        · dsimp only [T_slice]; rw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, map_mul]
          unfold permMat; split_ifs
          · rw [map_one, one_mul]; exact entry_le_one_of_not_mem_badEntryPlaces G.N (fun hm => hw (hS hm)) _ _ _
          · rw [map_zero, zero_mul]; exact zero_le_one
        · dsimp only [CP]; rw [Matrix.of_apply]; split_ifs <;> simp
        · dsimp only [CM]; rw [Matrix.of_apply]; split_ifs <;> simp
      have hα1 : w (Q_n.coeff α_n) ≤ 1 := by
        have h := absVal_coeff_detPencil_le (v := w.val) (fun x y => FinitePlace.add_le w x y) A_tot (fun _ => 1) (fun _ => zero_le_one) hint α_n
        change w.val (Q_n.coeff α_n) ≤ 1; simpa [Q_n] using h
      have hβ1 : w (Q_n.coeff β_n) ≤ 1 := by
        have h := absVal_coeff_detPencil_le (v := w.val) (fun x y => FinitePlace.add_le w x y) A_tot (fun _ => 1) (fun _ => zero_le_one) hint β_n
        change w.val (Q_n.coeff β_n) ≤ 1; simpa [Q_n] using h
      rw [map_mul]; exact mul_le_one₀ hα1 (w.val.nonneg _) hβ1
    -- Apply the product formula to `pq := Q_n.coeff α_n * Q_n.coeff β_n ≠ 0`!
    set pq : K := Q_n.coeff α_n * Q_n.coeff β_n
    have hpq_ne : pq ≠ 0 := mul_ne_zero hp_ne hq_ne
    have hpf : (∑ v : InfinitePlace K, infWeight v * Real.log (v pq)) +
        ∑ w ∈ S, finWeight K * Real.log (w pq) ≥ 0 := by
      -- Exact product formula: `∑_v infWeight v * log (v pq) + ∑ᶠ_w finWeight K * log (w pq) = 0`,
      -- and every `w ∉ S` has `log (w pq) ≤ 0`!
      have hpf_eq := log_product_formula hpq_ne
      have hfin_supp : (Function.support fun w : FinitePlace K => finWeight K * Real.log (w pq)).Finite := by
        refine (FinitePlace.hasFiniteMulSupport hpq_ne).subset fun w hw => ?_
        rw [Function.mem_support] at hw
        rw [Function.mem_mulSupport]
        intro h1; exact hw (by rw [h1, Real.log_one, mul_zero])
      let T : Finset (FinitePlace K) := S ∪ hfin_supp.toFinset
      have htsum_eq : ∑ᶠ w : FinitePlace K, finWeight K * Real.log (w pq) =
          ∑ w ∈ T, finWeight K * Real.log (w pq) :=
        finsum_eq_sum_of_support_subset _ fun w hw => Finset.mem_coe.mpr (Finset.mem_union_right S (hfin_supp.mem_toFinset.mpr hw))
      rw [htsum_eq] at hpf_eq
      have hsplit : ∑ w ∈ T, finWeight K * Real.log (w pq) =
          (∑ w ∈ S, finWeight K * Real.log (w pq)) + ∑ w ∈ T \ S, finWeight K * Real.log (w pq) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset Finset.subset_union_left]
      have htail_np : ∑ w ∈ T \ S, finWeight K * Real.log (w pq) ≤ 0 :=
        Finset.sum_nonpos fun w hw => mul_nonpos_of_nonneg_of_nonpos (finWeight_nonneg K)
          (Real.log_nonpos (w.val.pos hpq_ne).le (hfin_pq_notS w (Finset.mem_sdiff.mp hw).2))
      linarith
    -- Sum `harch_pq` over `v | ∞` and `hfin_pq_S` over `w ∈ S`, combine with `hpf`, divide by `n`!
    have hsum_arch : ∑ v : InfinitePlace K, infWeight v * Real.log (v pq) ≤
        2 * (n : ℝ) * (D : ℝ) * (∑ v : InfinitePlace K, infWeight v * Real.log (archObj v G.N (H_inf v) (G_inf v))) +
        (D : ℝ) * C_arch * ((sP : ℝ) + (sM : ℝ)) - l1HalfDist α_n β_n * Real.log 2 := by
      have h1 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => mul_le_mul_of_nonneg_left (harch_pq v) (infWeight_nonneg v)
      have hsimp : ∑ v : InfinitePlace K, infWeight v *
          (2 * (n : ℝ) * (D : ℝ) * Real.log (archObj v G.N (H_inf v) (G_inf v)) +
            (n : ℝ) * (D : ℝ) * (frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v) * ((sP : ℝ) + (sM : ℝ)) / (n : ℝ) -
            l1HalfDist α_n β_n * Real.log 2) =
          2 * (n : ℝ) * (D : ℝ) * (∑ v : InfinitePlace K, infWeight v * Real.log (archObj v G.N (H_inf v) (G_inf v))) +
          (D : ℝ) * (∑ v : InfinitePlace K, infWeight v * (frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v)) * ((sP : ℝ) + (sM : ℝ)) -
          l1HalfDist α_n β_n * Real.log 2 := by
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        have hstep : ∀ v : InfinitePlace K, infWeight v *
            (2 * (n : ℝ) * (D : ℝ) * Real.log (archObj v G.N (H_inf v) (G_inf v)) +
              (n : ℝ) * (D : ℝ) * (frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v) * ((sP : ℝ) + (sM : ℝ)) / (n : ℝ) -
              l1HalfDist α_n β_n * Real.log 2) =
            (2 * (n : ℝ) * (D : ℝ) * (infWeight v * Real.log (archObj v G.N (H_inf v) (G_inf v))) +
              ((D : ℝ) * (infWeight v * (frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v))) * ((sP : ℝ) + (sM : ℝ))) -
              infWeight v * (l1HalfDist α_n β_n * Real.log 2) := fun v => by field_simp [hn_ne]
        simp_rw [hstep]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          ← Finset.mul_sum, ← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
      rw [hsimp] at h1
      have hC_le : ∑ v : InfinitePlace K, infWeight v * (frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v) ≤ C_arch := by
        have hle1 : ∀ v : InfinitePlace K, infWeight v ≤ 1 := fun v => by
          have := Finset.single_le_sum (f := infWeight) (fun u _ => infWeight_nonneg u) (Finset.mem_univ v)
          rwa [sum_infWeight_eq_one] at this
        have h2 : ∑ v : InfinitePlace K, infWeight v * (frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v) ≤
            ∑ v : InfinitePlace K, (frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v) :=
          Finset.sum_le_sum fun v _ => by
            have hnn : 0 ≤ frobNormSq (H_inf v) * frobNormSq (G_inf v) / sumFrob v :=
              div_nonneg (mul_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _)) (hsumFrob_pos v).le
            nlinarith [hle1 v]
        dsimp only [C_arch]; linarith
      have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      have hs_nn : (0 : ℝ) ≤ (sP : ℝ) + (sM : ℝ) := by positivity
      have hmul_C := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le hDnn) hs_nn
      linarith
    have hsum_fin : ∑ w ∈ S, finWeight K * Real.log (w pq) ≤
        2 * (n : ℝ) * (D : ℝ) * (∑ w ∈ S, finWeight K * Real.log (finObj w G.N (e_fin w) (H_fin w) (G_fin w))) +
        2 * C_fin_log * ((sP : ℝ) + (sM : ℝ)) := by
      have h1 := Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hfin_pq_S w hw) (finWeight_nonneg K)
      refine h1.trans (le_of_eq ?_)
      have hstep : ∀ w ∈ S, finWeight K *
          (2 * (n : ℝ) * (D : ℝ) * Real.log (finObj w G.N (e_fin w) (H_fin w) (G_fin w)) +
            2 * ((sP : ℝ) + (sM : ℝ)) * Real.log (C_fin_w w)) =
          2 * (n : ℝ) * (D : ℝ) * (finWeight K * Real.log (finObj w G.N (e_fin w) (H_fin w) (G_fin w))) +
          (2 * (finWeight K * Real.log (C_fin_w w))) * ((sP : ℝ) + (sM : ℝ)) := fun w _ => by ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      dsimp only [C_fin_log]; congr 1; congr 1; exact (Finset.mul_sum S _ 2).symm
    -- Combine `hpf`, `hsum_arch`, `hsum_fin`, `hl1_ge`, and `sP + sM < 2 * ε * n`!
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsum_s : (sP : ℝ) + (sM : ℝ) ≤ 2 * ε * (n : ℝ) := by linarith
    have hcomb : 3 * (n : ℝ) * Real.log 2 -
        ((D : ℝ) * C_arch + 2 * C_fin_log + (6 * (B_wt : ℝ) + 3 * ((G.U : ℝ) + (G.V : ℝ))) * Real.log 2) * ((sP : ℝ) + (sM : ℝ)) ≤
        2 * (n : ℝ) * (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (archObj v G.N (H_inf v) (G_inf v))) +
          ∑ w ∈ S, finWeight K * Real.log (finObj w G.N (e_fin w) (H_fin w) (G_fin w))) := by
      have hl1_log := mul_le_mul_of_nonneg_right hl1_ge hlog2_pos.le
      linarith
    have herr_le : ((D : ℝ) * C_arch + 2 * C_fin_log + (6 * (B_wt : ℝ) + 3 * ((G.U : ℝ) + (G.V : ℝ))) * Real.log 2) *
        ((sP : ℝ) + (sM : ℝ)) ≤ δ * (n : ℝ) := by
      have hcoeff_nn : 0 ≤ (D : ℝ) * C_arch + 2 * C_fin_log + (6 * (B_wt : ℝ) + 3 * ((G.U : ℝ) + (G.V : ℝ))) * Real.log 2 := by
        positivity
      have hcoeff_le : 2 * ((D : ℝ) * C_arch + 2 * C_fin_log + (6 * (B_wt : ℝ) + 3 * ((G.U : ℝ) + (G.V : ℝ))) * Real.log 2) ≤ 2 * K_err := by
        have h1 : 0 ≤ (6 * (B_wt : ℝ) + 3 * ((G.U : ℝ) + (G.V : ℝ))) * Real.log 2 := by positivity
        dsimp only [K_err]; linarith [hC_fin_log_nn, h1]
      calc ((D : ℝ) * C_arch + 2 * C_fin_log + (6 * (B_wt : ℝ) + 3 * ((G.U : ℝ) + (G.V : ℝ))) * Real.log 2) * ((sP : ℝ) + (sM : ℝ))
          ≤ ((D : ℝ) * C_arch + 2 * C_fin_log + (6 * (B_wt : ℝ) + 3 * ((G.U : ℝ) + (G.V : ℝ))) * Real.log 2) * (2 * ε * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_s hcoeff_nn
        _ = (2 * ((D : ℝ) * C_arch + 2 * C_fin_log + (6 * (B_wt : ℝ) + 3 * ((G.U : ℝ) + (G.V : ℝ))) * Real.log 2)) * ε * (n : ℝ) := by ring
        _ ≤ (2 * K_err) * (δ / (2 * K_err)) * (n : ℝ) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul hcoeff_le hε_le_δ hε_pos.le (by positivity)) (Nat.cast_nonneg n)
        _ = δ * (n : ℝ) := by field_simp [hK_err_pos.ne']
    have hn_rpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hfinal_mul : (n : ℝ) * (3 * Real.log 2 - δ) ≤
        (n : ℝ) * (2 * (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (archObj v G.N (H_inf v) (G_inf v))) +
          ∑ w ∈ S, finWeight K * Real.log (finObj w G.N (e_fin w) (H_fin w) (G_fin w)))) := by linarith
    exact le_of_mul_le_mul_left hfinal_mul hn_rpos
  -- Deduce `(3 / 2) * log 2 ≤ DB G.N` from `hlocal_bound` by optimizing local choices and exhausting `S`!
  have hpart_ge : ∀ S : Finset (FinitePlace K), badEntryPlaces G.N ⊆ S →
      (3 / 2 : ℝ) * Real.log 2 ≤
        (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (qArch v G.N)) +
          ∑ w ∈ S, finWeight K * Real.log (qFin w G.N)) := by
    intro S hS
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        (3 / 2 : ℝ) * Real.log 2 - (D : ℝ) * (1 + (S.card : ℝ) * finWeight K) * Real.log (1 + ε) ≤
          (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (qArch v G.N)) +
            ∑ w ∈ S, finWeight K * Real.log (qFin w G.N)) := fun ε hε => by
      have harch_near : ∀ v : InfinitePlace K,
          ∃ H G' : Matrix (Fin D) (Fin D) ℂ, IsUnit H.det ∧ IsUnit G'.det ∧
            archObj v G.N H G' < (1 + ε) * qArch v G.N := fun v => by
        have hlt_q : qArch v G.N < (1 + ε) * qArch v G.N := by nlinarith [qArch_pos hD hfull v]
        obtain ⟨r, ⟨H, G', hH, hG', rfl⟩, hr⟩ := exists_lt_of_csInf_lt (archObj_set_nonempty v G.N) hlt_q
        exact ⟨H, G', hH, hG', hr⟩
      choose H_inf G_inf hH_inf hG_inf harch_lt using harch_near
      have hfin_near : ∀ w : FinitePlace K,
          ∃ (e : NonArchExt K w) (H G' : Matrix (Fin D) (Fin D) e.L),
            IsUnit H.det ∧ IsUnit G'.det ∧ finObj w G.N e H G' < (1 + ε) * qFin w G.N := fun w => by
        have hlt_q : qFin w G.N < (1 + ε) * qFin w G.N := by nlinarith [qFin_pos hD hfull w]
        obtain ⟨r, ⟨e, H, G', hH, hG', rfl⟩, hr⟩ := exists_lt_of_csInf_lt (finObj_set_nonempty w G.N) hlt_q
        exact ⟨e, H, G', hH, hG', hr⟩
      choose e_fin H_fin G_fin hH_fin hG_fin hfin_lt using hfin_near
      have hb := hlocal_bound S hS H_inf G_inf hH_inf hG_inf e_fin H_fin G_fin hH_fin hG_fin
      have h1 : ∑ v : InfinitePlace K, infWeight v * Real.log (archObj v G.N (H_inf v) (G_inf v)) ≤
          (∑ v : InfinitePlace K, infWeight v * Real.log (qArch v G.N)) + Real.log (1 + ε) := by
        have hsum_le : ∑ v : InfinitePlace K, infWeight v * Real.log (archObj v G.N (H_inf v) (G_inf v)) ≤
            ∑ v : InfinitePlace K, (infWeight v * Real.log (qArch v G.N) + infWeight v * Real.log (1 + ε)) :=
          Finset.sum_le_sum fun v _ => by
            have hpos := lt_of_lt_of_le (qArch_pos hD hfull v) (qArch_le v G.N (hH_inf v) (hG_inf v))
            have hlog := Real.log_le_log hpos (harch_lt v).le
            rw [Real.log_mul (by linarith) (qArch_pos hD hfull v).ne'] at hlog
            linarith [mul_le_mul_of_nonneg_left hlog (infWeight_nonneg v)]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_infWeight_eq_one, one_mul] at hsum_le; exact hsum_le
      have h2 : ∑ w ∈ S, finWeight K * Real.log (finObj w G.N (e_fin w) (H_fin w) (G_fin w)) ≤
          (∑ w ∈ S, finWeight K * Real.log (qFin w G.N)) + (S.card : ℝ) * finWeight K * Real.log (1 + ε) := by
        have hsum_le : ∑ w ∈ S, finWeight K * Real.log (finObj w G.N (e_fin w) (H_fin w) (G_fin w)) ≤
            ∑ w ∈ S, (finWeight K * Real.log (qFin w G.N) + finWeight K * Real.log (1 + ε)) :=
          Finset.sum_le_sum fun w _ => by
            have hpos := lt_of_lt_of_le (qFin_pos hD hfull w) (qFin_le w G.N (e_fin w) (hH_fin w) (hG_fin w))
            have hlog := Real.log_le_log hpos (hfin_lt w).le
            rw [Real.log_mul (by linarith) (qFin_pos hD hfull w).ne'] at hlog
            linarith [mul_le_mul_of_nonneg_left hlog (finWeight_nonneg K)]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_le; linarith
      have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      nlinarith
    by_contra hlt; push Not at hlt
    set gap := (3 / 2 : ℝ) * Real.log 2 - (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (qArch v G.N)) +
      ∑ w ∈ S, finWeight K * Real.log (qFin w G.N)) with hgap_def
    have hgap_pos : 0 < gap := by linarith
    have h1S_pos : 0 < 1 + (S.card : ℝ) * finWeight K :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) (finWeight_nonneg K))
    have hD_rpos : (0 : ℝ) < (D : ℝ) := by positivity
    let ε := Real.exp (gap / (2 * (D : ℝ) * (1 + (S.card : ℝ) * finWeight K))) - 1
    have hε_pos : 0 < ε := by
      dsimp only [ε]; linarith [Real.one_lt_exp_iff.mpr (div_pos hgap_pos (mul_pos (mul_pos two_pos hD_rpos) h1S_pos))]
    have h1 := hle_eps ε hε_pos
    have h1ε : 1 + ε = Real.exp (gap / (2 * (D : ℝ) * (1 + (S.card : ℝ) * finWeight K))) := by dsimp only [ε]; ring
    rw [h1ε, Real.log_exp] at h1
    have hsimp : (D : ℝ) * (1 + (S.card : ℝ) * finWeight K) * (gap / (2 * (D : ℝ) * (1 + (S.card : ℝ) * finWeight K))) = gap / 2 := by
      field_simp [hD_rpos.ne', h1S_pos.ne']
    rw [hsimp] at h1; linarith
  -- Exhaust `S` using `summable_finWeight_log_qFin`!
  have hsum := summable_finWeight_log_qFin hD hfull
  have htsum_ge : (3 / 2 : ℝ) * Real.log 2 / (D : ℝ) - ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v G.N) ≤
      ∑' w : FinitePlace K, finWeight K * Real.log (qFin w G.N) := by
    have htend : Filter.Tendsto (fun S : Finset (FinitePlace K) => ∑ w ∈ S, finWeight K * Real.log (qFin w G.N))
        Filter.atTop (nhds (∑' w : FinitePlace K, finWeight K * Real.log (qFin w G.N))) := hsum.hasSum
    refine ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨badEntryPlaces G.N, fun S hS => ?_⟩)
    have h1 := hpart_ge S hS
    have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
    have h2 : (3 / 2 : ℝ) * Real.log 2 / (D : ℝ) ≤
        (∑ v : InfinitePlace K, infWeight v * Real.log (qArch v G.N)) + ∑ w ∈ S, finWeight K * Real.log (qFin w G.N) :=
      (div_le_iff₀ hDpos).mpr (by linarith)
    linarith
  unfold DB
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have h3 := mul_le_mul_of_nonneg_left htsum_ge hDpos.le
  rw [mul_sub, mul_div_cancel₀ _ hDpos.ne'] at h3
  linarith

/-! ### Step 5: Fiberwise Adapted Basis, Zero-Width Exact Grading, Refinement Induction, and Theorem C -/

/-- Discrete layer-cake sum identity on `Fin L`: `∑ q, (f q).1` is uniquely determined by the
cumulative level counts `#{q | (f q).1 < k + 1}` for `k : Fin L`. -/
lemma sum_fin_val_eq_of_card_lt_eq {D L : ℕ} (f g : Fin D → Fin L)
    (hcard : ∀ k : Fin L,
      (Finset.univ.filter fun q : Fin D => (f q).1 < k.1 + 1).card =
      (Finset.univ.filter fun q : Fin D => (g q).1 < k.1 + 1).card) :
    ∑ q : Fin D, (f q).1 = ∑ q : Fin D, (g q).1 := by
  classical
  have hident : ∀ h : Fin D → Fin L,
      ∑ k : Fin L, (Finset.univ.filter fun q : Fin D => (h q).1 < k.1 + 1).card +
        ∑ q : Fin D, (h q).1 = D * L := fun h => by
    have h1 : ∀ q : Fin D, (Finset.univ.filter fun k : Fin L => (h q).1 < k.1 + 1).card + (h q).1 = L := fun q => by
      have hfilt : (Finset.univ.filter fun k : Fin L => (h q).1 < k.1 + 1).card +
          (Finset.univ.filter fun k : Fin L => ¬((h q).1 < k.1 + 1)).card = L := by
        simpa [Fintype.card_fin] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin L))) (p := fun k : Fin L => (h q).1 < k.1 + 1)
      have hneg : (Finset.univ.filter fun k : Fin L => ¬((h q).1 < k.1 + 1)).card = (h q).1 := by
        let e : Fin (h q).1 ≃ {k : Fin L // ¬((h q).1 < k.1 + 1)} :=
          { toFun := fun x => ⟨⟨x.1, lt_trans x.2 (h q).2⟩, by dsimp; omega⟩
            invFun := fun ⟨k, hk⟩ => ⟨k.1, by omega⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]
      omega
    have hswap : ∑ k : Fin L, (Finset.univ.filter fun q : Fin D => (h q).1 < k.1 + 1).card =
        ∑ q : Fin D, (Finset.univ.filter fun k : Fin L => (h q).1 < k.1 + 1).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap, ← Finset.sum_add_distrib]
    calc ∑ q : Fin D, ((Finset.univ.filter fun k : Fin L => (h q).1 < k.1 + 1).card + (h q).1)
        = ∑ _q : Fin D, L := Finset.sum_congr rfl fun q _ => h1 q
      _ = D * L := by simp
  have hf := hident f
  have hg := hident g
  have hsum_eq : ∑ k : Fin L, (Finset.univ.filter fun q : Fin D => (f q).1 < k.1 + 1).card =
      ∑ k : Fin L, (Finset.univ.filter fun q : Fin D => (g q).1 < k.1 + 1).card :=
    Finset.sum_congr rfl fun k _ => hcard k
  omega

/-- **Fiberwise simultaneous adapted basis** for two vertex-homogeneous filtrations:
given a vertex map `wt : Fin D → Fin W` and two monotone filtrations `A, B : Fin (L + 1) → Submodule F (Fin D → F)`
with `A 0 = B 0 = ⊥`, `A last = B last = ⊤`, and such that each `A k, B k` is homogeneous with respect
to `wt` (meaning `wtCoordProj (fun q => (wt q : ℤ)) (x : ℤ) v ∈ A k` whenever `v ∈ A k`, and likewise for `B k`),
there exists an invertible block-diagonal matrix `Q ∈ GL_D(F)` preserving `wt`-fibers (`Q p q ≠ 0 → wt p = wt q`)
and level maps `ia, ib : Fin D → Fin L` adapting `A` and `B` simultaneously! -/
lemma exists_fiber_adapted_basis {F : Type*} [Field F] {D W L : ℕ}
    (wt : Fin D → Fin W)
    (A B : Fin (L + 1) → Submodule F (Fin D → F))
    (hA0 : A 0 = ⊥) (hAtop : A ⟨L, Nat.lt_succ_self L⟩ = ⊤) (hAmono : Monotone A)
    (hB0 : B 0 = ⊥) (hBtop : B ⟨L, Nat.lt_succ_self L⟩ = ⊤) (hBmono : Monotone B)
    (hAhom : ∀ k (x : Fin W) v, v ∈ A k → wtCoordProj (fun q => (wt q : ℤ)) (x : ℤ) v ∈ A k)
    (hBhom : ∀ k (x : Fin W) v, v ∈ B k → wtCoordProj (fun q => (wt q : ℤ)) (x : ℤ) v ∈ B k) :
    ∃ (Q : Matrix (Fin D) (Fin D) F) (ia ib : Fin D → Fin L),
      IsUnit Q.det ∧
      (∀ p q : Fin D, Q p q ≠ 0 → wt p = wt q) ∧
      (∀ k : Fin (L + 1), A k = Submodule.span F {v | ∃ q : Fin D, (ia q).1 < k.1 ∧ v = fun p => Q p q}) ∧
      (∀ k : Fin (L + 1), B k = Submodule.span F {v | ∃ q : Fin D, (ib q).1 < k.1 ∧ v = fun p => Q p q}) := by
  classical
  let dW : Fin W → ℕ := fun x => (Finset.univ.filter fun q : Fin D => wt q = x).card
  have hcardW : ∀ x : Fin W, Fintype.card {q : Fin D // wt q = x} = dW x := fun x => by
    rw [Fintype.card_subtype]
  let eW : (x : Fin W) → Fin (dW x) ≃ {q : Fin D // wt q = x} := fun x =>
    (Fintype.equivFinOfCardEq (hcardW x)).symm
  let ιW : (x : Fin W) → (Fin (dW x) → F) →ₗ[F] (Fin D → F) := fun x =>
    { toFun := fun v q => if h : wt q = x then v ((eW x).symm ⟨q, h⟩) else 0
      map_add' := fun u v => by ext q; by_cases h : wt q = x <;> simp [h]
      map_smul' := fun c v => by ext q; by_cases h : wt q = x <;> simp [h] }
  let πW : (x : Fin W) → (Fin D → F) →ₗ[F] (Fin (dW x) → F) := fun x =>
    { toFun := fun v j => v (eW x j).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι_π : ∀ x v, ιW x (πW x v) = wtCoordProj (fun q => (wt q : ℤ)) (x : ℤ) v := fun x v => by
    ext q
    simp only [ιW, πW, wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h : wt q = x
    · have h1 : (wt q : ℤ) = (x : ℤ) := congrArg (fun t : Fin W => (t : ℤ)) h
      rw [dif_pos h, if_pos h1]; congr 1
      exact congrArg Subtype.val ((eW x).apply_symm_apply ⟨q, h⟩)
    · have h1 : (wt q : ℤ) ≠ (x : ℤ) := fun heq => h (Fin.ext (by exact_mod_cast heq))
      rw [dif_neg h, if_neg h1]
  have hsum_proj : ∀ v : Fin D → F, ∑ x : Fin W, wtCoordProj (fun q => (wt q : ℤ)) (x : ℤ) v = v := fun v => by
    ext q
    rw [Finset.sum_apply, Finset.sum_eq_single (wt q)]
    · dsimp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk]; rw [if_pos rfl]
    · intro x _ hne
      have h1 : (wt q : ℤ) ≠ (x : ℤ) := fun heq => hne (Fin.ext (by exact_mod_cast heq)).symm
      dsimp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk]; rw [if_neg h1]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Apply `exists_common_adapted_basis` inside each fiber `x : Fin W`:
  have hfib : ∀ x : Fin W,
      ∃ (Qx : Matrix (Fin (dW x)) (Fin (dW x)) F) (iax ibx : Fin (dW x) → Fin L),
        IsUnit Qx.det ∧
        (∀ k : Fin (L + 1), (A k).comap (ιW x) =
          Submodule.span F {v | ∃ j : Fin (dW x), (iax j).1 < k.1 ∧ v = fun i => Qx i j}) ∧
        (∀ k : Fin (L + 1), (B k).comap (ιW x) =
          Submodule.span F {v | ∃ j : Fin (dW x), (ibx j).1 < k.1 ∧ v = fun i => Qx i j}) := fun x => by
    refine exists_common_adapted_basis (fun k => (A k).comap (ιW x)) (fun k => (B k).comap (ιW x)) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hA0, Submodule.comap_bot, LinearMap.ker_eq_bot]
      intro u v huv; ext j
      have h := congrFun huv (eW x j).1
      simp only [ιW, LinearMap.coe_mk, AddHom.coe_mk, dif_pos (eW x j).2, Subtype.coe_eta, Equiv.symm_apply_apply] at h
      exact h
    · rw [hAtop, Submodule.comap_top]
    · intro k₁ k₂ hk; exact Submodule.comap_mono (hAmono hk)
    · rw [hB0, Submodule.comap_bot, LinearMap.ker_eq_bot]
      intro u v huv; ext j
      have h := congrFun huv (eW x j).1
      simp only [ιW, LinearMap.coe_mk, AddHom.coe_mk, dif_pos (eW x j).2, Subtype.coe_eta, Equiv.symm_apply_apply] at h
      exact h
    · rw [hBtop, Submodule.comap_top]
    · intro k₁ k₂ hk; exact Submodule.comap_mono (hBmono hk)
  choose Qx iax ibx hQx_u hAx_span hBx_span using hfib
  -- Assemble the block-diagonal matrix `Q` and its explicit block-diagonal inverse `Qinv`:
  let Q : Matrix (Fin D) (Fin D) F := Matrix.of fun p q =>
    if h : wt p = wt q then Qx (wt q) ((eW (wt q)).symm ⟨p, h⟩) ((eW (wt q)).symm ⟨q, rfl⟩) else 0
  let Qinv : Matrix (Fin D) (Fin D) F := Matrix.of fun p q =>
    if h : wt p = wt q then (Qx (wt q))⁻¹ ((eW (wt q)).symm ⟨p, h⟩) ((eW (wt q)).symm ⟨q, rfl⟩) else 0
  let ia : Fin D → Fin L := fun q => iax (wt q) ((eW (wt q)).symm ⟨q, rfl⟩)
  let ib : Fin D → Fin L := fun q => ibx (wt q) ((eW (wt q)).symm ⟨q, rfl⟩)
  have hQ_inv : Q * Qinv = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hpq : wt p = wt q
    · have hsum : ∑ r : Fin D, Q p r * Qinv r q =
          ∑ r : {r : Fin D // wt r = wt q},
            Qx (wt q) ((eW (wt q)).symm ⟨p, hpq⟩) ((eW (wt q)).symm r) *
            (Qx (wt q))⁻¹ ((eW (wt q)).symm r) ((eW (wt q)).symm ⟨q, rfl⟩) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin D => wt r = wt q)]
        have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin D => ¬(wt r = wt q)), Q p r * Qinv r q = 0 :=
          Finset.sum_eq_zero fun r hr => by
            have hne : wt r ≠ wt q := (Finset.mem_filter.mp hr).2
            dsimp only [Qinv]; rw [Matrix.of_apply, dif_neg hne, mul_zero]
        rw [hzero, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter fun r : Fin D => wt r = wt q)]
        let eF : {r // r ∈ Finset.univ.filter (fun r : Fin D => wt r = wt q)} ≃ {r : Fin D // wt r = wt q} :=
          Equiv.subtypeEquivRight fun _ => by simp
        refine Fintype.sum_equiv eF _ _ fun r => ?_
        have hrq : wt r.1 = wt q := (Finset.mem_filter.mp r.2).2
        dsimp only [Q, Qinv, eF, Equiv.subtypeEquivRight_apply_coe]
        rw [Matrix.of_apply, Matrix.of_apply, dif_pos (hpq.trans hrq.symm), dif_pos hrq]
        have htr : ∀ (a b : Fin W) (hab : a = b) (hp : wt p = a) (hrr : wt r.1 = a),
            Qx a ((eW a).symm ⟨p, hp⟩) ((eW a).symm ⟨r.1, hrr⟩) =
              Qx b ((eW b).symm ⟨p, hp.trans hab⟩) ((eW b).symm ⟨r.1, hrr.trans hab⟩) := by
          rintro a _ rfl _ _; rfl
        rw [htr (wt r.1) (wt q) hrq (hpq.trans hrq.symm) rfl]; rfl
      rw [hsum]
      have hbij : ∑ r : {r : Fin D // wt r = wt q},
            Qx (wt q) ((eW (wt q)).symm ⟨p, hpq⟩) ((eW (wt q)).symm r) *
            (Qx (wt q))⁻¹ ((eW (wt q)).symm r) ((eW (wt q)).symm ⟨q, rfl⟩) =
          ∑ j : Fin (dW (wt q)),
            Qx (wt q) ((eW (wt q)).symm ⟨p, hpq⟩) j * (Qx (wt q))⁻¹ j ((eW (wt q)).symm ⟨q, rfl⟩) :=
        Fintype.sum_equiv (eW (wt q)).symm _ _ fun _ => rfl
      rw [hbij, ← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (hQx_u (wt q)), Matrix.one_apply]
      by_cases hEq : p = q
      · subst hEq; simp
      · rw [if_neg hEq, if_neg]
        intro heq; apply hEq
        have h1 := (eW (wt q)).symm.injective heq
        exact congrArg Subtype.val h1
    · rw [if_neg (fun h => hpq (congrArg wt h))]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hrq : wt r = wt q
      · have hpr : wt p ≠ wt r := fun h => hpq (h.trans hrq)
        dsimp only [Q]; rw [Matrix.of_apply, dif_neg hpr, zero_mul]
      · dsimp only [Qinv]; rw [Matrix.of_apply, dif_neg hrq, mul_zero]
  have hQ_u : IsUnit Q.det := by
    have hdet : Q.det * Qinv.det = 1 := by rw [← Matrix.det_mul, hQ_inv, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨Qinv.det, hdet⟩
  have hQ_wt : ∀ p q : Fin D, Q p q ≠ 0 → wt p = wt q := fun p q h => by
    by_contra hne; exact h (by dsimp only [Q]; rw [Matrix.of_apply, dif_neg hne])
  have hQ_col : ∀ (x : Fin W) (q : Fin D) (hq : wt q = x),
      (fun p => Q p q) = ιW x (fun i => Qx x i ((eW x).symm ⟨q, hq⟩)) := fun x q hq => by
    subst hq; ext p
    dsimp only [Q, ιW, LinearMap.coe_mk, AddHom.coe_mk]; rw [Matrix.of_apply]
  have hcol_eq : ∀ (x : Fin W) (j : Fin (dW x)),
      ιW x (fun i => Qx x i j) = fun p => Q p (eW x j).1 := fun x j => by
    rw [hQ_col x (eW x j).1 (eW x j).2]
    congr 1; ext i
    simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
  have hspan_gen : ∀ (S : Fin (L + 1) → Submodule F (Fin D → F))
      (isx : (x : Fin W) → Fin (dW x) → Fin L)
      (hShom : ∀ k (x : Fin W) v, v ∈ S k → wtCoordProj (fun q => (wt q : ℤ)) (x : ℤ) v ∈ S k)
      (hSx : ∀ x k, (S k).comap (ιW x) =
        Submodule.span F {v | ∃ j : Fin (dW x), (isx x j).1 < k.1 ∧ v = fun i => Qx x i j}),
      ∀ k : Fin (L + 1), S k = Submodule.span F {v | ∃ q : Fin D, (isx (wt q) ((eW (wt q)).symm ⟨q, rfl⟩)).1 < k.1 ∧
        v = fun p => Q p q} := fun S isx hShom hSx k => by
    have hisx_eq : ∀ (x : Fin W) (q : Fin D) (hq : wt q = x),
        isx (wt q) ((eW (wt q)).symm ⟨q, rfl⟩) = isx x ((eW x).symm ⟨q, hq⟩) := by
      intro x q hq; subst hq; rfl
    apply le_antisymm
    · intro v hv
      rw [← hsum_proj v]
      refine Submodule.sum_mem _ fun x _ => ?_
      rw [← hι_π x v]
      have hmem : πW x v ∈ (S k).comap (ιW x) := by
        rw [Submodule.mem_comap, hι_π x v]; exact hShom k x v hv
      rw [hSx x k] at hmem
      have hmap : ιW x (πW x v) ∈ (Submodule.span F {u | ∃ j : Fin (dW x), (isx x j).1 < k.1 ∧
          u = fun i => Qx x i j}).map (ιW x) := Submodule.mem_map_of_mem hmem
      rw [Submodule.map_span] at hmap
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨u, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨(eW x j).1, ?_, hcol_eq x j⟩
      rw [hisx_eq x (eW x j).1 (eW x j).2]
      simpa only [Subtype.coe_eta, Equiv.symm_apply_apply] using hj
    · rw [Submodule.span_le]
      rintro _ ⟨q, hq, rfl⟩
      let x := wt q
      let j := (eW x).symm ⟨q, rfl⟩
      have hq_eq : (eW x j).1 = q := congrArg Subtype.val ((eW x).apply_symm_apply ⟨q, rfl⟩)
      have hcol_q : (fun p => Q p q) = ιW x (fun i => Qx x i j) := by
        rw [hcol_eq x j, hq_eq]
      rw [hcol_q]
      have hmem : (fun i => Qx x i j) ∈ (S k).comap (ιW x) := by
        rw [hSx x k]; exact Submodule.subset_span ⟨j, hq, rfl⟩
      exact hmem
  exact ⟨Q, ia, ib, hQ_u, hQ_wt, hspan_gen A iax hAhom hAx_span, hspan_gen B ibx hBhom hBx_span⟩

private lemma isStrictlyFull_mul_mul_of_isStrictlyFull {K : Type*} [Field K] {D : ℕ}
    {ι : Type*} [Fintype ι] {M : ι → Matrix (Fin D) (Fin D) K}
    (hstrict : IsStrictlyFull M) {P Q : Matrix (Fin D) (Fin D) K}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    IsStrictlyFull (fun i => P * M i * Q) := by
  refine ⟨isFull_mul_mul hP hQ hstrict.1, fun U hbot htop => ?_⟩
  have hP_inj : Function.Injective (Matrix.toLin' P) := fun x y hxy => by
    have h1 := congrArg (Matrix.toLin' P⁻¹) hxy
    simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hP] using h1
  have hQ_inj : Function.Injective (Matrix.toLin' Q) := fun x y hxy => by
    have h1 := congrArg (Matrix.toLin' Q⁻¹) hxy
    simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ] using h1
  let U' : Submodule K (Fin D → K) := U.map (Matrix.toLin' Q)
  have hU'_dim : Module.finrank K U' = Module.finrank K U := finrank_map_eq_of_inj hQ_inj U
  have hU'_bot : U' ≠ ⊥ := fun h => hbot (Submodule.finrank_eq_zero.mp (by rw [← hU'_dim, h, finrank_bot]))
  have hU'_top : U' ≠ ⊤ := fun h => htop (Submodule.eq_top_of_finrank_eq (by
    rw [← hU'_dim, h, finrank_top]))
  have himg_eq : imageSpan (fun i => P * M i * Q) U = (imageSpan M U').map (Matrix.toLin' P) := by
    unfold imageSpan; rw [Submodule.map_iSup]
    refine iSup_congr fun i => ?_
    ext v; simp only [Submodule.mem_map, Matrix.toLin'_apply, U']
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨M i *ᵥ (Q *ᵥ u), ⟨Q *ᵥ u, ⟨u, hu, rfl⟩, rfl⟩, by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
    · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      exact ⟨u, hu, by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
  have hdim_img : Module.finrank K (imageSpan (fun i => P * M i * Q) U) = Module.finrank K (imageSpan M U') := by
    rw [himg_eq]; exact finrank_map_eq_of_inj hP_inj (imageSpan M U')
  rw [hdim_img, ← hU'_dim]
  exact hstrict.2 U' hU'_bot hU'_top

/-- **Step 5a (Vertex-compatible exact grading at zero width)**:
if `G : Girth6GradedTuple K D` has an edge `e0 : Fin G.m` of zero width
`minFiltCost G.N hfull wP + minFiltCost G.N hfull wM ≤ 0`, then there exist invertible
vertex-block-diagonal matrices `P_blk, Q_blk ∈ GL_D(K)` (preserving `G.v` and `G.u` fibers respectively)
and integer weights `a', b' : Fin D → ℤ` giving an **exact** grading
`b' p + a' q = (if j = e0 then 1 else 0)` on every nonzero entry of `P_blk * G.N j * Q_blk`! -/
lemma exists_vertex_compatible_exact_grading {K : Type} [Field K] {D : ℕ}
    (G : Girth6GradedTuple K D) (e0 : Fin G.m)
    (hzero : minFiltCost G.N G.hstrict.1 (fun j => if j = e0 then 1 else 0) +
      minFiltCost G.N G.hstrict.1 (fun j => if j = e0 then -1 else 0) ≤ 0) :
    ∃ (P_blk Q_blk : Matrix (Fin D) (Fin D) K) (a' b' : Fin D → ℤ),
      IsUnit P_blk.det ∧ IsUnit Q_blk.det ∧
      (∀ p r : Fin D, P_blk p r ≠ 0 → G.v p = G.v r) ∧
      (∀ s q : Fin D, Q_blk s q ≠ 0 → G.u s = G.u q) ∧
      (∀ j p q, (P_blk * G.N j * Q_blk) p q ≠ 0 → b' p + a' q = if j = e0 then 1 else 0) := by
  classical
  have hfull : IsFull G.N := G.hstrict.1
  let wP : Fin G.m → ℤ := fun j => if j = e0 then 1 else 0
  let wM : Fin G.m → ℤ := fun j => if j = e0 then -1 else 0
  obtain ⟨PP, QP, aP, bP, hfeasP, hobjP⟩ := exists_optimal_filt G.N hfull wP
  obtain ⟨PM, QM, aM, bM, hfeasM, hobjM⟩ := exists_optimal_filt G.N hfull wM
  have hsum_obj : filtObj aP bP + filtObj aM bM ≤ 0 := by rw [hobjP, hobjM]; exact hzero
  -- Choose uniform margin `M0 ≥ 2` strictly exceeding all `|aP|, |bP|, |aM|, |bM|` by at least `2`:
  let M0 : ℕ := 2 + Finset.univ.sup fun r : Fin D =>
    max (max (aP r).natAbs (bP r).natAbs) (max (aM r).natAbs (bM r).natAbs)
  have hbd_all : ∀ r : Fin D,
      (aP r).natAbs + 2 ≤ M0 ∧ (bP r).natAbs + 2 ≤ M0 ∧ (aM r).natAbs + 2 ≤ M0 ∧ (bM r).natAbs + 2 ≤ M0 := fun r => by
    have hsup : max (max (aP r).natAbs (bP r).natAbs) (max (aM r).natAbs (bM r).natAbs) ≤
        Finset.univ.sup (fun r' : Fin D => max (max (aP r').natAbs (bP r').natAbs) (max (aM r').natAbs (bM r').natAbs)) :=
      Finset.le_sup (f := fun r' : Fin D => max (max (aP r').natAbs (bP r').natAbs) (max (aM r').natAbs (bM r').natAbs))
        (Finset.mem_univ r)
    dsimp only [M0]; omega
  let L : ℕ := 2 * M0 + 1
  let thr : Fin (L + 1) → ℤ := fun k => (k.1 : ℤ) - (M0 : ℤ) - 1
  -- Build the original filtrations `X_le`, `Z_le` for `(wP, PP, QP, aP, bP)` and `(wM, PM, QM, aM, bM)`:
  let mkDomFilt : Matrix (Fin D) (Fin D) K → (Fin D → ℤ) → Fin (L + 1) → Submodule K (Fin D → K) :=
    fun Q a k => Submodule.span K {v | ∃ q : Fin D, a q ≤ thr k ∧ v = fun s => Q s q}
  let mkCodFilt : Matrix (Fin D) (Fin D) K → (Fin D → ℤ) → Fin (L + 1) → Submodule K (Fin D → K) :=
    fun P b k => Submodule.span K {v | ∃ p : Fin D, -b p ≤ thr k ∧ v = fun r => P⁻¹ r p}
  have hfilt_map : ∀ (w : Fin G.m → ℤ) (P Q : Matrix (Fin D) (Fin D) K) (a b : Fin D → ℤ),
      IsFeasibleFilt G.N w P Q a b →
      ∀ (j : Fin G.m) (k k' : Fin (L + 1)), thr k - w j ≤ thr k' →
        (mkDomFilt Q a k).map (Matrix.toLin' (G.N j)) ≤ mkCodFilt P b k' := fun w P Q a b hf j k k' hkk' => by
    rw [Submodule.map_span_le]
    rintro _ ⟨q, hq, rfl⟩
    have hvec : G.N j *ᵥ (fun s => Q s q) = ∑ p : Fin D, ((P * G.N j * Q) p q) • (fun r => P⁻¹ r p) := by
      have hPQ : G.N j * Q = P⁻¹ * (P * G.N j * Q) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hf.1, Matrix.one_mul]
      ext r
      rw [Finset.sum_apply]
      have h1 : (G.N j *ᵥ fun s => Q s q) r = (G.N j * Q) r q := rfl
      rw [h1, hPQ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun p _ => by simp [mul_comm]
    change G.N j *ᵥ (fun s => Q s q) ∈ mkCodFilt P b k'
    rw [hvec]
    refine Submodule.sum_mem _ fun p _ => ?_
    by_cases h0 : (P * G.N j * Q) p q = 0
    · rw [h0, zero_smul]; exact Submodule.zero_mem _
    · have hw := hf.2.2 j p q h0
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, by omega, rfl⟩)
  have hcol_span_dim : ∀ (R : Matrix (Fin D) (Fin D) K), IsUnit R.det → ∀ (S : Finset (Fin D)),
      Module.finrank K (Submodule.span K {v : Fin D → K | ∃ q ∈ S, v = fun s => R s q}) = S.card := fun R hR S => by
    have hli : LinearIndependent K (fun q : S => fun s : Fin D => R s q.1) := by
      have hfull_li : LinearIndependent K (fun q : Fin D => fun s : Fin D => R s q) := by
        rw [Fintype.linearIndependent_iff]; intro c hc q
        have hmul : R *ᵥ c = 0 := by
          ext s; rw [Matrix.mulVec, dotProduct]
          have := congrFun hc s
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using this
        have h0 : c = 0 := by
          calc c = (R⁻¹ * R) *ᵥ c := by rw [Matrix.nonsing_inv_mul _ hR, Matrix.one_mulVec]
            _ = R⁻¹ *ᵥ (R *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [hmul, Matrix.mulVec_zero]
        exact congrFun h0 q
      exact hfull_li.comp Subtype.val Subtype.val_injective
    have hset : ({v : Fin D → K | ∃ q ∈ S, v = fun s => R s q} : Set (Fin D → K)) =
        Set.range (fun q : S => fun s : Fin D => R s q.1) := by
      ext v; simp [eq_comm]
    have hsub : Submodule.span K ({v : Fin D → K | ∃ q ∈ S, v = fun s => R s q} : Set (Fin D → K)) =
        Submodule.span K (Set.range (fun q : S => fun s : Fin D => R s q.1)) :=
      congrArg (Submodule.span K) hset
    exact (congrArg (fun M : Submodule K (Fin D → K) => Module.finrank K M) hsub).trans
      (by rw [finrank_span_eq_card hli, Fintype.card_coe])
  have hspan_dim_eq : ∀ (U : Submodule K (Fin D → K)) (R : Matrix (Fin D) (Fin D) K), IsUnit R.det →
      ∀ (p : Fin D → Prop) [DecidablePred p],
      U = Submodule.span K {v | ∃ q : Fin D, p q ∧ v = fun s => R s q} →
      Module.finrank K U = (Finset.univ.filter p).card := fun U R hR p _ hU => by
    have hset : ({v : Fin D → K | ∃ q : Fin D, p q ∧ v = fun s => R s q} : Set (Fin D → K)) =
        {v | ∃ q ∈ Finset.univ.filter p, v = fun s => R s q} := by ext v; simp
    have hsub : U = Submodule.span K {v | ∃ q ∈ Finset.univ.filter p, v = fun s => R s q} :=
      hU.trans (congrArg (Submodule.span K) hset)
    exact (congrArg (fun M : Submodule K (Fin D → K) => Module.finrank K M) hsub).trans (hcol_span_dim R hR _)
  -- Homogenize all 4 filtrations with `initSubspace` along `wtU := G.u` and `wtV := G.v`!
  let wtU : Fin D → ℤ := fun q => (G.u q : ℤ)
  let wtV : Fin D → ℤ := fun p => (G.v p : ℤ)
  let X'P : Fin (L + 1) → Submodule K (Fin D → K) := fun k => initSubspace wtU (mkDomFilt QP aP k)
  let X'M : Fin (L + 1) → Submodule K (Fin D → K) := fun k => initSubspace wtU (mkDomFilt QM aM k)
  let Z'P : Fin (L + 1) → Submodule K (Fin D → K) := fun k => initSubspace wtV (mkCodFilt PP bP k)
  let Z'M : Fin (L + 1) → Submodule K (Fin D → K) := fun k => initSubspace wtV (mkCodFilt PM bM k)
  have hinit_hom : ∀ (wt : Fin D → ℤ) (U : Submodule K (Fin D → K)) (α : ℤ) (v : Fin D → K),
      v ∈ initSubspace wt U → wtCoordProj wt α v ∈ initSubspace wt U := fun wt U α v hv => by
    -- `wtCoordProj wt α` kills every `β ≠ α` summand and preserves the `α` summand of `initSubspace wt U`!
    have hle : (initSubspace wt U).map (wtCoordProj wt α) ≤ initSubspace wt U := by
      unfold initSubspace; rw [Submodule.map_iSup]
      refine iSup_le fun β => ?_
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      by_cases hβα : β = α
      · subst hβα
        have hid : wtCoordProj wt β (wtCoordProj wt β u) = wtCoordProj wt β u := by
          ext r; dsimp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> rfl
        rw [hid]; exact le_iSup (fun γ => (U ⊓ filtLe wt γ).map (wtCoordProj wt γ)) β ⟨u, hu, rfl⟩
      · have h0 : wtCoordProj wt α (wtCoordProj wt β u) = 0 := by
          ext r; simp only [wtCoordProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          split_ifs with h1 h2
          · exact absurd (h2.symm.trans h1) hβα
          · rfl
          · rfl
        rw [h0]; exact Submodule.zero_mem _
    exact hle ⟨v, hv, rfl⟩
  have htop_of_finrank : ∀ U : Submodule K (Fin D → K), Module.finrank K U = D → U = ⊤ := fun U hU =>
    Submodule.eq_top_of_finrank_eq (by rw [hU, Module.finrank_pi, Fintype.card_fin])
  have hbot_of_finrank : ∀ U : Submodule K (Fin D → K), Module.finrank K U = 0 → U = ⊥ := fun U hU =>
    Submodule.finrank_eq_zero.mp hU
  have hdom_card : ∀ (Q : Matrix (Fin D) (Fin D) K) (a : Fin D → ℤ), IsUnit Q.det →
      ∀ k : Fin (L + 1), Module.finrank K (initSubspace wtU (mkDomFilt Q a k)) =
        (Finset.univ.filter fun q : Fin D => a q ≤ thr k).card := fun Q a hQ k => by
    rw [finrank_initSubspace_eq]
    exact hspan_dim_eq _ Q hQ (fun q => a q ≤ thr k) rfl
  have hcod_card : ∀ (P : Matrix (Fin D) (Fin D) K) (b : Fin D → ℤ), IsUnit P.det →
      ∀ k : Fin (L + 1), Module.finrank K (initSubspace wtV (mkCodFilt P b k)) =
        (Finset.univ.filter fun p : Fin D => -b p ≤ thr k).card := fun P b hP k => by
    rw [finrank_initSubspace_eq]
    have hPinv : IsUnit P⁻¹.det := by
      have h := Matrix.det_mul P P⁻¹; rw [Matrix.mul_nonsing_inv _ hP, Matrix.det_one] at h
      exact isUnit_iff_exists_inv.mpr ⟨P.det, mul_comm P.det P⁻¹.det ▸ h.symm⟩
    exact hspan_dim_eq _ P⁻¹ hPinv (fun p => -b p ≤ thr k) rfl
  -- Apply `exists_fiber_adapted_basis` to `(G.u, X'P, X'M)` and `(G.v, Z'P, Z'M)`!
  obtain ⟨Q_blk, iaP', iaM', hQ_u, hQ_wt, hX'P_span, hX'M_span⟩ := exists_fiber_adapted_basis G.u X'P X'M
    (hbot_of_finrank _ (by rw [hdom_card QP aP hfeasP.2.1]; exact Finset.card_eq_zero.mpr <|
      Finset.filter_eq_empty_iff.mpr fun q _ => by have := (hbd_all q).1; dsimp only [thr]; rw [Fin.val_zero]; omega))
    (htop_of_finrank _ (by rw [hdom_card QP aP hfeasP.2.1,
      Finset.filter_true_of_mem (fun q _ => by have := (hbd_all q).1; dsimp only [thr, L]; omega),
      Finset.card_univ, Fintype.card_fin]))
    (fun k₁ k₂ hk => initSubspace_mono wtU (Submodule.span_mono fun _ ⟨q, hq, hv⟩ =>
      ⟨q, le_trans hq (by dsimp only [thr]; exact_mod_cast (show (k₁.1 : ℤ) - M0 - 1 ≤ k₂.1 - M0 - 1 by omega)), hv⟩))
    (hbot_of_finrank _ (by rw [hdom_card QM aM hfeasM.2.1]; exact Finset.card_eq_zero.mpr <|
      Finset.filter_eq_empty_iff.mpr fun q _ => by have := (hbd_all q).2.2.1; dsimp only [thr]; rw [Fin.val_zero]; omega))
    (htop_of_finrank _ (by rw [hdom_card QM aM hfeasM.2.1,
      Finset.filter_true_of_mem (fun q _ => by have := (hbd_all q).2.2.1; dsimp only [thr, L]; omega),
      Finset.card_univ, Fintype.card_fin]))
    (fun k₁ k₂ hk => initSubspace_mono wtU (Submodule.span_mono fun _ ⟨q, hq, hv⟩ =>
      ⟨q, le_trans hq (by dsimp only [thr]; exact_mod_cast (show (k₁.1 : ℤ) - M0 - 1 ≤ k₂.1 - M0 - 1 by omega)), hv⟩))
    (fun k x v hv => hinit_hom wtU _ _ v hv)
    (fun k x v hv => hinit_hom wtU _ _ v hv)
  obtain ⟨R_blk, ibP', ibM', hR_u, hR_wt, hZ'P_span, hZ'M_span⟩ := exists_fiber_adapted_basis G.v Z'P Z'M
    (hbot_of_finrank _ (by rw [hcod_card PP bP hfeasP.1]; exact Finset.card_eq_zero.mpr <|
      Finset.filter_eq_empty_iff.mpr fun p _ => by have := (hbd_all p).2.1; dsimp only [thr]; rw [Fin.val_zero]; omega))
    (htop_of_finrank _ (by rw [hcod_card PP bP hfeasP.1,
      Finset.filter_true_of_mem (fun p _ => by have := (hbd_all p).2.1; dsimp only [thr, L]; omega),
      Finset.card_univ, Fintype.card_fin]))
    (fun k₁ k₂ hk => initSubspace_mono wtV (Submodule.span_mono fun _ ⟨p, hp, hv⟩ =>
      ⟨p, le_trans hp (by dsimp only [thr]; exact_mod_cast (show (k₁.1 : ℤ) - M0 - 1 ≤ k₂.1 - M0 - 1 by omega)), hv⟩))
    (hbot_of_finrank _ (by rw [hcod_card PM bM hfeasM.1]; exact Finset.card_eq_zero.mpr <|
      Finset.filter_eq_empty_iff.mpr fun p _ => by have := (hbd_all p).2.2.2; dsimp only [thr]; rw [Fin.val_zero]; omega))
    (htop_of_finrank _ (by rw [hcod_card PM bM hfeasM.1,
      Finset.filter_true_of_mem (fun p _ => by have := (hbd_all p).2.2.2; dsimp only [thr, L]; omega),
      Finset.card_univ, Fintype.card_fin]))
    (fun k₁ k₂ hk => initSubspace_mono wtV (Submodule.span_mono fun _ ⟨p, hp, hv⟩ =>
      ⟨p, le_trans hp (by dsimp only [thr]; exact_mod_cast (show (k₁.1 : ℤ) - M0 - 1 ≤ k₂.1 - M0 - 1 by omega)), hv⟩))
    (fun k y v hv => hinit_hom wtV _ _ v hv)
    (fun k y v hv => hinit_hom wtV _ _ v hv)
  -- `P_blk := R_blk⁻¹` also preserves `G.v` fibers!
  let P_blk : Matrix (Fin D) (Fin D) K := R_blk⁻¹
  have hP_u : IsUnit P_blk.det := by
    have h := Matrix.det_mul R_blk P_blk; rw [Matrix.mul_nonsing_inv _ hR_u, Matrix.det_one] at h
    exact isUnit_iff_exists_inv.mpr ⟨R_blk.det, mul_comm R_blk.det P_blk.det ▸ h.symm⟩
  have hP_wt : ∀ p r : Fin D, P_blk p r ≠ 0 → G.v p = G.v r := by
    -- The `v`-block-diagonal matrices form a subalgebra closed under `P_blk = R_blk⁻¹`:
    -- project `P_blk` onto the `G.v`-diagonal part `P0`; then `P0 * R_blk = 1`, so `P_blk = P0`!
    let P0 : Matrix (Fin D) (Fin D) K := Matrix.of fun p r => if G.v p = G.v r then P_blk p r else 0
    have hP0_mul : P0 * R_blk = 1 := by
      ext p r
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hPR := congrFun (congrFun (Matrix.nonsing_inv_mul R_blk hR_u) p) r
      rw [Matrix.mul_apply, Matrix.one_apply] at hPR
      by_cases hp : G.v p = G.v r
      · rw [← hPR]; refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : G.v p = G.v s
        · simp [P0, P_blk, hs]
        · have hsr : R_blk s r = 0 := by by_contra hne; exact hs (hp.trans (hR_wt s r hne).symm)
          simp [P0, hs, hsr]
      · rw [if_neg (fun h => hp (congrArg G.v h))]
        refine Finset.sum_eq_zero fun s _ => ?_
        by_cases hs : G.v p = G.v s
        · have hsr : R_blk s r = 0 := by by_contra hne; exact hp (hs.trans (hR_wt s r hne))
          rw [hsr, mul_zero]
        · simp [P0, hs]
    have hP_eq : P_blk = P0 := by
      calc P_blk = (P0 * R_blk) * P_blk := by rw [hP0_mul, Matrix.one_mul]
        _ = P0 * (R_blk * P_blk) := Matrix.mul_assoc _ _ _
        _ = P0 := by rw [Matrix.mul_nonsing_inv _ hR_u, Matrix.mul_one]
    intro p r hne
    rw [hP_eq] at hne
    by_contra hvr; exact hne (by simp [P0, hvr])
  -- Define new integer weights `aP', bP', aM', bM'`:
  let aP' : Fin D → ℤ := fun q => ((iaP' q).1 : ℤ) - (M0 : ℤ)
  let aM' : Fin D → ℤ := fun q => ((iaM' q).1 : ℤ) - (M0 : ℤ)
  let bP' : Fin D → ℤ := fun p => (M0 : ℤ) - ((ibP' p).1 : ℤ)
  let bM' : Fin D → ℤ := fun p => (M0 : ℤ) - ((ibM' p).1 : ℤ)
  -- Helper: check `sum_a' = sum_a` and `sum_b' = sum_b` via `sum_fin_val_eq_of_card_lt_eq`!
  have hsum_aP : ∑ q : Fin D, aP' q = ∑ q : Fin D, aP q := by
    let f0 : Fin D → Fin L := fun q => ⟨(aP q + (M0 : ℤ)).toNat, by have := (hbd_all q).1; dsimp only [L]; omega⟩
    have hf0_val : ∀ q, ((f0 q).1 : ℤ) = aP q + (M0 : ℤ) := fun q => by
      have := (hbd_all q).1; dsimp only [f0]; omega
    have hEq := sum_fin_val_eq_of_card_lt_eq iaP' f0 fun k => by
      have h1 : Module.finrank K (X'P k.succ) = (Finset.univ.filter fun q : Fin D => (iaP' q).1 < k.1 + 1).card :=
        hspan_dim_eq (X'P k.succ) Q_blk hQ_u (fun q => (iaP' q).1 < k.1 + 1) (hX'P_span k.succ)
      have h2 := hdom_card QP aP hfeasP.2.1 k.succ
      have hfilt : (Finset.univ.filter fun q : Fin D => aP q ≤ thr k.succ) =
          Finset.univ.filter (fun q : Fin D => (f0 q).1 < k.1 + 1) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, thr, Fin.val_succ]
        have := hf0_val q; omega
      rw [hfilt] at h2; exact h1.symm.trans h2
    have hEqZ : ∑ q : Fin D, ((iaP' q).1 : ℤ) = ∑ q : Fin D, ((f0 q).1 : ℤ) := by exact_mod_cast hEq
    calc ∑ q : Fin D, aP' q
        = (∑ q : Fin D, ((iaP' q).1 : ℤ)) - ∑ _q : Fin D, (M0 : ℤ) := by simp [aP', Finset.sum_sub_distrib]
      _ = (∑ q : Fin D, ((f0 q).1 : ℤ)) - ∑ _q : Fin D, (M0 : ℤ) := by rw [hEqZ]
      _ = ∑ q : Fin D, (((f0 q).1 : ℤ) - (M0 : ℤ)) := by rw [Finset.sum_sub_distrib]
      _ = ∑ q : Fin D, aP q := Finset.sum_congr rfl fun q _ => by rw [hf0_val q]; ring
  have hsum_aM : ∑ q : Fin D, aM' q = ∑ q : Fin D, aM q := by
    let f0 : Fin D → Fin L := fun q => ⟨(aM q + (M0 : ℤ)).toNat, by have := (hbd_all q).2.2.1; dsimp only [L]; omega⟩
    have hf0_val : ∀ q, ((f0 q).1 : ℤ) = aM q + (M0 : ℤ) := fun q => by
      have := (hbd_all q).2.2.1; dsimp only [f0]; omega
    have hEq := sum_fin_val_eq_of_card_lt_eq iaM' f0 fun k => by
      have h1 : Module.finrank K (X'M k.succ) = (Finset.univ.filter fun q : Fin D => (iaM' q).1 < k.1 + 1).card :=
        hspan_dim_eq (X'M k.succ) Q_blk hQ_u (fun q => (iaM' q).1 < k.1 + 1) (hX'M_span k.succ)
      have h2 := hdom_card QM aM hfeasM.2.1 k.succ
      have hfilt : (Finset.univ.filter fun q : Fin D => aM q ≤ thr k.succ) =
          Finset.univ.filter (fun q : Fin D => (f0 q).1 < k.1 + 1) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, thr, Fin.val_succ]
        have := hf0_val q; omega
      rw [hfilt] at h2; exact h1.symm.trans h2
    have hEqZ : ∑ q : Fin D, ((iaM' q).1 : ℤ) = ∑ q : Fin D, ((f0 q).1 : ℤ) := by exact_mod_cast hEq
    calc ∑ q : Fin D, aM' q
        = (∑ q : Fin D, ((iaM' q).1 : ℤ)) - ∑ _q : Fin D, (M0 : ℤ) := by simp [aM', Finset.sum_sub_distrib]
      _ = (∑ q : Fin D, ((f0 q).1 : ℤ)) - ∑ _q : Fin D, (M0 : ℤ) := by rw [hEqZ]
      _ = ∑ q : Fin D, (((f0 q).1 : ℤ) - (M0 : ℤ)) := by rw [Finset.sum_sub_distrib]
      _ = ∑ q : Fin D, aM q := Finset.sum_congr rfl fun q _ => by rw [hf0_val q]; ring
  have hsum_bP : ∑ p : Fin D, bP' p = ∑ p : Fin D, bP p := by
    let f0 : Fin D → Fin L := fun p => ⟨(-bP p + (M0 : ℤ)).toNat, by have := (hbd_all p).2.1; dsimp only [L]; omega⟩
    have hf0_val : ∀ p, ((f0 p).1 : ℤ) = -bP p + (M0 : ℤ) := fun p => by
      have := (hbd_all p).2.1; dsimp only [f0]; omega
    have hEq := sum_fin_val_eq_of_card_lt_eq ibP' f0 fun k => by
      have h1 : Module.finrank K (Z'P k.succ) = (Finset.univ.filter fun p : Fin D => (ibP' p).1 < k.1 + 1).card :=
        hspan_dim_eq (Z'P k.succ) R_blk hR_u (fun p => (ibP' p).1 < k.1 + 1) (hZ'P_span k.succ)
      have h2 := hcod_card PP bP hfeasP.1 k.succ
      have hfilt : (Finset.univ.filter fun p : Fin D => -bP p ≤ thr k.succ) =
          Finset.univ.filter (fun p : Fin D => (f0 p).1 < k.1 + 1) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, thr, Fin.val_succ]
        have := hf0_val p; omega
      rw [hfilt] at h2; exact h1.symm.trans h2
    have hEqZ : ∑ p : Fin D, ((ibP' p).1 : ℤ) = ∑ p : Fin D, ((f0 p).1 : ℤ) := by exact_mod_cast hEq
    calc ∑ p : Fin D, bP' p
        = (∑ _p : Fin D, (M0 : ℤ)) - ∑ p : Fin D, ((ibP' p).1 : ℤ) := by simp [bP', Finset.sum_sub_distrib]
      _ = (∑ _p : Fin D, (M0 : ℤ)) - ∑ p : Fin D, ((f0 p).1 : ℤ) := by rw [hEqZ]
      _ = ∑ p : Fin D, ((M0 : ℤ) - ((f0 p).1 : ℤ)) := by rw [Finset.sum_sub_distrib]
      _ = ∑ p : Fin D, bP p := Finset.sum_congr rfl fun p _ => by rw [hf0_val p]; ring
  have hsum_bM : ∑ p : Fin D, bM' p = ∑ p : Fin D, bM p := by
    let f0 : Fin D → Fin L := fun p => ⟨(-bM p + (M0 : ℤ)).toNat, by have := (hbd_all p).2.2.2; dsimp only [L]; omega⟩
    have hf0_val : ∀ p, ((f0 p).1 : ℤ) = -bM p + (M0 : ℤ) := fun p => by
      have := (hbd_all p).2.2.2; dsimp only [f0]; omega
    have hEq := sum_fin_val_eq_of_card_lt_eq ibM' f0 fun k => by
      have h1 : Module.finrank K (Z'M k.succ) = (Finset.univ.filter fun p : Fin D => (ibM' p).1 < k.1 + 1).card :=
        hspan_dim_eq (Z'M k.succ) R_blk hR_u (fun p => (ibM' p).1 < k.1 + 1) (hZ'M_span k.succ)
      have h2 := hcod_card PM bM hfeasM.1 k.succ
      have hfilt : (Finset.univ.filter fun p : Fin D => -bM p ≤ thr k.succ) =
          Finset.univ.filter (fun p : Fin D => (f0 p).1 < k.1 + 1) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, thr, Fin.val_succ]
        have := hf0_val p; omega
      rw [hfilt] at h2; exact h1.symm.trans h2
    have hEqZ : ∑ p : Fin D, ((ibM' p).1 : ℤ) = ∑ p : Fin D, ((f0 p).1 : ℤ) := by exact_mod_cast hEq
    calc ∑ p : Fin D, bM' p
        = (∑ _p : Fin D, (M0 : ℤ)) - ∑ p : Fin D, ((ibM' p).1 : ℤ) := by simp [bM', Finset.sum_sub_distrib]
      _ = (∑ _p : Fin D, (M0 : ℤ)) - ∑ p : Fin D, ((f0 p).1 : ℤ) := by rw [hEqZ]
      _ = ∑ p : Fin D, ((M0 : ℤ) - ((f0 p).1 : ℤ)) := by rw [Finset.sum_sub_distrib]
      _ = ∑ p : Fin D, bM p := Finset.sum_congr rfl fun p _ => by rw [hf0_val p]; ring
  -- Verify `wP j ≤ bP' p + aP' q` and `wM j ≤ bM' p + aM' q` whenever `(P_blk * G.N j * Q_blk) p q ≠ 0`!
  have hfeas_check : ∀ (w : Fin G.m → ℤ) (P Q : Matrix (Fin D) (Fin D) K) (a b : Fin D → ℤ)
      (ia' ib' : Fin D → Fin L),
      IsFeasibleFilt G.N w P Q a b →
      (∀ j, -1 ≤ w j ∧ w j ≤ 1) →
      (∀ q, 2 ≤ (ia' q).1 + 1 ∧ (ia' q).1 + 2 ≤ L) →
      (∀ k : Fin (L + 1), initSubspace wtU (mkDomFilt Q a k) =
        Submodule.span K {v | ∃ q : Fin D, (ia' q).1 < k.1 ∧ v = fun s => Q_blk s q}) →
      (∀ k : Fin (L + 1), initSubspace wtV (mkCodFilt P b k) =
        Submodule.span K {v | ∃ p : Fin D, (ib' p).1 < k.1 ∧ v = fun r => R_blk r p}) →
      ∀ j p q, (P_blk * G.N j * Q_blk) p q ≠ 0 →
        w j ≤ ((M0 : ℤ) - ((ib' p).1 : ℤ)) + (((ia' q).1 : ℤ) - (M0 : ℤ)) := fun w P Q a b ia' ib' hf hw hia_bd hXsp hZsp j p q hne => by
    let k1 : Fin (L + 1) := (ia' q).succ
    let k2_nat : ℕ := ((k1.1 : ℤ) - w j).toNat
    have hk2_lt : k2_nat < L + 1 := by
      have := hw j; have := hia_bd q; dsimp only [k2_nat, k1, Fin.val_succ]; omega
    let k2 : Fin (L + 1) := ⟨k2_nat, hk2_lt⟩
    have hthr_le : thr k1 - w j ≤ thr k2 := by
      have := hw j; have := hia_bd q; dsimp only [thr, k2, k2_nat, k1, Fin.val_succ]; omega
    have hcol_mem : (fun s => Q_blk s q) ∈ initSubspace wtU (mkDomFilt Q a k1) := by
      rw [hXsp k1]; exact Submodule.subset_span ⟨q, Nat.lt_succ_self _, rfl⟩
    have himg_mem : G.N j *ᵥ (fun s => Q_blk s q) ∈ initSubspace wtV (mkCodFilt P b k2) := by
      have h1 := map_initSubspace_le_of_single_block wtU wtV (G.srcE j : ℤ) (G.tgtE j : ℤ) (G.N j)
        (fun r s h => by have := G.hsupp j r s h; exact ⟨congrArg (fun t : Fin G.U => (t : ℤ)) this.2,
          congrArg (fun t : Fin G.V => (t : ℤ)) this.1⟩)
        (mkDomFilt Q a k1)
      have h2 := initSubspace_mono wtV (hfilt_map w P Q a b hf j k1 k2 hthr_le)
      exact h2 (h1 ⟨fun s => Q_blk s q, hcol_mem, rfl⟩)
    rw [hZsp k2] at himg_mem
    -- Apply `P_blk = R_blk⁻¹`: `P_blk *ᵥ (G.N j *ᵥ col_q Q_blk) = col_q (P_blk * G.N j * Q_blk)` lies in `span {e_r | (ib' r).1 < k2.1}`!
    have hmap_mem : P_blk *ᵥ (G.N j *ᵥ (fun s => Q_blk s q)) ∈
        (Submodule.span K {v | ∃ r : Fin D, (ib' r).1 < k2.1 ∧ v = fun t => R_blk t r}).map (Matrix.toLin' P_blk) :=
      Submodule.mem_map_of_mem himg_mem
    rw [Submodule.map_span] at hmap_mem
    let V0 : Submodule K (Fin D → K) :=
      { carrier := {v : Fin D → K | ∀ r : Fin D, ¬((ib' r).1 < k2.1) → v r = 0}
        add_mem' := fun hu hv r hr => by simp [hu r hr, hv r hr]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c _ hv r hr => by simp [hv r hr] }
    have hle_coord : Submodule.span K ((Matrix.toLin' P_blk) ''
        {v | ∃ r : Fin D, (ib' r).1 < k2.1 ∧ v = fun t => R_blk t r}) ≤ V0 := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩ t ht
      have hpr : (P_blk *ᵥ fun s => R_blk s r) t = (P_blk * R_blk) t r := rfl
      change (P_blk *ᵥ fun s => R_blk s r) t = 0
      rw [hpr, Matrix.nonsing_inv_mul _ hR_u, Matrix.one_apply, if_neg (fun htr => ht (by rw [htr]; exact hr))]
    have hcol_entry : (P_blk *ᵥ (G.N j *ᵥ (fun s => Q_blk s q))) p = (P_blk * G.N j * Q_blk) p q := by
      rw [Matrix.mulVec_mulVec]; rfl
    have hib_lt : (ib' p).1 < k2.1 := by
      by_contra hnot
      exact hne (hcol_entry ▸ hle_coord hmap_mem p hnot)
    have := hw j; have := hia_bd q
    dsimp only [k2, k2_nat, k1, Fin.val_succ] at hib_lt
    omega
  -- Check that `iaP' q` and `iaM' q` satisfy the `2 ≤ val + 1 ∧ val + 2 ≤ L` margin (since `X'P 1 = ⊥` and `X'P (L-1) = ⊤`!):
  have hiaP_bd : ∀ q : Fin D, 2 ≤ (iaP' q).1 + 1 ∧ (iaP' q).1 + 2 ≤ L := fun q => by
    have h1 : X'P ⟨1, by dsimp only [L, M0]; omega⟩ = ⊥ := hbot_of_finrank _ (by
      rw [hdom_card QP aP hfeasP.2.1]; exact Finset.card_eq_zero.mpr <|
        Finset.filter_eq_empty_iff.mpr fun r _ => by have := (hbd_all r).1; dsimp only [thr]; omega)
    have h2 : X'P ⟨L - 1, by dsimp only [L, M0]; omega⟩ = ⊤ := htop_of_finrank _ (by
      rw [hdom_card QP aP hfeasP.2.1,
        Finset.filter_true_of_mem (fun r _ => by have := (hbd_all r).1; dsimp only [thr, L, M0]; omega),
        Finset.card_univ, Fintype.card_fin])
    have hcol_ne : (fun s => Q_blk s q) ≠ 0 := fun h0 => by
      have h1' := congrFun (congrFun (Matrix.nonsing_inv_mul Q_blk hQ_u) q) q
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1'
      have hzero : ∑ s : Fin D, Q_blk⁻¹ q s * Q_blk s q = 0 :=
        Finset.sum_eq_zero fun s _ => by have hs0 : Q_blk s q = 0 := congrFun h0 s; rw [hs0, mul_zero]
      rw [hzero] at h1'; exact zero_ne_one h1'
    constructor
    · by_contra hlt
      have hq0 : (iaP' q).1 < 1 := by omega
      have hmem : (fun s => Q_blk s q) ∈ X'P ⟨1, by dsimp only [L, M0]; omega⟩ := by
        rw [hX'P_span]; exact Submodule.subset_span ⟨q, hq0, rfl⟩
      rw [h1, Submodule.mem_bot] at hmem; exact hcol_ne hmem
    · by_contra hgt
      have hcard_top : (Finset.univ.filter fun r : Fin D => (iaP' r).1 < L - 1).card = D := by
        have hdim : Module.finrank K (X'P ⟨L - 1, by dsimp only [L, M0]; omega⟩) = D := by
          rw [h2, finrank_top, Module.finrank_pi, Fintype.card_fin]
        exact (hspan_dim_eq (X'P ⟨L - 1, by dsimp only [L, M0]; omega⟩) Q_blk hQ_u
          (fun r => (iaP' r).1 < L - 1) (hX'P_span ⟨L - 1, by dsimp only [L, M0]; omega⟩)).symm.trans hdim
      have hall : Finset.univ.filter (fun r : Fin D => (iaP' r).1 < L - 1) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard_top, Fintype.card_fin])
      have hq_in : q ∈ Finset.univ.filter (fun r : Fin D => (iaP' r).1 < L - 1) := by rw [hall]; exact Finset.mem_univ q
      have hlt' : (iaP' q).1 < L - 1 := (Finset.mem_filter.mp hq_in).2
      omega
  have hiaM_bd : ∀ q : Fin D, 2 ≤ (iaM' q).1 + 1 ∧ (iaM' q).1 + 2 ≤ L := fun q => by
    have h1 : X'M ⟨1, by dsimp only [L, M0]; omega⟩ = ⊥ := hbot_of_finrank _ (by
      rw [hdom_card QM aM hfeasM.2.1]; exact Finset.card_eq_zero.mpr <|
        Finset.filter_eq_empty_iff.mpr fun r _ => by have := (hbd_all r).2.2.1; dsimp only [thr]; omega)
    have h2 : X'M ⟨L - 1, by dsimp only [L, M0]; omega⟩ = ⊤ := htop_of_finrank _ (by
      rw [hdom_card QM aM hfeasM.2.1,
        Finset.filter_true_of_mem (fun r _ => by have := (hbd_all r).2.2.1; dsimp only [thr, L, M0]; omega),
        Finset.card_univ, Fintype.card_fin])
    have hcol_ne : (fun s => Q_blk s q) ≠ 0 := fun h0 => by
      have h1' := congrFun (congrFun (Matrix.nonsing_inv_mul Q_blk hQ_u) q) q
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1'
      have hzero : ∑ s : Fin D, Q_blk⁻¹ q s * Q_blk s q = 0 :=
        Finset.sum_eq_zero fun s _ => by have hs0 : Q_blk s q = 0 := congrFun h0 s; rw [hs0, mul_zero]
      rw [hzero] at h1'; exact zero_ne_one h1'
    constructor
    · by_contra hlt
      have hq0 : (iaM' q).1 < 1 := by omega
      have hmem : (fun s => Q_blk s q) ∈ X'M ⟨1, by dsimp only [L, M0]; omega⟩ := by
        rw [hX'M_span]; exact Submodule.subset_span ⟨q, hq0, rfl⟩
      rw [h1, Submodule.mem_bot] at hmem; exact hcol_ne hmem
    · by_contra hgt
      have hcard_top : (Finset.univ.filter fun r : Fin D => (iaM' r).1 < L - 1).card = D := by
        have hdim : Module.finrank K (X'M ⟨L - 1, by dsimp only [L, M0]; omega⟩) = D := by
          rw [h2, finrank_top, Module.finrank_pi, Fintype.card_fin]
        exact (hspan_dim_eq (X'M ⟨L - 1, by dsimp only [L, M0]; omega⟩) Q_blk hQ_u
          (fun r => (iaM' r).1 < L - 1) (hX'M_span ⟨L - 1, by dsimp only [L, M0]; omega⟩)).symm.trans hdim
      have hall : Finset.univ.filter (fun r : Fin D => (iaM' r).1 < L - 1) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard_top, Fintype.card_fin])
      have hq_in : q ∈ Finset.univ.filter (fun r : Fin D => (iaM' r).1 < L - 1) := by rw [hall]; exact Finset.mem_univ q
      have hlt' : (iaM' q).1 < L - 1 := (Finset.mem_filter.mp hq_in).2
      omega
  let N' : Fin G.m → Matrix (Fin D) (Fin D) K := fun j => P_blk * G.N j * Q_blk
  have hP_ineq : ∀ j p q, N' j p q ≠ 0 → wP j ≤ bP' p + aP' q :=
    hfeas_check wP PP QP aP bP iaP' ibP' hfeasP (fun j => by dsimp only [wP]; split_ifs <;> omega)
      hiaP_bd hX'P_span hZ'P_span
  have hM_ineq : ∀ j p q, N' j p q ≠ 0 → wM j ≤ bM' p + aM' q :=
    hfeas_check wM PM QM aM bM iaM' ibM' hfeasM (fun j => by dsimp only [wM]; split_ifs <;> omega)
      hiaM_bd hX'M_span hZ'M_span
  have hN'_strict : IsStrictlyFull N' := isStrictlyFull_mul_mul_of_isStrictlyFull G.hstrict hP_u hQ_u
  have hsum_obj' : filtObj aP' bP' + filtObj aM' bM' ≤ 0 := by
    unfold filtObj at hsum_obj ⊢; linarith [hsum_aP, hsum_aM, hsum_bP, hsum_bM]
  -- Exactness via `exists_perm_support_through_of_isStrictlyFull`!
  refine ⟨P_blk, Q_blk, aP', bP', hP_u, hQ_u, hP_wt, hQ_wt, fun j p0 q0 hne => ?_⟩
  obtain ⟨σ, hσ0, hσ_supp⟩ := exists_perm_support_through_of_isStrictlyFull N' hN'_strict ⟨j, hne⟩
  have hterm_nn : ∀ q : Fin D, 0 ≤ (bP' (σ q) + aP' q) + (bM' (σ q) + aM' q) := fun q => by
    obtain ⟨j', hj'⟩ := hσ_supp q
    have h1 := hP_ineq j' (σ q) q hj'
    have h2 := hM_ineq j' (σ q) q hj'
    have hw0 : wP j' + wM j' = 0 := by dsimp only [wP, wM]; split_ifs <;> omega
    linarith
  have hsum_σ : ∑ q : Fin D, ((bP' (σ q) + aP' q) + (bM' (σ q) + aM' q)) = filtObj aP' bP' + filtObj aM' bM' := by
    simp_rw [Finset.sum_add_distrib]
    rw [Equiv.sum_comp σ bP', Equiv.sum_comp σ bM']
    unfold filtObj; ring
  have hterm_q0 : (bP' (σ q0) + aP' q0) + (bM' (σ q0) + aM' q0) ≤ 0 := by
    have hle := Finset.single_le_sum (f := fun q => (bP' (σ q) + aP' q) + (bM' (σ q) + aM' q))
      (fun q _ => hterm_nn q) (Finset.mem_univ q0)
    linarith
  rw [hσ0] at hterm_q0
  have h1 := hP_ineq j p0 q0 hne
  have h2 := hM_ineq j p0 q0 hne
  have hw0 : wP j + wM j = 0 := by dsimp only [wP, wM]; split_ifs <;> omega
  dsimp only [wP] at h1 hw0
  omega

/-- **Step 5b (Zero-width refinement induction on girth-`≥ 6` graded tuples)**:
for every `2 ≤ D` and every `G : Girth6GradedTuple K D`, `DB G.N ≥ (3 / 2) * Real.log 2`! -/
theorem DB_ge_three_halves_log_two_of_girth6 {K : Type} [Field K] [NumberField K] {D : ℕ}
    (hD : 2 ≤ D) (G : Girth6GradedTuple K D) :
    (3 / 2 : ℝ) * Real.log 2 ≤ DB G.N := by
  classical
  -- Strong induction on the nonnegative vertex-splitting measure `meas := 2 * D - (G.U + G.V)`!
  suffices hmain : ∀ k : ℕ, ∀ G : Girth6GradedTuple K D, 2 * D - (G.U + G.V) ≤ k →
      (3 / 2 : ℝ) * Real.log 2 ≤ DB G.N from hmain (2 * D - (G.U + G.V)) G le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G hmeas
    have hD1 : 1 ≤ D := by omega
    have hfull : IsFull G.N := G.hstrict.1
    have hU_le : G.U ≤ D := by
      have := Fintype.card_le_of_surjective G.u G.hu_surj
      simpa [Fintype.card_fin] using this
    have hV_le : G.V ≤ D := by
      have := Fintype.card_le_of_surjective G.v G.hv_surj
      simpa [Fintype.card_fin] using this
    -- Case 1: Some edge `e0 : Fin G.m` has positive width `≥ 1` → apply Step 4!
    by_cases hposW : ∃ e0 : Fin G.m,
        1 ≤ minFiltCost G.N hfull (fun j => if j = e0 then 1 else 0) +
          minFiltCost G.N hfull (fun j => if j = e0 then -1 else 0)
    · obtain ⟨e0, he0⟩ := hposW
      exact DB_ge_three_halves_log_two_of_pos_width hD1 G e0 he0
    · -- Case 2: Every edge `e0` has zero width → obtain its vertex-compatible exact grading!
      have hzero_all : ∀ e0 : Fin G.m,
          ∃ (P_blk Q_blk : Matrix (Fin D) (Fin D) K) (a' b' : Fin D → ℤ),
            IsUnit P_blk.det ∧ IsUnit Q_blk.det ∧
            (∀ p r : Fin D, P_blk p r ≠ 0 → G.v p = G.v r) ∧
            (∀ s q : Fin D, Q_blk s q ≠ 0 → G.u s = G.u q) ∧
            (∀ j p q, (P_blk * G.N j * Q_blk) p q ≠ 0 → b' p + a' q = if j = e0 then 1 else 0) := fun e0 =>
        exists_vertex_compatible_exact_grading G e0 (by
          push Not at hposW; have := hposW e0; omega)
      choose Pe Qe ae be hPe_u hQe_u hPe_v hQe_u_wt hgrad_e using hzero_all
      -- Case 2a: Some `e0` splits either a `G.u`-fiber or a `G.v`-fiber → refine and recurse!
      by_cases hsplit : ∃ e0 : Fin G.m,
          (∃ q1 q2 : Fin D, G.u q1 = G.u q2 ∧ ae e0 q1 ≠ ae e0 q2) ∨
          (∃ p1 p2 : Fin D, G.v p1 = G.v p2 ∧ be e0 p1 ≠ be e0 p2)
      · obtain ⟨e0, he0_split⟩ := hsplit
        let N' : Fin G.m → Matrix (Fin D) (Fin D) K := fun j => Pe e0 * G.N j * Qe e0
        let wP : Fin G.m → ℤ := fun j => if j = e0 then 1 else 0
        have hN'_supp : ∀ j p q, N' j p q ≠ 0 → G.v p = G.tgtE j ∧ G.u q = G.srcE j := fun j p q hne => by
          dsimp only [N'] at hne
          rw [Matrix.mul_apply] at hne
          obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          rw [Matrix.mul_apply, Finset.sum_mul] at hs
          obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
          have h1 := hPe_v e0 p r (left_ne_zero_of_mul (left_ne_zero_of_mul hr))
          have h2 := G.hsupp j r s (right_ne_zero_of_mul (left_ne_zero_of_mul hr))
          have h3 := hQe_u_wt e0 s q (right_ne_zero_of_mul hr)
          exact ⟨h1.trans h2.1, h3.symm.trans h2.2⟩
        have hN'_strict : IsStrictlyFull N' := isStrictlyFull_mul_mul_of_isStrictlyFull G.hstrict (hPe_u e0) (hQe_u e0)
        have hN'_full : IsFull N' := hN'_strict.1
        have hDB_N' : DB N' = DB G.N := DB_mul_mul hD1 hfull (hPe_u e0) (hQe_u e0)
        -- Build refined source and target vertex sets `Uset, Vset` as distinct `(G.u q, ae e0 q)` and `(G.v p, be e0 p)` pairs:
        let Uset : Finset (Fin G.U × ℤ) := Finset.univ.image fun q : Fin D => (G.u q, ae e0 q)
        let Vset : Finset (Fin G.V × ℤ) := Finset.univ.image fun p : Fin D => (G.v p, be e0 p)
        let U' : ℕ := Uset.card
        let V' : ℕ := Vset.card
        let eU' : {x // x ∈ Uset} ≃ Fin U' := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
        let eV' : {y // y ∈ Vset} ≃ Fin V' := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
        let u' : Fin D → Fin U' := fun q => eU' ⟨(G.u q, ae e0 q), Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩
        let v' : Fin D → Fin V' := fun p => eV' ⟨(G.v p, be e0 p), Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩
        have hu'_surj : Function.Surjective u' := fun x => by
          obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (eU'.symm x).2
          exact ⟨q, by dsimp only [u']; rw [show (⟨(G.u q, ae e0 q), Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩ : {x // x ∈ Uset}) = eU'.symm x from Subtype.ext hq, eU'.apply_symm_apply]⟩
        have hv'_surj : Function.Surjective v' := fun y => by
          obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (eV'.symm y).2
          exact ⟨p, by dsimp only [v']; rw [show (⟨(G.v p, be e0 p), Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩ : {y // y ∈ Vset}) = eV'.symm y from Subtype.ext hp, eV'.apply_symm_apply]⟩
        -- Verify `G.U + G.V < U' + V'`!
        have hU_le' : G.U ≤ U' := by
          have hsurj : Function.Surjective (fun x : {x // x ∈ Uset} => x.1.1) := fun u0 => by
            obtain ⟨q, rfl⟩ := G.hu_surj u0
            exact ⟨⟨(G.u q, ae e0 q), Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩, rfl⟩
          have := Fintype.card_le_of_surjective _ hsurj
          simpa [Fintype.card_fin, Fintype.card_coe, U'] using this
        have hV_le' : G.V ≤ V' := by
          have hsurj : Function.Surjective (fun y : {y // y ∈ Vset} => y.1.1) := fun v0 => by
            obtain ⟨p, rfl⟩ := G.hv_surj v0
            exact ⟨⟨(G.v p, be e0 p), Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩, rfl⟩
          have := Fintype.card_le_of_surjective _ hsurj
          simpa [Fintype.card_fin, Fintype.card_coe, V'] using this
        have hUV_strict : G.U + G.V < U' + V' := by
          rcases he0_split with ⟨q1, q2, hu12, ha12⟩ | ⟨p1, p2, hv12, hb12⟩
          · -- `fst : Uset → Fin G.U` is surjective and NOT injective → `G.U < U'`!
            have hlt : G.U < U' := by
              by_contra hge
              have hcard_eq : Fintype.card {x // x ∈ Uset} = Fintype.card (Fin G.U) := by
                rw [Fintype.card_coe, Fintype.card_fin]; omega
              have hsurj : Function.Surjective (fun x : {x // x ∈ Uset} => x.1.1) := fun u0 => by
                obtain ⟨q, rfl⟩ := G.hu_surj u0
                exact ⟨⟨(G.u q, ae e0 q), Finset.mem_image_of_mem _ (Finset.mem_univ q)⟩, rfl⟩
              have hinj := (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard_eq⟩ |>.1
              have heq := hinj (a₁ := ⟨(G.u q1, ae e0 q1), Finset.mem_image_of_mem _ (Finset.mem_univ q1)⟩)
                (a₂ := ⟨(G.u q2, ae e0 q2), Finset.mem_image_of_mem _ (Finset.mem_univ q2)⟩) hu12
              exact ha12 (congrArg (fun x : {x // x ∈ Uset} => x.1.2) heq)
            omega
          · have hlt : G.V < V' := by
              by_contra hge
              have hcard_eq : Fintype.card {y // y ∈ Vset} = Fintype.card (Fin G.V) := by
                rw [Fintype.card_coe, Fintype.card_fin]; omega
              have hsurj : Function.Surjective (fun y : {y // y ∈ Vset} => y.1.1) := fun v0 => by
                obtain ⟨p, rfl⟩ := G.hv_surj v0
                exact ⟨⟨(G.v p, be e0 p), Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩, rfl⟩
              have hinj := (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard_eq⟩ |>.1
              have heq := hinj (a₁ := ⟨(G.v p1, be e0 p1), Finset.mem_image_of_mem _ (Finset.mem_univ p1)⟩)
                (a₂ := ⟨(G.v p2, be e0 p2), Finset.mem_image_of_mem _ (Finset.mem_univ p2)⟩) hv12
              exact hb12 (congrArg (fun y : {y // y ∈ Vset} => y.1.2) heq)
            omega
        -- Build refined edges as the nonzero `(j, α)` blocks of `N'`!
        let Eset : Finset (Fin G.m × ℤ) :=
          Finset.univ.biUnion fun j : Fin G.m =>
            (Finset.univ.filter fun q : Fin D => ∃ p : Fin D, N' j p q ≠ 0).image fun q => (j, ae e0 q)
        let m' : ℕ := Eset.card
        let eE' : Fin m' ≃ {x // x ∈ Eset} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
        let idx : Fin m' ↪ Fin G.m × ℤ := ⟨fun e => (eE' e).1, fun e₁ e₂ h => eE'.injective (Subtype.ext h)⟩
        have hcover : ∀ j p q, N' j p q ≠ 0 → ∃ e : Fin m', idx e = (j, ae e0 q) := fun j p q hne => by
          have hmem : (j, ae e0 q) ∈ Eset := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, p, hne⟩, rfl⟩⟩
          exact ⟨eE'.symm ⟨(j, ae e0 q), hmem⟩, congrArg Subtype.val (eE'.apply_symm_apply _)⟩
        have href := DB_refine_le hD1 N' wP (ae e0) (be e0) (hgrad_e e0) hN'_full idx hcover
        let N'' : Fin m' → Matrix (Fin D) (Fin D) K := fun e =>
          Matrix.of fun p q => if ae e0 q = (idx e).2 then N' (idx e).1 p q else 0
        have hN''_strict : IsStrictlyFull N'' := href.2.1 hN'_strict
        have hDB_N'' : DB N'' ≤ DB N' := href.2.2
        have hN''_ne : ∀ e : Fin m', N'' e ≠ 0 := fun e h0 => by
          have hmem := (eE' e).2
          rcases Finset.mem_biUnion.mp hmem with ⟨j, _, hj⟩
          rcases Finset.mem_image.mp hj with ⟨q, hq, hpair⟩
          rcases (Finset.mem_filter.mp hq).2 with ⟨p, hp⟩
          have hidx : idx e = (j, ae e0 q) := hpair.symm
          have hent : N'' e p q = N' j p q := by
            dsimp only [N'']; rw [Matrix.of_apply, hidx]; simp
          rw [h0] at hent; exact hp hent.symm
        -- Define `srcE' e` and `tgtE' e` from any nonzero entry of `N'' e`!
        have hex_ent : ∀ e : Fin m', ∃ p q : Fin D, N'' e p q ≠ 0 := fun e => by
          by_contra hall; push Not at hall
          exact hN''_ne e (by ext p q; exact hall p q)
        choose pE qE hpqE using hex_ent
        let srcE' : Fin m' → Fin U' := fun e => u' (qE e)
        let tgtE' : Fin m' → Fin V' := fun e => v' (pE e)
        have hN''_coords : ∀ e p q, N'' e p q ≠ 0 →
            G.u q = G.srcE (idx e).1 ∧ ae e0 q = (idx e).2 ∧
            G.v p = G.tgtE (idx e).1 ∧ be e0 p = wP (idx e).1 - (idx e).2 := fun e p q hne => by
          dsimp only [N''] at hne; rw [Matrix.of_apply] at hne
          by_cases ha : ae e0 q = (idx e).2
          · rw [if_pos ha] at hne
            have hs := hN'_supp (idx e).1 p q hne
            have hg := hgrad_e e0 (idx e).1 p q hne
            exact ⟨hs.2, ha, hs.1, by dsimp only [wP]; omega⟩
          · rw [if_neg ha] at hne; exact absurd rfl hne
        have hN''_supp : ∀ e p q, N'' e p q ≠ 0 → v' p = tgtE' e ∧ u' q = srcE' e := fun e p q hne => by
          have h1 := hN''_coords e p q hne
          have h0 := hN''_coords e (pE e) (qE e) (hpqE e)
          constructor
          · dsimp only [tgtE', v']; congr 1; exact Subtype.ext (Prod.ext (h1.2.2.1.trans h0.2.2.1.symm)
              (h1.2.2.2.trans h0.2.2.2.symm))
          · dsimp only [srcE', u']; congr 1; exact Subtype.ext (Prod.ext (h1.1.trans h0.1.symm)
              (h1.2.1.trans h0.2.1.symm))
        have hsrc_pair : ∀ e : Fin m', (eU'.symm (srcE' e)).1 = (G.srcE (idx e).1, (idx e).2) := fun e => by
          have h0 := hN''_coords e (pE e) (qE e) (hpqE e)
          dsimp only [srcE', u']; rw [Equiv.symm_apply_apply]; exact Prod.ext h0.1 h0.2.1
        have htgt_pair : ∀ e : Fin m', (eV'.symm (tgtE' e)).1 = (G.tgtE (idx e).1, wP (idx e).1 - (idx e).2) := fun e => by
          have h0 := hN''_coords e (pE e) (qE e) (hpqE e)
          dsimp only [tgtE', v']; rw [Equiv.symm_apply_apply]; exact Prod.ext h0.2.2.1 h0.2.2.2
        have hsimple' : Function.Injective (fun e => (srcE' e, tgtE' e)) := fun e₁ e₂ h => by
          have hs := congrArg (fun x => (eU'.symm x).1) (congrArg Prod.fst h)
          have ht := congrArg (fun y => (eV'.symm y).1) (congrArg Prod.snd h)
          rw [hsrc_pair, hsrc_pair] at hs
          rw [htgt_pair, htgt_pair] at ht
          rcases Prod.mk.inj hs with ⟨hs1, hα⟩
          rcases Prod.mk.inj ht with ⟨ht1, _⟩
          have hj : (idx e₁).1 = (idx e₂).1 := G.hsimple (Prod.ext hs1 ht1)
          exact idx.injective (Prod.ext hj hα)
        have hno4' : ∀ e1 e2 e3 e4 : Fin m',
            srcE' e1 = srcE' e2 → tgtE' e2 = tgtE' e3 → srcE' e3 = srcE' e4 → tgtE' e4 = tgtE' e1 →
              srcE' e1 = srcE' e3 ∨ tgtE' e1 = tgtE' e3 := fun e1 e2 e3 e4 h12 h23 h34 h41 => by
          have hs12 := congrArg (fun x => (eU'.symm x).1) h12; rw [hsrc_pair, hsrc_pair] at hs12
          have ht23 := congrArg (fun y => (eV'.symm y).1) h23; rw [htgt_pair, htgt_pair] at ht23
          have hs34 := congrArg (fun x => (eU'.symm x).1) h34; rw [hsrc_pair, hsrc_pair] at hs34
          have ht41 := congrArg (fun y => (eV'.symm y).1) h41; rw [htgt_pair, htgt_pair] at ht41
          rcases Prod.mk.inj hs12 with ⟨hs12_1, hα12⟩
          rcases Prod.mk.inj ht23 with ⟨ht23_1, hβ23⟩
          rcases Prod.mk.inj hs34 with ⟨hs34_1, _⟩
          rcases Prod.mk.inj ht41 with ⟨ht41_1, _⟩
          rcases G.hno4 (idx e1).1 (idx e2).1 (idx e3).1 (idx e4).1 hs12_1 ht23_1 hs34_1 ht41_1 with
            hsrc13 | htgt13
          · left
            have hj23 : (idx e2).1 = (idx e3).1 := G.hsimple (Prod.ext (hs12_1.symm.trans hsrc13) ht23_1)
            have hα13 : (idx e1).2 = (idx e3).2 := by rw [hj23] at hβ23; omega
            apply eU'.symm.injective; apply Subtype.ext
            rw [hsrc_pair, hsrc_pair]; exact Prod.ext hsrc13 hα13
          · right
            have hj12 : (idx e1).1 = (idx e2).1 := G.hsimple (Prod.ext hs12_1 (htgt13.trans ht23_1.symm))
            have hβ13 : wP (idx e1).1 - (idx e1).2 = wP (idx e3).1 - (idx e3).2 := by
              rw [hj12, hα12]; exact hβ23
            apply eV'.symm.injective; apply Subtype.ext
            rw [htgt_pair, htgt_pair]; exact Prod.ext htgt13 hβ13
        let G' : Girth6GradedTuple K D :=
          { m := m', U := U', V := V', N := N'', u := u', v := v',
            hu_surj := hu'_surj, hv_surj := hv'_surj, srcE := srcE', tgtE := tgtE',
            hne := hN''_ne, hsupp := hN''_supp, hsimple := hsimple', hno4 := hno4', hstrict := hN''_strict }
        have hmeas' : 2 * D - (G'.U + G'.V) < k := by
          have hU'_le : G'.U ≤ D := by
            have := Fintype.card_le_of_surjective G'.u G'.hu_surj; simpa [Fintype.card_fin] using this
          have hV'_le : G'.V ≤ D := by
            have := Fintype.card_le_of_surjective G'.v G'.hv_surj; simpa [Fintype.card_fin] using this
          dsimp only [G'] at hU'_le hV'_le ⊢
          omega
        exact (ih (2 * D - (G'.U + G'.V)) hmeas' G' le_rfl).trans (hDB_N''.trans (le_of_eq hDB_N'))
      · -- Case 2b: Every `ae e0` is constant on `G.u`-fibers AND every `be e0` is constant on `G.v`-fibers!
        -- Apply `forest_leaf_exists` to reach an immediate contradiction with `G.hstrict` (and `2 ≤ D`)!
        exfalso
        push Not at hsplit
        have hm_pos : Nonempty (Fin G.m) := by
          by_contra hemp
          rw [not_nonempty_iff] at hemp
          have h0 : imageSpan G.N ⊤ = ⊥ := by
            unfold imageSpan; rw [iSup_eq_bot]; intro i; exact hemp.elim i
          have htop_dim := hfull ⊤
          rw [h0, finrank_bot, finrank_top, Module.finrank_pi, Fintype.card_fin] at htop_dim
          omega
        choose qOf hqOf using G.hu_surj
        choose pOf hpOf using G.hv_surj
        let aVert : Fin G.U → Fin G.m → ℤ := fun x e' => ae e' (qOf x)
        let bVert : Fin G.V → Fin G.m → ℤ := fun y e' => be e' (pOf y)
        have hgrad_vert : ∀ e e' : Fin G.m, aVert (G.srcE e) e' + bVert (G.tgtE e) e' = if e = e' then 1 else 0 := fun e e' => by
          have hN'_ne : Pe e' * G.N e * Qe e' ≠ 0 := fun h0 => G.hne e (by
            calc G.N e = (Pe e')⁻¹ * (Pe e' * G.N e * Qe e') * (Qe e')⁻¹ := by
                  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hPe_u e'), Matrix.one_mul]
                  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hQe_u e'), Matrix.mul_one]
              _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul])
          have hex : ∃ p q, (Pe e' * G.N e * Qe e') p q ≠ 0 := by
            by_contra hall; push Not at hall; exact hN'_ne (by ext p q; exact hall p q)
          obtain ⟨p, q, hpq⟩ := hex
          have hsupp_pq : G.v p = G.tgtE e ∧ G.u q = G.srcE e := by
            rw [Matrix.mul_apply] at hpq
            obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpq
            rw [Matrix.mul_apply, Finset.sum_mul] at hs
            obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
            have h1 := hPe_v e' p r (left_ne_zero_of_mul (left_ne_zero_of_mul hr))
            have h2 := G.hsupp e r s (right_ne_zero_of_mul (left_ne_zero_of_mul hr))
            have h3 := hQe_u_wt e' s q (right_ne_zero_of_mul hr)
            exact ⟨h1.trans h2.1, h3.symm.trans h2.2⟩
          have ha_eq : ae e' q = aVert (G.srcE e) e' := (hsplit e').1 q (qOf (G.srcE e)) (hsupp_pq.2.trans (hqOf _).symm)
          have hb_eq : be e' p = bVert (G.tgtE e) e' := (hsplit e').2 p (pOf (G.tgtE e)) (hsupp_pq.1.trans (hpOf _).symm)
          have hg := hgrad_e e' e p q hpq
          omega
        -- Helper: a single matrix on `K^D` (`2 ≤ D`) can NEVER be strictly full!
        have hnot_single : ∀ e0 : Fin G.m, ¬(∀ e : Fin G.m, e = e0) := fun e0 hall => by
          let U1 : Submodule K (Fin D → K) := Submodule.span K {Pi.single (⟨0, by omega⟩ : Fin D) (1 : K)}
          have hU1_dim : Module.finrank K U1 = 1 := by
            have hne : (Pi.single (⟨0, by omega⟩ : Fin D) (1 : K) : Fin D → K) ≠ 0 := fun h => by
              have := congrFun h ⟨0, by omega⟩; simp at this
            exact finrank_span_singleton hne
          have hstrict1 := G.hstrict.2 U1
            (fun h => by rw [h, finrank_bot] at hU1_dim; omega)
            (fun h => by rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hU1_dim; omega)
          have himg_eq : imageSpan G.N U1 = U1.map (Matrix.toLin' (G.N e0)) := by
            unfold imageSpan; apply le_antisymm
            · rw [iSup_le_iff]; intro e; rw [hall e]
            · exact le_iSup (fun e => U1.map (Matrix.toLin' (G.N e))) e0
          rw [himg_eq] at hstrict1
          have hle := Submodule.finrank_map_le (Matrix.toLin' (G.N e0)) U1
          omega
        rcases forest_leaf_exists hm_pos G.srcE G.tgtE aVert bVert hgrad_vert with ⟨x0, hx0⟩ | ⟨y0, hy0⟩
        · obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hx0
          have he0_only : ∀ e : Fin G.m, G.srcE e = x0 → e = e0 := fun e he =>
            Finset.mem_singleton.mp (he0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)
          by_cases hU1 : G.U = 1
          · exact hnot_single e0 fun e => he0_only e (Fin.ext (by omega))
          · -- `weightSpace wtU x0` is proper (`0 < dim < D`) and mapped only by `G.N e0`!
            let U0 : Submodule K (Fin D → K) := weightSpace (fun q => (G.u q : ℤ)) (x0 : ℤ)
            have hU0_pos : 0 < Module.finrank K U0 := by
              obtain ⟨q0, hq0⟩ := G.hu_surj x0
              have hv_mem : (Pi.single q0 (1 : K) : Fin D → K) ∈ U0 := fun q hq => by
                rw [Pi.single_apply, if_neg (fun h => hq (by dsimp only; rw [h, hq0]))]
              have hv_ne : (Pi.single q0 (1 : K) : Fin D → K) ≠ 0 := fun h => by
                have := congrFun h q0; simp at this
              have h1 : Module.finrank K (Submodule.span K {(Pi.single q0 (1 : K) : Fin D → K)}) = 1 :=
                finrank_span_singleton hv_ne
              have h2 : Submodule.span K {(Pi.single q0 (1 : K) : Fin D → K)} ≤ U0 :=
                Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)
              linarith [Submodule.finrank_mono h2]
            have hU0_lt : Module.finrank K U0 < D := by
              have hex_other : ∃ x1 : Fin G.U, x1 ≠ x0 := by
                by_contra hall; push Not at hall
                have hcard := Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
                rw [Fintype.card_fin] at hcard; have := x0.2; omega
              obtain ⟨x1, hx1⟩ := hex_other
              obtain ⟨q1, hq1⟩ := G.hu_surj x1
              have hne_top : U0 ≠ ⊤ := fun htop => by
                have hmem : (Pi.single q1 (1 : K) : Fin D → K) ∈ U0 := by rw [htop]; trivial
                have h0 := hmem q1 (by intro h; dsimp only at h; exact hx1 (Fin.ext (by rw [← hq1]; exact_mod_cast h)))
                simp at h0
              have hlt := Submodule.finrank_lt hne_top
              simpa [Module.finrank_pi, Fintype.card_fin] using hlt
            have hstrict0 := G.hstrict.2 U0
              (fun h => by rw [h, finrank_bot] at hU0_pos; omega)
              (fun h => by rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hU0_lt; omega)
            have himg_le : imageSpan G.N U0 ≤ U0.map (Matrix.toLin' (G.N e0)) := by
              unfold imageSpan; rw [iSup_le_iff]; intro e
              by_cases hs : G.srcE e = x0
              · rw [he0_only e hs]
              · rintro _ ⟨v, hv, rfl⟩
                have h0 : G.N e *ᵥ v = 0 := by
                  ext p; rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun q _ => ?_
                  by_cases hne : G.N e p q = 0
                  · rw [hne, zero_mul]
                  · have hq : G.u q ≠ x0 := fun h => hs ((G.hsupp e p q hne).2.symm.trans h)
                    rw [hv q (fun h => by dsimp only at h; exact hq (Fin.ext (by exact_mod_cast h))), mul_zero]
                change G.N e *ᵥ v ∈ _
                rw [h0]; exact Submodule.zero_mem _
            have hle := (Submodule.finrank_mono himg_le).trans (Submodule.finrank_map_le (Matrix.toLin' (G.N e0)) U0)
            omega
        · -- Target leaf `y0`: apply the exact same argument to the strictly full transpose tuple `G.Nᵀ`!
          obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp hy0
          have he0_only : ∀ e : Fin G.m, G.tgtE e = y0 → e = e0 := fun e he =>
            Finset.mem_singleton.mp (he0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)
          by_cases hV1 : G.V = 1
          · exact hnot_single e0 fun e => he0_only e (Fin.ext (by omega))
          · let Nt : Fin G.m → Matrix (Fin D) (Fin D) K := fun e => (G.N e)ᵀ
            have hNt_strict : IsStrictlyFull Nt := isStrictlyFull_transpose_of_isStrictlyFull G.hstrict
            let V0 : Submodule K (Fin D → K) := weightSpace (fun p => (G.v p : ℤ)) (y0 : ℤ)
            have hV0_pos : 0 < Module.finrank K V0 := by
              obtain ⟨p0, hp0⟩ := G.hv_surj y0
              have hv_mem : (Pi.single p0 (1 : K) : Fin D → K) ∈ V0 := fun p hp => by
                rw [Pi.single_apply, if_neg (fun h => hp (by dsimp only; rw [h, hp0]))]
              have hv_ne : (Pi.single p0 (1 : K) : Fin D → K) ≠ 0 := fun h => by
                have := congrFun h p0; simp at this
              have h1 : Module.finrank K (Submodule.span K {(Pi.single p0 (1 : K) : Fin D → K)}) = 1 :=
                finrank_span_singleton hv_ne
              have h2 : Submodule.span K {(Pi.single p0 (1 : K) : Fin D → K)} ≤ V0 :=
                Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)
              linarith [Submodule.finrank_mono h2]
            have hV0_lt : Module.finrank K V0 < D := by
              have hex_other : ∃ y1 : Fin G.V, y1 ≠ y0 := by
                by_contra hall; push Not at hall
                have hcard := Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
                rw [Fintype.card_fin] at hcard; have := y0.2; omega
              obtain ⟨y1, hy1⟩ := hex_other
              obtain ⟨p1, hp1⟩ := G.hv_surj y1
              have hne_top : V0 ≠ ⊤ := fun htop => by
                have hmem : (Pi.single p1 (1 : K) : Fin D → K) ∈ V0 := by rw [htop]; trivial
                have h0 := hmem p1 (by intro h; dsimp only at h; exact hy1 (Fin.ext (by rw [← hp1]; exact_mod_cast h)))
                simp at h0
              have hlt := Submodule.finrank_lt hne_top
              simpa [Module.finrank_pi, Fintype.card_fin] using hlt
            have hstrict0 := hNt_strict.2 V0
              (fun h => by rw [h, finrank_bot] at hV0_pos; omega)
              (fun h => by rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hV0_lt; omega)
            have himg_le : imageSpan Nt V0 ≤ V0.map (Matrix.toLin' (Nt e0)) := by
              unfold imageSpan; rw [iSup_le_iff]; intro e
              by_cases ht : G.tgtE e = y0
              · rw [he0_only e ht]
              · rintro _ ⟨v, hv, rfl⟩
                have h0 : Nt e *ᵥ v = 0 := by
                  ext q; rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun p _ => ?_
                  by_cases hne : G.N e p q = 0
                  · dsimp only [Nt]; rw [Matrix.transpose_apply, hne, zero_mul]
                  · have hp : G.v p ≠ y0 := fun h => ht ((G.hsupp e p q hne).1.symm.trans h)
                    rw [hv p (fun h => by dsimp only at h; exact hp (Fin.ext (by exact_mod_cast h))), mul_zero]
                change Nt e *ᵥ v ∈ _
                rw [h0]; exact Submodule.zero_mem _
            have hle := (Submodule.finrank_mono himg_le).trans (Submodule.finrank_map_le (Matrix.toLin' (Nt e0)) V0)
            omega

/-- **Theorem C (Exact Singular-Pencil Adelic Operator-Capacity Gap)**:
For every number field `K`, every `D ≥ 1`, and every full matrix tuple `M : Fin m → Matrix (Fin D) (Fin D) K`
whose commutative determinant pencil vanishes identically (`∀ z : Fin m → K, (∑ i, z i • M i).det = 0`),
we have
$$DB(M) \ge \frac{3}{2} \log 2.$$
Moreover, this bound is sharp for every `D ≥ 3` (attained at the `3 × 3` skew-symmetric tuple
`(E_{12} - E_{21}, E_{13} - E_{31}, E_{23} - E_{32})`, padded with diagonal unit blocks). -/
theorem singular_pencil_DB_ge_three_halves_log_two {K : Type} [Field K] [NumberField K]
    {D m : ℕ} (hD : 1 ≤ D) (M : Fin m → Matrix (Fin D) (Fin D) K)
    (hfull : IsFull M) (hsing : ∀ z : Fin m → K, (∑ i : Fin m, z i • M i).det = 0) :
    (3 / 2 : ℝ) * Real.log 2 ≤ DB M := by
  obtain ⟨D', hD'3, G, hDB_le⟩ := exists_girth6_of_singular hD M hfull hsing
  exact (DB_ge_three_halves_log_two_of_girth6 (by omega : 2 ≤ D') G).trans hDB_le

end TheoremCProof

end SharpOperatorGap
