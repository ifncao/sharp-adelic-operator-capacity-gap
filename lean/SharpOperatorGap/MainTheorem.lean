import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
import SharpOperatorGap.RealInequalities
import SharpOperatorGap.Algebraic
import SharpOperatorGap.NonArchMetric
import SharpOperatorGap.ArchMetric
import SharpOperatorGap.AdelicBundle
import SharpOperatorGap.SlopeProof

/-!
# The Sharp Unconditional Adelic Operator-Capacity Gap (Theorems A & B)

This file defines the local operator capacities `qArch v M` (at infinite places `v`) and
`qFin w M` (at finite places `w`) and the global adelic operator-capacity height
`DB M = D * (∑_{v | ∞} n_v log q_v(M) + ∑'_{w < ∞} (1/[K:ℚ]) log q_w(M))`,
and proves completely unconditionally (with zero free-group lifts, zero compactness, and zero
external axioms):

- `qArch_pos`, `qFin_pos`, `summable_finWeight_log_qFin`, `DB_nonneg` (directly from
  `deg_diff_nonneg_of_isFull` + `arch_equalize_stack`!),
- `DB_mul_mul`: `GL_D(K) × GL_D(K)` invariance of `DB`,
- `DB_blockSplitMatrix_ge`: block superadditivity `DB [A, C; 0, B] ≥ DB A + DB B`,
- `DB_dim_one_ge_half_log_two`: `D = 1` with `≥ 2` nonzero slices gives `DB M ≥ (log 2) / 2`,
- `satisfiesF_imp_DB_zero`: `(F) → DB M = 0`,
- **Theorem B (`strictlyFull_sharp_gap`)**: for every strictly full tuple `M : ι → M_D(K)`
  with `D ≥ 2`, `DB M ≥ (D / 2) * log (1 + 1 / D) ≥ log (3 / 2) > (log 2) / 2`,
- **Theorem A (`sharp_operator_capacity_gap`)**: for every full tuple `M : ι → M_D(K)`
  with `D ≥ 1`:
  1. `DB M = 0 ↔ SatisfiesF M`,
  2. `¬ SatisfiesF M → (Real.log 2) / 2 ≤ DB M`,
- **Extension-invariant Corollary (`sharp_operator_capacity_gap_ext`)**: via `satisfiesF_map_iff`,
  for ANY field extension `f : K →+* L`, `DB M = 0 ↔ SatisfiesF (fun i => (M i).map f)`.
-/

namespace SharpOperatorGap

open Matrix Finset NumberField
open scoped ComplexOrder

section Definitions

variable {K : Type} [Field K] [NumberField K] {D : ℕ} {ι : Type*} [Fintype ι]

/-- Maximum entry absolute value across an entire matrix tuple over a valued field `(L, v)`. -/
noncomputable def tupleMaxEntry {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (A : ι → Matrix (Fin D) (Fin D) L) : ℝ :=
  ((Finset.univ.sup fun i : ι => (⟨maxEntryNorm v (A i), maxEntryNorm_nonneg v (A i)⟩ : NNReal) : NNReal) : ℝ)

lemma tupleMaxEntry_nonneg {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (A : ι → Matrix (Fin D) (Fin D) L) : 0 ≤ tupleMaxEntry v A :=
  NNReal.coe_nonneg _

lemma entry_le_tupleMaxEntry {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (A : ι → Matrix (Fin D) (Fin D) L) (i : ι) (p q : Fin D) :
    v (A i p q) ≤ tupleMaxEntry v A := by
  calc v (A i p q) ≤ maxEntryNorm v (A i) := entry_le_maxEntryNorm v (A i) p q
    _ ≤ tupleMaxEntry v A := by
      exact_mod_cast Finset.le_sup (f := fun j : ι => (⟨maxEntryNorm v (A j), maxEntryNorm_nonneg v (A j)⟩ : NNReal))
        (Finset.mem_univ i)

lemma maxEntryNorm_le_tupleMaxEntry {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (A : ι → Matrix (Fin D) (Fin D) L) (i : ι) :
    maxEntryNorm v (A i) ≤ tupleMaxEntry v A := by
  exact_mod_cast Finset.le_sup (f := fun j : ι => (⟨maxEntryNorm v (A j), maxEntryNorm_nonneg v (A j)⟩ : NNReal))
    (Finset.mem_univ i)

lemma tupleMaxEntry_le_iff {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (A : ι → Matrix (Fin D) (Fin D) L) {c : ℝ} (hc : 0 ≤ c) :
    tupleMaxEntry v A ≤ c ↔ ∀ i p q, v (A i p q) ≤ c := by
  constructor
  · intro h i p q; exact (entry_le_tupleMaxEntry v A i p q).trans h
  · intro h
    have hnn : (Finset.univ.sup fun i : ι => (⟨maxEntryNorm v (A i), maxEntryNorm_nonneg v (A i)⟩ : NNReal)) ≤
        ⟨c, hc⟩ :=
      Finset.sup_le fun i _ => by
        change maxEntryNorm v (A i) ≤ c
        exact (maxEntryNorm_le_iff v (A i) hc).mpr (h i)
    exact_mod_cast hnn

lemma exists_entry_eq_tupleMaxEntry {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (A : ι → Matrix (Fin D) (Fin D) L) (hne : ∃ i p q, A i p q ≠ 0) :
    ∃ i p q, v (A i p q) = tupleMaxEntry v A ∧ A i p q ≠ 0 := by
  obtain ⟨i₀, p₀, q₀, hne₀⟩ := hne
  have hpos : 0 < tupleMaxEntry v A :=
    lt_of_lt_of_le (v.pos hne₀) (entry_le_tupleMaxEntry v A i₀ p₀ q₀)
  have hne_idx : (Finset.univ : Finset (ι × Fin D × Fin D)).Nonempty :=
    ⟨(i₀, p₀, q₀), Finset.mem_univ _⟩
  obtain ⟨⟨i, p, q⟩, _, hmax⟩ :=
    Finset.univ.exists_max_image (fun x : ι × Fin D × Fin D => v (A x.1 x.2.1 x.2.2)) hne_idx
  have heq : v (A i p q) = tupleMaxEntry v A := by
    apply le_antisymm (entry_le_tupleMaxEntry v A i p q)
    exact (tupleMaxEntry_le_iff v A (v.nonneg _)).mpr fun i' p' q' =>
      hmax (i', p', q') (Finset.mem_univ _)
  have hne' : A i p q ≠ 0 := fun h0 => by rw [h0, map_zero] at heq; linarith
  exact ⟨i, p, q, heq, hne'⟩

lemma tupleMaxEntry_smul {L : Type*} [Field L] (v : AbsoluteValue L ℝ) (c : L)
    (A : ι → Matrix (Fin D) (Fin D) L) :
    tupleMaxEntry v (fun i => c • A i) = v c * tupleMaxEntry v A := by
  apply le_antisymm
  · rw [tupleMaxEntry_le_iff v _ (mul_nonneg (v.nonneg c) (tupleMaxEntry_nonneg v A))]
    intro i p q
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
    exact mul_le_mul_of_nonneg_left (entry_le_tupleMaxEntry v A i p q) (v.nonneg c)
  · by_cases hc : c = 0
    · rw [hc, map_zero, zero_mul]; exact tupleMaxEntry_nonneg _ _
    · by_cases hne : ∃ i p q, A i p q ≠ 0
      · obtain ⟨i, p, q, heq, _⟩ := exists_entry_eq_tupleMaxEntry v A hne
        rw [← heq, ← map_mul]
        exact entry_le_tupleMaxEntry v (fun j => c • A j) i p q
      · push Not at hne
        have h0 : tupleMaxEntry v A = 0 :=
          le_antisymm ((tupleMaxEntry_le_iff v A le_rfl).mpr fun i p q => by rw [hne i p q, map_zero])
            (tupleMaxEntry_nonneg v A)
        rw [h0, mul_zero]; exact tupleMaxEntry_nonneg _ _

/-- Scale-invariant archimedean local objective at infinite place `v`:
`((1/D) ∑_i ‖H M_i G‖_F^2)^{1/2} / |det(H G)|^{1/D}`. -/
noncomputable def archObj (v : InfinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K)
    (H G : Matrix (Fin D) (Fin D) ℂ) : ℝ :=
  Real.sqrt ((∑ i : ι, frobNormSq (H * (M i).map v.embedding * G)) / (D : ℝ)) *
    ‖H.det * G.det‖ ^ (-(1 : ℝ) / D)

/-- Archimedean local operator capacity `q_v(M)` at infinite place `v`. -/
noncomputable def qArch (v : InfinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K) : ℝ :=
  sInf { r : ℝ | ∃ H G : Matrix (Fin D) (Fin D) ℂ, IsUnit H.det ∧ IsUnit G.det ∧ r = archObj v M H G }

/-- Scale-invariant non-archimedean local objective at finite place `w` over extension `e`:
`max_{i,p,q} |H M_i G|_{v_L} / |det(H G)|_{v_L}^{1/D}`. -/
noncomputable def finObj (w : FinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K)
    (e : NonArchExt K w) (H G : Matrix (Fin D) (Fin D) e.L) : ℝ :=
  tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G) *
    (e.absVal (H.det * G.det)) ^ (-(1 : ℝ) / D)

/-- Non-archimedean local operator capacity `q_w(M)` at finite place `w`. -/
noncomputable def qFin (w : FinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K) : ℝ :=
  sInf { r : ℝ | ∃ (e : NonArchExt K w) (H G : Matrix (Fin D) (Fin D) e.L),
    IsUnit H.det ∧ IsUnit G.det ∧ r = finObj w M e H G }

/-- Global adelic operator-capacity height
`DB(M) = D * (∑_{v | ∞} n_v log q_v(M) + ∑'_{w < ∞} (1/[K:ℚ]) log q_w(M))`. -/
noncomputable def DB (M : ι → Matrix (Fin D) (Fin D) K) : ℝ :=
  (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
    ∑' w : FinitePlace K, finWeight K * Real.log (qFin w M))

lemma archObj_nonneg (v : InfinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K)
    (H G : Matrix (Fin D) (Fin D) ℂ) : 0 ≤ archObj v M H G :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

lemma finObj_nonneg (w : FinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K)
    (e : NonArchExt K w) (H G : Matrix (Fin D) (Fin D) e.L) : 0 ≤ finObj w M e H G :=
  mul_nonneg (tupleMaxEntry_nonneg _ _) (Real.rpow_nonneg (e.absVal.nonneg _) _)

lemma archObj_set_nonempty (v : InfinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K) :
    { r : ℝ | ∃ H G : Matrix (Fin D) (Fin D) ℂ, IsUnit H.det ∧ IsUnit G.det ∧ r = archObj v M H G }.Nonempty :=
  ⟨archObj v M 1 1, 1, 1, by rw [Matrix.det_one]; exact isUnit_one,
    by rw [Matrix.det_one]; exact isUnit_one, rfl⟩

lemma archObj_set_bddBelow (v : InfinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K) :
    BddBelow { r : ℝ | ∃ H G : Matrix (Fin D) (Fin D) ℂ, IsUnit H.det ∧ IsUnit G.det ∧ r = archObj v M H G } :=
  ⟨0, by rintro r ⟨H, G, _, _, rfl⟩; exact archObj_nonneg v M H G⟩

lemma finObj_set_nonempty (w : FinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K) :
    { r : ℝ | ∃ (e : NonArchExt K w) (H G : Matrix (Fin D) (Fin D) e.L),
      IsUnit H.det ∧ IsUnit G.det ∧ r = finObj w M e H G }.Nonempty :=
  ⟨finObj w M (NonArchExt.trivial K w) 1 1, NonArchExt.trivial K w, 1, 1,
    by rw [Matrix.det_one]; exact isUnit_one, by rw [Matrix.det_one]; exact isUnit_one, rfl⟩

lemma finObj_set_bddBelow (w : FinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K) :
    BddBelow { r : ℝ | ∃ (e : NonArchExt K w) (H G : Matrix (Fin D) (Fin D) e.L),
      IsUnit H.det ∧ IsUnit G.det ∧ r = finObj w M e H G } :=
  ⟨0, by rintro r ⟨e, H, G, _, _, rfl⟩; exact finObj_nonneg w M e H G⟩

lemma qArch_le (v : InfinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K)
    {H G : Matrix (Fin D) (Fin D) ℂ} (hH : IsUnit H.det) (hG : IsUnit G.det) :
    qArch v M ≤ archObj v M H G :=
  csInf_le (archObj_set_bddBelow v M) ⟨H, G, hH, hG, rfl⟩

lemma qFin_le (w : FinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K)
    (e : NonArchExt K w) {H G : Matrix (Fin D) (Fin D) e.L} (hH : IsUnit H.det) (hG : IsUnit G.det) :
    qFin w M ≤ finObj w M e H G :=
  csInf_le (finObj_set_bddBelow w M) ⟨e, H, G, hH, hG, rfl⟩

lemma le_qArch_iff (v : InfinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K) (c : ℝ) :
    c ≤ qArch v M ↔ ∀ H G : Matrix (Fin D) (Fin D) ℂ, IsUnit H.det → IsUnit G.det → c ≤ archObj v M H G := by
  constructor
  · intro hc H G hH hG; exact hc.trans (qArch_le v M hH hG)
  · intro hall
    exact le_csInf (archObj_set_nonempty v M) (by rintro r ⟨H, G, hH, hG, rfl⟩; exact hall H G hH hG)

lemma le_qFin_iff (w : FinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K) (c : ℝ) :
    c ≤ qFin w M ↔ ∀ (e : NonArchExt K w) (H G : Matrix (Fin D) (Fin D) e.L),
      IsUnit H.det → IsUnit G.det → c ≤ finObj w M e H G := by
  constructor
  · intro hc e H G hH hG; exact hc.trans (qFin_le w M e hH hG)
  · intro hall
    exact le_csInf (finObj_set_nonempty w M) (by rintro r ⟨e, H, G, hH, hG, rfl⟩; exact hall e H G hH hG)

end Definitions

section PositivityAndSummability

variable {K : Type} [Field K] [NumberField K] {D : ℕ} {ι : Type*} [Fintype ι]

/-- Any full tuple over `K` has trivial joint kernel after mapping via any field hom `f : K →+* L`. -/
lemma joint_ker_map_eq_zero {L : Type*} [Field L] (f : K →+* L)
    {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M) :
    ∀ x : Fin D → L, (∀ i : ι, (M i).map f *ᵥ x = 0) → x = 0 := by
  classical
  -- Stack `M i` into a linear map `(Fin D → K) →ₗ[K] (ι × Fin D → K)` and take its left inverse!
  let stack : (Fin D → K) →ₗ[K] (ι × Fin D → K) :=
    { toFun := fun v ip => (M ip.1 *ᵥ v) ip.2
      map_add' := fun u v => by ext ⟨i, p⟩; simp [Matrix.mulVec_add]
      map_smul' := fun c v => by ext ⟨i, p⟩; simp [Matrix.mulVec_smul] }
  have hker : LinearMap.ker stack = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hmem : v ∈ ⨅ i : ι, LinearMap.ker (Matrix.toLin' (M i)) := by
      rw [Submodule.mem_iInf]
      intro i
      rw [LinearMap.mem_ker, Matrix.toLin'_apply]
      ext p; exact congrFun hv (i, p)
    rw [iInf_ker_eq_bot_of_isFull hfull, Submodule.mem_bot] at hmem
    exact hmem
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective stack hker
  let P : Matrix (Fin D) (ι × Fin D) K := LinearMap.toMatrix' g
  let PiMat : ι → Matrix (Fin D) (Fin D) K := fun i => Matrix.of fun p q => P p (i, q)
  have hP_id : ∑ i : ι, PiMat i * M i = 1 := by
    ext p q
    have h1 := congrFun (LinearMap.congr_fun hg (Pi.single q (1 : K))) p
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    have hg_mat : g (stack (Pi.single q 1)) = P *ᵥ (stack (Pi.single q 1)) := by
      have := Matrix.toLin'_toMatrix' g
      exact (LinearMap.congr_fun this _).symm
    rw [hg_mat, Pi.single_apply] at h1
    rw [Matrix.sum_apply, Matrix.one_apply]
    rw [← h1]
    simp only [PiMat, Matrix.of_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply, stack]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  -- Map `∑ i, PiMat i * M i = 1` via `f`!
  have hP_map : ∑ i : ι, (PiMat i).map f * (M i).map f = 1 := by
    have h := congrArg (Matrix.map · f) hP_id
    rw [Matrix.map_one f (map_zero f) (map_one f)] at h
    rw [← h]
    ext p q
    simp only [Matrix.sum_apply, Matrix.map_apply, map_sum, Matrix.mul_apply, map_mul]
  intro x hx
  calc x = (1 : Matrix (Fin D) (Fin D) L) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = (∑ i : ι, (PiMat i).map f * (M i).map f) *ᵥ x := by rw [hP_map]
    _ = ∑ i : ι, (PiMat i).map f *ᵥ ((M i).map f *ᵥ x) := by
        rw [Matrix.sum_mulVec]
        exact Finset.sum_congr rfl fun i _ => (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hx i, Matrix.mulVec_zero]

lemma arch_ker_eq_zero_of_isFull (v : InfinitePlace K)
    {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M) :
    ∀ x : Fin D → ℂ, (∀ i : ι, (M i).map v.embedding *ᵥ x = 0) → x = 0 :=
  joint_ker_map_eq_zero v.embedding hfull

lemma arch_kerH_eq_zero_of_isFull (v : InfinitePlace K)
    {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M) :
    ∀ x : Fin D → ℂ, (∀ i : ι, ((M i).map v.embedding)ᴴ *ᵥ x = 0) → x = 0 := by
  intro x hx
  have hfullT : IsFull (fun i => (M i)ᵀ) := isFull_transpose_of_isFull hfull
  have hT : ∀ i : ι, (M i)ᵀ.map v.embedding *ᵥ star x = 0 := by
    intro i
    ext p
    have hp := congrArg (starRingEnd ℂ) (congrFun (hx i) p)
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.zero_apply,
      map_sum, map_mul, map_zero, Complex.star_def, Complex.conj_conj] at hp
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
      Pi.star_apply, Pi.zero_apply, Complex.star_def] using hp
  have hstar0 : star x = 0 := joint_ker_map_eq_zero v.embedding hfullT (star x) hT
  simpa using congrArg star hstar0

lemma exists_nonzero_entry_of_isFull (hD : 1 ≤ D) {M : ι → Matrix (Fin D) (Fin D) K}
    (hfull : IsFull M) : ∃ i p q, M i p q ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : ∀ i, M i = 0 := fun i => by ext p q; exact hall i p q
  have htop := hfull ⊤
  have him : imageSpan M ⊤ = ⊥ := by
    unfold imageSpan
    rw [iSup_eq_bot]
    intro i
    rw [h0 i, Submodule.eq_bot_iff]
    rintro y ⟨x, _, rfl⟩
    simp [Matrix.toLin'_apply]
  rw [him, finrank_bot, finrank_top, Module.finrank_pi, Fintype.card_fin] at htop
  omega

/-- Finite set of finite places where `M` has an entry with absolute value `> 1`. -/
noncomputable def badEntryPlaces (M : ι → Matrix (Fin D) (Fin D) K) : Finset (FinitePlace K) :=
  let S_set : Set (FinitePlace K) := ⋃ (i : ι) (p : Fin D) (q : Fin D), {w : FinitePlace K | 1 < w (M i p q)}
  have hfin : S_set.Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun p => Set.finite_iUnion fun q => by
      by_cases h0 : M i p q = 0
      · have : {w : FinitePlace K | 1 < w (M i p q)} = ∅ := by ext w; simp [h0]
        rw [this]; exact Set.finite_empty
      · exact (FinitePlace.hasFiniteMulSupport h0).subset fun w hw => ne_of_gt hw
  hfin.toFinset

lemma entry_le_one_of_not_mem_badEntryPlaces (M : ι → Matrix (Fin D) (Fin D) K)
    {w : FinitePlace K} (hw : w ∉ badEntryPlaces M) (i : ι) (p q : Fin D) :
    w (M i p q) ≤ 1 := by
  by_contra hgt
  push Not at hgt
  apply hw
  unfold badEntryPlaces
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨q, hgt⟩⟩⟩

lemma qFin_le_one_of_not_mem_badEntryPlaces (M : ι → Matrix (Fin D) (Fin D) K)
    {w : FinitePlace K} (hw : w ∉ badEntryPlaces M) : qFin w M ≤ 1 := by
  have h1 := qFin_le w M (NonArchExt.trivial K w)
    (H := 1) (G := 1) (by rw [Matrix.det_one]; exact isUnit_one) (by rw [Matrix.det_one]; exact isUnit_one)
  have hobj : finObj w M (NonArchExt.trivial K w) 1 1 ≤ 1 := by
    unfold finObj
    rw [Matrix.det_one, mul_one, map_one, Real.one_rpow, mul_one]
    rw [tupleMaxEntry_le_iff _ _ zero_le_one]
    intro i p q
    have hM : ((1 : Matrix (Fin D) (Fin D) K) * (M i).map (RingHom.id K) * (1 : Matrix (Fin D) (Fin D) K)) = M i := by
      ext r c; simp
    change w (((1 : Matrix (Fin D) (Fin D) K) * (M i).map (RingHom.id K) * (1 : Matrix (Fin D) (Fin D) K)) p q) ≤ 1
    rw [hM]
    exact entry_le_one_of_not_mem_badEntryPlaces M hw i p q
  exact h1.trans hobj

/-- **Rescaling Lemma at a Finite Place**:
Given full `M` (`1 ≤ D`), `e : NonArchExt K w`, and `H, G ∈ GL_D(e.L)`, dividing `H` by a
maximal entry `α ∈ e.L^\times` of `H M_i G` yields `H' ∈ GL_D(e.L)` with
`∀ i p q, e.absVal ((H' M_i G) p q) ≤ 1` and `(e.absVal (H'.det * G.det))^(-1/D) = finObj w M e H G`! -/
lemma fin_rescale_contractive (hD : 1 ≤ D) {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M)
    {w : FinitePlace K} (e : NonArchExt K w)
    {H G : Matrix (Fin D) (Fin D) e.L} (hH : IsUnit H.det) (hG : IsUnit G.det) :
    ∃ H' : Matrix (Fin D) (Fin D) e.L, IsUnit H'.det ∧
      (∀ i p q, e.absVal ((H' * (M i).map e.emb * G) p q) ≤ 1) ∧
      (e.absVal (H'.det * G.det)) ^ (-(1 : ℝ) / D) = finObj w M e H G ∧
      0 < finObj w M e H G := by
  -- Show `H * M_i * G` is not identically zero!
  have hne : ∃ i p q, (H * (M i).map e.emb * G) p q ≠ 0 := by
    obtain ⟨i, p, q, hij⟩ := exists_nonzero_entry_of_isFull hD hfull
    by_contra hall; push Not at hall
    have h0 : H * (M i).map e.emb * G = 0 := by ext r c; exact hall i r c
    have h1 : (M i).map e.emb = 0 := by
      calc (M i).map e.emb
          = (H⁻¹ * H) * (M i).map e.emb * (G * G⁻¹) := by
            rw [Matrix.nonsing_inv_mul H hH, Matrix.mul_nonsing_inv G hG, Matrix.one_mul, Matrix.mul_one]
        _ = H⁻¹ * (H * (M i).map e.emb * G) * G⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    have h2 : e.emb (M i p q) = 0 := congrFun (congrFun h1 p) q
    exact hij ((map_eq_zero_iff e.emb e.emb.injective).mp h2)
  obtain ⟨i₀, p₀, q₀, hmax, hα_ne⟩ := exists_entry_eq_tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G) hne
  set α := (H * (M i₀).map e.emb * G) p₀ q₀
  have hα_pos : 0 < e.absVal α := e.absVal.pos hα_ne
  let H' : Matrix (Fin D) (Fin D) e.L := α⁻¹ • H
  have hH'_unit : IsUnit H'.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero D (inv_ne_zero hα_ne))).mul hH
  have hcontr : ∀ i p q, e.absVal ((H' * (M i).map e.emb * G) p q) ≤ 1 := by
    intro i p q
    have hsm : H' * (M i).map e.emb * G = α⁻¹ • (H * (M i).map e.emb * G) := by
      simp only [H', Matrix.smul_mul]
    rw [hsm, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    have hle : e.absVal ((H * (M i).map e.emb * G) p q) ≤ e.absVal α := by
      rw [hmax]; exact entry_le_tupleMaxEntry e.absVal (fun j => H * (M j).map e.emb * G) i p q
    exact (inv_mul_le_one₀ hα_pos).mpr hle
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHG_pos : 0 < e.absVal (H.det * G.det) := e.absVal.pos (mul_ne_zero hH.ne_zero hG.ne_zero)
  have hdet_eq : (e.absVal (H'.det * G.det)) ^ (-(1 : ℝ) / D) = finObj w M e H G := by
    unfold finObj
    rw [← hmax]
    have hdet : e.absVal (H'.det * G.det) = (e.absVal α)⁻¹ ^ D * e.absVal (H.det * G.det) := by
      simp only [H', Matrix.det_smul, Fintype.card_fin, mul_assoc, map_mul, map_pow, map_inv₀]
    rw [hdet, Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hα_pos.le) D) hHG_pos.le]
    have hpow : ((e.absVal α)⁻¹ ^ D) ^ (-(1 : ℝ) / D) = e.absVal α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hα_pos.le), neg_div, mul_neg,
          mul_div_cancel₀ _ hDpos.ne', Real.rpow_neg_one, inv_inv]
    rw [hpow]
  have hobj_pos : 0 < finObj w M e H G := by
    rw [← hdet_eq]; exact Real.rpow_pos_of_pos (e.absVal.pos (mul_ne_zero hH'_unit.ne_zero hG.ne_zero)) _
  exact ⟨H', hH'_unit, hcontr, hdet_eq, hobj_pos⟩

/-- **Global Product Lower Bound for Arbitrary Local Choices** (ZERO free-group lifts!):
For ANY full `M` (`1 ≤ D`), ANY finite set `S : Finset (FinitePlace K)`, ANY `(H_v, G_v)` at all
`v : InfinitePlace K`, and ANY `(e_w, H_w, G_w)` at all `w ∈ S ∪ badEntryPlaces M`:
`0 ≤ (∑ v, infWeight v * log (archObj v M (H_v) (G_v))) + ∑ w ∈ S ∪ badEntryPlaces M, finWeight K * log (finObj w M (e_w) (H_w) (G_w))`! -/
theorem local_obj_log_sum_nonneg (hD : 1 ≤ D) {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M)
    (H_inf G_inf : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ)
    (hH_inf : ∀ v, IsUnit (H_inf v).det) (hG_inf : ∀ v, IsUnit (G_inf v).det)
    (S : Finset (FinitePlace K)) (hS_bad : badEntryPlaces M ⊆ S)
    (e_fin : ∀ w : FinitePlace K, NonArchExt K w)
    (H_fin G_fin : ∀ w : FinitePlace K, Matrix (Fin D) (Fin D) (e_fin w).L)
    (hH_fin : ∀ w, IsUnit (H_fin w).det) (hG_fin : ∀ w, IsUnit (G_fin w).det) :
    0 ≤ (∑ v : InfinitePlace K, infWeight v * Real.log (archObj v M (H_inf v) (G_inf v))) +
        ∑ w ∈ S, finWeight K * Real.log (finObj w M (e_fin w) (H_fin w) (G_fin w)) := by
  classical
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Equalize vertical stacks at every infinite place via `arch_equalize_stack`!
  have harch_ex : ∀ v : InfinitePlace K,
      ∃ G₁ : Matrix (Fin D) (Fin D) ℂ, IsUnit G₁.det ∧
        (∑ i : ι, (H_inf v * (M i).map v.embedding * G₁)ᴴ * (H_inf v * (M i).map v.embedding * G₁) = 1) ∧
        ‖(H_inf v).det * G₁.det‖ ^ (-(1 : ℝ) / D) ≤ archObj v M (H_inf v) (G_inf v) ∧
        0 < archObj v M (H_inf v) (G_inf v) := by
    intro v
    obtain ⟨G₁, hG₁, hVstack, hmin⟩ := arch_equalize_stack hD (fun i => (M i).map v.embedding)
      (arch_ker_eq_zero_of_isFull v hfull) (hH_inf v)
    have hstep := hmin (G_inf v) (hG_inf v)
    have hH_pos : 0 < ‖(H_inf v).det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hH_inf v).ne_zero)
    have hG₁_pos : 0 < ‖G₁.det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hG₁.ne_zero)
    have hG₀_pos : 0 < ‖(G_inf v).det‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hG_inf v).ne_zero)
    have hmul := mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hH_pos.le (-(1 : ℝ) / D))
    have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hDpos.le)
    have hL : (D : ℝ)⁻¹ * ((D : ℝ) * (‖G₁.det‖ ^ 2) ^ (-(1 : ℝ) / D) * (‖(H_inf v).det‖ ^ 2) ^ (-(1 : ℝ) / D)) =
        (‖(H_inf v).det * G₁.det‖ ^ (-(1 : ℝ) / D)) ^ 2 := by
      have h1 : 0 < ‖(H_inf v).det * G₁.det‖ := norm_pos_iff.mpr (mul_ne_zero (hH_inf v).ne_zero hG₁.ne_zero)
      have hsq : (‖(H_inf v).det * G₁.det‖ ^ (-(1 : ℝ) / D)) ^ 2 = (‖(H_inf v).det * G₁.det‖ ^ 2) ^ (-(1 : ℝ) / D) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul h1.le, ← Real.rpow_mul h1.le]
        congr 1; ring
      rw [hsq, norm_mul, mul_pow, Real.mul_rpow hH_pos.le hG₁_pos.le]
      field_simp [hDpos.ne']
    have hR : (D : ℝ)⁻¹ * ((∑ i : ι, frobNormSq (H_inf v * (M i).map v.embedding * G_inf v)) *
        (‖(G_inf v).det‖ ^ 2) ^ (-(1 : ℝ) / D) * (‖(H_inf v).det‖ ^ 2) ^ (-(1 : ℝ) / D)) =
        (archObj v M (H_inf v) (G_inf v)) ^ 2 := by
      unfold archObj
      have hnn_sum : 0 ≤ (∑ i : ι, frobNormSq (H_inf v * (M i).map v.embedding * G_inf v)) / (D : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _) hDpos.le
      have h1 : 0 < ‖(H_inf v).det * (G_inf v).det‖ :=
        norm_pos_iff.mpr (mul_ne_zero (hH_inf v).ne_zero (hG_inf v).ne_zero)
      rw [mul_pow, Real.sq_sqrt hnn_sum]
      have hsq : (‖(H_inf v).det * (G_inf v).det‖ ^ (-(1 : ℝ) / D)) ^ 2 =
          (‖(H_inf v).det * (G_inf v).det‖ ^ 2) ^ (-(1 : ℝ) / D) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul h1.le, ← Real.rpow_mul h1.le]
        congr 1; ring
      rw [hsq, norm_mul, mul_pow, Real.mul_rpow hH_pos.le hG₀_pos.le]
      field_simp [hDpos.ne']
    rw [hL, hR] at hdiv
    have h1_pos : 0 < ‖(H_inf v).det * G₁.det‖ ^ (-(1 : ℝ) / D) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (hH_inf v).ne_zero hG₁.ne_zero)) _
    have hle : ‖(H_inf v).det * G₁.det‖ ^ (-(1 : ℝ) / D) ≤ archObj v M (H_inf v) (G_inf v) := by
      have hrt := Real.sqrt_le_sqrt hdiv
      rwa [Real.sqrt_sq h1_pos.le, Real.sqrt_sq (archObj_nonneg _ _ _ _)] at hrt
    exact ⟨G₁, hG₁, hVstack, hle, lt_of_lt_of_le h1_pos hle⟩
  choose G₁_inf hG₁_inf hVstack_inf harch_le harch_pos using harch_ex
  -- Rescale `H_fin w` at every finite place `w ∈ S` via `fin_rescale_contractive`!
  have hfin_ex : ∀ w : FinitePlace K,
      ∃ H' : Matrix (Fin D) (Fin D) (e_fin w).L, IsUnit H'.det ∧
        (∀ i p q, (e_fin w).absVal ((H' * (M i).map (e_fin w).emb * G_fin w) p q) ≤ 1) ∧
        ((e_fin w).absVal (H'.det * (G_fin w).det)) ^ (-(1 : ℝ) / D) = finObj w M (e_fin w) (H_fin w) (G_fin w) ∧
        0 < finObj w M (e_fin w) (H_fin w) (G_fin w) :=
    fun w => fin_rescale_contractive hD hfull (e_fin w) (hH_fin w) (hG_fin w)
  choose H'_fin hH'_fin hcontr_fin hfin_eq hfin_pos using hfin_ex
  -- Build `P : AdelicPair K D`!
  let P : AdelicPair K D :=
    { archG := G₁_inf
      archH := H_inf
      archG_unit := hG₁_inf
      archH_unit := hH_inf
      finSupp := S
      finData := fun w =>
        if w ∈ S then some ⟨e_fin w, ⟨G_fin w, hG_fin w⟩, ⟨H'_fin w, hH'_fin w⟩⟩ else none
      finData_none := fun w hw => by simp [hw] }
  have hP_fin : P.IsFinContractive M := by
    intro i w
    dsimp only [P]
    split_ifs with hw
    · exact fun p q => hcontr_fin w i p q
    · exact fun p q => entry_le_one_of_not_mem_badEntryPlaces M (fun hbad => hw (hS_bad hbad)) i p q
  have hP_vert : P.IsVertContractive M := by
    intro v x
    have h1 : ∑ i : ι, (P.archOp v (M i))ᴴ * P.archOp v (M i) = 1 := hVstack_inf v
    rw [h1, Matrix.one_mulVec]
  -- Apply `deg_diff_nonneg_of_isFull`!
  have hnn := deg_diff_nonneg_of_isFull hD hfull P hP_fin hP_vert
  rw [P.deg_diff_eq] at hnn
  have harch_log : ∀ v : InfinitePlace K,
      -infWeight v * Real.log ‖(H_inf v).det * (G₁_inf v).det‖ ≤
        (D : ℝ) * (infWeight v * Real.log (archObj v M (H_inf v) (G_inf v))) := by
    intro v
    have h1_pos : 0 < ‖(H_inf v).det * (G₁_inf v).det‖ :=
      norm_pos_iff.mpr (mul_ne_zero (hH_inf v).ne_zero (hG₁_inf v).ne_zero)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos h1_pos _) (harch_le v)
    rw [Real.log_rpow h1_pos] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg hDpos.le (infWeight_nonneg v))
    have hL : (D : ℝ) * infWeight v * (-(1 : ℝ) / D * Real.log ‖(H_inf v).det * (G₁_inf v).det‖) =
        -infWeight v * Real.log ‖(H_inf v).det * (G₁_inf v).det‖ := by field_simp [hDpos.ne']
    rw [hL] at hmul
    linarith
  have hfin_log : ∀ w ∈ S,
      -finWeight K * Real.log (match P.finData w with
        | none => 1
        | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det)) =
        (D : ℝ) * (finWeight K * Real.log (finObj w M (e_fin w) (H_fin w) (G_fin w))) := by
    intro w hw
    dsimp only [P]
    rw [if_pos hw]
    have h1_pos : 0 < (e_fin w).absVal ((H'_fin w).det * (G_fin w).det) :=
      (e_fin w).absVal.pos (mul_ne_zero (hH'_fin w).ne_zero (hG_fin w).ne_zero)
    rw [← hfin_eq w, Real.log_rpow h1_pos]
    field_simp [hDpos.ne']
  have htot : 0 ≤ (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (archObj v M (H_inf v) (G_inf v))) +
      ∑ w ∈ S, finWeight K * Real.log (finObj w M (e_fin w) (H_fin w) (G_fin w))) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∑ v : InfinitePlace K, -infWeight v * Real.log ‖(H_inf v).det * (G₁_inf v).det‖ ≤
        ∑ v : InfinitePlace K, (D : ℝ) * (infWeight v * Real.log (archObj v M (H_inf v) (G_inf v))) :=
      Finset.sum_le_sum fun v _ => harch_log v
    have h2 : ∑ w ∈ S, -finWeight K * Real.log (match P.finData w with
        | none => 1
        | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det)) =
        ∑ w ∈ S, (D : ℝ) * (finWeight K * Real.log (finObj w M (e_fin w) (H_fin w) (G_fin w))) :=
      Finset.sum_congr rfl hfin_log
    have hsum_le :
        (∑ v : InfinitePlace K, -infWeight v * Real.log ‖(H_inf v).det * (G₁_inf v).det‖) +
        ∑ w ∈ S, -finWeight K * Real.log (match P.finData w with
          | none => 1
          | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det)) ≤
        (∑ v : InfinitePlace K, (D : ℝ) * (infWeight v * Real.log (archObj v M (H_inf v) (G_inf v)))) +
        ∑ w ∈ S, (D : ℝ) * (finWeight K * Real.log (finObj w M (e_fin w) (H_fin w) (G_fin w))) :=
      add_le_add h1 h2.le
    exact hnn.trans hsum_le
  exact nonneg_of_mul_nonneg_right htot hDpos

/-- Every archimedean local capacity `qArch v M` is strictly positive for full `M`. -/
theorem qArch_pos (hD : 1 ≤ D) {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M)
    (v₀ : InfinitePlace K) : 0 < qArch v₀ M := by
  classical
  let C_rest : ℝ :=
    (∑ v ∈ Finset.univ.erase v₀, infWeight v * Real.log (archObj v M 1 1)) +
    ∑ w ∈ badEntryPlaces M, finWeight K * Real.log (finObj w M (NonArchExt.trivial K w) 1 1)
  let c : ℝ := Real.exp (-C_rest / infWeight v₀)
  have hc_pos : 0 < c := Real.exp_pos _
  refine lt_of_lt_of_le hc_pos ((le_qArch_iff v₀ M c).mpr fun H G hH hG => ?_)
  let H_inf : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ := fun v => if v = v₀ then H else 1
  let G_inf : InfinitePlace K → Matrix (Fin D) (Fin D) ℂ := fun v => if v = v₀ then G else 1
  have h1 := local_obj_log_sum_nonneg hD hfull H_inf G_inf
    (fun v => by dsimp only [H_inf]; split_ifs; exact hH; rw [Matrix.det_one]; exact isUnit_one)
    (fun v => by dsimp only [G_inf]; split_ifs; exact hG; rw [Matrix.det_one]; exact isUnit_one)
    (badEntryPlaces M) Subset.rfl (fun w => NonArchExt.trivial K w)
    (fun _ => 1) (fun _ => 1)
    (fun _ => by rw [Matrix.det_one]; exact isUnit_one)
    (fun _ => by rw [Matrix.det_one]; exact isUnit_one)
  have hsplit : ∑ v : InfinitePlace K, infWeight v * Real.log (archObj v M (H_inf v) (G_inf v)) =
      infWeight v₀ * Real.log (archObj v₀ M H G) +
      ∑ v ∈ Finset.univ.erase v₀, infWeight v * Real.log (archObj v M 1 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [H_inf, G_inf, ↓reduceIte]
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
      simp only [H_inf, G_inf, if_neg hne]
  rw [hsplit] at h1
  have hlog_ge : -C_rest / infWeight v₀ ≤ Real.log (archObj v₀ M H G) := by
    rw [div_le_iff₀ (infWeight_pos v₀)]
    dsimp only [C_rest]; linarith
  have hobj_pos : 0 < archObj v₀ M H G := by
    unfold archObj
    have hsum_pos : 0 < ∑ i : ι, frobNormSq (H * (M i).map v₀.embedding * G) := by
      obtain ⟨i, p, q, hij⟩ := exists_nonzero_entry_of_isFull hD hfull
      have hne0 : H * (M i).map v₀.embedding * G ≠ 0 := by
        intro h0
        have hm : (M i).map v₀.embedding = 0 := by
          calc (M i).map v₀.embedding
              = (H⁻¹ * H) * (M i).map v₀.embedding * (G * G⁻¹) := by
                rw [Matrix.nonsing_inv_mul H hH, Matrix.mul_nonsing_inv G hG, Matrix.one_mul, Matrix.mul_one]
            _ = H⁻¹ * (H * (M i).map v₀.embedding * G) * G⁻¹ := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
        exact hij ((map_eq_zero_iff v₀.embedding v₀.embedding.injective).mp (congrFun (congrFun hm p) q))
      obtain ⟨r, c, hrc⟩ : ∃ r c, (H * (M i).map v₀.embedding * G) r c ≠ 0 := by
        by_contra hall; push Not at hall; exact hne0 (by ext r c; exact hall r c)
      refine Finset.sum_pos' (fun _ _ => frobNormSq_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
      unfold frobNormSq
      exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        ⟨r, Finset.mem_univ r, Finset.sum_pos' (fun _ _ => sq_nonneg _)
          ⟨c, Finset.mem_univ c, sq_pos_of_pos (norm_pos_iff.mpr hrc)⟩⟩
    exact mul_pos (Real.sqrt_pos.mpr (div_pos hsum_pos (Nat.cast_pos.mpr (by omega))))
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)) _)
  calc c = Real.exp (-C_rest / infWeight v₀) := rfl
    _ ≤ Real.exp (Real.log (archObj v₀ M H G)) := Real.exp_le_exp.mpr hlog_ge
    _ = archObj v₀ M H G := Real.exp_log hobj_pos

/-- Every non-archimedean local capacity `qFin w M` is strictly positive for full `M`. -/
theorem qFin_pos (hD : 1 ≤ D) {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M)
    (w₀ : FinitePlace K) : 0 < qFin w₀ M := by
  classical
  let S := insert w₀ (badEntryPlaces M)
  let C_rest : ℝ :=
    (∑ v : InfinitePlace K, infWeight v * Real.log (archObj v M 1 1)) +
    ∑ w ∈ S.erase w₀, finWeight K * Real.log (finObj w M (NonArchExt.trivial K w) 1 1)
  let c : ℝ := Real.exp (-C_rest / finWeight K)
  have hc_pos : 0 < c := Real.exp_pos _
  refine lt_of_lt_of_le hc_pos ((le_qFin_iff w₀ M c).mpr fun e H G hH hG => ?_)
  let data : (w : FinitePlace K) → Σ e' : NonArchExt K w,
      {H' : Matrix (Fin D) (Fin D) e'.L // IsUnit H'.det} ×
      {G' : Matrix (Fin D) (Fin D) e'.L // IsUnit G'.det} :=
    fun w => if h : w = w₀ then h ▸ ⟨e, ⟨H, hH⟩, ⟨G, hG⟩⟩
      else ⟨NonArchExt.trivial K w,
        ⟨1, by rw [Matrix.det_one]; exact isUnit_one⟩,
        ⟨1, by rw [Matrix.det_one]; exact isUnit_one⟩⟩
  let e_fin : ∀ w : FinitePlace K, NonArchExt K w := fun w => (data w).1
  let H_fin : ∀ w : FinitePlace K, Matrix (Fin D) (Fin D) (e_fin w).L := fun w => (data w).2.1.1
  let G_fin : ∀ w : FinitePlace K, Matrix (Fin D) (Fin D) (e_fin w).L := fun w => (data w).2.2.1
  have hH_fin : ∀ w, IsUnit (H_fin w).det := fun w => (data w).2.1.2
  have hG_fin : ∀ w, IsUnit (G_fin w).det := fun w => (data w).2.2.2
  have h1 := local_obj_log_sum_nonneg hD hfull (fun _ => 1) (fun _ => 1)
    (fun _ => by rw [Matrix.det_one]; exact isUnit_one)
    (fun _ => by rw [Matrix.det_one]; exact isUnit_one)
    S (Finset.subset_insert _ _) e_fin H_fin G_fin hH_fin hG_fin
  have hsplit : ∑ w ∈ S, finWeight K * Real.log (finObj w M (e_fin w) (H_fin w) (G_fin w)) =
      finWeight K * Real.log (finObj w₀ M e H G) +
      ∑ w ∈ S.erase w₀, finWeight K * Real.log (finObj w M (NonArchExt.trivial K w) 1 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self w₀ _)]
    refine congrArg₂ (· + ·) ?_ ?_
    · have hdw : data w₀ = ⟨e, ⟨H, hH⟩, ⟨G, hG⟩⟩ := dif_pos rfl
      dsimp only [e_fin, H_fin, G_fin]; rw [hdw]
    · refine Finset.sum_congr rfl fun w hw => ?_
      have hne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
      have hdw : data w = ⟨NonArchExt.trivial K w,
          ⟨1, by rw [Matrix.det_one]; exact isUnit_one⟩,
          ⟨1, by rw [Matrix.det_one]; exact isUnit_one⟩⟩ := dif_neg hne
      dsimp only [e_fin, H_fin, G_fin]; rw [hdw]
  rw [hsplit] at h1
  have hlog_ge : -C_rest / finWeight K ≤ Real.log (finObj w₀ M e H G) := by
    rw [div_le_iff₀ (finWeight_pos K)]
    dsimp only [C_rest]; linarith
  obtain ⟨_, _, _, _, hobj_pos⟩ := fin_rescale_contractive hD hfull e hH hG
  calc c = Real.exp (-C_rest / finWeight K) := rfl
    _ ≤ Real.exp (Real.log (finObj w₀ M e H G)) := Real.exp_le_exp.mpr hlog_ge
    _ = finObj w₀ M e H G := Real.exp_log hobj_pos

/-- For any finite set `S ⊇ badEntryPlaces M`,
`0 ≤ (∑ v, infWeight v * log (qArch v M)) + ∑ w ∈ S, finWeight K * log (qFin w M)`. -/
lemma partial_log_q_sum_nonneg (hD : 1 ≤ D) {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M)
    (S : Finset (FinitePlace K)) (hS_bad : badEntryPlaces M ⊆ S) :
    0 ≤ (∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
        ∑ w ∈ S, finWeight K * Real.log (qFin w M) := by
  -- For any `ε > 0`, pick `(1 + ε)`-near-minimizers at every `v | ∞` and every `w ∈ S`!
  have hle_eps : ∀ ε : ℝ, 0 < ε →
      -(1 + (S.card : ℝ) * finWeight K) * Real.log (1 + ε) ≤
        (∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
        ∑ w ∈ S, finWeight K * Real.log (qFin w M) := by
    intro ε hε
    have harch_near : ∀ v : InfinitePlace K,
        ∃ H G : Matrix (Fin D) (Fin D) ℂ, IsUnit H.det ∧ IsUnit G.det ∧
          archObj v M H G < (1 + ε) * qArch v M := fun v => by
      have hlt : qArch v M < (1 + ε) * qArch v M := by nlinarith [qArch_pos hD hfull v]
      obtain ⟨r, ⟨H, G, hH, hG, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (archObj_set_nonempty v M) hlt
      exact ⟨H, G, hH, hG, hr⟩
    choose H_inf G_inf hH_inf hG_inf harch_lt using harch_near
    have hfin_near : ∀ w : FinitePlace K,
        ∃ (e : NonArchExt K w) (H G : Matrix (Fin D) (Fin D) e.L),
          IsUnit H.det ∧ IsUnit G.det ∧ finObj w M e H G < (1 + ε) * qFin w M := fun w => by
      have hlt : qFin w M < (1 + ε) * qFin w M := by nlinarith [qFin_pos hD hfull w]
      obtain ⟨r, ⟨e, H, G, hH, hG, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (finObj_set_nonempty w M) hlt
      exact ⟨e, H, G, hH, hG, hr⟩
    choose e_fin H_fin G_fin hH_fin hG_fin hfin_lt using hfin_near
    have hnn := local_obj_log_sum_nonneg hD hfull H_inf G_inf hH_inf hG_inf S hS_bad
      e_fin H_fin G_fin hH_fin hG_fin
    have h1 : ∑ v : InfinitePlace K, infWeight v * Real.log (archObj v M (H_inf v) (G_inf v)) ≤
        (∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) + Real.log (1 + ε) := by
      have hsum_le : ∑ v : InfinitePlace K, infWeight v * Real.log (archObj v M (H_inf v) (G_inf v)) ≤
          ∑ v : InfinitePlace K, (infWeight v * Real.log (qArch v M) + infWeight v * Real.log (1 + ε)) := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hpos : 0 < archObj v M (H_inf v) (G_inf v) :=
          lt_of_lt_of_le (qArch_pos hD hfull v) (qArch_le v M (hH_inf v) (hG_inf v))
        have hlog := Real.log_le_log hpos (harch_lt v).le
        rw [Real.log_mul (by linarith) (qArch_pos hD hfull v).ne'] at hlog
        have := mul_le_mul_of_nonneg_left hlog (infWeight_nonneg v)
        linarith
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_infWeight_eq_one, one_mul] at hsum_le
      exact hsum_le
    have h2 : ∑ w ∈ S, finWeight K * Real.log (finObj w M (e_fin w) (H_fin w) (G_fin w)) ≤
        (∑ w ∈ S, finWeight K * Real.log (qFin w M)) + (S.card : ℝ) * finWeight K * Real.log (1 + ε) := by
      have hsum_le : ∑ w ∈ S, finWeight K * Real.log (finObj w M (e_fin w) (H_fin w) (G_fin w)) ≤
          ∑ w ∈ S, (finWeight K * Real.log (qFin w M) + finWeight K * Real.log (1 + ε)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hpos : 0 < finObj w M (e_fin w) (H_fin w) (G_fin w) :=
          lt_of_lt_of_le (qFin_pos hD hfull w) (qFin_le w M (e_fin w) (hH_fin w) (hG_fin w))
        have hlog := Real.log_le_log hpos (hfin_lt w).le
        rw [Real.log_mul (by linarith) (qFin_pos hD hfull w).ne'] at hlog
        have := mul_le_mul_of_nonneg_left hlog (finWeight_nonneg K)
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_le
      linarith
    linarith
  by_contra hlt
  push Not at hlt
  set L := (∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
    ∑ w ∈ S, finWeight K * Real.log (qFin w M)
  have hM_pos : 0 < 1 + (S.card : ℝ) * finWeight K :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) (finWeight_nonneg K))
  let ε := Real.exp (-L / (2 * (1 + (S.card : ℝ) * finWeight K))) - 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    have hpos : 0 < -L / (2 * (1 + (S.card : ℝ) * finWeight K)) := div_pos (by linarith) (by linarith)
    linarith [Real.one_lt_exp_iff.mpr hpos]
  have h1 := hle_eps ε hε_pos
  have h1ε : 1 + ε = Real.exp (-L / (2 * (1 + (S.card : ℝ) * finWeight K))) := by dsimp only [ε]; ring
  rw [h1ε, Real.log_exp] at h1
  have hsimp : -(1 + (S.card : ℝ) * finWeight K) * (-L / (2 * (1 + (S.card : ℝ) * finWeight K))) = L / 2 := by
    field_simp [hM_pos.ne']
  rw [hsimp] at h1
  linarith

/-- **Absolute Convergence / Summability** of `w ↦ finWeight K * log (qFin w M)` for every full `M`! -/
theorem summable_finWeight_log_qFin (hD : 1 ≤ D) {M : ι → Matrix (Fin D) (Fin D) K}
    (hfull : IsFull M) :
    Summable (fun w : FinitePlace K => finWeight K * Real.log (qFin w M)) := by
  classical
  -- Split into `badEntryPlaces M` (finite!) and its complement (where every term is `≤ 0`!).
  let g : FinitePlace K → ℝ := fun w =>
    if w ∈ badEntryPlaces M then 0 else -(finWeight K * Real.log (qFin w M))
  have hg_nn : ∀ w, 0 ≤ g w := by
    intro w; dsimp only [g]
    split_ifs with hw
    · exact le_rfl
    · have hle1 := qFin_le_one_of_not_mem_badEntryPlaces M hw
      have hlog : Real.log (qFin w M) ≤ 0 := Real.log_nonpos (qFin_pos hD hfull w).le hle1
      have := mul_nonpos_of_nonneg_of_nonpos (finWeight_nonneg K) hlog
      linarith
  let C_bound : ℝ :=
    (∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
    ∑ w ∈ badEntryPlaces M, finWeight K * Real.log (qFin w M)
  have hg_sum : Summable g := by
    refine summable_of_sum_le (c := C_bound) hg_nn fun u => ?_
    let S := u ∪ badEntryPlaces M
    have hnn := partial_log_q_sum_nonneg hD hfull S Finset.subset_union_right
    have hdisj : Disjoint (u \ badEntryPlaces M) (badEntryPlaces M) := Finset.sdiff_disjoint
    have hS_eq : S = (u \ badEntryPlaces M) ∪ badEntryPlaces M := by
      ext w; simp [S]
    have hsplit : ∑ w ∈ S, finWeight K * Real.log (qFin w M) =
        (∑ w ∈ u \ badEntryPlaces M, finWeight K * Real.log (qFin w M)) +
        ∑ w ∈ badEntryPlaces M, finWeight K * Real.log (qFin w M) := by
      rw [hS_eq, Finset.sum_union hdisj]
    have hu_eq : ∑ w ∈ u, g w = -(∑ w ∈ u \ badEntryPlaces M, finWeight K * Real.log (qFin w M)) := by
      rw [← Finset.sum_neg_distrib]
      have hsplit_u : u = (u \ badEntryPlaces M) ∪ (u ∩ badEntryPlaces M) := by
        ext w; simp
      have hsum_u : ∑ w ∈ u, g w = (∑ w ∈ u \ badEntryPlaces M, g w) + ∑ w ∈ u ∩ badEntryPlaces M, g w := by
        conv_lhs => rw [hsplit_u]
        exact Finset.sum_union (Finset.disjoint_sdiff_inter u (badEntryPlaces M))
      rw [hsum_u]
      have hz : ∑ w ∈ u ∩ badEntryPlaces M, g w = 0 :=
        Finset.sum_eq_zero fun w hw => by dsimp only [g]; rw [if_pos (Finset.mem_inter.mp hw).2]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun w hw => ?_
      dsimp only [g]; rw [if_neg (Finset.mem_sdiff.mp hw).2]
    rw [hsplit] at hnn
    dsimp only [C_bound]; linarith
  -- Now `finWeight K * log (qFin w M) = -g w + h_bad w` where `h_bad` has finite support!
  let h_bad : FinitePlace K → ℝ := fun w =>
    if w ∈ badEntryPlaces M then finWeight K * Real.log (qFin w M) else 0
  have hh_sum : Summable h_bad := by
    refine summable_of_ne_finset_zero (s := badEntryPlaces M) fun w hw => ?_
    dsimp only [h_bad]; rw [if_neg hw]
  have heq : (fun w : FinitePlace K => finWeight K * Real.log (qFin w M)) = fun w => -g w + h_bad w := by
    funext w; dsimp only [g, h_bad]; split_ifs <;> ring
  rw [heq]
  exact hg_sum.neg.add hh_sum

/-- **Global Nonnegativity (`DB M ≥ 0`)** for every full tuple `M` (`D ≥ 1`)! -/
theorem DB_nonneg (hD : 1 ≤ D) {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M) :
    0 ≤ DB M := by
  unfold DB
  refine mul_nonneg (Nat.cast_nonneg D) ?_
  have hsum := summable_finWeight_log_qFin hD hfull
  have htend : Filter.Tendsto
      (fun S : Finset (FinitePlace K) =>
        (∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
        ∑ w ∈ S, finWeight K * Real.log (qFin w M))
      Filter.atTop
      (nhds ((∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
        ∑' w : FinitePlace K, finWeight K * Real.log (qFin w M))) :=
    tendsto_const_nhds.add hsum.hasSum
  refine ge_of_tendsto htend ?_
  rw [Filter.eventually_atTop]
  exact ⟨badEntryPlaces M, fun S hS => partial_log_q_sum_nonneg hD hfull S hS⟩

end PositivityAndSummability

section InvarianceAndBlocks

variable {K : Type} [Field K] [NumberField K] {D : ℕ} {ι : Type*} [Fintype ι]

/-- `GL_D(K) × GL_D(K)` invariance of `qArch`, `qFin`, and `DB`! -/
lemma qArch_mul_mul (v : InfinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K)
    {P Q : Matrix (Fin D) (Fin D) K} (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    qArch v (fun i => P * M i * Q) = qArch v M * (v (P.det * Q.det)) ^ ((1 : ℝ) / D) := by
  -- Biject `(H, G) ↔ (H * P_v, Q_v * G)`!
  have hPv : IsUnit (P.map v.embedding).det := by
    rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hP.ne_zero)
  have hQv : IsUnit (Q.map v.embedding).det := by
    rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff v.embedding v.embedding.injective).mpr hQ.ne_zero)
  have hPQ_pos : 0 < v (P.det * Q.det) := infPlace_pos_of_ne_zero v (mul_ne_zero hP.ne_zero hQ.ne_zero)
  have hscale : ∀ (H G : Matrix (Fin D) (Fin D) ℂ), IsUnit H.det → IsUnit G.det →
      archObj v (fun i => P * M i * Q) H G =
        archObj v M (H * P.map v.embedding) (Q.map v.embedding * G) * (v (P.det * Q.det)) ^ ((1 : ℝ) / D) := by
    intro H G hH hG
    unfold archObj
    have hM : ∀ i, H * (P * M i * Q).map v.embedding * G =
        (H * P.map v.embedding) * (M i).map v.embedding * (Q.map v.embedding * G) := fun i => by
      simp only [Matrix.map_mul, Matrix.mul_assoc]
    simp_rw [hM]
    have hdet : ‖(H * P.map v.embedding).det * (Q.map v.embedding * G).det‖ =
        ‖H.det * G.det‖ * v (P.det * Q.det) := by
      rw [Matrix.det_mul, Matrix.det_mul, det_map_eq, det_map_eq]
      have : H.det * v.embedding P.det * (v.embedding Q.det * G.det) =
          (H.det * G.det) * v.embedding (P.det * Q.det) := by rw [map_mul]; ring
      rw [this, norm_mul, InfinitePlace.norm_embedding_eq]
    have hHG_pos : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
    rw [hdet, Real.mul_rpow hHG_pos.le hPQ_pos.le, mul_assoc, mul_assoc]
    congr 2
    have hcancel : v (P.det * Q.det) ^ (-(1 : ℝ) / D) * v (P.det * Q.det) ^ ((1 : ℝ) / D) = 1 := by
      rw [← Real.rpow_add hPQ_pos, neg_div, neg_add_cancel, Real.rpow_zero]
    rw [hcancel, mul_one]
  apply le_antisymm
  · -- `qArch (P M Q) ≤ qArch M * v(PQ)^{1/D}`
    have h1 : ∀ H' G' : Matrix (Fin D) (Fin D) ℂ, IsUnit H'.det → IsUnit G'.det →
        qArch v (fun i => P * M i * Q) * (v (P.det * Q.det)) ^ (-(1 : ℝ) / D) ≤ archObj v M H' G' := by
      intro H' G' hH' hG'
      let H := H' * (P.map v.embedding)⁻¹
      let G := (Q.map v.embedding)⁻¹ * G'
      have hPinv : IsUnit (P.map v.embedding)⁻¹.det := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hPv.ne_zero)
      have hQinv : IsUnit (Q.map v.embedding)⁻¹.det := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hQv.ne_zero)
      have hH : IsUnit H.det := by rw [Matrix.det_mul]; exact hH'.mul hPinv
      have hG : IsUnit G.det := by rw [Matrix.det_mul]; exact hQinv.mul hG'
      have hle := qArch_le v (fun i => P * M i * Q) hH hG
      rw [hscale H G hH hG] at hle
      have hHP : H * P.map v.embedding = H' := by
        dsimp only [H]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPv, Matrix.mul_one]
      have hQG : Q.map v.embedding * G = G' := by
        dsimp only [G]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQv, Matrix.one_mul]
      rw [hHP, hQG] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hPQ_pos.le (-(1 : ℝ) / D))
      have hcancel : v (P.det * Q.det) ^ ((1 : ℝ) / D) * v (P.det * Q.det) ^ (-(1 : ℝ) / D) = 1 := by
        rw [← Real.rpow_add hPQ_pos, neg_div, add_neg_cancel, Real.rpow_zero]
      rwa [mul_assoc, hcancel, mul_one] at hmul
    have hinf := (le_qArch_iff v M _).mpr h1
    have hmul := mul_le_mul_of_nonneg_right hinf (Real.rpow_nonneg hPQ_pos.le ((1 : ℝ) / D))
    have hcancel : v (P.det * Q.det) ^ (-(1 : ℝ) / D) * v (P.det * Q.det) ^ ((1 : ℝ) / D) = 1 := by
      rw [← Real.rpow_add hPQ_pos, neg_div, neg_add_cancel, Real.rpow_zero]
    rwa [mul_assoc, hcancel, mul_one] at hmul
  · -- `qArch M * v(PQ)^{1/D} ≤ qArch (P M Q)`
    refine (le_qArch_iff v (fun i => P * M i * Q) _).mpr fun H G hH hG => ?_
    rw [hscale H G hH hG]
    refine mul_le_mul_of_nonneg_right (qArch_le v M ?_ ?_) (Real.rpow_nonneg hPQ_pos.le _)
    · rw [Matrix.det_mul]; exact hH.mul hPv
    · rw [Matrix.det_mul]; exact hQv.mul hG

lemma qFin_mul_mul (w : FinitePlace K) (M : ι → Matrix (Fin D) (Fin D) K)
    {P Q : Matrix (Fin D) (Fin D) K} (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    qFin w (fun i => P * M i * Q) = qFin w M * (w (P.det * Q.det)) ^ ((1 : ℝ) / D) := by
  have hPQ_pos : 0 < w (P.det * Q.det) := FinitePlace.pos_iff.mpr (mul_ne_zero hP.ne_zero hQ.ne_zero)
  have hscale : ∀ (e : NonArchExt K w) (H G : Matrix (Fin D) (Fin D) e.L), IsUnit H.det → IsUnit G.det →
      finObj w (fun i => P * M i * Q) e H G =
        finObj w M e (H * P.map e.emb) (Q.map e.emb * G) * (w (P.det * Q.det)) ^ ((1 : ℝ) / D) := by
    intro e H G hH hG
    unfold finObj
    have hM : ∀ i, H * (P * M i * Q).map e.emb * G =
        (H * P.map e.emb) * (M i).map e.emb * (Q.map e.emb * G) := fun i => by
      simp only [Matrix.map_mul, Matrix.mul_assoc]
    simp_rw [hM]
    have hdet : e.absVal ((H * P.map e.emb).det * (Q.map e.emb * G).det) =
        e.absVal (H.det * G.det) * w (P.det * Q.det) := by
      rw [Matrix.det_mul, Matrix.det_mul, det_map_eq, det_map_eq]
      have : H.det * e.emb P.det * (e.emb Q.det * G.det) =
          (H.det * G.det) * e.emb (P.det * Q.det) := by rw [map_mul]; ring
      rw [this, map_mul, e.extends_v]
    have hHG_pos : 0 < e.absVal (H.det * G.det) := e.absVal.pos (mul_ne_zero hH.ne_zero hG.ne_zero)
    rw [hdet, Real.mul_rpow hHG_pos.le hPQ_pos.le, mul_assoc, mul_assoc]
    congr 2
    have hcancel : w (P.det * Q.det) ^ (-(1 : ℝ) / D) * w (P.det * Q.det) ^ ((1 : ℝ) / D) = 1 := by
      rw [← Real.rpow_add hPQ_pos, neg_div, neg_add_cancel, Real.rpow_zero]
    rw [hcancel, mul_one]
  apply le_antisymm
  · have h1 : ∀ (e : NonArchExt K w) (H' G' : Matrix (Fin D) (Fin D) e.L), IsUnit H'.det → IsUnit G'.det →
        qFin w (fun i => P * M i * Q) * (w (P.det * Q.det)) ^ (-(1 : ℝ) / D) ≤ finObj w M e H' G' := by
      intro e H' G' hH' hG'
      have hPe : IsUnit (P.map e.emb).det := by
        rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff e.emb e.emb.injective).mpr hP.ne_zero)
      have hQe : IsUnit (Q.map e.emb).det := by
        rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff e.emb e.emb.injective).mpr hQ.ne_zero)
      let H := H' * (P.map e.emb)⁻¹
      let G := (Q.map e.emb)⁻¹ * G'
      have hPinv : IsUnit (P.map e.emb)⁻¹.det := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hPe.ne_zero)
      have hQinv : IsUnit (Q.map e.emb)⁻¹.det := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact isUnit_iff_ne_zero.mpr (inv_ne_zero hQe.ne_zero)
      have hH : IsUnit H.det := by rw [Matrix.det_mul]; exact hH'.mul hPinv
      have hG : IsUnit G.det := by rw [Matrix.det_mul]; exact hQinv.mul hG'
      have hle := qFin_le w (fun i => P * M i * Q) e hH hG
      rw [hscale e H G hH hG] at hle
      have hHP : H * P.map e.emb = H' := by
        dsimp only [H]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPe, Matrix.mul_one]
      have hQG : Q.map e.emb * G = G' := by
        dsimp only [G]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hQe, Matrix.one_mul]
      rw [hHP, hQG] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hPQ_pos.le (-(1 : ℝ) / D))
      have hcancel : w (P.det * Q.det) ^ ((1 : ℝ) / D) * w (P.det * Q.det) ^ (-(1 : ℝ) / D) = 1 := by
        rw [← Real.rpow_add hPQ_pos, neg_div, add_neg_cancel, Real.rpow_zero]
      rwa [mul_assoc, hcancel, mul_one] at hmul
    have hinf := (le_qFin_iff w M _).mpr h1
    have hmul := mul_le_mul_of_nonneg_right hinf (Real.rpow_nonneg hPQ_pos.le ((1 : ℝ) / D))
    have hcancel : w (P.det * Q.det) ^ (-(1 : ℝ) / D) * w (P.det * Q.det) ^ ((1 : ℝ) / D) = 1 := by
      rw [← Real.rpow_add hPQ_pos, neg_div, neg_add_cancel, Real.rpow_zero]
    rwa [mul_assoc, hcancel, mul_one] at hmul
  · refine (le_qFin_iff w (fun i => P * M i * Q) _).mpr fun e H G hH hG => ?_
    have hPe : IsUnit (P.map e.emb).det := by
      rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff e.emb e.emb.injective).mpr hP.ne_zero)
    have hQe : IsUnit (Q.map e.emb).det := by
      rw [det_map_eq]; exact isUnit_iff_ne_zero.mpr ((map_ne_zero_iff e.emb e.emb.injective).mpr hQ.ne_zero)
    rw [hscale e H G hH hG]
    refine mul_le_mul_of_nonneg_right (qFin_le w M e ?_ ?_) (Real.rpow_nonneg hPQ_pos.le _)
    · rw [Matrix.det_mul]; exact hH.mul hPe
    · rw [Matrix.det_mul]; exact hQe.mul hG

theorem DB_mul_mul (hD : 1 ≤ D) {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M)
    {P Q : Matrix (Fin D) (Fin D) K} (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    DB (fun i => P * M i * Q) = DB M := by
  unfold DB
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPQ_ne : P.det * Q.det ≠ 0 := mul_ne_zero hP.ne_zero hQ.ne_zero
  have harch : ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v (fun i => P * M i * Q)) =
      (∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
      (1 / (D : ℝ)) * ∑ v : InfinitePlace K, infWeight v * Real.log (v (P.det * Q.det)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hpos := infPlace_pos_of_ne_zero v hPQ_ne
    rw [qArch_mul_mul v M hP hQ, Real.log_mul (qArch_pos hD hfull v).ne' (Real.rpow_pos_of_pos hpos _).ne',
        Real.log_rpow hpos]
    ring
  have hfin_supp : (Function.support fun w : FinitePlace K => (1 / (D : ℝ)) * (finWeight K * Real.log (w (P.det * Q.det)))).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hPQ_ne).subset fun w hw => ?_
    rw [Function.mem_support] at hw
    exact fun h1 => hw (by dsimp only at h1; rw [h1, Real.log_one, mul_zero, mul_zero])
  have hfin_sum1 := summable_finWeight_log_qFin hD hfull
  have hfin_sum2 : Summable (fun w : FinitePlace K => (1 / (D : ℝ)) * (finWeight K * Real.log (w (P.det * Q.det)))) :=
    summable_of_ne_finset_zero (s := hfin_supp.toFinset) fun w hw => by
      by_contra hne
      exact hw (hfin_supp.mem_toFinset.mpr hne)
  have hfin_eq : (fun w : FinitePlace K => finWeight K * Real.log (qFin w (fun i => P * M i * Q))) =
      fun w => finWeight K * Real.log (qFin w M) + (1 / (D : ℝ)) * (finWeight K * Real.log (w (P.det * Q.det))) := by
    funext w
    have hpos : 0 < w (P.det * Q.det) := FinitePlace.pos_iff.mpr hPQ_ne
    rw [qFin_mul_mul w M hP hQ, Real.log_mul (qFin_pos hD hfull w).ne' (Real.rpow_pos_of_pos hpos _).ne',
        Real.log_rpow hpos]
    ring
  rw [harch, hfin_eq, hfin_sum1.tsum_add hfin_sum2]
  have hmul_tsum : (∑' w : FinitePlace K, (1 / (D : ℝ)) * (finWeight K * Real.log (w (P.det * Q.det)))) =
      (1 / (D : ℝ)) * ∑' w : FinitePlace K, finWeight K * Real.log (w (P.det * Q.det)) := tsum_mul_left
  have htsum_eq_finsum : ∑' w : FinitePlace K, finWeight K * Real.log (w (P.det * Q.det)) =
      ∑ᶠ w : FinitePlace K, finWeight K * Real.log (w (P.det * Q.det)) := by
    have hsupp : (Function.support fun w : FinitePlace K => finWeight K * Real.log (w (P.det * Q.det))).Finite := by
      refine (FinitePlace.hasFiniteMulSupport hPQ_ne).subset fun w hw => ?_
      rw [Function.mem_support] at hw
      exact fun h1 => hw (by dsimp only at h1; rw [h1, Real.log_one, mul_zero])
    exact tsum_eq_finsum hsupp
  rw [hmul_tsum, htsum_eq_finsum]
  have hpf := log_product_formula hPQ_ne
  have hzero : (1 / (D : ℝ)) * (∑ v : InfinitePlace K, infWeight v * Real.log (v (P.det * Q.det))) +
      (1 / (D : ℝ)) * (∑ᶠ w : FinitePlace K, finWeight K * Real.log (w (P.det * Q.det))) = 0 := by
    rw [← mul_add, hpf, mul_zero]
  congr 1
  linarith

/-- **Block Superadditivity (`DB [A, C; 0, B] ≥ DB A + DB B`)**! -/
theorem DB_blockSplitMatrix_ge {D₁ D₂ D : ℕ} (h : D₁ + D₂ = D) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    {A : ι → Matrix (Fin D₁) (Fin D₁) K} {C : ι → Matrix (Fin D₁) (Fin D₂) K}
    {B : ι → Matrix (Fin D₂) (Fin D₂) K} (hA : IsFull A) (hB : IsFull B) :
    DB A + DB B ≤ DB (fun i => blockSplitMatrix h (A i) (C i) (B i)) := by
  let M : ι → Matrix (Fin D) (Fin D) K := fun i => blockSplitMatrix h (A i) (C i) (B i)
  have hD : 1 ≤ D := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD₂_pos : (0 : ℝ) < (D₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_D : (D₁ : ℝ) + (D₂ : ℝ) = (D : ℝ) := by exact_mod_cast h
  -- Verify `IsFull M` by projecting each subspace onto the second block and intersecting with the first.
  have hM_full : IsFull M := by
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
    let U₁ : Submodule K (Fin D₁ → K) := U.comap ι₁
    let U₂ : Submodule K (Fin D₂ → K) := U.map π₂
    -- `finrank U = finrank U₁ + finrank U₂` via rank-nullity on `π₂.comp U.subtype`!
    have hdim_U : Module.finrank K U₁ + Module.finrank K U₂ = Module.finrank K U := by
      let f : U →ₗ[K] (Fin D₂ → K) := π₂.comp U.subtype
      have hrf : LinearMap.range f = U₂ := by ext y; simp [f, U₂]
      have hkf : Module.finrank K (LinearMap.ker f) = Module.finrank K U₁ := by
        let g : U₁ →ₗ[K] LinearMap.ker f :=
          { toFun := fun x => ⟨⟨ι₁ x.1, x.2⟩, by
              rw [LinearMap.mem_ker]; ext b; simp [f, π₂, ι₁]⟩
            map_add' := fun x y => by apply Subtype.ext; apply Subtype.ext; exact ι₁.map_add x.1 y.1
            map_smul' := fun c x => by apply Subtype.ext; apply Subtype.ext; exact ι₁.map_smul c x.1 }
        have hg_bij : Function.Bijective g := by
          refine ⟨fun x y hxy => Subtype.ext (hι₁_inj (congrArg (fun z => z.1.1) hxy)), fun ⟨⟨v, hvU⟩, hv0⟩ => ?_⟩
          have hv2 : ∀ b : Fin D₂, v (e (Sum.inr b)) = 0 := fun b => congrFun hv0 b
          let x : Fin D₁ → K := fun a => v (e (Sum.inl a))
          have hx_eq : ι₁ x = v := by
            ext j
            obtain ⟨sj, rfl⟩ : ∃ sj, e sj = j := ⟨e.symm j, e.apply_symm_apply j⟩
            cases sj with
            | inl a => simp [ι₁, x]
            | inr b => simp [ι₁, hv2 b]
          exact ⟨⟨x, show x ∈ U₁ from by change ι₁ x ∈ U; rwa [hx_eq]⟩,
            by apply Subtype.ext; apply Subtype.ext; exact hx_eq⟩
        exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective g hg_bij)).symm
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [hrf, hkf] at hrn; omega
    -- Same decomposition on `V := imageSpan M U`!
    let V := imageSpan M U
    let V₁ : Submodule K (Fin D₁ → K) := V.comap ι₁
    let V₂ : Submodule K (Fin D₂ → K) := V.map π₂
    have hdim_V : Module.finrank K V₁ + Module.finrank K V₂ = Module.finrank K V := by
      let f : V →ₗ[K] (Fin D₂ → K) := π₂.comp V.subtype
      have hrf : LinearMap.range f = V₂ := by ext y; simp [f, V₂]
      have hkf : Module.finrank K (LinearMap.ker f) = Module.finrank K V₁ := by
        let g : V₁ →ₗ[K] LinearMap.ker f :=
          { toFun := fun x => ⟨⟨ι₁ x.1, x.2⟩, by rw [LinearMap.mem_ker]; ext b; simp [f, π₂, ι₁]⟩
            map_add' := fun x y => by apply Subtype.ext; apply Subtype.ext; exact ι₁.map_add x.1 y.1
            map_smul' := fun c x => by apply Subtype.ext; apply Subtype.ext; exact ι₁.map_smul c x.1 }
        have hg_bij : Function.Bijective g := by
          refine ⟨fun x y hxy => Subtype.ext (hι₁_inj (congrArg (fun z => z.1.1) hxy)), fun ⟨⟨v, hvV⟩, hv0⟩ => ?_⟩
          have hv2 : ∀ b : Fin D₂, v (e (Sum.inr b)) = 0 := fun b => congrFun hv0 b
          let x : Fin D₁ → K := fun a => v (e (Sum.inl a))
          have hx_eq : ι₁ x = v := by
            ext j
            obtain ⟨sj, rfl⟩ : ∃ sj, e sj = j := ⟨e.symm j, e.apply_symm_apply j⟩
            cases sj with
            | inl a => simp [ι₁, x]
            | inr b => simp [ι₁, hv2 b]
          exact ⟨⟨x, show x ∈ V₁ from by change ι₁ x ∈ V; rwa [hx_eq]⟩,
            by apply Subtype.ext; apply Subtype.ext; exact hx_eq⟩
        exact (LinearEquiv.finrank_eq (LinearEquiv.ofBijective g hg_bij)).symm
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [hrf, hkf] at hrn; omega
    have hV₁_ge : imageSpan A U₁ ≤ V₁ := by
      refine iSup_le fun i => ?_
      rintro y ⟨x, hx, rfl⟩
      change ι₁ (A i *ᵥ x) ∈ V
      have hMeq : M i *ᵥ ι₁ x = ι₁ (A i *ᵥ x) := by
        ext j
        obtain ⟨sj, rfl⟩ : ∃ sj, e sj = j := ⟨e.symm j, e.apply_symm_apply j⟩
        rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp e, Fintype.sum_sum_type]
        have hz : ∑ b : Fin D₂, M i (e sj) (e (Sum.inr b)) * ι₁ x (e (Sum.inr b)) = 0 :=
          Finset.sum_eq_zero fun b _ => by simp [ι₁]
        rw [hz, add_zero]
        cases sj with
        | inl a =>
          simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct]
          exact Finset.sum_congr rfl fun a' _ => by
            dsimp only [M, e]; rw [blockSplitMatrix_apply_inl_inl]
        | inr b =>
          simp only [ι₁, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
          exact Finset.sum_eq_zero fun a' _ => by
            dsimp only [M, e]; rw [blockSplitMatrix_apply_inr_inl, zero_mul]
      rw [← hMeq]
      exact le_iSup (fun j => Submodule.map (Matrix.toLin' (M j)) U) i ⟨ι₁ x, hx, rfl⟩
    have hV₂_ge : imageSpan B U₂ ≤ V₂ := by
      refine iSup_le fun i => ?_
      rintro y ⟨z, ⟨u, hu, rfl⟩, rfl⟩
      refine Submodule.mem_map.mpr ⟨M i *ᵥ u, le_iSup (fun j => Submodule.map (Matrix.toLin' (M j)) U) i ⟨u, hu, rfl⟩, ?_⟩
      ext b
      simp only [π₂, LinearMap.coe_mk, AddHom.coe_mk, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      have hz : ∑ a : Fin D₁, M i (e (Sum.inr b)) (e (Sum.inl a)) * u (e (Sum.inl a)) = 0 :=
        Finset.sum_eq_zero fun a _ => by dsimp only [M, e]; rw [blockSplitMatrix_apply_inr_inl, zero_mul]
      rw [hz, zero_add]
      exact Finset.sum_congr rfl fun b' _ => by dsimp only [M, e]; rw [blockSplitMatrix_apply_inr_inr]
    have h1 := (hA U₁).trans (Submodule.finrank_mono hV₁_ge)
    have h2 := (hB U₂).trans (Submodule.finrank_mono hV₂_ge)
    change Module.finrank K U ≤ Module.finrank K V
    omega
  -- Local archimedean block inequality: `(D₁ : ℝ) * log (qArch v A) + (D₂ : ℝ) * log (qArch v B) ≤ (D : ℝ) * log (qArch v M)`!
  have harch_blk : ∀ v : InfinitePlace K,
      (D₁ : ℝ) * Real.log (qArch v A) + (D₂ : ℝ) * Real.log (qArch v B) ≤ (D : ℝ) * Real.log (qArch v M) := by
    intro v
    have hqA := qArch_pos hD₁ hA v
    have hqB := qArch_pos hD₂ hB v
    have hqM := qArch_pos hD hM_full v
    -- Equivalently `qArch v A ^ (D₁/D) * qArch v B ^ (D₂/D) ≤ qArch v M`!
    have hle : qArch v A ^ ((D₁ : ℝ) / D) * qArch v B ^ ((D₂ : ℝ) / D) ≤ qArch v M := by
      refine (le_qArch_iff v M _).mpr fun H G hH hG => ?_
      have hMmap : ∀ i, (M i).map v.embedding =
          blockSplitMatrix h ((A i).map v.embedding) ((C i).map v.embedding) ((B i).map v.embedding) := fun i => by
        ext r c
        obtain ⟨sr, rfl⟩ : ∃ sr, blockSplitEquiv h sr = r := ⟨(blockSplitEquiv h).symm r, (blockSplitEquiv h).apply_symm_apply r⟩
        obtain ⟨sc, rfl⟩ : ∃ sc, blockSplitEquiv h sc = c := ⟨(blockSplitEquiv h).symm c, (blockSplitEquiv h).apply_symm_apply c⟩
        dsimp only [M]
        cases sr <;> cases sc <;> simp [blockSplitMatrix_apply_inl_inl, blockSplitMatrix_apply_inl_inr,
          blockSplitMatrix_apply_inr_inl, blockSplitMatrix_apply_inr_inr]
      obtain ⟨G₁, H₁, G₂, H₂, hG₁, hH₁, hG₂, hH₂, hdet_eq, hfrob_le⟩ :=
        arch_block_lower_bound h (fun i => (A i).map v.embedding) (fun i => (C i).map v.embedding)
          (fun i => (B i).map v.embedding) hG hH
      have hsum_frob : (∑ i : ι, frobNormSq (H₁ * (A i).map v.embedding * G₁)) +
          (∑ i : ι, frobNormSq (H₂ * (B i).map v.embedding * G₂)) ≤
          ∑ i : ι, frobNormSq (H * (M i).map v.embedding * G) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => by rw [hMmap i]; exact hfrob_le i
      -- Let `a₁ = (archObj v A H₁ G₁)^2`, `a₂ = (archObj v B H₂ G₂)^2`, use weighted AM–GM!
      have hA_obj : qArch v A ≤ archObj v A H₁ G₁ := qArch_le v A hH₁ hG₁
      have hB_obj : qArch v B ≤ archObj v B H₂ G₂ := qArch_le v B hH₂ hG₂
      have hA_pos : 0 < archObj v A H₁ G₁ := lt_of_lt_of_le hqA hA_obj
      have hB_pos : 0 < archObj v B H₂ G₂ := lt_of_lt_of_le hqB hB_obj
      have hM_pos : 0 < archObj v M H G := lt_of_lt_of_le hqM (qArch_le v M hH hG)
      -- Use `weighted_jensen_log` on `Fin 2` with weights `D₁/D, D₂/D` and values `S₁/D₁, S₂/D₂`!
      let S₁ := ∑ i : ι, frobNormSq (H₁ * (A i).map v.embedding * G₁)
      let S₂ := ∑ i : ι, frobNormSq (H₂ * (B i).map v.embedding * G₂)
      let S_M := ∑ i : ι, frobNormSq (H * (M i).map v.embedding * G)
      have hS₁_pos : 0 < S₁ / (D₁ : ℝ) := by
        by_contra hle0; push Not at hle0
        have h0 : Real.sqrt (S₁ / (D₁ : ℝ)) = 0 := Real.sqrt_eq_zero_of_nonpos hle0
        have : archObj v A H₁ G₁ = 0 := by unfold archObj; rw [show ∑ i, frobNormSq _ = S₁ from rfl, h0, zero_mul]
        linarith
      have hS₂_pos : 0 < S₂ / (D₂ : ℝ) := by
        by_contra hle0; push Not at hle0
        have h0 : Real.sqrt (S₂ / (D₂ : ℝ)) = 0 := Real.sqrt_eq_zero_of_nonpos hle0
        have : archObj v B H₂ G₂ = 0 := by unfold archObj; rw [show ∑ i, frobNormSq _ = S₂ from rfl, h0, zero_mul]
        linarith
      have hSM_pos : 0 < S_M / (D : ℝ) := by
        have h1 : S₁ / (D₁ : ℝ) * (D₁ : ℝ) + S₂ / (D₂ : ℝ) * (D₂ : ℝ) ≤ S_M := by
          rw [div_mul_cancel₀ _ hD₁_pos.ne', div_mul_cancel₀ _ hD₂_pos.ne']; exact hsum_frob
        have hpos : 0 < S_M := by nlinarith
        exact div_pos hpos hD_pos
      have hj := weighted_jensen_log (Finset.univ : Finset (Fin 2))
        ![(D₁ : ℝ) / D, (D₂ : ℝ) / D] ![S₁ / D₁, S₂ / D₂]
        (fun j _ => by fin_cases j; exact div_nonneg hD₁_pos.le hD_pos.le; exact div_nonneg hD₂_pos.le hD_pos.le)
        (by simp [Fin.sum_univ_two]; field_simp [hD_pos.ne']; exact hsum_D)
        (fun j _ => by fin_cases j; exact hS₁_pos; exact hS₂_pos)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hj
      have hcomb : (D₁ : ℝ) / (D : ℝ) * (S₁ / (D₁ : ℝ)) + (D₂ : ℝ) / (D : ℝ) * (S₂ / (D₂ : ℝ)) ≤ S_M / (D : ℝ) := by
        have hL : (D₁ : ℝ) / (D : ℝ) * (S₁ / (D₁ : ℝ)) + (D₂ : ℝ) / (D : ℝ) * (S₂ / (D₂ : ℝ)) = (S₁ + S₂) / (D : ℝ) := by
          field_simp [hD₁_pos.ne', hD₂_pos.ne', hD_pos.ne']
        rw [hL]
        exact div_le_div_of_nonneg_right hsum_frob hD_pos.le
      have hlog_S : ((D₁ : ℝ) / (D : ℝ)) * Real.log (S₁ / (D₁ : ℝ)) +
          ((D₂ : ℝ) / (D : ℝ)) * Real.log (S₂ / (D₂ : ℝ)) ≤ Real.log (S_M / (D : ℝ)) :=
        hj.trans (Real.log_le_log (by positivity) hcomb)
      -- Now compare logs of `archObj`!
      have hlog_obj : ((D₁ : ℝ) / (D : ℝ)) * Real.log (archObj v A H₁ G₁) +
          ((D₂ : ℝ) / (D : ℝ)) * Real.log (archObj v B H₂ G₂) ≤ Real.log (archObj v M H G) := by
        have h1_pos : 0 < ‖H₁.det * G₁.det‖ := norm_pos_iff.mpr (mul_ne_zero hH₁.ne_zero hG₁.ne_zero)
        have h2_pos : 0 < ‖H₂.det * G₂.det‖ := norm_pos_iff.mpr (mul_ne_zero hH₂.ne_zero hG₂.ne_zero)
        have hm_pos : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
        have hlogA : Real.log (archObj v A H₁ G₁) =
            (1 / 2 : ℝ) * Real.log (S₁ / (D₁ : ℝ)) - (1 / (D₁ : ℝ)) * Real.log ‖H₁.det * G₁.det‖ := by
          unfold archObj
          rw [Real.log_mul (Real.sqrt_pos.mpr hS₁_pos).ne' (Real.rpow_pos_of_pos h1_pos _).ne',
              Real.log_sqrt hS₁_pos.le, Real.log_rpow h1_pos]
          ring
        have hlogB : Real.log (archObj v B H₂ G₂) =
            (1 / 2 : ℝ) * Real.log (S₂ / (D₂ : ℝ)) - (1 / (D₂ : ℝ)) * Real.log ‖H₂.det * G₂.det‖ := by
          unfold archObj
          rw [Real.log_mul (Real.sqrt_pos.mpr hS₂_pos).ne' (Real.rpow_pos_of_pos h2_pos _).ne',
              Real.log_sqrt hS₂_pos.le, Real.log_rpow h2_pos]
          ring
        have hlogM : Real.log (archObj v M H G) =
            (1 / 2 : ℝ) * Real.log (S_M / (D : ℝ)) - (1 / (D : ℝ)) * Real.log ‖H.det * G.det‖ := by
          unfold archObj
          rw [Real.log_mul (Real.sqrt_pos.mpr hSM_pos).ne' (Real.rpow_pos_of_pos hm_pos _).ne',
              Real.log_sqrt hSM_pos.le, Real.log_rpow hm_pos]
          ring
        have hdet_log : Real.log ‖H₁.det * G₁.det‖ + Real.log ‖H₂.det * G₂.det‖ = Real.log ‖H.det * G.det‖ := by
          rw [← Real.log_mul h1_pos.ne' h2_pos.ne', hdet_eq]
        rw [hlogA, hlogB, hlogM, mul_sub, mul_sub]
        have hcancel1 : (D₁ : ℝ) / (D : ℝ) * (1 / (D₁ : ℝ) * Real.log ‖H₁.det * G₁.det‖) =
            (1 / (D : ℝ)) * Real.log ‖H₁.det * G₁.det‖ := by field_simp [hD₁_pos.ne', hD_pos.ne']
        have hcancel2 : (D₂ : ℝ) / (D : ℝ) * (1 / (D₂ : ℝ) * Real.log ‖H₂.det * G₂.det‖) =
            (1 / (D : ℝ)) * Real.log ‖H₂.det * G₂.det‖ := by field_simp [hD₂_pos.ne', hD_pos.ne']
        have hhalf : (D₁ : ℝ) / (D : ℝ) * (1 / 2 * Real.log (S₁ / (D₁ : ℝ))) +
            (D₂ : ℝ) / (D : ℝ) * (1 / 2 * Real.log (S₂ / (D₂ : ℝ))) =
            1 / 2 * ((D₁ : ℝ) / (D : ℝ) * Real.log (S₁ / (D₁ : ℝ)) +
              (D₂ : ℝ) / (D : ℝ) * Real.log (S₂ / (D₂ : ℝ))) := by ring
        rw [hcancel1, hcancel2]
        have hdet_mul : (1 / (D : ℝ)) * Real.log ‖H₁.det * G₁.det‖ + (1 / (D : ℝ)) * Real.log ‖H₂.det * G₂.det‖ =
            (1 / (D : ℝ)) * Real.log ‖H.det * G.det‖ := by rw [← mul_add, hdet_log]
        linarith
      have hlog_q : ((D₁ : ℝ) / (D : ℝ)) * Real.log (qArch v A) +
          ((D₂ : ℝ) / (D : ℝ)) * Real.log (qArch v B) ≤ Real.log (archObj v M H G) := by
        have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log hqA hA_obj) (div_nonneg hD₁_pos.le hD_pos.le)
        have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hqB hB_obj) (div_nonneg hD₂_pos.le hD_pos.le)
        linarith
      have hexp := Real.exp_le_exp.mpr hlog_q
      rw [Real.exp_log hM_pos, Real.exp_add,
          mul_comm ((D₁ : ℝ) / D), mul_comm ((D₂ : ℝ) / D),
          ← Real.rpow_def_of_pos hqA, ← Real.rpow_def_of_pos hqB] at hexp
      exact hexp
    have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hqA _) (Real.rpow_pos_of_pos hqB _)) hle
    rw [Real.log_mul (Real.rpow_pos_of_pos hqA _).ne' (Real.rpow_pos_of_pos hqB _).ne',
        Real.log_rpow hqA, Real.log_rpow hqB] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hD_pos.le
    have hL : (D : ℝ) * ((D₁ : ℝ) / (D : ℝ) * Real.log (qArch v A) + (D₂ : ℝ) / (D : ℝ) * Real.log (qArch v B)) =
        (D₁ : ℝ) * Real.log (qArch v A) + (D₂ : ℝ) * Real.log (qArch v B) := by field_simp [hD_pos.ne']
    linarith
  -- Local non-archimedean block inequality: `(D₁ : ℝ) * log (qFin w A) + (D₂ : ℝ) * log (qFin w B) ≤ (D : ℝ) * log (qFin w M)`!
  have hfin_blk : ∀ w : FinitePlace K,
      (D₁ : ℝ) * Real.log (qFin w A) + (D₂ : ℝ) * Real.log (qFin w B) ≤ (D : ℝ) * Real.log (qFin w M) := by
    intro w
    have hqA := qFin_pos hD₁ hA w
    have hqB := qFin_pos hD₂ hB w
    have hqM := qFin_pos hD hM_full w
    have hle : qFin w A ^ ((D₁ : ℝ) / D) * qFin w B ^ ((D₂ : ℝ) / D) ≤ qFin w M := by
      refine (le_qFin_iff w M _).mpr fun e H G hH hG => ?_
      have hMmap : ∀ i, (M i).map e.emb =
          blockSplitMatrix h ((A i).map e.emb) ((C i).map e.emb) ((B i).map e.emb) := fun i => by
        ext r c
        obtain ⟨sr, rfl⟩ : ∃ sr, blockSplitEquiv h sr = r := ⟨(blockSplitEquiv h).symm r, (blockSplitEquiv h).apply_symm_apply r⟩
        obtain ⟨sc, rfl⟩ : ∃ sc, blockSplitEquiv h sc = c := ⟨(blockSplitEquiv h).symm c, (blockSplitEquiv h).apply_symm_apply c⟩
        dsimp only [M]
        cases sr <;> cases sc <;> simp [blockSplitMatrix_apply_inl_inl, blockSplitMatrix_apply_inl_inr,
          blockSplitMatrix_apply_inr_inl, blockSplitMatrix_apply_inr_inr]
      obtain ⟨G₁, H₁, G₂, H₂, hG₁, hH₁, hG₂, hH₂, hdet_eq, hmax1, hmax2⟩ :=
        nonarch_block_lower_bound h e.nonarch (fun i => (A i).map e.emb) (fun i => (C i).map e.emb)
          (fun i => (B i).map e.emb) hG hH
      have hA_obj : qFin w A ≤ finObj w A e H₁ G₁ := qFin_le w A e hH₁ hG₁
      have hB_obj : qFin w B ≤ finObj w B e H₂ G₂ := qFin_le w B e hH₂ hG₂
      have hM_pos : 0 < finObj w M e H G := lt_of_lt_of_le hqM (qFin_le w M e hH hG)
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
      have htA_pos : 0 < tupleMaxEntry e.absVal (fun i => H₁ * (A i).map e.emb * G₁) := by
        by_contra hle0; push Not at hle0
        have h0 : tupleMaxEntry e.absVal (fun i => H₁ * (A i).map e.emb * G₁) = 0 :=
          le_antisymm hle0 (tupleMaxEntry_nonneg _ _)
        have : finObj w A e H₁ G₁ = 0 := by unfold finObj; rw [h0, zero_mul]
        linarith
      have htB_pos : 0 < tupleMaxEntry e.absVal (fun i => H₂ * (B i).map e.emb * G₂) := by
        by_contra hle0; push Not at hle0
        have h0 : tupleMaxEntry e.absVal (fun i => H₂ * (B i).map e.emb * G₂) = 0 :=
          le_antisymm hle0 (tupleMaxEntry_nonneg _ _)
        have : finObj w B e H₂ G₂ = 0 := by unfold finObj; rw [h0, zero_mul]
        linarith
      have htM_pos : 0 < tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G) := lt_of_lt_of_le htA_pos ht1
      have h1_pos : 0 < e.absVal (H₁.det * G₁.det) := e.absVal.pos (mul_ne_zero hH₁.ne_zero hG₁.ne_zero)
      have h2_pos : 0 < e.absVal (H₂.det * G₂.det) := e.absVal.pos (mul_ne_zero hH₂.ne_zero hG₂.ne_zero)
      have hm_pos : 0 < e.absVal (H.det * G.det) := e.absVal.pos (mul_ne_zero hH.ne_zero hG.ne_zero)
      have hlog_obj : ((D₁ : ℝ) / (D : ℝ)) * Real.log (finObj w A e H₁ G₁) +
          ((D₂ : ℝ) / (D : ℝ)) * Real.log (finObj w B e H₂ G₂) ≤ Real.log (finObj w M e H G) := by
        have hlogA : Real.log (finObj w A e H₁ G₁) =
            Real.log (tupleMaxEntry e.absVal (fun i => H₁ * (A i).map e.emb * G₁)) -
              (1 / (D₁ : ℝ)) * Real.log (e.absVal (H₁.det * G₁.det)) := by
          unfold finObj
          rw [Real.log_mul htA_pos.ne' (Real.rpow_pos_of_pos h1_pos _).ne', Real.log_rpow h1_pos]; ring
        have hlogB : Real.log (finObj w B e H₂ G₂) =
            Real.log (tupleMaxEntry e.absVal (fun i => H₂ * (B i).map e.emb * G₂)) -
              (1 / (D₂ : ℝ)) * Real.log (e.absVal (H₂.det * G₂.det)) := by
          unfold finObj
          rw [Real.log_mul htB_pos.ne' (Real.rpow_pos_of_pos h2_pos _).ne', Real.log_rpow h2_pos]; ring
        have hlogM : Real.log (finObj w M e H G) =
            Real.log (tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G)) -
              (1 / (D : ℝ)) * Real.log (e.absVal (H.det * G.det)) := by
          unfold finObj
          rw [Real.log_mul htM_pos.ne' (Real.rpow_pos_of_pos hm_pos _).ne', Real.log_rpow hm_pos]; ring
        have hdet_log : Real.log (e.absVal (H₁.det * G₁.det)) + Real.log (e.absVal (H₂.det * G₂.det)) =
            Real.log (e.absVal (H.det * G.det)) := by
          rw [← Real.log_mul h1_pos.ne' h2_pos.ne', hdet_eq]
        have hlt1 := Real.log_le_log htA_pos ht1
        have hlt2 := Real.log_le_log htB_pos ht2
        have hw1 : (D₁ : ℝ) / (D : ℝ) + (D₂ : ℝ) / (D : ℝ) = 1 := by
          rw [← add_div, hsum_D, div_self hD_pos.ne']
        have hcancel1 : (D₁ : ℝ) / (D : ℝ) * (1 / (D₁ : ℝ) * Real.log (e.absVal (H₁.det * G₁.det))) =
            (1 / (D : ℝ)) * Real.log (e.absVal (H₁.det * G₁.det)) := by field_simp [hD₁_pos.ne', hD_pos.ne']
        have hcancel2 : (D₂ : ℝ) / (D : ℝ) * (1 / (D₂ : ℝ) * Real.log (e.absVal (H₂.det * G₂.det))) =
            (1 / (D : ℝ)) * Real.log (e.absVal (H₂.det * G₂.det)) := by field_simp [hD₂_pos.ne', hD_pos.ne']
        rw [hlogA, hlogB, hlogM, mul_sub, mul_sub, hcancel1, hcancel2]
        have hmul1 := mul_le_mul_of_nonneg_left hlt1 (div_nonneg hD₁_pos.le hD_pos.le)
        have hmul2 := mul_le_mul_of_nonneg_left hlt2 (div_nonneg hD₂_pos.le hD_pos.le)
        have hsum_t : (D₁ : ℝ) / (D : ℝ) * Real.log (tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G)) +
            (D₂ : ℝ) / (D : ℝ) * Real.log (tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G)) =
            Real.log (tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G)) := by
          rw [← add_mul, hw1, one_mul]
        have hdet_mul : (1 / (D : ℝ)) * Real.log (e.absVal (H₁.det * G₁.det)) +
            (1 / (D : ℝ)) * Real.log (e.absVal (H₂.det * G₂.det)) =
            (1 / (D : ℝ)) * Real.log (e.absVal (H.det * G.det)) := by rw [← mul_add, hdet_log]
        linarith
      have hlog_q : ((D₁ : ℝ) / (D : ℝ)) * Real.log (qFin w A) +
          ((D₂ : ℝ) / (D : ℝ)) * Real.log (qFin w B) ≤ Real.log (finObj w M e H G) := by
        have h1 := mul_le_mul_of_nonneg_left (Real.log_le_log hqA hA_obj) (div_nonneg hD₁_pos.le hD_pos.le)
        have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hqB hB_obj) (div_nonneg hD₂_pos.le hD_pos.le)
        linarith
      have hexp := Real.exp_le_exp.mpr hlog_q
      rw [Real.exp_log hM_pos, Real.exp_add,
          mul_comm ((D₁ : ℝ) / D), mul_comm ((D₂ : ℝ) / D),
          ← Real.rpow_def_of_pos hqA, ← Real.rpow_def_of_pos hqB] at hexp
      exact hexp
    have hlog := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hqA _) (Real.rpow_pos_of_pos hqB _)) hle
    rw [Real.log_mul (Real.rpow_pos_of_pos hqA _).ne' (Real.rpow_pos_of_pos hqB _).ne',
        Real.log_rpow hqA, Real.log_rpow hqB] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hD_pos.le
    have hL : (D : ℝ) * ((D₁ : ℝ) / (D : ℝ) * Real.log (qFin w A) + (D₂ : ℝ) / (D : ℝ) * Real.log (qFin w B)) =
        (D₁ : ℝ) * Real.log (qFin w A) + (D₂ : ℝ) * Real.log (qFin w B) := by field_simp [hD_pos.ne']
    linarith
  -- Sum over all infinite and finite places!
  unfold DB
  rw [mul_add, mul_add, mul_add]
  have hinf_tot :
      (D₁ : ℝ) * (∑ v : InfinitePlace K, infWeight v * Real.log (qArch v A)) +
      (D₂ : ℝ) * (∑ v : InfinitePlace K, infWeight v * Real.log (qArch v B)) ≤
      (D : ℝ) * (∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := mul_le_mul_of_nonneg_left (harch_blk v) (infWeight_nonneg v)
    linarith
  have hsumA := (summable_finWeight_log_qFin hD₁ hA).mul_left (D₁ : ℝ)
  have hsumB := (summable_finWeight_log_qFin hD₂ hB).mul_left (D₂ : ℝ)
  have hsumM := (summable_finWeight_log_qFin hD hM_full).mul_left (D : ℝ)
  have hfin_tot :
      (D₁ : ℝ) * (∑' w : FinitePlace K, finWeight K * Real.log (qFin w A)) +
      (D₂ : ℝ) * (∑' w : FinitePlace K, finWeight K * Real.log (qFin w B)) ≤
      (D : ℝ) * (∑' w : FinitePlace K, finWeight K * Real.log (qFin w M)) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← hsumA.tsum_add hsumB]
    refine (hsumA.add hsumB).tsum_le_tsum (fun w => ?_) hsumM
    have := mul_le_mul_of_nonneg_left (hfin_blk w) (finWeight_nonneg K)
    linarith
  linarith

end InvarianceAndBlocks

section MainTheorems

variable {K : Type} [Field K] [NumberField K] {D : ℕ} {ι : Type*} [Fintype ι]

/-- **General Balanced-Pair to `DB` Lower Bound**:
If `M : ι → M_D(K)` is full (`1 ≤ D`) and every finite-, vertically-, and horizontally-contractive
adelic pair `P` satisfies `B ≤ deg P.metricF ⊤ - deg P.metricE ⊤`, then `B ≤ DB M`. -/
theorem DB_ge_of_balanced_pair_bound (hD1 : 1 ≤ D) {M : ι → Matrix (Fin D) (Fin D) K}
    (hfull : IsFull M) {B : ℝ}
    (hpair : ∀ P : AdelicPair K D, P.IsFinContractive M → P.IsVertContractive M →
      P.IsHorizContractive M → B ≤ deg P.metricF ⊤ - deg P.metricE ⊤) :
    B ≤ DB M := by
  classical
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpartial : ∀ (S : Finset (FinitePlace K)), badEntryPlaces M ⊆ S →
      B ≤
        (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
          ∑ w ∈ S, finWeight K * Real.log (qFin w M)) := by
    intro S hS_bad
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        B -
            (D : ℝ) * (1 + (S.card : ℝ) * finWeight K) * Real.log (1 + ε) ≤
          (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
            ∑ w ∈ S, finWeight K * Real.log (qFin w M)) := by
      intro ε hε
      -- Apply `arch_sinkhorn_balance` at every infinite place `v`!
      have harch_bal : ∀ v : InfinitePlace K,
          ∃ H G : Matrix (Fin D) (Fin D) ℂ, IsUnit H.det ∧ IsUnit G.det ∧
            (∀ x : Fin D → ℂ, (star x ⬝ᵥ (∑ i : ι, (H * (M i).map v.embedding * G)ᴴ *
              (H * (M i).map v.embedding * G)) *ᵥ x).re ≤ (star x ⬝ᵥ x).re) ∧
            (∀ x : Fin D → ℂ, (star x ⬝ᵥ (∑ i : ι, (H * (M i).map v.embedding * G) *
              (H * (M i).map v.embedding * G)ᴴ) *ᵥ x).re ≤ (star x ⬝ᵥ x).re) ∧
            ‖H.det * G.det‖ ^ (-(1 : ℝ) / D) ≤ (1 + ε) * qArch v M := by
        intro v
        have hq_pos := qArch_pos hD1 hfull v
        have hq_lb : ∀ H G : Matrix (Fin D) (Fin D) ℂ, IsUnit H.det → IsUnit G.det →
            (qArch v M) ^ 2 ≤ ((∑ i : ι, frobNormSq (H * (M i).map v.embedding * G)) / (D : ℝ)) *
              (‖H.det * G.det‖ ^ 2) ^ (-(1 : ℝ) / D) := by
          intro H G hH hG
          have hle := qArch_le v M hH hG
          have hsq := pow_le_pow_left₀ hq_pos.le hle 2
          have hobj_sq : (archObj v M H G) ^ 2 =
              ((∑ i : ι, frobNormSq (H * (M i).map v.embedding * G)) / (D : ℝ)) *
                (‖H.det * G.det‖ ^ 2) ^ (-(1 : ℝ) / D) := by
            unfold archObj
            have hnn : 0 ≤ (∑ i : ι, frobNormSq (H * (M i).map v.embedding * G)) / (D : ℝ) :=
              div_nonneg (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _) hDpos.le
            have h1 : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
            rw [mul_pow, Real.sq_sqrt hnn, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
                ← Real.rpow_mul h1.le, ← Real.rpow_mul h1.le]
            congr 2; ring
          rwa [← hobj_sq]
        have hq_near : ∀ δ : ℝ, 0 < δ → ∃ H G : Matrix (Fin D) (Fin D) ℂ, IsUnit H.det ∧ IsUnit G.det ∧
            ((∑ i : ι, frobNormSq (H * (M i).map v.embedding * G)) / (D : ℝ)) *
              (‖H.det * G.det‖ ^ 2) ^ (-(1 : ℝ) / D) < (1 + δ) * (qArch v M) ^ 2 := by
          intro δ hδ
          have hlt : qArch v M < Real.sqrt (1 + δ) * qArch v M := by
            have h1 : 1 < Real.sqrt (1 + δ) :=
              calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                _ < Real.sqrt (1 + δ) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
            nlinarith
          obtain ⟨r, ⟨H, G, hH, hG, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (archObj_set_nonempty v M) hlt
          refine ⟨H, G, hH, hG, ?_⟩
          have hobj_sq : (archObj v M H G) ^ 2 =
              ((∑ i : ι, frobNormSq (H * (M i).map v.embedding * G)) / (D : ℝ)) *
                (‖H.det * G.det‖ ^ 2) ^ (-(1 : ℝ) / D) := by
            unfold archObj
            have hnn : 0 ≤ (∑ i : ι, frobNormSq (H * (M i).map v.embedding * G)) / (D : ℝ) :=
              div_nonneg (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _) hDpos.le
            have h1 : 0 < ‖H.det * G.det‖ := norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
            rw [mul_pow, Real.sq_sqrt hnn, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
                ← Real.rpow_mul h1.le, ← Real.rpow_mul h1.le]
            congr 2; ring
          rw [← hobj_sq]
          have hsq : (archObj v M H G) ^ 2 < (Real.sqrt (1 + δ) * qArch v M) ^ 2 :=
            pow_lt_pow_left₀ hr (archObj_nonneg _ _ _ _) (by norm_num)
          rwa [mul_pow, Real.sq_sqrt (by linarith)] at hsq
        exact arch_sinkhorn_balance hD1 (fun i => (M i).map v.embedding)
          (arch_ker_eq_zero_of_isFull v hfull) (arch_kerH_eq_zero_of_isFull v hfull)
          hq_pos hq_lb hq_near hε
      choose H_inf G_inf hH_inf hG_inf hV_inf hHstack_inf hdet_inf using harch_bal
      -- Pick `(1 + ε)`-near-minimizers at every finite place `w ∈ S` and rescale them contractive!
      have hfin_bal : ∀ w : FinitePlace K,
          ∃ (e : NonArchExt K w) (H' G : Matrix (Fin D) (Fin D) e.L),
            IsUnit H'.det ∧ IsUnit G.det ∧
            (∀ i p q, e.absVal ((H' * (M i).map e.emb * G) p q) ≤ 1) ∧
            (e.absVal (H'.det * G.det)) ^ (-(1 : ℝ) / D) < (1 + ε) * qFin w M := by
        intro w
        have hlt : qFin w M < (1 + ε) * qFin w M := by nlinarith [qFin_pos hD1 hfull w]
        obtain ⟨r, ⟨e, H, G, hH, hG, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (finObj_set_nonempty w M) hlt
        obtain ⟨H', hH', hcontr, hdet, _⟩ := fin_rescale_contractive hD1 hfull e hH hG
        exact ⟨e, H', G, hH', hG, hcontr, hdet.symm ▸ hr⟩
      choose e_fin H_fin G_fin hH_fin hG_fin hcontr_fin hdet_fin using hfin_bal
      -- Build the balanced `AdelicPair` `P`!
      let P : AdelicPair K D :=
        { archG := G_inf
          archH := H_inf
          archG_unit := hG_inf
          archH_unit := hH_inf
          finSupp := S
          finData := fun w =>
            if w ∈ S then some ⟨e_fin w, ⟨G_fin w, hG_fin w⟩, ⟨H_fin w, hH_fin w⟩⟩ else none
          finData_none := fun w hw => by simp [hw] }
      have hP_fin : P.IsFinContractive M := by
        intro i w; dsimp only [P]; split_ifs with hw
        · exact fun p q => hcontr_fin w i p q
        · exact fun p q => entry_le_one_of_not_mem_badEntryPlaces M (fun hb => hw (hS_bad hb)) i p q
      have hP_vert : P.IsVertContractive M := fun v x => hV_inf v x
      have hP_horiz : P.IsHorizContractive M := fun v x => hHstack_inf v x
      have hbound := hpair P hP_fin hP_vert hP_horiz
      rw [P.deg_diff_eq] at hbound
      -- Upper bound `deg_diff_eq` by `D * (∑ infWeight log ((1+ε) qArch) + ∑_{w ∈ S} finWeight log ((1+ε) qFin))`!
      have harch_ub : ∑ v : InfinitePlace K, -infWeight v * Real.log ‖(H_inf v).det * (G_inf v).det‖ ≤
          (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) + Real.log (1 + ε)) := by
        have hsum_le : ∑ v : InfinitePlace K, -infWeight v * Real.log ‖(H_inf v).det * (G_inf v).det‖ ≤
            ∑ v : InfinitePlace K, (D : ℝ) * (infWeight v * Real.log (qArch v M) + infWeight v * Real.log (1 + ε)) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h1_pos : 0 < ‖(H_inf v).det * (G_inf v).det‖ :=
            norm_pos_iff.mpr (mul_ne_zero (hH_inf v).ne_zero (hG_inf v).ne_zero)
          have hlog := Real.log_le_log (Real.rpow_pos_of_pos h1_pos _) (hdet_inf v)
          rw [Real.log_rpow h1_pos, Real.log_mul (by linarith) (qArch_pos hD1 hfull v).ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg hDpos.le (infWeight_nonneg v))
          have hL : (D : ℝ) * infWeight v * (-(1 : ℝ) / D * Real.log ‖(H_inf v).det * (G_inf v).det‖) =
              -infWeight v * Real.log ‖(H_inf v).det * (G_inf v).det‖ := by field_simp [hDpos.ne']
          linarith
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sum_infWeight_eq_one, one_mul] at hsum_le
        exact hsum_le
      have hfin_ub : ∑ w ∈ S, -finWeight K * Real.log (match P.finData w with
          | none => 1
          | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det)) ≤
          (D : ℝ) * ((∑ w ∈ S, finWeight K * Real.log (qFin w M)) + (S.card : ℝ) * finWeight K * Real.log (1 + ε)) := by
        have hsum_le : ∑ w ∈ S, -finWeight K * Real.log (match P.finData w with
            | none => 1
            | some ⟨e, G, H⟩ => e.absVal (H.1.det * G.1.det)) ≤
            ∑ w ∈ S, (D : ℝ) * (finWeight K * Real.log (qFin w M) + finWeight K * Real.log (1 + ε)) := by
          refine Finset.sum_le_sum fun w hw => ?_
          dsimp only [P]; rw [if_pos hw]
          have h1_pos : 0 < (e_fin w).absVal ((H_fin w).det * (G_fin w).det) :=
            (e_fin w).absVal.pos (mul_ne_zero (hH_fin w).ne_zero (hG_fin w).ne_zero)
          have hlog := Real.log_le_log (Real.rpow_pos_of_pos h1_pos _) (hdet_fin w).le
          rw [Real.log_rpow h1_pos, Real.log_mul (by linarith) (qFin_pos hD1 hfull w).ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg hDpos.le (finWeight_nonneg K))
          have hL : (D : ℝ) * finWeight K * (-(1 : ℝ) / D * Real.log ((e_fin w).absVal ((H_fin w).det * (G_fin w).det))) =
              -finWeight K * Real.log ((e_fin w).absVal ((H_fin w).det * (G_fin w).det)) := by field_simp [hDpos.ne']
          linarith
        have hR : ∑ w ∈ S, (D : ℝ) * (finWeight K * Real.log (qFin w M) + finWeight K * Real.log (1 + ε)) =
            (D : ℝ) * ((∑ w ∈ S, finWeight K * Real.log (qFin w M)) + (S.card : ℝ) * finWeight K * Real.log (1 + ε)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
        exact hsum_le.trans hR.le
      have htot := hbound.trans (add_le_add harch_ub hfin_ub)
      have hR : (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) + Real.log (1 + ε)) +
          (D : ℝ) * ((∑ w ∈ S, finWeight K * Real.log (qFin w M)) + (S.card : ℝ) * finWeight K * Real.log (1 + ε)) =
          (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
            ∑ w ∈ S, finWeight K * Real.log (qFin w M)) +
          (D : ℝ) * (1 + (S.card : ℝ) * finWeight K) * Real.log (1 + ε) := by ring
      linarith
    -- Send `ε → 0⁺`!
    by_contra hlt
    push Not at hlt
    set gap := B -
      (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
        ∑ w ∈ S, finWeight K * Real.log (qFin w M))
    have h2_pos : 0 < 1 + (S.card : ℝ) * finWeight K :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) (finWeight_nonneg K))
    have hM_pos : 0 < (D : ℝ) * (1 + (S.card : ℝ) * finWeight K) := mul_pos hDpos h2_pos
    let ε := Real.exp (gap / (2 * ((D : ℝ) * (1 + (S.card : ℝ) * finWeight K)))) - 1
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      have hpos : 0 < gap / (2 * ((D : ℝ) * (1 + (S.card : ℝ) * finWeight K))) :=
        div_pos (by dsimp only [gap]; linarith) (by linarith)
      linarith [Real.one_lt_exp_iff.mpr hpos]
    have h1 := hle_eps ε hε_pos
    have h1ε : 1 + ε = Real.exp (gap / (2 * ((D : ℝ) * (1 + (S.card : ℝ) * finWeight K)))) := by dsimp only [ε]; ring
    rw [h1ε, Real.log_exp] at h1
    have hsimp : (D : ℝ) * (1 + (S.card : ℝ) * finWeight K) *
        (gap / (2 * ((D : ℝ) * (1 + (S.card : ℝ) * finWeight K)))) = gap / 2 := by
      field_simp [hDpos.ne', h2_pos.ne']
    rw [hsimp] at h1
    dsimp only [gap] at h1
    linarith
  -- Pass to the limit over `S : Finset (FinitePlace K)` along `Filter.atTop`!
  unfold DB
  have hsum := summable_finWeight_log_qFin hD1 hfull
  have htend : Filter.Tendsto
      (fun S : Finset (FinitePlace K) =>
        (D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
          ∑ w ∈ S, finWeight K * Real.log (qFin w M)))
      Filter.atTop
      (nhds ((D : ℝ) * ((∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
        ∑' w : FinitePlace K, finWeight K * Real.log (qFin w M)))) :=
    (tendsto_const_nhds.add hsum.hasSum).const_mul (D : ℝ)
  refine ge_of_tendsto htend ?_
  rw [Filter.eventually_atTop]
  exact ⟨badEntryPlaces M, hpartial⟩

/-- **Theorem B (Strictly-Full Gap)**:
For every strictly full tuple `M : ι → M_D(K)` with `2 ≤ D`,
`(D / 2) * Real.log (1 + 1 / D) ≤ DB M`. -/
theorem strictlyFull_sharp_gap (hD : 2 ≤ D) {M : ι → Matrix (Fin D) (Fin D) K}
    (hstrict : IsStrictlyFull M) :
    ((D : ℝ) / 2) * Real.log (1 + 1 / (D : ℝ)) ≤ DB M :=
  DB_ge_of_balanced_pair_bound (by omega) hstrict.1 fun P hfin hvert hhoriz =>
    strictlyFull_pair_lower_bound hD hstrict P hfin hvert hhoriz

/-- Every finite place `w : FinitePlace K` admits an element `t : K` with `1 < w t`. -/
lemma exists_gt_one_of_finitePlace (w : FinitePlace K) : ∃ t : K, 1 < w t := by
  let v := FinitePlace.maximalIdeal w
  have hne : v.asIdeal ≠ ⊥ := v.ne_bot
  obtain ⟨a, ha_mem, ha_ne⟩ : ∃ a : 𝓞 K, a ∈ v.asIdeal ∧ a ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne
    rw [Submodule.eq_bot_iff]
    exact fun x hx => hall x hx
  have hlt1 : w (a : K) < 1 := by
    rw [← FinitePlace.norm_embedding_eq w (a : K)]
    exact (FinitePlace.norm_lt_one_iff_mem K v a).mpr ha_mem
  have haK_ne : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha_ne
  have hpos : 0 < w (a : K) := FinitePlace.pos_iff.mpr haK_ne
  refine ⟨(a : K)⁻¹, ?_⟩
  rw [map_inv₀]
  exact (one_lt_inv₀ hpos).mpr hlt1

/-- **Local upper bounds under Condition `(F)`**: if `SatisfiesF M` holds for a full tuple
`M : ι → Mat_D(K)` (`1 ≤ D`), there exists a nonzero scalar `c : K` such that
`qArch v M ≤ (v c)^(1/D)` for all `v | ∞` and `qFin w M ≤ (w c)^(1/D)` for all `w < ∞`. -/
theorem satisfiesF_local_ub (hD : 1 ≤ D) {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M)
    (hF : SatisfiesF M) :
    ∃ c : K, c ≠ 0 ∧
      (∀ v : InfinitePlace K, qArch v M ≤ (v c) ^ ((1 : ℝ) / D)) ∧
      (∀ w : FinitePlace K, qFin w M ≤ (w c) ^ ((1 : ℝ) / D)) := by
  classical
  obtain ⟨P, Q, hP, hQ, htri, hdiag_ex⟩ := hF
  let M' : ι → Matrix (Fin D) (Fin D) K := fun i => P * M i * Q
  have hM'_full : IsFull M' := isFull_mul_mul hP hQ hfull
  choose idx hidx_ne hidx_uniq using hdiag_ex
  have hdiag : ∀ i r, M' i r r ≠ 0 ↔ i = idx r := fun i r =>
    ⟨fun hne => hidx_uniq r i hne, fun heq => heq ▸ hidx_ne r⟩
  let d : Fin D → K := fun r => M' (idx r) r r
  have hd_ne : ∀ r : Fin D, d r ≠ 0 := fun r => hidx_ne r
  have hd_prod_ne : (∏ r : Fin D, d r) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => hd_ne r
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: At every infinite place `v`, `qArch v M' ≤ (v (∏ r, d r))^{1/D}`!
  have harch_ub : ∀ v : InfinitePlace K, qArch v M' ≤ (v (∏ r : Fin D, d r)) ^ ((1 : ℝ) / D) := by
    intro v
    have hprod_pos : 0 < v (∏ r : Fin D, d r) := infPlace_pos_of_ne_zero v hd_prod_ne
    -- Compute upper-triangular constant `C_v = ∑_i ∑_{p < q} ‖v.embedding (M' i p q / d q)‖^2`!
    let C_v : ℝ := ∑ i : ι, ∑ p : Fin D, ∑ q : Fin D,
      if p.1 < q.1 then ‖v.embedding (M' i p q) * (v.embedding (d q))⁻¹‖ ^ 2 else 0
    have hCv_nn : 0 ≤ C_v := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs; exact sq_nonneg _; exact le_rfl
    -- For every real `t ≥ 1`, test `H_t = diag(t^p)` and `G_t = diag(t^{-q} * d_q^{-1})`!
    have htest : ∀ t : ℝ, 1 ≤ t →
        qArch v M' ≤ Real.sqrt (1 + C_v / ((D : ℝ) * t ^ 2)) * (v (∏ r : Fin D, d r)) ^ ((1 : ℝ) / D) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht
      let H_t : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal fun p : Fin D => ((t ^ p.1 : ℝ) : ℂ)
      let G_t : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal fun q : Fin D =>
        (((t ^ q.1 : ℝ)⁻¹ : ℝ) : ℂ) * (v.embedding (d q))⁻¹
      have hHt_unit : IsUnit H_t.det := by
        rw [Matrix.det_diagonal]
        exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p _ =>
          Complex.ofReal_ne_zero.mpr (pow_pos ht_pos p.1).ne')
      have hGt_unit : IsUnit G_t.det := by
        rw [Matrix.det_diagonal]
        refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q _ => mul_ne_zero ?_ ?_)
        · exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_pos ht_pos q.1).ne')
        · exact inv_ne_zero ((map_ne_zero_iff v.embedding v.embedding.injective).mpr (hd_ne q))
      have hdet_HG : ‖H_t.det * G_t.det‖ = (v (∏ r : Fin D, d r))⁻¹ := by
        rw [Matrix.det_diagonal, Matrix.det_diagonal, ← Finset.prod_mul_distrib]
        have hprod : ∏ r : Fin D, ((t ^ r.1 : ℝ) : ℂ) * ((((t ^ r.1 : ℝ)⁻¹ : ℝ) : ℂ) * (v.embedding (d r))⁻¹) =
            (v.embedding (∏ r : Fin D, d r))⁻¹ := by
          rw [map_prod, ← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos ht_pos r.1).ne',
              Complex.ofReal_one, one_mul]
        rw [hprod, norm_inv, InfinitePlace.norm_embedding_eq]
      have hfrob_sum : ∑ i : ι, frobNormSq (H_t * (M' i).map v.embedding * G_t) ≤ (D : ℝ) + C_v / t ^ 2 := by
        -- Compute entry `(p, q)` of `H_t * M'_i * G_t`!
        have hent : ∀ i p q, (H_t * (M' i).map v.embedding * G_t) p q =
            ((t ^ p.1 * (t ^ q.1)⁻¹ : ℝ) : ℂ) * (v.embedding (M' i p q) * (v.embedding (d q))⁻¹) := fun i p q => by
          simp only [H_t, G_t, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply,
            Complex.ofReal_mul]
          ring
        -- Split `∑ i, ∑ p, ∑ q` into diagonal `p = q` (sums to `D`!) and off-diagonal `p < q` (sums to `≤ C_v / t^2`)!
        have hsplit_all : ∑ i : ι, frobNormSq (H_t * (M' i).map v.embedding * G_t) =
            (∑ p : Fin D, ∑ i : ι, ‖(H_t * (M' i).map v.embedding * G_t) p p‖ ^ 2) +
            ∑ i : ι, ∑ p : Fin D, ∑ q : Fin D,
              if p.1 < q.1 then ‖(H_t * (M' i).map v.embedding * G_t) p q‖ ^ 2 else 0 := by
          unfold frobNormSq
          have hdiag_swap : ∑ p : Fin D, ∑ i : ι, ‖(H_t * (M' i).map v.embedding * G_t) p p‖ ^ 2 =
              ∑ i : ι, ∑ p : Fin D, ∑ q : Fin D,
                if p = q then ‖(H_t * (M' i).map v.embedding * G_t) p q‖ ^ 2 else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by simp
          rw [hdiag_swap, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => ?_
          rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
          · have hne : p ≠ q := fun h => by subst h; exact lt_irrefl _ hlt
            simp [hlt, hne]
          · have hpeq : p = q := Fin.ext heq
            subst hpeq; simp
          · have hne : p ≠ q := fun h => by subst h; exact lt_irrefl _ hgt
            have hnlt : ¬ p.1 < q.1 := not_lt.mpr hgt.le
            simp only [hne, hnlt, ↓reduceIte, add_zero]
            rw [hent i p q]
            dsimp only [M']
            rw [htri i p q (Fin.lt_def.mpr hgt), map_zero, zero_mul, mul_zero, norm_zero, zero_pow (by norm_num)]
        have hdiag_val : ∑ p : Fin D, ∑ i : ι, ‖(H_t * (M' i).map v.embedding * G_t) p p‖ ^ 2 = (D : ℝ) := by
          calc ∑ p : Fin D, ∑ i : ι, ‖(H_t * (M' i).map v.embedding * G_t) p p‖ ^ 2
              = ∑ p : Fin D, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_eq_single (idx p)]
                · rw [hent (idx p) p p, mul_inv_cancel₀ (pow_pos ht_pos p.1).ne', Complex.ofReal_one, one_mul]
                  dsimp only [d]
                  rw [mul_inv_cancel₀ ((map_ne_zero_iff v.embedding v.embedding.injective).mpr (hd_ne p)),
                      norm_one, one_pow]
                · intro i _ hne
                  have h0 : M' i p p = 0 := by
                    by_contra hne0; exact hne ((hdiag i p).mp hne0)
                  rw [hent i p p, h0, map_zero, zero_mul, mul_zero, norm_zero, zero_pow (by norm_num)]
                · intro h; exact absurd (Finset.mem_univ _) h
            _ = (D : ℝ) := by simp
        have hoff_le : ∑ i : ι, ∑ p : Fin D, ∑ q : Fin D,
              (if p.1 < q.1 then ‖(H_t * (M' i).map v.embedding * G_t) p q‖ ^ 2 else 0) ≤ C_v / t ^ 2 := by
          dsimp only [C_v]
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun p _ => ?_
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun q _ => ?_
          split_ifs with hpq
          · rw [hent i p q, norm_mul, mul_pow, Complex.norm_real,
                Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht_pos.le _) (inv_nonneg.mpr (pow_nonneg ht_pos.le _)))]
            have hpow_le : t ^ p.1 * (t ^ q.1)⁻¹ ≤ t⁻¹ := by
              have hdiff : q.1 = p.1 + (q.1 - p.1) := by omega
              have hge1 : 1 ≤ q.1 - p.1 := by omega
              have ht_pow : t ≤ t ^ (q.1 - p.1) := by
                calc t = t ^ 1 := (pow_one t).symm
                  _ ≤ t ^ (q.1 - p.1) := pow_le_pow_right₀ ht hge1
              rw [hdiff, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos ht_pos p.1).ne', one_mul]
              exact (inv_le_inv₀ (pow_pos ht_pos _) ht_pos).mpr ht_pow
            have hsq_le : (t ^ p.1 * (t ^ q.1)⁻¹) ^ 2 ≤ (t ^ 2)⁻¹ :=
              calc (t ^ p.1 * (t ^ q.1)⁻¹) ^ 2
                  ≤ (t⁻¹) ^ 2 := pow_le_pow_left₀
                    (mul_nonneg (pow_nonneg ht_pos.le _) (inv_nonneg.mpr (pow_nonneg ht_pos.le _))) hpow_le 2
                _ = (t ^ 2)⁻¹ := inv_pow t 2
            rw [div_eq_mul_inv, mul_comm _ (t ^ 2)⁻¹]
            exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
          · simp
        linarith
      have hle := qArch_le v M' hHt_unit hGt_unit
      unfold archObj at hle
      rw [hdet_HG, Real.inv_rpow hprod_pos.le, neg_div, Real.rpow_neg hprod_pos.le, inv_inv] at hle
      have hrt : Real.sqrt ((∑ i : ι, frobNormSq (H_t * (M' i).map v.embedding * G_t)) / (D : ℝ)) ≤
          Real.sqrt (1 + C_v / ((D : ℝ) * t ^ 2)) := by
        apply Real.sqrt_le_sqrt
        have : ((D : ℝ) + C_v / t ^ 2) / (D : ℝ) = 1 + C_v / ((D : ℝ) * t ^ 2) := by
          field_simp [hDpos.ne', (pow_pos ht_pos 2).ne']
        rw [← this]
        exact div_le_div_of_nonneg_right hfrob_sum hDpos.le
      exact hle.trans (mul_le_mul_of_nonneg_right hrt (Real.rpow_nonneg hprod_pos.le _))
    -- Send `t → ∞`!
    by_contra hgt; push Not at hgt
    set q0 := (v (∏ r : Fin D, d r)) ^ ((1 : ℝ) / D)
    have hq0_pos : 0 < q0 := Real.rpow_pos_of_pos hprod_pos _
    have hrat : 1 < (qArch v M' / q0) ^ 2 := by
      have h1 : 1 < qArch v M' / q0 := (one_lt_div hq0_pos).mpr hgt
      nlinarith
    let t := max 1 (Real.sqrt (2 * C_v / ((D : ℝ) * ((qArch v M' / q0) ^ 2 - 1))))
    have ht1 : 1 ≤ t := le_max_left _ _
    have h1 := htest t ht1
    have hsq_le : (qArch v M' / q0) ^ 2 ≤ 1 + C_v / ((D : ℝ) * t ^ 2) := by
      have hdiv : qArch v M' / q0 ≤ Real.sqrt (1 + C_v / ((D : ℝ) * t ^ 2)) :=
        (div_le_iff₀ hq0_pos).mpr h1
      have hsq := pow_le_pow_left₀ (div_nonneg (qArch_pos hD hM'_full v).le hq0_pos.le) hdiv 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    by_cases hC0 : C_v = 0
    · rw [hC0, zero_div, add_zero] at hsq_le; linarith
    · have hCpos : 0 < C_v := lt_of_le_of_ne hCv_nn (Ne.symm hC0)
      have ht_sq : 2 * C_v / ((D : ℝ) * ((qArch v M' / q0) ^ 2 - 1)) ≤ t ^ 2 := by
        have harg_nn : 0 ≤ 2 * C_v / ((D : ℝ) * ((qArch v M' / q0) ^ 2 - 1)) := by
          have : 0 < (qArch v M' / q0) ^ 2 - 1 := by linarith
          positivity
        calc 2 * C_v / ((D : ℝ) * ((qArch v M' / q0) ^ 2 - 1))
            = (Real.sqrt (2 * C_v / ((D : ℝ) * ((qArch v M' / q0) ^ 2 - 1)))) ^ 2 := (Real.sq_sqrt harg_nn).symm
          _ ≤ t ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
      have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht1
      have hden_pos : 0 < (D : ℝ) * t ^ 2 := by positivity
      have hfrac_lt : C_v / ((D : ℝ) * t ^ 2) < (qArch v M' / q0) ^ 2 - 1 := by
        rw [div_lt_iff₀ hden_pos]
        have hmul := mul_le_mul_of_nonneg_left ht_sq (show 0 ≤ (D : ℝ) * ((qArch v M' / q0) ^ 2 - 1) by nlinarith)
        rw [mul_div_cancel₀ _ (by nlinarith : (D : ℝ) * ((qArch v M' / q0) ^ 2 - 1) ≠ 0)] at hmul
        nlinarith
      linarith
  -- Step 2: At every finite place `w`, `qFin w M' ≤ (w (∏ r, d r))^{1/D}`!
  have hfin_ub : ∀ w : FinitePlace K, qFin w M' ≤ (w (∏ r : Fin D, d r)) ^ ((1 : ℝ) / D) := by
    intro w
    obtain ⟨π, hπ⟩ := exists_gt_one_of_finitePlace w
    have hπ_ne : π ≠ 0 := fun h0 => by rw [h0, map_zero] at hπ; linarith
    -- Pick `N : ℕ` so that `(w π)^N ≥ max_{i,p,q} w (M' i p q / d q)`!
    let B_w : ℝ := max 1 (tupleMaxEntry w.val (fun i p q => M' i p q * (d q)⁻¹))
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B_w hπ
    let t : K := π ^ N
    have ht_ge : B_w ≤ w t := by
      dsimp only [t]; rw [map_pow]; exact hN.le
    have ht_ne : t ≠ 0 := pow_ne_zero N hπ_ne
    have ht_ge1 : 1 ≤ w t := le_trans (le_max_left _ _) ht_ge
    let H_N : Matrix (Fin D) (Fin D) K := Matrix.diagonal fun p : Fin D => t ^ p.1
    let G_N : Matrix (Fin D) (Fin D) K := Matrix.diagonal fun q : Fin D => (t ^ q.1)⁻¹ * (d q)⁻¹
    have hHN_unit : IsUnit H_N.det := by
      rw [Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero p.1 ht_ne)
    have hGN_unit : IsUnit G_N.det := by
      rw [Matrix.det_diagonal]
      exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q _ =>
        mul_ne_zero (inv_ne_zero (pow_ne_zero q.1 ht_ne)) (inv_ne_zero (hd_ne q)))
    have hdet_HG : w (H_N.det * G_N.det) = (w (∏ r : Fin D, d r))⁻¹ := by
      rw [Matrix.det_diagonal, Matrix.det_diagonal, ← Finset.prod_mul_distrib]
      have hprod : ∏ r : Fin D, t ^ r.1 * ((t ^ r.1)⁻¹ * (d r)⁻¹) = (∏ r : Fin D, d r)⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero r.1 ht_ne), one_mul]
      rw [hprod, map_inv₀]
    have hent_le1 : ∀ i p q, w ((H_N * M' i * G_N) p q) ≤ 1 := by
      intro i p q
      have hent : (H_N * M' i * G_N) p q = (t ^ p.1 * (t ^ q.1)⁻¹) * (M' i p q * (d q)⁻¹) := by
        simp only [H_N, G_N, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
      rw [hent, map_mul]
      rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
      · have hdiff : q.1 = p.1 + (q.1 - p.1) := by omega
        have hge1 : 1 ≤ q.1 - p.1 := by omega
        have hpow_le : w (t ^ p.1 * (t ^ q.1)⁻¹) ≤ (w t)⁻¹ := by
          rw [hdiff, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero p.1 ht_ne),
              one_mul, map_inv₀, map_pow]
          have hwt_pos : 0 < w t := lt_of_lt_of_le one_pos ht_ge1
          exact (inv_le_inv₀ (pow_pos hwt_pos _) hwt_pos).mpr (by
            calc w t = (w t) ^ 1 := (pow_one _).symm
              _ ≤ (w t) ^ (q.1 - p.1) := pow_le_pow_right₀ ht_ge1 hge1)
        have hval_le : w (M' i p q * (d q)⁻¹) ≤ w t := by
          exact (entry_le_tupleMaxEntry w.val (fun j r c => M' j r c * (d c)⁻¹) i p q).trans
            ((le_max_right _ _).trans ht_ge)
        calc w (t ^ p.1 * (t ^ q.1)⁻¹) * w (M' i p q * (d q)⁻¹)
            ≤ (w t)⁻¹ * w t := mul_le_mul hpow_le hval_le (w.val.nonneg _) (inv_nonneg.mpr (by linarith))
          _ = 1 := inv_mul_cancel₀ (by linarith)
      · have hpeq : p = q := Fin.ext heq
        subst hpeq
        rw [mul_inv_cancel₀ (pow_ne_zero p.1 ht_ne), map_one, one_mul]
        by_cases hi : i = idx p
        · subst hi; dsimp only [d]; rw [mul_inv_cancel₀ (hd_ne p), map_one]
        · have h0 : M' i p p = 0 := by by_contra hne0; exact hi ((hdiag i p).mp hne0)
          rw [h0, zero_mul, map_zero]; exact zero_le_one
      · dsimp only [M']; rw [htri i p q (Fin.lt_def.mpr hgt), zero_mul, map_zero, mul_zero]; exact zero_le_one
    have hle := qFin_le w M' (NonArchExt.trivial K w) hHN_unit hGN_unit
    unfold finObj at hle
    have hmax_le : tupleMaxEntry w.val (fun i => H_N * (M' i).map (RingHom.id K) * G_N) ≤ 1 := by
      rw [tupleMaxEntry_le_iff _ _ zero_le_one]
      intro i p q
      have hM : (M' i).map (RingHom.id K) = M' i := by ext r c; simp
      change w ((H_N * (M' i).map (RingHom.id K) * G_N) p q) ≤ 1
      rw [hM]
      exact hent_le1 i p q
    have hprod_pos : 0 < w (∏ r : Fin D, d r) := FinitePlace.pos_iff.mpr hd_prod_ne
    have hdet_rpow : (w (H_N.det * G_N.det)) ^ (-(1 : ℝ) / D) = (w (∏ r : Fin D, d r)) ^ ((1 : ℝ) / D) := by
      rw [hdet_HG, Real.inv_rpow hprod_pos.le, neg_div, Real.rpow_neg hprod_pos.le, inv_inv]
    calc qFin w M' ≤ tupleMaxEntry w.val (fun i => H_N * (M' i).map (RingHom.id K) * G_N) *
            (w (H_N.det * G_N.det)) ^ (-(1 : ℝ) / D) := hle
      _ ≤ 1 * (w (∏ r : Fin D, d r)) ^ ((1 : ℝ) / D) := by
          rw [hdet_rpow]; exact mul_le_mul_of_nonneg_right hmax_le (Real.rpow_nonneg hprod_pos.le _)
      _ = (w (∏ r : Fin D, d r)) ^ ((1 : ℝ) / D) := one_mul _
  -- Step 3: Divide by `|P.det * Q.det|^{1/D}` via `qArch_mul_mul` and `qFin_mul_mul`!
  let c : K := (∏ r : Fin D, d r) * (P.det * Q.det)⁻¹
  have hPQ_ne : P.det * Q.det ≠ 0 := mul_ne_zero hP.ne_zero hQ.ne_zero
  have hc_ne : c ≠ 0 := mul_ne_zero hd_prod_ne (inv_ne_zero hPQ_ne)
  have hmul_c : c * (P.det * Q.det) = ∏ r : Fin D, d r := by
    dsimp only [c]; rw [mul_assoc, inv_mul_cancel₀ hPQ_ne, mul_one]
  refine ⟨c, hc_ne, fun v => ?_, fun w => ?_⟩
  · have hmul := qArch_mul_mul v M hP hQ
    change qArch v M' = qArch v M * (v (P.det * Q.det)) ^ ((1 : ℝ) / D) at hmul
    have hv_pos : 0 < v (P.det * Q.det) := infPlace_pos_of_ne_zero v hPQ_ne
    have hpow_pos : 0 < (v (P.det * Q.det)) ^ ((1 : ℝ) / D) := Real.rpow_pos_of_pos hv_pos _
    have hvc : (v c) ^ ((1 : ℝ) / D) * (v (P.det * Q.det)) ^ ((1 : ℝ) / D) =
        (v (∏ r : Fin D, d r)) ^ ((1 : ℝ) / D) := by
      rw [← Real.mul_rpow (infPlace_pos_of_ne_zero v hc_ne).le hv_pos.le, ← map_mul, hmul_c]
    exact le_of_mul_le_mul_right ((hmul ▸ harch_ub v).trans_eq hvc.symm) hpow_pos
  · have hmul := qFin_mul_mul w M hP hQ
    change qFin w M' = qFin w M * (w (P.det * Q.det)) ^ ((1 : ℝ) / D) at hmul
    have hw_pos : 0 < w (P.det * Q.det) := FinitePlace.pos_iff.mpr hPQ_ne
    have hpow_pos : 0 < (w (P.det * Q.det)) ^ ((1 : ℝ) / D) := Real.rpow_pos_of_pos hw_pos _
    have hwc : (w c) ^ ((1 : ℝ) / D) * (w (P.det * Q.det)) ^ ((1 : ℝ) / D) =
        (w (∏ r : Fin D, d r)) ^ ((1 : ℝ) / D) := by
      rw [← Real.mul_rpow (FinitePlace.pos_iff.mpr hc_ne).le hw_pos.le, ← map_mul, hmul_c]
    exact le_of_mul_le_mul_right ((hmul ▸ hfin_ub w).trans_eq hwc.symm) hpow_pos

/-- **Condition `(F)` implies `DB M = 0`** (for every full `M` with `1 ≤ D`)! -/
theorem satisfiesF_imp_DB_zero (hD : 1 ≤ D) {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M)
    (hF : SatisfiesF M) : DB M = 0 := by
  classical
  apply le_antisymm _ (DB_nonneg hD hfull)
  obtain ⟨c, hc_ne, harch_ub, hfin_ub⟩ := satisfiesF_local_ub hD hfull hF
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold DB
  have harch_sum : ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M) ≤
      (1 / (D : ℝ)) * ∑ v : InfinitePlace K, infWeight v * Real.log (v c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hpos := infPlace_pos_of_ne_zero v hc_ne
    have hlog := Real.log_le_log (qArch_pos hD hfull v) (harch_ub v)
    rw [Real.log_rpow hpos] at hlog
    have := mul_le_mul_of_nonneg_left hlog (infWeight_nonneg v)
    linarith
  have hfin_supp : (Function.support fun w : FinitePlace K => (1 / (D : ℝ)) * (finWeight K * Real.log (w c))).Finite := by
    refine (FinitePlace.hasFiniteMulSupport hc_ne).subset fun w hw => ?_
    rw [Function.mem_support] at hw
    exact fun h1 => hw (by dsimp only at h1; rw [h1, Real.log_one, mul_zero, mul_zero])
  have hfin_sum_ub : Summable (fun w : FinitePlace K => (1 / (D : ℝ)) * (finWeight K * Real.log (w c))) :=
    summable_of_ne_finset_zero (s := hfin_supp.toFinset) fun w hw => by
      by_contra hne; exact hw (hfin_supp.mem_toFinset.mpr hne)
  have hfin_sum : ∑' w : FinitePlace K, finWeight K * Real.log (qFin w M) ≤
      (1 / (D : ℝ)) * ∑ᶠ w : FinitePlace K, finWeight K * Real.log (w c) := by
    have hle := (summable_finWeight_log_qFin hD hfull).tsum_le_tsum (fun w => by
      have hpos : 0 < w c := FinitePlace.pos_iff.mpr hc_ne
      have hlog := Real.log_le_log (qFin_pos hD hfull w) (hfin_ub w)
      rw [Real.log_rpow hpos] at hlog
      have := mul_le_mul_of_nonneg_left hlog (finWeight_nonneg K)
      linarith) hfin_sum_ub
    have hmul_tsum : (∑' w : FinitePlace K, (1 / (D : ℝ)) * (finWeight K * Real.log (w c))) =
        (1 / (D : ℝ)) * ∑' w : FinitePlace K, finWeight K * Real.log (w c) := tsum_mul_left
    have htsum_eq : ∑' w : FinitePlace K, finWeight K * Real.log (w c) =
        ∑ᶠ w : FinitePlace K, finWeight K * Real.log (w c) := by
      refine tsum_eq_finsum ?_
      refine (FinitePlace.hasFiniteMulSupport hc_ne).subset fun w hw => ?_
      rw [Function.mem_support] at hw; exact fun h1 => hw (by dsimp only at h1; rw [h1, Real.log_one, mul_zero])
    rwa [hmul_tsum, htsum_eq] at hle
  have hpf := log_product_formula hc_ne
  have hsum_le0 : (∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M)) +
      ∑' w : FinitePlace K, finWeight K * Real.log (qFin w M) ≤ 0 := by
    have : (1 / (D : ℝ)) * (∑ v : InfinitePlace K, infWeight v * Real.log (v c)) +
        (1 / (D : ℝ)) * (∑ᶠ w : FinitePlace K, finWeight K * Real.log (w c)) = 0 := by
      rw [← mul_add, hpf, mul_zero]
    linarith
  exact mul_nonpos_of_nonneg_of_nonpos hDpos.le hsum_le0

/-- **Dimension-1 Lower Bound**: if `D = 1` and `M` has two distinct nonzero slices `i₁ ≠ i₂`,
then `(Real.log 2) / 2 ≤ DB M`! -/
theorem DB_dim_one_ge_half_log_two {M : ι → Matrix (Fin 1) (Fin 1) K}
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (ha₁ : M i₁ 0 0 ≠ 0) (ha₂ : M i₂ 0 0 ≠ 0) :
    (Real.log 2) / 2 ≤ DB M := by
  classical
  set a₁ := M i₁ 0 0
  set a₂ := M i₂ 0 0
  have hfull : IsFull M := by
    intro U
    by_cases hU0 : U = ⊥
    · rw [hU0, finrank_bot]; exact Nat.zero_le _
    · have hU_dim1 : Module.finrank K U = 1 := by
        have hle : Module.finrank K U ≤ 1 := by
          have := Submodule.finrank_le U; rwa [Module.finrank_pi, Fintype.card_fin] at this
        have hpos : 0 < Module.finrank K U := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hU0)
        omega
      have hU_top : U = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, Fintype.card_fin]; exact hU_dim1)
      rw [hU_top]
      have hM₁_surj : LinearMap.range (Matrix.toLin' (M i₁)) = ⊤ := by
        ext v; simp only [LinearMap.mem_range, Submodule.mem_top, iff_true]
        refine ⟨fun _ => a₁⁻¹ * v 0, ?_⟩
        ext p; fin_cases p
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
        change a₁ * (a₁⁻¹ * v 0) = v 0
        rw [← mul_assoc, mul_inv_cancel₀ ha₁, one_mul]
      have htop_le : (⊤ : Submodule K (Fin 1 → K)) ≤ imageSpan M ⊤ :=
        calc (⊤ : Submodule K (Fin 1 → K)) = Submodule.map (Matrix.toLin' (M i₁)) ⊤ := by
              rw [Submodule.map_top, hM₁_surj]
          _ ≤ imageSpan M ⊤ := le_iSup (fun i => Submodule.map (Matrix.toLin' (M i)) ⊤) i₁
      exact Submodule.finrank_mono htop_le
  -- At every infinite place `v`: `qArch v M ≥ √2 * (v a₁)^{1/2} * (v a₂)^{1/2}`!
  have harch_lb : ∀ v : InfinitePlace K,
      Real.sqrt 2 * Real.sqrt (v a₁ * v a₂) ≤ qArch v M := by
    intro v
    refine (le_qArch_iff v M _).mpr fun H G hH hG => ?_
    unfold archObj
    have hdet : ‖H.det * G.det‖ = ‖H 0 0 * G 0 0‖ := by simp [Matrix.det_fin_one]
    have hHG_pos : 0 < ‖H 0 0 * G 0 0‖ := by
      rw [← hdet]; exact norm_pos_iff.mpr (mul_ne_zero hH.ne_zero hG.ne_zero)
    have hpow : ‖H.det * G.det‖ ^ (-(1 : ℝ) / (1 : ℕ)) = ‖H 0 0 * G 0 0‖⁻¹ := by
      rw [hdet, Nat.cast_one, div_one, Real.rpow_neg_one]
    have hfrob_i : ∀ i : ι, frobNormSq (H * (M i).map v.embedding * G) =
        ‖H 0 0 * G 0 0‖ ^ 2 * (v (M i 0 0)) ^ 2 := fun i => by
      unfold frobNormSq
      simp only [Fin.sum_univ_one, Matrix.mul_apply, Matrix.map_apply]
      have : H 0 0 * v.embedding (M i 0 0) * G 0 0 = (H 0 0 * G 0 0) * v.embedding (M i 0 0) := by ring
      rw [this, norm_mul, mul_pow, InfinitePlace.norm_embedding_eq]
    have hsum_ge : ‖H 0 0 * G 0 0‖ ^ 2 * ((v a₁) ^ 2 + (v a₂) ^ 2) ≤
        ∑ i : ι, frobNormSq (H * (M i).map v.embedding * G) := by
      have hpair : frobNormSq (H * (M i₁).map v.embedding * G) + frobNormSq (H * (M i₂).map v.embedding * G) ≤
          ∑ i : ι, frobNormSq (H * (M i).map v.embedding * G) := by
        have hsub : ({i₁, i₂} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i => frobNormSq (H * (M i).map v.embedding * G)) hsub fun i _ _ => frobNormSq_nonneg _
        rwa [Finset.sum_pair hne] at h1
      rw [hfrob_i i₁, hfrob_i i₂] at hpair
      linarith
    have hamgm : 2 * (v a₁ * v a₂) ≤ (v a₁) ^ 2 + (v a₂) ^ 2 := by nlinarith [sq_nonneg (v a₁ - v a₂)]
    have htot : ‖H 0 0 * G 0 0‖ ^ 2 * (2 * (v a₁ * v a₂)) ≤
        (∑ i : ι, frobNormSq (H * (M i).map v.embedding * G)) / ((1 : ℕ) : ℝ) := by
      simp only [Nat.cast_one, div_one]
      exact (mul_le_mul_of_nonneg_left hamgm (sq_nonneg _)).trans hsum_ge
    rw [hpow]
    have hrt := Real.sqrt_le_sqrt htot
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hHG_pos.le,
        Real.sqrt_mul (by norm_num)] at hrt
    have hmul := mul_le_mul_of_nonneg_right hrt (inv_nonneg.mpr hHG_pos.le)
    have hsimp : ‖H 0 0 * G 0 0‖ * (Real.sqrt 2 * Real.sqrt (v a₁ * v a₂)) * ‖H 0 0 * G 0 0‖⁻¹ =
        Real.sqrt 2 * Real.sqrt (v a₁ * v a₂) := by field_simp [hHG_pos.ne']
    rwa [hsimp] at hmul
  -- At every finite place `w`: `qFin w M ≥ (w a₁)^{1/2} * (w a₂)^{1/2}`!
  have hfin_lb : ∀ w : FinitePlace K, Real.sqrt (w a₁ * w a₂) ≤ qFin w M := by
    intro w
    refine (le_qFin_iff w M _).mpr fun e H G hH hG => ?_
    unfold finObj
    have hdet : e.absVal (H.det * G.det) = e.absVal (H 0 0 * G 0 0) := by simp [Matrix.det_fin_one]
    have hHG_pos : 0 < e.absVal (H 0 0 * G 0 0) := by
      rw [← hdet]; exact e.absVal.pos (mul_ne_zero hH.ne_zero hG.ne_zero)
    have hpow : (e.absVal (H.det * G.det)) ^ (-(1 : ℝ) / (1 : ℕ)) = (e.absVal (H 0 0 * G 0 0))⁻¹ := by
      rw [hdet, Nat.cast_one, div_one, Real.rpow_neg_one]
    have hent_i : ∀ i : ι, e.absVal ((H * (M i).map e.emb * G) 0 0) =
        e.absVal (H 0 0 * G 0 0) * w (M i 0 0) := fun i => by
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply]
      have : H 0 0 * e.emb (M i 0 0) * G 0 0 = (H 0 0 * G 0 0) * e.emb (M i 0 0) := by ring
      rw [this, map_mul, e.extends_v]
    have hle1 : e.absVal (H 0 0 * G 0 0) * w a₁ ≤ tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G) := by
      rw [← hent_i i₁]; exact entry_le_tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G) i₁ 0 0
    have hle2 : e.absVal (H 0 0 * G 0 0) * w a₂ ≤ tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G) := by
      rw [← hent_i i₂]; exact entry_le_tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G) i₂ 0 0
    have hmax : e.absVal (H 0 0 * G 0 0) * Real.sqrt (w a₁ * w a₂) ≤
        tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G) := by
      have hrt : Real.sqrt (w a₁ * w a₂) ≤ max (w a₁) (w a₂) := by
        have hw1 : 0 ≤ w a₁ := w.val.nonneg a₁
        have hw2 : 0 ≤ w a₂ := w.val.nonneg a₂
        have hmax_nn : 0 ≤ max (w a₁) (w a₂) := le_trans hw1 (le_max_left _ _)
        have hsq : w a₁ * w a₂ ≤ (max (w a₁) (w a₂)) ^ 2 := by
          rw [sq]; exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hw2 hmax_nn
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq hmax_nn] at this
      calc e.absVal (H 0 0 * G 0 0) * Real.sqrt (w a₁ * w a₂)
          ≤ e.absVal (H 0 0 * G 0 0) * max (w a₁) (w a₂) := mul_le_mul_of_nonneg_left hrt hHG_pos.le
        _ = max (e.absVal (H 0 0 * G 0 0) * w a₁) (e.absVal (H 0 0 * G 0 0) * w a₂) :=
            mul_max_of_nonneg _ _ hHG_pos.le
        _ ≤ tupleMaxEntry e.absVal (fun i => H * (M i).map e.emb * G) := max_le hle1 hle2
    rw [hpow]
    have hmul := mul_le_mul_of_nonneg_right hmax (inv_nonneg.mpr hHG_pos.le)
    have hsimp : e.absVal (H 0 0 * G 0 0) * Real.sqrt (w a₁ * w a₂) * (e.absVal (H 0 0 * G 0 0))⁻¹ =
        Real.sqrt (w a₁ * w a₂) := by field_simp [hHG_pos.ne']
    rwa [hsimp] at hmul
  -- Sum over all infinite and finite places and apply `log_product_formula` to `a₁ * a₂ ≠ 0`!
  unfold DB
  simp only [Nat.cast_one, one_mul]
  have ha12_ne : a₁ * a₂ ≠ 0 := mul_ne_zero ha₁ ha₂
  have harch_sum : (Real.log 2) / 2 + (1 / 2 : ℝ) * ∑ v : InfinitePlace K, infWeight v * Real.log (v (a₁ * a₂)) ≤
      ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M) := by
    have h1 : ∑ v : InfinitePlace K, infWeight v * ((Real.log 2) / 2 + (1 / 2 : ℝ) * Real.log (v (a₁ * a₂))) ≤
        ∑ v : InfinitePlace K, infWeight v * Real.log (qArch v M) := by
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (infWeight_nonneg v)
      have hpos := infPlace_pos_of_ne_zero v ha12_ne
      have hlog := Real.log_le_log (mul_pos (Real.sqrt_pos.mpr two_pos) (Real.sqrt_pos.mpr (by rw [← map_mul]; exact hpos))) (harch_lb v)
      rw [Real.log_mul (Real.sqrt_pos.mpr two_pos).ne' (Real.sqrt_pos.mpr (by rw [← map_mul]; exact hpos)).ne',
          Real.log_sqrt zero_le_two, Real.log_sqrt (by rw [← map_mul]; exact hpos.le), ← map_mul] at hlog
      linarith
    have hL : ∑ v : InfinitePlace K, infWeight v * ((Real.log 2) / 2 + (1 / 2 : ℝ) * Real.log (v (a₁ * a₂))) =
        (Real.log 2) / 2 + (1 / 2 : ℝ) * ∑ v : InfinitePlace K, infWeight v * Real.log (v (a₁ * a₂)) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_infWeight_eq_one, one_mul]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    rwa [hL] at h1
  have hfin_supp : (Function.support fun w : FinitePlace K => (1 / 2 : ℝ) * (finWeight K * Real.log (w (a₁ * a₂)))).Finite := by
    refine (FinitePlace.hasFiniteMulSupport ha12_ne).subset fun w hw => ?_
    rw [Function.mem_support] at hw; exact fun h1 => hw (by dsimp only at h1; rw [h1, Real.log_one, mul_zero, mul_zero])
  have hfin_sum_lb : Summable (fun w : FinitePlace K => (1 / 2 : ℝ) * (finWeight K * Real.log (w (a₁ * a₂)))) :=
    summable_of_ne_finset_zero (s := hfin_supp.toFinset) fun w hw => by
      by_contra hne; exact hw (hfin_supp.mem_toFinset.mpr hne)
  have hfin_sum : (1 / 2 : ℝ) * ∑ᶠ w : FinitePlace K, finWeight K * Real.log (w (a₁ * a₂)) ≤
      ∑' w : FinitePlace K, finWeight K * Real.log (qFin w M) := by
    have hle := hfin_sum_lb.tsum_le_tsum (fun w => by
      have hpos : 0 < w (a₁ * a₂) := FinitePlace.pos_iff.mpr ha12_ne
      have hlog := Real.log_le_log (Real.sqrt_pos.mpr (by rw [← map_mul]; exact hpos)) (hfin_lb w)
      rw [Real.log_sqrt (by rw [← map_mul]; exact hpos.le), ← map_mul] at hlog
      have := mul_le_mul_of_nonneg_left hlog (finWeight_nonneg K)
      linarith) (summable_finWeight_log_qFin le_rfl hfull)
    rw [tsum_mul_left] at hle
    have htsum_eq : ∑' w : FinitePlace K, finWeight K * Real.log (w (a₁ * a₂)) =
        ∑ᶠ w : FinitePlace K, finWeight K * Real.log (w (a₁ * a₂)) := by
      refine tsum_eq_finsum ?_
      refine (FinitePlace.hasFiniteMulSupport ha12_ne).subset fun w hw => ?_
      rw [Function.mem_support] at hw; exact fun h1 => hw (by dsimp only at h1; rw [h1, Real.log_one, mul_zero])
    rwa [htsum_eq] at hle
  have hpf := log_product_formula ha12_ne
  linarith

/-- **Theorem A (Sharp Unconditional Adelic Operator-Capacity Gap)**:
For every number field `K`, every dimension `D ≥ 1`, and every full tuple `M : ι → M_D(K)`:
1. `DB M = 0 ↔ SatisfiesF M`,
2. `¬ SatisfiesF M → (Real.log 2) / 2 ≤ DB M`! -/
theorem sharp_operator_capacity_gap {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M) :
    (DB M = 0 ↔ SatisfiesF M) ∧ (¬ SatisfiesF M → (Real.log 2) / 2 ≤ DB M) := by
  -- First prove the gap implication `¬ SatisfiesF M → (Real.log 2) / 2 ≤ DB M` by strong induction on `D`!
  have hgap : ∀ n : ℕ, 1 ≤ n → ∀ (M' : ι → Matrix (Fin n) (Fin n) K),
      IsFull M' → ¬ SatisfiesF M' → (Real.log 2) / 2 ≤ DB M' := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn M' hfull' hnotF'
      rcases eq_or_lt_of_le hn with rfl | hn2
      · -- Base case `D = 1`: since `M'` is full and `¬ SatisfiesF M'`, it has `≥ 2` nonzero slices!
        obtain ⟨i₁, p₁, q₁, hne1⟩ := exists_nonzero_entry_of_isFull le_rfl hfull'
        fin_cases p₁; fin_cases q₁
        have hex2 : ∃ i₂ : ι, i₂ ≠ i₁ ∧ M' i₂ 0 0 ≠ 0 := by
          by_contra hall; push Not at hall
          apply hnotF'
          refine ⟨1, 1, by rw [Matrix.det_one]; exact isUnit_one, by rw [Matrix.det_one]; exact isUnit_one,
            fun i p q hpq => by fin_cases p; fin_cases q; exact absurd hpq (lt_irrefl _),
            fun r => ⟨i₁, ?_, fun i hi => ?_⟩⟩
          · fin_cases r; simp only [Matrix.one_mul, Matrix.mul_one]; exact hne1
          · fin_cases r; simp only [Matrix.one_mul, Matrix.mul_one] at hi
            by_contra hne_i; exact hi (hall i hne_i)
        obtain ⟨i₂, hne12, hne2⟩ := hex2
        exact DB_dim_one_ge_half_log_two hne12.symm hne1 hne2
      · -- Inductive step `n ≥ 2`: either strictly full (Theorem B!) or split a tight subspace!
        by_cases hstrict : IsStrictlyFull M'
        · have hB := strictlyFull_sharp_gap hn2 hstrict
          have hlog : (Real.log 2) / 2 ≤ ((n : ℝ) / 2) * Real.log (1 + 1 / (n : ℝ)) :=
            half_log_two_le_semistable_bound n (by omega)
          exact hlog.trans hB
        · -- Extract a proper nonzero tight subspace `U`!
          unfold IsStrictlyFull at hstrict
          push Not at hstrict
          obtain ⟨U, hU0, hUtop, hlt⟩ := hstrict hfull'
          have htight : Module.finrank K (imageSpan M' U) = Module.finrank K U :=
            le_antisymm (Nat.lt_succ_iff.mp hlt) (hfull' U)
          obtain ⟨D₁, D₂, hsum, hD₁, hD₂, P, Q, A, C, B, hP, hQ, hblk, hA_full, hB_full⟩ :=
            block_upper_triangular_of_tight hfull' U hU0 hUtop htight
          have hDB_ge : DB A + DB B ≤ DB M' := by
            rw [← DB_mul_mul hn hfull' hP hQ]
            have hfun : (fun i => P * M' i * Q) = fun i => blockSplitMatrix hsum (A i) (C i) (B i) :=
              funext hblk
            rw [hfun]
            exact DB_blockSplitMatrix_ge hsum hD₁ hD₂ hA_full hB_full
          -- At least one of `A, B` must fail `(F)` (else `M'` would satisfy `(F)`)!
          by_cases hAF : SatisfiesF A
          · by_cases hBF : SatisfiesF B
            · exfalso
              apply hnotF'
              rw [← satisfiesF_mul_mul_iff hP hQ]
              have hfun : (fun i => P * M' i * Q) = fun i => blockSplitMatrix hsum (A i) (C i) (B i) :=
                funext hblk
              rw [hfun]
              exact satisfiesF_blockSplitMatrix hsum hAF hBF
            · have hB_gap := ih D₂ (by omega) hD₂ B hB_full hBF
              linarith [DB_nonneg hD₁ hA_full]
          · have hA_gap := ih D₁ (by omega) hD₁ A hA_full hAF
            linarith [DB_nonneg hD₂ hB_full]
  refine ⟨⟨fun h0 => ?_, satisfiesF_imp_DB_zero hD hfull⟩, hgap D hD M hfull⟩
  by_contra hnotF
  have hge := hgap D hD M hfull hnotF
  have hlog2 : 0 < (Real.log 2) / 2 := div_pos (Real.log_pos one_lt_two) two_pos
  linarith

/-- **Extension-Invariant Corollary of Theorem A** (combining `sharp_operator_capacity_gap` with
arbitrary-field descent `satisfiesF_map_iff`):
For ANY field extension `f : K →+* L` (e.g. `AlgebraicClosure K` or `ℂ`),
`DB M = 0 ↔ SatisfiesF (fun i => (M i).map f)`! -/
theorem sharp_operator_capacity_gap_ext {D : ℕ} (hD : 1 ≤ D) {ι : Type*} [Fintype ι]
    {L : Type*} [Field L] (f : K →+* L)
    {M : ι → Matrix (Fin D) (Fin D) K} (hfull : IsFull M) :
    (DB M = 0 ↔ SatisfiesF (fun i => (M i).map f)) ∧
      (¬ SatisfiesF (fun i => (M i).map f) → (Real.log 2) / 2 ≤ DB M) := by
  classical
  have ⟨hiff, hgap⟩ := sharp_operator_capacity_gap hD hfull
  have hdesc := satisfiesF_map_iff f M
  exact ⟨hiff.trans hdesc.symm, fun hnot => hgap (fun hF => hnot (hdesc.mpr hF))⟩

end MainTheorems

end SharpOperatorGap
