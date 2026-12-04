import CriticalEmbedding.Foundations.Phase1.MetricProjection
import GlobalEmbedding.Paper.FreeCorrectionStability

/-!
# Uniform estimates for actual surjective rows on a compact parameter set

TeX 772–775 uses a common lower bound for the row transpose, and 2523–2527
requires a bounded right inverse for the normalized normal row. These results
apply to the supplied operator family, once its continuity and surjectivity
are known on the parameter set.
-/

noncomputable section
open Set Manifold
open scoped ContDiff Topology

namespace CriticalEmbedding.Phase1

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The continuous transpose of an actual row depends linearly and smoothly on the row. -/
theorem contDiff_metricRowTranspose [FiniteDimensional ℝ W] {k : ℕ∞ω} :
    ContDiff ℝ k (fun b : V →L[ℝ] W ↦ metricRowTranspose b) := by
  apply contDiff_clm_apply_iff.mpr
  intro f
  exact (contDiff_const (c := f)).clm_comp contDiff_id

/-- Uniform lower bound for the actual transpose on a compact patch, including
empty patches and zero-dimensional row targets. -/
theorem compact_surjective_row_transpose_lower_bound {X : Type*} [TopologicalSpace X]
    [FiniteDimensional ℝ W] {K : Set X} (hK : IsCompact K)
    (B : X → V →L[ℝ] W) (hB : ContinuousOn B K) (hs : ∀ x ∈ K, Function.Surjective (B x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ f : StrongDual ℝ W, δ * ‖f‖ ≤ ‖metricRowTranspose (B x) f‖ := by
  cases subsingleton_or_nontrivial (StrongDual ℝ W) with
  | inl h =>
    letI := h
    exact ⟨1, zero_lt_one, fun x _ f ↦ by rw [Subsingleton.elim f 0, norm_zero, mul_zero, map_zero, norm_zero]⟩
  | inr h =>
    letI := h
    apply GlobalEmbedding.Paper.free_compact_injective_lower_bound hK
      (fun x ↦ metricRowTranspose (B x))
      ((contDiff_metricRowTranspose (k := ∞)).continuous.comp_continuousOn hB)
    intro x hx f g hfg
    ext w
    obtain ⟨v, rfl⟩ := hs x hx w
    exact congrArg (fun l : StrongDual ℝ V ↦ l v) hfg

/-- The same canonical operator is used for both the smoothness statement
and the compact operator-norm estimate. The raw formula takes unrestricted
operators so that differentiability has its literal normed-space meaning. -/
private def gramRightInverseFormula (p : (V →L[ℝ] StrongDual ℝ V) × (V →L[ℝ] W)) : W →L[ℝ] V :=
  let H := p.1.inverse
  let T := metricRowTranspose p.2
  H.comp (T.comp (p.2.comp (H.comp T)).inverse)

private theorem contDiffAt_gramRightInverseFormula [CompleteSpace V] [FiniteDimensional ℝ W]
    {k : ℕ∞ω} (A : V ≃L[ℝ] StrongDual ℝ V) (hp : ∀ v : V, v ≠ 0 → 0 < A v v)
    (B : V →L[ℝ] W) (hs : Function.Surjective B) :
    ContDiffAt ℝ k gramRightInverseFormula (A.toContinuousLinearMap, B) := by
  let p := (A.toContinuousLinearMap, B)
  have hH : ContDiffAt ℝ k (fun q : (V →L[ℝ] StrongDual ℝ V) × (V →L[ℝ] W) ↦ q.1.inverse) p :=
    (contDiffAt_map_inverse A).comp p contDiffAt_fst
  have hT : ContDiffAt ℝ k (fun q : (V →L[ℝ] StrongDual ℝ V) × (V →L[ℝ] W) ↦ metricRowTranspose q.2) p :=
    contDiff_metricRowTranspose.contDiffAt.comp p contDiffAt_snd
  have hG := contDiffAt_snd.clm_comp (hH.clm_comp hT)
  have hi : ContDiffAt ℝ k ContinuousLinearMap.inverse
      (p.2.comp (p.1.inverse.comp (metricRowTranspose p.2))) := by
    simpa only [p, ContinuousLinearMap.inverse_equiv, metricRowGram] using
      (metricRowGram_isInvertible A hp B hs).contDiffAt_map_inverse (n := k)
  let G := fun q : (V →L[ℝ] StrongDual ℝ V) × (V →L[ℝ] W) ↦
    q.2.comp (q.1.inverse.comp (metricRowTranspose q.2))
  have hI : ContDiffAt ℝ k (fun q ↦ (G q).inverse) p :=
    ContDiffAt.comp (f := G) (g := ContinuousLinearMap.inverse) p hi hG
  exact hH.clm_comp (hT.clm_comp hI)

private theorem gramRightInverseFormula_eq (A : V ≃L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] W) :
    gramRightInverseFormula (A.toContinuousLinearMap, B) = metricRowRightInverse A B := by
  unfold gramRightInverseFormula metricRowRightInverse metricRowGram
  rw [ContinuousLinearMap.inverse_equiv]

/-- The canonical right inverse is smooth to the same order as the supplied
metric and row families on their actual common chart domain. -/
theorem contMDiffOn_metricRowRightInverse
    {X EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {I : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    [CompleteSpace V] [FiniteDimensional ℝ W] {k : ℕ∞ω} {K : Set X}
    (A : X → V ≃L[ℝ] StrongDual ℝ V) (B : X → V →L[ℝ] W)
    (hA : ContMDiffOn I 𝓘(ℝ, V →L[ℝ] StrongDual ℝ V) k (fun x ↦ (A x).toContinuousLinearMap) K)
    (hB : ContMDiffOn I 𝓘(ℝ, V →L[ℝ] W) k B K)
    (hp : ∀ x ∈ K, ∀ v : V, v ≠ 0 → 0 < A x v v) (hs : ∀ x ∈ K, Function.Surjective (B x)) :
    ContMDiffOn I 𝓘(ℝ, W →L[ℝ] V) k (fun x ↦ metricRowRightInverse (A x) (B x)) K := by
  intro x hx
  simpa only [Function.comp_def, gramRightInverseFormula_eq] using
    (contDiffAt_gramRightInverseFormula (k := k) (A x) (hp x hx) (B x) (hs x hx)).comp_contMDiffWithinAt
      (f := fun y : X ↦ ((A y).toContinuousLinearMap, B y)) ((hA x hx).prodMk_space (hB x hx))

/-- A single finite constant bounds the actual right inverse on a compact
topological parameter set. The bound also yields a pointwise solution bound. -/
theorem compact_metricRowRightInverse_bound {X : Type*} [TopologicalSpace X]
    [CompleteSpace V] [FiniteDimensional ℝ W] {K : Set X} (hK : IsCompact K)
    (A : X → V ≃L[ℝ] StrongDual ℝ V) (B : X → V →L[ℝ] W)
    (hA : ContinuousOn (fun x ↦ (A x).toContinuousLinearMap) K) (hB : ContinuousOn B K)
    (hp : ∀ x ∈ K, ∀ v : V, v ≠ 0 → 0 < A x v v) (hs : ∀ x ∈ K, Function.Surjective (B x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ‖metricRowRightInverse (A x) (B x)‖ ≤ C ∧
      ∀ w : W, B x (metricRowRightInverse (A x) (B x) w) = w ∧
        ‖metricRowRightInverse (A x) (B x) w‖ ≤ C * ‖w‖ := by
  have hR : ContinuousOn (fun x ↦ metricRowRightInverse (A x) (B x)) K := by
    intro x hx
    simpa only [Function.comp_def, gramRightInverseFormula_eq] using
      (contDiffAt_gramRightInverseFormula (k := ∞) (A x) (hp x hx) (B x) (hs x hx)).continuousAt.comp_continuousWithinAt
        (f := fun y : X ↦ ((A y).toContinuousLinearMap, B y)) ((hA x hx).prodMk (hB x hx))
  obtain ⟨C, hC⟩ := hK.bddAbove_image hR.norm
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx
  have hu : ‖metricRowRightInverse (A x) (B x)‖ ≤ max 1 C := (hC ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  exact ⟨hu, fun w ↦ ⟨metricRowRightInverse_rightInverse (A x) (hp x hx) (B x) (hs x hx) w,
    ((metricRowRightInverse (A x) (B x)).le_opNorm w).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg w))⟩⟩

end CriticalEmbedding.Phase1
