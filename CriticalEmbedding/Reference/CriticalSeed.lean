import CriticalEmbedding.Reference.ReferenceSeed
import CriticalEmbedding.Reference.HeightExistence

/-!
# The actual initial graph in the exact critical target

The scaled Whitney height occupies the vertical coordinates. Its injective
differential gives a short embedding with both height margins in the exact
critical target, independently of the horizontal immersion used in H1.
-/

noncomputable section
open Manifold Bundle Topology
open scoped ContDiff

namespace CriticalEmbedding.Reference

/-- Linear isometries preserve the actual differential Gram on all tangent
pairs. This is used only after proving differentiability of the same map. -/
theorem inducedMetric_linear_isometry {n a z : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] (j : E a →ₗᵢ[ℝ] E z) {f : M → E a} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E a) f x)
    (v w : TangentSpace 𝓘(ℝ, E n) x) :
    GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) (j ∘ f) x v w =
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) f x v w := by
  change inner ℝ (mvfderiv 𝓘(ℝ, E n) (j.toContinuousLinearMap ∘ f) x v)
      (mvfderiv 𝓘(ℝ, E n) (j.toContinuousLinearMap ∘ f) x w) =
    inner ℝ (mvfderiv 𝓘(ℝ, E n) f x v) (mvfderiv 𝓘(ℝ, E n) f x w)
  rw [mvfderiv_linear_postcomp j.toContinuousLinearMap hf]
  exact j.inner_map_map _ _

theorem injective_mfderiv_linear_isometry {n a z : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (E n) M] (j : E a →ₗᵢ[ℝ] E z) {f : M → E a} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E n) 𝓘(ℝ, E a) f x)
    (hi : Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E a) f x)) :
    Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E z) (j ∘ f) x) := by
  intro v w hvw
  change mvfderiv 𝓘(ℝ, E n) (j.toContinuousLinearMap ∘ f) x v =
    mvfderiv 𝓘(ℝ, E n) (j.toContinuousLinearMap ∘ f) x w at hvw
  rw [mvfderiv_linear_postcomp j.toContinuousLinearMap hf] at hvw
  have hi' : Function.Injective (mvfderiv 𝓘(ℝ, E n) f x) := hi
  exact hi' (j.injective hvw)

/-- The coordinate inventory identifies the graph target with the literal
critical Euclidean dimension, with no additional coordinate. -/
def criticalGraphCoordinates (n : ℕ) (hn : 7 ≤ n) :
    E ((2*n-1) + (n-2)*(n-1)/2) ≃ₗᵢ[ℝ] E (criticalDim n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finCongr (Phase1Check.reference_inventory n hn).1)

/-- The fixed vertical readout after the exact target reindexing. -/
def criticalHeightReadout (n : ℕ) (hn : 7 ≤ n) :
    E (criticalDim n) →L[ℝ] E ((n-2)*(n-1)/2) :=
  (graphHeight (2*n-1) ((n-2)*(n-1)/2)).comp
    (criticalGraphCoordinates n hn).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem criticalHeightReadout_norm_le (n : ℕ) (hn : 7 ≤ n) :
    ‖criticalHeightReadout n hn‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  change ‖graphHeight (2*n-1) ((n-2)*(n-1)/2) ((criticalGraphCoordinates n hn).symm z)‖ ≤ _
  calc
    _ ≤ ‖graphHeight (2*n-1) ((n-2)*(n-1)/2)‖ *
        ‖(criticalGraphCoordinates n hn).symm z‖ := (graphHeight _ _).le_opNorm _
    _ ≤ 1 * ‖z‖ := by
      rw [(criticalGraphCoordinates n hn).symm.norm_map]
      exact mul_le_mul_of_nonneg_right (graphHeight_norm_le _ _) (norm_nonneg _)

@[simp] theorem criticalHeightReadout_graph {n : ℕ} (hn : 7 ≤ n)
    {M : Type*} (u : M → E (2*n-1)) (b : M → E ((n-2)*(n-1)/2)) (δ : ℝ) (x : M) :
    criticalHeightReadout n hn (criticalGraphCoordinates n hn (referenceGraph u b δ x)) =
      δ • b x := by
  simp [criticalHeightReadout]

/-- A scaled height embedding already gives a short critical-dimensional seed.
Its fixed vertical readout retains both componentwise separation estimates. -/
theorem exists_strictly_short_critical_embedding {n : ℕ} (hn : 7 ≤ n)
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ F : M → E (criticalDim n),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F ∧ IsClosedEmbedding F ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) F x)) ∧
      (∀ x v, (1/4 : ℝ) * g.inner x v v ≤ g.inner x v v -
        GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F x v v) ∧
      ∃ cb db : ℝ,
        Draft.heightMargins (criticalHeightReadout n hn ∘ F)
          (fun x y ↦ (riemannianEDist 𝓘(ℝ, E n) x y).toReal) cb db ∧
        Draft.heightMargins F (fun x y ↦ (riemannianEDist 𝓘(ℝ, E n) x y).toReal) cb db := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨b, hb, hbinj, hdb⟩ := heightExists_of_compact (n := n) (M := M)
  obtain ⟨t, ht, hscaled, hdscaled, hshort⟩ := exists_scaled_short_immersion g b hb hdb
  obtain ⟨cb, db, hm⟩ := exists_scaled_vertical_heightMargins hn g b
    (hb.of_le (by simp)) hbinj.injective hdb ht
  let j := verticalHeightInclusion (Phase1Check.reference_inventory n hn).2.2.1
  let J := (criticalGraphCoordinates n hn).toLinearIsometry.comp
    ((graphRight (2*n-1) ((n-2)*(n-1)/2)).comp j)
  let F := J ∘ (fun x ↦ t • b x)
  have hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F :=
    J.toContinuousLinearMap.contMDiff.comp hscaled
  have readout : criticalHeightReadout n hn ∘ F = fun x ↦ j (t • b x) := by
    funext x
    change criticalHeightReadout n hn (criticalGraphCoordinates n hn
      (graphRight (2*n-1) ((n-2)*(n-1)/2) (j (t • b x)))) = _
    simp [criticalHeightReadout]
  have hheight : Draft.heightMargins (criticalHeightReadout n hn ∘ F)
      (fun x y ↦ (riemannianEDist 𝓘(ℝ, E n) x y).toReal) cb db := by
    rw [readout]
    exact hm
  refine ⟨F, hF, isClosedEmbedding_of_projected_heightMargins hF.continuous _ hheight,
    fun x ↦ injective_mfderiv_linear_isometry J (hscaled.mdifferentiableAt (by simp))
      (hdscaled x), ?_, cb, db, hheight,
    heightMargins_of_linear_projection _ (criticalHeightReadout_norm_le n hn) hheight⟩
  intro x v
  change (1/4 : ℝ) * g.inner x v v ≤ g.inner x v v -
    GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) (J ∘ (fun y ↦ t • b y)) x v v
  rw [inducedMetric_linear_isometry J (hscaled.mdifferentiableAt (by simp))]
  have hg : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  linarith [hshort x v]

/-- Compatibility with callers supplying the horizontal immersion. -/
theorem exists_strictly_short_critical_embedding_of_horizontalStart {n : ℕ} (hn : 7 ≤ n)
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    (g : Draft.Metric n M) (hstart : Draft.horizontalStart n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ F : M → E (criticalDim n),
      ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F ∧ IsClosedEmbedding F ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) F x)) ∧
      (∀ x v, (1/4 : ℝ) * g.inner x v v ≤ g.inner x v v -
        GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) F x v v) ∧
      ∃ cb db : ℝ,
        Draft.heightMargins (criticalHeightReadout n hn ∘ F)
          (fun x y ↦ (riemannianEDist 𝓘(ℝ, E n) x y).toReal) cb db ∧
        Draft.heightMargins F (fun x y ↦ (riemannianEDist 𝓘(ℝ, E n) x y).toReal) cb db :=
  exists_strictly_short_critical_embedding hn g

end CriticalEmbedding.Reference
