import CriticalEmbedding.Reference.ReferenceSeed
import CriticalEmbedding.Reference.HeightExistence

/-!
# The actual initial graph in the exact critical target

The height is constructed here, rather than supplied as an existence premise.
The remaining geometric input is the horizontal immersion in dimension 2n-1.
The result is strictly short and is not asserted to realize the metric yet.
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

/-- The initial reference graph now needs only the still-open horizontal
immersion construction. The height, padding, metric scale and all margins are
actual constructions. The same map F has every stated property in E(N). -/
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
        Draft.heightMargins F (fun x y ↦ (riemannianEDist 𝓘(ℝ, E n) x y).toReal) cb db := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨u, hu, hdu⟩ := hstart
  obtain ⟨b, hb, hbinj, hdb⟩ := heightExists_of_compact (n := n) (M := M)
  let j := verticalHeightInclusion (Phase1Check.reference_inventory n hn).2.2.1
  let bp := j ∘ b
  have hbp : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E ((n-2)*(n-1)/2)) ∞ bp :=
    j.toContinuousLinearMap.contMDiff.comp hb
  have hdbp (x : M) : Function.Injective
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E ((n-2)*(n-1)/2)) bp x) :=
    injective_mfderiv_linear_isometry j (hb.mdifferentiableAt (by simp)) (hdb x)
  obtain ⟨δ, t, cb, db, _, _, hP, hclosed, hDP, hshort, hheight, _⟩ :=
    exists_strictly_short_reference_with_height g u bp hu hbp hdu
      (j.injective.comp hbinj.injective) hdbp
  let P := referenceGraph (t • u) bp δ
  let J := criticalGraphCoordinates n hn
  let F := J ∘ P
  have hF : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (criticalDim n)) ∞ F :=
    J.toContinuousLinearEquiv.contDiff.contMDiff.comp hP
  refine ⟨F, hF, hF.continuous.isClosedEmbedding (J.injective.comp hclosed.injective), ?_, ?_,
    cb, db, ?_, ?_⟩
  · intro x
    exact injective_mfderiv_linear_isometry J.toLinearIsometry
      (hP.mdifferentiableAt (by simp)) (hDP x)
  · intro x v
    change (1/4 : ℝ) * g.inner x v v ≤ g.inner x v v -
      GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) (J.toLinearIsometry ∘ P) x v v
    rw [inducedMetric_linear_isometry J.toLinearIsometry (hP.mdifferentiableAt (by simp))]
    exact hshort x v
  · simpa only [Function.comp_def, F, P, J, criticalHeightReadout_graph,
      graphHeight_referenceGraph] using hheight
  · apply heightMargins_of_linear_projection (criticalHeightReadout n hn)
      (criticalHeightReadout_norm_le n hn)
    simpa only [Function.comp_def, F, P, J, criticalHeightReadout_graph,
      graphHeight_referenceGraph] using hheight

end CriticalEmbedding.Reference
