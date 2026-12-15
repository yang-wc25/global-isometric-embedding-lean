import CriticalEmbedding.Convergence.PhysicalForcingSourceJets
import CriticalEmbedding.Endpoint.NativeUniformKernelPrices

/-! The frozen row and first jet suffice, at order zero of the original
reader.  No high-order constant chosen after the terminal scale enters the
unscaled first derivative of the material projection. -/
noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open Convergence CriticalEmbedding.Phase1
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

private theorem projection_norm_from_frozen_jet {Z : Type*} [SeminormedAddCommGroup Z]
    (x y : Z) (a b : ℝ) (distanceBound : dist x y ≤ a) (bounded : ‖y‖ ≤ b) :
    ‖x‖ ≤ a + b := by
  have step : ‖x‖ ≤ dist x y + ‖y‖ := by
    simpa only [dist_zero_right] using dist_triangle x y (0 : Z)
  exact step.trans (add_le_add distanceBound bounded)

/-- Read the reached plateau directly at its joint nominal jet. The constant
is selected before the map, scale, reached state, chart, ball and segment.
Use the ordinary reader at order 0, regardless of the later requested order. -/
theorem fresh_registered_projection_price {n k : ℕ}
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q:S, q≠0 → 0<met q q)
    (δ Kfast K : ℝ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ {M : Type*} [TopologicalSpace M]
      [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
      {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {σ : ℝ}
      (N : NormalMeanChart S k F e σ), N.metric = (fun _ ↦ met) →
      ∀ (y : E n) (radius : ℝ) (old : S →L[ℝ] E k)
        (fast : E n →L[ℝ] (S →L[ℝ] E k)), ‖fast‖ ≤ Kfast →
      (∀ B : S →L[ℝ] E k, ‖B-old‖ ≤ δ → ‖metricRowRightInverse met B‖ ≤ K) →
      closedBall y radius ⊆ N.domain →
      (∀ z ∈ closedBall y radius, dist (N.row z, fderiv ℝ N.row z) (old,fast) < δ) →
      ∀ z ∈ closedBall y radius, ∀ x ∈ closedBall y radius, ∀ t ∈ Icc (0:ℝ) 1,
        ‖graphMaterialProjection N (z+t • (x-z))‖ ≤ P ∧
        ‖fderiv ℝ (graphMaterialProjection N) (z+t • (x-z))‖ ≤ P := by
  obtain ⟨P,hP,buy⟩ := exists_metricKernelProjection_field_jet_price
    (n:=n) (W:=E k) met positive K (δ+Kfast) 1
  refine ⟨P,hP,?_⟩
  intro M _ _ _ F e σ N fixed y radius old fast hfast book inside close
  let U := closedBall y radius
  have right (w) (hw : w ∈ U) :
      ∃ R : E k →L[ℝ] S, (N.row w).comp R = ContinuousLinearMap.id ℝ (E k) ∧ ‖R‖ ≤ K := by
    have row : dist (N.row w) old ≤ δ :=
      (le_max_left _ (dist (fderiv ℝ N.row w) fast)).trans (close w hw).le
    refine ⟨metricRowRightInverse met (N.row w),?_,book _ (by simpa only [dist_eq_norm] using row)⟩
    apply ContinuousLinearMap.ext
    exact metricRowRightInverse_rightInverse met positive (N.row w) (N.onto w (inside hw))
  have derivative (w) (hw : w ∈ U) : ‖fderiv ℝ N.row w‖ ≤ δ+Kfast := by
    have bound : dist (fderiv ℝ N.row w) fast ≤ δ :=
      (le_max_right (dist (N.row w) old) _).trans (close w hw).le
    exact projection_norm_from_frozen_jet (fderiv ℝ N.row w) fast δ Kfast bound hfast
  let one : {r:ℝ // 0 < r} := ⟨1,one_pos⟩
  have jet := buy one N.domain U N.row N.openDomain inside N.onto N.rowSmooth
    (fun l hl h₁ w hw ↦ by
      obtain rfl : l = 1 := le_antisymm h₁ hl
      simpa only [one,pow_one,one_mul,norm_iteratedFDeriv_one] using derivative w hw) right
  have eqn : graphMaterialProjection N = fun w ↦ metricKernelProjection met (N.row w) := by
    funext w
    unfold graphMaterialProjection
    rw [fixed] <;> rfl
  intro z hz x hx t ht
  have hseg : z+t • (x-z) ∈ U := (convex_closedBall y radius).add_smul_sub_mem hz hx ht
  rw [eqn]
  constructor
  · simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using jet.budget.2.2 0 (by decide) _ hseg
  · simpa only [one,pow_one,one_mul,norm_iteratedFDeriv_one] using jet.budget.2.2 1 le_rfl _ hseg

#print axioms fresh_registered_projection_price
end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
end
