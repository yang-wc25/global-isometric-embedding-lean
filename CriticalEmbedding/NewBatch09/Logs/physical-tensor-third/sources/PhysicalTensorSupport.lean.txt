import CriticalEmbedding.Convergence.Smoothing.MaximalChartTensorSmoothing
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates

/-! Physical support and two-slot chart coordinates of a material tensor
extended by the zero form in each fiber outside its chart. -/

noncomputable section
open Set Filter Bundle Manifold IsManifold
open scoped Classical ContDiff Topology

namespace CriticalEmbedding.NewBatch09
open Convergence.Smoothing
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
local notation "D" => E n
local notation "IM" => 𝓘(ℝ,D)
local notation "Form" => ChartForm D

/-- The physical carrier is exactly the inverse image of the nonzero
material values in the true target, and both coordinate readers recover
the entire supplied form there. -/
theorem chartSourceTensor_support_and_coordinates
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M) (W : D → Form) :
    let T : (x : M) → TangentForm D x := fun x =>
      if x ∈ a.source then maximalTensorReconstruct a W x else 0
    {x : M | T x ≠ 0} = a.symm '' (a.target ∩ Function.support W) ∧
      (∀ x ∉ a.source, T x = 0) ∧
      EqOn (maximalTensorCoordinates a T) W a.target ∧
      EqOn (chartTensorField a (fun x => (T x).toLinearMap₁₂)) W a.target := by
  intro T
  have hin (x : M) (hx : x ∈ a.source) : T x = maximalTensorReconstruct a W x := ite_eq_left hx
  have hout (x : M) (hx : x ∉ a.source) : T x = 0 := ite_eq_right hx
  have hcoord : EqOn (maximalTensorCoordinates a T) W a.target := by
    intro z hz
    calc
      maximalTensorCoordinates a T z =
          maximalTensorCoordinates a (maximalTensorReconstruct a W) z := by
        ext v w
        exact congrArg (fun B : TangentForm D (a.symm z) =>
          B (backwardChartFrame a z v) (backwardChartFrame a z w)) (hin _ (a.map_target hz))
      _ = W z := maximalTensorCoordinates_reconstruct_self ha hz W
  refine ⟨?_, hout, hcoord, ?_⟩
  · ext x
    constructor
    · intro hx
      have hxs : x ∈ a.source := by
        by_contra h
        exact hx (hout x h)
      refine ⟨a x, ⟨a.map_source hxs, ?_⟩, a.left_inv hxs⟩
      intro hzero
      apply hx
      rw [hin x hxs]
      ext v w
      exact congrArg (fun B : Form => B (forwardChartFrame a x v) (forwardChartFrame a x w)) hzero
    · rintro ⟨z, ⟨hz, hnz⟩, rfl⟩ hzero
      apply hnz
      rw [← hcoord hz]
      ext v w
      exact congrArg (fun B : TangentForm D (a.symm z) =>
        B (backwardChartFrame a z v) (backwardChartFrame a z w)) hzero
  · have hsection : continuousTensorSection (fun x => (T x).toLinearMap₁₂) = T := by
      funext x
      ext v w
      rfl
    rw [chartTensorField_eq_maximalCoordinates, hsection]
    exact hcoord

end CriticalEmbedding.NewBatch09
