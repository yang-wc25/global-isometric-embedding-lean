import CriticalEmbedding.NewBatch09.Normal.PhysicalTensorSupport

/-! Global smoothness of the physical covariant tensor obtained from a
material tensor whose support stays inside the source chart. -/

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

/-- Smoothness on the true target suffices when the physical closure of
the buffer lies in the chart source. The closed nonzero carrier and the
material readout concern the same bundle section. -/
theorem chartSourceTensor_contMDiff_of_support_buffer
    [IsManifold IM ∞ M]
    (a : OpenPartialHomeomorph M D) (ha : a ∈ maximalAtlas IM ∞ M)
    (W : D → Form) (hW : ContDiffOn ℝ ∞ W a.target)
    {Q : Set D} (hsW : tsupport W ⊆ Q) (hbuf : closure (a.symm '' Q) ⊆ a.source) :
    let T : (x : M) → TangentForm D x := fun x =>
      if x ∈ a.source then maximalTensorReconstruct a W x else 0
    ContMDiff IM ((IM).prod 𝓘(ℝ,Form)) ∞ (fun x => TotalSpace.mk' Form x (T x)) ∧
      closure {x : M | T x ≠ 0} ⊆ closure (a.symm '' Q) ∧
      closure {x : M | T x ≠ 0} ⊆ a.source ∧
      EqOn (chartTensorField a (fun x => (T x).toLinearMap₁₂)) W a.target := by
  intro T
  obtain ⟨hsupp, _, _, hread⟩ := chartSourceTensor_support_and_coordinates a ha W
  have hsub : {x : M | T x ≠ 0} ⊆ a.symm '' Q := by
    rw [show {x : M | T x ≠ 0} = a.symm '' (a.target ∩ Function.support W) from hsupp]
    exact image_mono (fun _ hy => hsW (subset_closure hy.2))
  have hclosed := closure_mono hsub
  have hsource := hclosed.trans hbuf
  refine ⟨?_, hclosed, hsource, hread⟩
  intro x
  by_cases hx : x ∈ a.source
  · apply ((maximalTensorReconstruct_contMDiffOn ha hW).contMDiffAt
      (a.open_source.mem_nhds hx)).congr_of_eventuallyEq
    filter_upwards [a.open_source.mem_nhds hx] with y hy
    exact congrArg (fun B : TangentForm D y => TotalSpace.mk' Form y B)
      (show T y = maximalTensorReconstruct a W y from ite_eq_left hy)
  · have houtside : x ∉ closure {y : M | T y ≠ 0} := fun h => hx (hsource h)
    have hzero : ContMDiffAt IM ((IM).prod 𝓘(ℝ,Form)) ∞
        (Bundle.zeroSection Form (TangentForm D : M → Type _)) x :=
      Bundle.contMDiffAt_zeroSection ℝ _
    apply hzero.congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds houtside] with y hy
    have hTy : T y = 0 := by
      by_contra hn
      exact hy (subset_closure hn)
    exact congrArg (fun B : TangentForm D y => TotalSpace.mk' Form y B) hTy

end CriticalEmbedding.NewBatch09
