import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Algebra.Support

/-! The source indicator of a chart representative and its true coordinate germs. -/

noncomputable section
open Set Function Filter
open scoped Topology

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false

/-- Extend the chart representative by zero off the actual chart source. Its ordinary
support is the inverse image under the chart homeomorphism of the target support. -/
theorem chartSourceIndicator_support_and_germs
    {X M V : Type*} [TopologicalSpace X] [TopologicalSpace M] [Zero V]
    (a : OpenPartialHomeomorph M X) (N : X → V) :
    let Nphys := a.source.indicator (N ∘ (a : M → X))
    Function.support Nphys = a.symm '' (a.target ∩ Function.support N) ∧
      EqOn Nphys (fun _ => 0) a.sourceᶜ ∧
      EqOn (Nphys ∘ (a.symm : X → M)) N a.target ∧
      ∀ z ∈ a.target, N =ᶠ[𝓝 z] Nphys ∘ (a.symm : X → M) := by
  let Nphys := a.source.indicator (N ∘ (a : M → X))
  have hread : EqOn (Nphys ∘ (a.symm : X → M)) N a.target := by
    intro z hz
    change a.source.indicator (N ∘ (a : M → X)) (a.symm z) = N z
    rw [indicator_of_mem (a.map_target hz)]
    exact congrArg N (a.right_inv hz)
  refine ⟨?_, ?_, hread, ?_⟩
  · rw [support_indicator, support_comp_eq_preimage]
    exact (a.symm.image_source_inter_eq' (Function.support N)).symm
  · intro x hx
    exact indicator_of_notMem hx _
  · intro z hz
    exact (hread.eventuallyEq_of_mem (a.open_target.mem_nhds hz)).symm

end CriticalEmbedding.NewBatch09
