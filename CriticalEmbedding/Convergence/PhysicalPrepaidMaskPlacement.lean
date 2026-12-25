import CriticalEmbedding.Convergence.PhysicalFoldedCellSeeds

/-!
# Native support of a prepaid masked word

The actual paid word, not a newly chosen source, is carried by both its
closed solving-chart placement and the original physical mask. The mask
may be arbitrary away from the chart domain; the boundary guard is an
inclusion of the *closed* outer body into the open chart target.
-/

noncomputable section

open Set Filter Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.Convergence

open Endpoint Installation Correction.Phase1 Smoothing

variable {κ «ι» S F M : Type*} {n q : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Word" => MixedIntegerWord κ «ι» S F n q
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Site" => MixedPhysicalSite κ «ι» n M

/-- This theorem does not replace or alter the seed, fees, labels, or charts.
The local conclusion is the intersection with the true `tsupport` of the
pulled-back mask. The physical conclusion uses the inverse chart only on
the certified closed body. -/
theorem MixedIntegerWord.prepaidMaterialCell_masked_placement
    (D : Word) (j : S ≃ₗ[ℝ] SymmetricSquare X) (L : Site)
    (U V Z : Weight) (i : Fin 3) (cutoff : M → ℝ) (N : ℕ)
    (cut primary second third : ForcingSeedRate) (τ : ℝ)
    (hclosed : IsClosed D.outerBody)
    (hOuter : D.domain ∩ tsupport (fun y : X => cutoff ((L.chart D.source).symm y)) ⊆ D.outerBody)
    (hchart : D.outerBody ⊆ (L.chart D.source).target) :
    let e := L.chart D.source
    let mask := fun y : X => cutoff (e.symm y)
    let W := D.prepaidMaterialCell j L U V Z i mask N cut primary second third τ
    W.body ⊆ D.outerBody ∩ tsupport mask ∧ e.symm '' W.body ⊆ tsupport cutoff := by
  intro e mask W
  have killed (y : X) (dead : mask y = 0) : W.forcing.1 y = 0 ∧ W.forcing.2 y = 0 := by
    simp only [W, MixedIntegerWord.prepaidMaterialCell, MixedIntegerWord.withFoldedSource,
      quarticFoldedSourceRows, dead, zero_smul, and_self]
  have placed : W.body ⊆ D.outerBody ∩ tsupport mask := by
    apply mixedWordBody_subset W.forcing (hclosed.inter (isClosed_tsupport mask))
    intro y hy outside
    have hmiss : y ∉ tsupport mask := fun hm => outside ⟨hOuter ⟨hy, hm⟩, hm⟩
    exact killed y (notMem_tsupport_iff_eventuallyEq.mp hmiss).eq_of_nhds
  refine ⟨placed, ?_⟩
  exact mixedWordBody_subset_material_support e W cutoff
    (placed.trans (fun _ h => hchart h.1)) (fun y _ zero => killed y zero)

end CriticalEmbedding.Convergence
