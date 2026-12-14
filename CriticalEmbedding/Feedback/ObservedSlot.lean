import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalReturnWords
import CriticalEmbedding.Endpoint.PrimaryFeedbackAssembly

/-! Read one original velocity before imposing any block gains. -/
noncomputable section
namespace CriticalEmbedding.Convergence

open Set Function Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
open CriticalEmbedding.Phase1
open scoped BigOperators ContDiff Topology

variable {κ «ι» M : Type*} {n : ℕ} [DecidableEq κ] [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Row" => κ →₀ ℤ
local notation "Weight" => MixedPhysicalWeight κ n M

def MixedPhysicalWeight.observedSlot (A : Weight) (φ : κ → X → ℝ) (wave : κ → ℝ)
    (e : OpenPartialHomeomorph M X) (z u : X) (i : Fin A.weight.count) : Y × Y :=
  realVelocityCoefficients (WeightCarrierTable.integer A.weight A.label φ wave) e z u (some i)

#print axioms MixedPhysicalWeight.observedSlot
end CriticalEmbedding.Convergence
