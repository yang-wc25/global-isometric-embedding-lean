import CriticalEmbedding.Coefficients.NativeReferenceProjection
import CriticalEmbedding.Coefficients.NativeFourDirectionPulsePacket

/-! The approximation used to elect the horizontal reference normal is
chosen before the finite debit. The comparison radius comes from the
Gram identity of the C¹ isometric immersion in its own metric. The
later H2 placement and its normal transport use that same immersion. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Function Set Manifold Topology Bundle GlobalEmbedding.Paper CriticalEmbedding.Reference
  Installation Installation.FiniteInstallationFamily Stress
open scoped ContDiff Topology InnerProductSpace Classical Bundle
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Amb" => ReferenceAmbient n

/-- For an actual horizontal C¹ reference and its H2 approximation
contract, elect the normal bundle, pulse fields and rotating four-column
family before requesting a priced smooth debit. -/
theorem four_directions_on_smooth_horizontal_reference (hn : originalFourThreshold≤n)
    (g₀ g : Draft.Metric n M) (f : M → Amb) (hf : Draft.c1Realizes g₀ f)
    (contract : Draft.approximationContract g₀ f) (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) :
    ∃ (P : M → Amb) (a : ℝ),0<a ∧ a≤1/16 ∧ ContMDiff IM 𝓘(ℝ,Amb) ∞ P ∧
      ∃ inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) P x),
        (∀ x,‖P x-f x‖≤a) ∧ referenceDerivativeBound g₀ f P a ∧
        FourDirectionPulseData (n := n) (M := M) P inj g U Nmin ∧ HandlesHorizontalDebits g₀ f P := by
  obtain ⟨P,a,pos,bound,smooth,inj,d0,d1⟩ := smooth_normal_reference g₀ f hf contract
  exact ⟨P,a,pos,bound,smooth,inj,d0,d1,
    exists_four_direction_pulse_fiber (n := n) (M := M) hn P smooth inj g U hU Nmin,
    handles_horizontal_debits g₀ f P hf contract a pos.le bound d1⟩

#print axioms four_directions_on_smooth_horizontal_reference
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
