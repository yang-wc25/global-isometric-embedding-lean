import CriticalEmbedding.Coefficients.NativeIncomingPulseSpeed
import Mathlib.Geometry.Manifold.Instances.Icc

/-! Normalize the actual incoming speed as a smooth point of the closed interval. -/
noncomputable section

open Set Function Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology Manifold

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.FiniteInstallationFamily NativeStress

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Pulse" => Icc (0:ℝ) 1

/-- The normalized slab coordinate of the physical incoming acceleration.
The formula uses the same two strict bounds for all histories. -/
def physicalPulseCoordinate {u v : ℝ} (width : u<v) (p : Icc u v) : Pulse :=
  ⟨(p.val-u)/(v-u),div_nonneg (sub_nonneg.mpr p.property.1) (sub_nonneg.mpr width.le),
    (div_le_one (sub_pos.mpr width)).mpr (sub_le_sub_right p.property.2 _)⟩

/-- The true slow pulse used by the table defines a smooth map into
the manifold with boundary on the unit interval. -/
theorem normalized_incoming_smooth {N a k : ℕ} (data : Recipe M a k) (cols : InitialColumns M N a k)
    (F : M → CriticalEmbedding.E N) (st : State M N)
    (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F st) (rp : Installation.FiniteInstallationFamily.Scale)
    (hw : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight j))
    (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase) :
    ContMDiff IM (𝓡∂ 1) ∞ (fun x => physicalPulseCoordinate (materialPulseInterval k).2.1
      (incomingPulseMark data cols F st valid carry rp x)) := by
  let p := incomingPulseMark data cols F st valid carry rp
  let τ : M → Pulse := fun x => physicalPulseCoordinate (materialPulseInterval k).2.1 (p x)
  have coeff : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (fun x => (τ x).val) := by
    have hp := incomingPulseMark_smooth data cols F st valid carry hw hφ rp
    change ContMDiff IM 𝓘(ℝ,ℝ) ∞
      (fun x => ((p x).val-materialPulseLower k)/(materialPulseUpper k-materialPulseLower k))
    simp only [div_eq_mul_inv]
    exact (hp.sub contMDiff_const).mul contMDiff_const
  exact contMDiff_iff_comp_subtypeVal_Icc.mpr ⟨continuous_induced_rng.mpr coeff.continuous,coeff⟩

#print axioms physicalPulseCoordinate
#print axioms normalized_incoming_smooth
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
