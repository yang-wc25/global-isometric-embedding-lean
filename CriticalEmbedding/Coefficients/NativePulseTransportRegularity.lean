import CriticalEmbedding.Coefficients.NativeElectedSliceRegularity
import CriticalEmbedding.Coefficients.NativePolarHistoryRegularity
import CriticalEmbedding.Coefficients.NativeIncomingPulseSpeed
import Mathlib.Geometry.Manifold.Instances.Icc

/-! Smooth action of the actual post-pulse operator on ambient input
fields. Its shortest rotation has a positive denominator at the actual
incoming phase, including all angles outside the weak windows. -/

noncomputable section

open Function Set Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff InnerProductSpace Manifold

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Installation Installation.FiniteInstallationFamily NativeStress

variable {n N m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "V" => CriticalEmbedding.E N
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)

variable (data : Recipe M m k) (cols : InitialColumns M N m k) (F : M → V)
  (st : State M N) (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F st)
  (rp : Scale)

local notation "pSpeed" => incomingPulseMark data cols F st valid carry rp
local notation "Kval" => (fun x : M => pulseK data cols st (x,(rp:ℝ)⁻¹*data.pulsePhase x))
local notation "unit" => pulseUnit data cols st rp

/-- Both the unit acceleration and the operator acting on the previous
state are smooth. All estimates use the actual pulse, tested on the
same carriers as its norm. -/
theorem incoming_rotation_smooth
    (spare : ContMDiff IM IV ∞ (st.read cols.spare))
    (weight : ∀ j,ContMDiff IM IR ∞ (data.weight j))
    (weighted : ∀ j,ContMDiff IM IV ∞ (fun x => data.weight j x • st.read (cols.weak j) x))
    (phase : ContMDiff IM IR ∞ data.pulsePhase) :
    ContMDiff IM IV ∞ unit ∧
      ContMDiff IM 𝓘(ℝ,V →L[ℝ] V) ∞ (fun x => PulseRotation.rotation (st.read cols.spare x) (unit x)) := by
  have arg : ContMDiff IM (IM.prod IR) ∞ (fun x : M => (x,(rp:ℝ)⁻¹*data.pulsePhase x)) :=
    contMDiff_id.prodMk (contMDiff_const.mul phase)
  have hk : ContMDiff IM IV ∞ Kval :=
    (PulseWindowGlobalBudget.acceleration_smooth _ _ _ spare weight weighted).comp arg
  have norm := incomingPulseMark_smooth data cols F st valid carry weight phase rp
  have nz (x : M) : (pSpeed x).val ≠ 0 :=
    ((materialPulseInterval k).1.trans_le (pSpeed x).property.1).ne'
  have scalar : ContMDiff IM IR ∞ (fun x : M => (pSpeed x).val⁻¹) :=
    fun x => (contDiffAt_inv (nz x)).comp_contMDiffAt (norm x)
  have us : ContMDiff IM IV ∞ unit := scalar.smul hk
  refine ⟨us,?_⟩
  intro x
  let z : V × V := (st.read cols.spare x,unit x)
  have nonzero : 1+inner ℝ z.1 z.2 ≠ 0 := by
    have pos := (incomingPulseMark_interior data cols F st valid carry rp x).2
    change 1+inner ℝ (st.read cols.spare x) (‖Kval x‖⁻¹ • Kval x) ≠ 0
    simpa only [real_inner_smul_right,div_eq_inv_mul] using pos.ne'
  have smooth : ContDiffAt ℝ ∞ (fun t : V × V => PulseRotation.rotation t.1 t.2) z :=
    PulseRotation.rotation_contDiffAt contDiffAt_fst contDiffAt_snd nonzero
  exact smooth.comp_contMDiffAt ((spare x).prodMk_space (us x))

#print axioms incoming_rotation_smooth
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
