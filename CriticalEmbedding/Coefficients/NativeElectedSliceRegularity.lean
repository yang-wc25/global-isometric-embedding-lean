import CriticalEmbedding.Coefficients.NativePolarHistoryRegularity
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

end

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

variable (data : Recipe M m k) (cols : InitialColumns M N m k) (F : M → CriticalEmbedding.E N)
  (st : State M N) (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F st)
  (rp : Scale)

variable (r : Fin m → Scale) (slope : Fin m → ℝ) (up : ℝ)
local notation "run" => realize (n := n) data cols F r slope rp up

include valid in
/-- The same post-pulse operator acts smoothly on every smooth vector
field, including foreign reference-normal columns sampled at their own
slow coordinates. No smoothness of an individual weak column is used. -/
theorem post_pulse_smooth_readers (base : ContMDiff IM IV ∞ F)
    (inj : ∀ x,Injective (mfderiv IM IV F x))
    (gap : ∀ j≤m,ProjectionDoor (n := n) ((run) j).F ((run) (j+1)).F)
    (amp : ∀ i,ContMDiff IM IR ∞ (data.amplitude i)) (phase : ∀ i,ContMDiff IM IR ∞ (data.phase i))
    (measured : ∀ i,ContMDiff IM IV ∞ (cols.measured i)) (spare : ContMDiff IM IV ∞ cols.spare)
    (weight : ∀ i,ContMDiff IM IR ∞ (data.weight i))
    (weak : ∀ i,ContMDiff IM IV ∞ (fun x => data.weight i x • cols.weak i x))
    (pulseAmp : ContMDiff IM IR ∞ data.pulseAmplitude) (pulsePhase : ContMDiff IM IR ∞ data.pulsePhase) :
    HistoryReadsSmooth (n := n) ((run) (m+1)) := by
  let prev := (run) m
  obtain ⟨before,test⟩ := ordinary_history_smooth_readers data cols F r slope rp up
    base inj gap amp phase measured spare m le_rfl
  have after := realized_history_maps_smooth data cols F r slope rp up base inj gap amp phase measured spare
    weight weak pulseAmp pulsePhase (m+1) le_rfl
  have prevImm := realized_history_immersions data cols F r slope rp up inj gap m (by omega)
  have here := realize_carries data cols F r slope rp up valid gap m
  have moved (i : Fin k) : ContMDiff IM IV ∞ (fun x => data.weight i x • prev.read (cols.weak i) x) := by
    have h := test (fun x => data.weight i x • cols.weak i x) (weak i)
    change ContMDiff IM IV ∞ (fun x => prev.G x (data.weight i x • cols.weak i x)) at h
    simpa only [State.read,map_smul] using h
  have turn : ContMDiff IM 𝓘(ℝ,V →L[ℝ] V) ∞
      (fun x => PulseRotation.rotation (prev.read cols.spare x) (pulseUnit data cols prev rp x)) := by
    let speed := incomingPulseMark data cols F prev valid here rp
    let kval := fun x : M => pulseK data cols prev (x,(rp:ℝ)⁻¹*data.pulsePhase x)
    have hs := test _ spare
    have arg : ContMDiff IM (ModelWithCorners.prod IM IR) ∞ (fun x : M => (x,(rp:ℝ)⁻¹*data.pulsePhase x)) :=
      contMDiff_id.prodMk (contMDiff_const.mul pulsePhase)
    have hk : ContMDiff IM IV ∞ kval :=
      (PulseWindowGlobalBudget.acceleration_smooth _ _ _ hs weight moved).comp arg
    have norm := incomingPulseMark_smooth data cols F prev valid here weight pulsePhase rp
    have nz (x : M) : (speed x).val ≠ 0 :=
      ((materialPulseInterval k).1.trans_le (speed x).property.1).ne'
    have scalar : ContMDiff IM IR ∞ (fun x : M => (speed x).val⁻¹) :=
      fun x => (contDiffAt_inv ℝ (nz x)).comp_contMDiffAt
        (f := fun y : M => (speed y).val) (x := x) (norm x)
    have us : ContMDiff IM IV ∞ (pulseUnit data cols prev rp) := scalar.smul hk
    intro x
    let z : V × V := (prev.read cols.spare x,pulseUnit data cols prev rp x)
    have nonzero : 1+inner ℝ z.1 z.2 ≠ 0 := by
      have pos := (incomingPulseMark_interior data cols F prev valid here rp x).2
      change 0 < 1 + inner ℝ (prev.read cols.spare x) (kval x) / ‖kval x‖ at pos
      change 1+inner ℝ (prev.read cols.spare x) (‖kval x‖⁻¹ • kval x) ≠ 0
      simpa only [real_inner_smul_right,div_eq_inv_mul] using pos.ne'
    have smooth : ContDiffAt ℝ ∞ (fun t : V × V => PulseRotation.rotation t.1 t.2) z :=
      PulseRotation.rotation_contDiffAt contDiffAt_fst contDiffAt_snd nonzero
    exact smooth.comp_contMDiffAt
      (f := fun y : M => (prev.read cols.spare y, pulseUnit data cols prev rp y)) (x := x)
      ((hs x).prodMk_space (us x))
  intro v hv
  let rotated := fun x => PulseRotation.rotation (prev.read cols.spare x) (pulseUnit data cols prev rp x)
    (prev.read v x)
  have hr : ContMDiff IM IV ∞ rotated := turn.clm_apply (test _ hv)
  have step := polar_on_smooth (gap m le_rfl) before after prevImm rotated hr
  rw [realize_pulse] at step ⊢
  exact step

#print axioms post_pulse_smooth_readers
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
