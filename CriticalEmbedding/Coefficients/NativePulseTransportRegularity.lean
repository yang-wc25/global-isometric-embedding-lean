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

variable (data : Recipe M m k) (cols : InitialColumns M N m k) (F : M → CriticalEmbedding.E N)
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
  have arg : ContMDiff IM (ModelWithCorners.prod IM IR) ∞ (fun x : M => (x,(rp:ℝ)⁻¹*data.pulsePhase x)) :=
    contMDiff_id.prodMk (contMDiff_const.mul phase)
  have hk : ContMDiff IM IV ∞ Kval :=
    (PulseWindowGlobalBudget.acceleration_smooth _ _ _ spare weight weighted).comp arg
  have norm := incomingPulseMark_smooth data cols F st valid carry weight phase rp
  have nz (x : M) : (pSpeed x).val ≠ 0 :=
    ((materialPulseInterval k).1.trans_le (pSpeed x).property.1).ne'
  have scalar : ContMDiff IM IR ∞ (fun x : M => (pSpeed x).val⁻¹) :=
    fun x => (contDiffAt_inv ℝ (nz x)).comp_contMDiffAt
      (f := fun y : M => (pSpeed y).val) (x := x) (norm x)
  have us : ContMDiff IM IV ∞ unit := scalar.smul hk
  refine ⟨us,?_⟩
  intro x
  let z : V × V := (st.read cols.spare x,unit x)
  have nonzero : 1+inner ℝ z.1 z.2 ≠ 0 := by
    have pos := (incomingPulseMark_interior data cols F st valid carry rp x).2
    change 0 < 1 + inner ℝ (st.read cols.spare x) (Kval x) / ‖Kval x‖ at pos
    change 1+inner ℝ (st.read cols.spare x) (‖Kval x‖⁻¹ • Kval x) ≠ 0
    simpa only [real_inner_smul_right,div_eq_inv_mul] using pos.ne'
  have smooth : ContDiffAt ℝ ∞ (fun t : V × V => PulseRotation.rotation t.1 t.2) z :=
    PulseRotation.rotation_contDiffAt contDiffAt_fst contDiffAt_snd nonzero
  exact smooth.comp_contMDiffAt
    (f := fun y : M => (st.read cols.spare y, unit y)) (x := x) ((spare x).prodMk_space (us x))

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

#print axioms incoming_rotation_smooth
#print axioms post_pulse_smooth_readers
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
