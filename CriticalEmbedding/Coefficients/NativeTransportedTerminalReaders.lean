import CriticalEmbedding.Coefficients.NativePolarHistoryRegularity
import CriticalEmbedding.Coefficients.NativeIncomingPulseSpeed
import Mathlib.Geometry.Manifold.Instances.Icc

/-! The final registered axes and the horizontal normal columns are
read by the same realized graph split. Regularity of its two blocks
follows from the physical graph polar and the post-pulse recursion. -/

noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Function Set Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff InnerProductSpace Manifold

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Installation Installation.FiniteInstallationFamily NativeStress

section PhysicalPostPulse
variable {n N m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "V" => CriticalEmbedding.E N
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)

variable (data : Recipe M m k) (cols : InitialColumns M N m k) (F : M → CriticalEmbedding.E N)
  (valid : cols.Valid (n := n) data F)
  (rp : Scale)

variable (r : Fin m → Scale) (slope : Fin m → ℝ) (up : ℝ)
local notation "run" => realize (n := n) data cols F r slope rp up

include valid in
/-- The same post-pulse operator acts smoothly on every smooth vector
field, including foreign reference-normal columns sampled at their own
slow coordinates. No smoothness of an individual weak column is used. -/
private theorem postPulseReadersOfValidHistory (base : ContMDiff IM IV ∞ F)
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
end PhysicalPostPulse

open GlobalEmbedding.NormalPolar Reference

variable {n d m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "V" => CriticalEmbedding.E d
local notation "Q" => CriticalEmbedding.E (m+1)
local notation "G" => CriticalEmbedding.E (d+(m+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IG" => 𝓘(ℝ,G)
local notation "IR" => 𝓘(ℝ,ℝ)

variable (data : Recipe M m k) (f u : M → CriticalEmbedding.E d) (b : M → CriticalEmbedding.E (m+1)) (δ : ℝ)
    (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E d) ∞ u)
    (hb : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (m+1)) ∞ b)
    (hi : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E d) u x)) (door : ProjectionDoor (n := n) f u)
    (weak : Fin k → M → CriticalEmbedding.E d)
    (mem : ∀ i x,data.weight i x≠0 → weak i x∈normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)
    (val : ∀ i x,|data.weight i x|≤1)
    (unitW : ∀ i x,data.weight i x≠0 → inner ℝ (weak i x) (weak i x)=1)
    (r : Fin m → Scale) (slope : Fin m → ℝ) (rp : Scale) (up : ℝ)
local notation "init" => referenceGraph u b δ
local notation "cols" => actualGraphColumns data f u b δ hi door weak mem
local notation "runGraph" => realize (n := n) data cols init r slope rp up
variable (doors : ∀ j≤m,
  let columns := actualGraphColumns data f u b δ hi door weak mem
  let st := realize (n := n) data columns (referenceGraph u b δ) r slope rp up
  ProjectionDoor (n := n) (st j).F (st (j+1)).F)

-- The pointwise formula for realizedTerminalSplit on a pair, before
-- specializing to the named vertical and horizontal inputs.
local notation "readPair" x:arg a:arg v:arg =>
  (State.G (runGraph (m+1)) x (graphVerticalReader (actualGraphSlope u b δ hi x) a +
    graphHorizontalReader (m+1) (horizontalPolarReader f u door x) v))

include hu hb val unitW doors in
/-- The vertical block reads each named Gram-root axis. The horizontal
block first transports a smooth reference-normal field from the fixed
reference immersion to the later graph and then through this history. -/
theorem realized_terminal_readers_smooth
    (hf : ContMDiff IM IV ∞ f) (hfI : ∀ x,Injective (mfderiv IM IV f x))
    (amp : ∀ i,ContMDiff IM IR ∞ (data.amplitude i)) (phase : ∀ i,ContMDiff IM IR ∞ (data.phase i))
    (weight : ∀ i,ContMDiff IM IR ∞ (data.weight i))
    (hw : ∀ i,ContMDiff IM IV ∞ (fun x => data.weight i x • weak i x))
    (pulseAmp : ContMDiff IM IR ∞ data.pulseAmplitude) (pulsePhase : ContMDiff IM IR ∞ data.pulsePhase) :
    (∀ j : Fin (m+1),ContMDiff IM IG ∞ (fun x => readPair x
      ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) j) (0 : normalSpace (I := IM) f x))) ∧
    ∀ v : (x : M) → normalSpace (I := IM) f x,
      ContMDiff IM IV ∞ (fun x => (v x : V)) →
        ContMDiff IM IG ∞ (fun x => readPair x (0:Q) (v x)) := by
  have base := contMDiff_referenceGraph hu hb δ
  have baseI (x : M) : Injective (mfderiv IM IG init x) :=
    injective_mfderiv_referenceGraph ((hu x).mdifferentiableAt (by simp))
      ((hb x).mdifferentiableAt (by simp)) (hi x) δ
  have axes := actualHeightColumns_vertical_contMDiff (N := d+(m+1)) rfl data f u b δ hu hb hi door weak mem
  have weakSmooth (j : Fin k) : ContMDiff IM IG ∞ (fun x => data.weight j x • (cols).weak j x) :=
    contMDiffOn_univ.mp (actualHeightColumns_weighted_weak_contMDiffOn (N := d+(m+1)) rfl data f u b δ hf hfI hu hi door weak mem
      univ j (hw j).contMDiffOn)
  have valid := actualGraphColumns_valid data f u b δ hu hb hi door weak mem val unitW
  have act := postPulseReadersOfValidHistory (data := data) («cols» := cols) (F := init) (valid := valid)
    (rp := rp) (r := r) (slope := slope) (up := up) base baseI doors amp phase axes.1 axes.2
    weight weakSmooth pulseAmp pulsePhase
  constructor
  · intro j
    let v := fun x => principalGraphAxis (actualGraphSlope u b δ hi x) j
    have h := act v (actualPrincipalGraphAxis_contMDiff u b δ hu hb hi j)
    apply contMDiffOn_univ.mp
    apply h.contMDiffOn.congr
    intro x _
    change readPair x ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) j)
      (0 : normalSpace (I := IM) f x) = (runGraph (m+1)).G x (v x)
    rw [map_zero,add_zero,graphVerticalReader_basis] <;> rfl
  · intro v hv
    let T := fun x => normalTransport (n := n) f u x (v x : V)
    have hT : ContMDiff IM IV ∞ T := polar_on_smooth door hf hu hfI _ hv
    let inc := (graphLeft d (m+1)).toContinuousLinearMap
    have h := act (fun x => inc (T x)) (inc.contDiff.comp_contMDiff hT)
    apply contMDiffOn_univ.mp
    apply h.contMDiffOn.congr
    intro x _
    change readPair x (0:Q) (v x) = (runGraph (m+1)).G x (inc (T x))
    rw [map_zero,zero_add]
    apply congrArg (fun a : G => (runGraph (m+1)).G x a)
    change inc (horizontalPolarReader f u door x (v x) : V) = inc (T x)
    apply congrArg (fun a : V => inc a)
    change (actualNormalPolarEquiv (normalSpace (I := IM) u x) (normalSpace (I := IM) f x)
      (door x) (v x) : V) = normalTransport (n := n) f u x (v x : V)
    unfold normalTransport
    rw [←actualNormalPolarEquiv_operator _ _ (door x)]
    simp [ContinuousLinearMap.comp_apply]

#print axioms realized_terminal_readers_smooth
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
