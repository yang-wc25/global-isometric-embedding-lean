import CriticalEmbedding.Coefficients.NativeElectedHistoryBalance
import CriticalEmbedding.Coefficients.OriginalHeldPencil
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

/-- Evaluate the actual terminal split in the final target.  The
vertical basis and horizontal weak inclusion give the two components
of the very same graph reader used in the recursive transport. -/
theorem realized_funded_terminal_readers_smooth {N : ℕ} (J : G ≃ₗᵢ[ℝ] CriticalEmbedding.E N)
    (hf : ContMDiff IM IV ∞ f) (hfI : ∀ x,Injective (mfderiv IM IV f x))
    (amp : ∀ i,ContMDiff IM IR ∞ (data.amplitude i)) (phase : ∀ i,ContMDiff IM IR ∞ (data.phase i))
    (weight : ∀ i,ContMDiff IM IR ∞ (data.weight i))
    (hw : ∀ i,ContMDiff IM IV ∞ (fun x => data.weight i x • weak i x))
    (pulseAmp : ContMDiff IM IR ∞ data.pulseAmplitude) (pulsePhase : ContMDiff IM IR ∞ data.pulsePhase) :
    let L := fun x => J.toLinearIsometry.comp
      (HistoryCoordinates.realizedTerminalSplit data f u b δ hu hb hi door weak mem val unitW
        r slope rp up doors x)
    (∀ j : Fin (m+1), ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E N) ∞
      (fun x => fundedTerminalNamedAxis (L x) j)) ∧
    ∀ v : (x : M) → normalSpace (I := IM) f x,
      ContMDiff IM IV ∞ (fun x => (v x : V)) →
        ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E N) ∞ (fun x => fundedTerminalWeakReader (L x) (v x)) := by
  intro L
  obtain ⟨named,transport⟩ := realized_terminal_readers_smooth data f u b δ hu hb hi door weak mem val unitW
    r slope rp up doors hf hfI amp phase weight hw pulseAmp pulsePhase
  let P := J.toContinuousLinearEquiv.toContinuousLinearMap
  exact ⟨fun j => P.contDiff.comp_contMDiff (named j),
    fun v hv => P.contDiff.comp_contMDiff (transport v hv)⟩

#print axioms realized_terminal_readers_smooth
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

namespace HistoryCoordinates

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open Installation.FiniteInstallationFamily

local notation "Pulse" => Icc (0 : ℝ) 1
local notation "Raw" => (Fin (4*n) → FourEnergy →L[ℝ] Amb)
open scoped Manifold
open NativeStress
private abbrev terminalRawDecode :
    (Fin (Module.finrank ℝ Raw) → ℝ) ≃L[ℝ] Raw :=
  (Module.finBasis ℝ Raw).equivFun.toContinuousLinearEquiv.symm

local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => le_of_lt (And.left (And.right (materialPulseInterval 4)))
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Q" => ((n-2)*(n-1)/2)

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => innerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (terminalRawDecode (n := n) q) pulse
local notation "TreadEnergy" B:arg energySpray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B energySpray (terminalRawDecode (n := n) q) pulse


abbrev solvedWindow (e : ℝ) : Prop :=
  let layout := CoupledQuint.measuring pos «D».name
    (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin («D».beforePulse+1)) =>
    restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
  (∀ y : PaidMark n M lowerₚ upperₚ,∀ form : originalHeldForms y.1
      (nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code e y),form ≠ 0 →
    n/8≤sigPos form.val.toQuadraticMap ∧ n/8≤sigNeg form.val.toQuadraticMap) ∧
  ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (solvedScalarFamily layout ds base e) ∧
  ∀ x,couplingOperator (layout.operator ds) (e,x) (solvedScalarFamily layout ds base e x)=base x

variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (energySpray : SliceCoordinates.HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

local notation "H₁" => Hdebit ε ratios rp rt strength
local notation "physical" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Th" t:arg => Tread B spray q t
local notation "ThEnergy" t:arg => TreadEnergy B energySpray q t

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable {energySpray}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((innerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields
    (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u)

private abbrev installedWindowRecipe : Recipe M «D».beforePulse 4 :=
  ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight χ
        (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
        strength i.castSucc } : Recipe M «D».beforePulse 4)
local notation "innerData" => installedWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => (And.left (And.right (And.right (And.right fields)))) i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initial" => referenceGraph u physicalHeight s
local notation "columns" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "valid" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))

local notation "α" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "st" => realize (n := n) innerData columns initial width α pulseWidth αp
variable (doors : ∀ j≤«D».beforePulse,
  let recipe₀ :=
    ({ (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
        amplitude := fun i => physicalDonorWeight χ
          (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
          strength i.castSucc } : Recipe M «D».beforePulse 4)
  let cols₀ := actualGraphColumns recipe₀ f u (inventoryHeight «D» height) s
    place.immersive place.door weak (fun i x _ => (And.left (And.right (And.right (And.right fields)))) i x)
  let hist₀ := realize (n := n) recipe₀ cols₀ (referenceGraph u (inventoryHeight «D» height) s)
    width (fun i => A*ratios i) pulseWidth (A*rp)
  ProjectionDoor (n := n) (hist₀ j).F (hist₀ (j+1)).F)
local notation "carry" => realize_carries innerData columns initial width α pulseWidth αp valid doors bCount
local notation "prior" => st bCount
local notation "speed" => incomingPulseMark innerData columns initial prior valid carry pulseWidth
local notation "time" => (fun x : M => physicalPulseCoordinate (And.left (And.right (materialPulseInterval 4))) (speed x))
local notation "table" => Th time
local notation "tableEnergy" => ThEnergy time
local notation "paid" => criticalHistoryColumns «D» h₇ columns
local notation "Target" => CriticalEmbedding.E (criticalDim n)

include hh doors in
/-- The signed solution supplies both sets of phases of the native
recipe. The immersion of each successor is paid by its true polar door. -/
theorem prefix_smooth_immersions
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : solvedWindow «D» raw z m ρ θ d ds δ C code ε) :
    ∀ j≤bCount+1,
      let F := historyMap (n := n) innerData paid physical width α pulseWidth αp j
      ContMDiff IM 𝓘(ℝ,Target) ∞ F ∧ ∀ x,Injective (mfderiv IM 𝓘(ℝ,Target) F x) := by
  have realDoors := (critical_history_doors «D» h₇ innerData columns u height s width α pulseWidth αp).mpr doors
  have φ := contMDiff_pi_module_iff.mp solved.2.1
  have axes := actualHeightColumns_vertical_contMDiff (inventory_target_size (M := M) (n := n) (pos := pos) «D») innerData f u physicalHeight s
    place.smooth (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  have moved (i : Fin 4) : ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => (innerData).weight i x • (paid).weak i x) :=
    contMDiffOn_univ.mp (actualHeightColumns_weighted_weak_contMDiffOn (inventory_target_size (M := M) (n := n) (pos := pos) «D»)
      innerData f u physicalHeight s refSmooth refImm place.smooth place.immersive place.door weak member₄
      univ i (fields.2.2.2.2.2 i).contMDiffOn)
  have amp (i : Fin bCount) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((innerData).amplitude i) :=
    physicalDonorWeight_smooth χ regular ranged upperSiteLabel hs i.castSucc
  have smooth := realized_history_maps_smooth innerData paid physical width α pulseWidth αp
    place.graph_smooth place.graph_immersive realDoors amp (fun i => φ i.castSucc) axes.1 axes.2
    fields.1 moved contMDiff_const (φ (Fin.last bCount))
  have inj := realized_history_immersions innerData paid physical width α pulseWidth αp place.graph_immersive realDoors
  exact fun j hj => ⟨smooth j hj,inj j hj⟩

local notation "lastLift" => (fun x : M => LinearIsometry.comp
  (LinearIsometryEquiv.toLinearIsometry (inventoryGraphCoordinates «D» h₇))
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => And.right ((And.left (And.right fields)) i x)) (And.left (And.right (And.right (And.right (And.right fields)))))
    width α pulseWidth αp doors x))

/-- Smoothness of the actual lifted fields, including both harmonic
pairs after their common reference field has been transported by the
last realized graph polar. -/
theorem carried_harmonics_smooth
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : solvedWindow «D» raw z m ρ θ d ds δ C code ε) :
    (∀ j : Fin (bCount+1),ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => fundedTerminalNamedAxis (lastLift x) j)) ∧
    ∀ (i : OldLine n) (a : Fin 2),
      ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => fundedTerminalWeakReader (lastLift x) ((table).cosAccel i x a)) ∧
      ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => fundedTerminalWeakReader (lastLift x) ((table).sinAccel i x a)) := by
  have φ := contMDiff_pi_module_iff.mp solved.2.1
  have amp (j : Fin bCount) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((innerData).amplitude j) :=
    physicalDonorWeight_smooth χ regular ranged upperSiteLabel hs j.castSucc
  obtain ⟨named,transport⟩ := realized_funded_terminal_readers_smooth innerData f u physicalHeight s place.smooth
    (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2)
    fields.2.2.2.2.1 width α pulseWidth αp doors (inventoryGraphCoordinates «D» h₇) refSmooth refImm amp (fun i => φ i.castSucc)
    fields.1 fields.2.2.2.2.2 contMDiff_const (φ (Fin.last bCount))
  have ht := normalized_incoming_smooth innerData columns initial prior valid carry pulseWidth fields.1 (φ (Fin.last bCount))
  refine ⟨named,?_⟩
  intro i a
  have pair := elected_slice_harmonics_smooth «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray
    (terminalRawDecode (n := n) q) time ht i a
  exact ⟨transport (fun x => (table).cosAccel i x a) pair.1,
    transport (fun x => (table).sinAccel i x a) pair.2⟩

theorem carried_harmonics_smoothOfEnergy
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hs : 0<strength) (solved : solvedWindow «D» raw z m ρ θ d ds δ C code ε) :
    (∀ j : Fin (bCount+1),ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => fundedTerminalNamedAxis (lastLift x) j)) ∧
    ∀ (i : OldLine n) (a : Fin 2),
      ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => fundedTerminalWeakReader (lastLift x) ((tableEnergy).cosAccel i x a)) ∧
      ContMDiff IM 𝓘(ℝ,Target) ∞ (fun x => fundedTerminalWeakReader (lastLift x) ((tableEnergy).sinAccel i x a)) := by
  have φ := contMDiff_pi_module_iff.mp solved.2.1
  have amp (j : Fin bCount) : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ((innerData).amplitude j) :=
    physicalDonorWeight_smooth χ regular ranged upperSiteLabel hs j.castSucc
  obtain ⟨named,transport⟩ := realized_funded_terminal_readers_smooth innerData f u physicalHeight s place.smooth
    (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2)
    fields.2.2.2.2.1 width α pulseWidth αp doors (inventoryGraphCoordinates «D» h₇) refSmooth refImm amp (fun i => φ i.castSucc)
    fields.1 fields.2.2.2.2.2 contMDiff_const (φ (Fin.last bCount))
  have ht := normalized_incoming_smooth innerData columns initial prior valid carry pulseWidth fields.1 (φ (Fin.last bCount))
  refine ⟨named,?_⟩
  intro i a
  have pair := elected_slice_harmonics_smoothOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B energySpray
    (terminalRawDecode (n := n) q) time ht i a
  exact ⟨transport (fun x => (tableEnergy).cosAccel i x a) pair.1,
    transport (fun x => (tableEnergy).sinAccel i x a) pair.2⟩

end HistoryCoordinates
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
