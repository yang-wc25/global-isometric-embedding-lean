import CriticalEmbedding.Coefficients.NativeOrdinarySchurNormal
import CriticalEmbedding.Coefficients.NativeOrdinarySchurTransport
import CriticalEmbedding.Coefficients.NativeFixedValueDirectionEval
import CriticalEmbedding.Coefficients.NativeSignedMarkNeighborhood
import CriticalEmbedding.Coefficients.NativeMaterialSignedNeighborhood
import CriticalEmbedding.Coefficients.NativePencilOpening

/-!
# Moving ordinary right and left rows on a material chart

Extracts `MaterialKernelPatch.originalMovingRows` and its rectangular-Schur
constructor `original_moving_rows_of_reference_of_schur` out of the
`RawSignedProgram` layer so it compiles with minimal parameters.
-/

noncomputable section
set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option profiler true
set_option profiler.threshold 50
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open CriticalEmbedding.NewBatch01 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical BigOperators ContDiff InnerProductSpace Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Incidence.FundedGraph hiding leftAt rightAt
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  let _ : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
attribute [local instance] ordinarySpectrumOldNorm ordinarySpectrumOldSpace ordinarySpectrumOldFinite
  ordinarySpectrumStressNorm ordinarySpectrumStressSpace ordinarySpectrumStressFinite
  ordinarySpectrumSprayTorusChart ordinaryFormAddGroup

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)}

local notation "Nrm" => normalSpace (I := IM) f

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)

attribute [local instance] NewBatch05.realAngleChartedSpace

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Cov" => (Model →L[ℝ] ℝ)

open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)

attribute [local irreducible] MaterialKernelPatch.cubicCompression
  MaterialKernelPatch.cubicOperator MaterialKernelPatch.cotangentReindex
  intrinsicTerminalSchur

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation:max "Forms" basisArg:arg patchData:arg s:arg =>
  materialCubicHeld (MaterialKernelPatch.cubicOperator (b := basisArg) (P := patchData) s)

local notation:max "MarkAt" q:arg x:arg => (x,Prod.snd (P.rawRead (q,x)))
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm

local notation "ChartParam" => (Parameter × ChartSpace)
local notation:max "MarkCmp" c:arg hc:arg im:arg => AtCompression (c).1 (c).2 hc im
local notation:max "MarkTensor" c:arg hc:arg im:arg => P.nativeStressAtMark b (c).1 (c).2 hc im
local notation:max "MarkCot" c:arg hc:arg =>
  P.cotangentReindex (MarkAt (c).1 (c).2) (P.within_support (materialRawDecode (n := n) (c).1,(c).2) hc)
local notation:max "MarkForms" c:arg => Forms b P (MarkAt (c).1 (c).2)
local notation:max "MarkRiesz" c:arg h:arg im:arg => originalOpeningRiesz (MarkForms c) (MarkCmp c h im)
local notation:max "LeftSpace" c:arg h:arg im:arg => CubicKernelCoordinates (Module.Dual ℝ (MarkCmp c h im).ker)

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Joint functions of the real sphere parameter, material mark and
reference time. The same left coefficients are read through the
original moving stress kernel isomorphism. -/
def MaterialKernelPatch.originalMovingRows
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (time : T) (ξ : T → Cov) (r : T → Fin 2 → Cov) (l : T → Fin 2 → LeftSpace c hc imm) : Prop :=
  ∃ (angle : ChartParam×T → Cov) (right : ChartParam×T → Fin 2 → Cov)
      (left : ChartParam×T → Fin 2 → LeftSpace c hc imm),
    (∀ᶠ t in 𝓝 time,angle (c,t)=ξ t ∧ right (c,t)=r t ∧ left (c,t)=l t) ∧
    ∀ᶠ y in 𝓝 (c,time), ∃ h : y.1∈P.rawSource,
      let Q := fun i => (MarkTensor y.1 h imm) (P.varyingStressEquiv b c.1 c.2 hc y.1.1 y.1.2 h imm
        ((MarkRiesz c hc imm).symm (left y i)))
      let original := (rightAt (MarkForms y.1) (MarkCmp y.1 h imm) (angle y)).map (MarkCot y.1 h).toLinearMap
      let mark := sprayMark ord (μ y.1.2)
      ContDiffAt ℝ ∞ angle y ∧ (∀ i,ContDiffAt ℝ ∞ (fun v => right v i) y) ∧
      (∀ i,ContDiffAt ℝ ∞ (fun v => left v i) y) ∧
      finrank ℝ (rightAt (MarkForms y.1) (MarkCmp y.1 h imm) (angle y))=
        finrank ℝ (rightAt (MarkForms c) (MarkCmp c hc imm) (ξ y.2)) ∧
      (∀ i,right y i ∈ rightAt (MarkForms y.1) (MarkCmp y.1 h imm) (angle y)) ∧
      (∀ i,(MarkCot y.1 h) (right y i)∈original) ∧
      ∀ i η,originalPolarRow mark.1 ((MarkCot y.1 h) (angle y)) η (Q i).val=0

/-- Rectangular-Schur version of `original_moving_rows_of_reference` without
requiring a square pencil dimension equality. -/
theorem MaterialKernelPatch.original_moving_rows_of_reference_of_schur
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (K : Submodule ℝ Cov) (u : Cov)
    (time : T) (ψ : T → K) (r : T → Fin 2 → Cov) (l : T → Fin 2 → LeftSpace c hc imm)
    (onto : Surjective (intrinsicTerminalSchur (MarkForms c) K (MarkCmp c hc imm) (u+(ψ time:Cov))))
    (ref : ∀ᶠ t in 𝓝 time,
      let ξ := u+(ψ t:Cov)
      let right := (rightAt (MarkForms c) (MarkCmp c hc imm) ξ).map (MarkCot c hc).toLinearMap
      let Q := fun i => (MarkTensor c hc imm) ((MarkRiesz c hc imm).symm (l t i))
      ContDiffAt ℝ ∞ ψ t ∧ (∀ i,ContDiffAt ℝ ∞ (fun v => r v i) t) ∧
        (∀ i,ContDiffAt ℝ ∞ (fun v => l v i) t) ∧ (∀ i,(MarkCot c hc) (r t i)∈right) ∧
        ∀ i η,originalPolarRow (sprayMark ord (μ c.2)).1 ((MarkCot c hc) ξ) η (Q i).val=0) :
    P.originalMovingRows b c hc imm time (fun t => u+(ψ t:Cov)) r l := by
  let C₀ := MarkCmp c hc imm
  let riesz := MarkRiesz c hc imm
  let β := normedFinBasis Cov
  let γ := normedKerFinBasis (MarkForms c) C₀
  obtain ⟨F, hF_sm, hF_read, _⟩ :=
    P.fixed_value_direction_eval_scalar b width spray c.1 c.2 hc imm hf hflag hsite
      (fun i => β i) (fun r => γ r)
  have hbar := fun (w : ChartParam) (hw : w ∈ P.rawSource) =>
    P.varyingStressEquiv_eval_linear_barrier b c.1 c.2 hc w.1 w.2 hw imm
  have he_repr : ∀ (w : ChartParam) (hw : w ∈ P.rawSource) u' v' (Q : C₀.ker),
      (P.varyingStressEquiv b c.1 c.2 hc w.1 w.2 hw imm Q).val.val u' v' =
        ∑ r', γ.coord r' Q * (P.varyingStressEquiv b c.1 c.2 hc w.1 w.2 hw imm (γ r')).val.val u' v' := by
    intro w hw u' v' Q
    obtain ⟨_, h0, hadd, hsmul⟩ := hbar w hw
    exact eval_repr_of_linear_barrier γ
      (fun t => (P.varyingStressEquiv b c.1 c.2 hc w.1 w.2 hw imm t).val.val u' v')
      (h0 0 (fun _ _ => rfl) u' v')
      (fun a₁ a₂ => hadd a₁ a₂ (a₁ + a₂) (fun _ _ => rfl) u' v')
      (fun r₀ a₁ => hsmul r₀ a₁ (r₀ • a₁) (fun _ _ => rfl) u' v') Q
  refine transport_rows_of_scalar (Z := ChartParam) (T := T) (X := Cov) (E := Fin (n - 1) → ℝ)
    (Y := fun p => TangentSpace IM (sprayMark ord (μ p.2)).1 →L[ℝ] ℝ)
    P.rawSource P.raw_submersion.1 c hc
    (fun w => MarkForms w) (fun w hw => MarkCmp w hw imm)
    β γ
    (fun w hw Q => P.varyingStressEquiv b c.1 c.2 hc w.1 w.2 hw imm Q)
    (P.varyingStressEquiv_self b c.1 c.2 hc imm)
    (fun w hw => (hbar w hw).1)
    he_repr F hF_sm (fun w hw i j r' => hF_read w.1 w.2 hw i j r')
    K u time ψ r l onto
    (fun p h => MarkCot p h)
    (fun p h χ η z => originalPolarRow (sprayMark ord (μ p.2)).1 ((MarkCot p h) χ) η
      ((MarkTensor p h imm) (P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 h imm (riesz.symm z))).val)
    (fun p h χ v z =>
      (P.compression_pencil_reads b p.1 (MarkAt p.1 p.2) h imm).choose_spec.1
        (P.varyingStressEquiv b c.1 c.2 hc p.1 p.2 h imm (riesz.symm z)) χ v)
    ?_
  filter_upwards [ref] with t h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i η => ?_⟩
  rw [P.varyingStressEquiv_self]
  exact h.2.2.2.2 i η

/-- Both original null equations and all three functions are preserved
along the reference angular curve. The nearby material operator is
supplied by the physical spray. -/
theorem MaterialKernelPatch.original_moving_rows_of_reference
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (c : ChartParam) (hc : c∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (K : Submodule ℝ Cov) (u : Cov)
    (time : T) (ψ : T → K) (r : T → Fin 2 → Cov) (l : T → Fin 2 → LeftSpace c hc imm)
    (_square : finrank ℝ (MarkCmp c hc imm).ker=finrank ℝ Cov)
    (onto : Surjective (intrinsicTerminalSchur (MarkForms c) K (MarkCmp c hc imm) (u+(ψ time:Cov))))
    (ref : ∀ᶠ t in 𝓝 time,
      let ξ := u+(ψ t:Cov)
      let right := (rightAt (MarkForms c) (MarkCmp c hc imm) ξ).map (MarkCot c hc).toLinearMap
      let Q := fun i => (MarkTensor c hc imm) ((MarkRiesz c hc imm).symm (l t i))
      ContDiffAt ℝ ∞ ψ t ∧ (∀ i,ContDiffAt ℝ ∞ (fun v => r v i) t) ∧
        (∀ i,ContDiffAt ℝ ∞ (fun v => l v i) t) ∧ (∀ i,(MarkCot c hc) (r t i)∈right) ∧
        ∀ i η,originalPolarRow (sprayMark ord (μ c.2)).1 ((MarkCot c hc) ξ) η (Q i).val=0) :
    P.originalMovingRows b c hc imm time (fun t => u+(ψ t:Cov)) r l :=
  P.original_moving_rows_of_reference_of_schur b width spray c hc imm hf hflag hsite
    K u time ψ r l onto ref

end MaterialPatchProofs

#print axioms MaterialKernelPatch.originalMovingRows
#print axioms MaterialKernelPatch.original_moving_rows_of_reference_of_schur
#print axioms MaterialKernelPatch.original_moving_rows_of_reference

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
