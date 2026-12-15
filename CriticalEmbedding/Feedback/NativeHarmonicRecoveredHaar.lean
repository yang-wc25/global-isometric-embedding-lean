import CriticalEmbedding.Feedback.NativeHarmonicSampledHaar

/-!
# The sampled Haar room on the original installed history

The recovered stress keeps the original material point, torus phase and
incoming pulse. Its closed representative is used only for the shell.
-/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing Convergence.RegisteredGridSpectrum CriticalEmbedding.NewBatch09
open Endpoint.PrimaryGaussianTransport NewBatch01 NewBatch06 Correction.IntegerCarriers
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Incidence Incidence.OldRows Incidence.OldClassification NativeStress Stress
open scoped Classical ContDiff Topology BigOperators NNReal MeasureTheory
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

universe uM uL

variable {n : ℕ} {M : Type uM} {L : Type uL} [Fintype L] [DecidableEq L]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [T2Space M] [CompactSpace M]

local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {t : ℝ // 0 < t}
section Reports
open Metric

local notation "X" => CriticalEmbedding.E n
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {atlas : BufferedScalarAtlas L n M} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {chart : L → M} {shellRadius : ℝ}
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

variable {labels : Fin (criticalDim n-n) ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {ledger : OriginalTerminalTemplates (names:=labels) (atlas:=atlas) (g:=g) (spray:=spray)
    (q:=parameter) (fields:=fields) (registeredMaterialTensor n) basis₀ chart
    (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (fun _ _ k ↦ nativeSamplingUnitBall k) shellRadius}

open Convergence.RegisteredGridSpectrum


local notation "Vg" => StressCoordinateModel n
local notation "RawSpace" => (CriticalEmbedding.E (inv.beforePulse+1) × ReferenceAmbient n)
local notation "Output" => CriticalEmbedding.E (criticalDim n-n)
local notation "Host" => (HeldChartMark Model (n/20) × Vg)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,Model) M)
local notation "Nrm" => normalSpace (I:=𝓘(ℝ,Model)) f

variable {δ₀ : ℝ} {positive : 0 < δ₀} {tiny : δ₀ ≤ shellRadius}
  (bank : ledger.Anchors δ₀ positive tiny)

variable (χ : RetainedSite n (inv.beforePulse+1) → M → ℝ)
  (strength : ℝ) (u : M → ReferenceAmbient n)
  (height : M → CriticalEmbedding.E (inv.beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,CriticalEmbedding.E (inv.beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,Model) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n:=n) f u)

local notation "mem₄" => (fun (i : Fin 4) (x : M) _ ↦ fields.2.2.2.1 i x)
local notation "bound₄" => (fun i x ↦ (fields.2.1 i x).2)
local notation "unit₄" => fields.2.2.2.2.1
local notation "recipe" => innerPulseRecipe inv raw z m ρ θ ds χ ε strength weight
local notation "initialGraph" => Reference.referenceGraph u height h₀
local notation "columns" => actualGraphColumns recipe f u height h₀ hi door weak mem₄
local notation "valid" => actualGraphColumns_valid recipe f u height h₀ hu hh hi door weak mem₄ bound₄ unit₄

variable (radii : Fin inv.beforePulse → Scale) (slopes : Fin inv.beforePulse → ℝ)
  (pulseWidth : Scale) (pulseSlope : ℝ)
local notation "history" => realize (n:=n) recipe columns initialGraph radii slopes pulseWidth pulseSlope
variable (gap : ∀ j ≤ inv.beforePulse, ProjectionDoor (n:=n) (history j).F (history (j+1)).F)
local notation "prior" => history inv.beforePulse
local notation "incoming" => incomingPulseMark recipe columns initialGraph prior valid
  (realize_carries recipe columns initialGraph radii slopes pulseWidth pulseSlope valid gap inv.beforePulse) pulseWidth

/-- Recover every central unit stress from the same original history.
The output is independent of the subsequent Haar labels and radial packet. -/
theorem native_sampled_kernel_from_history
    (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,Model) (chart i))
    (hf : ∀ l, ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Fin (inv.beforePulse+1) → ℝ) ∞
      (terminalSolvedScalars inv raw z m ρ θ ds ε))
    (i : L) (x : M) (hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source)
    (member : x ∈ originalCutoffBody atlas chart i) (terminalWidth : Scale)
    (δkernel : ℝ)
    (recovery : NominalUnitKernelRecoveryAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B spray parameter bound₄ (chart i) (registeredMaterialTensor n) g
      (originalCutoffBody atlas chart i) (criticalDim n-n) δkernel δ₀)
    (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm u)
    (row : Vg →L[ℝ] Output) :
    let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (terminalWidth:ℝ) x
    let time := (pulseWidth:ℝ)⁻¹*recipe.pulsePhase x
    let kernel := (materialAmbientKernel inv raw z m ρ sf θ d ds ε δ C code (f:=f)
      (fun (_ : OldLine n) (_ : M×ℝ) ↦ 1) B (materialRawDecode parameter)
      (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) terminalWidth x,incoming x) : Set (Old x))
    let tensor := registeredMaterialTensor n
    let mark := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,time)
    let stamp := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,nominalPulseRepresentative time)
    let core := nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B parameter bound₄ (chart i) tensor g
      (originalCutoffBody atlas chart i)
    let shape := nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ ↦ 1) B spray parameter bound₄ (chart i) tensor
    let frame := completeObservationMap labels (Nrm x) (frames x)
    ‖row-frame.comp (shape mark)‖ ≤ δkernel →
    ∀ v ∈ row.ker,
      let lifted := (originalChartTensorEquiv tensor hx).symm v
      stressMetricForm g x lifted lifted = 1 →
      ∃ Q : Old x, stressMetricForm g x Q Q = 1 ∧ Q ∈ kernel ∧
        (stamp,originalChartTensorEquiv tensor hx Q) ∈ core ∧
        ‖v-originalChartTensorEquiv tensor hx Q‖ < δ₀ := by
  intro angle time kernel tensor mark stamp core shape frame near v null lifted unit
  have inside : originalCutoffBody atlas chart i ⊆ (extChartAt 𝓘(ℝ,Model) (chart i)).source :=
    originalCutoffBody_source atlas chart i
      (by simpa only [←charts i] using atlas.supportCutoff i)
  exact original_terminal_kernel_recovery_at
    (b:=basis₀) («D»:=inv) (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
    (σ:=χ) (strength:=strength) (weight:=weight)
    (u:=u) (height:=height) (h₀:=h₀) (hu:=hu) (hh:=hh) (hi:=hi) (door:=door)
    (weak:=weak) (fields:=fields) (radii:=radii) (slopes:=slopes)
    (rp:=pulseWidth) (up:=pulseSlope) (gap:=gap)
    (Radii:=fun _ _ ↦ 1) (baseField:=B) (spray:=spray) (parameter:=parameter)
    (bounded:=bound₄) (c:=chart i) (j:=tensor)
    g (originalCutoffBody atlas chart i) inside hf solved δkernel δ₀ recovery
    x member hx terminalWidth labels (frames x) row near v null unit

/-- Construct the room using the original history's recovered stresses. -/
theorem native_sampled_haar_room_from_history
    (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,Model) (chart i))
    (hf : ∀ l, ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Fin (inv.beforePulse+1) → ℝ) ∞
      (terminalSolvedScalars inv raw z m ρ θ ds ε))
    (i : L) (x : M) (hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source)
    (member : x ∈ originalCutoffBody atlas chart i) (terminalWidth : Scale)
    (δkernel δread : ℝ) (anchorPrecision : δread ≤ δ₀) (kernelPrecision : δread ≤ δkernel)
    (recovery : NominalUnitKernelRecoveryAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B spray parameter bound₄ (chart i) (registeredMaterialTensor n) g
      (originalCutoffBody atlas chart i) (criticalDim n-n) δkernel δ₀)
    (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm u)
    {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Vg (criticalDim n-n) F e σ)
    (y : Model) (atN : y ∈ N.domain)
    (stress : N.stress = registeredMaterialTensor n)
    (metric : N.metric = fun _ => registeredStressCoordinateMetric n)
    (demand : Model → StrongDual ℝ Vg) (t : Pos) (fits : 2*(t:ℝ) ≤ δ₀)
    (force : EqOn N.forcing demand (Metric.closedBall y t))
    (graph : KernelAtlasChart N.row (N.row y).ker y)
    (into : graph.domain ⊆ N.domain)
    (coordinates : graph.coordinates = (N.row y).ker.orthogonalProjectionOnto)
    (inclusion : ∀ z ∈ graph.domain, ‖graph.inclusion z‖ ≤ 2)
    (domain : Metric.closedBall y (2*(t:ℝ)) ⊆ graph.domain)
    (angular : Pos) (below : (angular:ℝ) ≤ shellRadius) :
    let angle := centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (terminalWidth:ℝ) x
    let time := (pulseWidth:ℝ)⁻¹*recipe.pulsePhase x
    let kernel := (materialAmbientKernel inv raw z m ρ sf θ d ds ε δ C code (f:=f)
      (fun (_ : OldLine n) (_ : M×ℝ) ↦ 1) B (materialRawDecode parameter)
      (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) terminalWidth x,incoming x) : Set (Old x))
    let tensor := registeredMaterialTensor n
    let mark := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,time)
    let stamp := ((extChartAt 𝓘(ℝ,Model) (chart i)) x,angle,nominalPulseRepresentative time)
    let core := nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor g
      (originalCutoffBody atlas chart i)
    let shape := nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor
    let fast := nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart i) tensor
    let frame := completeObservationMap labels (Nrm x) (frames x)
    let nominal := (frame.comp (shape mark),
      ((ContinuousLinearMap.compL ℝ Vg RawSpace Output) frame).comp (fast mark))
    let E := Metric.closedBall y (2*(t:ℝ))
    (∀ z ∈ E, _root_.dist (N.row z,fderiv ℝ N.row z) nominal < δread) →
    let laws := fun (_ : core) k ↦ (volume : Measure (NativeMarkSource 96 k))
    let bodies := fun (_ : core) k ↦ nativeSamplingUnitBall k
    ∃ P : MaterialHaarRoom laws bodies N y,
      P.graph = graph ∧ P.window = Metric.ball y t ∧ EqOn N.forcing demand P.window ∧
      (P.menu y P.atCenter).Signed ∧
      ∃ menu : bank.HaarMenu hx stamp kernel frames P angular,
        Nonempty (menu.WindowReceipt bank hx stamp kernel frames demand) ∧
        menu.CommonPair bank hx stamp kernel frames nominal ∧
        menu.RegisteredRawWindow bank hx stamp kernel frames ∧
        ∀ j : Fin P.count,
          let l := (menu.index j).val
          ∃ v ∈ (N.row y).ker, ∃ live : l.1.val.core ×ˢ orthogonalOutputActions Output,
          ∃ member : live ∈ (bank.family i true l.1).window l.2,
            let addr := bank.matched l live member
            addr.physicalAt ledger x hx stamp kernel frames v ∧ addr.nominalJetPair ledger = nominal := by
  intro angle time kernel tensor mark stamp core shape fast frame nominal E nearAt laws bodies
  have inside : originalCutoffBody atlas chart i ⊆ (extChartAt 𝓘(ℝ,Model) (chart i)).source :=
    originalCutoffBody_source atlas chart i
      (by simpa only [←charts i] using atlas.supportCutoff i)
  have center := nearAt y (Metric.mem_closedBall_self (by positivity))
  have rowNear : ‖N.row y-frame.comp (shape mark)‖ ≤ δkernel := by
    change max (_root_.dist (N.row y) (frame.comp (shape mark)))
      (_root_.dist (fderiv ℝ N.row y)
        (((ContinuousLinearMap.compL ℝ Vg RawSpace Output) frame).comp (fast mark))) < δread at center
    have first := (lt_of_le_of_lt (le_max_left _ _) center).le.trans kernelPrecision
    simpa only [dist_eq_norm] using first
  have recovered := native_sampled_kernel_from_history
    (χ:=χ) (strength:=strength) (u:=u) (height:=height) (h₀:=h₀)
    (hu:=hu) (hh:=hh) (hi:=hi) (door:=door)
    (radii:=radii) (slopes:=slopes) (pulseWidth:=pulseWidth) (pulseSlope:=pulseSlope) (gap:=gap)
    charts hf solved i x hx member terminalWidth δkernel recovery frames (N.row y) rowNear
  exact native_sampled_haar_room bank i x hx angle time kernel frames N y atN stress metric
    demand t fits force graph into coordinates inclusion domain angular below
    (fun z hz ↦ (nearAt z hz).trans_le anchorPrecision) recovered

end Reports
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

#print axioms CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.native_sampled_kernel_from_history
#print axioms CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.native_sampled_haar_room_from_history
