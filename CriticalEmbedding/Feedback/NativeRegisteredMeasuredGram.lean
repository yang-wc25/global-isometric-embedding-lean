import CriticalEmbedding.Feedback.NativeHarmonicRecoveredHaar

/-!
# Signed Gram data before the interpolated chart

The price for the full metric row applies before selecting a normal chart.
Its surjectivity gives a measured unit stress. The corresponding original
stress and the same output basis determine one live positive anchor. Its
sample reads the actual derivative at the center.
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

open Convergence.RegisteredGridSpectrum Module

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

open scoped MatrixOrder

private theorem measured_signed_phase
    (i : L) (l : bank.Label i true)
    (live : l.1.val.core ×ˢ orthogonalOutputActions Output)
    (hit : live ∈ (bank.family i true l.1).window l.2)
    (row : Vg →L[ℝ] Output) (jet : Model →L[ℝ] Vg →L[ℝ] Output)
    (v : Vg) (hv : ‖v-live.val.1.2‖ ≤ shellRadius)
    (close : _root_.dist (row,jet) ((bank.matched l live hit).nominalJetPair ledger) ≤ shellRadius) :
    ∃ a : StrongDual ℝ Model, ∃ right : Fin 2 → StrongDual ℝ Model, ∃ left : Fin 2 → Vg,
      let tensor := registeredMaterialTensor n
      let metric := registeredStressCoordinateMetric n
      let coords := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      let pair := nativePhysicalPair tensor metric coords row jet a right left
      (phaseRowGram pair.1 pair.2).PosDef ∧
      shellRadius < mixedStressCovector tensor a a v ∧
      finrank ℝ (mixedStressPencil tensor row a).ker = 2 ∧
      ∃ H : Matrix (Fin n) (Fin n) ℂ, NativePhysicalSampleAt tensor metric coords row jet a right left H ∧
        (phaseImaginaryWeight H).PosDef := by
  let addr := bank.matched l live hit
  let T := ledger.template i true l.1
  let family := bank.family i true l.1
  let cell := T.cell (family.index l.2)
  let src := T.source (family.index l.2).val
  have gap : _root_.dist (family.stem l.2) live.val ≤ shellRadius :=
    (family.stem_near l.2 live hit).le.trans (by linarith only [positive,tiny])
  have both : max (_root_.dist row (addr.nominalJetPair ledger).1)
      (_root_.dist jet (addr.nominalJetPair ledger).2) ≤ shellRadius := close
  have rowFit : ‖row-(addr.nominalJetPair ledger).1‖ ≤ shellRadius := by
    simpa only [dist_eq_norm] using (max_le_iff.mp both).1
  have jetFit : ‖jet-(addr.nominalJetPair ledger).2‖ ≤ shellRadius := by
    simpa only [dist_eq_norm] using (max_le_iff.mp both).2
  have test := T.haar_box (family.index l.2) live (family.inside l.2 hit)
    (family.stem l.2) gap row rowFit jet jetFit v hv (1:ℝ)
    (by simpa only [sub_self,abs_zero] using T.positive.le)
  let t : NativeMarkSource 96 cell.d := 0
  have ht : t ∈ nativeSamplingUnitBall cell.d := Metric.mem_closedBall_self zero_le_one
  obtain ⟨signed,rank,_,sample,imag,gram⟩ :=
    (test.2 shellRadius T.positive le_rfl).1 t ht
  let data := (family.stem l.2,(row,jet))
  let node := (data,cell.sectionPoint data + shellRadius • t)
  exact ⟨src.chart (1,cell.angle node),cell.right node,cell.left node,gram,
    (by simpa only [one_mul] using signed),rank,cell.hessian node,sample,imag⟩

/-- The paid reader first gives full rank of the measured row. Its own
kernel vector selects an original stress on the same incoming pulse.
A sample at the center of the fixed angular body supplies the positive
Gram and both null rows for this measured pair. -/
theorem native_measured_gram_from_history
    (charts : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt 𝓘(ℝ,Model) (chart i))
    (hf : ∀ l, ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,ℝ) ∞ (raw l))
    (solved : ContMDiff 𝓘(ℝ,Model) 𝓘(ℝ,Fin (inv.beforePulse+1) → ℝ) ∞
      (terminalSolvedScalars inv raw z m ρ θ ds ε))
    (i : L) (x : M) (hx : x ∈ (extChartAt 𝓘(ℝ,Model) (chart i)).source)
    (member : x ∈ originalCutoffBody atlas chart i) (terminalWidth : Scale)
    (δkernel δread δstar K : ℝ) (order : ℕ) (positiveOrder : 1 ≤ order)
    (starPos : 0 < δstar) (hle : δstar ≤ δread)
    (anchor : δstar ≤ δ₀) (kernelFit : δstar ≤ δkernel)
    (bought : NominalMeanReaderJetsAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B spray parameter bound₄ (chart i) (registeredMaterialTensor n) g
      (originalCutoffBody atlas chart i) (criticalDim n-n)
      (registeredStressCoordinateMetric n) order δread K)
    (recovery : NominalUnitKernelRecoveryAt basis₀ inv raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _ ↦ 1) B spray parameter bound₄ (chart i) (registeredMaterialTensor n) g
      (originalCutoffBody atlas chart i) (criticalDim n-n) δkernel δ₀)
    (frames : (u : M) → CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm u)
    (measured : Model → Vg →L[ℝ] Output) (y : Model) :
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
    let fast := nominalPacketDerivative basis₀ inv raw z m ρ sf θ d ds ε δ C code weight
      (fun _ _ ↦ 1) B spray parameter bound₄ (chart i) tensor
    let frame := completeObservationMap labels (Nrm x) (frames x)
    let nominal := (frame.comp (shape mark),
      ((ContinuousLinearMap.compL ℝ Vg RawSpace Output) frame).comp (fast mark))
    _root_.dist (measured y,fderiv ℝ measured y) nominal < δstar/2 →
    (∀ row : Vg →L[ℝ] Output, ‖row-nominal.1‖ < δstar →
      FullMetricRowJetPrice (registeredStressCoordinateMetric n) 1 K row) ∧
    ∃ a : StrongDual ℝ Model, ∃ right : Fin 2 → StrongDual ℝ Model, ∃ left : Fin 2 → Vg,
      let pair := nativePhysicalPair tensor (registeredStressCoordinateMetric n)
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (measured y) (fderiv ℝ measured y) a right left
      (phaseRowGram pair.1 pair.2).PosDef ∧
      ∃ v ∈ (measured y).ker,
        let lifted := (originalChartTensorEquiv tensor hx).symm v
        stressMetricForm g x lifted lifted = 1 ∧
        ∃ Q : Old x, stressMetricForm g x Q Q = 1 ∧ Q ∈ kernel ∧
          (stamp,originalChartTensorEquiv tensor hx Q) ∈ core ∧
          ‖v-originalChartTensorEquiv tensor hx Q‖ < δ₀ ∧
          ∃ l : bank.Label i true, ∃ live : l.1.val.core ×ˢ orthogonalOutputActions Output,
          ∃ hit : live ∈ (bank.family i true l.1).window l.2,
            let addr := bank.matched l live hit
            addr.mark = (stamp,originalChartTensorEquiv tensor hx Q) ∧
            addr.readsFrame ledger frames ∧ addr.nominalJetPair ledger = nominal ∧
            shellRadius < mixedStressCovector tensor a a v ∧
            finrank ℝ (mixedStressPencil tensor (measured y) a).ker = 2 ∧
            ∃ H : Matrix (Fin n) (Fin n) ℂ,
              NativePhysicalSampleAt tensor (registeredStressCoordinateMetric n)
                (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (measured y)
                (fderiv ℝ measured y) a right left H ∧ (phaseImaginaryWeight H).PosDef := by
  intro angle time kernel tensor mark stamp core shape fast frame nominal central
  have inside : originalCutoffBody atlas chart i ⊆ (extChartAt 𝓘(ℝ,Model) (chart i)).source :=
    originalCutoffBody_source atlas chart i
      (by simpa only [←charts i] using atlas.supportCutoff i)
  have reader (row : Vg →L[ℝ] Output) (under : ‖row-nominal.1‖ < δstar) :
      FullMetricRowJetPrice (registeredStressCoordinateMetric n) 1 K row := by
    have paid := original_terminal_mean_reader_jets_at
      (b:=basis₀) («D»:=inv) (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
      (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code)
      (σ:=χ) (strength:=strength) (weight:=weight) (rp:=pulseWidth)
      (Radii:=fun _ _ ↦ 1) (baseField:=B) (spray:=spray) (parameter:=parameter)
      (bounded:=bound₄) (c:=chart i) (j:=tensor)
      g (originalCutoffBody atlas chart i) inside hf solved (registeredStressCoordinateMetric n)
      order δread K bought x member hx terminalWidth labels (frames x) row (under.le.trans hle)
    exact ⟨paid.1.1,paid.1.2.1,paid.1.2.2.1,fun k hk ↦ paid.1.2.2.2 k (by omega)⟩
  have short := central.trans (half_lt_self starPos)
  have rowNear : ‖measured y-nominal.1‖ < δstar := by
    have first : _root_.dist (measured y) nominal.1 < δstar :=
      (le_max_left _ (_root_.dist (fderiv ℝ measured y) nominal.2)).trans_lt short
    simpa only [dist_eq_norm] using first
  obtain ⟨v,null,unit⟩ := (actual_full_row_unit_stress basis₀ inv tensor g x hx labels
    (measured y) (reader (measured y) rowNear).1).2
  obtain ⟨Q,energy,old,validQ,nearQ⟩ := native_sampled_kernel_from_history
    (fields:=fields) (weak:=weak) (labels:=labels) (atlas:=atlas) (chart:=chart) (spray:=spray)
    (χ:=χ) (strength:=strength) (u:=u) (height:=height) (h₀:=h₀)
    (hu:=hu) (hh:=hh) (hi:=hi) (door:=door)
    (radii:=radii) (slopes:=slopes) (pulseWidth:=pulseWidth) (pulseSlope:=pulseSlope) (gap:=gap)
    charts hf solved i x hx member terminalWidth δkernel recovery frames (measured y)
    (rowNear.le.trans kernelFit) v null unit
  let w : Host := (stamp,originalChartTensorEquiv tensor hx Q)
  obtain ⟨l,live,hit,marked,carried⟩ := bank.select i true w validQ frames
  let addr := bank.matched l live hit
  have stressNear : ‖v-live.val.1.2‖ ≤ shellRadius := by
    change ‖v-addr.mark.2‖ ≤ shellRadius
    rw [marked]
    exact nearQ.le.trans tiny
  let observe := fun (base : M) (packet : (Vg →L[ℝ] RawSpace) × (Model →L[ℝ] Vg →L[ℝ] RawSpace)) ↦
    let T := completeObservationMap labels (Nrm base) (frames base)
    (T.comp packet.1,((ContinuousLinearMap.compL ℝ Vg RawSpace Output) T).comp packet.2)
  let physical := fun z₀ : Host ↦
    observe ((extChartAt 𝓘(ℝ,Model) (chart i)).symm z₀.1.1) (shape z₀.1,fast z₀.1)
  have same : addr.nominalJetPair ledger = nominal := by
    have period : (shape stamp,fast stamp) = (shape mark,fast mark) :=
      nominalPacket_on_closed_representative basis₀ inv raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _ ↦ 1) B spray parameter bound₄ (chart i) tensor
        ((extChartAt 𝓘(ℝ,Model) (chart i)) x) angle time
    have onSheet : addr.nominalJetPair ledger = physical addr.mark := Prod.ext carried.1 carried.2
    have here : physical w = nominal :=
      congrArg₂ observe ((extChartAt 𝓘(ℝ,Model) (chart i)).left_inv hx) period
    exact onSheet.trans ((congrArg physical marked).trans here)
  have pairNear : _root_.dist (measured y,fderiv ℝ measured y)
      (addr.nominalJetPair ledger) ≤ shellRadius := by
    rw [same]
    exact (short.le.trans anchor).trans tiny
  obtain ⟨a,right,left,gram,margin,rank,sample⟩ :=
    measured_signed_phase bank i l live hit (measured y) (fderiv ℝ measured y) v stressNear pairNear
  exact ⟨reader,a,right,left,gram,v,null,unit,Q,energy,old,validQ,nearQ,l,live,hit,
    marked,carried,same,margin,rank,sample⟩

end Reports
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

#print axioms CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths.native_measured_gram_from_history
