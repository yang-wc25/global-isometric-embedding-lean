import CriticalEmbedding.Coefficients.Shape.MaterialSources

noncomputable section
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
attribute [local instance] shapeElectionRelClosed
attribute [local instance] shapeElectionSqNorm
attribute [local instance] shapeElectionCompactAngle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Arr" => FourColumnFamily n Amb
attribute [local instance] shapeElectionOldNorm
attribute [local instance] shapeElectionOldSpace
attribute [local instance] shapeElectionOldFinite
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype
variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
local notation "Nrm" => normalSpace (I := IM) f
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation:max "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)
open CategoryTheory
open scoped Manifold
local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "Label" => Fin (4*n)
attribute [local instance] NewBatch05.realAngleChartedSpace
attribute [local instance] shapeElectionSprayTorusChart
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
open SliceCoordinates DirectedMasterFunding Endpoint.InvoicePrimitives CriticalEmbedding.ThirdBatch07.TerminalMixedGram
local notation "ℓₑ" => sprayLabel n
open MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
open NativeStress
local notation "lowerₚ" => materialPulseLower 4
local notation "upperₚ" => materialPulseUpper 4
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ))
local notation "PhysicalSlow" => (M × Icc lowerₚ upperₚ)
local notation:max "accel" B:arg q:arg y:arg i:arg => materialSpray (f := f) radius₁ B (electionRawDecode (n := n) q) y i
open Endpoint CriticalEmbedding.Reference Incidence.ActualCopies Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Time" => Icc (0:ℝ) 1
local notation "Qₑ" => ((n-2)*(n-1)/2)
variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7≤n)
  (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → (ReferenceAmbient n)) (χ : (RetainedSite n («D».beforePulse+1)) → M → ℝ) (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → (ReferenceAmbient n))
  (fields : ReferencePulseFields (f := f) weight weak)
local notation:max "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => receiptInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation:max "Tread" B:arg spray:arg q:arg pulse:arg => SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code
  seed orderₚ radius₁ B spray (electionRawDecode (n := n) q) pulse
variable (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M×ℝ → (FourColumnFamily n (ReferenceAmbient n)))
  (spray : SliceCoordinates.NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M×ℝ) => (1:ℝ)) B)
  (q : (Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] (ReferenceAmbient n))) → ℝ)) (u : M → (ReferenceAmbient n))
local notation "H₁ₑ" => Hdebit ε ratios rp rt strength
local notation "Placed" => OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((H₁ₑ).family (n := n) A) A price η u
local notation "physicalₑ" => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation:max "Th" t:arg => Tread B spray q t
local notation "priceRead" => (∀ τ : M → Time,
  (Th τ).RowSeparation H₁ₑ ∧ (Th τ).install H₁ₑ=H₁ₑ ∧
    ∀ a x (v w : TangentSpace IM x),(Th τ).meanValue H₁ₑ a x v w=(H₁ₑ).family a x v w)
variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : (OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((receiptInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A) A price η u))
local notation "innerData" => electionWindowRecipe («D» := «D») (raw := raw) (z := z) (m := m)
  (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := strength) (weight := weight) (χ := χ)
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "initialₑ" => referenceGraph u physicalHeight s
local notation "columnsₑ" => actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄
local notation "validₑ" => actualGraphColumns_valid innerData f u physicalHeight s place.smooth
  (inventoryHeight_smooth «D» hh) place.immersive place.door weak member₄
  (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
local notation "αₑ" => (fun i : Fin «D».beforePulse => A*ratios i)
local notation "αp" => (A*rp)
local notation "αt" => (A*rt)
local notation "bCount" => «D».beforePulse
variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale) (pulseWidth : Installation.FiniteInstallationFamily.Scale)
local notation "stₑ" => realize (n := n) innerData columnsₑ initialₑ width αₑ pulseWidth αp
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
local notation "rowsₑ" => historyDebit (n := n) innerData columnsₑ initialₑ width αₑ pulseWidth αp
local notation "slopeₑ" => historySlope αₑ αp
local notation "carryₑ" => realize_carries innerData columnsₑ initialₑ width αₑ pulseWidth αp validₑ doors bCount
local notation "priorₑ" => stₑ bCount
local notation "speedₑ" => incomingPulseMark innerData columnsₑ initialₑ priorₑ validₑ carryₑ pulseWidth
local notation "timeₑ" => (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1 (speedₑ x))
local notation "tableₑ" => Th timeₑ
local notation:max "zeroValue" x:arg v:arg w:arg => (formalTrigMean ((tableₑ).residualGram H₁ₑ A x v w) +
  ∑ i∈(H₁ₑ).axes,formalTrigMean ((tableₑ).masterGram H₁ₑ A i x v w))
local notation "movesₑ" => (fun j : ℕ => inventoryGraphCoordinates «D» h₇ ∘ (stₑ j).F)
local notation "errsₑ" => ActualMetricHistory.stageError movesₑ rowsₑ slopeₑ
local notation "lastLift" => (fun x : M => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
  (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
    place.immersive place.door weak member₄ (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1
    width αₑ pulseWidth αp doors x))
local notation "Group" => DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))
variable (rawSmooth : ∀ i,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw i))
  (core : (RetainedSite n («D».beforePulse+1)) → Set M) (copies : ClosedCopyPrograms «D».name core d ds) (terminalWidth : Installation.FiniteInstallationFamily.Scale)
local notation "ψₑ" => originalPaidCopyWeight core copies
local notation "paidPhase" => (fun i : Fin (bCount+1) => Fin.lastCases (innerData).pulsePhase (innerData).phase i)
local notation "paidStrength" => fundedHistoryStrength «D» χ strength (fun x => (speedₑ x).val)
local notation "invoice" => nativeFundedMaterials (N := criticalDim n) «D» H₁ₑ z m raw rawSmooth ε ψₑ
  tableₑ lastLift paidPhase paidStrength
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
local notation "paidₑ" => criticalHistoryColumns «D» h₇ columnsₑ
local notation "preₑ" => historyMap (n := n) innerData paidₑ physicalₑ width αₑ pulseWidth αp (bCount+1)
local notation "Fout" => terminalInstalledMap tableₑ H₁ₑ (fun x => fundedTerminalWeakReader (lastLift x))
  (fun i x => fundedTerminalNamedAxis (lastLift x) i) invoice preₑ terminalWidth αt strength
local notation "Target" => CriticalEmbedding.E (criticalDim n)
attribute [local instance] shapeElectionElectionNormalComplete
variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
local notation "Cells" => physicalTerminalLabels H₁ₑ
local notation "Ev" => MainPacket.Event Cells (criticalDim n)
local notation "Local" => Window (Register n) Cells (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation:max "pullₑ" i:arg => ((atlas.chart i).symm : Model → M)
local notation:max "chartBill" i:arg => nativeInvoicePlan (N := criticalDim n) «D» z m raw (pullₑ i) ε ψₑ
  (terminalDebitChartData H₁ₑ (pullₑ i))
local notation:max "startAt" i:arg win:arg fund:arg rad:arg => withRegisteredNativeInvoice (N := criticalDim n) «D» H₁ₑ z m raw ε ψₑ
  (pullₑ i) win fund rad
local notation:max "workAt" i:arg win:arg fund:arg rad:arg => jetWithNativeTangentLift
  (receiptCarriedWindow (terminalFourierChartData tableₑ (pullₑ i)) (terminalDebitChartData H₁ₑ (pullₑ i))
    (fun y => lastLift ((pullₑ i) y)) id id (fun j => paidPhase j ∘ (pullₑ i)) (fun j => paidStrength j ∘ (pullₑ i))
    (preₑ ∘ (pullₑ i)) (startAt i win fund rad))
variable (blocks : PhysicalTransferBlocks atlas) (analytic : ℕ → ℝ) (hα : ∀ j,0<analytic j)
  (guard : ℝ) (hg : 0<guard)
local notation "entryₑ" => installedQuarticAmplitude atlas blocks analytic guard hg
local notation "entrySpec" => installedQuarticAmplitude_spec atlas blocks analytic hα guard hg
local notation "gradeₑ" => (blocks.block 0).grade
local notation "start₀" => PhysicalIterationState.first (n := n) (M := M) entryₑ (entrySpec).1 (entrySpec).2.1
local notation:max "Prefix" a:arg => nativePrefixGramError innerData paidₑ physicalₑ width αₑ pulseWidth αp (atlas.chart a)
local notation:max "receiptₑ" i:arg U:arg charge:arg hist:arg c₀:arg c₁:arg held:arg =>
  ElectedTerminalReceiptAt («D» := «D») (raw := raw) (z := z) (m := m) (ρ := ρ) (sf := sf) (θ := θ)
    (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code) (seed := seed) (σ := χ)
    (weight := weight) (weak := weak) (fields := fields) (B := B) (spray := spray) (q := electionRawDecode (n := n) q)
    (atlas := atlas) i gradeₑ U (fun _ => charge) hist c₀ c₁ held
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
local notation:max "ordₑ" t:arg => (fun i : Fin bCount => prefixRatio t (Fin.castSucc i))
local notation:max "pulseR" t:arg => prefixRatio t (Fin.last bCount)
local notation:max "termR" τ:arg t:arg => totalRatio τ t
local notation:max "debit" held:arg τ:arg t:arg => Hdebit ε (ordₑ t) (pulseR t) (termR τ t) held
local notation:max "recipe" held:arg => electionWindowRecipe («D» := «D») (raw := raw) (z := z)
  (m := m) (ρ := ρ) (θ := θ) (ds := ds) (ε := ε) (strength := held) (weight := weight) (χ := χ)
local notation:max "colₑ" held:arg u:arg p:arg => actualGraphColumns (recipe held) f u physicalHeight s (p).immersive (p).door weak member₄
local notation:max "criticalF" u:arg => (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s)
local notation "Φₑ" => solvedScalarFamily (CoupledQuint.measuring pos «D».name (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (paidSiteColor (n:=n))) ds (fun x i =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x) ε
open Installation.PulseStageMetricBudget Installation.TerminalShapeBudget
variable {qFrame : ℕ} (names : Fin qFrame≃Fin «D».beforePulse⊕(Unit⊕Fin ((2*n-1)-n)))
variable (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
local notation:max "seedBank" held:arg u:arg pl:arg =>
  OriginalPolarSeeds «D» raw z m ρ θ ds χ ε held weight weak fields u height s h₇
    (pl).smooth hh (pl).immersive (pl).door rooms names
local notation "fractionₑ" => fun j : Fin bCount => donorFraction χ (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (Fin.castSucc j)
local notation:max "ballAt" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/4)
local notation:max "initialBall" a:arg => Metric.ball (atlas.chart (rooms.chart a) a)
  (FundedPolarChartCover.collarRadius (rooms.radius a) 0)
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))

section SpatialAmplitude

open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GlobalEmbedding.Offline IsManifold GaussianPrimary MeasureTheory
local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)

/-- Multiply both global physical positions by a smooth amplitude on the material manifold. -/
def materialAmplitudePrimary {Θ : Type*} (V : GlobalSamplingPrimary Θ n M)
    (α : M → ℝ) (smooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) : GlobalSamplingPrimary Θ n M where
  realPosition θ x := α x • V.realPosition θ x
  imagPosition θ x := α x • V.imagPosition θ x
  realSmooth θ := smooth.smul (V.realSmooth θ)
  imagSmooth θ := smooth.smul (V.imagSmooth θ)

private theorem amplitude_velocity (e : OpenPartialHomeomorph M Model)
    (atlas : e ∈ IsManifold.maximalAtlas IM ∞ M) {z : Model} (hz : z ∈ e.target)
    (α : M → ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (f : M → PacketTarget) (smooth : ContMDiff IM 𝓘(ℝ,PacketTarget) ∞ f) (u : Model) :
    weightChartVelocity e (fun x => α x • f x) z u =
      α (e.symm z) • weightChartVelocity e f z u +
        fderiv ℝ (α ∘ (e.symm : Model → M)) z u • f (e.symm z) := by
  let a := α ∘ (e.symm : Model → M)
  let F := f ∘ (e.symm : Model → M)
  have tr := contMDiffAt_symm_of_mem_maximalAtlas atlas hz
  have da : DifferentiableAt ℝ a z :=
    (((regular (e.symm z)).comp z tr).contDiffAt).differentiableAt (by simp)
  have df : DifferentiableAt ℝ F z :=
    (((smooth (e.symm z)).comp z tr).contDiffAt).differentiableAt (by simp)
  have dmul := fderiv_chart_repr_apply (fun x => α x • f x) e atlas hz
    ((regular.smul smooth).contMDiffAt.mdifferentiableAt (by simp)) u
  have native := fderiv_chart_repr_apply f e atlas hz
    (smooth.contMDiffAt.mdifferentiableAt (by simp)) u
  change fderiv ℝ (fun y => a y • F y) z u = _ at dmul
  change fderiv ℝ F z u = _ at native
  rw [← dmul, ← native, fderiv_fun_smul da df]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] <;> rfl

/-- Twice the unweighted scalar position mass, at the original material point. -/
def physicalPositionSquare {Θ : Type*} (V : GlobalSamplingPrimary Θ n M) (θ : Θ) (x : M) : ℝ :=
  inner ℝ (V.realPosition θ x) (V.realPosition θ x) +
    inner ℝ (V.imagPosition θ x) (V.imagPosition θ x)

/-- The mixed position–velocity term is charted in the original material variable. -/
def physicalPositionMoment {Θ : Type*} (V : GlobalSamplingPrimary Θ n M)
    (θ : Θ) (e : OpenPartialHomeomorph M Model) (z u : Model) : ℝ :=
  inner ℝ (V.realPosition θ (e.symm z)) (weightChartVelocity e (V.realPosition θ) z u) +
    inner ℝ (V.imagPosition θ (e.symm z)) (weightChartVelocity e (V.imagPosition θ) z u)

/-- Product rule for the complete Hermitian tensor of the two actual masked positions. -/
theorem materialAmplitudePrimary_mean {Θ : Type*} (V : GlobalSamplingPrimary Θ n M)
    (α : M → ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    (e : OpenPartialHomeomorph M Model) (atlas : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (θ : Θ) {z : Model} (hz : z ∈ e.target) (u v : Model) :
    let a := α (e.symm z)
    let da := fderiv ℝ (α ∘ (e.symm : Model → M)) z
    (materialAmplitudePrimary V α regular).chartMean e θ z u v =
      a ^ 2 * V.chartMean e θ z u v + (1/2 : ℝ) *
        (a * (da u * physicalPositionMoment V θ e z v +
          da v * physicalPositionMoment V θ e z u) +
          da u * da v * physicalPositionSquare V θ (e.symm z)) := by
  dsimp only
  let pair (f : M → PacketTarget) (u v : Model) :=
    inner ℝ (weightChartVelocity e f z u) (weightChartVelocity e f z v)
  change (1/2 : ℝ) * (pair (fun x => α x • V.realPosition θ x) u v +
    pair (fun x => α x • V.imagPosition θ x) u v) =
    _ * ((1/2 : ℝ) * (pair (V.realPosition θ) u v + pair (V.imagPosition θ) u v)) + _
  dsimp only [pair, physicalPositionMoment, physicalPositionSquare]
  rw [amplitude_velocity e atlas hz α regular _ (V.realSmooth θ) u,
    amplitude_velocity e atlas hz α regular _ (V.realSmooth θ) v,
    amplitude_velocity e atlas hz α regular _ (V.imagSmooth θ) u,
    amplitude_velocity e atlas hz α regular _ (V.imagSmooth θ) v]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm (weightChartVelocity e (V.realPosition θ) z u) (V.realPosition θ (e.symm z)),
    real_inner_comm (weightChartVelocity e (V.imagPosition θ) z u) (V.imagPosition θ (e.symm z))]
  ring

private theorem packet_rotation_inner (s : ℝ) (a b c f : PacketTarget) :
    inner ℝ (Real.cos s • a - Real.sin s • b) (Real.cos s • c - Real.sin s • f) +
      inner ℝ (Real.sin s • a + Real.cos s • b) (Real.sin s • c + Real.cos s • f) =
        inner ℝ a c + inner ℝ b f := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination (norm := ring_nf) (inner ℝ a c + inner ℝ b f) * Real.sin_sq_add_cos_sq s

private theorem packet_carrier_cancel (ξ : Model →L[ℝ] ℝ) (a b : Model → PacketTarget)
    (d : ℝ) (y v : Model) :
    inner ℝ (a y) (realRow ξ a b d y v) + inner ℝ (b y) (imagRow ξ a b d y v) =
      d * (inner ℝ (a y) (envelopeRow a y v) + inner ℝ (b y) (envelopeRow b y v)) := by
  simp only [realRow, imagRow, inner_sub_right, inner_add_right, real_inner_smul_right]
  rw [real_inner_comm (b y) (a y)]
  ring

/-- Cancellation of the common carrier holds for the positions themselves and for
their mixed first moments. Its fourth and third powers of the width are explicit. -/
theorem gaussian_position_moments (ξ : Model →L[ℝ] ℝ) (a b : Model → PacketTarget)
    {d : ℝ} (hd : d ≠ 0) (z y : Model)
    (ha : DifferentiableAt ℝ a y) (hb : DifferentiableAt ℝ b y) :
    let x := z + d • y
    let r := realPosition ξ a b z d
    let i := imagPosition ξ a b z d
    (inner ℝ (r x) (r x) + inner ℝ (i x) (i x) =
      d^4 * envelope y ^ 2 * (inner ℝ (a y) (a y) + inner ℝ (b y) (b y))) ∧
    ∀ v : Model, inner ℝ (r x) (fderiv ℝ r x v) + inner ℝ (i x) (fderiv ℝ i x v) =
      d^3 * envelope y ^ 2 *
        (inner ℝ (a y) (envelopeRow a y v) + inner ℝ (b y) (envelopeRow b y v)) := by
  intro x r i
  let t := phase ξ z x / d^2
  let p := positionAmplitude a z d x
  let q := positionAmplitude b z d x
  have offset_at : offset z d x = y := offset_centered hd z y
  have pv : p = (d^2 * envelope y) • a y := by simp only [p, positionAmplitude, offset_at, smul_smul]
  have qv : q = (d^2 * envelope y) • b y := by simp only [q, positionAmplitude, offset_at, smul_smul]
  obtain ⟨pr,pi⟩ := position_rotation ξ a b z d x
  change r x = Real.cos t • p - Real.sin t • q at pr
  change i x = Real.sin t • p + Real.cos t • q at pi
  constructor
  · rw [pr, pi, packet_rotation_inner, pv, qv]
    simp only [real_inner_smul_left, real_inner_smul_right]
    ring
  · intro v
    let R := realRow ξ a b d y v
    let I₀ := imagRow ξ a b d y v
    obtain ⟨dr,di⟩ := position_derivatives ξ a b hd z y v ha hb
    change fderiv ℝ r x v = envelope y • (Real.cos t • R - Real.sin t • I₀) at dr
    change fderiv ℝ i x v = envelope y • (Real.sin t • R + Real.cos t • I₀) at di
    rw [pr, pi, dr, di, real_inner_smul_right, real_inner_smul_right, ← mul_add,
      packet_rotation_inner, pv, qv, real_inner_smul_left, real_inner_smul_left, ← mul_add,
      packet_carrier_cancel]
    ring

/-- Demodulated physical kernel for multiplication by an arbitrary spatial amplitude.
Here A is its actual value, and dA is its actual covector at the observation. -/
def spatialAmplitudeKernel (ξ : Model →L[ℝ] ℝ) (a b : Model → PacketTarget)
    (d : ℝ) (y : Model) (A : ℝ) (dA : Model →L[ℝ] ℝ) (u v : Model) : ℝ :=
  let mixed := fun w => inner ℝ (a y) (envelopeRow a y w) + inner ℝ (b y) (envelopeRow b y w)
  let mass := inner ℝ (a y) (a y) + inner ℝ (b y) (b y)
  A^2 * kernel ξ a b d y u v +
    d^3 * ((1/2:ℝ) * envelope y^2 * A * (dA u * mixed v + dA v * mixed u)) +
    d^4 * ((1/2:ℝ) * envelope y^2 * (dA u * dA v) * mass)

/-- The value and the two first width coefficients of the additional term vanish. -/
theorem spatialAmplitudeKernel_remainder (ξ : Model →L[ℝ] ℝ) (a b : Model → PacketTarget)
    (y : Model) (A : ℝ) (dA : Model →L[ℝ] ℝ) (u v : Model) :
    ∃ p₃ p₄ : ℝ, ∀ d : ℝ,
      spatialAmplitudeKernel ξ a b d y A dA u v - A^2 * kernel ξ a b d y u v =
        d^3 * p₃ + d^4 * p₄ := by
  let B := fun w => inner ℝ (a y) (envelopeRow a y w) + inner ℝ (b y) (envelopeRow b y w)
  let mass := inner ℝ (a y) (a y) + inner ℝ (b y) (b y)
  refine ⟨(1/2:ℝ)*envelope y^2*A*(dA u*B v+dA v*B u),
    (1/2:ℝ)*envelope y^2*(dA u*dA v)*mass, fun d => ?_⟩
  dsimp only [spatialAmplitudeKernel, B, mass]
  ring


/-- A fixed physical mother gives the demodulated formula on its actual chart
at every admitted positive width, for every angle and every observed offset. -/
theorem materialAmplitudePrimary_gaussian {L Θ : Type*} [Fintype L]
    {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {j : L}
    {G : CenteredGaussianMenu Θ n} {K W : Set Model} {scale : ℝ → ℝ}
    (P : GaussianSourcePlan G site j K W scale)
    (α : M → ℝ) (regular : ContMDiff IM 𝓘(ℝ,ℝ) ∞ α)
    {d : ℝ} (hd : d ∈ Ioc 0 P.cap) {x : Model} (hx : x ∈ P.tube.centerWindow)
    (θ : Θ) (y u v : Model) (hit : x + d • y ∈ (site.chart j).target) :
    let e := site.chart j
    let z := x + d • y
    let m := G.mark θ (d,x)
    let amp := m.chartAmplitude G.cutoff G.coordinate G.grade G.multi true
    (materialAmplitudePrimary (P.family d x) α regular).chartMean e θ z u v =
      spatialAmplitudeKernel m.frequency (amp false (scale d)) (amp true (scale d))
        d y (α (e.symm z)) (fderiv ℝ (α ∘ (e.symm : Model → M)) z) u v := by
  intro e z m amp
  let V := P.family d x
  let a := amp false (scale d)
  let b := amp true (scale d)
  let R := realPosition m.frequency a b x d
  let I₀ := imagPosition m.frequency a b x d
  have cs (t : Bool) : ContDiff ℝ ∞ (amp t (scale d)) :=
    (GaussianPrimary.chartAmplitude_joint (G.mark θ) (G.mark_smooth θ) G.cutoff G.regularCutoff
      G.coordinate G.grade G.multi (fun _ => scale d) contDiff_const t).comp
        (contDiff_const.prodMk contDiff_id)
  have da : DifferentiableAt ℝ a y := (cs false).differentiable (by simp) y
  have db : DifferentiableAt ℝ b y := (cs true).differentiable (by simp) y
  have atlas : e ∈ IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart j) (site.center j) site.scale
  obtain ⟨re,im⟩ := P.family_chart_germs hd hx θ hit
  change (V.realPosition θ ∘ (e.symm : Model → M)) =ᶠ[𝓝 z] R at re
  change (V.imagPosition θ ∘ (e.symm : Model → M)) =ᶠ[𝓝 z] I₀ at im
  have rv : V.realPosition θ (e.symm z) = R z := re.eq_of_nhds
  have iv : V.imagPosition θ (e.symm z) = I₀ z := im.eq_of_nhds
  have dr (w : Model) : weightChartVelocity e (V.realPosition θ) z w = fderiv ℝ R z w :=
    (fderiv_chart_repr_apply _ e atlas hit
      ((V.realSmooth θ).contMDiffAt.mdifferentiableAt (by simp)) w).symm.trans
        (congrArg (fun l : Model →L[ℝ] PacketTarget => l w) (re.fderiv_eq (𝕜 := ℝ)))
  have di (w : Model) : weightChartVelocity e (V.imagPosition θ) z w = fderiv ℝ I₀ z w :=
    (fderiv_chart_repr_apply _ e atlas hit
      ((V.imagSmooth θ).contMDiffAt.mdifferentiableAt (by simp)) w).symm.trans
        (congrArg (fun l : Model →L[ℝ] PacketTarget => l w) (im.fderiv_eq (𝕜 := ℝ)))
  have native : V.chartMean e θ z u v = kernel m.frequency a b d y u v := by
    change (1/2:ℝ)*(inner ℝ (weightChartVelocity e (V.realPosition θ) z u)
      (weightChartVelocity e (V.realPosition θ) z v) +
      inner ℝ (weightChartVelocity e (V.imagPosition θ) z u)
        (weightChartVelocity e (V.imagPosition θ) z v)) = _
    rw [dr, dr, di, di]
    exact actual_hermitian m.frequency a b hd.1.ne' x y u v da db
  let B := fun w => inner ℝ (a y) (envelopeRow a y w) + inner ℝ (b y) (envelopeRow b y w)
  let H := inner ℝ (a y) (a y) + inner ℝ (b y) (b y)
  obtain ⟨mass,mixed⟩ := gaussian_position_moments m.frequency a b hd.1.ne' x y da db
  have hmass : physicalPositionSquare V θ (e.symm z) = d^4*envelope y^2*H := by
    rw [physicalPositionSquare,rv,iv]
    exact mass
  have hmoment (w : Model) : physicalPositionMoment V θ e z w = d^3*envelope y^2*B w := by
    rw [physicalPositionMoment,rv,iv,dr,di]
    exact mixed w
  change (materialAmplitudePrimary V α regular).chartMean e θ z u v =
    spatialAmplitudeKernel m.frequency a b d y _ _ u v
  rw [materialAmplitudePrimary_mean V α regular e atlas θ hit u v, native,
    hmoment, hmoment, hmass]
  dsimp only [spatialAmplitudeKernel,B,H]
  ring

end SpatialAmplitude


section ScalarPacketMass

open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GaussianPrimary
variable {J P : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
local notation "PacketTarget" => CriticalEmbedding.E (criticalDim n)

/-- Freeze the carrier width for a mass reading, retaining every original
width power of its polynomial amplitudes in the corresponding coefficient. -/
def positionMassMark (m : PolynomialMark J n (criticalDim n))
    (grades : J → ℕ) (ξ : Model →L[ℝ] ℝ) : PolynomialMark J n (criticalDim n) :=
  { m with
    width := 0, frequency := ξ,
    realCoeff := fun j => m.width ^ grades j • m.realCoeff j,
    imagCoeff := fun j => m.width ^ grades j • m.imagCoeff j }

theorem positionMassMark_amplitude (m : PolynomialMark J n (criticalDim n))
    (grades : J → ℕ) (ξ : Model →L[ℝ] ℝ) (χ : Model → ℝ)
    (c : Fin n → Model →L[ℝ] ℝ) (power : J → Fin n → ℕ) (side : Bool) (s : ℝ) :
    (positionMassMark m grades ξ).chartAmplitude χ c (fun _=>0) power true side s =
      m.chartAmplitude χ c grades power true side s := by
  funext y
  cases side <;> simp only [PolynomialMark.chartAmplitude,PolynomialMark.chirped,positionMassMark,
    if_true,Bool.false_eq_true,if_false]
  all_goals
    simp only [PolynomialMark.polynomial,pow_zero,one_mul,smul_smul,mul_comm]

/-- Scalar mass reader on the very same compact material class. -/
def positionMassMenu (A : GrowingPrimaryMenu J P n) (ξ : Model →L[ℝ] ℝ) :
    GrowingPrimaryMenu J P n :=
  { A with
    mark := fun p => positionMassMark (A.mark p) A.grade ξ,grade := fun _=>0,
    smoothMark := ⟨contDiff_const,A.smoothMark.weight,contDiff_const,A.smoothMark.damping,A.smoothMark.chirp,
      fun j => ((A.smoothMark.width).pow (A.grade j)).smul (A.smoothMark.realCoeff j),
      fun j => ((A.smoothMark.width).pow (A.grade j)).smul (A.smoothMark.imagCoeff j)⟩ }

/-- The scalar density of the squared physical position after removal of d⁴. -/
def positionMassDensity (A : GrowingPrimaryMenu J P n) (q : P×Model) : ℝ :=
  let m := A.mark q.1
  let c := m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true
  m.weight*(1/2:ℝ)*envelope q.2^2*(‖c false 0 q.2‖^2 + ‖c true 0 q.2‖^2)

theorem mass_slot (A : GrowingPrimaryMenu J P n) (ξ : Model →L[ℝ] ℝ) (w : Model)
    (value : ξ w=1) :
    (positionMassMenu A ξ).fullSlot w w = positionMassDensity A := by
  funext q
  let m := A.mark q.1
  let c := (positionMassMark m A.grade ξ).chartAmplitude A.cutoff A.coordinate (fun _=>0) A.powers true
  change m.weight * kernel ξ (c false 0) (c true 0) 0 q.2 w w = _
  rw [zero_width,value,←envelope_sq]
  change _ = m.weight*(1/2:ℝ)*envelope q.2^2*(_+_)
  dsimp only [c]
  rw [positionMassMark_amplitude,positionMassMark_amplitude]
  ring

/-- The Gaussian decay price includes derivatives jointly in the material
parameter and in the offset, with the scalar weight of the original mark. -/
theorem positionMassDensity_price (A : GrowingPrimaryMenu J P n)
    (plateau : ∀ y : Model, ‖y‖ < 1 → A.cutoff y = 1)
    (i : Fin n) (N : ℕ) :
    ContDiff ℝ ∞ (positionMassDensity A) ∧ ∃ C>0,∀ p∈A.parameters,∀ y:Model,∀ j≤N,
      ‖iteratedFDeriv ℝ j (positionMassDensity A) (p,y)‖ ≤ C*Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
  let w := nativeSlotBasis n i
  let ξ := ((nativeSlotBasis n).coord i).toContinuousLinearMap
  have one : ξ w = 1 := by simp [ξ,w,Module.Basis.coord_apply]
  let B := positionMassMenu A ξ
  have eq := mass_slot A ξ w one
  rw [←eq]
  exact ⟨B.fullSlot_smooth w w,B.fullSlot_mixed_price plateau w w N⟩

private theorem squared_norm_velocity (f : Model → PacketTarget) (y u : Model)
    (reg : DifferentiableAt ℝ f y) :
    fderiv ℝ (fun x=>‖f x‖^2) y u = 2*inner ℝ (f y) (fderiv ℝ f y u) := by
  have h := (hasStrictFDerivAt_norm_sq (f y)).hasFDerivAt.comp y reg.hasFDerivAt
  rw [h.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,innerSL_apply_apply]

/-- Differentiating the scalar mass in offset space gives exactly the mixed
slow position–velocity entry occurring in the third-order cutoff term. -/
def packetCutMass (menu : GrowingPrimaryMenu J P n) (ρ:ℝ) (q:P × Model) : ℝ :=
  let m:=menu.mark q.1
  let f:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true
  m.weight*(1/2:ℝ)*envelope q.2^2*(‖f false ρ q.2‖^2+‖f true ρ q.2‖^2)

theorem packetCutMass_offset (A : GrowingPrimaryMenu J P n) (ρ:ℝ) (p : P) (y u : Model) :
    let m := A.mark p
    let c := m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true
    let a := c false ρ
    let b := c true ρ
    fderiv ℝ (fun w=>packetCutMass A ρ (p,w)) y u =
      m.weight*envelope y^2*
        (inner ℝ (a y) (envelopeRow a y u) + inner ℝ (b y) (envelopeRow b y u)) := by
  intro m c a b
  have smooth (side : Bool) : ContDiff ℝ ∞ (c side ρ) :=
    (chartAmplitude_joint A.mark A.smoothMark A.cutoff A.smoothCutoff A.coordinate A.grade A.powers
      (fun _=>ρ) contDiff_const side).comp (contDiff_const.prodMk contDiff_id)
  have da : DifferentiableAt ℝ a y := (smooth false).differentiable (by simp) _
  have db : DifferentiableAt ℝ b y := (smooth true).differentiable (by simp) _
  let v := fun z:Model=>‖a z‖^2+‖b z‖^2
  have da₂ : DifferentiableAt ℝ (fun z=>‖a z‖^2) y :=
    ((hasStrictFDerivAt_norm_sq (a y)).hasFDerivAt.comp y da.hasFDerivAt).differentiableAt
  have db₂ : DifferentiableAt ℝ (fun z=>‖b z‖^2) y :=
    ((hasStrictFDerivAt_norm_sq (b y)).hasFDerivAt.comp y db.hasFDerivAt).differentiableAt
  have dv : DifferentiableAt ℝ v y := da₂.add db₂
  have ds := (envelope_smooth (n:=n)).differentiable (by simp) y
  have derivative := (((ds.hasFDerivAt.mul ds.hasFDerivAt).mul dv.hasFDerivAt).const_mul
    (m.weight*(1/2:ℝ))).fderiv
  have eq : (fun z=>packetCutMass A ρ (p,z)) =
      fun z=>(m.weight*(1/2:ℝ))*((envelope z*envelope z)*v z) := by
    funext z
    dsimp only [packetCutMass,m,c,a,b,v]
    ring
  rw [eq,derivative]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,Function.comp_apply,
    envelope_derivative, v, fderiv_fun_add da₂ db₂,squared_norm_velocity a y u da,
    squared_norm_velocity b y u db, envelopeRow,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

theorem positionMassDensity_offset (A : GrowingPrimaryMenu J P n) (p : P) (y u : Model) :
    let m := A.mark p
    let c := m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true
    let a := c false 0
    let b := c true 0
    fderiv ℝ (fun w=>positionMassDensity A (p,w)) y u =
      m.weight*envelope y^2*
        (inner ℝ (a y) (envelopeRow a y u) + inner ℝ (b y) (envelopeRow b y u)) := by
  exact packetCutMass_offset A 0 p y u

/-- Scalar reader for the two extra tensor terms. The derivative is in
the offset variable alone, before translating the spatial centers. -/
def positionMassRead (A : GrowingPrimaryMenu J P n) (u : Option Model) : P×Model → ℝ :=
  match u with
  | none => positionMassDensity A
  | some w => fun q => fderiv ℝ (positionMassDensity A) q (0,w)

theorem positionMassRead_price (A : GrowingPrimaryMenu J P n)
    (plateau : ∀ y : Model, ‖y‖ < 1 → A.cutoff y = 1) (i : Fin n) (u : Option Model) (N : ℕ) :
    ContDiff ℝ ∞ (positionMassRead A u) ∧ ∃ C>0,∀ p∈A.parameters,∀ y:Model,∀ k≤N,
      ‖iteratedFDeriv ℝ k (positionMassRead A u) (p,y)‖≤C*Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
  cases u with
  | none => exact positionMassDensity_price A plateau i N
  | some w =>
    obtain ⟨smooth,C,pos,bound⟩ := positionMassDensity_price A plateau i (N+1)
    let v : P×Model := (0,w)
    let U := fderiv ℝ (positionMassDensity A)
    have reg : ContDiff ℝ ∞ U := smooth.fderiv_right (by simp)
    have good : ContDiff ℝ ∞ (positionMassRead A (some w)) := reg.clm_apply contDiff_const
    refine ⟨good,(1+‖v‖)*C,mul_pos (by positivity) pos,?_⟩
    intro p hp y k hk
    have atPoint : ContDiffAt ℝ k U (p,y) := reg.contDiffAt.of_le (by simp)
    have read := norm_iteratedFDeriv_clm_apply_const (c:=v) atPoint le_rfl
    have next := bound p hp y (k+1) (by omega)
    change ‖iteratedFDeriv ℝ k (fun q=>U q v) (p,y)‖≤_
    calc
      _ ≤ ‖v‖*‖iteratedFDeriv ℝ k U (p,y)‖ := read
      _ = ‖v‖*‖iteratedFDeriv ℝ (k+1) (positionMassDensity A) (p,y)‖ := by
        rw [show U=fderiv ℝ (positionMassDensity A) from rfl,norm_iteratedFDeriv_fderiv]
      _ ≤ ‖v‖*(C*Real.exp (-(A.dampingFloor/2)*‖y‖^2)) :=
        mul_le_mul_of_nonneg_left next (norm_nonneg _)
      _ ≤ _ := by nlinarith only [mul_pos pos (Real.exp_pos (-(A.dampingFloor/2)*‖y‖^2))]

theorem positionMassRead_some (A : GrowingPrimaryMenu J P n)
    (plateau : ∀ y : Model, ‖y‖ < 1 → A.cutoff y = 1) (i : Fin n) (p : P) (y u : Model) :
    positionMassRead A (some u) (p,y) =
      let m := A.mark p
      let c := m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true
      m.weight * envelope y^2 * (inner ℝ (c false 0 y) (envelopeRow (c false 0) y u) +
        inner ℝ (c true 0 y) (envelopeRow (c true 0) y u)) := by
  have reg := (positionMassDensity_price A plateau i 0).1
  let J₀ := ContinuousLinearMap.inr ℝ P Model
  have affine : (fun z:Model=>(p,z)) = fun z=>(p,0)+J₀ z := by funext z; simp [J₀]
  have dh : HasFDerivAt (fun z:Model=>(p,z)) J₀ y := by
    rw [affine]
    simpa only [zero_add] using J₀.hasFDerivAt.const_add (p,0)
  have h := ((reg.differentiable (by simp) (p,y)).hasFDerivAt.comp y dh).fderiv
  change fderiv ℝ (fun z=>positionMassDensity A (p,z)) y =
    (fderiv ℝ (positionMassDensity A) (p,y)).comp J₀ at h
  exact (congrArg (fun l:Model→L[ℝ]ℝ=>l u) h).symm.trans (positionMassDensity_offset A p y u)


/-- Read a weighted material mark at zero inverse cutoff radius in the
original compact chart. The two additional slots are the scalar read
and its offset derivative on that same material, direction and profile. -/
theorem positionMassRead_masked_slot (A : GrowingPrimaryMenu J P n)
    (plateau : ∀ y:Model,‖y‖<1 → A.cutoff y=1) (i:Fin n)
    (p:P) (y:Model) (α:ℝ) (dα:Model→L[ℝ]ℝ) (u v:Model) :
    let m := A.mark p
    let c := m.chartAmplitude A.cutoff A.coordinate A.grade A.powers true
    let d := m.width
    m.weight * spatialAmplitudeKernel m.frequency (c false 0) (c true 0) d y α dα u v =
      α^2 * A.fullSlot u v (p,y) + d^3 * ((1/2:ℝ)*α*
        (dα u * positionMassRead A (some v) (p,y) + dα v * positionMassRead A (some u) (p,y))) +
      d^4 * (dα u*dα v*positionMassRead A none (p,y)) := by
  intro m c d
  rw [positionMassRead_some A plateau i p y v,positionMassRead_some A plateau i p y u]
  change m.weight * spatialAmplitudeKernel m.frequency (c false 0) (c true 0) d y α dα u v =
     α^2*(m.weight*kernel m.frequency (c false 0) (c true 0) d y u v) + _ + _
  simp only [spatialAmplitudeKernel,positionMassRead,positionMassDensity,
    real_inner_self_eq_norm_sq,m,c,d]
  ring

section Integrated

open MeasureTheory Metric
open scoped ENNReal NNReal
variable {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {Kθ : Set Ω}

def sampledPositionMoment (μ : Measure ↥Kθ) (A : GrowingPrimaryMenu J (Ω×(ℝ×Model)) n)
    (direction : Option Model) (widthDegree centerDegree : ℕ) (x : Model) : ℝ :=
  let field := materialWidthCoefficient widthDegree (positionMassRead A direction)
  let angular := angularIntegral μ ((↑):Kθ→Ω) field
  ∫ y:Model,signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) centerDegree angular (x,y)

theorem sampledPositionMoment_rows (μ : Measure ↥Kθ) [IsFiniteMeasure μ]
    (compactAngle : IsCompact Kθ) (A : GrowingPrimaryMenu J (Ω×(ℝ×Model)) n)
    (plateau : ∀ y : Model, ‖y‖ < 1 → A.cutoff y = 1)
    (test : Fin n) (direction : Option Model) (j r₀ : ℕ) (O : Set Model)
    (openO : IsOpen O) (admitted : ∀ θ:Kθ,∀ x∈O,(θ.val,((0:ℝ),x))∈A.parameters) (N : ℕ) :
    Nonempty (MaterialIntegralRows N ⟨1,one_pos⟩ O (volume:Measure Model)
      (fun y x:Model => signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) r₀
        (angularIntegral μ ((↑):Kθ→Ω) (materialWidthCoefficient j (positionMassRead A direction))) (x,y))) := by
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp compactAngle
  let U := positionMassRead A direction
  let V := materialWidthCoefficient j U
  let H₁ := angularIntegral μ ((↑):Kθ→Ω) V
  have su : ContDiff ℝ ∞ U := (positionMassRead_price A plateau test direction 0).1
  have sv : ContDiff ℝ ∞ V := materialWidthCoefficient_smooth j U su
  have sh : ContDiff ℝ ∞ H₁ := angularIntegral_smooth μ ((↑):Kθ→Ω) continuous_subtype_val V sv
  let source := fun y x:Model => signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) r₀ H₁ (x,y)
  obtain ⟨C,hC,pay⟩ := (positionMassRead_price A plateau test direction (N+r₀+j)).2
  let B := ‖widthCoefficientMap (P:=Ω) (n:=n) (B:=ℝ) j‖*C
  let price := B*μ.real univ
  have nn : 0≤price := mul_nonneg (mul_nonneg (norm_nonneg _) hC.le) measureReal_nonneg
  refine ⟨signedSpatialMoment_rows (ContinuousLinearMap.id ℝ ℝ) N r₀ H₁ sh
    openO (half_pos A.positive) nn ?_ ⟨1,one_pos⟩ le_rfl source (fun _ _ _ => rfl)⟩
  intro x hx y k hk
  have each (θ:Kθ) : ‖iteratedFDeriv ℝ k V ((θ.val,x),y)‖ ≤ B * Real.exp (-(A.dampingFloor/2)*‖y‖^2) := by
    apply (materialWidthCoefficient_price j k U su _).trans
    have bound := pay (θ.val,((0:ℝ),x)) (admitted θ x hx) y (k+j) (by omega)
    exact (mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm
  have bound := angularIntegral_jet_price μ ((↑):Kθ→Ω) continuous_subtype_val V sv (x,y) k (ae_of_all _ each)
  simpa only [price,mul_right_comm] using bound

/-- All signed center moments of the physical mass and mixed position terms
are smooth after integration in the original angular law and spatial volume.
The outer material domain can include the entire closed observation collar. -/
theorem sampledPositionMoment_regular (μ : Measure ↥Kθ) [IsFiniteMeasure μ]
    (compactAngle : IsCompact Kθ) (A : GrowingPrimaryMenu J (Ω×(ℝ×Model)) n)
    (plateau : ∀ y : Model, ‖y‖ < 1 → A.cutoff y = 1)
    (test : Fin n) (direction : Option Model) (j r₀ : ℕ) (O : Set Model)
    (openO : IsOpen O) (admitted : ∀ θ:Kθ,∀ x∈O,(θ.val,((0:ℝ),x))∈A.parameters) :
    ContDiffOn ℝ ∞ (sampledPositionMoment μ A direction j r₀) O := by
  exact materialIntegral_smooth openO (sampledPositionMoment_rows μ compactAngle A plateau test direction
    j r₀ O openO admitted)

end Integrated

end ScalarPacketMass


section MaterialPatchTensors

open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open GaussianPrimary IsManifold

def forgetScalarForm {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (b : X→L[ℝ]X→L[ℝ]ℝ) : LinearMap.BilinForm ℝ X where
  toFun v := (b v).toLinearMap
  map_add' v w := by ext u; simp
  map_smul' t v := by ext u; simp

def covectorChartForm {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (tensor:S≃ₗ[ℝ]SymmetricSquare Model) :
    StrongDual ℝ S →L[ℝ] ChartForm Model :=
  LinearMap.toContinuousLinearMap {
    toFun := fun c => (TensorProduct.curry
      ((c.toLinearMap.comp tensor.symm.toLinearMap).comp (symmetricSquareQuotient Model))).toContinuousBilinearMap
    map_add' := by intro c b; ext u v; rfl
    map_smul' := by intro t c; ext u v; rfl }

theorem covectorChartForm_apply {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (tensor:S≃ₗ[ℝ]SymmetricSquare Model) (c:StrongDual ℝ S) (u v : Model) :
    covectorChartForm tensor c u v = c (tensor.symm (symmetricSquareProduct Model u v)) := rfl

/-- A symmetric chart coefficient is placed on its actual two tangent
slots. Values outside the source chart are zero. -/
def materialPatchTensor (e:OpenPartialHomeomorph M Model) (B:Model→ChartForm Model)
    (symm : ∀ z u v,B z u v=B z v u) : SymmetricTensorSection (I:=IM) (M:=M) := by
  classical
  refine ⟨fun x => if x∈e.source then forgetScalarForm (maximalTensorReconstruct e B x) else 0,?_⟩
  intro x
  constructor
  intro u v
  by_cases hx:x∈e.source
  · simp only [if_pos hx]
    exact symm (e x) (forwardChartFrame e x u) (forwardChartFrame e x v)
  · simp only [if_neg hx,LinearMap.zero_apply]

theorem materialPatchTensor_observed (e ob:OpenPartialHomeomorph M Model)
    (he:e∈maximalAtlas IM ∞ M) (ho:ob∈maximalAtlas IM ∞ M)
    (B:Model→ChartForm Model) (symm:∀ z u v,B z u v=B z v u) {y:Model} (hy:y∈ob.target)
    (hit:ob.symm y∈e.source) :
    let back := (e:M→Model) ∘ (ob.symm:Model→M)
    chartTensorField ob (materialPatchTensor e B symm).val y =
      (B (back y)).bilinearComp (fderiv ℝ back y) (fderiv ℝ back y) := by
  intro back
  have native := maximalTensorCoordinates_reconstruct he ho hy hit B
  apply Eq.trans _ native
  ext u v
  change (if ob.symm y∈e.source then forgetScalarForm (maximalTensorReconstruct e B (ob.symm y)) else 0)
    (inverseChartTangent ob y u) (inverseChartTangent ob y v)=_
  rw [if_pos hit]
  rfl

/-- Vanishing of the chart coefficient outside the closed physical support
makes zero extension smooth in every overlapping observing chart. -/
theorem materialPatchTensor_regular (e:OpenPartialHomeomorph M Model) (he:e∈maximalAtlas IM ∞ M)
    (B:Model→ChartForm Model) (symm:∀ z u v,B z u v=B z v u)
    (smooth:ContDiffOn ℝ ∞ B e.target) (K:Set M) (closed:IsClosed K) (inside:K⊆e.source)
    (off:∀ z∈e.target,e.symm z∉K→B z=0)
    (ob:OpenPartialHomeomorph M Model) (ho:ob∈maximalAtlas IM ∞ M) :
    ContDiffOn ℝ ∞ (chartTensorField ob (materialPatchTensor e B symm).val) ob.target := by
  classical
  let F := chartTensorField ob (materialPatchTensor e B symm).val
  intro y hy
  change ContDiffWithinAt ℝ ∞ F ob.target y
  by_cases hit:ob.symm y∈e.source
  · let U := ob.target ∩ (ob.symm:Model→M) ⁻¹' e.source
    let back := (e:M→Model) ∘ (ob.symm:Model→M)
    have hopen : IsOpen U := ob.isOpen_inter_preimage_symm e.open_source
    have reg : ContDiffOn ℝ ∞ back U := by
      intro x hx
      exact (((contMDiffAt_of_mem_maximalAtlas he hx.2).comp x
        (contMDiffAt_symm_of_mem_maximalAtlas ho hx.1)).contDiffAt).contDiffWithinAt
    have bs : ContDiffOn ℝ ∞ (B ∘ back) U := smooth.comp reg (fun x hx=>e.map_source hx.2)
    have ds := reg.fderiv_of_isOpen hopen (m:=∞) (by simp)
    have tr := chartForm_pullback_contDiffOn bs ds
    have onU : ContDiffOn ℝ ∞ F U := tr.congr (fun x hx=>materialPatchTensor_observed e ob he ho B symm hx.1 hx.2)
    exact (onU.contDiffAt (hopen.mem_nhds ⟨hy,hit⟩)).contDiffWithinAt
  · have outside:ob.symm y∈Kᶜ := fun hk=>hit (inside hk)
    have «near»:∀ᶠ z in 𝓝 y,ob.symm z∉K :=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hy)).preimage_mem_nhds
        (closed.isOpen_compl.mem_nhds outside)
    have zero:F=ᶠ[𝓝 y] (fun _=>0) := by
      filter_upwards [«near»,ob.open_target.mem_nhds hy] with z hz zt
      by_cases src:ob.symm z∈e.source
      · rw [show F z=_ from materialPatchTensor_observed e ob he ho B symm zt src]
        rw [off _ (e.map_source src) (by simpa only [e.left_inv src] using hz)]
        ext u v; rfl
      · ext u v
        change (if ob.symm z∈e.source then forgetScalarForm (maximalTensorReconstruct e B (ob.symm z)) else 0)
            (inverseChartTangent ob z u) (inverseChartTangent ob z v)=0
        simp [src]
    exact (contDiffAt_const.congr_of_eventuallyEq zero).contDiffWithinAt

end MaterialPatchTensors


section GaussianCorrectionMoments

open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open GaussianPrimary MeasureTheory
open scoped ENNReal NNReal

variable {Θ L I : Type*} [Fintype L] [Fintype I]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {Kθ:Set Θ} {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {index:L}
  {S:Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h:ℕ}
  {F:M→CriticalEmbedding.E (criticalDim n)} {σ:ℝ} {N:NormalMeanChart S h F (site.chart index) σ}
  {A:(z:N.domain)→PhysicalMeanCover N z.val z.property Kθ}
  (G:SpatialGaussianFamily (site:=site) (i:=index) A I) {t:MeanIntensityField A}

def originalPositionMenu (a:I) (c:G.Coefficients a t) :
    GrowingPrimaryMenu (Fin (G.menu a).size) (Θ×(ℝ×Model)) n :=
  GaussianSourcePlan.angularMenu (G.menu a) c.raw c.smooth c.density c.smoothDensity
    (Kθ×ˢ({(0:ℝ)}×ˢc.compactCenters)) (G.compactAngle.prod (isCompact_singleton.prod c.compact))
    c.floor.choose c.floor.choose_spec.1 c.floor.choose_spec.2

/-- Each complementary width and center degree uses the fixed angular law,
the original scaled mark and a single copy of its signed density/Jacobian. -/
def nativePositionCoefficient (coeff:∀a,G.Coefficients a t) (direction:Option Model)
    (grade:ℕ) (z:Model) : ℝ :=
  ∑ a,∑ j:Fin (grade+1),sampledPositionMoment G.law₀ (originalPositionMenu G a (coeff a))
    direction j.val (grade-j.val) z

theorem nativePositionCoefficient_regular (coeff:∀a,G.Coefficients a t) (direction:Option Model)
    (grade:ℕ) (i:Fin n) (thick:∀a,closure N.domain⊆interior (coeff a).compactCenters) :
    ContDiffOn ℝ ∞ (nativePositionCoefficient G coeff direction grade) N.domain := by
  classical
  letI := G.law₀_finite
  apply ContDiffOn.sum (s:=Finset.univ)
  intro a _
  apply ContDiffOn.sum (s:=Finset.univ)
  intro j _
  let E₀ := coeff a
  let menu := originalPositionMenu G a E₀
  have here : ContDiffOn ℝ ∞ (sampledPositionMoment G.law₀ menu direction j.val (grade-j.val))
      (interior E₀.compactCenters) := by
    apply sampledPositionMoment_regular G.law₀ G.compactAngle menu (G.menu a).plateau i direction _ _
      (interior E₀.compactCenters) isOpen_interior
    intro θ x hx
    exact ⟨θ.property,by simp,interior_subset hx⟩
  exact here.mono (subset_closure.trans (thick a))

/-- Place real slot data in the fixed native basis, with both covariant
slots retaining their actual coefficients. -/
def materialSlotForm (f:Fin n×Fin n→ℝ) : ChartForm Model :=
  ∑ i:Fin n,∑ j:Fin n,f (i,j) •
    (((nativeSlotBasis n).coord i).toContinuousLinearMap.smulRight ((nativeSlotBasis n).coord j).toContinuousLinearMap)

theorem materialSlotForm_read (f:Fin n×Fin n→ℝ) (i j:Fin n) :
    materialSlotForm f (nativeSlotBasis n i) (nativeSlotBasis n j)=f (i,j) := by
  classical
  simp [materialSlotForm,ContinuousLinearMap.smulRight_apply,Module.Basis.coord_apply]

theorem materialSlotForm_symmetric (f:Fin n×Fin n→ℝ) (symm:∀ i j,f (i,j)=f (j,i))
    (u v:Model) : materialSlotForm f u v=materialSlotForm f v u := by
  classical
  rw [materialSlotForm]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [symm j i]
  ring

theorem materialSlotForm_smooth {O:Set Model} (f:Model→Fin n×Fin n→ℝ)
    (regular:∀ i j,ContDiffOn ℝ ∞ (fun z=>f z (i,j)) O) :
    ContDiffOn ℝ ∞ (fun z=>materialSlotForm (f z)) O := by
  classical
  apply ContDiffOn.sum (s:=Finset.univ)
  intro i _
  apply ContDiffOn.sum (s:=Finset.univ)
  intro j _
  exact (regular i j).smul contDiffOn_const

/-- The physical third- and fourth-order pieces, including every signed
center moment of the correct degree. A negative complementary degree
contributes zero. All coefficient functions come from the same mother
family and the same intensity chosen for this earlier stage. -/
def materialAmplitudeCorrectionSlots (coeff:∀a,G.Coefficients a t) (α:Model→ℝ)
    (grade:ℕ) (z:Model) (ij:Fin n×Fin n) : ℝ :=
  let u := nativeSlotBasis n ij.1
  let v := nativeSlotBasis n ij.2
  let dα := fderiv ℝ α z
  (if 3≤grade then (1/2:ℝ)*α z * (dα u * nativePositionCoefficient G coeff (some v) (grade-3) z+
    dα v * nativePositionCoefficient G coeff (some u) (grade-3) z) else 0) +
    (if 4≤grade then dα u*dα v*nativePositionCoefficient G coeff none (grade-4) z else 0)

theorem materialAmplitudeCorrectionSlots_symmetric (coeff:∀a,G.Coefficients a t) (α:Model→ℝ)
    (grade:ℕ) (z:Model) (i j:Fin n) :
    materialAmplitudeCorrectionSlots G coeff α grade z (i,j) =
      materialAmplitudeCorrectionSlots G coeff α grade z (j,i) := by
  unfold materialAmplitudeCorrectionSlots
  dsimp only
  by_cases c:3≤grade <;> by_cases b:4≤grade <;> simp [c,b,add_comm,mul_comm]

theorem materialAmplitudeCorrection_regular (coeff:∀a,G.Coefficients a t) (α:Model→ℝ)
    (regular:ContDiff ℝ ∞ α) (grade:ℕ)
    (thick:∀a,closure N.domain⊆interior (coeff a).compactCenters) :
    ContDiffOn ℝ ∞ (fun z=>materialSlotForm (materialAmplitudeCorrectionSlots G coeff α grade z)) N.domain := by
  apply materialSlotForm_smooth
  intro i j
  let slope := fun v:Model => (fun z:Model=>fderiv ℝ α z v)
  have ds (v:Model) : ContDiffOn ℝ ∞ (slope v) N.domain :=
    ((regular.fderiv_right (by simp)).clm_apply contDiff_const).contDiffOn
  have dr (v:Option Model) (k:ℕ) := nativePositionCoefficient_regular G coeff v k i thick
  have cross := ((ds (nativeSlotBasis n i)).mul (dr (some (nativeSlotBasis n j)) (grade-3))).add
    ((ds (nativeSlotBasis n j)).mul (dr (some (nativeSlotBasis n i)) (grade-3)))
  have main := ((contDiffOn_const (c:=(1/2:ℝ))).mul regular.contDiffOn).mul cross
  have last := ((ds (nativeSlotBasis n i)).mul (ds (nativeSlotBasis n j))).mul (dr none (grade-4))
  by_cases h₃:3≤grade <;> by_cases h₄:4≤grade
  · simpa only [materialAmplitudeCorrectionSlots,if_pos h₃,if_pos h₄,slope] using main.add last
  · simpa only [materialAmplitudeCorrectionSlots,if_pos h₃,if_neg h₄,add_zero,slope] using main
  · simpa only [materialAmplitudeCorrectionSlots,if_neg h₃,if_pos h₄,zero_add,slope] using last
  · simpa only [materialAmplitudeCorrectionSlots,if_neg h₃,if_neg h₄,add_zero] using
      (contDiffOn_const (𝕜:=ℝ) (c:=(0:ℝ)) (s:=N.domain) (n:=∞))

end GaussianCorrectionMoments

section PlacedFiniteMaterialTables

open Endpoint GaussianPrimary MeasureTheory Metric
open scoped ENNReal NNReal

variable {L : Type*} [Fintype L] {h : ℕ}
  {S₀ : Type} [NormedAddCommGroup S₀] [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {idx : L} {x₀ : M}
  {j₀ : S₀≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {g₁ : S₀≃L[ℝ] StrongDual ℝ S₀} {H : Type*}
  {laws : H→∀ k,Measure (NativeMarkSource 96 k)} {bounds : H→∀ k,Set (NativeMarkSource 96 k)}
  {r : ℝ} (R : OriginalSpatialSiteRoom (h:=h) site idx j₀ g₁ laws bounds r x₀)

def OriginalSpatialSiteRoom.active := Metric.ball R.center R.radius

variable (part₀ : (CriticalEmbedding.E n)→ℝ) (regular : ContDiff ℝ ∞ part₀) (cc : HasCompactSupport part₀)
  (inside : tsupport part₀⊆R.active)

def OriginalSpatialSiteRoom.allocatedNormal : NormalMeanChart S₀ h site.reference (site.chart idx) site.σ :=
  normalForcingRoom R.normal R.active Metric.isOpen_ball (R.subset.trans R.packet.inDomain)
    part₀ regular cc inside

local notation "Nₚ" => R.allocatedNormal part₀ regular cc inside

def OriginalSpatialSiteRoom.allocatedCover (z : (Nₚ).domain) :
    PhysicalMeanCover Nₚ z.val z.property R.packet.commonBody :=
  R.packet.localCover (site:=site) (i:=idx) R.haar R.compact R.active Metric.isOpen_ball
    R.subset part₀ regular cc inside R.signed z

local notation "Aₚ" => R.allocatedCover part₀ regular cc inside

/-- Use the two already selected cutoffs and the same transport plan on every
label, independently of the local partition, the intensity, and the requested
Taylor order. -/
def OriginalSpatialSiteRoom.gaussian (order : ℕ) :
    SpatialGaussianFamily (site:=site) (i:=idx) Aₚ (Fin R.packet.count) :=
  R.packet.spatialFamily (site:=site) (i:=idx) R.haar R.compact R.active Metric.isOpen_ball
    R.subset part₀ regular cc inside R.signed R.ground.gate R.ground.smoothGate
    R.ground.gateSupport (fun z hz=>(R.ground.plateau z (subset_closure hz)).eq_of_nhds)
    R.ground.cut R.ground.smoothCut R.ground.compactCut R.ground.unitCut order
    (fun j=>R.ground.plan (site:=site) (i:=idx) R.source j)

/-- On the purchased material ball the plan reads the original angular
Hessian at the same sample point, at every width. The value estimate
includes both ground vectors in the actual critical target. -/
theorem OriginalSpatialSiteRoom.gaussian_mark_bounds (order:ℕ) (rate value:ℝ)
    (early:R.packet.PolynomialGaussianBounds r rate value) :
    let G:=R.gaussian part₀ regular cc inside order
    ∀ j:Fin R.packet.count,∀ θ:R.packet.commonBody,∀ z:R.active,∀d:ℝ,
      let mark:PolynomialMark (Fin 1) n (criticalDim n):=(G.menu j).mark θ (d,z.val)
      (∀ u:Model,rate*‖u‖^2≤mark.damping u u) ∧
      ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))‖≤value := by
  intro G j θ z d mark
  let P:=R.packet
  let point:Model×NativeMarkSource 96 (P.arity j):=
    (z.val,(P.original j).offset z.val+P.samplingRadius • (P.key j θ).val)
  have insideRadius:P.samplingRadius∈Set.Icc (0:ℝ) r:=
    ⟨P.radius_pos.le,R.sample_eq.le⟩
  have bounds:=early z.val (R.subset z.property) j P.samplingRadius insideRadius (P.key j θ) d
  have eqn:mark=P.sheetPolynomial j 1 point d:=by
    change P.sheetPolynomial j (R.ground.gate z.val) point d=P.sheetPolynomial j 1 point d
    rw [(R.ground.plateau z.val (subset_closure z.property)).eq_of_nhds]
  rw [eqn]
  exact bounds

def OriginalSpatialSiteRoom.polarization (order : ℕ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j) :=
  R.packet.spatialEnergy (site:=site) (i:=idx) R.haar R.compact R.active Metric.isOpen_ball
    R.subset part₀ regular cc inside R.signed R.ground.gate R.ground.smoothGate
    R.ground.gateSupport (fun z hz=>(R.ground.plateau z (subset_closure hz)).eq_of_nhds)
    R.ground.cut R.ground.smoothCut R.ground.compactCut R.ground.unitCut order
    (fun k=>R.ground.plan (site:=site) (i:=idx) R.source k) j

/-- The product-law source has one genuine smooth unit intensity
certificate for each actual Gaussian label, with its two original ground
positions. The same plan is used for all future intensity coefficients. -/
theorem OriginalSpatialSiteRoom.gaussian_unit_with_prices (order : ℕ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    ∃ E:G.Coefficients j SpatialGaussianFamily.unitIntensity,
      closure R.active⊆interior E.compactCenters ∧ E.buffer=(Prod.snd:ℝ×Model→Model) ⁻¹' R.active ∧
      E.density=(fun _=>(R.packet.density j:ℝ)) ∧ E.compactCenters⊆R.packet.window ∧
      (∀θ:R.packet.commonBody,∀z∈E.compactCenters,∀ d:ℝ,
        E.raw =ᶠ[𝓝 (θ.val,(d,z))] fun w=>repeatGroundCoefficient (G.menu j).size
          (R.packet.sheetPolynomial j 1 (w.2.2,(R.packet.original j).offset w.2.2+
            R.packet.samplingRadius • w.1 j) w.2.1)) ∧
      ∀ rate value:ℝ,R.packet.PolynomialGaussianBounds r rate value →
        ∀ θ:R.packet.commonBody,∀z∈E.compactCenters,∀d:ℝ,
          let mark:=E.raw (θ.val,(d,z))
          (∀u:Model,rate*‖u‖^2≤mark.damping u u) ∧ ∀l,
            ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))‖≤value := by
  intro G
  let P := R.packet
  let key : ((v : Fin P.count)→NativeMarkSource 96 (P.arity v)) →L[ℝ] NativeMarkSource 96 (P.arity j) :=
    ContinuousLinearMap.proj j
  have fits : closure R.active⊆P.window := by
    intro z hz
    apply R.ground.gateSupport
    apply subset_tsupport
    exact (R.ground.plateau z hz).eq_of_nhds.trans_ne one_ne_zero
  obtain ⟨E,thick,cylinder,density,support,germ,prices⟩:=
    P.unit_spatial_coefficients_with_support_prices G j j key (fun θ ht=>ht j (mem_univ j))
      R.ground.compactCenter fits subset_closure (P.density j) (fun z hz t=>by
        change (1:ℝ)*(P.density j:ℝ)=(P.density j:ℝ)
        exact one_mul _) (fun θ z hz d₀=>by
        let pt:=(z,(P.original j).offset z+P.samplingRadius • key θ.val)
        change P.sheetPolynomial j (R.ground.gate z) pt d₀=repeatGroundCoefficient 1 (P.sheetPolynomial j 1 pt d₀)
        rw [(R.ground.plateau z (subset_closure hz)).eq_of_nhds] <;> rfl)
  refine ⟨E,thick,cylinder,density,support,fun θ z hz d=>germ θ.val θ.property z hz d,?_⟩
  intro rate value early θ z hz d
  exact prices rate value (by simpa only [R.sample_eq] using early) θ.val θ.property z hz d

theorem OriginalSpatialSiteRoom.gaussian_unit_with_cylinder (order : ℕ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    ∃ E:G.Coefficients j SpatialGaussianFamily.unitIntensity,
      closure R.active⊆interior E.compactCenters ∧ E.buffer=(Prod.snd:ℝ×Model→Model) ⁻¹' R.active ∧
      E.density=fun _=>(R.packet.density j:ℝ) := by
  obtain ⟨E,thick,cylinder,density,_,_⟩:=R.gaussian_unit_with_prices part₀ regular cc inside order j
  exact ⟨E,thick,cylinder,density⟩

theorem OriginalSpatialSiteRoom.gaussian_unit_buffered (order : ℕ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    ∃ E:G.Coefficients j SpatialGaussianFamily.unitIntensity,closure R.active⊆interior E.compactCenters := by
  obtain ⟨unit,thick,_,_⟩:=R.gaussian_unit_with_cylinder part₀ regular cc inside order j
  exact ⟨unit,thick⟩

theorem OriginalSpatialSiteRoom.gaussian_unit (order : ℕ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    Nonempty (G.Coefficients j SpatialGaussianFamily.unitIntensity) := by
  exact ⟨(R.gaussian_unit_with_prices part₀ regular cc inside order j).choose⟩


/-- The elected graph, cutoff, and the original single physical menu give
the smooth selected-label data of the actual Gaussian family. All labels
use the same broad signed domain, including a neighborhood of the entire
compact closure of the observation room. -/
def OriginalSpatialSiteRoom.selectedGeometry (order : ℕ) (j : Fin R.packet.count) :
    (R.gaussian part₀ regular cc inside order).SelectedLabelGeometry j := by
  let P := R.packet
  let W := R.ground
  have buffered : closure R.active⊆W.signedDomain := by
    intro z hz
    exact W.gateInside (subset_tsupport W.gate ((W.plateau z hz).eq_of_nhds.trans_ne one_ne_zero))
  exact {
    dim:=n,count:=P.count,count_pos:=P.positiveCount,label:=j,
    domain:=W.signedDomain,openDomain:=W.openSignedDomain,contains:=subset_closure.trans buffered,
    columns:=P.vector,read:=nativeMeanGraphRead R.normal P.graph P.coordinates,
    mask:=fun _=>1,guard:=fun _=>1,smoothColumns:=fun k=>(P.vector_smooth k).mono W.domainInside,
    smoothRead:=(nativeMeanGraphRead_smooth R.normal P.graph P.coordinates).mono (W.domainInside.trans P.inDomain),
    smoothMask:=contDiffOn_const,smoothGuard:=contDiffOn_const,
    signed:=fun z hz v nv=>by
      obtain ⟨k,good⟩ := W.signed z hz v nv
      exact ⟨k,(P.vector_eq z (W.domainInside hz) k).symm ▸ good⟩,
    enumeration:=fun _=>Equiv.refl _,coordinates:=fun _=>ContinuousLinearEquiv.refl ℝ _,named:=fun _=>rfl,
    sameColumns:=fun z k=>(P.common_vector R.haar R.compact z.val (R.subset z.property) k).symm,
    sameRead:=fun z H₁=>nativeMeanGraphRead_same R.normal P.graph P.coordinates z.val
      (P.inDomain (R.subset z.property)) (P.inGraph (R.subset z.property)) H₁,
    sameMask:=fun _=>rfl,sameGuard:=fun _=>rfl,cutoff:=W.gate,smoothCutoff:=W.smoothGate,
    supportCutoff:=W.gateInside,plateau:=fun z hz=>(W.plateau z (subset_closure hz)).eq_of_nhds }

/-- Keep the true density, initial integral mark, and both ground
positions while solving for an arbitrary smooth future target. -/
def OriginalSpatialSiteRoom.selectedCoefficient (order grade : ℕ) (C₀ : ℝ)
    (H₁ : Model→StrongDual ℝ S₀) (smoothH : ContDiff ℝ ∞ H₁) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    G.Coefficients j (fun z => (Aₚ z).selected grade C₀ (H₁ z.val)) :=
  (R.gaussian part₀ regular cc inside order).selectedCoefficients
    (fun k=>(R.gaussian_unit_with_prices part₀ regular cc inside order k).choose)
    (R.selectedGeometry part₀ regular cc inside order) grade C₀ H₁ smoothH j

/-- The reached physical target has a smooth ambient extension equal to
its full covector reading on this whole room. The original source chart
and frame are used at every point of the support of the extension. -/
def OriginalSpatialSiteRoom.targetExtension : Model→StrongDual ℝ S₀ :=
  fun z=>R.ground.gate z • R.normal.forcing z

theorem OriginalSpatialSiteRoom.targetExtension_smooth : ContDiff ℝ ∞ R.targetExtension :=
  ground_cut_extension R.packet.window R.packet.openWindow R.normal.forcing
    (R.normal.forcingSmooth.mono R.packet.inDomain) R.ground.gate R.ground.smoothGate R.ground.gateSupport

theorem OriginalSpatialSiteRoom.targetExtension_read :
    EqOn R.targetExtension ((Nₚ).readGlobalMeanTensor site.demand) R.active := by
  intro z hz
  change R.ground.gate z • R.normal.forcing z=(Nₚ).readGlobalMeanTensor site.demand z
  rw [(R.ground.plateau z (subset_closure hz)).eq_of_nhds,one_smul,
    R.forcing (R.subset hz),(Nₚ).readGlobalMeanTensor_eq_fixedStressRead site.demand]
  change integerFeedbackStressRead j₀ _=integerFeedbackStressRead R.normal.stress _
  rw [R.tensor_eq]

/-- The actual original zero-stage intensity, with no regularity
assumption on a previously solved intensity field. -/
theorem OriginalSpatialSiteRoom.initialCoefficient (order : ℕ) (C₀ : ℝ) (j : Fin R.packet.count) :
    let G := R.gaussian part₀ regular cc inside order
    let tab := G.table (R.polarization part₀ regular cc inside order)
    let base := fun z : (Nₚ).domain=>(Nₚ).readGlobalMeanTensor site.demand z.val
    Nonempty (G.Coefficients j ((constructedMeanGrade Aₚ base C₀ tab.operator 0).2)) := by
  intro G tab base
  rw [(constructedMeanGrade_initial Aₚ base C₀ tab.operator).2]
  have eq₀ : (fun z : (Nₚ).domain => (Aₚ z).selected 0 C₀ (R.targetExtension z.val)) =
      fitMeanField Aₚ 0 C₀ base := by
    funext z
    rw [R.targetExtension_read part₀ regular cc inside z.property] <;> rfl
  rw [←eq₀]
  exact ⟨R.selectedCoefficient part₀ regular cc inside order 0 C₀ R.targetExtension
    R.targetExtension_smooth j⟩

/-- These two prices come from the physical zero-moment offset and the
Gram inverse acting on every basis vector of the full covector space.
They precede all later observation widths on this particular chart. -/
theorem OriginalSpatialSiteRoom.geometry_prices (order : ℕ)
    {I₀ : Type*} [Fintype I₀] (basis : Basis I₀ ℝ (StrongDual ℝ S₀)) (J : ℕ) :
    ∃ C₀ C₁ : ℝ,0≤C₀ ∧ 0≤C₁ ∧ ∀ v : {s:ℝ // 0<s},(v:ℝ)≤1 →
      ForcingJet J v (Nₚ).domain (Nₚ).domain ((Nₚ).zeroMeanOffset Aₚ) C₀ ∧
      ForcingJet J v (Nₚ).domain (Nₚ).domain ((Nₚ).zeroMeanResponse Aₚ) C₁ :=
  (R.gaussian part₀ regular cc inside order).exists_zeroMean_geometry_prices_of_unit
    (R.polarization part₀ regular cc inside order)
    (fun k=>(R.gaussian_unit_with_prices part₀ regular cc inside order k).choose)
    (R.selectedGeometry part₀ regular cc inside order) basis J

/-- Uniform strict positivity on the compact observation closure for
every original label and all inputs with the stated norm bound. -/
theorem OriginalSpatialSiteRoom.positive_intensity (order : ℕ) :
    let G := R.gaussian part₀ regular cc inside order
    ∃ rate>0,∀ (bound C₀ : ℝ),0≤bound→rate*(1+bound)≤C₀→∀ z:(Nₚ).domain,
      ∀ j : Fin R.packet.count,∀ H₁ : StrongDual ℝ S₀,‖H₁‖≤bound →
        0<(Aₚ z).selected 0 C₀ H₁ (G.labels z j).1 (G.labels z j).2 := by
  classical
  intro G
  let geo := R.selectedGeometry part₀ regular cc inside order
  have into (j : Fin R.packet.count) : closure R.active⊆(geo j).domain := fun z hz =>
    R.ground.gateInside (subset_tsupport R.ground.gate ((R.ground.plateau z hz).eq_of_nhds.trans_ne one_ne_zero))
  choose fee positive buy using fun j =>
    (geo j).exists_native_positive_intensity (closure R.active) R.ground.compactCenter (into j)
  let total := 1+∑ j,fee j
  have nn : 0≤∑ j,fee j := Finset.sum_nonneg (fun j _=>(positive j).le)
  refine ⟨total,by dsimp [total]; linarith,?_⟩
  intro bound C₀ hb hc z j H₁ price
  have hj : fee j≤total := (Finset.single_le_sum (fun k _=>(positive k).le) (Finset.mem_univ j)).trans
    (by dsimp only [total]; linarith)
  exact buy j bound C₀ hb ((mul_le_mul_of_nonneg_right hj (by linarith)).trans hc)
    z (subset_closure z.property) rfl H₁ price

/-- The literal table of the fixed two-position Gaussian plan. -/
def OriginalSpatialSiteRoom.table (order : ℕ) : MaterialPrimaryTable Aₚ :=
  (R.gaussian part₀ regular cc inside order).table (R.polarization part₀ regular cc inside order)

theorem OriginalSpatialSiteRoom.supply :
    R.packet.SuppliesOn (site:=site) (i:=idx) R.haar R.compact R.radius R.subset R.signed := by
  intro part reg compact support order D₁ A
  let G := R.gaussian part reg compact support order
  let paid := R.polarization part reg compact support order
  exact ⟨G,paid,rfl,rfl,fun z j=>R.packet.common_column R.haar R.compact z.val (R.subset z.property) j,
    fun _ _=>⟨rfl,rfl,rfl,rfl⟩,G.table paid,rfl,G.table_native paid⟩

/-- An elected Gaussian source and all of its exact polarizations on one
allocated room. The table is always the one formed from these plans. -/
structure OriginalSpatialSiteRoom.Table (order : ℕ) where
  family : SpatialGaussianFamily (site:=site) (i:=idx) Aₚ (Fin R.packet.count)
  sameFamily : family=R.gaussian part₀ regular cc inside order
  energy : ∀ j,GaussianSourcePlan.EnergyAgreement (family.plan j) (family.measureData j)
  grade : family.order=order
  sameHaar : family.haar=R.packet.commonHaar
  sameColumn : ∀ z j,((Aₚ z).menu (family.labels z j).1).column (family.labels z j).2=
    (R.packet.menu z.val (R.subset z.property)).column j

theorem OriginalSpatialSiteRoom.has_table (order : ℕ) :
    Nonempty (R.Table part₀ regular cc inside order) := by
  exact ⟨⟨R.gaussian part₀ regular cc inside order,rfl,R.polarization part₀ regular cc inside order,rfl,rfl,
    fun z j=>R.packet.common_column R.haar R.compact z.val (R.subset z.property) j⟩⟩

/-- On a reached room the complete tensor target has a smooth covector
reading because it agrees with the normal equation on the already chosen
material neighborhood. This proof uses only that local agreement. -/
theorem OriginalSpatialSiteRoom.Table.smooth_difference {order : ℕ}
    (tab : R.Table part₀ regular cc inside order) (C₀ : ℝ) :
    ContDiffOn ℝ ∞ ((Nₚ).materialMeanDifference Aₚ (tab.family.table tab.energy) site.demand C₀ 0) (Nₚ).domain := by
  let target := (Nₚ).readGlobalMeanTensor site.demand
  let field := R.packet.selectedField C₀ target
  let Tₚ := tab.family.table tab.energy
  have original : EqOn target R.normal.forcing (Nₚ).domain := by
    intro z hz
    rw [show target z=integerFeedbackStressRead (Nₚ).stress (chartTensorField (site.chart idx) site.demand.val z)
      from congrFun ((Nₚ).readGlobalMeanTensor_eq_fixedStressRead site.demand) z]
    change integerFeedbackStressRead R.normal.stress (chartTensorField (site.chart idx) site.demand.val z)=_
    rw [R.tensor_eq]
    exact (R.forcing (R.subset hz)).symm
  have regTarget : ContDiffOn ℝ ∞ target (Nₚ).domain := (R.normal.forcingSmooth.mono
    (R.subset.trans R.packet.inDomain)).congr (fun _ hz => original hz)
  have regField := R.packet.selectedField_smooth C₀ target R.active Metric.isOpen_ball R.subset R.signed regTarget
  have named := R.packet.spatial_table_selected_field (site:=site) (i:=idx) R.haar R.compact
    R.active Metric.isOpen_ball R.subset part₀ regular cc inside R.signed Tₚ site.demand C₀
  apply (regField.sub regTarget).congr
  intro z hz
  have id₀ : (Nₚ).primaryMeanLeadingOnChart Aₚ Tₚ site.demand C₀ z-
      (Nₚ).materialMeanDifference Aₚ Tₚ site.demand C₀ 0 z=target z := by
    simpa only [NormalMeanChart.primaryMeanLeadingOnChart,dif_pos hz,target] using
      ((Nₚ).materialMeanDifference_coefficients Aₚ Tₚ site.demand C₀ ⟨z,hz⟩).1
  change (Nₚ).materialMeanDifference Aₚ Tₚ site.demand C₀ 0 z=field z-target z
  change _-(Nₚ).materialMeanDifference Aₚ Tₚ site.demand C₀ 0 z=target z at id₀
  rw [←show (Nₚ).primaryMeanLeadingOnChart Aₚ Tₚ site.demand C₀ z=field z from named hz,←id₀]
  abel

theorem OriginalSpatialSiteRoom.table_smooth (order : ℕ) (C₀ : ℝ) :
    ContDiffOn ℝ ∞ ((Nₚ).materialMeanDifference Aₚ (R.table part₀ regular cc inside order) site.demand C₀ 0)
      (Nₚ).domain := by
  let tab : R.Table part₀ regular cc inside order :=
    { family:=R.gaussian part₀ regular cc inside order,sameFamily:=rfl,
      energy:=R.polarization part₀ regular cc inside order,grade:=rfl,sameHaar:=rfl,
      sameColumn:=fun z j=>R.packet.common_column R.haar R.compact z.val (R.subset z.property) j }
  exact OriginalSpatialSiteRoom.Table.smooth_difference R part₀ regular cc inside tab C₀

/-- Every target in the actual triangular mean recurrence extends smoothly
on the original ambient space. Each stage's density uses the same buffered
unit polynomial; no stage changes the Gaussian plan or its material domain. -/
theorem OriginalSpatialSiteRoom.recursive_intensities (order : ℕ) (C₀ : ℝ) :
    let G := R.gaussian part₀ regular cc inside order
    let pol := R.polarization part₀ regular cc inside order
    let tab := G.table pol
    let base := fun z:(Nₚ).domain => (Nₚ).readGlobalMeanTensor site.demand z.val
    let stage := constructedMeanGrade Aₚ base C₀ tab.operator
    ∀ k:ℕ,(∃ target:Model→StrongDual ℝ S₀,ContDiff ℝ ∞ target ∧ ∀ z:(Nₚ).domain,target z.val=(stage k).1 z) ∧
      ∃ E:∀ j,G.Coefficients j (stage k).2,∀ j,closure (Nₚ).domain⊆interior (E j).compactCenters := by
  classical
  intro G pol tab base stage
  choose unit thick _cylinder _density using fun j => R.gaussian_unit_with_cylinder part₀ regular cc inside order j
  let geo := R.selectedGeometry part₀ regular cc inside order
  have solve (k:ℕ) (target:Model→StrongDual ℝ S₀) (reg:ContDiff ℝ ∞ target)
      (same:∀ z:(Nₚ).domain,target z.val=(stage k).1 z) :
      ∃ E:∀ j,G.Coefficients j (stage k).2,∀ j,closure (Nₚ).domain⊆interior (E j).compactCenters := by
    have selected (j : Fin R.packet.count) (z : (Nₚ).domain) :
        (geo j).extendedSelected k C₀ target z.val =
          (stage k).2 z (G.labels z j).1 (G.labels z j).2 := by
      rw [(geo j).extendedSelected_same k C₀ target z,same z]
      change _=(constructedMeanGrade Aₚ base C₀ tab.operator k).2 z _ _
      rw [constructedMeanGrade_intensity Aₚ base C₀ tab.operator k] <;> rfl
    let E := fun j => (unit j).of_unit (stage k).2 ((geo j).extendedSelected k C₀ target)
      ((geo j).extendedSelected_smooth k C₀ target reg) (selected j)
    exact ⟨E,fun j=>thick j⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k previous =>
    have target : ∃ ext:Model→StrongDual ℝ S₀,ContDiff ℝ ∞ ext ∧
        ∀ z:(Nₚ).domain,ext z.val=(stage k).1 z := by
      cases k with
      | zero =>
        refine ⟨R.targetExtension,R.targetExtension_smooth,?_⟩
        intro z
        exact (R.targetExtension_read part₀ regular cc inside z.property).trans
          (congrFun (constructedMeanGrade_initial Aₚ base C₀ tab.operator).1 z).symm
      | succ d₀ =>
        have each (j : Fin (d₀+1)) : ∃ ext:Model→StrongDual ℝ S₀,ContDiff ℝ ∞ ext ∧
            ∀ z:(Nₚ).domain,ext z.val=tab.operator (j.val+1) (stage ((d₀+1)-(j.val+1))).2 z := by
          have lt : (d₀+1)-(j.val+1)<d₀+1 := by omega
          obtain ⟨E,buffer⟩ := (previous _ lt).2
          exact buffered_spatial_operator G pol (stage ((d₀+1)-(j.val+1))).2 (j.val+1)
            R.ground.compactCenter E buffer
        choose ext reg read using each
        refine ⟨fun x=> -(∑ j,ext j x),(ContDiff.sum (s:=Finset.univ) (fun j _=>reg j)).neg,?_⟩
        intro z
        rw [show (stage (d₀+1)).1 z=_ from constructedMeanGrade_higher Aₚ base C₀ tab.operator d₀ z]
        exact congrArg Neg.neg (Finset.sum_congr rfl (fun j _=>read j z))
    obtain ⟨extension,smooth,reads⟩ := target
    exact ⟨⟨extension,smooth,reads⟩,solve k extension smooth reads⟩

/-- Prices for all positive degrees of this very table. The forcing and
source site remain fixed, while the observation width can be chosen later.
The price includes the original spatial and angular Haar integrals. -/
theorem OriginalSpatialSiteRoom.positive_grade_price (order : ℕ) (C₀ : ℝ) (k J : ℕ) :
    let tab := R.table part₀ regular cc inside order
    let Δ := (Nₚ).materialMeanDifference Aₚ tab site.demand C₀ (k+1)
    ContDiffOn ℝ ∞ Δ (Nₚ).domain ∧ ∃ cost ≥ 0, ∀ v:{w:ℝ//0<w},(v:ℝ)≤1 →
      WeightedJetBound J v (Nₚ).domain Δ cost := by
  intro tab Δ
  let G := R.gaussian part₀ regular cc inside order
  let pol := R.polarization part₀ regular cc inside order
  let stages := constructedMeanGrade Aₚ (fun z:(Nₚ).domain=>(Nₚ).readGlobalMeanTensor site.demand z.val)
    C₀ tab.operator
  have rows (q₁ : Fin ((k+1)+1)) (j : Fin R.packet.count) :
      G.Coefficients j (stages ((k+1)-q₁.val)).2 :=
    ((R.recursive_intensities part₀ regular cc inside order C₀ ((k+1)-q₁.val)).2.choose) j
  exact G.exists_positive_difference_price pol site.demand C₀ k rows J

/-- Passing from the original physical map to the divided map rescales
its Hessian by the same scalar as its first derivative. In particular
the two normal spaces are equal at every point of the chart. -/
theorem mixed_chart_divided_jets :
    let e := site.chart idx
    let F := site.reference ∘ (e.symm:Model→M)
    let B := site.G ∘ (e.symm:Model→M)
    ∀ z∈e.target, firstJetNormal (fderiv ℝ B z)=firstJetNormal (fderiv ℝ F z) ∧
      ∀ u v,fderiv ℝ (fderiv ℝ B) z u v=(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z u v := by
  intro e F B
  have atlas : e∈IsManifold.maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart idx) (site.center idx) site.scale
  have smooth : ContDiffOn ℝ ∞ F e.target := fun y hy =>
    (((site.smooth (e.symm y)).comp y
      (contMDiffAt_symm_of_mem_maximalAtlas atlas hy)).contDiffAt).contDiffWithinAt
  have diff := smooth.fderiv_of_isOpen e.open_target (m:=∞) (by simp)
  have first : EqOn (fderiv ℝ B) (fun y=>(site.scale:ℝ)⁻¹ • fderiv ℝ F y) e.target := by
    intro y hy
    have hd := ((smooth.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    exact (hd.const_smul ((site.scale:ℝ)⁻¹)).fderiv
  intro z hz
  have hd := ((diff.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have second : fderiv ℝ (fderiv ℝ B) z=(site.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ F) z :=
    ((first.eventuallyEq_of_mem (e.open_target.mem_nhds hz)).fderiv_eq).trans
      (hd.const_smul ((site.scale:ℝ)⁻¹)).fderiv
  refine ⟨?_,fun u v=>congrArg (fun L => (L : Model→L[ℝ] Model→L[ℝ] Target) u v) second⟩
  unfold firstJetNormal
  congr 1
  rw [first hz]
  ext w
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(site.scale:ℝ)⁻¹ • v,map_smul _ _ _⟩
  · rintro ⟨v,rfl⟩
    refine ⟨(site.scale:ℝ) • v,?_⟩
    change (site.scale:ℝ)⁻¹ • (fderiv ℝ F z) ((site.scale:ℝ) • v)=_
    rw [map_smul,smul_smul,inv_mul_cancel₀ site.scale.property.ne',one_smul]

/-- The divided strain of any actual placed field agrees throughout the observing
chart in both normalizations. -/
theorem mixed_divided_strain_observer (site : MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (field : QuarticMeanField n M) (obs : OpenPartialHomeomorph M Model)
    (atlas : obs∈IsManifold.maximalAtlas IM ∞ M) :
    EqOn (chartTensorField obs (linearStrain (I:=IM) site.slope site.G field.field))
      (chartTensorField obs (linearStrain (I:=IM) site.σ site.reference field.field)) obs.target := by
  let F := site.reference ∘ (obs.symm:Model→M)
  let B := site.G ∘ (obs.symm:Model→M)
  have reg : ContDiffOn ℝ ∞ F obs.target :=
    (site.smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas atlas)).contDiffOn
  have regB : ContMDiff IM 𝓘(ℝ,Target) ∞ site.G :=
    (show ContDiff ℝ ∞ (fun a:Target=>(site.scale:ℝ)⁻¹ • a) from
      contDiff_id.const_smul ((site.scale:ℝ)⁻¹)).contMDiff.comp site.smooth
  intro z hz
  have hd := ((reg.contDiffAt (obs.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have first : fderiv ℝ B z=(site.scale:ℝ)⁻¹ • fderiv ℝ F z :=
    (hd.const_smul ((site.scale:ℝ)⁻¹)).fderiv
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change site.slope⁻¹ * chartBilinCoefficient obs (metricCrossTerm (I:=IM) site.G field.field) u v z=
    site.σ⁻¹ * chartBilinCoefficient obs (metricCrossTerm (I:=IM) site.reference field.field) u v z
  rw [metricCrossTerm_chart_eqOn obs atlas site.G field.field regB field.smooth u v hz,
    metricCrossTerm_chart_eqOn obs atlas site.reference field.field site.smooth field.smooth u v hz,first]
  simp only [ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,
    MixedPhysicalSite.σ,mul_inv_rev] <;> ring

end PlacedFiniteMaterialTables
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
