import CriticalEmbedding.Coefficients.Shape.ChargedMesh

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
section ReachedPhysicalCoefficients
open CriticalEmbedding.Convergence.Smoothing
open GlobalEmbedding.Offline CriticalEmbedding.NewBatch09
open Endpoint GaussianPrimary MeasureTheory Metric IsManifold CriticalEmbedding.Convergence
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)
variable (H₁:ReachedGaussianTarget R E₀)
section ChargedPhaseObservation
variable {U : MixedPhysicalWeight (ℕ⊕ℕ) n M} {layoutSite : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    {cover : MixedPrimaryCover layoutSite U} {src : Fin U.weight.count → FixedGaussianMaterial site}
    {geometry : Fin U.weight.count → L × (CriticalEmbedding.E n) × StrongDual ℝ (CriticalEmbedding.E n)}

theorem ReachedGaussianPartition.charged_material_grid_source {q₁:ℕ} {F₁ BIdx:Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [Fintype BIdx] [DecidableEq BIdx] [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (src:Fin U.weight.count→FixedGaussianMaterial site)
    (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) (room:Fin U.weight.count→↥E₀.labels)
    (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) (d:ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other)
      (chargedWaveRegister U.weight.count d later)) U)
    (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (named:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    (δ A:ℝ) (hA:1≤A) (compare:ChargedAtlasComparisonNear site.atlas ⟨site.window,site.closed,site.inside⟩ δ A)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ)
    (mesh:A*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ)) (degree N:ℕ) (m:(ℕ⊕ℕ)→₀ℤ)
    (liveCell:(physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (observation:2*materialGridRadius n b≤site.atlas.radius)
    (value:ℝ) (valueNonnegative:0≤value) (bounded:∀a,‖(geometry a).2.2‖≤value)
    (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₁)
    (rates:MixedInverseRates) (cost:MaterialGridKernelCosts) (orderPositive:1≤N)
    (exponent Δ:ℝ) (domain:Set Model) (frame:Model→CriticalEmbedding.E q₁→L[ℝ] Target)
    (strength:Model→CriticalEmbedding.E q₁→L[ℝ] CriticalEmbedding.E q₁) :
    let waves:=chargedWaveRegister U.weight.count d later
    let installed:=site.withMaterialPhases (chargedPhaseRegister src other) waves
    let obs:=site.chart o
    let palette:=fourierCellPrimaryPalette installed U cover o (nativeGridPaletteWindow site origins b o idx)
    let c:=nativeGridCenter (origins o) b idx
    let rad:=materialGridRadius n b
    let ball:=Metric.closedBall c rad
    let T:ℝ:=site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let weight:=site.amplitude^exponent
    let ell:=Real.sqrt weight
    let map₀:=site.G ∘ (obs.symm:Model→M)
    let row:=physicalMaterialShapeRow tensor site.slope map₀ frame strength c
    let ξ:=chargedObservedFrequency site.chart geometry other obs c
    let nominal:=∑l∈m.support,((m l:ℝ)*(weight/waves l)) • ξ l
    m∈integerPrimaryWords palette degree →
    IsOpen domain → ball⊆domain → domain⊆obs.target →
    ell≤1 → ell≤Δ → weight≤d^2 →
    value*T≤rates.phase → value*T^2≤cost.hessian → value*T^(N+1)≤rates.phaseJet →
    (degree:ℝ)*(value*T)+1≤cost.angles →
    ∀e:row.ker ≃ₗᵢ[ℝ] F₁, 2*Δ≤|(materialGridCenterMatrix tensor dual basis row e nominal).det| →
    (∀z∈ball,(∑l:Fin q₁,‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow site.slope map₀ (physicalShapeColumns frame strength l)) z‖)≤cost.rowSlope) →
    PhysicalSourceRowGeometry tensor site.slope map₀ frame strength domain ball ell (Δ/2) N rates.immersion
      rates.position (2*(rates.shapeJet:ℝ)) rates.rightInverse rates.frame rates.strength →
    (materialGridCenterCarrier installed o m exponent c=Complex.ofRealCLM.comp nominal) ∧
      ∃source:MaterialGridCarrierSource installed tensor dual basis rates cost N o m c rad exponent Δ,
        source.nominal=nominal ∧ source.frame=frame ∧ source.strength=strength ∧
          source.domain=domain ∧ HEq source.referenceBasis e := by
  intro waves installed obs palette c rad ball T weight ell map₀ row ξ nominal admitted opened inside target
    small fits chosenBand first second higher angles e gap rowFee sourceGeometry
  have tested:=E₀.charged_material_grid_source_at_reference R src geometry room other later d cover layout named
    w bumps wide δ A hA compare carried origins b o idx collar mesh degree N m liveCell observation
    value valueNonnegative bounded dual basis rates cost orderPositive exponent Δ domain frame strength
    admitted opened inside target small fits chosenBand first second higher angles
  apply tested.2 nominal tested.1 _ e gap rowFee sourceGeometry
  rw [sub_self,norm_zero]
  exact mul_nonneg (cost.spectralFraction tensor dual basis rates).property.le ((Real.sqrt_nonneg _).trans fits)

theorem ReachedGaussianPartition.charged_material_grid_source_on_coarse_mesh {q₁:ℕ} {F₁ BIdx:Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [Fintype BIdx] [DecidableEq BIdx] [DecidableEq L]
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} (src:Fin U.weight.count→FixedGaussianMaterial site)
    (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) (room:Fin U.weight.count→↥E₀.labels)
    (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) (d:ℝ)
    (cover:MixedPrimaryCover (site.withMaterialPhases (chargedPhaseRegister src other)
      (chargedWaveRegister U.weight.count d later)) U)
    (layout:E₀.ChargedBufferedLayout R cover src geometry room)
    (named:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (wide:∀i:↥E₀.labels,8*(w:ℝ)≤E₀.width i.val)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (spectral detPrice:{s:ℝ//0<s})
    (paid:OriginalChargedRadialMeshAt site.atlas ⟨site.window,site.closed,site.inside⟩ par spectral detPrice site.amplitude site.positive)
    (width:(w:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128)
    (carried:∀o:L,tsupport (site.atlas.part o)⊆site.window o)
    (origins:L→Model) (b:{t:ℝ//0<t}) (o:L) (idx:Fin n→ℤ)
    (spacing:(b:ℝ)=Real.sqrt (site.amplitude^blockExponent stage)) (degree N:ℕ) (m:(ℕ⊕ℕ)→₀ℤ)
    (liveCell:(physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty)
    (value:ℝ) (valueNonnegative:0≤value) (bounded:∀a,‖(geometry a).2.2‖≤value)
    (dual:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₁)
    (rates:MixedInverseRates) (cost:MaterialGridKernelCosts) (orderPositive:1≤N)
    (exponent Δ:ℝ) (domain:Set Model) (frame:Model→CriticalEmbedding.E q₁→L[ℝ] Target)
    (strength:Model→CriticalEmbedding.E q₁→L[ℝ] CriticalEmbedding.E q₁) :
    let waves:=chargedWaveRegister U.weight.count d later
    let installed:=site.withMaterialPhases (chargedPhaseRegister src other) waves
    let obs:=site.chart o
    let palette:=fourierCellPrimaryPalette installed U cover o (nativeGridPaletteWindow site origins b o idx)
    let c:=nativeGridCenter (origins o) b idx
    let rad:=materialGridRadius n b
    let ball:=Metric.closedBall c rad
    let T:ℝ:=site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let weight:=site.amplitude^exponent
    let ell:=Real.sqrt weight
    let map₀:=site.G ∘ (obs.symm:Model→M)
    let row:=physicalMaterialShapeRow tensor site.slope map₀ frame strength c
    let ξ:=chargedObservedFrequency site.chart geometry other obs c
    let nominal:=∑l∈m.support,((m l:ℝ)*(weight/waves l)) • ξ l
    m∈integerPrimaryWords palette degree →
    IsOpen domain → ball⊆domain → domain⊆obs.target →
    ell≤1 → ell≤Δ → weight≤d^2 →
    value*T≤rates.phase → value*T^2≤cost.hessian → value*T^(N+1)≤rates.phaseJet →
    (degree:ℝ)*(value*T)+1≤cost.angles →
    ∀e:row.ker ≃ₗᵢ[ℝ] F₁, 2*Δ≤|(materialGridCenterMatrix tensor dual basis row e nominal).det| →
    (∀z∈ball,(∑l:Fin q₁,‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow site.slope map₀ (physicalShapeColumns frame strength l)) z‖)≤cost.rowSlope) →
    PhysicalSourceRowGeometry tensor site.slope map₀ frame strength domain ball ell (Δ/2) N rates.immersion
      rates.position (2*(rates.shapeJet:ℝ)) rates.rightInverse rates.frame rates.strength →
    (materialGridCenterCarrier installed o m exponent c=Complex.ofRealCLM.comp nominal) ∧
      ∃source:MaterialGridCarrierSource installed tensor dual basis rates cost N o m c rad exponent Δ,
        source.nominal=nominal ∧ source.frame=frame ∧ source.strength=strength ∧
          source.domain=domain ∧ HEq source.referenceBasis e := by
  let windows:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
  let compare:=original_charged_chart_displacement_near site.atlas windows
  let δ₀:=compare.choose
  let A₀:=compare.choose_spec.2.choose
  have size:(2*(n+1:ℝ))*(b:ℝ)≤δ₀:=by rw [spacing]; exact paid.2.1
  have collar:(site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ))≤δ₀:=
    (mul_le_of_le_one_left (by positivity) site.smallScale).trans size
  have mesh:A₀*((2*(n+1:ℝ))*(b:ℝ))≤4*(w:ℝ):=by
    rw [spacing,width]
    exact paid.2.2.1
  have obs:2*materialGridRadius n b≤site.atlas.radius:=by
    change 2*((Real.sqrt (n:ℝ)+1)*(b:ℝ))≤_
    rw [spacing]
    exact paid.2.2.2.1
  exact E₀.charged_material_grid_source R src geometry room other later d cover layout named w bumps wide
    δ₀ A₀ compare.choose_spec.2.choose_spec.1 compare.choose_spec.2.choose_spec.2 carried origins
    b o idx collar mesh degree N m liveCell obs value valueNonnegative bounded dual basis rates cost
    orderPositive exponent Δ domain frame strength

end ChargedPhaseObservation

/-- The same support register and both native velocity operators of each elected
physical letter. Each price retains its original positive angular weight and
spatial density. The phases outside the registered primary letters are free. -/
theorem ReachedGaussianPartition.charged_sitewise_native_velocities_with_center_radius [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
      (∀a:Fin U.weight.count,cover.body a⊆closedBall (center a)
        (Real.sqrt (n:ℝ)*((d:ℝ)*(2/site.amplitude^par.β)))) ∧
      ∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  classical
  intro d prim U layout enum room pick center jac magnitude tariff count
  let angle := fun a:Fin U.weight.count=>(enum a).2.2
  let sites (i:↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have hc (a:Fin U.weight.count) : center a∈(E₀.equation R (room a)).domain := by
    apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
  have receipt (a:Fin U.weight.count) := E₀.charged_site_sampled_material_with_buffer R order p N C
    (room a) (pick a).1 (cut _) rate value positive (early _) par band site.positive small (admitted _ _)
    w within bumps siteSmall (center a) (hc a) jac (atoms (room a) (enum a).1.2) (angle a)
  choose src sourceEq centerEq widthEq frequencies wideBody inOriginal carried data dataCenter dataWidth dataFreq freqCap profileEq realEq imagEq using receipt
  have bodies (a:Fin U.weight.count) := E₀.charged_grid_position_body R order p C par band site.positive
    (room a) (pick a).1 (admitted _ _) (center a) (hc a) jac (atoms (room a) (enum a).1.2) (angle a)
  have inj : Injective (fun a:Fin U.weight.count=>(room a,(pick a).1.val,(angle a).val,-(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i:↥E₀.labels=>(R i.val).packet.count)
      sites (fun i l=>(atoms i l).count)).comp enum.injective
  obtain ⟨cover,countEq,lossEq,_,sourceId,bodyId⟩ := E₀.grid_cover_with_data R order par (x:=x) small
    step spacing w bumps sheets angles sheetBound U room pick (fun a=>(angle a).val)
    (fun a=>(angle a).isLt.trans_le (angleBound _ _)) inj (fun _=>rfl) bodies
  refine ⟨cover,countEq,lossEq,src,?_,?_,?_⟩
  · constructor
    · intro a
      rw [sourceId,bodyId]
      exact ⟨rfl,sourceEq a,centerEq a,frequencies a,inOriginal a⟩
    · intro a
      refine ⟨sourceEq a,wideBody a,?_⟩
      change (site.chart (src a).source).symm '' cover.body a⊆tsupport (E₀.amplitude R (room a))
      rw [sourceEq a,bodyId]
      exact (bodies a).2.2.2.2.1
  · intro a z hz
    rw [bodyId] at hz
    let cap:ℝ:=(d:ℝ)*(2/site.amplitude^par.β)
    have nonnegative:0≤cap:=mul_nonneg d.property.le (div_nonneg (by norm_num) (Real.rpow_pos_of_pos site.positive _).le)
    have coord (k:Fin n):|(z-center a) k|≤cap:=by
      apply (bodies a).2.2.2.2.2 (2:ℝ≥0) _ z hz k
      intro v hv k
      have q:v∈Metric.closedBall (0:Model) 2:=(R (room a).val).ground.cutSupport hv
      exact (PiLp.norm_apply_le v k).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using q)
    have squared:‖z-center a‖^2≤(n:ℝ)*cap^2:=by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑k:Fin n,‖(z-center a) k‖^2≤∑_k:Fin n,cap^2:=by
          apply Finset.sum_le_sum
          intro k _
          exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using coord k) 2
        _=(n:ℝ)*cap^2:=by simp
    change _root_.Dist.dist z (center a)≤Real.sqrt (n:ℝ)*cap
    simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg (z-center a)),
      Real.sqrt_mul (Nat.cast_nonneg n : (0:ℝ)≤n),Real.sqrt_sq nonnegative] using Real.sqrt_le_sqrt squared
  intro a e φ tab fee
  dsimp only [e,φ,tab]
  rw [sourceId,bodyId]
  let e := site.chart (owner (room a).val)
  let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
  let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
  let F := data a
  have tagged : φ (.inl a.val)=(src a).extension.phase ∘ (e.symm:Model→M) := by
    simp [φ,chargedPhaseRegister,a.isLt]
  have re : EqOn ((U.weight.realField a) ∘ (e.symm:Model→M))
      (magnitude a • GaussianPrimary.realPosition F.frequency F.realShape F.imagShape F.center F.spatial) F.native := by
    intro z hz
    change U.weight.realField a (e.symm z)=magnitude a • _
    rw [show U.weight.realField a = _ from realEq a]
    exact congrArg (fun y:Target=>magnitude a • y) (F.realPosition hz)
  have im : EqOn ((U.weight.imagField a) ∘ (e.symm:Model→M))
      (magnitude a • GaussianPrimary.imagPosition F.frequency F.realShape F.imagShape F.center F.spatial) F.native := by
    intro z hz
    change U.weight.imagField a (e.symm z)=magnitude a • _
    rw [show U.weight.imagField a = _ from imagEq a]
    exact congrArg (fun y:Target=>magnitude a • y) (F.imagPosition hz)
  have sm : ContMDiff IM 𝓘(ℝ,Target) ∞ (U.weight.imagField a) :=
    ((atoms (room a) (enum a).1.2).positions (prim (room a) (enum a).1.2)).imagSmooth (angle a)
  have smallD : (F.spatial:ℝ)≤1 := (congrArg Subtype.val (dataWidth a)).le.trans (admitted (room a) (pick a).1).1
  have phase := F.phase
  rw [←tagged] at phase
  have wkey : chargedWaveRegister U.weight.count d later (.inl a.val)=(F.spatial:ℝ)^2 := by
    simpa only [chargedWaveRegister,if_pos a.isLt] using F.width
  have native := sampled_gaussian_native_velocity (W:=U.weight) a (.inl a.val) tab φ (chargedWaveRegister U.weight.count d later)
    rfl e (original_mixed_chart_maximal (site:=site) _) sm N F.spatial smallD wkey
    F.native F.normalized (E₀.chargedGridBody R order par (x:=x) site.positive (room a) (pick a).1 (center a))
    F.openNative F.openNormalized F.marked F.target F.center F.frequency F.realShape F.imagShape
    (magnitude a) (F.profile:ℝ) F.maps phase re im F.realJets F.imagJets
  refine ⟨rfl,sourceEq a,centerEq a,widthEq a, (by simpa only [dataFreq a] using freqCap a),carried a,
    F.native,F.openNative,F.marked,F.target,?_⟩
  have nonneg : 0≤magnitude a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  simpa only [F,fee,abs_of_nonneg nonneg,dataWidth a,profileEq a,dataFreq a] using native

theorem ReachedGaussianPartition.charged_sitewise_native_velocities_on_buffer [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
      ∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  obtain ⟨cover,countEq,lossEq,src,layout,_,rows⟩:=
    E₀.charged_sitewise_native_velocities_with_center_radius R order p N sheets angles C par band
      small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted atoms angleBound other later
  exact ⟨cover,countEq,lossEq,src,layout,rows⟩

theorem ReachedGaussianPartition.charged_sitewise_native_velocities_with_mark [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      ChargedPhaseLayout cover src (E₀.chargedGridPhaseData R order step d atoms) ∧
      ∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  classical
  intro d prim U layout enum room pick center jac magnitude tariff count
  obtain ⟨cover,hc,hl,src,geometry,prices⟩:=E₀.charged_sitewise_native_velocities_on_buffer R order p N sheets angles C par band small step spacing w within
    bumps siteSmall sheetBound cut rate value positive early admitted atoms angleBound other later
  exact ⟨cover,hc,hl,src,geometry.1,prices⟩

theorem ReachedGaussianPartition.charged_sitewise_native_velocities_with_waves [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (chargedWaveRegister U.weight.count d later)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  intro d prim U layout enum room pick center jac magnitude tariff count
  obtain ⟨cover,hc,hl,src,_,vel⟩ := E₀.charged_sitewise_native_velocities_with_mark R order p N
    sheets angles C par band small step spacing w within bumps siteSmall sheetBound cut rate value positive
    early admitted atoms angleBound other later
  exact ⟨cover,hc,hl,src,vel⟩

/-- The same support register and both native velocity operators of each elected
physical letter. Each price retains its original positive angular weight and
spatial density. The phases outside the registered primary letters are free. -/
theorem ReachedGaussianPartition.charged_sitewise_native_velocities [DecidableEq L]
    (order p N sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let jac := ((step:ℝ)/(d:ℝ))^n
    let magnitude := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
      Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    ∃cover:MixedPrimaryCover site U, cover.countRate=count.coefficient ∧ cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∃src:Fin U.weight.count→FixedGaussianMaterial site,∀a:Fin U.weight.count,
        let e := site.chart (cover.source a)
        let φ := fun key=>(chargedPhaseRegister src other key) ∘ (e.symm:Model→M)
        let tab := WeightCarrierTable.integer U.weight U.label φ (fun _=>(d:ℝ)^2)
        let fee := magnitude a * tariff * (1+(2:ℝ)^N*‖(src a).frequency‖)
        cover.source a=owner (room a).val ∧ (src a).source=cover.source a ∧
          (src a).center=center a ∧ (src a).width=d ∧ ‖(src a).frequency‖≤value ∧
          e.symm '' cover.body a⊆site.window (cover.source a) ∧
          ∃O:Set Model,IsOpen O ∧ cover.body a⊆O ∧ O⊆e.target ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).1) fee ∧
            ForcingJet N d O (cover.body a) (fun z=>(fullIntegerVelocityOperators tab e z (some a)).2) fee := by
  let d:=Real.sqrt (site.amplitude^x)
  have fixed (k:ℕ) : chargedWaveRegister k d (fun _=>(d:ℝ)^2)=(fun _=>(d:ℝ)^2) := by
    funext a
    cases a <;> simp [chargedWaveRegister]
  simpa only [fixed] using E₀.charged_sitewise_native_velocities_with_waves R order p N sheets angles
    C par band small step spacing w within bumps siteSmall sheetBound cut rate value positive early admitted
    atoms angleBound other (fun _=>(d:ℝ)^2)

/-- The spatial Jacobian, each corrected angular mass, and the center strength all
have separate bounds on the same grid. This estimate uses only the zeroth-order
entries of the already funded coefficients and allows a zero density. -/
private theorem ReachedGaussianPartition.charged_grid_magnitude_bound (order p J:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (d w step:{t:ℝ//0<t}) (small:(d:ℝ)≤w) (mesh:(step:ℝ)≤d)
    (c:Model) (hc:c∈(E₀.equation R i).domain) (fees:ℕ→ℝ×ℝ)
    (source:∀j≤p,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2)
    (μcap sheetCap:ℝ≥0) (hm:(E₀.gaussian R order i).law₀.real univ≤μcap)
    (hs:((R i.val).packet.density a:ℝ)≤sheetCap)
    (atoms:OriginalAngularAtoms (E₀.gaussian R order i).law₀) (l:Fin atoms.count) :
    let jac:=((step:ℝ)/(d:ℝ))^n
    Real.sqrt (atoms.weight l)*Real.sqrt (jac*((R i.val).packet.density a:ℝ)*
      max 0 (E₀.actualStrength R order p C i a d c)) ≤
      Real.sqrt μcap*Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees) := by
  intro jac
  have mass : atoms.weight l≤μcap := (Finset.single_le_sum (s:=Finset.univ)
    (fun j _=>(atoms.positive j).le) (Finset.mem_univ l)).trans (atoms.mass.le.trans hm)
  let coef:=fun j:ℕ=>(E₀.sharedTargets R order C j).densityRead R E₀ order j C i a c
  have one : (d:ℝ)/(w:ℝ)≤1 := (div_le_one w.property).mpr small
  have point (j : Fin (p+1)) : (d:ℝ)^j.val*coef j.val≤|(fees j.val).2| := by
    have h := (source j.val (Nat.le_of_lt_succ j.isLt)).2 0 (Nat.zero_le _) c hc
    have weight : |(w:ℝ)^j.val*coef j.val|≤(fees j.val).2 := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs,smul_eq_mul,coef] using h
    calc
      _ ≤ |(d:ℝ)^j.val*coef j.val| := le_abs_self _
      _ = ((d:ℝ)/(w:ℝ))^j.val*|(w:ℝ)^j.val*coef j.val| := by
        rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos d.property,abs_of_pos w.property,div_pow]
        field_simp [pow_ne_zero j.val w.property.ne'] <;> ring
      _ ≤ |(w:ℝ)^j.val*coef j.val| :=
        mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (div_nonneg d.property.le w.property.le) one)
      _ ≤ _ := weight.trans (le_abs_self _)
  have strength : E₀.actualStrength R order p C i a d c≤physicalDensityPolynomialFee p 0 fees := by
    simpa only [ReachedGaussianPartition.actualStrength,physicalDensityPolynomialFee,coef,pow_zero,one_pow,one_mul]
      using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>point j)
  have nonneg : 0≤physicalDensityPolynomialFee p 0 fees := by
    unfold physicalDensityPolynomialFee
    exact Finset.sum_nonneg (fun _ _=>by positivity)
  have space : jac≤1 := pow_le_one₀ (div_nonneg step.property.le d.property.le) ((div_le_one d.property).mpr mesh)
  have sheet : jac*((R i.val).packet.density a:ℝ)≤sheetCap :=
    (mul_le_of_le_one_left ((R i.val).packet.density a).property space).trans hs
  exact mul_le_mul (Real.sqrt_le_sqrt mass)
    (Real.sqrt_le_sqrt (mul_le_mul sheet (max_le nonneg strength) (le_max_left _ _) sheetCap.property))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- The intensity paid for one already selected angular label, before
multiplication by the spatial mass. The comparison uses the original
strength at the same center and allows the sheet density to vanish. -/
theorem ReachedGaussianPartition.charged_grid_atomic_intensity_le (order p J:ℕ) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (d w:{t:ℝ//0<t}) (small:(d:ℝ)≤w)
    (c:Model) (hc:c∈(E₀.equation R i).domain) (fees:ℕ→ℝ×ℝ)
    (source:∀j≤p,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2)
    (μcap sheetCap:ℝ≥0) (hm:(E₀.gaussian R order i).law₀.real univ≤μcap)
    (hs:((R i.val).packet.density a:ℝ)≤sheetCap)
    (atoms:OriginalAngularAtoms (E₀.gaussian R order i).law₀) (l:Fin atoms.count) :
    atoms.weight l * (((R i.val).packet.density a:ℝ) *
      max 0 (E₀.actualStrength R order p C i a d c)) ≤
      (Real.sqrt μcap * Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees))^2 := by
  have estimate := E₀.charged_grid_magnitude_bound R order p J C i a d w d small le_rfl c hc fees
    source μcap sheetCap hm hs atoms l
  dsimp only at estimate
  rw [div_self d.property.ne',one_pow,one_mul] at estimate
  have sq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) estimate 2
  rw [mul_pow,Real.sq_sqrt (atoms.positive l).le,
    Real.sq_sqrt (mul_nonneg ((R i.val).packet.density a).property (le_max_left _ _))] at sq
  exact sq

/-- The actual grid provides all unprojected inputs to the primary budget.
Each site's angular count is independent. The active-set estimate uses only
overlapping partition rooms and is uniform in the total size of the cover. -/
theorem ReachedGaussianPartition.charged_grid_priced_atoms [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
    let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
    let room := fun a:Fin U.weight.count=>(enum a).1.1
    let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
    let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let field := fun a : Fin U.weight.count =>
      let i := room a
      let Q := powerGaussianFamily (E₀.gaussian R order i) (2*par.β/x)
        (physical_band_radius par band).1 (physical_band_radius par band).2.1
      materialAmplitudePrimary ((Q.plan (pick a).1).family (d:ℝ) (center a))
        (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1
    let node := fun a : Fin U.weight.count => (atoms (room a) (enum a).1.2).point (enum a).2.2
    let intensity := fun a : Fin U.weight.count => (atoms (room a) (enum a).1.2).weight (enum a).2.2 *
      (((R (room a).val).packet.density (pick a).1:ℝ) *
        max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
    let radius := Real.sqrt μcap * Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees)
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let tags := physicalMaterialOverlap (n:=n) M L*sheets*angles
    ∃ src : Fin U.weight.count → FixedGaussianMaterial site,
    ∃ data : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm:Model→M)) (((src a).width:ℝ)^2) N,
      (∀ a, (src a).source=owner (room a).val ∧ (src a).center=center a ∧ (src a).width=d ∧
        (src a).frequency=(((E₀.gaussian R order (room a)).menu (pick a).1).mark
          ((atoms (room a) (enum a).1.2).point (enum a).2.2) ((d:ℝ),center a)).frequency ∧
        (src a).body⊆E₀.chargedGridBody R order par (x:=x) site.positive (room a) (pick a).1 (center a) ∧
        (src a).onManifold (src a).nativeReal = (field a).realPosition (node a) ∧
        (src a).onManifold (src a).nativeImag = (field a).imagPosition (node a)) ∧
      (∀ a, 0 ≤ intensity a ∧ intensity a ≤ radius^2) ∧
      (∀ a, ((data a).profile:ℝ)=tariff ∧ ‖(data a).frequency‖≤value) ∧
      (∀ b z, ((activeIntegerPacketModes site.chart (fun a => (src a).source)
        (fun a => (src a).body) b z).card:ℝ) ≤
        (tags:ℝ)*(2*(2:ℝ)*site.amplitude^(-(par.β+par.β))+5)^n) ∧
      (∀ a, U.weight.realField a = Real.sqrt (site.amplitude^((n:ℝ)*par.β)) •
        (Real.sqrt (intensity a) • (src a).onManifold (src a).nativeReal)) ∧
      (∀ a, U.weight.imagField a = Real.sqrt (site.amplitude^((n:ℝ)*par.β)) •
        (Real.sqrt (intensity a) • (src a).onManifold (src a).nativeImag)) := by
  classical
  intro d prim U layout enum room pick center field node intensity radius tariff tags
  let jac := ((step:ℝ)/(d:ℝ))^n
  have hj : jac=site.amplitude^((n:ℝ)*par.β) :=
    election_grid_jac n (t := (step:ℝ)) (β := par.β) site.positive d.property spacing
  have nonnegative : 0 ≤ jac := pow_nonneg (div_nonneg step.property.le d.property.le) _
  let angle := fun a:Fin U.weight.count=>(enum a).2.2
  let sites (i:↥E₀.labels) := physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step
  have hc (a:Fin U.weight.count) : center a∈(E₀.equation R (room a)).domain := by
    apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
  have receipt (a:Fin U.weight.count) := E₀.charged_site_priced_atom R order p N C
    (room a) (pick a).1 (cut _) rate value positive (early _) par band site.positive small (admitted _ _)
    w within bumps siteSmall (center a) (hc a) jac nonnegative (atoms (room a) (enum a).1.2) (angle a)
  choose src sourceEq centerEq widthEq frequencies inOriginal rpos ipos data dataCenter dataWidth dataFreq
    freqCap profileEq realEq imagEq using receipt
  have bodies (a:Fin U.weight.count) := E₀.charged_grid_position_body R order p C par band site.positive
    (room a) (pick a).1 (admitted _ _) (center a) (hc a) jac (atoms (room a) (enum a).1.2) (angle a)
  have inj : Injective (fun a:Fin U.weight.count=>(room a,(pick a).1.val,(angle a).val,-(pick a).2.val)) :=
    (gaussian_site_register_injective (fun i:↥E₀.labels=>(R i.val).packet.count)
      sites (fun i l=>(atoms i l).count)).comp enum.injective
  have bound := E₀.charged_grid_active_count R order par (x:=x) step spacing w bumps sheets angles
    sheetBound U room pick (fun a=>(angle a).val) (fun a=>(angle a).isLt.trans_le (angleBound _ _))
    inj bodies
  refine ⟨src,data,fun a => ⟨sourceEq a,centerEq a,widthEq a,frequencies a,inOriginal a,rpos a,ipos a⟩,?_,
    fun a => ⟨profileEq a,freqCap a⟩,?_,?_,?_⟩
  · intro a
    refine ⟨mul_nonneg ((atoms (room a) (enum a).1.2).positive (angle a)).le
      (mul_nonneg ((R (room a).val).packet.density (pick a).1).property (le_max_left _ _)),?_⟩
    exact E₀.charged_grid_atomic_intensity_le R order p J C (room a) (pick a).1 d w within
      (center a) (hc a) fees (paid _ _) μcap sheetCap (lawBound _) (sheetMass _ _)
      (atoms (room a) (enum a).1.2) (angle a)
  · intro b z
    rw [show -(par.β+par.β) = -(2:ℝ)*par.β by ring,mul_assoc (2:ℝ) 2]
    refine le_trans ?_ (bound b z)
    exact election_active_mono (fun i => ((site.chart i).symm : Model → M))
      ((site.chart b).symm z) sourceEq inOriginal
  · intro a
    rw [←hj]
    exact realEq a
  · intro a
    rw [←hj]
    exact imagEq a

/-- All observations of the actual primary fields, at their coarse and fine return
widths. The count and the velocity prices use the same finite register. Only active
supports contribute, and the zero Fourier mean carries zero velocity. -/
theorem ReachedGaussianPartition.charged_grid_observed_velocity_window_on_buffer [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let observed:=site.withMaterialPhases phase wave
      ∃cover:MixedPrimaryCover observed U,cover.countRate=count.coefficient ∧
        cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
        E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
        ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          observed.observedVelocityWindow U o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) (par.β+par.η) 0 z := by
  classical
  intro d prim U mass material tariff count wave
  obtain ⟨cover,countEq,lossEq,src,geom,letter⟩ := E₀.charged_sitewise_native_velocities_on_buffer R
    order p N sheets angles C par band small step spacing w within bumps siteSmall sheetBound cut rate value
    positive early admitted atoms angleBound other later
  refine ⟨src,?_⟩
  intro phase observed
  let originalCover : MixedPrimaryCover observed U :=
    ⟨cover.source,cover.body,cover.primary,cover.closed,cover.realBody,cover.imagBody,
      cover.label,cover.countRate,cover.loss,cover.count⟩
  refine ⟨originalCover,countEq,lossEq,geom,?_⟩
  intro k grade chart chartBound y receiver o z hz v
  let layout := Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
  let enum : Fin U.weight.count ≃ layout := (Fintype.equivFin layout).symm
  let room := fun a:Fin U.weight.count=>(enum a).1.1
  let pick := fun a:Fin U.weight.count=>(Fintype.equivFin (E₀.chargedGridIndex R (room a) step)).symm (enum a).1.2
  let center := fun a:Fin U.weight.count=>physicalLatticeSite (step:ℝ) (pick a).2.val
  let jac:=((step:ℝ)/(d:ℝ))^n
  let scalar := fun a:Fin U.weight.count=>Real.sqrt ((atoms (room a) (enum a).1.2).weight (enum a).2.2) *
    Real.sqrt (jac*((R (room a).val).packet.density (pick a).1:ℝ)*
      max 0 (E₀.actualStrength R order p C (room a) (pick a).1 d (center a)))
  have mesh : (step:ℝ)≤d := spacing.le.trans (mul_le_of_le_one_right d.property.le
    (Real.rpow_le_one site.positive.le small par.beta_pos.le))
  have scalarCap (a:Fin U.weight.count) : scalar a≤(mass*material:ℝ≥0) := by
    have hc : center a∈(E₀.equation R (room a)).domain := by
      apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
      exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
    exact E₀.charged_grid_magnitude_bound R order p J C (room a) (pick a).1 d w step within mesh
      (center a) hc fees (paid _ _) μcap sheetCap (lawBound _) (sheetMass _ _) (atoms _ _) (enum a).2.2
  let tab := fun t:L=>WeightCarrierTable.integer U.weight U.label (observed.phase t) (observed.wavelength t)
  let active := activeIntegerPacketModes site.chart cover.source cover.body o z
  let T := site.atlas.returnedVelocityTransition site.window site.closed site.inside k
  let τ := par.β+par.η
  let sourceCap := ((mass*material:ℝ≥0):ℝ)*(tariff.toNNReal:ℝ)*(1+(2:ℝ)^N*(value.toNNReal:ℝ))
  let moved := site.amplitude^(-(N:ℝ)*τ)
  let eachFee := (chart:ℝ)*(moved*sourceCap)
  let list : Option (Fin U.weight.count) → ℝ := Option.elim' 0 (fun a=>if a∈active then eachFee else 0)
  have target : z∈(site.chart o).target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  have y0 : 0≤y := by rcases receiver with rfl | rfl <;> linarith only [blockExponent_pos stage,par.beta_pos]
  have smallV : (v:ℝ)≤1 := (Real.sqrt_le_sqrt (Real.rpow_le_one site.positive.le small y0)).trans_eq Real.sqrt_one
  have mv : 0≤moved := Real.rpow_nonneg site.positive.le _
  have sc : 0≤sourceCap := by dsimp only [sourceCap]; positivity
  have ef : 0≤eachFee := mul_nonneg chart.property (mul_nonneg mv sc)
  have carried (a:Fin U.weight.count) (hit:a∈active) :
      ∃O:Set Model,IsOpen O ∧ z∈O ∧
        ForcingJet k v O {z} (fun y=>(fullIntegerVelocityOperators (tab o) (site.chart o) y (some a)).1) eachFee ∧
        ForcingJet k v O {z} (fun y=>(fullIntegerVelocityOperators (tab o) (site.chart o) y (some a)).2) eachFee := by
    obtain ⟨_,_,_,_,freq,window,Ω,openΩ,marked,domain,re,im⟩ := letter a
    obtain ⟨p₀,hp₀,eqp⟩ := (Finset.mem_filter.mp hit).2
    let e := site.chart (cover.source a)
    have atSource : (site.chart o).symm z∈e.source := eqp ▸ e.map_target (domain (marked hp₀))
    have atP : e ((site.chart o).symm z)=p₀ := by rw [←eqp];exact e.right_inv (domain (marked hp₀))
    let rawFee := scalar a*tariff*(1+(2:ℝ)^N*‖(src a).frequency‖)
    let factor := (max 1 ((v:ℝ)/(d:ℝ)))^k
    have fr : ForcingJet k v Ω (cover.body a)
        (fun y=>(fullIntegerVelocityOperators (tab (cover.source a)) e y (some a)).1) (factor*rawFee) :=
      re.change_width grade Subset.rfl Subset.rfl
    have fi : ForcingJet k v Ω (cover.body a)
        (fun y=>(fullIntegerVelocityOperators (tab (cover.source a)) e y (some a)).2) (factor*rawFee) :=
      im.change_width grade Subset.rfl Subset.rfl
    have factorBound : factor≤moved :=
      (forcingSeed_width_ratio site.positive small par.beta_pos.le par.eta_pos.le band receiver k).trans
        (Real.rpow_le_rpow_of_exponent_ge site.positive small (by
          have kk:(k:ℝ)≤N:=by exact_mod_cast grade
          dsimp only [τ]
          nlinarith only [mul_le_mul_of_nonneg_right kk (add_nonneg par.beta_pos.le par.eta_pos.le)]))
    have rawCap : rawFee≤sourceCap := mul_le_mul
      (mul_le_mul (scalarCap a) (Real.le_coe_toNNReal _) (by
        dsimp only [tariff]
        have nn := E₀.physical_amplitude_observer R w bumps siteSmall (N+1) (owner (room a).val)
          (∅:Set Model) (empty_subset _)
        obtain ⟨_,q⟩:=nn
        exact mul_nonneg (mul_nonneg (by positivity) (q (room a)).1) (NNReal.coe_nonneg _))
        (NNReal.coe_nonneg _))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (freq.trans (Real.le_coe_toNNReal _)) (by positivity)))
      (by positivity) (by positivity)
    have tr := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside k
    obtain ⟨V,op,mem,rr,ii⟩ := returnedVelocity_at_observer U site phase wave
      (cover.source a) o (some a) k v smallV Ω (cover.body a) openΩ z target atSource T (by exact_mod_cast tr.1)
      (by change e ((site.chart o).symm z)∈Ω;rw [atP];exact marked hp₀)
      (by change e ((site.chart o).symm z)∈cover.body a;rw [atP];exact hp₀)
      (fun l positive enough=>tr.2 site.center site.scale site.smallScale _ _ z hz
        (window ⟨p₀,hp₀,eqp⟩) l positive (by omega)) (factor*rawFee) ⟨fr,fi⟩
    have price : (returnedVelocityChartPrice T k:ℝ)*(factor*rawFee)≤eachFee :=
      mul_le_mul (by exact_mod_cast chartBound) (mul_le_mul factorBound rawCap re.budget.2.1 mv)
        fr.budget.2.1 chart.property
    exact ⟨V,op,mem,rr.increase price,ii.increase price⟩
  have off (a:Fin U.weight.count) (outside:a∉active) :
      (site.chart o).symm z∉tsupport (U.weight.realField a)∪tsupport (U.weight.imagField a) := by
    intro hit
    exact outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit.elim (cover.realBody a) (cover.imagBody a)⟩)
  have mean := fullIntegerVelocityOperators_mean (tab o) (site.chart o)
    (original_mixed_chart_maximal (site:=site) o) k v (site.chart o).target {z}
    (site.chart o).open_target (Set.singleton_subset_iff.mpr target) Subset.rfl 0 le_rfl (by
      intro j _ y _
      change (v:ℝ)^j*‖iteratedFDeriv ℝ (j+1) (fun _:Model=>(0:Target)) y‖≤0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (0:Target),Pi.zero_apply,norm_zero,mul_zero])
  obtain ⟨O,op,member,ins,table⟩ := exists_singleton_fullVelocityJetTable (tab o) (site.chart o) z target
    k v (site.chart o).target (site.chart o).open_target target active (fun _=>eachFee) 0 off mean carried
  refine ⟨O,list,op,member,ins,table,?_⟩
  have countPaid : count.Pays site.amplitude site.δ τ 0 (active.card:ℝ) := by
    refine ⟨Nat.cast_nonneg _,(cover.count o z hz).trans ?_⟩
    rw [countEq,lossEq]
    dsimp only [τ,ForcingSeedRate.value,NNReal.coe_mul]
    simp only [Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    apply mul_le_mul_of_nonneg_left _ count.coefficient.property
    apply Real.rpow_le_rpow_of_exponent_ge site.positive small
    nlinarith only [mul_nonneg count.loss.property par.eta_pos.le]
  let word : ForcingSeedRate := ⟨chart*((mass*material)*tariff.toNNReal*(1+(2:ℝ≥0)^N*value.toNNReal)),N⟩
  have single : word.Pays site.amplitude site.δ τ 0 eachFee := by
    refine ⟨ef,?_⟩
    dsimp only [word,eachFee,moved,sourceCap,ForcingSeedRate.value]
    push_cast
    simp only [Nat.cast_zero,mul_zero,zero_div,Real.rpow_zero,mul_one]
    exact le_of_eq (by ring)
  have total : (∑a,list a)=(active.card:ℝ)*eachFee := by
    rw [Fintype.sum_option]
    have restrict : (∑i,list (some i))=∑i∈active,list (some i) :=
      (Finset.sum_subset (Finset.subset_univ active) (fun _ _ hi=>by simp [list,hi])).symm
    have constant : (∑i∈active,list (some i))=∑_i∈active,eachFee :=
      Finset.sum_congr rfl (fun i hi=>by simp [list,hi])
    rw [restrict,constant]
    simp [list,nsmul_eq_mul]
  rw [total]
  exact countPaid.mul site.positive (Real.rpow_pos_of_pos site.positive _) single

theorem ReachedGaussianPartition.charged_grid_observed_velocity_window_with_mark [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let observed:=site.withMaterialPhases phase wave
      ∃cover:MixedPrimaryCover observed U,cover.countRate=count.coefficient ∧
        cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
        ChargedPhaseLayout cover src (E₀.chargedGridPhaseData R order step d atoms) ∧
        ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          observed.observedVelocityWindow U o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) (par.β+par.η) 0 z := by
  classical
  intro d prim U mass material tariff count wave
  obtain ⟨src,cover,hc,hl,geometry,price⟩:=E₀.charged_grid_observed_velocity_window_on_buffer R order p N J sheets angles C par band small step spacing
    w within bumps siteSmall sheetBound cut rate value positive early admitted atoms angleBound other later fees μcap sheetCap lawBound sheetMass paid
  exact ⟨src,cover,hc,hl,geometry.1,price⟩

theorem ReachedGaussianPartition.charged_grid_observed_velocity_window_and_cover [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let observed:=site.withMaterialPhases phase wave
      ∃cover:MixedPrimaryCover observed U,cover.countRate=count.coefficient ∧
        cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
        ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          observed.observedVelocityWindow U o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) (par.β+par.η) 0 z := by
  intro d prim U mass material tariff count wave
  obtain ⟨src,cover,hc,hl,_,all⟩ := E₀.charged_grid_observed_velocity_window_with_mark R order p N J
    sheets angles C par band small step spacing w within bumps siteSmall sheetBound cut rate value positive
    early admitted atoms angleBound other later fees μcap sheetCap lawBound sheetMass paid
  exact ⟨src,cover,hc,hl,all⟩

/-- All observations of the actual primary fields, at their coarse and fine return
widths. The count and the velocity prices use the same finite register. Only active
supports contribute, and the zero Fourier mean carries zero velocity. -/
theorem ReachedGaussianPartition.charged_grid_observed_velocity_window [DecidableEq L]
    (order p N J sheets angles : ℕ) (C : ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (within:Real.sqrt (site.amplitude^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles) (other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ)
    (fees:ℕ→ℝ×ℝ) (μcap sheetCap:ℝ≥0) (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let d : {s:ℝ//0<s} := ⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let prim := fun i => E₀.chargedGridPrimary R order p C par band i d step
    let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
    let mass:ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let material:ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(N+1)*materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)*
      ((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    let wave := chargedWaveRegister U.weight.count d later
    ∃src:Fin U.weight.count→FixedGaussianMaterial site,
      let phase:=chargedPhaseRegister src other
      let observed:=site.withMaterialPhases phase wave
      ∀k≤N,∀chart:ℝ≥0,
        returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
        ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:L,∀z∈site.obs o,
          let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          observed.observedVelocityWindow U o k v (sampledPrimarySeedRate count (mass*material)
            tariff.toNNReal value.toNNReal chart N) (par.β+par.η) 0 z := by
  intro d prim U mass material tariff count wave
  obtain ⟨src,_,_,_,all⟩ := E₀.charged_grid_observed_velocity_window_and_cover R order p N J
    sheets angles C par band small step spacing w within bumps siteSmall sheetBound cut rate value positive
    early admitted atoms angleBound other later fees μcap sheetCap lawBound sheetMass paid
  exact ⟨src,all⟩

/-- Evaluate all three feedback receivers using the spatial seed book. The common
parameters are fixed using unit numerical coefficients before the primary layout
is selected. The subsequent slot count, mask tariff, density and frequencies
supply the actual rate in the very same book. -/
theorem ReachedGaussianPartition.charged_grid_priced_primary_receivers_on_buffer {codim₁:ℕ} {BIdx F₁:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal : Module.Basis BIdx ℝ F₁)
    (stage m order p J sheets angles:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (rate value:ℝ) (positive:0<rate) (μcap sheetCap:ℝ≥0) (fees:ℕ→ℝ×ℝ)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (earlyGaussian:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let depth := nativeGridFeedbackDepth n stage
    let H₀ := quarticFeedbackOrder m depth
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice site.atlas geometry (H₀+1)*
      ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let raw := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m
      (physicalMaterialOverlap (n:=n) M L*sheets) angles mass intensity tariff.toNNReal value.toNNReal
    let start := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 1 1 1 1
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates raw
    let fixed := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates start
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=codim₁) (M:=M) tensor dual normal m depth
      (fun j=>(rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    actual=fixed ∧ ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*fixed.β,
      let d:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      (d:ℝ)≤w → (∀i a,E₀.admitsBand R order fixed x site.amplitude i a) →
      ∀step:{t:ℝ//0<t},(step:ℝ)=(d:ℝ)*site.amplitude^fixed.β →
      ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀,
        (∀i l,(atoms i l).count≤angles) → ∀(other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let prim := fun i=>E₀.chargedGridPrimary R order p C fixed band i d step
        let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
        let wave := chargedWaveRegister U.weight.count d later
        ∃src:Fin U.weight.count→FixedGaussianMaterial site,
          let installed:=site.withMaterialPhases (chargedPhaseRegister src other) wave
          ∃cover:MixedPrimaryCover installed U,cover.countRate=raw.primaryCount.coefficient ∧
            cover.loss=raw.primaryCount.loss*⟨fixed.β,fixed.beta_pos.le⟩ ∧
            E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
            ∀j:Fin 3,∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*fixed.β)→∀o:L,∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (book.2 0) (fixed.β+fixed.η) 0 z := by
  intro depth H₀ geometry mass intensity tariff raw start actual fixed book
  have eqn : actual=fixed := original_spatial_moment_grid_parameters (Key₁:=ℕ⊕ℕ) (codim₁:=codim₁)
    tensor dual normal site.atlas geometry stage m rates costs (physicalMaterialOverlap (n:=n) M L*sheets)
    angles 1 1 mass intensity tariff.toNNReal value.toNNReal 1 1 1 1
  refine ⟨eqn,?_⟩
  intro x band d within admitted step spacing atoms angleBound other later prim U wave
  obtain ⟨src,cover,countEq,lossEq,geom,velocity⟩ := E₀.charged_grid_observed_velocity_window_on_buffer R
    order p H₀ J sheets angles C fixed band site.small step spacing w within bumps siteSmall sheetBound cut
    rate value positive earlyGaussian admitted atoms angleBound other later fees μcap sheetCap lawBound sheetMass paid
  refine ⟨src,cover,countEq,lossEq,geom,?_⟩
  intro j y bandY o z hz
  exact velocity (quarticFeedbackSourceOrder m depth j) (quarticFeedbackSourceOrder_le m depth j)
    (returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth)
    (returnedVelocityAtlasBudget_covers site m depth j) y bandY o z hz

theorem ReachedGaussianPartition.charged_grid_priced_primary_receivers_with_mark {codim₁:ℕ} {BIdx F₁:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal : Module.Basis BIdx ℝ F₁)
    (stage m order p J sheets angles:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (rate value:ℝ) (positive:0<rate) (μcap sheetCap:ℝ≥0) (fees:ℕ→ℝ×ℝ)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (earlyGaussian:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let depth := nativeGridFeedbackDepth n stage
    let H₀ := quarticFeedbackOrder m depth
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice site.atlas geometry (H₀+1)*
      ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let raw := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m
      (physicalMaterialOverlap (n:=n) M L*sheets) angles mass intensity tariff.toNNReal value.toNNReal
    let start := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 1 1 1 1
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates raw
    let fixed := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates start
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=codim₁) (M:=M) tensor dual normal m depth
      (fun j=>(rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    actual=fixed ∧ ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*fixed.β,
      let d:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      (d:ℝ)≤w → (∀i a,E₀.admitsBand R order fixed x site.amplitude i a) →
      ∀step:{t:ℝ//0<t},(step:ℝ)=(d:ℝ)*site.amplitude^fixed.β →
      ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀,
        (∀i l,(atoms i l).count≤angles) → ∀(other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let prim := fun i=>E₀.chargedGridPrimary R order p C fixed band i d step
        let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
        let wave := chargedWaveRegister U.weight.count d later
        ∃src:Fin U.weight.count→FixedGaussianMaterial site,
          let installed:=site.withMaterialPhases (chargedPhaseRegister src other) wave
          ∃cover:MixedPrimaryCover installed U,cover.countRate=raw.primaryCount.coefficient ∧
            cover.loss=raw.primaryCount.loss*⟨fixed.β,fixed.beta_pos.le⟩ ∧
            ChargedPhaseLayout cover src (E₀.chargedGridPhaseData R order step d atoms) ∧
            ∀j:Fin 3,∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*fixed.β)→∀o:L,∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (book.2 0) (fixed.β+fixed.η) 0 z := by
  classical
  intro depth H₀ geometry mass intensity tariff raw start actual fixed book
  obtain ⟨ident,chooseSource⟩:=E₀.charged_grid_priced_primary_receivers_on_buffer (codim₁:=codim₁) R dual normal stage m order p J sheets angles C rates costs rate value positive
    μcap sheetCap fees w bumps siteSmall sheetBound cut earlyGaussian lawBound sheetMass paid
  refine ⟨ident,?_⟩
  intro x band d within admitted step spacing atoms angleBound other later prim U wave
  obtain ⟨src,cover,hc,hl,geom,vel⟩:=chooseSource x band within admitted step spacing atoms angleBound other later
  exact ⟨src,cover,hc,hl,geom.1,vel⟩

theorem ReachedGaussianPartition.charged_grid_priced_primary_receivers {codim₁:ℕ} {BIdx F₁:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal : Module.Basis BIdx ℝ F₁)
    (stage m order p J sheets angles:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (rate value:ℝ) (positive:0<rate) (μcap sheetCap:ℝ≥0) (fees:ℕ→ℝ×ℝ)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (earlyGaussian:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let depth := nativeGridFeedbackDepth n stage
    let H₀ := quarticFeedbackOrder m depth
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice site.atlas geometry (H₀+1)*
      ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let raw := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m
      (physicalMaterialOverlap (n:=n) M L*sheets) angles mass intensity tariff.toNNReal value.toNNReal
    let start := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 1 1 1 1
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates raw
    let fixed := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates start
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=codim₁) (M:=M) tensor dual normal m depth
      (fun j=>(rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    actual=fixed ∧ ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*fixed.β,
      let d:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      (d:ℝ)≤w → (∀i a,E₀.admitsBand R order fixed x site.amplitude i a) →
      ∀step:{t:ℝ//0<t},(step:ℝ)=(d:ℝ)*site.amplitude^fixed.β →
      ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀,
        (∀i l,(atoms i l).count≤angles) → ∀(other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let prim := fun i=>E₀.chargedGridPrimary R order p C fixed band i d step
        let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
        let wave := chargedWaveRegister U.weight.count d later
        ∃src:Fin U.weight.count→FixedGaussianMaterial site,
          let installed:=site.withMaterialPhases (chargedPhaseRegister src other) wave
          ∃cover:MixedPrimaryCover installed U,cover.countRate=raw.primaryCount.coefficient ∧
            cover.loss=raw.primaryCount.loss*⟨fixed.β,fixed.beta_pos.le⟩ ∧
            ∀j:Fin 3,∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*fixed.β)→∀o:L,∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (book.2 0) (fixed.β+fixed.η) 0 z := by
  intro depth H₀ geometry mass intensity tariff raw start actual fixed book
  obtain ⟨eqn,all⟩ := E₀.charged_grid_priced_primary_receivers_with_mark (codim₁:=codim₁) R
    dual normal stage m order p J sheets angles C rates costs rate value positive μcap sheetCap fees
    w bumps siteSmall sheetBound cut earlyGaussian lawBound sheetMass paid
  refine ⟨eqn,?_⟩
  intro x band d within admitted step spacing atoms angleBound other later prim U wave
  obtain ⟨src,cover,hc,hl,_,velocity⟩ := all x band within admitted step spacing atoms angleBound other later
  exact ⟨src,cover,hc,hl,velocity⟩

/-- The first fine-band material mean and all three primary receivers use the same
physical source extensions and wavelengths. The material sampling order and the
quartic feedback order are independent. -/
theorem ReachedGaussianPartition.charged_grid_first_mean_and_receivers_on_buffer {codim₁:ℕ} {BIdx F₁:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal : Module.Basis BIdx ℝ F₁)
    (stage m order p J sheets angles ν:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (rate value:ℝ) (positive:0<rate) (μcap sheetCap:ℝ≥0) (fees:ℕ→ℝ×ℝ)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (earlyGaussian:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (rowFee frameFee inverseFee leftFee rightFee:ℝ) (inverseNonnegative:0≤inverseFee)
    (targetFee primaryFee fee:Fin (p+1)→ℝ) (nonnegative:∀j,0≤fee j)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let depth := nativeGridFeedbackDepth n stage
    let H₀ := quarticFeedbackOrder m depth
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice site.atlas geometry (H₀+1)*
      ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let raw := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m
      (physicalMaterialOverlap (n:=n) M L*sheets) angles mass intensity tariff.toNNReal value.toNNReal
    let start := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 1 1 1 1
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates raw
    let fixed := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates start
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=codim₁) (M:=M) tensor dual normal m depth
      (fun j=>(rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    let grade:=quarticFeedbackBase m depth (0:Fin 2).castSucc
    let Jₘ:=grade+2
    let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    actual=fixed ∧ ∀fine:site.exponent=blockExponent stage+2*fixed.β,
    let band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*fixed.β:=Or.inr fine
    let d:{t:ℝ//0<t}:=⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (v:ℝ)≤w → (∀i a,E₀.admitsBand R order fixed site.exponent site.amplitude i a) →
    (raw.mean 0).loss=0 → ((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient≤raw.meanMovement 0 →
    leftFee+rightFee≤(raw.meanError 0:ℝ) → (∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) →
    (∀i:↥E₀.labels,WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (E₀.equation R i).row rowFee) →
    (∀i:↥E₀.labels,WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (E₀.equation R i).frame frameFee) →
    (∀i:↥E₀.labels,∀z∈(E₀.equation R i).domain,
      FullMetricRowJetPrice ((E₀.equation R i).metric z) ν inverseFee ((E₀.equation R i).row z)) →
    (∀(j:Fin (p+1))(i:↥E₀.labels),WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^j.val • (E₀.sharedTargets R order C j.val).chartRead i z) (targetFee j)) →
    (∀(j:Fin (p+1))(i:↥E₀.labels),WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^j.val •
        (E₀.sharedTargets R order C j.val).localPrimary R E₀ order j.val 0 C i z) (primaryFee j)) →
    (let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (Jₘ+2)
      ∀(j:Fin (p+1))(i:↥E₀.labels),
        originalMeanGeometryFee (h:=h) (E₀.equation R i).stress Jₘ rowFee frameFee inverseFee*
          ((2:ℝ)^(Jₘ+1)*(2^(Jₘ+1)*A*A)*targetFee j+
            ‖integerFeedbackStressRead (E₀.equation R i).stress‖*primaryFee j)≤fee j) →
    (physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site Jₘ:ℝ)*
      (∑j:Fin (p+1),fee j)≤((raw.mean 0).coefficient:ℝ) →
    ∀step:{t:ℝ//0<t},(step:ℝ)=(d:ℝ)*site.amplitude^fixed.β →
    ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀,
      (∀i l,(atoms i l).count≤angles) →
      let prim:=fun i=>E₀.chargedGridPrimary R order p C fixed band i d step
      (∀o:L,let ob:=site.chart o
        let physical:=fun z=>∑i:↥E₀.labels,
          chartTensorField ob (E₀.integratedRoomTensor R order p C fixed band i d).val z
        let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
        let leading:=chartTensorField ob site.demand.val-chartTensorField ob
          (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
        ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤grade,∀u v:Model,
          Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
            ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
          Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
            ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
      ∀(other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
        let wave:=chargedWaveRegister U.weight.count d later
        ∃src:Fin U.weight.count→FixedGaussianMaterial site,
          let phase:=chargedPhaseRegister src other
          let installed:=site.withMaterialPhases phase wave
          ∃cover:MixedPrimaryCover installed U,cover.countRate=raw.primaryCount.coefficient ∧
            cover.loss=raw.primaryCount.loss*⟨fixed.β,fixed.beta_pos.le⟩ ∧
            E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
            Nonempty (MaterialGridMeanData (q:=codim₁) tensor dual normal site phase wave
              stage m rates raw U U U (0:Fin 2).castSucc) ∧
            ∀j:Fin 3,∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*fixed.β)→∀o:L,∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (book.2 0) (fixed.β+fixed.η) 0 z := by
  classical
  intro depth H₀ geometry mass intensity tariff raw start actual fixed book grade Jₘ v
  obtain ⟨eqn,select⟩ := E₀.charged_grid_priced_primary_receivers_on_buffer (codim₁:=codim₁) R
    dual normal stage m order p J sheets angles C rates costs rate value positive μcap sheetCap fees
    w bumps siteSmall sheetBound cut earlyGaussian lawBound sheetMass paid
  refine ⟨eqn,?_⟩
  intro fine band d within admitted loss movement budget obs rows frames inverses targets primaries
    charge bought step spacing atoms slots prim components other later U wave
  have expLe : blockExponent stage≤site.exponent := by
    rw [fine]
    linarith only [fixed.beta_pos]
  have fit : (d:ℝ)≤v := Real.sqrt_le_sqrt
    (Real.rpow_le_rpow_of_exponent_ge site.positive site.small expLe)
  have small : site.δ≤1 := Real.rpow_le_one site.positive.le site.small ((blockExponent_pos stage).le.trans expLe)
  obtain ⟨src,cover,hc,hl,layout,vel⟩ :=
    select site.exponent band (fit.trans within) admitted step spacing atoms slots other later
  let phase:=chargedPhaseRegister src other
  obtain ⟨sources⟩ := E₀.triangle_normal_sources_of_material_prices (q:=codim₁) R dual normal phase wave
    stage m order p ν C rates raw w bumps siteSmall rowFee frameFee inverseFee inverseNonnegative
    targetFee primaryFee fee nonnegative within fit small loss rows frames inverses targets primaries charge bought
  have realFine : site.exponent=blockExponent stage+2*actual.β := by rw [eqn];exact fine
  have mean := E₀.charged_grid_sitewise_mean_data_by_room_at_grade (q:=codim₁) R dual normal phase wave
    stage m order p grade C rates raw fixed band step atoms leftFee rightFee realFine loss movement le_rfl
    budget obs sources components (fun _=>(d:ℝ)^2)
  exact ⟨src,cover,hc,hl,layout,mean,vel⟩

theorem ReachedGaussianPartition.charged_grid_first_mean_and_receivers {codim₁:ℕ} {BIdx F₁:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal : Module.Basis BIdx ℝ F₁)
    (stage m order p J sheets angles ν:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (rate value:ℝ) (positive:0<rate) (μcap sheetCap:ℝ≥0) (fees:ℕ→ℝ×ℝ)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (earlyGaussian:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (rowFee frameFee inverseFee leftFee rightFee:ℝ) (inverseNonnegative:0≤inverseFee)
    (targetFee primaryFee fee:Fin (p+1)→ℝ) (nonnegative:∀j,0≤fee j)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let depth := nativeGridFeedbackDepth n stage
    let H₀ := quarticFeedbackOrder m depth
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice site.atlas geometry (H₀+1)*
      ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let raw := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m
      (physicalMaterialOverlap (n:=n) M L*sheets) angles mass intensity tariff.toNNReal value.toNNReal
    let start := spatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 1 1 1 1
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates raw
    let fixed := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates start
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=codim₁) (M:=M) tensor dual normal m depth
      (fun j=>(rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    let grade:=quarticFeedbackBase m depth (0:Fin 2).castSucc
    let Jₘ:=grade+2
    let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    actual=fixed ∧ ∀fine:site.exponent=blockExponent stage+2*fixed.β,
    let band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*fixed.β:=Or.inr fine
    let d:{t:ℝ//0<t}:=⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (v:ℝ)≤w → (∀i a,E₀.admitsBand R order fixed site.exponent site.amplitude i a) →
    (raw.mean 0).loss=0 → ((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient≤raw.meanMovement 0 →
    leftFee+rightFee≤(raw.meanError 0:ℝ) → (∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) →
    (∀i:↥E₀.labels,WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (E₀.equation R i).row rowFee) →
    (∀i:↥E₀.labels,WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (E₀.equation R i).frame frameFee) →
    (∀i:↥E₀.labels,∀z∈(E₀.equation R i).domain,
      FullMetricRowJetPrice ((E₀.equation R i).metric z) ν inverseFee ((E₀.equation R i).row z)) →
    (∀(j:Fin (p+1))(i:↥E₀.labels),WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^j.val • (E₀.sharedTargets R order C j.val).chartRead i z) (targetFee j)) →
    (∀(j:Fin (p+1))(i:↥E₀.labels),WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^j.val •
        (E₀.sharedTargets R order C j.val).localPrimary R E₀ order j.val 0 C i z) (primaryFee j)) →
    (let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (Jₘ+2)
      ∀(j:Fin (p+1))(i:↥E₀.labels),
        originalMeanGeometryFee (h:=h) (E₀.equation R i).stress Jₘ rowFee frameFee inverseFee*
          ((2:ℝ)^(Jₘ+1)*(2^(Jₘ+1)*A*A)*targetFee j+
            ‖integerFeedbackStressRead (E₀.equation R i).stress‖*primaryFee j)≤fee j) →
    (physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site Jₘ:ℝ)*
      (∑j:Fin (p+1),fee j)≤((raw.mean 0).coefficient:ℝ) →
    ∀step:{t:ℝ//0<t},(step:ℝ)=(d:ℝ)*site.amplitude^fixed.β →
    ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀,
      (∀i l,(atoms i l).count≤angles) →
      let prim:=fun i=>E₀.chargedGridPrimary R order p C fixed band i d step
      (∀o:L,let ob:=site.chart o
        let physical:=fun z=>∑i:↥E₀.labels,
          chartTensorField ob (E₀.integratedRoomTensor R order p C fixed band i d).val z
        let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
        let leading:=chartTensorField ob site.demand.val-chartTensorField ob
          (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
        ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤grade,∀u v:Model,
          Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
            ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
          Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
            ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
      ∀(other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
        let wave:=chargedWaveRegister U.weight.count d later
        ∃src:Fin U.weight.count→FixedGaussianMaterial site,
          let phase:=chargedPhaseRegister src other
          let installed:=site.withMaterialPhases phase wave
          ∃cover:MixedPrimaryCover installed U,cover.countRate=raw.primaryCount.coefficient ∧
            cover.loss=raw.primaryCount.loss*⟨fixed.β,fixed.beta_pos.le⟩ ∧
            ChargedPhaseLayout cover src (E₀.chargedGridPhaseData R order step d atoms) ∧
            Nonempty (MaterialGridMeanData (q:=codim₁) tensor dual normal site phase wave
              stage m rates raw U U U (0:Fin 2).castSucc) ∧
            ∀j:Fin 3,∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*fixed.β)→∀o:L,∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (book.2 0) (fixed.β+fixed.η) 0 z := by
  classical
  intro depth H₀ geometry mass intensity tariff raw start actual fixed book grade Jₘ v
  obtain ⟨ident,consumer⟩:=E₀.charged_grid_first_mean_and_receivers_on_buffer (codim₁:=codim₁) R dual normal stage m order p J sheets angles ν C rates costs
    rate value positive μcap sheetCap fees w bumps siteSmall sheetBound cut earlyGaussian lawBound sheetMass
    rowFee frameFee inverseFee leftFee rightFee inverseNonnegative targetFee primaryFee fee nonnegative paid
  refine ⟨ident,?_⟩
  intro fine band d within admitted loss movement budget obs rows frames inverses targets primaries
    charge bought step spacing atoms slots prim components other later U wave
  obtain ⟨src,cover,hc,hl,geom,mean,vel⟩:=consumer fine within admitted loss movement budget obs
    rows frames inverses targets primaries charge bought step spacing atoms slots components other later
  exact ⟨src,cover,hc,hl,geom.1,mean,vel⟩

/-- Select the physical sources for the calibrated spatial and spectral tariff.  The
cover records the true lattice loss, and the same tables pay the larger receiver
loss in the prepaid book on both bands. -/
theorem ReachedGaussianPartition.charged_grid_priced_primary_receivers_calibrated {Test : Type*} [Fintype Test] {codim₁:ℕ} {BIdx F₁:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal : Module.Basis BIdx ℝ F₁)
    (stage m order p J sheets angles:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (dimension:Test→ℕ) (exponent:Test→{s:ℝ//0<s})
    (meanSource meanPosition meanVelocity:ℝ≥0)
    (rate value:ℝ) (positive:0<rate) (μcap sheetCap:ℝ≥0) (fees:ℕ→ℝ×ℝ)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (earlyGaussian:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let depth := nativeGridFeedbackDepth n stage
    let H₀ := quarticFeedbackOrder m depth
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice site.atlas geometry (H₀+1)*
      ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let meanGrade := quarticFeedbackBase m depth (0:Fin 2).castSucc
    let purchased := originalFirstMeanSeedCosts costs meanGrade meanSource meanPosition meanVelocity
    let raw := calibratedSpatialMomentGaussianSeedCosts purchased site.atlas geometry stage m
      (physicalMaterialOverlap (n:=n) M L*sheets) angles dimension exponent mass intensity tariff.toNNReal value.toNNReal
    let start := calibratedSpatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 dimension exponent 1 1 1 1
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates raw
    let fixed := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates start
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=codim₁) (M:=M) tensor dual normal m depth
      (fun j=>(rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    actual=fixed ∧ ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*fixed.β,
      let d:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      (d:ℝ)≤w → (∀i a,E₀.admitsBand R order fixed x site.amplitude i a) →
      ∀step:{t:ℝ//0<t},(step:ℝ)=(d:ℝ)*site.amplitude^fixed.β →
      ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀,
        (∀i l,(atoms i l).count≤angles) → ∀(other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let prim := fun i=>E₀.chargedGridPrimary R order p C fixed band i d step
        let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
        let wave := chargedWaveRegister U.weight.count d later
        ∃src:Fin U.weight.count→FixedGaussianMaterial site,
          let installed:=site.withMaterialPhases (chargedPhaseRegister src other) wave
          ∃cover:MixedPrimaryCover installed U,cover.countRate=raw.primaryCount.coefficient ∧
            cover.loss=((n:ℝ≥0)*2)*⟨fixed.β,fixed.beta_pos.le⟩ ∧
            (cover.loss:ℝ)≤(raw.primaryCount.loss:ℝ)*(fixed.β+fixed.η) ∧
            E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
            ∀j:Fin 3,∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*fixed.β)→∀o:L,∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (book.2 0) (fixed.β+fixed.η) 0 z := by
  intro depth H₀ geometry mass intensity tariff meanGrade purchased raw start actual fixed book
  have eqn : actual=fixed := original_calibrated_spatial_moment_grid_parameters (Key₁:=ℕ⊕ℕ) (codim₁:=codim₁)
    tensor dual normal site.atlas geometry stage m rates purchased costs dimension exponent (fun _=>rfl)
    (physicalMaterialOverlap (n:=n) M L*sheets) angles 1 1 mass intensity tariff.toNNReal value.toNNReal 1 1 1 1
  refine ⟨eqn,?_⟩
  intro x band d within admitted step spacing atoms angleBound other later prim U wave
  obtain ⟨src,cover,countEq,lossEq,geom,velocity⟩ := E₀.charged_grid_observed_velocity_window_on_buffer R
    order p H₀ J sheets angles C fixed band site.small step spacing w within bumps siteSmall sheetBound cut
    rate value positive earlyGaussian admitted atoms angleBound other later fees μcap sheetCap lawBound sheetMass paid
  let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
  let chart := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth
  let spatial := sampledPrimarySeedRate count (mass*intensity) tariff.toNNReal value.toNNReal chart H₀
  have widen : count.loss≤raw.primaryCount.loss := by
    change (n:ℝ≥0)*2≤(n:ℝ≥0)*2+finiteSpectralCalibration n dimension exponent
    exact le_add_of_nonneg_right (zero_le _)
  have primaryLoss : spatial.loss≤raw.primary.loss := add_le_add_right widen _
  have tau : 0≤fixed.β+fixed.η := add_nonneg fixed.beta_pos.le fixed.eta_pos.le
  have counted : (cover.loss:ℝ)≤(raw.primaryCount.loss:ℝ)*(fixed.β+fixed.η) := by
    rw [lossEq,NNReal.coe_mul]
    exact mul_le_mul (show (count.loss:ℝ)≤(raw.primaryCount.loss:ℝ) from widen)
      (le_add_of_nonneg_right fixed.eta_pos.le) fixed.beta_pos.le raw.primaryCount.loss.property
  refine ⟨src,cover,countEq,lossEq,counted,geom,?_⟩
  intro j y bandY o z hz
  obtain ⟨O,amount,opened,member,inside,table,spend⟩ := velocity (quarticFeedbackSourceOrder m depth j) (quarticFeedbackSourceOrder_le m depth j)
    (returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside m depth)
    (returnedVelocityAtlasBudget_covers site m depth j) y bandY o z hz
  refine ⟨O,amount,opened,member,inside,table,spend.1,spend.2.trans ?_⟩
  exact ForcingSeedRate.value_mono_loss (A:=spatial) (B:=raw.primary) site.positive site.small
    (Real.rpow_pos_of_pos site.positive _).le tau le_rfl primaryLoss 0

/-- Buy the first mean from the fixed atlas and its charged density bounds.  The
phase register, integer weights and observer tables use the same sources, with the
feedback grade independent of the angular order. -/
theorem ReachedGaussianPartition.charged_grid_first_mean_and_receivers_calibrated {Test : Type*} [Fintype Test] {codim₁:ℕ} {BIdx F₁:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    (dual : Module.Basis BIdx ℝ (StrongDual ℝ Model)) (normal : Module.Basis BIdx ℝ F₁)
    (stage m order p J sheets angles ν:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (costs:NativeGridSeedCosts)
    (dimension:Test→ℕ) (exponent:Test→{s:ℝ//0<s})
    (meanPosition meanVelocity:ℝ≥0)
    (rate value:ℝ) (positive:0<rate) (μcap sheetCap:ℝ≥0) (fees:ℕ→ℝ×ℝ)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (earlyGaussian:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (lawBound:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤μcap)
    (sheetMass:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤sheetCap)
    (rowFee frameFee inverseFee leftFee rightFee:ℝ) (inverseNonnegative:0≤inverseFee)
    (targetFee primaryFee fee:Fin (p+1)→ℝ) (nonnegative:∀j,0≤fee j)
    (paid:∀(i:↥E₀.labels) a j, j≤p→WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fees j).2) :
    let depth := nativeGridFeedbackDepth n stage
    let H₀ := quarticFeedbackOrder m depth
    let geometry : MixedPriceGeometry site.atlas := ⟨site.window,site.closed,site.inside⟩
    let mass : ℝ≥0 := ⟨Real.sqrt μcap,Real.sqrt_nonneg _⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((sheetCap:ℝ)*physicalDensityPolynomialFee p 0 fees),Real.sqrt_nonneg _⟩
    let tariff := (2:ℝ)^(H₀+1)*materialNativeAmplitudePrice site.atlas geometry (H₀+1)*
      ((groundParameterMenu n rate value positive).positionPrice (H₀+1):ℝ)
    let meanGrade := quarticFeedbackBase m depth (0:Fin 2).castSucc
    let meanSource := ((physicalMaterialOverlap (n:=n) M L:ℝ)*
      (returnedVelocityChartPrice (site.atlas.returnedVelocityTransition geometry.window geometry.closed
        geometry.inside (meanGrade+2)) (meanGrade+2):ℝ)*(∑j:Fin (p+1),fee j)).toNNReal
    let purchased := originalFirstMeanSeedCosts costs meanGrade meanSource meanPosition meanVelocity
    let raw := calibratedSpatialMomentGaussianSeedCosts purchased site.atlas geometry stage m
      (physicalMaterialOverlap (n:=n) M L*sheets) angles dimension exponent mass intensity tariff.toNNReal value.toNNReal
    let start := calibratedSpatialMomentGaussianSeedCosts costs site.atlas geometry stage m 1 1 dimension exponent 1 1 1 1
    let actual := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates raw
    let fixed := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=codim₁) tensor dual normal site.atlas geometry stage m rates start
    let book := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=codim₁) (M:=M) tensor dual normal m depth
      (fun j=>(rates j).buffered) (raw.physicalAtlasPrices site.atlas site.window site.closed site.inside stage m)
      (nativeGridCountRate L n)
    let grade:=quarticFeedbackBase m depth (0:Fin 2).castSucc
    let Jₘ:=grade+2
    let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^(blockExponent stage)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    actual=fixed ∧ ∀fine:site.exponent=blockExponent stage+2*fixed.β,
    let band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*fixed.β:=Or.inr fine
    let d:{t:ℝ//0<t}:=⟨Real.sqrt site.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    (v:ℝ)≤w → (∀i a,E₀.admitsBand R order fixed site.exponent site.amplitude i a) →
    (costs.mean 0).loss=0 →
    leftFee+rightFee≤(costs.meanError 0:ℝ) → (∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) →
    (∀i:↥E₀.labels,WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (E₀.equation R i).row rowFee) →
    (∀i:↥E₀.labels,WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (E₀.equation R i).frame frameFee) →
    (∀i:↥E₀.labels,∀z∈(E₀.equation R i).domain,
      FullMetricRowJetPrice ((E₀.equation R i).metric z) ν inverseFee ((E₀.equation R i).row z)) →
    (∀(j:Fin (p+1))(i:↥E₀.labels),WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^j.val • (E₀.sharedTargets R order C j.val).chartRead i z) (targetFee j)) →
    (∀(j:Fin (p+1))(i:↥E₀.labels),WeightedJetBound (Jₘ+1) v (E₀.equation R i).domain
      (fun z=>(v:ℝ)^j.val •
        (E₀.sharedTargets R order C j.val).localPrimary R E₀ order j.val 0 C i z) (primaryFee j)) →
    (let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (Jₘ+2)
      ∀(j:Fin (p+1))(i:↥E₀.labels),
        originalMeanGeometryFee (h:=h) (E₀.equation R i).stress Jₘ rowFee frameFee inverseFee*
          ((2:ℝ)^(Jₘ+1)*(2^(Jₘ+1)*A*A)*targetFee j+
            ‖integerFeedbackStressRead (E₀.equation R i).stress‖*primaryFee j)≤fee j) →
    ∀step:{t:ℝ//0<t},(step:ℝ)=(d:ℝ)*site.amplitude^fixed.β →
    ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀,
      (∀i l,(atoms i l).count≤angles) →
      let prim:=fun i=>E₀.chargedGridPrimary R order p C fixed band i d step
      (∀o:L,let ob:=site.chart o
        let physical:=fun z=>∑i:↥E₀.labels,
          chartTensorField ob (E₀.integratedRoomTensor R order p C fixed band i d).val z
        let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
        let leading:=chartTensorField ob site.demand.val-chartTensorField ob
          (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
        ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤grade,∀u v:Model,
          Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
            ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
          Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
            ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
      ∀(other:(ℕ⊕ℕ)→M→ℝ) (later:(ℕ⊕ℕ)→ℝ),
        let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim (fun _=>(d:ℝ)^2),sampledPrimaryLabel⟩
        let wave:=chargedWaveRegister U.weight.count d later
        ∃src:Fin U.weight.count→FixedGaussianMaterial site,
          let phase:=chargedPhaseRegister src other
          let installed:=site.withMaterialPhases phase wave
          ∃cover:MixedPrimaryCover installed U,cover.countRate=raw.primaryCount.coefficient ∧
            cover.loss=((n:ℝ≥0)*2)*⟨fixed.β,fixed.beta_pos.le⟩ ∧
            (cover.loss:ℝ)≤(raw.primaryCount.loss:ℝ)*(fixed.β+fixed.η) ∧
            E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d atoms) (E₀.chargedGridRoom R order step atoms) ∧
            Nonempty (MaterialGridMeanData (q:=codim₁) tensor dual normal site phase wave
              stage m rates raw U U U (0:Fin 2).castSucc) ∧
            ∀j:Fin 3,∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*fixed.β)→∀o:L,∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              installed.observedVelocityWindow U o (quarticFeedbackSourceOrder m depth j) v
                (book.2 0) (fixed.β+fixed.η) 0 z := by
  classical
  intro depth H₀ geometry mass intensity tariff meanGrade meanSource purchased raw start actual fixed book grade Jₘ v
  obtain ⟨eqn,select⟩ := E₀.charged_grid_priced_primary_receivers_calibrated (codim₁:=codim₁) R
    dual normal stage m order p J sheets angles C rates costs dimension exponent meanSource meanPosition meanVelocity rate value positive μcap sheetCap fees
    w bumps siteSmall sheetBound cut earlyGaussian lawBound sheetMass paid
  refine ⟨eqn,?_⟩
  intro fine band d within admitted loss budget obs rows frames inverses targets primaries
    charge step spacing atoms slots prim components other later U wave
  have meanReceipt := originalFirstMeanSeedCosts_paid costs meanGrade meanSource meanPosition meanVelocity
  have bought : (physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site Jₘ:ℝ)*
      (∑j:Fin (p+1),fee j)≤((raw.mean 0).coefficient:ℝ) :=
    (Real.le_coe_toNNReal _).trans (show (meanSource:ℝ)≤((raw.mean 0).coefficient:ℝ) from meanReceipt.1)
  have movement : ((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient≤raw.meanMovement 0 := meanReceipt.2.2.2.1
  have expLe : blockExponent stage≤site.exponent := by
    rw [fine]
    linarith only [fixed.beta_pos]
  have fit : (d:ℝ)≤v := Real.sqrt_le_sqrt
    (Real.rpow_le_rpow_of_exponent_ge site.positive site.small expLe)
  have small : site.δ≤1 := Real.rpow_le_one site.positive.le site.small ((blockExponent_pos stage).le.trans expLe)
  obtain ⟨src,cover,hc,hl,counted,layout,vel⟩ :=
    select site.exponent band (fit.trans within) admitted step spacing atoms slots other later
  let phase:=chargedPhaseRegister src other
  obtain ⟨sources⟩ := E₀.triangle_normal_sources_of_material_prices (q:=codim₁) R dual normal phase wave
    stage m order p ν C rates raw w bumps siteSmall rowFee frameFee inverseFee inverseNonnegative
    targetFee primaryFee fee nonnegative within fit small loss rows frames inverses targets primaries charge bought
  have realFine : site.exponent=blockExponent stage+2*actual.β := by rw [eqn];exact fine
  have mean := E₀.charged_grid_sitewise_mean_data_by_room_at_grade (q:=codim₁) R dual normal phase wave
    stage m order p grade C rates raw fixed band step atoms leftFee rightFee realFine loss movement le_rfl
    budget obs sources components (fun _=>(d:ℝ)^2)
  exact ⟨src,cover,hc,hl,counted,layout,mean,vel⟩

end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
