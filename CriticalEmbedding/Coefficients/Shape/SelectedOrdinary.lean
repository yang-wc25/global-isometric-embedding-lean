import CriticalEmbedding.Coefficients.Shape.PureSymbols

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
section
variable {names}
section FirstReachedDensity
open scoped NNReal
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline Endpoint GaussianPrimary
  Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1 MeasureTheory Metric
variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n)} {basis₀:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)
  (seeds:OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names) (fund cap τ:ℝ)
local notation:max "roomBaseᶠ" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation "stateᶠ" => PhysicalIterationState (n:=n) (M:=M)
section RegisteredAddressPairs
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
local notation "RegisteredOutput" => CriticalEmbedding.E qFrame
local notation "RegisteredJet" => ((HeldChartMark Model (n/20)×Vg)×(RegisteredOutput→L[ℝ]RegisteredOutput))×
  ((Vg→L[ℝ]RegisteredOutput)×(Model→L[ℝ]Vg→L[ℝ]RegisteredOutput))
local notation:max "registeredValues" i₀:arg => (fun p:HeldChartMark Model (n/20)×Vg=>
  nominalPacketShape basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B spray q (fun h x=>(fields.2.1 h x).2) (chart i₀) j₀ p.1)
local notation:max "registeredDerivatives" i₀:arg => (fun p:HeldChartMark Model (n/20)×Vg=>
  nominalPacketDerivative basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B spray q (fun h x=>(fields.2.1 h x).2) (chart i₀) j₀ p.1)
section PhysicalPureSymbolExpansion
open Module Matrix GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Convergence
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped LineDeriv ComplexConjugate
local notation "axisₛ" => (fun i:Fin n↦EuclideanSpace.single i (1:ℝ))
open MeasureTheory MvPolynomial
open scoped ENNReal

private theorem ordinary_collect_rectangle
    (s : ℕ → ℕ → Finset (ℕ × ℕ)) (C : ℕ → ℕ → ℝ) (hC : ∀ w j, 0 ≤ C w j)
    (out : Finset (ℕ × ℕ)) :
    ∃ r : Finset (ℕ × ℕ), ∃ K : ℝ, 0 ≤ K ∧
      ∀ (u f : SchwartzMap Model ℂ) (c : ℝ), 0 ≤ c →
        (∀ w j, SchwartzMap.seminorm ℂ w j u ≤
          C w j*c*((s w j).sup (schwartzSeminormFamily ℂ Model ℂ)) f) →
        (out.sup (schwartzSeminormFamily ℂ Model ℂ)) u ≤
          K*c*(r.sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  classical
  let r := out.biUnion fun q ↦ s q.1 q.2
  let K := ∑ q ∈ out,C q.1 q.2
  have hK : 0 ≤ K := Finset.sum_nonneg fun q _ ↦ hC q.1 q.2
  refine ⟨r,K,hK,?_⟩
  intro u f c hc bound
  apply Seminorm.finset_sup_apply_le (mul_nonneg (mul_nonneg hK hc) (apply_nonneg _ _))
  intro i hi
  have hr : s i.1 i.2 ⊆ r := Finset.subset_biUnion_of_mem _ hi
  have one : C i.1 i.2 ≤ K := Finset.single_le_sum (fun q _ ↦ hC q.1 q.2) hi
  exact (bound i.1 i.2).trans (mul_le_mul (mul_le_mul_of_nonneg_right one hc)
    ((Finset.sup_mono hr : (s i.1 i.2).sup (schwartzSeminormFamily ℂ Model ℂ) ≤
      r.sup (schwartzSeminormFamily ℂ Model ℂ)) f) (apply_nonneg _ _) (mul_nonneg hK hc))

/-- Both rows of the selected physical Hermite equation have one common
Schwartz solution pair. The derivative orders and constants are chosen before
the sheet, its mark, and the two input fields. -/
theorem exists_selected_ordinary_pair_rectangle :
    ∃ s : ℕ → ℕ → Finset (ℕ × ℕ), ∃ C : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ C k l) ∧
      ∀ {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {e₁ : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ e₁ σ₁}
        {y : Model} (P : MaterialHaarRoom law body N₁ y) (j : Fin P.count) (z : Model)
        (_ : z ∈ P.window) (t : body (P.sheet j) (P.arity j)) {ε m : ℝ},
        0 < ε → Endpoint.SpectralSeparated (P.fieldRatio j z t) ε → 0 < m →
        let field := P.original j
        let point := (z,field.offset z + P.samplingRadius • t.val)
        let pair := nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
          (field.frequency point) (field.angular.right point) (field.angular.left point)
        let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
        let gap := m*(|spectralMinus (gramCross U) (gramDet U)| * ε)
        ∀ g : Fin 2 → SchwartzMap Model ℂ, ∃ X Y : SchwartzMap Model ℂ,
          (∀ i, physicalSchwartzRow m (U.col i) false X - physicalSchwartzRow m (U.col i) true Y = g i) ∧
          ∀ k l, SchwartzMap.seminorm ℂ k l X + SchwartzMap.seminorm ℂ k l Y ≤
            C k l*(1+ordinaryPrimitiveGramPrice m U)*(1+ordinaryPhysicalRowPrice m U)^2*(1+gap⁻¹)*
              ∑ i : Fin 2, ((s k l).sup (schwartzSeminormFamily ℂ Model ℂ)) (g i) := by
  classical
  let p := schwartzSeminormFamily ℂ Model ℂ
  obtain ⟨sx,cx,hx,primitive⟩ := exists_ordinary_closed_primitive_rectangle (n:=n)
  obtain ⟨sy,cy,hy,curl⟩ := exists_selected_ordinary_curl_rectangle (n:=n) (M:=M) (qFrame:=qFrame) (Vg:=Vg)
  choose ra ca hca adj using (fun k l ↦ ordinary_physical_row_rectangle (n:=n) (sx k l))
  let out := fun k l ↦ insert (k,l) (ra k l)
  choose rc cc hcc collect using (fun k l ↦ ordinary_collect_rectangle (n:=n) sy cy hy (out k l))
  choose rd cd hcd deriv using (fun k l ↦ ordinary_physical_row_rectangle (n:=n) (rc k l))
  let rect := fun k l ↦ sx k l ∪ rd k l
  let C := fun k l ↦ cx k l*(1+2*ca k l*cc k l*cd k l)+cc k l*cd k l
  refine ⟨rect,C,fun k l ↦ by
    have := hx k l; have := hca k l; have := hcc k l; have := hcd k l
    dsimp only [C]; positivity,?_⟩
  intro Host law body F₁ e₁ σ₁ N₁ y P j z hz t ε m hε selected hm field point pair U gap g
  have gapPos : 0 < gap := mul_pos hm (mul_pos
    (abs_pos.mpr (P.pure_draw_transport j z hz t hε selected).1.ne) hε)
  let down := fun i : Fin 2 ↦ physicalSchwartzRow m (U.col i) false
  let up := fun i : Fin 2 ↦ physicalSchwartzRow m (U.col i) true
  let f := down 0 (g 1) - down 1 (g 0)
  obtain ⟨Y,hY,yCost⟩ := curl P j z hz t hε selected hm f
  change down 1 (up 0 Y) - down 0 (up 1 Y) = down 0 (g 1) - down 1 (g 0) at hY
  let h := fun i : Fin 2 ↦ g i + up i Y
  have closed : down 0 (h 1) = down 1 (h 0) := by
    dsimp only [h]; rw [map_add,map_add]
    simpa only [add_comm,add_left_comm,add_assoc] using (sub_eq_sub_iff_add_eq_add.mp hY).symm
  have data := field.angular.physical point (field.inside z hz t)
  have gram : twoColumnGram U = phaseRowGram pair.1 pair.2 :=
    sqrtWeightedColumns_gram_eq_phaseRowGram (field.angular.hessian point) pair.1 pair.2
      data.2.2.1 data.2.2.2.1 data.2.2.2.2.1.posSemidef
  obtain ⟨X,hX,xCost⟩ := primitive m hm U (gram.symm ▸ data.2.2.2.2.2.2.1) h closed
  refine ⟨X,Y,fun i ↦ by rw [hX i]; exact add_sub_cancel_right _ _,?_⟩
  intro k l
  let L := ordinaryPhysicalRowPrice m U
  let G := ordinaryPrimitiveGramPrice m U
  let total := ∑ i : Fin 2, ((rect k l).sup p) (g i)
  let coeff := cc k l*gap⁻¹*(L*cd k l)
  have hL : 0 ≤ L := by dsimp only [L,ordinaryPhysicalRowPrice]; positivity
  have hG : 0 ≤ G := by dsimp only [G,ordinaryPrimitiveGramPrice]; positivity
  have hg : 0 ≤ gap⁻¹ := inv_nonneg.mpr gapPos.le
  have ht : 0 ≤ total := Finset.sum_nonneg fun i _ ↦ apply_nonneg _ _
  have hd (i : Fin 2) : ((rd k l).sup p) (g i) ≤ ((rect k l).sup p) (g i) :=
    (Finset.sup_mono Finset.subset_union_right : (rd k l).sup p ≤ (rect k l).sup p) (g i)
  have hs (i : Fin 2) : ((sx k l).sup p) (g i) ≤ ((rect k l).sup p) (g i) :=
    (Finset.sup_mono Finset.subset_union_left : (sx k l).sup p ≤ (rect k l).sup p) (g i)
  have fCost : ((rc k l).sup p) f ≤ (L*cd k l)*total := by
    apply (map_sub_le_add ((rc k l).sup p) (down 0 (g 1)) (down 1 (g 0))).trans
    have row (i j : Fin 2) : ((rc k l).sup p) (down i (g j)) ≤ L*cd k l*((rect k l).sup p) (g j) :=
      (deriv k l m U i false (g j)).trans (mul_le_mul_of_nonneg_left (hd j) (mul_nonneg hL (hcd k l)))
    apply (add_le_add (row 0 1) (row 1 0)).trans_eq
    dsimp only [total]; rw [Fin.sum_univ_two]; ring
  have yPaid : ((out k l).sup p) Y ≤ coeff*total := by
    apply (collect k l Y f gap⁻¹ hg (fun a b ↦ by simpa only [div_eq_mul_inv] using yCost a b)).trans
    apply (mul_le_mul_of_nonneg_left fCost (mul_nonneg (hcc k l) hg)).trans_eq
    dsimp only [coeff]; ring
  have yRead : SchwartzMap.seminorm ℂ k l Y ≤ coeff*total :=
    (Seminorm.le_finset_sup_apply (p:=p) (Finset.mem_insert_self (k,l) (ra k l))).trans yPaid
  have yAdj : ((ra k l).sup p) Y ≤ coeff*total :=
    ((Finset.sup_mono (Finset.subset_insert _ _) : (ra k l).sup p ≤ (out k l).sup p) Y).trans yPaid
  have hCost (i : Fin 2) : ((sx k l).sup p) (h i) ≤ ((rect k l).sup p) (g i)+
      L*ca k l*(coeff*total) := (map_add_le_add _ _ _).trans
    (add_le_add (hs i) ((adj k l m U i true Y).trans
      (mul_le_mul_of_nonneg_left yAdj (mul_nonneg hL (hca k l)))))
  have both : (∑ i : Fin 2,((sx k l).sup p) (h i)) ≤ (1+2*(L*ca k l)*coeff)*total := by
    apply (Finset.sum_le_sum (fun (i : Fin 2) _ ↦ hCost i)).trans_eq
    rw [Finset.sum_add_distrib]
    change total + (∑ _ : Fin 2, L*ca k l*(coeff*total)) = _
    rw [Fin.sum_univ_two]; ring
  have xBound := (xCost k l).trans (mul_le_mul_of_nonneg_left both (mul_nonneg (hx k l) hG))
  apply (add_le_add xBound yRead).trans
  calc
    _ = (cx k l*G*(1+2*(L*ca k l)*coeff)+coeff)*total := by ring
    _ ≤ C k l*(1+G)*(1+L)^2*(1+gap⁻¹)*total := by
      apply mul_le_mul_of_nonneg_right _ ht
      have hx₀ := hx k l
      have ha₀ := hca k l
      have hc₀ := hcc k l
      have hd₀ := hcd k l
      apply sub_nonneg.mp
      dsimp only [C,coeff]
      ring_nf
      positivity

private theorem ordinary_collect_pair_rectangle
    (s : ℕ → ℕ → Finset (ℕ × ℕ)) (C : ℕ → ℕ → ℝ) (hC : ∀ w j, 0 ≤ C w j)
    (out : Finset (ℕ × ℕ)) :
    ∃ r : Finset (ℕ × ℕ), ∃ K : ℝ, 0 ≤ K ∧
      ∀ (X Y : SchwartzMap Model ℂ) (g : Fin 2 → SchwartzMap Model ℂ) (fee : ℝ), 0 ≤ fee →
        (∀ w j, SchwartzMap.seminorm ℂ w j X + SchwartzMap.seminorm ℂ w j Y ≤
          C w j*fee*∑ i : Fin 2, ((s w j).sup (schwartzSeminormFamily ℂ Model ℂ)) (g i)) →
        (out.sup (schwartzSeminormFamily ℂ Model ℂ)) X + (out.sup (schwartzSeminormFamily ℂ Model ℂ)) Y ≤
          K*fee*∑ i : Fin 2, (r.sup (schwartzSeminormFamily ℂ Model ℂ)) (g i) := by
  classical
  let p := schwartzSeminormFamily ℂ Model ℂ
  let r := out.biUnion fun q ↦ s q.1 q.2
  let K := ∑ q ∈ out,C q.1 q.2
  have hK : 0 ≤ K := Finset.sum_nonneg fun q _ ↦ hC q.1 q.2
  refine ⟨r,2*K,by positivity,?_⟩
  intro X Y g fee hfee bound
  let H := ∑ i : Fin 2,(r.sup p) (g i)
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  have terms (i : ℕ × ℕ) (hi : i ∈ out) : p i X + p i Y ≤ K*fee*H := by
    have one : C i.1 i.2 ≤ K := Finset.single_le_sum (fun q _ ↦ hC q.1 q.2) hi
    have incl : (s i.1 i.2).sup p ≤ r.sup p := Finset.sup_mono (Finset.subset_biUnion_of_mem _ hi)
    exact (bound i.1 i.2).trans (mul_le_mul (mul_le_mul_of_nonneg_right one hfee)
      (Finset.sum_le_sum fun j _ ↦ incl (g j)) (Finset.sum_nonneg fun j _ ↦ apply_nonneg _ _) (mul_nonneg hK hfee))
  have nonneg := mul_nonneg (mul_nonneg hK hfee) hH
  have XX := Seminorm.finset_sup_apply_le (p:=p) (s:=out) (x:=X) nonneg
    (fun i hi ↦ (le_add_of_nonneg_right (apply_nonneg (p i) Y)).trans (terms i hi))
  have YY := Seminorm.finset_sup_apply_le (p:=p) (s:=out) (x:=Y) nonneg
    (fun i hi ↦ (le_add_of_nonneg_left (apply_nonneg (p i) X)).trans (terms i hi))
  exact (add_le_add XX YY).trans_eq (by dsimp only [H]; ring)

private theorem ordinary_offset_real_complex_rectangle
    (s : Finset (ℕ × ℕ)) (f : SchwartzMap Model ℂ) :
    (s.sup (schwartzSeminormFamily ℝ Model ℂ)) f = (s.sup (schwartzSeminormFamily ℂ Model ℂ)) f := by
  rw [Seminorm.finset_sup_apply,Seminorm.finset_sup_apply]
  rfl

/-- The two transport constants may depend on the parameter radius.
The seminorm indices are fixed before that radius is specified. -/
private theorem ordinary_centered_transport_orders (k l : ℕ) :
    ∃ q : ℕ, ∀ R : ℝ, 1 ≤ R → ∃ A «D» : ℝ, 0 ≤ A ∧ 0 ≤ «D» ∧
      ∀ (m : ℝ) (ξ : Model →L[ℝ] ℝ) (B : Model →L[ℝ] Model →L[ℝ] ℝ)
        (e : Model ≃L[ℝ] Model),
        ‖(m,ξ,B,(0 : Model))‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R →
        ‖e.symm.toContinuousLinearMap‖ ≤ R → ∀ f : SchwartzMap Model ℂ,
        let cost := ((Finset.Iic (q,l)).sup (schwartzSeminormFamily ℝ Model ℂ)) f
        SchwartzMap.seminorm ℝ k l (physicalSchwartzTransport m ξ B e 0 f) ≤ A*cost ∧
        SchwartzMap.seminorm ℝ k l (physicalSchwartzUntransport m ξ B e 0 f) ≤ «D»*cost := by
  obtain ⟨q,u,C,hC,uniform⟩ :=
    jointPhysicalSchwartzRestore_polynomial_prices (X:=Model) k l
  refine ⟨q,?_⟩
  intro R hR
  have hRp : 0 ≤ R := zero_le_one.trans hR
  let A := C*R^u
  have hA : 0 ≤ A := mul_nonneg hC.le (pow_nonneg hRp _)
  have paid (m : ℝ) (ξ : Model →L[ℝ] ℝ) (B : Model →L[ℝ] Model →L[ℝ] ℝ)
      (e : Model ≃L[ℝ] Model) (hp : ‖(m,ξ,B,(0:Model))‖ ≤ R)
      (he : ‖e.toContinuousLinearMap‖ ≤ R) (hei : ‖e.symm.toContinuousLinearMap‖ ≤ R)
      (f : SchwartzMap Model ℂ) :
      SchwartzMap.seminorm ℝ k l (physicalSchwartzTransport m ξ B e 0 f) ≤
        A*((Finset.Iic (q,l)).sup (schwartzSeminormFamily ℝ Model ℂ)) f := by
    apply SchwartzMap.seminorm_le_bound ℝ k l _ (mul_nonneg hA (apply_nonneg _ _))
    intro x
    let p : PhysicalTransportData Model := ((m,ξ,B,0),e.toContinuousLinearMap)
    have eq : (physicalSchwartzTransport m ξ B e 0 f : Model → ℂ) =
        fun y : Model ↦ jointPhysicalSchwartzRestore f (p,y) :=
      funext fun y ↦ (jointPhysicalSchwartzRestore_apply m ξ B e 0 y f).symm
    rw [eq]
    exact (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k)
      (fixed_parameter_offset_jet (jointPhysicalSchwartzRestore f)
        (jointPhysicalSchwartzRestore_smooth f) p x l)
      (norm_nonneg _) (by positivity)).trans (uniform R hR m ξ B e 0 hp he hei f x)
  refine ⟨A,R^(k+l)*A,hA,mul_nonneg (pow_nonneg hRp _) hA,?_⟩
  intro m ξ B e hp he hei f cost
  refine ⟨paid m ξ B e hp he hei f,?_⟩
  let idE := ContinuousLinearEquiv.refl ℝ Model
  have hid : ‖idE.toContinuousLinearMap‖ ≤ R := by
    apply le_trans _ hR
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp [idE]
  let g := physicalSchwartzTransport (-m) ξ B idE 0 f
  have factor : physicalSchwartzUntransport m ξ B e 0 f = physicalSchwartzAffine e.symm 0 g := by
    ext x
    simp [g,idE,physicalSchwartzUntransport_apply,physicalSchwartzTransport_apply]
  have chirpPrice := paid (-m) ξ B idE (by simpa only [Prod.norm_def,norm_neg] using hp)
    hid (show ‖idE.symm.toContinuousLinearMap‖ ≤ R from hid) f
  let Q := ((Finset.Iic (q,l)).sup (schwartzSeminormFamily ℝ Model ℂ)) f
  have hQ : 0 ≤ Q := apply_nonneg _ _
  rw [factor]
  apply SchwartzMap.seminorm_le_bound ℝ k l _ (by change 0 ≤ R^(k+l)*A*Q; positivity)
  intro x
  have hx : ‖x‖ ≤ R*‖e.symm x‖ := by
    calc
      ‖x‖ = ‖e (e.symm x)‖ := by rw [e.apply_symm_apply]
      _ ≤ ‖e.toContinuousLinearMap‖*‖e.symm x‖ := e.toContinuousLinearMap.le_opNorm _
      _ ≤ R*‖e.symm x‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
  have hd := physicalSchwartzAffine_jet e.symm 0 g x l
  rw [sub_zero] at hd
  have grad := hd.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hei l) (norm_nonneg _))
  calc
    _ ≤ (R*‖e.symm x‖)^k * (R^l*‖iteratedFDeriv ℝ l g (e.symm x)‖) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx k) grad (norm_nonneg _) (by positivity)
    _ = R^(k+l)*(‖e.symm x‖^k*‖iteratedFDeriv ℝ l g (e.symm x)‖) := by
      rw [mul_pow,pow_add]
      ring
    _ ≤ R^(k+l)*(A*Q) := mul_le_mul_of_nonneg_left
      ((SchwartzMap.le_seminorm ℝ k l g (e.symm x)).trans chirpPrice) (pow_nonneg hRp _)
    _ = _ := by change R^(k+l)*(A*Q) = R^(k+l)*A*Q; ring

/-- Both physical columns have one seminorm schedule even when the Gaussian
floor and cap are supplied later. The coefficients may depend on both. -/
theorem exists_physical_double_rows_uniform_rectangle :
    ∃ s : ℕ → ℕ → Finset (ℕ × ℕ), ∀ floor cap : ℝ, 0 < floor → 0 ≤ cap →
    ∃ C : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ C k l) ∧
      ∀ {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {e₁ : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ e₁ σ₁}
        {y : Model} (P : MaterialHaarRoom law body N₁ y) (j : Fin P.count) (z : Model)
        (_ : z ∈ P.window) (t : body (P.sheet j) (P.arity j)) {ε : ℝ},
        0 < ε → Endpoint.SpectralSeparated (P.fieldRatio j z t) ε →
        P.PolynomialGaussianBounds P.samplingRadius floor cap →
        let field := P.original j
        let point := (z,field.offset z + P.samplingRadius • t.val)
        let pair := nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
          (field.frequency point) (field.angular.right point) (field.angular.left point)
        let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
        let gap := 2*(|spectralMinus (gramCross U) (gramDet U)| * ε)
        ∀ g : Fin 2 → SchwartzMap Model ℂ, ∃ A B : SchwartzMap Model ℂ,
          (∀ i y, physicalOrdinaryStressRow 2 (pair.1.col i) (pair.2.col i) A y +
            physicalOrdinaryStressRow 2 (fun a ↦ conj (pair.1 a i)) (fun a ↦ conj (pair.2 a i)) B y = g i y) ∧
          ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
            C k l*(1+ordinaryPrimitiveGramPrice 2 U)*(1+ordinaryPhysicalRowPrice 2 U)^2*(1+gap⁻¹)*
              ∑ i : Fin 2, ((s k l).sup (schwartzSeminormFamily ℂ Model ℂ)) (g i) := by
  classical
  let p := schwartzSeminormFamily ℂ Model ℂ
  choose q plan using fun k l ↦ ordinary_centered_transport_orders (n:=n) k l
  obtain ⟨sp,cp,hp,pairSolve⟩ := exists_selected_ordinary_pair_rectangle (n:=n) (M:=M) (qFrame:=qFrame) (Vg:=Vg)
  choose s₁ c₁ h₁ middle using (fun k l ↦ ordinary_collect_pair_rectangle (n:=n) sp cp hp (Finset.Iic (q k l,l)))
  let rect (i : ℕ × ℕ) := Finset.Iic (q i.1 i.2,i.2)
  let s₂ (k l : ℕ) := (s₁ k l).biUnion rect
  refine ⟨s₂,?_⟩
  intro floor cap lower upper
  let R := 2+cap+Real.sqrt (2*2*cap)+(Real.sqrt (2*2*floor))⁻¹
  have nonnegR := inv_nonneg.mpr (Real.sqrt_nonneg (2*2*floor))
  have sqR := Real.sqrt_nonneg (2*2*cap)
  have big : 2 ≤ R := by dsimp only [R]; linarith
  have one : 1 ≤ R := by linarith
  choose cf cb hf hb transport using fun k l ↦ plan k l R one
  let c₂ (k l : ℕ) := ∑ i ∈ s₁ k l, cb i.1 i.2
  have h₂ (k l : ℕ) : 0 ≤ c₂ k l := Finset.sum_nonneg fun i _ ↦ hb i.1 i.2
  refine ⟨fun k l ↦ cf k l*c₁ k l*c₂ k l,fun k l ↦
    mul_nonneg (mul_nonneg (hf k l) (h₁ k l)) (h₂ k l),?_⟩
  intro Host law body F₁ e₁ σ₁ N₁ y P j z hz t ε hε selected paid field point pair U gap g
  let H := field.angular.hessian point
  let S := CFC.sqrt (H.map Complex.im)
  let mark := P.sheetPolynomial j 1 point 0
  let realH := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
  let imagH := markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  have eqB : mark.chirp = realH := by simp [mark,MaterialHaarRoom.sheetPolynomial,realH,H,field,point]
  have eqQ : mark.damping = imagH := by simp [mark,MaterialHaarRoom.sheetPolynomial,imagH,H,field,point]
  have data := field.angular.physical point (field.inside z hz t)
  obtain ⟨e,read,energy,columns,_⟩ := physical_packet_whitening H data.2.2.1 data.2.2.2.2.1 2 (by norm_num)
  have energy' (x : Model) : ‖e x‖^2 = (2*2)*mark.damping x x := by rw [eqQ]; exact energy x
  have material := paid z hz j P.samplingRadius ⟨P.radius_pos.le,le_rfl⟩ t 0
  have capQ : ‖mark.damping‖ ≤ cap :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans material.2
  have capB : ‖mark.chirp‖ ≤ cap :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans material.2
  obtain ⟨he,hei⟩ := physical_whitening_norms mark.damping e 2 floor cap (by norm_num)
    lower upper energy' material.1 capQ
  have fwd : ‖e.toContinuousLinearMap‖ ≤ R := he.trans (by dsimp only [R]; linarith)
  have bwd : ‖e.symm.toContinuousLinearMap‖ ≤ R := hei.trans (by dsimp only [R]; linarith)
  have parameters : ‖((2:ℝ),(0:StrongDual ℝ Model),realH,(0:Model))‖ ≤ R := by
    have bound : ‖realH‖ ≤ R := eqB ▸ (capB.trans (by dsimp only [R]; linarith))
    simp only [Prod.norm_def,norm_zero,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),max_le_iff]
    exact ⟨big,by exact ⟨by linarith,⟨bound,by linarith⟩⟩⟩
  let tr := physicalSchwartzTransport 2 0 realH e (0:Model)
  let inv := physicalSchwartzUntransport 2 0 realH e (0:Model)
  obtain ⟨X,Y,eqn,cost⟩ := pairSolve P j z hz t hε selected (m:=2) (by norm_num) (fun i ↦ inv (g i))
  refine ⟨tr X,tr Y,?_,?_⟩
  · intro i y
    have first (f : SchwartzMap Model ℂ) :=
      physical_ordinary_whitened_rows H data.2.2.1 pair.1 pair.2 data.2.2.2.1 2 e S read energy i f y
    have actual := congrArg (fun f : SchwartzMap Model ℂ ↦ tr f y) (eqn i)
    dsimp only at actual
    change tr (physicalSchwartzRow 2 (U.col i) false X - physicalSchwartzRow 2 (U.col i) true Y) y =
      tr (inv (g i)) y at actual
    have weighted : U = S.map Complex.ofRealHom*pair.1 := columns pair.1
    rw [weighted,map_sub,SchwartzMap.sub_apply] at actual
    change _ = physicalSchwartzTransport 2 0 realH e 0 (physicalSchwartzUntransport 2 0 realH e 0 (g i)) y at actual
    rw [physicalSchwartzTransport_untransport] at actual
    exact (by simpa only [tr,realH,(first X).1,(first Y).2,sub_neg_eq_add] using actual)
  · intro k l
    let fee := (1+ordinaryPrimitiveGramPrice 2 U)*(1+ordinaryPhysicalRowPrice 2 U)^2*(1+gap⁻¹)
    have gg : 0 ≤ gap⁻¹ := inv_nonneg.mpr (mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) hε.le))
    have gp : 0 ≤ ordinaryPrimitiveGramPrice 2 U := by dsimp only [ordinaryPrimitiveGramPrice]; positivity
    have hr : 0 ≤ ordinaryPhysicalRowPrice 2 U := by dsimp only [ordinaryPhysicalRowPrice]; positivity
    have nf : 0 ≤ fee := by dsimp only [fee]; positivity
    let sr := Finset.Iic (q k l,l)
    have fCost (f : SchwartzMap Model ℂ) : SchwartzMap.seminorm ℂ k l (tr f) ≤ cf k l*(sr.sup p) f := by
      have h := (transport k l 2 0 realH e parameters fwd bwd f).1
      rw [ordinary_offset_real_complex_rectangle] at h
      exact h
    have iCost (i : Fin 2) : ((s₁ k l).sup p) (inv (g i)) ≤ c₂ k l*((s₂ k l).sup p) (g i) := by
      apply Seminorm.finset_sup_apply_le (p:=p) (s:=s₁ k l) (x:=inv (g i))
        (mul_nonneg (h₂ k l) (apply_nonneg _ _))
      intro b hmem
      have price : cb b.1 b.2 ≤ c₂ k l :=
        Finset.single_le_sum (fun a _ ↦ hb a.1 a.2) hmem
      have cover : (rect b).sup p ≤ (s₂ k l).sup p :=
        Finset.sup_mono (Finset.subset_biUnion_of_mem rect hmem)
      have o := (transport b.1 b.2 2 0 realH e parameters fwd bwd (g i)).2
      rw [ordinary_offset_real_complex_rectangle] at o
      exact o.trans (mul_le_mul price (cover (g i)) (apply_nonneg _ _) (h₂ k l))
    have mid := middle k l X Y (fun i ↦ inv (g i)) fee nf (fun a b ↦ by
      simpa only [fee,mul_assoc] using cost a b)
    apply (add_le_add (fCost X) (fCost Y)).trans
    rw [←mul_add]
    apply (mul_le_mul_of_nonneg_left mid (hf k l)).trans
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 2) _ ↦ iCost i)
    rw [← Finset.mul_sum] at h
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (mul_nonneg (h₁ k l) nf)) (hf k l)).trans_eq
    dsimp only [fee]; ring

#print axioms exists_physical_double_rows_uniform_rectangle

/-- At the doubled letter the Gaussian floor and cap determine all coordinate
prices before the sheet and its mark. The equations and estimates both use
the physical offset variable of the two original columns. -/
theorem exists_physical_double_rows_rectangle (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ s : ℕ → ℕ → Finset (ℕ × ℕ), ∃ C : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ C k l) ∧
      ∀ {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
        {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
        {e₁ : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ e₁ σ₁}
        {y : Model} (P : MaterialHaarRoom law body N₁ y) (j : Fin P.count) (z : Model)
        (_ : z ∈ P.window) (t : body (P.sheet j) (P.arity j)) {ε : ℝ},
        0 < ε → Endpoint.SpectralSeparated (P.fieldRatio j z t) ε →
        P.PolynomialGaussianBounds P.samplingRadius floor cap →
        let field := P.original j
        let point := (z,field.offset z + P.samplingRadius • t.val)
        let pair := nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
          (field.frequency point) (field.angular.right point) (field.angular.left point)
        let U := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
        let gap := 2*(|spectralMinus (gramCross U) (gramDet U)| * ε)
        ∀ g : Fin 2 → SchwartzMap Model ℂ, ∃ A B : SchwartzMap Model ℂ,
          (∀ i y, physicalOrdinaryStressRow 2 (pair.1.col i) (pair.2.col i) A y +
            physicalOrdinaryStressRow 2 (fun a ↦ conj (pair.1 a i)) (fun a ↦ conj (pair.2 a i)) B y = g i y) ∧
          ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
            C k l*(1+ordinaryPrimitiveGramPrice 2 U)*(1+ordinaryPhysicalRowPrice 2 U)^2*(1+gap⁻¹)*
              ∑ i : Fin 2, ((s k l).sup (schwartzSeminormFamily ℂ Model ℂ)) (g i) := by
  obtain ⟨ids,buy⟩ := exists_physical_double_rows_uniform_rectangle
    (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame)
  exact ⟨ids,buy floor cap lower upper⟩


/-- Exact error in the two first-order columns and the complementary
displacement, after pulling out the selected Fourier character. -/
def MaterialHaarRoom.ordinaryDoubleKernelRemainder
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count) (c y : Model)
    (t : body (P.sheet j) (P.arity j)) (q : (N₁.row c).ker) (d : ℝ)
    (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model)) (χ : Model → ℝ) : ℂ :=
  let x := c+d • y
  let field := P.original j
  let pt := (c,field.offset c+P.samplingRadius • t.val)
  let ξ := field.frequency pt
  let β := field.angular.right pt
  let k := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
  let rem := fun (s : ℝ) (f : SchwartzMap Model ℂ) ↦
    let sym := P.ordinaryOffsetSymbols j c t q s
    ordinaryOffsetRemainder d 2 c sym.1 sym.2.1 sym.2.2 f y
  let cut := fun (s : ℝ) ↦ (mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 0) k : ℂ) +
    Complex.I*(s : ℂ)*(mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 1) k : ℂ)
  let comp := fun (h : SchwartzMap Model (StrongDual ℝ Model)) ↦
    let e := fun u ↦ (InnerProductSpace.toDual ℝ Model).symm (h (d⁻¹ • (u-c)))
    (χ x : ℂ)*(Complex.I*2)*(mixedStressCovector N₁.stress ξ (h y) (k-q.val) : ℂ) +
      (d : ℂ)^2*((χ x : ℂ)*(homogeneousStress N₁.stress (F₁ ∘ (chart.symm : Model → M)) e x k : ℂ) +
        (mixedStressCovector N₁.stress (fderiv ℝ χ x) (h y) k : ℂ))
  (χ x : ℂ)*(rem 1 A+rem (-1) B) + (d : ℂ)*(A y*cut 1+B y*cut (-1)) + comp a + Complex.I*comp b

theorem MaterialHaarRoom.ordinary_double_kernel_strain_error
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (j : Fin P.count) (c y : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    (q : (N₁.row c).ker) (d : ℝ) (hd : 0 < d) (A B : SchwartzMap Model ℂ)
    (a b : SchwartzMap Model (StrongDual ℝ Model)) (χ : Model → ℝ)
    {κ : Type*} [DecidableEq κ] (l : κ) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (center : Model) (wavelength : wave l = d^2) :
    let x := c+d • y
    let G := F₁ ∘ (chart.symm : Model → M)
    let field := P.original j
    let pt := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency pt
    let β := field.angular.right pt
    let k := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
    let carrier := materialIntegerPhase (Finsupp.single l (2 : ℤ)) φ wave
    let cov := ordinaryReturnCovectors c d β carrier A B a b
    let H := (homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).1) x k : ℂ) +
      Complex.I*(homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).2) x k : ℂ)
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    (φ l =ᶠ[𝓝 x] fun z ↦ ξ (z-center)) → DifferentiableAt ℝ χ x →
    H - carrier x*(χ x : ℂ)*(P.ordinaryKernelAction j c t 2 A B y q +
        Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ))) =
      carrier x * P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ := by
  intro x G field pt ξ β k carrier cov H sym affine reg
  have phase := ordinary_double_character_speed l φ wave ξ center x d wavelength affine
  let f := fun (P : SchwartzMap Model ℂ) z ↦ (χ z : ℂ)*((d : ℂ)*(carrier z*P (d⁻¹ • (z-c))))
  let g := fun z ↦ (χ z : ℂ)*((d : ℂ)^2*carrier z)
  let up := fun (h : SchwartzMap Model (StrongDual ℝ Model)) z ↦ (InnerProductSpace.toDual ℝ Model).symm (h (d⁻¹ • (z-c)))
  let col := fun (h : SchwartzMap Model (StrongDual ℝ Model)) ↦
    (homogeneousStress N₁.stress G (fun z ↦ (g z).re • up h z) x k : ℂ) +
      Complex.I*(homogeneousStress N₁.stress G (fun z ↦ (g z).im • up h z) x k : ℂ)
  let read := fun (s : ℝ) (h : SchwartzMap Model ℂ) ↦ ordinaryColumnStrain N₁.stress G (β 0) (f h) x k +
    Complex.I*(s : ℂ)*ordinaryColumnStrain N₁.stress G (β 1) (f h) x k
  have cols : H = (read 1 A+read (-1) B)+(col a+Complex.I*col b) := by
    have h := ordinaryReturnCovectors_stress_columns N₁.stress G c d β carrier A B a b χ x k reg phase.1
    dsimp only at h
    rw [h]
    dsimp only [read,col,up,g,f]
    push_cast
    ring
  let rem := fun (s : ℝ) (h : SchwartzMap Model ℂ) ↦
    let sy := P.ordinaryOffsetSymbols j c t q s
    ordinaryOffsetRemainder d 2 c sy.1 sy.2.1 sy.2.2 h y
  let cut := fun (s : ℝ) ↦ (mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 0) k : ℂ) +
    Complex.I*(s : ℂ)*(mixedStressCovector N₁.stress (fderiv ℝ χ x) (β 1) k : ℂ)
  let comp := fun (h : SchwartzMap Model (StrongDual ℝ Model)) ↦
    (χ x : ℂ)*(Complex.I*2)*(mixedStressCovector N₁.stress ξ (h y) (k-q.val) : ℂ) +
      (d : ℂ)^2*((χ x : ℂ)*(homogeneousStress N₁.stress G (up h) x k : ℂ) +
        (mixedStressCovector N₁.stress (fderiv ℝ χ x) (h y) k : ℂ))
  have modes : read 1 A + read (-1) B - carrier x*(χ x : ℂ)*P.ordinaryKernelAction j c t 2 A B y q =
      carrier x*((χ x : ℂ)*(rem 1 A+rem (-1) B)+(d : ℂ)*(A y*cut 1+B y*cut (-1))) :=
    P.two_column_cut_residual std j c y hc t q d hd A B χ l φ wave center wavelength affine reg
  have lawC (h : SchwartzMap Model (StrongDual ℝ Model)) :
      col h - carrier x*(χ x : ℂ)*(Complex.I*2)*(sym (h y) q : ℂ) = carrier x*comp h :=
    ordinary_double_complement_strain N₁.stress G ξ c y d hd.ne' q.val k h χ l φ wave center wavelength affine reg
  rw [cols]
  change _ = carrier x*((χ x : ℂ)*(rem 1 A+rem (-1) B)+(d : ℂ)*(A y*cut 1+B y*cut (-1))+comp a+Complex.I*comp b)
  linear_combination modes + lawC a + Complex.I * lawC b

/-- Reprojecting the frozen test formed from the live kernel vector has an
error with two vanishing factors, the change of projection and of original row. -/
theorem ordinary_reprojected_kernel_drift
    {S Q : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ v : S, v ≠ 0 → 0 < met v v)
    (B₁ B₀ : S →L[ℝ] Q) (onto₁ : Function.Surjective B₁) (onto₀ : Function.Surjective B₀) (v : S) :
    let P₁ := metricKernelProjection met B₁
    let P₀ := metricKernelProjection met B₀
    let R₀ := metricRowRightInverse met B₀
    P₁ (P₀ (P₁ v)) - P₁ v = (P₁-P₀) (R₀ ((B₁-B₀) (P₁ v))) := by
  intro P₁ P₀ R₀
  let k := P₁ v
  have member : k ∈ B₁.ker := metricKernelProjection_mem met positive B₁ onto₁ v
  have bk : B₁ k = 0 := member
  have pk : P₁ k = k := metricKernelProjection_of_mem met B₁ k member
  have right : Function.RightInverse R₀ B₀ := metricRowRightInverse_rightInverse met positive B₀ onto₀
  have kill (z : Q) : P₀ (R₀ z) = 0 := by
    change R₀ z - R₀ (B₀ (R₀ z)) = 0
    rw [right,sub_self]
  have projected : P₀ k = k-R₀ (B₀ k) := rfl
  change P₁ (P₀ k) - k = (P₁-P₀) (R₀ ((B₁-B₀) k))
  rw [projected,map_sub,pk,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,bk,zero_sub,map_neg,
    map_neg,map_neg,kill,neg_zero,sub_zero]
  abel

/-- The leading Fourier derivative of the live test error uses the purchased
material rows on the original patch. Its price retains the terminal gain Δ
and one power of the Hermite width d after differentiation by the carrier. -/
theorem exists_ordinary_reprojected_kernel_drift_price
    (j : Vg ≃ₗ[ℝ] SymmetricSquare Model) (met : Vg ≃L[ℝ] StrongDual ℝ Vg)
    (positive : ∀ v : Vg, v ≠ 0 → 0 < met v v) (Rrows R_B : ℝ) (N : ℕ) (first : 1 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : {s : ℝ // 0 < s}) (Ω K : Set Model) (Δ : ℝ), 0 ≤ Δ → Δ ≤ 1 →
      IsOpen Ω → Convex ℝ K → K ⊆ Ω → ∀ (μ cG G₀ F₀ E₀ : ℝ) (G : Model → Target)
        (frame : Model → CriticalEmbedding.E qFrame →L[ℝ] Target)
        (strength : Model → CriticalEmbedding.E qFrame →L[ℝ] CriticalEmbedding.E qFrame),
      PhysicalSourceRowGeometry j μ G frame strength Ω K b Δ N cG G₀ Rrows R_B F₀ E₀ →
      ∀ c ∈ K, ∀ d : ℝ, 0 < d → d ≤ (b : ℝ) →
      ∀ (χ : Model → ℝ) (bχ : {s : ℝ // 0 < s}) (Cχ : ℝ),
        ForcingJet N bχ univ univ χ Cχ → tsupport χ ⊆ K →
      ∀ (m : ℝ) (p : SchwartzMap Model ℝ) (L : StrongDual ℝ Vg) (w : ℕ),
        let B := physicalMaterialShapeRow j μ G frame strength
        let P := fun x ↦ metricKernelProjection met (B x)
        let x := fun y : Model ↦ c+d • y
        let rectangle := ∑ i ∈ Finset.range (N+1),
          (SchwartzMap.seminorm ℝ w i p + 2*SchwartzMap.seminorm ℝ (w+1) i p +
            SchwartzMap.seminorm ℝ (w+2) i p)
        ∀ (v : Vg) (y : Model) (k : ℕ), k ≤ N →
          ‖y‖^w * ‖iteratedFDeriv ℝ k (fun z ↦
            χ (x z)*((m/d)*(p z*L (P (x z) (P c (P (x z) v))-P (x z) v)))) y‖ ≤
              ((max 1 (d/(bχ : ℝ)))^N*Cχ)*|m| * ‖L‖*C*(Δ*d/(b : ℝ)^2)*‖v‖*rectangle := by
  obtain ⟨C,hC,buy⟩ := exists_physicalHermite_geometry_normal_row_variation_price_all_ranks
    (n:=n) j met positive Rrows R_B N first
  refine ⟨C,hC,?_⟩
  intro b Ω K Δ hΔ small op convex inside μ cG G₀ F₀ E₀ G frame strength geo c hc d hd fit χ bχ Cχ cut supp
  intro m p L w B P x rectangle v y k hk
  have pay := buy qFrame b Ω K Δ hΔ small op convex inside μ cG G₀ F₀ E₀ G frame strength geo
    c hc d hd fit χ bχ Cχ cut supp m p L w v y k hk
  let R₀ := metricRowRightInverse met (B c)
  have eqn : (fun z ↦ χ (x z)*((m/d)*(p z*L (P (x z) (P c (P (x z) v))-P (x z) v)))) =
      fun z ↦ χ (x z)*((m/d)*(p z*L ((P (x z)-P c) (R₀ ((B (x z)-B c) (P (x z) v)))))) := by
    funext z
    by_cases hit : x z ∈ Ω
    · rw [show P (x z) (P c (P (x z) v))-P (x z) v = _ from
        ordinary_reprojected_kernel_drift met positive (B (x z)) (B c)
          (geo.onto (x z) hit) (geo.onto c (inside hc)) v]
    · have zero : χ (x z) = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hit (inside (supp h)))
      simp only [zero,zero_mul]
  rw [eqn]
  exact pay

/-- Select the two physical columns with their seminorm estimates before
placing the return. The finite input indices and constants precede the
choice of the sheet, center, radius, test directions and source mask. -/
theorem exists_priced_placed_quartic_double_residual
    (floor cap : ℝ) (lower : 0 < floor) (upper : 0 ≤ cap) :
    ∃ ids : ℕ → ℕ → Finset (ℕ × ℕ), ∃ fee : ℕ → ℕ → ℝ, (∀ k l, 0 ≤ fee k l) ∧
    ∀ {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {ε : ℝ} (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Target) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {κ : Type*} [DecidableEq κ] {A₀ B₀ C₀ : QuarticWeight n M}
    {pa : WeightCarrierTable A₀} {pb : WeightCarrierTable B₀} {pc : WeightCarrierTable C₀}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (ia : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (A₀.imagField i))
    (ib : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (B₀.imagField i))
    (ic : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (C₀.imagField i))
    (sa : ∀ i, ContDiffOn ℝ ∞ (pa.phase i) (P.window ∩ chart.target))
    (sb : ∀ i, ContDiffOn ℝ ∞ (pb.phase i) (P.window ∩ chart.target))
    (sc : ∀ i, ContDiffOn ℝ ∞ (pc.phase i) (P.window ∩ chart.target))
    (source : Model → ℝ) (ss : ContDiff ℝ ∞ source) (cs : HasCompactSupport source)
    (sub : tsupport source ⊆ P.window ∩ chart.target)
    (l : κ) (grade : Fin 3) (d : ℝ) (hd : 0 < d) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (regφ : ContDiffOn ℝ ∞ (φ l) (P.window ∩ chart.target))
    {Z : Set Model} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ},
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let label := Finsupp.single l (2 : ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka kb kc chart chart label grade source
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : Model → M)
    let str := fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
    let physical := field.angular.physical addr (field.inside c hc t)
    let tests := fun i : Fin 2 ↦ (⟨field.angular.left addr i,(physical.2.1 i).1⟩ : (N₁.row c).ker)
    let pair := nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr)
    let W := sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian addr)) pair.1
    let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * ε)
    Module.finrank ℝ sym.ker = 2 →
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ∃ (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model))
      (χ : Model → ℝ) (U V : M → Target),
      (∃ input : Fin 2 → SchwartzMap Model ℂ,
        (∀ i y, let x := c+d • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) (field.angular.left addr i)
          input i y = ((rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ))/2) ∧
        ∀ k l, SchwartzMap.seminorm ℂ k l A + SchwartzMap.seminorm ℂ k l B ≤
          fee k l*(1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹)*
            ∑ i : Fin 2, ((ids k l).sup (schwartzSeminormFamily ℂ Model ℂ)) (input i)) ∧
      (∃ (T : StrongDual ℝ (N₁.row c).ker →L[ℝ] StrongDual ℝ Model)
          (r s : SchwartzMap Model (StrongDual ℝ (N₁.row c).ker)),
        (∀ v : StrongDual ℝ (N₁.row c).ker, (∀ i, v (tests i) = 0) ↔ sym (T v) = v) ∧
        (∀ y (q : (N₁.row c).ker), let x := c+d • y
          let v := metricKernelProjection (N₁.metric x) (N₁.row x) q.val
          r y q = (rows.1 x v)/2 ∧ s y q = (rows.2 x v)/2) ∧
        let H := P.ordinaryKernelAction j c t 2 A B
        let re := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.reCLM
        let im := (ContinuousLinearMap.compL ℝ (N₁.row c).ker ℂ ℝ) Complex.imCLM
        a = (2:ℝ)⁻¹ • SchwartzMap.postcompCLM T (s-SchwartzMap.postcompCLM im H) ∧
        b = (-(2:ℝ)⁻¹) • SchwartzMap.postcompCLM T (r-SchwartzMap.postcompCLM re H)) ∧
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      ContMDiff IM 𝓘(ℝ,Target) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      ∀ (y u w center : Model), let x := c+d • y
        x ∈ Ω → wave l = d^2 → (φ l =ᶠ[𝓝 x] fun z ↦ ξ (z-center)) →
        let v := N₁.stress.symm (symmetricSquareProduct Model u w)
        let proj := fun z ↦ metricKernelProjection (N₁.metric z) (N₁.row z)
        let k := proj x v
        let q : (N₁.row c).ker := ⟨proj c k,metricKernelProjection_mem (N₁.metric c)
          (N₁.positive c (P.inDomain hc)) (N₁.row c) (N₁.onto c (P.inDomain hc)) k⟩
        let R₀ := metricRowRightInverse (N₁.metric c) (N₁.row c)
        let drift := (proj x-proj c) (R₀ ((N₁.row x-N₁.row c) k))
        let row := fun v : Vg ↦ (rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ)
        let cov := ordinaryReturnCovectors c d β carrier A B a b
        let hom := fun v : Vg ↦ (homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).1) x v : ℂ) +
          Complex.I*(homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).2) x v : ℂ)
        let strain := fun f ↦ quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ f) x
        (strain U : ℂ)+Complex.I*(strain V : ℂ)-carrier x*row v =
          2*carrier x*P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ +
            carrier x*row drift - 2*hom drift := by
  classical
  obtain ⟨ids,fee,nonneg,buy⟩ := exists_physical_double_rows_rectangle
    (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame) floor cap lower upper
  refine ⟨ids,fee,nonneg,?_⟩
  intro Host law body F₁ chart σ₁ N₁ yc P j std c hc t ε pos sel paid he sF nonzero κ _ A₀ B₀ C₀ pa pb pc
    ka kb kc ia ib ic sa sb sc source ss cs sub l grade d hd φ wave regφ Z ℓ Δ cG G₀ R₀ R_B F₀ E₀ ord
    Ω field addr ξ β sym label rows carrier G str physical tests pair W gap rank metric geo
  obtain ⟨input,reading,_,_⟩ := P.pure_quartic_schwartz_source j c hc t he ka kb kc ia ib ic sa sb sc
    source ss cs sub l 2 grade d hd
  obtain ⟨A,B,left,prices⟩ := buy P j c hc t pos sel paid input
  obtain ⟨r,s,actual⟩ := P.quartic_full_kernel_source c he ka kb kc ia ib ic sa sb sc
    source ss cs sub l 2 grade d hd
  let K := (N₁.row c).ker
  let H := P.ordinaryKernelAction j c t 2 A B
  let re := (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.reCLM
  let im := (ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.imCLM
  let er := r-SchwartzMap.postcompCLM re H
  let ei := s-SchwartzMap.postcompCLM im H
  have readings (i : Fin 2) (y : Model) :
      H y (tests i) = (r y (tests i) : ℂ)+Complex.I*(s y (tests i) : ℂ) := by
    have col := ordinaryColumnsOnKernel_read N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ β (field.angular.left addr) (fun k ↦ (physical.2.1 k).1)
    have h := (left i y).trans (reading i y)
    have data := actual y (tests i)
    simp only [H, MaterialHaarRoom.ordinaryKernelAction, SchwartzMap.add_apply, ContinuousLinearMap.add_apply,
      ordinaryFullRow_read, ContinuousLinearMap.comp_apply, (show ∀ v : ℂ, Complex.conjCLE v = conj v from fun _ ↦ rfl),
      fun k ↦ (col k i).1, fun k ↦ (col k i).2]
    rw [h,data.1,data.2]
    push_cast
    ring
  obtain ⟨T,sectionT,right⟩ := P.pure_draw_complementary_section j c hc t rank
  have eR (y : Model) (i : Fin 2) : er y (tests i) = 0 := by
    change r y (tests i) - (H y (tests i)).re = 0
    simp [readings]
  have eI (y : Model) (i : Fin 2) : ei y (tests i) = 0 := by
    change s y (tests i) - (H y (tests i)).im = 0
    simp [readings]
  obtain ⟨a,b,back,ha,hb⟩ := right 2 (by norm_num) er ei eR eI
  have solve (y : Model) (test : (N₁.row c).ker) :
      let z := c+d • y
      let v := metricKernelProjection (N₁.metric z) (N₁.row z) test.val
      H y test + Complex.I*2*((sym (a y) test : ℂ)+Complex.I*(sym (b y) test : ℂ)) =
        ((rows.1 z v : ℂ)+Complex.I*(rows.2 z v : ℂ))/2 := by
    intro z v
    have br := DFunLike.congr_fun (back y).1 test
    have bi := DFunLike.congr_fun (back y).2 test
    change (-2:ℝ)*(sym (b y) test) = r y test - (H y test).re at br
    change (2:ℝ)*(sym (a y) test) = s y test - (H y test).im at bi
    have rr : r y test = rows.1 z v/2 := (actual y test).1
    have ii : s y test = rows.2 z v/2 := (actual y test).2
    apply Complex.ext <;> simp [Complex.div_re,Complex.div_im] <;> linarith only [br,bi,rr,ii]
  obtain ⟨χ,U,V,hχ,cχ,kχ,buffer,sU,sV,kU,kV,read⟩ :=
    P.place_given_double_profiles j c hc t he sF nonzero ka kb kc ia ib ic sa sb sc
      source ss cs sub l grade d hd φ wave regφ A B a b metric geo
  refine ⟨A,B,a,b,χ,U,V,⟨input,reading,prices⟩,⟨T,r,s,sectionT,actual,ha,hb⟩,
    hχ,cχ,kχ,buffer,sU,sV,kU,kV,?_⟩
  intro y u w center x hx wavelength affine v proj k q R₀ drift row cov hom strain
  have px : N₁.metric x = N₁.metric c := metric x hx
  have delta : proj x q.val-k = drift := by
    change metricKernelProjection (N₁.metric x) (N₁.row x)
      (metricKernelProjection (N₁.metric c) (N₁.row c)
        (metricKernelProjection (N₁.metric x) (N₁.row x) v)) -
      metricKernelProjection (N₁.metric x) (N₁.row x) v =
      (metricKernelProjection (N₁.metric x) (N₁.row x)-metricKernelProjection (N₁.metric c) (N₁.row c))
        (metricRowRightInverse (N₁.metric c) (N₁.row c)
          ((N₁.row x-N₁.row c) (metricKernelProjection (N₁.metric x) (N₁.row x) v)))
    rw [px]
    exact ordinary_reprojected_kernel_drift (N₁.metric c) (N₁.positive c (P.inDomain hc))
      (N₁.row x) (N₁.row c) (N₁.onto x (P.inDomain hx.1)) (N₁.onto c (P.inDomain hc)) v
  have hr : row (proj x q.val) - row k = row drift := by
    rw [←delta]; simp only [row,map_sub,Complex.ofReal_sub]; ring
  have hh : hom (proj x q.val) - hom k = hom drift := by
    rw [←delta]; simp only [hom,map_sub,Complex.ofReal_sub]; ring
  have mask : (χ x : ℂ)*row (proj x q.val) = row (proj x q.val) := by
    by_cases src : x ∈ tsupport source
    · rw [(buffer x src).eq_of_nhds]; simp
    · have zero : source x = 0 := image_eq_zero_of_notMem_tsupport src
      simp [row,rows,quarticFoldedSourceRows,zero]
  have kern := P.ordinary_double_kernel_strain_error std j c y hc t q d hd A B a b χ
    l φ wave center wavelength affine (hχ.differentiable (by simp) x)
  change hom (proj x q.val)-carrier x*(χ x : ℂ)*(P.ordinaryKernelAction j c t 2 A B y q+
      Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ))) =
    carrier x * P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ at kern
  have solved : P.ordinaryKernelAction j c t 2 A B y q + Complex.I*2*((sym (a y) q : ℂ)+Complex.I*(sym (b y) q : ℂ)) =
      row (proj x q.val)/2 := solve y q
  rw [solved] at kern
  have masked : carrier x*(χ x : ℂ)*(row (proj x q.val)/2) = carrier x*row (proj x q.val)/2 := by
    calc
      _ = carrier x*((χ x : ℂ)*row (proj x q.val))/2 := by ring
      _ = _ := by rw [mask]
  rw [masked] at kern
  have actual : (strain U : ℂ) + Complex.I*(strain V : ℂ) = carrier x*(row v-row k)+2*hom k := by
    have h := read x hx u w
    change (strain U : ℂ) + Complex.I*(strain V : ℂ) =
      carrier x*((((rows.1 x v-rows.1 x k : ℝ) : ℂ))+Complex.I*((rows.2 x v-rows.2 x k : ℝ) : ℂ))+2*hom k at h
    rw [h]
    dsimp only [row]; push_cast; ring
  rw [actual]
  linear_combination (norm := ring_nf) 2*kern + carrier x*hr - 2*hh

#print axioms exists_priced_placed_quartic_double_residual

/-- The same two placed displacements realize the entire folded physical strain on every material test.
The remaining projection term retains both original differences and its measured cutoff. -/
theorem MaterialHaarRoom.exists_placed_quartic_double_residual
    {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : Host → ∀ k, Set (NativeMarkSource 96 k)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count)
    (std : P.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (c : Model) (hc : c ∈ P.window) (t : body (P.sheet j) (P.arity j))
    {ε : ℝ} (pos : 0 < ε) (sel : Endpoint.SpectralSeparated (P.fieldRatio j c t) ε)
    {floor cap : ℝ} (lower : 0 < floor) (upper : 0 ≤ cap)
    (paid : P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (he : chart ∈ IsManifold.maximalAtlas IM ∞ M)
    (sF : ContMDiff IM 𝓘(ℝ,Target) ∞ F₁) (nonzero : σ₁ ≠ 0)
    {κ : Type*} [DecidableEq κ] {A₀ B₀ C₀ : QuarticWeight n M}
    {pa : WeightCarrierTable A₀} {pb : WeightCarrierTable B₀} {pc : WeightCarrierTable C₀}
    (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
    (kc : LiftedWeightCarriers pc (κ →₀ ℤ))
    (ia : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (A₀.imagField i))
    (ib : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (B₀.imagField i))
    (ic : ∀ i, ContMDiff IM 𝓘(ℝ,Target) ∞ (C₀.imagField i))
    (sa : ∀ i, ContDiffOn ℝ ∞ (pa.phase i) (P.window ∩ chart.target))
    (sb : ∀ i, ContDiffOn ℝ ∞ (pb.phase i) (P.window ∩ chart.target))
    (sc : ∀ i, ContDiffOn ℝ ∞ (pc.phase i) (P.window ∩ chart.target))
    (source : Model → ℝ) (ss : ContDiff ℝ ∞ source) (cs : HasCompactSupport source)
    (sub : tsupport source ⊆ P.window ∩ chart.target)
    (l : κ) (grade : Fin 3) (d : ℝ) (hd : 0 < d) (φ : κ → Model → ℝ) (wave : κ → ℝ)
    (regφ : ContDiffOn ℝ ∞ (φ l) (P.window ∩ chart.target))
    {Z : Set Model} {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {ord : ℕ} :
    let Ω := P.window ∩ chart.target
    let field := P.original j
    let addr := (c,field.offset c + P.samplingRadius • t.val)
    let ξ := field.frequency addr
    let β := field.angular.right addr
    let sym := mixedStressPencil N₁.stress (N₁.row c) ξ
    let label := Finsupp.single l (2 : ℤ)
    let rows := quarticFoldedSourceRows N₁.stress ka kb kc chart chart label grade source
    let carrier := materialIntegerPhase label φ wave
    let G := F₁ ∘ (chart.symm : Model → M)
    let str := fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E qFrame)
    Module.finrank ℝ sym.ker = 2 →
    (∀ z ∈ Ω, N₁.metric z = N₁.metric c) →
    PhysicalSourceRowGeometry N₁.stress σ₁ G N₁.frame str Ω Z ℓ Δ ord cG G₀ R₀ R_B F₀ E₀ →
    ∃ (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model))
      (χ : Model → ℝ) (U V : M → Target),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
      (∀ z ∈ tsupport source, χ =ᶠ[𝓝 z] fun _ ↦ 1) ∧
      ContMDiff IM 𝓘(ℝ,Target) ∞ U ∧ ContMDiff IM 𝓘(ℝ,Target) ∞ V ∧
      tsupport U ⊆ chart.symm '' tsupport χ ∧ tsupport V ⊆ chart.symm '' tsupport χ ∧
      ∀ (y u w center : Model), let x := c+d • y
        x ∈ Ω → wave l = d^2 → (φ l =ᶠ[𝓝 x] fun z ↦ ξ (z-center)) →
        let v := N₁.stress.symm (symmetricSquareProduct Model u w)
        let proj := fun z ↦ metricKernelProjection (N₁.metric z) (N₁.row z)
        let k := proj x v
        let q : (N₁.row c).ker := ⟨proj c k,metricKernelProjection_mem (N₁.metric c)
          (N₁.positive c (P.inDomain hc)) (N₁.row c) (N₁.onto c (P.inDomain hc)) k⟩
        let R₀ := metricRowRightInverse (N₁.metric c) (N₁.row c)
        let drift := (proj x-proj c) (R₀ ((N₁.row x-N₁.row c) k))
        let row := fun v : Vg ↦ (rows.1 x v : ℂ)+Complex.I*(rows.2 x v : ℂ)
        let cov := ordinaryReturnCovectors c d β carrier A B a b
        let hom := fun v : Vg ↦ (homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).1) x v : ℂ) +
          Complex.I*(homogeneousStress N₁.stress G (fun z ↦ χ z • (cov z).2) x v : ℂ)
        let strain := fun f ↦ quarticPacketComponent chart u w (linearStrain (I:=IM) σ₁ F₁ f) x
        (strain U : ℂ)+Complex.I*(strain V : ℂ)-carrier x*row v =
          2*carrier x*P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ +
            carrier x*row drift - 2*hom drift := by
  intro Ω field addr ξ β sym label rows carrier G str rank metric geo
  obtain ⟨_,_,_,chooseRows⟩ := exists_priced_placed_quartic_double_residual
    (n:=n) (M:=M) (Vg:=Vg) (qFrame:=qFrame) floor cap lower upper
  obtain ⟨A,B,a,b,χ,U,V,_,_,price⟩ := chooseRows P j std c hc t pos sel paid he sF nonzero
    ka kb kc ia ib ic sa sb sc source ss cs sub l grade d hd φ wave regφ rank metric geo
  exact ⟨A,B,a,b,χ,U,V,price⟩

end PhysicalPureSymbolExpansion

#print axioms MaterialHaarRoom.projectedOrdinarySymbol_jet
#print axioms ordinaryOffsetOperator_eq
#print axioms MaterialHaarRoom.ordinaryKernelAction_first
#print axioms MaterialHaarRoom.two_column_offset_residual

section PureOrdinarySchwartzPrice

open Module Finset Metric
open scoped LineDeriv

local notation "axisₛ" => (fun i:Fin n↦EuclideanSpace.single i (1:ℝ))

private theorem ordinary_dilatedJet {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g:Model→F) (regular:ContDiff ℝ ∞ g) (c:Model) (d:ℝ) (positive:0≤d) (k:ℕ) (Y:Model):
    ‖iteratedFDeriv ℝ k (fun y↦g (c+d • y)) Y‖=
      d^k*‖iteratedFDeriv ℝ k g (c+d • Y)‖:=by
  let shifted:=fun y:Model↦g (c+y)
  have reg:ContDiff ℝ k shifted:=(regular.of_le (by simp)).comp (contDiff_const.add contDiff_id)
  have scaled:=congrFun (iteratedFDeriv_comp_const_smul d reg) Y
  change ‖iteratedFDeriv ℝ k (fun y↦shifted (d • y)) Y‖=_
  rw [scaled,norm_smul,norm_pow,Real.norm_of_nonneg positive]
  exact congrArg (fun A↦d^k*‖A‖) (iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=g) k c (d • Y))

/-- Differentiating the divided remainders removes one order of Taylor
subtraction. These identities include the zero and first offset derivatives. -/
private theorem ordinary_difference_fderiv {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g:Model→F) (regular:ContDiff ℝ ∞ g) (c:Model) (d:ℝ) (hd:0<d):
    fderiv ℝ (materialFirstDifference d c g)=(fun y↦fderiv ℝ g (c+d • y)) ∧
    fderiv ℝ (materialSecondDifference d c g)=materialFirstDifference d c (fderiv ℝ g) := by
  let scale:=d • ContinuousLinearMap.id ℝ Model
  have affine (y:Model):HasFDerivAt (fun z:Model↦c+d • z) scale y:=
    scale.hasFDerivAt.const_add c
  have deriv (y:Model):HasFDerivAt (fun z↦g (c+d • z)) (d • fderiv ℝ g (c+d • y)) y:=by
    have original:=(regular.differentiable (by simp) (c+d • y)).hasFDerivAt.comp y (affine y)
    have eq : (fderiv ℝ g (c+d • y)).comp scale = d • fderiv ℝ g (c+d • y) := by
      ext v
      simp [scale]
    rw [← eq]
    exact original
  constructor
  · funext y
    have he:=(((deriv y).sub_const (g c)).const_smul d⁻¹).fderiv
    refine he.trans ?_
    rw [smul_smul,inv_mul_cancel₀ hd.ne',one_smul]
  · funext y
    have he:=((((deriv y).sub_const (g c)).sub ((fderiv ℝ g c).hasFDerivAt.const_smul d)).const_smul
      ((d⁻¹)^2)).fderiv
    have scaled:(d⁻¹)^2*d=d⁻¹:=by field_simp
    refine he.trans ?_
    unfold materialFirstDifference
    rw [smul_sub,smul_smul,smul_smul,scaled,smul_sub]

private theorem ordinary_mean_lipschitz {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g:Model→F) (regular:ContDiff ℝ ∞ g) (atZero:g 0=0) (Y:Model) (M₀:ℝ)
    {Z : Set Model} (cv : Convex ℝ Z) (base : 0 ∈ Z) (atY : Y ∈ Z)
    (bound : ∀ z ∈ Z, ‖z‖ ≤ ‖Y‖ → ‖fderiv ℝ g z‖ ≤ M₀) :
    ‖g Y‖ ≤ M₀ * ‖Y‖ := by
  have ha := (cv.inter (convex_closedBall (0:Model) ‖Y‖)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ regular.differentiable (by simp) x)
    (fun z hz ↦ bound z hz.1 (by simpa only [mem_closedBall, dist_zero_right] using hz.2))
    (show (0:Model) ∈ Z ∩ closedBall (0:Model) ‖Y‖ from ⟨base,mem_closedBall_self (norm_nonneg Y)⟩)
    (show Y ∈ Z ∩ closedBall (0:Model) ‖Y‖ from ⟨atY,by simp⟩)
  simpa only [atZero,sub_zero] using ha

/-- The derivative bounds are needed only at offsets inside the convex
observation set. No derivative of an exterior extension is charged. -/
theorem material_divided_difference_prices_on {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g:Model→F) (regular:ContDiff ℝ ∞ g) (c:Model) (b d:ℝ) (hd:0<d) (hb:d≤b)
    (J:ℕ) (K:ℝ) (nn:0≤K) {Z : Set Model} (cv : Convex ℝ Z) (base : 0 ∈ Z) :
    let price:=fun (shift:ℕ) (fee:ℝ)↦∀k≤J,∀z∈Z,
      b^k*‖iteratedFDeriv ℝ (k+shift) g (c+d • z)‖≤fee
    (price 0 K→∀k≤J,∀Y∈Z,‖iteratedFDeriv ℝ k (fun y↦g (c+d • y)) Y‖≤K) ∧
    (price 1 K→∀k≤J,∀Y∈Z,‖iteratedFDeriv ℝ k (materialFirstDifference d c g) Y‖≤K*(1+‖Y‖)) ∧
    (price 2 (K/b)→∀k≤J,∀Y∈Z,‖iteratedFDeriv ℝ k (materialSecondDifference d c g) Y‖≤
      (K/b)*(1+‖Y‖)^2) := by
  intro price
  have bp:0<b:=hd.trans_le hb
  let diff:=materialFirstDifference d c g
  let diff₂:=materialSecondDifference d c g
  have first (g':Model→F) (reg':ContDiff ℝ ∞ g'):ContDiff ℝ ∞ (materialFirstDifference d c g'):=by
    unfold materialFirstDifference
    fun_prop
  have s₂:ContDiff ℝ ∞ diff₂:=by unfold diff₂ materialSecondDifference; fun_prop
  have dr:=ordinary_difference_fderiv g regular c d hd
  have dgSmooth:ContDiff ℝ ∞ (fderiv ℝ g):=regular.fderiv_right (by simp)
  have ddr:=ordinary_difference_fderiv (fderiv ℝ g) dgSmooth c d hd
  have dclip (k:ℕ) (a:ℝ) (ha:0≤a):d^k*a≤b^k*a:=by gcongr
  have smoothGrad:ContDiff ℝ ∞ (materialFirstDifference d c (fderiv ℝ g)):=by
    unfold materialFirstDifference
    fun_prop
  refine ⟨?_,?_,?_⟩
  · intro pay k hk Y atY
    rw [ordinary_dilatedJet g regular c d hd.le]
    exact (dclip k _ (norm_nonneg _)).trans (by simpa using pay k hk Y atY)
  · intro pay k hk Y atY
    rcases k with _|k
    · rw [norm_iteratedFDeriv_zero]
      have grad (z : Model) (hz : z ∈ Z) : ‖fderiv ℝ diff z‖≤K:=by
        rw [show fderiv ℝ diff=fderiv ℝ (materialFirstDifference d c g) from rfl,dr.1]
        have p₀ : ‖iteratedFDeriv ℝ 1 g (c+d • z)‖ ≤ K := by
          simpa only [pow_zero,one_mul] using pay 0 (Nat.zero_le _) z hz
        rw [norm_iteratedFDeriv_one] at p₀
        exact p₀
      have m:=ordinary_mean_lipschitz diff (first g regular) (by simp [diff,materialFirstDifference]) Y K cv base atY
        (fun z hz _ ↦ grad z hz)
      exact m.trans (by nlinarith only [nn])
    · rw [←norm_iteratedFDeriv_fderiv,dr.1,ordinary_dilatedJet (fderiv ℝ g) dgSmooth c d hd.le,
          norm_iteratedFDeriv_fderiv]
      exact ((dclip k _ (norm_nonneg _)).trans (pay k (by omega) Y atY)).trans
        (by nlinarith only [mul_nonneg nn (norm_nonneg Y)])
  · intro pay k hk Y atY
    let R:=K/b
    have nr:0≤R:=div_nonneg nn bp.le
    have hess (z : Model) (hz : z ∈ Z) : ‖fderiv ℝ (fderiv ℝ g) (c+d • z)‖≤R:=by
      rw [←norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      simpa only [zero_add,pow_zero,one_mul] using pay 0 (Nat.zero_le _) z hz
    have grad (z : Model) (hz : z ∈ Z) : ‖fderiv ℝ diff₂ z‖≤R*‖z‖:=by
      rw [show fderiv ℝ diff₂=fderiv ℝ (materialSecondDifference d c g) from rfl,dr.2]
      exact ordinary_mean_lipschitz _ smoothGrad (by simp [materialFirstDifference])
        z R cv base hz (fun u hu _ ↦ by rw [ddr.1]; exact hess u hu)
    rcases k with _|k
    · rw [norm_iteratedFDeriv_zero]
      have bound:=ordinary_mean_lipschitz diff₂ s₂ (by simp [diff₂,materialSecondDifference]) Y
        (R*‖Y‖) cv base atY (fun z hz hnorm ↦ (grad z hz).trans (mul_le_mul_of_nonneg_left hnorm nr))
      exact bound.trans (by nlinarith only [nr,mul_nonneg nr (norm_nonneg Y)])
    · rcases k with _|k
      · rw [norm_iteratedFDeriv_one]
        exact (grad Y atY).trans (by nlinarith only [nr,mul_nonneg nr (norm_nonneg Y),mul_nonneg nr (sq_nonneg ‖Y‖)])
      · rw [←norm_iteratedFDeriv_fderiv,dr.2,←norm_iteratedFDeriv_fderiv,ddr.1,
          ordinary_dilatedJet (fderiv ℝ (fderiv ℝ g)) (dgSmooth.fderiv_right (by simp)) c d hd.le,
          norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
        exact ((dclip k _ (norm_nonneg _)).trans (pay k (by omega) Y atY)).trans
          (by nlinarith only [mul_nonneg nr (norm_nonneg Y),mul_nonneg nr (sq_nonneg ‖Y‖)])

/-- A global chart coefficient and its first and second divided differences
at the physical envelope scale. The cost includes exactly the original order
of subtraction and the resulting polynomial growth in the offset. -/
theorem material_divided_difference_prices {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g:Model→F) (regular:ContDiff ℝ ∞ g) (c:Model) (b d:ℝ) (hd:0<d) (hb:d≤b)
    (J:ℕ) (K:ℝ) (nn:0≤K) :
    let price:=fun (shift:ℕ) (fee:ℝ)↦∀k≤J,∀x:Model,
      b^k*‖iteratedFDeriv ℝ (k+shift) g x‖≤fee
    (price 0 K→∀k≤J,∀Y,‖iteratedFDeriv ℝ k (fun y↦g (c+d • y)) Y‖≤K) ∧
    (price 1 K→∀k≤J,∀Y,‖iteratedFDeriv ℝ k (materialFirstDifference d c g) Y‖≤K*(1+‖Y‖)) ∧
    (price 2 (K/b)→∀k≤J,∀Y,‖iteratedFDeriv ℝ k (materialSecondDifference d c g) Y‖≤
      (K/b)*(1+‖Y‖)^2) := by
  intro price
  have localPrice := material_divided_difference_prices_on g regular c b d hd hb J K nn
    (convex_univ : Convex ℝ (univ : Set Model)) (mem_univ 0)
  refine ⟨?_,?_,?_⟩
  · intro h k hk Y
    exact localPrice.1 (fun a ha z _ ↦ h a ha _) k hk Y (mem_univ Y)
  · intro h k hk Y
    exact localPrice.2.1 (fun a ha z _ ↦ h a ha _) k hk Y (mem_univ Y)
  · intro h k hk Y
    exact localPrice.2.2 (fun a ha z _ ↦ h a ha _) k hk Y (mem_univ Y)


/-- The finite Schwartz rectangle used by one application of the offset
remainder. The extra two weight orders pay the quadratic Taylor growth.
The extra derivative pays the original first-order transport. -/
def ordinarySchwartzRectangle (n J:ℕ) (f:SchwartzMap (E n) ℂ):ℝ :=
  2^(J+2)*((Finset.Iic (J+2,J+1)).sup (schwartzSeminormFamily ℂ (E n) ℂ)) f

private theorem ordinary_rectangle_read (J:ℕ) (f:SchwartzMap Model ℂ) (Y:Model)
    {k s:ℕ} (hk:k≤J) (hs:s≤J):
    (1+‖Y‖)^(k+2)*‖iteratedFDeriv ℝ s (f:Model→ℂ) Y‖≤ordinarySchwartzRectangle n J f ∧
    ∀v:Model,‖v‖≤1→(1+‖Y‖)^(k+2)*‖iteratedFDeriv ℝ s
      (fun y↦fderiv ℝ (f:Model→ℂ) y v) Y‖≤ordinarySchwartzRectangle n J f := by
  have cost (a:ℕ) (ha:a≤J+1): (1+‖Y‖)^(k+2)*‖iteratedFDeriv ℝ a (f:Model→ℂ) Y‖≤
      ordinarySchwartzRectangle n J f :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(J+2,J+1)) (by omega) ha f Y
  refine ⟨cost s (by omega),?_⟩
  intro v hv
  have h:=norm_iteratedFDeriv_clm_apply_const (𝕜:=ℝ) (c:=v) (n:=s)
    (x:=Y) (N:=∞) ((f.smooth'.fderiv_right (m:=∞) (by simp)).contDiffAt) (by simp)
  rw [norm_iteratedFDeriv_fderiv] at h
  exact (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_of_le_one_left (norm_nonneg _) hv)) (by positivity)).trans (cost (s+1) (by omega))

private theorem ordinary_product_rectangle (g h:Model→ℂ) (sg:ContDiff ℝ ∞ g) (sh:ContDiff ℝ ∞ h)
    (Y:Model) (k j P:ℕ) (K F₀:ℝ) (hK:0≤K)
    (gjet:∀i≤j,‖iteratedFDeriv ℝ i g Y‖≤K*(1+‖Y‖)^P)
    (hjet:∀s≤j,(1+‖Y‖)^(k+P)*‖iteratedFDeriv ℝ s h Y‖≤F₀):
    (1+‖Y‖)^k*‖iteratedFDeriv ℝ j (fun y↦g y*h y) Y‖≤(2:ℝ)^j*K*F₀ := by
  let W:=1+‖Y‖
  have pw:0≤W:=by dsimp [W];positivity
  have term (i:ℕ) (hi:i<j+1):
      W^k*((j.choose i:ℝ)*‖iteratedFDeriv ℝ i g Y‖*‖iteratedFDeriv ℝ (j-i) h Y‖)
        ≤(j.choose i:ℝ)*(K*F₀) := by
    calc
      _ ≤ W^k*((j.choose i:ℝ)*(K*W^P)*‖iteratedFDeriv ℝ (j-i) h Y‖) := by
        gcongr
        exact gjet i (by omega)
      _ = (j.choose i:ℝ)*K*(W^(k+P)*‖iteratedFDeriv ℝ (j-i) h Y‖) := by rw [pow_add];ring
      _ ≤ (j.choose i:ℝ)*K*F₀ := mul_le_mul_of_nonneg_left (hjet _ (Nat.sub_le ..)) (by positivity)
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le (𝕜:=ℝ) sg sh Y (n:=j) (by simp))
    (pow_nonneg pw k)).trans
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑i∈Finset.range (j+1),(j.choose i:ℝ)*(K*F₀) := Finset.sum_le_sum (fun i hi↦term i (Finset.mem_range.mp hi))
    _ = ((∑i∈Finset.range (j+1),j.choose i:ℕ):ℝ)*(K*F₀) := by push_cast;rw [Finset.sum_mul]
    _ = _ := by rw [Nat.sum_range_choose];push_cast;ring

/-- The same rectangle controls first order rows for every axis and input. -/
theorem ordinary_weighted_first_order_slots (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : SchwartzMap Model ℂ, ∀ r ≤ J, ∀ l ∈ Finset.range (J+2), ∀ i : Fin n,
        let cost := C * ((Finset.Iic (J+1,J+2)).sup (schwartzSeminormFamily ℂ Model ℂ)) f
        SchwartzMap.seminorm ℂ r l (∂_{axisₛ i} f) ≤ cost ∧
        SchwartzMap.seminorm ℂ r l
          (SchwartzMap.smulLeftCLM ℂ (fun y : Model ↦ (y i : ℂ)) f) ≤ cost := by
  refine ⟨(2:ℝ)^(J+1)*(2:ℝ)^(J+1), by positivity, ?_⟩
  intro f r hr l hl i cost
  have hl' : l < J+2 := Finset.mem_range.mp hl
  let F := (2:ℝ)^(J+1) * ((Finset.Iic (J+1,J+2)).sup (schwartzSeminormFamily ℂ Model ℂ)) f
  have equal : cost = (2:ℝ)^(J+1)*F := mul_assoc _ _ _
  have nn : 0 ≤ F := mul_nonneg (by positivity) (apply_nonneg _ _)
  have fc : F ≤ cost := by
    rw [equal]
    exact le_mul_of_one_le_left nn (one_le_pow₀ (by norm_num))
  have read (Y : Model) (a b : ℕ) (ha : a ≤ J+1) (hb : b ≤ J+2) :
      (1+‖Y‖)^a * ‖iteratedFDeriv ℝ b (f : Model → ℂ) Y‖ ≤ F :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(J+1,J+2)) ha hb f Y
  have weight (Y : Model) : ‖Y‖^r ≤ (1+‖Y‖)^r :=
    pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _
  constructor
  · apply SchwartzMap.seminorm_le_bound ℂ r l _ (nn.trans fc)
    intro Y
    have h := norm_iteratedFDeriv_clm_apply_const (𝕜:=ℝ) (c:=axisₛ i)
      (n:=l) (x:=Y) (N:=∞) ((f.smooth'.fderiv_right (m:=∞) (by simp)).contDiffAt) (by simp)
    rw [norm_iteratedFDeriv_fderiv] at h
    have hi : ‖axisₛ i‖ ≤ 1 := by simp [EuclideanSpace.single,PiLp.norm_single]
    exact (mul_le_mul (weight Y)
      (h.trans (mul_le_of_le_one_left (norm_nonneg _) hi))
      (norm_nonneg _) (by positivity)).trans
      ((read Y r (l+1) (by omega) (by omega)).trans fc)
  · let g : Model →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
    have val (Y : Model) : ‖g Y‖ ≤ ‖Y‖ := by
      change ‖(Y i : ℂ)‖ ≤ ‖Y‖
      rw [Complex.norm_real]
      exact PiLp.norm_apply_le Y i
    have ng : ‖g‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound g zero_le_one
      (fun Y ↦ by rw [one_mul]; exact val Y)
    apply SchwartzMap.seminorm_le_bound ℂ r l _ (nn.trans fc)
    intro Y
    have jets (a : ℕ) (_ : a ≤ l) :
        ‖iteratedFDeriv ℝ a (g : Model → ℂ) Y‖ ≤ 1*(1+‖Y‖)^1 := by
      rw [one_mul, pow_one]
      rcases a with _|a
      · rw [norm_iteratedFDeriv_zero]
        exact (val Y).trans (le_add_of_nonneg_left zero_le_one)
      rcases a with _|a
      · rw [norm_iteratedFDeriv_one,g.fderiv]
        exact ng.trans (le_add_of_nonneg_right (norm_nonneg _))
      have fixed : fderiv ℝ (g : Model → ℂ) = fun _ ↦ g := funext fun _ ↦ g.fderiv
      rw [← norm_iteratedFDeriv_fderiv,fixed,iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
      positivity
    have temp : (fun y : Model ↦ (y i : ℂ)).HasTemperateGrowth := g.hasTemperateGrowth
    rw [SchwartzMap.smulLeftCLM_apply temp]
    change ‖Y‖^r * ‖iteratedFDeriv ℝ l (fun y : Model ↦ g y * f y) Y‖ ≤ cost
    have product := ordinary_product_rectangle g f g.contDiff f.smooth' Y r l 1 1 F
      zero_le_one jets (fun s hs ↦ read Y (r+1) s (by omega) (by omega))
    rw [mul_one] at product
    rw [equal]
    exact (mul_le_mul_of_nonneg_right (weight Y) (norm_nonneg _)).trans
      (product.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show l ≤ J+1 by omega)) nn))

#print axioms ordinary_weighted_first_order_slots

/-- All entries in the finite input price refer to the coefficient or its
indicated derivative. The constant and first derivative at the packet center
are already included in the principal and first-order rows. -/
def OrdinaryOffsetCoefficientPrice (b:ℝ) (J:ℕ) (K:ℝ)
    (A:Model→ℂ) (dir:Fin n→Model→ℂ) (Γ:Model→ℂ) : Prop :=
  (∀k≤J,∀x:Model,b^k*‖iteratedFDeriv ℝ (k+2) A x‖≤K/b) ∧
  (∀i,∀k≤J,∀x:Model,b^k*‖iteratedFDeriv ℝ (k+1) (dir i) x‖≤K) ∧
  (∀k≤J,∀x:Model,b^k*‖iteratedFDeriv ℝ k Γ x‖≤K/b)

/-- Bounds on the actual affine image of the offset domain. -/
def OrdinaryOffsetCoefficientPriceOn (c:Model) (d:ℝ) (Z:Set Model) (b:ℝ) (J:ℕ) (K:ℝ)
    (A:Model→ℂ) (dir:Fin n→Model→ℂ) (Γ:Model→ℂ) : Prop :=
  (∀k≤J,∀z∈Z,b^k*‖iteratedFDeriv ℝ (k+2) A (c+d • z)‖≤K/b) ∧
  (∀i,∀k≤J,∀z∈Z,b^k*‖iteratedFDeriv ℝ (k+1) (dir i) (c+d • z)‖≤K) ∧
  (∀k≤J,∀z∈Z,b^k*‖iteratedFDeriv ℝ k Γ (c+d • z)‖≤K/b)

/-- The finite Hermite bound on a convex offset domain. -/
theorem ordinaryOffsetRemainder_rectangle_on (c:Model) (d b m:ℝ) (hd:0<d) (hb:d≤b) (h₁:b≤1)
    (J:ℕ) (K:ℝ) (hK:0≤K) (A:Model→ℂ) (dir:Fin n→Model→ℂ) (Γ:Model→ℂ)
    (sa:ContDiff ℝ ∞ A) (sd:∀i,ContDiff ℝ ∞ (dir i)) (sg:ContDiff ℝ ∞ Γ)
    {Z : Set Model} (cv : Convex ℝ Z) (base : 0 ∈ Z)
    (price:OrdinaryOffsetCoefficientPriceOn c d Z b J K A dir Γ) (f:SchwartzMap Model ℂ)
    {k j:ℕ} (hk:k≤J) (hj:j≤J) (Y:Model) (atY : Y ∈ Z) :
    (1+‖Y‖)^k*‖iteratedFDeriv ℝ j (ordinaryOffsetRemainder d m c A dir Γ f) Y‖≤
      (d/b)*((n+2:ℕ):ℝ)*(1+|m|)*(2:ℝ)^j*K*ordinarySchwartzRectangle n J f := by
  classical
  let Index:=Unit⊕(Fin n⊕Unit)
  let g:Index→Model→ℂ:=Sum.elim
    (fun _ y↦(Complex.I*(m:ℂ))*materialSecondDifference d c A y)
    (Sum.elim (fun i↦materialFirstDifference d c (dir i)) (fun _ y↦Γ (c+d • y)))
  let h:Index→Model→ℂ:=Sum.elim (fun _↦(f:Model→ℂ))
    (Sum.elim (fun i y↦fderiv ℝ (f:Model→ℂ) y (axisₛ i)) (fun _↦(f:Model→ℂ)))
  let W:=1+‖Y‖
  let C:=(1+|m|)*(K/b)
  have bp:=hd.trans_le hb
  have nkb:0≤K/b:=div_nonneg hK bp.le
  have kbc:K/b≤C:=le_mul_of_one_le_left nkb (by linarith [abs_nonneg m])
  have kc:K≤C:=((le_div_iff₀ bp).2 (mul_le_of_le_one_right hK h₁)).trans kbc
  have wn:0≤W:=by dsimp [W];positivity
  have wone:1≤W:=by dsimp [W];linarith [norm_nonneg Y]
  have w₂:W≤W^2:=by nlinarith only [wone,sq_nonneg (W-1)]
  have product (a:Index):ContDiff ℝ ∞ (g a) ∧ ContDiff ℝ ∞ (h a) := by
    rcases a with u|i
    · dsimp only [g,h,Sum.elim,materialSecondDifference];exact ⟨by fun_prop, f.smooth'⟩
    · rcases i with i|u
      · dsimp only [g,h,Sum.elim]
        exact ⟨by unfold materialFirstDifference; fun_prop,(f.smooth'.fderiv_right (by simp)).clm_apply contDiff_const⟩
      · exact ⟨sg.comp (contDiff_const.add (contDiff_id.const_smul d)),f.smooth'⟩
  have gp (a:Index) (i:ℕ) (hi:i≤j):‖iteratedFDeriv ℝ i (g a) Y‖≤C*W^2 := by
    have ij:=hi.trans hj
    rcases a with u|s
    · let L:=materialSecondDifference d c A
      change ‖iteratedFDeriv ℝ i (fun y↦(Complex.I*(m:ℂ))*L y) Y‖≤_
      have ls:ContDiff ℝ ∞ L:=by unfold L materialSecondDifference; fun_prop
      change ‖iteratedFDeriv ℝ i (fun y↦(Complex.I*(m:ℂ)) • L y) Y‖≤_
      rw [iteratedFDeriv_const_smul_apply' (ls.contDiffAt.of_le (by simp)),norm_smul,norm_mul,
        Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      have raw:‖iteratedFDeriv ℝ i L Y‖≤(K/b)*W^2:=
        (material_divided_difference_prices_on A sa c b d hd hb J K hK cv base).2.2 price.1 i ij Y atY
      calc
        _ ≤ |m| * ((K/b)*W^2):=mul_le_mul_of_nonneg_left raw (abs_nonneg _)
        _ ≤ C*W^2:=by dsimp [C];nlinarith only [mul_nonneg nkb (sq_nonneg W)]
    · rcases s with a|u
      · have first:=(material_divided_difference_prices_on (dir a) (sd a) c b d hd hb J K hK cv base).2.1
          (price.2.1 a) i ij Y atY
        exact first.trans (mul_le_mul kc w₂ wn (nkb.trans kbc))
      · have transport:=(material_divided_difference_prices_on Γ sg c b d hd hb J (K/b) nkb cv base).1
          (by simpa using price.2.2) i ij Y atY
        exact transport.trans (kbc.trans (le_mul_of_one_le_right (nkb.trans kbc) (wone.trans w₂)))
  have hp (a:Index) (s:ℕ) (hs:s≤j): W^(k+2)*‖iteratedFDeriv ℝ s (h a) Y‖≤ordinarySchwartzRectangle n J f := by
    have both:=ordinary_rectangle_read J f Y hk (hs.trans hj)
    rcases a with u|(i|u)
    · exact both.1
    · exact both.2 (axisₛ i) (by simp [EuclideanSpace.single,PiLp.norm_single])
    · exact both.1
  have terms (a:Index): W^k*‖iteratedFDeriv ℝ j (fun y↦g a y*h a y) Y‖≤
      (2:ℝ)^j*C*ordinarySchwartzRectangle n J f :=
    ordinary_product_rectangle _ _ (product a).1 (product a).2 Y k j 2 C _
      (nkb.trans kbc) (gp a) (hp a)
  let total:=fun y↦∑a:Index,g a y*h a y
  have regular:ContDiff ℝ ∞ total := ContDiff.sum (s:=Finset.univ) (fun i _↦(product i).1.mul (product i).2)
  have eq:ordinaryOffsetRemainder d m c A dir Γ f=fun y↦d • total y := by
    funext y
    simp [ordinaryOffsetRemainder,total,Index,Fintype.sum_sum_type,g,h,Complex.real_smul,add_assoc,mul_add]
  rw [eq,iteratedFDeriv_const_smul_apply' (regular.contDiffAt.of_le (by simp)),norm_smul,Real.norm_of_nonneg hd.le]
  have sumj:iteratedFDeriv ℝ j total Y=∑a:Index,iteratedFDeriv ℝ j (fun y↦g a y*h a y) Y:=by
    exact iteratedFDeriv_fun_sum_apply (fun a _↦((product a).1.mul (product a).2).contDiffAt.of_le (by simp))
  rw [sumj]
  calc
    _ ≤ d*(W^k*∑a:Index,‖iteratedFDeriv ℝ j (fun y↦g a y*h a y) Y‖) := by
      rw [mul_left_comm];exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg wn k)) hd.le
    _ ≤ d*∑a:Index,(2:ℝ)^j*C*ordinarySchwartzRectangle n J f := by
      rw [Finset.mul_sum];exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _↦terms a)) hd.le
    _ = _ := by simp [Index,C,Fintype.card_sum] <;> ring

/-- A full finite rectangle for the exact remainder, with the small factor
d/b outside its price and no derivatives of an inverse oscillator. -/
theorem ordinaryOffsetRemainder_rectangle (c:Model) (d b m:ℝ) (hd:0<d) (hb:d≤b) (h₁:b≤1)
    (J:ℕ) (K:ℝ) (hK:0≤K) (A:Model→ℂ) (dir:Fin n→Model→ℂ) (Γ:Model→ℂ)
    (sa:ContDiff ℝ ∞ A) (sd:∀i,ContDiff ℝ ∞ (dir i)) (sg:ContDiff ℝ ∞ Γ)
    (price:OrdinaryOffsetCoefficientPrice b J K A dir Γ) (f:SchwartzMap Model ℂ)
    {k j:ℕ} (hk:k≤J) (hj:j≤J) (Y:Model):
    (1+‖Y‖)^k*‖iteratedFDeriv ℝ j (ordinaryOffsetRemainder d m c A dir Γ f) Y‖≤
      (d/b)*((n+2:ℕ):ℝ)*(1+|m|)*(2:ℝ)^j*K*ordinarySchwartzRectangle n J f := by
  refine ordinaryOffsetRemainder_rectangle_on c d b m hd hb h₁ J K hK A dir Γ sa sd sg
    (convex_univ : Convex ℝ (univ : Set Model)) (mem_univ 0) ?_ f hk hj Y (mem_univ Y)
  exact ⟨fun k h z _ ↦ price.1 k h _, fun i k h z _ ↦ price.2.1 i k h _,
    fun k h z _ ↦ price.2.2 k h _⟩

/-- Only the germ on the material window is used. A smooth cutoff can be
chosen outside the compact image without changing any derivative in the bill. -/
theorem ordinaryOffsetRemainder_local_rectangle (c : Model) (d b m : ℝ) (hd : 0<d) (hb : d≤b)
    (h₁ : b≤1) (J : ℕ) (K : ℝ) (hK : 0≤K) (A : Model → ℂ)
    (dir : Fin n → Model → ℂ) (Γ : Model → ℂ)
    {Ω Z : Set Model} (op : IsOpen Ω) (cv : Convex ℝ Z) (compact : IsCompact Z)
    (base : 0 ∈ Z) (inside : MapsTo (fun z ↦ c+d • z) Z Ω)
    (sa : ContDiffOn ℝ ∞ A Ω) (sd : ∀ i, ContDiffOn ℝ ∞ (dir i) Ω) (sg : ContDiffOn ℝ ∞ Γ Ω)
    (price : OrdinaryOffsetCoefficientPriceOn c d Z b J K A dir Γ) (f : SchwartzMap Model ℂ)
    {k j : ℕ} (hk : k≤J) (hj : j≤J) (Y : Model) (atY : Y ∈ Z) :
    (1+‖Y‖)^k*‖iteratedFDeriv ℝ j (ordinaryOffsetRemainder d m c A dir Γ f) Y‖ ≤
      (d/b)*((n+2:ℕ):ℝ)*(1+|m|)*(2:ℝ)^j*K*ordinarySchwartzRectangle n J f := by
  let x := fun z : Model ↦ c+d • z
  have cx : Continuous x := by unfold x; fun_prop
  obtain ⟨χ,Eχ,regularχ,_,insideχ,_,openχ,includeχ,oneχ⟩ :=
    CriticalEmbedding.Convergence.Smoothing.exists_buffer_cutoff
      (compact.image cx) op (show x '' Z ⊆ Ω from image_subset_iff.mpr inside)
  let extend := fun (g : Model → ℂ) (u : Model) ↦ χ u • g u
  have smooth (g : Model → ℂ) (hg : ContDiffOn ℝ ∞ g Ω) : ContDiff ℝ ∞ (extend g) := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hit : u ∈ tsupport χ
    · exact regularχ.contDiffAt.smul (hg.contDiffAt (op.mem_nhds (insideχ hit)))
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hit] with z hz
      simp only [extend, image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have same (g : Model → ℂ) (z : Model) (hz : z ∈ Z) : extend g =ᶠ[𝓝 (x z)] g := by
    filter_upwards [openχ.mem_nhds (includeχ (mem_image_of_mem x hz))] with u hu
    simp only [extend,oneχ hu,one_smul]
  have derivative (g : Model → ℂ) (z : Model) (hz : z ∈ Z) (a : ℕ) :
      iteratedFDeriv ℝ a (extend g) (c+d • z) = iteratedFDeriv ℝ a g (c+d • z) :=
    ((same g z hz).iteratedFDeriv ℝ a).eq_of_nhds
  have paid : OrdinaryOffsetCoefficientPriceOn c d Z b J K (extend A) (fun i ↦ extend (dir i)) (extend Γ) := by
    refine ⟨?_,?_,?_⟩
    · intro a ha z hz
      rw [derivative A z hz]
      exact price.1 a ha z hz
    · intro i a ha z hz
      rw [derivative (dir i) z hz]
      exact price.2.1 i a ha z hz
    · intro a ha z hz
      rw [derivative Γ z hz]
      exact price.2.2 a ha z hz
  have center (g : Model → ℂ) : extend g =ᶠ[𝓝 c] g := by
    simpa only [x, smul_zero, add_zero] using same g 0 base
  have germ : ordinaryOffsetRemainder d m c (extend A) (fun i ↦ extend (dir i)) (extend Γ) f =ᶠ[𝓝 Y]
      ordinaryOffsetRemainder d m c A dir Γ f := by
    filter_upwards [cx.continuousAt (openχ.mem_nhds (includeχ (mem_image_of_mem x atY)))] with z hz
    have val (g : Model → ℂ) : extend g (c+d • z) = g (c+d • z) := by
      change χ (x z) • g (x z) = g (x z)
      rw [oneχ hz,one_smul]
    simp only [ordinaryOffsetRemainder,materialFirstDifference,materialSecondDifference,
      val,(center A).eq_of_nhds,(center A).fderiv_eq,fun i ↦ (center (dir i)).eq_of_nhds]
  rw [← (germ.iteratedFDeriv ℝ j).eq_of_nhds]
  exact ordinaryOffsetRemainder_rectangle_on c d b m hd hb h₁ J K hK _ _ _
    (smooth A sa) (fun i ↦ smooth (dir i) (sd i)) (smooth Γ sg) cv base paid f hk hj Y atY

#print axioms ordinaryOffsetRemainder_local_rectangle


open CriticalEmbedding.Convergence in
/-- A fixed stress row of the offset remainder at every derivative order
needed by the product with the cutoff and the moving stress coordinate. -/
theorem ordinaryOffsetRemainder_local_jet (c : Model) (d b m : ℝ) (hd : 0 < d)
    (hb : d ≤ b) (h₁ : b ≤ 1) (J : ℕ) (K : ℝ) (hK : 0 ≤ K) (A : Model → ℂ)
    (dir : Fin n → Model → ℂ) (Γ : Model → ℂ) {Ω U Z : Set Model} (op : IsOpen Ω)
    (cv : Convex ℝ Z) (compact : IsCompact Z) (base : 0 ∈ Z) (inside : Z ⊆ U)
    (maps : MapsTo (fun z ↦ c+d • z) U Ω)
    (sa : ContDiffOn ℝ ∞ A Ω) (sd : ∀ i, ContDiffOn ℝ ∞ (dir i) Ω) (sg : ContDiffOn ℝ ∞ Γ Ω)
    (price : OrdinaryOffsetCoefficientPriceOn c d Z b J K A dir Γ) (f : SchwartzMap Model ℂ)
    (width : {v : ℝ // 0 < v}) (small : (width:ℝ) ≤ 1) :
    ForcingJet J width U Z (ordinaryOffsetRemainder d m c A dir Γ f)
      ((d/b)*((n+2:ℕ):ℝ)*(1+|m|)*(2:ℝ)^J*K*ordinarySchwartzRectangle n J f) := by
  have diff : ContDiffOn ℝ ∞ (fun z : Model ↦ c+d • z) U :=
    (contDiff_const.add (contDiff_id.const_smul d)).contDiffOn
  have first (i : Fin n) : ContDiffOn ℝ ∞ (materialFirstDifference d c (dir i)) U :=
    contDiffOn_const.smul (((sd i).comp diff maps).sub contDiffOn_const)
  have second : ContDiffOn ℝ ∞ (materialSecondDifference d c A) U :=
    contDiffOn_const.smul (((sa.comp diff maps).sub contDiffOn_const).sub
      (contDiffOn_const.smul (fderiv ℝ A c).contDiff.contDiffOn))
  have reg : ContDiffOn ℝ ∞ (ordinaryOffsetRemainder d m c A dir Γ f) U := by
    unfold ordinaryOffsetRemainder
    refine contDiffOn_const.mul (((((contDiffOn_const.mul second).mul f.smooth'.contDiffOn).add
      ?_)).add ((sg.comp diff maps).mul f.smooth'.contDiffOn))
    exact ContDiffOn.sum (s:=Finset.univ) fun i _ ↦ (first i).mul
      (((f.smooth'.fderiv_right (by simp)).clm_apply contDiff_const).contDiffOn)
  have bp := hd.trans_le hb
  have nn : 0 ≤ ordinarySchwartzRectangle n J f :=
    le_trans (by positivity) (ordinary_rectangle_read J f (0:Model) (Nat.zero_le J) (Nat.zero_le J)).1
  refine ⟨reg, reg.of_le (by simp), by positivity, ?_⟩
  intro j hj Y hY
  have raw := ordinaryOffsetRemainder_local_rectangle c d b m hd hb h₁ J K hK A dir Γ
    op cv compact base (fun _ hz ↦ maps (inside hz)) sa sd sg price f (Nat.zero_le J) hj Y hY
  rw [pow_zero,one_mul] at raw
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ width.property.le small)).trans
  exact raw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj)
      (by positivity)) hK) nn)

#print axioms ordinaryOffsetRemainder_local_jet

end PureOrdinarySchwartzPrice

section DoubleKernelEstimates

open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport

private theorem ordinary_complex_factor_jet {J : ℕ} {width : {s : ℝ // 0 < s}}
    {U Z : Set Model} (op : IsOpen U) (inside : Z ⊆ U)
    (z : ℂ) {f : Model → ℂ} {C : ℝ} (paid : ForcingJet J width U Z f C) :
    ForcingJet J width U Z (fun y ↦ z * f y) (‖z‖ * C) := by
  let L := ContinuousLinearMap.mul ℝ ℂ z
  have bound : ‖L‖ ≤ ‖z‖ :=
    ((ContinuousLinearMap.mul ℝ ℂ).le_opNorm z).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_mul_le ℝ ℂ))
  exact (ForcingJet.linear op inside L paid).increase (mul_le_mul_of_nonneg_right bound paid.budget.2.1)

private theorem ordinary_complex_product_jet {J : ℕ} {width : {s : ℝ // 0 < s}}
    {U Z : Set Model} (op : IsOpen U) (inside : Z ⊆ U)
    {f g : Model → ℂ} {C D₀ : ℝ} (hf : ForcingJet J width U Z f C) (hg : ForcingJet J width U Z g D₀) :
    ForcingJet J width U Z (fun y ↦ f y * g y) ((2:ℝ)^J * C * D₀) :=
  ForcingJet.bilinear op inside (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) hf hg

private theorem ordinary_complex_schwartz_jet (J : ℕ) (width : {s : ℝ // 0 < s})
    (small : (width:ℝ) ≤ 1) (U Z : Set Model) (f : SchwartzMap Model ℂ) :
    ForcingJet J width U Z f (ordinarySchwartzRectangle n J f) := by
  have each (j : ℕ) (hj : j ≤ J) (y : Model) :
      ‖iteratedFDeriv ℝ j (f : Model → ℂ) y‖ ≤ ordinarySchwartzRectangle n J f := by
    have one : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one)).trans
      (ordinary_rectangle_read J f y (Nat.zero_le J) hj).1
  refine ⟨f.smooth'.contDiffOn,f.smooth'.contDiffOn.of_le (by simp),
    (norm_nonneg _).trans (each 0 (Nat.zero_le J) 0),?_⟩
  intro j hj y _
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ width.property.le small)).trans (each j hj y)

/-- Price all four profiles on a fixed test. The directional coefficient
bounds are taken only on the selected convex offset set. The complementary
projection term uses the cut drift directly and carries no inverse width. -/
theorem MaterialHaarRoom.ordinaryDoubleKernelRemainder_fixed_jet
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count) (c : Model)
    (t : body (P.sheet j) (P.arity j)) (q : (N₁.row c).ker) (d scale : ℝ)
    (hd : 0 < d) (fit : d ≤ scale) (narrow : scale ≤ 1)
    (A B : SchwartzMap Model ℂ) (a b : SchwartzMap Model (StrongDual ℝ Model)) (χ : Model → ℝ)
    (J : ℕ) (width : {s : ℝ // 0 < s}) (small : (width:ℝ) ≤ 1)
    {Ω U Z : Set Model} (op : IsOpen Ω) (ou : IsOpen U) (cv : Convex ℝ Z)
    (compact : IsCompact Z) (base : 0 ∈ Z) (inside : Z ⊆ U) (maps : MapsTo (fun z ↦ c+d • z) U Ω)
    (K Cχ Ccut Cdrift Chom Cgrad : ℝ) (hK : 0 ≤ K) :
    let x := fun y : Model ↦ c+d • y
    let field := P.original j
    let pt := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency pt
    let β := field.angular.right pt
    let test := fun y ↦ metricKernelProjection (N₁.metric (x y)) (N₁.row (x y)) q.val
    let mask := fun y ↦ (χ (x y) : ℂ)
    let cut := fun (s : ℝ) y ↦ (mixedStressCovector N₁.stress (fderiv ℝ χ (x y)) (β 0) (test y) : ℂ) +
      Complex.I*(s : ℂ)*(mixedStressCovector N₁.stress (fderiv ℝ χ (x y)) (β 1) (test y) : ℂ)
    let drift := fun (h : SchwartzMap Model (StrongDual ℝ Model)) y ↦
      mask y * (mixedStressCovector N₁.stress ξ (h y) (test y-q.val) : ℂ)
    let hom := fun (h : SchwartzMap Model (StrongDual ℝ Model)) y ↦
      let e := fun u ↦ (InnerProductSpace.toDual ℝ Model).symm (h (d⁻¹ • (u-c)))
      (homogeneousStress N₁.stress (F₁ ∘ (chart.symm : Model → M)) e (x y) (test y) : ℂ)
    let grad := fun (h : SchwartzMap Model (StrongDual ℝ Model)) y ↦
      (mixedStressCovector N₁.stress (fderiv ℝ χ (x y)) (h y) (test y) : ℂ)
    let err := fun f ↦ (d/scale)*((n+2:ℕ):ℝ)*(1+|(2:ℝ)|)*(2:ℝ)^J*K*ordinarySchwartzRectangle n J f
    let comm := fun f ↦ (2:ℝ)^J*ordinarySchwartzRectangle n J f*Ccut
    let extra := ‖Complex.I*2‖ * Cdrift + ‖(d:ℂ)^2‖ * ((2:ℝ)^J*Cχ*Chom+Cgrad)
    (∀ s : ℝ, s = 1 ∨ s = -1 →
      let sy := P.ordinaryOffsetSymbols j c t q s
      ContDiffOn ℝ ∞ sy.1 Ω ∧ (∀ i, ContDiffOn ℝ ∞ (sy.2.1 i) Ω) ∧ ContDiffOn ℝ ∞ sy.2.2 Ω ∧
      OrdinaryOffsetCoefficientPriceOn c d Z scale J K sy.1 sy.2.1 sy.2.2) →
    ForcingJet J width U Z mask Cχ →
    (∀ s : ℝ, s = 1 ∨ s = -1 → ForcingJet J width U Z (cut s) Ccut) →
    (∀ h, h = a ∨ h = b →
      ForcingJet J width U Z (drift h) Cdrift ∧
      ForcingJet J width U Z (hom h) Chom ∧ ForcingJet J width U Z (grad h) Cgrad) →
    ForcingJet J width U Z (fun y ↦ P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ)
      ((2:ℝ)^J*Cχ*(err A+err B) + ‖(d:ℂ)‖*(comm A+comm B) + extra + ‖Complex.I‖*extra) := by
  intro x field pt ξ β test mask cut drift hom grad err comm extra coefficients maskJet cutJet complement
  let rem := fun (s : ℝ) (f : SchwartzMap Model ℂ) ↦
    let sy := P.ordinaryOffsetSymbols j c t q s
    ordinaryOffsetRemainder d 2 c sy.1 sy.2.1 sy.2.2 f
  have priced (s : ℝ) (hs : s = 1 ∨ s = -1) (f : SchwartzMap Model ℂ) :
      ForcingJet J width U Z (rem s f) (err f) := by
    obtain ⟨smooth,dirs,conn,paid⟩ := coefficients s hs
    exact ordinaryOffsetRemainder_local_jet c d scale 2 hd fit narrow J K hK _ _ _ op cv compact
      base inside maps smooth dirs conn paid f width small
  have cutPrice (s : ℝ) (hs : s = 1 ∨ s = -1) (f : SchwartzMap Model ℂ) :
      ForcingJet J width U Z (fun y ↦ f y * cut s y) (comm f) :=
    ordinary_complex_product_jet ou inside (ordinary_complex_schwartz_jet J width small U Z f) (cutJet s hs)
  let aux := fun h y ↦ (Complex.I*2)*drift h y + (d:ℂ)^2*(mask y*hom h y+grad h y)
  have auxPrice (h) (hh : h = a ∨ h = b) : ForcingJet J width U Z (aux h) extra := by
    obtain ⟨ds,hs,gs⟩ := complement h hh
    exact ForcingJet.add ou inside (ordinary_complex_factor_jet ou inside (Complex.I*2) ds)
      (ordinary_complex_factor_jet ou inside ((d:ℂ)^2)
        (ForcingJet.add ou inside (ordinary_complex_product_jet ou inside maskJet hs) gs))
  have lead := ordinary_complex_product_jet ou inside maskJet
    (ForcingJet.add ou inside (priced 1 (.inl rfl) A) (priced (-1) (.inr rfl) B))
  have mid := ordinary_complex_factor_jet ou inside (d:ℂ)
    (ForcingJet.add ou inside (cutPrice 1 (.inl rfl) A) (cutPrice (-1) (.inr rfl) B))
  have whole := ForcingJet.add ou inside (ForcingJet.add ou inside
    (ForcingJet.add ou inside lead mid) (auxPrice a (.inl rfl)))
    (ordinary_complex_factor_jet ou inside Complex.I (auxPrice b (.inr rfl)))
  apply ForcingJet.congr ou inside whole
  intro y _
  change P.ordinaryDoubleKernelRemainder j c y t q d A B a b χ =
    mask y*(rem 1 A y+rem (-1) B y) + (d:ℂ)*(A y*cut 1 y+B y*cut (-1) y) + aux a y + Complex.I*aux b y
  dsimp only [MaterialHaarRoom.ordinaryDoubleKernelRemainder,aux,mask,rem,cut,drift,hom,grad,test,x,field,pt,ξ,β]
  ring

#print axioms MaterialHaarRoom.ordinaryDoubleKernelRemainder_fixed_jet

/-- Convert material scale estimates into the three derivative orders
that actually enter the scalar oscillator. -/
theorem OrdinaryOffsetCoefficientPriceOn.of_jets
    (c : Model) (d : ℝ) (b : {s : ℝ // 0 < s}) (J : ℕ) (K : ℝ)
    (A : Model → ℂ) (dir : Fin n → Model → ℂ) (Γ : Model → ℂ)
    {Ω V Z : Set Model} (maps : MapsTo (fun y ↦ c+d • y) Z V)
    {ca cd cg : ℝ}
    (a : ForcingJet (J+2) b Ω V A ca)
    (row : ∀ i, ForcingJet (J+2) b Ω V (dir i) cd)
    (zero : ForcingJet (J+2) b Ω V Γ cg)
    (ha : ca ≤ K*(b:ℝ)) (hr : cd ≤ K*(b:ℝ)) (hg : cg ≤ K/(b:ℝ)) :
    OrdinaryOffsetCoefficientPriceOn c d Z (b:ℝ) J K A dir Γ := by
  have bp := b.property
  refine ⟨?_,?_,?_⟩
  · intro k hk y hy
    apply (le_div_iff₀ bp).2
    apply le_of_mul_le_mul_right _ bp
    have paid := (a.budget.2.2 (k+2) (by omega) _ (maps hy)).trans ha
    rw [pow_add] at paid
    rw [pow_two] at paid
    convert paid using 1 <;> ring
  · intro i k hk y hy
    apply le_of_mul_le_mul_right _ bp
    have paid := ((row i).budget.2.2 (k+1) (by omega) _ (maps hy)).trans hr
    rw [pow_succ] at paid
    exact (mul_right_comm _ _ _).trans_le paid
  · intro k hk y hy
    exact (zero.budget.2.2 k (by omega) _ (maps hy)).trans hg

#print axioms OrdinaryOffsetCoefficientPriceOn.of_jets

/-- Read all offset symbols from the actual moving projection and the two
constant tangent strains. The loss from the second difference is one
inverse material width in K, before the factor d / b is applied. -/
theorem MaterialHaarRoom.ordinaryOffsetSymbols_price
    {Host : Type*} {law : Host → ∀ i, Measure (NativeMarkSource 96 i)}
    {body : Host → ∀ i, Set (NativeMarkSource 96 i)} {F₁ : M → Target}
    {chart : OpenPartialHomeomorph M Model} {σ₁ : ℝ} {N₁ : NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc : Model} (P : MaterialHaarRoom law body N₁ yc) (j : Fin P.count) (c : Model)
    (t : body (P.sheet j) (P.arity j)) (q : (N₁.row c).ker) (sign d : ℝ)
    (b : {s : ℝ // 0 < s}) (J : ℕ) {Ω V Z : Set Model} (op : IsOpen Ω)
    (inside : V ⊆ Ω) (maps : MapsTo (fun y ↦ c+d • y) Z V) {C H : ℝ}
    (project : ForcingJet (J+2) b Ω V (fun z ↦ metricKernelProjection (N₁.metric z) (N₁.row z)) C)
    (constant : ∀ v : Model, ForcingJet (J+2) b Ω V
      (homogeneousStress N₁.stress (F₁ ∘ (chart.symm : Model → M)) (fun _ ↦ v)) (H*‖v‖)) :
    let field := P.original j
    let pt := (c,field.offset c+P.samplingRadius • t.val)
    let ξ := field.frequency pt
    let β := field.angular.right pt
    let velocity := fun i ↦ (InnerProductSpace.toDual ℝ Model).symm (β i)
    let re := Complex.ofRealCLM
    let im := (Complex.I*(sign:ℂ)) • Complex.ofRealCLM
    let read := fun ζ : StrongDual ℝ Model ↦
      re.comp (mixedStressCovector N₁.stress ζ (β 0)) + im.comp (mixedStressCovector N₁.stress ζ (β 1))
    let cp := ‖q.val‖*C
    let ca := ‖read ξ‖*cp
    let cd := ∑ i : Fin n, ‖read (EuclideanSpace.proj i)‖*cp
    let cg := ‖re‖*((2:ℝ)^(J+2)*(H*‖velocity 0‖)*cp) + ‖im‖*((2:ℝ)^(J+2)*(H*‖velocity 1‖)*cp)
    let K := max (max (ca/(b:ℝ)) (cd/(b:ℝ))) (cg*(b:ℝ))
    let sy := P.ordinaryOffsetSymbols j c t q sign
    0 ≤ K ∧ ContDiffOn ℝ ∞ sy.1 Ω ∧ (∀ i, ContDiffOn ℝ ∞ (sy.2.1 i) Ω) ∧ ContDiffOn ℝ ∞ sy.2.2 Ω ∧
      OrdinaryOffsetCoefficientPriceOn c d Z b J K sy.1 sy.2.1 sy.2.2 := by
  intro field pt ξ β velocity re im read cp ca cd cg K sy
  let moving := fun x ↦ metricKernelProjection (N₁.metric x) (N₁.row x) q.val
  let ev : (Vg →L[ℝ] Vg) →L[ℝ] Vg := ContinuousLinearMap.apply ℝ Vg q.val
  have normEv : ‖ev‖ ≤ ‖q.val‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun f ↦ (f.le_opNorm q.val).trans_eq (mul_comm _ _))
  have mq : ForcingJet (J+2) b Ω V moving cp :=
    (ForcingJet.linear op inside ev project).increase (mul_le_mul_of_nonneg_right normEv project.budget.2.1)
  have nonneg : 0 ≤ cp := mq.budget.2.1
  have first : ForcingJet (J+2) b Ω V sy.1 ca := ForcingJet.linear op inside (read ξ) mq
  have dirs (i : Fin n) : ForcingJet (J+2) b Ω V (sy.2.1 i) cd := by
    apply (ForcingJet.linear op inside (read (EuclideanSpace.proj i)) mq).increase
    exact Finset.single_le_sum (f := fun a : Fin n ↦ ‖read (EuclideanSpace.proj a)‖*cp)
      (fun a _ ↦ mul_nonneg (norm_nonneg _) nonneg) (Finset.mem_univ i)
  have tangent := fun i : Fin 2 ↦ ForcingJet.bilinear op inside (ContinuousLinearMap.id ℝ (StrongDual ℝ Vg))
    ContinuousLinearMap.norm_id_le (constant (velocity i)) mq
  have connection : ForcingJet (J+2) b Ω V sy.2.2 cg :=
    ForcingJet.add op inside (ForcingJet.linear op inside re (tangent 0))
      (ForcingJet.linear op inside im (tangent 1))
  have ha : ca/(b:ℝ) ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hr : cd/(b:ℝ) ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hg : cg*(b:ℝ) ≤ K := le_max_right _ _
  exact ⟨(div_nonneg first.budget.2.1 b.property.le).trans ha,first.smooth,fun i ↦ (dirs i).smooth,
    connection.smooth, OrdinaryOffsetCoefficientPriceOn.of_jets c d b J K _ _ _ maps first dirs connection
      ((div_le_iff₀ b.property).mp ha) ((div_le_iff₀ b.property).mp hr) ((le_div_iff₀ b.property).mpr hg)⟩

#print axioms MaterialHaarRoom.ordinaryOffsetSymbols_price

end DoubleKernelEstimates


#print axioms material_divided_difference_prices
#print axioms ordinaryOffsetRemainder_rectangle

end RegisteredAddressPairs
end FirstReachedDensity
end
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
