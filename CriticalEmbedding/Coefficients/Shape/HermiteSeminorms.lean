import CriticalEmbedding.Coefficients.Shape.HermiteGram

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

section PhysicalHermiteSeminorm

open MeasureTheory MvPolynomial CriticalEmbedding.Correction.Phase1 LineDeriv
  CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
open scoped LineDeriv

abbrev physicalCartesianMode (α:Fin n→ℕ) :=
  physicalGaussianMode (tensorHermiteMode α)

def physicalOccupationHeight (α:Fin n→ℕ) : ℝ := ((1+∑i,α i:ℕ):ℝ)

private theorem physicalOccupationHeight_update (α:Fin n→ℕ) (i:Fin n) (k:ℕ) (hk:k≤α i+1) :
    physicalOccupationHeight (Function.update α i k)≤2*physicalOccupationHeight α := by
  classical
  have split : (∑j,Function.update α i k j)=(∑j∈Finset.univ.erase i,α j)+k := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  have base := Finset.sum_erase_add Finset.univ α (Finset.mem_univ i)
  dsimp only [physicalOccupationHeight]
  rw [split]
  exact_mod_cast (show 1+((∑j∈Finset.univ.erase i,α j)+k)≤2*(1+∑j,α j) by omega)

theorem physicalOccupationHeight_one (α:Fin n→ℕ) : 1≤physicalOccupationHeight α := by
  unfold physicalOccupationHeight
  exact_mod_cast Nat.le_add_right 1 _

private theorem physicalHermiteStep_le_height (α:Fin n→ℕ) (i:Fin n) {k:ℕ} (hk:k≤α i) :
    ‖hermiteStepCoeff k‖≤physicalOccupationHeight α := by
  have between : k≤∑l,α l := hk.trans (Finset.single_le_sum (f:=α) (fun l _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  have term:‖hermiteStepCoeff k‖≤(k:ℝ)+1 := by
    change ‖((Real.sqrt ((k:ℝ)+1):ℝ):ℂ)‖≤_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    by_contra! h
    have big:1<Real.sqrt ((k:ℝ)+1):=lt_of_le_of_lt (le_add_of_nonneg_left (Nat.cast_nonneg k)) h
    nlinarith only [Real.sq_sqrt (by positivity : 0≤(k:ℝ)+1),h,
      mul_pos (sub_pos.mpr big) (Real.sqrt_pos.mpr (by positivity : 0<(k:ℝ)+1))]
  exact term.trans (by dsimp [physicalOccupationHeight];push_cast;exact_mod_cast (show k+1≤1+∑l,α l by omega))

private theorem physicalCartesianMode_sup (α:Fin n→ℕ) (x:Model) :
    ‖physicalCartesianMode α x‖≤ (2*(1+Real.sqrt (2*Real.pi)))^n * (physicalOccupationHeight α)^n := by
  classical
  have shape : physicalCartesianMode α x=∏i,physicalHermiteFactor (α i) (x i) := by
    simp only [physicalCartesianMode,physicalGaussianMode_apply,physicalPolynomialValue,
      physical_hermite_eval_product,physicalHermiteFactor,Finset.prod_mul_distrib]
    congr 1
    rw [←Complex.ofReal_prod,←Real.exp_sum]
    congr 2
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Finset.sum_div,Finset.sum_neg_distrib]
  rw [shape,norm_prod]
  calc
    _≤∏i:Fin n,(2*(1+Real.sqrt (2*Real.pi))*physicalOccupationHeight α) := by
      apply Finset.prod_le_prod₀ (fun _ _↦norm_nonneg _)
      intro i _
      apply (physical_hermite_coordinate_point_price (α i) (x i)).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [physicalOccupationHeight];push_cast
      have hi : α i≤∑l,α l := Finset.single_le_sum (f:=α) (fun l _↦Nat.zero_le _) (Finset.mem_univ i)
      exact_mod_cast (show α i+1≤1+∑l,α l by omega)
    _=_ := by simp [mul_pow]

private theorem physicalMode_smul (z:ℂ) (p:MvPolynomial (Fin n) ℂ) :
    physicalGaussianMode (z • p)=z • physicalGaussianMode p := by
  ext x
  simp [physicalGaussianMode_apply,physicalPolynomialValue,MvPolynomial.smul_eq_C_mul,mul_assoc]

private theorem physicalCartesianMode_shift (α:Fin n→ℕ) (i:Fin n) :
    ∃(lo hi:Fin n→ℕ) (s t:ℂ), ‖s‖≤physicalOccupationHeight α ∧ ‖t‖≤physicalOccupationHeight α ∧
      physicalOccupationHeight lo≤2*physicalOccupationHeight α ∧
      physicalOccupationHeight hi≤2*physicalOccupationHeight α ∧
      (2:ℂ) • physicalGaussianHalfCoordinate i (physicalCartesianMode α)=
        s • physicalCartesianMode lo+t • physicalCartesianMode hi ∧
      ∂_{EuclideanSpace.single i (1:ℝ)} (physicalCartesianMode α)=
        (1/2:ℂ) • (s • physicalCartesianMode lo-t • physicalCartesianMode hi) := by
  classical
  let p:=tensorHermiteMode α
  let hi:=Function.update α i (α i+1)
  let t:=hermiteStepCoeff (α i)
  have up:polynomialCreation i p=t • tensorHermiteMode hi := by
    simpa only [p,hi,t,Function.update_eq_self,MvPolynomial.smul_eq_C_mul] using
      polynomialCreation_tensorHermiteMode i α (α i)
  obtain ⟨lo,s,sc,loc,down⟩ : ∃(lo:Fin n→ℕ)(s:ℂ),‖s‖≤physicalOccupationHeight α ∧
      physicalOccupationHeight lo≤2*physicalOccupationHeight α ∧ pderiv i p=s • tensorHermiteMode lo := by
    cases h:α i with
    | zero =>
      refine ⟨α,0,by simpa using (zero_le_one.trans (physicalOccupationHeight_one α)),
        by linarith [physicalOccupationHeight_one α],?_⟩
      have eq:=pderiv_tensorHermiteMode_vacuum i α
      rw [←h,Function.update_eq_self] at eq
      simpa only [p,zero_smul] using eq
    | succ k =>
      refine ⟨Function.update α i k,hermiteStepCoeff k,physicalHermiteStep_le_height α i (by omega),
        physicalOccupationHeight_update α i k (by omega),?_⟩
      have eq:=pderiv_tensorHermiteMode_succ i α k
      rw [←h,Function.update_eq_self,←MvPolynomial.smul_eq_C_mul] at eq
      exact eq
  have twice: (2:ℂ) • physicalGaussianHalfCoordinate i (physicalCartesianMode α)=
      s • physicalCartesianMode lo+t • physicalCartesianMode hi := by
    have mode (q:MvPolynomial (Fin n) ℂ) :
        physicalGaussianMode (polynomialCreation i q)+physicalGaussianMode (pderiv i q)=
        (2:ℂ) • physicalGaussianHalfCoordinate i (physicalGaussianMode q) := by
      ext x
      simp only [SchwartzMap.add_apply,SchwartzMap.smul_apply,smul_eq_mul,physicalGaussianHalfCoordinate_apply,
        physicalGaussianMode_apply,physicalPolynomialValue,polynomialCreation,map_sub,map_mul,eval_X]
      ring
    simpa only [up,down,physicalMode_smul,add_comm] using (mode p).symm
  refine ⟨lo,hi,s,t,sc,physicalHermiteStep_le_height α i le_rfl,loc,
    physicalOccupationHeight_update α i _ le_rfl,twice,?_⟩
  have eq:=physicalGaussianMode_partial p i
  rw [down,physicalMode_smul] at eq
  rw [show ∂_{EuclideanSpace.single i (1:ℝ)} (physicalCartesianMode α)=_ from eq]
  ext x
  have val:=congrArg (fun g:SchwartzMap Model ℂ↦g x) twice
  simp only [SchwartzMap.smul_apply,SchwartzMap.add_apply,SchwartzMap.sub_apply,smul_eq_mul] at val ⊢
  linear_combination -(1/2:ℂ)*val

private theorem physicalCartesian_ladder_price (T:SchwartzMap Model ℂ→ₗ[ℂ]ℂ) (q:ℕ) (R:ℝ)
    (hr:0≤R) (bound:∀a:Fin n→ℕ,‖T (physicalCartesianMode a)‖≤R*physicalOccupationHeight a^q) (a:Fin n→ℕ) :
    let limit:=(2:ℝ)^(q+1)*R*physicalOccupationHeight a^(q+1)
    (∀i:Fin n,‖T ((2:ℂ) • physicalGaussianHalfCoordinate i (physicalCartesianMode a))‖≤limit) ∧
    (∀i:Fin n,‖T (∂_{EuclideanSpace.single i (1:ℝ)} (physicalCartesianMode a))‖≤limit) := by
  intro limit
  have step (s:ℂ) (b:Fin n→ℕ) (hs:‖s‖≤physicalOccupationHeight a)
      (hb:physicalOccupationHeight b≤2*physicalOccupationHeight a) :
      ‖T (s • physicalCartesianMode b)‖≤(2:ℝ)^q*R*physicalOccupationHeight a^(q+1) := calc
    _ = ‖s‖*‖T (physicalCartesianMode b)‖ := by rw [map_smul,norm_smul]
    _ ≤ physicalOccupationHeight a*(R*(2*physicalOccupationHeight a)^q) :=
      mul_le_mul hs ((bound b).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (physicalOccupationHeight_one b)) hb q) hr)) (norm_nonneg _)
          (zero_le_one.trans (physicalOccupationHeight_one a))
    _ = _ := by rw [mul_pow,pow_succ];ring
  have both (i:Fin n) := physicalCartesianMode_shift a i
  constructor <;> intro i
  · obtain ⟨lo,hi,s,t,hs,ht,hl,hh,raised,_⟩:=both i
    rw [raised,map_add]
    apply (norm_add_le _ _).trans
    dsimp only [limit]; rw [pow_succ (2:ℝ)]
    linarith only [step s lo hs hl,step t hi ht hh]
  · obtain ⟨lo,hi,s,t,hs,ht,hl,hh,_,diff⟩:=both i
    rw [diff,map_smul,norm_smul,map_sub]
    have normHalf : ‖(1/2:ℂ)‖≤1 := by norm_num [norm_div]
    refine (mul_le_of_le_one_left (norm_nonneg _) normHalf).trans ((norm_sub_le _ _).trans ?_)
    dsimp only [limit]; rw [pow_succ (2:ℝ)]
    linarith only [step s lo hs hl,step t hi ht hh]

private def physicalTestValue (k:ℕ) (x:Model) : SchwartzMap Model ℂ →ₗ[ℂ] ℂ where
  toFun f:=((‖x‖^k:ℝ):ℂ)*f x
  map_add' f g:=mul_add _ _ _
  map_smul' c f:=by change _*(c*f x)=c*(_*f x);ring

private theorem physicalModel_sum_axis (v:Model) : ∑i:Fin n,v i • EuclideanSpace.single i (1:ℝ)=v := by
  classical
  ext j
  simp [PiLp.single_apply,PiLp.smul_apply]

private theorem physicalModel_norm_sum (x:Model) : ‖x‖≤∑i,‖x i‖ := by
  calc
    _=‖∑i,x i • EuclideanSpace.single i (1:ℝ)‖:=by rw [physicalModel_sum_axis]
    _≤∑i,‖x i • EuclideanSpace.single i (1:ℝ)‖:=norm_sum_le _ _
    _=_:=by simp [norm_smul,EuclideanSpace.single,PiLp.norm_single]

private theorem physicalCartesian_weighted_values (k:ℕ) :
    ∃ R:ℝ,0≤R ∧ ∀x:Model,∀α:Fin n→ℕ,‖physicalTestValue k x (physicalCartesianMode α)‖≤
      R*physicalOccupationHeight α^(n+k) := by
  induction k with
  | zero =>
    refine ⟨(2*(1+Real.sqrt (2*Real.pi)))^n,by positivity,?_⟩
    intro x α
    simpa [physicalTestValue] using physicalCartesianMode_sup α x
  | succ k ih =>
    obtain ⟨R,hr,prices⟩:=ih
    let q:=n+k
    refine ⟨(n:ℝ)*(2:ℝ)^(q+1)*R,by positivity,?_⟩
    intro x α
    have axes:=(physicalCartesian_ladder_price (physicalTestValue k x) q R hr (prices x) α).1
    let val:=‖physicalTestValue k x (physicalCartesianMode α)‖
    have repr (i:Fin n):‖x i‖*val=‖physicalTestValue k x ((2:ℂ) • physicalGaussianHalfCoordinate i (physicalCartesianMode α))‖ := by
      change _=‖(↑(‖x‖^k):ℂ)*(2*physicalGaussianHalfCoordinate i (physicalCartesianMode α) x)‖
      rw [physicalGaussianHalfCoordinate_apply,show (2:ℂ)*((↑(x i)/2)*physicalCartesianMode α x)=
        (x i:ℂ)*physicalCartesianMode α x by ring,mul_left_comm,norm_mul,Complex.norm_real]
      rfl
    calc
      _=‖x‖*val := by simp [val,physicalTestValue,pow_succ,mul_assoc,mul_left_comm,mul_comm,norm_mul]
      _≤(∑i,‖x i‖)*val:=mul_le_mul_of_nonneg_right (physicalModel_norm_sum x) (norm_nonneg _)
      _=∑i,‖x i‖*val:=Finset.sum_mul _ _ _
      _≤∑i:Fin n,(2:ℝ)^(q+1)*R*physicalOccupationHeight α^(q+1):=
        Finset.sum_le_sum fun i _↦(repr i).le.trans (axes i)
      _=_:=by simp [q,Nat.add_assoc,mul_assoc]

private theorem physicalCartesian_directional_price (T:SchwartzMap Model ℂ→ₗ[ℂ]ℂ) (q:ℕ) (R:ℝ) (hr:0≤R)
    (bound:∀a:Fin n→ℕ,‖T (physicalCartesianMode a)‖≤R*physicalOccupationHeight a^q)
    (v:Model) (hv:‖v‖≤1) (a:Fin n→ℕ) :
    ‖T (∂_{v} (physicalCartesianMode a))‖≤(n:ℝ)*(2:ℝ)^(q+1)*R*physicalOccupationHeight a^(q+1) := by
  classical
  have decomp (f:SchwartzMap Model ℂ):∂_{v} f=∑i:Fin n,(v i:ℂ) • (∂_{EuclideanSpace.single i (1:ℝ)} f) := by
    ext x
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv,SchwartzMap.sum_apply,SchwartzMap.smul_apply]
    nth_rw 1 [←physicalModel_sum_axis v]
    simp only [map_sum,map_smul,Complex.real_smul,smul_eq_mul]
  have axes:=(physicalCartesian_ladder_price T q R hr bound a).2
  rw [decomp,map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _≤∑i:Fin n,(2:ℝ)^(q+1)*R*physicalOccupationHeight a^(q+1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,norm_smul,Complex.norm_real]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((PiLp.norm_apply_le v i).trans hv)).trans (axes i)
    _=_ := by simp [mul_assoc]

/-- Every physical-space Schwartz seminorm of a Cartesian Gaussian mode is
polynomially bounded in its total occupation. -/
theorem physical_cartesian_mode_seminorm_price (k l:ℕ) :
    ∃R:ℝ,0≤R ∧ ∀a:Fin n→ℕ,SchwartzMap.seminorm ℂ k l (physicalCartesianMode a)≤
      R*physicalOccupationHeight a^(n+k+l) := by
  classical
  have words (j:ℕ) : ∃R:ℝ,0≤R ∧ ∀x:Model,∀v:Fin j→Model,(∀i,‖v i‖≤1)→∀a:Fin n→ℕ,
      ‖physicalTestValue k x (∂^{v} (physicalCartesianMode a))‖≤R*physicalOccupationHeight a^(n+k+j) := by
    induction j with
    | zero =>
      obtain ⟨R,hr,bound⟩:=physicalCartesian_weighted_values (n:=n) k
      exact ⟨R,hr,fun x v _ a↦by simpa using bound x a⟩
    | succ j ih =>
      obtain ⟨R,hr,bound⟩:=ih
      let q:=n+k+j
      refine ⟨(n:ℝ)*(2:ℝ)^(q+1)*R,by positivity,?_⟩
      intro x v unit a
      let T:SchwartzMap Model ℂ→ₗ[ℂ]ℂ:=(physicalTestValue k x).comp
        (iteratedLineDerivOpCLM ℂ (SchwartzMap Model ℂ) (Fin.init v)).toLinearMap
      have prev:∀a:Fin n→ℕ,‖T (physicalCartesianMode a)‖≤R*physicalOccupationHeight a^q :=
        bound x (Fin.init v) (fun i↦unit i.castSucc)
      rw [iteratedLineDerivOp_succ_right]
      exact physicalCartesian_directional_price T q R hr prev _ (unit (Fin.last j)) a
  obtain ⟨R,hr,cost⟩:=words l
  refine ⟨R,hr,?_⟩
  intro a
  let C:=R*physicalOccupationHeight a^(n+k+l)
  have positive:0≤C:=mul_nonneg hr (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one a)) _)
  apply SchwartzMap.seminorm_le_bound ℂ k l _ positive
  intro x
  let «D»:=iteratedFDeriv ℝ l (physicalCartesianMode a) x
  let W:= (‖x‖^k:ℝ) • «D»
  have bound (v:Fin l→Model) (unit:∀j,‖v j‖≤1) : ‖W v‖≤C := by
    have eq:=cost x v unit a
    simpa [physicalTestValue,SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,W,«D»,
      norm_smul,norm_mul,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using eq
  have op:‖W‖≤C := by
    apply ContinuousMultilinearMap.opNorm_le_bound positive
    intro t
    let v:=fun i:Fin l↦(‖t i‖:ℝ)⁻¹ • t i
    have unit (i:Fin l):‖v i‖≤1 := by
      by_cases h:t i=0
      · simp [v,h]
      · simp [v,norm_smul,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
    have undo (i:Fin l):‖t i‖ • v i=t i := by
      by_cases h:t i=0
      · simp [v,h]
      · simp [v,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h)]
    calc
      ‖W t‖=‖W (fun i↦‖t i‖ • v i)‖:=by simp only [undo]
      _=(∏i,‖t i‖)*‖W v‖:=by rw [W.map_smul_univ,norm_smul,Real.norm_of_nonneg (Finset.prod_nonneg fun _ _↦norm_nonneg _)]
      _≤C*∏i,‖t i‖:=by rw [mul_comm C];exact mul_le_mul_of_nonneg_left (bound _ unit) (Finset.prod_nonneg fun _ _↦norm_nonneg _)
  simpa only [W,«D»,norm_smul,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using op

private theorem physical_schwartz_series {I:Type*} (v:I→SchwartzMap Model ℂ)
    (paid:∀k j:ℕ,Summable (fun i↦SchwartzMap.seminorm ℂ k j (v i))) :
    ∃g:SchwartzMap Model ℂ,(∀x:Model,HasSum (fun i↦v i x) (g x)) ∧
      (∀j:ℕ,∀x:Model,HasSum (fun i↦iteratedFDeriv ℝ j (v i) x) (iteratedFDeriv ℝ j g x)) ∧
      ∀k j,SchwartzMap.seminorm ℂ k j g≤∑'i,SchwartzMap.seminorm ℂ k j (v i) := by
  classical
  let value:Model→ℂ:=fun x↦∑'i,v i x
  let price:=fun (j:ℕ) (i:I)↦SchwartzMap.seminorm ℂ 0 j (v i)
  have smooth (i:I):ContDiff ℝ ∞ (v i):=(v i).smooth ⊤
  have bounded (j:ℕ) (i:I) (x:Model) : ‖iteratedFDeriv ℝ j (v i) x‖≤price j i :=
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (v i) j x
  have smoothValue:ContDiff ℝ ∞ value := contDiff_tsum (v:=price) smooth
    (fun j _↦paid 0 j) (fun j i x _↦bounded j i x)
  have jets (j:ℕ) (x:Model) : HasSum (fun i↦iteratedFDeriv ℝ j (v i) x) (iteratedFDeriv ℝ j value x) := by
    rw [show iteratedFDeriv ℝ j value x=_ from iteratedFDeriv_tsum_apply (v:=price) smooth
      (fun j _↦paid 0 j) (fun j i x _↦bounded j i x) (by simp) x]
    exact ((paid 0 j).of_norm_bounded (bounded j · x)).hasSum
  have decay (k j:ℕ) (x:Model) : ‖x‖^k*‖iteratedFDeriv ℝ j value x‖≤∑'i,SchwartzMap.seminorm ℂ k j (v i) := by
    have weight:=pow_nonneg (norm_nonneg x) k
    have terms (i:I) : ‖((‖x‖^k:ℝ) • iteratedFDeriv ℝ j (v i) x)‖≤SchwartzMap.seminorm ℂ k j (v i) :=
      by rw [norm_smul,Real.norm_of_nonneg weight];exact SchwartzMap.le_seminorm ℂ k j (v i) x
    have sum:=(jets j x).const_smul (‖x‖^k)
    calc
      _=‖(‖x‖^k:ℝ) • iteratedFDeriv ℝ j value x‖:=by rw [norm_smul,Real.norm_of_nonneg weight]
      _=‖∑'i,(‖x‖^k:ℝ) • iteratedFDeriv ℝ j (v i) x‖:=by rw [sum.tsum_eq]
      _≤∑'i,‖(‖x‖^k:ℝ) • iteratedFDeriv ℝ j (v i) x‖:=
        norm_tsum_le_tsum_norm ((paid k j).of_nonneg_of_le (fun _↦norm_nonneg _) terms)
      _≤_:=((paid k j).of_nonneg_of_le (fun _↦norm_nonneg _) terms).tsum_le_tsum terms (paid k j)
  let g:SchwartzMap Model ℂ:=⟨value,smoothValue,fun k j↦⟨_,decay k j⟩⟩
  exact ⟨g,fun x↦((paid 0 0).of_norm_bounded (fun i↦SchwartzMap.norm_le_seminorm ℂ (v i) x)).hasSum,
    jets,fun k j↦SchwartzMap.seminorm_le_bound ℂ k j g (tsum_nonneg fun _↦apply_nonneg _ _) (decay k j)⟩

theorem occupation_summable_inverse_height :
    Summable (fun a:Fin n→ℕ↦(physicalOccupationHeight a^(2*n))⁻¹) := by
  classical
  let s:=fun i:ℕ↦(((i:ℝ)+1)^2)⁻¹
  have snon (i:ℕ):0≤s i:=by dsimp [s];positivity
  have paid:Summable s := by
    have raw:=(Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    apply raw.congr
    intro i
    simp [s,abs_of_nonneg (show 0≤(i:ℝ)+1 by positivity),Real.rpow_two,one_div]
  have product : Summable (fun a:Fin n→ℕ↦∏i,s (a i)) := by
    apply summable_of_sum_le (c:=(∑'i,s i)^n) (fun a↦Finset.prod_nonneg fun _ _↦snon _)
    intro K
    let box:=fun i:Fin n↦K.image (fun a↦a i)
    calc
      _≤∑a∈Fintype.piFinset box,∏i,s (a i) := Finset.sum_le_sum_of_subset_of_nonneg
        (fun a ha↦Fintype.mem_piFinset.mpr fun i↦Finset.mem_image_of_mem _ ha) (fun _ _ _↦Finset.prod_nonneg fun _ _↦snon _)
      _=∏i,∑k∈box i,s k:=(Finset.prod_univ_sum box fun _↦s).symm
      _≤∏_:Fin n,∑'k,s k:=Finset.prod_le_prod₀ (fun _ _↦Finset.sum_nonneg fun _ _↦snon _)
        (fun i _↦paid.sum_le_tsum (box i) fun k _↦snon k)
      _=_:=by simp
  apply product.of_nonneg_of_le (fun a↦by positivity)
  intro a
  have hp:0<physicalOccupationHeight a:=zero_lt_one.trans_le (physicalOccupationHeight_one a)
  have bound (i:Fin n): (physicalOccupationHeight a^2)⁻¹≤s (a i) := by
    have le : (a i:ℝ)+1≤physicalOccupationHeight a := by
      have entry:=Finset.single_le_sum (s:=Finset.univ) (f:=a) (fun i _↦Nat.zero_le _) (Finset.mem_univ i)
      dsimp [physicalOccupationHeight];exact_mod_cast (show a i+1≤1+∑j,a j by omega)
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) le 2)
  simpa [←pow_mul,←inv_pow] using
    (Finset.prod_le_prod₀ (s:=Finset.univ) (show ∀i:Fin n,i∈Finset.univ→0≤(physicalOccupationHeight a^2)⁻¹ from fun _ _↦by positivity)
      (fun i _↦bound i))

private def physicalGaussianPolynomialMap : MvPolynomial (Fin n) ℂ→ₗ[ℂ]SchwartzMap Model ℂ where
  toFun:=physicalGaussianMode
  map_add' p q:=by ext x;simp [physicalGaussianMode_apply,physicalPolynomialValue,add_mul]
  map_smul':=physicalMode_smul

theorem physical_cut_seminorm_price
    (B:HilbertBasis (Fin n→ℕ) ℂ (Lp ℂ 2 (volume:Measure Model)))
    (S:MvPolynomial (Fin n) ℂ →ₗ[ℂ] Lp ℂ 2 (volume:Measure Model))
    (same:∀a,S (tensorHermiteMode a)=B a) (k j:ℕ) :
    ∃R:ℝ,0≤R ∧ ∀«D»:ℕ,∀p:MvPolynomial (Fin n) ℂ,p∈restrictTotalDegree (Fin n) ℂ «D»→
      SchwartzMap.seminorm ℂ k j (physicalGaussianMode p)≤R*((«D»:ℝ)+1)^(n+(n+k+j))*‖S p‖ := by
  classical
  obtain ⟨R,hr,mode⟩:=physical_cartesian_mode_seminorm_price (n:=n) k j
  refine ⟨R,hr,?_⟩
  intro «D»
  let box:=Fintype.piFinset (fun _:Fin n↦Finset.range («D»+1))
  let cut:=box.filter (fun a↦∑i,a i≤«D»)
  let q:=n+k+j
  have mem (a:Fin n→ℕ):a∈cut ↔ ∑i,a i≤«D» := by
    constructor
    · exact fun ha↦(Finset.mem_filter.mp ha).2
    · intro h
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i↦Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.single_le_sum (f:=a) (fun l _↦Nat.zero_le _) (Finset.mem_univ i)).trans h))),h⟩
  have boxCard:box.card=(«D»+1)^n := by
    simpa [box] using (Finset.prod_univ_sum (fun _:Fin n↦Finset.range («D»+1)) (fun (_:Fin n) (_:ℕ)↦(1:ℕ))).symm
  have card:cut.card≤(«D»+1)^n := (Finset.card_le_card (Finset.filter_subset _ _)).trans boxCard.le
  intro p hp
  have expan:p=∑a∈cut,(B.repr (S p) a) • tensorHermiteMode a := by
    rw [←tensorHermiteMode_span_totalDegree] at hp
    induction hp using Submodule.span_induction with
    | mem p h =>
      obtain ⟨a,ha,rfl⟩:=h
      have dot (b:Fin n→ℕ):B.repr (S (tensorHermiteMode a)) b=if b=a then 1 else 0 := by
        rw [same,B.repr_apply_apply,orthonormal_iff_ite.mp B.orthonormal]
      simp [dot,(mem a).mpr ha]
    | zero => simp
    | add p q _ _ ep eq =>
      conv_lhs => rw [ep,eq]
      simp only [map_add,lp.coeFn_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    | smul c p _ ep =>
      conv_lhs => rw [ep]
      simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_smul,Finset.smul_sum]
      rfl
  let semin:=SchwartzMap.seminorm ℂ k j
  calc
    semin (physicalGaussianMode p)=semin (∑a∈cut,(B.repr (S p) a) • physicalCartesianMode a) := by
      apply congrArg semin
      change physicalGaussianPolynomialMap p=_
      conv_lhs => rw [expan]
      simp only [map_sum,map_smul];rfl
    _≤∑a∈cut,semin ((B.repr (S p) a) • physicalCartesianMode a):=Finset.map_sum_le_sum semin _ _
    _≤∑_a∈cut,‖S p‖*(R*((«D»:ℝ)+1)^q) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [map_smul_eq_mul]
      have price:=mode a
      have h:physicalOccupationHeight a≤(«D»:ℝ)+1 := by
        dsimp [physicalOccupationHeight];exact_mod_cast (show 1+∑i,a i≤«D»+1 by have:= (mem a).mp ha;omega)
      exact mul_le_mul (by simpa using lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) (B.repr (S p)) a)
        (price.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (physicalOccupationHeight_one a)) h q) hr))
        (apply_nonneg _ _) (norm_nonneg _)
    _≤((«D»:ℝ)+1)^n*(‖S p‖*(R*((«D»:ℝ)+1)^q)) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
    _=R*((«D»:ℝ)+1)^(n+q)*‖S p‖ := by rw [pow_add];ring

theorem physical_source_weighted_l1
    (B:HilbertBasis (Fin n→ℕ) ℂ (Lp ℂ 2 (volume:Measure Model))) (f:SchwartzMap Model ℂ)
    (rapid:∀J:ℕ,∃g:SchwartzMap Model ℂ,∀a:Fin n→ℕ,
      B.repr (g.toLp 2 volume) a=(((1+∑i,a i:ℕ):ℂ)^J)*B.repr (f.toLp 2 volume) a) (Q:ℕ) :
    Summable (fun a:Fin n→ℕ↦‖B.repr (f.toLp 2 volume) a‖*physicalOccupationHeight a^Q) := by
  obtain ⟨g,read⟩:=rapid (Q+2*n)
  apply ((occupation_summable_inverse_height (n:=n)).mul_left ‖g.toLp 2 volume‖).of_nonneg_of_le
    (fun a↦mul_nonneg (norm_nonneg _) (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one a)) _))
  intro a
  have h:0<physicalOccupationHeight a:=zero_lt_one.trans_le (physicalOccupationHeight_one a)
  have coeff:‖B.repr (g.toLp 2 volume) a‖≤‖g.toLp 2 volume‖ := by
    simpa using lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) (B.repr (g.toLp 2 volume)) a
  have same:‖B.repr (g.toLp 2 volume) a‖=physicalOccupationHeight a^(Q+2*n)*‖B.repr (f.toLp 2 volume) a‖ := by
    rw [read,norm_mul,norm_pow];simp [physicalOccupationHeight]
  rw [same,pow_add] at coeff
  rw [←div_eq_mul_inv,le_div_iff₀ (pow_pos h _)]
  linarith only [coeff]

theorem physical_schwartz_hasSum {I:Type*} (v:I→SchwartzMap Model ℂ)
    (paid:∀k j:ℕ,Summable (fun i↦SchwartzMap.seminorm ℂ k j (v i))) :
    ∃g:SchwartzMap Model ℂ,HasSum v g ∧
      ∀k j,SchwartzMap.seminorm ℂ k j g≤∑'i,SchwartzMap.seminorm ℂ k j (v i) := by
  classical
  obtain ⟨g,pt,_,price⟩:=physical_schwartz_series v paid
  refine ⟨g,?_,price⟩
  apply ((schwartz_withSeminorms ℂ Model ℂ).tendsto_nhds _ g).mpr
  rintro ⟨k,j⟩ eps he
  let P:=SchwartzMap.seminorm ℂ k j
  have tail:=tendsto_tsum_compl_atTop_zero (fun i↦P (v i))
  filter_upwards [tail.eventually_lt_const he] with s small
  let rem:=fun i:{i // i∉s}↦v i.val
  obtain ⟨rest,point,_,cost⟩:=physical_schwartz_series rem (fun k j↦(paid k j).subtype _)
  have eq:rest=g-∑i∈s,v i := by
    ext x
    exact (point x).unique (by simpa using (s.hasSum_iff_compl (f:=fun i↦v i x)).mp (pt x))
  change P ((∑i∈s,v i)-g)<eps
  rw [show (∑i∈s,v i)-g=-(g-∑i∈s,v i) from (neg_sub _ _).symm,map_neg_eq_map,←eq]
  exact (cost k j).trans_lt small

/-- The two actual rows, acting on Schwartz amplitudes relative to the square root
of the standard Gaussian density. The second row operator uses the conjugated
coefficient of the original adjoint row. -/
def physicalSchwartzRow (m:ℝ) (a:Fin n→ℂ) (adj:Bool) :
    SchwartzMap Model ℂ →L[ℂ] SchwartzMap Model ℂ :=
  (Real.sqrt (2*m):ℂ) • ∑ i:Fin n,
    let X:=SchwartzMap.smulLeftCLM ℂ (fun x:Model↦(x i:ℂ)/2)
    let «D»:=lineDerivOpCLM ℂ (SchwartzMap Model ℂ) (EuclideanSpace.single i (1:ℝ))
    if adj then (starRingEnd ℂ (a i)) • (X-«D») else a i • (X+«D»)

def physicalSchwartzRowCurl (m:ℝ) (U:Matrix (Fin n) (Fin 2) ℂ) :
    SchwartzMap Model ℂ →L[ℂ] SchwartzMap Model ℂ :=
  (physicalSchwartzRow m (U.col 1) false).comp (physicalSchwartzRow m (U.col 0) true)-
    (physicalSchwartzRow m (U.col 0) false).comp (physicalSchwartzRow m (U.col 1) true)

private theorem physicalSchwartzRow_mode (m:ℝ) (a:Fin n→ℂ) (p:MvPolynomial (Fin n) ℂ) :
    physicalSchwartzRow m a false (physicalGaussianMode p)=physicalGaussianMode (gaussianPolynomialDerivative m a p) ∧
    physicalSchwartzRow m a true (physicalGaussianMode p)=physicalGaussianMode (gaussianPolynomialAdjoint m a p) := by
  have down (i:Fin n):physicalGaussianHalfCoordinate i (physicalGaussianMode p)+
      ∂_{EuclideanSpace.single i (1:ℝ)} (physicalGaussianMode p)=physicalGaussianMode (pderiv i p) := by
    rw [physicalGaussianMode_partial];abel
  have up (i:Fin n):physicalGaussianHalfCoordinate i (physicalGaussianMode p)-
      ∂_{EuclideanSpace.single i (1:ℝ)} (physicalGaussianMode p)=physicalGaussianMode (polynomialCreation i p) := by
    rw [physicalGaussianMode_partial]
    ext x
    simp only [SchwartzMap.sub_apply,physicalGaussianHalfCoordinate_apply,physicalGaussianMode_apply,
      physicalPolynomialValue,polynomialCreation,map_sub,map_mul,eval_X]
    ring
  constructor
  · change _=physicalGaussianPolynomialMap ((Real.sqrt (2*m):ℂ) • ∑i,MvPolynomial.C (a i)*pderiv i p)
    simp only [physicalSchwartzRow,ite_false,Bool.false_eq_true,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,map_smul,map_sum,←MvPolynomial.smul_eq_C_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg ((a i) • ·) (down i)
  · change _=physicalGaussianPolynomialMap ((Real.sqrt (2*m):ℂ) • ∑i,MvPolynomial.C (starRingEnd ℂ (a i))*polynomialCreation i p)
    simp only [physicalSchwartzRow,ite_true,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,map_smul,map_sum,←MvPolynomial.smul_eq_C_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg ((starRingEnd ℂ (a i)) • ·) (up i)

theorem physicalSchwartzRowCurl_mode (m:ℝ) (U:Matrix (Fin n) (Fin 2) ℂ) (p:MvPolynomial (Fin n) ℂ) :
    physicalSchwartzRowCurl m U (physicalGaussianMode p)=physicalGaussianMode (physicalRowCurl m U p) := by
  change _=physicalGaussianPolynomialMap (gaussianPolynomialDerivative m (U.col 1) (gaussianPolynomialAdjoint m (U.col 0) p)-
    gaussianPolynomialDerivative m (U.col 0) (gaussianPolynomialAdjoint m (U.col 1) p))
  rw [map_sub]
  simp only [physicalSchwartzRowCurl,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,
    (physicalSchwartzRow_mode _ _ _).2,(physicalSchwartzRow_mode _ _ _).1]
  rfl

/-- The same unrotated finite curl inverses reconstruct an actual Schwartz
solution of the two-row curl for every Schwartz forcing. -/
theorem MaterialHaarRoom.pure_draw_schwartz_curl
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)}
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    {N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁} {y:Model}
    (P:MaterialHaarRoom law body N₁ y) (j:Fin P.count) (z:Model) (hz:z∈P.window)
    (t:body (P.sheet j) (P.arity j)) {ε₀:ℝ} (positive:0<ε₀)
    (selected:Endpoint.SpectralSeparated (P.fieldRatio j z t) ε₀) :
    let field:=P.original j
    let point:=(z,field.offset z+P.samplingRadius • t.val)
    let pair:=nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
      (field.frequency point) (field.angular.right point) (field.angular.left point)
    let U:=sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
    let Z:=Real.sqrt ((Real.sqrt (2*Real.pi))^n)
    ∃ B:HilbertBasis (Fin n→ℕ) ℂ (Lp ℂ 2 (volume:Measure Model)),
      ∀m:ℝ,0<m→∀f:SchwartzMap Model ℂ,
        let coef:=fun a:Fin n→ℕ↦((Z⁻¹:ℝ):ℂ)*B.repr (f.toLp 2 volume) a
        let piece:=fun a:Fin n→ℕ↦coef a • physicalGaussianMode
          (originalCurlInverse (∑i,a i) m U (tensorHermiteMode a))
        ∃u:SchwartzMap Model ℂ,HasSum piece u ∧ physicalSchwartzRowCurl m U u=f ∧
          ∀k l:ℕ,Summable (fun a↦SchwartzMap.seminorm ℂ k l (piece a)) ∧
            SchwartzMap.seminorm ℂ k l u≤∑'a,SchwartzMap.seminorm ℂ k l (piece a) := by
  classical
  intro field point pair U Z
  let Z₀:ℂ:=((Z⁻¹:ℝ):ℂ)
  let minus:=spectralMinus (gramCross U) (gramDet U)
  obtain ⟨B,original,weighted⟩:=physical_schwartz_hermite_weighted_squares (n:=n)
  obtain ⟨S,physical,solve⟩:=P.pure_draw_curl_l2 j z hz t positive selected
  have same (a:Fin n→ℕ):S (tensorHermiteMode a)=B a :=
    Lp.ext ((physical (tensorHermiteMode a)).trans (original a).symm)
  refine ⟨B,?_⟩
  intro m hm f coef piece
  have tcost:0<m*(|minus| * ε₀):=mul_pos hm (mul_pos (abs_pos.mpr (P.pure_draw_transport j z hz t positive selected).1.ne) positive)
  have rapid (Q:ℕ):Summable (fun a:Fin n→ℕ↦‖B.repr (f.toLp 2 volume) a‖*physicalOccupationHeight a^Q) :=
    physical_source_weighted_l1 B f (fun l↦by obtain ⟨g,h,_⟩:=weighted f l;exact ⟨g,h⟩) Q
  have grad (a:Fin n→ℕ):tensorHermiteMode a∈restrictTotalDegree (Fin n) ℂ (∑i,a i) := by
    rw [←tensorHermiteMode_span_totalDegree]
    exact Submodule.subset_span ⟨a,le_rfl,rfl⟩
  let inverse:=fun a:Fin n→ℕ↦originalCurlInverse (∑i,a i) m U (tensorHermiteMode a)
  have degree (a:Fin n→ℕ):inverse a∈restrictTotalDegree (Fin n) ℂ (∑i,a i) :=
    inverseAtPoles_preserves _ _ (physicalRowCurl_cut m hm.le U _) _ (grad a)
  have solved (a:Fin n→ℕ):physicalRowCurl m U (inverse a)=tensorHermiteMode a ∧
      ‖S (inverse a)‖≤(n+1:ℝ)^2/(m*(|minus| * ε₀))*physicalOccupationHeight a^2 := by
    obtain ⟨eq,cost⟩:=solve (∑i,a i) m hm (tensorHermiteMode a) ((mem_restrictTotalDegree _ _ _).mp (grad a))
    refine ⟨eq,?_⟩
    rw [same,B.orthonormal.norm_eq_one,mul_one] at cost
    have den:(((∑i,a i)+n:ℕ):ℝ)+1≤((n:ℝ)+1)*physicalOccupationHeight a := by
      dsimp [physicalOccupationHeight];push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) (∑i,a i))]
    calc
      _≤_:=cost
      _≤(((n:ℝ)+1)*physicalOccupationHeight a)^2/(m*(|minus| * ε₀)):=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) den 2) tcost.le
      _=_:=by rw [mul_pow];ring
  have paid (k l:ℕ):Summable (fun a↦SchwartzMap.seminorm ℂ k l (piece a)) := by
    let Q:=n+(n+k+l)
    obtain ⟨R,hr,sem⟩:=physical_cut_seminorm_price B S same k l
    let fee:=‖Z₀‖*R*((n+1:ℝ)^2/(m*(|minus| * ε₀)))
    apply ((rapid (Q+2)).mul_left fee).of_nonneg_of_le (fun _↦apply_nonneg _ _)
    intro a
    change _≤fee*(‖B.repr (f.toLp 2 volume) a‖*physicalOccupationHeight a^(Q+2))
    have pr:=sem _ _ (degree a)
    change SchwartzMap.seminorm ℂ k l (coef a • physicalGaussianMode (inverse a))≤_
    rw [map_smul_eq_mul]
    have orig:‖coef a‖=‖Z₀‖*‖B.repr (f.toLp 2 volume) a‖:=norm_mul _ _
    have height:(((∑i,a i:ℕ):ℝ)+1)=physicalOccupationHeight a:=by simp [physicalOccupationHeight,add_comm]
    rw [height] at pr
    calc
      _≤‖coef a‖*((R*physicalOccupationHeight a^Q)*(((n+1:ℝ)^2/(m*(|minus| * ε₀)))*physicalOccupationHeight a^2)):=
        mul_le_mul_of_nonneg_left (pr.trans (mul_le_mul_of_nonneg_left (solved a).2
          (mul_nonneg hr (pow_nonneg (zero_le_one.trans (physicalOccupationHeight_one a)) _)))) (norm_nonneg _)
      _=_:=by rw [orig,pow_add];dsimp [fee];ring
  obtain ⟨u,has,sem⟩:=physical_schwartz_hasSum piece paid
  refine ⟨u,has,?_,fun k l↦⟨paid k l,sem k l⟩⟩
  let project:=SchwartzMap.toLpCLM ℂ ℂ 2 (volume:Measure Model)
  have basis (a:Fin n→ℕ):project (Z₀ • physicalCartesianMode a)=B a := by
    apply Lp.ext
    filter_upwards [(Z₀ • physicalCartesianMode a).coeFn_toLp 2 volume,original a] with x hx h
    rw [hx,h]
    simp [Z₀,physicalCartesianMode,physicalGaussianMode_apply,physicalPolynomialValue,mul_assoc]
  have each (a:Fin n→ℕ) : project (physicalSchwartzRowCurl m U (piece a))=
      B.repr (f.toLp 2 volume) a • B a := by
    change project (physicalSchwartzRowCurl m U (coef a • physicalGaussianMode (inverse a)))=_
    rw [map_smul,physicalSchwartzRowCurl_mode,(solved a).1]
    rw [←basis a]
    simp only [map_smul,smul_smul]
    dsimp only [coef,Z₀];rw [mul_comm]
  have passed:=((has.mapL (physicalSchwartzRowCurl m U)).mapL project)
  simp only [each] at passed
  exact SchwartzMap.injective_toLp 2 volume (passed.unique (B.hasSum_repr (f.toLp 2 volume)))
end PhysicalHermiteSeminorm

#print axioms physical_cartesian_mode_seminorm_price
#print axioms MaterialHaarRoom.pure_draw_schwartz_curl

section PhysicalHermitePrimitive

open MeasureTheory MvPolynomial CriticalEmbedding.Correction.Phase1
  CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
  CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped Matrix ComplexConjugate

private abbrev PrimitivePolynomial (n : ℕ) := MvPolynomial (Fin n) ℂ
private abbrev PrimitiveL2 (n : ℕ) := Lp ℂ 2 (volume : Measure (E n))

private theorem physical_polynomial_adjoint_pair
    (B : HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (S : PrimitivePolynomial n →ₗ[ℂ] PrimitiveL2 n)
    (mode : ∀a,S (tensorHermiteMode a)=B a)
    (m : ℝ) (a : Fin n→ℂ) (p q : PrimitivePolynomial n) :
    inner ℂ (S (gaussianPolynomialAdjoint m a p)) (S q)=
      inner ℂ (S p) (S (gaussianPolynomialDerivative m a q)) := by
  have term (i : Fin n) :
      inner ℂ (S (polynomialCreation i p)) (S q)=inner ℂ (S p) (S (pderiv i q)) :=
    physical_hermite_creation_adjoint B S mode i p q
  change inner ℂ (S ((Real.sqrt (2*m):ℂ) •
    (∑i,C ((starRingEnd ℂ) (a i))*polynomialCreation i p))) _ =
    inner ℂ _ (S ((Real.sqrt (2*m):ℂ) • (∑i,C (a i)*pderiv i q)))
  simp only [←MvPolynomial.smul_eq_C_mul,map_smul,map_sum,inner_smul_left,
    inner_smul_right,sum_inner,inner_sum,Complex.conj_ofReal,starRingEnd_self_apply,term]

private theorem physical_polynomial_row_ccr (m:ℝ) (hm:0≤m) (a b:Fin n→ℂ) (p:PrimitivePolynomial n) :
    gaussianPolynomialDerivative m a (gaussianPolynomialAdjoint m b p)=
      gaussianPolynomialAdjoint m b (gaussianPolynomialDerivative m a p)+
        ((2*(m:ℂ))*(∑i,a i*(starRingEnd ℂ) (b i))) • p := by
  have root:(Real.sqrt (2*m):ℂ)*(Real.sqrt (2*m):ℂ)=2*(m:ℂ) := by
    rw [←pow_two,←Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_mul]
    norm_num
  have move : polynomialRowAdjoint b (polynomialRowDerivative a p)=
      ∑i,∑j,C (a i*(starRingEnd ℂ) (b j))*polynomialCreation j (pderiv i p) := by
    change polynomialAdjointLinear b (∑i,C (a i)*pderiv i p)=_
    simp only [←MvPolynomial.smul_eq_C_mul,map_sum,map_smul,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change a i • (∑j,C ((starRingEnd ℂ) (b j))*polynomialCreation j (pderiv i p))=_
    simp only [←MvPolynomial.smul_eq_C_mul,Finset.smul_sum,smul_smul]
  simp only [gaussianPolynomialDerivative,gaussianPolynomialAdjoint,
    LinearMap.smul_apply,map_smul,smul_smul,root]
  change (2*(m:ℂ)) • polynomialRowDerivative a (polynomialRowAdjoint b p)=
    (2*(m:ℂ)) • polynomialRowAdjoint b (polynomialRowDerivative a p)+_
  rw [polynomialRowDerivative_adjoint,move,smul_add,←MvPolynomial.smul_eq_C_mul,smul_smul,add_comm]

/-- In the physical Lebesgue inner product the closedness of the two original rows
turns every mixed creation term into a squared norm. The remaining term uses the
original columns and their actual conjugates. -/
private theorem physical_closed_gram_identity
    (B : HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (S : PrimitivePolynomial n →ₗ[ℂ] PrimitiveL2 n) (mode : ∀a,S (tensorHermiteMode a)=B a)
    (m : ℝ) (hm : 0≤m) (U : Matrix (Fin n) (Fin 2) ℂ) (F : Fin 2→PrimitivePolynomial n)
    (closed : ∀i j,gaussianPolynomialDerivative m (U.col i) (F j)=
      gaussianPolynomialDerivative m (U.col j) (F i)) :
    ‖S (∑i,gaussianPolynomialAdjoint m (U.col i) (F i))‖^2 =
      (∑i,∑j,‖S (gaussianPolynomialDerivative m (U.col j) (F i))‖^2) +
      2*m*∑l,‖∑i,(starRingEnd ℂ (U l i)) • S (F i)‖^2 := by
  classical
  let a:=fun i:Fin 2↦gaussianPolynomialAdjoint m (U.col i)
  let d:=fun i:Fin 2↦gaussianPolynomialDerivative m (U.col i)
  let v:=fun l:Fin n↦∑i:Fin 2,(starRingEnd ℂ (U l i)) • S (F i)
  have pair (i j:Fin 2) :
      inner ℂ (S (a i (F i))) (S (a j (F j))) =
        (‖S (d j (F i))‖^2:ℝ) +
          (2*(m:ℂ)) * ∑l,U l i*starRingEnd ℂ (U l j)*inner ℂ (S (F i)) (S (F j)) := by
    rw [physical_polynomial_adjoint_pair B S mode m (U.col i) _ _,
      physical_polynomial_row_ccr m hm,map_add,map_smul,inner_add_right,inner_smul_right]
    have commute := congrArg (starRingEnd ℂ)
      (physical_polynomial_adjoint_pair B S mode m (U.col j) (d i (F j)) (F i))
    simp only [inner_conj_symm] at commute
    rw [commute,closed i j,inner_self_eq_norm_sq_to_K]
    simp only [Matrix.col_apply,Finset.sum_mul,mul_assoc,Complex.ofReal_pow]
  have gram (l:Fin n) : ∑i:Fin 2,∑j:Fin 2,
      U l i * starRingEnd ℂ (U l j) * inner ℂ (S (F i)) (S (F j)) = inner ℂ (v l) (v l) := by
    simp only [v,sum_inner,inner_sum,inner_smul_left,inner_smul_right,starRingEnd_self_apply,mul_assoc]
  let P:=S (∑i,a i (F i))
  have expand : inner ℂ P P =
      (∑i:Fin 2,∑j:Fin 2,((‖S (d j (F i))‖^2:ℝ):ℂ))+
        (2*(m:ℂ))*(∑l:Fin n,inner ℂ (v l) (v l)) := by
    let term:=fun i j:Fin 2↦fun l:Fin n↦U l i*starRingEnd ℂ (U l j)*inner ℂ (S (F i)) (S (F j))
    have permute:(∑i:Fin 2,∑j:Fin 2,∑l:Fin n,term i j l)=∑l:Fin n,inner ℂ (v l) (v l) := by
      calc
        _=∑i:Fin 2,∑l:Fin n,∑j:Fin 2,term i j l:=Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _=∑l:Fin n,∑i:Fin 2,∑j:Fin 2,term i j l:=Finset.sum_comm
        _=_:=Finset.sum_congr rfl fun l _ ↦ gram l
    simp only [P,map_sum,sum_inner,inner_sum,pair,Finset.sum_add_distrib,←Finset.mul_sum]
    rw [show (∑i:Fin 2,∑j:Fin 2,∑l:Fin n,term i j l)=_ from permute]
  have result:=congrArg Complex.re expand
  simp only [inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow,←Complex.ofReal_sum,
    show (2:ℂ)=(2:ℝ) from rfl,←Complex.ofReal_mul,Complex.add_re,Complex.ofReal_re] at result
  exact result


def ordinaryPrimitiveGramPrice (m : ℝ) (U : Matrix (Fin n) (Fin 2) ℂ) : ℝ :=
  (1 + ∑ i : Fin 2, ∑ l : Fin n, ‖(((twoColumnGram U)⁻¹*Uᴴ) i l)‖)/Real.sqrt (2*m)

private theorem physical_closed_gram_bound_measured
    (B : HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (S : PrimitivePolynomial n →ₗ[ℂ] PrimitiveL2 n) (mode : ∀a,S (tensorHermiteMode a)=B a)
    (m : ℝ) (hm : 0<m) (U : Matrix (Fin n) (Fin 2) ℂ) (gram : (twoColumnGram U).PosDef) :
    ∃ K:ℝ,K=ordinaryPrimitiveGramPrice m U ∧ 0<K ∧ ∀ F:Fin 2→PrimitivePolynomial n,
      (∀i j,gaussianPolynomialDerivative m (U.col i) (F j)=gaussianPolynomialDerivative m (U.col j) (F i)) →
      ∀i,‖S (F i)‖≤K*‖S (∑j,gaussianPolynomialAdjoint m (U.col j) (F j))‖ := by
  classical
  let L:Matrix (Fin 2) (Fin n) ℂ:=(twoColumnGram U)⁻¹*Uᴴ
  have detUnit:IsUnit (twoColumnGram U).det := by
    apply isUnit_iff_ne_zero.mpr; intro zero
    simpa only [gramDet,zero,Complex.zero_re,lt_self_iff_false] using gramDet_pos_of_posDef U gram
  have inverse:L*U=1 := by
    dsimp only [L];rw [Matrix.mul_assoc];exact Matrix.nonsing_inv_mul _ detUnit
  let c:=Real.sqrt (2*m)
  have pos:0<c:=Real.sqrt_pos.2 (by positivity)
  have sq:c^2=2*m:=Real.sq_sqrt (by positivity)
  let L₀:=1+∑i:Fin 2,∑l:Fin n,‖L i l‖
  have positive:0<L₀:=by dsimp [L₀];positivity
  refine ⟨L₀/c,rfl,div_pos positive pos,?_⟩
  intro F closed i
  let Q:=S (∑j,gaussianPolynomialAdjoint m (U.col j) (F j))
  let v:=fun l:Fin n↦∑j:Fin 2,starRingEnd ℂ (U l j) • S (F j)
  have priced:=physical_closed_gram_identity B S mode m hm.le U F closed
  have floor (l:Fin n):‖v l‖≤‖Q‖/c := by
    apply (le_div_iff₀ pos).2
    have one:‖v l‖^2≤∑k:Fin n,‖v k‖^2 :=
      Finset.single_le_sum (fun k _↦sq_nonneg ‖v k‖) (Finset.mem_univ l)
    have many:2*m*(∑k:Fin n,‖v k‖^2)≤‖Q‖^2 := by
      rw [show ‖Q‖^2=_ from priced];apply le_add_of_nonneg_left
      exact Finset.sum_nonneg (fun _ _↦Finset.sum_nonneg (fun _ _↦sq_nonneg _))
    have prod:= (mul_le_mul_of_nonneg_left one (by positivity : 0≤2*m)).trans many
    rw [←sq,←mul_pow,mul_comm c ‖v l‖] at prod
    nlinarith [norm_nonneg Q,mul_nonneg (norm_nonneg (v l)) pos.le]
  have recover : ∑l:Fin n,starRingEnd ℂ (L i l) • v l=S (F i) := by
    simp only [v,Finset.smul_sum,smul_smul,←map_mul]
    rw [Finset.sum_comm]
    calc
      _=∑j:Fin 2,starRingEnd ℂ ((L*U) i j) • S (F j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Matrix.mul_apply,map_sum,Finset.sum_smul]
      _=S (F i):=by rw [inverse];simp [Matrix.one_apply]
  calc
    _=‖∑l:Fin n,starRingEnd ℂ (L i l) • v l‖:=congrArg norm recover.symm
    _≤∑l:Fin n,‖starRingEnd ℂ (L i l) • v l‖:=norm_sum_le _ _
    _≤(∑l:Fin n,‖L i l‖)*(‖Q‖/c):=by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun l _↦by
        rw [norm_smul,RCLike.norm_conj];exact mul_le_mul_of_nonneg_left (floor l) (norm_nonneg _)
    _≤L₀*(‖Q‖/c):=by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (norm_nonneg _) pos.le)
      exact (Finset.single_le_sum (fun j _↦Finset.sum_nonneg (fun l _↦norm_nonneg (L j l)))
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    _=(L₀/c)*‖Q‖:=by ring

private theorem physical_closed_gram_bound
    (B : HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (S : PrimitivePolynomial n →ₗ[ℂ] PrimitiveL2 n) (mode : ∀a,S (tensorHermiteMode a)=B a)
    (m : ℝ) (hm : 0<m) (U : Matrix (Fin n) (Fin 2) ℂ) (gram : (twoColumnGram U).PosDef) :
    ∃ K:ℝ,0<K ∧ ∀ F:Fin 2→PrimitivePolynomial n,
      (∀i j,gaussianPolynomialDerivative m (U.col i) (F j)=gaussianPolynomialDerivative m (U.col j) (F i)) →
      ∀i,‖S (F i)‖≤K*‖S (∑j,gaussianPolynomialAdjoint m (U.col j) (F j))‖ := by
  obtain ⟨K,_,hK,bound⟩ := physical_closed_gram_bound_measured B S mode m hm U gram
  exact ⟨K,hK,bound⟩


/-- The two row antiderivatives live on the original degree cut. The cost of the
least-norm choice is fixed by the two columns before the cutoff is chosen. -/
private theorem physical_original_primitive_cut_measured
    (B : HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (S : PrimitivePolynomial n →ₗ[ℂ] PrimitiveL2 n) (inj:Function.Injective S)
    (mode : ∀a,S (tensorHermiteMode a)=B a) (m:ℝ) (hm:0<m)
    (U:Matrix (Fin n) (Fin 2) ℂ) (gram:(twoColumnGram U).PosDef) :
    ∃ K:ℝ,K=ordinaryPrimitiveGramPrice m U ∧ 0<K ∧ ∀«D»:ℕ,∀f:Fin 2→PrimitivePolynomial n,
      (∀i,f i∈restrictTotalDegree (Fin n) ℂ «D») →
      gaussianPolynomialDerivative m (U.col 0) (f 1)=gaussianPolynomialDerivative m (U.col 1) (f 0) →
      ∃u∈restrictTotalDegree (Fin n) ℂ («D»+1),
        (∀i,gaussianPolynomialDerivative m (U.col i) u=f i) ∧ ‖S u‖≤K*∑i,‖S (f i)‖ := by
  classical
  obtain ⟨K,formula,positive,pay⟩:=physical_closed_gram_bound_measured B S mode m hm U gram
  refine ⟨K,formula,positive,?_⟩
  intro «D»
  let cut:=restrictTotalDegree (Fin n) ℂ «D»
  haveI : FiniteDimensional ℂ cut := by
    let orders:Set (Fin n→ℕ):={a | ∑i,a i≤«D»}
    have finite:orders.Finite:=(Set.Finite.pi' (fun _:Fin n↦Set.finite_le_nat «D»)).subset
      fun a ha i↦(Finset.single_le_sum (fun j _↦Nat.zero_le (a j)) (Finset.mem_univ i)).trans ha
    change FiniteDimensional ℂ (restrictTotalDegree (Fin n) ℂ «D»)
    rw [←tensorHermiteMode_span_totalDegree];exact Module.Finite.span_of_finite ℂ (finite.image _)
  let d:=fun i:Fin 2↦gaussianPolynomialDerivative m (U.col i)
  let a:=fun i:Fin 2↦gaussianPolynomialAdjoint m (U.col i)
  let get:=fun i:Fin 2↦cut.subtype.comp (LinearMap.proj i : (Fin 2→cut)→ₗ[ℂ]cut)
  let closed:=((d 0).comp (get 1)-(d 1).comp (get 0)).ker
  let div:(Fin 2→cut)→ₗ[ℂ]PrimitivePolynomial n := ∑i:Fin 2,(a i).comp (get i)
  have div_eq (x:Fin 2→cut):div x=∑i:Fin 2,a i (x i).val := by
    simp only [div,LinearMap.sum_apply,LinearMap.comp_apply,get,LinearMap.proj_apply,Submodule.subtype_apply]
  have div_cut (x:Fin 2→cut):div x∈restrictTotalDegree (Fin n) ℂ («D»+1) := by
    rw [div_eq];exact Submodule.sum_mem _ fun i _↦gaussian_adjoint_mem «D» m _ (x i).property
  let T:Module.End ℂ closed := {
    toFun:=fun x↦⟨fun i:Fin 2↦⟨d i (div x.val),gaussian_derivative_mem «D» m _ (div_cut x.val)⟩,
      sub_eq_zero.mpr (gaussianPolynomialDerivative_commute m (U.col 0) (U.col 1) _)⟩
    map_add':=by
      intro x y;apply Subtype.ext;funext i;apply Subtype.ext
      change d i (div (x.val+y.val))=d i (div x.val)+d i (div y.val)
      rw [map_add,map_add]
    map_smul':=by
      intro c x;apply Subtype.ext;funext i;apply Subtype.ext
      change d i (div (c • x.val))=c • d i (div x.val)
      rw [map_smul,map_smul] }
  have part (x:closed) (i:Fin 2):‖S (x.val i).val‖≤K*‖S (div x.val)‖ := by
    rw [div_eq]
    apply pay (fun j:Fin 2↦(x.val j).val)
    intro s t
    have eqn:d 0 (x.val 1).val=d 1 (x.val 0).val:=sub_eq_zero.mp x.property
    fin_cases s <;> fin_cases t <;> first | rfl | exact eqn | exact eqn.symm
  have price (x:closed):‖S (div x.val)‖≤K*∑i:Fin 2,‖S ((T x).val i).val‖ := by
    let A:=S (div x.val)
    have adj:inner ℂ A A=∑i:Fin 2,inner ℂ (S (x.val i).val) (S ((T x).val i).val) := by
      calc
        inner ℂ A A = inner ℂ (∑i:Fin 2,S (a i (x.val i).val)) A := by
          apply congrArg (fun z : PrimitiveL2 n ↦ inner ℂ z A)
          change S (div x.val)=_
          rw [div_eq,map_sum]
        _=_:=by
          rw [sum_inner]
          exact Finset.sum_congr rfl fun i _↦physical_polynomial_adjoint_pair B S mode m (U.col i) _ _
    have bd:‖A‖^2≤(K*‖A‖)*(∑i:Fin 2,‖S ((T x).val i).val‖) := calc
      _=(inner ℂ A A).re:= (inner_self_eq_norm_sq (𝕜:=ℂ) A).symm
      _=∑i:Fin 2,(inner ℂ (S (x.val i).val) (S ((T x).val i).val)).re:=by rw [adj,Complex.re_sum]
      _≤∑i:Fin 2,(K*‖A‖)*‖S ((T x).val i).val‖ := Finset.sum_le_sum fun i _↦
        ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
          (mul_le_mul_of_nonneg_right (part x i) (norm_nonneg _))
      _=_:=by rw [Finset.mul_sum]
    by_cases h:‖A‖=0
    · change ‖A‖≤_;rw [h];positivity
    have pos:0<‖A‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    exact (le_of_mul_le_mul_left (show ‖A‖*‖A‖≤‖A‖*(K*∑i:Fin 2,‖S ((T x).val i).val‖) by
      rw [←sq,←mul_assoc,mul_comm ‖A‖ K]
      exact bd) pos)
  have Tinj:Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.eq_bot_iff.mpr
    intro x hx
    have tz:T x=0:=hx
    have xz:=price x
    rw [tz] at xz
    simp only [Submodule.coe_zero,Pi.zero_apply,map_zero,norm_zero,Finset.sum_const_zero,mul_zero] at xz
    apply Subtype.ext;funext i;apply Subtype.ext
    apply inj
    have component:‖S (x.val i).val‖≤0:=(part x i).trans (by
      rw [le_antisymm xz (norm_nonneg _),mul_zero])
    simpa only [map_zero] using norm_le_zero_iff.mp component
  have sur:Function.Surjective T:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=T) rfl).mp Tinj
  intro f degree compat
  let f₀:closed:=⟨fun i↦⟨f i,degree i⟩,sub_eq_zero.mpr compat⟩
  obtain ⟨x,hx⟩:=sur f₀
  refine ⟨div x.val,div_cut x.val,fun i↦congrArg (fun v:closed↦(v.val i).val) hx,?_⟩
  simpa only [hx] using price x

private theorem physical_original_primitive_cut
    (B : HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (S : PrimitivePolynomial n →ₗ[ℂ] PrimitiveL2 n) (inj:Function.Injective S)
    (mode : ∀a,S (tensorHermiteMode a)=B a) (m:ℝ) (hm:0<m)
    (U:Matrix (Fin n) (Fin 2) ℂ) (gram:(twoColumnGram U).PosDef) :
    ∃ K:ℝ,0<K ∧ ∀«D»:ℕ,∀f:Fin 2→PrimitivePolynomial n,
      (∀i,f i∈restrictTotalDegree (Fin n) ℂ «D») →
      gaussianPolynomialDerivative m (U.col 0) (f 1)=gaussianPolynomialDerivative m (U.col 1) (f 0) →
      ∃u∈restrictTotalDegree (Fin n) ℂ («D»+1),
        (∀i,gaussianPolynomialDerivative m (U.col i) u=f i) ∧ ‖S u‖≤K*∑i,‖S (f i)‖ := by
  obtain ⟨K,_,hK,primitive⟩ := physical_original_primitive_cut_measured B S inj mode m hm U gram
  exact ⟨K,hK,primitive⟩


private abbrev PhysicalOccupationShell (n d:ℕ) := {a:Fin n→ℕ // ∑i,a i=d}

local instance physicalOccupationShellFintype (n d:ℕ) :
    Fintype (PhysicalOccupationShell n d) := by
  classical
  let f:=fun a:PhysicalOccupationShell n d↦fun i:Fin n↦(⟨a.val i,by
    have h: a.val i≤∑j,a.val j:=Finset.single_le_sum (fun j _↦Nat.zero_le (a.val j)) (Finset.mem_univ i)
    exact Nat.lt_succ_of_le (h.trans a.property.le)⟩:Fin (d+1))
  have inject:Function.Injective f:=by
    intro x y eqn;apply Subtype.ext;funext i
    exact congrArg Fin.val (congrFun eqn i)
  exact Fintype.ofInjective f inject

private theorem physical_shell_group {V:Type*} [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [T2Space V] (v:(Fin n→ℕ)→V) (x:V) (h:HasSum v x) :
    HasSum (fun d:ℕ↦∑a:PhysicalOccupationShell n d,v a.val) x := by
  let size:=fun a:Fin n→ℕ↦∑i,a i
  have hσ:=((Equiv.sigmaFiberEquiv size).hasSum_iff).mpr h
  exact hσ.sigma (fun d↦hasSum_fintype (fun a:PhysicalOccupationShell n d↦v a.val))

private theorem physical_schwartz_original_expansion
    (B:HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (original:∀α,(B α:Model→ℂ)=ᵐ[volume] fun x↦
      (((Real.sqrt ((Real.sqrt (2*Real.pi))^n))⁻¹:ℝ):ℂ)*
        MvPolynomial.eval (fun i↦(x i:ℂ)) (tensorHermiteMode α)*(Real.exp (-‖x‖^2/4):ℂ))
    (f:SchwartzMap Model ℂ) (rapid:∀q:ℕ,Summable (fun a:Fin n→ℕ↦
      ‖B.repr (f.toLp 2 volume) a‖*physicalOccupationHeight a^q)) :
    let Z:ℂ:=(((Real.sqrt ((Real.sqrt (2*Real.pi))^n))⁻¹:ℝ):ℂ)
    HasSum (fun a:Fin n→ℕ↦(Z*B.repr (f.toLp 2 volume) a) • physicalCartesianMode a) f := by
  classical
  intro Z
  let c:=fun a:Fin n→ℕ↦Z*B.repr (f.toLp 2 volume) a
  obtain ⟨g,hs,_⟩:=physical_schwartz_hasSum (fun a↦c a • physicalCartesianMode a) (by
    intro k j
    obtain ⟨r,nonneg,paid⟩:=physical_cartesian_mode_seminorm_price (n:=n) k j
    apply ((rapid (n+k+j)).mul_left (‖Z‖*r)).of_nonneg_of_le (fun _↦apply_nonneg _ _)
    intro a
    rw [map_smul_eq_mul,show ‖c a‖=‖Z‖*‖B.repr (f.toLp 2 volume) a‖ from norm_mul _ _]
    calc
      _≤(‖Z‖*‖B.repr (f.toLp 2 volume) a‖)*(r*physicalOccupationHeight a^(n+k+j)):=
        mul_le_mul_of_nonneg_left (paid a) (by positivity)
      _=_:=by ring)
  let project:=SchwartzMap.toLpCLM ℂ ℂ 2 (volume:Measure Model)
  have basis (a:Fin n→ℕ):project (Z • physicalCartesianMode a)=B a := by
    apply Lp.ext
    filter_upwards [(Z • physicalCartesianMode a).coeFn_toLp 2 volume,original a] with x hx h
    rw [hx,h];simp [Z,physicalCartesianMode,physicalGaussianMode_apply,physicalPolynomialValue,mul_assoc]
  have read (a:Fin n→ℕ):project (c a • physicalCartesianMode a)=B.repr (f.toLp 2 volume) a • B a := by
    rw [←basis a,←map_smul,smul_smul,show c a=B.repr (f.toLp 2 volume) a*Z from mul_comm _ _]
  have full:=hs.mapL project
  simp only [read] at full
  have eqn:g=f:=SchwartzMap.injective_toLp 2 volume (full.unique (B.hasSum_repr (f.toLp 2 volume)))
  exact eqn ▸ hs

private theorem physical_derivative_mode_support
    (B:HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (S:PrimitivePolynomial n→ₗ[ℂ]PrimitiveL2 n) (same:∀a,S (tensorHermiteMode a)=B a)
    (m:ℝ) (u:Fin n→ℂ) (a b:Fin n→ℕ) (outside:(∑i,a i)≠(∑i,b i)+1) :
    inner ℂ (B b) (S (gaussianPolynomialDerivative m u (tensorHermiteMode a)))=0 := by
  classical
  have site (i:Fin n):inner ℂ (B b) (S (pderiv i (tensorHermiteMode a)))=0 := by
    cases ai:a i with
    | zero =>
      have vacuum:=pderiv_tensorHermiteMode_vacuum i a
      rw [←ai,Function.update_eq_self] at vacuum
      rw [vacuum,map_zero,inner_zero_right]
    | succ t =>
      have lower:=pderiv_tensorHermiteMode_succ i a t
      rw [←ai,Function.update_eq_self,←MvPolynomial.smul_eq_C_mul] at lower
      have missing:b≠Function.update a i t := by
        intro h
        have step (j:Fin n):a j=Function.update a i t j+(if j=i then 1 else 0) := by
          by_cases eqn:j=i
          · subst j;simp [ai]
          · simp [eqn]
        apply outside
        rw [h]
        calc
          (∑j,a j)=∑j,(Function.update a i t j+(if j=i then 1 else 0)):=
            Finset.sum_congr rfl fun j _↦step j
          _=_:=by simp
      rw [lower,map_smul,same,inner_smul_right,orthonormal_iff_ite.mp B.orthonormal,
        if_neg missing,mul_zero]
  change inner ℂ (B b) (S ((Real.sqrt (2*m):ℂ) • ∑i,C (u i)*pderiv i (tensorHermiteMode a)))=0
  simp only [←MvPolynomial.smul_eq_C_mul,map_sum,map_smul,inner_smul_right,inner_sum,site,
    mul_zero,Finset.sum_const_zero]


/-- A compatible pair of physical Schwartz rows has a Cartesian Schwartz primitive.
Its unnormalized physical Hermite coefficients are grouped by total occupation before
taking the primitive, so differentiating a shell tests exactly its predecessor. -/
theorem physical_schwartz_closed_row_primitive_measured
    (B : HilbertBasis (Fin n→ℕ) ℂ (PrimitiveL2 n))
    (S : PrimitivePolynomial n →ₗ[ℂ] PrimitiveL2 n) (inj : Function.Injective S)
    (original : ∀α,(B α:Model→ℂ)=ᵐ[volume] fun x↦
      (((Real.sqrt ((Real.sqrt (2*Real.pi))^n))⁻¹:ℝ):ℂ)*
        MvPolynomial.eval (fun i↦(x i:ℂ)) (tensorHermiteMode α)*(Real.exp (-‖x‖^2/4):ℂ))
    (actual : ∀p,(S p:Model→ℂ)=ᵐ[volume] fun x↦
      (((Real.sqrt ((Real.sqrt (2*Real.pi))^n))⁻¹:ℝ):ℂ)*
        MvPolynomial.eval (fun i↦(x i:ℂ)) p*(Real.exp (-‖x‖^2/4):ℂ))
    (weighted : ∀f:SchwartzMap Model ℂ,∀v:ℕ,∃g:SchwartzMap Model ℂ,∀α:Fin n→ℕ,
      B.repr (g.toLp 2 volume) α=(((1+∑i,α i:ℕ):ℂ)^v)*B.repr (f.toLp 2 volume) α)
    (m:ℝ) (hm:0<m) (U:Matrix (Fin n) (Fin 2) ℂ)
    (gram:(twoColumnGram U).PosDef) (h:Fin 2→SchwartzMap Model ℂ)
    (compatible:physicalSchwartzRow m (U.col 0) false (h 1)=
      physicalSchwartzRow m (U.col 1) false (h 0)) :
    ∃ X:SchwartzMap Model ℂ, (∀i,physicalSchwartzRow m (U.col i) false X=h i) ∧
      (∃ piece:ℕ→SchwartzMap Model ℂ,HasSum piece X ∧
        ∀k j:ℕ,Summable (fun d↦SchwartzMap.seminorm ℂ k j (piece d)) ∧
          SchwartzMap.seminorm ℂ k j X≤∑'d,SchwartzMap.seminorm ℂ k j (piece d)) ∧
      ∀ w j : ℕ, ∀ R : ℝ, 0≤R →
        (∀ N:ℕ, ∀ p:PrimitivePolynomial n,p∈restrictTotalDegree (Fin n) ℂ N →
           SchwartzMap.seminorm ℂ w j (physicalGaussianMode p)≤R*((N:ℝ)+1)^(n+(n+w+j))*‖S p‖) →
        SchwartzMap.seminorm ℂ w j X ≤
          (R*(2:ℝ)^(n+(n+w+j))*ordinaryPrimitiveGramPrice m U*
            ‖(((Real.sqrt ((Real.sqrt (2*Real.pi))^n))⁻¹:ℝ):ℂ)‖) *
          ∑ i : Fin 2, ∑' α : Fin n→ℕ,
            ‖B.repr ((h i).toLp 2 volume) α‖*physicalOccupationHeight α^(n+(n+w+j)) := by
  classical
  have same (a:Fin n→ℕ):S (tensorHermiteMode a)=B a :=
    Lp.ext ((actual (tensorHermiteMode a)).trans (original a).symm)
  obtain ⟨K,formula,positive,primitive⟩:=physical_original_primitive_cut_measured B S inj same m hm U gram
  let Z:ℂ:=(((Real.sqrt ((Real.sqrt (2*Real.pi))^n))⁻¹:ℝ):ℂ)
  let op:=fun i:Fin 2↦physicalSchwartzRow m (U.col i) false
  let dOp:=fun i:Fin 2↦gaussianPolynomialDerivative m (U.col i)
  let coeff:=fun (i:Fin 2) (a:Fin n→ℕ)↦Z*B.repr ((h i).toLp 2 volume) a
  let hpoly:=fun (i:Fin 2) (k:ℕ)↦∑a:PhysicalOccupationShell n k,coeff i a.val • tensorHermiteMode a.val
  have rapid (i:Fin 2) (q:ℕ):Summable (fun a:Fin n→ℕ↦
      ‖B.repr ((h i).toLp 2 volume) a‖*physicalOccupationHeight a^q) :=
    physical_source_weighted_l1 B (h i) (weighted (h i)) q
  have expansion (i:Fin 2):HasSum (fun a:Fin n→ℕ↦coeff i a • physicalCartesianMode a) (h i) :=
    physical_schwartz_original_expansion B original (h i) (rapid i)
  have cut (k:ℕ) (i:Fin 2):hpoly i k∈restrictTotalDegree (Fin n) ℂ k := by
    apply Submodule.sum_mem
    intro a _
    apply Submodule.smul_mem
    rw [←tensorHermiteMode_span_totalDegree]
    exact Submodule.subset_span ⟨a.val,a.property.le,rfl⟩
  let lift:=Z • SchwartzMap.toLpCLM ℂ ℂ 2 (volume:Measure Model)
  have phys (p:PrimitivePolynomial n):lift (physicalGaussianMode p)=S p := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul Z ((physicalGaussianMode p).toLp 2 volume),
      (physicalGaussianMode p).coeFn_toLp 2 volume,actual p] with x hx he hs
    change (Z • (physicalGaussianMode p).toLp 2 volume : PrimitiveL2 n) x=S p x
    rw [hx,hs,Pi.smul_apply,smul_eq_mul,he,physicalGaussianMode_apply]
    dsimp only [Z,physicalPolynomialValue];ring
  have closed (k:ℕ):dOp 0 (hpoly 1 k)=dOp 1 (hpoly 0 k) := by
    apply inj
    apply B.repr.injective
    apply lp.ext
    intro b
    rw [B.repr_apply_apply,B.repr_apply_apply]
    let read:SchwartzMap Model ℂ→L[ℂ]ℂ:=(innerSL ℂ (B b)).comp lift
    let term:=fun (i j:Fin 2) (a:Fin n→ℕ)↦
      coeff j a*inner ℂ (B b) (S (dOp i (tensorHermiteMode a)))
    have tested (i j:Fin 2):HasSum (term i j) (read (op i (h j))) := by
      have applied:=((expansion j).mapL (op i)).mapL read
      exact applied.congr_fun (fun a↦by
        rw [map_smul,map_smul,(physicalSchwartzRow_mode m (U.col i) (tensorHermiteMode a)).1]
        change _=coeff j a * inner ℂ (B b) (lift (physicalGaussianMode _))
        rw [phys])
    let total:=fun d:ℕ↦∑a:PhysicalOccupationShell n d,(term 0 1 a.val-term 1 0 a.val)
    have all:HasSum total 0 := by
      apply physical_shell_group
      have sub:=(tested 0 1).sub (tested 1 0)
      simpa only [show op 0 (h 1)=op 1 (h 0) from compatible,sub_self] using sub
    have other (s:ℕ) (hs:s≠(∑i,b i)+1):total s=0 := by
      apply Finset.sum_eq_zero
      intro a _
      have outside:(∑i,a.val i)≠(∑i,b i)+1:=fun eqn↦hs (a.property.symm.trans eqn)
      dsimp only [term]
      rw [physical_derivative_mode_support B S same m _ a.val b outside,
        physical_derivative_mode_support B S same m _ a.val b outside,mul_zero,mul_zero,sub_self]
    have allzero:total k=0 := by
      by_cases which:k=(∑i,b i)+1
      · subst k; exact (tsum_eq_single _ other).symm.trans all.tsum_eq
      · exact other k which
    dsimp only [total,term] at allzero
    rw [Finset.sum_sub_distrib,sub_eq_zero] at allzero
    simpa only [hpoly,map_sum,map_smul,inner_sum,inner_smul_right] using allzero
  choose u degree read bound using fun k↦primitive k (fun i↦hpoly i k) (cut k) (closed k)
  let piece:=fun k:ℕ↦physicalGaussianMode (u k)
  let mass:=fun (q:ℕ) (i:Fin 2) (k:ℕ)↦∑a:PhysicalOccupationShell n k,
    ‖B.repr ((h i).toLp 2 volume) a.val‖*physicalOccupationHeight a.val^q
  have massHas (q:ℕ) (i:Fin 2) : HasSum (mass q i)
      (∑' α:Fin n→ℕ,‖B.repr ((h i).toLp 2 volume) α‖*physicalOccupationHeight α^q) :=
    physical_shell_group _ _ (rapid i q).hasSum
  have totalHas (q:ℕ) : HasSum (fun k:ℕ↦∑i:Fin 2,mass q i k)
      (∑i:Fin 2,∑' α:Fin n→ℕ,‖B.repr ((h i).toLp 2 volume) α‖*physicalOccupationHeight α^q) := by
    simpa only [Fin.sum_univ_two] using (massHas q 0).add (massHas q 1)
  have major (w j:ℕ) (R:ℝ) (nonneg:0≤R)
      (semin:∀N:ℕ,∀p:PrimitivePolynomial n,p∈restrictTotalDegree (Fin n) ℂ N →
        SchwartzMap.seminorm ℂ w j (physicalGaussianMode p)≤R*((N:ℝ)+1)^(n+(n+w+j))*‖S p‖)
      (k:ℕ) : SchwartzMap.seminorm ℂ w j (piece k) ≤
        (R*(2:ℝ)^(n+(n+w+j))*K*‖Z‖)*∑ i : Fin 2, mass (n+(n+w+j)) i k := by
    let q:=n+(n+w+j)
    let R₀:=R*(2:ℝ)^q*K*‖Z‖
    let height:ℝ:=(k:ℝ)+1
    have hheight:0≤height:=by dsimp [height];positivity
    have count (i:Fin 2):‖S (hpoly i k)‖≤‖Z‖*∑a:PhysicalOccupationShell n k,‖B.repr ((h i).toLp 2 volume) a.val‖ := by
      calc
        _=‖∑a:PhysicalOccupationShell n k,coeff i a.val • B a.val‖:=by simp only [hpoly,map_sum,map_smul,same]
        _≤∑a:PhysicalOccupationShell n k,‖coeff i a.val • B a.val‖:=norm_sum_le _ _
        _=_:=by simp only [norm_smul,B.orthonormal.norm_eq_one,mul_one,coeff,norm_mul,Finset.mul_sum]
    have heightTempered:(((k+1:ℕ):ℝ)+1)^q≤(2:ℝ)^q*height^q := by
      rw [←mul_pow];apply pow_le_pow_left₀ (by positivity)
      dsimp only [height];push_cast;nlinarith only [Nat.cast_nonneg (α:=ℝ) k]
    have fold (i:Fin 2):mass q i k=height^q*∑a:PhysicalOccupationShell n k,‖B.repr ((h i).toLp 2 volume) a.val‖ := by
      dsimp only [mass];rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      have eq:physicalOccupationHeight a.val=height:=by dsimp [physicalOccupationHeight,height];rw [a.property];push_cast;ring
      rw [eq,mul_comm]
    have sums:=Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin 2) _↦count i)
    calc
      _≤R*(((k+1:ℕ):ℝ)+1)^q*‖S (u k)‖:=semin (k+1) (u k) (degree k)
      _≤(R*((2:ℝ)^q*height^q))*(K*∑i:Fin 2,(‖Z‖*∑a:PhysicalOccupationShell n k,‖B.repr ((h i).toLp 2 volume) a.val‖)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left heightTempered nonneg)
          ((bound k).trans (mul_le_mul_of_nonneg_left sums positive.le)) (norm_nonneg _)
          (mul_nonneg nonneg (mul_nonneg (by positivity) (pow_nonneg hheight _)))
      _=R₀*∑i:Fin 2,mass q i k:=by simp only [fold,←Finset.mul_sum];dsimp [R₀];ring
  have paid (w j:ℕ):Summable (fun k↦SchwartzMap.seminorm ℂ w j (piece k)) := by
    obtain ⟨R,hR,semin⟩ := physical_cut_seminorm_price B S same w j
    exact ((totalHas _).summable.mul_left _).of_nonneg_of_le
      (fun _↦apply_nonneg _ _) (major w j R hR semin)
  obtain ⟨X,sum,prices⟩:=physical_schwartz_hasSum piece paid
  refine ⟨X,?_,⟨piece,sum,fun k j↦⟨paid k j,prices k j⟩⟩,?_⟩
  · intro i
    have term (k:ℕ):op i (piece k)=∑a:PhysicalOccupationShell n k,coeff i a.val • physicalCartesianMode a.val := by
      change physicalSchwartzRow m (U.col i) false (physicalGaussianMode (u k))=_
      rw [(physicalSchwartzRow_mode _ _ _).1,read k i]
      change physicalGaussianPolynomialMap (∑a:PhysicalOccupationShell n k,coeff i a.val • tensorHermiteMode a.val)=_
      simp only [map_sum,map_smul];rfl
    have sent:=sum.mapL (op i)
    simp only [term] at sent
    exact sent.unique (physical_shell_group _ _ (expansion i))
  · intro w j R hR semin
    let q:=n+(n+w+j)
    let fee:=R*(2:ℝ)^q*K*‖Z‖
    have hs : HasSum (fun k:ℕ ↦ fee * ∑ i : Fin 2,mass q i k)
        (fee * ∑ i : Fin 2,∑' α:Fin n→ℕ,‖B.repr ((h i).toLp 2 volume) α‖*physicalOccupationHeight α^q) :=
      (totalHas q).mul_left fee
    rw [←formula]
    exact (prices w j).trans (((paid w j).tsum_le_tsum (major w j R hR semin) hs.summable).trans_eq hs.tsum_eq)

theorem physical_schwartz_closed_row_primitive (m:ℝ) (hm:0<m) (U:Matrix (Fin n) (Fin 2) ℂ)
    (gram:(twoColumnGram U).PosDef) (h:Fin 2→SchwartzMap Model ℂ)
    (compatible:physicalSchwartzRow m (U.col 0) false (h 1)=
      physicalSchwartzRow m (U.col 1) false (h 0)) :
    ∃ X:SchwartzMap Model ℂ, (∀i,physicalSchwartzRow m (U.col i) false X=h i) ∧
      ∃ piece:ℕ→SchwartzMap Model ℂ,HasSum piece X ∧
        ∀k j:ℕ,Summable (fun d↦SchwartzMap.seminorm ℂ k j (piece d)) ∧
          SchwartzMap.seminorm ℂ k j X≤∑'d,SchwartzMap.seminorm ℂ k j (piece d) := by
  obtain ⟨B,original,weighted⟩ := physical_schwartz_hermite_weighted_squares (n:=n)
  obtain ⟨S,inj,actual,_⟩ := physical_hermite_number_symmetric (n:=n)
  obtain ⟨X,eqn,series,_⟩ := physical_schwartz_closed_row_primitive_measured B S inj original actual
    (fun f v ↦ by obtain ⟨g,hg,_⟩ := weighted f v; exact ⟨g,hg⟩) m hm U gram h compatible
  exact ⟨X,eqn,series⟩


/-- For the actual selected positive-frequency mark, both forced rows hold as equalities
of physical Schwartz fields, with the same chirp-free Cartesian coordinates throughout. -/
theorem MaterialHaarRoom.pure_draw_schwartz_pair
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)}
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    {N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁} {y:Model}
    (P:MaterialHaarRoom law body N₁ y) (j:Fin P.count) (z:Model) (hz:z∈P.window)
    (t:body (P.sheet j) (P.arity j)) {ε₀:ℝ} (positive:0<ε₀)
    (selected:Endpoint.SpectralSeparated (P.fieldRatio j z t) ε₀) (m:ℝ) (hm:0<m)
    (g:Fin 2→SchwartzMap Model ℂ) :
    let field:=P.original j
    let point:=(z,field.offset z+P.samplingRadius • t.val)
    let pair:=nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
      (field.frequency point) (field.angular.right point) (field.angular.left point)
    let U:=sqrtWeightedColumns (phaseImaginaryWeight (field.angular.hessian point)) pair.1
    ∃X Y:SchwartzMap Model ℂ,(∀i,physicalSchwartzRow m (U.col i) false X-
      physicalSchwartzRow m (U.col i) true Y=g i) ∧
      ∃piece:ℕ→SchwartzMap Model ℂ,HasSum piece X ∧ ∀k l:ℕ,
        Summable (fun d↦SchwartzMap.seminorm ℂ k l (piece d)) ∧
        SchwartzMap.seminorm ℂ k l X≤∑'d,SchwartzMap.seminorm ℂ k l (piece d) := by
  classical
  intro field point pair U
  let d:=fun i:Fin 2↦physicalSchwartzRow m (U.col i) false
  let a:=fun i:Fin 2↦physicalSchwartzRow m (U.col i) true
  obtain ⟨B,solve⟩:=P.pure_draw_schwartz_curl j z hz t positive selected
  obtain ⟨Y,_,eqn,_⟩:=solve m hm (d 0 (g 1)-d 1 (g 0))
  change d 1 (a 0 Y)-d 0 (a 1 Y)=d 0 (g 1)-d 1 (g 0) at eqn
  let h:=fun i:Fin 2↦g i+a i Y
  have closed:d 0 (h 1)=d 1 (h 0) := by
    dsimp only [h];rw [map_add,map_add]
    simpa only [add_comm,add_left_comm,add_assoc] using (sub_eq_sub_iff_add_eq_add.mp eqn).symm
  have data:=field.angular.physical point (field.inside z hz t)
  have gram:twoColumnGram U=phaseRowGram pair.1 pair.2:=
    sqrtWeightedColumns_gram_eq_phaseRowGram (field.angular.hessian point) pair.1 pair.2
      data.2.2.1 data.2.2.2.1 data.2.2.2.2.1.posSemidef
  have definite:(twoColumnGram U).PosDef:=gram.symm ▸ data.2.2.2.2.2.2.1
  obtain ⟨X,rows,rest⟩:=physical_schwartz_closed_row_primitive m hm U definite h closed
  exact ⟨X,Y,fun i↦by rw [rows i];exact add_sub_cancel_right _ _,rest⟩

end PhysicalHermitePrimitive

#print axioms physical_schwartz_closed_row_primitive
#print axioms MaterialHaarRoom.pure_draw_schwartz_pair

end RegisteredAddressPairs
end FirstReachedDensity
end
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
