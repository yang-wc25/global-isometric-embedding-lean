import CriticalEmbedding.Coefficients.Shape.HermiteSeminorms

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

section ActualHermiteWhitening

open Matrix CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped MatrixOrder ComplexOrder RealInnerProductSpace

/-- The scalar quadratic evaluated by the selected packet is the real matrix
quadratic of its original imaginary Hessian in the same offset coordinates. -/
private theorem physical_damping_matrix (H:Matrix (Fin n) (Fin n) ℂ) (u v:Model) :
    markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u v =
      inner ℝ u (Matrix.toEuclideanCLM (H.map Complex.im) v) := by
  rw [markHessianForm_apply,materialPhaseBilinear_apply,Matrix.inner_toEuclideanCLM]
  change ((fun i:Fin n↦(u i:ℂ)) ⬝ᵥ
    H *ᵥ (fun i:Fin n↦(v i:ℂ))).im=_
  simp [Matrix.mulVec,dotProduct,Complex.mul_im,Finset.mul_sum]

/-- A real positive square root complexifies to the positive square root used
in the actual two-column symbol. The fourth root witnesses complex positivity. -/
private theorem physical_imaginary_square_root (H:Matrix (Fin n) (Fin n) ℂ)
    (positive:(H.map Complex.im).PosDef) :
    CFC.sqrt (phaseImaginaryWeight H) =
      (CFC.sqrt (H.map Complex.im)).map Complex.ofRealHom := by
  let A:=H.map Complex.im
  let S:=CFC.sqrt A
  let V:=CFC.sqrt S
  have sS:S*S=A:=by simpa [S,pow_two] using CFC.sq_sqrt A positive.posSemidef.nonneg
  have vV:V*V=S:=by simpa [V,pow_two] using CFC.sq_sqrt S (CFC.sqrt_nonneg A)
  have herm: (V.map Complex.ofRealHom)ᴴ=V.map Complex.ofRealHom := by
    ext i j
    have he:V j i=V i j:=congrFun (congrFun (CFC.sqrt_nonneg S).posSemidef.isHermitian.isSymm i) j
    simp [Matrix.conjTranspose_apply,he]
  apply CFC.sqrt_unique
  · change S.map Complex.ofRealHom * S.map Complex.ofRealHom = A.map Complex.ofRealHom
    rw [← Matrix.map_mul,sS]
  · change 0≤S.map Complex.ofRealHom
    calc
      0 ≤ (V.map Complex.ofRealHom)ᴴ * V.map Complex.ofRealHom :=
        (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
      _ = S.map Complex.ofRealHom := by rw [herm,←Matrix.map_mul,vV]

/-- The real whitening is constructed from the original two-jet; it reads
the original complex column weight and the packet's quadratic Gaussian. -/
theorem physical_packet_whitening (H:Matrix (Fin n) (Fin n) ℂ)
    (symmetric:H.transpose=H) (imaginary:(phaseImaginaryWeight H).PosDef)
    (m:ℝ) (positive:0<m) :
    let A:=H.map Complex.im
    let S:=CFC.sqrt A
    let Q:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    ∃ e:Model≃L[ℝ]Model,
      (∀x,e x=Real.sqrt (2*m) • Matrix.toEuclideanCLM S x) ∧
      (∀x,‖e x‖^2=(2*m)*Q x x) ∧
      (∀(X:Matrix (Fin n) (Fin 2) ℂ),sqrtWeightedColumns (phaseImaginaryWeight H) X=
        S.map Complex.ofRealHom*X) ∧
      (∀x,Real.exp (-‖e x‖^2/4)=Real.exp (-(m/2)*Q x x)) := by
  intro A S Q
  have posQ:=markHessianForm_definite H (EuclideanSpace.equiv (Fin n) ℝ) symmetric imaginary
  have posA:A.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · apply Matrix.isHermitian_iff_isSymm.mpr
      ext i j
      exact congrArg Complex.im (congrFun (congrFun symmetric i) j)
    · intro x hx
      let u:Model:=WithLp.toLp 2 x
      have nz:u≠0 := by
        intro h
        apply hx
        exact congrArg WithLp.ofLp h
      have h:=posQ u nz
      rw [physical_damping_matrix,Matrix.inner_toEuclideanCLM] at h
      simpa only [star_trivial] using h
  let T:Model→L[ℝ]Model:=Matrix.toEuclideanCLM S
  have sq:S*S=A:=by simpa only [S,pow_two] using CFC.sq_sqrt A posA.posSemidef.nonneg
  have herm:S.IsHermitian:=(CFC.sqrt_nonneg A).posSemidef.isHermitian
  have adj:T.adjoint=T := by
    change star (Matrix.toEuclideanCLM S)=Matrix.toEuclideanCLM S
    rw [← map_star,herm.eq]
  have tt (x:Model): T (T x)=Matrix.toEuclideanCLM A x := by
    rw [←sq,map_mul]; rfl
  have normT (x:Model):‖T x‖^2=Q x x := by
    rw [←real_inner_self_eq_norm_sq,←ContinuousLinearMap.adjoint_inner_right,adj,tt]
    exact (physical_damping_matrix H x x).symm
  let L:Model→L[ℝ]Model:=Real.sqrt (2*m) • T
  have normL (x:Model) : ‖L x‖^2=(2*m)*Q x x := by
    dsimp only [L];rw [ContinuousLinearMap.smul_apply,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
      Real.sq_sqrt (by positivity),normT]
  have zeroOnly (x:Model) (hx:L x=0):x=0 := by
    by_contra bad
    have strictly:0<(2*m)*Q x x:=mul_pos (by positivity) (posQ x bad)
    have z:=normL x
    rw [hx,norm_zero,zero_pow (by decide : 2≠0)] at z
    exact (lt_irrefl 0) (strictly.trans_eq z.symm)
  have inj:Function.Injective L:=fun x y h↦sub_eq_zero.mp (zeroOnly (x-y) (by rw [map_sub,h,sub_self]))
  let e:Model≃L[ℝ]Model:=(LinearEquiv.ofBijective L.toLinearMap
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) rfl).mp inj⟩).toContinuousLinearEquiv
  refine ⟨e,fun _↦rfl,normL,fun X↦?_,fun x↦?_⟩
  · unfold sqrtWeightedColumns
    rw [physical_imaginary_square_root H posA]
  · rw [show ‖e x‖^2=(2*m)*Q x x from normL x]
    congr 1;ring

/-- Both operator norms follow from the paid value bounds for the same
quadratic form. The lower floor also controls the inverse normalization. -/
theorem physical_whitening_norms (Q:Model→L[ℝ]Model→L[ℝ]ℝ)
    (e:Model≃L[ℝ]Model) (m floor cap:ℝ) (hm:0<m) (hf:0<floor)
    (hc:0≤cap) (identity:∀x,‖e x‖^2=(2*m)*Q x x)
    (lo:∀x,floor*‖x‖^2≤Q x x) (hi:‖Q‖≤cap) :
    ‖e.toContinuousLinearMap‖≤Real.sqrt (2*m*cap) ∧
    ‖e.symm.toContinuousLinearMap‖≤(Real.sqrt (2*m*floor))⁻¹ := by
  have hiQ (x:Model):Q x x≤cap*‖x‖^2 := by
    calc
      Q x x ≤ ‖Q x x‖ := le_abs_self _
      _ ≤ ‖Q x‖*‖x‖ := (Q x).le_opNorm x
      _ ≤ (cap*‖x‖)*‖x‖ := by
        exact mul_le_mul_of_nonneg_right ((Q.le_opNorm x).trans
          (mul_le_mul_of_nonneg_right hi (norm_nonneg x))) (norm_nonneg x)
      _ = _ := by ring
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    change ‖e x‖≤_
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [identity,mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hiQ x) (by positivity)
  · let r:=Real.sqrt (2*m*floor)
    have hr:0<r:=Real.sqrt_pos.mpr (by positivity)
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le)
    intro x
    change ‖e.symm x‖≤r⁻¹*‖x‖
    rw [inv_mul_eq_div,le_div_iff₀ hr]
    apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hr.le) (norm_nonneg _)).mp
    rw [mul_pow,show r^2=2*m*floor from Real.sq_sqrt (by positivity)]
    have less:=mul_le_mul_of_nonneg_left (lo (e.symm x)) (mul_nonneg (by norm_num) hm.le)
    have value:=identity (e.symm x)
    rw [e.apply_symm_apply] at value
    rw [value]
    calc
      _ = (2*m)*(floor*‖e.symm x‖^2) := by ring
      _ ≤ _ := less

/-- Select the determinant fee before the particular matrix or label. It pays
both square-root Jacobians required by a unitary normalization of the two
opposite changes of variables. -/
theorem physical_whitening_jacobian_price (R:ℝ) :
    ∃ fee:ℝ,1≤fee ∧ ∀e:Model≃L[ℝ]Model,‖e.toContinuousLinearMap‖≤R →
      ‖e.symm.toContinuousLinearMap‖≤R →
      Real.sqrt |LinearMap.det e.toLinearEquiv.toLinearMap|≤fee ∧
      (Real.sqrt |LinearMap.det e.toLinearEquiv.toLinearMap|)⁻¹≤fee := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let det (L:Model→L[ℝ]Model):=LinearMap.det L.toLinearMap
  have continuous:Continuous det := by
    simp only [det,←LinearMap.det_toMatrix b,Matrix.det_apply']
    have entry (i j:Fin n):Continuous (fun L:Model→L[ℝ]Model↦
        LinearMap.toMatrix b b L.toLinearMap i j) := by
      change Continuous (fun L:Model→L[ℝ]Model↦(L (b j)) i)
      exact (EuclideanSpace.proj i).continuous.comp (ContinuousLinearMap.apply ℝ Model (b j)).continuous
    fun_prop
  obtain ⟨C,bound⟩:=(isCompact_closedBall (0:Model→L[ℝ]Model) R).bddAbove_image
    ((Real.continuous_sqrt.comp continuous.abs).continuousOn)
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  have paid (L:Model→L[ℝ]Model) (h:‖L‖≤R):Real.sqrt |det L|≤max 1 C :=
    (bound ⟨L,by simpa only [Metric.mem_closedBall,dist_zero_right] using h,rfl⟩).trans (le_max_right _ _)
  intro e fwd bwd
  refine ⟨paid e fwd,?_⟩
  have other:=paid e.symm bwd
  simpa only [det,ContinuousLinearEquiv.det_coe_symm,abs_inv,Real.sqrt_inv] using other

/-- The square root of the original determinant gives exactly the Lebesgue
normalization of the frozen spatial profile. -/
theorem physical_whitening_energy (e:Model≃L[ℝ]Model) (f:SchwartzMap Model ℂ) :
    let J:=|LinearMap.det e.toLinearEquiv.toLinearMap|
    0<J ∧ (∫x:Model,‖(Real.sqrt J:ℂ)*f (e x)‖^2)=∫x:Model,‖f x‖^2 := by
  intro J
  have jp:0<J:=abs_pos.mpr (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  refine ⟨jp,?_⟩
  have pull:(∫x:Model,‖f (e x)‖^2)=J⁻¹*(∫x:Model,‖f x‖^2) := by
    rw [← integral_map e.continuous.measurable.aemeasurable
      ((f.continuous.norm.pow 2).aestronglyMeasurable (μ:=Measure.map e volume))]
    rw [show Measure.map e volume=ENNReal.ofReal J⁻¹ • (volume:Measure Model) by
      simpa only [J,abs_inv] using
        (map_linearMap_addHaar_eq_smul_addHaar (volume:Measure Model)
          (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero)]
    rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr jp.le),smul_eq_mul]
  simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg J),
    mul_pow,Real.sq_sqrt jp.le]
  rw [integral_const_mul,pull,←mul_assoc,mul_inv_cancel₀ jp.ne',one_mul]

/-- The selected room supplies the genuine whitening and the normalized physical
two-row inverse from its original Gaussian floor, upper bound, and actual angular draw. -/
theorem MaterialHaarRoom.pure_draw_whitened_pair
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)}
    {F₁:M→Target} {e₁:OpenPartialHomeomorph M Model} {σ₁:ℝ}
    {N₁:NormalMeanChart Vg qFrame F₁ e₁ σ₁} {y:Model}
    (P:MaterialHaarRoom law body N₁ y) (j:Fin P.count) (z:Model) (hz:z∈P.window)
    (t:body (P.sheet j) (P.arity j)) {ε₀:ℝ} (positive:0<ε₀)
    (selected:Endpoint.SpectralSeparated (P.fieldRatio j z t) ε₀) (m:ℝ) (hm:0<m)
    {floor cap:ℝ} (lower:0<floor) (upper:0≤cap)
    (paid:P.PolynomialGaussianBounds P.samplingRadius floor cap)
    (g:Fin 2→SchwartzMap Model ℂ) :
    let field:=P.original j
    let pt:=(z,field.offset z+P.samplingRadius • t.val)
    let mark:=P.sheetPolynomial j 1 pt 0
    let raw:=field.angular.hessian pt
    let pair:=nativePhysicalPair N₁.stress (N₁.metric z) P.basis (N₁.row z) (fderiv ℝ N₁.row z)
      (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
    let U:=sqrtWeightedColumns (phaseImaginaryWeight raw) pair.1
    ∃e:Model≃L[ℝ]Model,
      U=(CFC.sqrt (raw.map Complex.im)).map Complex.ofRealHom*pair.1 ∧
      (∀x,e x=Real.sqrt (2*m) • Matrix.toEuclideanCLM (CFC.sqrt (raw.map Complex.im)) x) ∧
      (∀x,‖e x‖^2=(2*m)*mark.damping x x) ∧
      ‖e.toContinuousLinearMap‖≤Real.sqrt (2*m*cap) ∧
      ‖e.symm.toContinuousLinearMap‖≤(Real.sqrt (2*m*floor))⁻¹ ∧
      let J:=|LinearMap.det e.toLinearEquiv.toLinearMap|
      let transport:=physicalSchwartzTransport m 0 mark.chirp e (0:Model)
      let inverse:=physicalSchwartzUntransport m 0 mark.chirp e (0:Model)
      ∃X Y:SchwartzMap Model ℂ,
        (∀i,transport (physicalSchwartzRow m (U.col i) false (inverse X)-
               physicalSchwartzRow m (U.col i) true (inverse Y))=g i) ∧
        (∀f:SchwartzMap Model ℂ,(∫x:Model,‖(Real.sqrt J:ℂ)*transport f x‖^2)=∫x:Model,‖f x‖^2) := by
  intro field pt mark raw pair U
  have data:=field.angular.physical pt (field.inside z hz t)
  obtain ⟨e,read,energy,columns,_⟩:=physical_packet_whitening raw data.2.2.1 data.2.2.2.2.1 m hm
  have energy' (x:Model):‖e x‖^2=(2*m)*mark.damping x x := by
    simpa only [mark,MaterialHaarRoom.sheetPolynomial,one_smul,field,raw,pt] using energy x
  have material:=paid z hz j P.samplingRadius ⟨P.radius_pos.le,le_rfl⟩ t 0
  have capQ:‖mark.damping‖≤cap := by
    apply le_trans _ material.2
    exact (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨fwd,bwd⟩:=physical_whitening_norms mark.damping e m floor cap hm lower upper energy' material.1 capQ
  refine ⟨e,columns pair.1,read,energy',fwd,bwd,?_⟩
  intro J transport inverse
  obtain ⟨X,Y,solve,_⟩:=P.pure_draw_schwartz_pair j z hz t positive selected m hm (fun i↦inverse (g i))
  refine ⟨transport X,transport Y,?_,?_⟩
  · intro i
    dsimp only [transport,inverse]
    rw [physicalSchwartzUntransport_transport,physicalSchwartzUntransport_transport]
    rw [solve i]
    exact physicalSchwartzTransport_untransport _ _ _ _ _ _
  · intro f
    have equality (x:Model):‖(Real.sqrt J:ℂ)*transport f x‖=‖(Real.sqrt J:ℂ)*f (e x)‖ := by
      simp only [transport,physicalSchwartzTransport_apply,sub_zero,norm_mul,physicalSchwartzChirp_norm,one_mul]
    simp_rw [equality]
    exact (physical_whitening_energy e f).2

end ActualHermiteWhitening

#print axioms physical_whitening_jacobian_price
#print axioms MaterialHaarRoom.pure_draw_whitened_pair

section ActualPureQuarticSource

open CriticalEmbedding.Convergence CriticalEmbedding.Endpoint CriticalEmbedding.NewBatch09
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open Manifold IsManifold

variable {Letter:Type*} [DecidableEq Letter]
local notation "Wordₛ" => Letter →₀ ℤ

private theorem pure_slot_velocity_regular {W:QuarticWeight n M} (carrier:WeightCarrierTable W)
    (chart:OpenPartialHomeomorph M Model) (he:chart∈maximalAtlas IM ∞ M)
    {O:Set Model} (opened:IsOpen O) (inside:O⊆chart.target)
    (imag:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (W.imagField i))
    (phase:∀i,ContDiffOn ℝ ∞ (carrier.phase i) O) (s:Option (Fin W.count)) (u:Model) :
    ContDiffOn ℝ ∞ (fun z↦realVelocityCoefficients carrier chart z u s) O := by
  have velocity (f:M→Target) (hf:ContMDiff IM 𝓘(ℝ,Target) ∞ f) :
      ContDiffOn ℝ ∞ (fun z↦weightChartVelocity chart f z u) O := by
    have repr:=((hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).contDiffOn).mono inside
    apply ((repr.fderiv_of_isOpen opened (m:=∞) (by simp)).clm_apply (g:=fun _:Model↦u) contDiffOn_const).congr
    intro z hz
    exact (fderiv_chart_repr_apply f chart he (inside hz) (hf.contMDiffAt.mdifferentiableAt (by simp)) u).symm
  have rf:ContMDiff IM 𝓘(ℝ,Target) ∞ (weightRealSlot W s) := by
    cases s with | none => exact W.meanSmooth | some i => exact W.realSmooth i
  have ifld:ContMDiff IM 𝓘(ℝ,Target) ∞ (weightImagSlot W s) := by
    cases s with | none => exact contMDiff_const | some i => exact imag i
  have cf:ContDiffOn ℝ ∞ (weightPhaseSlot carrier.phase s) O := by
    cases s with | none => exact contDiffOn_const | some i => exact phase i
  have inv:=cf.inv (fun z _↦carrier.slot_ne_zero s z)
  let a:=fun z↦(weightPhaseSlot carrier.phase s z)⁻¹
  have re:=Complex.reCLM.contDiff.comp_contDiffOn inv
  have im:=Complex.imCLM.contDiff.comp_contDiffOn inv
  let vr:=fun z↦weightChartVelocity chart (weightRealSlot W s) z u
  let vi:=fun z↦weightChartVelocity chart (weightImagSlot W s) z u
  have hr:=velocity _ rf
  have hi:=velocity _ ifld
  have eq (z:Model):realVelocityCoefficients carrier chart z u s =
      ((a z).re • vr z-(a z).im • vi z,(-(a z).im) • vr z-(a z).re • vi z):=by
    rw [←fullIntegerVelocityOperators_apply carrier chart z u s]
    rfl
  simp_rw [eq]
  exact ((re.smul hr).sub (im.smul hi)).prodMk ((im.neg.smul hr).sub (re.smul hi))

private theorem pure_gram_binary_regular {A B:QuarticWeight n M}
    {pa:WeightCarrierTable A} {pb:WeightCarrierTable B}
    (ka:LiftedWeightCarriers pa Wordₛ) (kb:LiftedWeightCarriers pb Wordₛ)
    (chart:OpenPartialHomeomorph M Model) (he:chart∈maximalAtlas IM ∞ M)
    {O:Set Model} (opened:IsOpen O) (inside:O⊆chart.target)
    (ia:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (A.imagField i))
    (ib:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (B.imagField i))
    (sa:∀i,ContDiffOn ℝ ∞ (pa.phase i) O) (sb:∀i,ContDiffOn ℝ ∞ (pb.phase i) O)
    (w:Wordₛ) :
    ContDiffOn ℝ ∞ (fun z↦integerGramBinary ka kb chart z w) O := by
  classical
  have left (u:Model) (a:Option (Fin A.count)⊕Option (Fin B.count)):
      ContDiffOn ℝ ∞ (fun z↦jointLeftVelocity (B:=B) pa chart z u a) O := by
    cases a with
    | inl a => exact pure_slot_velocity_regular pa chart he opened inside ia sa a u
    | inr a => exact contDiffOn_const
  have right (u:Model) (a:Option (Fin A.count)⊕Option (Fin B.count)):
      ContDiffOn ℝ ∞ (fun z↦jointRightVelocity (A:=A) pb chart z u a) O := by
    cases a with
    | inl a => exact contDiffOn_const
    | inr a => exact pure_slot_velocity_regular pb chart he opened inside ib sb a u
  let b:=nativeSlotBasis n
  have both (u v:Model) :
      ContDiffOn ℝ ∞ (fun z↦(physicalGramCoefficients ka kb chart z u v).1 w) O ∧
      ContDiffOn ℝ ∞ (fun z↦(physicalGramCoefficients ka kb chart z u v).2 w) O := by
    constructor <;>
      simp only [physicalGramCoefficients,trigGramCoefficients,Prod.fst_sum,Prod.snd_sum,
        Finsupp.finsetSum_apply,Finsupp.add_apply,Finsupp.single_apply] <;>
      apply ContDiffOn.sum (s:=Finset.univ) <;> intro i _ <;>
      apply ContDiffOn.sum (s:=Finset.univ) <;> intro j _ <;>
      have li := (left u i).fst <;> have lj := (left u i).snd <;>
      have ri := (right v j).fst <;> have rj := (right v j).snd <;>
      by_cases hd:jointVelocityLabels ka kb i-jointVelocityLabels ka kb j=w <;>
      by_cases hs:jointVelocityLabels ka kb i+jointVelocityLabels ka kb j=w <;>
      simp only [hd,hs,if_false,if_true] <;> fun_prop
  let re:=fun z (ij:Fin n×Fin n)↦(physicalGramCoefficients ka kb chart z (b ij.1) (b ij.2)).1 w
  let im:=fun z (ij:Fin n×Fin n)↦(physicalGramCoefficients ka kb chart z (b ij.1) (b ij.2)).2 w
  apply ((materialSlotForm_smooth re (fun i j↦(both (b i) (b j)).1)).prodMk
    (materialSlotForm_smooth im (fun i j↦(both (b i) (b j)).2))).congr
  intro z _
  apply Prod.ext <;> apply chartForm_eq_of_slots <;> intro i j <;> rw [materialSlotForm_read]
  · exact (integerGramBinary_apply ka kb chart z (b i) (b j) w).1
  · exact (integerGramBinary_apply ka kb chart z (b i) (b j) w).2

theorem pure_quartic_binary_regular {A B C:QuarticWeight n M}
    {pa:WeightCarrierTable A} {pb:WeightCarrierTable B} {pc:WeightCarrierTable C}
    (ka:LiftedWeightCarriers pa Wordₛ) (kb:LiftedWeightCarriers pb Wordₛ) (kc:LiftedWeightCarriers pc Wordₛ)
    (chart:OpenPartialHomeomorph M Model) (he:chart∈maximalAtlas IM ∞ M)
    {O:Set Model} (opened:IsOpen O) (inside:O⊆chart.target)
    (ia:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (A.imagField i))
    (ib:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (B.imagField i))
    (ic:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (C.imagField i))
    (sa:∀i,ContDiffOn ℝ ∞ (pa.phase i) O) (sb:∀i,ContDiffOn ℝ ∞ (pb.phase i) O)
    (sc:∀i,ContDiffOn ℝ ∞ (pc.phase i) O) (w:Wordₛ) (j:Fin 3) :
    ContDiffOn ℝ ∞ (fun z↦quarticIntegerBinary ka kb kc chart z w j) O := by
  have aa:=pure_gram_binary_regular ka ka chart he opened inside ia ia sa sa w
  have ab:=pure_gram_binary_regular ka kb chart he opened inside ia ib sa sb w
  have ba:=pure_gram_binary_regular kb ka chart he opened inside ib ia sb sa w
  have ac:=pure_gram_binary_regular ka kc chart he opened inside ia ic sa sc w
  have ca:=pure_gram_binary_regular kc ka chart he opened inside ic ia sc sa w
  have bb:=pure_gram_binary_regular kb kb chart he opened inside ib ib sb sb w
  fin_cases j
  · exact aa.neg
  · exact (ab.add ba).neg
  · exact ((ac.add ca).add bb).neg

/-- Read both quadratures of the actual integer word before conjugating by
the Gaussian. The tests use the source metric projection at the displaced
material point. The compact mask acts once on each of the two readings. -/
theorem MaterialHaarRoom.pure_quartic_schwartz_source
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:Model) (hc:c∈P.window)
    (t:body (P.sheet j) (P.arity j)) (he:chart∈maximalAtlas IM ∞ M)
    {A B C:QuarticWeight n M} {pa:WeightCarrierTable A} {pb:WeightCarrierTable B} {pc:WeightCarrierTable C}
    (ka:LiftedWeightCarriers pa Wordₛ) (kb:LiftedWeightCarriers pb Wordₛ) (kc:LiftedWeightCarriers pc Wordₛ)
    (ia:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (A.imagField i))
    (ib:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (B.imagField i))
    (ic:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (C.imagField i))
    (sa:∀i,ContDiffOn ℝ ∞ (pa.phase i) (P.window∩chart.target))
    (sb:∀i,ContDiffOn ℝ ∞ (pb.phase i) (P.window∩chart.target))
    (sc:∀i,ContDiffOn ℝ ∞ (pc.phase i) (P.window∩chart.target))
    (χ:Model→ℝ) (smooth:ContDiff ℝ ∞ χ) (compact:HasCompactSupport χ)
    (support:tsupport χ⊆P.window∩chart.target)
    (label:Letter) (harmonic:ℤ) (grade:Fin 3) (d:ℝ) (hd:0<d) :
    let w:Wordₛ:=Finsupp.single label harmonic
    let field:=P.original j
    let left:=field.angular.left (c,field.offset c+P.samplingRadius • t.val)
    let rows:=quarticFoldedSourceRows N₁.stress ka kb kc chart chart w grade χ
    let test:=fun x i↦metricKernelProjection (N₁.metric x) (N₁.row x) (left i)
    ∃g:Fin 2→SchwartzMap Model ℂ,
      (∀i Y,let x:=c+d • Y
        g i Y=(((rows.1 x (test x i):ℝ):ℂ)+Complex.I*((rows.2 x (test x i):ℝ):ℂ))/2) ∧
      (∀x∈P.window,∀i,test x i∈(N₁.row x).ker) ∧
      (∀x∈P.window∩chart.target,∀u v,
        integerReturnPrincipal N₁.stress rows u v x=
          (χ x:ℂ)*(foldedIntegerSource (integerQuarticForcingTable ka kb kc chart u v x grade) w+
            foldedIntegerSource (integerQuarticForcingTable ka kb kc chart v u x grade) w)/2) := by
  intro word field left rows test
  let O:=P.window∩chart.target
  have op:IsOpen O:=P.openWindow.inter chart.open_target
  have binary:=fun a↦pure_quartic_binary_regular ka kb kc chart he op inter_subset_right ia ib ic sa sb sc a grade
  let H:=fun a z↦quarticIntegerBinary ka kb kc chart z a grade
  let re:=fun z↦integerFeedbackStressRead N₁.stress ((H word z).1+(H (-word) z).1)
  let im:=fun z↦integerFeedbackStressRead N₁.stress ((H (-word) z).2-(H word z).2)
  have reSmooth:ContDiffOn ℝ ∞ re O:=(integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn
    ((binary word).fst.add (binary (-word)).fst)
  have imSmooth:ContDiffOn ℝ ∞ im O:=(integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn
    ((binary (-word)).snd.sub (binary word).snd)
  have projections:=contDiffOn_metricKernelProjection N₁.metric N₁.row N₁.metricSmooth N₁.rowSmooth
    N₁.positive N₁.onto
  have inDomain:O⊆N₁.domain:=fun _ hx↦P.inDomain hx.1
  have tSmooth (i):ContDiffOn ℝ ∞ (fun z↦test z i) O :=
    (projections.mono inDomain).clm_apply contDiffOn_const
  let source (i:Fin 2) (z:Model):ℂ:=((re z (test z i):ℝ):ℂ)+Complex.I*((im z (test z i):ℝ):ℂ)
  have sSource i:ContDiffOn ℝ ∞ (source i) O :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (reSmooth.clm_apply (tSmooth i))).add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (imSmooth.clm_apply (tSmooth i))))
  let cut:=fun (i:Fin 2) z↦χ z • source i z
  have reg i:ContDiff ℝ ∞ (cut i) := ground_cut_extension O op _ (sSource i) χ smooth support
  have supp i:HasCompactSupport (cut i) := by
    apply compact.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport χ)
    exact fun z hz↦subset_tsupport χ (fun h↦hz (by simp [cut,h]))
  let div:Model≃L[ℝ]Model:=
    { toLinearEquiv := {
        toFun:=fun x↦d • x, invFun:=fun x↦d⁻¹ • x,
        left_inv:=fun x↦by simp [smul_smul,hd.ne'],
        right_inv:=fun x↦by simp [smul_smul,hd.ne'],
        map_add':=fun x y↦smul_add _ _ _, map_smul':=fun a x↦smul_comm _ _ _ }
      continuous_toFun:=by fun_prop
      continuous_invFun:=by fun_prop }
  let g:=fun i↦((1/2:ℂ) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ div
      (SchwartzMap.compSubConstCLM ℂ (-c) ((supp i).toSchwartzMap (reg i)))))
  let R:Model→Model:=(chart:M→Model) ∘ (chart.symm:Model→M)
  have localId {x:Model} (hx:x∈chart.target):R=ᶠ[𝓝 x] id:=
    (chart.open_target.mem_nhds hx).mono (fun z hz↦chart.right_inv hz)
  have same {x:Model} (hx:x∈chart.target):
      rows.1 x=χ x • re x ∧ rows.2 x=χ x • im x := by
    have der:fderiv ℝ R x=ContinuousLinearMap.id ℝ Model:=by rw [(localId hx).fderiv_eq,fderiv_id]
    have val:R x=x:=chart.right_inv hx
    change χ x • integerFeedbackStressRead _ (((H word (R x)).1+(H (-word) (R x)).1).bilinearComp
      (fderiv ℝ R x) (fderiv ℝ R x))=_ ∧
      χ x • integerFeedbackStressRead _ (((H (-word) (R x)).2-(H word (R x)).2).bilinearComp
      (fderiv ℝ R x) (fderiv ℝ R x))=_
    rw [der,val];exact ⟨rfl,rfl⟩
  refine ⟨g,?_,fun z hz i↦metricKernelProjection_mem (N₁.metric z) (N₁.positive z (P.inDomain hz))
    (N₁.row z) (N₁.onto z (P.inDomain hz)) _,?_⟩
  · intro i Y x
    change (1/2:ℂ)*cut i (d • Y- -c)=_
    rw [sub_neg_eq_add,add_comm (d • Y) c]
    change (1/2:ℂ)*cut i x=_
    by_cases h:x∈O
    · rw [(same h.2).1,(same h.2).2]
      simp [cut,source,Complex.real_smul,ContinuousLinearMap.smul_apply];ring
    · have zero:χ x=0:=image_eq_zero_of_notMem_tsupport (fun ht↦h (support ht))
      simp [cut,rows,quarticFoldedSourceRows,zero]
  · intro x hx u v
    have principal:=quarticFoldedSourceRows_principal N₁.stress ka kb kc chart chart word grade χ x u v
    change integerReturnPrincipal N₁.stress rows u v x=(χ x:ℂ)*
      (foldedIntegerSource (integerQuarticForcingTable ka kb kc chart (fderiv ℝ R x u) (fderiv ℝ R x v) (R x) grade) word+
       foldedIntegerSource (integerQuarticForcingTable ka kb kc chart (fderiv ℝ R x v) (fderiv ℝ R x u) (R x) grade) word)/2 at principal
    simpa only [(localId hx.2).fderiv_eq,fderiv_id,ContinuousLinearMap.id_apply,
      (show R x=x from chart.right_inv hx.2)] using principal

end ActualPureQuarticSource

#print axioms MaterialHaarRoom.pure_quartic_schwartz_source

section PhysicalOrdinaryReturnRows

open Matrix CriticalEmbedding.Endpoint CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped ComplexConjugate RealInnerProductSpace MatrixOrder

local notation "axisₛ" => (fun i:Fin n↦EuclideanSpace.single i (1:ℝ))

/-- A row of the frozen first-order operator after its linear carrier has
been stripped. Its multiplication coefficient is the corresponding actual
covector column of the physical phase equations. -/
def physicalOrdinaryStressRow (m:ℝ) (X F:Fin n→ℂ) (f:SchwartzMap Model ℂ) (x:Model) : ℂ :=
  (∑i,X i * fderiv ℝ (f:Model→ℂ) x (axisₛ i)) -
    Complex.I*(m:ℂ)*(∑i,F i*(x i:ℂ))*f x

private theorem physical_chirp_direction (m:ℝ) (B:Model→L[ℝ]Model→L[ℝ]ℝ)
    (symmetric:∀u v,B u v=B v u) (e:Model≃L[ℝ]Model) (f:SchwartzMap Model ℂ) (x v:Model) :
    let T:=physicalSchwartzTransport m 0 B e (0:Model)
    let phase:=physicalSchwartzChirp m 0 B x
    fderiv ℝ (T f:Model→ℂ) x v =
      phase*(fderiv ℝ (f:Model→ℂ) (e x) (e v)+Complex.I*(m:ℂ)*(B x v:ℂ)*f (e x)) := by
  intro T phase
  have qb:HasFDerivAt (fun y:Model↦B y y) (B x+B.flip x) x := by
    convert! B.hasFDerivAt.clm_apply (hasFDerivAt_id x) using 1
  have flip:B.flip x=B x:=ContinuousLinearMap.ext (fun v↦symmetric v x)
  have half:HasFDerivAt (fun y↦(1/2:ℝ)*B y y) (B x) x := by
    convert (qb.const_smul (1/2:ℝ)) using 1
    rw [flip,←two_smul ℝ (B x),smul_smul]
    norm_num
  let C:Model→L[ℝ]ℂ:=Complex.ofRealCLM.comp (B x)
  have hφ:HasFDerivAt (physicalSchwartzChirp m 0 B) (phase • ((Complex.I*(m:ℂ)) • C)) x := by
    have hh:HasFDerivAt (fun y:Model↦(((1/2:ℝ)*B y y:ℝ):ℂ)) C x :=
      Complex.ofRealCLM.hasFDerivAt.comp x half
    convert (hh.const_smul (Complex.I*(m:ℂ))).cexp using 1
    · funext y
      simp [physicalSchwartzChirp,physicalRealPhase,smul_eq_mul];push_cast;ring
    · simp [physicalSchwartzChirp,physicalRealPhase,phase,smul_eq_mul];push_cast;ring
  have composed:HasFDerivAt (fun y:Model↦f (e y))
      ((fderiv ℝ (f:Model→ℂ) (e x)).comp e.toContinuousLinearMap) x :=
    ((f.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt).comp x e.toContinuousLinearMap.hasFDerivAt
  have eq:(T f:Model→ℂ)=fun y↦physicalSchwartzChirp m 0 B y*f (e y):=by
    funext y;simp only [T,physicalSchwartzTransport_apply,sub_zero]
  rw [eq,(hφ.mul composed).fderiv]
  simp [C,phase,ContinuousLinearMap.comp_apply,smul_eq_mul];ring

theorem physical_coordinate_expand (L:Model→L[ℝ]ℂ) (x:Model) :
    L x=∑i,(x i:ℂ)*L (axisₛ i) := by
  let b:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h:=congrArg L (b.sum_repr x)
  simpa [b,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,map_sum,
    map_smul,Complex.real_smul] using h.symm

private theorem physical_weighted_dot (S:Matrix (Fin n) (Fin n) ℝ) (v:Fin n→ℂ)
    (r:ℝ) (e:Model≃L[ℝ]Model) (read:∀u,e u=r • Matrix.toEuclideanCLM S u)
    (L:Model→L[ℝ]ℂ) :
    ∑i,v i*L (e (axisₛ i))=(r:ℂ)*∑k,((S.map Complex.ofRealHom)*ᵥv) k*L (axisₛ k) := by
  have basis (i k:Fin n):(e (axisₛ i)) k=r*S k i := by
    rw [read]
    change r*(S *ᵥ (Pi.single i 1)) k=_
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  simp_rw [physical_coordinate_expand L (e (axisₛ _)),basis,Complex.ofReal_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Finset.sum_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem physical_mark_symmetric (H:Matrix (Fin n) (Fin n) ℂ)
    (symm:H.transpose=H) (part:ℂ→L[ℝ]ℝ) (u v:Model) :
    markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part u v=
      markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part v u := by
  apply congrArg part
  exact materialPhaseBilinear_symmetric H symm _ _

private theorem physical_whitening_inner (H:Matrix (Fin n) (Fin n) ℂ)
    (symm:H.transpose=H) (m:ℝ) (e:Model≃L[ℝ]Model)
    (mass:∀v,‖e v‖^2=(2*m)*markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM v v) (u v:Model) :
    inner ℝ (e u) (e v)=(2*m)*markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u v := by
  have h:=mass (u+v)
  simp only [map_add,ContinuousLinearMap.add_apply,←real_inner_self_eq_norm_sq,
    inner_add_left,inner_add_right] at h
  have hu:=mass u
  have hv:=mass v
  rw [←real_inner_self_eq_norm_sq] at hu hv
  rw [real_inner_comm (e u) (e v),physical_mark_symmetric H symm Complex.imCLM v u] at h
  linarith only [hu,hv,h]

private theorem physical_weighted_position (H:Matrix (Fin n) (Fin n) ℂ)
    (symmetric:H.transpose=H) (m:ℝ) (e:Model≃L[ℝ]Model)
    (S:Matrix (Fin n) (Fin n) ℝ) (read:∀u,e u=Real.sqrt (2*m) • Matrix.toEuclideanCLM S u)
    (energy:∀v,‖e v‖^2=(2*m)*markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM v v)
    (v:Fin n→ℂ) (x:Model) :
    (Real.sqrt (2*m):ℂ)*(∑k,((S.map Complex.ofRealHom)*ᵥv) k*((e x k:ℝ):ℂ)) =
      (2*(m:ℂ))*(∑i,v i*((markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM x (axisₛ i):ℝ):ℂ)) := by
  let eval:Model→L[ℝ]ℂ:=Complex.ofRealCLM.comp (innerSL ℝ (e x))
  have col (i:Fin n):eval (axisₛ i)=((e x i:ℝ):ℂ):=by
    simp [eval,ContinuousLinearMap.comp_apply,EuclideanSpace.inner_single_right]
  have pair (i:Fin n):eval (e (axisₛ i))=
      2*(m:ℂ)*((markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM x (axisₛ i):ℝ):ℂ):=by
    change ((inner ℝ (e x) (e (axisₛ i)):ℝ):ℂ)=_
    rw [physical_whitening_inner H symmetric m e energy];push_cast;ring
  have sum:=physical_weighted_dot S v (Real.sqrt (2*m)) e read eval
  simp only [col,pair] at sum
  rw [←sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _↦by ring)

private theorem physical_column_read (H:Matrix (Fin n) (Fin n) ℂ) (symm:H.transpose=H)
    (X F:Matrix (Fin n) (Fin 2) ℂ) (matched:H*X=F) (j:Fin 2) (x:Model) :
    let B:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    let Q:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
    ∑i,F i j*(x i:ℂ)=
      (∑k,X k j*(B x (axisₛ k):ℂ))+Complex.I*(∑k,X k j*(Q x (axisₛ k):ℂ)) := by
  intro B Q
  have hval (k:Fin n):((B x (axisₛ k):ℝ):ℂ)+Complex.I*((Q x (axisₛ k):ℝ):ℂ)=
      ∑i,(x i:ℂ)*H i k := by
    rw [show B x (axisₛ k)=(materialPhaseBilinear H (WithLp.ofLp x) (Pi.single k 1)).re from rfl,
      show Q x (axisₛ k)=(materialPhaseBilinear H (WithLp.ofLp x) (Pi.single k 1)).im from rfl,
      mul_comm Complex.I,Complex.re_add_im,materialPhaseBilinear_apply]
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  rw [←matched,Finset.mul_sum,←Finset.sum_add_distrib]
  simp_rw [show ∀ k:Fin n,X k j*(B x (axisₛ k):ℂ)+Complex.I*(X k j*(Q x (axisₛ k):ℂ))=
      X k j*((B x (axisₛ k):ℂ)+Complex.I*(Q x (axisₛ k):ℂ)) from fun _↦by ring,
    hval,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _↦Finset.sum_congr rfl (fun _ _↦by ring))

private theorem physical_row_value (m:ℝ) (a:Fin n→ℂ) (f:SchwartzMap Model ℂ) (x:Model) (up:Bool) :
    let b:=fun i↦if up then conj (a i) else a i
    let sign:ℂ:=if up then -1 else 1
    physicalSchwartzRow m a up f x=(Real.sqrt (2*m):ℂ)*
      ((∑i,b i*(x i:ℂ))*f x/2 + sign*(∑i,b i*fderiv ℝ (f:Model→ℂ) x (axisₛ i))) := by
  intro b sign
  have mulX (i:Fin n) : (SchwartzMap.smulLeftCLM ℂ (fun z:Model↦(z i:ℂ)/2) f) x =
      ((x i:ℂ)/2)*f x := physicalGaussianHalfCoordinate_apply i f x
  cases up <;>
    simp only [physicalSchwartzRow,b,sign,ite_false,ite_true,Bool.false_eq_true,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply,SchwartzMap.sum_apply,SchwartzMap.smul_apply,SchwartzMap.add_apply,
      SchwartzMap.sub_apply,smul_eq_mul,SchwartzMap.lineDerivOp_apply_eq_fderiv,
      mulX]
  all_goals
    congr 1
    simp only [Finset.sum_mul,div_eq_mul_inv,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- Conjugate the annihilation and creation operators on the same physical
Schwartz field. The term linear in the offset uses the actual covector column
through the graph equation H X = F. -/
theorem physical_ordinary_whitened_rows
    (H:Matrix (Fin n) (Fin n) ℂ) (symm:H.transpose=H)
    (X F:Matrix (Fin n) (Fin 2) ℂ) (matched:H*X=F)
    (m:ℝ) (e:Model≃L[ℝ]Model) (S:Matrix (Fin n) (Fin n) ℝ)
    (read:∀u,e u=Real.sqrt (2*m) • Matrix.toEuclideanCLM S u)
    (energy:∀u,‖e u‖^2=(2*m)*markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM u u)
    (j:Fin 2) (f:SchwartzMap Model ℂ) (x:Model) :
    let U:=S.map Complex.ofRealHom*X
    let B:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
    let T:=physicalSchwartzTransport m 0 B e (0:Model)
    T (physicalSchwartzRow m (U.col j) false f) x=physicalOrdinaryStressRow m (X.col j) (F.col j) (T f) x ∧
    T (physicalSchwartzRow m (U.col j) true f) x= -physicalOrdinaryStressRow m (fun i↦conj (X i j))
      (fun i↦conj (F i j)) (T f) x := by
  intro U B T
  let Q:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  let R:=Real.sqrt (2*m)
  let phase:=physicalSchwartzChirp m 0 B x
  let atX:=f (e x)
  let Du:=fun i↦fderiv ℝ (f:Model→ℂ) (e x) (axisₛ i)
  let Dt:=fun i↦fderiv ℝ (T f:Model→ℂ) x (axisₛ i)
  let sum (a b:Fin n→ℂ):ℂ:=∑i,a i*b i
  let y₀:=fun i:Fin n↦(x i:ℂ)
  let y₁:=fun i:Fin n↦(e x i:ℂ)
  let qr:=fun i:Fin n↦(B x (axisₛ i):ℂ)
  let qi:=fun i:Fin n↦(Q x (axisₛ i):ℂ)
  let a:=X.col j
  let c:=F.col j
  let b:=U.col j
  have transform (v:Fin n→ℂ):sum v Dt =
      phase*((R:ℂ)*sum ((S.map Complex.ofRealHom)*ᵥv) Du+
        Complex.I*(m:ℂ)*sum v qr*atX) := by
    have deriv:=fun i:Fin n↦physical_chirp_direction m B (physical_mark_symmetric H symm _) e f x (axisₛ i)
    have expanded:sum v Dt=phase*( (∑i,v i*fderiv ℝ (f:Model→ℂ) (e x) (e (axisₛ i)))+
        Complex.I*(m:ℂ)*sum v qr*atX) := by
      dsimp only [sum,Dt,atX,phase,qr,T]
      simp_rw [deriv]
      simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [expanded,physical_weighted_dot S v R e read]
    rfl
  have mulY (v:Fin n→ℂ):
      (R:ℂ)*sum ((S.map Complex.ofRealHom)*ᵥv) y₁ = 2*(m:ℂ)*sum v qi :=
    physical_weighted_position H symm m e S read energy v x
  have normal:sum c y₀=sum a qr+Complex.I*sum a qi:=physical_column_read H symm X F matched j x
  let starVec:=fun v:Fin n→ℂ↦fun i↦conj (v i)
  have starReal (v:Fin n→ℂ) (v₀:Fin n→ℝ):
      conj (sum v (fun i↦(v₀ i:ℂ)))=sum (starVec v) (fun i↦(v₀ i:ℂ)):=by
    simp [sum,starVec,map_sum]
  have conjugate:sum (starVec c) y₀=sum (starVec a) qr-Complex.I*sum (starVec a) qi:=by
    have v:=congrArg (starRingEnd ℂ) normal
    change conj (sum c y₀)=_ at v
    simpa only [map_add,map_mul,Complex.conj_I,y₀,qr,qi,starReal,neg_mul,sub_eq_add_neg] using v
  have mb:(S.map Complex.ofRealHom)*ᵥa=b:=rfl
  have mc:(S.map Complex.ofRealHom)*ᵥ(starVec a)=starVec b := by
    ext i;simp [starVec,a,b,U,Matrix.col,Matrix.mulVec,Matrix.mul_apply,dotProduct,map_sum]
  have s₀:=transform a
  have s₁:=transform (starVec a)
  have m₀:=mulY a
  have m₁:=mulY (starVec a)
  rw [mb] at s₀ m₀
  rw [mc] at s₁ m₁
  have restored:T f x=phase*atX:=by simp [T,phase,atX,physicalSchwartzTransport_apply]
  constructor
  · rw [physicalSchwartzTransport_apply,sub_zero,physical_row_value]
    change phase*((R:ℂ)*(sum b y₁*atX/2+1*sum b Du))=
      sum a Dt-Complex.I*(m:ℂ)*sum c y₀*(T f x)
    rw [restored,s₀,normal]
    linear_combination (norm := (ring_nf <;> simp [Complex.I_sq] <;> ring)) (phase*atX/2)*m₀
  · rw [physicalSchwartzTransport_apply,sub_zero,physical_row_value]
    change phase*((R:ℂ)*(sum (starVec b) y₁*atX/2+-1*sum (starVec b) Du))=
      -(sum (starVec a) Dt-Complex.I*(m:ℂ)*sum (starVec c) y₀*(T f x))
    rw [restored,s₁,conjugate]
    linear_combination (norm := (ring_nf; simp [Complex.I_sq]; ring)) (phase*atX/2)*m₁

/-- The original first-order equation on each of the two actual missing stress
rows. All functions and their Cartesian derivatives are in the physical
offset variable, and both coefficient columns come from the selected mark. -/
theorem MaterialHaarRoom.pure_draw_physical_rows
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:Model) (hc:c∈P.window)
    (t:body (P.sheet j) (P.arity j)) {ε₀:ℝ} (positive:0<ε₀)
    (selected:Endpoint.SpectralSeparated (P.fieldRatio j c t) ε₀) (m:ℝ) (hm:0<m)
    {floor cap:ℝ} (lower:0<floor) (upper:0≤cap)
    (paid:P.PolynomialGaussianBounds P.samplingRadius floor cap) (g:Fin 2→SchwartzMap Model ℂ) :
    let field:=P.original j
    let pt:=(c,field.offset c+P.samplingRadius • t.val)
    let pair:=nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
    ∃X Y:SchwartzMap Model ℂ,∀i y,
      physicalOrdinaryStressRow m (pair.1.col i) (pair.2.col i) X y+
        physicalOrdinaryStressRow m (fun a↦conj (pair.1 a i)) (fun a↦conj (pair.2 a i)) Y y=g i y := by
  intro field pt pair
  let H:=field.angular.hessian pt
  let S:=CFC.sqrt (H.map Complex.im)
  let mark:=P.sheetPolynomial j 1 pt 0
  let B:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.reCLM
  let Q:=markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) Complex.imCLM
  have hb:mark.chirp=B:=by simp [mark,MaterialHaarRoom.sheetPolynomial,B,H,field,pt]
  have hq:mark.damping=Q:=by simp [mark,MaterialHaarRoom.sheetPolynomial,Q,H,field,pt]
  obtain ⟨e,columns,read,mass,_,_,X,Y,rows,_⟩:=P.pure_draw_whitened_pair j c hc t positive selected m hm lower upper paid g
  have data:=field.angular.physical pt (field.inside c hc t)
  have first (i:Fin 2) (f:SchwartzMap Model ℂ) (y:Model):=
    physical_ordinary_whitened_rows H data.2.2.1 pair.1 pair.2 data.2.2.2.1 m e S read
      (fun z↦(mass z).trans (congrArg (fun V:Model→L[ℝ]Model→L[ℝ]ℝ↦(2*m)*V z z) hq)) i f y
  let inverse:=physicalSchwartzUntransport m 0 B e (0:Model)
  refine ⟨X,Y,fun i y↦?_⟩
  have actual:=congrArg (fun f:SchwartzMap Model ℂ↦f y) (rows i)
  change (physicalSchwartzTransport m 0 mark.chirp e (0:Model)
       (physicalSchwartzRow m _ false (physicalSchwartzUntransport m 0 mark.chirp e (0:Model) X)-
        physicalSchwartzRow m _ true (physicalSchwartzUntransport m 0 mark.chirp e (0:Model) Y))) y=g i y at actual
  rw [hb,columns,map_sub,SchwartzMap.sub_apply,(first i (inverse X) y).1,
    (first i (inverse Y) y).2,physicalSchwartzTransport_untransport,
    physicalSchwartzTransport_untransport,sub_neg_eq_add] at actual
  exact actual

/-- Solve the projected physical equations of the quartic table for one positive
integer return on the original letter. The right sides are evaluated before the
Gaussian inverse, using the spatial metric and the actual two input velocities. -/
theorem MaterialHaarRoom.pure_quartic_physical_rows
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:Model) (hc:c∈P.window)
    (t:body (P.sheet j) (P.arity j)) {ε₀:ℝ} (positive:0<ε₀)
    (selected:Endpoint.SpectralSeparated (P.fieldRatio j c t) ε₀)
    {floor cap:ℝ} (lower:0<floor) (upper:0≤cap) (paid:P.PolynomialGaussianBounds P.samplingRadius floor cap)
    {Letter:Type*} [DecidableEq Letter] (he:chart∈maximalAtlas IM ∞ M)
    {A B C:QuarticWeight n M} {pa:WeightCarrierTable A} {pb:WeightCarrierTable B} {pc:WeightCarrierTable C}
    (ka:LiftedWeightCarriers pa (Letter→₀ℤ)) (kb:LiftedWeightCarriers pb (Letter→₀ℤ))
    (kc:LiftedWeightCarriers pc (Letter→₀ℤ))
    (ia:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (A.imagField i))
    (ib:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (B.imagField i))
    (ic:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (C.imagField i))
    (sa:∀i,ContDiffOn ℝ ∞ (pa.phase i) (P.window∩chart.target))
    (sb:∀i,ContDiffOn ℝ ∞ (pb.phase i) (P.window∩chart.target))
    (sc:∀i,ContDiffOn ℝ ∞ (pc.phase i) (P.window∩chart.target))
    (χ:Model→ℝ) (smooth:ContDiff ℝ ∞ χ) (compact:HasCompactSupport χ)
    (support:tsupport χ⊆P.window∩chart.target)
    (label:Letter) (harmonic:ℤ) (hm:0<harmonic) (grade:Fin 3) (d:ℝ) (hd:0<d) :
    let w:Letter→₀ℤ:=Finsupp.single label harmonic
    let field:=P.original j
    let pt:=(c,field.offset c+P.samplingRadius • t.val)
    let pair:=nativePhysicalPair N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      (field.frequency pt) (field.angular.right pt) (field.angular.left pt)
    let rows:=quarticFoldedSourceRows N₁.stress ka kb kc chart chart w grade χ
    ∃X Y:SchwartzMap Model ℂ,∀i y,let z:=c+d • y
      let v:=metricKernelProjection (N₁.metric z) (N₁.row z) (field.angular.left pt i)
      physicalOrdinaryStressRow harmonic (pair.1.col i) (pair.2.col i) X y+
        physicalOrdinaryStressRow harmonic (fun a↦conj (pair.1 a i)) (fun a↦conj (pair.2 a i)) Y y=
          (((rows.1 z v:ℝ):ℂ)+Complex.I*((rows.2 z v:ℝ):ℂ))/2 := by
  intro w field pt pair rows
  obtain ⟨g,reading,_,_⟩:=P.pure_quartic_schwartz_source j c hc t he ka kb kc ia ib ic sa sb sc
    χ smooth compact support label harmonic grade d hd
  obtain ⟨X,Y,solve⟩:=P.pure_draw_physical_rows j c hc t positive selected harmonic
    (by exact_mod_cast hm) lower upper paid g
  exact ⟨X,Y,fun i y↦(solve i y).trans (reading i y)⟩

end PhysicalOrdinaryReturnRows

#print axioms MaterialHaarRoom.pure_draw_physical_rows
#print axioms MaterialHaarRoom.pure_quartic_physical_rows

section PureOrdinaryComplement

open Module Matrix GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.SignedPencils.P04
open scoped ComplexOrder

/-- Positive definiteness of the measured row Gram separates the two actual
left stresses. The first table is real linear in each left stress. -/
private theorem ordinary_left_stresses_independent
    {S V W:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ι₀:Type*} [Fintype ι₀] [DecidableEq ι₀]
    (stress:S≃ₗ[ℝ]SymmetricSquare V) (metric:S≃L[ℝ]StrongDual ℝ S)
    (basis:Basis ι₀ ℝ V) (C:S→L[ℝ]W) (D₁:V→L[ℝ]S→L[ℝ]W)
    (ξ:StrongDual ℝ V) (right:Fin 2→StrongDual ℝ V) (left:Fin 2→S)
    (H:Matrix ι₀ ι₀ ℂ) (physical:NativePhysicalSampleAt stress metric basis C D₁ ξ right left H) :
    LinearIndependent ℝ (fun i:Fin 2↦(⟨left i,(physical.2.1 i).1⟩:C.ker)) := by
  classical
  let columns:=nativePhysicalPair stress metric basis C D₁ ξ right left
  let x (u:Fin 2) (k:ι₀):S→ₗ[ℝ]ℝ:=
    (basis.coord k).comp (contractionKernelCovectorOperator stress.toLinearMap (right u)).toLinearMap
  have read (k:ι₀) (i:Fin 2):
      columns.1 k i=Complex.mk (x 0 k (left i)) (x 1 k (left i)) := by
    simp only [columns,nativePhysicalPair,openedRightTable,physicalRightColumns,
      Fintype.linearCombination_apply_single,one_smul,fullShapeJetTable,fullShapeJetTableFor]
    rfl
  have independent:LinearIndependent ℝ left:=by
    apply Fintype.linearIndependent_iff.mpr
    intro coeff relation
    let v:Fin 2→ℂ:=fun i↦(coeff i:ℂ)
    have zero (u:Fin 2) (k:ι₀):∑i,coeff i*x u k (left i)=0:=by
      simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg (x u k) relation
    have xv:columns.1 *ᵥ v=0:=by
      funext k
      apply Complex.ext
      · simpa [Matrix.mulVec,dotProduct,v,read,Complex.re_sum,mul_comm] using zero 0 k
      · simpa [Matrix.mulVec,dotProduct,v,read,Complex.im_sum,mul_comm] using zero 1 k
    have gram : (phaseRowGram columns.1 columns.2).PosDef:=physical.2.2.2.2.2.2.1
    have cancel:(phaseRowGram columns.1 columns.2) *ᵥ v=0:=by
      rw [phaseRowGram_eq_weighted H columns.1 columns.2 physical.2.2.1 physical.2.2.2.1,
        ←Matrix.mulVec_mulVec,xv,Matrix.mulVec_zero]
    have eq:v=0:=gram.mulVec_injective (cancel.trans (Matrix.mulVec_zero _).symm)
    intro i
    exact Complex.ofReal_eq_zero.mp (congrFun eq i)
  exact LinearIndependent.of_comp C.ker.subtype independent

/-- An exact section on the image of the frozen pencil. It is one continuous
linear operator on the whole dual, so both real parts of every residual and
all their Schwartz seminorms can use the same operator. -/
private theorem ordinary_complementary_section
    {K V:Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (symbol:V→ₗ[ℝ]StrongDual ℝ K) (q:Fin 2→K) (independent:LinearIndependent ℝ q)
    (left:∀v i,symbol v (q i)=0) (square:finrank ℝ V=finrank ℝ K)
    (corank:finrank ℝ symbol.ker=2) :
    ∃T:StrongDual ℝ K→L[ℝ]V,∀f:StrongDual ℝ K,
      (∀i,f (q i)=0) ↔ symbol (T f)=f := by
  classical
  let read:StrongDual ℝ K→ₗ[ℝ](Fin 2→ℝ):=LinearMap.pi
    (fun i↦(ContinuousLinearMap.apply ℝ ℝ (q i)).toLinearMap)
  let combine:=Fintype.linearCombination ℝ q
  let extract:=combine.leftInverse
  have recover (i:Fin 2):extract (q i)=Pi.single i 1:=by
    have eq:=LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr independent.fintypeLinearCombination_injective) (Pi.single i (1:ℝ))
    simpa only [extract,combine,Fintype.linearCombination_apply_single,one_smul] using eq
  have onto:Function.Surjective read:=by
    intro v
    let f:K→L[ℝ]ℝ:=∑i:Fin 2,v i • (ContinuousLinearMap.proj i).comp extract.toContinuousLinearMap
    refine ⟨f,funext fun i↦?_⟩
    change f (q i)=v i
    simp [f,ContinuousLinearMap.sum_apply,recover,Pi.single_apply]
  have included:symbol.range≤read.ker:=by
    rintro _ ⟨v,rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun i↦left v i)
  have rangeRead:finrank ℝ read.range=2:=by simp [LinearMap.range_eq_top.mpr onto]
  have dualDim:finrank ℝ K=finrank ℝ (StrongDual ℝ K):=
    (InnerProductSpace.toDual ℝ K).toContinuousLinearEquiv.toLinearEquiv.finrank_eq
  have eq:symbol.range=read.ker:=by
    apply Submodule.eq_of_le_of_finrank_eq included
    have h₁:=symbol.finrank_range_add_finrank_ker
    have h₂:=read.finrank_range_add_finrank_ker
    omega
  obtain ⟨select,hr⟩:=symbol.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (fun y↦by rcases y.property with ⟨x,hx⟩; exact ⟨x,Subtype.ext hx⟩))
  let T:StrongDual ℝ K→L[ℝ]V:=(select.comp symbol.range.subtype.leftInverse).toContinuousLinearMap
  refine ⟨T,fun f↦⟨fun h↦?_,fun h i↦?_⟩⟩
  · have hf:f∈symbol.range:=by rw [eq]; exact LinearMap.mem_ker.mpr (funext h)
    let u:symbol.range:=⟨f,hf⟩
    have back:=LinearMap.leftInverse_apply_of_inj symbol.range.ker_subtype u
    have choice:symbol.rangeRestrict (select u)=u:=DFunLike.congr_fun hr u
    change symbol (select (symbol.range.subtype.leftInverse f))=f
    rw [show symbol.range.subtype.leftInverse f=u from back]
    exact congrArg Subtype.val choice
  · rw [←h]
    exact left (T f) i

/-- The complement of the two transported stresses is precisely the image of
the original ordinary symbol. The same section solves the real and imaginary
residuals after multiplication by the positive harmonic's imaginary unit. -/
theorem MaterialHaarRoom.pure_draw_complementary_section
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:Model) (hc:c∈P.window)
    (t:body (P.sheet j) (P.arity j)) :
    let field:=P.original j
    let pt:=(c,field.offset c+P.samplingRadius • t.val)
    let ξ:=field.frequency pt
    let C:=N₁.row c
    let M₀:StrongDual ℝ Model→ₗ[ℝ]StrongDual ℝ C.ker:=mixedStressPencil N₁.stress C ξ
    let physical:=field.angular.physical pt (field.inside c hc t)
    let q:=fun i:Fin 2↦(⟨field.angular.left pt i,(physical.2.1 i).1⟩:C.ker)
    finrank ℝ M₀.ker=2 →
    ∃T:StrongDual ℝ C.ker→L[ℝ]StrongDual ℝ Model,
      (∀r:StrongDual ℝ C.ker,(∀i,r (q i)=0) ↔ M₀ (T r)=r) ∧
      ∀m:ℝ,m≠0→∀r s:SchwartzMap Model (StrongDual ℝ C.ker),
        (∀y i,r y (q i)=0)→(∀y i,s y (q i)=0)→
        ∃a b:SchwartzMap Model (StrongDual ℝ Model),
          (∀y,(-m) • M₀ (b y)=r y ∧ m • M₀ (a y)=s y) ∧
          a=m⁻¹ • SchwartzMap.postcompCLM T s ∧ b=(-m⁻¹) • SchwartzMap.postcompCLM T r := by
  intro field pt ξ C M₀ physical q corank
  have independent:LinearIndependent ℝ q:=ordinary_left_stresses_independent N₁.stress (N₁.metric c)
    P.basis C (fderiv ℝ N₁.row c) ξ (field.angular.right pt) (field.angular.left pt)
    (field.angular.hessian pt) physical
  have square:finrank ℝ (StrongDual ℝ Model)=finrank ℝ C.ker:=by
    calc
      _=finrank ℝ Model:=(InnerProductSpace.toDual ℝ Model).toContinuousLinearEquiv.toLinearEquiv.finrank_eq.symm
      _=finrank ℝ C.ker:=(P.menu c hc).coordinates.toLinearEquiv.finrank_eq.symm
  obtain ⟨T,ht⟩:=ordinary_complementary_section M₀ q independent
    (fun v i↦(physical.2.1 i).2 v) square corank
  refine ⟨T,ht,?_⟩
  intro m hm r s hr hs
  refine ⟨m⁻¹ • SchwartzMap.postcompCLM T s,(-m⁻¹) • SchwartzMap.postcompCLM T r,?_,rfl,rfl⟩
  intro y
  constructor <;> simp [SchwartzMap.postcompCLM_apply,map_smul,smul_smul,hm,
    (ht _).mp (hr y),(ht _).mp (hs y)]

end PureOrdinaryComplement

#print axioms MaterialHaarRoom.pure_draw_complementary_section

section PureOrdinaryAllRows

open Module Matrix Manifold IsManifold GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Convergence
open CriticalEmbedding.Endpoint CriticalEmbedding.NewBatch09
open scoped LineDeriv ComplexConjugate

variable {Letter:Type*} [DecidableEq Letter]
local notation "Wordₛ" => Letter →₀ ℤ

/-- Express the actual pulled quartic source as a function with values in the
full dual of the fixed kernel. Both real components include the half factor,
the spatial mask and the projection in the displaced metric. -/
theorem MaterialHaarRoom.quartic_full_kernel_source
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (c:Model) (he:chart∈maximalAtlas IM ∞ M)
    {A B C:QuarticWeight n M} {pa:WeightCarrierTable A} {pb:WeightCarrierTable B} {pc:WeightCarrierTable C}
    (ka:LiftedWeightCarriers pa Wordₛ) (kb:LiftedWeightCarriers pb Wordₛ) (kc:LiftedWeightCarriers pc Wordₛ)
    (ia:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (A.imagField i))
    (ib:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (B.imagField i))
    (ic:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (C.imagField i))
    (sa:∀i,ContDiffOn ℝ ∞ (pa.phase i) (P.window∩chart.target))
    (sb:∀i,ContDiffOn ℝ ∞ (pb.phase i) (P.window∩chart.target))
    (sc:∀i,ContDiffOn ℝ ∞ (pc.phase i) (P.window∩chart.target))
    (χ:Model→ℝ) (smooth:ContDiff ℝ ∞ χ) (compact:HasCompactSupport χ)
    (support:tsupport χ⊆P.window∩chart.target)
    (label:Letter) (harmonic:ℤ) (grade:Fin 3) (d:ℝ) (hd:0<d) :
    let w:Wordₛ:=Finsupp.single label harmonic
    let rows:=quarticFoldedSourceRows N₁.stress ka kb kc chart chart w grade χ
    ∃r s:SchwartzMap Model (StrongDual ℝ (N₁.row c).ker),∀y (q:(N₁.row c).ker),
      let x:=c+d • y
      let v:=metricKernelProjection (N₁.metric x) (N₁.row x) q.val
      r y q=(rows.1 x v)/2 ∧ s y q=(rows.2 x v)/2 := by
  intro word rows
  let O:=P.window∩chart.target
  have op:IsOpen O:=P.openWindow.inter chart.open_target
  have binary:=fun a↦pure_quartic_binary_regular ka kb kc chart he op inter_subset_right ia ib ic sa sb sc a grade
  let H:=fun a z↦quarticIntegerBinary ka kb kc chart z a grade
  let re:=fun z↦integerFeedbackStressRead N₁.stress ((H word z).1+(H (-word) z).1)
  let im:=fun z↦integerFeedbackStressRead N₁.stress ((H (-word) z).2-(H word z).2)
  have reSmooth:ContDiffOn ℝ ∞ re O:=(integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn
    ((binary word).fst.add (binary (-word)).fst)
  have imSmooth:ContDiffOn ℝ ∞ im O:=(integerFeedbackStressRead N₁.stress).contDiff.comp_contDiffOn
    ((binary (-word)).snd.sub (binary word).snd)
  have projections:=contDiffOn_metricKernelProjection N₁.metric N₁.row N₁.metricSmooth N₁.rowSmooth
    N₁.positive N₁.onto
  have inDomain:O⊆N₁.domain:=fun _ hx↦P.inDomain hx.1
  let embed:((N₁.row c).ker)→L[ℝ]Vg:=(N₁.row c).ker.subtypeL
  let sections:=fun x↦(metricKernelProjection (N₁.metric x) (N₁.row x)).comp embed
  have sectionsSmooth:ContDiffOn ℝ ∞ sections O:=(projections.mono inDomain).clm_comp contDiffOn_const
  let div:Model≃L[ℝ]Model:=
    { toLinearEquiv := {
        toFun:=fun x↦d • x, invFun:=fun x↦d⁻¹ • x,
        left_inv:=fun x↦by simp [smul_smul,hd.ne'],
        right_inv:=fun x↦by simp [smul_smul,hd.ne'],
        map_add':=fun x y↦smul_add _ _ _, map_smul':=fun a x↦smul_comm _ _ _ }
      continuous_toFun:=by fun_prop
      continuous_invFun:=by fun_prop }
  let R:Model→Model:=(chart:M→Model) ∘ (chart.symm:Model→M)
  have localId {x:Model} (hx:x∈chart.target):R=ᶠ[𝓝 x] id:=
    (chart.open_target.mem_nhds hx).mono (fun z hz↦chart.right_inv hz)
  have same {x:Model} (hx:x∈chart.target):
      rows.1 x=χ x • re x ∧ rows.2 x=χ x • im x := by
    have der:fderiv ℝ R x=ContinuousLinearMap.id ℝ Model:=by rw [(localId hx).fderiv_eq,fderiv_id]
    have val:R x=x:=chart.right_inv hx
    change χ x • integerFeedbackStressRead _ (((H word (R x)).1+(H (-word) (R x)).1).bilinearComp
      (fderiv ℝ R x) (fderiv ℝ R x))=_ ∧
      χ x • integerFeedbackStressRead _ (((H (-word) (R x)).2-(H word (R x)).2).bilinearComp
      (fderiv ℝ R x) (fderiv ℝ R x))=_
    rw [der,val];exact ⟨rfl,rfl⟩
  have make (σ:Model→StrongDual ℝ Vg) (regular:ContDiffOn ℝ ∞ σ O):
      ∃f:SchwartzMap Model (StrongDual ℝ (N₁.row c).ker),∀y q,let x:=c+d • y
        f y q=χ x*(σ x (sections x q))/2:=by
    let cut:=fun x↦χ x • (σ x).comp (sections x)
    have global:ContDiff ℝ ∞ cut:=ground_cut_extension O op _
      (regular.clm_comp sectionsSmooth) χ smooth support
    have finite:HasCompactSupport cut:=compact.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun x hx↦subset_tsupport χ (fun h↦hx (by simp [cut,h]))) (isClosed_tsupport χ))
    let f:SchwartzMap Model (StrongDual ℝ (N₁.row c).ker):=
      (1/2:ℝ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ div
        (SchwartzMap.compSubConstCLM ℝ (-c) (finite.toSchwartzMap global))
    refine ⟨f,fun y q↦?_⟩
    change (1/2:ℝ)*(χ (d • y- -c)*(σ _ (sections _ q)))=_
    rw [sub_neg_eq_add,add_comm (d • y) c];ring
  obtain ⟨r,hr⟩:=make re reSmooth
  obtain ⟨s,hs⟩:=make im imSmooth
  refine ⟨r,s,?_⟩
  intro y q x v
  rw [hr,hs]
  by_cases hx:x∈O
  · rw [(same hx.2).1,(same hx.2).2];exact ⟨rfl,rfl⟩
  · have zero:χ x=0:=image_eq_zero_of_notMem_tsupport (fun h↦hx (support h))
    change χ x*(re x (sections x q))/2=_ ∧ χ x*(im x (sections x q))/2=_
    simp [rows,quarticFoldedSourceRows,zero]

/-- Package the frozen first-order readings as a Schwartz function on all
kernel tests. Differentiation and multiplication by an offset coordinate act
on the two physical envelopes. -/
def ordinaryFullRow {K:Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (m:ℝ) (x f:Fin n→K→L[ℝ]ℂ) (A:SchwartzMap Model ℂ) :
    SchwartzMap Model (K→L[ℝ]ℂ) :=
  let attach:=fun (L:K→L[ℝ]ℂ)↦SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℂ ℂ).smulRight L)
  (∑i,attach (x i) (∂_{EuclideanSpace.single i (1:ℝ)} A)) -
    (Complex.I*(m:ℂ)) • ∑i,attach (f i) (SchwartzMap.smulLeftCLM ℂ (fun y:Model↦(y i:ℂ)) A)

theorem ordinaryFullRow_read {K:Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (m:ℝ) (x f:Fin n→K→L[ℝ]ℂ) (A:SchwartzMap Model ℂ) (y:Model) (q:K):
    ordinaryFullRow m x f A y q=physicalOrdinaryStressRow m (fun i↦x i q) (fun i↦f i q) A y:=by
  have temp (i:Fin n):(fun z:Model↦(z i:ℂ)).HasTemperateGrowth:=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth
  simp only [ordinaryFullRow,SchwartzMap.sum_apply,SchwartzMap.sub_apply,SchwartzMap.smul_apply,
    SchwartzMap.postcompCLM_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,
    SchwartzMap.smulLeftCLM_apply_apply (temp _),SchwartzMap.lineDerivOp_apply_eq_fderiv,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    physicalOrdinaryStressRow]
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]

/-- Complex position and covector columns for an arbitrary fixed kernel test.
Their two real parts are taken from the same ordered pair of sampled right
covectors as the two-by-two Hermite solve. -/
def ordinaryColumnsOnKernel
    {S W:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (stress:S≃ₗ[ℝ]SymmetricSquare Model) (metric:S≃L[ℝ]StrongDual ℝ S)
    (basis:Basis (Fin n) ℝ Model) (C:S→L[ℝ]W) (dC:Model→L[ℝ]S→L[ℝ]W)
    (ξ:StrongDual ℝ Model) (b:Fin 2→StrongDual ℝ Model) :
    (Fin n→C.ker→L[ℝ]ℂ)×(Fin n→C.ker→L[ℝ]ℂ) :=
  let x:=fun (u:Fin 2) (i:Fin n)↦
    ((basis.coord i).toContinuousLinearMap.comp (contractionKernelCovectorOperator stress.toLinearMap (b u))).comp C.ker.subtypeL
  let f:=fun (u:Fin 2) (i:Fin n)↦
    ((metricRowCoefficient metric C (mixedStressCovector stress ξ (b u))).comp (dC (basis i))).comp C.ker.subtypeL
  let combine:=fun (a b:StrongDual ℝ C.ker)↦Complex.ofRealCLM.comp a+Complex.I • Complex.ofRealCLM.comp b
  (fun i↦combine (x 0 i) (x 1 i),fun i↦combine (f 0 i) (f 1 i))

theorem ordinaryColumnsOnKernel_read
    {S W:Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (stress:S≃ₗ[ℝ]SymmetricSquare Model) (metric:S≃L[ℝ]StrongDual ℝ S)
    (basis:Basis (Fin n) ℝ Model) (C:S→L[ℝ]W) (dC:Model→L[ℝ]S→L[ℝ]W)
    (ξ:StrongDual ℝ Model) (b:Fin 2→StrongDual ℝ Model) (l:Fin 2→S)
    (keep:∀i,l i∈C.ker) (i:Fin n) (k:Fin 2) :
    let columns:=ordinaryColumnsOnKernel stress metric basis C dC ξ b
    let pair:=nativePhysicalPair stress metric basis C dC ξ b l
    columns.1 i ⟨_,keep k⟩=pair.1 i k ∧ columns.2 i ⟨_,keep k⟩=pair.2 i k := by
  simp only [ordinaryColumnsOnKernel,nativePhysicalPair,openedRightTable,physicalRightColumns,
    Fintype.linearCombination_apply_single,one_smul,columnsOfRealImag,fullShapeJetTable,fullShapeJetTableFor]
  constructor <;> apply Complex.ext <;> simp

/-- First-order image of the two solved kernel columns, evaluated on the
entire fixed kernel. -/
def MaterialHaarRoom.ordinaryKernelAction
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:Model) (t:body (P.sheet j) (P.arity j)) (m:ℝ)
    (A B:SchwartzMap Model ℂ) : SchwartzMap Model ((N₁.row c).ker→L[ℝ]ℂ) :=
  let field:=P.original j
  let p:=(c,field.offset c+P.samplingRadius • t.val)
  let columns:=ordinaryColumnsOnKernel N₁.stress (N₁.metric c) P.basis (N₁.row c)
    (fderiv ℝ N₁.row c) (field.frequency p) (field.angular.right p)
  ordinaryFullRow m columns.1 columns.2 A+
    ordinaryFullRow m (fun i↦Complex.conjCLE.toContinuousLinearMap.comp (columns.1 i))
      (fun i↦Complex.conjCLE.toContinuousLinearMap.comp (columns.2 i)) B

/-- Lift the two-row solution for the actual folded word to an identity on
every stress in the source kernel. Both quadratures of the complementary
displacement use the same inverse for the original measured symbol. -/
theorem MaterialHaarRoom.pure_quartic_complete_rows
    {Host:Type*} {law:Host→∀k,Measure (NativeMarkSource 96 k)}
    {body:Host→∀k,Set (NativeMarkSource 96 k)} {F₁:M→Target}
    {chart:OpenPartialHomeomorph M Model} {σ₁:ℝ} {N₁:NormalMeanChart Vg qFrame F₁ chart σ₁}
    {yc:Model} (P:MaterialHaarRoom law body N₁ yc) (j:Fin P.count) (c:Model) (hc:c∈P.window)
    (t:body (P.sheet j) (P.arity j)) {ε₀:ℝ} (positive:0<ε₀)
    (selected:Endpoint.SpectralSeparated (P.fieldRatio j c t) ε₀)
    {floor cap:ℝ} (lower:0<floor) (upper:0≤cap)
    (paid:P.PolynomialGaussianBounds P.samplingRadius floor cap) (he:chart∈maximalAtlas IM ∞ M)
    {A B C:QuarticWeight n M} {pa:WeightCarrierTable A} {pb:WeightCarrierTable B} {pc:WeightCarrierTable C}
    (ka:LiftedWeightCarriers pa Wordₛ) (kb:LiftedWeightCarriers pb Wordₛ) (kc:LiftedWeightCarriers pc Wordₛ)
    (ia:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (A.imagField i))
    (ib:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (B.imagField i))
    (ic:∀i,ContMDiff IM 𝓘(ℝ,Target) ∞ (C.imagField i))
    (sa:∀i,ContDiffOn ℝ ∞ (pa.phase i) (P.window∩chart.target))
    (sb:∀i,ContDiffOn ℝ ∞ (pb.phase i) (P.window∩chart.target))
    (sc:∀i,ContDiffOn ℝ ∞ (pc.phase i) (P.window∩chart.target))
    (χ:Model→ℝ) (smooth:ContDiff ℝ ∞ χ) (compact:HasCompactSupport χ)
    (support:tsupport χ⊆P.window∩chart.target)
    (label:Letter) (harmonic:ℤ) (hm:0<harmonic) (grade:Fin 3) (d:ℝ) (hd:0<d) :
    let field:=P.original j
    let p:=(c,field.offset c+P.samplingRadius • t.val)
    let ξ:=field.frequency p
    let M₀:StrongDual ℝ Model→ₗ[ℝ]StrongDual ℝ (N₁.row c).ker:=mixedStressPencil N₁.stress (N₁.row c) ξ
    let w:Wordₛ:=Finsupp.single label harmonic
    let rows:=quarticFoldedSourceRows N₁.stress ka kb kc chart chart w grade χ
    finrank ℝ M₀.ker=2 →
    ∃A B:SchwartzMap Model ℂ,∃a b:SchwartzMap Model (StrongDual ℝ Model),∀y (q:(N₁.row c).ker),
      let x:=c+d • y
      let v:=metricKernelProjection (N₁.metric x) (N₁.row x) q.val
      P.ordinaryKernelAction j c t harmonic A B y q+
          Complex.I*(harmonic:ℂ)*((M₀ (a y) q:ℂ)+Complex.I*(M₀ (b y) q:ℂ))=
        ((rows.1 x v:ℂ)+Complex.I*(rows.2 x v:ℂ))/2 := by
  intro field p ξ M₀ w rows corank
  let K:=(N₁.row c).ker
  let m:ℝ:=harmonic
  have hm':0<m:=by exact_mod_cast hm
  let physical:=field.angular.physical p (field.inside c hc t)
  let q:Fin 2→K:=fun i↦⟨field.angular.left p i,(physical.2.1 i).1⟩
  obtain ⟨A,B,left⟩:=P.pure_quartic_physical_rows j c hc t positive selected lower upper paid he
    ka kb kc ia ib ic sa sb sc χ smooth compact support label harmonic hm grade d hd
  obtain ⟨r,s,actual⟩:=P.quartic_full_kernel_source c he ka kb kc ia ib ic sa sb sc
    χ smooth compact support label harmonic grade d hd
  let G:=P.ordinaryKernelAction j c t m A B
  let re:(K→L[ℝ]ℂ)→L[ℝ]StrongDual ℝ K:=(ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.reCLM
  let im:(K→L[ℝ]ℂ)→L[ℝ]StrongDual ℝ K:=(ContinuousLinearMap.compL ℝ K ℂ ℝ) Complex.imCLM
  let er:=r-SchwartzMap.postcompCLM re G
  let ei:=s-SchwartzMap.postcompCLM im G
  have readings (i:Fin 2) (y:Model):G y (q i)=
      ((r y (q i):ℝ):ℂ)+Complex.I*((s y (q i):ℝ):ℂ):=by
    have col:=ordinaryColumnsOnKernel_read N₁.stress (N₁.metric c) P.basis (N₁.row c) (fderiv ℝ N₁.row c)
      ξ (field.angular.right p) (field.angular.left p) (fun l↦(physical.2.1 l).1)
    have h:=left i y
    have data:=actual y (q i)
    simp only [G,MaterialHaarRoom.ordinaryKernelAction,SchwartzMap.add_apply,ContinuousLinearMap.add_apply,
      ordinaryFullRow_read,ContinuousLinearMap.comp_apply,(show ∀v:ℂ,Complex.conjCLE v=conj v from fun _↦rfl),fun k↦(col k i).1,fun k↦(col k i).2]
    rw [h,data.1,data.2];push_cast;ring
  obtain ⟨_,_,right⟩:=P.pure_draw_complementary_section j c hc t corank
  have eR (y:Model) (i:Fin 2):er y (q i)=0:=by
    change r y (q i)-(G y (q i)).re=0
    simp [readings]
  have eI (y:Model) (i:Fin 2):ei y (q i)=0:=by
    change s y (q i)-(G y (q i)).im=0
    simp [readings]
  obtain ⟨a,b,back,_,_⟩:=right m hm'.ne' er ei eR eI
  refine ⟨A,B,a,b,?_⟩
  intro y test x v
  have br:=DFunLike.congr_fun (back y).1 test
  have bi:=DFunLike.congr_fun (back y).2 test
  change (-m)*(M₀ (b y) test)=r y test-(G y test).re at br
  change m*(M₀ (a y) test)=s y test-(G y test).im at bi
  obtain ⟨realPart,imagPart⟩:=actual y test
  change G y test+Complex.I*(m:ℂ)*((M₀ (a y) test:ℂ)+Complex.I*(M₀ (b y) test:ℂ))=_
  apply Complex.ext <;> simp [Complex.div_re,Complex.div_im] <;> linarith

end PureOrdinaryAllRows

#print axioms MaterialHaarRoom.quartic_full_kernel_source
#print axioms MaterialHaarRoom.pure_quartic_complete_rows

end RegisteredAddressPairs
end FirstReachedDensity
end
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
