import CriticalEmbedding.Coefficients.Shape.ReachedDensity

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

section PhysicalHermiteGram

open MeasureTheory Polynomial CriticalEmbedding.Correction.Phase1

private def physicalGaussianPolynomial (p : ℂ[X]) (x : ℝ) : ℂ :=
  p.eval (x:ℂ)*(Real.exp (-(1/2:ℝ)*x^2):ℂ)

private theorem physicalGaussianPolynomial_integrable (p : ℂ[X]) :
    Integrable (physicalGaussianPolynomial p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [physicalGaussianPolynomial,Polynomial.eval_add,add_mul,Pi.add_apply] using hp.add hq
  | monomial m a =>
    have root := integrable_rpow_mul_exp_neg_mul_sq (b:=1/2) (by norm_num) (s:=(m:ℝ))
      (by have h : 0 ≤ (m:ℝ) := by positivity; linarith)
    have onReal : Integrable (fun x : ℝ ↦ x^m*Real.exp (-(1/2:ℝ)*x^2)) := by
      simpa only [Real.rpow_natCast] using root
    simpa [physicalGaussianPolynomial,Polynomial.eval_monomial,mul_assoc] using onReal.ofReal.const_mul a

private def physicalGaussianIntegral : ℂ[X] →ₗ[ℂ] ℂ where
  toFun p := ∫ x : ℝ, physicalGaussianPolynomial p x
  map_add' p q := by
    simpa only [physicalGaussianPolynomial,Polynomial.eval_add,add_mul] using
      integral_add (physicalGaussianPolynomial_integrable p) (physicalGaussianPolynomial_integrable q)
  map_smul' c p := by
    simp [physicalGaussianPolynomial,Polynomial.smul_eq_C_mul,mul_assoc,integral_const_mul]

/-- Creation and polynomial differentiation are adjoint for the physical
Gaussian density. The derivative of the full Gaussian product is integrable. -/
private theorem physicalGaussian_creation (p q : ℂ[X]) :
    physicalGaussianIntegral (hermiteCreation p*q) = physicalGaussianIntegral (p*q.derivative) := by
  let d : ℂ[X] := p*q.derivative-hermiteCreation p*q
  have gaussian (x : ℝ) : HasDerivAt (fun y : ℝ ↦ Real.exp (-(1/2:ℝ)*y^2))
      ((-x)*Real.exp (-(1/2:ℝ)*x^2)) x := by
    convert (((hasDerivAt_id x).pow 2).const_mul (-(1/2:ℝ))).exp using 1 <;> ring
  have derivative (x : ℝ) : HasDerivAt (physicalGaussianPolynomial (p*q))
      (physicalGaussianPolynomial d x) x := by
    have product := ((p*q).hasDerivAt (x:ℂ)).comp_ofReal.mul (gaussian x).ofReal_comp
    convert product using 1
    dsimp only [physicalGaussianPolynomial,d,hermiteCreation]
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.derivative_mul,
      Polynomial.eval_add,Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  have zero : physicalGaussianIntegral d=0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable derivative (physicalGaussianPolynomial_integrable d)
      (physicalGaussianPolynomial_integrable (p*q))
  exact (sub_eq_zero.mp (show physicalGaussianIntegral (p*q.derivative)-
    physicalGaussianIntegral (hermiteCreation p*q)=0 by simpa only [d,map_sub] using zero)).symm

/-- The Gaussian integrals of the factorial-normalized Hermite modes in one
physical coordinate, with the unnormalized volume in the diagonal constant. -/
theorem physical_normalized_hermite_gram (m n₀ : ℕ) :
    (∫ x : ℝ, ((normalizedHermite m).eval (x:ℂ)*(normalizedHermite n₀).eval (x:ℂ))*
      (Real.exp (-(1/2:ℝ)*x^2):ℂ)) =
      if m=n₀ then ((Real.sqrt (2*Real.pi):ℝ):ℂ) else 0 := by
  let H := normalizedHermite
  let G := physicalGaussianIntegral
  let Z : ℂ := (Real.sqrt (2*Real.pi):ℝ)
  have hzero : H 0=1 := by simp [H,normalizedHermite,hermiteFactorialNormalizer,hermiteMode_zero]
  have scalar (c : ℂ) (p : ℂ[X]) : G (Polynomial.C c*p)=c*G p := by
    simpa only [Polynomial.smul_eq_C_mul,smul_eq_mul,RingHom.id_apply] using G.map_smul c p
  have nz (j : ℕ) : hermiteStepCoeff j ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (show 0<(j:ℝ)+1 by positivity)).ne'
  have vacuum : G 1=Z := by
    change (∫ x : ℝ, physicalGaussianPolynomial 1 x) = _
    simp only [physicalGaussianPolynomial,Polynomial.eval_one,one_mul,integral_complex_ofReal,
      integral_gaussian]
    rw [show Real.pi/(1/2:ℝ) = 2*Real.pi by ring]
  have boundary (j : ℕ) : G (H (j+1)*H 0)=0 := by
    have equal := physicalGaussian_creation (H j) (H 0)
    change G (hermiteCreation (H j)*H 0)=G (H j*(H 0).derivative) at equal
    rw [(normalizedHermite_ladders j).1,hzero,Polynomial.derivative_one,mul_zero,map_zero,mul_assoc] at equal
    rw [hzero]
    exact (mul_eq_zero.mp (show hermiteStepCoeff j*G (H (j+1)*1)=0 from
      (scalar _ _).symm.trans equal)).resolve_left (nz j)
  have lower (i j : ℕ) : hermiteStepCoeff i*G (H (i+1)*H (j+1)) =
      hermiteStepCoeff j*G (H i*H j) := by
    have equal := physicalGaussian_creation (H i) (H (j+1))
    change G (hermiteCreation (H i)*H (j+1))=G (H i*(H (j+1)).derivative) at equal
    rw [(normalizedHermite_ladders i).1,(normalizedHermite_ladders j).2,
      mul_assoc,mul_left_comm (H i)] at equal
    exact (scalar _ _).symm.trans (equal.trans (scalar _ _))
  have gram (i j : ℕ) : G (H i*H j) = if i=j then Z else 0 := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => simpa [hzero] using vacuum
      | succ j => simpa [mul_comm] using boundary j
    | succ i ih =>
      cases j with
      | zero => simpa using boundary i
      | succ j =>
        have step := lower i j
        rw [ih] at step
        by_cases ij : i=j
        · subst j
          simp only [if_pos rfl] at step ⊢
          exact mul_left_cancel₀ (nz i) step
        · simp only [if_neg ij,mul_zero] at step
          simpa [ij] using (mul_eq_zero.mp step).resolve_left (nz i)
  change (∫ x : ℝ, ((H m).eval (x:ℂ)*(H n₀).eval (x:ℂ))*
    (Real.exp (-(1/2:ℝ)*x^2):ℂ)) = if m=n₀ then Z else 0
  simpa only [G,physicalGaussianIntegral,LinearMap.coe_mk,AddHom.coe_mk,
    physicalGaussianPolynomial,Polynomial.eval_mul] using gram m n₀


/-- The product law of the same Euclidean volume turns the one-coordinate
Gaussian Gram into the Gram of the finite-dimensional tensor modes. -/
theorem physical_tensor_hermite_gram (α δ : Fin n → ℕ) :
    (∫ x : Model, (MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode α)*
      MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode δ))*
        (Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ)) =
    if α=δ then ((Real.sqrt (2*Real.pi):ℝ):ℂ)^n else 0 := by
  classical
  let word := fun (k : Fin n → ℕ) (x : Model) ↦ MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode k)
  let one := fun i (t : ℝ) ↦ ((normalizedHermite (α i)).eval (t:ℂ)*
      (normalizedHermite (δ i)).eval (t:ℂ))*(Real.exp (-(1/2:ℝ)*t^2):ℂ)
  have tensor (k : Fin n → ℕ) (x : Model) :
      word k x = ∏ i, (normalizedHermite (k i)).eval (x i : ℂ) := by
    let assign := MvPolynomial.aeval (R:=ℂ) (fun i : Fin n ↦ (x i:ℂ))
    change assign (∏ i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)
      (normalizedHermite (k i))) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simpa only [assign,MvPolynomial.aeval_X,Polynomial.coe_aeval_eq_eval] using
      (Polynomial.aeval_algHom_apply assign (MvPolynomial.X i) (normalizedHermite (k i))).symm
  have exponential (x : Model) :
      (Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ) = ∏ i, (Real.exp (-(1/2:ℝ)*(x i)^2):ℂ) := by
    rw [EuclideanSpace.real_norm_sq_eq,Finset.mul_sum,Real.exp_sum,Complex.ofReal_prod]
  have physical (x : Model) : word α x*word δ x*(Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ) =
      ∏ i, one i (x i) := by
    rw [tensor,tensor,exponential,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib] <;> rfl
  change (∫ x : Model, word α x*word δ x*(Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ)) = _
  simp_rw [physical]
  have fubini : (∫ x : Model, ∏ i, one i (x i)) = ∏ i, ∫ t : ℝ, one i t := by
    exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp'
      (fun x : Fin n→ℝ ↦ ∏ i, one i (x i))).trans (integral_fin_nat_prod_volume_eq_prod one)
  rw [fubini]
  have entries (i : Fin n) : (∫ t : ℝ, one i t) =
      if α i=δ i then ((Real.sqrt (2*Real.pi):ℝ):ℂ) else 0 := physical_normalized_hermite_gram _ _
  simp_rw [entries]
  by_cases same : α=δ
  · simp [same]
  · obtain ⟨i,hi⟩ : ∃ i, α i ≠ δ i := by
      by_contra! all
      exact same (funext all)
    simp only [if_neg same]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Each coefficient of a finite physical Hermite superposition is recovered by
the integral against its same tensor mode, with the full Gaussian volume. -/
theorem physical_finite_hermite_coefficient (s : Finset (Fin n→ℕ)) (c : (Fin n→ℕ)→ℂ) (δ : Fin n→ℕ) :
    let test := fun (α : Fin n→ℕ) (x : Model) ↦
      MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode α)
    (∫ x : Model, ((∑ α∈s,c α*test α x)*test δ x)*(Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ)) =
      if δ∈s then c δ*((Real.sqrt (2*Real.pi):ℝ):ℂ)^n else 0 := by
  classical
  intro test
  let f := fun α (x : Model) ↦ (test α x*test δ x)*(Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ)
  have separated (α) (x : Model) : f α x =
      ∏ i, physicalGaussianPolynomial (normalizedHermite (α i)*normalizedHermite (δ i)) (x i) := by
    let assign := MvPolynomial.aeval (R:=ℂ) (fun i : Fin n ↦ (x i:ℂ))
    have ev (k : Fin n → ℕ) : test k x=∏i,(normalizedHermite (k i)).eval (x i:ℂ) := by
      change assign (∏i, Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) (normalizedHermite (k i)))=_
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro i _
      simpa only [assign,MvPolynomial.aeval_X,Polynomial.coe_aeval_eq_eval] using
        (Polynomial.aeval_algHom_apply assign (MvPolynomial.X i) (normalizedHermite (k i))).symm
    dsimp only [f]
    rw [ev,ev,EuclideanSpace.real_norm_sq_eq,Finset.mul_sum,Real.exp_sum,Complex.ofReal_prod,
      ←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
    simp only [physicalGaussianPolynomial,Polynomial.eval_mul]
  have integrable (α) : Integrable (f α) := by
    let g := fun i t ↦ physicalGaussianPolynomial (normalizedHermite (α i)*normalizedHermite (δ i)) t
    have tree : Integrable (fun x : Fin n→ℝ ↦ ∏i,g i (x i)) :=
      Integrable.fintype_prod_dep (fun i ↦ physicalGaussianPolynomial_integrable _)
    rw [show f α = _ from funext (separated α)]
    exact tree.comp_measurePreserving (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n))
  have combine (x : Model) : ((∑α∈s,c α*test α x)*test δ x)*(Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ) =
      ∑α∈s,c α*f α x := by simp only [Finset.sum_mul,mul_assoc,f]
  simp_rw [combine]
  rw [integral_finsetSum s (fun α _ ↦ (integrable α).const_mul (c α))]
  have one (α) : (∫ x : Model, c α*f α x) =
      if α=δ then c δ*((Real.sqrt (2*Real.pi):ℝ):ℂ)^n else 0 := by
    rw [integral_const_mul,show (∫ x : Model,f α x)=_ from physical_tensor_hermite_gram α δ]
    split_ifs with same
    · rw [same]
    · exact mul_zero _
  simp_rw [one]
  simp

open scoped FourierTransform RealInnerProductSpace

/-- Both the mass and the normalization of the Cartesian evaluation are real. -/
private theorem physical_hermite_real_eval (k : ℕ) (x : ℝ) :
    ∃s : ℝ,(normalizedHermite k).eval (x:ℂ)=(s:ℂ) := by
  let p : ℝ[X] := Polynomial.C (Real.sqrt (k.factorial:ℝ))⁻¹ *
    (Polynomial.hermite k).map (Int.castRingHom ℝ)
  have mapped : p.map Complex.ofRealHom=normalizedHermite k := by
    have cmp : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := Subsingleton.elim _ _
    simp [p,normalizedHermite,hermiteFactorialNormalizer,hermiteMode,Polynomial.map_map,cmp]
  refine ⟨p.eval x,?_⟩
  rw [←mapped]
  exact Polynomial.eval_map_apply (p:=p) (f:=Complex.ofRealHom) x

theorem physical_hermite_eval_product (α : Fin n→ℕ) (x : Model) :
    MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode α)=
      ∏i,(normalizedHermite (α i)).eval (x i:ℂ) := by
  let assign := MvPolynomial.aeval (R:=ℂ) (fun i : Fin n ↦ (x i:ℂ))
  change assign (∏i,Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)
    (normalizedHermite (α i))) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [assign,MvPolynomial.aeval_X,Polynomial.coe_aeval_eq_eval] using
    (Polynomial.aeval_algHom_apply assign (MvPolynomial.X i) (normalizedHermite (α i))).symm

theorem physical_hermite_eval_conj (α : Fin n→ℕ) (x : Model) :
    (starRingEnd ℂ) (MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode α))=
      MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode α) := by
  rw [physical_hermite_eval_product,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨s,read⟩:=physical_hermite_real_eval (α i) (x i)
  rw [read,Complex.conj_ofReal]

/-- Lebesgue-square-integrable physical fields synthesized from arbitrary
square-summable Cartesian occupations. The factors in the displayed field
are the original Hermite evaluations, the square root of the Gaussian
density, and its exact volume normalization. -/
theorem physical_hermite_l2_synthesis :
    let Z := Real.sqrt ((Real.sqrt (2*Real.pi))^n)
    let packet := fun (α : Fin n → ℕ) (x : Model) ↦
      ((Z⁻¹:ℝ):ℂ)*MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode α)*
        (Real.exp (-‖x‖^2/4):ℂ)
    ∃ B : (Fin n → ℕ) → Lp ℂ 2 (volume : Measure Model),
      (∀ α, (B α : Model→ℂ) =ᵐ[volume] packet α) ∧ Orthonormal ℂ B ∧
      ∃ synth : lp (fun _ : Fin n → ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Model),
        ∀ coeff, HasSum (fun α ↦ coeff α • B α) (synth coeff) := by
  classical
  intro Z packet
  let H := fun (α : Fin n → ℕ) (x : Model) ↦ MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode α)
  let weight := fun (x : Model) ↦ (Real.exp (-(1/2:ℝ)*‖x‖^2):ℂ)
  let scale : ℂ := ((Z⁻¹:ℝ):ℂ)^2
  have zpos : 0<Z := Real.sqrt_pos.mpr (pow_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) _)
  have tidy : scale*((Real.sqrt (2*Real.pi):ℝ):ℂ)^n=1 := by
    have exactSq : Z^2=(Real.sqrt (2*Real.pi))^n := Real.sq_sqrt (by positivity)
    have zcast : (↑Z:ℂ)^2=((Real.sqrt (2*Real.pi):ℝ):ℂ)^n := by exact_mod_cast exactSq
    dsimp only [scale]
    rw [←zcast,Complex.ofReal_inv,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr zpos.ne'))]
  have factor (α : Fin n→ℕ) (x : Model) : H α x=∏i,(normalizedHermite (α i)).eval (x i:ℂ) :=
    physical_hermite_eval_product α x
  have realH (α) (x : Model) : (starRingEnd ℂ) (H α x)=H α x := physical_hermite_eval_conj α x
  have square (x : Model) :
      (Real.exp (-‖x‖^2/4):ℂ)*(Real.exp (-‖x‖^2/4):ℂ)=weight x := by
    rw [←Complex.ofReal_mul,←Real.exp_add]
    dsimp only [weight]
    congr 2
    ring
  have paired (α δ) (x : Model) : inner ℂ (packet α x) (packet δ x) =
      scale*((H α x*H δ x)*weight x) := by
    change inner ℂ (((Z⁻¹:ℝ):ℂ)*H α x*(Real.exp (-‖x‖^2/4):ℂ))
      (((Z⁻¹:ℝ):ℂ)*H δ x*(Real.exp (-‖x‖^2/4):ℂ))=_
    simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal,realH]
    rw [←square]
    dsimp only [scale]
    ring
  have regular (α) : Continuous (packet α) := by
    change Continuous (fun x : Model ↦ ((Z⁻¹:ℝ):ℂ)*H α x*(Real.exp (-‖x‖^2/4):ℂ))
    simp_rw [factor]
    fun_prop
  have integrable (α) : MemLp (packet α) 2 (volume : Measure Model) := by
    apply (memLp_two_iff_integrable_sq_norm (regular α).aestronglyMeasurable).mpr
    have diag : Integrable (fun x : Model ↦ (H α x*H α x)*weight x) := by
      by_contra bad
      have value := physical_tensor_hermite_gram α α
      change (∫ x : Model,(H α x*H α x)*weight x)=_ at value
      rw [integral_undef bad,if_pos rfl] at value
      exact (pow_ne_zero n (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)).ne')) value.symm
    have ii : Integrable (fun x : Model ↦ inner ℂ (packet α x) (packet α x)) := by
      simp_rw [paired]
      exact diag.const_mul scale
    simpa [inner_self_eq_norm_sq_to_K,norm_pow] using ii.norm
  let B := fun α ↦ (integrable α).toLp (packet α)
  have exposed (α) : (B α:Model→ℂ) =ᵐ[volume] packet α := (integrable α).coeFn_toLp
  have orth : Orthonormal ℂ B := by
    rw [orthonormal_iff_ite]
    intro α δ
    rw [MeasureTheory.L2.inner_def]
    calc
      _ = ∫ x : Model, inner ℂ (packet α x) (packet δ x) := by
        apply integral_congr_ae
        filter_upwards [exposed α,exposed δ] with x a b
        rw [a,b]
      _ = scale*(if α=δ then ((Real.sqrt (2*Real.pi):ℝ):ℂ)^n else 0) := by
        simp_rw [paired]
        rw [integral_const_mul]
        exact congrArg (scale*·) (physical_tensor_hermite_gram α δ)
      _ = _ := by split_ifs <;> simp [tidy]
  exact ⟨B,exposed,orth,orth.orthogonalFamily.linearIsometry,fun coeff ↦ by
    simpa only [LinearIsometry.toSpanSingleton_apply] using orth.orthogonalFamily.hasSum_linearIsometry coeff⟩

open FourierTransform in
private theorem physical_integrable_fourier_unique (f : Model→ℂ) (hf : Integrable f)
    (zero : 𝓕 f=0) : ∀ᵐ x ∂(volume : Measure Model), f x=0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g smooth support
  have sc : HasCompactSupport (Complex.ofRealCLM ∘ g) := support.comp_left rfl
  let q : SchwartzMap Model ℂ := sc.toSchwartzMap (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  let inv : SchwartzMap Model ℂ := 𝓕⁻ q
  have recovers : 𝓕 (inv : Model→ℂ) = (q:Model→ℂ) := by
    change ((𝓕 (𝓕⁻ q) : SchwartzMap Model ℂ) : Model→ℂ)=(q:Model→ℂ)
    rw [FourierTransform.fourier_fourierInv_eq]
  have pairing : (∫x:Model,𝓕 (inv:Model→ℂ) x * f x) =
      ∫x:Model,inv x * 𝓕 f x := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L:=innerₗ Model) continuous_fourierChar continuous_inner inv.integrable hf
  rw [recovers,zero] at pairing
  have killed : (∫x:Model,q x*f x)=0 := by simpa using pairing
  have point (x : Model) : g x • f x = q x*f x := by
    change g x • f x = (g x:ℂ)*f x
    rw [Complex.real_smul]
  simpa only [point] using killed

/-- The original Cartesian Hermite functions constitute a complete basis of physical
Lebesgue L². In particular the coefficients of any Schwartz forcing reconstruct that
same forcing in L². -/
theorem physical_hermite_l2_basis :
    let Z := Real.sqrt ((Real.sqrt (2*Real.pi))^n)
    ∃ B : HilbertBasis (Fin n→ℕ) ℂ (Lp ℂ 2 (volume : Measure Model)),
      (∀ α, (B α : Model→ℂ) =ᵐ[volume] fun x ↦
        ((Z⁻¹:ℝ):ℂ)*MvPolynomial.eval (fun i ↦ (x i:ℂ)) (tensorHermiteMode α)*
          (Real.exp (-‖x‖^2/4):ℂ)) ∧
      ∀ f : SchwartzMap Model ℂ, HasSum (fun α ↦ (B.repr (f.toLp 2 volume) α) • B α) (f.toLp 2 volume) := by
  classical
  intro Z
  obtain ⟨B,exposed,orth,_⟩:=physical_hermite_l2_synthesis (n:=n)
  let val := fun (q : MvPolynomial (Fin n) ℂ) (x : Model) ↦ MvPolynomial.eval (fun i ↦ (x i:ℂ)) q
  let fourth := fun x : Model ↦ (Real.exp (-‖x‖^2/4):ℂ)
  let eighth := fun x : Model ↦ (Real.exp (-(1/8:ℝ)*‖x‖^2):ℂ)
  have two (x:Model) : eighth x*eighth x=fourth x := by
    dsimp only [eighth,fourth]
    rw [←Complex.ofReal_mul,←Real.exp_add]
    congr 2
    ring
  have zpos : 0<Z := Real.sqrt_pos.mpr (pow_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num) Real.pi_pos)) _)
  have spanTest : (Submodule.span ℂ (Set.range B))ᗮ=⊥ := by
    apply le_antisymm _ bot_le
    intro F hF
    change F=0
    let test := fun q (x : Model) ↦ val q x*(fourth x*F x)
    let vanish : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
      { carrier:= {q | Integrable (test q) ∧ (∫x:Model,test q x)=0}
        zero_mem':=by simp [test,val]
        add_mem':=by
          rintro a b ⟨ia,ha⟩ ⟨ib,hb⟩
          have adds : test (a+b)=test a+test b := by funext x; simp [test,val,add_mul]
          change Integrable (test (a+b)) ∧ (∫x:Model,test (a+b) x)=0
          rw [adds]
          exact ⟨ia.add ib,by rw [integral_add ia ib,ha,hb,add_zero]⟩
        smul_mem':=by
          rintro c a ⟨ia,ha⟩
          have scalar : test (c • a)=fun x ↦ c*test a x := by funext x; simp [test,val,MvPolynomial.smul_eq_C_mul,mul_assoc]
          change Integrable (test (c • a)) ∧ (∫x:Model,test (c • a) x)=0
          rw [scalar,integral_const_mul,ha,mul_zero]
          exact ⟨ia.const_mul c,rfl⟩ }
    have modes (α) : tensorHermiteMode α∈vanish := by
      have zero : inner ℂ (B α) F=0 := hF (B α) (Submodule.subset_span ⟨α,rfl⟩)
      have same : test (tensorHermiteMode α) =ᵐ[volume] fun x ↦ (Z:ℂ)*inner ℂ (B α x) (F x) := by
        filter_upwards [exposed α] with x eq
        rw [eq]
        dsimp only [test,val,fourth]
        simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal,physical_hermite_eval_conj,Complex.ofReal_inv]
        field_simp [Complex.ofReal_ne_zero.mpr zpos.ne'] <;> ring
      change Integrable _ ∧ _=0
      refine ⟨((MeasureTheory.L2.integrable_inner (𝕜:=ℂ) (B α) F).const_mul (Z:ℂ)).congr same.symm,?_⟩
      rw [integral_congr_ae same,integral_const_mul,←MeasureTheory.L2.inner_def,zero,mul_zero]
    have allPolys (q : MvPolynomial (Fin n) ℂ) : q∈vanish := by
      have sp : Submodule.span ℂ (tensorHermiteMode («ι»:=Fin n) '' {a | ∑i,a i≤q.totalDegree}) ≤ vanish :=
        Submodule.span_le.mpr (by rintro _ ⟨a,_,rfl⟩; exact modes a)
      rw [tensorHermiteMode_span_totalDegree] at sp
      exact sp ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl)
    have i8 : Integrable (fun x:Model ↦ eighth x*F x) := by
      have gs := integrable_floor_gaussian n (by norm_num : 0<(1/4:ℝ))
      have fs := (memLp_two_iff_integrable_sq_norm (Lp.memLp F).aestronglyMeasurable).mp (Lp.memLp F)
      apply (gs.add fs).mono' ((show Continuous eighth by dsimp [eighth];fun_prop).aestronglyMeasurable.mul (Lp.memLp F).aestronglyMeasurable)
      filter_upwards [] with x
      have sq : ‖eighth x‖^2=Real.exp (-(1/4:ℝ)*‖x‖^2) := by
        dsimp only [eighth]
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),sq,←Real.exp_add]
        congr 1
        ring
      change ‖eighth x*F x‖≤Real.exp (-(1/4:ℝ)*‖x‖^2)+‖F x‖^2
      rw [norm_mul,←sq]
      nlinarith only [sq_nonneg (‖eighth x‖-‖F x‖),sq_nonneg ‖eighth x‖,sq_nonneg ‖F x‖]
    have vanishFour := physical_gaussian_moments_fourier_zero (fun x:Model ↦ eighth x*F x) i8
      (1/8) (by norm_num) (fun w k ↦ by
        let q : MvPolynomial (Fin n) ℂ := ∑ i,MvPolynomial.C ((w i : ℝ):ℂ)*MvPolynomial.X i
        have seen (x:Model) : val q x = ((inner ℝ x w:ℝ):ℂ) := by
          simp [val,q,PiLp.inner_apply,RCLike.inner_apply,mul_comm]
        have mom := (allPolys (q^k)).2
        change (∫x:Model,val (q^k) x*(fourth x*F x))=0 at mom
        change (∫x:Model,((inner ℝ x w:ℝ):ℂ)^k*(eighth x*(eighth x*F x)))=0
        simpa only [←mul_assoc (eighth _) (eighth _),two,
          show ∀x,val (q^k) x=val q x^k from fun x ↦ map_pow _ _ _,seen] using mom)
    have fourthFour : 𝓕 (fun x:Model ↦ fourth x*F x)=0 := by
      have eq : (fun x:Model ↦ (Real.exp (-(1/8:ℝ)*‖x‖^2):ℂ)*(eighth x*F x))=(fun x ↦ fourth x*F x) :=
        funext fun x ↦ by change eighth x*(eighth x*F x)=_;rw [←mul_assoc,two]
      rw [←eq]
      exact vanishFour
    have int4 := (allPolys 1).1
    have killed := physical_integrable_fourier_unique (fun x:Model ↦ fourth x*F x)
      (by simpa [test,val] using int4) fourthFour
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [killed] with x hx
    exact (mul_eq_zero.mp hx).resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  let basis := HilbertBasis.mkOfOrthogonalEqBot orth spanTest
  refine ⟨basis,?_,fun f ↦ basis.hasSum_repr (f.toLp 2 volume)⟩
  intro α
  simpa only [basis,HilbertBasis.coe_mkOfOrthogonalEqBot] using exposed α

end PhysicalHermiteGram

#print axioms physical_normalized_hermite_gram
#print axioms physical_tensor_hermite_gram
#print axioms physical_finite_hermite_coefficient
#print axioms physical_hermite_l2_synthesis
#print axioms physical_hermite_l2_basis
section PhysicalHermiteCurl

open MeasureTheory MvPolynomial CriticalEmbedding.Correction.Phase1
  CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch06
  CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped Matrix ComplexConjugate

private theorem tensorHermiteMode_span_all (p : MvPolynomial (Fin n) ℂ) :
    p ∈ Submodule.span ℂ (Set.range (tensorHermiteMode («ι» := Fin n))) := by
  have inclusion : Submodule.span ℂ (tensorHermiteMode («ι»:=Fin n) '' {a | ∑i,a i≤p.totalDegree}) ≤
      Submodule.span ℂ (Set.range (tensorHermiteMode («ι»:=Fin n))) :=
    Submodule.span_mono (by rintro _ ⟨a,_,rfl⟩; exact ⟨a,rfl⟩)
  rw [tensorHermiteMode_span_totalDegree] at inclusion
  exact inclusion ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl)

theorem physical_hermite_creation_adjoint
    (B : HilbertBasis (Fin n → ℕ) ℂ (Lp ℂ 2 (volume : Measure Model)))
    (S : MvPolynomial (Fin n) ℂ →ₗ[ℂ] Lp ℂ 2 (volume : Measure Model))
    (mode : ∀a, S (tensorHermiteMode a) = B a) (i : Fin n) (p q : MvPolynomial (Fin n) ℂ) :
    inner ℂ (S (cartesianCreator i p)) (S q) = inner ℂ (S p) (S (pderiv i q)) := by
  classical
  have gram := orthonormal_iff_ite.mp B.orthonormal
  have basisPair (a b : Fin n → ℕ) :
      inner ℂ (S (cartesianCreator i (tensorHermiteMode a))) (B b) =
        inner ℂ (B a) (S (pderiv i (tensorHermiteMode b))) := by
    let up := Function.update a i (a i+1)
    have raise := polynomialCreation_tensorHermiteMode i a (a i)
    rw [Function.update_eq_self,←MvPolynomial.smul_eq_C_mul] at raise
    change inner ℂ (S (polynomialCreation i (tensorHermiteMode a))) (B b) = _
    rw [raise,map_smul,mode,inner_smul_left,gram]
    change (starRingEnd ℂ (hermiteStepCoeff (a i)))*(if up=b then 1 else 0) = _
    cases hb : b i with
    | zero =>
      have lower := pderiv_tensorHermiteMode_vacuum i b
      rw [←hb,Function.update_eq_self] at lower
      have distinct : up≠b := by
        intro h
        have atI := congrFun h i
        simp [up,hb] at atI
      simp [distinct,lower]
    | succ k =>
      let down := Function.update b i k
      have lower := pderiv_tensorHermiteMode_succ i b k
      rw [←hb,Function.update_eq_self,←MvPolynomial.smul_eq_C_mul] at lower
      rw [lower,map_smul,mode,inner_smul_right,gram]
      change _ = hermiteStepCoeff k * (if a=down then 1 else 0)
      have paired : up=b ↔ a=down := by
        constructor
        · intro h
          have same : a i=k := by
            have atI := congrFun h i
            simpa [up,hb] using atI
          funext j
          by_cases ij : j=i
          · subst j; simpa [down] using same
          · simpa [up,down,ij] using congrFun h j
        · intro h
          funext j
          by_cases ij : j=i
          · subst j
            have atI := congrFun h i
            simp [down] at atI
            simp [up,hb,atI]
          · simpa [up,down,ij] using congrFun h j
      by_cases same : up=b
      · have atI := congrFun same i
        have ak : a i=k := by simpa [up,hb] using atI
        simp [same,paired.mp same,ak,hermiteStepCoeff]
      · simp [same,fun eq ↦ same (paired.mpr eq)]
  have right (a : Fin n→ℕ) (v : MvPolynomial (Fin n) ℂ) :
      inner ℂ (S (cartesianCreator i (tensorHermiteMode a))) (S v) =
        inner ℂ (S (tensorHermiteMode a)) (S (pderiv i v)) := by
    induction tensorHermiteMode_span_all v using Submodule.span_induction with
    | mem v hv => obtain ⟨b,rfl⟩ := hv; simpa only [mode] using basisPair a b
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add,inner_add_right,hx,hy]
    | smul c x _ hx => simp only [map_smul,inner_smul_right,hx]
  induction tensorHermiteMode_span_all p using Submodule.span_induction with
  | mem p hp => obtain ⟨a,rfl⟩ := hp; exact right a q
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,inner_add_left,hx,hy]
  | smul c x _ hx => simp only [map_smul,inner_smul_left,hx]

/-- Each normalized polynomial maps to its original Gaussian field in Lebesgue L².
The number operator for every Hermitian matrix is symmetric for this physical inner product. -/
theorem physical_hermite_number_symmetric :
    let Z:=Real.sqrt ((Real.sqrt (2*Real.pi))^n)
    ∃ S : MvPolynomial (Fin n) ℂ →ₗ[ℂ] Lp ℂ 2 (volume : Measure Model),
      Function.Injective S ∧
      (∀ p, (S p : Model→ℂ) =ᵐ[volume] fun x ↦
        ((Z⁻¹:ℝ):ℂ)*MvPolynomial.eval (fun i ↦ (x i:ℂ)) p*(Real.exp (-‖x‖^2/4):ℂ)) ∧
      ∀ K : Matrix (Fin n) (Fin n) ℂ, K.IsHermitian →
        ∀ p q, inner ℂ (S (shiftedNumber K p)) (S q) = inner ℂ (S p) (S (shiftedNumber K q)) := by
  classical
  intro Z
  obtain ⟨B,original,_⟩ := physical_hermite_l2_basis (n:=n)
  let b := Basis.mk (tensorHermiteMode_linearIndependent («ι»:=Fin n))
    (fun p _ ↦ tensorHermiteMode_span_all p)
  let S := (Finsupp.linearCombination ℂ (fun a ↦ B a)).comp b.repr.toLinearMap
  have independent : Function.Injective (Finsupp.linearCombination ℂ (fun a ↦ B a)) :=
    B.orthonormal.linearIndependent
  have inj : Function.Injective S := independent.comp b.repr.injective
  have mode (a:Fin n→ℕ) : S (tensorHermiteMode a)=B a := by
    have bi : b a=tensorHermiteMode a := by simp [b]
    change Finsupp.linearCombination ℂ (fun a ↦ B a) (b.repr (tensorHermiteMode a))=_
    rw [←bi,b.repr_self]
    simp
  refine ⟨S,inj,?_,?_⟩
  · intro p
    induction tensorHermiteMode_span_all p using Submodule.span_induction with
    | mem p hp => obtain ⟨a,rfl⟩:=hp; rw [mode]; exact original a
    | zero =>
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Model)] with x hx
      simp [hx]
    | add p q _ _ hp hq =>
      rw [map_add]
      filter_upwards [Lp.coeFn_add (S p) (S q),hp,hq] with x hx h₁ h₂
      rw [hx,Pi.add_apply,h₁,h₂,map_add]
      ring
    | smul c p _ hp =>
      rw [map_smul]
      filter_upwards [Lp.coeFn_smul c (S p),hp] with x hx h
      rw [hx,Pi.smul_apply,smul_eq_mul,h,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C]
      ring
  · intro K self p q
    have adj := physical_hermite_creation_adjoint B S mode
    have transpose (i j:Fin n) : (starRingEnd ℂ) (K i j) = K j i :=
      congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A j i) self.eq
    have traceReal : (starRingEnd ℂ) K.trace=K.trace := by
      simp only [Matrix.trace,map_sum,Matrix.diag_apply,transpose]
    have pair (i j:Fin n) :
        inner ℂ (S (polynomialCreation j (pderiv i p))) (S q) =
          inner ℂ (S p) (S (polynomialCreation i (pderiv j q))) := by
      rw [show inner ℂ (S (polynomialCreation j (pderiv i p))) (S q)=_ from adj j _ _]
      simpa only [inner_conj_symm] using (congrArg (starRingEnd ℂ) (adj i (pderiv j q) p)).symm
    simp only [shiftedNumber_apply,map_add,map_smul,map_sum,inner_add_left,inner_add_right,
      sum_inner,inner_sum,inner_smul_left,inner_smul_right,traceReal,transpose,pair]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i j ↦
      K j i * inner ℂ (S p) (S (polynomialCreation i (pderiv j q))))]

private theorem eigen_mem_annihilating_poles {A : Type*} [AddCommGroup A] [Module ℂ A]
    (T : Module.End ℂ A) (poles : List ℂ) (x : A) {c : ℂ} (nonzero : x≠0) (eigen : T x = c • x)
    (annihilated : afterPoles T poles x=0) : c∈poles := by
  induction poles with
  | nil => exact (nonzero annihilated).elim
  | cons a rest ih =>
    by_cases same : c=a
    · simp [same]
    apply List.mem_cons_of_mem a
    apply ih
    change afterPoles T rest (x-a⁻¹ • T x)=0 at annihilated
    have nonunit : 1-a⁻¹*c≠0 := by
      by_cases null : a=0
      · simp [null]
      · intro h
        have prod : a⁻¹*c=1 := (sub_eq_zero.mp h).symm
        have canceled := congrArg (fun z : ℂ ↦ a*z) prod
        apply same
        simpa only [←mul_assoc,mul_inv_cancel₀ null,one_mul,mul_one] using canceled
    rw [eigen,smul_smul,show x-(a⁻¹*c) • x=(1-a⁻¹*c) • x from
      by rw [sub_smul,one_smul],map_smul] at annihilated
    exact (smul_eq_zero.mp annihilated).resolve_left nonunit

private theorem physical_finite_symmetric_gap {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [FiniteDimensional ℂ X] (T : Module.End ℂ X) (symmetric : T.IsSymmetric) (gap : ℝ)
    (positive : 0≤gap) (floors : ∀ value : ℝ, ∀ v : X, v≠0 → T v=(value:ℂ) • v → gap≤|value|)
    (x : X) : gap*‖x‖≤‖T x‖ := by
  classical
  let B:=symmetric.eigenvectorBasis (n:=Module.finrank ℂ X) rfl
  have row (i : Fin (Module.finrank ℂ X)) : gap*‖B.repr x i‖≤‖B.repr (T x) i‖ := by
    have spec:=symmetric.hasEigenvector_eigenvectorBasis (n:=Module.finrank ℂ X) rfl i
    have lower:=floors _ (B i) spec.2 (symmetric.apply_eigenvectorBasis rfl i)
    rw [show B.repr (T x) i=_ from symmetric.eigenvectorBasis_apply_self_apply rfl x i,norm_mul,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right lower (norm_nonneg _)
  have sum : (gap*‖x‖)^2≤‖T x‖^2 := calc
    _=gap^2 * ∑i,‖B.repr x i‖^2 := by
      rw [←PiLp.norm_sq_eq_of_L2 _ _,B.repr.norm_map,mul_pow]
    _≤∑i,‖B.repr (T x) i‖^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [←mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg positive (norm_nonneg _)) (row i) 2
    _=_ := by rw [←PiLp.norm_sq_eq_of_L2 _ _,B.repr.norm_map]
  nlinarith [norm_nonneg (T x),mul_nonneg positive (norm_nonneg x)]

/-- The inverse polynomial used by the original two Gaussian rows loses precisely the
inverse of its smallest allowed physical pole. The norm is the Fourier-independent
Lebesgue L² norm of the same Cartesian Gaussian polynomial. -/
theorem physical_hermite_original_curl_gap :
    let Z:=Real.sqrt ((Real.sqrt (2*Real.pi))^n)
    ∃ S : MvPolynomial (Fin n) ℂ →ₗ[ℂ] Lp ℂ 2 (volume : Measure Model),
      (∀ p, (S p : Model→ℂ) =ᵐ[volume] fun x ↦
        ((Z⁻¹:ℝ):ℂ)*MvPolynomial.eval (fun i ↦ (x i:ℂ)) p*(Real.exp (-‖x‖^2/4):ℂ)) ∧
      ∀ (D₀ : ℕ) (m₀ : ℝ), 0<m₀ → ∀ U : Matrix (Fin n) (Fin 2) ℂ, (twoColumnGram U).PosDef →
        ∀ gap : ℝ, 0<gap →
          (∀ u≤D₀+n,∀ v≤D₀+n, gap≤|((u:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+
            ((v:ℝ)+1)*spectralMinus (gramCross U) (gramDet U)|) →
          ∀ f∈restrictTotalDegree (Fin n) ℂ D₀,
            m₀*gap*‖S (originalCurlInverse D₀ m₀ U f)‖≤‖S f‖ := by
  classical
  intro Z
  obtain ⟨S,inj,original,symmetric⟩ := physical_hermite_number_symmetric (n:=n)
  refine ⟨S,original,?_⟩
  intro D₀ m₀ hm U gram gap hg floor
  let cut:=restrictTotalDegree (Fin n) ℂ D₀
  haveI : FiniteDimensional ℂ cut := by
    let orders: Set (Fin n→ℕ) := {a | ∑i,a i≤D₀}
    have compactOrders : orders.Finite := (Set.Finite.pi' (fun _ : Fin n ↦ Set.finite_le_nat D₀)).subset
      fun a ha i ↦ (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j)) (Finset.mem_univ i)).trans ha
    change FiniteDimensional ℂ (restrictTotalDegree (Fin n) ℂ D₀)
    rw [←tensorHermiteMode_span_totalDegree]
    exact Module.Finite.span_of_finite ℂ (compactOrders.image _)
  let embedding:=S.domRestrict cut
  have embeddingInj : Function.Injective embedding := fun _ _ eqn ↦ Subtype.ext (inj eqn)
  let e:=LinearEquiv.ofInjective embedding embeddingInj
  letI : FiniteDimensional ℂ (LinearMap.range embedding) := Module.Finite.of_surjective e.toLinearMap e.surjective
  let curl:=physicalRowCurl m₀ U
  let restricted:Module.End ℂ cut := curl.restrict (physicalRowCurl_cut m₀ hm.le U D₀)
  let scalar:ℂ := Complex.I*(m₀:ℂ)
  have scalarNe:scalar≠0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne')
  let reduced:Module.End ℂ cut := scalar⁻¹ • restricted
  let T:Module.End ℂ (LinearMap.range embedding) := (e.toLinearMap.comp reduced).comp e.symm.toLinearMap
  have transport (x:cut) : T (e x)=e (reduced x) := by simp [T]
  have recover (x:cut) : (reduced x).val=shiftedNumber (twoColumnOperator U) x.val := by
    change scalar⁻¹ • physicalRowCurl m₀ U x.val=_
    rw [physicalRowCurl_shiftedNumber _ hm.le,smul_smul]
    change (scalar⁻¹*scalar) • _=_
    rw [inv_mul_cancel₀ scalarNe,one_smul]
  have sym : T.IsSymmetric := by
    intro x y
    obtain ⟨u,rfl⟩:=e.surjective x
    obtain ⟨v,rfl⟩:=e.surjective y
    rw [transport,transport]
    change inner ℂ (S (reduced u).val) (S v.val)=inner ℂ (S u.val) (S (reduced v).val)
    rw [recover,recover]
    exact symmetric _ (twoColumnOperator_isHermitian U) _ _
  let p:=spectralPlus (gramCross U) (gramDet U)
  let q:=spectralMinus (gramCross U) (gramDet U)
  have noPole (i) (hi:i≤D₀+Fintype.card (Fin n)) (j) (hj:j≤D₀+Fintype.card (Fin n)) :
      ((i:ℝ)+1)*p+((j:ℝ)+1)*q≠0 := by
    have paid:=floor i (by simpa using hi) j (by simpa using hj)
    exact abs_pos.mp (hg.trans_le paid)
  have solved:=originalCurlInverse_spec D₀ m₀ hm U gram noPole
  have eigenGap (evalue:ℝ) (v:LinearMap.range embedding) (hn:v≠0) (he:T v=(evalue:ℂ) • v) : gap≤|evalue| := by
    let x:=e.symm v
    have ex:e x=v:=e.apply_symm_apply _
    have xn:x.val≠0:=by
      intro null
      have hzero:x=0:=Subtype.ext null
      exact hn (by rw [←ex,hzero,map_zero])
    have xeq:reduced x=(evalue:ℂ) • x:=e.injective (by rw [←transport,map_smul,ex,he])
    have spec:=congrArg (fun y:cut ↦ scalar • y.val) xeq
    change scalar • (scalar⁻¹ • curl x.val)=scalar • ((evalue:ℂ) • x.val) at spec
    rw [smul_smul,mul_inv_cancel₀ scalarNe,one_smul,smul_smul] at spec
    let poles:=branchPoles (D₀+Fintype.card (Fin n)) m₀ p q
    have annihilated:afterPoles curl poles x.val=0:=by
      have both:=inverseAtPoles_add_error curl poles x.val
      change curl (originalCurlInverse D₀ m₀ U x.val)+afterPoles curl poles x.val=x.val at both
      rw [(solved x.val x.property).2] at both
      exact add_eq_left.mp both
    have found:=eigen_mem_annihilating_poles curl poles x.val xn spec annihilated
    obtain ⟨ij,_,val⟩:=List.mem_map.mp found
    have eqv:((ij.1.val:ℝ)+1)*p+((ij.2.val:ℝ)+1)*q=evalue :=
      Complex.ofReal_injective (mul_left_cancel₀ scalarNe val)
    rw [←eqv]
    exact floor _ (by simpa using Nat.le_of_lt_succ ij.1.isLt) _ (by simpa using Nat.le_of_lt_succ ij.2.isLt)
  intro f hf
  let answer:cut:=⟨originalCurlInverse D₀ m₀ U f,(solved f hf).1⟩
  have cost:=physical_finite_symmetric_gap T sym gap hg.le eigenGap (e answer)
  rw [transport] at cost
  change gap*‖S answer.val‖≤‖S (scalar⁻¹ • curl answer.val)‖ at cost
  rw [show curl answer.val=f from (solved f hf).2,map_smul,norm_smul,norm_inv,
    show ‖scalar‖=m₀ from by simp [scalar,hm.le,abs_of_nonneg hm.le]] at cost
  calc
    _=m₀*(gap*‖S answer.val‖):=by ring
    _≤m₀*(m₀⁻¹*‖S f‖):=mul_le_mul_of_nonneg_left cost hm.le
    _=_:=by rw [←mul_assoc,mul_inv_cancel₀ hm.ne',one_mul]

/-- The separated ratio of the actual mark pays the original polynomial inverse in
physical L², uniformly through the finite degree. Both the inverse and its right-hand
side use the same unrotated Cartesian synthesis. -/
theorem MaterialHaarRoom.pure_draw_curl_l2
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
    let minus:=spectralMinus (gramCross U) (gramDet U)
    let Z:=Real.sqrt ((Real.sqrt (2*Real.pi))^n)
    ∃ S : MvPolynomial (Fin n) ℂ →ₗ[ℂ] Lp ℂ 2 (volume : Measure Model),
      (∀ p, (S p : Model→ℂ) =ᵐ[volume] fun x ↦
        ((Z⁻¹:ℝ):ℂ)*MvPolynomial.eval (fun i ↦ (x i:ℂ)) p*(Real.exp (-‖x‖^2/4):ℂ)) ∧
      ∀ D₀ : ℕ, ∀ m₀ : ℝ, 0<m₀ → ∀ f : MvPolynomial (Fin n) ℂ, f.totalDegree≤D₀ →
        let solution:=originalCurlInverse D₀ m₀ U f
        physicalRowCurl m₀ U solution=f ∧
          ‖S solution‖ ≤ (((D₀+n:ℕ):ℝ)+1)^2 / (m₀*(|minus| * ε₀))*‖S f‖ := by
  classical
  intro field point pair U minus Z
  obtain ⟨S,original,cost⟩:=physical_hermite_original_curl_gap (n:=n)
  refine ⟨S,original,?_⟩
  have data:=field.angular.physical point (field.inside z hz t)
  have gram : twoColumnGram U=phaseRowGram pair.1 pair.2 :=
    sqrtWeightedColumns_gram_eq_phaseRowGram (field.angular.hessian point) pair.1 pair.2
      data.2.2.1 data.2.2.2.1 data.2.2.2.2.1.posSemidef
  have definite : (twoColumnGram U).PosDef := gram.symm ▸ data.2.2.2.2.2.2.1
  have measured:=P.pure_draw_transport j z hz t positive selected
  have strict : 0 < |minus| * ε₀ := mul_pos (abs_pos.mpr measured.1.ne) positive
  intro D₀ m₀ hm f hf solution
  let H:=(((D₀+n:ℕ):ℝ)+1)^2
  have hH:0<H:=by dsimp [H]; positivity
  let gap:=|minus| * ε₀/H
  have gapPos:0<gap:=div_pos strict hH
  have reserve (i) (hi:i≤D₀+n) (l) (_:l≤D₀+n) :
      gap≤|((i:ℝ)+1)*spectralPlus (gramCross U) (gramDet U)+((l:ℝ)+1)*minus| := by
    have base: (i:ℝ)+1 ≤ ((D₀+n:ℕ):ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hi 1
    have denom : ((i:ℝ)+1)^2≤H := pow_le_pow_left₀ (by positivity) base 2
    exact (div_le_div_of_nonneg_left strict.le (by positivity) denom).trans (measured.2.1 i l)
  have paid:=cost D₀ m₀ hm U definite gap gapPos reserve f ((mem_restrictTotalDegree _ _ _).mpr hf)
  have exactSolution:=originalCurlInverse_spec D₀ m₀ hm U definite
    (fun i hi l hl ↦ abs_pos.mp (gapPos.trans_le (reserve i (by simpa using hi) l (by simpa using hl))))
    f ((mem_restrictTotalDegree _ _ _).mpr hf)
  refine ⟨exactSolution.2,?_⟩
  have divBound:= (le_div_iff₀ (mul_pos hm gapPos)).mpr (by simpa only [mul_comm] using paid)
  calc
    ‖S solution‖ ≤ ‖S f‖/(m₀*gap) := divBound
    _=H/(m₀*(|minus| * ε₀))*‖S f‖ := by dsimp only [gap]; field_simp [hm.ne',strict.ne',hH.ne'] <;> ring

end PhysicalHermiteCurl

#print axioms physical_hermite_number_symmetric
#print axioms physical_hermite_original_curl_gap
#print axioms MaterialHaarRoom.pure_draw_curl_l2

section PhysicalHermiteDecay

open MeasureTheory MvPolynomial CriticalEmbedding.Correction.Phase1
  CriticalEmbedding.Endpoint.GaussianPrimary CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open scoped LineDeriv

def physicalPolynomialValue (p:MvPolynomial (Fin n) ℂ) (x:Model) : ℂ :=
  eval (fun i ↦ (x i:ℂ)) p

private theorem physicalPolynomial_temperate (p:MvPolynomial (Fin n) ℂ) :
    Function.HasTemperateGrowth (physicalPolynomialValue p) := by
  induction p using MvPolynomial.induction_on with
  | C z => simpa [physicalPolynomialValue] using (Function.HasTemperateGrowth.const (E:=Model) z)
  | add p q hp hq => simpa [physicalPolynomialValue,Pi.add_def] using hp.add hq
  | mul_X p i hp =>
    have hi:(fun x:Model ↦ (x i:ℂ)).HasTemperateGrowth :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth
    simpa [physicalPolynomialValue,Pi.mul_def] using hp.mul hi

def physicalGaussianMode (p:MvPolynomial (Fin n) ℂ) : SchwartzMap Model ℂ :=
  let vacuum:SchwartzMap Model ℝ := polynomialGaussian (fun _:Model ↦ (1:ℝ))
    (fun x ↦ (1/4:ℝ)*‖x‖^2) (by fun_prop) (by fun_prop) (by norm_num : 0<(1/4:ℝ)) (fun _ ↦ le_rfl)
  SchwartzMap.smulLeftCLM ℂ (physicalPolynomialValue p) (vacuum.postcompCLM Complex.ofRealCLM)

theorem physicalGaussianMode_apply (p:MvPolynomial (Fin n) ℂ) (x:Model) :
    physicalGaussianMode p x=physicalPolynomialValue p x*(Real.exp (-‖x‖^2/4):ℂ) := by
  unfold physicalGaussianMode
  rw [SchwartzMap.smulLeftCLM_apply_apply (physicalPolynomial_temperate p)]
  change _ * ((1*Real.exp (-((1/4:ℝ)*‖x‖^2)):ℝ):ℂ)=_
  rw [one_mul,show -((1/4:ℝ)*‖x‖^2) = -‖x‖^2/4 by ring]

private theorem physicalPolynomialValue_partial (p:MvPolynomial (Fin n) ℂ) (i:Fin n) (x:Model) :
    fderiv ℝ (physicalPolynomialValue p) x (EuclideanSpace.single i 1)=physicalPolynomialValue (pderiv i p) x := by
  induction p using MvPolynomial.induction_on with
  | C z => simp [physicalPolynomialValue]
  | add p q hp hq =>
    have add : physicalPolynomialValue (p+q)=(fun z:Model ↦ physicalPolynomialValue p z+physicalPolynomialValue q z) :=
      funext fun _ ↦ map_add _ _ _
    rw [add,fderiv_fun_add ((physicalPolynomial_temperate p).1.differentiable (by simp)).differentiableAt ((physicalPolynomial_temperate q).1.differentiable (by simp)).differentiableAt,
      ContinuousLinearMap.add_apply,hp,hq]
    simp [physicalPolynomialValue]
  | mul_X p j hp =>
    let proj:=Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜:=ℝ) j)
    have mul : physicalPolynomialValue (p*MvPolynomial.X j)=(fun z:Model ↦ physicalPolynomialValue p z*proj z) :=
      funext fun _ ↦ by simp [physicalPolynomialValue,proj]
    rw [mul,fderiv_fun_mul ((physicalPolynomial_temperate p).1.differentiable (by simp)).differentiableAt proj.differentiableAt,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      proj.fderiv,hp]
    by_cases same:i=j
    · subst j; simp [physicalPolynomialValue,proj,pderiv_mul,PiLp.single_apply,add_comm]
    · simp [physicalPolynomialValue,proj,pderiv_mul,pderiv_X_of_ne same,PiLp.single_apply,same,Ne.symm same]

def physicalGaussianHalfCoordinate (i:Fin n) (f:SchwartzMap Model ℂ) : SchwartzMap Model ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x:Model ↦ (x i:ℂ)/2) f

theorem physicalGaussianHalfCoordinate_apply (i:Fin n) (f:SchwartzMap Model ℂ) (x:Model) :
    physicalGaussianHalfCoordinate i f x=((x i:ℂ)/2)*f x := by
  have hg:(fun y:Model ↦ (y i:ℂ)/2).HasTemperateGrowth := by
    simp only [div_eq_mul_inv]
    exact (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth.mul (.const _)
  exact SchwartzMap.smulLeftCLM_apply_apply hg f x

theorem physicalGaussianMode_partial (p:MvPolynomial (Fin n) ℂ) (i:Fin n) :
    ∂_{EuclideanSpace.single i (1:ℝ)} (physicalGaussianMode p)=
      physicalGaussianMode (pderiv i p)-physicalGaussianHalfCoordinate i (physicalGaussianMode p) := by
  ext x
  let v:=EuclideanSpace.single i (1:ℝ)
  let scalar:=fun y:Model ↦ (Real.exp (-‖y‖^2/4):ℂ)
  have gDeriv:fderiv ℝ scalar x v=(-(x i:ℂ)/2)*scalar x := by
    let t:=fun y:Model ↦ ((-(1/4:ℝ))*‖y‖^2)
    have dg:=((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1/4:ℝ))).exp
    have composed:=Complex.ofRealCLM.hasFDerivAt.comp x dg
    have represented:scalar=Complex.ofRealCLM ∘ (fun y:Model ↦ Real.exp (t y)) := by
      funext y; change (Real.exp (-‖y‖^2/4):ℂ)=(Real.exp ((-(1/4:ℝ))*‖y‖^2):ℂ)
      rw [show -‖y‖^2/4=(-(1/4:ℝ))*‖y‖^2 by ring]
    rw [represented,composed.fderiv]
    simp [t,v,ContinuousLinearMap.comp_apply,EuclideanSpace.inner_single_right]
    <;> push_cast <;> ring
  have repr : (physicalGaussianMode p:Model→ℂ)=fun y ↦ physicalPolynomialValue p y*scalar y :=
    funext (physicalGaussianMode_apply p)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,repr,
    fderiv_fun_mul ((physicalPolynomial_temperate p).1.differentiable (by simp)).differentiableAt (by dsimp [scalar];fun_prop),
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    show fderiv ℝ scalar x (EuclideanSpace.single i 1)=_ from gDeriv,
    physicalPolynomialValue_partial]
  change _ = physicalGaussianMode (pderiv i p) x-physicalGaussianHalfCoordinate i (physicalGaussianMode p) x
  rw [physicalGaussianHalfCoordinate_apply,physicalGaussianMode_apply,physicalGaussianMode_apply]
  dsimp [scalar]
  ring

def physicalIntegralPair (f g : SchwartzMap Model ℂ) : ℂ :=
  (SchwartzMap.integralCLM ℂ volume) (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g)

theorem physicalIntegralPair_apply (f g : SchwartzMap Model ℂ) :
    physicalIntegralPair f g = ∫x:Model,f x*g x := rfl

private theorem physicalIntegralPair_half (i:Fin n) (f g:SchwartzMap Model ℂ) :
    physicalIntegralPair (physicalGaussianHalfCoordinate i f) g=
      physicalIntegralPair f (physicalGaussianHalfCoordinate i g) := by
  apply integral_congr_ae
  filter_upwards with x
  change physicalGaussianHalfCoordinate i f x * g x=f x * physicalGaussianHalfCoordinate i g x
  simp only [physicalGaussianHalfCoordinate_apply]
  ring

private def physicalCreationTest (i:Fin n) (f:SchwartzMap Model ℂ) : SchwartzMap Model ℂ :=
  physicalGaussianHalfCoordinate i f-∂_{EuclideanSpace.single i (1:ℝ)} f

private def physicalAnnihilationTest (i:Fin n) (f:SchwartzMap Model ℂ) : SchwartzMap Model ℂ :=
  physicalGaussianHalfCoordinate i f+∂_{EuclideanSpace.single i (1:ℝ)} f

private theorem physicalIntegralPair_ladders (i:Fin n) (p:MvPolynomial (Fin n) ℂ)
    (f:SchwartzMap Model ℂ) :
    physicalIntegralPair (physicalGaussianMode (polynomialCreation i p)) f=
      physicalIntegralPair (physicalGaussianMode p) (physicalAnnihilationTest i f) ∧
    physicalIntegralPair (physicalGaussianMode (pderiv i p)) f=
      physicalIntegralPair (physicalGaussianMode p) (physicalCreationTest i f) := by
  let g:=physicalGaussianMode p
  let v:=EuclideanSpace.single i (1:ℝ)
  have diff : ∂_{v} g=physicalGaussianMode (pderiv i p)-physicalGaussianHalfCoordinate i g :=
    physicalGaussianMode_partial p i
  have annih : physicalGaussianMode (pderiv i p)=physicalGaussianHalfCoordinate i g+∂_{v} g := by
    rw [diff]; abel
  have create : physicalGaussianMode (polynomialCreation i p)=physicalGaussianHalfCoordinate i g-∂_{v} g := by
    rw [diff]
    ext x
    change physicalGaussianMode (polynomialCreation i p) x =
      physicalGaussianHalfCoordinate i g x-(physicalGaussianMode (pderiv i p) x-physicalGaussianHalfCoordinate i g x)
    simp only [physicalGaussianHalfCoordinate_apply,g,physicalGaussianMode_apply,physicalPolynomialValue,
      polynomialCreation,map_sub,map_mul,eval_X]
    ring
  have derivative : physicalIntegralPair g (∂_{v} f) = -physicalIntegralPair (∂_{v} g) f :=
    SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left (μ:=volume) g f v
  have half:=physicalIntegralPair_half i g f
  constructor
  · rw [create]
    change physicalIntegralPair _ _=physicalIntegralPair g (physicalGaussianHalfCoordinate i f+∂_{v} f)
    simpa only [physicalIntegralPair,map_sub,map_add,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply]
      using (show physicalIntegralPair (physicalGaussianHalfCoordinate i g) f-physicalIntegralPair (∂_{v} g) f=
        physicalIntegralPair g (physicalGaussianHalfCoordinate i f)+physicalIntegralPair g (∂_{v} f) by rw [half,derivative]; ring)
  · rw [annih]
    change physicalIntegralPair _ _=physicalIntegralPair g (physicalGaussianHalfCoordinate i f-∂_{v} f)
    simpa only [physicalIntegralPair,map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
      using (show physicalIntegralPair (physicalGaussianHalfCoordinate i g) f+physicalIntegralPair (∂_{v} g) f=
        physicalIntegralPair g (physicalGaussianHalfCoordinate i f)-physicalIntegralPair g (∂_{v} f) by rw [half,derivative]; ring)

def physicalShiftedOscillator (f:SchwartzMap Model ℂ) : SchwartzMap Model ℂ :=
  f+∑i:Fin n,physicalCreationTest i (physicalAnnihilationTest i f)

theorem physicalIntegralPair_number (α:Fin n→ℕ) (f:SchwartzMap Model ℂ) :
    let g:=physicalGaussianMode (tensorHermiteMode α)
    physicalIntegralPair g (physicalShiftedOscillator f) =
      ((1+∑i,α i:ℕ):ℂ)*physicalIntegralPair g f := by
  classical
  intro g
  have one (i:Fin n) : physicalIntegralPair g (physicalCreationTest i (physicalAnnihilationTest i f))=
      (α i:ℂ)*physicalIntegralPair g f := by
    rw [←(physicalIntegralPair_ladders i (tensorHermiteMode α) (physicalAnnihilationTest i f)).2,
      ←(physicalIntegralPair_ladders i (pderiv i (tensorHermiteMode α)) f).1,
      polynomialNumber_tensorHermiteMode,←MvPolynomial.smul_eq_C_mul]
    have smul:physicalGaussianMode ((α i:ℂ) • tensorHermiteMode α)=(α i:ℂ) • g := by
      ext x
      simp [g,physicalGaussianMode_apply,physicalPolynomialValue,MvPolynomial.smul_eq_C_mul,mul_assoc]
    rw [smul]
    simp [physicalIntegralPair]
  change physicalIntegralPair g (f+∑i:Fin n,_) = _
  have expand:physicalIntegralPair g (physicalShiftedOscillator f)=
      physicalIntegralPair g f+∑i,physicalIntegralPair g (physicalCreationTest i (physicalAnnihilationTest i f)) := by
    simp only [physicalShiftedOscillator,physicalIntegralPair,map_add,map_sum]
  rw [expand]
  simp only [one,←Finset.sum_mul]
  push_cast
  ring

/-- Applying the shifted harmonic oscillator to the forcing gives the exact polynomial
weight on each original Cartesian coefficient. The weighted square sum is the physical
Lebesgue squared norm of the resulting Schwartz field. -/
theorem physical_schwartz_hermite_weighted_squares :
    let Z:=Real.sqrt ((Real.sqrt (2*Real.pi))^n)
    ∃ B:HilbertBasis (Fin n→ℕ) ℂ (Lp ℂ 2 (volume:Measure Model)),
      (∀α,(B α:Model→ℂ)=ᵐ[volume] fun x↦((Z⁻¹:ℝ):ℂ)*
        MvPolynomial.eval (fun i↦(x i:ℂ)) (tensorHermiteMode α)*(Real.exp (-‖x‖^2/4):ℂ)) ∧
      ∀f:SchwartzMap Model ℂ,∀J:ℕ,∃g:SchwartzMap Model ℂ,
        (∀α,B.repr (g.toLp 2 volume) α=(((1+∑i,α i:ℕ):ℂ)^J)*B.repr (f.toLp 2 volume) α) ∧
        HasSum (fun α:Fin n→ℕ↦((((1+∑i,α i:ℕ):ℝ)^J)*‖B.repr (f.toLp 2 volume) α‖)^2)
          (‖g.toLp 2 volume‖^2) := by
  classical
  intro Z
  obtain ⟨B,original,_⟩:=physical_hermite_l2_basis (n:=n)
  refine ⟨B,original,?_⟩
  have read (α:Fin n→ℕ) (f:SchwartzMap Model ℂ) :
      B.repr (f.toLp 2 volume) α=((Z⁻¹:ℝ):ℂ)*physicalIntegralPair (physicalGaussianMode (tensorHermiteMode α)) f := by
    rw [B.repr_apply_apply,MeasureTheory.L2.inner_def,physicalIntegralPair_apply,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [original α,f.coeFn_toLp 2 volume] with x hx hf
    rw [hx,hf]
    simp only [physicalGaussianMode_apply,physicalPolynomialValue,RCLike.inner_apply,map_mul,
      Complex.conj_ofReal,physical_hermite_eval_conj]
    ring
  have step (α:Fin n→ℕ) (f:SchwartzMap Model ℂ) :
      B.repr ((physicalShiftedOscillator f).toLp 2 volume) α=
        ((1+∑i,α i:ℕ):ℂ)*B.repr (f.toLp 2 volume) α := by
    rw [read,read,physicalIntegralPair_number]
    ring
  intro f J
  let g:SchwartzMap Model ℂ:=(physicalShiftedOscillator^[J]) f
  have coeff (α:Fin n→ℕ) : B.repr (g.toLp 2 volume) α=
      (((1+∑i,α i:ℕ):ℂ)^J)*B.repr (f.toLp 2 volume) α := by
    dsimp only [g]
    induction J with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',step,ih,pow_succ];ring
  refine ⟨g,coeff,?_⟩
  have square: HasSum (fun α:Fin n→ℕ↦‖B.repr (g.toLp 2 volume) α‖^2) (‖g.toLp 2 volume‖^2) := by
    simpa using lp.hasSum_norm (p:=2) (by norm_num) (B.repr (g.toLp 2 volume))
  convert square using 1
  funext α
  rw [coeff,norm_mul,norm_pow]
  simp
end PhysicalHermiteDecay

#print axioms physical_schwartz_hermite_weighted_squares

section PhysicalHermitePointPrices

open MeasureTheory Polynomial CriticalEmbedding.Correction.Phase1
open scoped Polynomial

def physicalHermiteFactor (k:ℕ) (x:ℝ) : ℂ :=
  (normalizedHermite k).eval (x:ℂ)*(Real.exp (-x^2/4):ℂ)

private theorem physicalHermiteFactor_product (i j:ℕ) (x:ℝ) :
    physicalHermiteFactor i x*physicalHermiteFactor j x=
      physicalGaussianPolynomial (normalizedHermite i*normalizedHermite j) x := by
  have scales : -(1/2:ℝ)*x^2=(-x^2/4)+(-x^2/4) := by ring
  simp only [physicalHermiteFactor,physicalGaussianPolynomial,Polynomial.eval_mul,
    scales,Real.exp_add,Complex.ofReal_mul]
  ring

private theorem physicalHermiteFactor_square (j:ℕ) (x:ℝ) :
    ((‖physicalHermiteFactor j x‖^2:ℝ):ℂ)=physicalGaussianPolynomial (normalizedHermite j*normalizedHermite j) x := by
  obtain ⟨s,read⟩:=physical_hermite_real_eval j x
  rw [←physicalHermiteFactor_product,physicalHermiteFactor,read,←Complex.ofReal_mul]
  simp [Complex.norm_real,Real.norm_eq_abs,sq_abs,sq]

private theorem physicalHermiteFactor_integral (j:ℕ) :
    Integrable (fun x:ℝ↦‖physicalHermiteFactor j x‖^2) ∧
      (∫x:ℝ,‖physicalHermiteFactor j x‖^2)=Real.sqrt (2*Real.pi) := by
  have sq (x:ℝ) : ‖physicalGaussianPolynomial (normalizedHermite j*normalizedHermite j) x‖=
      ‖physicalHermiteFactor j x‖^2 := by
    rw [←physicalHermiteFactor_square,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine ⟨(physicalGaussianPolynomial_integrable _).norm.congr (.of_forall sq),?_⟩
  apply Complex.ofReal_injective
  rw [←integral_complex_ofReal]
  simp_rw [physicalHermiteFactor_square]
  simpa only [physicalGaussianPolynomial,Polynomial.eval_mul,if_pos rfl] using physical_normalized_hermite_gram j j

private theorem physicalHermiteFactor_mixed (i j:ℕ) :
    (∫x:ℝ,‖physicalGaussianPolynomial (normalizedHermite i*normalizedHermite j) x‖)≤Real.sqrt (2*Real.pi) := by
  have point (x:ℝ) : ‖physicalGaussianPolynomial (normalizedHermite i*normalizedHermite j) x‖≤
      (‖physicalHermiteFactor i x‖^2+‖physicalHermiteFactor j x‖^2)/2 := by
    rw [←physicalHermiteFactor_product,norm_mul]
    nlinarith only [sq_nonneg (‖physicalHermiteFactor i x‖-‖physicalHermiteFactor j x‖)]
  have left:=physicalHermiteFactor_integral i
  have right:=physicalHermiteFactor_integral j
  calc
    _≤ ∫x:ℝ,(‖physicalHermiteFactor i x‖^2+‖physicalHermiteFactor j x‖^2)/2 :=
      integral_mono (physicalGaussianPolynomial_integrable _).norm ((left.1.add right.1).div_const _) point
    _=Real.sqrt (2*Real.pi) := by rw [integral_div,integral_add left.1 right.1,left.2,right.2];ring

/-- The supremum of each original one-coordinate oscillator mode grows at most
linearly with its occupation number. The bound uses the physical Gaussian Gram. -/
theorem physical_hermite_coordinate_point_price (j:ℕ) (x:ℝ) :
    ‖(normalizedHermite j).eval (x:ℂ)*(Real.exp (-x^2/4):ℂ)‖ ≤
      2*(1+Real.sqrt (2*Real.pi))*((j:ℝ)+1) := by
  let H:=normalizedHermite j
  let Q:=H*H.derivative-hermiteCreation H*H
  let Z:=Real.sqrt (2*Real.pi)
  have positiveZ:0≤Z:=Real.sqrt_nonneg _
  have hdiff (y:ℝ) : HasDerivAt (physicalGaussianPolynomial (H*H))
      (physicalGaussianPolynomial Q y) y := by
    have gauss : HasDerivAt (fun z:ℝ↦Real.exp (-(1/2:ℝ)*z^2)) ((-y)*Real.exp (-(1/2:ℝ)*y^2)) y := by
      convert (((hasDerivAt_id y).pow 2).const_mul (-(1/2:ℝ))).exp using 1 <;> ring
    convert ((H*H).hasDerivAt (y:ℂ)).comp_ofReal.mul gauss.ofReal_comp using 1
    simp only [physicalGaussianPolynomial,Q,hermiteCreation,Polynomial.eval_mul,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.derivative_mul,Polynomial.eval_add,Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  have boundD : (∫y:ℝ,‖physicalGaussianPolynomial Q y‖)≤
      (2*((j:ℝ)+1))*Z := by
    have normStep (k:ℕ) : ‖hermiteStepCoeff k‖≤(k:ℝ)+1 := by
      change ‖((Real.sqrt ((k:ℝ)+1):ℝ):ℂ)‖≤_
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      have sq := Real.sq_sqrt (by positivity : 0≤(k:ℝ)+1)
      by_contra! h
      have big:1<Real.sqrt ((k:ℝ)+1):=lt_of_le_of_lt (le_add_of_nonneg_left (Nat.cast_nonneg k)) h
      nlinarith only [sq,mul_pos (sub_pos.mpr big) (Real.sqrt_pos.mpr (by positivity : 0<(k:ℝ)+1)),h]
    have price (k a b:ℕ) : (∫y:ℝ,‖physicalGaussianPolynomial
        (C (hermiteStepCoeff k)*(normalizedHermite a*normalizedHermite b)) y‖) ≤ ((k:ℝ)+1)*Z := by
      have factor (y:ℝ):physicalGaussianPolynomial (C (hermiteStepCoeff k)*(normalizedHermite a*normalizedHermite b)) y=
          hermiteStepCoeff k*physicalGaussianPolynomial (normalizedHermite a*normalizedHermite b) y := by
        simp [physicalGaussianPolynomial,mul_assoc]
      simp_rw [factor,norm_mul]
      rw [integral_const_mul]
      exact mul_le_mul (normStep k) (physicalHermiteFactor_mixed a b) (integral_nonneg fun _↦norm_nonneg _) (by positivity)
    let U:=hermiteCreation H*H
    let Dn:=H*H.derivative
    have up : (∫y:ℝ,‖physicalGaussianPolynomial U y‖)≤((j:ℝ)+1)*Z := by
      dsimp only [U,H];rw [(normalizedHermite_ladders j).1,mul_assoc];exact price j (j+1) j
    have down : (∫y:ℝ,‖physicalGaussianPolynomial Dn y‖)≤((j:ℝ)+1)*Z := by
      cases j with
      | zero =>
        simp [Dn,H,normalizedHermite,hermiteFactorialNormalizer,hermiteMode_zero,physicalGaussianPolynomial,positiveZ]
      | succ k =>
        dsimp only [Dn,H]
        rw [(normalizedHermite_ladders k).2,mul_left_comm (normalizedHermite (k+1))]
        exact (price k (k+1) k).trans (mul_le_mul_of_nonneg_right (by push_cast;linarith) positiveZ)
    have point (y:ℝ):‖physicalGaussianPolynomial Q y‖≤‖physicalGaussianPolynomial Dn y‖+
        ‖physicalGaussianPolynomial U y‖ := by
      simpa only [physicalGaussianPolynomial,Q,Dn,U,Polynomial.eval_sub,sub_mul] using
        norm_sub_le (physicalGaussianPolynomial Dn y) (physicalGaussianPolynomial U y)
    have total:=integral_mono (physicalGaussianPolynomial_integrable _).norm
      ((physicalGaussianPolynomial_integrable _).norm.add (physicalGaussianPolynomial_integrable _).norm) point
    rw [integral_add (physicalGaussianPolynomial_integrable _).norm (physicalGaussianPolynomial_integrable _).norm] at total
    linarith
  have tail:=tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a:=x) (fun y _↦hdiff y)
    (physicalGaussianPolynomial_integrable Q).integrableOn (physicalGaussianPolynomial_integrable (H*H)).integrableOn
  have val:=integral_Iic_of_hasDerivAt_of_tendsto' (a:=x) (fun y _↦hdiff y)
    (physicalGaussianPolynomial_integrable Q).integrableOn tail
  rw [sub_zero] at val
  have sq : ‖physicalHermiteFactor j x‖^2 ≤ 2*((j:ℝ)+1)*Z := by
    calc
      _=‖physicalGaussianPolynomial (H*H) x‖ := by rw [←physicalHermiteFactor_square,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      _≤∫y in Set.Iic x,‖physicalGaussianPolynomial Q y‖ := by rw [←val];exact norm_integral_le_integral_norm _
      _≤∫y:ℝ,‖physicalGaussianPolynomial Q y‖ := by
        exact setIntegral_le_integral (physicalGaussianPolynomial_integrable Q).norm (ae_of_all _ fun _↦norm_nonneg _)
      _≤_ := boundD
  change ‖physicalHermiteFactor j x‖≤2*(1+Z)*((j:ℝ)+1)
  have base:0≤Z*((j:ℝ)+1):=mul_nonneg positiveZ (by positivity)
  nlinarith only [sq,sq_nonneg (‖physicalHermiteFactor j x‖-1), Nat.cast_nonneg (α:=ℝ) j,base]

end PhysicalHermitePointPrices

end RegisteredAddressPairs
end FirstReachedDensity
end
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
