import CriticalEmbedding.Coefficients.Shape.PrimaryObservers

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

/-- The difference between the actual finite angular rule and its own original
Haar integral at one positive site, before summing over sheets or centers. -/
def chargedAngularDifference {Θ:Type} [MeasurableSpace Θ] {μ:Measure Θ}
    (atoms:OriginalAngularAtoms μ) (U:GlobalSamplingPrimary Θ n M)
    (ob:OpenPartialHomeomorph M Model) (z:Model) : ChartForm Model :=
  atoms.diagonal U ob z-∫θ,U.chartMean ob θ z ∂μ

theorem chargedAngularDifference_read {Θ:Type} [MeasurableSpace Θ] {μ:Measure Θ}
    (atoms:OriginalAngularAtoms μ) (U:GlobalSamplingPrimary Θ n M)
    (ob:OpenPartialHomeomorph M Model) (z u v:Model)
    (hi:Integrable (fun θ=>U.chartMean ob θ z) μ) :
    chargedAngularDifference atoms U ob z u v=
      atoms.read (fun θ=>U.chartMean ob θ z u v)-∫θ,U.chartMean ob θ z u v ∂μ := by
  have ev:(∫θ,U.chartMean ob θ z ∂μ) u v=∫θ,U.chartMean ob θ z u v ∂μ:=
    ((bilinearEvaluation u v).integral_comp_comm hi).symm
  change atoms.diagonal U ob z u v-(∫θ,U.chartMean ob θ z ∂μ) u v=_
  rw [ev,atoms.diagonal_eq_read]
  simp only [OriginalAngularAtoms.read,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul]

theorem ReachedGaussianPartition.charged_site_quadrature_regular
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (admitted:∀a,E₀.admitsBand R order par x h i a)
    (step:{t:ℝ//0<t}) (l:Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (atoms:OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (ob:OpenPartialHomeomorph M Model) (maximal:ob∈maximalAtlas IM ∞ M) :
    let d:=Real.sqrt (h^x)
    let U:=E₀.chargedGridPrimary R order p C par band i d step l
    ContDiffOn ℝ ∞ (chargedAngularDifference atoms U ob) ob.target := by
  classical
  intro d U
  let key:=(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
  let c:=physicalLatticeSite (step:ℝ) key.2.val
  let jac:=((step:ℝ)/d)^n
  let G:=E₀.gaussian R order i
  let law:=G.law₀
  let P:=(R i.val).packet
  letI : CompactSpace P.commonBody:=isCompact_iff_compactSpace.mp G.compactAngle
  letI : IsFiniteMeasure law:=G.law₀_finite
  have hc:c∈(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
    ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp key.2.property)
  apply (atoms.diagonal_smooth U ob maximal).sub
  apply contDiffOn_infty.2
  intro m
  let obs:NativeMeanObservation P.commonBody Model (ChartForm Model) m:=
    U.observed ob maximal ∅ isCompact_empty (empty_subset _)
      (fun k _=>E₀.charged_grid_angular_jets R order p C par band hp i key.1 (admitted key.1)
        ob maximal c hc jac k)
  exact obs.mean_regular law

/-- The normalized Gaussian lattice, including its spatial Jacobian, pays
every occupied center in a single room. Its bound is independent of the
number of spatial sites and permits a different moment rule at each site. -/
theorem ReachedGaussianPartition.fixed_moment_room_jets
    (order p N:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (admitted:∀a,E₀.admitsBand R order par x h i a)
    (step:{t:ℝ//0<t}) (fine:(step:ℝ)≤Real.sqrt (h^x)) (count:ℕ)
    (counted:(R i.val).packet.count≤count) (rate B:ℝ) (positive:0<rate) (nn:0≤B)
    (atoms:Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    let d:=Real.sqrt (h^x)
    let I:=E₀.chargedGridIndex R i step
    let c:=fun l:Fin (Fintype.card I)=>
      physicalLatticeSite (step:ℝ) (((Fintype.equivFin I).symm l).2.val)
    let e:=site.chart (owner i.val)
    let prim:=E₀.chargedGridPrimary R order p C par band i d step
    let V:=ball (R i.val).center (E₀.width i.val/2)
    let δ:{t:ℝ//0<t}:=⟨h^x,Real.rpow_pos_of_pos hp _⟩
    let universePrice:=(exists_original_physical_gaussian_lattice_mass n rate positive).choose
    (∀ l,∀z∈V,∀k≤N,((δ:ℝ)^k)*‖iteratedFDeriv ℝ k (chargedAngularDifference (atoms l) (prim l) e) z‖≤
      (((step:ℝ)/d)^n)*B*Real.exp (-rate*‖siteOffset d z (c l)‖^2)) →
    WeightedJetBound N δ V (fun z=>∑l,chargedAngularDifference (atoms l) (prim l) e z)
      ((count:ℝ)*B*universePrice) := by
  classical
  intro d I c e prim V δ universePrice point
  let K:=closedBall (R i.val).center (E₀.width i.val)
  let sites:=physicalLatticeSites K (isCompact_closedBall _ _) step
  let jac:=((step:ℝ)/d)^n
  have hd:0<d:=Real.sqrt_pos.mpr δ.property
  have price:0<universePrice:=(exists_original_physical_gaussian_lattice_mass n rate positive).choose_spec.1
  have targe:V⊆e.target:=by
    intro z hz
    exact (E₀.equation R i).inside (((E₀.buffer i.val).2
      (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz))).1)
  refine ⟨mul_nonneg (mul_nonneg (Nat.cast_nonneg _) nn) price.le,?_⟩
  intro k hk z hz
  let one:=fun l:Fin (Fintype.card I)=>chargedAngularDifference (atoms l) (prim l) e
  have smooth(l):ContDiffAt ℝ k (one l) z:=
    ((E₀.charged_site_quadrature_regular R order p C par band hp i admitted step l (atoms l) e
      (original_mixed_chart_maximal (site:=site) _)).contDiffAt (e.open_target.mem_nhds (targe hz))).of_le (by simp)
  change _*‖iteratedFDeriv ℝ k (fun y=>∑l,one l y) z‖≤_
  rw [iteratedFDeriv_fun_sum_apply (fun l _=>smooth l)]
  let φ:=fun m:Fin n→ℤ=>Real.exp (-rate*‖siteOffset d z (physicalLatticeSite (step:ℝ) m)‖^2)
  have mass:jac*(∑m∈sites,φ m)≤universePrice:=
    (exists_original_physical_gaussian_lattice_mass n rate positive).choose_spec.2 K (isCompact_closedBall _ _)
      step d z hd fine
  let enum:Fin (Fintype.card I)≃I:=(Fintype.equivFin I).symm
  let pay:=fun a:I=>jac*B*φ a.2.val
  have per:∀ l:Fin (Fintype.card I),((δ:ℝ)^k)*‖iteratedFDeriv ℝ k (one l) z‖≤pay (enum l):=
    fun l=>point l z hz k hk
  calc
    _≤((δ:ℝ)^k)*∑l,‖iteratedFDeriv ℝ k (one l) z‖:=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg δ.property.le _)
    _≤∑l,pay (enum l):=by rw [Finset.mul_sum];exact Finset.sum_le_sum fun l _=>per l
    _=∑a:I,pay a:=enum.sum_comp _
    _=((R i.val).packet.count:ℝ)*B*(jac*∑m∈sites,φ m):=by
      change (∑a:Fin (R i.val).packet.count × ↥sites,jac*B*φ a.2.val)=_
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_coe_sort,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      ring
    _≤((R i.val).packet.count:ℝ)*B*universePrice:=
      mul_le_mul_of_nonneg_left mass (mul_nonneg (Nat.cast_nonneg _) nn)
    _≤(count:ℝ)*B*universePrice:=by
      apply mul_le_mul_of_nonneg_right _ price.le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast counted) nn

theorem ReachedGaussianPartition.charged_site_angle_integrable
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (admitted:∀a,E₀.admitsBand R order par x h i a)
    (step:{t:ℝ//0<t}) (l:Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (ob:OpenPartialHomeomorph M Model) (maximal:ob∈maximalAtlas IM ∞ M) (z:Model) (hz:z∈ob.target) :
    let d:=Real.sqrt (h^x)
    let U:=E₀.chargedGridPrimary R order p C par band i d step l
    Integrable (fun θ=>U.chartMean ob θ z) (E₀.gaussian R order i).law₀ := by
  intro d U
  let key:=(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
  let c:=physicalLatticeSite (step:ℝ) key.2.val
  have hc:c∈(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
    ((mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp key.2.property)
  exact E₀.charged_grid_angular_integrable R order p C par band hp i key.1 (admitted key.1) ob maximal z hz c hc _

private theorem chargedAngularDifference_symmetric {Θ:Type} [MeasurableSpace Θ] {μ:Measure Θ}
    (Q:OriginalAngularAtoms μ) (U:GlobalSamplingPrimary Θ n M) (ob:OpenPartialHomeomorph M Model)
    (z:Model) (hi:Integrable (fun θ=>U.chartMean ob θ z) μ) (u v:Model) :
    chargedAngularDifference Q U ob z u v=chargedAngularDifference Q U ob z v u := by
  rw [chargedAngularDifference_read Q U ob z u v hi,chargedAngularDifference_read Q U ob z v u hi]
  have same:(fun θ=>U.chartMean ob θ z u v)=fun θ=>U.chartMean ob θ z v u:=by
    funext θ
    exact ((physicalHermitianMeanTensor (U.realPosition θ) (U.imagPosition θ)).property (ob.symm z)).eq
      (inverseChartTangent ob z u) (inverseChartTangent ob z v)
  rw [same]

private theorem chargedAngularDifference_transition {Θ:Type} [MeasurableSpace Θ] {μ:Measure Θ}
    (Q:OriginalAngularAtoms μ) (U:GlobalSamplingPrimary Θ n M) (e ob:OpenPartialHomeomorph M Model)
    (own:e∈maximalAtlas IM ∞ M) (maximal:ob∈maximalAtlas IM ∞ M) (z:Model)
    (hz:z∈ob.target) (active:ob.symm z∈e.source)
    (hi:Integrable (fun θ=>U.chartMean ob θ z) μ)
    (hj:Integrable (fun θ=>U.chartMean e θ (e (ob.symm z))) μ) :
    let transition:Model→Model:=(e:M→Model) ∘ (ob.symm:Model→M)
    chargedAngularDifference Q U ob z=(chargedAngularDifference Q U e (transition z)).bilinearComp
      (fderiv ℝ transition z) (fderiv ℝ transition z) := by
  intro transition
  ext u v
  change chargedAngularDifference Q U ob z u v=
    chargedAngularDifference Q U e (transition z) (fderiv ℝ transition z u) (fderiv ℝ transition z v)
  rw [chargedAngularDifference_read Q U ob z u v hi,chargedAngularDifference_read Q U e _ _ _ hj]
  have same:(fun θ=>U.chartMean ob θ z u v)=fun θ=>U.chartMean e θ
      (transition z) (fderiv ℝ transition z u) (fderiv ℝ transition z v):=by
    funext θ
    exact quarticPacketComponent_chart_transition e ob own maximal
      (physicalHermitianMeanTensor (U.realPosition θ) (U.imagPosition θ)).val z u v hz active
  rw [same]

private theorem ReachedGaussianPartition.charged_site_angle_off
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (step:{t:ℝ//0<t}) (l:Fin (Fintype.card (E₀.chargedGridIndex R i step)))
    (atoms:OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (ob:OpenPartialHomeomorph M Model) (maximal:ob∈maximalAtlas IM ∞ M) (z:Model) (hz:z∈ob.target)
    (off:ob.symm z∉tsupport (E₀.amplitude R i)) :
    let d:=Real.sqrt (h^x)
    let U:=E₀.chargedGridPrimary R order p C par band i d step l
    chargedAngularDifference atoms U ob z=0 := by
  classical
  intro d U
  let α:=E₀.amplitude R i
  let sm:=((E₀.amplitude_data R).1 i).1
  let key:=(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
  let c:=physicalLatticeSite (step:ℝ) key.2.val
  let jac:=((step:ℝ)/d)^n
  let gain:=jac*((R i.val).packet.density key.1:ℝ)*max 0 (E₀.actualStrength R order p C i key.1 d c)
  let G:=E₀.gaussian R order i
  let plan:=powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let V:=(plan.plan key.1).family d c
  have positive:0≤gain:=mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg step.property.le (Real.sqrt_nonneg _)) _)
    ((R i.val).packet.density key.1).property) (le_max_left _ _)
  have far:∀ᶠ y in 𝓝 z,ob.symm y∉tsupport α:=
    (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).preimage_mem_nhds
      ((isClosed_tsupport _).isOpen_compl.mem_nhds off)
  have gone:α ∘ (ob.symm:Model→M)=ᶠ[𝓝 z] (0:Model→ℝ):=
    far.mono fun _ hy=>image_eq_zero_of_notMem_tsupport hy
  have dz:fderiv ℝ (α ∘ (ob.symm:Model→M)) z=0:=by
    rw [gone.fderiv_eq (𝕜:=ℝ)];simp
  have value(θ):U.chartMean ob θ z=0:=by
    ext u v
    change ((materialAmplitudePrimary V α sm).reweight (fun _=>gain)).chartMean ob θ z u v=0
    rw [(materialAmplitudePrimary V α sm).chartMean_reweight (fun _=>gain) (fun _=>positive) ob θ z]
    change gain*(materialAmplitudePrimary V α sm).chartMean ob θ z u v=0
    rw [materialAmplitudePrimary_mean V α sm ob maximal θ hz]
    simp [image_eq_zero_of_notMem_tsupport off,dz]
  simp [chargedAngularDifference,atoms.diagonal_eq_read,OriginalAngularAtoms.read,value]

/-- Transfer the measured, per-center angular error into every original
chart. Both covector arguments and every spatial derivative are transported
before summing over the bounded physical overlap. -/
theorem ReachedGaussianPartition.fixed_moment_observer_jets
    (order p N:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (admitted:∀i a,E₀.admitsBand R order par x h i a) (w:{v:ℝ//0<v}) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (small:h^x≤1) (step:{s:ℝ//0<s}) (fine:(step:ℝ)≤Real.sqrt (h^x))
    (count:ℕ) (counted:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (rate B:ℝ) (positive:0<rate) (nn:0≤B)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    let d:=Real.sqrt (h^x)
    let δ:{v:ℝ//0<v}:=⟨h^x,Real.rpow_pos_of_pos hp _⟩
    let e:=fun i:↥E₀.labels=>site.chart (owner i.val)
    let V:=fun i:↥E₀.labels=>ball (R i.val).center (E₀.width i.val/2)
    let c:=fun (i:↥E₀.labels) (l:Fin (Fintype.card (E₀.chargedGridIndex R i step)))=>
      physicalLatticeSite (step:ℝ) (((Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l).2.val)
    let prim:=fun i:↥E₀.labels=>E₀.chargedGridPrimary R order p C par band i d step
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
    let universePrice:=(exists_original_physical_gaussian_lattice_mass n rate positive).choose
    (∀i l,∀z∈V i,∀k≤N,(h^x)^k*‖iteratedFDeriv ℝ k (chargedAngularDifference (atoms i l) (prim i l) (e i)) z‖≤
      (((step:ℝ)/d)^n)*B*Real.exp (-rate*‖siteOffset d z (c i l)‖^2)) →
    ∀o:L,let ob:=site.chart o
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let grid:=fun z=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p C par band i d step ob z
      WeightedJetBound N δ (CenteredGaussianMenu.sourceInterior site o) (sampled-grid)
        ((physicalMaterialOverlap (n:=n) M L:ℝ)*(materialTensorPullbackPrice N A*((count:ℝ)*B*universePrice))) := by
  classical
  intro d δ e V c prim A universePrice pointwise o ob sampled grid
  let obs:=(original_mixed_chart_maximal (site:=site) o)
  let F:=fun (i:↥E₀.labels) (chart:OpenPartialHomeomorph M Model) (z:Model)=>
    ∑l,chargedAngularDifference (atoms i l) (prim i l) chart z
  let native:=fun (i:↥E₀.labels) (z:Model)=>if z∈(e i).target then F i (e i) z else 0
  have own(i:↥E₀.labels):e i∈maximalAtlas IM ∞ M:=original_mixed_chart_maximal (site:=site) _
  have integrable(i:↥E₀.labels)(l)(chart:OpenPartialHomeomorph M Model)(hc:chart∈maximalAtlas IM ∞ M)
      (z:Model)(hz:z∈chart.target):Integrable (fun θ=>(prim i l).chartMean chart θ z) (E₀.gaussian R order i).law₀:=
    E₀.charged_site_angle_integrable R order p C par band hp i (admitted i) step l chart hc z hz
  have symmetric(i:↥E₀.labels)(z u v:Model):native i z u v=native i z v u:=by
    by_cases here:z∈(e i).target
    · simp only [native,if_pos here,F,ContinuousLinearMap.sum_apply]
      exact Finset.sum_congr rfl fun l _=>chargedAngularDifference_symmetric (atoms i l) (prim i l)
        (e i) z (integrable i l _ (own i) z here) u v
    · simp only [native,if_neg here,ContinuousLinearMap.zero_apply]
  have regular(i:↥E₀.labels):ContDiffOn ℝ ∞ (native i) (e i).target:=by
    have sum:ContDiffOn ℝ ∞ (F i (e i)) (e i).target:=ContDiffOn.sum (s:=Finset.univ) fun l _=>
      E₀.charged_site_quadrature_regular R order p C par band hp i (admitted i) step l (atoms i l) (e i) (own i)
    exact sum.congr fun z hz=>by simp only [native,if_pos hz]
  have outside(i:↥E₀.labels)(chart:OpenPartialHomeomorph M Model)(hc:chart∈maximalAtlas IM ∞ M)
      (z:Model)(hz:z∈chart.target)(off:chart.symm z∉tsupport (E₀.amplitude R i)):F i chart z=0:=
    Finset.sum_eq_zero fun l _=>E₀.charged_site_angle_off R order p C par band hp i step l (atoms i l) chart hc z hz off
  let Xi:=fun i=>materialPatchTensor (e i) (native i) (symmetric i)
  have equiv(i:↥E₀.labels)(z:Model)(hz:z∈ob.target):chartTensorField ob (Xi i).val z=F i ob z:=by
    change chartTensorField ob (materialPatchTensor (e i) (native i) (symmetric i)).val z=F i ob z
    by_cases src:ob.symm z∈(e i).source
    · let g:Model→Model:=(e i:M→Model) ∘ (ob.symm:Model→M)
      have inTarget:g z∈(e i).target:=(e i).map_source src
      rw [materialPatchTensor_observed (e i) ob (own i) obs (native i) (symmetric i) hz src]
      change (native i (g z)).bilinearComp (fderiv ℝ g z) (fderiv ℝ g z)=_
      rw [show native i (g z)=F i (e i) (g z) by simp only [native,if_pos inTarget]]
      ext u v
      change (∑l,chargedAngularDifference (atoms i l) (prim i l) (e i) (g z)) _ _=
        (∑l,chargedAngularDifference (atoms i l) (prim i l) ob z) u v
      simp only [ContinuousLinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro l _
      have moved:=chargedAngularDifference_transition (atoms i l) (prim i l) (e i) ob
        (own i) obs z hz src (integrable i l ob obs z hz) (integrable i l (e i) (own i) _ inTarget)
      exact (congrArg (fun T:ChartForm Model=>T u v) moved).symm
    · have supp:tsupport (E₀.amplitude R i)⊆(e i).source:=by
        rw [((E₀.amplitude_data R).1 i).2.2.1]
        exact (E₀.subordinate i).trans inter_subset_left
      rw [outside i ob obs z hz (fun mem=>src (supp mem))]
      ext u v
      change (if ob.symm z∈(e i).source then forgetScalarForm _ else 0)
        (inverseChartTangent ob z u) (inverseChartTangent ob z v)=0
      simp [src]
  have ownerPrice(i:↥E₀.labels):WeightedJetBound N δ (V i) (native i) ((count:ℝ)*B*universePrice):=by
    have paid:=E₀.fixed_moment_room_jets R order p N C par band hp i (admitted i) step fine count (counted i)
      rate B positive nn (atoms i) (pointwise i)
    refine ⟨paid.1,?_⟩
    intro k hk z hz
    have valid:z∈(e i).target:=(E₀.equation R i).inside (((E₀.buffer i.val).2
      (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz))).1)
    have same:native i=ᶠ[𝓝 z] F i (e i):=((e i).open_target.mem_nhds valid).mono
      fun y hy=>by simp only [native,if_pos hy]
    rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
    exact paid.2 k hk z hz
  have total:=E₀.sum_funded_patch_jets R o w δ bumps small siteSmall N native symmetric regular
    (fun i z hz off=>by simp only [native,if_pos hz,outside i (e i) (own i) z hz off]) _
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) nn)
      (exists_original_physical_gaussian_lattice_mass n rate positive).choose_spec.1.le) ownerPrice
  refine ⟨total.1,?_⟩
  intro k hk z hz
  have same:(sampled-grid)=ᶠ[𝓝 z] fun y=>∑i:↥E₀.labels,chartTensorField ob (Xi i).val y:=by
    filter_upwards [ob.open_target.mem_nhds (interior_subset hz).1] with y hy
    change (∑i:↥E₀.labels,_) -(∑i:↥E₀.labels,_) = _
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [equiv i y hy,←E₀.charged_grid_reindex R order p C par band i d step ob y,←Finset.sum_sub_distrib]
    rfl
  rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
  exact total.2 k hk z hz

/-- A common original rule may be used at every material site of the same room. -/
theorem ReachedGaussianPartition.charged_grid_component_jets_of_atoms (order p N J Ngrid:ℕ) (fit:N+p+5≤J)
    (C:ℝ) (count:ℕ) (counted:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hh:0<h)
    (rate cap:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate cap)
    (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass joint:ℝ) (mpos:1≤mass) (prices:ℕ→ℝ) (step:{s:ℝ//0<s})
    (leftFee rightFee angular:ℝ) :
    let stages:=E₀.sharedTargets R order C
    let G:=E₀.gaussian R order
    let d:=Real.sqrt (h^x)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let gridFee:=physicalFrozenGridPairFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N Ngrid count
      par mass joint rate cap positive prices
    let contFee:=physicalPositivePrimaryPairFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N count
      par mass joint rate cap positive prices
    (((d/(w:ℝ))^(p+1)+((step:ℝ)/d)^Ngrid)*gridFee+angular≤leftFee*h^(9/8:ℝ)) →
    contFee*(d/(w:ℝ))^(p+1)≤rightFee*h^(9/8:ℝ) →
    (∀i:↥E₀.labels,(G i).law₀.real univ≤mass) →
    (∀i:↥E₀.labels,∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀i:↥E₀.labels,∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice J w K joint) →
    (∀i:↥E₀.labels,∀j≤p,∀a,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    (∀i:↥E₀.labels,∀a,E₀.admitsBand R order par x h i a) → d≤w → (step:ℝ)≤d →
    (∀ (i:↥E₀.labels) a (z:(E₀.equation R i).domain),(1/2:ℝ)≤
      ∑j:Fin (p+1),d^j.val*(stages j.val).intensities R E₀ j.val C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    ∀atoms:∀i:↥E₀.labels,OriginalAngularAtoms (G i).law₀,
      (∀o:L,let ob:=site.chart o
        let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) ob z
        let grid:=fun z=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p C par band i d step ob z
        ∀z∈site.obs o,∀k≤N,(h^x)^k*‖iteratedFDeriv ℝ k (sampled-grid) z‖≤angular) →
      ∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (h^x)
          ((leftFee*h^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h^x)
          ((rightFee*h^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  intro stages G d prim gridFee contFee leftCap rightCap lawMass sheetMass gaussian weights
    admitted within mesh floor atoms angle
  exact E₀.charged_grid_component_jets_of_site_atoms R order p N J Ngrid fit C count counted cut par
    band hh rate cap positive early w one bumps siteSmall mass joint mpos prices step leftFee rightFee
    angular leftCap rightCap lawMass sheetMass gaussian weights admitted within mesh floor
    (fun i _ => atoms i) angle


/-- Choose a single positive angular rule at a prescribed tolerance and consume it in both components. -/
theorem ReachedGaussianPartition.charged_grid_component_jets (order p N J Ngrid:ℕ) (fit:N+p+5≤J)
    (C:ℝ) (count:ℕ) (counted:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hh:0<h)
    (rate cap:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate cap)
    (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass joint:ℝ) (mpos:1≤mass) (prices:ℕ→ℝ) (step:{s:ℝ//0<s})
    (leftFee rightFee angular:ℝ) (apos:0<angular) :
    let stages:=E₀.sharedTargets R order C
    let G:=E₀.gaussian R order
    let d:=Real.sqrt (h^x)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let gridFee:=physicalFrozenGridPairFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N Ngrid count
      par mass joint rate cap positive prices
    let contFee:=physicalPositivePrimaryPairFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N count
      par mass joint rate cap positive prices
    (((d/(w:ℝ))^(p+1)+((step:ℝ)/d)^Ngrid)*gridFee+angular≤leftFee*h^(9/8:ℝ)) →
    contFee*(d/(w:ℝ))^(p+1)≤rightFee*h^(9/8:ℝ) →
    (∀i:↥E₀.labels,(G i).law₀.real univ≤mass) →
    (∀i:↥E₀.labels,∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀i:↥E₀.labels,∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice J w K joint) →
    (∀i:↥E₀.labels,∀j≤p,∀a,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    (∀i:↥E₀.labels,∀a,E₀.admitsBand R order par x h i a) → d≤w → (step:ℝ)≤d →
    (∀ (i:↥E₀.labels) a (z:(E₀.equation R i).domain),(1/2:ℝ)≤
      ∑j:Fin (p+1),d^j.val*(stages j.val).intensities R E₀ j.val C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    ∃atoms:∀i:↥E₀.labels,OriginalAngularAtoms (G i).law₀,
      (∀i,(∀j,0<Real.sqrt ((atoms i).weight j)) ∧
        (∑j,(Real.sqrt ((atoms i).weight j))^2=(G i).law₀.real univ)) ∧
      ∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (h^x)
          ((leftFee*h^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h^x)
          ((rightFee*h^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  classical
  intro stages G d prim gridFee contFee leftCap rightCap lawMass sheetMass gaussian weights
    admitted within mesh floor
  obtain ⟨atoms,weightsPositive,angularPaid⟩:=
    E₀.charged_grid_angular_selection R order p N C par band hh step angular apos admitted floor
  refine ⟨atoms,weightsPositive,?_⟩
  exact E₀.charged_grid_component_jets_of_atoms R order p N J Ngrid fit C count counted cut
    par band hh rate cap positive early w one bumps siteSmall mass joint mpos prices step leftFee rightFee angular
    leftCap rightCap lawMass sheetMass gaussian weights admitted within mesh floor atoms
    (fun o z hz k hk=>((angularPaid o).2 z hz k hk).le)

/-- Evaluate the actual phase table after removing only its constant character. Both real
coefficients retain their original values at every nonzero integer row. -/
private def originalNonconstantTable {T:Type*} [AddCommGroup T]
    (f:(T→₀ℝ)×(T→₀ℝ)) : (T→₀ℝ)×(T→₀ℝ) :=
  f-(Finsupp.single 0 (f.1 0),Finsupp.single 0 (f.2 0))

private theorem originalNonconstantTable_realize {T:Type*} [AddCommGroup T] (θ:T→+ℝ)
    (f:(T→₀ℝ)×(T→₀ℝ)) :
    trigRealize θ (originalNonconstantTable f)=trigRealize θ f-formalTrigMean f := by
  rw [originalNonconstantTable,map_sub]
  simp [formalTrigMean,trigRealize,LinearMap.coprod_apply,Finsupp.linearCombination_single]

/-- The remainder in the true phase of the registered packet is exactly the realized
nonconstant part of its own forcing table. This function identity includes all double
phases and all cross terms and is valid before taking spatial derivatives. -/
theorem originalLatticeWeight_phase_remainder {I₁:Type*} [Fintype I₁]
    {Θ:I₁→Type*} [∀i,MeasurableSpace (Θ i)] {μ:∀i,Measure (Θ i)} {points:I₁→ℕ}
    (atoms:∀i,OriginalAngularAtoms (μ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (Θ i) n M)
    (waves:(Σi:I₁,Fin (points i) × Fin (atoms i).count)→ℝ)
    (site₀:MixedPhysicalSite (ℕ⊕ℕ) L n M) (phase:(ℕ⊕ℕ)→M→ℝ) (wavelength:(ℕ⊕ℕ)→ℝ)
    (o:L) (u v:Model) :
    let site₁:=site₀.withMaterialPhases phase wavelength
    let ob:=site₁.chart o
    let weight:=originalLatticeWeight atoms prim waves
    let live:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨weight,sampledPrimaryLabel⟩
    let lift:=live.carriers (site₁.phase o) (site₁.wavelength o)
    let table:=site₁.forcing live live live 0 o u v
    ∃osc:Model→(((ℕ⊕ℕ)→₀ℤ)→₀ℝ)×(((ℕ⊕ℕ)→₀ℤ)→₀ℝ),
      (∀z,(osc z).1 0=0 ∧ (osc z).2 0=0 ∧ ∀g,g≠0→
        (osc z).1 g=(table z).1 g ∧ (osc z).2 g=(table z).2 g) ∧
      (fun z=>quarticPacketComponent ob u v site₁.demand.val z-
        quarticPacketComponent ob u v (inducedMetric (I:=IM) weight.field) z-
        (mixedChartLift site₁ live live live (0:Fin 2).castSucc).formalMean o ob u v z)=
        fun z=>trigRealize (lift.angle z) (osc z) := by
  classical
  intro site₁ ob weight live lift table
  refine ⟨fun z=>originalNonconstantTable (table z),?_,?_⟩
  · intro z
    refine ⟨by simp [originalNonconstantTable],by simp [originalNonconstantTable],?_⟩
    intro g nonzero
    simp [originalNonconstantTable,nonzero,Ne.symm nonzero]
  · funext z
    let gram:=physicalGramCoefficients lift lift ob z u v
    have neg:table z= -gram:=rfl
    have metric:quarticPacketComponent ob u v (inducedMetric (I:=IM) weight.field) z=
        trigRealize (lift.angle z) gram:=by
      rw [selfFourierGram_metric (WeightCarrierTable.integer weight sampledPrimaryLabel (site₁.phase o) (site₁.wavelength o)),
        selfFourierGram_eq]
      exact (physicalGramCoefficients_realize lift lift ob z u v rfl).symm
    have mean:(mixedChartLift site₁ live live live (0:Fin 2).castSucc).formalMean o ob u v z=
        quarticPacketComponent ob u v site₁.demand.val z-formalTrigMean gram:=rfl
    rw [metric,mean,originalNonconstantTable_realize,neg,map_neg]
    change quarticPacketComponent ob u v site₁.demand.val z-trigRealize (lift.angle z) gram-
      (quarticPacketComponent ob u v site₁.demand.val z-gram.1 0)=
      -(trigRealize (lift.angle z) gram)-(-(gram.1 0))
    ring

/-- The off-zero Fourier table still uses the same spatially chosen angular nodes and both positions. -/
theorem originalSiteLatticeWeight_phase_remainder {I₁:Type*} [Fintype I₁]
    {Θ:I₁→Type*} [∀i,MeasurableSpace (Θ i)] {μ:∀i,Measure (Θ i)} {points:I₁→ℕ}
    (atoms:∀i,Fin (points i)→OriginalAngularAtoms (μ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (Θ i) n M)
    (waves:(Σj:(Σi:I₁,Fin (points i)),Fin (atoms j.1 j.2).count)→ℝ)
    (site₀:MixedPhysicalSite (ℕ⊕ℕ) L n M) (phase:(ℕ⊕ℕ)→M→ℝ) (wavelength:(ℕ⊕ℕ)→ℝ)
    (o:L) (u v:Model) :
    let site₁:=site₀.withMaterialPhases phase wavelength
    let ob:=site₁.chart o
    let weight:=originalSiteLatticeWeight atoms prim waves
    let live:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨weight,sampledPrimaryLabel⟩
    let lift:=live.carriers (site₁.phase o) (site₁.wavelength o)
    let table:=site₁.forcing live live live 0 o u v
    ∃osc:Model→(((ℕ⊕ℕ)→₀ℤ)→₀ℝ)×(((ℕ⊕ℕ)→₀ℤ)→₀ℝ),
      (∀z,(osc z).1 0=0 ∧ (osc z).2 0=0 ∧ ∀g,g≠0→
        (osc z).1 g=(table z).1 g ∧ (osc z).2 g=(table z).2 g) ∧
      (fun z=>quarticPacketComponent ob u v site₁.demand.val z-
        quarticPacketComponent ob u v (inducedMetric (I:=IM) weight.field) z-
        (mixedChartLift site₁ live live live (0:Fin 2).castSucc).formalMean o ob u v z)=
        fun z=>trigRealize (lift.angle z) (osc z) := by
  exact originalLatticeWeight_phase_remainder (I₁:=Σi:I₁,Fin (points i)) (Θ:=fun j=>Θ j.1)
    (μ:=fun j=>μ j.1) (points:=fun _=>1)
    (fun j=>atoms j.1 j.2) (fun j _=>prim j.1 j.2) (fun a=>waves ⟨a.1,a.2.2⟩)
    site₀ phase wavelength o u v


private theorem ReachedGaussianPartition.grid_mean_prices_of_components (order p N grade:ℕ)
    (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*par.β)
    (raw:NativeGridSeedCosts) (sampled:L→Model→ChartForm Model) (leftFee rightFee:ℝ)
    (enough:grade≤N) (budget:leftFee+rightFee≤(raw.meanError 0:ℝ))
    (obs:∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) :
    let d:=Real.sqrt site.δ
    let means:=fun j:Fin (p+1)=>materialScaledMean (d^j.val)
      (finiteNormalMean Finset.univ (E₀.triangleFields R order p C j))
    let continuum:=fun (o:L) (z:Model)=>∑i:↥E₀.labels,
      chartTensorField (site.chart o) (E₀.integratedRoomTensor R order p C par band i d).val z
    (∀o:L,let e:=site.chart o
      let leading:=chartTensorField e site.demand.val-chartTensorField e
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(continuum o y-sampled o y) u v) z k site.δ
          ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-continuum o y) u v) z k site.δ
          ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀o z,z∈site.obs o→∀k≤grade,∀u v:Model,∃left right:ℝ,
      left+right≤((raw.meanError 0:ℝ)*site.amplitude^(1+1/8:ℝ))*(‖u‖*‖v‖) ∧
      Nonempty (QuarticComponentJet (fun y=>continuum o y u v-sampled o y u v) z k site.δ left) ∧
      Nonempty (QuarticComponentJet (fun y=>quarticPacketComponent (site.chart o) u v site.demand.val y-
        quarticPacketComponent (site.chart o) u v
          (linearStrain (I:=IM) site.slope site.G (finiteNormalMean Finset.univ means).field) y-
        continuum o y u v) z k site.δ right) := by
  intro d means continuum components
  intro o z hz k hk u v
  obtain ⟨first,⟨second⟩⟩:=components o z hz (obs o hz) k (hk.trans enough) u v
  let e:=site.chart o
  let size:=‖u‖*‖v‖
  let hpow:=site.amplitude^(9/8:ℝ)
  refine ⟨leftFee*hpow*size,rightFee*hpow*size,?_,?_,?_⟩
  · change leftFee*hpow*size+rightFee*hpow*size≤
      ((raw.meanError 0:ℝ)*site.amplitude^(1+1/8:ℝ))*size
    rw [show (1+1/8:ℝ)=9/8 by norm_num,←add_mul,←add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget
      (Real.rpow_nonneg site.positive.le _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · simpa only [ContinuousLinearMap.sub_apply] using first
  · let supplied:=fun y=>quarticPacketComponent e u v site.demand.val y-
      quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y-continuum o y u v
    let expected:=fun y=>(chartTensorField e site.demand.val y-chartTensorField e
      (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field) y-continuum o y) u v
    have target:z∈e.target:=(interior_subset (obs o hz)).1
    let V:=second.window∩e.target
    have vo:IsOpen V:=second.isOpen.inter e.open_target
    have here:z∈V:=⟨second.mem,target⟩
    have same:EqOn supplied expected V:=by
      intro y hy
      have strain:=mixed_divided_strain_observer site (E₀.triangleMean R order p C d) e
        (original_mixed_chart_maximal (site:=site) o) hy.2
      have val:=congrArg (fun A:ChartForm Model=>A u v) strain
      change quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y=_ at val
      dsimp only [expected,supplied,ContinuousLinearMap.sub_apply]
      exact congrArg (fun b:ℝ=>quarticPacketComponent e u v site.demand.val y-b-continuum o y u v) val
    change Nonempty (QuarticComponentJet supplied z k site.δ _)
    refine ⟨⟨V,vo,here,?_,?_⟩⟩
    · exact (second.reg.mono (show V⊆second.window from inter_subset_left)).congr_of_mem (fun _ hy=>same hy) here
    · rw [same.iteratedFDerivWithin (𝕜:=ℝ) k here]
      exact second.restrict_bound vo here

/-- Use the two purchased component jets at the broad return. The supplied source is for
the actual triangular means, in the prescribed normalized reference. Its field, the
registered positions and every observation window are retained by the returned grid data. -/
theorem ReachedGaussianPartition.charged_grid_mean_data {q:ℕ} {BIdx F₀:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (βbasis:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₀)
    (phase:(ℕ⊕ℕ)→M→ℝ) (wavelength:(ℕ⊕ℕ)→ℝ)
    (stage order p N:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (raw:NativeGridSeedCosts)
    (par:PhysicalFeedbackParameters n stage)
    (band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*par.β)
    (step:{s:ℝ//0<s}) (atoms:∀i:↥E₀.labels,OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (leftFee rightFee:ℝ) :
    let d:=Real.sqrt site.δ
    let means:=fun j:Fin (p+1)=>materialScaledMean (d^j.val)
      (finiteNormalMean Finset.univ (E₀.triangleFields R order p C j))
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let win:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
    let params:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor βbasis basis site.atlas win stage order rates raw
    let grade:=quarticFeedbackBase order (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let movement:ℝ≥0:=((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient
    site.exponent=blockExponent stage+2*params.β → (raw.mean 0).loss=0 → movement≤raw.meanMovement 0 →
    grade≤N → leftFee+rightFee≤(raw.meanError 0:ℝ) →
    (∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) →
    SpatialNormalMeanSources (q:=q) tensor βbasis basis site phase wavelength stage order rates raw
      (0:Fin 2).castSucc (p+1) means 0 →
    (∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
          ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
          ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀waves:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step)) × Fin (atoms i).count)→ℝ,
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) tensor βbasis basis site phase wavelength stage order rates raw
      U U U (0:Fin 2).castSucc) := by
  classical
  intro d means prim win params grade movement width loss reserve enough budget obs source components waves U
  let continuum:=fun o:L=>fun z:Model=>∑i:↥E₀.labels,
    chartTensorField (site.chart o) (E₀.integratedRoomTensor R order p C par band i d).val z
  refine ⟨originalLatticeWeight_grid_mean (q:=q) tensor βbasis basis site phase wavelength
    stage order rates raw means source atoms prim waves continuum width loss reserve ?_⟩
  let sampled:=fun (o:L) (z:Model)=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) (site.chart o) z
  have paid:=E₀.grid_mean_prices_of_components R order p N grade C par band raw sampled leftFee rightFee
    enough budget obs components
  simpa only [sampled,ContinuousLinearMap.sum_apply] using paid

/-- The same broad source is realized with separately selected positive rules at every site. -/
theorem ReachedGaussianPartition.charged_grid_sitewise_mean_data {q:ℕ} {BIdx F₀:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (βbasis:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₀)
    (phase:(ℕ⊕ℕ)→M→ℝ) (wavelength:(ℕ⊕ℕ)→ℝ)
    (stage order p N:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (raw:NativeGridSeedCosts)
    (par:PhysicalFeedbackParameters n stage)
    (band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*par.β)
    (step:{s:ℝ//0<s}) (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (leftFee rightFee:ℝ) :
    let d:=Real.sqrt site.δ
    let means:=fun j:Fin (p+1)=>materialScaledMean (d^j.val)
      (finiteNormalMean Finset.univ (E₀.triangleFields R order p C j))
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let win:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
    let params:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor βbasis basis site.atlas win stage order rates raw
    let grade:=quarticFeedbackBase order (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let movement:ℝ≥0:=((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient
    site.exponent=blockExponent stage+2*params.β → (raw.mean 0).loss=0 → movement≤raw.meanMovement 0 →
    grade≤N → leftFee+rightFee≤(raw.meanError 0:ℝ) →
    (∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) →
    SpatialNormalMeanSources (q:=q) tensor βbasis basis site phase wavelength stage order rates raw
      (0:Fin 2).castSucc (p+1) means 0 →
    (∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
          ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
          ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀waves:(Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin (atoms j.1 j.2).count)→ℝ,
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) tensor βbasis basis site phase wavelength stage order rates raw
      U U U (0:Fin 2).castSucc) := by
  classical
  intro d means prim win params grade movement width loss reserve enough budget obs source components waves U
  let continuum:=fun o:L=>fun z:Model=>∑i:↥E₀.labels,
    chartTensorField (site.chart o) (E₀.integratedRoomTensor R order p C par band i d).val z
  refine ⟨originalSiteLatticeWeight_grid_mean (q:=q) tensor βbasis basis site phase wavelength
    stage order rates raw means source atoms prim waves continuum width loss reserve ?_⟩
  let sampled:=fun (o:L) (z:Model)=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) (site.chart o) z
  have paid:=E₀.grid_mean_prices_of_components R order p N grade C par band raw sampled leftFee rightFee
    enough budget obs components
  simpa only [sampled,ContinuousLinearMap.sum_apply] using paid

/-- Every normal summand keeps its actual owner chart before finite reindexing. -/
theorem ReachedGaussianPartition.charged_grid_mean_data_by_room {q:ℕ} {BIdx F₀:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (βbasis:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₀)
    (phase:(ℕ⊕ℕ)→M→ℝ) (wavelength:(ℕ⊕ℕ)→ℝ)
    (stage order p N:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (raw:NativeGridSeedCosts)
    (par:PhysicalFeedbackParameters n stage)
    (band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*par.β)
    (step:{s:ℝ//0<s}) (atoms:∀i:↥E₀.labels,OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (leftFee rightFee:ℝ) :
    let d:=Real.sqrt site.δ
    let I₁:=Fin (p+1) × ↥E₀.labels
    let enum:Fin (Fintype.card I₁)≃I₁:=(Fintype.equivFin I₁).symm
    let means:=fun a:Fin (Fintype.card I₁)=>materialScaledMean (d^(enum a).1.val)
      (E₀.triangleFields R order p C (enum a).1 (enum a).2)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let win:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
    let params:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor βbasis basis site.atlas win stage order rates raw
    let grade:=quarticFeedbackBase order (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let movement:ℝ≥0:=((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient
    site.exponent=blockExponent stage+2*params.β → (raw.mean 0).loss=0 → movement≤raw.meanMovement 0 →
    grade≤N → leftFee+rightFee≤(raw.meanError 0:ℝ) →
    (∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) →
    SpatialNormalMeanSources (q:=q) tensor βbasis basis site phase wavelength stage order rates raw
      (0:Fin 2).castSucc (Fintype.card I₁) means 0 →
    (∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
          ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
          ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀waves:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step)) × Fin (atoms i).count)→ℝ,
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) tensor βbasis basis site phase wavelength stage order rates raw
      U U U (0:Fin 2).castSucc) := by
  classical
  intro d I₁ enum means prim win params grade movement width loss reserve enough budget obs source components waves U
  have assembled : (finiteNormalMean Finset.univ means).field =
      (E₀.triangleMean R order p C d).field := by
    funext x
    let f:=fun a:I₁=> d^a.1.val • (E₀.triangleFields R order p C a.1 a.2).field x
    change (∑a,f (enum a)) = _
    rw [enum.sum_comp]
    change (∑a:Fin (p+1) × ↥E₀.labels,f a) = _
    rw [Fintype.sum_prod_type]
    simp only [f,ReachedGaussianPartition.triangleMean,finiteNormalMean,materialScaledMean,
      Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
  let continuum:=fun o:L=>fun z:Model=>∑i:↥E₀.labels,
    chartTensorField (site.chart o) (E₀.integratedRoomTensor R order p C par band i d).val z
  refine ⟨originalLatticeWeight_grid_mean (q:=q) tensor βbasis basis site phase wavelength
    stage order rates raw means source atoms prim waves continuum width loss reserve ?_⟩
  intro o z hz k hk u v
  obtain ⟨first,⟨second⟩⟩:=components o z hz (obs o hz) k (hk.trans enough) u v
  let e:=site.chart o
  let size:=‖u‖*‖v‖
  let hpow:=site.amplitude^(9/8:ℝ)
  refine ⟨leftFee*hpow*size,rightFee*hpow*size,?_,?_,?_⟩
  · change leftFee*hpow*size+rightFee*hpow*size≤
      ((raw.meanError 0:ℝ)*site.amplitude^(1+1/8:ℝ))*size
    rw [show (1+1/8:ℝ)=9/8 by norm_num,←add_mul,←add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget
      (Real.rpow_nonneg site.positive.le _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · simpa only [Pi.sub_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply] using first
  · let supplied:=fun y=>quarticPacketComponent e u v site.demand.val y-
      quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y-continuum o y u v
    let expected:=fun y=>(chartTensorField e site.demand.val y-chartTensorField e
      (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field) y-continuum o y) u v
    have target:z∈e.target:=(interior_subset (obs o hz)).1
    let V:=second.window∩e.target
    have vo:IsOpen V:=second.isOpen.inter e.open_target
    have here:z∈V:=⟨second.mem,target⟩
    have same:EqOn supplied expected V:=by
      intro y hy
      have strain:=mixed_divided_strain_observer site (E₀.triangleMean R order p C d) e
        (original_mixed_chart_maximal (site:=site) o) hy.2
      have val : quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y =
        (chartTensorField e (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field) y) u v := by
        rw [assembled]
        exact congrArg (fun A:ChartForm Model=>A u v) strain
      dsimp only [expected,supplied,ContinuousLinearMap.sub_apply]
      exact congrArg (fun b:ℝ=>quarticPacketComponent e u v site.demand.val y-b-continuum o y u v) val
    change Nonempty (QuarticComponentJet supplied z k site.δ _)
    refine ⟨⟨V,vo,here,?_,?_⟩⟩
    · exact (second.reg.mono (show V⊆second.window from inter_subset_left)).congr_of_mem (fun _ hy=>same hy) here
    · rw [same.iteratedFDerivWithin (𝕜:=ℝ) k here]
      exact second.restrict_bound vo here

/-- The same owner-preserving mean construction with independent angular rules
at every occupied spatial site. -/
theorem ReachedGaussianPartition.charged_grid_sitewise_mean_data_by_room_at_grade {q:ℕ} {BIdx F₀:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (βbasis:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₀)
    (phase:(ℕ⊕ℕ)→M→ℝ) (wavelength:(ℕ⊕ℕ)→ℝ)
    (stage m order p N:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (raw:NativeGridSeedCosts)
    (par:PhysicalFeedbackParameters n stage)
    (band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*par.β)
    (step:{s:ℝ//0<s}) (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (leftFee rightFee:ℝ) :
    let d:=Real.sqrt site.δ
    let I₁:=Fin (p+1) × ↥E₀.labels
    let enum:Fin (Fintype.card I₁)≃I₁:=(Fintype.equivFin I₁).symm
    let means:=fun a:Fin (Fintype.card I₁)=>materialScaledMean (d^(enum a).1.val)
      (E₀.triangleFields R order p C (enum a).1 (enum a).2)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let win:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
    let params:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor βbasis basis site.atlas win stage m rates raw
    let grade:=quarticFeedbackBase m (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let movement:ℝ≥0:=((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient
    site.exponent=blockExponent stage+2*params.β → (raw.mean 0).loss=0 → movement≤raw.meanMovement 0 →
    grade≤N → leftFee+rightFee≤(raw.meanError 0:ℝ) →
    (∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) →
    SpatialNormalMeanSources (q:=q) tensor βbasis basis site phase wavelength stage m rates raw
      (0:Fin 2).castSucc (Fintype.card I₁) means 0 →
    (∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
          ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
          ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀waves:(Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin (atoms j.1 j.2).count)→ℝ,
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) tensor βbasis basis site phase wavelength stage m rates raw
      U U U (0:Fin 2).castSucc) := by
  classical
  intro d I₁ enum means prim win params grade movement width loss reserve enough budget obs source components waves U
  have assembled : (finiteNormalMean Finset.univ means).field =
      (E₀.triangleMean R order p C d).field := by
    funext x
    let f:=fun a:I₁=> d^a.1.val • (E₀.triangleFields R order p C a.1 a.2).field x
    change (∑a,f (enum a)) = _
    rw [enum.sum_comp]
    change (∑a:Fin (p+1) × ↥E₀.labels,f a) = _
    rw [Fintype.sum_prod_type]
    simp only [f,ReachedGaussianPartition.triangleMean,finiteNormalMean,materialScaledMean,
      Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
  let continuum:=fun o:L=>fun z:Model=>∑i:↥E₀.labels,
    chartTensorField (site.chart o) (E₀.integratedRoomTensor R order p C par band i d).val z
  refine ⟨originalSiteLatticeWeight_grid_mean (q:=q) tensor βbasis basis site phase wavelength
    stage m rates raw means source atoms prim waves continuum width loss reserve ?_⟩
  intro o z hz k hk u v
  obtain ⟨first,⟨second⟩⟩:=components o z hz (obs o hz) k (hk.trans enough) u v
  let e:=site.chart o
  let size:=‖u‖*‖v‖
  let hpow:=site.amplitude^(9/8:ℝ)
  refine ⟨leftFee*hpow*size,rightFee*hpow*size,?_,?_,?_⟩
  · change leftFee*hpow*size+rightFee*hpow*size≤
      ((raw.meanError 0:ℝ)*site.amplitude^(1+1/8:ℝ))*size
    rw [show (1+1/8:ℝ)=9/8 by norm_num,←add_mul,←add_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right budget
      (Real.rpow_nonneg site.positive.le _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · simpa only [Pi.sub_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply] using first
  · let supplied:=fun y=>quarticPacketComponent e u v site.demand.val y-
      quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y-continuum o y u v
    let expected:=fun y=>(chartTensorField e site.demand.val y-chartTensorField e
      (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field) y-continuum o y) u v
    have target:z∈e.target:=(interior_subset (obs o hz)).1
    let V:=second.window∩e.target
    have vo:IsOpen V:=second.isOpen.inter e.open_target
    have here:z∈V:=⟨second.mem,target⟩
    have same:EqOn supplied expected V:=by
      intro y hy
      have strain:=mixed_divided_strain_observer site (E₀.triangleMean R order p C d) e
        (original_mixed_chart_maximal (site:=site) o) hy.2
      have val : quarticPacketComponent e u v (linearStrain (I:=IM) site.slope site.G
        (finiteNormalMean Finset.univ means).field) y =
        (chartTensorField e (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field) y) u v := by
        rw [assembled]
        exact congrArg (fun A:ChartForm Model=>A u v) strain
      dsimp only [expected,supplied,ContinuousLinearMap.sub_apply]
      exact congrArg (fun b:ℝ=>quarticPacketComponent e u v site.demand.val y-b-continuum o y u v) val
    change Nonempty (QuarticComponentJet supplied z k site.δ _)
    refine ⟨⟨V,vo,here,?_,?_⟩⟩
    · exact (second.reg.mono (show V⊆second.window from inter_subset_left)).congr_of_mem (fun _ hy=>same hy) here
    · rw [same.iteratedFDerivWithin (𝕜:=ℝ) k here]
      exact second.restrict_bound vo here

theorem ReachedGaussianPartition.charged_grid_sitewise_mean_data_by_room {q:ℕ} {BIdx F₀:Type*}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (βbasis:Module.Basis BIdx ℝ (StrongDual ℝ Model)) (basis:Module.Basis BIdx ℝ F₀)
    (phase:(ℕ⊕ℕ)→M→ℝ) (wavelength:(ℕ⊕ℕ)→ℝ)
    (stage order p N:ℕ) (C:ℝ) (rates:Fin 3→MixedInverseRates) (raw:NativeGridSeedCosts)
    (par:PhysicalFeedbackParameters n stage)
    (band:site.exponent=blockExponent stage ∨ site.exponent=blockExponent stage+2*par.β)
    (step:{s:ℝ//0<s}) (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (leftFee rightFee:ℝ) :
    let d:=Real.sqrt site.δ
    let I₁:=Fin (p+1) × ↥E₀.labels
    let enum:Fin (Fintype.card I₁)≃I₁:=(Fintype.equivFin I₁).symm
    let means:=fun a:Fin (Fintype.card I₁)=>materialScaledMean (d^(enum a).1.val)
      (E₀.triangleFields R order p C (enum a).1 (enum a).2)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let win:MixedPriceGeometry site.atlas:=⟨site.window,site.closed,site.inside⟩
    let params:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) tensor βbasis basis site.atlas win stage order rates raw
    let grade:=quarticFeedbackBase order (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let movement:ℝ≥0:=((grade+3:ℕ):ℝ≥0)*(raw.mean 0).coefficient
    site.exponent=blockExponent stage+2*params.β → (raw.mean 0).loss=0 → movement≤raw.meanMovement 0 →
    grade≤N → leftFee+rightFee≤(raw.meanError 0:ℝ) →
    (∀o:L,site.obs o⊆CenteredGaussianMenu.sourceInterior site o) →
    SpatialNormalMeanSources (q:=q) tensor βbasis basis site phase wavelength stage order rates raw
      (0:Fin 2).castSucc (Fintype.card I₁) means 0 →
    (∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k site.δ
          ((leftFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k site.δ
          ((rightFee*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖)))) →
    ∀waves:(Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin (atoms j.1 j.2).count)→ℝ,
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    Nonempty (MaterialGridMeanData (q:=q) tensor βbasis basis site phase wavelength stage order rates raw
      U U U (0:Fin 2).castSucc) :=
  E₀.charged_grid_sitewise_mean_data_by_room_at_grade (q:=q) R βbasis basis phase wavelength
    stage order order p N C rates raw par band step atoms leftFee rightFee

theorem paid_cut_position_support {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (α:M→ℝ) (field:M→Y) (a b:ℝ) :
    tsupport (fun x=>a • (b • (α x • field x)))⊆tsupport field∩tsupport α := by
  apply closure_minimal _ ((isClosed_tsupport _).inter (isClosed_tsupport _))
  intro x hx
  change a • (b • (α x • field x))≠0 at hx
  constructor
  · apply subset_tsupport
    intro zero
    apply hx
    simp [zero]
  · apply subset_tsupport
    intro zero
    apply hx
    simp [zero]

/-- The support body in the physical receiver chart retains both the growing Gaussian
cutoff and the spatial partition amplitude. -/
def ReachedGaussianPartition.chargedGridBody (order:ℕ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x h:ℝ} (hh:0<h) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (c:Model) : Set Model :=
  primaryCutoffBody (fun y=>((E₀.gaussian R order i).menu a).cutoff ((h^par.β) • y))
    c ⟨Real.sqrt (h^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)⟩ ∩
    (site.chart (owner i.val)).symm ⁻¹' tsupport (E₀.amplitude R i)

/-- Moving the source mask into the two normalized Gaussian profiles retains the
real and imaginary positions at every observer and the same spatial center. -/
theorem gaussian_mask_positions (ξ : StrongDual ℝ Model) (f g : Model → Target)
    (c : Model) (d : {s : ℝ // 0<s}) (mask : Model → ℝ) (z : Model) :
    let m := fun y : Model => mask (c+(d:ℝ) • y)
    GaussianPrimary.realPosition ξ (m • f) (m • g) c d z =
      mask z • GaussianPrimary.realPosition ξ f g c d z ∧
    GaussianPrimary.imagPosition ξ (m • f) (m • g) c d z =
      mask z • GaussianPrimary.imagPosition ξ f g c d z := by
  intro m
  have same : c+(d:ℝ) • GaussianPrimary.offset c d z=z := by
    rw [GaussianPrimary.offset,smul_smul,mul_inv_cancel₀ d.property.ne',one_smul]
    abel
  have amp (a : Model → Target) : GaussianPrimary.positionAmplitude (m • a) c d z =
      mask z • GaussianPrimary.positionAmplitude a c d z := by
    simp only [GaussianPrimary.positionAmplitude,Pi.smul_apply,m,same,smul_smul]
    congr 1
    ring
  let phase := Complex.exp (((GaussianPrimary.phase ξ c z/(d:ℝ)^2:ℝ):ℂ)*Complex.I)
  have carry (j : Fin (criticalDim n)) :
      phase*((GaussianPrimary.positionAmplitude (m • f) c d z j:ℂ)+
        Complex.I*(GaussianPrimary.positionAmplitude (m • g) c d z j:ℂ)) =
      (mask z:ℂ)*(phase*((GaussianPrimary.positionAmplitude f c d z j:ℂ)+
        Complex.I*(GaussianPrimary.positionAmplitude g c d z j:ℂ))) := by
    rw [amp f,amp g]
    change phase*(((mask z*(GaussianPrimary.positionAmplitude f c d z) j:ℝ):ℂ)+
      Complex.I*((mask z*(GaussianPrimary.positionAmplitude g c d z) j:ℝ):ℂ))=_
    push_cast
    ring
  constructor
  · ext j
    change (phase*_).re=mask z*(phase*_).re
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      using congrArg Complex.re (carry j)
  · ext j
    change (phase*_).im=mask z*(phase*_).im
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      using congrArg Complex.im (carry j)

/-- The original partition amplitude in the fixed center's offset coordinates.
Outside its support all jets vanish, so the observation tariff on its purchased
window prices the extension on the entire offset space. -/
theorem ReachedGaussianPartition.charged_offset_mask_price (i : ↥E₀.labels) (N : ℕ)
    (w d : {s:ℝ // 0<s}) (within : (d:ℝ)≤w) (bumps : E₀.PhysicalBumps R w)
    (siteSmall : (site.scale:ℝ)≤1) (c : Model) (Z : Set Model) :
    let e := site.chart (owner i.val)
    let mask := materialChartPart e (E₀.amplitude R i)
    ForcingJet N (⟨1,one_pos⟩:{s:ℝ//0<s}) univ Z (fun y => mask (c+(d:ℝ) • y))
      (materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ N) := by
  intro e mask
  let fee := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ N
  let V := CenteredGaussianMenu.sourceInterior site (owner i.val)
  obtain ⟨hw,priced⟩ := E₀.physical_amplitude_observer R w bumps siteSmall N (owner i.val) V Subset.rfl
  have support : tsupport mask ⊆ V :=
    ((E₀.amplitude_data R).2.2.1 i).2.2.1.trans (fun z hz => (R i.val).source (subset_closure hz))
  have smooth : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
  have full (k : ℕ) (hk : k≤N) (z : Model) :
      (w:ℝ)^k*‖iteratedFDeriv ℝ k mask z‖≤fee := by
    by_cases live : z∈tsupport mask
    · have hv := support live
      have ht : z∈e.target := (interior_subset hv).1
      have same : mask =ᶠ[𝓝 z] (E₀.amplitude R i) ∘ (e.symm : Model → M) :=
        (e.open_target.mem_nhds ht).mono (fun _ hz => materialChartPart_on_target e _ hz)
      rw [((same.iteratedFDeriv ℝ k).eq_of_nhds)]
      exact (priced i).2 k hk z hv
    · have zero : mask =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp live
      rw [(zero.iteratedFDeriv ℝ k).eq_of_nhds]
      have vanishes := (ForcingJet.zero (n:=n) (V:=ℝ) (N:=N) (ell:=w)
        (U:=(univ:Set Model)) (Z:=univ)).budget.2.2 k hk z (mem_univ _)
      exact vanishes.trans (priced i).1
  have sm : ContDiff ℝ ∞ (fun y : Model => mask (c+(d:ℝ) • y)) :=
    smooth.comp (contDiff_const.add (contDiff_id.const_smul _))
  refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp), (priced i).1,?_⟩
  intro k hk y _
  rw [Correction.Phase1.affine_material_source_jet isOpen_univ k
    (smooth.contDiffOn.of_le (by simp)) c (d:ℝ) y (mem_univ _)]
  simp only [norm_smul,Real.norm_eq_abs,abs_pow,abs_of_pos d.property,one_pow,one_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.property.le within k)
    (norm_nonneg _)).trans (full k hk _)

/-- The native normalized positions use the actual cutoff, damping, chirp,
frequency and both ground vectors. Their price is independent of the value
of the intensity, which is multiplied into the physical field separately. -/
theorem ReachedGaussianPartition.charged_position_profile_price (order N : ℕ)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut=physicalGroundCutoff n) (rate value : ℝ)
    (positive : 0<rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    (d w : {s:ℝ // 0<s}) (small : (d:ℝ)≤1) (within : (d:ℝ)≤w)
    (bumps : E₀.PhysicalBumps R w) (siteSmall : (site.scale:ℝ)≤1) (scale : ℝ)
    (hs : scale∈Icc (0:ℝ) 1) (c : Model) (hc : c∈(E₀.equation R i).domain)
    (θ : (R i.val).packet.commonBody) (Z : Set Model) :
    let G := E₀.gaussian R order i
    let mk : PolynomialMark (Fin 1) n (criticalDim n) := (G.menu a).mark θ ((d:ℝ),c)
    let A := groundParameterMenu n rate value positive
    let mask := materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let fee := (2:ℝ)^N * materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ N *
      (A.positionPrice N:ℝ)
    ‖mk.frequency‖≤value ∧ ∀im : Bool,
      ForcingJet N (⟨1,one_pos⟩:{s:ℝ//0<s}) univ Z
        (fun y => GaussianPrimary.envelope y •
          (mask (c+(d:ℝ) • y) • ((G.menu a).cutoff (scale • y) • (G.menu a).amplitude θ ((d:ℝ),c) im y))) fee := by
  intro G mk A mask fee
  have mark := (R i.val).gaussian_mark_bounds (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order rate value early a θ ⟨c,hc⟩ (d:ℝ)
  have freq : ‖mk.frequency‖≤value := (le_max_left ‖mk.frequency‖ _).trans mark.2
  refine ⟨freq,?_⟩
  intro im
  let noWeight := {mk with weight := 0}
  let b := normalizedGroundParameter 1 noWeight
  have inBody : b∈A.parameters := normalizedGroundParameter_mem 1 rate value noWeight one_pos
    (by change |(d:ℝ)|≤1; simpa only [abs_of_pos d.property] using small)
    (by change |(0:ℝ)|≤1; norm_num) mark.2 mark.1
  have same : A.mark b = {mk with weight := 0} := by
    change parameterMark (normalizedGroundParameter 1 noWeight)=_
    simpa only [div_one] using normalizedGroundParameter_mark 1 noWeight
  have original : growingPrimaryProfile (A.mark b) A.cutoff A.coordinate A.grade A.powers true im scale =
      (fun y => GaussianPrimary.envelope y • ((G.menu a).cutoff (scale • y) •
        (G.menu a).amplitude θ ((d:ℝ),c) im y)) := by
    funext y
    rw [growingPrimaryProfile,same]
    rw [congrFun ((G.menu a).cut_amplitude θ ((d:ℝ),c) im scale) y]
    rw [show A.cutoff=(G.menu a).cutoff from cut.symm]
    rfl
  have field := (A.paid N hs inBody Z).2 true im
  rw [original] at field
  have maskJet := E₀.charged_offset_mask_price R i N w d within bumps siteSmall c Z
  have product := ForcingJet.product isOpen_univ (subset_univ Z) maskJet field
  apply product.congr isOpen_univ (subset_univ Z)
  intro y _
  exact smul_comm _ _ _

/- The two spatially located fields carry the same source, phase extension, width
and original node. The cell mass and signed-density square roots stay outside the
normalized profile. Shrinking the physical support by the partition keeps the
entire smaller body in the original compact window. -/
/-- Retain the actual two masked normalized profiles while broadening only their
cutoff certificate for phase extension.  The new cutoff is identically one on the
original nonzero amplitude. Its body is the entire previously purchased room. -/
theorem ReachedGaussianPartition.buffered_gaussian_placement
    (i:↥E₀.labels) (old:FixedGaussianMaterial site) :
    let e:=site.chart (owner i.val)
    let α:=materialChartPart e (E₀.amplitude R i)
    let frozen:Model→ℝ:=fun y=>α (old.center+(old.width:ℝ) • y)
    ∃src:FixedGaussianMaterial site,src.source=owner i.val ∧ src.center=old.center ∧
      src.frequency=old.frequency ∧ src.width=old.width ∧
      src.body=Metric.closedBall (R i.val).center (E₀.width i.val) ∧
      src.realShape=frozen • old.realShape ∧ src.imagShape=frozen • old.imagShape := by
  intro e α frozen
  let x:=(R i.val).center
  let u:{s:ℝ//0<s}:=⟨E₀.width i.val/4,div_pos (E₀.buffer i.val).1 (by norm_num)⟩
  let pos:Model≃ₜModel:=(nativeCoordinateHomeomorph old.center old.width).symm
  let cut:Model→ℝ:=materialScaledBump x u ∘ (pos:Model→Model)
  have radius:4*(u:ℝ)=E₀.width i.val:=by dsimp only [u];ring
  have half:2*(u:ℝ)=E₀.width i.val/2:=by dsimp only [u];ring
  have regularPos:ContDiff ℝ ∞ (pos:Model→Model):=
    contDiff_const.add (contDiff_id.const_smul (old.width:ℝ))
  have reg:ContDiff ℝ ∞ cut:=(materialScaledBump_contDiff x u).comp regularPos
  have supp:tsupport cut=pos ⁻¹' Metric.closedBall x (E₀.width i.val):=by
    rw [cut,tsupport_comp_eq_preimage,materialScaledBump_tsupport,radius]
  have compact:HasCompactSupport cut:=by
    change IsCompact (tsupport cut)
    rw [supp]
    have pre:pos ⁻¹' Metric.closedBall x (E₀.width i.val)=pos.symm '' Metric.closedBall x (E₀.width i.val):=by
      ext y;constructor
      · intro hy;exact ⟨pos y,hy,pos.symm_apply_apply y⟩
      · rintro ⟨z,hz,rfl⟩;exact (pos.apply_symm_apply z).symm ▸ hz
    rw [pre]
    exact (isCompact_closedBall _ _).image pos.symm.continuous
  have body:primaryCutoffBody cut old.center old.width=Metric.closedBall x (E₀.width i.val):=by
    ext y
    rw [primaryCutoffBody_offset,supp]
    change pos (pos.symm y)∈_ ↔ _
    rw [pos.apply_symm_apply]
  have source:tsupport (E₀.amplitude R i)⊆e.source:=by
    rw [((E₀.amplitude_data R).1 i).2.2.1]
    exact (E₀.subordinate i).trans inter_subset_left
  have one {y:Model} (hy:frozen y≠0) : cut y=1:=by
    have member:pos y∈tsupport α:=subset_tsupport _ hy
    rw [show tsupport α=e '' tsupport (E₀.amplitude R i) from materialChartPart_tsupport e _ source] at member
    obtain ⟨p,hp,eqp⟩:=member
    have nearCore:e p∈Metric.ball x (E₀.width i.val/2):=
      (E₀.subordinate i (by rwa [←((E₀.amplitude_data R).1 i).2.2.1])).2
    apply materialScaledBump_one x u
    rw [←eqp,half]
    exact (Metric.mem_ball.mp nearCore).le
  have regularFrozen:ContDiff ℝ ∞ frozen:=((E₀.amplitude_data R).2.2.1 i).1.comp regularPos
  have unchanged (f:Model→Target):cut • (frozen • f)=frozen • f:=by
    funext y
    by_cases h:frozen y=0
    · simp only [Pi.smul_apply,h,zero_smul,smul_zero]
    · simp only [Pi.smul_apply,one h,one_smul]
  have target:primaryCutoffBody cut old.center old.width⊆e.target:=
    by rw [body];exact (E₀.buffer i.val).2.trans inter_subset_right
  have window:e.symm '' primaryCutoffBody cut old.center old.width⊆site.window (owner i.val):=by
    rintro _ ⟨y,hy,rfl⟩
    rw [body] at hy
    exact (interior_subset ((R i.val).source (subset_closure ((E₀.buffer i.val).2 hy).1))).2
  let src:FixedGaussianMaterial site:=
    ⟨owner i.val,old.center,old.width,old.frequency,cut,reg,compact,frozen • old.realShape,
      frozen • old.imagShape,regularFrozen.smul old.smooth_shapes.1,regularFrozen.smul old.smooth_shapes.2,
      target,window⟩
  exact ⟨src,rfl,rfl,rfl,rfl,body,unchanged _,unchanged _⟩

end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
