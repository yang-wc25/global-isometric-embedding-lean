import CriticalEmbedding.Coefficients.Shape.MomentObserverJets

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

theorem ReachedGaussianPartition.charged_site_sampled_material_with_buffer (order p N : ℕ) (C : ℝ)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut=physicalGroundCutoff n) (rate value : ℝ)
    (positive : 0<rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀) (small:h₀≤1)
    (admitted:E₀.admitsBand R order par x h₀ i a) (w:{t:ℝ//0<t})
    (within:Real.sqrt (h₀^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (c : Model) (hc : c∈(E₀.equation R i).domain) (jac : ℝ)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count) :
    let G := E₀.gaussian R order i
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1
      (physical_band_radius par band).2.1
    let d : {v:ℝ//0<v} := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let e := site.chart (owner i.val)
    let K := E₀.chargedGridBody R order par (x:=x) hp i a c
    let U := atoms.positions (E₀.chargedBandPrimary R order p C par band i a d jac c)
    let field := materialAmplitudePrimary ((Q.plan a).family d c)
      (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1
    let magnitude := Real.sqrt (atoms.weight j) *
      Real.sqrt (jac*((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c))
    let base := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let fee := (2:ℝ)^(N+1)*base*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    ∃ src : FixedGaussianMaterial site,src.source=owner i.val ∧ src.center=c ∧ src.width=d ∧
      src.frequency=((G.menu a).mark (atoms.point j) ((d:ℝ),c)).frequency ∧ src.body=Metric.closedBall (R i.val).center (E₀.width i.val) ∧ K⊆src.body ∧
      e.symm '' K ⊆ site.window (owner i.val) ∧
      ∃ data : SampledGaussianMaterial e K (field.realPosition (atoms.point j)) (field.imagPosition (atoms.point j))
          (src.extension.phase ∘ (e.symm : Model → M)) ((d:ℝ)^2) N,
        data.center=c ∧ data.spatial=d ∧ data.frequency=src.frequency ∧ ‖data.frequency‖≤value ∧
        (data.profile:ℝ)=fee ∧
        U.realPosition j=magnitude • field.realPosition (atoms.point j) ∧
        U.imagPosition j=magnitude • field.imagPosition (atoms.point j) := by
  classical
  intro G Q d e K U field magnitude base fee
  let θ := atoms.point j
  let plan := Q.plan a
  have good : (d:ℝ)∈Ioc (0:ℝ) plan.cap :=
    ⟨d.property, ((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
  have active : c∈plan.tube.centerWindow := plan.tube.centers (subset_closure hc)
  let orig := plan.selected (d:ℝ) good c active θ
  have rad : Q.radius a d = h₀^par.β := ((physical_band_radius par band).2.2 h₀ hp).1
  have sub : K ⊆ orig.body := by
    change _ ⊆ primaryCutoffBody (fun y => (G.menu a).cutoff (Q.radius a d • y)) c d
    rw [rad]
    exact inter_subset_left
  let mask := materialChartPart e (E₀.amplitude R i)
  let frozen := fun y : Model => mask (c+(d:ℝ) • y)
  let Z := GaussianPrimary.offset c d '' K
  have legal : (d:ℝ)≤1 := admitted.1
  have hScale : h₀^par.β ∈ Icc (0:ℝ) 1 :=
    ⟨Real.rpow_nonneg hp.le _,Real.rpow_le_one hp.le small par.beta_pos.le⟩
  have raw := E₀.charged_position_profile_price R order (N+1) i a cut rate value positive early
    d w legal within bumps siteSmall (h₀^par.β) hScale c hc θ Z
  have jets (im : Bool) : ForcingJet (N+1) (⟨1,one_pos⟩:{s:ℝ//0<s}) univ Z
      (fun y => GaussianPrimary.envelope y • (frozen y •
        ((G.menu a).cutoff (Q.radius a d • y) • (G.menu a).amplitude θ ((d:ℝ),c) im y))) fee := by
    rw [rad]
    exact raw.2 im
  let B := orig.extension.buffer
  have placed := plan.family_at (d:ℝ) good c active
  have rb : EqOn ((field.realPosition θ) ∘ (e.symm:Model→M))
      (GaussianPrimary.realPosition orig.frequency (frozen • orig.realShape) (frozen • orig.imagShape) c d) B := by
    intro z hz
    have ht : z∈e.target := orig.extension.domainIn hz
    change E₀.amplitude R i (e.symm z) • (plan.family (d:ℝ) c).realPosition θ (e.symm z) = _
    rw [placed]
    change _ • (orig.onManifold orig.nativeReal ∘ (e.symm:Model→M)) z=_
    rw [(orig.real_spec.2.2 z ht).eq_of_nhds,←materialChartPart_on_target e (E₀.amplitude R i) ht]
    exact (gaussian_mask_positions orig.frequency orig.realShape orig.imagShape c d mask z).1.symm
  have ib : EqOn ((field.imagPosition θ) ∘ (e.symm:Model→M))
      (GaussianPrimary.imagPosition orig.frequency (frozen • orig.realShape) (frozen • orig.imagShape) c d) B := by
    intro z hz
    have ht : z∈e.target := orig.extension.domainIn hz
    change E₀.amplitude R i (e.symm z) • (plan.family (d:ℝ) c).imagPosition θ (e.symm z) = _
    rw [placed]
    change _ • (orig.onManifold orig.nativeImag ∘ (e.symm:Model→M)) z=_
    rw [(orig.imag_spec.2.2 z ht).eq_of_nhds,←materialChartPart_on_target e (E₀.amplitude R i) ht]
    exact (gaussian_mask_positions orig.frequency orig.realShape orig.imagShape c d mask z).2.symm
  let data : SampledGaussianMaterial e K (field.realPosition θ) (field.imagPosition θ)
      (orig.extension.phase ∘ (e.symm:Model→M)) ((d:ℝ)^2) N :=
    ⟨c,orig.frequency,d,rfl,frozen • orig.realShape,frozen • orig.imagShape,B,univ,
      orig.extension.openBuffer,isOpen_univ,sub.trans orig.extension.bodyIn,orig.extension.domainIn,
      (fun _ _ => mem_univ _),orig.extension.agrees,rb,ib,⟨fee,(jets false).budget.2.1⟩,jets false,jets true⟩
  obtain ⟨buffer,oe,ce,fe,we,be,_realShape,_imagShape⟩:=
    E₀.buffered_gaussian_placement R i orig
  have keep:K⊆buffer.body:=by
    intro z hz
    have ht:z∈e.target:=orig.target (sub hz)
    have small:(e.symm z)∈tsupport (E₀.part i:M→ℝ):=by
      rw [←((E₀.amplitude_data R).1 i).2.2.1]
      exact hz.2
    have inside:_root_.Dist.dist z (R i.val).center<E₀.width i.val/2:=by
      simpa only [e.right_inv ht] using Metric.mem_ball.mp (E₀.subordinate i small).2
    rw [be]
    exact Metric.mem_closedBall.mpr (inside.le.trans (half_le_self (E₀.buffer i.val).1.le))
  have agrees:EqOn (buffer.extension.phase ∘ (e.symm:Model→M))
      (GaussianPrimary.phase orig.frequency c) buffer.extension.buffer:=by
    intro z hz
    have eqn:=buffer.extension.agrees hz
    change buffer.extension.phase (buffer.chart.symm z)=GaussianPrimary.phase buffer.frequency buffer.center z at eqn
    simpa only [FixedGaussianMaterial.chart,oe,ce,fe,e,Function.comp_apply] using eqn
  let bought:SampledGaussianMaterial e K (field.realPosition θ) (field.imagPosition θ)
      (buffer.extension.phase ∘ (e.symm:Model→M)) ((d:ℝ)^2) N:=
    {center:=data.center,frequency:=data.frequency,spatial:=data.spatial,width:=data.width,
     realShape:=data.realShape,imagShape:=data.imagShape,native:=data.native∩buffer.extension.buffer,
     normalized:=data.normalized,openNative:=data.openNative.inter buffer.extension.openBuffer,
     openNormalized:=data.openNormalized,marked:=fun _ hz=>⟨data.marked hz,buffer.extension.bodyIn (keep hz)⟩,
     target:=fun _ hz=>data.target hz.1,maps:=fun _ hz=>data.maps hz.1,phase:=fun _ hz=>agrees hz.2,
     realPosition:=fun _ hz=>data.realPosition hz.1,imagPosition:=fun _ hz=>data.imagPosition hz.1,
     profile:=data.profile,realJets:=data.realJets,imagJets:=data.imagJets}
  refine ⟨buffer,oe,ce,we,fe,be,keep,(Set.image_mono sub).trans orig.window,bought,rfl,rfl,fe.symm,raw.1,rfl,?_,?_⟩
  · funext z
    change _ • (_ • _) = (_*_) • _
    rw [smul_smul]
  · funext z
    change _ • (_ • _) = (_*_) • _
    rw [smul_smul]

/-- Charge a single angular atom on its actual cutoff. The cutoff body may
be strictly smaller than the intersection of the two closed supports. The
receiver phase is local to this body, while both position identities are global. -/
theorem ReachedGaussianPartition.charged_site_priced_atom (order p N : ℕ) (C : ℝ)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut=physicalGroundCutoff n) (rate value : ℝ)
    (positive : 0<rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀) (small:h₀≤1)
    (admitted:E₀.admitsBand R order par x h₀ i a) (w:{t:ℝ//0<t})
    (within:Real.sqrt (h₀^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (c : Model) (hc : c∈(E₀.equation R i).domain) (jac : ℝ) (hj : 0 ≤ jac)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count) :
    let G := E₀.gaussian R order i
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1
      (physical_band_radius par band).2.1
    let d : {v:ℝ//0<v} := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let e := site.chart (owner i.val)
    let K := E₀.chargedGridBody R order par (x:=x) hp i a c
    let U := atoms.positions (E₀.chargedBandPrimary R order p C par band i a d jac c)
    let field := materialAmplitudePrimary ((Q.plan a).family d c)
      (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1
    let intensity := atoms.weight j * (((R i.val).packet.density a:ℝ) *
      max 0 (E₀.actualStrength R order p C i a d c))
    let base := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let fee := (2:ℝ)^(N+1)*base*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    ∃ src : FixedGaussianMaterial site,src.source=owner i.val ∧ src.center=c ∧ src.width=d ∧
      src.frequency=((G.menu a).mark (atoms.point j) ((d:ℝ),c)).frequency ∧ src.body⊆K ∧
      src.onManifold src.nativeReal=field.realPosition (atoms.point j) ∧
      src.onManifold src.nativeImag=field.imagPosition (atoms.point j) ∧
      ∃ data : SampledGaussianMaterial src.chart src.body (src.onManifold src.nativeReal)
          (src.onManifold src.nativeImag) (src.extension.phase ∘ (src.chart.symm : Model → M))
          ((src.width:ℝ)^2) N,
        data.center=c ∧ data.spatial=d ∧ data.frequency=src.frequency ∧ ‖data.frequency‖≤value ∧
        (data.profile:ℝ)=fee ∧
        U.realPosition j=Real.sqrt jac • (Real.sqrt intensity • src.onManifold src.nativeReal) ∧
        U.imagPosition j=Real.sqrt jac • (Real.sqrt intensity • src.onManifold src.nativeImag) := by
  classical
  intro G Q d e K U field intensity base fee
  let θ := atoms.point j
  let plan := Q.plan a
  have good : (d:ℝ)∈Ioc (0:ℝ) plan.cap :=
    ⟨d.property, ((E₀.admitsBand_iff R order par band hp i a).mp admitted).2⟩
  have active : c∈plan.tube.centerWindow := plan.tube.centers (subset_closure hc)
  let orig := plan.selected (d:ℝ) good c active θ
  have rad : Q.radius a d = h₀^par.β := ((physical_band_radius par band).2.2 h₀ hp).1
  let mask := materialChartPart e (E₀.amplitude R i)
  let frozen := fun y : Model => mask (c+(d:ℝ) • y)
  have reg : ContDiff ℝ ∞ mask := ((E₀.amplitude_data R).2.2.1 i).1
  let src := orig.masked mask reg
  have marked : src.body ⊆ K := by
    have support : tsupport (E₀.amplitude R i) ⊆ e.source := by
      rw [((E₀.amplitude_data R).1 i).2.2.1]
      exact (E₀.subordinate i).trans inter_subset_left
    intro z hz
    obtain ⟨old,member⟩ := orig.masked_body_subset mask reg hz
    refine ⟨?_,?_⟩
    · change z ∈ primaryCutoffBody (fun y => (G.menu a).cutoff ((h₀^par.β) • y)) c d
      rw [←rad]
      exact old
    · rw [show tsupport mask=e '' tsupport (E₀.amplitude R i) from
        materialChartPart_tsupport e _ support] at member
      obtain ⟨y,hy,rfl⟩ := member
      change e.symm (e y) ∈ tsupport (E₀.amplitude R i)
      rwa [e.left_inv (support hy)]
  have agree : ∀ y ∈ orig.chart.source, mask (orig.chart y) = E₀.amplitude R i y := by
    intro y hy
    change y ∈ e.source at hy
    change mask (e y) = _
    simpa only [e.left_inv hy] using materialChartPart_on_target e (E₀.amplitude R i) (e.map_source hy)
  have native := orig.masked_onManifold mask reg (E₀.amplitude R i) agree
  have placed := plan.family_at (d:ℝ) good c active
  have br : src.onManifold src.nativeReal = field.realPosition θ := by
    change _ = fun y => E₀.amplitude R i y • (plan.family (d:ℝ) c).realPosition θ y
    rw [placed]
    exact native.1
  have bi : src.onManifold src.nativeImag = field.imagPosition θ := by
    change _ = fun y => E₀.amplitude R i y • (plan.family (d:ℝ) c).imagPosition θ y
    rw [placed]
    exact native.2
  let Z := GaussianPrimary.offset c d '' src.body
  have legal : (d:ℝ)≤1 := admitted.1
  have hScale : h₀^par.β ∈ Icc (0:ℝ) 1 :=
    ⟨Real.rpow_nonneg hp.le _,Real.rpow_le_one hp.le small par.beta_pos.le⟩
  have raw := E₀.charged_position_profile_price R order (N+1) i a cut rate value positive early
    d w legal within bumps siteSmall (h₀^par.β) hScale c hc θ Z
  have jets (im : Bool) : ForcingJet (N+1) (⟨1,one_pos⟩:{s:ℝ//0<s}) univ Z
      (fun y => GaussianPrimary.envelope y • (frozen y •
        ((G.menu a).cutoff (Q.radius a d • y) • (G.menu a).amplitude θ ((d:ℝ),c) im y))) fee := by
    rw [rad]
    exact raw.2 im
  have re : src.realShape = frozen • orig.realShape := (orig.masked_shapes mask reg).1
  have im : src.imagShape = frozen • orig.imagShape := (orig.masked_shapes mask reg).2
  let data : SampledGaussianMaterial src.chart src.body (src.onManifold src.nativeReal)
      (src.onManifold src.nativeImag) (src.extension.phase ∘ (src.chart.symm:Model→M)) ((src.width:ℝ)^2) N :=
    ⟨c,src.frequency,d,rfl,src.realShape,src.imagShape,src.extension.buffer,univ,
      src.extension.openBuffer,isOpen_univ,src.extension.bodyIn,src.extension.domainIn,
      (fun _ _ => mem_univ _),src.extension.agrees,
      (fun z hz => (src.real_spec.2.2 z (src.extension.domainIn hz)).eq_of_nhds),
      (fun z hz => (src.imag_spec.2.2 z (src.extension.domainIn hz)).eq_of_nhds),
      ⟨fee,(jets false).budget.2.1⟩,by rw [re]; exact jets false,by rw [im]; exact jets true⟩
  have eq : Real.sqrt (atoms.weight j) *
      Real.sqrt (jac*((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c)) =
      Real.sqrt jac * Real.sqrt intensity := by
    rw [← Real.sqrt_mul (atoms.positive j).le,← Real.sqrt_mul hj]
    unfold intensity
    congr 1
    ring
  refine ⟨src,rfl,rfl,rfl,rfl,marked,br,bi,data,rfl,rfl,rfl,raw.1,rfl,?_,?_⟩
  · rw [br]
    change Real.sqrt (atoms.weight j) • (Real.sqrt (jac*((R i.val).packet.density a:ℝ)*
      max 0 (E₀.actualStrength R order p C i a d c)) • field.realPosition θ) =
      Real.sqrt jac • (Real.sqrt intensity • field.realPosition θ)
    rw [smul_smul,smul_smul,eq]
  · rw [bi]
    change Real.sqrt (atoms.weight j) • (Real.sqrt (jac*((R i.val).packet.density a:ℝ)*
      max 0 (E₀.actualStrength R order p C i a d c)) • field.imagPosition θ) =
      Real.sqrt jac • (Real.sqrt intensity • field.imagPosition θ)
    rw [smul_smul,smul_smul,eq]

theorem ReachedGaussianPartition.charged_site_sampled_material_with_mark (order p N : ℕ) (C : ℝ)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut=physicalGroundCutoff n) (rate value : ℝ)
    (positive : 0<rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀) (small:h₀≤1)
    (admitted:E₀.admitsBand R order par x h₀ i a) (w:{t:ℝ//0<t})
    (within:Real.sqrt (h₀^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (c : Model) (hc : c∈(E₀.equation R i).domain) (jac : ℝ)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count) :
    let G := E₀.gaussian R order i
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1
      (physical_band_radius par band).2.1
    let d : {v:ℝ//0<v} := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let e := site.chart (owner i.val)
    let K := E₀.chargedGridBody R order par (x:=x) hp i a c
    let U := atoms.positions (E₀.chargedBandPrimary R order p C par band i a d jac c)
    let field := materialAmplitudePrimary ((Q.plan a).family d c)
      (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1
    let magnitude := Real.sqrt (atoms.weight j) *
      Real.sqrt (jac*((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c))
    let base := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let fee := (2:ℝ)^(N+1)*base*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    ∃ src : FixedGaussianMaterial site,src.source=owner i.val ∧ src.center=c ∧ src.width=d ∧
      src.frequency=((G.menu a).mark (atoms.point j) ((d:ℝ),c)).frequency ∧ K⊆src.body ∧
      e.symm '' K ⊆ site.window (owner i.val) ∧
      ∃ data : SampledGaussianMaterial e K (field.realPosition (atoms.point j)) (field.imagPosition (atoms.point j))
          (src.extension.phase ∘ (e.symm : Model → M)) ((d:ℝ)^2) N,
        data.center=c ∧ data.spatial=d ∧ data.frequency=src.frequency ∧ ‖data.frequency‖≤value ∧
        (data.profile:ℝ)=fee ∧
        U.realPosition j=magnitude • field.realPosition (atoms.point j) ∧
        U.imagPosition j=magnitude • field.imagPosition (atoms.point j) := by
  intro G Q d e K U field magnitude base fee
  obtain ⟨src,source,center,width,frequency,_,keep,carried,bought⟩:=
    E₀.charged_site_sampled_material_with_buffer R order p N C i a cut rate value positive early par
      band hp small admitted w within bumps siteSmall c hc jac atoms j
  exact ⟨src,source,center,width,frequency,keep,carried,bought⟩

theorem ReachedGaussianPartition.charged_site_sampled_material (order p N : ℕ) (C : ℝ)
    (i : ↥E₀.labels) (a : Fin (R i.val).packet.count)
    (cut : (R i.val).ground.cut=physicalGroundCutoff n) (rate value : ℝ)
    (positive : 0<rate) (early : (R i.val).packet.PolynomialGaussianBounds r rate value)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h₀ : ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h₀) (small:h₀≤1)
    (admitted:E₀.admitsBand R order par x h₀ i a) (w:{t:ℝ//0<t})
    (within:Real.sqrt (h₀^x)≤(w:ℝ)) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (c : Model) (hc : c∈(E₀.equation R i).domain) (jac : ℝ)
    (atoms : OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j : Fin atoms.count) :
    let G := E₀.gaussian R order i
    let Q := powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1
      (physical_band_radius par band).2.1
    let d : {v:ℝ//0<v} := ⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)⟩
    let e := site.chart (owner i.val)
    let K := E₀.chargedGridBody R order par (x:=x) hp i a c
    let U := atoms.positions (E₀.chargedBandPrimary R order p C par band i a d jac c)
    let field := materialAmplitudePrimary ((Q.plan a).family d c)
      (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1
    let magnitude := Real.sqrt (atoms.weight j) *
      Real.sqrt (jac*((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c))
    let base := materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let fee := (2:ℝ)^(N+1)*base*((groundParameterMenu n rate value positive).positionPrice (N+1):ℝ)
    ∃ src : FixedGaussianMaterial site,src.source=owner i.val ∧ src.center=c ∧ src.width=d ∧
      e.symm '' K ⊆ site.window (owner i.val) ∧
      ∃ data : SampledGaussianMaterial e K (field.realPosition (atoms.point j)) (field.imagPosition (atoms.point j))
          (src.extension.phase ∘ (e.symm : Model → M)) ((d:ℝ)^2) N,
        data.center=c ∧ data.spatial=d ∧ data.frequency=src.frequency ∧ ‖data.frequency‖≤value ∧
        (data.profile:ℝ)=fee ∧
        U.realPosition j=magnitude • field.realPosition (atoms.point j) ∧
        U.imagPosition j=magnitude • field.imagPosition (atoms.point j) := by
  intro G Q d e K U field magnitude base fee
  obtain ⟨src,ownerEq,cEq,dEq,_,_,window,data⟩ := E₀.charged_site_sampled_material_with_mark R
    order p N C i a cut rate value positive early par band hp small admitted w within bumps siteSmall c hc jac atoms j
  exact ⟨src,ownerEq,cEq,dEq,window,data⟩

/-- Both physical positions, after both actual square-root weights, have support in the
same closed body. The coordinate halo concerns the actual center of this primary. -/
theorem ReachedGaussianPartition.charged_grid_position_body (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a)
    (c:Model) (hc:c∈(E₀.equation R i).domain) (jac:ℝ)
    (atoms:OriginalAngularAtoms (E₀.gaussian R order i).law₀) (j:Fin atoms.count) :
    let d:=Real.sqrt (h^x)
    let e:=site.chart (owner i.val)
    let B:=E₀.chargedGridBody R order par (x:=x) hh i a c
    let positions:=atoms.positions (E₀.chargedBandPrimary R order p C par band i a d jac c)
    IsClosed (e.symm '' B) ∧ B⊆e.target ∧
      tsupport (positions.realPosition j)⊆e.symm '' B ∧
      tsupport (positions.imagPosition j)⊆e.symm '' B ∧
      e.symm '' B⊆tsupport (E₀.amplitude R i) ∧
      ∀cap:ℝ≥0,(∀y∈tsupport ((E₀.gaussian R order i).menu a).cutoff,∀k:Fin n,|y k|≤cap) →
        ∀z∈B,∀k:Fin n,|(z-c) k|≤d*((cap:ℝ)/h^par.β) := by
  classical
  intro d e B positions
  let G:=E₀.gaussian R order i
  let Q:=powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let P:=Q.plan a
  have positiveWidth:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have good:d∈Ioc 0 P.cap:=⟨positiveWidth,((E₀.admitsBand_iff R order par band hh i a).mp admitted).2⟩
  have active:c∈P.tube.centerWindow:=P.tube.centers (subset_closure hc)
  let material:=P.selected d good c active (atoms.point j)
  let χ:=((G.menu a).cutoff)
  let τ:=h^par.β
  let supportBody:=primaryCutoffBody (fun y=>χ (τ • y)) c ⟨d,positiveWidth⟩
  have radius:Q.radius a d=τ:=((physical_band_radius par band).2.2 h hh).1
  have bodyEq:material.body=supportBody:=by
    change primaryCutoffBody (fun y=>χ (Q.radius a d • y)) c ⟨d,positiveWidth⟩=_
    rw [radius]
  have imageEq:e.symm '' B=(e.symm '' supportBody)∩tsupport (E₀.amplitude R i):=by
    ext q
    constructor
    · rintro ⟨z,⟨hz,cut⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,cut⟩
    · rintro ⟨⟨z,hz,rfl⟩,cut⟩
      exact ⟨z,⟨hz,cut⟩,rfl⟩
  have close:IsClosed (e.symm '' supportBody):=by rw [←bodyEq];exact material.closedBody
  have target:supportBody⊆e.target:=by rw [←bodyEq];exact material.target
  let V:=P.family d c
  have base:tsupport (V.realPosition (atoms.point j))⊆e.symm '' supportBody ∧
      tsupport (V.imagPosition (atoms.point j))⊆e.symm '' supportBody:=by
    rw [show V=FixedGaussianMaterial.family (P.selected d good c active) from P.family_at d good c active,←bodyEq]
    exact ⟨material.real_spec.2.1,material.imag_spec.2.1⟩
  let gain:=jac*((R i.val).packet.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c)
  have re:=paid_cut_position_support (E₀.amplitude R i) (V.realPosition (atoms.point j))
    (Real.sqrt (atoms.weight j)) (Real.sqrt gain)
  have im:=paid_cut_position_support (E₀.amplitude R i) (V.imagPosition (atoms.point j))
    (Real.sqrt (atoms.weight j)) (Real.sqrt gain)
  refine ⟨imageEq.symm ▸ close.inter (isClosed_tsupport _),inter_subset_left.trans target,?_,?_,?_,?_⟩
  · rw [imageEq]
    exact re.trans (inter_subset_inter base.1 Subset.rfl)
  · rw [imageEq]
    exact im.trans (inter_subset_inter base.2 Subset.rfl)
  · rw [imageEq]
    exact inter_subset_right
  · intro cap bounded z hz k
    exact primaryCutoffBody_coordinate_bound _ c ⟨d,positiveWidth⟩
      (scaled_primary_cutoff_radius χ (Real.rpow_pos_of_pos hh _) bounded) z hz.1 k

theorem active_gaussian_grid_count {A Room : Type*} [Fintype Room]
    (S : Finset A) (kept : Finset Room) (room : A → Room) (sheet angle : A → ℕ)
    (index : A → Fin n → ℤ)
    (unique : Injective (fun a => (room a, sheet a, angle a, index a)))
    (rooms sheets angles : ℕ) (size : kept.card ≤ rooms)
    (active : ∀ a ∈ S, room a ∈ kept)
    (hs : ∀ a ∈ S, sheet a < sheets) (ha : ∀ a ∈ S, angle a < angles)
    (coord : Room → Fin n → ℝ) {radius : ℝ} (hr : 0 ≤ radius)
    («near» : ∀ a ∈ S, ∀ k, |coord (room a) k - (index a k : ℝ)| ≤ radius) :
    (S.card : ℝ) ≤ ((rooms * sheets * angles : ℕ) : ℝ) * (2 * radius + 5)^n := by
  classical
  let tag (a : ↥S) : ↥kept × Fin sheets × Fin angles :=
    (⟨room a.val, active a.val a.property⟩, ⟨sheet a.val, hs a.val a.property⟩,
      ⟨angle a.val, ha a.val a.property⟩)
  have inj : Injective (fun a : ↥S => (tag a, index a.val)) := by
    intro a b e
    apply Subtype.ext
    apply unique
    exact Prod.ext (congrArg (fun p => p.1.1.val) e)
      (Prod.ext (congrArg (fun p => p.1.2.1.val) e)
        (Prod.ext (congrArg (fun p => p.1.2.2.val) e) (congrArg Prod.snd e)))
  let J := ↥kept × Fin sheets × Fin angles
  have counted := primary_grid_card_of_real_coordinate_bounds (Finset.univ : Finset ↥S)
    tag (fun a => index a.val) inj (fun a : J => coord a.1.val) hr
    (fun a _ k => «near» a.val a.property k)
  have cap : Fintype.card J ≤ rooms * sheets * angles := by
    simpa [J, Nat.mul_assoc] using Nat.mul_le_mul_right angles (Nat.mul_le_mul_right sheets size)
  rw [Finset.card_univ, Fintype.card_coe] at counted
  exact counted.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity))

private theorem gaussian_grid_register_injective {Room : Type*}
    (sheets angles : Room → ℕ) (sites : Room → Finset (Fin n → ℤ)) :
    let layout := Σ i : Room, Fin (Fintype.card (Fin (sheets i) × ↥(sites i))) × Fin (angles i)
    let dec := fun (i : Room) => (Fintype.equivFin (Fin (sheets i) × ↥(sites i))).symm
    Injective (fun a : layout =>
      (a.1, (dec a.1 a.2.1).1.val, a.2.2.val, -(dec a.1 a.2.1).2.val)) := by
  classical
  intro layout dec
  rintro ⟨i,l,j⟩ ⟨i',l',j'⟩ e
  have eq₁ : i = i' := congrArg Prod.fst e
  subst i'
  have sh : (dec i l).1.val = (dec i l').1.val := congrArg (fun p => p.2.1) e
  have atEq : j.val = j'.val := congrArg (fun p => p.2.2.1) e
  have siteEq : -(dec i l).2.val = -(dec i l').2.val := congrArg (fun p => p.2.2.2) e
  have lEq : l = l' := (dec i).injective
    (Prod.ext (Fin.ext sh) (Subtype.ext (neg_injective siteEq)))
  have jEq : j = j' := Fin.ext atEq
  subst l'
  subst j'
  rfl

theorem ReachedGaussianPartition.charged_grid_active_count [DecidableEq L]
    (order:ℕ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (sheets angles:ℕ)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (U:MixedPhysicalWeight (ℕ⊕ℕ) n M) (room:Fin U.weight.count→↥E₀.labels)
    (pick:∀a:Fin U.weight.count,E₀.chargedGridIndex R (room a) step)
    (angle:Fin U.weight.count→ℕ) (angleBound:∀a,angle a<angles)
    (inj:Injective (fun a:Fin U.weight.count=>(room a,(pick a).1.val,angle a,-(pick a).2.val))) :
    let d:=Real.sqrt (site.amplitude^x)
    let source:=fun a=>owner (room a).val
    let center:=fun a=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let B:=fun a=>E₀.chargedGridBody R order par (x:=x) site.positive
      (room a) (pick a).1 (center a)
    (∀a,let e:=site.chart (source a)
      IsClosed (e.symm '' B a) ∧ B a⊆e.target ∧ tsupport (U.weight.realField a)⊆e.symm '' B a ∧
      tsupport (U.weight.imagField a)⊆e.symm '' B a ∧ e.symm '' B a⊆tsupport (E₀.amplitude R (room a)) ∧
      ∀cap:ℝ≥0,(∀y∈tsupport ((E₀.gaussian R order (room a)).menu (pick a).1).cutoff,∀k:Fin n,|y k|≤cap) →
        ∀z∈B a,∀k:Fin n,|(z-center a) k|≤d*((cap:ℝ)/site.amplitude^par.β)) →
    ∀ o z, ((activeIntegerPacketModes site.chart source B o z).card:ℝ) ≤
      ((physicalMaterialOverlap (n:=n) M L*sheets*angles:ℕ):ℝ) *
        (2*(2*site.amplitude^(-(2:ℝ)*par.β))+5)^n := by
  classical
  intro d source center B body o z
  let idx:=fun a=> -(pick a).2.val
  have tgt (a:Fin U.weight.count): B a ⊆ (site.chart (source a)).target := (body a).2.1
  let point:=(site.chart o).symm z
  let S:=activeIntegerPacketModes site.chart source B o z
  obtain ⟨hw,_,_,_,overlap,supportEq,_⟩:=bumps
  let patch:=fun i:↥E₀.labels=>materialPhysicalBump (site.chart (owner i.val)) (R i.val).center
    (⟨(w:ℝ),hw⟩:{s:ℝ//0<s})
  let kept:Finset ↥E₀.labels:=Finset.univ.filter (fun i=>point∈tsupport (patch i))
  have active (a:Fin U.weight.count)(ha:a∈S):
      point∈(site.chart (source a)).symm '' B a := (Finset.mem_filter.mp ha).2
  have keeps (a:Fin U.weight.count)(ha:a∈S):room a∈kept:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have supportAgree : tsupport (E₀.amplitude R (room a))=tsupport (patch (room a)) :=
      (materialSquareAmplitude_tsupport E₀.amplitudeBase _).trans (supportEq _)
    rw [←supportAgree]
    exact (body a).2.2.2.2.1 (active a ha)
  let h:=site.amplitude
  let radius:ℝ:=2*h^(-(2:ℝ)*par.β)
  let coord (i:↥E₀.labels) : Fin n→ℝ :=
    fun k=>((step:ℝ)⁻¹ • ((site.chart (owner i.val)) point-(0:Model))) k
  have «near» (a:Fin U.weight.count)(ha:a∈S):∀k,|coord (room a) k-(idx a k:ℝ)|≤radius:=by
    obtain ⟨y,hy,back⟩:=active a ha
    have chartEq:(site.chart (source a)) point=y:=by
      rw [←back]
      exact (site.chart (source a)).right_inv (tgt a hy)
    have cut:∀y∈tsupport ((E₀.gaussian R order (room a)).menu (pick a).1).cutoff,
        ∀k:Fin n,|y k|≤(2:ℝ):=by
      intro v hv k
      have inside: v∈Metric.closedBall (0:Model) 2:=(R (room a).val).ground.cutSupport hv
      have close:‖v‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using inside
      exact (PiLp.norm_apply_le v k).trans close
    have scaled : d * (2/h^par.β) = (step:ℝ)*radius := by
      rw [spacing]
      change d*(2/site.amplitude^par.β)=
        (d*site.amplitude^par.β)*(2*site.amplitude^(-(2:ℝ)*par.β))
      rw [show -(2:ℝ)*par.β=(-par.β)+(-par.β) by ring,
        Real.rpow_add site.positive,Real.rpow_neg site.positive.le]
      field_simp [(Real.rpow_pos_of_pos site.positive par.β).ne'] <;> ring
    intro k
    change |((step:ℝ)⁻¹ • ((site.chart (source a)) point-(0:Model))) k-(idx a k:ℝ)|≤radius
    rw [chartEq]
    refine primaryGrid_coordinate_bound (0:Model) y step (idx a) ?_ k
    intro j
    rw [←show center a=nativeGridCenter (0:Model) step (idx a) from physicalLatticeSite_original step _]
    exact ((body a).2.2.2.2.2 (2:ℝ≥0) cut y hy j).trans_eq scaled
  let tags:=physicalMaterialOverlap (n:=n) M L*sheets*angles
  have raw: (S.card:ℝ)≤(tags:ℝ)*(2*radius+5)^n:=
    active_gaussian_grid_count S kept room (fun a=>(pick a).1.val) angle
      idx inj (physicalMaterialOverlap (n:=n) M L) sheets angles (overlap point) keeps
      (fun a _=>(pick a).1.isLt.trans_le (sheetBound _))
      (fun a _=>angleBound a) coord (by dsimp [radius];positivity) «near»
  exact raw

theorem ReachedGaussianPartition.grid_cover_with_data [DecidableEq L]
    (order:ℕ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (sheets angles:ℕ)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (U:MixedPhysicalWeight (ℕ⊕ℕ) n M) (room:Fin U.weight.count→↥E₀.labels)
    (pick:∀a:Fin U.weight.count,E₀.chargedGridIndex R (room a) step)
    (angle:Fin U.weight.count→ℕ) (angleBound:∀a,angle a<angles)
    (inj:Injective (fun a:Fin U.weight.count=>(room a,(pick a).1.val,angle a,-(pick a).2.val)))
    (label:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) :
    let d:=Real.sqrt (site.amplitude^x)
    let source:=fun a=>owner (room a).val
    let center:=fun a=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let B:=fun a=>E₀.chargedGridBody R order par (x:=x) site.positive
      (room a) (pick a).1 (center a)
    let rate:=primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    (∀a,let e:=site.chart (source a)
      IsClosed (e.symm '' B a) ∧ B a⊆e.target ∧ tsupport (U.weight.realField a)⊆e.symm '' B a ∧
      tsupport (U.weight.imagField a)⊆e.symm '' B a ∧ e.symm '' B a⊆tsupport (E₀.amplitude R (room a)) ∧
      ∀cap:ℝ≥0,(∀y∈tsupport ((E₀.gaussian R order (room a)).menu (pick a).1).cutoff,∀k:Fin n,|y k|≤cap) →
        ∀z∈B a,∀k:Fin n,|(z-center a) k|≤d*((cap:ℝ)/site.amplitude^par.β)) →
    ∃cover:MixedPrimaryCover site U,cover.countRate=rate.coefficient ∧ cover.loss=rate.loss*⟨par.β,par.beta_pos.le⟩ ∧
      (∀a,cover.body a⊆(site.chart (cover.source a)).target) ∧ cover.source=source ∧ cover.body=B := by
  classical
  intro d source center B rate body
  have tgt (a:Fin U.weight.count): B a ⊆ (site.chart (source a)).target := (body a).2.1
  let tau:ℝ≥0:=⟨par.β,par.beta_pos.le⟩
  let cov:MixedPrimaryCover site U := {
    source:=source, body:=B, primary:=fun a=>Sum.inl a.val,
    closed:=fun a=>(body a).1, realBody:=fun a=>(body a).2.2.1,
    imagBody:=fun a=>(body a).2.2.2.1, label:=fun a=>Or.inl (label a),
    countRate:=rate.coefficient, loss:=rate.loss*tau, count:=by
      intro o z _
      let S:=activeIntegerPacketModes site.chart source B o z
      let tags:=physicalMaterialOverlap (n:=n) M L*sheets*angles
      have raw := E₀.charged_grid_active_count R order par (x:=x) step spacing w bumps
        sheets angles sheetBound U room pick angle angleBound inj body o z
      have paid:=primaryGridCountRate_pays S tags (2:ℝ≥0) 2 (δ:=site.δ) site.positive small par.beta_pos.le raw
      simpa [ForcingSeedRate.value,tau,NNReal.coe_mul,neg_mul] using paid.bound }
  exact ⟨cov,rfl,rfl,tgt,rfl,rfl⟩

private theorem ReachedGaussianPartition.grid_cover_of_register [DecidableEq L]
    (order:ℕ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (small:site.amplitude≤1) (step:{s:ℝ//0<s}) (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (sheets angles:ℕ)
    (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (U:MixedPhysicalWeight (ℕ⊕ℕ) n M) (room:Fin U.weight.count→↥E₀.labels)
    (pick:∀a:Fin U.weight.count,E₀.chargedGridIndex R (room a) step)
    (angle:Fin U.weight.count→ℕ) (angleBound:∀a,angle a<angles)
    (inj:Injective (fun a:Fin U.weight.count=>(room a,(pick a).1.val,angle a,-(pick a).2.val)))
    (label:∀a,U.label a=Finsupp.single (Sum.inl a.val) 1) :
    let d:=Real.sqrt (site.amplitude^x)
    let source:=fun a=>owner (room a).val
    let center:=fun a=>physicalLatticeSite (step:ℝ) (pick a).2.val
    let B:=fun a=>E₀.chargedGridBody R order par (x:=x) site.positive
      (room a) (pick a).1 (center a)
    let rate:=primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L*sheets*angles) 2 2
    (∀a,let e:=site.chart (source a)
      IsClosed (e.symm '' B a) ∧ B a⊆e.target ∧ tsupport (U.weight.realField a)⊆e.symm '' B a ∧
      tsupport (U.weight.imagField a)⊆e.symm '' B a ∧ e.symm '' B a⊆tsupport (E₀.amplitude R (room a)) ∧
      ∀cap:ℝ≥0,(∀y∈tsupport ((E₀.gaussian R order (room a)).menu (pick a).1).cutoff,∀k:Fin n,|y k|≤cap) →
        ∀z∈B a,∀k:Fin n,|(z-center a) k|≤d*((cap:ℝ)/site.amplitude^par.β)) →
    ∃cover:MixedPrimaryCover site U,cover.countRate=rate.coefficient ∧ cover.loss=rate.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∀a,cover.body a⊆(site.chart (cover.source a)).target := by
  intro d source center B rate specs
  obtain ⟨cover,hc,hl,targets,_,_⟩ := E₀.grid_cover_with_data R order par (x:=x)
    small step spacing w bumps sheets angles sheetBound U room pick angle angleBound inj label specs
  exact ⟨cover,hc,hl,targets⟩

/-- The original fixed angular labels and both signed positions have one actual primary
cover. Only rooms meeting the observation contribute to its count coefficient. -/
theorem ReachedGaussianPartition.charged_grid_primary_cover [DecidableEq L] (order p:ℕ) (C:ℝ)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s})
    (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w)
    (sheets angles:ℕ) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i,(atoms i).count≤angles)
    (waves:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step)) × Fin (atoms i).count)→ℝ) :
    let d:=Real.sqrt (site.amplitude^x)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    let rate:=primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L * sheets * angles) 2 2
    ∃ cover:MixedPrimaryCover site U, cover.countRate=rate.coefficient ∧
      cover.loss=rate.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∀a,cover.body a⊆(site.chart (cover.source a)).target := by
  classical
  intro d prim U rate
  let sites (i:↥E₀.labels):=physicalLatticeSites
    (closedBall (R i.val).center (E₀.width i.val)) (isCompact_closedBall _ _) step
  let Layout:=Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step)) × Fin (atoms i).count
  let enum : Fin U.weight.count ≃ Layout := (Fintype.equivFin Layout).symm
  let room (a:Fin U.weight.count):=(enum a).1
  let dec (i:↥E₀.labels):=(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm
  let pick (a:Fin U.weight.count):=dec (room a) (enum a).2.1
  let angle (a:Fin U.weight.count):=(enum a).2.2
  let idx (a:Fin U.weight.count):= -(pick a).2.val
  let center (a:Fin U.weight.count):=physicalLatticeSite (step:ℝ) (pick a).2.val
  have loc (a:Fin U.weight.count):center a∈(E₀.equation R (room a)).domain:=by
    apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
  let jac:=((step:ℝ)/d)^n
  have body (a:Fin U.weight.count):=
    E₀.charged_grid_position_body R order p C par band site.positive (room a) (pick a).1
      (admitted _ _) (center a) (loc a) jac (atoms (room a)) (angle a)
  have inj : Injective (fun a:Fin U.weight.count=>
      (room a,(pick a).1.val,(angle a).val,idx a)) :=
    (gaussian_grid_register_injective (fun i:↥E₀.labels=>(R i.val).packet.count)
      (fun i=>(atoms i).count) sites).comp enum.injective
  exact E₀.grid_cover_of_register R order par (x:=x) small step spacing w bumps sheets angles sheetBound
    U room pick (fun a=>(angle a).val) (fun a=>(angle a).isLt.trans_le (angleBound _)) inj
    (fun _=>rfl) body

theorem gaussian_site_register_injective {Room : Type*}
    (sheets : Room → ℕ) (sites : Room → Finset (Fin n → ℤ))
    (angles : ∀ i, Fin (Fintype.card (Fin (sheets i) × ↥(sites i))) → ℕ) :
    let layout := Σ j : (Σ i : Room, Fin (Fintype.card (Fin (sheets i) × ↥(sites i)))),
      Fin 1 × Fin (angles j.1 j.2)
    let dec := fun (i : Room) => (Fintype.equivFin (Fin (sheets i) × ↥(sites i))).symm
    Injective (fun a : layout =>
      (a.1.1, (dec a.1.1 a.1.2).1.val, a.2.2.val, -(dec a.1.1 a.1.2).2.val)) := by
  classical
  intro layout dec
  rintro ⟨⟨i,l⟩,u,j⟩ ⟨⟨i',l'⟩,u',j'⟩ e
  have iEq : i = i' := congrArg Prod.fst e
  subst i'
  have sh : (dec i l).1.val = (dec i l').1.val := congrArg (fun p => p.2.1) e
  have atEq : j.val = j'.val := congrArg (fun p => p.2.2.1) e
  have st : -(dec i l).2.val = -(dec i l').2.val := congrArg (fun p => p.2.2.2) e
  have lEq : l=l' := (dec i).injective (Prod.ext (Fin.ext sh) (Subtype.ext (neg_injective st)))
  subst l'
  have jEq : j = j' := Fin.ext atEq
  have uEq : u = u' := Subsingleton.elim _ _
  subst j'
  subst u'
  rfl

/-- The counted support cover when each sheet and spatial site uses its own original positive rule. -/
theorem ReachedGaussianPartition.charged_grid_sitewise_primary_cover [DecidableEq L] (order p:ℕ) (C:ℝ)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s})
    (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w)
    (sheets angles:ℕ) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles)
    (waves:(Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin (atoms j.1 j.2).count)→ℝ) :
    let d:=Real.sqrt (site.amplitude^x)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    let rate:=primaryGridCountRate n (physicalMaterialOverlap (n:=n) M L * sheets * angles) 2 2
    ∃ cover:MixedPrimaryCover site U, cover.countRate=rate.coefficient ∧
      cover.loss=rate.loss*⟨par.β,par.beta_pos.le⟩ ∧
      ∀a,cover.body a⊆(site.chart (cover.source a)).target := by
  classical
  intro d prim U rate
  let sites (i:↥E₀.labels):=physicalLatticeSites
    (closedBall (R i.val).center (E₀.width i.val)) (isCompact_closedBall _ _) step
  let Layout:=Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
  let enum : Fin U.weight.count ≃ Layout := (Fintype.equivFin Layout).symm
  let room (a:Fin U.weight.count):=(enum a).1.1
  let dec (i:↥E₀.labels):=(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm
  let pick (a:Fin U.weight.count):=dec (room a) (enum a).1.2
  let angle (a:Fin U.weight.count):=(enum a).2.2
  let idx (a:Fin U.weight.count):= -(pick a).2.val
  let center (a:Fin U.weight.count):=physicalLatticeSite (step:ℝ) (pick a).2.val
  have loc (a:Fin U.weight.count):center a∈(E₀.equation R (room a)).domain:=by
    apply ((E₀.buffer (room a).val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp (pick a).2.property
  let jac:=((step:ℝ)/d)^n
  have body (a:Fin U.weight.count):=
    E₀.charged_grid_position_body R order p C par band site.positive (room a) (pick a).1
      (admitted _ _) (center a) (loc a) jac (atoms (room a) (enum a).1.2) (angle a)
  have inj : Injective (fun a:Fin U.weight.count=>
      (room a,(pick a).1.val,(angle a).val,idx a)) :=
    (gaussian_site_register_injective (fun i:↥E₀.labels=>(R i.val).packet.count)
      sites (fun i l=>(atoms i l).count)).comp enum.injective
  exact E₀.grid_cover_of_register R order par (x:=x) small step spacing w bumps sheets angles sheetBound
    U room pick (fun a=>(angle a).val) (fun a=>(angle a).isLt.trans_le (angleBound _ _)) inj
    (fun _=>rfl) body

/-- The true spatial register pays both count hypotheses of the sampled velocity
window with the seed used by the preliminary parameter election. This works for
each band at the original value of beta. -/
theorem ReachedGaussianPartition.charged_sitewise_spatial_seed_cover [DecidableEq L] (order p:ℕ) (C:ℝ)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (small:site.amplitude≤1) (step:{s:ℝ//0<s})
    (spacing:(step:ℝ)=Real.sqrt (site.amplitude^x)*site.amplitude^par.β)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w)
    (sheets angles:ℕ) (sheetBound:∀i:↥E₀.labels,(R i.val).packet.count≤sheets)
    (admitted:∀i a,E₀.admitsBand R order par x site.amplitude i a)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (angleBound:∀i l,(atoms i l).count≤angles)
    (costs:NativeGridSeedCosts) (m:ℕ) (mass intensity shape frequency:ℝ≥0)
    (waves:(Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin (atoms j.1 j.2).count)→ℝ) :
    let d:=Real.sqrt (site.amplitude^x)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    let raw := spatialMomentGaussianSeedCosts costs site.atlas ⟨site.window,site.closed,site.inside⟩
      stage m (physicalMaterialOverlap (n:=n) M L*sheets) angles mass intensity shape frequency
    ∃ cover:MixedPrimaryCover site U, cover.countRate=raw.primaryCount.coefficient ∧
      cover.loss=raw.primaryCount.loss*⟨par.β,par.beta_pos.le⟩ ∧
      (cover.loss:ℝ)≤(raw.primaryCount.loss:ℝ)*(par.β+par.η) ∧
      ∀a,cover.body a⊆(site.chart (cover.source a)).target := by
  intro d prim U raw
  obtain ⟨cover,hc,hl,body⟩ := E₀.charged_grid_sitewise_primary_cover R order p C par band
    small step spacing w bumps sheets angles sheetBound admitted atoms angleBound waves
  change cover.countRate=raw.primaryCount.coefficient at hc
  change cover.loss=raw.primaryCount.loss*⟨par.β,par.beta_pos.le⟩ at hl
  refine ⟨cover,hc,hl,?_,body⟩
  rw [hl,NNReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right par.eta_pos.le) raw.primaryCount.loss.property

/-- Extend the phases of the selected physical letters, preserving the supplied
phases on every unused label. -/
def chargedPhaseRegister {k:ℕ} (src : Fin k → FixedGaussianMaterial site)
    (other : (ℕ⊕ℕ)→M→ℝ) : (ℕ⊕ℕ)→M→ℝ
  | .inl j => if h:j<k then (src ⟨j,h⟩).extension.phase else other (.inl j)
  | .inr j => other (.inr j)

def chargedWaveRegister (k:ℕ) (d:ℝ) (other:(ℕ⊕ℕ)→ℝ) : (ℕ⊕ℕ)→ℝ
  | .inl j => if j<k then d^2 else other (.inl j)
  | .inr j => other (.inr j)

/-- Physical source, center and covector of the elected node at each lattice letter. -/
def ReachedGaussianPartition.chargedGridPhaseData (order : ℕ) (step:{t:ℝ//0<t}) (d:ℝ)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    let layout := Σq:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms q.1 q.2).count
    Fin (Fintype.card layout)→L × Model × StrongDual ℝ Model := by
  intro layout k
  let node := (Fintype.equivFin layout).symm k
  let i := node.1.1
  let l := node.1.2
  let pick := (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
  let center := physicalLatticeSite (step:ℝ) pick.2.val
  let θ := (atoms i l).point node.2.2
  exact ⟨owner i.val,center,(((E₀.gaussian R order i).menu pick.1).mark θ (d,center)).frequency⟩

def ChargedPhaseLayout {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} {layoutSite:MixedPhysicalSite (ℕ⊕ℕ) L n M}
    (cover:MixedPrimaryCover layoutSite U) (src:Fin U.weight.count→FixedGaussianMaterial site)
    (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) : Prop :=
  ∀a, cover.source a=(geometry a).1 ∧ (src a).source=cover.source a ∧
    (src a).center=(geometry a).2.1 ∧ (src a).frequency=(geometry a).2.2 ∧
    cover.body a⊆(src a).body

def ReachedGaussianPartition.chargedGridRoom (order:ℕ) (step:{t:ℝ//0<t})
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀) :
    let layout:=Σq:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms q.1 q.2).count
    Fin (Fintype.card layout)→↥E₀.labels := by
  intro layout k
  exact ((Fintype.equivFin layout).symm k).1.1

def ReachedGaussianPartition.ChargedBufferedLayout
    {U:MixedPhysicalWeight (ℕ⊕ℕ) n M} {layoutSite:MixedPhysicalSite (ℕ⊕ℕ) L n M}
    (cover:MixedPrimaryCover layoutSite U) (src:Fin U.weight.count→FixedGaussianMaterial site)
    (geometry:Fin U.weight.count→L×Model×StrongDual ℝ Model) (room:Fin U.weight.count→↥E₀.labels) : Prop :=
  ChargedPhaseLayout cover src geometry ∧ ∀a,(src a).source=owner (room a).val ∧
    (src a).body=Metric.closedBall (R (room a).val).center (E₀.width (room a).val) ∧
    (src a).chart.symm '' cover.body a⊆tsupport (E₀.amplitude R (room a))

section ChargedPhaseObservation

variable {U : MixedPhysicalWeight (ℕ⊕ℕ) n M} {layoutSite : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    {cover : MixedPrimaryCover layoutSite U} {src : Fin U.weight.count → FixedGaussianMaterial site}
    {geometry : Fin U.weight.count → L × (CriticalEmbedding.E n) × StrongDual ℝ (CriticalEmbedding.E n)}

theorem ChargedPhaseLayout.observer_germ (layout : ChargedPhaseLayout cover src geometry)
    (other : (ℕ⊕ℕ)→M→ℝ) (a : Fin U.weight.count) (ob : OpenPartialHomeomorph M Model)
    {z : Model} (hz : z∈ob.target)
    (active : ob.symm z ∈ (site.chart (cover.source a)).symm '' cover.body a) :
    chargedPhaseRegister src other (.inl a.val) ∘ (ob.symm:Model→M) =ᶠ[𝓝 z]
      fun w => (geometry a).2.2 ((site.chart (cover.source a)) (ob.symm w) - (geometry a).2.1) := by
  obtain ⟨_,matched,center,frequency,inside⟩ := layout a
  obtain ⟨p,hp,back⟩ := active
  have source : (src a).chart.symm p=ob.symm z := by
    simpa only [FixedGaussianMaterial.chart,matched] using back
  have domain := (src a).target (inside hp)
  have hit : ob.symm z ∈ (src a).chart.source := source ▸ (src a).chart.map_target domain
  have body : (src a).chart (ob.symm z)∈(src a).body := by
    rw [←source,(src a).chart.right_inv domain]
    exact inside hp
  have germ := ((src a).extension.observed_germ ob hz hit body).symm
  change (src a).extension.phase ∘ (ob.symm:Model→M) =ᶠ[𝓝 z]
    (fun w => (src a).frequency ((src a).chart (ob.symm w) - (src a).center)) at germ
  simpa only [chargedPhaseRegister,dif_pos a.isLt,FixedGaussianMaterial.chart,matched,center,frequency] using germ

theorem ChargedPhaseLayout.observer_jets (layout : ChargedPhaseLayout cover src geometry)
    (other : (ℕ⊕ℕ)→M→ℝ) (a : Fin U.weight.count) (ob : OpenPartialHomeomorph M Model)
    {z : Model} (hz : z∈ob.target)
    (active : ob.symm z ∈ (site.chart (cover.source a)).symm '' cover.body a) (k : ℕ) :
    iteratedFDeriv ℝ k (chargedPhaseRegister src other (.inl a.val) ∘ (ob.symm:Model→M)) z =
      iteratedFDeriv ℝ k (fun w => (geometry a).2.2 ((site.chart (cover.source a)) (ob.symm w) - (geometry a).2.1)) z :=
  ((layout.observer_germ other a ob hz active).iteratedFDeriv ℝ k).eq_of_nhds

theorem ChargedPhaseLayout.observer_covector (layout : ChargedPhaseLayout cover src geometry)
    (other : (ℕ⊕ℕ)→M→ℝ) (a : Fin U.weight.count) (o : L)
    {z : Model} (hz : z∈(site.chart o).target)
    (active : (site.chart o).symm z ∈ (site.chart (cover.source a)).symm '' cover.body a) :
    let ob := site.chart o
    let e := site.chart (cover.source a)
    fderiv ℝ (chargedPhaseRegister src other (.inl a.val) ∘ (ob.symm:Model→M)) z =
      (geometry a).2.2.comp (fderiv ℝ ((e:M→Model) ∘ (ob.symm:Model→M)) z) := by
  intro ob e
  obtain ⟨_,matched,_,_,inside⟩ := layout a
  have hit : ob.symm z∈e.source := by
    obtain ⟨p,hp,back⟩ := active
    have target : p∈e.target := by
      simpa only [e,FixedGaussianMaterial.chart,matched] using (src a).target (inside hp)
    exact back ▸ e.map_target target
  let φ := (e:M→Model) ∘ (ob.symm:Model→M)
  let Ω := ob.target ∩ (ob.symm:Model→M) ⁻¹' e.source
  have smooth : ContDiffOn ℝ ∞ φ Ω := maximalTransition_contDiffOn
    (original_mixed_chart_maximal (site:=site) (cover.source a)) (original_mixed_chart_maximal (site:=site) o)
  have openΩ : IsOpen Ω := ob.isOpen_inter_preimage_symm e.open_source
  have diff := (smooth.contDiffAt (openΩ.mem_nhds ⟨hz,hit⟩)).differentiableAt (by simp)
  refine (layout.observer_germ other a ob hz active).fderiv_eq.trans ?_
  exact (((geometry a).2.2).hasFDerivAt.comp z (diff.hasFDerivAt.sub_const (geometry a).2.1)).fderiv

/-- Read the selected node in its measured chart. The other register entries keep
their previously installed scalar on this observer. -/
def chargedObservedPhase {k : ℕ} (charts : L → OpenPartialHomeomorph M Model)
    (geometry : Fin k → L × Model × StrongDual ℝ Model) (other : (ℕ⊕ℕ)→M→ℝ)
    (ob : OpenPartialHomeomorph M Model) : (ℕ⊕ℕ)→Model→ℝ
  | .inl j => if h:j<k then
      fun z => (geometry ⟨j,h⟩).2.2 ((charts (geometry ⟨j,h⟩).1) (ob.symm z) - (geometry ⟨j,h⟩).2.1)
    else other (.inl j) ∘ (ob.symm:Model→M)
  | .inr j => other (.inr j) ∘ (ob.symm:Model→M)

def chargedObservedFrequency {k : ℕ} (charts : L → OpenPartialHomeomorph M Model)
    (geometry : Fin k → L × Model × StrongDual ℝ Model) (other : (ℕ⊕ℕ)→M→ℝ)
    (ob : OpenPartialHomeomorph M Model) (z : Model) : (ℕ⊕ℕ)→StrongDual ℝ Model
  | .inl j => if h:j<k then (geometry ⟨j,h⟩).2.2.comp
      (fderiv ℝ (((charts (geometry ⟨j,h⟩).1):M→Model) ∘ (ob.symm:Model→M)) z)
    else fderiv ℝ (other (.inl j) ∘ (ob.symm:Model→M)) z
  | .inr j => fderiv ℝ (other (.inr j) ∘ (ob.symm:Model→M)) z

/-- Both the complex carrier and the rescaled covector used by the physical inverse
come from the same selected node for every primary letter in the actual integer word. -/
theorem ChargedPhaseLayout.material_word {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {q₁ : ℕ} (layout : ChargedPhaseLayout cover src geometry)
    (other : (ℕ⊕ℕ)→M→ℝ) (later : (ℕ⊕ℕ)→ℝ) (d : ℝ) (o : L) (m : (ℕ⊕ℕ)→₀ℤ)
    {z : Model} (hz : z∈(site.chart o).target)
    (active : ∀a:Fin U.weight.count, Sum.inl a.val∈m.support →
      (site.chart o).symm z ∈ (site.chart (cover.source a)).symm '' cover.body a) :
    let ob := site.chart o
    let wave := chargedWaveRegister U.weight.count d later
    let installed := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let ψ := chargedObservedPhase site.chart geometry other ob
    let ξ := chargedObservedFrequency site.chart geometry other ob z
    ∀(patch:MaterialWordPatch installed tensor o F₁ q₁) (O:Set Model) (w:ℝ),
      let word := patch.cell m O
      (word.carrier =ᶠ[𝓝 z] materialIntegerPhase m ψ wave) ∧
      (∀k:ℕ,iteratedFDeriv ℝ k word.carrier z =
        iteratedFDeriv ℝ k (materialIntegerPhase m ψ wave) z) ∧
      word.xi w z=∑l∈m.support, ((m l:ℝ)*(w/wave l)) • ξ l := by
  classical
  intro ob wave installed ψ ξ patch O w word
  have letter (l:ℕ⊕ℕ) (mem:l∈m.support) :
      (installed.phase o l =ᶠ[𝓝 z] ψ l) ∧ fderiv ℝ (installed.phase o l) z=ξ l := by
    cases l with
    | inl j =>
        by_cases hj:j<U.weight.count
        · let a : Fin U.weight.count := ⟨j,hj⟩
          have source := (layout a).1
          have live := active a mem
          have germ := layout.observer_germ other a ob hz live
          have deriv := layout.observer_covector other a o hz live
          constructor
          · change chargedPhaseRegister src other (.inl j) ∘ (ob.symm:Model→M) =ᶠ[𝓝 z]
              chargedObservedPhase site.chart geometry other ob (.inl j)
            simpa only [chargedObservedPhase,dif_pos hj,source] using germ
          · change fderiv ℝ (chargedPhaseRegister src other (.inl j) ∘ (ob.symm:Model→M)) z =
              chargedObservedFrequency site.chart geometry other ob z (.inl j)
            simpa only [chargedObservedFrequency,dif_pos hj,source] using deriv
        · change (chargedPhaseRegister src other (.inl j) ∘ (ob.symm:Model→M) =ᶠ[𝓝 z]
              chargedObservedPhase site.chart geometry other ob (.inl j)) ∧
            fderiv ℝ (chargedPhaseRegister src other (.inl j) ∘ (ob.symm:Model→M)) z =
              chargedObservedFrequency site.chart geometry other ob z (.inl j)
          constructor
          · simpa only [chargedPhaseRegister,chargedObservedPhase,dif_neg hj] using
              (Filter.EventuallyEq.rfl : (other (.inl j) ∘ (ob.symm:Model→M)) =ᶠ[𝓝 z] _)
          · simp only [chargedPhaseRegister,chargedObservedFrequency,dif_neg hj]
    | inr j => exact ⟨Filter.EventuallyEq.rfl,rfl⟩
  have same := materialIntegerPhase_germ_of_local_phases m (installed.phase o) ψ wave
    (fun l hl => (letter l hl).1)
  refine ⟨same,fun k => (same.iteratedFDeriv ℝ k).eq_of_nhds,?_⟩
  change (∑l∈m.support, ((m l:ℝ)*(w/wave l)) • fderiv ℝ (installed.phase o l) z) = _
  exact Finset.sum_congr rfl fun l hl => congrArg (fun a : StrongDual ℝ Model =>
    ((m l:ℝ)*(w/wave l)) • a) (letter l hl).2

/-- Every named primary in an admissible integer word comes from its own physical
body at the observer point. The bound is the original integer multiplicity bound. -/
theorem charged_primary_word_support {U : MixedPhysicalWeight (ℕ⊕ℕ) n M}
    {layoutSite : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    (cover : MixedPrimaryCover layoutSite U) (chart : L→OpenPartialHomeomorph M Model)
    (o : L) (z : Model) (degree : ℕ) (m : (ℕ⊕ℕ)→₀ℤ)
    (word : m∈integerPrimaryWords (integerObservedPrimaries chart cover.source cover.body
      (fun a=>Sum.inl a.val) o z) degree) :
    (∀a:Fin U.weight.count, Sum.inl a.val∈m.support →
      (chart o).symm z∈(chart (cover.source a)).symm '' cover.body a) ∧
    (∑l∈m.support, |(m l:ℝ)|)≤(degree:ℝ) := by
  classical
  obtain ⟨inside,mass⟩ := integerPrimaryWords_support_mass word
  refine ⟨?_,mass⟩
  intro a ha
  obtain ⟨b,hb,eqn⟩ := Finset.mem_image.mp (inside ha)
  have eqv : b=a := Fin.ext (Sum.inl.inj eqn)
  subst b
  exact (Finset.mem_filter.mp hb).2

/-- The oriented label of any localized physical forcing carries the same letters
and total integer order, including the second and third feedback tables. -/
theorem charged_patch_word_support {U : MixedPhysicalWeight (ℕ⊕ℕ) n M}
    {layoutSite : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    (cover : MixedPrimaryCover layoutSite U) (chart : L→OpenPartialHomeomorph M Model)
    (o : L) (z : Model) (degree : ℕ) (O : Set Model)
    (f : Model→(((ℕ⊕ℕ)→₀ℤ)→₀ℝ) × (((ℕ⊕ℕ)→₀ℤ)→₀ℝ)) (m : (ℕ⊕ℕ)→₀ℤ)
    (seen : m∈integerPatchActive (integerObservedPrimaries chart cover.source cover.body
      (fun a=>Sum.inl a.val) o z) degree O f) :
    (∀a:Fin U.weight.count, Sum.inl a.val∈m.support →
      (chart o).symm z∈(chart (cover.source a)).symm '' cover.body a) ∧
    (∑l∈m.support, |(m l:ℝ)|)≤(degree:ℝ) :=
  charged_primary_word_support cover chart o z degree m (integerPatchActive_subset _ _ _ _ seen)

/-- The first folded physical table already enforces the simultaneous source bodies
of every primary in either nonzero sign of its actual row. -/
theorem charged_first_gram_word_support {U : MixedPhysicalWeight (ℕ⊕ℕ) n M}
    {layoutSite : MixedPhysicalSite (ℕ⊕ℕ) L n M}
    (cover : MixedPrimaryCover layoutSite U)
    (named : ∀a,U.label a=Finsupp.single (Sum.inl a.val) 1)
    (o : L) (z u v : Model) (m : (ℕ⊕ℕ)→₀ℤ) :
    let ob := layoutSite.chart o
    let prim := U.carriers (layoutSite.phase o) (layoutSite.wavelength o)
    let f := -(physicalGramCoefficients prim prim ob z u v)
    (f.1 m+f.1 (-m)≠0 ∨ f.2 m-f.2 (-m)≠0) →
      (∀a:Fin U.weight.count, Sum.inl a.val∈m.support →
        ob.symm z∈(layoutSite.chart (cover.source a)).symm '' cover.body a) ∧
      (∑l∈m.support, |(m l:ℝ)|)≤2 := by
  classical
  intro ob prim f seen
  let P : Finset (ℕ⊕ℕ) := integerObservedPrimaries layoutSite.chart cover.source cover.body (fun a=>Sum.inl a.val) o z
  have letter (a:Fin U.weight.count) : prim.label a=Finsupp.single (Sum.inl a.val) 1 ∨
      prim.label a=Finsupp.single (Sum.inl a.val) (-1) := Or.inl (named a)
  have atPoint (t:Model) : IntegerVelocityWordsAt prim P 1 ob z t :=
    integerPrimaryVelocity_of_placements prim layoutSite.chart cover.source cover.body
      (fun a=>Sum.inl a.val) o z t cover.realBody cover.imagBody letter
  have onTable : IntegerTableOn P 2 f :=
    (physicalGram_integerTableOn prim prim P 1 1 ob z u v (atPoint u) (atPoint v)).neg
  have member : m∈integerPrimaryWords P 2 := by
    by_contra hm
    have minus : -m∉integerPrimaryWords P 2 := fun h => hm (by simpa only [neg_neg] using integerPrimaryWords_neg h)
    obtain ⟨c,s⟩ := onTable m hm
    obtain ⟨nc,ns⟩ := onTable (-m) minus
    rcases seen with h | h <;> simp [c,s,nc,ns] at h
  simpa only [Nat.cast_ofNat] using charged_primary_word_support cover layoutSite.chart o z 2 m member

theorem ReachedGaussianPartition.chargedGridPhaseData_norm (order : ℕ) (step:{t:ℝ//0<t}) (d:ℝ)
    (atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (E₀.gaussian R order i).law₀)
    (rate value:ℝ) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) :
    ∀a,‖(E₀.chargedGridPhaseData R order step d atoms a).2.2‖≤value := by
  intro a
  let layout:=Σj:(Σi:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))),Fin 1 × Fin (atoms j.1 j.2).count
  let node := (Fintype.equivFin layout).symm a
  let i:=node.1.1
  let pick:=(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm node.1.2
  let c:=physicalLatticeSite (step:ℝ) pick.2.val
  let θ:=(atoms i node.1.2).point node.2.2
  have inDomain : c∈(E₀.equation R i).domain := by
    apply ((E₀.buffer i.val).2.trans inter_subset_left)
    exact (mem_physicalLatticeSites _ (isCompact_closedBall _ _) step _).mp pick.2.property
  have receipt := (R i.val).gaussian_mark_bounds (materialChartPart (site.chart (owner i.val)) (E₀.part i))
    (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order rate value (early i) pick.1 θ ⟨c,inDomain⟩ d
  change ‖(((E₀.gaussian R order i).menu pick.1).mark θ (d,c)).frequency‖≤value
  exact (le_max_left _ _).trans receipt.2

/-- At a live letter the early atlas transition fee bounds every positive spatial
derivative of its original phase on the observation body. -/
theorem ChargedPhaseLayout.phase_price_of_source_body (layout : ChargedPhaseLayout cover src geometry)
    (other : (ℕ⊕ℕ)→M→ℝ) (a : Fin U.weight.count) (o : L) (z : Model)
    (observed : z∈site.obs o)
    (active : (site.chart o).symm z∈(src a).chart.symm '' (src a).body)
    (N : ℕ) :
    let ob:=site.chart o
    let ξ:=(geometry a).2.2
    let T:=site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let phase:=chargedPhaseRegister src other (.inl a.val) ∘ (ob.symm:Model→M)
    ContDiffAt ℝ ∞ phase z ∧ ∀k,1≤k→k≤N+1→‖iteratedFDeriv ℝ k phase z‖≤‖ξ‖*T^k := by
  intro ob ξ T phase
  have target:z∈ob.target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ observed
  obtain ⟨_,matched,center,frequency,_⟩:=layout a
  let e:=site.chart (cover.source a)
  let g:Model→Model:=(e:M→Model) ∘ (ob.symm:Model→M)
  obtain ⟨p,hp,back⟩:=active
  have inBody : (src a).chart.symm p=ob.symm z:=by
    simpa only [FixedGaussianMaterial.chart,matched] using back
  have recorded : (src a).chart.symm p ∈ site.window (src a).source :=
    (src a).window (Set.mem_image_of_mem _ hp)
  have here : ob.symm z∈site.window (cover.source a):=by simpa only [inBody,matched] using recorded
  have srcTarget : p∈e.target:=by
    simpa only [FixedGaussianMaterial.chart,matched,e] using (src a).target hp
  have good : ob.symm z∈e.source:=by
    rw [←inBody]
    simpa only [FixedGaussianMaterial.chart,matched,e] using (e.map_target srcTarget)
  have smooth : ContDiffAt ℝ ∞ g z :=
    (maximalTransition_contDiffOn (original_mixed_chart_maximal (site:=site) (cover.source a))
      (original_mixed_chart_maximal (site:=site) o)).contDiffAt
        ((ob.isOpen_inter_preimage_symm e.open_source).mem_nhds ⟨target,good⟩)
  let c:=(geometry a).2.1
  let F := ((ξ:Model→ℝ) ∘ g) - (fun _ : Model => ξ c)
  have materialSource:ob.symm z∈(src a).chart.source :=by
    simpa only [FixedGaussianMaterial.chart,matched,e] using good
  have materialBody:(src a).chart (ob.symm z)∈(src a).body :=by
    rw [←inBody,(src a).chart.right_inv ((src a).target hp)]
    exact hp
  have localPhase:=((src a).extension.observed_germ ob target materialSource materialBody).symm
  change (src a).extension.phase ∘ (ob.symm:Model→M) =ᶠ[𝓝 z]
    (fun y=>(src a).frequency ((src a).chart (ob.symm y)-(src a).center)) at localPhase
  have germ : phase =ᶠ[𝓝 z] F := by
    simpa only [phase,chargedPhaseRegister,dif_pos a.isLt,FixedGaussianMaterial.chart,matched,
      frequency,center,F,g,e,ξ,c,Function.comp_apply,Pi.sub_apply,map_sub] using localPhase
  have linear : ContDiffAt ℝ ∞ ((ξ:Model→ℝ) ∘ g) z := ξ.contDiff.contDiffAt.comp z smooth
  refine ⟨(linear.sub contDiffAt_const).congr_of_eventuallyEq germ,?_⟩
  intro k one enough
  have linK : ContDiffAt ℝ k ((ξ:Model→ℝ) ∘ g) z := linear.of_le (by simp)
  have jet : iteratedFDeriv ℝ k F z=ξ.compContinuousMultilinearMap (iteratedFDeriv ℝ k g z) := by
    rw [show F=((ξ:Model→ℝ) ∘ g) - (fun _ : Model => ξ c) from rfl,
      iteratedFDeriv_sub_apply linK contDiffAt_const,iteratedFDeriv_const_of_ne (by omega : k≠0) (ξ c),
      Pi.zero_apply,sub_zero,ξ.iteratedFDeriv_comp_left smooth (by simp)]
  have chart := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds,jet]
  exact (ξ.norm_compContinuousMultilinearMap_le _).trans (mul_le_mul_of_nonneg_left
    (chart.2 site.center site.scale site.smallScale (cover.source a) o z observed here k one (by omega)) (norm_nonneg ξ))

/-- At a live letter the early atlas transition fee bounds every positive spatial
derivative of its original phase on the observation body. -/
theorem ChargedPhaseLayout.phase_price (layout : ChargedPhaseLayout cover src geometry)
    (other : (ℕ⊕ℕ)→M→ℝ) (a : Fin U.weight.count) (o : L) (z : Model)
    (observed : z∈site.obs o)
    (active : (site.chart o).symm z∈(site.chart (cover.source a)).symm '' cover.body a)
    (N : ℕ) :
    let ob:=site.chart o
    let ξ:=(geometry a).2.2
    let T:=site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let phase:=chargedPhaseRegister src other (.inl a.val) ∘ (ob.symm:Model→M)
    ContDiffAt ℝ ∞ phase z ∧ ∀k,1≤k→k≤N+1→‖iteratedFDeriv ℝ k phase z‖≤‖ξ‖*T^k := by
  refine layout.phase_price_of_source_body other a o z observed ?_ N
  obtain ⟨p,hp,back⟩:=active
  refine ⟨p,(layout a).2.2.2.2 hp,?_⟩
  simpa only [FixedGaussianMaterial.chart,(layout a).2.1] using back

/-- The two phase prices in the material inverse use the actual sampled frequency cap
and the prepaid atlas overlap. The determinant floor is compared with the receiver width. -/
theorem ChargedPhaseLayout.word_phase_prices (layout : ChargedPhaseLayout cover src geometry)
    (other : (ℕ⊕ℕ)→M→ℝ) (later : (ℕ⊕ℕ)→ℝ) (d:ℝ) (o:L) {z:Model}
    (observed:z∈site.obs o) (m:(ℕ⊕ℕ)→₀ℤ) (degree N:ℕ)
    (admissible:m∈integerPrimaryWords (integerObservedPrimaries site.chart cover.source cover.body
      (fun a=>Sum.inl a.val) o z) degree) (value:ℝ) (bounded:∀a,‖(geometry a).2.2‖≤value)
    (ell Δ:ℝ) (positive:0≤ell) (small:ell≤1) (buffer:ell≤Δ) :
    let T:=site.atlas.integerPacketTransitionCost site.window site.closed site.inside N
    let installed:=site.withMaterialPhases (chargedPhaseRegister src other) (chargedWaveRegister U.weight.count d later)
    ∀l∈m.support, ContDiffAt ℝ ∞ (installed.phase o l) z ∧
      ‖fderiv ℝ (installed.phase o l) z‖≤value*T ∧
      ∀k,1≤k→k≤N→ell^k*‖iteratedFDeriv ℝ (k+1) (installed.phase o l) z‖≤(value*T^(N+1))*Δ := by
  classical
  intro T installed l hl
  have inRegister:=(integerPrimaryWords_support_mass admissible).1 hl
  obtain ⟨a,ha,eqn⟩:=Finset.mem_image.mp inRegister
  subst l
  have p:=layout.phase_price other a o z observed (Finset.mem_filter.mp ha).2 N
  have chart:=site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside N
  have oneT:1≤T:=chart.1
  have T₀:0≤T:=zero_le_one.trans oneT
  have v₀:0≤value:=(norm_nonneg _).trans (bounded a)
  have first:=p.2 1 le_rfl (by omega)
  rw [norm_iteratedFDeriv_one,pow_one] at first
  refine ⟨p.1,first.trans (mul_le_mul_of_nonneg_right (bounded a) T₀),?_⟩
  intro k one enough
  have row:=p.2 (k+1) (by omega) (by omega)
  have amount : ell^k≤Δ :=
    (by simpa only [pow_one] using pow_le_pow_of_le_one positive small one : ell^k≤ell).trans buffer
  have cap : ‖iteratedFDeriv ℝ (k+1) (installed.phase o (.inl a.val)) z‖≤value*T^(N+1) :=
    row.trans (mul_le_mul (bounded a) (pow_le_pow_right₀ oneT (by omega)) (pow_nonneg T₀ _) v₀)
  exact (mul_le_mul amount cap (norm_nonneg _) (positive.trans buffer)).trans_eq (mul_comm _ _)

end ChargedPhaseObservation
end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
