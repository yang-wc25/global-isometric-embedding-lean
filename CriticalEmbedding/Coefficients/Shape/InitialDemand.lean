import CriticalEmbedding.Coefficients.Shape.NativeCoefficients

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

/-- The signed density responds linearly to the actual target. Normalizing
a positive history degree therefore normalizes both its price and the
previous target by the same observation length. -/
theorem ReachedGaussianTarget.normalized_sheet_price (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {m₀:ℕ} (slots:Fin m₀≃Fin (R i.val).packet.count) (maxCount:ℕ) (hm:m₀≤maxCount)
    (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (slow targetFee:ℝ) (oneSlow:1≤slow)
    (value:∀z∈(E₀.equation R i).domain,‖(R i.val).packet.templateRaw slots z‖≤M₀)
    (margin:∀z∈(E₀.equation R i).domain,∀a:Fin m₀,∀u:Model,‖u‖=1→
      let p:=(R i.val).packet.templateRaw slots z a
      ∃k,γ≤inner ℝ (p.2.1 (p.1 k)) u)
    (rawPrice:WeightedJetBound J v (E₀.equation R i).domain ((R i.val).packet.templateRaw slots) slow)
    (targetPrice:WeightedJetBound J v (E₀.equation R i).domain (fun z=>(v:ℝ)^j • H₁.chartRead i z) targetFee) :
    let O:=(E₀.equation R i).domain
    let coefficient:=2^J*((J.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n maxCount M₀ γ positive J*slow^J)
    ∀a:Fin (R i.val).packet.count,WeightedJetBound J v O
      (fun z=>(v:ℝ)^j • H₁.densityRead R E₀ order j C i a z)
      (coefficient*max ‖C‖ targetFee) := by
  intro O coefficient a
  let gain:=(v:ℝ)^j
  let lead:=if j=0 then C else 0
  have gp:0<gain:=pow_pos v.property _
  have gs:gain≤1:=pow_le_one₀ v.property.le one
  have non:0≤coefficient:=by
    have nonFee:0≤materialSheetPrice (StrongDual ℝ S) n maxCount M₀ γ positive J:=
      Finset.sum_nonneg (fun k _=>(exists_material_sheet_jet_fee _ _ k _ _ positive J).choose_spec.1.le)
    have nonSlow:=zero_le_one.trans oneSlow
    dsimp only [coefficient]
    positivity
  have target:=unscale_material_source (E₀.equation R i).openDomain _ (H₁.smooth i).contDiffOn v j targetFee targetPrice
  have orig:=H₁.densityRead_paid R E₀ order j C i slots maxCount hm M₀ γ positive J v O
    Subset.rfl slow (targetFee/gain) oneSlow value margin rawPrice target a
  have scaled:=weighted_jet_fixed_scalar (H₁.densityRead R E₀ order j C i a)
    (E₀.equation R i).openDomain (H₁.densityRead_spec R E₀ order j C i a).1.contDiffOn Subset.rfl
    v J orig gain
  have left:‖lead‖≤‖C‖:=by by_cases he:j=0 <;> simp [lead,he]
  have bound:gain*max ‖lead‖ (targetFee/gain)≤max ‖C‖ targetFee:=by
    rw [mul_max_of_nonneg _ _ gp.le,show gain*(targetFee/gain)=targetFee by field_simp [gp.ne']]
    apply max_le _ (le_max_right _ _)
    exact ((mul_le_of_le_one_left (norm_nonneg _) gs).trans left).trans (le_max_left _ _)
  have fee:|gain| * (coefficient*max ‖lead‖ (targetFee/gain))≤coefficient*max ‖C‖ targetFee:=by
    rw [abs_of_pos gp,mul_left_comm]
    exact mul_le_mul_of_nonneg_left bound non
  exact ⟨scaled.1.trans fee,fun l hl z hz=>(scaled.2 l hl z hz).trans fee⟩

/-- Numerical budget for the one actual solved sequence. The two
degree-dependent inputs are the first selected sheet price and the
transported coefficient of unit density. They are independent of the
reached widths and of the number of physical centers. -/
def materialFeedbackPrice (initial mass reader:ℝ) (sheet:ℕ→ℝ)
    (slot:ℕ→ℕ→ℝ) (C:ℝ) (depth:ℕ) : ℕ→ℝ :=
  fun k=>Nat.strongRecOn k (fun index prior=>
    match index with
    | 0=>initial
    | j+1=>reader*∑b:Fin (j+1),
      let l:=(j+1)-(b.val+1)
      let paid:=prior l (by dsimp only [l]; have h:=b.isLt; omega)
      slot (depth-(j+1)) (b.val+1)*(1+mass*(sheet (depth-l)*max ‖C‖ paid)))

theorem materialFeedbackPrice_zero (initial mass reader:ℝ) (sheet:ℕ→ℝ)
    (slot:ℕ→ℕ→ℝ) (C:ℝ) (depth:ℕ) :
    materialFeedbackPrice initial mass reader sheet slot C depth 0=initial:=by
  rw [materialFeedbackPrice,Nat.strongRecOn_eq] <;> rfl

theorem materialFeedbackPrice_succ (initial mass reader:ℝ) (sheet:ℕ→ℝ)
    (slot:ℕ→ℕ→ℝ) (C:ℝ) (depth j:ℕ) :
    let price:=materialFeedbackPrice initial mass reader sheet slot C depth
    price (j+1)=reader*∑b:Fin (j+1),
      let l:=(j+1)-(b.val+1)
      slot (depth-(j+1)) (b.val+1)*(1+mass*(sheet (depth-l)*max ‖C‖ (price l))) := by
  intro price
  rw [show price (j+1)=materialFeedbackPrice initial mass reader sheet slot C depth (j+1) from rfl,
    materialFeedbackPrice,Nat.strongRecOn_eq] <;> rfl


/-- The finite source prices for all solved global targets and all their
actual signed sheet intensities. The derivative order drops by exactly
the consumed width degree. No price here depends on a reached point,
a stem, a choice of active subset, an observation length or a mesh. -/
theorem ReachedGaussianPartition.paid_shared_source_jets (order depth:ℕ) (C initial:ℝ)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (one:(v:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (small:(site.scale:ℝ)≤1) (count:ℕ) (rate value mass joint M₀ γ slow:ℝ)
    (positive:0<rate) (mpos:1≤mass) (hγ:0<γ) (oneSlow:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (number:∀i,m₀ i≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let stages:=E₀.sharedTargets R order C
    let A:=fun k=>(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (k+1)).choose
    let ampFee:=fun k=>materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (k+1)
    let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k*slow^k)
    let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
      nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
    let reader:=‖integerFeedbackStressRead tensor‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
    let price:=materialFeedbackPrice initial mass reader sheet tensorFee C depth
    (∀i,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀(i:↥E₀.labels) z,z∈O i→‖(R i.val).packet.templateRaw (slots i) z‖≤M₀) →
    (∀(i:↥E₀.labels) z,z∈O i→∀a:Fin (m₀ i),∀u:Model,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃q,γ≤inner ℝ (p.2.1 (p.1 q)) u) →
    (∀i,WeightedJetBound depth v (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) K,K⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice depth v K joint) →
    (∀i,WeightedJetBound depth v (O i) ((stages 0).chartRead i) initial) →
    ∀k≤depth,∀i:↥E₀.labels,
      WeightedJetBound (depth-k) v (O i) (fun z=>(v:ℝ)^k • (stages k).chartRead i z) (price k) ∧
      ∀a,WeightedJetBound (depth-k) v (O i)
        (fun z=>(v:ℝ)^k • (stages k).densityRead R E₀ order k C i a z)
        (sheet (depth-k)*max ‖C‖ (price k)) := by
  classical
  intro O stages A ampFee sheet tensorFee reader price angular masses full «hull» ordinary gaussian initialJet
  have size (i:↥E₀.labels):(R i.val).packet.count≤count:=by
    have eq:=Fintype.card_congr (slots i)
    rw [Fintype.card_fin,Fintype.card_fin] at eq
    exact eq.ge.trans (number i)
  have sNon (k:ℕ):0≤sheet k:=by
    have fee:0≤materialSheetPrice (StrongDual ℝ S) n count M₀ γ hγ k:=
      Finset.sum_nonneg (fun b _=>(exists_material_sheet_jet_fee _ _ b _ _ hγ k).choose_spec.1.le)
    have sl:0≤slow:=zero_le_one.trans oneSlow
    dsimp only [sheet]
    positivity
  have getSheet (k:ℕ) (i:↥E₀.labels)
      (source:WeightedJetBound (depth-k) v (O i)
        (fun z=>(v:ℝ)^k • (stages k).chartRead i z) (price k)) :
      ∀a,WeightedJetBound (depth-k) v (O i)
        (fun z=>(v:ℝ)^k • (stages k).densityRead R E₀ order k C i a z)
        (sheet (depth-k)*max ‖C‖ (price k)):=by
    have raw:WeightedJetBound (depth-k) v (O i) ((R i.val).packet.templateRaw (slots i)) slow:=
      ⟨(ordinary i).1,fun l hl=>(ordinary i).2 l (hl.trans (Nat.sub_le _ _))⟩
    exact (stages k).normalized_sheet_price R E₀ order k C i (slots i) count (number i) M₀ γ hγ
      (depth-k) v one slow (price k) oneSlow (full i) («hull» i) raw source
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro admissible i
    have source:WeightedJetBound (depth-k) v (O i)
        (fun z=>(v:ℝ)^k • (stages k).chartRead i z) (price k):=by
      cases k with
      | zero =>
        simpa only [Nat.sub_zero,pow_zero,one_smul,price,materialFeedbackPrice_zero] using initialJet i
      | succ j =>
        let J:=depth-(j+1)
        let prev:=fun b:Fin (j+1)=>(j+1)-(b.val+1)
        let dens:=fun b:Fin (j+1)=>sheet (depth-prev b)*max ‖C‖ (price (prev b))
        have dn (b:Fin (j+1)):0≤dens b:=
          mul_nonneg (sNon _) ((norm_nonneg _).trans (le_max_left _ _))
        have total:J+(j+1)=depth:=Nat.sub_add_cancel admissible
        have earlier (b:Fin (j+1)):prev b<j+1:=by dsimp only [prev]; have h:=b.isLt; omega
        have exactOrder (b:Fin (j+1)):J+(b.val+1)=depth-prev b:=by
          dsimp only [J,prev]
          have h:=b.isLt
          omega
        have lower (b:Fin (j+1)) (l:↥E₀.labels) (a:Fin (R l.val).packet.count):
            WeightedJetBound (J+(b.val+1)) v (O l)
              (fun z=>(v:ℝ)^(prev b) • (stages (prev b)).densityRead R E₀ order (prev b) C l a z) (dens b):=by
          rw [exactOrder]
          exact (ih (prev b) (earlier b) ((earlier b).le.trans admissible) l).2 a
        have g:∀(l:↥E₀.labels) K,K⊆(R l.val).packet.window →
            (R l.val).packet.JointCoefficientPrice (J+(j+1)) v K joint:=by
          simpa only [total] using gaussian
        have actual:=E₀.feedback_from_native_densities R order j J C w v within one bumps small count
          rate value mass joint positive mpos size cut damping dens dn angular masses lower g i
        have priceEq:price (j+1)=reader*∑b:Fin (j+1),tensorFee J (b.val+1)*(1+mass*dens b):=
          materialFeedbackPrice_succ initial mass reader sheet tensorFee C depth j
        rw [priceEq]
        let norm0:=‖integerFeedbackStressRead tensor‖
        let pack:ℝ:=physicalMaterialOverlap (n:=n) M L
        let tcost:=materialTensorPullbackPrice J (A J)
        let base:=fun b:Fin (j+1)=>nativeMaterialCoefficientPrice n count J (b.val+1) (ampFee J)
          mass joint rate value positive
        change WeightedJetBound J v (O i) _ (norm0*(pack*∑b:Fin (j+1),tcost*((1+mass*dens b)*base b))) at actual
        change WeightedJetBound J v (O i) _ ((norm0*pack)*∑b:Fin (j+1),(tcost*base b)*(1+mass*dens b))
        have eqn:(∑b:Fin (j+1),tcost*((1+mass*dens b)*base b))=∑b:Fin (j+1),(tcost*base b)*(1+mass*dens b):=
          Finset.sum_congr rfl (fun b _=>by ring)
        simpa only [eqn,mul_assoc] using actual
    exact ⟨source,getSheet k i source⟩

/-- The two columns of the early price are the actual tensor
and signed density. They depend on the fixed atlas and its original
compact geometry before centers, amplitudes and active labels are chosen. -/
def physicalSolvedSourcePrices {L₀:Type*} [Fintype L₀]
    (base:BufferedScalarAtlas L₀ n M) (geometry:MixedPriceGeometry base)
    (tensor₀:S≃ₗ[ℝ] SymmetricSquare Model) (depth count:ℕ)
    (initial mass joint rate value M₀ γ slow scalar:ℝ) (p:0<rate) (hg:0<γ) :
    ℕ→ℝ×ℝ :=
  let A:=fun k:ℕ=>(compact_material_native_transition_price base.chart base.smoothChart
    geometry.window (fun l=>(geometry.closed l).isCompact) geometry.inside (k+1)).choose
  let price:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n count M₀ γ hg k*slow^k)
  let row:=fun k b=>materialTensorPullbackPrice k (A k)*nativeMaterialCoefficientPrice n count k b
    (materialNativeAmplitudePrice base geometry (k+1)) mass joint rate value p
  let read:=‖integerFeedbackStressRead tensor₀‖*(physicalMaterialOverlap (n:=n) M L₀:ℝ)
  let fee:=materialFeedbackPrice initial mass read price row scalar depth
  fun k=>(fee k,price (depth-k)*max ‖scalar‖ (fee k))

/-- The two width tests needed by the original tensor estimate use
only the stage exponent, flight multiplier and fixed atlas radius. -/
def physicalObserverEntry (stage:ℕ) (b radius:ℝ) : ℝ :=
  min (fixedSourceThreshold (1+b) (blockExponent stage/1024) 1)
      (fixedSourceThreshold 2 (blockExponent stage/2048) radius)

theorem physicalObserverEntry_spec {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (b radius:ℝ) (bn:0≤b) (rp:0<radius) :
    0<physicalObserverEntry stage b radius ∧
    ∀h:ℝ,0<h → h≤1 → h≤physicalObserverEntry stage b radius →
    ∀ incoming e:ℝ,e=blockExponent stage/2048 → h^incoming≤1 →
      physicalFeedbackMargin stage<blockExponent stage/2-incoming-e →
    ((1+b)*h^(blockExponent stage/2-P.β-P.η))/128≤h^incoming*h^e ∧
      2*(h^incoming*h^e)≤radius := by
  have coarse:=blockExponent_pos stage
  have first:=fixedSourceThreshold_spec (by linarith:0≤1+b)
    (div_pos coarse (by norm_num:0<(1024:ℝ))) one_pos
  have second:=fixedSourceThreshold_spec (by norm_num:0≤(2:ℝ))
    (div_pos coarse (by norm_num:0<(2048:ℝ))) rp
  refine ⟨lt_min first.1 second.1,?_⟩
  intro h hp hs reached incoming e exp wi gap
  have cap₁:=first.2.2 h 1 hp (reached.trans (min_le_left _ _)) one_pos le_rfl 1 le_rfl (1+b)
    (by linarith) le_rfl
  have cap₂:=second.2.2 h 1 hp (reached.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl 2
    (by norm_num) le_rfl
  simp only [one_mul,mul_one,pow_one] at cap₁ cap₂
  have non:0≤2*(n:ℝ)*P.β:=mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) P.beta_pos.le
  have det:=P.determinant_loss
  unfold physicalFeedbackMargin at gap det
  have lower:incoming+e+blockExponent stage/1024≤blockExponent stage/2-P.β-P.η:=
    by linarith only [gap,det,non,P.fine_width,coarse]
  have shrink:=Real.rpow_le_rpow_of_exponent_ge hp hs lower
  rw [Real.rpow_add hp,Real.rpow_add hp] at shrink
  have base:0≤h^incoming*h^e:=mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _)
  have pay:(1+b)*h^(blockExponent stage/2-P.β-P.η)≤h^incoming*h^e:=by
    calc
      _≤(1+b)*(h^incoming*h^e*h^(blockExponent stage/1024)):=mul_le_mul_of_nonneg_left shrink (by linarith)
      _=(h^incoming*h^e)*(h^(blockExponent stage/1024)*(1+b)):=by ring
      _≤(h^incoming*h^e)*1:=mul_le_mul_of_nonneg_left cap₁ base
      _=_:=mul_one _
  refine ⟨by linarith only [pay,base],?_⟩
  have bounded:h^incoming*h^e≤h^e:=mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) wi
  exact (mul_le_mul_of_nonneg_left bounded (by norm_num:0≤(2:ℝ))).trans (by
    rw [exp,mul_comm]; exact cap₂)

/-- The common upper bound for every prefix of the signed density polynomial.
The coefficient of order zero is paid separately by the original mean table. -/
def physicalSharedTailPrice (J:ℕ) (fee:ℕ→ℝ×ℝ) : ℝ :=
  1+∑p:Fin (J+1),∑s:Fin p.val,|(fee (s.val+1)).2|

theorem physicalSharedTailPrice_prefix (J:ℕ) (fee:ℕ→ℝ×ℝ) {p:ℕ} (hp:p≤J) :
    1+∑s:Fin p,|(fee (s.val+1)).2|≤physicalSharedTailPrice J fee := by
  let index:Fin (J+1):=⟨p,Nat.lt_succ_of_le hp⟩
  let tails:=fun j:Fin (J+1)=>∑s:Fin j.val,|(fee (s.val+1)).2|
  have nonneg (j:Fin (J+1)):0≤tails j:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  exact add_le_add_left (Finset.single_le_sum (s:=Finset.univ) (f:=tails)
    (fun j _=>nonneg j) (Finset.mem_univ index)) 1

/-- A single amplitude cap for the physical observer and both bandwidths
of every density polynomial of order at most `J`. -/
def physicalSharedDensityEntry {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (flight radius:ℝ) (fee:ℕ→ℝ×ℝ) (J:ℕ) : ℝ :=
  min (physicalObserverEntry stage flight radius)
    (fixedSourceThreshold (128*physicalSharedTailPrice J fee) (P.β+P.η) (min 1 ((1:ℝ)/2)))

theorem physicalSharedDensityEntry_spec {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (flight radius:ℝ) (fee:ℕ→ℝ×ℝ) (J:ℕ) (hf:0≤flight) (hr:0<radius) :
    0<physicalSharedDensityEntry P flight radius fee J ∧
    ∀h:ℝ,0<h→h≤physicalSharedDensityEntry P flight radius fee J →
      h≤physicalObserverEntry stage flight radius ∧
      128*physicalSharedTailPrice J fee*h^(P.β+P.η)≤1/2 := by
  have one:1≤physicalSharedTailPrice J fee:=by
    simpa using physicalSharedTailPrice_prefix J fee (p:=0) (Nat.zero_le _)
  have cap:0≤128*physicalSharedTailPrice J fee:=mul_nonneg (by norm_num) (zero_le_one.trans one)
  have paid:=fixedSourceThreshold_spec cap (add_pos P.beta_pos P.eta_pos)
    (lt_min one_pos (by norm_num:0<(1:ℝ)/2))
  refine ⟨lt_min (physicalObserverEntry_spec P flight radius hf hr).1 paid.1,?_⟩
  intro h hp he
  have spent:=paid.2.2 h 1 hp (he.trans (min_le_right _ _)) one_pos le_rfl 1 le_rfl
    (128*physicalSharedTailPrice J fee) cap le_rfl
  refine ⟨he.trans (min_le_left _ _),?_⟩
  have estimate:h^(P.β+P.η)*(128*physicalSharedTailPrice J fee)≤min 1 ((1:ℝ)/2):=by
    simpa only [one_mul,mul_one,pow_one] using spent
  rw [mul_comm (128*physicalSharedTailPrice J fee)]
  exact estimate.trans (min_le_right _ _)

open GlobalEmbedding.Offline CriticalEmbedding.NewBatch09 in
/-- The smoothing kernel is fixed by the published grade of this stage.
Its tensor price therefore precedes the choice of an installed block. -/
def physicalDemandJetFee {I:Type*} [Fintype I] (base:BufferedScalarAtlas I n M) (stage J:ℕ) : ℝ :=
  (exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ) base
    (Checks.outputGrade (blockExponent stage)) J).choose

open GlobalEmbedding.Offline CriticalEmbedding.NewBatch09 in
theorem physicalDemandJetFee_at_entry {I:Type*} [Fintype I] (base:BufferedScalarAtlas I n M)
    (win:MixedPriceGeometry base) (center:I→Model) (s:{z:ℝ//0<z}) (small:(s:ℝ)≤1)
    (family:ℕ→TransferBlock) (metric₀:Reference.Draft.Metric n M) (F:M→CriticalEmbedding.E (criticalDim n))
    (regular:ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ F)
    (μ:ℝ) (μpos:0<μ) (μsmall:μ≤1) (stage J:ℕ) (P:PhysicalFeedbackParameters n stage)
    (flight:ℝ) (flightNN:0≤flight) (fee:ℕ→ℝ×ℝ) (state:PhysicalIterationState (n:=n) (M:=M))
    (phase:I→(ℕ⊕ℕ)→Model→ℝ) (wave:I→(ℕ⊕ℕ)→ℝ)
    (standard:PhysicalIterationStandard base center s small family metric₀ F ((s:ℝ)*μ) stage state)
    (grade:(family stage).grade=Checks.outputGrade (blockExponent stage))
    (exp:(family stage).ε=blockExponent stage/2048)
    (entry:state.amplitude≤physicalSharedDensityEntry P flight base.radius fee J)
    (v:{t:ℝ//0<t})
    (length:(v:ℝ)=(1+flight)*state.amplitude^(blockExponent stage/2-P.β-P.η)/128) :
    let site:=physicalMixedSite base win center s small (family stage) metric₀ F regular
      μ μpos μsmall stage P.β P.beta_pos.le P.fine_width state phase wave
    ∀i,ForcingJet J v (site.chart i).target (site.obs i)
      (chartTensorField (site.chart i) site.demand.val) (physicalDemandJetFee base stage J) := by
  intro site
  have paid:=(physicalSharedDensityEntry_spec P flight base.radius fee J flightNN base.radius_pos).2
    state.amplitude state.positive entry
  have width:=(physicalObserverEntry_spec P flight base.radius flightNN base.radius_pos).2
    state.amplitude state.positive state.small.le paid.1 state.incomingExponent
    (family stage).ε exp state.width_le_one (standard.feedback_margin exp)
  have law:=(exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
    base (Checks.outputGrade (blockExponent stage)) J).choose_spec.2
  exact law win center s small (family stage) grade metric₀ F regular μ μpos μsmall stage
    P.β P.beta_pos.le P.fine_width state phase wave standard.1 width.2 v (length.trans_le width.1)

/-- The initial reader is the fixed stress-coordinate read of the
actual physical demand on every original selected room. -/
theorem ReachedGaussianPartition.initial_from_physical_demand (order J:ℕ) (C:ℝ)
    (v:{s:ℝ//0<s}) (fee:ℝ)
    (observed:∀i:↥E₀.labels,(E₀.equation R i).domain⊆site.obs (owner i.val))
    (tensorPaid:∀o:L,ForcingJet J v (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) fee) :
    ∀i:↥E₀.labels,WeightedJetBound J v (E₀.equation R i).domain
      ((E₀.sharedTargets R order C 0).chartRead i) (‖integerFeedbackStressRead tensor‖*fee) := by
  intro i
  let O:=(E₀.equation R i).domain
  let read:=integerFeedbackStressRead tensor
  let e:=site.chart (owner i.val)
  let T:=chartTensorField e site.demand.val
  have seen:=tensorPaid (owner i.val)
  have wj:WeightedJetBound J v O T fee:=
    ⟨seen.budget.2.1,fun l hl z hz=>seen.budget.2.2 l hl z (observed i hz)⟩
  have full:=weighted_jet_linear_image read T e.open_target seen.smooth
    (E₀.equation R i).inside v J le_rfl wj
  refine ⟨full.1,?_⟩
  intro l hl z hz
  have same:(E₀.sharedTargets R order C 0).chartRead i=ᶠ[𝓝 z] (read ∘ T):=by
    filter_upwards [(E₀.equation R i).openDomain.mem_nhds hz] with x hx
    rw [(E₀.sharedTargets R order C 0).same i hx,E₀.sharedTargets_zero R order C,
      (E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead]
    change integerFeedbackStressRead (R i.val).normal.stress (T x)=read (T x)
    rw [(R i.val).tensor_eq]
  rw [(same.iteratedFDeriv ℝ l).eq_of_nhds]
  exact full.2 l hl z hz


/-- Both physical bands fit the same prior observation length. The
coarser band costs the factor 128 h^(β+η), with the same early flight
constant and the same spatial bumps as the finer band. -/
theorem physical_band_density_ratio_of_width_le {stage:ℕ} (P:PhysicalFeedbackParameters n stage) (b:ℝ)
    (bnn:0≤b) (h₀:ℝ) (positive:0<h₀) (small:h₀≤1)
    (v:{s:ℝ//0<s}) (width:((1+b)*h₀^(blockExponent stage/2-P.β-P.η))/128≤(v:ℝ))
    {x d:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (dd:d≤Real.sqrt (h₀^x)) :
    d/(v:ℝ)≤128*h₀^(P.β+P.η) := by
  have e:blockExponent stage≤x:=by rcases band with h|h <;> rw [h] <;> linarith only [P.beta_pos]
  have dcoarse:d≤h₀^(blockExponent stage/2):=by
    have eqn:Real.sqrt (h₀^x)=h₀^(x/2):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul positive.le]
      congr 1
      ring
    rw [eqn] at dd
    exact dd.trans (Real.rpow_le_rpow_of_exponent_ge positive small (by linarith only [e]))
  apply (div_le_iff₀ v.property).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left width (by positivity))
  rw [show 128*h₀^(P.β+P.η)*(((1+b)*h₀^(blockExponent stage/2-P.β-P.η))/128)=
      (1+b)*(h₀^(P.β+P.η)*h₀^(blockExponent stage/2-P.β-P.η)) by ring,
    ←Real.rpow_add positive,show P.β+P.η+(blockExponent stage/2-P.β-P.η)=blockExponent stage/2 by ring]
  exact dcoarse.trans (le_mul_of_one_le_left (Real.rpow_nonneg positive.le _) (by linarith))

theorem physical_band_density_ratio {stage:ℕ} (P:PhysicalFeedbackParameters n stage) (b:ℝ)
    (bnn:0≤b) (h₀:ℝ) (positive:0<h₀) (small:h₀≤1)
    (v:{s:ℝ//0<s}) (width:(v:ℝ)=((1+b)*h₀^(blockExponent stage/2-P.β-P.η))/128)
    {x d:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (dd:d≤Real.sqrt (h₀^x)) :
    d/(v:ℝ)≤128*h₀^(P.β+P.η) := by
  exact physical_band_density_ratio_of_width_le P b bnn h₀ positive small v width.ge band dd

/-- Spend the original, fixed amplitude threshold on the solved
positive grades. The zeroth density is read from the very same table
and both band sums retain that same scalar, tuple and ground chart. -/
theorem ReachedGaussianPartition.fixed_positive_density_on_larger_scale (order p stage:ℕ) (C floor:ℝ)
    (fp:0<floor) (P:PhysicalFeedbackParameters n stage) (b:ℝ) (bnn:0≤b)
    (v:{s:ℝ//0<s}) (h₀:ℝ) (hp:0<h₀)
    (length:((1+b)*h₀^(blockExponent stage/2-P.β-P.η))/128≤(v:ℝ))
    (degree:Fin p→ℕ) (price:Fin p→ℝ) (tail:ℝ)
    (enough:1+∑s:Fin p,|price s|≤tail) :
    let G:=E₀.gaussian R order
    let H:=E₀.sharedTargets R order C
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    (∀i a (z:(E₀.equation R i).domain),floor≤(H 0).intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2) →
    (∀(s:Fin p)(i:↥E₀.labels) a,WeightedJetBound (degree s) v (O i)
      (fun z=>(v:ℝ)^(s.val+1) • (H (s.val+1)).densityRead R E₀ order (s.val+1) C i a z) (price s)) →
    h₀≤fixedSourceThreshold (128*tail) (P.β+P.η) (min 1 (floor/2)) →
    ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β) →
    ∀d∈Icc (0:ℝ) (Real.sqrt (h₀^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
      floor/2≤∑k:Fin (p+1),d^k.val*(H k.val).intensities R E₀ k.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro G H O first rows entry x band d hd i a z
  have tailOne:1≤tail:=(le_add_of_nonneg_right (Finset.sum_nonneg (fun s _=>abs_nonneg (price s)))).trans enough
  have tnn:0≤tail:=zero_le_one.trans tailOne
  have exponent:0<P.β+P.η:=add_pos P.beta_pos P.eta_pos
  have cap:0≤128*tail:=by positivity
  have pre:=fixedSourceThreshold_spec cap exponent (lt_min one_pos (half_pos fp))
  have hs:h₀≤1:=entry.trans pre.2.1.le
  have cash:h₀^(P.β+P.η)*(128*tail)≤min 1 (floor/2):=by
    simpa only [one_mul,mul_one,pow_one] using pre.2.2 h₀ 1 hp entry one_pos le_rfl 1 le_rfl
      (128*tail) cap le_rfl
  let ratio:=d/(v:ℝ)
  have nonneg:0≤ratio:=div_nonneg hd.1 v.property.le
  have cost:ratio*tail≤min 1 (floor/2):=by
    have pr:=physical_band_density_ratio_of_width_le P b bnn h₀ hp hs v length band hd.2
    exact (mul_le_mul_of_nonneg_right pr tnn).trans (by simpa only [mul_assoc,mul_left_comm,mul_comm] using cash)
  have one:ratio≤1:=(le_mul_of_one_le_right nonneg tailOne).trans (cost.trans (min_le_left _ _))
  let q:=fun k:ℕ=>(H k).intensities R E₀ k C i z ((G i).labels z a).1 ((G i).labels z a).2
  have bound (s:Fin p):|d^(s.val+1)*q (s.val+1)|≤ratio*|price s|:=by
    have val:=((H (s.val+1)).densityRead_spec R E₀ order (s.val+1) C i a).2 z
    have norm:(v:ℝ)^(s.val+1)*|q (s.val+1)|≤price s:=by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,smul_eq_mul,Real.norm_eq_abs,
        abs_mul,abs_of_nonneg (pow_nonneg v.property.le _),val,q] using
        (rows s i a).2 0 (Nat.zero_le _) z.val z.property
    have pow:ratio^(s.val+1)≤ratio:=by
      rw [pow_succ]
      exact mul_le_of_le_one_left nonneg (pow_le_one₀ nonneg one)
    calc
      |d^(s.val+1)*q (s.val+1)|=ratio^(s.val+1)*((v:ℝ)^(s.val+1)*|q (s.val+1)|):=by
        rw [abs_mul,abs_of_nonneg (pow_nonneg hd.1 _)]
        dsimp only [ratio]
        rw [div_pow]
        field_simp [pow_ne_zero _ v.property.ne']
      _≤ratio*|price s|:=mul_le_mul pow (norm.trans (le_abs_self _)) (by positivity) nonneg
  have total:|∑s:Fin p,d^(s.val+1)*q (s.val+1)|≤floor/2:=by
    rw [←Real.norm_eq_abs]
    apply (norm_sum_le _ _).trans
    calc
      _≤∑s:Fin p,ratio*|price s|:=Finset.sum_le_sum (fun s _=>by simpa only [Real.norm_eq_abs] using bound s)
      _=ratio*(∑s:Fin p,|price s|):=(Finset.mul_sum ..).symm
      _≤ratio*tail:=mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans enough) nonneg
      _≤floor/2:=cost.trans (min_le_right _ _)
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ]
  change floor/2≤q 0+∑s:Fin p,d^(s.val+1)*q (s.val+1)
  linarith only [(abs_le.mp total).1,show floor≤q 0 from first i a z]


theorem ReachedGaussianPartition.fixed_positive_density_from_paid_jets (order p stage:ℕ) (C floor:ℝ)
    (fp:0<floor) (P:PhysicalFeedbackParameters n stage) (b:ℝ) (bnn:0≤b)
    (v:{s:ℝ//0<s}) (h₀:ℝ) (hp:0<h₀)
    (length:(v:ℝ)=((1+b)*h₀^(blockExponent stage/2-P.β-P.η))/128)
    (degree:Fin p→ℕ) (price:Fin p→ℝ) (tail:ℝ)
    (enough:1+∑s:Fin p,|price s|≤tail) :
    let G:=E₀.gaussian R order
    let H:=E₀.sharedTargets R order C
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    (∀i a (z:(E₀.equation R i).domain),floor≤(H 0).intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2) →
    (∀(s:Fin p)(i:↥E₀.labels) a,WeightedJetBound (degree s) v (O i)
      (fun z=>(v:ℝ)^(s.val+1) • (H (s.val+1)).densityRead R E₀ order (s.val+1) C i a z) (price s)) →
    h₀≤fixedSourceThreshold (128*tail) (P.β+P.η) (min 1 (floor/2)) →
    ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β) →
    ∀d∈Icc (0:ℝ) (Real.sqrt (h₀^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
      floor/2≤∑k:Fin (p+1),d^k.val*(H k.val).intensities R E₀ k.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2 := by
  exact E₀.fixed_positive_density_on_larger_scale R order p stage C floor fp P b bnn v h₀ hp
    length.ge degree price tail enough

/-- Use the purchased room data on the first installed state at its prescribed
amplitude. The physical target, its selected density and its positive constant
term are taken from the same table in each room. -/
theorem ReachedGaussianPartition.shared_density_on_larger_scale (order stage J:ℕ)
    (P:PhysicalFeedbackParameters n stage) (flight:ℝ) (hf:0≤flight)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (one:(w:ℝ)≤1) (siteSmall:(site.scale:ℝ)≤1)
    (amplitude:ℝ) (hp:0<amplitude) (length:(1+flight)*amplitude^(blockExponent stage/2-P.β-P.η)/128≤(w:ℝ))
    (count:ℕ) (rate value mass joint bound γ slow scalar:ℝ)
    (ratePos:0<rate) (massOne:1≤mass) (marginPos:0<γ) (slowOne:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (size:∀i,m₀ i≤count) (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (angular:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤mass)
    (density:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass)
    (nativeWidth:{t:ℝ//0<t}) (unit:ℝ)
    (mtj:∀i:↥E₀.labels,(R i.val).packet.PhysicalMeanPrice (slots i) site (owner i.val)
      J nativeWidth scalar unit (keepFloor:=true)) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let tensorPrice:=physicalDemandJetFee site.atlas stage J
    let fee:=physicalSolvedSourcePrices site.atlas ⟨site.window,site.closed,site.inside⟩ tensor
      J count (‖integerFeedbackStressRead tensor‖*tensorPrice) mass joint rate value bound
      (γ/2) slow scalar ratePos (half_pos marginPos)
    (∀i:↥E₀.labels,O i⊆site.obs (owner i.val)) →
    (∀i:↥E₀.labels,∀z∈O i,‖(R i.val).packet.templateRaw (slots i) z‖≤bound) →
    (∀i:↥E₀.labels,∀z∈O i,∀a:Fin (m₀ i),∀u:Model,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃j,γ/2≤inner ℝ (p.2.1 (p.1 j)) u) →
    (∀i:↥E₀.labels,WeightedJetBound J w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) Z,Z⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice J w Z joint) →
    (∀o,ForcingJet J w (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) tensorPrice) →
    amplitude≤physicalSharedDensityEntry P flight site.atlas.radius fee J →
    let target:=E₀.sharedTargets R order scalar
    let G:=E₀.gaussian R order
    (∀k≤J,∀i:↥E₀.labels,WeightedJetBound (J-k) w (O i)
      (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
      ∀a,WeightedJetBound (J-k) w (O i)
        (fun z=>(w:ℝ)^k • (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
    ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β) →
      ∀d∈Icc (0:ℝ) (Real.sqrt (amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
        (1/2:ℝ)≤∑k:Fin (p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
          ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro O tensorPrice fee observed normed margin raw gaussian source entry target G
  have first:=E₀.initial_from_physical_demand R order J scalar w tensorPrice observed source
  have paid:=E₀.paid_shared_source_jets R order J scalar (‖integerFeedbackStressRead tensor‖*tensorPrice)
    w w le_rfl one bumps siteSmall count rate value mass joint bound (γ/2) slow ratePos massOne
    (half_pos marginPos) slowOne m₀ slots size cut damping angular density normed margin raw gaussian first
  refine ⟨paid,?_⟩
  intro p hpJ
  have floorOne (i:↥E₀.labels) a (z:(E₀.equation R i).domain):
      1≤(target 0).intensities R E₀ 0 scalar i z ((G i).labels z a).1 ((G i).labels z a).2:=by
    let part:=materialChartPart (site.chart (owner i.val)) (E₀.part i)
    have primitive:=(R i.val).divided_material_price_with_floor part (E₀.charts i).1 (E₀.charts i).2.1
      (E₀.charts i).2.2.1 (slots i) order J nativeWidth scalar unit (mtj i)
    let N:=E₀.equation R i
    let A:=E₀.cover R i
    change 1≤(A z).selected 0 scalar (N.readGlobalMeanTensor (target 0).tensorField z.val)
      ((G i).labels z a).1 ((G i).labels z a).2
    rw [E₀.sharedTargets_zero R order scalar]
    exact primitive.2.1 z (observed i z.property) a rfl
  exact E₀.fixed_positive_density_on_larger_scale R order p stage scalar 1 one_pos P flight hf w amplitude hp
    length (fun s=>J-(s.val+1)) (fun s=>(fee (s.val+1)).2) (physicalSharedTailPrice J fee)
    (physicalSharedTailPrice_prefix J fee hpJ) floorOne
    (fun s i a=>(paid _ ((Nat.succ_le_of_lt s.isLt).trans hpJ) i).2 a)
    (entry.trans (min_le_right _ _))

theorem ReachedGaussianPartition.shared_density_at_prepaid_entry (order stage J:ℕ)
    (P:PhysicalFeedbackParameters n stage) (flight:ℝ) (hf:0≤flight)
    (w:{t:ℝ//0<t}) (bumps:E₀.PhysicalBumps R w) (one:(w:ℝ)≤1) (siteSmall:(site.scale:ℝ)≤1)
    (amplitude:ℝ) (hp:0<amplitude) (length:(w:ℝ)=(1+flight)*amplitude^(blockExponent stage/2-P.β-P.η)/128)
    (count:ℕ) (rate value mass joint bound γ slow scalar:ℝ)
    (ratePos:0<rate) (massOne:1≤mass) (marginPos:0<γ) (slowOne:1≤slow)
    (m₀:↥E₀.labels→ℕ) (slots:∀i,Fin (m₀ i)≃Fin (R i.val).packet.count)
    (size:∀i,m₀ i≤count) (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (damping:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (angular:∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤mass)
    (density:∀(i:↥E₀.labels) a,((R i.val).packet.density a:ℝ)≤mass)
    (nativeWidth:{t:ℝ//0<t}) (unit:ℝ)
    (mtj:∀i:↥E₀.labels,(R i.val).packet.PhysicalMeanPrice (slots i) site (owner i.val)
      J nativeWidth scalar unit (keepFloor:=true)) :
    let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
    let tensorPrice:=physicalDemandJetFee site.atlas stage J
    let fee:=physicalSolvedSourcePrices site.atlas ⟨site.window,site.closed,site.inside⟩ tensor
      J count (‖integerFeedbackStressRead tensor‖*tensorPrice) mass joint rate value bound
      (γ/2) slow scalar ratePos (half_pos marginPos)
    (∀i:↥E₀.labels,O i⊆site.obs (owner i.val)) →
    (∀i:↥E₀.labels,∀z∈O i,‖(R i.val).packet.templateRaw (slots i) z‖≤bound) →
    (∀i:↥E₀.labels,∀z∈O i,∀a:Fin (m₀ i),∀u:Model,‖u‖=1→
      let p:=(R i.val).packet.templateRaw (slots i) z a
      ∃j,γ/2≤inner ℝ (p.2.1 (p.1 j)) u) →
    (∀i:↥E₀.labels,WeightedJetBound J w (O i) ((R i.val).packet.templateRaw (slots i)) slow) →
    (∀(i:↥E₀.labels) Z,Z⊆(R i.val).packet.window→(R i.val).packet.JointCoefficientPrice J w Z joint) →
    (∀o,ForcingJet J w (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) tensorPrice) →
    amplitude≤physicalSharedDensityEntry P flight site.atlas.radius fee J →
    let target:=E₀.sharedTargets R order scalar
    let G:=E₀.gaussian R order
    (∀k≤J,∀i:↥E₀.labels,WeightedJetBound (J-k) w (O i)
      (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
      ∀a,WeightedJetBound (J-k) w (O i)
        (fun z=>(w:ℝ)^k • (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
    ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β) →
      ∀d∈Icc (0:ℝ) (Real.sqrt (amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
        (1/2:ℝ)≤∑k:Fin (p+1),d^k.val*(target k.val).intensities R E₀ k.val scalar i z
          ((G i).labels z a).1 ((G i).labels z a).2 := by
  exact E₀.shared_density_on_larger_scale R order stage J P flight hf w bumps one siteSmall
    amplitude hp length.ge count rate value mass joint bound γ slow scalar ratePos massOne
    marginPos slowOne m₀ slots size cut damping angular density nativeWidth unit mtj

/-- Price of the joint width and space jets of the actual Taylor
intensity. The coefficient of degree k uses its purchased order J-k. -/
def physicalDensityPolynomialFee (p N:ℕ) (fee:ℕ→ℝ×ℝ) : ℝ :=
  ∑ k:Fin (p+1),((2:ℝ)^N)^(k.val+1)*|(fee k.val).2|

private theorem paid_half_density_sqrt (N:ℕ) (R:ℝ) :
    ∃ B>0,∀ x∈Icc (1/2:ℝ) R,∀ k≤N,‖iteratedFDeriv ℝ k Real.sqrt x‖≤B := by
  have smooth:ContDiffOn ℝ ∞ Real.sqrt (Ioi (0:ℝ)):=fun x hx=>
    (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  obtain ⟨B,hB,pay⟩:=compactChartFiniteOrders N (fun _:Unit=>Real.sqrt)
    (fun _=>Icc (1/2:ℝ) R) (fun _=>Ioi (0:ℝ)) (fun _=>isCompact_Icc)
    (fun _=>isOpen_Ioi) (fun _ _ hx=>lt_of_lt_of_le (by norm_num) hx.1)
    (fun _=>smooth.of_le (by simp))
  exact ⟨B,hB,fun x hx k hk=>pay () k hk x hx⟩

def physicalDensitySqrtFee (p N:ℕ) (fee:ℕ→ℝ×ℝ) : ℝ :=
  let R:=physicalDensityPolynomialFee p N fee
  (N.factorial:ℝ)*(paid_half_density_sqrt N R).choose*(1+((N:ℝ)+1)*R)^N

/-- The normalized width has unit first derivative at the spatial
scale, and every derivative of order at least two vanishes. -/
private theorem normalized_material_width_jets (w:{x:ℝ//0<x}) (K:Set (ℝ×Model))
    (fit:∀u∈K,|u.1|≤(w:ℝ)) (N:ℕ) :
    WeightedJetBound N w K (fun u:ℝ×Model=>u.1/(w:ℝ)) 1 := by
  let P:ℝ×Model→L[ℝ]ℝ:=(w:ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ Model
  have equal:(fun u:ℝ×Model=>u.1/(w:ℝ))=P:=by
    funext u
    simp [P,div_eq_mul_inv,mul_comm]
  have size:‖P‖≤(w:ℝ)⁻¹:=ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr w.property.le)
    (fun u=>by
      change ‖(w:ℝ)⁻¹ • u.1‖≤_
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr w.property)]
      exact mul_le_mul_of_nonneg_left (le_max_left ‖u.1‖ ‖u.2‖) (inv_nonneg.mpr w.property.le))
  rw [equal]
  refine ⟨zero_le_one,?_⟩
  intro k _ u hu
  rcases k with _|k
  · rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,←equal]
    rw [Real.norm_eq_abs,abs_div,abs_of_pos w.property]
    exact (div_le_one w.property).mpr (fit u hu)
  rcases k with _|k
  · rw [pow_one,norm_iteratedFDeriv_one,P.fderiv]
    simpa only [mul_inv_cancel₀ w.property.ne'] using mul_le_mul_of_nonneg_left size w.property.le
  · have derivative:fderiv ℝ (P:ℝ×Model→ℝ)=(fun _=>P):=funext fun x=>P.fderiv
    rw [←norm_iteratedFDeriv_fderiv,derivative,iteratedFDeriv_succ_const,norm_zero,mul_zero]
    exact zero_le_one

private theorem normalized_width_power_jets (w:{x:ℝ//0<x}) (K:Set (ℝ×Model))
    (fit:∀u∈K,|u.1|≤(w:ℝ)) (N k:ℕ) :
    WeightedJetBound N w K (fun u:ℝ×Model=>(u.1/(w:ℝ))^k) (((2:ℝ)^N)^k) := by
  have smooth:ContDiff ℝ ∞ (fun u:ℝ×Model=>u.1/(w:ℝ)):=contDiff_fst.div_const _
  induction k with
  | zero => simpa using weighted_jet_constant (1:ℝ) K w N
  | succ k ih =>
    have product:=weighted_jet_scalar_product (fun u:ℝ×Model=>u.1/(w:ℝ))
      (fun u:ℝ×Model=>(u.1/(w:ℝ))^k) isOpen_univ smooth.contDiffOn (smooth.pow k).contDiffOn
      (subset_univ K) w N (normalized_material_width_jets w K fit N) ih
    simpa only [smul_eq_mul,pow_succ,mul_one,mul_comm] using product

/-- Uniform joint width and space prices of the positive square root
on the two actual bands. The price depends on the paid finite source
fees and their orders only. It requires no width derivatives of an
independent density extension. -/
theorem ReachedGaussianPartition.actualStrength_sqrt_jet (order p N J:ℕ) (orderFit:N+p≤J)
    (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (w:{x:ℝ//0<x}) (fee:ℕ→ℝ×ℝ) (Iset:Set ℝ)
    (fit:∀d∈Iset,|d|≤(w:ℝ))
    (source:∀k≤p,WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^k • (E₀.sharedTargets R order C k).densityRead R E₀ order k C i a z) (fee k).2)
    (floor:∀d∈Iset,∀z:(E₀.equation R i).domain,
      (1/2:ℝ)≤E₀.actualStrength R order p C i a d z.val) :
    let O:=(E₀.equation R i).domain
    let K:=Iset ×ˢ O
    let rho:=fun u:ℝ×Model=>E₀.actualStrength R order p C i a u.1 u.2
    ContDiff ℝ ∞ rho ∧ (∀x∈K,ContDiffAt ℝ ∞ (Real.sqrt ∘ rho) x) ∧
    WeightedJetBound N w K rho (physicalDensityPolynomialFee p N fee) ∧
    WeightedJetBound N w K (Real.sqrt ∘ rho) (physicalDensitySqrtFee p N fee) := by
  classical
  intro O K rho
  let f:=fun (k:Fin (p+1))=>(E₀.sharedTargets R order C k.val).densityRead R E₀ order k.val C i a
  let proj:=ContinuousLinearMap.snd ℝ ℝ Model
  let term:=fun (k:Fin (p+1)) (u:ℝ×Model)=>(u.1/(w:ℝ))^k.val*((w:ℝ)^k.val*f k u.2)
  have reg (k:Fin (p+1)):ContDiff ℝ ∞ (f k):=
    ((E₀.sharedTargets R order C k.val).densityRead_spec R E₀ order k.val C i a).1
  have smoothTerm (k:Fin (p+1)):ContDiff ℝ ∞ (term k):=
    ((contDiff_fst.div_const _).pow k.val).mul (contDiff_const.mul ((reg k).comp contDiff_snd))
  have eqn:rho=fun u=>∑k:Fin (p+1),term k u:=by
    funext u
    apply Finset.sum_congr rfl
    intro k _
    change u.1^k.val*f k u.2=(u.1/(w:ℝ))^k.val*((w:ℝ)^k.val*f k u.2)
    rw [div_pow,←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne')]
  have regRho:ContDiff ℝ ∞ rho:=by
    rw [eqn]
    exact ContDiff.sum (s:=Finset.univ) (fun k _=>smoothTerm k)
  have pnorm:‖proj‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun u=>by simpa only [one_mul] using le_max_right ‖u.1‖ ‖u.2‖)
  have paid (k:Fin (p+1)):
      WeightedJetBound N w K (term k) (((2:ℝ)^N)^(k.val+1)*|(fee k.val).2|) := by
    have hk:k.val≤p:=Nat.le_of_lt_succ k.isLt
    have orig:=source k.val hk
    have truncated:WeightedJetBound N w O (fun z=>(w:ℝ)^k.val • f k z) (fee k.val).2:=
      ⟨orig.1,fun l hl z hz=>orig.2 l (by omega) z hz⟩
    have projected:=weighted_jet_precompose_contraction proj pnorm (fun z=>(w:ℝ)^k.val • f k z)
      (Ω:=univ) (B:=O) (K:=K) isOpen_univ (((reg k).const_smul _).contDiffOn)
      (subset_univ _) (fun _ hu=>hu.2) w N truncated
    have factor:=normalized_width_power_jets w K (fun u hu=>fit _ hu.1) N k.val
    have price:=weighted_jet_scalar_product (fun u:ℝ×Model=>(u.1/(w:ℝ))^k.val)
      ((fun z=>(w:ℝ)^k.val • f k z) ∘ proj) isOpen_univ ((contDiff_fst.div_const _).pow _).contDiffOn
      ((((reg k).const_smul _).comp proj.contDiff).contDiffOn) (subset_univ _) w N factor projected
    have scaleCost:(2:ℝ)^N*(((2:ℝ)^N)^k.val)*(fee k.val).2=
        ((2:ℝ)^N)^(k.val+1)*|(fee k.val).2|:=by
      rw [abs_of_nonneg orig.1,pow_succ]
      ring
    rw [←scaleCost]
    exact price
  have posFee:0≤physicalDensityPolynomialFee p N fee:=by
    unfold physicalDensityPolynomialFee
    exact Finset.sum_nonneg fun k _=>by positivity
  have poly:WeightedJetBound N w K rho (physicalDensityPolynomialFee p N fee):=by
    refine ⟨posFee,?_⟩
    intro l hl u hu
    rw [eqn,iteratedFDeriv_fun_sum_apply (fun k _=>(smoothTerm k).contDiffAt.of_le (by simp))]
    calc
      _ ≤ (w:ℝ)^l*∑k:Fin (p+1),‖iteratedFDeriv ℝ l (term k) u‖:=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg w.property.le _)
      _ = ∑k:Fin (p+1),(w:ℝ)^l*‖iteratedFDeriv ℝ l (term k) u‖:=by rw [Finset.mul_sum]
      _ ≤ _:=Finset.sum_le_sum fun k _=>(paid k).2 l hl u hu
  have valRange (x:ℝ×Model) (hx:x∈K):rho x∈Icc (1/2:ℝ) (physicalDensityPolynomialFee p N fee):=by
    refine ⟨floor x.1 hx.1 ⟨x.2,hx.2⟩,?_⟩
    exact (le_abs_self _).trans (by simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero,
      Real.norm_eq_abs] using poly.2 0 (Nat.zero_le _) x hx)
  let cap:=paid_half_density_sqrt N (physicalDensityPolynomialFee p N fee)
  have op:ContDiffOn ℝ ∞ Real.sqrt (Ioi (0:ℝ)):=fun x hx=>
    (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  have gt(x:ℝ×Model)(hx:x∈K):0<rho x:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (valRange x hx).1
  refine ⟨regRho,fun x hx=>(Real.contDiffAt_sqrt (gt x hx).ne').comp x regRho.contDiffAt,poly,?_,?_⟩
  · change 0≤(N.factorial:ℝ)*cap.choose*(1+((N:ℝ)+1)*physicalDensityPolynomialFee p N fee)^N
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) cap.choose_spec.1.le) (pow_nonneg (by positivity) _)
  · intro k hk x hx
    exact weighted_spatial_operator_comp_price rho Real.sqrt isOpen_univ isOpen_Ioi
      regRho.contDiffOn op x (mem_univ x) hx (gt x hx) w N _ cap.choose poly
      (fun l hl=>cap.choose_spec.2 _ (valRange x hx) l hl) k hk

private theorem weighted_second_projection {X Y Z:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f:X→Y×Z) (smooth:ContDiff ℝ ∞ f)
    (v:{s:ℝ//0<s}) (K:Set X) (N:ℕ) (fee:ℝ) (paid:WeightedJetBound N v K f fee) :
    WeightedJetBound N v K (fun x=>(f x).2) fee := by
  let P:=ContinuousLinearMap.snd ℝ Y Z
  have pn:‖P‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x=>by
    simpa only [one_mul] using le_max_right ‖x.1‖ ‖x.2‖)
  simpa only [one_mul] using weighted_jet_linear_image P f isOpen_univ smooth.contDiffOn
    (subset_univ K) v N pn paid

/-- On either purchased band, the two original Gaussian position
coefficients carry one positive square root of the solved density. Joint
derivatives include the actual width coordinate and the moving center.
The scalar intensity stays attached to the same sheet and Haar law. -/
theorem ReachedGaussianPartition.paid_positive_position_coefficients
    (order p N J:ℕ) (orderFit:N+p≤J) (C:ℝ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (w:{s:ℝ//0<s}) (fee:ℕ→ℝ×ℝ) (jointFee:ℝ)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) (flight:ℝ) (flightNN:0≤flight)
    (h:ℝ) (hpos:0<h) (hOne:h≤1)
    (length:(w:ℝ)=(1+flight)*h^(blockExponent stage/2-par.β-par.η)/128)
    (entry:h≤physicalSharedDensityEntry par flight site.atlas.radius fee J)
    (x:ℝ) (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (source:∀k≤p,WeightedJetBound (J-k) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^k • (E₀.sharedTargets R order C k).densityRead R E₀ order k C i a z) (fee k).2)
    (floor:∀d∈Icc 0 (Real.sqrt (h^x)),∀z:(E₀.equation R i).domain,
      let G:=E₀.gaussian R order i
      (1/2:ℝ)≤∑k:Fin (p+1),d^k.val*(E₀.sharedTargets R order C k.val).intensities R E₀ k.val C i z
        ((G.labels z a).1) ((G.labels z a).2))
    (cost:(R i.val).packet.JointCoefficientPrice N w (E₀.equation R i).domain jointFee) :
    let P:=(R i.val).packet
    let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
    let O:=(E₀.equation R i).domain
    let Iset:=Icc 0 (Real.sqrt (h^x))
    let K:Set (Θ×(ℝ×Model)):=P.commonBody ×ˢ (Iset ×ˢ O)
    let unit:=E₀.unitPacket R order i a
    let strength:=fun q:ℝ×Model=>E₀.actualStrength R order p C i a q.1 q.2
    let rootFee:=physicalDensitySqrtFee p N fee
    (∀u∈Iset ×ˢ O,(1/2:ℝ)≤strength u ∧
      (Real.sqrt (strength u))^2=strength u ∧ ContDiffAt ℝ ∞ (Real.sqrt ∘ strength) u) ∧
    WeightedJetBound N w (Iset ×ˢ O) (Real.sqrt ∘ strength) rootFee ∧
    WeightedJetBound N w K (fun z=>
      Real.sqrt (strength z.2) • ((unit.raw z).realCoeff 0,(unit.raw z).imagCoeff 0))
      (2^N*rootFee*jointFee) ∧
    ∀ u∈Iset ×ˢ O,∀ θ:P.commonBody,∀ m:M,
      let V:=((E₀.gaussian R order i).plan a).family u.1 u.2
      let α:=E₀.amplitude R i
      let pair:=(materialAmplitudePrimary V α ((E₀.amplitude_data R).1 i).1).reweight
        (fun _=>max 0 (strength u))
      pair.realPosition θ m=Real.sqrt (strength u) • (α m • V.realPosition θ m) ∧
      pair.imagPosition θ m=Real.sqrt (strength u) • (α m • V.imagPosition θ m) := by
  classical
  intro P Θ O Iset K unit strength rootFee
  have floorAt (d:ℝ)(hd:d∈Iset)(z:O):(1/2:ℝ)≤strength (d,z.val):=by
    change _≤E₀.actualStrength R order p C i a d z.val
    rw [E₀.actualStrength_eq R order p C i a d z]
    exact floor d hd z
  have ratio:=((physicalSharedDensityEntry_spec par flight site.atlas.radius fee J
    flightNN site.atlas.radius_pos).2 h hpos entry).2
  have tail:1≤physicalSharedTailPrice J fee:=by
    simpa using
      (physicalSharedTailPrice_prefix J fee (p:=0) (Nat.zero_le _))
  have fit(d:ℝ)(hd:d∈Iset):|d|≤(w:ℝ):=by
    rw [abs_of_nonneg hd.1]
    apply (div_le_one w.property).mp
    have step:=physical_band_density_ratio par flight flightNN h hpos hOne w length band hd.2
    have pos:0≤h^(par.β+par.η):=Real.rpow_nonneg hpos.le _
    nlinarith only [step,ratio,mul_nonneg (sub_nonneg.mpr tail) pos]
  obtain ⟨sr,germs,_,sqrtPaid⟩:=
    E₀.actualStrength_sqrt_jet R order p N J orderFit C i a w fee Iset fit source floorAt
  refine ⟨fun u hu=>⟨floorAt u.1 hu.1 ⟨u.2,hu.2⟩,
    Real.sq_sqrt ((by norm_num : (0:ℝ)≤1/2).trans (floorAt u.1 hu.1 ⟨u.2,hu.2⟩)),germs u hu⟩,sqrtPaid,?_,?_⟩
  · let stage₀:=E₀.sharedTargets R order C 0
    let row:=stage₀.coefficient R E₀ order 0 C i a
    let G:=E₀.gaussian R order i
    let params:=fun u:Θ×(ℝ×Model)=>let m:=row.raw u
      (m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))
    have selected:=stage₀.coefficient_original_parameters R E₀ order 0 C i a
    have whole:=cost a (G.menu a).size row.raw (fun θ hθ z hz d=>
      selected.1 ⟨θ,hθ⟩ z (interior_subset (stage₀.thick R E₀ order 0 C i a (subset_closure hz))) d) 0
    have paramsPaid:WeightedJetBound N w K params jointFee:=
      ⟨whole.1,fun k hk z hz=>whole.2 k hk z ⟨hz.1,hz.2.2⟩⟩
    have regular:ContDiff ℝ ∞ params:=row.smooth.frequency.prodMk
      (row.smooth.damping.prodMk (row.smooth.chirp.prodMk
        ((row.smooth.realCoeff 0).prodMk (row.smooth.imagCoeff 0))))
    have h₁:=weighted_second_projection params regular w K N jointFee paramsPaid
    have h₂:=weighted_second_projection _ regular.snd w K N jointFee h₁
    have h₃:=weighted_second_projection _ regular.snd.snd w K N jointFee h₂
    let proj:=ContinuousLinearMap.snd ℝ Θ (ℝ×Model)
    let V:Set (ℝ×Model):=strength ⁻¹' Ioi 0
    have openV:IsOpen V:=isOpen_Ioi.preimage sr.continuous
    have inside:Iset ×ˢ O⊆V:=fun u hu=>
      lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (floorAt u.1 hu.1 ⟨u.2,hu.2⟩)
    have rootReg:ContDiffOn ℝ ∞ (Real.sqrt ∘ strength) V:=fun u hu=>
      ((Real.contDiffAt_sqrt (ne_of_gt hu)).comp u sr.contDiffAt).contDiffWithinAt
    have projNorm:‖proj‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun u=>by simpa only [one_mul] using le_max_right ‖u.1‖ ‖u.2‖)
    have rprice:=weighted_jet_precompose_contraction proj projNorm (Real.sqrt ∘ strength)
      openV rootReg inside (show MapsTo proj K (Iset ×ˢ O) from fun _ hz=>hz.2)
      w N sqrtPaid
    have complexPair:=weighted_jet_scalar_product ((Real.sqrt ∘ strength) ∘ proj)
      (fun z=>(params z).2.2.2) (openV.preimage proj.continuous)
      (rootReg.comp proj.contDiff.contDiffOn (fun _ hz=>hz))
      regular.snd.snd.snd.contDiffOn (fun _ hz=>inside hz.2) w N rprice h₃
    have same:row.raw=unit.raw:=rfl
    rw [←same]
    exact complexPair
  · intro u hu θ m V α pair
    have nn:0≤strength u:=(by norm_num : (0:ℝ)≤1/2).trans (floorAt u.1 hu.1 ⟨u.2,hu.2⟩)
    dsimp only [pair]
    rw [max_eq_right nn]
    exact ⟨rfl,rfl⟩

/-- All factors from the unnormalised Haar product, signed scalar
density, Gaussian parameter derivatives, and offset integration. -/
def physicalGroundTaylorFee (mass density joint rate value ν:ℝ) (positive:0<rate)
    (posν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) : ℝ :=
  let N:=J+(q+1)
  let B:=max 1 (mass*density)*((N.factorial:ℝ)*
    groundParameterPrice rate value positive ν posν test slot N (q+1)*(max 1 joint)^N)
  ((1+mass)*B*materialTaylorOffsetFactor ν rate q)*
    ∫y:Model,Real.exp (-(rate/16)*‖y‖^2)

private theorem physicalGroundTaylorFee_nonneg (mass density joint rate value ν:ℝ) (m:1≤mass)
    (positive:0<rate) (posν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (J q:ℕ) :
    0≤physicalGroundTaylorFee mass density joint rate value ν positive posν test slot J q := by
  have p:0≤groundParameterPrice rate value positive ν posν test slot (J+(q+1)) (q+1):=
    (ground_parameter_slot_prices rate value positive ν posν test slot _ _).choose_spec.1.le
  have fc:0≤materialTaylorOffsetFactor ν rate q:=by dsimp [materialTaylorOffsetFactor]; positivity
  have it:0≤∫y:Model,Real.exp (-(rate/16)*‖y‖^2):=integral_nonneg (fun _=>(Real.exp_pos _).le)
  dsimp only [physicalGroundTaylorFee]
  positivity

/-- The actual masked position at either physical bandwidth has one
bound per slot. Their constants use the early Gaussian floor and sheet
prices; their width factors distinguish each amplitude derivative. -/
theorem ReachedGaussianTarget.paid_masked_position (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (u₀ u₁:Model) (J q:ℕ) (v w:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (mass density joint maskFee:ℝ) (mpos:1≤mass) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let width:=E₀.width i.val
    let O:=ball c (width/2)
    let α:=materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let ν:=2*P.β/x
    let cost:=fun s:Fin 4=>physicalGroundTaylorFee mass density joint rate value ν positive
      (physical_band_radius P band).1 test (maskedMomentSlot u₀ u₁ s) J (q+4-maskedMomentDegree s)
    G.law₀.real univ≤mass → (packet.density a:ℝ)≤mass →
    WeightedJetBound (J+(q+5)) v (closedBall c width) (H₁.densityRead R E₀ order j C i a) density →
    (∀K⊆packet.window,packet.JointCoefficientPrice (J+(q+5)) v K joint) →
    (∀s:Fin 4,WeightedJetBound J v O (scaledMaskedMultiplier α (w:ℝ) u₀ u₁ s) maskFee) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
    let d:=Real.sqrt (h₀^x)
    let field:=finiteWidthMaskedSlot G a row α u₀ u₁ d (h₀^P.β)-
      truncatedMaskedSlot G a row α u₀ u₁ (q+4) d
    ContDiffOn ℝ J field O ∧ WeightedJetBound J v O field
      (∑s:Fin 4,d^(maskedMomentDegree s-maskedCutDerivativeCount s)*(d/(w:ℝ))^(maskedCutDerivativeCount s)*
        (2^J*maskFee*((d/(v:ℝ))^(q+4-maskedMomentDegree s+1)*cost s))) := by
  intro G packet row c width O α ν cost hMass hDensity densityPrice gaussian weights h₀ hh bandAdmitted d field
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have smoothα:ContDiff ℝ ∞ α:=((E₀.amplitude_data R).2.2.1 i).1
  apply fixed_width_masked_slot_price G a row α smoothα u₀ u₁ d (h₀^P.β) dd J q w v O O
    isOpen_ball Subset.rfl maskFee cost weights
  intro s k diff
  have degrees: J+(k+1)≤J+(q+5):=by dsimp only [k]; omega
  have density₁:WeightedJetBound (J+(k+1)) v (closedBall c width) (H₁.densityRead R E₀ order j C i a) density :=
    ⟨densityPrice.1,fun t ht=>densityPrice.2 t (ht.trans degrees)⟩
  have gauss₁:∀K⊆packet.window,packet.JointCoefficientPrice (J+(k+1)) v K joint:=by
    intro K inside label count coefficient same l
    have paid:=gaussian K inside label count coefficient same l
    exact ⟨paid.1,fun t ht=>paid.2 t (ht.trans degrees)⟩
  obtain ⟨regular,bound⟩:=H₁.paid_integrated_source_from_center R E₀ order j C i a cut P band rate value positive
    early test (maskedMomentSlot u₀ u₁ s) J k v one mass density joint mpos hMass hDensity
    density₁ gauss₁ h₀ hh bandAdmitted
  have cpos:0≤cost s:=physicalGroundTaylorFee_nonneg _ _ _ _ _ _ mpos positive _ _ _ _ _
  refine ⟨regular,mul_nonneg (pow_nonneg (div_nonneg dd.le v.property.le) _) cpos,?_⟩
  intro l enough z hz
  simpa only [cost,physicalGroundTaylorFee,mul_assoc] using bound z hz l enough

/-- Both physical bands carry the originally purchased normalized
amplitude, including its two differential terms. All four mask prices
are supplied by the same elected bumps on the original observation set. -/
theorem ReachedGaussianTarget.paid_physical_position (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (u₀ u₁:Model) (J q:ℕ) (v w:{s:ℝ//0<s}) (one:(v:ℝ)≤1)
    (within:(v:ℝ)≤w) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass density joint:ℝ) (mpos:1≤mass) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let width:=E₀.width i.val
    let O:=ball c (width/2)
    let α:=materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let ampFee:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    let maskFee:=(max 1 (max ‖u₀‖ ‖u₁‖))^2*(2^J*ampFee*ampFee)
    let ν:=2*P.β/x
    let cost:=fun s:Fin 4=>physicalGroundTaylorFee mass density joint rate value ν positive
      (physical_band_radius P band).1 test (maskedMomentSlot u₀ u₁ s) J (q+4-maskedMomentDegree s)
    G.law₀.real univ≤mass → (packet.density a:ℝ)≤mass →
    WeightedJetBound (J+(q+5)) v (closedBall c width) (H₁.densityRead R E₀ order j C i a) density →
    (∀K⊆packet.window,packet.JointCoefficientPrice (J+(q+5)) v K joint) →
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
    let d:=Real.sqrt (h₀^x)
    let field:=finiteWidthMaskedSlot G a row α u₀ u₁ d (h₀^P.β)-
      truncatedMaskedSlot G a row α u₀ u₁ (q+4) d
    ContDiffOn ℝ J field O ∧ WeightedJetBound J v O field
      (∑s:Fin 4,d^(maskedMomentDegree s-maskedCutDerivativeCount s)*(d/(w:ℝ))^(maskedCutDerivativeCount s)*
        (2^J*maskFee*((d/(v:ℝ))^(q+4-maskedMomentDegree s+1)*cost s))) := by
  intro G packet row c width O α ampFee maskFee ν cost lawMass sheetMass weight raw
  have fits:O⊆(E₀.equation R i).domain:=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le))).trans
      ((E₀.buffer i.val).2.trans inter_subset_left)
  have mask:=E₀.selected_mask_prices R i w v bumps within siteSmall u₀ u₁ J
  exact H₁.paid_masked_position R E₀ order j C i a cut P band rate value positive early
    test u₀ u₁ J q v w one mass density joint maskFee mpos lawMass sheetMass weight raw
    (fun s=>⟨(mask s).1,fun l hl z hz=>(mask s).2 l hl z (fits hz)⟩)

/-- Price of one density degree against the four physical Hermitian terms.
Only the dimension, directions, selected Gaussian prices and finite orders
enter this number. The observation length is paid separately. -/
def physicalPaddedTaylorPrice (J q:ℕ) (u v:Model) (test:Fin n)
    (maskFee mass density joint rate value ν:ℝ) (hr:0<rate) (hν:0<ν) : ℝ :=
  (1+mass*density)*∑s:Fin 4,2^J*maskFee*
    physicalGroundTaylorFee mass 0 joint rate value ν hr hν test
      (maskedMomentSlot u v s) J (q+4-maskedMomentDegree s)

private theorem physical_padded_slot_factor (p j:ℕ) (hj:j≤p) (s:Fin 4)
    (w d M B:ℝ) (hw:0<w) (wOne:w≤1) (hd:0≤d) (mass:0≤M) (price:0≤B) :
    let q:=p-j
    let deg:=maskedMomentDegree s
    let cut:=maskedCutDerivativeCount s
    d^j*d^(deg-cut)*(d/w)^cut*(d/w)^(q+4-deg+1)*max 1 (M*(B/w^j))≤
      (d/w)^(p+5)*(1+M*B) := by
  intro q deg cut
  have ratNN:0≤d/w:=div_nonneg hd hw.le
  have comparison:d≤d/w:=(le_div_iff₀ hw).2 (mul_le_of_le_one_right hd wOne)
  have wPow:0<w^j:=pow_pos hw _
  have wt:w^j*max 1 (M*(B/w^j))≤1+M*B:=by
    rw [mul_max_of_nonneg _ _ wPow.le,mul_one]
    apply max_le
    · exact (pow_le_one₀ hw.le wOne).trans (le_add_of_nonneg_right (mul_nonneg mass price))
    · rw [show w^j*(M*(B/w^j))=M*B by field_simp [wPow.ne']]
      linarith
  have factor:d^j=(d/w)^j*w^j:=by rw [div_pow,div_mul_cancel₀ _ wPow.ne']
  have cutPaid:cut≤deg:=by fin_cases s <;> decide
  have maxDegree:deg≤4:=by fin_cases s <;> decide
  have exponents:j+(deg-cut)+cut+(q+4-deg+1)=p+5:=by dsimp only [q]; omega
  have joint:(d/w)^j*(d/w)^(deg-cut)*(d/w)^cut*(d/w)^(q+4-deg+1)=(d/w)^(p+5):=by
    rw [←pow_add,←pow_add,←pow_add,exponents]
  calc
    d^j*d^(deg-cut)*(d/w)^cut*(d/w)^(q+4-deg+1)*max 1 (M*(B/w^j))=
        (d/w)^j*d^(deg-cut)*(d/w)^cut*(d/w)^(q+4-deg+1)*(w^j*max 1 (M*(B/w^j))):=by
      rw [factor]
      ring
    _≤((d/w)^j*(d/w)^(deg-cut)*(d/w)^cut*(d/w)^(q+4-deg+1))*(1+M*B):=by
      apply mul_le_mul _ wt
        (mul_nonneg (pow_nonneg hw.le _) (zero_le_one.trans (le_max_left _ _))) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ratNN _)
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ratNN _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd comparison _) (pow_nonneg ratNN _)
    _=_:=by rw [joint]

/-- Compare the actual integrated position of density degree `j` with
its Taylor polynomial through degree `p-j+4`. After multiplication by
the physical width to degree `j`, the normalized density price pays every
joint space derivative. The resulting power is exactly `p+5`. -/
theorem ReachedGaussianTarget.padded_physical_position (order p j:ℕ) (hj:j≤p) (C:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (u v:Model) (J:ℕ) (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1)
    (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass density joint:ℝ) (mpos:1≤mass) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let row:=H₁.coefficient R E₀ order j C i a
    let c:=(R i.val).center
    let O:=(E₀.equation R i).domain
    let V:=ball c (E₀.width i.val/2)
    let α:=materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1)
    let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^J*amp*amp)
    let q:=p-j
    let ν:=2*P.β/x
    let cost:=physicalPaddedTaylorPrice J q u v test mask mass density joint rate value ν positive
      (physical_band_radius P band).1
    G.law₀.real univ≤mass → (packet.density a:ℝ)≤mass →
    WeightedJetBound (J+(q+5)) w O
      (fun z=>(w:ℝ)^j • H₁.densityRead R E₀ order j C i a z) density →
    (∀K⊆packet.window,packet.JointCoefficientPrice (J+(q+5)) w K joint) →
    ∀h:ℝ,0<h→E₀.admitsBand R order P x h i a→
    let d:=Real.sqrt (h^x)
    let f:=finiteWidthMaskedSlot G a row α u v d (h^P.β)-truncatedMaskedSlot G a row α u v (q+4) d
    ContDiffOn ℝ J (fun z=>d^j • f z) V ∧
      WeightedJetBound J w V (fun z=>d^j • f z) ((d/(w:ℝ))^(p+5)*cost) := by
  intro G packet row c O V α amp mask q ν cost lawMass sheetMass normalized gaussian h hh admitted d f
  let scale:=(w:ℝ)^j
  have unscaled:=unscale_material_source (E₀.equation R i).openDomain _
    (H₁.densityRead_spec R E₀ order j C i a).1.contDiffOn w j density normalized
  have localPrice:WeightedJetBound (J+(q+5)) w (closedBall c (E₀.width i.val))
      (H₁.densityRead R E₀ order j C i a) (density/scale):=
    ⟨unscaled.1,fun m hm z hz=>unscaled.2 m hm z ((E₀.buffer i.val).2 hz).1⟩
  obtain ⟨regular,paid⟩:=H₁.paid_physical_position R E₀ order j C i a cut P band rate value positive
    early test u v J q w w le_rfl one bumps siteSmall mass (density/scale) joint mpos
    lawMass sheetMass localPrice gaussian h hh admitted
  let part:=fun s:Fin 4=>physicalGroundTaylorFee mass 0 joint rate value ν positive
    (physical_band_radius P band).1 test (maskedMomentSlot u v s) J (q+4-maskedMomentDegree s)
  have pn (s:Fin 4):0≤part s:=physicalGroundTaylorFee_nonneg _ _ _ _ _ _ mpos positive _ _ _ _ _
  have compare (s:Fin 4):physicalGroundTaylorFee mass (density/scale) joint rate value ν positive
      (physical_band_radius P band).1 test (maskedMomentSlot u v s) J (q+4-maskedMomentDegree s)=
      max 1 (mass*(density/scale))*part s:=by
    simp only [part,physicalGroundTaylorFee,mul_zero,max_eq_left zero_le_one]
    ring
  have hd:0≤d:=Real.sqrt_nonneg _
  have maskNN:0≤mask:=by
    dsimp only [mask]
    have t:0≤(2:ℝ)^J*amp*amp:=by rw [mul_assoc]; exact mul_nonneg (by positivity) (mul_self_nonneg _)
    positivity
  have factor (s:Fin 4):=
    physical_padded_slot_factor p j hj s (w:ℝ) d mass density w.property one hd
      (zero_le_one.trans mpos) normalized.1
  let K:=fun s:Fin 4=>2^J*mask*part s
  have Knn (s:Fin 4):0≤K s:=mul_nonneg (mul_nonneg (by positivity) maskNN) (pn s)
  have targetNN:0≤(d/(w:ℝ))^(p+5)*cost:=by
    change 0≤(d/(w:ℝ))^(p+5)*((1+mass*density)*∑s:Fin 4,K s)
    have product:=mul_nonneg (zero_le_one.trans mpos) normalized.1
    exact mul_nonneg (pow_nonneg (div_nonneg hd w.property.le) _)
      (mul_nonneg (by linarith only [product]) (Finset.sum_nonneg (fun s _=>Knn s)))
  refine ⟨regular.const_smul _,targetNN,?_⟩
  intro l hl z hz
  rw [iteratedFDeriv_const_smul_apply' ((regular.contDiffAt (isOpen_ball.mem_nhds hz)).of_le
      (by exact_mod_cast hl)),norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hd _),mul_left_comm]
  apply (mul_le_mul_of_nonneg_left (paid.2 l hl z hz) (pow_nonneg hd _)).trans
  rw [Finset.mul_sum]
  change _≤(d/(w:ℝ))^(p+5)*((1+mass*density)*∑s:Fin 4,K s)
  rw [←mul_assoc,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  rw [compare s]
  calc
    _ = (d^j*d^(maskedMomentDegree s-maskedCutDerivativeCount s)*(d/(w:ℝ))^(maskedCutDerivativeCount s)*
      (d/(w:ℝ))^(q+4-maskedMomentDegree s+1)*max 1 (mass*(density/scale)))*K s:=by
        dsimp only [K]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (factor s) (Knn s)

/-- The preselected Gaussian exponent gives an integrable bound for
each actual offset, before the offset integral is taken. The same
exponent applies on the coarse and fine bands and to every stage. -/
theorem ReachedGaussianTarget.admitted_source_envelope (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate:ℝ) (ratePos:0<rate) (value:ℝ)
    (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ) :
    let G:=E₀.gaussian R order i
    let row:=H₁.coefficient R E₀ order j C i a
    ∃B>0,Integrable (fun y:Model=>B*Real.exp (-(rate/16)*‖y‖^2)) ∧
      ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
      ∀z∈closedBall (R i.val).center (E₀.width i.val/2),∀ y:Model,
        let d:=Real.sqrt (h₀^x)
        ‖movingCutSlotSpatialJet G a row slot k d (h₀^P.β) z y-
          materialTaylorPolynomial q (movingSlotSpatialJet G a row slot k z y) d‖≤
          d^(q+1)*(B*Real.exp (-(rate/16)*‖y‖^2)) := by
  intro G row
  let ν:=2*P.β/x
  have allowed:=physical_band_radius P band
  have W:=H₁.coefficient_material_slab R E₀ order j C i a ν allowed.2.1
  have rawDamping:=(H₁.coefficient_original_parameters R E₀ order j C i a).2 rate value early
  have compactCenter:closedBall (R i.val).center (E₀.width i.val)⊆
      (H₁.coefficient R E₀ order j C i a).compactCenters:=
    ((E₀.buffer i.val).2.trans inter_subset_left).trans
      (subset_closure.trans ((H₁.thick R E₀ order j C i a).trans interior_subset))
  obtain ⟨B,hB,int,price⟩:=power_spatial_jet_on_slab_at_floor G ν allowed.1 allowed.2.1 a row
    (R i.val).center (E₀.buffer i.val).1 W rate ratePos (fun θ hθ d _ z hz y=>
      (mul_le_mul_of_nonneg_right (half_le_self ratePos.le) (sq_nonneg _)).trans
        ((rawDamping ⟨θ,hθ⟩ z (compactCenter hz) d).1 y)) test slot k q
  refine ⟨B,hB,int,?_⟩
  intro h₀ hh bought z hz y d
  have cap:=((E₀.admitsBand_iff R order P band hh i a).mp bought).1
  have bound:=price d ⟨Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _),cap⟩ z hz y
  have radius:d^ν=h₀^P.β:=((allowed.2.2 h₀ hh).1)
  rwa [radius] at bound

/-- For an amplitude meeting these four tests, the integrated original
positions have the full spatial Taylor accuracy for the original
signed stage. The derivative price is purchased before the amplitude. -/
theorem ReachedGaussianTarget.admitted_plan_rows_at_floor (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate:ℝ) (ratePos:0<rate)
    (value:ℝ) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (u v:Model) (test:Fin n) (J q:ℕ) :
    let G:=E₀.gaussian R order i
    let row:=H₁.coefficient R E₀ order j C i a
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let row':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 row
    let α:=E₀.amplitude R i
    let regular:=((E₀.amplitude_data R).1 i).1
    let O:=ball (R i.val).center (E₀.width i.val/2)
    ∃B>0,∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
      let d:=Real.sqrt (h₀^x)
      let diff:=bandHermitianMean G P band a row α regular u v d-
        truncatedMaskedSlot G a row (materialChartPart (site.chart (owner i.val)) α) u v (q+4) d
      (∀z∈O,Integrable (fun y:Model=>∫θ,materialPlanHermitianRead Q a row' α regular u v d z y θ ∂Q.law₀)) ∧
      ContDiffOn ℝ J diff O ∧ ∀z∈O,∀k≤J,‖iteratedFDeriv ℝ k diff z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro G row ν Q row' α regular O
  have W:=H₁.coefficient_material_slab R E₀ order j C i a ν (physical_band_radius P band).2.1
  have rawDamping:=(H₁.coefficient_original_parameters R E₀ order j C i a).2 rate value early
  have compactCenter:closedBall (R i.val).center (E₀.width i.val)⊆
      (H₁.coefficient R E₀ order j C i a).compactCenters:=
    ((E₀.buffer i.val).2.trans inter_subset_left).trans
      (subset_closure.trans ((H₁.thick R E₀ order j C i a).trans interior_subset))
  obtain ⟨B,hB,fee⟩:=physical_band_plan_rows_on_slab_at_floor G P band row (R i.val).center (E₀.buffer i.val).1
    ((E₀.buffer i.val).2.trans inter_subset_left) W rate ratePos (fun θ hθ d _ z hz y=>
      (mul_le_mul_of_nonneg_right (half_le_self ratePos.le) (sq_nonneg _)).trans
        ((rawDamping ⟨θ,hθ⟩ z (compactCenter hz) d).1 y)) α regular ((E₀.amplitude_data R).2.2.1 i).1 u v test J q
  refine ⟨B,hB,?_⟩
  intro h₀ hh adm
  obtain ⟨localCap,nativeCap⟩:=(E₀.admitsBand_iff R order P band hh i a).mp adm
  exact fee h₀ hh localCap nativeCap

theorem ReachedGaussianTarget.admitted_plan_rows (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (u v:Model) (test:Fin n) (J q:ℕ) :
    let G:=E₀.gaussian R order i
    let row:=H₁.coefficient R E₀ order j C i a
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let row':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 row
    let α:=E₀.amplitude R i
    let regular:=((E₀.amplitude_data R).1 i).1
    let O:=ball (R i.val).center (E₀.width i.val/2)
    ∃B>0,∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
      let d:=Real.sqrt (h₀^x)
      let diff:=bandHermitianMean G P band a row α regular u v d-
        truncatedMaskedSlot G a row (materialChartPart (site.chart (owner i.val)) α) u v (q+4) d
      (∀z∈O,Integrable (fun y:Model=>∫θ,materialPlanHermitianRead Q a row' α regular u v d z y θ ∂Q.law₀)) ∧
      ContDiffOn ℝ J diff O ∧ ∀z∈O,∀k≤J,‖iteratedFDeriv ℝ k diff z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro G row ν Q row' α regular O
  have W:=H₁.coefficient_material_slab R E₀ order j C i a ν (physical_band_radius P band).2.1
  obtain ⟨B,hB,fee⟩:=physical_band_plan_rows_on_slab G P band row (R i.val).center (E₀.buffer i.val).1
    ((E₀.buffer i.val).2.trans inter_subset_left) W α regular ((E₀.amplitude_data R).2.2.1 i).1 u v test J q
  refine ⟨B,hB,?_⟩
  intro h₀ hh adm
  obtain ⟨localCap,nativeCap⟩:=(E₀.admitsBand_iff R order P band hh i a).mp adm
  exact fee h₀ hh localCap nativeCap

/-- The in-room sum uses one amplitude for every original material label. -/
private theorem ReachedGaussianTarget.admitted_stage_rows (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (u v:Model) (test:Fin n) (J q:ℕ) :
    let G:=E₀.gaussian R order i
    let coeff:=H₁.coefficient R E₀ order j C i
    let α:=E₀.amplitude R i
    let regular:=((E₀.amplitude_data R).1 i).1
    let c:=(R i.val).center
    let r:=E₀.width i.val
    ∃B>0,∀h₀:ℝ,0<h₀→(∀a,E₀.admitsBand R order P x h₀ i a)→
      let d:=Real.sqrt (h₀^x)
      let err:=fun z:Model=>(∑a,bandHermitianMean G P band a (coeff a) α regular u v d z)-
        ∑a,truncatedMaskedSlot G a (coeff a) (materialChartPart (site.chart (owner i.val)) α) u v (q+4) d z
      ContDiffOn ℝ J err (ball c (r/2)) ∧ ∀z∈ball c (r/2),∀k≤J,
        ‖iteratedFDeriv ℝ k err z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  classical
  intro G coeff α regular c r
  choose b hb paid using fun a:Fin (R i.val).packet.count=>
    H₁.admitted_plan_rows R E₀ order j C i a P band u v test J q
  let B:=1+∑a,b a
  have nb:0≤∑a,b a:=Finset.sum_nonneg fun a _=>(hb a).le
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro h₀ hh adm d err
  let f (a:Fin (R i.val).packet.count) (z:Model):=bandHermitianMean G P band a (coeff a) α regular u v d z-
    truncatedMaskedSlot G a (coeff a) (materialChartPart (site.chart (owner i.val)) α) u v (q+4) d z
  have smoothAt (a:Fin (R i.val).packet.count):ContDiffOn ℝ J (f a) (ball c (r/2)) :=
    (paid a h₀ hh (adm a)).2.1
  have same : err=∑a,f a:=by
    funext z
    simp only [err,Finset.sum_apply,f,Finset.sum_sub_distrib]
  rw [same]
  refine ⟨?_,?_⟩
  · have s:ContDiffOn ℝ J (fun z=>∑a,f a z) (ball c (r/2)):=ContDiffOn.sum (fun a _=>smoothAt a)
    exact s.congr (by
      intro y _
      simp only [Finset.sum_apply])
  intro z hz k hk
  rw [iteratedFDeriv_sum_apply (fun a _=>((smoothAt a).contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun a _=>(paid a h₀ hh (adm a)).2.2 z hz k hk)).trans
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.rpow_nonneg hh.le _)


theorem ReachedGaussianPartition.admitted_shared_plan_remainder (order p:ℕ) (C:ℝ)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let coeff:=fun (i:↥E₀.labels) (j:Fin (p+1))=>(stages j.val).coefficient R E₀ order j.val C i
    ∀J q:ℕ,∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤1→
      (∀i a,E₀.admitsBand R order P x h₀ i a)→∀i:↥E₀.labels,∀p₀ p₁:Fin n,
      let d:=Real.sqrt (h₀^x)
      let u:=nativeSlotBasis n p₀
      let v:=nativeSlotBasis n p₁
      let α:=E₀.amplitude R i
      let e:=site.chart (owner i.val)
      let O:=ball (R i.val).center (E₀.width i.val/2)
      let field:=fun z:Model=>∑j:Fin (p+1),d^j.val*
        ∑a,bandHermitianMean (G i) P band a (coeff i j a) α ((E₀.amplitude_data R).1 i).1 u v d z
      let target:=fun z:Model=>∑j:Fin (p+1),d^j.val*∑s∈Finset.range (q+4+1),d^s*
        chartTensorField e ((stages j.val).contribution R E₀ order j.val s C i).val z u v
      ContDiffOn ℝ J (field-target) O ∧ ∀z∈O,∀k≤J,
        ‖iteratedFDeriv ℝ k (field-target) z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  classical
  intro G stages coeff J q
  have inside (i:↥E₀.labels) : closedBall (R i.val).center (E₀.width i.val)⊆(E₀.equation R i).domain:=
    (E₀.buffer i.val).2.trans inter_subset_left
  choose fee plus paid using fun (i:↥E₀.labels) (j:Fin (p+1)) (p₀ p₁:Fin n)=>
    (stages j.val).admitted_stage_rows R E₀ order j.val C i P band (nativeSlotBasis n p₀)
      (nativeSlotBasis n p₁) p₀ J q
  let roomFee (i:↥E₀.labels):=∑j:Fin (p+1),∑u:Fin n,∑v:Fin n,fee i j u v
  have rpos (i):0≤roomFee i:=Finset.sum_nonneg fun j _=>Finset.sum_nonneg fun a _=>
    Finset.sum_nonneg fun b _=>(plus i j a b).le
  let B:=1+∑i,roomFee i
  have posTotal:0≤∑i,roomFee i:=Finset.sum_nonneg fun i _=>rpos i
  refine ⟨B,by dsimp [B]; linarith,?_⟩
  intro h₀ hh hd admits i p₀ p₁ d u v α e O field target
  let partialErr (j:Fin (p+1)) (z:Model):=
    (∑a,bandHermitianMean (G i) P band a (coeff i j a) α ((E₀.amplitude_data R).1 i).1 u v d z)-
    ∑a,truncatedMaskedSlot (G i) a (coeff i j a) (materialChartPart e α) u v (q+4) d z
  let summand (j:Fin (p+1)) (z:Model):=d^j.val*partialErr j z
  have smoothErr (j:Fin (p+1)):ContDiffOn ℝ J (partialErr j) O:=(paid i j p₀ p₁ h₀ hh (admits i)).1
  have smoothSummand (j:Fin (p+1)):ContDiffOn ℝ J (summand j) O:=contDiffOn_const.mul (smoothErr j)
  have openO:IsOpen O:=isOpen_ball
  have agrees:EqOn (field-target) (∑j:Fin (p+1),summand j) O:=by
    intro z hz
    have full:z∈(E₀.equation R i).domain:=
      inside i (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz))
    simp only [Pi.sub_apply,field,target,Finset.sum_apply,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have taylor:=(stages j.val).truncated_contribution R E₀ order j.val (q+4) C d i ⟨z,full⟩ p₀ p₁
    dsimp only [summand,partialErr]
    rw [taylor,mul_sub]
  have reg:ContDiffOn ℝ J (∑j:Fin (p+1),summand j) O:=by
    have s:ContDiffOn ℝ J (fun z=>∑j:Fin (p+1),summand j z) O:=ContDiffOn.sum (fun j _=>smoothSummand j)
    exact s.congr (by
      intro y _
      simp only [Finset.sum_apply])
  refine ⟨reg.congr agrees,?_⟩
  intro z hz k hk
  have «near»:(field-target)=ᶠ[𝓝 z] ∑j:Fin (p+1),summand j:=eventuallyEq_of_mem (openO.mem_nhds hz) agrees
  rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_sum_apply
    (fun j _=>((smoothSummand j).contDiffAt (openO.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (norm_sum_le _ _).trans
  have dpos:0≤d:=Real.sqrt_nonneg _
  have done:d≤1:=hd
  have fac:0≤h₀^(x*(q+5:ℕ)/2):=Real.rpow_nonneg hh.le _
  have each (j:Fin (p+1)): ‖iteratedFDeriv ℝ k (summand j) z‖≤fee i j p₀ p₁*h₀^(x*(q+5:ℕ)/2):=by
    change ‖iteratedFDeriv ℝ k (fun w=>(d^j.val) • (partialErr j w)) z‖≤_
    rw [iteratedFDeriv_const_smul_apply' (((smoothErr j).contDiffAt (openO.mem_nhds hz)).of_le
      (by exact_mod_cast hk)),norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg dpos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ dpos done)).trans
      ((paid i j p₀ p₁ h₀ hh (admits i)).2 z hz k hk)
  apply (Finset.sum_le_sum (fun j _=>each j)).trans
  rw [←Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ fac
  have room:∑j:Fin (p+1),fee i j p₀ p₁≤roomFee i:=Finset.sum_le_sum fun j _=>
    (material_fee_le_sum (fee i j p₀) (fun v=>(plus i j p₀ v).le) p₁).trans
      (material_fee_le_sum (fun a=>∑b,fee i j a b)
        (fun a=>Finset.sum_nonneg fun b _=>(plus i j a b).le) p₀)
  exact (room.trans (material_fee_le_sum roomFee rpos i)).trans (by dsimp [B]; linarith)

/-- At an admitted amplitude, the signed stages sum to the same real
positive Hermitian positions once per label. -/
theorem ReachedGaussianPartition.positiveBandMean_admitted (order p:ℕ) (C:ℝ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
    ∀h₀:ℝ,0<h₀→E₀.admitsBand R order P x h₀ i a→
      let d:=Real.sqrt (h₀^x)
      let strength:=E₀.actualStrength R order p C i a d
      (∀z∈K,0≤strength z)→∀z∈ball (R i.val).center (E₀.width i.val/2),∀(u v:Model) (test:Fin n),
        (∀y:Model,(Q.radius a d)•y∈tsupport (Q.menu a).cutoff→z-d•y∈K ∧
          max 0 (strength (z-d•y))=strength (z-d•y)) ∧
        E₀.positiveBandMean R order p C P band i a u v d z=
          ∑j:Fin (p+1),d^j.val*bandHermitianMean G P band a ((stages j.val).coefficient R E₀ order j.val C i a)
            (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 u v d z := by
  classical
  intro G stages K Q
  let e:=site.chart (owner i.val)
  let ν:=2*P.β/x
  let α:=E₀.amplitude R i
  let sm:=((E₀.amplitude_data R).1 i).1
  let coeff:=fun j:Fin (p+1)=>(stages j.val).coefficient R E₀ order j.val C i a
  let upg:=fun j:Fin (p+1)=>powerGaussianCoefficients G ν (physical_band_radius P band).1
    (physical_band_radius P band).2.1 (coeff j)
  let unit:=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    (E₀.unitPacket R order i a)
  let c:=(R i.val).center
  let r₀:=E₀.width i.val
  have hr:0<r₀:=(E₀.buffer i.val).1
  have inside:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  intro h₀ hh adm d strength funded z hz u v test
  have W:=(stages 0).coefficient_material_slab R E₀ order 0 C i a ν (physical_band_radius P band).2.1
  obtain ⟨trackWidth,legal⟩:=(E₀.admitsBand_iff R order P band hh i a).mp adm
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have native:d∈Ioc (0:ℝ) (Q.plan a).cap:=⟨dd,legal⟩
  have target:z∈e.target:=(E₀.equation R i).inside (inside
    (closedBall_subset_closedBall (half_le_self hr.le) (ball_subset_closedBall hz)))
  have collar (y:Model) (hit:(Q.radius a d)•y∈tsupport (Q.menu a).cutoff):z-d•y∈K:=by
    have offset:‖d^ν • y‖≤materialCutoffBound G a:=materialCutoffBound_support G a _ hit
    exact W.track d ⟨dd,trackWidth⟩ z (ball_subset_closedBall hz) y offset d ⟨dd.le,le_rfl⟩
  refine ⟨fun y hy=>⟨collar y hy,max_eq_right (funded _ (collar y hy))⟩,?_⟩
  let raw:=fun j:Fin (p+1)=>fun y:Model=>∫θ,materialPlanHermitianRead Q a (upg j) α sm u v d z y θ ∂Q.law₀
  let base:=fun y:Model=>∫θ,materialPlanHermitianRead Q a unit α sm u v d z y θ ∂Q.law₀
  have int (j:Fin (p+1)):Integrable (raw j):=by
    obtain ⟨_,_,data⟩:=(stages j.val).admitted_plan_rows R E₀ order j.val C i a P band u v test 0 0
    exact (data h₀ hh adm).1 z hz
  have bind (j:Fin (p+1)) (y:Model):raw j y=(stages j.val).densityRead R E₀ order j.val C i a (z-d•y)*base y:=by
    dsimp only [raw,base]
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro θ
    let val:=(stages j.val).densityRead R E₀ order j.val C i a (z-d•y)
    let wt:=(Q.menu a).mark θ (d,z-d•y)
    let read:=(materialAmplitudePrimary ((Q.plan a).family d (z-d•y)) α sm).chartMean e θ z u v
    change (((upg j).density (θ.val,(d,z-d•y)))*wt.weight)*read=val*((unit.density (θ.val,(d,z-d•y))*wt.weight)*read)
    have equal:(upg j).density (θ.val,(d,z-d•y))=val*unit.density (θ.val,(d,z-d•y)):=rfl
    rw [equal]
    ring
  have point (y:Model): (∫θ,reachedPositiveHermitianRead Q a unit strength α sm u v d z y θ ∂Q.law₀)=
      ∑j:Fin (p+1),d^j.val*raw j y:=by
    simp_rw [reachedPositiveHermitianRead_scale]
    rw [integral_const_mul]
    change max 0 (strength (z-d•y))*base y=_
    simp_rw [bind,←mul_assoc]
    rw [←Finset.sum_mul]
    change max 0 (strength (z-d•y))*base y=strength (z-d•y)*base y
    by_cases hit:(Q.radius a d)•y∈tsupport (Q.menu a).cutoff
    · rw [max_eq_right (funded _ (collar y hit))]
    · have zero:base y=0:=by
        dsimp only [base]
        simp only [materialPlanHermitianRead_off Q a unit α sm test u v native z y target hit,integral_zero]
      rw [zero,mul_zero,mul_zero]
  change (∫y:Model,∫θ,reachedPositiveHermitianRead Q a unit strength α sm u v d z y θ ∂Q.law₀)=_
  simp_rw [point]
  rw [integral_finsetSum _ (fun j _=>(int j).const_mul (d^j.val))]
  exact Finset.sum_congr rfl fun j _=>integral_const_mul _ _

end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
