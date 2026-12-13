import CriticalEmbedding.Coefficients.Shape.IntegratedTensors
import CriticalEmbedding.Coefficients.Shape.FlightSources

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

section FirstPhysicalPurchases

open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline Endpoint GaussianPrimary

/-- Only the positive-order density entries through the paid order occur in
the physical tail. Bounds on other entries of either table are unnecessary. -/
theorem physicalSharedTailPrice_of_majorant (J:ℕ) (late early:ℕ→ℝ×ℝ)
    (majorant:∀ k:ℕ,0<k → k≤J → |(late k).2|≤|(early k).2|) :
    physicalSharedTailPrice J late≤physicalSharedTailPrice J early := by
  unfold physicalSharedTailPrice
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro p _
  apply Finset.sum_le_sum
  intro s _
  exact majorant (s.val+1) (Nat.succ_pos _) ((Nat.succ_le_of_lt s.isLt).trans (Nat.le_of_lt_succ p.isLt))

/-- For the actual formula used in the two physical bands, a larger positive
tail costs a smaller first amplitude. This compares the explicit thresholds
themselves, so the earlier purchase can be passed unchanged to the later
positive-stage return. -/
theorem physicalSharedDensityEntry_of_majorant {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (flight radius:ℝ) (late early:ℕ→ℝ×ℝ) (J:ℕ)
    (majorant:∀ k:ℕ,0<k → k≤J → |(late k).2|≤|(early k).2|) :
    physicalSharedDensityEntry P flight radius early J≤physicalSharedDensityEntry P flight radius late J := by
  have base:1≤physicalSharedTailPrice J late:=by
    simpa using physicalSharedTailPrice_prefix J late (p:=0) (Nat.zero_le _)
  have cost:128*physicalSharedTailPrice J late ≤ 128*physicalSharedTailPrice J early :=
    mul_le_mul_of_nonneg_left (physicalSharedTailPrice_of_majorant J late early majorant) (by norm_num)
  let target:ℝ:=min 1 ((1:ℝ)/2)
  have targetNN:0≤target:=by norm_num [target]
  have low:0<128*physicalSharedTailPrice J late+1:=by linarith only [base]
  have high:0<128*physicalSharedTailPrice J early+1:=low.trans_le (add_le_add_right cost _)
  have ratio:target/(128*physicalSharedTailPrice J early+1)≤target/(128*physicalSharedTailPrice J late+1):=
    div_le_div_of_nonneg_left targetNN low (add_le_add_right cost _)
  unfold physicalSharedDensityEntry fixedSourceThreshold
  apply min_le_min le_rfl
  apply min_le_min le_rfl
  exact Real.rpow_le_rpow (div_nonneg targetNN high.le) ratio
    (inv_nonneg.mpr (add_pos P.beta_pos P.eta_pos).le)

/-- Spend the same first amplitude on the actual attained table and every
finite density polynomial, even when a later choice of estimates changes the
positive-order fee within the early majorant. -/
theorem physicalSharedDensityEntry_prefix_of_majorant {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (flight radius:ℝ) (late early:ℕ→ℝ×ℝ) (J:ℕ) (hf:0≤flight) (hr:0<radius)
    (majorant:∀ k:ℕ,0<k → k≤J → |(late k).2|≤|(early k).2|)
    (h:ℝ) (pos:0<h) (small:h≤physicalSharedDensityEntry P flight radius early J) :
    h≤physicalSharedDensityEntry P flight radius late J ∧ h≤physicalObserverEntry stage flight radius ∧
      ∀ p≤J,128*(1+∑s:Fin p,|(late (s.val+1)).2|)*h^(P.β+P.η)≤1/2 := by
  have entry:=small.trans (physicalSharedDensityEntry_of_majorant P flight radius late early J majorant)
  obtain ⟨observer,full⟩:=(physicalSharedDensityEntry_spec P flight radius late J hf hr).2 h pos entry
  refine ⟨entry,observer,?_⟩
  intro p degree
  have bounded:=mul_le_mul_of_nonneg_left (physicalSharedTailPrice_prefix J late degree) (by norm_num:0≤(128:ℝ))
  exact (mul_le_mul_of_nonneg_right bounded (Real.rpow_nonneg pos.le _)).trans full

/-- Buy the affine flight and the physical two-band density cap on the original
atlas before the metric tolerance, the requested entries and the held strength.
The positive-order fee here is the one built from the common solved source
and sheet prices. The reference and its whole quartic run are those returned
by the same purchase. -/
theorem elect_first_quartic_flight_and_density
    {V₀:Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    (tensor₀:V₀≃ₗ[ℝ] SymmetricSquare Model) (shapeOrder : ℕ)
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψₑ ε Φₑ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      ∀ bill valueCost firstCost K limit motion flight:ℝ,0≤bill → 0≤valueCost → 0≤firstCost → 0≤K →
      0<limit → 0<motion → 0<flight →
      ∃ rowLow>0,∃ rowHigh>0,∃ frameLow>0,∃ frameHigh>0,∃ Λ≥0,∃ geometricEntry>0,
      geometricEntry≤1 ∧ (∀ aPos:0<α,∀ fPos:0<1+flight,
        geometricEntry≤firstRelativeFrameEntry n (criticalDim n) L α Λ (1+flight) aPos fPos) ∧
      rooms.InitialFlightAt (g:=g) J rowLow rowHigh frameLow frameHigh K limit
        motion (1+flight) geometricEntry ∧
      InitialAffineFlightPrices (atlas:=atlas) (tensor:=tensor₀) (qFrame:=qFrame)
        (chosen.block 0).grade (J+513) L α bill room 1 valueCost firstCost K rowLow rowHigh frameLow frameHigh Λ ∧
      ∀ (par:PhysicalFeedbackParameters n 0) (geometry:MixedPriceGeometry atlas) (count:ℕ),
      ∀ tensorPrice mass joint rate value bound γ slow scalar:ℝ,∀ ratePos:0<rate,∀ marginPos:0<γ,
      let sheetFees:=physicalSolvedSourcePrices atlas geometry tensor₀ J count
        (‖integerFeedbackStressRead tensor₀‖*tensorPrice) mass joint rate value bound (γ/2) slow scalar ratePos (half_pos marginPos)
      let pdeEntry:=physicalSharedDensityEntry par flight atlas.radius sheetFees J
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude → amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧ amplitude≤physicalObserverEntry 0 flight atlas.radius ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2 ∧
              (31≤flight → ∀ x:ℝ, x=blockExponent 0 ∨ x=blockExponent 0+2*par.β →
                8*amplitude^(x/2-par.β)≤(1+flight)*amplitude^(blockExponent 0/2-par.β-par.η)/4)) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  intro fullOrder
  obtain ⟨L,α,radius,hL,hα,hr,one,buy⟩:=elect_full_quartic_polar_history_at_first_entries
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨L,α,radius,hL,hα,hr,one,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,ordinary,source,grade,collar,rooms,charge,chargePos,purchase⟩:=
    buy room positive within comparison velocity
  refine ⟨chosen,ordinary,source,grade,collar,rooms,charge,chargePos,?_⟩
  intro J bill valueCost firstCost K limit motion flight billNN valueNN firstNN KNN limitPos motionPos flightPos
  obtain ⟨r₁,hr₁,r₂,hr₂,f₁,hf₁,f₂,hf₂,Λ,hΛ,geometricEntry,hgeo,geoOne,relative,geometryPaid,fieldsPaid⟩:=
    rooms.initial_affine_flight_purchase (g:=g) (j₀:=tensor₀) (qFrame:=qFrame)
      (chosen.block 0).grade J L α bill room 1 valueCost firstCost K limit motion (1+flight)
      hα billNN positive.le zero_le_one valueNN firstNN KNN limitPos motionPos (by linarith only [flightPos])
  refine ⟨r₁,hr₁,r₂,hr₂,f₁,hf₁,f₂,hf₂,Λ,hΛ,geometricEntry,hgeo,geoOne,(fun _ _=>relative),geometryPaid,fieldsPaid,?_⟩
  intro par geometry count tensorPrice mass joint rate value bound γ slow scalar ratePos marginPos sheetFees pdeEntry
  have band:=physicalSharedDensityEntry_spec par flight atlas.radius sheetFees J flightPos.le atlas.radius_pos
  obtain ⟨mc,mcPos,mcGeo,mcBand,metric,respond⟩:=purchase geometricEntry pdeEntry hgeo band.1
  refine ⟨mc,mcPos,mcGeo,mcBand,metric,?_⟩
  intro request req initial hp G h₀
  obtain ⟨⟨hpos,requested,geometric,density,forBudget⟩,history⟩:=respond request req
  refine ⟨⟨hpos,requested,geometric,density,?_⟩,history⟩
  intro budget sameZero
  obtain ⟨fixed,atState⟩:=forBudget budget sameZero
  refine ⟨fixed,?_⟩
  intro amplitude pos small
  have used:=atState amplitude small
  have charged:=band.2 amplitude pos used.2
  refine ⟨used.1,used.2,charged.1,charged.2,?_⟩
  intro wide x which
  have oneAmp:amplitude≤1:=used.1.trans geoOne
  have coarse:blockExponent 0≤x:=by
    rcases which with hx|hx
    · exact hx.ge
    · rw [hx]
      linarith only [par.beta_pos]
  have power:=Real.rpow_le_rpow_of_exponent_ge pos oneAmp
    (show blockExponent 0/2-par.β-par.η≤x/2-par.β by linarith only [coarse,par.eta_pos])
  calc
    8*amplitude^(x/2-par.β) ≤ 8*amplitude^(blockExponent 0/2-par.β-par.η) :=
      mul_le_mul_of_nonneg_left power (by norm_num)
    _ ≤ _ := by
      apply (le_div_iff₀ (by norm_num:0<(4:ℝ))).mpr
      calc
        8*amplitude^(blockExponent 0/2-par.β-par.η)*4 =
            32*amplitude^(blockExponent 0/2-par.β-par.η) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [wide] : (32:ℝ)≤1+flight)
          (Real.rpow_nonneg pos.le _)


end FirstPhysicalPurchases

#print axioms elect_first_quartic_flight_and_density

section InitialDensityPurchase

open scoped NNReal
open CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 GlobalEmbedding.Offline Endpoint GaussianPrimary
  Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {j₀:Vg≃ₗ[ℝ]SymmetricSquare (CriticalEmbedding.E n)} {basis₀:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {met:Vg≃L[ℝ]StrongDual ℝ Vg}
  {eb:Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart:«ι»→M} {r:ℝ}
  {laws:(i:«ι»)→nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Measure (NativeMarkSource 96 k)}
  {bodies:(i:«ι»)→nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _=>1)
    B q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)→∀k,Set (NativeMarkSource 96 k)}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  {A₀:book.Anchors δ₁ δpos δsmall}

/-- The slow material price paid at stage zero by the initial quote. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialSlowFee
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁) : ℝ :=
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  let H:=max 1 (tol+quote.Kfast+quote.η)
  let host:=max (max A₀.stemBudget (max H H)) 2
  max ((J.factorial:ℝ)*quote.pJ*(1+((J:ℝ)+1)*host)^J)
    (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*quote.K*(1+((J:ℝ)+1)*H)^J)) 1)

/-- The stage-zero joint coefficient price is selected by the initial material quote. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialJointFee
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁) : ℝ :=
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  let H:=max 1 (tol+quote.Kfast+quote.η)
  (J.factorial:ℝ)*quote.jointFee*(1+((J:ℝ)+1)*
    max (r*max quote.angularCap 1) (max (max A₀.stemBudget (max H H)) 2))^J

/-- The density fees of the selected weak sampling template. The first tensor
uses the fixed kernel grade at stage zero and the stored scalar is used at
every degree of the shared recursion. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.solvedSourceFees
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) : ℕ→ℝ×ℝ :=
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  let H:=max 1 (tol+quote.Kfast+quote.η)
  let host:=max (max A₀.stemBudget (max H H)) 2
  let count:=∑j:«ι»,Fintype.card (A₀.Label j true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  let slow:=max ((J.factorial:ℝ)*quote.pJ*(1+((J:ℝ)+1)*host)^J)
    (max (‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*quote.K*(1+((J:ℝ)+1)*H)^J)) 1)
  let joint:=(J.factorial:ℝ)*quote.jointFee*(1+((J:ℝ)+1)*
    max (r*max quote.angularCap 1) (max (max A₀.stemBudget (max H H)) 2))^J
  physicalSolvedSourcePrices atlas geometry j₀ J count
    (‖integerFeedbackStressRead j₀‖*physicalDemandJetFee atlas 0 J) A₀.productMassFee joint
    quote.«λ» quote.gaussianValue bound (γ/2) slow scalar
    (by obtain ⟨_,_,_,_,_,_,_,_,«hλ»,_⟩:=quote.numbers; exact «hλ») (half_pos quote.margin_pos)

/-- The two prices of the actual radial Gaussian parameters. The parameter
derivatives are taken on the original compact tuple domain before any room is selected. -/
def radialMaterialValueFee (n:ℕ) (r value:ℝ) : ℝ :=
  ((1+r)+(1+r)^n)*value

def radialMaterialJointFee (n J:ℕ) (r value joint:ℝ) : ℝ :=
  (J.factorial:ℝ)*(radial_gaussian_joint_price_before_rooms n J r value).choose*
    (1+((J:ℝ)+1)*max (1+r) joint)^J

/-- The density recursion on the first elected radial room. The positive
damping, sheet masses, linear template, convex margin and selected scalar
come from the same quote as the angular source. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.radialStageSourceFees
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (stage J:ℕ) (slow joint:ℝ) : ℕ→ℝ×ℝ :=
  let count:=∑i:«ι»,Fintype.card (A₀.Label i true)
  let bound:=max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  physicalSolvedSourcePrices atlas geometry j₀ J count
    (‖integerFeedbackStressRead j₀‖*physicalDemandJetFee atlas stage J) A₀.productMassFee
    (radialMaterialJointFee n J r quote.gaussianValue joint) quote.«λ»
    (radialMaterialValueFee n r quote.gaussianValue) bound (γ/2) slow scalar
    (by obtain ⟨_,_,_,_,_,_,_,_,«hλ»,_⟩:=quote.numbers; exact «hλ») (half_pos quote.margin_pos)

def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialRadialDensityEntry
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0) : ℝ :=
  let J:=quarticFeedbackBase m₁ (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
  physicalSharedDensityEntry par 32 atlas.radius
    (quote.radialStageSourceFees geometry 0 J quote.initialSlowFee quote.initialJointFee) J

theorem OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialRadialDensityEntry_pos
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0) :
    0<quote.initialRadialDensityEntry geometry par :=
  (physicalSharedDensityEntry_spec par 32 atlas.radius _ _ (by norm_num) atlas.radius_pos).1

/-- Stage-zero continuum Taylor fee from the very same selected scalar
and Gaussian quote. All inputs precede the analytic request. -/
def OriginalTerminalTemplates.Anchors.WeakMaterialQuote.initialPositivePrimaryFee
    {tol physical γ scalar:ℝ} {m₁:ℕ} (quote:A₀.WeakMaterialQuote tol physical γ scalar m₁)
    (geometry:MixedPriceGeometry atlas) (par:PhysicalFeedbackParameters n 0) (p N:ℕ) : ℝ :=
  physicalPositivePrimaryPairFee atlas geometry p N (∑i:«ι»,Fintype.card (A₀.Label i true)) par
    A₀.productMassFee quote.initialJointFee quote.«λ» quote.gaussianValue
    (by obtain ⟨_,_,_,_,_,_,_,_,«hλ»,_⟩:=quote.numbers; exact «hλ»)
    (fun j=>(quote.solvedSourceFees geometry j).2)

/-- Keep the Hessian witnesses of the same finite book through the first
choice of correction prices and through the terminal window purchase. -/
def OriginalTerminalTemplates.Anchors.sampledBookPricesAt
    (A:book.Anchors δ₁ δpos δsmall) (quadratic holdPivot:Bool) : Prop :=
  match quadratic with
  | false => A.PrepaidGaussianBounds 3
  | true => A.PrepaidGaussianBounds 3 ∧ book.sampledShapeWindows holdPivot

theorem OriginalTerminalTemplates.Anchors.sampledBookPricesAt.gaussian {quadratic holdPivot:Bool}
    (paid:A₀.sampledBookPricesAt quadratic holdPivot) : A₀.PrepaidGaussianBounds 3 := by
  cases quadratic with
  | false => exact paid
  | true => exact paid.1

def OriginalTerminalTemplates.Anchors.sampledBookPrices
    (A:book.Anchors δ₁ δpos δsmall) (quadratic:Bool) : Prop :=
  A.sampledBookPricesAt quadratic false

theorem OriginalTerminalTemplates.Anchors.sampledBookPrices.gaussian {quadratic:Bool}
    (paid:A₀.sampledBookPrices quadratic) : A₀.PrepaidGaussianBounds 3 := by
  exact OriginalTerminalTemplates.Anchors.sampledBookPricesAt.gaussian (quadratic:=quadratic) (holdPivot:=false) paid

def OriginalMaterialQuoteSamplingAtMode (holdPivot sampleAll:Bool) (radius tolerance:ℝ) (quadratic:Bool:=false) : Prop :=
  originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius ∧
  originalNominalKernelAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart radius tolerance ∧
  originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart tolerance ∧
  ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius,
    ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤radius,∃ A:book.Anchors δ₁ hδ small,
      tolerance≤δ₁/8 ∧ A.sampledBookPricesAt quadratic holdPivot ∧
      ∃ physical>0,∃ γ>0,∃ scalar>0,∀ m₁:ℕ,
        ∃ quote:A.WeakMaterialQuote tolerance physical γ scalar m₁,quote.AngularStageLaw (anchors:=A) sampleAll

def OriginalMaterialQuoteSamplingAt (sampleAll:Bool) (radius tolerance:ℝ) (quadratic:Bool:=false) : Prop :=
  OriginalMaterialQuoteSamplingAtMode (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb)
    (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g)
    (spray:=spray) (q:=q) (fields:=fields) false sampleAll radius tolerance quadratic

theorem OriginalAllStageQuotedGaussianSamplingAt.quote_sampling {r tol:ℝ}
    (sample:OriginalAllStageQuotedGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol) :
    OriginalMaterialQuoteSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) false r tol := by
  obtain ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,hs,M,hM,law,buy⟩:=sample
  refine ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,hs,?_⟩
  intro m₁
  obtain ⟨quote,same⟩:=buy m₁
  refine ⟨quote,?_⟩
  change A.AllStageMaterialLaw _ (γ/2) scalar
  rw [same]
  exact law

theorem OriginalFixedMomentSamplingAt.quote_sampling {r tol:ℝ}
    (sample:OriginalFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol) :
    OriginalMaterialQuoteSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q) (fields:=fields) true r tol := by
  obtain ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,jets,physical,hp,γ,hγ,scalar,hs,M,hM,law,buy⟩:=sample
  refine ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,hs,?_⟩
  intro m₁
  obtain ⟨quote,same,uniform⟩:=buy m₁
  refine ⟨quote,?_,uniform,jets⟩
  rw [same]
  exact law

/-- The scalar and every angular quote belong to the same book that paid
the quadratic sublevel estimates, before any installed amplitude is requested. -/
theorem OriginalQuadraticFixedMomentSamplingAt.quote_sampling {r tol:ℝ}
    (sample:OriginalQuadraticFixedMomentSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met)
      (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g)
      (spray:=spray) (q:=q) (fields:=fields) r tol) :
    OriginalMaterialQuoteSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met)
      (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g)
      (spray:=spray) (q:=q) (fields:=fields) true r tol true := by
  obtain ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,jets,physical,hp,γ,hγ,scalar,hs,
    quotes,quadratics⟩:=sample
  obtain ⟨M,hM,law,buy⟩:=quotes
  refine ⟨orbit,recover,full,book,δ,hδ,small,A,fit,⟨cash,quadratics⟩,physical,hp,γ,hγ,scalar,hs,?_⟩
  intro m₁
  obtain ⟨quote,same,uniform⟩:=buy m₁
  refine ⟨quote,?_,uniform,jets⟩
  rw [same]
  exact law

theorem OriginalQuadraticFixedMomentSamplingAtMode.quote_sampling {holdPivot:Bool} {r tol:ℝ}
    (sample:OriginalQuadraticFixedMomentSamplingAtMode (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met)
      (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g)
      (spray:=spray) (q:=q) (fields:=fields) holdPivot r tol) :
    OriginalMaterialQuoteSamplingAtMode (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met)
      (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g)
      (spray:=spray) (q:=q) (fields:=fields) holdPivot true r tol true := by
  obtain ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,jets,physical,hp,γ,hγ,scalar,hs,
    quotes,quadratics⟩:=sample
  obtain ⟨M,hM,law,buy⟩:=quotes
  refine ⟨orbit,recover,full,book,δ,hδ,small,A,fit,⟨cash,quadratics⟩,physical,hp,γ,hγ,scalar,hs,?_⟩
  intro m₁
  obtain ⟨quote,same,uniform⟩:=buy m₁
  refine ⟨quote,?_,uniform,jets⟩
  rw [same]
  exact law

def OriginalMaterialQuoteSamplingWithShell (sampleAll:Bool) (radius tolerance:ℝ) : Prop :=
  originalTerminalOrbitBook (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius ∧
  originalNominalKernelAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart radius tolerance ∧
  originalFullRankAllowance (qFrame:=qFrame) (q:=q) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart tolerance ∧
  ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies radius,
    ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤radius,∃ A:book.Anchors δ₁ hδ small,
      tolerance≤δ₁/8 ∧ A.sampledBookPricesAt true true ∧ book.originalOuterShell ∧
      ∃ physical>0,∃ γ>0,∃ scalar>0,∀ m₁:ℕ,
        ∃ quote:A.WeakMaterialQuote tolerance physical γ scalar m₁,quote.AngularStageLaw (anchors:=A) sampleAll

theorem OriginalQuadraticFixedMomentSamplingWithShell.quote_sampling {r tol:ℝ}
    (sample:OriginalQuadraticFixedMomentSamplingWithShell (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met)
      (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g)
      (spray:=spray) (q:=q) (fields:=fields) r tol) :
    OriginalMaterialQuoteSamplingWithShell (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met)
      (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g)
      (spray:=spray) (q:=q) (fields:=fields) true r tol := by
  obtain ⟨orbit,recover,full,book,δ,hδ,small,A,fit,cash,jets,physical,hp,γ,hγ,scalar,hs,
    quotes,quadratics,shell⟩:=sample
  obtain ⟨M,hM,law,buy⟩:=quotes
  refine ⟨orbit,recover,full,book,δ,hδ,small,A,fit,⟨cash,quadratics⟩,shell,physical,hp,γ,hγ,scalar,hs,?_⟩
  intro m₁
  obtain ⟨quote,same,uniform⟩:=buy m₁
  refine ⟨quote,?_,uniform,jets⟩
  rw [same]
  exact law


#print axioms OriginalTerminalTemplates.Anchors.sampledBookPricesAt
#print axioms OriginalTerminalTemplates.Anchors.sampledBookPricesAt.gaussian
#print axioms OriginalMaterialQuoteSamplingAtMode
#print axioms OriginalQuadraticFixedMomentSamplingAtMode.quote_sampling

include hh rawSmooth in
/-- On the selected collar, buy the prescribed extra Taylor orders from the
same scalar law. The additional amplitude ceiling can depend on the full
quote and collar. Both ceilings are enforced before the first history. -/
theorem OriginalMaterialQuoteSamplingAtMode.initial_quartic_history_at_order
    {sampleAll quadratic holdPivot:Bool} {tol:ℝ} (sample:OriginalMaterialQuoteSamplingAtMode (holdPivot:=holdPivot) (sampleAll:=sampleAll)
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol quadratic) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψₑ ε Φₑ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ A:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ A.sampledBookPricesAt quadratic holdPivot ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∀ extra : ℕ, ∃ quote:A.WeakMaterialQuote tol physical γ scalar ((chosen.block 1).grade+extra),
      quote.AngularStageLaw (anchors:=A) sampleAll ∧
      let J:=quarticFeedbackBase ((chosen.block 1).grade+extra) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∀ (par:PhysicalFeedbackParameters n 0) (bill:ℝ),0≤bill →
      ∀ ceiling : ℝ,0<ceiling →
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) ceiling
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  classical
  obtain ⟨_,_,_,book,δ₁,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,scalarPos,quotes⟩:=sample
  obtain ⟨geometry,cover⟩:=exists_original_mixed_price_geometry (atlas:=atlas) chart charts
  obtain ⟨cap₂,capPos,capOne,smoothing⟩:=exists_original_two_column_smoothing (q:=qFrame) g atlas j₀ tol tolPos
  refine ⟨book,δ₁,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,scalarPos,geometry,cover,cap₂,capPos,capOne,smoothing,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,radius,Lpos,αpos,rpos,rle,install⟩:=elect_full_quartic_polar_history_at_first_entries
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨L,α,min radius cap₂,Lpos,αpos,lt_min rpos capPos,(min_le_left _ _).trans rle,min_le_right _ _,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,observed,source,grade,collar,rooms,charge,chargePos,purchase⟩:=
    install room positive (within.trans (min_le_left _ _)) comparison velocity
  refine ⟨chosen,observed,source,grade,collar,rooms,charge,chargePos,?_⟩
  intro extra
  obtain ⟨quote,same⟩:=quotes ((chosen.block 1).grade+extra)
  refine ⟨quote,same,?_⟩
  intro J sheetFees par bill billNN ceiling ceilingPos pdeEntry
  obtain ⟨Λ,hΛ,entry,entryPos,entryOne,bufferAt,fieldsAt⟩:=quote.initial_entries (U:=collar) (names:=names) (rooms:=rooms) (anchors:=A)
    (chosen.block 0).grade L α bill room 32 αpos billNN positive.le tolPos (by norm_num)
  have density:=physicalSharedDensityEntry_spec par 32 atlas.radius sheetFees J (by norm_num) atlas.radius_pos
  obtain ⟨mc,mcPos,mcRoom,mcDensity,metric,respond⟩:=purchase entry pdeEntry entryPos (lt_min density.1 ceilingPos)
  refine ⟨Λ,hΛ,entry,entryPos,entryOne,bufferAt,fieldsAt,mc,mcPos,mcRoom,mcDensity,metric,?_⟩
  intro request req initial hp₀ G h₀
  obtain ⟨⟨firstPos,requested,geometryPaid,sourcePaid,budgets⟩,history⟩:=respond request req
  refine ⟨⟨firstPos,requested,geometryPaid,sourcePaid,?_⟩,history⟩
  intro budget sameZero
  obtain ⟨fixed,state⟩:=budgets budget sameZero
  refine ⟨fixed,?_⟩
  intro amplitude ampPos reached
  have paid:=state amplitude reached
  exact ⟨paid.1,paid.2,(density.2 amplitude ampPos (paid.2.trans (min_le_left _ _))).2⟩

#print axioms OriginalMaterialQuoteSamplingAtMode.initial_quartic_history_at_order

include hh rawSmooth in
/-- On the selected collar, buy the prescribed extra Taylor orders from the
same scalar law. The additional amplitude ceiling can depend on the full
quote and collar. Both ceilings are enforced before the first history. -/
theorem OriginalMaterialQuoteSamplingWithShell.initial_quartic_history_at_order
    {sampleAll:Bool} {tol:ℝ} (sample:OriginalMaterialQuoteSamplingWithShell (sampleAll:=sampleAll)
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψₑ ε Φₑ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ A:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ A.sampledBookPricesAt true true ∧ book.originalOuterShell ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∀ extra : ℕ, ∃ quote:A.WeakMaterialQuote tol physical γ scalar ((chosen.block 1).grade+extra),
      quote.AngularStageLaw (anchors:=A) sampleAll ∧
      let J:=quarticFeedbackBase ((chosen.block 1).grade+extra) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∀ (par:PhysicalFeedbackParameters n 0) (bill:ℝ),0≤bill →
      ∀ ceiling : ℝ,0<ceiling →
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) ceiling
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  classical
  obtain ⟨_,_,_,book,δ₁,hδ,small,A,fit,cash,shell,physical,hp,γ,hγ,scalar,scalarPos,quotes⟩:=sample
  obtain ⟨geometry,cover⟩:=exists_original_mixed_price_geometry (atlas:=atlas) chart charts
  obtain ⟨cap₂,capPos,capOne,smoothing⟩:=exists_original_two_column_smoothing (q:=qFrame) g atlas j₀ tol tolPos
  refine ⟨book,δ₁,hδ,small,A,fit,cash,shell,physical,hp,γ,hγ,scalar,scalarPos,geometry,cover,cap₂,capPos,capOne,smoothing,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,radius,Lpos,αpos,rpos,rle,install⟩:=elect_full_quartic_polar_history_at_first_entries
    (hh:=hh) (seed:=seed) (spray:=spray) (q:=q) (rawSmooth:=rawSmooth) (core:=core)
    (copies:=copies) (atlas:=atlas) (names:=names) shapeOrder unitCutoff refSmooth refImm regular
    ranged hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨L,α,min radius cap₂,Lpos,αpos,lt_min rpos capPos,(min_le_left _ _).trans rle,min_le_right _ _,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,observed,source,grade,collar,rooms,charge,chargePos,purchase⟩:=
    install room positive (within.trans (min_le_left _ _)) comparison velocity
  refine ⟨chosen,observed,source,grade,collar,rooms,charge,chargePos,?_⟩
  intro extra
  obtain ⟨quote,same⟩:=quotes ((chosen.block 1).grade+extra)
  refine ⟨quote,same,?_⟩
  intro J sheetFees par bill billNN ceiling ceilingPos pdeEntry
  obtain ⟨Λ,hΛ,entry,entryPos,entryOne,bufferAt,fieldsAt⟩:=quote.initial_entries (U:=collar) (names:=names) (rooms:=rooms) (anchors:=A)
    (chosen.block 0).grade L α bill room 32 αpos billNN positive.le tolPos (by norm_num)
  have density:=physicalSharedDensityEntry_spec par 32 atlas.radius sheetFees J (by norm_num) atlas.radius_pos
  obtain ⟨mc,mcPos,mcRoom,mcDensity,metric,respond⟩:=purchase entry pdeEntry entryPos (lt_min density.1 ceilingPos)
  refine ⟨Λ,hΛ,entry,entryPos,entryOne,bufferAt,fieldsAt,mc,mcPos,mcRoom,mcDensity,metric,?_⟩
  intro request req initial hp₀ G h₀
  obtain ⟨⟨firstPos,requested,geometryPaid,sourcePaid,budgets⟩,history⟩:=respond request req
  refine ⟨⟨firstPos,requested,geometryPaid,sourcePaid,?_⟩,history⟩
  intro budget sameZero
  obtain ⟨fixed,state⟩:=budgets budget sameZero
  refine ⟨fixed,?_⟩
  intro amplitude ampPos reached
  have paid:=state amplitude reached
  exact ⟨paid.1,paid.2,(density.2 amplitude ampPos (paid.2.trans (min_le_left _ _))).2⟩

#print axioms OriginalMaterialQuoteSamplingWithShell.initial_quartic_history_at_order


include hh rawSmooth in
/-- On the selected collar, buy the prescribed extra Taylor orders from the
same scalar law. The additional amplitude ceiling can depend on the full
quote and collar. Both ceilings are enforced before the first history. -/
theorem OriginalMaterialQuoteSamplingAt.initial_quartic_history_at_order
    {sampleAll quadratic:Bool} {tol:ℝ} (sample:OriginalMaterialQuoteSamplingAt (sampleAll:=sampleAll)
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol quadratic) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψₑ ε Φₑ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ A:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ A.sampledBookPrices quadratic ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∀ extra : ℕ, ∃ quote:A.WeakMaterialQuote tol physical γ scalar ((chosen.block 1).grade+extra),
      quote.AngularStageLaw (anchors:=A) sampleAll ∧
      let J:=quarticFeedbackBase ((chosen.block 1).grade+extra) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∀ (par:PhysicalFeedbackParameters n 0) (bill:ℝ),0≤bill →
      ∀ ceiling : ℝ,0<ceiling →
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) ceiling
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  exact OriginalMaterialQuoteSamplingAtMode.initial_quartic_history_at_order (holdPivot:=false) (sampleAll:=sampleAll) (quadratic:=quadratic) (hh:=hh) (rawSmooth:=rawSmooth)
    (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact unitCutoff
    refSmooth refImm regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices

include hh rawSmooth in
/-- On the selected collar, buy the prescribed extra Taylor orders from the
same scalar law. The additional amplitude ceiling can depend on the full
quote and collar. Both ceilings are enforced before the first history. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history_at_order
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψₑ ε Φₑ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ A:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ A.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∀ extra : ℕ, ∃ quote:A.WeakMaterialQuote tol physical γ scalar ((chosen.block 1).grade+extra),
      A.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let J:=quarticFeedbackBase ((chosen.block 1).grade+extra) (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∀ (par:PhysicalFeedbackParameters n 0) (bill:ℝ),0≤bill →
      ∀ ceiling : ℝ,0<ceiling →
      let pdeEntry:=min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) ceiling
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  exact OriginalMaterialQuoteSamplingAt.initial_quartic_history_at_order (hh:=hh) (rawSmooth:=rawSmooth)
    (seed:=seed) (core:=core) (copies:=copies) sample.quote_sampling tolPos charts compact unitCutoff
    refSmooth refImm regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices

include hh rawSmooth in
/-- Apply the scalar law of the marked source to the chosen first quote and every subsequent correction block. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψₑ ε Φₑ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ A:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ A.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:A.WeakMaterialQuote tol physical γ scalar (chosen.block 1).grade,
      A.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∀ (par:PhysicalFeedbackParameters n 0) (bill:ℝ),0≤bill →
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  obtain ⟨book,δ₁,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,scalarPos,geometry,cover,
    cap₂,capPos,capOne,smoothing,program⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history_at_order
      (hh:=hh) (rawSmooth:=rawSmooth) (seed:=seed) (core:=core) (copies:=copies)
      sample tolPos charts compact unitCutoff refSmooth refImm regular ranged hsf hds hd outer layer
      (@firsts) hn hz solved prices
  refine ⟨book,δ₁,hδ,small,A,fit,cash,physical,hp,γ,hγ,scalar,scalarPos,geometry,cover,
    cap₂,capPos,capOne,smoothing,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,radius,hL,hα,hr,hrOne,hrSmooth,install⟩:=program shapeOrder
  refine ⟨L,α,radius,hL,hα,hr,hrOne,hrSmooth,?_⟩
  intro room positive within comparison velocity
  obtain ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,pick⟩:=
    install room positive within comparison velocity
  obtain ⟨quote,allStages,enter⟩:=pick 0
  refine ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,?_⟩
  intro J sheetFees par bill billNN pdeEntry
  have pos:0<pdeEntry:=(physicalSharedDensityEntry_spec par 32 atlas.radius sheetFees J
    (by norm_num) atlas.radius_pos).1
  have hmin : min (physicalSharedDensityEntry par 32 atlas.radius sheetFees J) pdeEntry=pdeEntry :=
    min_self pdeEntry
  simpa only [hmin] using enter par bill billNN pdeEntry pos

include hh rawSmooth in
/-- Purchase a quartic history from the original weak sampling book.
The scalar and physical coordinate margin precede every held strength.
The selected block of index one specifies the return order, and the
installed block of index zero specifies the actual smoothing kernel. -/
theorem OriginalWeakGaussianSamplingAt.initial_quartic_history
    {tol:ℝ} (sample:OriginalWeakGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψₑ ε Φₑ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ A:book.Anchors δ₁ hδ small,
      ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:A.WeakMaterialQuote tol physical γ scalar (chosen.block 1).grade,
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∀ (par:PhysicalFeedbackParameters n 0) (bill:ℝ),0≤bill →
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α bill room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            OriginalTightFeedbackHistory (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (analytic:=initial)
              (hα:=hp) (guard:=room) (hg:=positive) (U:=collar) (names:=names) (rooms:=rooms)
              L α axisPrice initialPrice fullOrder G charge fund upper lower stages
              column bill hist fees held τ t A fee η u pl := by
  have ready:=OriginalWeakGaussianSamplingAt.with_all_stage_material_quotes
    (rawSmooth:=rawSmooth) tolPos charts fields.1 hd hsf hds solved.2.1 compact sample
  obtain ⟨book,δ₁,hδ,small,A,_,_,physical,hp,γ,hγ,scalar,scalarPos,geometry,cover,_,_,_,_,program⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) ready tolPos charts compact unitCutoff refSmooth refImm regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices
  refine ⟨book,δ₁,hδ,small,A,physical,hp,γ,hγ,scalar,scalarPos,geometry,cover,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,radius,hL,hα,hr,smallR,_,respond⟩:=program shapeOrder
  refine ⟨L,α,radius,hL,hα,hr,smallR,?_⟩
  intro room positive fits comparison velocity
  obtain ⟨chosen,observed,source,grade,collar,rooms,charge,pos,quote,_,history⟩:=
    respond room positive fits comparison velocity
  exact ⟨chosen,observed,source,grade,collar,rooms,charge,pos,quote,history⟩

include hh rawSmooth in
/-- Use the pre-request curvature price on the already selected collar to
install a quartic trajectory with both first-stage caps and the original
Gaussian source at every later stage. -/
theorem OriginalAllStageQuotedGaussianSamplingAt.quoted_quartic_windows
    {tol:ℝ} (sample:OriginalAllStageQuotedGaussianSamplingAt
      (j₀:=j₀) (basis₀:=basis₀) (chart:=chart) (met:=met) (eb:=eb) (laws:=laws)
      (bodies:=bodies) (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=q)
      (fields:=fields) r tol) (tolPos:0<tol)
    (charts:∀i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (compact:∀i l k,IsCompact (bodies i l k))
    (metricPos:∀Q:Vg,Q≠0→0<met Q Q) (isHaar:∀i l k,(laws i l k).IsAddHaarMeasure)
    (mass:∀i l k,0<laws i l k (bodies i l k))
    (unitCutoff : ∀ i y,|atlas.cutoff i y|≤1)
    (refSmooth : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (refImm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (rad:ℝ) (geom:ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot:OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B refImm q)
    (regular : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (χ i)) (ranged : ∀ i,range (χ i)⊆Icc 0 1)
    (hsf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i)) (outer : ∀ i,tsupport (d i)⊆interior {x | ds i x=1})
    (layer : ∀ j,tsupport (d j)⊆interior {x | χ j x=1} ∧ tsupport (χ j)⊆interior {x | ds j x=1})
    (firsts : WholePaymentFirsts «D» z m raw sf d ds C code ψₑ ε Φₑ)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (solved : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (prices : HistoryCoordinates.GraphDebitPrices «D» raw z m ρ sf θ d ds ε δ C code g g₀ h₇ height s dist cb db lim χ weight weak fields)
    : ∃ book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
        (fields:=fields) j₀ basis₀ chart met eb laws bodies r,
      ∃ δ₁:ℝ,∃ hδ:0<δ₁,∃ small:δ₁≤r,∃ bank:book.Anchors δ₁ hδ small,
      tol≤δ₁/8 ∧ bank.PrepaidGaussianBounds 3 ∧ ∃ physical>0,∃ γ>0,∃ scalar>0,∃ geometry:MixedPriceGeometry atlas,
      (∀i,originalCutoffBody atlas chart i⊆interior (geometry.window i)) ∧
      ∃ cap₂>(0:ℝ),cap₂≤1 ∧ OriginalTwoColumnSmoothing (q:=qFrame) g atlas j₀ tol cap₂ ∧
      ∀shapeOrder:ℕ,let fullOrder:=max shapeOrder (physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1)
      ∃ L α radius : ℝ,0<L ∧ 0<α ∧ 0<radius ∧ radius≤1 ∧ radius≤cap₂ ∧
      ∀ room : ℝ,∀ positive : 0<room,room≤radius → ∀ comparison velocity : ℕ → ℝ≥0,
      ∃ chosen : PhysicalTransferBlocks atlas,ObservedQuarticBlockPrices chosen comparison velocity ∧
      (∀ r,CorrectionSourceObservation atlas (chosen.block r)
        (quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r))) ∧
      (let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
       ∀ r,firstMeasuredFeedbackOrder chosen G r=
        quarticFeedbackOrder (chosen.block (r+1)).grade (nativeGridFeedbackDepth n r)) ∧
      ∃ collar : PrefixChartCollars atlas bCount,
      ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch f),∃ charge>(0:ℝ),
      ∃ quote:bank.WeakMaterialQuote tol physical γ scalar (chosen.block 1).grade,
      bank.AllStageMaterialLaw (max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1) (γ/2) scalar ∧
      let J:=quarticFeedbackBase (chosen.block 1).grade (nativeGridFeedbackDepth n 0) (0:Fin 2).castSucc+3
      let sheetFees:=quote.solvedSourceFees geometry
      ∃ early>0,∀ par:PhysicalFeedbackParameters n 0,
      let pdeEntry:=physicalSharedDensityEntry par 32 atlas.radius sheetFees J
      ∃ Λ≥0,∃ geometricEntry>0,geometricEntry≤1 ∧
        (∀h w:ℝ,0<h→h≤geometricEntry→0<w→w≤1→2*(w*h^(blockExponent 0/2048))≤atlas.radius) ∧
        (∀ H:ℝ,0≤H→∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
          (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast)
          quote.K r quote.η (1+32) Λ geometricEntry H maxμ) ∧
      ∃ mc:ℝ,∃ mcPos:0<mc,mc≤geometricEntry ∧ mc≤pdeEntry ∧ WeightMetricAllowance g atlas mc ∧
      ∀ request:ℕ→ℝ,∀ req:∀ j,0<request j,
        let initial:=weightInitialAllowance request mc
        let hp:=weightInitialAllowance_pos req mcPos
        let G:=max (fullOrder+1) (max 2 (max (chosen.block 0).grade (chosen.block 1).grade))
        let h₀ := installedQuarticAmplitude atlas chosen initial room positive
        (0<h₀ ∧ h₀≤request 0 ∧ h₀≤geometricEntry ∧ h₀≤pdeEntry ∧
          ∀ budget:ℕ→ℝ,budget 0=initial 0 →
            installedQuarticAmplitude atlas chosen budget room positive=h₀ ∧
            ∀ amplitude:ℝ,0<amplitude→amplitude≤installedQuarticAmplitude atlas chosen budget room positive →
              amplitude≤geometricEntry ∧ amplitude≤pdeEntry ∧
              128*physicalSharedTailPrice J sheetFees*amplitude^(par.β+par.η)≤1/2) ∧ ∃ minimum≥(1:ℝ),∀ held≥minimum,
          ∃ axisPrice>(0:ℝ),∃ initialPrice≥(2:ℝ),∃ upper : ℝ,∃ lower>0,∃ stages>0,∃ column>0,∃ fund>0,∃ hist : «ι» → HistoryPrices,
          ∃ fees : «ι» → FundedShapeCaps,∃ bill≥(0:ℝ),
          ∃ H>0,∃ maxμ>0,rooms.FirstSpatialBand (g:=g) (j₀:=j₀) (qFrame:=qFrame)
            (chosen.block 0).grade J L α early room 1 (tol+quote.Kfast) (tol+quote.Kfast) quote.K r quote.η
            (1+32) Λ geometricEntry H maxμ ∧
          ∀ ratioCap>(0:ℝ),∀ amplitudeCap>(0:ℝ),∃ τ∈Ioc (0:ℝ) 1,τ≤ratioCap ∧
          ∃ t : Fin (bCount+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA>(0:ℝ),maxA≤amplitudeCap ∧
          ∃ fee>0,∀ A∈Ioo (0:ℝ) maxA,∃ η∈Ioc (0:ℝ) (1/4),∃ u : M → Amb,
            ∃ pl : OriginalGraphAt g₀ g h₇ height s dist cb db lim f ((debit held τ t).family A) A fee η u,
            0<A*totalRatio τ t ∧ A*totalRatio τ t≤1 ∧ A*totalRatio τ t≤maxμ ∧
            quote.QuarticWindows (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
              (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen)
              (U:=collar) (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl)
              (strength:=held) (τ:=τ) (A:=A) (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
              32 initial hp room positive L α axisPrice initialPrice fullOrder G upper lower stages column bill hist fees := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap₂,capOne,smoothColumns,program⟩:=
    OriginalAllStageQuotedGaussianSamplingAt.initial_quartic_history (hh:=hh) (rawSmooth:=rawSmooth)
      (seed:=seed) (core:=core) (copies:=copies) sample tolPos charts compact unitCutoff refSmooth refImm
      regular ranged hsf hds hd outer layer (@firsts) hn hz solved prices
  have sampling:OriginalGaussianSamplingAt (j₀:=j₀) (basis₀:=basis₀) (chart:=chart)
      (met:=met) (eb:=eb) (laws:=laws) (bodies:=bodies) (names:=names) (atlas:=atlas)
      (g:=g) (spray:=spray) (q:=q) (fields:=fields) r tol:=
    ⟨sample.1,sample.2.1,sample.2.2.1,book,δ₁,hδ,small,bank,fit,cash⟩
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap₂,capOne,smoothColumns,?_⟩
  intro shapeOrder fullOrder
  obtain ⟨L,α,roomCap,hL,hα,hroom,roomOne,roomSmooth,install⟩:=program shapeOrder
  refine ⟨L,α,roomCap,hL,hα,hroom,roomOne,roomSmooth,?_⟩
  intro guard hg fits comparison velocity
  obtain ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,enter⟩:=
    install guard hg fits comparison velocity
  refine ⟨chosen,ordinary,source,grade,collar,rooms,charge,hcharge,quote,allStages,?_⟩
  intro J sheetFees
  have fullPositive:1≤fullOrder:=by
    exact (show 1≤physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1 by omega).trans (le_max_right _ _)
  obtain ⟨needed,neededOne,early,hEarly,terminal⟩:=
    original_fixed_collar_curvature_purchase (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=collar) (names:=names) (rooms:=rooms)
      j₀ basis₀ refSmooth refImm solved hd hsf hds fields.1 chart charts tol tolPos tol tolPos
      fullOrder (max 1 (J+513)) fullPositive charge hcharge.le regular ranged outer layer
  refine ⟨early,hEarly,?_⟩
  intro par pdeEntry
  obtain ⟨Λ,hΛ,entry,hEntry,entryOne,bufferAt,fieldAt,mc,hmc,mcGeo,mcPDE,metric,respond⟩:=enter par early hEarly.le
  refine ⟨Λ,hΛ,entry,hEntry,entryOne,bufferAt,fieldAt,mc,hmc,mcGeo,mcPDE,metric,?_⟩
  intro request req initial hp G h₀
  obtain ⟨num,minimum,hmin,historyAt⟩:=respond request req
  refine ⟨num,max minimum needed,hmin.trans (le_max_left _ _),?_⟩
  intro held hheld
  have oldMin:minimum≤held:=(le_max_left _ _).trans hheld
  have newMin:needed≤held:=(le_max_right _ _).trans hheld
  obtain ⟨axis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,bill,hb,buy⟩:=
    historyAt held oldMin
  have gradePaid:max 1 (J+513)+1≤G:=by
    have exactGrade:J+513+1≤G:=physical_first_curvature_grade (blocks:=chosen) ordinary shapeOrder
    omega
  obtain ⟨H,hH,priced⟩:=terminal chosen initial hp guard hg G (le_max_left _ _) gradePaid held newMin
    L α axis initialPrice upper lower stages column bill fund haxis.le
    (by linarith only [hi]) hl hst.le hcol.le hb hist fees buy
  obtain ⟨maxμ,hμ,firstBand⟩:=fieldAt H hH.le
  refine ⟨axis,haxis,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,
    fees,bill,hb,H,hH,maxμ,hμ,firstBand,?_⟩
  intro ratioCap hr amplitudeCap ha
  obtain ⟨τ,hτ,tauCap,t,ht,maxA,hA,amax,fee,hfee,pick⟩:=
    priced ratioCap hr (min amplitudeCap (min 1 maxμ)) (lt_min ha (lt_min zero_lt_one hμ))
  refine ⟨τ,hτ,tauCap,t,ht,maxA,hA,amax.trans (min_le_left _ _),fee,hfee,?_⟩
  intro amplitude ha
  obtain ⟨η,hη,u,pl,receipt⟩:=pick amplitude ha
  have ratioPos:0<totalRatio τ t:=mul_pos hτ.1 (Finset.prod_pos (fun i _=>(ht i).1))
  have ratioOne:totalRatio τ t≤1:=
    (mul_le_of_le_one_right hτ.1.le
      (Finset.prod_le_one₀ (fun j _=>(ht j).1.le) (fun j _=>(ht j).2))).trans hτ.2
  have ampCap:amplitude≤min 1 maxμ:=ha.2.le.trans (amax.trans (min_le_right _ _))
  have μpos:=mul_pos ha.1 ratioPos
  have μle:=mul_le_of_le_one_right ha.1.le ratioOne
  have μone:amplitude*totalRatio τ t≤1:=μle.trans (ampCap.trans (min_le_left _ _))
  have μmax:amplitude*totalRatio τ t≤maxμ:=μle.trans (ampCap.trans (min_le_right _ _))
  refine ⟨η,hη,u,pl,μpos,μone,μmax,?_⟩
  exact quote.windows_of_priced_history (anchors:=bank) (hh:=hh) (seed:=seed) (spray:=spray) (q:=q)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (blocks:=chosen) (U:=collar)
    (names:=names) (rooms:=rooms) (schedule:=t) (pl:=pl) (strength:=held) (τ:=τ) (A:=amplitude)
    (price:=fee) (η:=η) (u:=u) (charge:=charge) (fund:=fund)
    charts refSmooth solved (hmin.trans oldMin) ranged (fun i=>(layer i).1) refImm rad geom rot
    hd hsf hds fields.1 L α hα metricPos isHaar compact mass cash tol tolPos fit
    initial hp guard hg axis initialPrice fullOrder G upper lower stages column bill hist fees
    comparison velocity ordinary allStages 32 early Λ entry H maxμ entryOne bufferAt firstBand
    μpos μone μmax num.2.2.1 sampling cap₂ (fits.trans roomSmooth) smoothColumns grade receipt

end InitialDensityPurchase
end
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
