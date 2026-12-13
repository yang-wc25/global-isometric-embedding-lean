import CriticalEmbedding.Coefficients.Shape.SmoothedHistory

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

section AngularProductLaw

open MeasureTheory MeasureTheory.Measure Endpoint
open scoped ENNReal NNReal

variable {s : ℕ} (dim : Fin s→ℕ)
local notation:max "Z" j:arg => NativeMarkSource 96 (dim j)
local notation "ProductSource" => ((j : Fin s) → Z j)
variable (law : ∀ j,Measure (NativeMarkSource 96 (dim j))) (body : ∀ j,Set (NativeMarkSource 96 (dim j)))

/-- The finite product uses independent copies of the very angular variables
of the elected sheets. A label reads just its own projection. -/
def materialProductBody : Set ProductSource := Set.univ.pi body

theorem materialProductBody_compact (compact : ∀ j,IsCompact (body j)) :
    IsCompact (materialProductBody dim body) := isCompact_univ_pi compact

def materialSheetKey (j : Fin s) (p : materialProductBody dim body) : body j :=
  ⟨p.val j,p.property j (mem_univ j)⟩

theorem materialSheetKey_continuous (j : Fin s) : Continuous (materialSheetKey dim body j) :=
  ((continuous_apply j).comp continuous_subtype_val).subtype_mk _

/-- The mass of the unused factors is the only multiplier in the pushforward
of the original compact product measure. -/
def materialOtherMass (j : Fin s) : ℝ≥0∞ :=
  ∏ k∈Finset.univ.erase j,law k (body k)

theorem materialProduct_marginal
    [∀ j,(law j).IsAddHaarMeasure] (compact : ∀ j,IsCompact (body j)) (j : Fin s) :
    (compactMaterialHaar (materialProductBody dim body) (Measure.pi law)).map (materialSheetKey dim body j)=
      materialOtherMass dim law body j • compactMaterialHaar (body j) (law j) := by
  let K := materialProductBody dim body
  let σ := compactMaterialHaar K (Measure.pi law)
  let pr := materialSheetKey dim body j
  let h := MeasurableEmbedding.subtypeVal (compact j).measurableSet
  have product := (compactMaterialHaar_spec K (Measure.pi law) (materialProductBody_compact dim body compact)).2
  have single := (compactMaterialHaar_spec (body j) (law j) (compact j)).2
  let c := materialOtherMass dim law body j
  have ids : (Subtype.val : body j → Z j) ∘ pr =
      (Function.eval j : ProductSource→Z j) ∘ (Subtype.val : K→ProductSource) := rfl
  have read : ((σ.map pr).map (Subtype.val : body j→Z j)) =
      c • (law j).restrict (body j) := by
    rw [Measure.map_map h.measurable (materialSheetKey_continuous dim body j).measurable,ids,
      ←Measure.map_map (measurable_pi_apply j) measurable_subtype_coe,product]
    change ((Measure.pi law).restrict (Set.univ.pi body)).map (Function.eval j) = _
    rw [Measure.restrict_pi_pi,Measure.pi_map_eval]
    simp only [Measure.restrict_apply_univ,c,materialOtherMass]
  apply h.map_injective
  rw [Measure.map_smul _ h.measurable.aemeasurable,single]
  exact read

theorem materialOtherMass_regular [∀ j,(law j).IsAddHaarMeasure]
    (compact : ∀ j,IsCompact (body j)) (mass : ∀ j,0<law j (body j)) (j : Fin s) :
    materialOtherMass dim law body j≠0 ∧ materialOtherMass dim law body j≠⊤ := by
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun k _ => (mass k).ne'),?_⟩
  exact (ENNReal.prod_lt_top (fun k _ => (compact k).measure_lt_top)).ne

/-- This constant density restores the original unnormalised Haar integral
on a label even when the compact angular factors have different masses. -/
def materialProductWeight (j : Fin s) : ℝ≥0 := ((materialOtherMass dim law body j)⁻¹).toNNReal

def materialProductLaw (j : Fin s) : Measure (materialProductBody dim body) :=
  (compactMaterialHaar (materialProductBody dim body) (Measure.pi law)).withDensity
    (fun _ => (materialProductWeight dim law body j : ℝ≥0∞))

theorem materialProductLaw_project [∀ j,(law j).IsAddHaarMeasure]
    (compact : ∀ j,IsCompact (body j)) (mass : ∀ j,0<law j (body j)) (j : Fin s) :
    (materialProductLaw dim law body j).map (materialSheetKey dim body j)=compactMaterialHaar (body j) (law j) := by
  let c := materialOtherMass dim law body j
  have hc := materialOtherMass_regular dim law body compact mass j
  have coeff : (materialProductWeight dim law body j : ℝ≥0∞)=c⁻¹ :=
    ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hc.1)
  unfold materialProductLaw
  rw [withDensity_const,Measure.map_smul _ (materialSheetKey_continuous dim body j).measurable.aemeasurable,
    materialProduct_marginal dim law body compact,smul_smul,coeff,ENNReal.inv_mul_cancel hc.1 hc.2,one_smul]

end AngularProductLaw

section CommonMaterialMenu

open MeasureTheory Endpoint
open scoped ENNReal NNReal

variable {h : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M→CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  {N : NormalMeanChart S h F e σ} {H : Type*} {y : (CriticalEmbedding.E n)}
  {μ : H→∀ k,Measure (NativeMarkSource 96 k)} {body : H→∀ k,Set (NativeMarkSource 96 k)}
  (P : MaterialHaarRoom μ body N y)
local notation "laws" => (fun j : Fin P.count => μ (P.sheet j) (P.arity j))
local notation "bodies" => (fun j : Fin P.count => body (P.sheet j) (P.arity j))

abbrev MaterialHaarRoom.commonBody := materialProductBody P.arity bodies

def MaterialHaarRoom.commonHaar := Measure.pi laws

def MaterialHaarRoom.key (j : Fin P.count) := materialSheetKey P.arity bodies j

def MaterialHaarRoom.density (j : Fin P.count) := materialProductWeight P.arity laws bodies j

def MaterialHaarRoom.commonLaw (j : Fin P.count) : Measure P.commonBody :=
  materialProductLaw P.arity laws bodies j

variable (haar : ∀ j,(μ (P.sheet j) (P.arity j)).IsAddHaarMeasure) (compact : ∀ j,IsCompact (body (P.sheet j) (P.arity j)))

include haar compact in
theorem MaterialHaarRoom.law_projection (j : Fin P.count) :
    (P.commonLaw j).map (P.key j)=P.sheetLaw j := by
  letI (k : Fin P.count) : (laws k).IsAddHaarMeasure := haar k
  have positive (k : Fin P.count) : 0<laws k (bodies k) := by
    have push := congrArg (fun ν : Measure (NativeMarkSource 96 (P.arity k)) => ν univ)
      (compactMaterialHaar_spec (bodies k) (laws k) (compact k)).2
    have total : P.sheetLaw k univ=laws k (bodies k) := by
      simpa [MaterialHaarRoom.sheetLaw,Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
        Measure.restrict_apply_univ] using push
    exact total ▸ P.mass k
  exact materialProductLaw_project P.arity laws bodies compact positive j

include haar compact in
theorem MaterialHaarRoom.density_strict (j:Fin P.count) : 0<(P.density j:ℝ) := by
  have h : P.density j≠0 := by
    intro z
    have erased : P.commonLaw j=0 := by
      change (compactMaterialHaar P.commonBody P.commonHaar).withDensity
        (fun _=>(P.density j:ℝ≥0∞))=0
      simp [z]
    have eq:=congrArg (fun ν:Measure ↥(bodies j)=>ν univ)
      (P.law_projection haar compact j)
    rw [erased,Measure.map_zero] at eq
    exact (P.mass j).ne' eq.symm
  exact_mod_cast (pos_iff_ne_zero.mpr h)

include haar compact in
theorem MaterialHaarRoom.common_integrable (z : Model) (hz : z∈P.window) (j : Fin P.count) :
    Integrable (fun t => N.primaryIntegrand z (P.mark j z (P.key j t))) (P.commonLaw j) := by
  have own := P.integrable z hz j
  change Integrable (fun t => N.primaryIntegrand z (P.mark j z t)) (P.sheetLaw j) at own
  rw [←P.law_projection haar compact j] at own
  exact own.comp_measurable (materialSheetKey_continuous P.arity bodies j).measurable

def MaterialHaarRoom.commonMenu (z : Model) (hz : z∈P.window) :
    PhysicalMeanMenu N z (P.inDomain hz) P.commonBody where
  count:=P.count
  count_pos:=P.positiveCount
  dim:=n
  coordinates:=(P.graph.fiberEquiv z (P.inGraph hz)).symm.trans P.coordinates
  law:=P.commonLaw
  mark:=fun j t => P.mark j z (P.key j t)
  integrable:=P.common_integrable haar compact z hz

theorem MaterialHaarRoom.common_column (z : Model) (hz : z∈P.window) (j : Fin P.count) :
    (P.commonMenu haar compact z hz).column j=(P.menu z hz).column j := by
  rw [P.menu_column z hz]
  change (∫ t,N.primaryIntegrand z (P.mark j z (P.key j t)) ∂(P.commonLaw j))=
    ∫ t,N.primaryIntegrand z (P.mark j z t) ∂(P.sheetLaw j)
  rw [←P.law_projection haar compact j]
  have integ : Integrable (fun t => N.primaryIntegrand z (P.mark j z t)) ((P.commonLaw j).map (P.key j)) := by
    rw [P.law_projection haar compact j]
    exact P.integrable z hz j
  exact (integral_map (materialSheetKey_continuous P.arity bodies j).measurable.aemeasurable
    integ.aestronglyMeasurable).symm

theorem MaterialHaarRoom.common_vector (z : Model) (hz : z∈P.window) (j : Fin P.count) :
    (P.commonMenu haar compact z hz).vector j=P.vector z j := by
  rw [P.vector_eq z hz]
  change _ ((N.projectMean z (P.inDomain hz)) ((P.commonMenu haar compact z hz).column j))=
    _ ((N.projectMean z (P.inDomain hz)) ((P.menu z hz).column j))
  rw [P.common_column haar compact z hz j] <;> rfl

theorem MaterialHaarRoom.common_signed (z : Model) (hz : z∈P.window)
    (sign : (P.menu z hz).Signed) : (P.commonMenu haar compact z hz).Signed := by
  intro v hv
  obtain ⟨j,hj⟩ := sign v hv
  refine ⟨j,?_⟩
  rw [P.common_vector haar compact z hz j,P.vector_eq z hz j]
  exact hj

include haar compact in
/-- Mass of the unnormalised product law used by the common material
source and its compensating density on each sheet. -/
theorem MaterialHaarRoom.product_masses :
    (compactMaterialHaar P.commonBody P.commonHaar).real univ =
      ∏j,(laws j).real (bodies j) ∧
    ∀j,(P.density j:ℝ) = ∏k∈Finset.univ.erase j,((laws k).real (bodies k))⁻¹ := by
  classical
  letI (j:Fin P.count) : (laws j).IsAddHaarMeasure := haar j
  have push:=congrArg (fun m:Measure ((j:Fin P.count)→NativeMarkSource 96 (P.arity j))=>m univ)
    (compactMaterialHaar_spec P.commonBody P.commonHaar (materialProductBody_compact P.arity bodies compact)).2
  have eq:(compactMaterialHaar P.commonBody P.commonHaar) univ=Measure.pi laws P.commonBody:=by
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ,MaterialHaarRoom.commonHaar] using push
  constructor
  · change ((compactMaterialHaar P.commonBody P.commonHaar) univ).toReal=_
    rw [eq,show Measure.pi laws P.commonBody = ∏j,laws j (bodies j) from Measure.pi_pi _ bodies,ENNReal.toReal_prod] <;> rfl
  · intro j
    change ((materialOtherMass P.arity laws bodies j)⁻¹).toReal=_
    simp only [materialOtherMass,ENNReal.toReal_inv,ENNReal.toReal_prod,Measure.real,Finset.prod_inv_distrib]

include haar compact in
/-- Adding the independently sampled radial interval of mass one preserves the
whole product mass and the compensating density of each original sheet. -/
theorem MaterialHaarRoom.radial_product_masses
    {y':Model} {N':NormalMeanChart S h F e σ}
    (P':MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N' y')
    (labels:Fin P.count≃Fin P'.count)
    (layout:∀j,P'.arity (labels j)=P.arity j+1 ∧ P'.sheet (labels j)=P.sheet j) :
    (compactMaterialHaar P'.commonBody P'.commonHaar).real univ=
      (compactMaterialHaar P.commonBody P.commonHaar).real univ ∧
      ∀j,(P'.density (labels j):ℝ)=(P.density j:ℝ) := by
  classical
  let old:=fun j:Fin P.count=>(laws j).real (bodies j)
  let fresh:=fun j:Fin P'.count=>(nativeRadialLaws μ (P'.sheet j) (P'.arity j)).real
      (nativeRadialBodies body (P'.sheet j) (P'.arity j))
  have newHaar (j:Fin P'.count) : (nativeRadialLaws μ (P'.sheet j) (P'.arity j)).IsAddHaarMeasure := by
    obtain ⟨l,rfl⟩:=labels.surjective j
    rw [(layout l).1,(layout l).2]
    letI: (laws l).IsAddHaarMeasure:=haar l
    exact nativeRadialLaw_haar (laws l)
  have newCompact (j:Fin P'.count) : IsCompact (nativeRadialBodies body (P'.sheet j) (P'.arity j)) := by
    obtain ⟨l,rfl⟩:=labels.surjective j
    rw [(layout l).1,(layout l).2]
    exact nativeRadialBody_compact (compact l)
  have same (j:Fin P.count) : fresh (labels j)=old j := by
    dsimp only [fresh,old]
    rw [(layout j).1,(layout j).2]
    letI: (laws j).IsAddHaarMeasure:=haar j
    let T:=(nativeRadialSourceSplit (P.arity j))
    have pre:T.symm ⁻¹' nativeRadialBody (bodies j)=bodies j ×ˢ nativeRadialInterval:=by
      ext z
      simp [nativeRadialBody,T]
    change (((laws j).prod (volume:Measure ℝ)).map T.symm (nativeRadialBody (bodies j))).toReal=_
    rw [Measure.map_apply T.symm.continuous.measurable (nativeRadialBody_compact (compact j)).measurableSet,
      pre,Measure.prod_prod,nativeRadialInterval_mass,mul_one] <;> rfl
  obtain ⟨oldMass,oldDensity⟩:=P.product_masses haar compact
  obtain ⟨newMass,newDensity⟩:=P'.product_masses newHaar newCompact
  constructor
  · rw [newMass,oldMass]
    change ∏j,fresh j=∏j,old j
    rw [←labels.prod_comp fresh]
    exact Finset.prod_congr rfl (fun j _=>same j)
  · intro j
    rw [newDensity,oldDensity]
    symm
    refine Finset.prod_bij (fun k _=>labels k) ?_ (fun _ _ _ _ eq=>labels.injective eq) ?_ ?_
    · intro k hk
      exact Finset.mem_erase.mpr ⟨fun eq=>(Finset.mem_erase.mp hk).1 (labels.injective eq),Finset.mem_univ _⟩
    · intro k hk
      refine ⟨labels.symm k,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,labels.apply_symm_apply k⟩
      intro eq
      exact (Finset.mem_erase.mp hk).1 ((labels.apply_symm_apply k).symm.trans (congrArg labels eq))
    · intro k _
      exact congrArg (fun t:ℝ=>t⁻¹) (same k).symm

end CommonMaterialMenu


section GaussianHaarPacket

open Endpoint GaussianPrimary MeasureTheory

variable {h : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  {N : NormalMeanChart S h F e σ} {H : Type*} {y : (CriticalEmbedding.E n)}
  {μ : H→∀ k,Measure (NativeMarkSource 96 k)} {body : H→∀ k,Set (NativeMarkSource 96 k)}
  (P : MaterialHaarRoom μ body N y) (j : Fin P.count)
local notation "ang" => P.original j
local notation:max "phasePoint" z:arg t:arg => (z,(ang).offset z+P.samplingRadius • ((P.key j t).val))
local notation "std" => EuclideanSpace.equiv (Fin n) ℝ
local notation:max "Hess" z:arg t:arg => (ang).angular.hessian (phasePoint z t)

/-- Keep the angular node and the radial displacement fixed while transporting
a sheet to another material point. The spatial price is the first derivative
from the already purchased joint Gaussian coefficient table. -/
theorem MaterialHaarRoom.fixed_sheet_frequency_variation
    (compactBody : ∀l, IsCompact (body (P.sheet l) (P.arity l)))
    (v : {t:ℝ // 0<t}) (J : ℕ) (order : 1≤J) (fee : ℝ)
    (K : Set Model) (compact : IsCompact K) (conv : Convex ℝ K) (inside : K⊆P.window)
    (paid : P.JointCoefficientPrice J v K fee)
    (t : body (P.sheet j) (P.arity j)) (c z : Model) (hc:c∈K) (hz:z∈K) :
    let frequency := fun x:Model=>(P.original j).frequency
      (x,(P.original j).offset x+P.samplingRadius • t.val)
    ‖frequency z-frequency c‖≤(fee/(v:ℝ))*‖z-c‖ := by
  classical
  intro frequency
  let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
  let ΘK:Set Θ:=P.commonBody
  have inhabited(l:Fin P.count):Nonempty (body (P.sheet l) (P.arity l)):=by
    obtain ⟨a,_⟩:=nonempty_of_measure_ne_zero (P.mass l).ne'
    exact ⟨a⟩
  let chosen:∀l:Fin P.count,body (P.sheet l) (P.arity l):=
    Function.update (fun l=>Classical.choice (inhabited l)) j t
  let θ:Θ:=fun l=>(chosen l).val
  have θIn:θ∈ΘK:=fun l _=>(chosen l).property
  have key:θ j=t.val:=by simp [θ,chosen]
  let «π»:Θ→L[ℝ]NativeMarkSource 96 (P.arity j):=ContinuousLinearMap.proj j
  have compactAngles:IsCompact ΘK:=materialProductBody_compact P.arity
    (fun l=>body (P.sheet l) (P.arity l)) compactBody
  obtain ⟨raw,smooth,germ,_⟩:=P.joint_polynomial_mark j «π» ΘK compactAngles (fun l hl=>hl j (mem_univ j))
    K compact inside
  let coefficient:=fun a:Θ×(ℝ×Model)=>repeatGroundCoefficient 1 (raw a)
  let values:=fun a:Θ×(ℝ×Model)=>let m:=coefficient a
    (m.frequency,(m.damping,(m.chirp,(m.realCoeff 0,m.imagCoeff 0))))
  have reg:ContDiff ℝ ∞ values:=smooth.frequency.prodMk (smooth.damping.prodMk
    (smooth.chirp.prodMk ((smooth.realCoeff 0).prodMk (smooth.imagCoeff 0))))
  have price:=paid j 1 coefficient (fun a ha u hu d=>by
    filter_upwards [germ a ha u hu d] with p hp
    exact congrArg (repeatGroundCoefficient 1) hp) 0
  let line:Set (Θ×(ℝ×Model)):=({θ}:Set Θ) ×ˢ (({0}:Set ℝ) ×ˢ K)
  have convexLine:Convex ℝ line:=(convex_singleton θ).prod ((convex_singleton (0:ℝ)).prod conv)
  have bound(a:Θ×(ℝ×Model))(ha:a∈line):‖fderiv ℝ values a‖≤fee/(v:ℝ):=by
    apply (le_div_iff₀ v.property).mpr
    have haθ:a.1=θ:=ha.1
    have b:=price.2 1 order a ⟨haθ.symm ▸ θIn, ha.2.2⟩
    simpa only [norm_iteratedFDeriv_one,pow_one,mul_comm,values] using b
  let f:=fun x:Model=>(θ,((0:ℝ),x))
  have osc:=convexLine.norm_image_sub_le_of_norm_fderiv_le
    (fun a _=>reg.differentiable (by simp) a) bound
    (show f c∈line from ⟨rfl,rfl,hc⟩) (show f z∈line from ⟨rfl,rfl,hz⟩)
  have atPoint(x:Model)(hx:x∈K):(values (f x)).1=frequency x:=by
    change (raw (θ,(0,x))).frequency=_
    rw [(germ θ θIn x hx 0).self_of_nhds]
    simp only [MaterialHaarRoom.sheetPolynomial,«π»,ContinuousLinearMap.proj_apply,
      key,one_smul,frequency]
  calc
    ‖frequency z-frequency c‖ = ‖(values (f z)-values (f c)).1‖:=by
      rw [←atPoint z hz,←atPoint c hc]
      rfl
    _ ≤ ‖values (f z)-values (f c)‖:=le_max_left _ _
    _ ≤ (fee/(v:ℝ))*‖f z-f c‖:=osc
    _ = (fee/(v:ℝ))*‖z-c‖:=by simp [f,Prod.norm_def]

/-- The augmented draw is chosen once. Its angular key and radial coefficient
remain fixed between the lattice site and the common physical reference. -/
theorem MaterialHaarRoom.radial_frequency_reference_price
    {y':Model} {N':NormalMeanChart S h F e σ}
    (P':MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N' y')
    (labels:Fin P.count≃Fin P'.count) (same:P.RadialGaussianReadings P' labels)
    (radius:P'.samplingRadius=P.samplingRadius)
    (compactBody : ∀l, IsCompact (body (P.sheet l) (P.arity l)))
    (v:{t:ℝ//0<t}) (J:ℕ) (order:1≤J) (fee:ℝ)
    (K:Set Model) (compact:IsCompact K) (conv:Convex ℝ K) (inside:K⊆P.window)
    (paid:P.JointCoefficientPrice J v K fee)
    (θ:nativeRadialBodies body (P'.sheet (labels j)) (P'.arity (labels j))) :
    ∃t:body (P.sheet j) (P.arity j),∃α∈Icc (1:ℝ) (1+P.samplingRadius),
      let bare:=fun x:Model=>(P.original j).frequency
        (x,(P.original j).offset x+P.samplingRadius • t.val)
      let drawn:=fun x:Model=>(P'.original (labels j)).frequency
        (x,(P'.original (labels j)).offset x+P'.samplingRadius • θ.val)
      (∀x:Model,drawn x=α • bare x) ∧
      ∀(c z:Model),c∈K→z∈K→∀transition:Model→L[ℝ]Model,
        ‖(drawn c).comp transition-(α • bare z).comp transition‖≤
          (1+P.samplingRadius)*((fee/(v:ℝ))*‖c-z‖)*‖transition‖ := by
  classical
  obtain ⟨change,bodyMap,formula⟩:=same.gaussian j
  let read:=nativeRadialSourceSplit (P.arity j) (change.symm θ.val)
  let t:body (P.sheet j) (P.arity j):=⟨read.1,(bodyMap θ).1⟩
  let α:=1+P.samplingRadius/2+P.samplingRadius*read.2
  have hr:-(1/2:ℝ)≤read.2 ∧ read.2≤1/2:=(bodyMap θ).2
  have range:α∈Icc (1:ℝ) (1+P.samplingRadius):=by
    have lo:=mul_le_mul_of_nonneg_left hr.1 P.radius_pos.le
    have hi:=mul_le_mul_of_nonneg_left hr.2 P.radius_pos.le
    dsimp only [α]
    constructor <;> linarith only [lo,hi]
  refine ⟨t,α,range,?_⟩
  intro bare drawn
  have identity(x:Model):drawn x=α • bare x:=by
    have positive:0<α:=zero_lt_one.trans_le range.1
    have gate:0<1+P.samplingRadius/2+
        (nativeRadialSourceSplit (P.arity j) (change.symm (P.samplingRadius • θ.val))).2:=by
      simpa [α,read,map_smul,smul_eq_mul] using positive
    have tuple:(P'.original (labels j)).gaussianParameters x (P.samplingRadius • θ.val)=
        radialGaussianParameters n α ((P.original j).gaussianParameters x (P.samplingRadius • t.val)):=by
      simpa only [map_smul,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using
        formula x (P.samplingRadius • θ.val) gate
    dsimp only [drawn,bare]
    rw [radius]
    exact congrArg (fun a:RadialGaussianTuple n=>a.1) tuple
  refine ⟨identity,?_⟩
  intro c z hc hz transition
  have moved:=P.fixed_sheet_frequency_variation j compactBody v J order fee K compact conv inside paid t z c hz hc
  have eqn:(drawn c).comp transition-(α • bare z).comp transition=
      (α • (bare c-bare z)).comp transition:=by
    rw [identity,smul_sub]
    rfl
  rw [eqn]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le range.1)]
  exact mul_le_mul range.2 moved (norm_nonneg _) (by linarith [P.radius_pos])


theorem MaterialHaarRoom.phasePoint_smooth (t : P.commonBody) :
    ContDiffOn ℝ ∞ (fun z => phasePoint z t) P.window :=
  contDiffOn_id.prodMk ((ang).offsetSmooth.add contDiffOn_const)

theorem MaterialHaarRoom.phasePoint_mem (t : P.commonBody) (z : Model) (hz : z∈P.window) :
    phasePoint z t∈(ang).angular.guard := (ang).inside z hz (P.key j t)

theorem MaterialHaarRoom.phasePoint_angle (z : Model) :
    Continuous (fun t : P.commonBody => phasePoint z t) :=
  continuous_const.prodMk (continuous_const.add
    ((continuous_subtype_val.comp (materialSheetKey_continuous P.arity _ j)).const_smul P.samplingRadius))

/-- Keep the common original chop in the native offset variable. The material
cut only extends the true coefficients away from the selected sheets. It is
one on the inner material core used by the family. -/
def MaterialHaarRoom.groundPacket (gate : Model→ℝ) (regGate : ContDiff ℝ ∞ gate)
    (inside : tsupport gate⊆P.window) (cut : Model→ℝ) (regCut : ContDiff ℝ ∞ cut)
    (supportCut : HasCompactSupport cut) (plateau : ∀ x : Model,‖x‖<1→cut x=1) :
    CenteredGaussianMenu P.commonBody n := by
  let raw := fun (t : P.commonBody) (p : ℝ×Model) =>
    let x := p.2
    let u := phasePoint x t
    (⟨p.1,1,gate x • (ang).frequency u,gate x • markHessianForm (Hess x t) std Complex.imCLM,
      gate x • markHessianForm (Hess x t) std Complex.reCLM,
      fun _ => gate x • (ang).angular.realGround 0 u,fun _ => gate x • (ang).angular.realGround 1 u⟩ :
        PolynomialMark (Fin 1) n (criticalDim n))
  refine {
    size:=1,coordinate:=fun k => (ContinuousLinearMap.proj k).comp
      (std).toContinuousLinearMap,grade:=fun _=>0,multi:=fun _ _=>0,cutoff:=cut,
    regularCutoff:=regCut,compactCutoff:=supportCut,plateau:=plateau,data:=raw,smooth:=?_ }
  intro t
  have pull {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      (φ : Model × NativeMarkSource 96 (P.arity j) → A) (sm : ContDiffOn ℝ ∞ φ (ang).angular.guard) :
      ContDiff ℝ ∞ (fun p : ℝ×Model => gate p.2 • φ (phasePoint p.2 t)) :=
    (ground_cut_extension P.window P.openWindow _ (sm.comp (P.phasePoint_smooth j t)
      (fun z hz => P.phasePoint_mem j t z hz)) gate regGate inside).comp contDiff_snd
  exact ⟨contDiff_fst,contDiff_const,pull _ (ang).angular.face,
    pull _ ((ang).angular.hessianForm_smooth std Complex.imCLM),
    pull _ ((ang).angular.hessianForm_smooth std Complex.reCLM),
    fun _ => pull _ ((ang).angular.realGround_smooth 0),fun _ => pull _ ((ang).angular.realGround_smooth 1)⟩

variable {gate cut : (CriticalEmbedding.E n)→ℝ} (sg : ContDiff ℝ ∞ gate) (gs : tsupport gate⊆P.window)
  (sc : ContDiff ℝ ∞ cut) (cc : HasCompactSupport cut) (pc : ∀ x : (CriticalEmbedding.E n),‖x‖<1→cut x=1)
local notation "packet" => P.groundPacket j gate sg gs cut sc cc pc

theorem MaterialHaarRoom.ground_damping_measurable (z : Model) :
    Measurable (fun p : Model × P.commonBody => ((packet).mark p.2 (0,z)).damping p.1 p.1) := by
  by_cases hz : z∈P.window
  · have hc : Continuous (fun t : P.commonBody => markHessianForm (Hess z t) std Complex.imCLM) :=
      continuous_iff_continuousAt.mpr fun θ =>
        (((ang).angular.hessianForm_smooth std Complex.imCLM).continuousOn.continuousAt
          ((ang).angular.isOpen_guard.mem_nhds (P.phasePoint_mem j θ z hz))).comp
          (P.phasePoint_angle j z).continuousAt
    exact ((((continuous_const.smul hc).comp continuous_snd).clm_apply continuous_fst).clm_apply continuous_fst).measurable
  · have zero : gate z=0 := by
      by_contra nz
      exact hz (gs (subset_tsupport gate nz))
    change Measurable (fun p : Model × P.commonBody => (gate z • markHessianForm (Hess z p.2) std Complex.imCLM) p.1 p.1)
    simp only [zero,zero_smul,ContinuousLinearMap.zero_apply]
    exact measurable_const

theorem MaterialHaarRoom.ground_packet_at (z : Model) (hz : z∈P.window) (one : gate z=1)
    (t : P.commonBody) :
    let u := phasePoint z t
    let m := (packet).mark t (0,z)
    m.frequency=(ang).frequency u ∧ m.weight=1 ∧
      m.damping=markHessianForm ((ang).angular.hessian u) std Complex.imCLM ∧
      m.chirp=markHessianForm ((ang).angular.hessian u) std Complex.reCLM ∧
      m.realCoeff 0=N.groundVector z m.frequency ((ang).angular.right u 0) ∧
      m.imagCoeff 0=N.groundVector z m.frequency ((ang).angular.right u 1) ∧
      (∀ v : Model,v≠0 → 0<m.damping v v) ∧
      P.mark j z (P.key j t)=N.complexColumnMark z m.frequency ((ang).angular.right u 0) ((ang).angular.right u 1)
        (1*nativeGaussianMass m.damping*m.weight) := by
  intro u m
  have read := (ang).realizes z hz (P.key j t)
  have definite := (ang).angular.damping_definite std (P.phasePoint_mem j t z hz)
  change gate z • (ang).frequency u=(ang).frequency u ∧ (1:ℝ)=1 ∧
    gate z • markHessianForm ((ang).angular.hessian u) std Complex.imCLM=_ ∧
    gate z • markHessianForm ((ang).angular.hessian u) std Complex.reCLM=_ ∧
    gate z • (ang).angular.realGround 0 u=N.groundVector z (gate z • (ang).frequency u) _ ∧
    gate z • (ang).angular.realGround 1 u=N.groundVector z (gate z • (ang).frequency u) _ ∧
    (∀ v : Model,v≠0→0<(gate z • markHessianForm ((ang).angular.hessian u) std Complex.imCLM) v v) ∧
    P.mark j z (P.key j t)=N.complexColumnMark z (gate z • (ang).frequency u) _ _
      (1*nativeGaussianMass (gate z • markHessianForm ((ang).angular.hessian u) std Complex.imCLM)*1)
  rw [one]
  simp only [one_smul,one_mul,mul_one]
  repeat' first | assumption | rfl | constructor

end GaussianHaarPacket

section LocalHaarSources

open Endpoint GaussianPrimary MeasureTheory Metric
open scoped NNReal ENNReal

variable {h : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {F : M→CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  (N : NormalMeanChart S h F e σ)

/-- A spatially assigned forcing uses the same frame, row, chart metric,
immersion and reference map on its whole open room. The cutoff multiplies
only the forcing prescribed on that room. -/
def normalForcingRoom (V : Set Model) (op : IsOpen V) (sub : V⊆N.domain)
    (part : Model→ℝ) (reg : ContDiff ℝ ∞ part) (compact : HasCompactSupport part)
    (buffer : tsupport part⊆V) : NormalMeanChart S h F e σ where
  domain:=V
  openDomain:=op
  inside:=fun _ hz => N.inside (sub hz)
  support:=tsupport part
  compact:=compact
  buffered:=buffer
  stress:=N.stress
  row:=N.row
  frame:=N.frame
  metric:=N.metric
  forcing:=fun z => part z • N.forcing z
  metricSmooth:=N.metricSmooth.mono sub
  frameSmooth:=N.frameSmooth.mono sub
  rowSmooth:=N.rowSmooth.mono sub
  forcingSmooth:=reg.contDiffOn.smul (N.forcingSmooth.mono sub)
  positive:=fun z hz => N.positive z (sub hz)
  onto:=fun z hz => N.onto z (sub hz)
  normal:=fun z hz => N.normal z (sub hz)
  shape:=fun z hz => N.shape z (sub hz)
  vanishes:=by
    intro z _ off
    have zero : part z=0 := by
      by_contra nz
      exact off (subset_tsupport part nz)
    rw [zero,zero_smul]

end LocalHaarSources

section SpatialFamilyOnRoom

open Endpoint GaussianPrimary MeasureTheory Metric
open scoped NNReal ENNReal

variable {h : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {I : Type*} [Fintype I] (site : MixedPhysicalSite (ℕ⊕ℕ) I n M) (i : I)
  {F : M→CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart i) σ}
  {H : Type*} {y : (CriticalEmbedding.E n)}
  {μ : H→∀ k,Measure (NativeMarkSource 96 k)} {body : H→∀ k,Set (NativeMarkSource 96 k)}
  (P : MaterialHaarRoom μ body N y)
local notation "laws" => (fun j : Fin P.count => μ (P.sheet j) (P.arity j))
local notation "bodies" => (fun j : Fin P.count => body (P.sheet j) (P.arity j))
variable (haar : ∀ j,(μ (P.sheet j) (P.arity j)).IsAddHaarMeasure) (compact : ∀ j,IsCompact (body (P.sheet j) (P.arity j)))
  (V : Set (CriticalEmbedding.E n)) (op : IsOpen V) (sub : V⊆P.window)
  (part : (CriticalEmbedding.E n)→ℝ) (reg : ContDiff ℝ ∞ part) (cc : HasCompactSupport part) (buffer : tsupport part⊆V)
local notation "Nr" => normalForcingRoom N V op (sub.trans P.inDomain) part reg cc buffer
variable (signed : ∀ z,∀ hz : z∈V,(P.menu z (sub hz)).Signed)

def MaterialHaarRoom.localCover (z : (Nr).domain) : PhysicalMeanCover Nr z.val z.property P.commonBody := by
  let B := P.commonMenu haar compact z.val (sub z.property)
  let m : PhysicalMeanMenu Nr z.val z.property P.commonBody :=
    { count:=B.count,count_pos:=B.count_pos,dim:=B.dim,coordinates:=B.coordinates,law:=B.law,mark:=B.mark,
      integrable:=B.integrable }
  exact {
    count:=1,menu:=fun _=>m,signed:=fun _=>P.common_signed haar compact z.val (sub z.property)
      (signed z.val z.property),mask:=fun _=>1,guard:=fun _=>1,partition:=by simp }

local notation "As" => P.localCover (site:=site) (i:=i) haar compact V op sub part reg cc buffer signed
local notation "sources" => (Fin P.count)

/-- The original label set is unchanged; a singleton outside the material
menu is the fixed partition of unity on this already assigned patch. -/
def MaterialHaarRoom.sourceLabels (z : (Nr).domain) :
    sources ≃ ((b : Fin (As z).count) × Fin ((As z).menu b).count) where
  toFun j:=⟨0,j⟩
  invFun j:=j.2
  left_inv _:=rfl
  right_inv p:=by
    rcases p with ⟨b,j⟩
    have zero : b=(0 : Fin 1) := Subsingleton.elim _ _
    subst b
    rfl

variable (gate : (CriticalEmbedding.E n)→ℝ) (gateReg : ContDiff ℝ ∞ gate) (gateSupport : tsupport gate⊆P.window)
  (gateOne : ∀ z∈V,gate z=1)
  (cut : (CriticalEmbedding.E n)→ℝ) (cutReg : ContDiff ℝ ∞ cut) (cutCompact : HasCompactSupport cut)
  (cutOne : ∀ x : (CriticalEmbedding.E n),‖x‖<1→cut x=1)
local notation:max "T" j:arg => P.groundPacket j gate gateReg gateSupport cut cutReg cutCompact cutOne
local notation "plans" => (∀ j : sources,GaussianSourcePlan (T j) site i (closure V)
  (Metric.closedBall (0:Model) 1) Real.sqrt)

private theorem positive_sqrt_shrinks : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa using (Real.continuous_sqrt.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds

def MaterialHaarRoom.spatialFamily (order : ℕ) (plan : plans) : SpatialGaussianFamily As sources := by
  letI (j : Fin P.count) : (laws j).IsAddHaarMeasure := haar j
  exact {
    labels:=P.sourceLabels (site:=site) (i:=i) haar compact V op sub part reg cc buffer signed
    haar:=P.commonHaar,additiveHaar:=inferInstanceAs (Measure.pi laws).IsAddHaarMeasure
    compactAngle:=materialProductBody_compact P.arity bodies compact
    weights:=fun j _ _=>P.density j,weightsContinuous:=fun _ _=>continuous_const
    law:=fun _ _=>rfl, jacobian:=fun _ _=>1,nonzeroJacobian:=fun _ _ _=>one_ne_zero
    transport:=fun _=>ContinuousLinearEquiv.refl ℝ _
    menu:=fun j=>T j, measurableDamping:=fun j=>P.ground_damping_measurable j gateReg gateSupport cutReg cutCompact cutOne
    positiveDamping:=by
      intro j z hz θ
      exact (P.ground_packet_at j gateReg gateSupport cutReg cutCompact cutOne z (sub hz) (gateOne z hz) θ).2.2.2.2.2.2.1
    centers:=fun _=>closure V, offsets:=fun _=>Metric.closedBall 0 1
    radius:=fun _=>Real.sqrt,plan:=plan,shrink:=fun _=>positive_sqrt_shrinks,order:=order }

local notation:max "G₀" order:arg plan:arg => P.spatialFamily (site:=site) (i:=i) haar compact V op sub part reg cc buffer signed
  gate gateReg gateSupport gateOne cut cutReg cutCompact cutOne order plan

theorem MaterialHaarRoom.spatialEnergy (order : ℕ) (plan : plans) (j : sources) :
    GaussianSourcePlan.EnergyAgreement ((G₀ order plan).plan j) ((G₀ order plan).measureData j) := by
  let G := G₀ order plan
  let data := P.original j
  let pt := fun (z : (Nr).domain) (t : P.commonBody) =>
    (z.val,data.offset z.val+P.samplingRadius • ((P.key j t).val))
  apply G.energyOfNativeGround j (0 : Fin 1) rfl (fun a ne => (ne (Subsingleton.elim _ _)).elim)
    (fun _ => rfl) (fun z t => data.angular.right (pt z t) 0) (fun z t => data.angular.right (pt z t) 1)
    (fun z => (plan j).tube.centers (subset_closure z.property))
  · intro z t
    have atZ := P.ground_packet_at j gateReg gateSupport cutReg cutCompact cutOne z.val
      (sub z.property) (gateOne z.val z.property) t
    exact ⟨atZ.2.2.2.2.1,atZ.2.2.2.2.2.1⟩
  · intro z t
    exact (P.ground_packet_at j gateReg gateSupport cutReg cutCompact cutOne z.val
      (sub z.property) (gateOne z.val z.property) t).2.2.2.2.2.2.2

include gateOne in
/-- All packed marks, both global mother positions, and the tensor identity
are those of this one spatial family. Positive widths tend to zero after the
finite label list and its source buffer have been chosen. -/
theorem MaterialHaarRoom.spatial_table (order : ℕ) (compactCenter : IsCompact (closure V))
    (fits : closure V⊆CenteredGaussianMenu.sourceInterior site i) :
    ∃ G : SpatialGaussianFamily As sources,
      G.haar=P.commonHaar ∧ G.order=order ∧
      (∀ j,G.menu j=T j) ∧ (∀ z j,((As z).menu (G.labels z j).1).column (G.labels z j).2
        =(P.menu z.val (sub z.property)).column j) ∧
      ∃ pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j),
        ∃ table : MaterialPrimaryTable As,table=G.table pol ∧
          ∀ z b l,(table.source z b l).nativeMeasure=volume := by
  have plansPaid (j : sources) : Nonempty (GaussianSourcePlan (T j) site i (closure V)
      (Metric.closedBall (0:Model) 1) Real.sqrt) := by
    apply exists_gaussianSourcePlan (T j) site i _ _ compactCenter (isCompact_closedBall _ _) fits
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (Real.sqrt_pos.mpr ht).ne'
    · simpa only [Real.div_sqrt] using positive_sqrt_shrinks
  let plan : plans := fun j => (plansPaid j).some
  let G := G₀ order plan
  let pol := P.spatialEnergy (site:=site) (i:=i) haar compact V op sub part reg cc buffer signed
    gate gateReg gateSupport gateOne cut cutReg cutCompact cutOne order plan
  exact ⟨G,rfl,rfl,fun _=>rfl,fun z j=>P.common_column haar compact z.val (sub z.property) j,
    pol,G.table pol,rfl,G.table_native pol⟩

/-- The initial coefficient of the source table uses exactly the restored Haar
columns and the weights of the original kernel graph. Restricting the domain
and multiplying its forcing leaves the physical kernel projection unchanged. -/
theorem MaterialHaarRoom.spatial_table_selected_field
    (table : MaterialPrimaryTable As) (T₀ : SymmetricTensorSection (I:=IM) (M:=M)) (scale : ℝ) :
    EqOn ((Nr).primaryMeanLeadingOnChart As table T₀ scale)
      (P.selectedField scale ((Nr).readGlobalMeanTensor T₀)) (Nr).domain := by
  classical
  intro x hx
  let z : (Nr).domain := ⟨x,hx⟩
  let B₀ := (As z).menu (0 : Fin 1)
  let B₁ := P.menu x (sub hx)
  let H₀ := (Nr).readGlobalMeanTensor T₀ x
  have col (j : Fin P.count) : B₀.column j=B₁.column j :=
    P.common_column haar compact x (sub hx) j
  have vec : B₀.vector=B₁.vector := funext fun j =>
    (P.common_vector haar compact x (sub hx) j).trans (P.vector_eq x (sub hx) j)
  have read : B₀.coordinates ((Nr).projectMean x hx H₀) =
      B₁.coordinates (N.projectMean x (P.inDomain (sub hx)) H₀) := rfl
  have weight (j : Fin P.count) : B₀.intensity scale 1 H₀ j = B₁.intensity scale 1 H₀ j := by
    simp only [PhysicalMeanMenu.intensity,PhysicalMeanMenu.positiveWeight,PhysicalMeanMenu.gramCoefficient,
      vec,read]
  rw [P.selectedField_read scale ((Nr).readGlobalMeanTensor T₀) x (sub hx)]
  rw [NormalMeanChart.primaryMeanLeadingOnChart,dif_pos hx,
    (constructedMeanGrade_initial As (fun v => (Nr).readGlobalMeanTensor T₀ v.val) scale table.operator).2,
    table.operator_zero]
  change (∑ _ : Fin 1,B₀.fullMean (B₀.intensity (if (0:ℕ)=0 then scale*(1:ℝ)^2 else 0) 1 H₀)) =
    B₁.fullMean (B₁.intensity scale 1 H₀)
  simp only [if_true,one_pow,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_nsmul]
  unfold PhysicalMeanMenu.fullMean
  exact Finset.sum_congr rfl (fun j _ => congrArg₂ (fun (v:ℝ) (w:StrongDual ℝ S) => v • w)
    (weight j) (col j))

/-- The original placed strain cancels the entire grade-zero residual of the
elected Gaussian table in every observing chart. The finite jet price is for
that table on the indicated compact body and precedes the later derivative
orders up to the purchased maximum. -/
theorem MaterialHaarRoom.spatial_table_placed
    (family : SpatialGaussianFamily (site:=site) (i:=i) As sources)
    (pol : ∀ j,GaussianSourcePlan.EnergyAgreement (family.plan j) (family.measureData j))
    (T₀ : SymmetricTensorSection (I:=IM) (M:=M)) (scale : ℝ)
    (rawT : ContDiffOn ℝ ∞ (chartTensorField (site.chart i) T₀.val) V)
    (K : Set Model) (hK : IsCompact K) (inK : K⊆V)
    (mask : M→ℝ) (smoothMask : ContMDiff IM 𝓘(ℝ,ℝ) ∞ mask)
    (maximal : site.chart i ∈ IsManifold.maximalAtlas IM ∞ M)
    (inside : tsupport mask ⊆ (site.chart i).source ∩ (site.chart i) ⁻¹' K)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (hσ : σ≠0) :
    let tab := family.table pol
    let delta := (Nr).materialMeanDifference As tab T₀ scale 0
    let lead := (Nr).primaryMeanLeadingOnChart As tab T₀ scale
    (∀ order : ℕ,∃ b≥0,∀ x∈K,∀ k≤order,‖iteratedFDeriv ℝ k delta x‖≤b) ∧
      ∃ placed : QuarticMeanField n M,tsupport placed.field⊆tsupport mask ∧
        ∀ (j : S≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model),
          obs∈IsManifold.maximalAtlas IM ∞ M →
          let R := (site.chart i : M→Model) ∘ (obs.symm : Model→M)
          let pull := fun x => meanObserverStressMap j (Nr).stress (fderiv ℝ R x)
          let w := mask ∘ (obs.symm : Model→M)
          let total := fun x => integerFeedbackStressRead j
            (chartTensorField obs (linearStrain (I:=IM) σ F placed.field) x) +
              w x • (lead (R x)).comp (pull x)
          let target := fun x => w x • integerFeedbackStressRead j (chartTensorField obs T₀.val x)
          EqOn total target obs.target ∧ ∀ k : ℕ,EqOn (iteratedFDerivWithin ℝ k total obs.target)
            (iteratedFDerivWithin ℝ k target obs.target) obs.target := by
  intro tab delta lead
  have named := P.spatial_table_selected_field (site:=site) (i:=i) haar compact V op sub
    part reg cc buffer signed tab T₀ scale
  obtain ⟨_,regular,buy⟩ := P.selected_table_zero_price Nr As tab T₀ scale sub signed rawT named
  obtain ⟨placed,support,_,reads⟩ := placed_material_table_zero Nr As tab T₀ scale regular K hK inK
    mask smoothMask maximal inside smoothF hσ
  exact ⟨buy K hK inK,placed,support,reads⟩

end SpatialFamilyOnRoom

section SelectedSourceBall

open Endpoint GaussianPrimary MeasureTheory Metric
open scoped NNReal ENNReal
variable {h : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {I : Type*} [Fintype I] (site : MixedPhysicalSite (ℕ⊕ℕ) I n M) (i : I)
  {F : M→CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart i) σ}
  {H : Type*} {y : (CriticalEmbedding.E n)}
  {μ : H→∀ k,Measure (NativeMarkSource 96 k)} {body : H→∀ k,Set (NativeMarkSource 96 k)}
  (P : MaterialHaarRoom μ body N y)
variable (haar : ∀ j,(μ (P.sheet j) (P.arity j)).IsAddHaarMeasure)
  (compact : ∀ j,IsCompact (body (P.sheet j) (P.arity j)))

/-- A material cutoff and the native offset cutoff, fixed on a complete
buffer around the elected room before using any partition or Taylor order. -/
structure MaterialHaarRoom.GroundWindow (a : ℝ) where
  gate : Model→ℝ
  smoothGate : ContDiff ℝ ∞ gate
  gateSupport : tsupport gate⊆P.window
  signedDomain : Set Model
  openSignedDomain : IsOpen signedDomain
  gateInside : tsupport gate⊆signedDomain
  domainInside : signedDomain⊆P.window
  signed : ∀ z,∀ hz:z∈signedDomain,(P.menu z (domainInside hz)).Signed
  plateau : ∀ z∈closure (Metric.ball y a),gate=ᶠ[𝓝 z] (fun _ => 1)
  cut : Model→ℝ
  smoothCut : ContDiff ℝ ∞ cut
  compactCut : HasCompactSupport cut
  cutSupport : tsupport cut⊆Metric.closedBall (0:Model) 2
  unitCut : ∀ v : Model,‖v‖<1→cut v=1
  compactCenter : IsCompact (closure (Metric.ball y a))

def MaterialHaarRoom.GroundWindow.menu {a : ℝ} (W : P.GroundWindow a) (j : Fin P.count) :=
  P.groundPacket j W.gate W.smoothGate W.gateSupport W.cut W.smoothCut W.compactCut W.unitCut

/-- The first plan on a buffered room has a prescribed physical
flight allowance. The offset cutoff is supported on the radius-two
ball and the observation offsets on the unit ball. -/
private def MaterialHaarRoom.GroundWindow.ballPlan {a:ℝ} (W:P.GroundWindow a)
    (ha:0<a) (fits:Metric.closedBall y (2*a)⊆CenteredGaussianMenu.sourceInterior site i)
    (j:Fin P.count) :
    GaussianSourcePlan (W.menu j) site i (closure (Metric.ball y a)) (Metric.closedBall (0:Model) 1) Real.sqrt := by
  let c:=a/8
  have hc:0<c:=by dsimp [c]; positivity
  let V:=Metric.ball y (3*a/2)
  have core:closure (Metric.ball y a)⊆V:=
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (by linarith))
  have into:V⊆CenteredGaussianMenu.sourceInterior site i:=by
    intro z hz
    exact fits (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hz).le.trans (by linarith)))
  let tube:GaussianSourceTube (closure (Metric.ball y a))
      (tsupport (W.menu j).cutoff∪Metric.closedBall (0:Model) 1) (CenteredGaussianMenu.sourceInterior site i):=
    { cap:=c,positive:=hc,centerWindow:=V,openCenters:=Metric.isOpen_ball,centers:=core,inside:=into,
      flight:=by
        intro s hs z hz u hu
        have offset:‖u‖≤2:=by
          rcases hu with h|h
          · simpa only [Metric.mem_closedBall,dist_zero_right] using W.cutSupport h
          · exact (show ‖u‖≤1 by simpa only [Metric.mem_closedBall,dist_zero_right] using h).trans (by norm_num)
        have dist₀:_root_.Dist.dist (z+s•u) z=|s| * ‖u‖:=by rw [dist_eq_norm,show z+s•u-z=s•u by abel,norm_smul,Real.norm_eq_abs]
        have disp:_root_.Dist.dist (z+s•u) z≤c*2:=by rw [dist₀]; exact mul_le_mul hs offset (norm_nonneg _) hc.le
        apply fits
        apply Metric.mem_closedBall.mpr
        apply (dist_triangle _ z _).trans
        have center:=Metric.mem_ball.mp hz
        dsimp only [c] at disp
        linarith }
  refine {
    tube:=tube,cap:=min c (c^2),positive:=lt_min hc (pow_pos hc _),observeScale:=min_le_left _ _,
    cutoffScale:=?_ }
  intro d hd
  have dsmall:=hd.2.trans (min_le_right c (c^2))
  refine ⟨(Real.sqrt_pos.mpr hd.1).ne',?_⟩
  rw [Real.div_sqrt,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt dsmall).trans_eq (Real.sqrt_sq hc.le)


/-- Ground cutoffs on a prescribed paid ball. The plateau is larger
than the eventual active quarter-ball. The signed columns are the
columns of the original selected menu throughout the support. -/
def MaterialHaarRoom.quarterGround {t:ℝ} (ht:0<t) (window:P.window=Metric.ball y t)
    (signed:∀z,∀hz:z∈P.window,(P.menu z hz).Signed) : P.GroundWindow (t/4) := by
  let gate:ContDiffBump y:=⟨t/3,t/2,by positivity,by linarith⟩
  let cut:ContDiffBump (0:Model):=⟨1,2,one_pos,by norm_num⟩
  have supp:tsupport (gate:Model→ℝ)⊆P.window:=by
    rw [window,gate.tsupport_eq]
    exact Metric.closedBall_subset_ball (by change t/2<t; linarith)
  refine {
    gate:=gate,smoothGate:=gate.contDiff,gateSupport:=supp,
    signedDomain:=P.window,openSignedDomain:=P.openWindow,gateInside:=supp,domainInside:=subset_rfl,
    signed:=signed,plateau:=?_,cut:=cut,smoothCut:=cut.contDiff,compactCut:=cut.hasCompactSupport,
    cutSupport:=by rw [cut.tsupport_eq] <;> exact subset_rfl,unitCut:=?_,compactCenter:=?_ }
  · intro z hz
    apply gate.eventuallyEq_one_of_mem_ball
    have bound:closure (Metric.ball y (t/4))⊆Metric.closedBall y (t/4):=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    exact Metric.closedBall_subset_ball (by change t/4<t/3; linarith) (bound hz)
  · intro z hz
    apply cut.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall,dist_zero_right] using hz.le
  · exact (isCompact_closedBall y (t/4)).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)

/-- The plan uses the same radius and two material positions for every
subsequent partition function and all requested grades. -/
def MaterialHaarRoom.GroundWindow.plan {a : ℝ} (W : P.GroundWindow a)
    (fits : closure (Metric.ball y a)⊆CenteredGaussianMenu.sourceInterior site i) (j : Fin P.count) :
    GaussianSourcePlan (W.menu j) site i (closure (Metric.ball y a)) (Metric.closedBall (0:Model) 1)
      Real.sqrt := by
  classical
  exact if wide:0<a ∧ Metric.closedBall y (2*a)⊆CenteredGaussianMenu.sourceInterior site i then
    W.ballPlan (site:=site) (i:=i) wide.1 wide.2 j
  else by
    apply Classical.choice
    apply exists_gaussianSourcePlan (W.menu j) site i _ _ W.compactCenter (isCompact_closedBall _ _) fits
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (Real.sqrt_pos.mpr ht).ne'
    · simpa only [Real.div_sqrt] using positive_sqrt_shrinks

theorem MaterialHaarRoom.GroundWindow.plan_tube_cap {a:ℝ} (W:P.GroundWindow a) (ha:0<a)
    (fits:closure (Metric.ball y a)⊆CenteredGaussianMenu.sourceInterior site i)
    (doubled:Metric.closedBall y (2*a)⊆CenteredGaussianMenu.sourceInterior site i) (j:Fin P.count) :
    ((W.plan (site:=site) (i:=i) fits j).tube.cap)=a/8 := by
  classical
  unfold GroundWindow.plan
  rw [dif_pos ⟨ha,doubled⟩] <;> rfl

def MaterialHaarRoom.PreparedSpatialTables : Prop :=
  ∃ a>0,let V := Metric.ball y a
    ∃ sub : V⊆P.window,∃ sign : ∀ z,∀ hz:z∈V,(P.menu z (sub hz)).Signed,
      closure V⊆CenteredGaussianMenu.sourceInterior site i ∧ Nonempty (P.GroundWindow a)

theorem MaterialHaarRoom.prepare_spatial_tables
    (signed : (P.menu y P.atCenter).Signed) (source : y∈CenteredGaussianMenu.sourceInterior site i) :
    P.PreparedSpatialTables (site:=site) (i:=i) := by
  obtain ⟨O,op,atO,toWindow,_,_,_,_,family⟩ := P.signed_cover signed
  let U := O ∩ CenteredGaussianMenu.sourceInterior site i
  have openU : IsOpen U := op.inter isOpen_interior
  obtain ⟨r,hr,gate,sGate,supp,one⟩ := exists_ground_cut openU (show y∈U from ⟨atO,source⟩)
  have room : Metric.closedBall y r⊆U := by
    intro z hz
    apply supp
    apply subset_tsupport
    exact (one z hz).eq_of_nhds.trans_ne one_ne_zero
  let V := Metric.ball y (r/2)
  have vr : closure V⊆Metric.closedBall y r :=
    closure_minimal (fun z hz => (Metric.mem_ball.mp hz).le.trans (by linarith)) Metric.isClosed_closedBall
  have compactCenter : IsCompact (closure V) := (isCompact_closedBall y r).of_isClosed_subset isClosed_closure vr
  have VU : V⊆U := subset_closure.trans (vr.trans room)
  have sub : V⊆P.window := VU.trans (inter_subset_left.trans toWindow)
  have sign (z : Model) (hz : z∈V) : (P.menu z (sub hz)).Signed := by
    obtain ⟨_,s,_,_⟩ := family z (VU hz).1
    exact s
  have signedO (z : Model) (hz:z∈O) : (P.menu z (toWindow hz)).Signed := by
    obtain ⟨_,s,_,_⟩ := family z hz
    exact s
  have fits : closure V⊆CenteredGaussianMenu.sourceInterior site i := (vr.trans room).trans inter_subset_right
  let cut : ContDiffBump (0:Model) := ⟨1,2,one_pos,by norm_num⟩
  have plateau (v : Model) (hv : ‖v‖<1) : cut v=1 := by
    apply cut.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall,dist_zero_right] using hv.le
  exact ⟨r/2,half_pos hr,sub,sign,fits,⟨{
    gate:=gate,smoothGate:=sGate,
    gateSupport:=supp.trans (inter_subset_left.trans toWindow),signedDomain:=O,openSignedDomain:=op,
    gateInside:=supp.trans inter_subset_left,domainInside:=toWindow,signed:=signedO,
    plateau:=fun z hz=>one z (vr hz),
    cut:=cut,smoothCut:=cut.contDiff,compactCut:=cut.hasCompactSupport,
    cutSupport:=by rw [cut.tsupport_eq] <;> exact subset_rfl,unitCut:=plateau,
    compactCenter:=compactCenter}⟩⟩

/-- The one price paid before the local partition functions and Taylor order
are supplied is a material ball. Every compactly supported allocation there
uses all elected angular columns, the original complex ground coefficients
and its own genuine Gaussian transport on the prescribed physical site. -/
theorem MaterialHaarRoom.tables_of_prepared
    (prepared : P.PreparedSpatialTables (site:=site) (i:=i)) :
    ∃ a>0,let V := Metric.ball y a
      ∃ sub : V⊆P.window,∃ sign : ∀ z,∀ hz : z∈V,(P.menu z (sub hz)).Signed,
        closure V⊆CenteredGaussianMenu.sourceInterior site i ∧
        ∀ (part : Model→ℝ) (reg : ContDiff ℝ ∞ part) (cc : HasCompactSupport part) (support : tsupport part⊆V)
            (order : ℕ),
          let D₀ := normalForcingRoom N V Metric.isOpen_ball (sub.trans P.inDomain) part reg cc support
          let A := P.localCover (site:=site) (i:=i) haar compact V Metric.isOpen_ball sub part reg cc support sign
          ∃ G : SpatialGaussianFamily A (Fin P.count),∃ pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j),
            G.order=order ∧ G.haar=P.commonHaar ∧
            (∀ z j,((A z).menu (G.labels z j).1).column (G.labels z j).2
              =(P.menu z.val (sub z.property)).column j) ∧
            (∀ z∈D₀.domain,D₀.forcing z=part z • N.forcing z ∧
              D₀.row z=N.row z ∧ D₀.metric z=N.metric z ∧ D₀.frame z=N.frame z) ∧
            ∃ table : MaterialPrimaryTable A,table=G.table pol ∧ ∀ z b l,(table.source z b l).nativeMeasure=volume := by
  obtain ⟨a,ha,sub,sign,fits,⟨W⟩⟩ := prepared
  let V := Metric.ball y a
  let flat := fun z (hz:z∈V) => (W.plateau z (subset_closure hz)).eq_of_nhds
  let plans := fun j => W.plan (site:=site) (i:=i) fits j
  refine ⟨a,ha,sub,sign,fits,?_⟩
  intro part reg cc support order D₀ A
  let G := P.spatialFamily (site:=site) (i:=i) haar compact V Metric.isOpen_ball sub part reg cc support sign
    W.gate W.smoothGate W.gateSupport flat W.cut W.smoothCut W.compactCut W.unitCut order plans
  let pol := P.spatialEnergy (site:=site) (i:=i) haar compact V Metric.isOpen_ball sub part reg cc support sign
    W.gate W.smoothGate W.gateSupport flat W.cut W.smoothCut W.compactCut W.unitCut order plans
  exact ⟨G,pol,rfl,rfl,fun z j=>P.common_column haar compact z.val (sub z.property) j,
    fun _ _=>⟨rfl,rfl,rfl,rfl⟩,G.table pol,rfl,G.table_native pol⟩

theorem MaterialHaarRoom.elected_spatial_tables
    (signed : (P.menu y P.atCenter).Signed) (source : y∈CenteredGaussianMenu.sourceInterior site i) :
    ∃ a>0,let V := Metric.ball y a
      ∃ sub : V⊆P.window,∃ sign : ∀ z,∀ hz : z∈V,(P.menu z (sub hz)).Signed,
        closure V⊆CenteredGaussianMenu.sourceInterior site i ∧
        ∀ (part : Model→ℝ) (reg : ContDiff ℝ ∞ part) (cc : HasCompactSupport part) (support : tsupport part⊆V)
            (order : ℕ),
          let D₀ := normalForcingRoom N V Metric.isOpen_ball (sub.trans P.inDomain) part reg cc support
          let A := P.localCover (site:=site) (i:=i) haar compact V Metric.isOpen_ball sub part reg cc support sign
          ∃ G : SpatialGaussianFamily A (Fin P.count),∃ pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j),
            G.order=order ∧ G.haar=P.commonHaar ∧
            (∀ z j,((A z).menu (G.labels z j).1).column (G.labels z j).2
              =(P.menu z.val (sub z.property)).column j) ∧
            (∀ z∈D₀.domain,D₀.forcing z=part z • N.forcing z ∧
              D₀.row z=N.row z ∧ D₀.metric z=N.metric z ∧ D₀.frame z=N.frame z) ∧
            ∃ table : MaterialPrimaryTable A,table=G.table pol ∧ ∀ z b l,(table.source z b l).nativeMeasure=volume := by
  exact P.tables_of_prepared (site:=site) (i:=i) haar compact (P.prepare_spatial_tables (site:=site) (i:=i) signed source)

/-- Gaussian placement on a fixed ball, with an arbitrary later spatial
allocation and an arbitrary Taylor order on that same ball. -/
def MaterialHaarRoom.SuppliesOn (a : ℝ)
    (sub : Metric.ball y a⊆P.window)
    (sign : ∀ z,∀ hz : z∈Metric.ball y a,(P.menu z (sub hz)).Signed) : Prop :=
  let V := Metric.ball y a
  ∀ (part : Model→ℝ) (reg : ContDiff ℝ ∞ part) (cc : HasCompactSupport part) (support : tsupport part⊆V)
    (order : ℕ),
  let D₀ := normalForcingRoom N V Metric.isOpen_ball (sub.trans P.inDomain) part reg cc support
  let A := P.localCover (site:=site) (i:=i) haar compact V Metric.isOpen_ball sub part reg cc support sign
  ∃ G : SpatialGaussianFamily A (Fin P.count),∃ pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j),
    G.order=order ∧ G.haar=P.commonHaar ∧
    (∀ z j,((A z).menu (G.labels z j).1).column (G.labels z j).2
      =(P.menu z.val (sub z.property)).column j) ∧
    (∀ z∈D₀.domain,D₀.forcing z=part z • N.forcing z ∧
      D₀.row z=N.row z ∧ D₀.metric z=N.metric z ∧ D₀.frame z=N.frame z) ∧
    ∃ table : MaterialPrimaryTable A,table=G.table pol ∧ ∀ z b l,(table.source z b l).nativeMeasure=volume

/-- This names the literal family, energy and source table in the selected original ball. -/
def MaterialHaarRoom.HasSpatialTables : Prop :=
    ∃ a>0,let V := Metric.ball y a
      ∃ sub : V⊆P.window,∃ sign : ∀ z,∀ hz : z∈V,(P.menu z (sub hz)).Signed,
        closure V⊆CenteredGaussianMenu.sourceInterior site i ∧
        ∀ (part : Model→ℝ) (reg : ContDiff ℝ ∞ part) (cc : HasCompactSupport part) (support : tsupport part⊆V)
            (order : ℕ),
          let D₀ := normalForcingRoom N V Metric.isOpen_ball (sub.trans P.inDomain) part reg cc support
          let A := P.localCover (site:=site) (i:=i) haar compact V Metric.isOpen_ball sub part reg cc support sign
          ∃ G : SpatialGaussianFamily A (Fin P.count),∃ pol : ∀ j,GaussianSourcePlan.EnergyAgreement (G.plan j) (G.measureData j),
            G.order=order ∧ G.haar=P.commonHaar ∧
            (∀ z j,((A z).menu (G.labels z j).1).column (G.labels z j).2
              =(P.menu z.val (sub z.property)).column j) ∧
            (∀ z∈D₀.domain,D₀.forcing z=part z • N.forcing z ∧
              D₀.row z=N.row z ∧ D₀.metric z=N.metric z ∧ D₀.frame z=N.frame z) ∧
            ∃ table : MaterialPrimaryTable A,table=G.table pol ∧ ∀ z b l,(table.source z b l).nativeMeasure=volume

end SelectedSourceBall

section ActualMixedSource

open Endpoint GaussianPrimary MeasureTheory Metric
open scoped ENNReal NNReal

/-- One reached material chart and one fixed ball for all later table
orders. The original center and the drawn angular radius are recorded
before choosing a partition function on the ball. -/
structure OriginalSpatialSiteRoom {L Hh : Type*} [Fintype L] {h : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (i : L) (tensor : S≃ₗ[ℝ] SymmetricSquare Model)
    (met : S≃L[ℝ] StrongDual ℝ S) (laws : Hh→∀ k,Measure (NativeMarkSource 96 k))
    (bodies : Hh→∀ k,Set (NativeMarkSource 96 k)) (r : ℝ) (x : M) where
  center : Model
  normal : NormalMeanChart S h site.reference (site.chart i) site.σ
  material : (site.chart i).symm center=x
  inside : center∈normal.domain
  tensor_eq : normal.stress=tensor
  metric_eq : normal.metric=(fun _=>met)
  packet : MaterialHaarRoom laws bodies normal center
  sample_eq : packet.samplingRadius=r
  forcing : EqOn normal.forcing
    ((integerFeedbackStressRead tensor) ∘ chartTensorField (site.chart i) site.demand.val) packet.window
  radius : ℝ
  positive : 0<radius
  subset : Metric.ball center radius⊆packet.window
  signed : ∀ z,∀ hz:z∈Metric.ball center radius,(packet.menu z (subset hz)).Signed
  source : closure (Metric.ball center radius)⊆CenteredGaussianMenu.sourceInterior site i
  haar : ∀ j,(laws (packet.sheet j) (packet.arity j)).IsAddHaarMeasure
  compact : ∀ j,IsCompact (bodies (packet.sheet j) (packet.arity j))
  ground : packet.GroundWindow radius


/-- Keep a first elected Haar room at a prescribed radius. This selects
its cutoff and material ball before any table is formed. The normal,
Haar law, angle radius and prescribed demand are exactly those supplied
by that same room. -/
def OriginalSpatialSiteRoom.ofFirstBall {L Hh:Type*} [Fintype L] {h:ℕ}
    {S:Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {site:MixedPhysicalSite (ℕ⊕ℕ) L n M} {i:L} {tensor:S≃ₗ[ℝ] SymmetricSquare Model}
    {met:S≃L[ℝ] StrongDual ℝ S} {laws:Hh→∀k,Measure (NativeMarkSource 96 k)}
    {bodies:Hh→∀k,Set (NativeMarkSource 96 k)} {r:ℝ} {xm:M} {y:Model}
    (N:NormalMeanChart S h site.reference (site.chart i) site.σ) (P:MaterialHaarRoom laws bodies N y)
    (back:(site.chart i).symm y=xm) (stress:N.stress=tensor) (metric:N.metric=(fun _=>met))
    (sample:P.samplingRadius=r) (agree:EqOn N.forcing
      ((integerFeedbackStressRead tensor) ∘ chartTensorField (site.chart i) site.demand.val) P.window)
    (haar:∀j,(laws (P.sheet j) (P.arity j)).IsAddHaarMeasure)
    (compact:∀j,IsCompact (bodies (P.sheet j) (P.arity j)))
    (t:ℝ) (ht:0<t) (window:P.window=Metric.ball y t)
    (source:Metric.closedBall y (t/2)⊆CenteredGaussianMenu.sourceInterior site i)
    (signed:∀z,∀hz:z∈P.window,(P.menu z hz).Signed) :
    OriginalSpatialSiteRoom (h:=h) site i tensor met laws bodies r xm := by
  have sub:Metric.ball y (t/4)⊆P.window:=by
    rw [window]
    exact Metric.ball_subset_ball (by linarith)
  exact {
    center:=y,normal:=N,material:=back,inside:=P.inDomain P.atCenter,tensor_eq:=stress,metric_eq:=metric,
    packet:=P,sample_eq:=sample,forcing:=agree,radius:=t/4,positive:=by positivity,subset:=sub,
    signed:=fun z hz=>signed z (sub hz),haar:=haar,compact:=compact,ground:=P.quarterGround ht window signed,
    source:=(closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
      ((Metric.closedBall_subset_closedBall (by linarith : t/4≤t/2)).trans source) }

/-- The closed carrier windows are fixed using only the original cutoff atlas.
In particular their transition prices can be read before any native origins,
terminal radius, reached comparison state or source placement. -/
theorem exists_original_mixed_price_geometry (chart : «ι»→M)
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) :
    ∃ G : MixedPriceGeometry atlas,∀ i,originalCutoffBody atlas chart i⊆interior (G.window i) := by
  classical
  have valid (i : «ι») : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←preferred i] using atlas.supportCutoff i
  have each (i : «ι») : ∃ K : Set M,IsCompact K ∧ originalCutoffBody atlas chart i⊆interior K ∧
      K⊆(atlas.chart i).source := by
    apply exists_compact_between (originalCutoffBody_compact atlas chart i (valid i)) (atlas.chart i).open_source
    simpa only [preferred i] using originalCutoffBody_source atlas chart i (valid i)
  choose K compact interiorK covered using each
  exact ⟨⟨K,fun i => (compact i).isClosed,covered⟩,interiorK⟩

private theorem source_interior_of_interior_window {L : Type*}
    (site : MixedPhysicalSite (ℕ⊕ℕ) L n M) (i : L) (y : Model)
    (hy : y∈(site.chart i).target) (inside : (site.chart i).symm y∈interior (site.window i)) :
    y∈CenteredGaussianMenu.sourceInterior site i := by
  let e := site.chart i
  let V : Set Model := e.target ∩ e.symm ⁻¹' interior (site.window i)
  have op : IsOpen V := e.symm.continuousOn.isOpen_inter_preimage e.open_target isOpen_interior
  have atY : y∈V := ⟨hy,inside⟩
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (op.mem_nhds atY)
    (fun p hp => ⟨hp.1,interior_subset hp.2⟩))

/-- Every point of the original observation set already lies inside the
Gaussian source for this label. The native cutoff support pulls back to
the original compact cutoff body in the preferred chart. -/
theorem observed_inside_physical_source
    (site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M) (chart : «ι»→M)
    (preferred : ∀ i,(site.atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (buys : ∀ i,originalCutoffBody site.atlas chart i⊆interior (site.window i)) (i : «ι») :
    site.atlas.observationSet site.center site.scale i⊆CenteredGaussianMenu.sourceInterior site i := by
  intro z hz
  change z∈tsupport (nativeOuterCutoff (site.atlas.cutoff i) (site.center i) site.scale) at hz
  have target := nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff i)
    (site.center i) site.scale hz
  apply source_interior_of_interior_window site i z target
  apply buys i
  let v := site.center i+(site.scale:ℝ) • z
  have member:v∈tsupport (site.atlas.cutoff i) := by
    rw [nativeOuterCutoff_tsupport] at hz
    exact hz
  refine ⟨v,member,?_⟩
  change (extChartAt IM (chart i)).symm v=(site.atlas.chart i).symm v
  exact (congrArg (fun e : PartialEquiv M Model => e.symm v) (preferred i)).symm

/-- Use the entire observation ball bought by the two-band estimate. Its
source inclusion follows pointwise from the originally purchased cutoff
bodies, uniformly in the native center, scale and reached state. -/
theorem observed_flight_ball_source
    (site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M) (chart : «ι»→M)
    (preferred : ∀ i,(site.atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (buys : ∀ i,originalCutoffBody site.atlas chart i⊆interior (site.window i))
    (i : «ι») {y:Model} {t:ℝ} (ht:0<t) {S:Set Model}
    (observed : closedBall y (2*t)⊆site.atlas.observationSet site.center site.scale i∩S) :
    closedBall y (t/2)⊆CenteredGaussianMenu.sourceInterior site i :=
  ((closedBall_subset_closedBall (by linarith : t/2≤2*t)).trans
    (observed.trans inter_subset_left)).trans (observed_inside_physical_source site chart preferred buys i)

variable {Sg : Type} [NormedAddCommGroup Sg] [InnerProductSpace ℝ Sg] [FiniteDimensional ℝ Sg]
  (jt : Sg≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (base : Basis (Fin n) ℝ (CriticalEmbedding.E n)) (metric : Sg≃L[ℝ] StrongDual ℝ Sg) (xy : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (chart : «ι»→M)
local notation:max "unitS" i:arg => nominalUnitChartCore (f := f) base «D» raw z m ρ sf θ d ds ε δ C code weight
  (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) jt g (originalCutoffBody atlas chart i)
variable (law : (i : «ι») → (nominalUnitChartCore (f := f) base «D» raw z m ρ sf θ d ds ε δ C code weight   (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) jt g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (support : (i : «ι») → (nominalUnitChartCore (f := f) base «D» raw z m ρ sf θ d ds ε δ C code weight   (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) jt g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)

/-- The base point of a terminal stress core is the material point of the
reached comparison, even if the compact nominal shell was originally
described as the image of the uncharted global stress kernel. -/
theorem original_normal_mean_core_member
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i)) (r : ℝ)
    (i : «ι») (x : M) (hx : x∈(extChartAt IM (chart i)).source)
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    (N : NormalMeanChart Sg qFrame F e σ) (y : Model) (hy : y∈N.domain)
    (hits : OriginalNormalMeanRooms (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
      (fields:=fields) (spray:=spray) jt base metric xy chart law support r i x hx N y) :
    x∈originalCutoffBody atlas chart i := by
  have cut : tsupport (atlas.cutoff i)⊆(extChartAt IM (chart i)).target := by
    simpa only [←preferred i] using atlas.supportCutoff i
  have into := originalCutoffBody_source atlas chart i cut
  obtain ⟨_,v,ker,unit⟩ := actual_full_row_unit_stress base «D» jt g x hx names (N.row y) (N.onto y hy)
  obtain ⟨old,_,_,_,signs⟩ := hits v ker unit
  obtain ⟨R,wR,_⟩ := signs 1 (Or.inl rfl)
  obtain ⟨p,_,_,foot,a,t,_,_,_,_,eq⟩ := R.subset wR
  have chartEq := congrArg (fun v => v.1.1) eq
  change extChartAt IM (chart i) p.val.2.1.proj=extChartAt IM (chart i) x at chartEq
  have same := (extChartAt IM (chart i)).injOn (into foot) hx chartEq
  exact same ▸ foot

variable (fund cap τ : ℝ)
local notation:max "obsState" r:arg a:arg centers:arg start:arg small:arg stage:arg state:arg x:arg hx:arg y:arg =>
  OriginalNormalMeanState (hh:=hh) (seed:=seed) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth)
    (core:=core) (copies:=copies) (U:=U) (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
    jt base metric xy chart law support r a centers start small stage state x hx y

/-- On the actual mixed site of the given transfer state, the populated label
has an interior source buffer, and its normalized stress room produces the
whole physical material table. The phase and wavelength are those supplied
to that same mixed site. -/
theorem OriginalNormalMeanState.original_prepared_spatial_tables
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i,originalCutoffBody atlas chart i⊆interior (geom.window i))
    (gpos : ∀ v : Sg,v≠0→0<metric v v)
    (haar : ∀ i w k,(law i w k).IsAddHaarMeasure) (compact : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (r : ℝ) (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : PhysicalIterationState (n:=n) (M:=M)) (x : M)
    (hx : x∈(extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a)+(terminalWidth:ℝ) • y=atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (slopePos : 0<αt) (slopeOne : αt≤1)
    (fine : ℝ) (hn : 0≤fine) (hf : 2*fine≤blockExponent stage/4096)
    (phase : «ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength : «ι»→(ℕ⊕ℕ)→ℝ)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt ∘ chartTensorField (site.chart i) site.demand.val
    ∃ N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.σ,
      (site.chart i).symm y=x ∧ y∈N.domain ∧ N.stress=jt ∧ N.metric=(fun _=>metric) ∧
      y∈CenteredGaussianMenu.sourceInterior site i ∧
      ∃ P : MaterialHaarRoom (law i) (support i) N y,P.samplingRadius=r ∧ EqOn N.forcing forcing P.window ∧
        (P.menu y P.atCenter).Signed ∧ P.PreparedSpatialTables (site:=site) (i:=i) := by
  intro i site forcing
  obtain ⟨N,mat,hy,stress,met,_,_,_,hits,pay⟩ := reached
  have old := original_normal_mean_core_member (width:=width) (pulseWidth:=pulseWidth) (names:=names)
    (place:=place) (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
    (fields:=fields) (spray:=spray) jt base metric xy chart law support preferred r i x hx N y hy hits
  have useSite : y∈CenteredGaussianMenu.sourceInterior site i :=
    source_interior_of_interior_window site i y (N.inside hy) (mat.symm ▸ buys i old)
  have coord : centers i+(terminalWidth:ℝ) • y=extChartAt IM (chart i) x :=
    atPoint.trans (congrArg (fun p : PartialEquiv M Model => p x) (preferred i))
  obtain ⟨P,atRadius,same,sign⟩ := FullNormalMeanLocalPayment.material_haar_room_at_radius (names:=names)
    (atlas:=atlas) (g:=g) (fields:=fields) (spray:=spray) jt base metric xy chart i N law support
    gpos stress (haar i) (compact i) (mass i) r y (fun t => centers i+(terminalWidth:ℝ) • t)
    forcing x hx coord pay
  refine ⟨N,mat,hy,stress,met,useSite,P,atRadius,same,sign,?_⟩
  exact P.prepare_spatial_tables (site:=site) (i:=i) sign useSite

theorem OriginalNormalMeanState.original_spatial_tables_at_radius
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i,originalCutoffBody atlas chart i⊆interior (geom.window i))
    (gpos : ∀ v : Sg,v≠0→0<metric v v)
    (haar : ∀ i w k,(law i w k).IsAddHaarMeasure) (compact : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (r : ℝ) (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : PhysicalIterationState (n:=n) (M:=M)) (x : M)
    (hx : x∈(extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a)+(terminalWidth:ℝ) • y=atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (slopePos : 0<αt) (slopeOne : αt≤1)
    (fine : ℝ) (hn : 0≤fine) (hf : 2*fine≤blockExponent stage/4096)
    (phase : «ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength : «ι»→(ℕ⊕ℕ)→ℝ)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt ∘ chartTensorField (site.chart i) site.demand.val
    ∃ N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.σ,
      (site.chart i).symm y=x ∧ y∈N.domain ∧ N.stress=jt ∧ N.metric=(fun _=>metric) ∧
      y∈CenteredGaussianMenu.sourceInterior site i ∧
      ∃ P : MaterialHaarRoom (law i) (support i) N y,P.samplingRadius=r ∧ EqOn N.forcing forcing P.window ∧
        (P.menu y P.atCenter).Signed ∧ P.HasSpatialTables (site:=site) (i:=i)
          (fun j => haar i (P.sheet j) (P.arity j)) (fun j => compact i (P.sheet j) (P.arity j)) := by

  obtain ⟨N,mat,hy,stress,met,inside,P,radius,same,sign,source⟩ :=
    OriginalNormalMeanState.original_prepared_spatial_tables (hh:=hh) (seed:=seed) (place:=place)
      (doors:=doors) (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) (g:=g)
      jt base metric xy chart law support preferred geom buys gpos haar compact mass r a centers start small
      stage state x hx y atPoint smoothF slopePos slopeOne fine hn hf phase wavelength reached
  exact ⟨N,mat,hy,stress,met,inside,P,radius,same,sign,?_⟩
  exact P.tables_of_prepared (site:=_) (i:=rooms.chart a) _ _ source


/-- Forget the radius identity while keeping the same chart, menu and source. -/
theorem OriginalNormalMeanState.original_spatial_tables
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i,originalCutoffBody atlas chart i⊆interior (geom.window i))
    (gpos : ∀ v : Sg,v≠0→0<metric v v)
    (haar : ∀ i w k,(law i w k).IsAddHaarMeasure) (compact : ∀ i w k,IsCompact (support i w k))
    (mass : ∀ i w k,0<law i w k (support i w k))
    (r : ℝ) (a : M) (centers : «ι»→Model) (start : Local) (small : (terminalWidth:ℝ)≤1)
    (stage : ℕ) (state : PhysicalIterationState (n:=n) (M:=M)) (x : M)
    (hx : x∈(extChartAt IM (chart (rooms.chart a))).source) (y : Model)
    (atPoint : centers (rooms.chart a)+(terminalWidth:ℝ) • y=atlas.chart (rooms.chart a) x)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (slopePos : 0<αt) (slopeOne : αt≤1)
    (fine : ℝ) (hn : 0≤fine) (hf : 2*fine≤blockExponent stage/4096)
    (phase : «ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength : «ι»→(ℕ⊕ℕ)→ℝ)
    (reached : obsState r a centers start small stage state x hx y) :
    let i := rooms.chart a
    let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
      smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
    let forcing := integerFeedbackStressRead jt ∘ chartTensorField (site.chart i) site.demand.val
    ∃ N : NormalMeanChart Sg qFrame site.reference (site.chart i) site.σ,
      (site.chart i).symm y=x ∧ y∈N.domain ∧ N.stress=jt ∧ N.metric=(fun _=>metric) ∧
      y∈CenteredGaussianMenu.sourceInterior site i ∧
      ∃ P : MaterialHaarRoom (law i) (support i) N y,EqOn N.forcing forcing P.window ∧
        (P.menu y P.atCenter).Signed ∧ P.HasSpatialTables (site:=site) (i:=i)
          (fun j => haar i (P.sheet j) (P.arity j)) (fun j => compact i (P.sheet j) (P.arity j)) := by

  obtain ⟨N,mat,hy,stress,met,inside,P,_,same,sign,source⟩ :=
    OriginalNormalMeanState.original_spatial_tables_at_radius (hh:=hh) (seed:=seed) (place:=place)
      (doors:=doors) (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names)
      (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) (g:=g)
      jt base metric xy chart law support preferred geom buys gpos haar compact mass r a centers start small
      stage state x hx y atPoint smoothF slopePos slopeOne fine hn hf phase wavelength reached
  exact ⟨N,mat,hy,stress,met,inside,P,same,sign,source⟩

/-- Evaluate the purchased iteration at one of its own states. The chart
slot and reference budget are selected just once. Every material point has
a complete physical source on that same site, with its original angular
sampling radius, before the partition or Taylor order is supplied. -/
theorem OriginalNormalMeanIteration.reached_spatial_program
    (preferred : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (geom : MixedPriceGeometry atlas) (buys : ∀ i,originalCutoffBody atlas chart i⊆interior (geom.window i))
    (gpos : ∀ v:Sg,v≠0→0<metric v v) (haar : ∀ i w k,(law i w k).IsAddHaarMeasure)
    (compact : ∀ i w k,IsCompact (support i w k)) (mass : ∀ i w k,0<law i w k (support i w k))
    (r : ℝ) (request : ℕ→ℝ) (room : ℝ) (posRoom : 0<room) (starts : «ι»→Model→Local) (L₀ α₀ : ℝ)
    (smoothF : ContMDiff IM 𝓘(ℝ,Target) ∞ Fout) (slopePos : 0<αt) (slopeOne : αt≤1)
    (iteration : OriginalNormalMeanIteration (hh:=hh) (seed:=seed) (place:=place) (doors:=doors)
      (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
      (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
      (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
      jt base metric xy chart law support r request room posRoom starts L₀ α₀) :
    ∃ slot : M→M,(∀ x,slot x∈rooms.centers) ∧ ∀ centers : «ι»→Model,
    ∃ small : (terminalWidth:ℝ)≤1,∃ budget : ℕ→ℝ,
      (∀ k,0<budget k ∧ budget k≤request k) ∧ budget 0=request 0 ∧
      installedQuarticAmplitude atlas blocks budget room posRoom =
        installedQuarticAmplitude atlas blocks request room posRoom ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout budget room posRoom ∧
      ∀ stage (state:Stateₙ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
          ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤installedQuarticAmplitude atlas blocks request room posRoom →
        state.amplitude≤finiteExitCap atlas blocks budget room posRoom stage →
        ‖state.low atlas centers terminalWidth‖≤room →
        ∀ (fine:ℝ) (hn:0≤fine) (hf:2*fine≤blockExponent stage/4096)
          (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength:«ι»→(ℕ⊕ℕ)→ℝ),
        let site := physicalMixedSite atlas geom centers terminalWidth small (blocks.block stage) g Fout
          smoothF αt slopePos slopeOne stage fine hn hf state phase wavelength
        (∀ _ : M,PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L₀ α₀ room stage state) ∧
        Nonempty (∀ x : M,OriginalSpatialSiteRoom (h:=qFrame) site (rooms.chart (slot x))
          jt metric (law (rooms.chart (slot x))) (support (rooms.chart (slot x))) r x) := by
  classical
  obtain ⟨slot,retained,each⟩ := iteration
  refine ⟨slot,retained,?_⟩
  intro centers
  obtain ⟨small,budget,positive,zero,amplitude,reference,read⟩ := each centers
  refine ⟨small,budget,positive,zero,amplitude,reference,?_⟩
  intro stage state standard admitted entry low fine hn hf phase wavelength site
  have localRooms (x : M) :
      PhysicalAnalyticState atlas centers terminalWidth blocks.block g Fout αt L₀ α₀ room stage state ∧
      Nonempty (OriginalSpatialSiteRoom (h:=qFrame) site (rooms.chart (slot x))
        jt metric (law (rooms.chart (slot x))) (support (rooms.chart (slot x))) r x) := by
    let i := rooms.chart (slot x)
    obtain ⟨y,atPoint,hx,test⟩ := read x
    obtain ⟨analytic,reached⟩ := test stage state standard admitted entry low
    obtain ⟨N,mat,hy,tensor,met,_,P,sample,demand,_,a,ha,sub,signed,source,⟨W⟩⟩ :=
      OriginalNormalMeanState.original_prepared_spatial_tables (hh:=hh) (seed:=seed) (place:=place)
        (doors:=doors) (spray:=spray) (q:=q) (width:=width) (pulseWidth:=pulseWidth) (names:=names)
        (rooms:=rooms) (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks) (g:=g)
        jt base metric xy chart law support preferred geom buys gpos haar compact mass r (slot x)
        centers (starts i (centers i)) small stage state x hx y atPoint smoothF slopePos slopeOne
        fine hn hf phase wavelength reached
    exact ⟨analytic,⟨{
      center:=y,normal:=N,material:=mat,inside:=hy,tensor_eq:=tensor,metric_eq:=met,
      packet:=P,sample_eq:=sample,forcing:=demand,radius:=a,positive:=ha,subset:=sub,signed:=signed,
      source:=source,haar:=fun j=>haar i (P.sheet j) (P.arity j),
      compact:=fun j=>compact i (P.sheet j) (P.arity j),ground:=W}⟩⟩
  exact ⟨fun x=>(localRooms x).1,⟨fun x=>(localRooms x).2.some⟩⟩

end ActualMixedSource

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
