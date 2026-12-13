import CriticalEmbedding.Coefficients.Shape.WidthExchange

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

section IntegratedGramReadings

open CriticalEmbedding.Convergence.Smoothing
open Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric
variable {Ω:Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {Kθ:Set Ω}
variable {L I : Type*} [Fintype I] [Fintype L] {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}
variable (pol:∀a,GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

/-- The left inverse of the native slot map recovers the two entries
of this Gram matrix because the matrix is symmetric at each physical
mark, including negative and zero widths of the smooth extension. -/
private theorem ofNativeSlots_gram {P':Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    [FiniteDimensional ℝ P'] {J':Type*} [Fintype J'] (menu:GrowingPrimaryMenu J' P' n)
    (x:P'×Model) (p₀ p₁:Fin n) :
    let b:=nativeSlotBasis n
    N.ofNativeSlots (fun ij:Fin n×Fin n=>menu.fullSlot (b ij.1) (b ij.2) x)
      (N.stress.symm (symmetricSquareProduct Model (b p₀) (b p₁)))=menu.fullSlot (b p₀) (b p₁) x := by
  intro b
  let entry:=fun ij:Fin n×Fin n=>menu.fullSlot (b ij.1) (b ij.2) x
  have symm (i j:Fin n):entry (i,j)=entry (j,i):=by
    let m:=menu.mark x.1
    let a₀:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true false 0
    let a₁:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true true 0
    change m.weight*kernel m.frequency a₀ a₁ m.width x.2 (b i) (b j)=
      m.weight*kernel m.frequency a₀ a₁ m.width x.2 (b j) (b i)
    unfold kernel
    rw [real_inner_comm (realRow m.frequency a₀ a₁ m.width x.2 (b i))
          (realRow m.frequency a₀ a₁ m.width x.2 (b j)),
      real_inner_comm (imagRow m.frequency a₀ a₁ m.width x.2 (b i))
          (imagRow m.frequency a₀ a₁ m.width x.2 (b j))]
  let cov:=integerFeedbackStressRead N.stress (materialSlotForm entry)
  have reads : N.nativeSlotMap cov=entry:=by
    funext ij
    change integerFeedbackStressRead N.stress (materialSlotForm entry)
      (N.stress.symm (symmetricSquareProduct Model (b ij.1) (b ij.2)))=_
    rw [integerFeedbackStressRead_product,materialSlotForm_read,materialSlotForm_read,symm ij.2 ij.1]
    ring
  change N.ofNativeSlots entry _=entry (p₀,p₁)
  rw [←reads,N.ofNativeSlots_read]
  rfl

private theorem clm_width_coefficient {Y Y':Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (L:Y→L[ℝ]Y') (j:ℕ)
    (f:(Ω×(ℝ×Model))×Model→Y) (sf:ContDiff ℝ ∞ f) (p:Ω) (z y:Model) :
    L (materialWidthCoefficient j f ((p,z),y))=materialWidthCoefficient j (L ∘ f) ((p,z),y) := by
  simp only [materialWidthCoefficient_apply j f sf,materialWidthCoefficient_apply j (L∘f) (L.contDiff.comp sf),map_smul]
  apply congrArg ((j.factorial:ℝ)⁻¹ • ·)
  let h:=fun d:ℝ=>f ((p,(d,z)),y)
  have reg:ContDiff ℝ ∞ h:=sf.comp ((contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).prodMk contDiff_const)
  change L (iteratedDeriv j h 0)=iteratedDeriv j (L ∘ h) 0
  rw [iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left reg.contDiffAt (i:=j) (by simp)]
  rfl

private theorem nativeReading_gram_moment (a:I) (E₁:G.Coefficients a t) (p₀ p₁:Fin n)
    (j r:ℕ) (y z:Model) (hz:z∈N.domain) :
    let b:=nativeSlotBasis n
    let slot:=fun w=>translatedPacketSlot (originalPositionMenu G a E₁) (.inl (b p₀,b p₁)) w
    G.nativeReading pol a t j r y z (N.stress.symm (symmetricSquareProduct Model (b p₀) (b p₁))) =
      signedSpatialMoment (ContinuousLinearMap.id ℝ ℝ) r
        (angularIntegral G.law₀ ((↑):Kθ→Ω) (materialWidthCoefficient j slot)) (z,y) := by
  classical
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  intro b slot
  let cov:=N.stress.symm (symmetricSquareProduct Model (b p₀) (b p₁))
  let ev:=ContinuousLinearMap.apply ℝ ℝ cov
  let D₀:=ev.comp (G.transport a).toContinuousLinearMap
  let menu:=originalPositionMenu G a E₁
  let T:=(G.transport a).symm.toContinuousLinearMap.comp N.ofNativeSlots
  let F₀:=gaussianTensorRead T menu
  let L:=G.mother pol a
  let H:=angularIntegral G.law₀ ((↑):Kθ→Ω) (materialWidthCoefficient j F₀)
  let scalar:=angularIntegral G.law₀ ((↑):Kθ→Ω) (materialWidthCoefficient j slot)
  have sF:ContDiff ℝ ∞ F₀:=gaussianTensorRead_smooth T menu
  have ss:ContDiff ℝ ∞ slot:=menu.fullSlot_smooth (b p₀) (b p₁)
  have sfH:ContDiff ℝ ∞ H:=angularIntegral_smooth _ _ continuous_subtype_val _ (materialWidthCoefficient_smooth j F₀ sF)
  have sS:ContDiff ℝ ∞ scalar:=angularIntegral_smooth _ _ continuous_subtype_val _ (materialWidthCoefficient_smooth j slot ss)
  have raw : D₀ ∘ F₀=slot:=by
    funext p
    change (G.transport a) ((G.transport a).symm (N.ofNativeSlots _)) cov=_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ofNativeSlots_gram (N:=N) menu p p₀ p₁
  have hub (w:Model×Model):D₀ (H w)=scalar w:=by
    let φ:=fun θ:Kθ=>materialWidthCoefficient j F₀ ((θ.val,w.1),w.2)
    have cont:Continuous φ:=(materialWidthCoefficient_smooth j F₀ sF).continuous.comp
      ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)
    change D₀ (∫θ:Kθ,φ θ ∂G.law₀)=_
    rw [←D₀.integral_comp_comm (cont.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)]
    apply integral_congr_ae
    apply ae_of_all
    intro θ
    exact (clm_width_coefficient D₀ j F₀ sF θ.val w.1 w.2).trans (by rw [raw])
  have center (w:Model) (hw:w∈N.domain) : L.toTaylor.centerAmplitude t j y w=H (w,y):=
    GaussianSourcePlan.material_centerAmplitude_eq E₁.smooth E₁.smoothDensity
      (Kθ×ˢ({(0:ℝ)}×ˢE₁.compactCenters)) (G.compactAngle.prod (isCompact_singleton.prod E₁.compact))
      E₁.floor.choose E₁.floor.choose_spec.1 E₁.floor.choose_spec.2 E₁.openBuffer
      (E₁.realization (pol:=pol)) j w y (E₁.centers w hw) (Or.inl MeasurableEmbedding.id)
  have loc:L.toTaylor.centerAmplitude t j y=ᶠ[𝓝 z] fun w=>H (w,y):=
    (N.openDomain.mem_nhds hz).mono fun w hw=>center w hw
  have proj : D₀ ∘ (fun w:Model=>H (w,y))=fun w=>scalar (w,y):=funext fun w=>hub (w,y)
  have aF:ContDiff ℝ ∞ (fun w:Model=>H (w,y)):=sfH.comp (contDiff_id.prodMk contDiff_const)
  have jet:=D₀.iteratedFDeriv_comp_left (aF.contDiffAt (x:=z)) (i:=r) (by simp)
  rw [proj] at jet
  let ins:=ContinuousLinearMap.inl ℝ Model Model
  have pair (w:Model):((0:Model),y)+ins w=(w,y):=by simp [ins]
  have freeze:iteratedFDeriv ℝ r (fun w:Model=>scalar (w,y)) z=
      (iteratedFDeriv ℝ r scalar (z,y)).compContinuousLinearMap (fun _=>ins):=by
    simpa only [pair] using material_affine_slice_jet scalar sS ((0:Model),y) ins z r
  change D₀ (((r.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ r (L.toTaylor.centerAmplitude t j y) z (fun _=>-y))=_
  rw [map_smul,(loc.iteratedFDeriv ℝ r).eq_of_nhds]
  change ((r.factorial:ℝ)⁻¹) • D₀ (iteratedFDeriv ℝ r (fun w:Model=>H (w,y)) z (fun _=>-y))=_
  have atDir:=congrArg (fun B:Model [×r]→L[ℝ] ℝ=>B (fun _=>-y)) jet
  change _=D₀ (_) at atDir
  rw [←atDir,freeze]
  rfl


/-- A Taylor coefficient of the continuum mean is the actual contribution
of the material table evaluated on the basis stress. The inverse and
forward transport on each particular source cancel on its symmetric
Gram array, with no common-transport or isometry premise. -/
theorem material_table_gram_coefficient (E₁:∀a,G.Coefficients a t) (k:ℕ) (z:N.domain) (p₀ p₁:Fin n) :
    let b:=nativeSlotBasis n
    (G.table pol).operator k t z (N.stress.symm (symmetricSquareProduct Model (b p₀) (b p₁)))=
      ∑a, (k.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv k
        (movingAngularSlot G a (E₁ a) (.inl (b p₀,b p₁)) z.val y) 0 := by
  classical
  letI:=G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  intro b
  let s:=N.stress.symm (symmetricSquareProduct Model (b p₀) (b p₁))
  let ev:=ContinuousLinearMap.apply ℝ ℝ s
  let tab:=G.table pol
  let term (a:I) (j:Fin (k+1)) (y:Model):=G.nativeReading pol a t j.val (k-j.val) y z.val
  have int (a:I) (j:Fin (k+1)) : Integrable (term a j) := by
    obtain ⟨_,_,room⟩:=G.exists_nativeReading_rows pol a t (E₁ a) j.val (k-j.val) 0
    obtain ⟨row,_⟩:=room ⟨1,one_pos⟩ le_rfl
    exact row.value_integrable z.property
  have agree:tab.NativeTermsIntegrable volume t k z := by
    intro i l j
    let a:=(G.labels z).symm ⟨i,l⟩
    change Integrable (fun y=>(tab.source z i l).nativeTerm t j.val (k-j.val) y)
    change Integrable (fun y=>((G.mother pol a).atNativeCenter z.val).nativeTerm t j.val (k-j.val) y)
    exact int a j
  have covector : tab.operator k t z=∑a,∑j:Fin (k+1),∫y:Model,term a j y:=by
    rw [tab.operator_eq_integral t k z (G.table_native pol z) agree]
    simp_rw [G.operatorIntegrand_eq pol z t k]
    rw [integral_finsetSum _ (fun a _=>integrable_finsetSum _ (fun j _=>int a j))]
    exact Finset.sum_congr rfl (fun a _=>integral_finsetSum _ fun j _=>int a j)
  change ev (tab.operator k t z)=_
  rw [covector,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_sum]
  let read:=translatedPacketSlot (originalPositionMenu G a (E₁ a)) (.inl (b p₀,b p₁))
  have reg:ContDiff ℝ ∞ read:=(originalPositionMenu G a (E₁ a)).fullSlot_smooth (b p₀) (b p₁)
  let coeff:=fun y:Model=>iteratedDeriv k (movingAngularSlot G a (E₁ a) (.inl (b p₀,b p₁)) z.val y) 0
  have moments (y:Model) : ∑j:Fin (k+1),ev (term a j y)=(k.factorial:ℝ)⁻¹*coeff y := by
    have angle:=angular_moving_native_coefficient G.law₀ ((↑):Kθ→Ω) continuous_subtype_val read reg z.val y k
    apply Eq.trans _ angle.symm
    exact Finset.sum_congr rfl fun j _=>nativeReading_gram_moment G pol a (E₁ a) p₀ p₁ j.val (k-j.val) y z.val z.property
  have projected (j:Fin (k+1)) : Integrable (fun y:Model=>ev (term a j y)) :=
    ev.integrable_comp (int a j)
  calc
    ∑j:Fin (k+1),ev (∫y:Model,term a j y)=∑j:Fin (k+1),∫y:Model,ev (term a j y) :=
      Finset.sum_congr rfl fun j _=>(ev.integral_comp_comm (int a j)).symm
    _ = ∫y:Model,∑j:Fin (k+1),ev (term a j y) := (integral_finsetSum _ (fun j _=>projected j)).symm
    _ = (k.factorial:ℝ)⁻¹*∫y:Model,coeff y:=by simp_rw [moments]; exact integral_const_mul _ _


private theorem delayed_width_polynomial (m q:ℕ) (d μ:ℝ) (e:ℕ→ℝ) :
    (if m≤q then d^m*(μ*∑j∈Finset.range (q-m+1),d^j*e j) else 0)=
      ∑g∈Finset.range (q+1),d^g*(if m≤g then μ*e (g-m) else 0) := by
  by_cases hm:m≤q
  · let l:=q-m
    have hq:q=m+l:=by dsimp [l]; omega
    rw [if_pos hm,show q+1=m+(l+1) by omega,Finset.sum_range_add]
    have low : ∑j∈Finset.range m,d^j*(if m≤j then μ*e (j-m) else 0)=0:=by
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg (not_le.mpr (Finset.mem_range.mp hj)),mul_zero]
    rw [low,zero_add,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [if_pos (by omega),show m+j-m=j by omega,pow_add]
    ring
  · rw [if_neg hm]
    symm
    apply Finset.sum_eq_zero
    intro g hg
    rw [if_neg (by have := Finset.mem_range.mp hg; omega),mul_zero]

def originalMovingSlotCoefficient (a:I) (E₁:G.Coefficients a t) (u:(Model×Model)⊕Option Model)
    (k:ℕ) (z:Model) : ℝ:=
  (k.factorial:ℝ)⁻¹*∫y:Model,iteratedDeriv k (movingAngularSlot G a E₁ u z y) 0

def originalMaskedCoefficient (a:I) (E₁:G.Coefficients a t) (α:Model→ℝ) (u v:Model)
    (k:ℕ) (z:Model) : ℝ:=
  ∑i:Fin 4,if maskedMomentDegree i≤k then maskedMomentMultiplier α u v i z*
    originalMovingSlotCoefficient G a E₁ (maskedMomentSlot u v i) (k-maskedMomentDegree i) z else 0

/-- Add the prices of an explicitly given finite list of smooth scalar rows. -/
theorem sum_material_jets {T V₀:Type*} [Fintype T] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] {J:ℕ} {v:{s:ℝ//0<s}} {O:Set Model}
    (opened:IsOpen O) (f:T→Model→V₀) (c:T→ℝ)
    (b:∀i,JetBudget J v O O (f i) (c i)) :
    JetBudget J v O O (∑i,f i) (∑i,c i) := by
  classical
  refine ⟨?_,Finset.sum_nonneg (fun i _=>(b i).2.1),?_⟩
  · have smooth:ContDiffOn ℝ J (fun z=>∑i,f i z) O:=ContDiffOn.sum (fun i _=>(b i).1)
    simpa only [Finset.sum_apply] using smooth
  intro k hk z hz
  rw [iteratedFDeriv_sum_apply (fun i _=>((b i).1.contDiffAt (opened.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg v.property.le _)).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>(b i).2.2 k hk z hz

theorem gain_material_jet {J:ℕ} {v:{s:ℝ//0<s}} {O:Set Model} (opened:IsOpen O)
    {f:Model→ℝ} {c:ℝ} (b:JetBudget J v O O f c) (g:ℝ) (pos:0≤g) :
    JetBudget J v O O (fun z=>g*f z) (g*c) := by
  refine ⟨contDiffOn_const.mul b.1,mul_nonneg pos b.2.1,?_⟩
  intro k hk z hz
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z=>g • f z) z‖≤g*c
  rw [iteratedFDeriv_const_smul_apply' ((b.1.contDiffAt (opened.mem_nhds hz)).of_le (by exact_mod_cast hk)),
    norm_smul,Real.norm_eq_abs,abs_of_nonneg pos,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (b.2.2 k hk z hz) pos

/-- The original delay in each masked coefficient pays its own amplitude
derivatives. On an observation scale at most the mask scale, multiplying
the coefficient of degree k by v^k leaves a bounded full spatial jet. -/
theorem normalized_masked_material_coefficient (a:I) (E₁:G.Coefficients a t)
    (α:Model→ℝ) (smooth:ContDiff ℝ ∞ α) (u₀ u₁:Model) (J k:ℕ)
    (w v:{s:ℝ//0<s}) (within:(v:ℝ)≤w) (small:(v:ℝ)≤1) (O:Set Model) (opened:IsOpen O)
    (maskFee:ℝ) (rowFee:Fin 4→ℝ) (pos:∀s,0≤rowFee s)
    (weights:∀s,WeightedJetBound J v O (scaledMaskedMultiplier α (w:ℝ) u₀ u₁ s) maskFee)
    (rows:∀s:Fin 4,maskedMomentDegree s≤k →
      JetBudget J v O O (originalMovingSlotCoefficient G a E₁ (maskedMomentSlot u₀ u₁ s) (k-maskedMomentDegree s))
        (rowFee s/(v:ℝ)^(k-maskedMomentDegree s))) :
    JetBudget J v O O (fun z=>(v:ℝ)^k*originalMaskedCoefficient G a E₁ α u₀ u₁ k z)
      (∑s:Fin 4,2^J*maskFee*rowFee s) := by
  classical
  let m:=maskedMomentDegree
  let δ:=maskedCutDerivativeCount
  let μ:=scaledMaskedMultiplier α (w:ℝ) u₀ u₁
  let T:=fun s=>originalMovingSlotCoefficient G a E₁ (maskedMomentSlot u₀ u₁ s) (k-m s)
  let f:=fun (s:Fin 4) (z:Model)=>if m s≤k then
    (v:ℝ)^k*(maskedMomentMultiplier α u₀ u₁ s z*T s z) else 0
  have each (s:Fin 4):JetBudget J v O O (f s) (2^J*maskFee*rowFee s):=by
    have nn:= (weights s).1
    by_cases live:m s≤k
    · have δm:δ s≤m s:=by fin_cases s <;> decide
      let gain:=(v:ℝ)^(m s)/(w:ℝ)^(δ s)
      have nonneg:0≤gain:=div_nonneg (pow_nonneg v.property.le _) (pow_nonneg w.property.le _)
      have bound:gain≤1:=(div_le_one (pow_pos w.property _)).2
        ((pow_le_pow_of_le_one v.property.le small δm).trans (pow_le_pow_left₀ v.property.le within _))
      have regμ:ContDiff ℝ ∞ (μ s):=contDiff_const.mul (maskedMultiplier_smooth α smooth u₀ u₁ s)
      have mask:JetBudget J v O O (μ s) maskFee:=⟨regμ.contDiffOn.of_le (by simp),weights s⟩
      have normT:JetBudget J v O O (fun z=>(v:ℝ)^(k-m s)*T s z) (rowFee s):=by
        have res:=gain_material_jet opened (rows s live) ((v:ℝ)^(k-m s)) (pow_nonneg v.property.le _)
        have cancel:(v:ℝ)^(k-m s)*(rowFee s/(v:ℝ)^(k-m s))=rowFee s:=by
          field_simp [pow_ne_zero _ v.property.ne']
        simpa only [cancel] using res
      have prod:=JetBudget.bilinear opened Subset.rfl
        (ContinuousLinearMap.lsmul ℝ ℝ:ℝ→L[ℝ]ℝ→L[ℝ]ℝ)
        ContinuousLinearMap.opNorm_lsmul_le mask normT
      have paid:=gain_material_jet opened prod gain nonneg
      have cond: f s=(fun z=>gain*(μ s z*((v:ℝ)^(k-m s)*T s z))):=by
        funext z
        rw [show f s z=(v:ℝ)^k*(maskedMomentMultiplier α u₀ u₁ s z*T s z) from if_pos live]
        have normG:gain*(w:ℝ)^(δ s)=(v:ℝ)^(m s):=div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne')
        have split:(v:ℝ)^k=(v:ℝ)^(m s)*(v:ℝ)^(k-m s):=by rw [←pow_add,show m s+(k-m s)=k by omega]
        dsimp only [μ,scaledMaskedMultiplier]
        rw [split,←normG]
        ring
      rw [cond]
      refine ⟨paid.1,mul_nonneg (mul_nonneg (by positivity) nn) (pos s),fun l hl z hz=>(paid.2.2 l hl z hz).trans
        (mul_le_of_le_one_left prod.2.1 bound)⟩
    · have zero:f s=0:=funext (fun z=>if_neg live)
      rw [zero]
      refine ⟨contDiffOn_const,mul_nonneg (mul_nonneg (by positivity) nn) (pos s),?_⟩
      intro l hl z hz
      have nnCost:0≤(2:ℝ)^J*maskFee*rowFee s:=
        mul_nonneg (mul_nonneg (by positivity) nn) (pos s)
      simpa using nnCost
  have total:=sum_material_jets opened f (fun s=>2^J*maskFee*rowFee s) each
  have same:(fun z=>(v:ℝ)^k*originalMaskedCoefficient G a E₁ α u₀ u₁ k z)=∑s,f s:=by
    funext z
    simp only [originalMaskedCoefficient,Finset.mul_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro s _
    by_cases live:maskedMomentDegree s≤k
    · simp only [f,m,T,live,if_true]
    · simp only [f,m,T,live,if_false,mul_zero]
  rw [same]
  exact total

theorem truncatedMaskedSlot_coefficients (a:I) (E₁:G.Coefficients a t) (α:Model→ℝ) (u v:Model)
    (q:ℕ) (d:ℝ) (z:Model) :
    truncatedMaskedSlot G a E₁ α u v q d z=∑k∈Finset.range (q+1),d^k*originalMaskedCoefficient G a E₁ α u v k z := by
  calc
    _ = ∑i:Fin 4, ∑k∈Finset.range (q+1),d^k*
        (if maskedMomentDegree i≤k then maskedMomentMultiplier α u v i z*
          originalMovingSlotCoefficient G a E₁ (maskedMomentSlot u v i) (k-maskedMomentDegree i) z else 0) := by
      unfold truncatedMaskedSlot
      apply Finset.sum_congr rfl
      intro i _
      exact delayed_width_polynomial (maskedMomentDegree i) q d (maskedMomentMultiplier α u v i z)
        (fun k=>originalMovingSlotCoefficient G a E₁ (maskedMomentSlot u v i) k z)
    _ = _ := by rw [Finset.sum_comm]; simp only [originalMaskedCoefficient, Finset.mul_sum]

/-- Every degree of the very same masked continuum polynomial reads
the material table and the mass/velocity corrections. The degree
tests apply before truncating the natural subtraction. -/
theorem material_table_masked_coefficient (E₁:∀a,G.Coefficients a t) (α:Model→ℝ) (p₀ p₁:Fin n)
    (thick:∀a,closure N.domain⊆interior (E₁ a).compactCenters) (grade:ℕ) (z:N.domain) :
    let u:=nativeSlotBasis n p₀
    let v:=nativeSlotBasis n p₁
    ∑a,originalMaskedCoefficient G a (E₁ a) α u v grade z.val=
      α z.val^2*(G.table pol).operator grade t z (N.stress.symm (symmetricSquareProduct Model u v))+
        materialAmplitudeCorrectionSlots G E₁ α grade z.val (p₀,p₁) := by
  intro u v
  have row: (G.table pol).operator grade t z (N.stress.symm (symmetricSquareProduct Model u v))=
      ∑a,originalMovingSlotCoefficient G a (E₁ a) (.inl (u,v)) grade z.val:=
    material_table_gram_coefficient G pol E₁ grade z p₀ p₁
  have mass (dir:Option Model) (k:ℕ) : nativePositionCoefficient G E₁ dir k z.val=
      ∑a,originalMovingSlotCoefficient G a (E₁ a) (.inr dir) k z.val:=by
    rw [nativePositionCoefficient_moving_read G E₁ dir k p₀ thick z]
    apply Finset.sum_congr rfl
    intro a _
    exact integral_const_mul _ _
  rw [row]
  unfold materialAmplitudeCorrectionSlots
  simp_rw [mass]
  by_cases c₃:3≤grade <;> by_cases c₄:4≤grade <;>
    simp [originalMaskedCoefficient,Fin.sum_univ_succ,maskedMomentDegree,maskedMomentSlot,
      maskedMomentMultiplier,u,v,c₃,c₄,Finset.mul_sum,Finset.sum_add_distrib,mul_add,mul_assoc,
      add_assoc,add_comm,add_left_comm] <;> ring

end IntegratedGramReadings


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


private def materialEntryEncode {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare Model) :
    StrongDual ℝ S →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  (bilinearEntries n).comp (normalMeanStressReader j)

def materialEntryDecode {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare Model) :
    EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] StrongDual ℝ S :=
  (materialEntryEncode j).toLinearMap.leftInverse.toContinuousLinearMap

private theorem materialEntryDecode_left {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare Model) (a : StrongDual ℝ S) :
    materialEntryDecode j (materialEntryEncode j a) = a := by
  let A := materialEntryEncode j
  have inj : Function.Injective A := by
    intro u v h
    have h' : normalMeanStressReader j u = normalMeanStressReader j v :=
      bilinearEntries_injective n h
    apply mean_stress_read_ext j
    intro x y
    exact congrArg (fun f : ChartForm Model => f x y) h'
  exact LinearMap.leftInverse_apply_of_inj
    (f:=A.toLinearMap) (LinearMap.ker_eq_bot.mpr inj) a

private theorem normal_entry_recovers_dual {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ} {h:ℕ}
    («D»:NormalMeanChart S h F e σ) (z:Model) (hz:z∈«D».domain) (b:CriticalEmbedding.E h) :
    let Fc := F ∘ (e.symm:Model→M)
    let cols := fun j : Fin h => fun x : Model => «D».frame x (EuclideanSpace.single j 1)
    materialEntryDecode «D».stress (normalRowEntryMap σ Fc cols z b) =
      (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) b).comp («D».row z) := by
  intro Fc cols
  let H := (InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) b).comp («D».row z)
  have form : normalRowSynthesis σ Fc cols z b = normalMeanStressReader «D».stress H := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact RealizedNormalMean.synthesis_pair «D» z hz b u v
  change materialEntryDecode «D».stress (bilinearEntries n (normalRowSynthesis σ Fc cols z b)) = H
  rw [form]
  exact materialEntryDecode_left «D».stress H

private theorem actual_normal_entry_lower {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ} {h:ℕ}
    («D»:NormalMeanChart S h F e σ) (z:Model) (hz:z∈«D».domain) (K:ℝ)
    (right : Function.RightInverse (metricRowRightInverse («D».metric z) («D».row z)) («D».row z))
    (normRI : ‖metricRowRightInverse («D».metric z) («D».row z)‖≤K) (b:CriticalEmbedding.E h) :
    let Fc := F ∘ (e.symm:Model→M)
    let cols := fun j : Fin h => fun x : Model => «D».frame x (EuclideanSpace.single j 1)
    (1+‖materialEntryDecode «D».stress‖*K)⁻¹*‖b‖ ≤ ‖normalRowEntryMap σ Fc cols z b‖ := by
  intro Fc cols
  let E := normalRowEntryMap σ Fc cols z
  let L₀ := materialEntryDecode «D».stress
  let I₀ := metricRowRightInverse («D».metric z) («D».row z)
  let b₀ := InnerProductSpace.toDual ℝ (CriticalEmbedding.E h) b
  have pos : 0<1+‖L₀‖*K := by
    have hK := (norm_nonneg I₀).trans normRI
    positivity
  have rc : (L₀ (E b)).comp I₀ = b₀ := by
    rw [show L₀ (E b) = b₀.comp («D».row z) from normal_entry_recovers_dual «D» z hz b]
    apply ContinuousLinearMap.ext
    intro u
    change b₀ («D».row z (I₀ u))=b₀ u
    rw [right u]
  have h : ‖b‖ ≤ (‖L₀‖*K)*‖E b‖ := calc
    ‖b‖ = ‖(L₀ (E b)).comp I₀‖ := by
      rw [rc]
      exact ((InnerProductSpace.toDual ℝ (CriticalEmbedding.E h)).norm_map b).symm
    _ ≤ ‖L₀ (E b)‖*‖I₀‖ := (L₀ (E b)).opNorm_comp_le I₀
    _ ≤ (‖L₀‖*‖E b‖)*K :=
      mul_le_mul (L₀.le_opNorm _) normRI (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring
  rw [←div_eq_inv_mul,div_le_iff₀ pos]
  exact h.trans (by nlinarith only [norm_nonneg (E b)])

def physicalNormalColumnRead {S:Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] {h:ℕ} (tensor:S≃ₗ[ℝ] SymmetricSquare Model) (i:Fin h) :
    (S→L[ℝ] CriticalEmbedding.E h) →L[ℝ] ChartForm Model :=
  (normalMeanStressReader tensor).comp ((ContinuousLinearMap.compL ℝ S (CriticalEmbedding.E h) ℝ)
    (PiLp.proj 2 (fun _ : Fin h => ℝ) i))

theorem actual_normal_nb09_fields {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ} {h:ℕ}
    («D»:NormalMeanChart S h F e σ) (J ν:ℕ) (v:{s:ℝ // 0<s}) (rFee frameFee K:ℝ) (hK:0≤K)
    (raw:WeightedJetBound (J+1) v «D».domain «D».row rFee)
    (frame:WeightedJetBound (J+1) v «D».domain «D».frame frameFee)
    (inverse:∀ z∈«D».domain,FullMetricRowJetPrice («D».metric z) ν K («D».row z)) :
    let Fc := F ∘ (e.symm:Model→M)
    let cols := fun i : Fin h => fun z:Model => «D».frame z (EuclideanSpace.single i 1)
    let price := fun i : Fin h => ‖physicalNormalColumnRead «D».stress i‖*rFee
    let upper := ‖bilinearEntries n‖*∑ i,price i
    let lower := (1+‖materialEntryDecode «D».stress‖*K)⁻¹
    0<lower ∧ (∀ i,ContDiffOn ℝ ∞ (normalizedNormalShapeRow σ Fc (cols i)) «D».domain) ∧
    (∀ z∈«D».domain,normalRowEntryMap σ Fc cols z ∈ FirstJetClass.firstJets upper lower) ∧
    (∀ i,WeightedJetBound (J+1) v «D».domain (normalizedNormalShapeRow σ Fc (cols i)) (price i)) ∧
    JetBudget (J+1) v «D».domain «D».domain «D».frame frameFee := by
  intro Fc cols price upper lower
  have rawJet : ForcingJet (J+1) v «D».domain «D».domain «D».row rFee :=
    ⟨«D».rowSmooth,«D».rowSmooth.of_le (by simp),raw⟩
  have geom (i:Fin h) : ForcingJet (J+1) v «D».domain «D».domain
      (normalizedNormalShapeRow σ Fc (cols i)) (price i) := by
    apply ForcingJet.congr «D».openDomain Subset.rfl
      (ForcingJet.linear «D».openDomain Subset.rfl (physicalNormalColumnRead «D».stress i) rawJet)
    intro z hz
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro t
    let ident := fun _ : Model => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    have val := normalizedNormalShapeRow_frame_apply σ Fc «D».frame ident i z u t
    change normalizedNormalShapeRow σ Fc (cols i) z u t =
      (((ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)).adjoint)
        ((«D».frame z).adjoint (nativeSecondFormArray Fc z u t))) i / σ at val
    change normalizedNormalShapeRow σ Fc (cols i) z u t =
      («D».row z («D».stress.symm (symmetricSquareProduct Model u t))) i
    symm
    rw [«D».shape z hz u t,val]
    simp only [ContinuousLinearMap.adjoint_id]
    change σ⁻¹*(((«D».frame z).adjoint (nativeSecondFormArray Fc z u t)) i) = _
    rw [div_eq_mul_inv,mul_comm]
  have all := normalRowEntryMap_weightedJetBound σ Fc cols «D».openDomain (J+1) v price
    (fun i => (geom i).budget.1) (fun i => (geom i).budget.2)
  refine ⟨by dsimp only [lower]; positivity,fun i => (geom i).smooth,?_,
    fun i => (geom i).budget.2,«D».frameSmooth.of_le (by simp),frame⟩
  intro z hz
  refine ⟨?_,fun b => actual_normal_entry_lower «D» z hz K
    (inverse z hz).2.1 (inverse z hz).2.2.1 b⟩
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using all.2 0 (Nat.zero_le _) z hz


theorem measured_riesz_section_price {S₁ : Type*} {h : ℕ}
    [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (B₀ : S₁ →L[ℝ] CriticalEmbedding.E h) (R₁ : CriticalEmbedding.E h →L[ℝ] S₁) (right : Function.RightInverse R₁ B₀)
    {K : ℝ} (budget : ‖R₁‖ ≤ K) :
    ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S₁).toContinuousLinearEquiv B₀‖ ≤ 1+K := by
  have nonnegative : 0 ≤ K := (norm_nonneg _).trans budget
  have pos : 0 < 1+K := by linarith only [nonnegative]
  have gain (u : CriticalEmbedding.E h) : (1+K)⁻¹*‖u‖ ≤ ‖B₀.adjoint u‖ := by
    by_cases zero : u=0
    · simp only [zero,norm_zero,map_zero,mul_zero,le_refl]
    have npos := norm_pos_iff.mpr zero
    have self : ‖u‖^2 = inner ℝ (B₀.adjoint u) (R₁ u) := by
      rw [B₀.adjoint_inner_left, right, real_inner_self_eq_norm_sq]
    have lower : ‖u‖*‖u‖ ≤ (‖B₀.adjoint u‖*K)*‖u‖ := calc
      _ = inner ℝ (B₀.adjoint u) (R₁ u) := by simpa only [pow_two] using self
      _ ≤ ‖B₀.adjoint u‖*‖R₁ u‖ := real_inner_le_norm _ _
      _ ≤ ‖B₀.adjoint u‖*(K*‖u‖) := mul_le_mul_of_nonneg_left
        ((R₁.le_opNorm u).trans (mul_le_mul_of_nonneg_right budget (norm_nonneg _))) (norm_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
    rw [←div_eq_inv_mul,div_le_iff₀ pos]
    exact ((mul_le_mul_iff_of_pos_right npos).mp lower).trans
      (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  have bound := CriticalEmbedding.Correction.IntegerCarriers.mixed_carrier_riesz_row_inverse_norm_le B₀ right.surjective (inv_pos.mpr pos) gain
  simpa only [inv_inv] using bound

theorem measured_column_jet_on {S₁ : Type} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁]
    [FiniteDimensional ℝ S₁] {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ} {h : ℕ}
    (chart₀ : NormalMeanChart S₁ h F e σ) {O Z : Set Model} (opened : IsOpen O)
    (domain : O ⊆ chart₀.domain) (body : Z ⊆ O) (v : {s : ℝ // 0<s}) (N : ℕ) {fee : ℝ}
    (rows : WeightedJetBound N v Z chart₀.row fee) (l : Fin h) :
    let Fc := F ∘ (e.symm : Model→M)
    let identity := fun _ : Model => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    ForcingJet N v O Z (normalizedNormalShapeRow σ Fc (physicalShapeColumns chart₀.frame identity l))
      (‖physicalNormalColumnRead chart₀.stress l‖*fee) := by
  intro Fc identity
  have smooth := chart₀.rowSmooth.mono domain
  have jets : ForcingJet N v O Z chart₀.row fee := ⟨smooth,smooth.of_le (by simp),rows⟩
  apply ForcingJet.congr opened body (ForcingJet.linear opened body (physicalNormalColumnRead chart₀.stress l) jets)
  intro z hz
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  have reading := normalizedNormalShapeRow_frame_apply σ Fc chart₀.frame identity l z a b
  change normalizedNormalShapeRow σ Fc (physicalShapeColumns chart₀.frame identity l) z a b =
    (chart₀.row z (chart₀.stress.symm (symmetricSquareProduct Model a b))) l
  rw [reading,chart₀.shape z (domain hz),show (identity z).adjoint =
    ContinuousLinearMap.id ℝ (CriticalEmbedding.E h) by simp only [identity,ContinuousLinearMap.adjoint_id]]
  change (((chart₀.frame z).adjoint (nativeSecondFormArray Fc z a b)) l) / σ =
    σ⁻¹*(((chart₀.frame z).adjoint (nativeSecondFormArray Fc z a b)) l)
  rw [div_eq_mul_inv,mul_comm]

/-- The two purchased jet tables of the measured row, at scale one and at the
flight scale, pay the unweighted row slope and every positive carrier order
on the same sample set. The Riesz inverse is priced using the right inverse
of the same row in the material metric. -/
theorem measured_material_grid_geometry
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ} {h : ℕ}
    (chart₀ : NormalMeanChart S₁ h F e σ) (O Z : Set Model) (opened : IsOpen O)
    (domain : O ⊆ chart₀.domain) (body : Z ⊆ O)
    (N : ℕ) (v : {s : ℝ // 0<s}) (ell Δ cG G₀ rowLow rowHigh frameFee K : ℝ)
    (ellNN : 0 ≤ ell) (within : ell ≤ v) (gain : ell / (v:ℝ) ≤ Δ)
    (low : WeightedJetBound 1 ⟨1,zero_lt_one⟩ Z chart₀.row rowLow)
    (high : WeightedJetBound N v Z chart₀.row rowHigh)
    (frame : WeightedJetBound N v Z chart₀.frame frameFee)
    (inverse : ∀z∈Z,FullMetricRowJetPrice (chart₀.metric z) 0 K (chart₀.row z)) :
    let Fc := F ∘ (e.symm : Model→M)
    let identity := fun _ : Model => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let cost := ∑l:Fin h,‖physicalNormalColumnRead chart₀.stress l‖
    ContDiffOn ℝ ∞ Fc O → (∀z∈O,Injective (fderiv ℝ Fc z)) →
    (∀z∈Z,∀a:Model,cG*‖a‖^2≤‖fderiv ℝ Fc z a‖^2) →
    (∀k≤N,∀z∈Z,ell^k*‖iteratedFDeriv ℝ (k+1) Fc z‖≤G₀) →
      (∀z∈O,chart₀.row z=physicalMaterialShapeRow chart₀.stress σ Fc chart₀.frame identity z) ∧
      (∀z∈Z,(∑l:Fin h,‖iteratedFDeriv ℝ 1
        (normalizedNormalShapeRow σ Fc (physicalShapeColumns chart₀.frame identity l)) z‖)≤cost*rowLow) ∧
      PhysicalSourceRowGeometry chart₀.stress σ Fc chart₀.frame identity O Z ell Δ N
        cG G₀ (cost*rowHigh) (1+K) frameFee 1 := by
  intro Fc identity cost smooth injective gram position
  let B₀ := physicalMaterialShapeRow chart₀.stress σ Fc chart₀.frame identity
  have same (z : Model) (hz : z∈O) : chart₀.row z=B₀ z := by
    apply PhysicalRowReading.eq_material (B:=chart₀.row) (smooth:=smooth.contDiffAt (opened.mem_nhds hz))
    intro a b
    simpa only [identity,ContinuousLinearMap.comp_id] using chart₀.shape z (domain hz) a b
  let cols := physicalShapeColumns chart₀.frame identity
  have lowCols (l : Fin h) := measured_column_jet_on chart₀ opened domain body
    ⟨1,zero_lt_one⟩ 1 low l
  have highCols (l : Fin h) := measured_column_jet_on chart₀ opened domain body v N high l
  have components (l : Fin h) : ContDiffOn ℝ ∞ (normalizedNormalShapeRow σ Fc (cols l)) O :=
    (highCols l).smooth
  refine ⟨same,?_,{
    smooth:=smooth,immersion:=injective,gram:=gram,position:=position,
    rowSmooth:=physicalMaterialShapeRow_smooth chart₀.stress σ Fc chart₀.frame identity components,
    onto:=fun z hz=>by rw [←same z hz]; exact chart₀.onto z (domain hz),
    reading:=fun z hz=>physicalMaterialShapeRow_read chart₀.stress σ Fc chart₀.frame identity
      (smooth.contDiffAt (opened.mem_nhds hz)),normal:=fun z hz a=>chart₀.normal z (domain hz) a,
    components:=components,rows:=?_,frameSmooth:=chart₀.frameSmooth.mono domain,
    strengthSmooth:=contDiffOn_const,inverse:=?_,frameJets:=?_ }⟩
  · intro z hz
    change _≤(∑l:Fin h,‖physicalNormalColumnRead chart₀.stress l‖)*rowLow
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun l _=>by simpa only [one_pow,one_mul] using
      (lowCols l).budget.2.2 1 le_rfl z hz)
  · intro k positive allowed z hz
    have ratioNN := div_nonneg ellNN v.property.le
    have atOne : ell/(v:ℝ)≤1 := (div_le_one v.property).2 within
    have cap : (ell/(v:ℝ))^k ≤ Δ :=
      (show (ell/(v:ℝ))^k≤(ell/(v:ℝ))^1 from pow_le_pow_of_le_one ratioNN atOne positive).trans
        (by simpa only [pow_one] using gain)
    have factor : ell^k=(ell/(v:ℝ))^k*(v:ℝ)^k := by rw [←mul_pow,div_mul_cancel₀ _ v.property.ne']
    calc
      _ ≤ ∑l:Fin h,(‖physicalNormalColumnRead chart₀.stress l‖*rowHigh)*Δ := by
        apply Finset.sum_le_sum
        intro l _
        rw [factor,mul_assoc,mul_comm _ Δ]
        exact mul_le_mul cap ((highCols l).budget.2.2 k allowed z hz)
          (mul_nonneg (pow_nonneg v.property.le _) (norm_nonneg _)) (ratioNN.trans gain)
      _ = _ := by simp only [cost,Finset.sum_mul]
  · intro z hz
    change ‖metricRowRightInverse _ (B₀ z)‖≤1+K
    rw [←same z (body hz)]
    exact measured_riesz_section_price _ _ (inverse z hz).2.1 (inverse z hz).2.2.1
  · intro k hk z hz
    refine ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ellNN within k) (norm_nonneg _)).trans
      (frame.2 k hk z hz),?_⟩
    by_cases zero : k=0
    · subst k
      rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.norm_id_le
    · rw [iteratedFDeriv_const_of_ne zero,Pi.zero_apply,norm_zero,mul_zero]
      exact zero_le_one

#print axioms measured_material_grid_geometry

/-- The lower bound on the samples gives an open immersion domain containing
all of them. Only the derivative of the actual map is continued off the
closed sample set. -/
theorem measured_grid_immersion_open
    (Fc : Model→Target) (V Z : Set Model) (opened : IsOpen V) (inside : Z⊆V)
    (smooth : ContDiffOn ℝ ∞ Fc V) (α₀ : ℝ) (positive : 0<α₀)
    (gram : ∀z∈Z,∀a:Model,α₀^2*‖a‖^2 ≤ ‖fderiv ℝ Fc z a‖^2) :
    ∃ O : Set Model, IsOpen O ∧ Z⊆O ∧ O⊆V ∧ ∀y∈O,Injective (fderiv ℝ Fc y) := by
  let dF := fderiv ℝ Fc
  let W := ⋃z:Z,Metric.ball (dF z.val) (α₀/2)
  let O := V ∩ dF ⁻¹' W
  have dw : IsOpen W := isOpen_iUnion fun _ => Metric.isOpen_ball
  have continuous : ContinuousOn dF V :=
    (smooth.fderiv_of_isOpen opened (m:=∞) (by simp)).continuousOn
  refine ⟨O,continuous.isOpen_inter_preimage opened dw,?_,inter_subset_left,?_⟩
  · intro z hz
    exact ⟨inside hz,mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self (half_pos positive)⟩⟩
  intro y hy u v equal
  obtain ⟨z,hz⟩ := mem_iUnion.mp hy.2
  have small : ‖dF z.val-dF y‖ < α₀/2 := by
    rw [←dist_eq_norm,dist_comm]
    exact Metric.mem_ball.mp hz
  by_contra ne
  have npos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have atY : dF y (u-v)=0 := by rw [map_sub,equal,sub_self]
  have estimate := (dF z.val-dF y).le_opNorm (u-v)
  rw [ContinuousLinearMap.sub_apply,atY,sub_zero] at estimate
  have floor : α₀*‖u-v‖ ≤ ‖dF z.val (u-v)‖ := by
    apply (sq_le_sq₀ (mul_nonneg positive.le (norm_nonneg _)) (norm_nonneg _)).mp
    simpa only [mul_pow] using gram z.val z.property (u-v)
  have lt := mul_lt_mul_of_pos_right (small.trans (half_lt_self positive)) npos
  exact (not_lt_of_ge (floor.trans estimate)) lt

/-- Use the actual reached comparison on an occupied grid cell. The original
correction order supplies its Gram and position bounds, and the same measured
normal chart supplies its rows and frame on the full closed ball. The open
solving set is selected here and contains the entire ball. -/
theorem reached_measured_grid_geometry
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    {h : ℕ} (atlas₀ : BufferedScalarAtlas L n M) (windows : MixedPriceGeometry atlas₀)
    (centers : L→Model) (terminal : {t : ℝ // 0<t}) (small : (terminal:ℝ)≤1)
    (blocks₀ : ℕ→TransferBlock) (stage N : ℕ) (g₁ : Reference.Draft.Metric n M)
    (F : M→Target) (regular : ContMDiff IM 𝓘(ℝ,Target) ∞ F) (μ L₀ α₀ low : ℝ)
    (hμ : 0<μ) (one : μ≤1) (hα : 0<α₀) (fine : ℝ) (hn : 0≤fine)
    (hf : 2*fine≤blockExponent stage/4096)
    (state : PhysicalIterationState (n:=n) (M:=M))
    (source : PhysicalCorrectionOrderAt atlas₀ centers terminal blocks₀ g₁ F μ L₀ α₀ low stage N state)
    (phase : L→(ℕ⊕ℕ)→Model→ℝ) (wavelength : L→(ℕ⊕ℕ)→ℝ) (origins : L→Model)
    (b : {t : ℝ // 0<t}) (o:L) (idx:Fin n→ℤ)
    (occupied : (physicalGridSourceBody atlas₀ centers terminal origins b o idx).Nonempty)
    (observed : 2*materialGridRadius n b≤atlas₀.radius)
    (v : {t : ℝ // 0<t}) (ell Δ rowLow rowHigh frameFee K : ℝ)
    (ellNN : 0≤ell) (within : ell≤v) (gain : ell/(v:ℝ)≤Δ)
    (smoothing : ell≤state.width*state.amplitude^(blocks₀ stage).ε) :
    let site₀ := physicalMixedSite atlas₀ windows centers terminal small (blocks₀ stage) g₁ F regular μ hμ one
      stage fine hn hf state phase wavelength
    let ob := site₀.chart o
    let Fc := site₀.G ∘ (ob.symm : Model→M)
    let Z := Metric.closedBall (nativeGridCenter (origins o) b idx) (materialGridRadius n b)
    let identity := fun _ : Model => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    ∀ chart₀ : NormalMeanChart S₁ h site₀.G ob site₀.slope, Z⊆chart₀.domain →
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ Z chart₀.row rowLow →
    WeightedJetBound N v Z chart₀.row rowHigh → WeightedJetBound N v Z chart₀.frame frameFee →
    (∀z∈Z,FullMetricRowJetPrice (chart₀.metric z) 0 K (chart₀.row z)) →
    let cost := ∑l:Fin h,‖physicalNormalColumnRead chart₀.stress l‖
    ∃ O : Set Model, IsOpen O ∧ Z⊆O ∧ O⊆ob.target ∧
      (∀z∈O,chart₀.row z=physicalMaterialShapeRow chart₀.stress site₀.slope Fc chart₀.frame identity z) ∧
      (∀z∈Z,(∑l:Fin h,‖iteratedFDeriv ℝ 1
        (normalizedNormalShapeRow site₀.slope Fc (physicalShapeColumns chart₀.frame identity l)) z‖)≤cost*rowLow) ∧
      PhysicalSourceRowGeometry chart₀.stress site₀.slope Fc chart₀.frame identity O Z ell Δ N
        (α₀^2) (max L₀ 1) (cost*rowHigh) (1+K) frameFee 1 := by
  intro site₀ ob Fc Z identity chart₀ withinChart lows highs frames inverses cost
  have seen : Z⊆site₀.obs o := physicalGrid_closedBall_observed site₀ origins b o idx occupied observed
  have maps := source.carrier_map_prices small hα o Z Z Subset.rfl seen ell ellNN smoothing
  change ContDiffOn ℝ ∞ Fc Z ∧ (∀z∈Z,Injective (fderiv ℝ Fc z)) ∧
    (∀z∈Z,∀a:Model,α₀^2*‖a‖^2≤‖fderiv ℝ Fc z a‖^2) ∧
    (∀k≤N,∀z∈Z,ell^k*‖iteratedFDeriv ℝ (k+1) Fc z‖≤max L₀ 1) at maps
  have rg : ContMDiff IM 𝓘(ℝ,Target) ∞ site₀.G :=
    (show ContDiff ℝ ∞ (fun z:Target=>(site₀.scale:ℝ)⁻¹ • z) from
      contDiff_id.const_smul _).contMDiff.comp site₀.smooth
  have smooth : ContDiffOn ℝ ∞ Fc chart₀.domain :=
    ((rg.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (original_mixed_chart_maximal (site:=site₀) o))).contDiffOn).mono chart₀.inside
  obtain ⟨O,opened,body,domain,imm⟩ := measured_grid_immersion_open Fc chart₀.domain Z
    chart₀.openDomain withinChart smooth α₀ hα maps.2.2.1
  exact ⟨O,opened,body,domain.trans chart₀.inside,measured_material_grid_geometry chart₀ O Z opened
    domain body N v ell Δ (α₀^2) (max L₀ 1) rowLow rowHigh frameFee K ellNN within gain lows highs
    frames inverses (smooth.mono domain) imm maps.2.2.1 maps.2.2.2⟩

#print axioms reached_measured_grid_geometry


variable (H₁:ReachedGaussianTarget R E₀)

/-- The polynomial being compared to the genuinely placed positions
is exactly the intrinsic contribution already used to choose the
next global target. The equality holds for every truncation order,
including the orders smaller than three and four. -/
theorem ReachedGaussianTarget.truncated_contribution (order history grade:ℕ) (C d:ℝ)
    (i:↥E₀.labels) (z:(E₀.equation R i).domain) (p₀ p₁:Fin n) :
    let α:=materialChartPart (site.chart (owner i.val)) (E₀.amplitude R i)
    let u:=nativeSlotBasis n p₀
    let v:=nativeSlotBasis n p₁
    ∑a,truncatedMaskedSlot (E₀.gaussian R order i) a (H₁.coefficient R E₀ order history C i a)
      α u v grade d z.val=
      ∑j∈Finset.range (grade+1),d^j*chartTensorField (site.chart (owner i.val))
        (H₁.contribution R E₀ order history j C i).val z.val u v := by
  classical
  intro α u v
  let G:=E₀.gaussian R order i
  let E':=H₁.coefficient R E₀ order history C i
  have room (a) : closure (E₀.equation R i).domain ⊆interior (E' a).compactCenters :=
    H₁.thick R E₀ order history C i a
  simp_rw [truncatedMaskedSlot_coefficients]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.mul_sum]
  apply congrArg (d^j*·)
  rw [H₁.contribution_slot R E₀ order history j C i z p₀ p₁]
  exact material_table_masked_coefficient G (E₀.energy R order i) E' α p₀ p₁ room j z

theorem material_fee_le_sum {I₁:Type*} [Fintype I₁] (f:I₁→ℝ) (nf:∀i,0≤f i) (i:I₁):
    f i≤∑j,f j := Finset.single_le_sum (fun j _=>nf j) (Finset.mem_univ i)


/-- Read one selected coefficient in its actual Haar template. Both
the divided and original tables use the same covector, enumeration and
two mask values. -/
theorem ReachedGaussianTarget.densityRead_template (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {m₀:ℕ} (slots:Fin m₀≃Fin (R i.val).packet.count) (a:Fin m₀) :
    EqOn (H₁.densityRead R E₀ order j C i (slots a))
      (fun z=>materialSheetReader a ((R i.val).packet.templateRaw slots z)
        (if j=0 then C else 0,H₁.chartRead i z)) (E₀.equation R i).domain := by
  intro z hz
  let part:=materialChartPart (site.chart (owner i.val)) (E₀.part i)
  let Nd:=(R i.val).dividedEquation part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
  let Ad:=(R i.val).dividedCover part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
  let G:=(R i.val).dividedGaussian part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order
  let readings:=(R i.val).divided_template_readings part (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 slots order
  let p:MaterialSelectorHost (StrongDual ℝ S) n m₀:=(R i.val).packet.templateRaw slots z
  let x:Nd.domain:=⟨z,hz⟩
  let b:=(G.labels x (slots a)).1
  let Q:=(Ad x).menu b
  let H:=H₁.chartRead i z
  let u:=fun k:Fin m₀=>readings.coordinate x
    (Nd.projectMean z hz (Q.column (readings.enumeration x a k)))
  have rows:u=sheetVector a p:=by
    funext k
    exact ((readings.read x a ((p a).1 k)).trans
      (congrArg (fun T:StrongDual ℝ S=>readings.coordinate x (Nd.projectMean z hz T))
        (readings.column x a k))).symm
  let base:=if j=0 then C*(p a).2.2.2^2 else 0
  let mask:=(p a).2.2.1
  have ht:=Q.intensity_eq_in_coordinates ((Ad x).signed b) (readings.enumeration x a)
    (readings.coordinate x) base mask H a
  change Q.intensity base mask H (readings.enumeration x a a)=
      base*Real.exp (inner ℝ (u a) (matrixExponentialMomentInverse u 0))+
      mask^2*inner ℝ (u a) ((matrixExponentialHessian u 0).inverse
        (readings.coordinate x (Nd.projectMean z hz H))) at ht
  rw [rows,←readings.read x a H,readings.label x a] at ht
  rw [(H₁.densityRead_spec R E₀ order j C i (slots a)).2 ⟨z,hz⟩]
  change (Ad x).selected j C ((E₀.equation R i).readGlobalMeanTensor H₁.tensorField z)
    b (G.labels x (slots a)).2=_
  rw [←H₁.same i hz]
  change Q.intensity (if j=0 then C*((Ad x).guard b)^2 else 0) ((Ad x).mask b) H
      (G.labels x (slots a)).2=materialSheetReader a p (if j=0 then C else 0,H)
  rw [←readings.guard x a,←readings.mask x a,ht]
  change base*_+mask^2*_ =
    ((p a).2.2.2^2*Real.exp (inner ℝ (sheetVector a p a)
      (matrixExponentialMomentInverse (sheetVector a p) 0)))*(if j=0 then C else 0)+mask^2*_
  by_cases lead:j=0 <;> simp only [base,lead,if_true,if_false] <;> ring

/-- Every value of the original signed table can be read in arbitrary
point-dependent kernel coordinates. This is an equality on the whole
chosen room, so it also identifies the germs and their spatial jets. -/
theorem ReachedGaussianTarget.densityRead_in_moving_coordinates (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {m₀:ℕ} (slots:Fin m₀≃Fin (R i.val).packet.count) (a:Fin m₀) (changeBasis:Model→Model≃L[ℝ]Model) :
    EqOn (H₁.densityRead R E₀ order j C i (slots a))
      (fun z=>materialSheetReader a (materialReaderCoordinates (changeBasis z) ((R i.val).packet.templateRaw slots z))
        (if j=0 then C else 0,H₁.chartRead i z)) (E₀.equation R i).domain := by
  intro z hz
  let part:=materialChartPart (site.chart (owner i.val)) (E₀.part i)
  let Nd:=(R i.val).dividedEquation part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
  let Ad:=(R i.val).dividedCover part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1
  let G:=(R i.val).dividedGaussian part (E₀.charts i).1 (E₀.charts i).2.1 (E₀.charts i).2.2.1 order
  let readings:=(R i.val).divided_template_readings part (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 slots order
  let p₀:MaterialSelectorHost (StrongDual ℝ S) n m₀:=(R i.val).packet.templateRaw slots z
  let A₀:=changeBasis z
  let p:=materialReaderCoordinates A₀ p₀
  let x:Nd.domain:=⟨z,hz⟩
  let b:=(G.labels x (slots a)).1
  let Q:=(Ad x).menu b
  let H:=H₁.chartRead i z
  let coord:=(readings.coordinate x).trans A₀
  let u:=fun k:Fin m₀=>coord (Nd.projectMean z hz (Q.column (readings.enumeration x a k)))
  have rows:u=sheetVector a p:=by
    funext k
    apply congrArg A₀
    exact ((readings.read x a ((p₀ a).1 k)).trans
      (congrArg (fun T:StrongDual ℝ S=>readings.coordinate x (Nd.projectMean z hz T))
        (readings.column x a k))).symm
  let base:=if j=0 then C*(p a).2.2.2^2 else 0
  let mask:=(p a).2.2.1
  have ht:=Q.intensity_eq_in_coordinates ((Ad x).signed b) (readings.enumeration x a)
    coord base mask H a
  change Q.intensity base mask H (readings.enumeration x a a)=
      base*Real.exp (inner ℝ (u a) (matrixExponentialMomentInverse u 0))+
      mask^2*inner ℝ (u a) ((matrixExponentialHessian u 0).inverse
        (coord (Nd.projectMean z hz H))) at ht
  have pairing:coord (Nd.projectMean z hz H)=(p a).2.1 H:=by
    change A₀ (readings.coordinate x (Nd.projectMean z hz H))=A₀ ((p₀ a).2.1 H)
    exact congrArg A₀ (readings.read x a H).symm
  rw [rows,pairing,readings.label x a] at ht
  rw [(H₁.densityRead_spec R E₀ order j C i (slots a)).2 ⟨z,hz⟩]
  change (Ad x).selected j C ((E₀.equation R i).readGlobalMeanTensor H₁.tensorField z)
    b (G.labels x (slots a)).2=_
  rw [←H₁.same i hz]
  change Q.intensity (if j=0 then C*((Ad x).guard b)^2 else 0) ((Ad x).mask b) H
      (G.labels x (slots a)).2=materialSheetReader a p (if j=0 then C else 0,H)
  rw [←readings.guard x a,←readings.mask x a,ht]
  change base*_+mask^2*_ =
    ((p a).2.2.2^2*Real.exp (inner ℝ (sheetVector a p a)
      (matrixExponentialMomentInverse (sheetVector a p) 0)))*(if j=0 then C else 0)+mask^2*_
  by_cases lead:j=0 <;> simp only [base,lead,if_true,if_false] <;> ring

/-- Price the extended selected density on the original open equation
domain. The bound is uniform over all subsets of the early label bank.
Only a first power of the new target's own jet budget is charged. -/
theorem ReachedGaussianTarget.densityRead_paid (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {m₀:ℕ} (slots:Fin m₀≃Fin (R i.val).packet.count) (maxCount:ℕ) (hm:m₀≤maxCount)
    (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) (v:{s:ℝ//0<s}) (Z:Set Model)
    (inside:Z⊆(E₀.equation R i).domain) (slow targetFee:ℝ) (one:1≤slow)
    (value:∀z∈(E₀.equation R i).domain,‖(R i.val).packet.templateRaw slots z‖≤M₀)
    (margin:∀z∈(E₀.equation R i).domain,∀a:Fin m₀,∀u:Model,‖u‖=1→
      let p:=(R i.val).packet.templateRaw slots z a
      ∃k,γ≤inner ℝ (p.2.1 (p.1 k)) u)
    (rawPrice:WeightedJetBound J v Z ((R i.val).packet.templateRaw slots) slow)
    (targetPrice:WeightedJetBound J v Z (H₁.chartRead i) targetFee) :
    ∀a:Fin (R i.val).packet.count,WeightedJetBound J v Z (H₁.densityRead R E₀ order j C i a)
      (2^J*((J.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n maxCount M₀ γ positive J*slow^J)*
       max ‖if j=0 then C else 0‖ targetFee) := by
  intro label
  let a:=slots.symm label
  let raw:=(R i.val).packet.templateRaw slots
  let base:=if j=0 then C else 0
  let U:=(E₀.equation R i).domain
  have hU:IsOpen U:=(E₀.equation R i).openDomain
  have source:U⊆(R i.val).packet.window:=(R i.val).subset
  have fee:=material_sheet_weight_jets a M₀ γ positive J hU inside raw
    (((R i.val).packet.templateRaw_smooth slots).mono source)
    (fun z hz=>⟨value z hz,margin z hz a⟩) v slow targetFee base one rawPrice
    (H₁.chartRead i) (H₁.smooth i).contDiffOn targetPrice
  have uniform:=materialSheetJetFee_le (StrongDual ℝ S) n maxCount m₀ hm M₀ γ positive J
  have slowNN:0≤slow:=zero_le_one.trans one
  have last:0≤max ‖base‖ targetFee:=(norm_nonneg _).trans (le_max_left _ _)
  have enlarge:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left uniform (Nat.cast_nonneg _))
      (pow_nonneg slowNN J)) (by positivity : 0≤(2:ℝ)^J)) last
  refine ⟨fee.1.trans enlarge,?_⟩
  intro k hk z hz
  have eqn:=H₁.densityRead_template R E₀ order j C i slots a
  have germ:(H₁.densityRead R E₀ order j C i label)=ᶠ[𝓝 z]
      (fun y=>materialSheetReader a (raw y) (base,H₁.chartRead i y)):=by
    filter_upwards [hU.mem_nhds (inside hz)] with y hy
    simpa only [a,slots.apply_symm_apply] using eqn hy
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  exact (fee.2 k hk z hz).trans enlarge

/-- Prices in a common reparametrization of the true room read the
actual table with its original density. Bounds on that reparametrized
field can therefore be supplied directly at the observation scale. -/
theorem ReachedGaussianTarget.densityRead_paid_in_moving_coordinates (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {m₀:ℕ} (slots:Fin m₀≃Fin (R i.val).packet.count) (maxCount:ℕ) (hm:m₀≤maxCount)
    (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) (v:{s:ℝ//0<s}) (Z:Set Model)
    (inside:Z⊆(E₀.equation R i).domain) (slow targetFee:ℝ) (one:1≤slow)
    (changeBasis:Model→Model≃L[ℝ]Model)
    (regular:ContDiffOn ℝ ∞ (fun z=>materialReaderCoordinates (changeBasis z)
      ((R i.val).packet.templateRaw slots z)) (E₀.equation R i).domain)
    (value:∀z∈(E₀.equation R i).domain,
      ‖materialReaderCoordinates (changeBasis z) ((R i.val).packet.templateRaw slots z)‖≤M₀)
    (margin:∀z∈(E₀.equation R i).domain,∀a:Fin m₀,∀u:Model,‖u‖=1→
      let p:=materialReaderCoordinates (changeBasis z) ((R i.val).packet.templateRaw slots z) a
      ∃k,γ≤inner ℝ (p.2.1 (p.1 k)) u)
    (rawPrice:WeightedJetBound J v Z (fun z=>materialReaderCoordinates (changeBasis z)
      ((R i.val).packet.templateRaw slots z)) slow)
    (targetPrice:WeightedJetBound J v Z (H₁.chartRead i) targetFee) :
    ∀a:Fin (R i.val).packet.count,WeightedJetBound J v Z (H₁.densityRead R E₀ order j C i a)
      (2^J*((J.factorial:ℝ)*materialSheetPrice (StrongDual ℝ S) n maxCount M₀ γ positive J*slow^J)*
       max ‖if j=0 then C else 0‖ targetFee) := by
  intro label
  let a:=slots.symm label
  let raw:=fun z=>materialReaderCoordinates (changeBasis z) ((R i.val).packet.templateRaw slots z)
  let base:=if j=0 then C else 0
  let U:=(E₀.equation R i).domain
  have hU:IsOpen U:=(E₀.equation R i).openDomain
  have source:U⊆(R i.val).packet.window:=(R i.val).subset
  have fee:=material_sheet_weight_jets a M₀ γ positive J hU inside raw
    regular
    (fun z hz=>⟨value z hz,margin z hz a⟩) v slow targetFee base one rawPrice
    (H₁.chartRead i) (H₁.smooth i).contDiffOn targetPrice
  have uniform:=materialSheetJetFee_le (StrongDual ℝ S) n maxCount m₀ hm M₀ γ positive J
  have slowNN:0≤slow:=zero_le_one.trans one
  have last:0≤max ‖base‖ targetFee:=(norm_nonneg _).trans (le_max_left _ _)
  have enlarge:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left uniform (Nat.cast_nonneg _))
      (pow_nonneg slowNN J)) (by positivity : 0≤(2:ℝ)^J)) last
  refine ⟨fee.1.trans enlarge,?_⟩
  intro k hk z hz
  have eqn:=H₁.densityRead_in_moving_coordinates R E₀ order j C i slots a changeBasis
  have germ:(H₁.densityRead R E₀ order j C i label)=ᶠ[𝓝 z]
      (fun y=>materialSheetReader a (raw y) (base,H₁.chartRead i y)):=by
    filter_upwards [hU.mem_nhds (inside hz)] with y hy
    simpa only [a,slots.apply_symm_apply] using eqn hy
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  exact (fee.2 k hk z hz).trans enlarge

/-- The covector read by the new global stage, expressed entirely in
terms of the earlier material tensors in their actual charts. -/
def ReachedGaussianPartition.previousMaterialRows (order:ℕ) (C:ℝ) (j:ℕ) (i:↥E₀.labels) (z:Model) :
    StrongDual ℝ S :=
  let stage:=E₀.sharedTargets R order C
  Neg.neg (∑b:Fin (j+1),∑l:↥E₀.labels,
    integerFeedbackStressRead (E₀.equation R i).stress
      (chartTensorField (site.chart (owner i.val))
        ((stage ((j+1)-(b.val+1))).contribution R E₀ order ((j+1)-(b.val+1)) (b.val+1) C l).val z))

theorem ReachedGaussianPartition.succ_read_previous (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    {z:Model} (hz:z∈(E₀.equation R i).domain) :
    (E₀.sharedTargets R order C (j+1)).chartRead i z=E₀.previousMaterialRows R order C j i z := by
  classical
  rw [(E₀.sharedTargets R order C (j+1)).same i hz,
    (E₀.equation R i).readGlobalMeanTensor_eq_fixedStressRead,E₀.sharedTargets_succ R order j C]
  simp only [Function.comp_apply,ReachedGaussianPartition.previousMaterialRows,materialTensorSum_chart,
    ReachedGaussianTarget.totalCoefficient,one_smul,neg_one_smul,map_neg,map_sum]

/-- The matrix response is the very one used by the elected label at
every positive stage. Its offset occurs only in the zeroth intensity. -/
def ReachedGaussianPartition.actualResponse (order:ℕ) (i:↥E₀.labels) (a:Fin (R i.val).packet.count)
    (z:Model) : StrongDual ℝ S →L[ℝ] ℝ :=
  ((R i.val).selectedGeometry (materialChartPart (site.chart (owner i.val)) (E₀.part i)) (E₀.charts i).1
    (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).extendedResponse z

theorem ReachedGaussianPartition.succ_intensity_previous (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) (z:(E₀.equation R i).domain) :
    let G:=E₀.gaussian R order i
    (E₀.sharedTargets R order C (j+1)).intensities R E₀ (j+1) C i z ((G.labels z a).1) ((G.labels z a).2)=
      E₀.actualResponse R order i a z.val (E₀.previousMaterialRows R order C j i z.val) := by
  intro G
  let H₁:=E₀.sharedTargets R order C (j+1)
  rw [←((H₁.densityRead_spec R E₀ order (j+1) C i a).2 z)]
  simp only [ReachedGaussianTarget.densityRead,SpatialGaussianFamily.SelectedLabelGeometry.extendedSelected,
    Nat.succ_ne_zero,ite_false,zero_mul,zero_add,ReachedGaussianPartition.actualResponse,H₁,
    E₀.succ_read_previous R order j C i z.property]

/-- The automatic prices supplied by the reached finite source bound
the actual positive-stage tensor sums on all its compact collars. They
are quantified after this partition and its material fields. -/
theorem ReachedGaussianPartition.attained_previous_prices (order p J:ℕ) (C:ℝ) :
    ∃b:Fin p→ℝ,(∀j,0≤b j) ∧ ∀(i:↥E₀.labels) (j:Fin p) (k:ℕ),k≤J→
      ∀z∈closedBall (R i.val).center (E₀.width i.val),
      ‖iteratedFDeriv ℝ k (E₀.previousMaterialRows R order C j.val i) z‖≤b j := by
  classical
  let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
  let H₁:=E₀.sharedTargets R order C
  choose b pos paid using fun (j:Fin p)=>
    exists_compact_coefficient_jet_price K (fun i=>isCompact_closedBall _ _)
      ((H₁ (j.val+1)).chartRead) (fun i z _=>((H₁ (j.val+1)).smooth i).contDiffAt) 0 J
  refine ⟨b,pos,?_⟩
  intro i j k hk z hz
  have inside:(E₀.equation R i).domain∈𝓝 z:=
    (show IsOpen (E₀.equation R i).domain from isOpen_ball).mem_nhds (((E₀.buffer i.val).2 hz).1)
  have same:(H₁ (j.val+1)).chartRead i=ᶠ[𝓝 z] E₀.previousMaterialRows R order C j.val i:=
    eventuallyEq_of_mem inside fun w hw=>E₀.succ_read_previous R order j.val C i hw
  rw [←(same.iteratedFDeriv ℝ k).eq_of_nhds]
  simpa only [Nat.add_zero] using paid j i k hk z hz

/-- A single bound for all actual linear label responses on the
already chosen closed rooms, independently of the history degree. -/
theorem ReachedGaussianPartition.attained_response_price (order:ℕ) :
    ∃L₀>0,∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count) (z:Model),
    z∈closedBall (R i.val).center (E₀.width i.val)→‖E₀.actualResponse R order i a z‖≤L₀ := by
  classical
  have reg (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
      Continuous (E₀.actualResponse R order i a):=
    ((R i.val).selectedGeometry (materialChartPart (site.chart (owner i.val)) (E₀.part i)) (E₀.charts i).1
      (E₀.charts i).2.1 (E₀.charts i).2.2.1 order a).extendedResponse_smooth.continuous
  choose b high using fun (i:↥E₀.labels) (a:Fin (R i.val).packet.count)=>
    (isCompact_closedBall (R i.val).center (E₀.width i.val)).exists_bound_of_continuousOn (reg i a).continuousOn
  let c:=fun i:↥E₀.labels=>∑a:Fin (R i.val).packet.count,|b i a|
  have nc (i):0≤c i:=Finset.sum_nonneg fun a _=>abs_nonneg _
  have total:0≤∑i,c i:=Finset.sum_nonneg fun i _=>nc i
  refine ⟨1+∑i,c i,by linarith,?_⟩
  intro i a z hz
  exact (high i a z hz).trans ((le_abs_self _).trans
    ((material_fee_le_sum _ (fun j=>abs_nonneg (b i j)) a).trans
      ((material_fee_le_sum c nc i).trans (by linarith))))

/-- A fixed zeroth scalar gives one actual lower bound simultaneously
over all retained labels and compact physical center collars. -/
theorem ReachedGaussianPartition.attained_initial_floor (order:ℕ) (C:ℝ) :
    let N:=E₀.equation R
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    (∀i a (z:(N i).domain),z.val∈K i→0<(stages 0).intensities R E₀ 0 C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    ∃m>0,∀i a (z:(N i).domain),z.val∈K i→m≤(stages 0).intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro N G stages K leading
  let v (i:↥E₀.labels) (a:Fin (R i.val).packet.count):=(stages 0).densityRead R E₀ order 0 C i a
  have each (i:↥E₀.labels) (a:Fin (R i.val).packet.count):
      ∃m:ℝ,0<m ∧ ∀w∈K i,m≤v i a w:=by
    have ne:(K i).Nonempty:=⟨(R i.val).center,Metric.mem_closedBall_self (E₀.buffer i.val).1.le⟩
    have spec:=(stages 0).densityRead_spec R E₀ order 0 C i a
    obtain ⟨w,hw,low⟩:=(isCompact_closedBall (R i.val).center (E₀.width i.val)).exists_isMinOn ne
      spec.1.continuous.continuousOn
    let z:(N i).domain:=⟨w,((E₀.buffer i.val).2 hw).1⟩
    exact ⟨v i a w,(leading i a z hw).trans_eq (spec.2 z).symm,fun y hy=>low hy⟩
  choose u pos lower using each
  have all:∀ᶠ d:ℝ in 𝓝[>] 0,∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),d<u i a:=
    eventually_all.mpr fun i=>eventually_all.mpr fun a=>(eventually_lt_nhds (pos i a)).filter_mono nhdsWithin_le_nhds
  obtain ⟨m,hm,small⟩:=((self_mem_nhdsWithin:∀ᶠ d:ℝ in 𝓝[>] 0,0<d).and all).exists
  refine ⟨m,hm,?_⟩
  intro i a z hz
  exact ((small i a).le.trans (lower i a z.val hz)).trans_eq
    (((stages 0).densityRead_spec R E₀ order 0 C i a).2 z)

theorem ReachedGaussianPartition.intensity_polynomial_response (order p:ℕ) (C d:ℝ)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (z:(E₀.equation R i).domain) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    let k₀:=(G.labels z a).1
    let k₁:=(G.labels z a).2
    ∑k:Fin (p+1),d^k.val*(stages k.val).intensities R E₀ k.val C i z k₀ k₁=
      (stages 0).intensities R E₀ 0 C i z k₀ k₁+
      E₀.actualResponse R order i a z.val
        (∑j:Fin p,d^(j.val+1) • E₀.previousMaterialRows R order C j.val i z.val) := by
  intro G stages k₀ k₁
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,map_sum,map_smul,smul_eq_mul]
  apply congrArg (_+·)
  exact Finset.sum_congr rfl fun j _=>congrArg (d^(j.val+1)*·)
    (E₀.succ_intensity_previous R order j.val C i a z)

private theorem physical_material_finite_tail
    {Z E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (K : Set Z) (U : Fin p → Z → E) (B loss : Fin p → ℝ)
    {h e s d : ℝ} (hh : 0 < h) (h₁ : h ≤ 1)
    (hd : 0 ≤ d) (hwidth : d ≤ Real.sqrt (h ^ e))
    (hB : ∀ j, 0 ≤ B j)
    (gap : ∀ j : Fin p, loss j + s ≤ ((j.val + 1 : ℕ) : ℝ) * e / 2)
    (cost : ∀ z ∈ K, ∀ j, ‖U j z‖ ≤ B j * h ^ (-loss j)) :
    ∀ z ∈ K, ‖∑ j : Fin p, d ^ (j.val + 1) • U j z‖ ≤ h ^ s * ∑ j : Fin p, B j := by
  have root : Real.sqrt (h ^ e) = h ^ (e / 2) := calc
    Real.sqrt (h ^ e) = (h ^ e) ^ (1 / (2 : ℝ)) := Real.sqrt_eq_rpow _
    _ = h ^ (e * (1 / (2 : ℝ))) := (Real.rpow_mul hh.le e _).symm
    _ = h ^ (e / 2) := congrArg (fun t : ℝ => h ^ t) (by ring)
  have hd' : d ≤ h ^ (e / 2) := by simpa only [root] using hwidth
  intro z hz
  have term (j : Fin p) : ‖d ^ (j.val + 1) • U j z‖ ≤ h ^ s * B j := by
    let k : ℕ := j.val + 1
    have gain : s ≤ (e / 2) * (k : ℝ) + (-loss j) := calc
      s ≤ ((j.val + 1 : ℕ) : ℝ) * e / 2 - loss j := by linarith only [gap j]
      _ = (e / 2) * (k : ℝ) + (-loss j) := by dsimp only [k]; ring
    calc
      ‖d ^ (j.val + 1) • U j z‖ = d ^ k * ‖U j z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hd _)]
      _ ≤ (h ^ (e / 2)) ^ k * (B j * h ^ (-loss j)) :=
        mul_le_mul (pow_le_pow_left₀ hd hd' k) (cost z hz j) (norm_nonneg _)
          (pow_nonneg (Real.rpow_nonneg hh.le _) k)
      _ = h ^ ((e / 2) * (k : ℝ) + (-loss j)) * B j := by
        rw [Real.rpow_add hh, Real.rpow_mul_natCast hh.le]; ring
      _ ≤ h ^ s * B j := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hh h₁ gain) (hB j)
  calc
    ‖∑ j : Fin p, d ^ (j.val + 1) • U j z‖ ≤ ∑ j : Fin p, ‖d ^ (j.val + 1) • U j z‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin p, h ^ s * B j := Finset.sum_le_sum (fun j _ => term j)
    _ = h ^ s * ∑ j : Fin p, B j := by rw [Finset.mul_sum]

/-- Spend an already purchased growth bound on the earlier physical
tensor contributions. One use of the original fixed-source threshold
pays the common response term of every real label, for both band widths.
Neither the scalar C nor the amplitude h is chosen in this result. -/
theorem ReachedGaussianPartition.positive_at_fixed_source_threshold (order p stage:ℕ) (C:ℝ)
    (P:PhysicalFeedbackParameters n stage) (loss B:Fin p→ℝ) {m L₀ s h₀:ℝ}
    (mpos:0<m) (lp:0<L₀) (sp:0<s) (hh:0<h₀) (nb:∀j,0≤B j)
    (gap:∀j:Fin p,loss j+s≤((j.val+1:ℕ):ℝ)*blockExponent stage/2) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    (∀i a (z:(E₀.equation R i).domain),z.val∈K i→m≤(stages 0).intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2) →
    (∀i a z,z∈K i→‖E₀.actualResponse R order i a z‖≤L₀) →
    (∀i (j:Fin p) z,z∈K i→‖E₀.previousMaterialRows R order C j.val i z‖≤B j*h₀^(-loss j)) →
    h₀≤fixedSourceThreshold (L₀*∑j,B j) s (m/2) →
    ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β)→
    ∀d∈Icc (0:ℝ) (Real.sqrt (h₀^x)),∀i a (z:(E₀.equation R i).domain),z.val∈K i→
      m/2≤∑k:Fin (p+1),d^k.val*(stages k.val).intensities R E₀ k.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2 := by
  classical
  intro G stages K initial bound prices entry x band d hd i a z hz
  have nsum:0≤∑j,B j:=Finset.sum_nonneg fun j _=>nb j
  have hs:=fixedSourceThreshold_spec (mul_nonneg lp.le nsum) sp (half_pos mpos)
  have one:h₀≤1:=entry.trans hs.2.1.le
  have expo:blockExponent stage≤x:=by rcases band with rfl|rfl <;> linarith only [P.beta_pos]
  have usable:d≤Real.sqrt (h₀^blockExponent stage):=
    hd.2.trans (Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge hh one expo))
  have cash:h₀^s*(L₀*∑j,B j)≤m/2:=by
    simpa only [one_mul,pow_one] using hs.2.2 h₀ 1 hh entry zero_lt_one le_rfl 1 le_rfl
      (L₀*∑j,B j) (mul_nonneg lp.le nsum) le_rfl
  let sumV:=∑j:Fin p,d^(j.val+1) • E₀.previousMaterialRows R order C j.val i z.val
  let f:=E₀.actualResponse R order i a z.val
  have size:‖sumV‖≤h₀^s*∑j,B j:=physical_material_finite_tail (K i)
    (fun j:Fin p=>E₀.previousMaterialRows R order C j.val i) B loss hh one hd.1 usable nb gap
      (fun y hy j=>prices i j y hy) z.val hz
  have amount:‖f sumV‖≤m/2:=calc
    _ ≤ ‖f‖*‖sumV‖:=f.le_opNorm sumV
    _ ≤ L₀*‖sumV‖:=mul_le_mul_of_nonneg_right (bound i a z.val hz) (norm_nonneg _)
    _ ≤ L₀*(h₀^s*∑j,B j):=mul_le_mul_of_nonneg_left size lp.le
    _ = h₀^s*(L₀*∑j,B j):=by ring
    _ ≤ m/2:=cash
  rw [E₀.intensity_polynomial_response R order p C d i a z]
  have absBound:|f sumV|≤m/2:=by simpa only [Real.norm_eq_abs] using amount
  have low:-(m/2)≤f sumV:=(abs_le.mp absBound).1
  change m/2≤(stages 0).intensities R E₀ 0 C i z ((G i).labels z a).1 ((G i).labels z a).2+f sumV
  linarith only [low,initial i a z hz]

/-- For fixed material data, the explicit threshold is computed from
their attained previous rows, the common response and the original
leading density floor. No subsequent positive width or new scalar is
selected. In families where the rooms themselves depend on h, the
preceding theorem permits independent earlier prices with losses. -/
theorem ReachedGaussianPartition.attained_fixed_density_threshold (order p stage:ℕ) (C:ℝ)
    (P:PhysicalFeedbackParameters n stage) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    (∀i a (z:(E₀.equation R i).domain),z.val∈K i→
      0<(stages 0).intensities R E₀ 0 C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    ∃m>0,∃L₀>0,∃b:Fin p→ℝ,(∀j,0≤b j) ∧
    (∀i a z,z∈K i→‖E₀.actualResponse R order i a z‖≤L₀) ∧
    (∀i (j:Fin p) z,z∈K i→‖E₀.previousMaterialRows R order C j.val i z‖≤b j) ∧
    ∀h₀:ℝ,0<h₀→h₀≤fixedSourceThreshold (L₀*∑j,b j) (blockExponent stage/4) (m/2)→
    ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β)→
    ∀d∈Icc (0:ℝ) (Real.sqrt (h₀^x)),∀i a (z:(E₀.equation R i).domain),z.val∈K i→
      m/2≤∑k:Fin (p+1),d^k.val*(stages k.val).intensities R E₀ k.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2 := by
  intro G stages K leading
  obtain ⟨m,mp,hm⟩:=E₀.attained_initial_floor R order C leading
  obtain ⟨L₀,lp,response⟩:=E₀.attained_response_price R order
  obtain ⟨b,nonneg,jet⟩:=E₀.attained_previous_prices R order p 0 C
  have value (i:↥E₀.labels) (j:Fin p) (z:Model) (hz:z∈K i):
      ‖E₀.previousMaterialRows R order C j.val i z‖≤b j:=by
    simpa only [norm_iteratedFDeriv_zero] using jet i j 0 le_rfl z hz
  refine ⟨m,mp,L₀,lp,b,nonneg,response,value,?_⟩
  intro h₀ hh paid
  have e:=blockExponent_pos stage
  have gap (j:Fin p): (0:ℝ)+blockExponent stage/4≤((j.val+1:ℕ):ℝ)*blockExponent stage/2:=by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) e.le]
  apply E₀.positive_at_fixed_source_threshold R order p stage C P (fun _=>0) b mp lp
    (by positivity) hh nonneg gap hm response _ paid
  intro i j z hz
  simpa only [neg_zero,Real.rpow_zero,mul_one] using value i j z hz

end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
