import CriticalEmbedding.Coefficients.Shape.MaterialWidth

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

section MixedCutoffDerivativeBounds

open Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric
variable {J P : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The whole ambient derivative is restricted to constant inverse
radius by one affine inclusion of norm at most one. -/
private theorem power_cut_gram_mixed (ν:ℝ) (hν:0<ν) (menu:GrowingPrimaryMenu J P n)
    (flat:∀y:Model,‖y‖<1→menu.cutoff y=1) (u v:Model) (order q:ℕ) :
    ∃B>0,∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,∀j≤order,
      ‖iteratedFDeriv ℝ j (packetCutGram menu u v (d^ν)-menu.fullSlot u v) (p,y)‖
        ≤ d^q*(B*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
  let H:=fun w:(ℝ×P)×Model=>(menu.mark w.1.2).windowDifference menu.cutoff menu.coordinate
    menu.grade menu.powers u v w.1.1 w.2
  let L:P×Model→L[ℝ](ℝ×P)×Model:=
    ((0:P×Model→L[ℝ]ℝ).prod (ContinuousLinearMap.fst ℝ P Model)).prod (ContinuousLinearMap.snd ℝ P Model)
  have nL : ‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(((0:ℝ),x.1),x.2)‖≤1*‖x‖
    simp [Prod.norm_def]
  have eq (ρ:ℝ) (x:P×Model) : (((ρ,(0:P)),(0:Model))+L x)=((ρ,x.1),x.2) := by simp [L]
  have diff (ρ:ℝ) :
      (fun x:P×Model=>H (((ρ,(0:P)),(0:Model))+L x))=packetCutGram menu u v ρ-menu.fullSlot u v := by
    funext x
    rw [eq]
    simp [H,PolynomialMark.windowDifference,GrowingPrimaryMenu.fullSlot,packetCutGram,PolynomialMark.cutSlot,
      PolynomialMark.chartAmplitude,flat 0 (by simp),mul_sub]
  obtain ⟨B,hB,_,⟨f,sf,equal⟩,_,bound⟩ := finite_polynomial_growing_tail menu.mark menu.smoothMark menu.cutoff
    menu.compactCutoff menu.smoothCutoff flat menu.coordinate menu.grade menu.powers u v
    menu.parameters menu.compactParameters menu.positive menu.coercive order (gaussianEscapeOrder ν q)
  refine ⟨B,hB,?_⟩
  intro d hd p hp y j hj
  let ρ:=d^ν
  let base:=( (ρ,(0:P)),(0:Model))
  let hit:=((ρ,p),y)
  have loc : H=ᶠ[𝓝 hit] f:=equal ρ p hp y
  have atPoint : base+L (p,y)=hit:=eq _ _
  have «near» : (fun x:P×Model=>H (base+L x))=ᶠ[𝓝 (p,y)] (fun x=>f (base+L x)) := by
    have h: Tendsto (fun x:P×Model=>base+L x) (𝓝 (p,y)) (𝓝 hit):=
      atPoint ▸ (continuous_const.add L.continuous).continuousAt.tendsto
    exact loc.comp_tendsto h
  rw [←diff ρ,(«near».iteratedFDeriv ℝ j).eq_of_nhds]
  apply (material_affine_slice_bound f sf base L nL _ j).trans
  rw [atPoint,←(loc.iteratedFDeriv ℝ j).eq_of_nhds]
  have b:=bound (h:=d) (ν:=ν) hd hν.le p hp y j hj
  exact b.trans (mul_le_mul_of_nonneg_right (radius_power_gain hν hd q) (by positivity))

/-- Full joint angle/width/center/offset derivatives of the cutoff
error have arbitrary gain. For the mixed position slot the proof
takes one more joint derivative of the actual synthetic mass row. -/
theorem power_cut_packet_mixed (ν:ℝ) (hν:0<ν) (menu:GrowingPrimaryMenu J P n)
    (flat:∀y:Model,‖y‖<1→menu.cutoff y=1) (test:Fin n) (slot:(Model×Model)⊕Option Model) (order q:ℕ) :
    ∃B>0,∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,∀j≤order,
      ‖iteratedFDeriv ℝ j (cutTranslatedPacketSlot menu slot (d^ν)-translatedPacketSlot menu slot) (p,y)‖
        ≤ d^q*(B*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
  cases slot with
  | inl uv => exact power_cut_gram_mixed ν hν menu flat uv.1 uv.2 order q
  | inr dir =>
    let w:=nativeSlotBasis n test
    let ξ:=((nativeSlotBasis n).coord test).toContinuousLinearMap
    let M₀:=positionMassMenu menu ξ
    have one:ξ w=1:=by simp [w,ξ,Module.Basis.coord_apply]
    have full : M₀.fullSlot w w=positionMassDensity menu:=mass_slot menu ξ w one
    have cut (s:ℝ):packetCutGram M₀ w w s=packetCutMass menu s:=gram_cut_mass menu test s
    cases dir with
    | none =>
      change ∃B>0,∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,∀j≤order,
        ‖iteratedFDeriv ℝ j (packetCutMass menu (d^ν)-positionMassDensity menu) (p,y)‖≤_
      simp_rw [←cut,←full]
      exact power_cut_gram_mixed ν hν M₀ flat w w order q
    | some u =>
      obtain ⟨B,hB,bd⟩:=power_cut_gram_mixed ν hν M₀ flat w w (order+1) q
      let V:P×Model:=(0,u)
      refine ⟨(1+‖V‖)*B,mul_pos (by positivity) hB,?_⟩
      intro d hd p hp y j hj
      let A₀:=packetCutGram M₀ w w (d^ν)
      let B₀:=M₀.fullSlot w w
      let H₀:=A₀-B₀
      have sa:ContDiff ℝ ∞ A₀:=packetCutGram_regular _ _ _ _
      have sb:ContDiff ℝ ∞ B₀:=M₀.fullSlot_smooth w w
      have sf:ContDiff ℝ ∞ H₀:=sa.sub sb
      have eq : cutTranslatedPacketSlot menu (.inr (some u)) (d^ν)-translatedPacketSlot menu (.inr (some u))=
          fun x=>(fderiv ℝ H₀ x) V := by
        funext x
        change (fderiv ℝ (packetCutMass menu (d^ν)) x) V-(fderiv ℝ (positionMassDensity menu) x) V=_
        rw [←cut,←full,show fderiv ℝ H₀ x=fderiv ℝ A₀ x-fderiv ℝ B₀ x from
          fderiv_sub (sa.differentiable (by simp) x) (sb.differentiable (by simp) x)]
        rfl
      have atp:ContDiffAt ℝ j (fderiv ℝ H₀) (p,y):=
        ((sf.fderiv_right (m:=∞) (by simp)).contDiffAt).of_le (by simp)
      rw [eq]
      apply (norm_iteratedFDeriv_clm_apply_const (c:=V) atp le_rfl).trans
      rw [norm_iteratedFDeriv_fderiv]
      have m:=mul_le_mul_of_nonneg_left (bd d hd p hp y (j+1) (by omega)) (norm_nonneg V)
      apply m.trans
      have pos : 0≤d^q*(B*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)):=by positivity
      change ‖V‖*(d^q*(B*_))≤d^q*((1+‖V‖)*B*_)
      nlinarith only [pos]

end MixedCutoffDerivativeBounds

section FixedGaussianPrice

open Endpoint GaussianPrimary CriticalEmbedding.Convergence Metric

/-- Width, scalar weight, frequency, the two Hessian forms, and the
two original ground positions on one physical sheet. -/
abbrev GroundParameterSpace (n:ℕ) :=
  (ℝ×ℝ) × (StrongDual ℝ (CriticalEmbedding.E n) ×
    (ChartForm (CriticalEmbedding.E n) × (ChartForm (CriticalEmbedding.E n) ×
      (CriticalEmbedding.E (criticalDim n) × CriticalEmbedding.E (criticalDim n)))))

def parameterMark (p:GroundParameterSpace n) : PolynomialMark (Fin 1) n (criticalDim n) :=
  ⟨p.1.1,p.1.2,p.2.1,p.2.2.1,p.2.2.2.1,fun _=>p.2.2.2.2.1,fun _=>p.2.2.2.2.2⟩

def groundParameterBody (n:ℕ) (rate cap:ℝ) : Set (GroundParameterSpace n) :=
  closedBall 0 (max 1 cap) ∩ ⋂ y:CriticalEmbedding.E n,
    {p | rate*‖y‖^2≤(parameterMark p).damping y y}

private theorem groundParameterBody_compact (rate cap:ℝ) :
    IsCompact (groundParameterBody n rate cap) := by
  apply (isCompact_closedBall _ _).inter_right
  apply isClosed_iInter
  intro y
  apply isClosed_le continuous_const
  change Continuous (fun p:GroundParameterSpace n=>p.2.2.1 y y)
  fun_prop

/-- This fixed menu can be bought before selecting the material
parameters. Its subset is defined by the same least quadratic damping
and the same size bound for the two Hessians and ground vectors. -/
def physicalGroundCutoff (n:ℕ) : CriticalEmbedding.E n→ℝ :=
  (⟨1,2,one_pos,by norm_num⟩:ContDiffBump (0:CriticalEmbedding.E n))

def groundParameterMenu (n:ℕ) (rate cap:ℝ) (positive:0<rate) :
    GrowingPrimaryMenu (Fin 1) (GroundParameterSpace n) n where
  mark := parameterMark
  smoothMark := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> dsimp only [parameterMark] <;> first | fun_prop | intro j; fun_prop
  cutoff := physicalGroundCutoff n
  compactCutoff := (⟨1,2,one_pos,by norm_num⟩ : ContDiffBump (0:CriticalEmbedding.E n)).hasCompactSupport
  smoothCutoff := (⟨1,2,one_pos,by norm_num⟩ : ContDiffBump (0:CriticalEmbedding.E n)).contDiff
  coordinate k := (ContinuousLinearMap.proj k).comp (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  grade := fun _=>0
  powers := fun _ _=>0
  parameters := groundParameterBody n rate cap
  compactParameters := groundParameterBody_compact rate cap
  dampingFloor := rate
  positive := positive
  coercive := fun p hp y=>(Set.mem_iInter.mp hp.2 y)

theorem groundParameterMenu_plateau (rate cap:ℝ) (positive:0<rate) :
    ∀ y:Model,‖y‖<1→(groundParameterMenu n rate cap positive).cutoff y=1 := by
  let cut:ContDiffBump (0:Model):=⟨1,2,one_pos,by norm_num⟩
  intro y hy
  apply cut.one_of_mem_closedBall
  simpa only [Metric.mem_closedBall,dist_zero_right] using hy.le

/-- All marks in the compact physical parameter set share one
prefactor for the uncut spatial reader and the full growing-cut error.
The offset and the positive width are quantified after that prefactor. -/
theorem ground_parameter_slot_prices (rate cap:ℝ) (positive:0<rate)
    (ν:ℝ) (posν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (order q:ℕ) :
    let menu:=groundParameterMenu n rate cap positive
    ∃B>0,∀ p∈menu.parameters,∀y:Model,∀j≤order,
      ‖iteratedFDeriv ℝ j (translatedPacketSlot menu slot) (p,y)‖≤B*Real.exp (-(rate/2)*‖y‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,
        ‖iteratedFDeriv ℝ j (cutTranslatedPacketSlot menu slot (d^ν)-translatedPacketSlot menu slot) (p,y)‖≤
          d^q*(B*Real.exp (-(rate/2)*‖y‖^2)) := by
  intro menu
  have flat:=groundParameterMenu_plateau (n:=n) rate cap positive
  have unc:∃A>0,∀p∈menu.parameters,∀y:Model,∀j≤order,
      ‖iteratedFDeriv ℝ j (translatedPacketSlot menu slot) (p,y)‖≤A*Real.exp (-(rate/2)*‖y‖^2):=by
    cases slot with
    | inl uv => exact menu.fullSlot_mixed_price flat uv.1 uv.2 order
    | inr dir => exact (positionMassRead_price menu flat test dir order).2
  obtain ⟨A,hA,full⟩:=unc
  obtain ⟨B,hB,cut⟩:=power_cut_packet_mixed ν posν menu flat test slot order q
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  intro p hp y j hj
  refine ⟨(full p hp y j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le),?_⟩
  intro d hd
  exact (cut d hd p hp y j hj).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (pow_nonneg hd.1.le _))

/-- The constant depends only on the ambient dimensions, the common
quadratic floor and value bound, the band, and the requested orders. -/
def groundParameterPrice (rate cap:ℝ) (positive:0<rate) (ν:ℝ) (posν:0<ν)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (order q:ℕ) : ℝ :=
  (ground_parameter_slot_prices rate cap positive ν posν test slot order q).choose






section ScalarSheetPrices
open Endpoint Metric CriticalEmbedding.Convergence Convergence.Smoothing Correction.Phase1
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {m₀:ℕ}

/-- Columns, coordinate read, partition mask, and guard of each elected label. -/
abbrev MaterialSelectorHost (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (n m:ℕ) :=
  Fin m→(Fin m→V)×((V→L[ℝ]CriticalEmbedding.E n)×(ℝ×ℝ))

def sheetVector (a:Fin m₀) (p:MaterialSelectorHost V n m₀) (j:Fin m₀) : Model :=
  (p a).2.1 ((p a).1 j)

private theorem sheetVector_smooth (a j:Fin m₀) :
    ContDiff ℝ ∞ (fun p:MaterialSelectorHost V n m₀=>sheetVector a p j) := by
  have read:ContDiff ℝ ∞ (fun p:MaterialSelectorHost V n m₀=>(p a).2.1):=by fun_prop
  have col:ContDiff ℝ ∞ (fun p:MaterialSelectorHost V n m₀=>(p a).1 j):=by fun_prop
  exact read.clm_apply col

private def sheetSigned (a:Fin m₀) : Set (MaterialSelectorHost V n m₀) :=
  {p | ∀u:Model,u≠0→∃j,0<inner ℝ (sheetVector a p j) u}

private theorem sheetSigned_open (a:Fin m₀) : IsOpen (sheetSigned (n:=n) (V:=V) a) := by
  letI : Nonempty (Fin m₀):=⟨a⟩
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨W,op,here,_,_,_,_,_,signed⟩:=exists_nativeMean_signed_window univ isOpen_univ
    (sheetVector (n:=n) (V:=V) a) (fun j=>(sheetVector_smooth a j).contDiffOn)
    p (mem_univ p) hp
  exact Filter.mem_of_superset (op.mem_nhds here) (fun z hz=>signed z hz)

def materialSelectorBody (a:Fin m₀) (M₀ γ:ℝ) : Set (MaterialSelectorHost V n m₀) :=
  {p | ‖p‖≤M₀ ∧ ∀u:Model,‖u‖=1→∃j,γ≤inner ℝ (sheetVector a p j) u}

private theorem materialSelectorBody_compact (a:Fin m₀) (M₀ γ:ℝ) :
    IsCompact (materialSelectorBody (n:=n) (V:=V) a M₀ γ) := by
  classical
  let margins:Set (MaterialSelectorHost V n m₀):=
    ⋂u:{w:Model//‖w‖=1},⋃j:Fin m₀,{p | γ≤inner ℝ (sheetVector a p j) u.val}
  have closed:IsClosed margins:=isClosed_iInter fun u=>isClosed_iUnion_of_finite fun j=>
    isClosed_le continuous_const ((sheetVector_smooth a j).continuous.inner continuous_const)
  have same:materialSelectorBody a M₀ γ=closedBall (0:MaterialSelectorHost V n m₀) M₀∩margins:=by
    ext p
    simp only [materialSelectorBody,margins,mem_setOf_eq,mem_inter_iff,mem_closedBall,
      dist_zero_right,mem_iInter,mem_iUnion,Subtype.forall]
  rw [same]
  exact (isCompact_closedBall _ _).inter_right closed

private theorem materialSelectorBody_signed (a:Fin m₀) (M₀ γ:ℝ) (pos:0<γ) :
    materialSelectorBody (n:=n) (V:=V) a M₀ γ⊆sheetSigned a := by
  intro p hp u hu
  have h:0<‖u‖:=norm_pos_iff.mpr hu
  have unit:‖‖u‖⁻¹ • u‖=1:=by
    simp [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),h.ne']
  obtain ⟨j,hj⟩:=hp.2 _ unit
  have hit:0<‖u‖⁻¹*inner ℝ (sheetVector a p j) u:=by
    simpa only [real_inner_smul_right] using pos.trans_le hj
  by_contra! no
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr h).le (no j))) hit

/-- Linear evaluation on the leading scalar and the target covector
gives precisely the weight of this individual source in the mean equation. -/
def materialSheetReader (a:Fin m₀) (p:MaterialSelectorHost V n m₀) : ℝ×V→L[ℝ]ℝ :=
  (nativeMeanOffset (sheetVector a) (fun w=>(w a).2.2.2) a p) • ContinuousLinearMap.fst ℝ ℝ V +
  (nativeMeanResponse (sheetVector a) (fun w=>(w a).2.2.1) (fun w=>(w a).2.1) a p).comp
    (ContinuousLinearMap.snd ℝ ℝ V)

private theorem materialSheetReader_smooth (a:Fin m₀) :
    ContDiffOn ℝ ∞ (materialSheetReader (V:=V) (n:=n) a) (sheetSigned a) := by
  letI : Nonempty (Fin m₀):=⟨a⟩
  have op:=sheetSigned_open (V:=V) (n:=n) a
  have sign:∀ z∈sheetSigned (V:=V) (n:=n) a,∀u:Model,u≠0→∃j,0<inner ℝ (sheetVector a z j) u:=
    fun _ hz=>hz
  have reg:=fun j=>((sheetVector_smooth (V:=V) (n:=n) a j).contDiffOn : ContDiffOn ℝ ∞ _ (sheetSigned a))
  have off:=nativeMeanOffset_smoothOn _ op _ (fun w=>(w a).2.2.2) reg (by fun_prop) sign a
  have res:=nativeMeanResponse_smoothOn _ op _ (fun w=>(w a).2.2.1) (fun w=>(w a).2.1)
    reg (by fun_prop) (by fun_prop) sign a
  exact (off.smul contDiffOn_const).add (res.clm_comp contDiffOn_const)

theorem exists_material_sheet_jet_fee (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (n m:ℕ) (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) :
    ∃A>0,∀a:Fin m,∀k≤J,∀p∈materialSelectorBody (V:=V) (n:=n) a M₀ γ,
       ‖iteratedFDeriv ℝ k (materialSheetReader a) p‖≤A := by
  obtain ⟨A,non,price⟩:=exists_compact_coefficient_jet_price
    (fun a:Fin m=>materialSelectorBody (V:=V) (n:=n) a M₀ γ)
    (fun a=>materialSelectorBody_compact a M₀ γ) (fun a=>materialSheetReader a)
    (fun a p hp=>(materialSheetReader_smooth a).contDiffAt
      ((sheetSigned_open a).mem_nhds (materialSelectorBody_signed a M₀ γ positive hp))) 0 J
  refine ⟨A+1,by linarith,?_⟩
  intro a k hk p hp
  have bound:‖iteratedFDeriv ℝ k (materialSheetReader a) p‖≤A:=by
    simpa only [Nat.add_zero] using price a k hk p hp
  exact bound.trans (by linarith)

def materialSheetJetFee (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (n m:ℕ) (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) : ℝ :=
  (exists_material_sheet_jet_fee V n m M₀ γ positive J).choose

/-- A single early compact configuration price pays each scalar source.
The later target enters linearly, including at positive grades where the
leading scalar is zero. -/
theorem material_sheet_weight_jets (a:Fin m₀) (M₀ γ:ℝ) (positive:0<γ) (J:ℕ)
    {U Z:Set Model} (op:IsOpen U) (inside:Z⊆U) (raw:Model→MaterialSelectorHost V n m₀)
    (regular:ContDiffOn ℝ ∞ raw U) (body:MapsTo raw U (materialSelectorBody a M₀ γ))
    (v:{s:ℝ//0<s}) (slow targetFee base:ℝ) (one:1≤slow)
    (rawFee:WeightedJetBound J v Z raw slow)
    (target:Model→V) (smooth:ContDiffOn ℝ ∞ target U)
    (paid:WeightedJetBound J v Z target targetFee) :
    WeightedJetBound J v Z (fun z=>materialSheetReader a (raw z) (base,target z))
      (2^J*((J.factorial:ℝ)*materialSheetJetFee V n m₀ M₀ γ positive J*slow^J)*
       max ‖base‖ targetFee) := by
  let A:=materialSheetJetFee V n m₀ M₀ γ positive J
  have price:=(exists_material_sheet_jet_fee V n m₀ M₀ γ positive J).choose_spec
  have Apos:0<A:=price.1
  have slowNN:0≤slow:=zero_le_one.trans one
  have into:MapsTo raw U (sheetSigned a):=fun z hz=>materialSelectorBody_signed a M₀ γ positive (body hz)
  have rd:WeightedJetBound J v Z (materialSheetReader a ∘ raw) ((J.factorial:ℝ)*A*slow^J):=by
    refine ⟨by positivity,?_⟩
    intro k hk x hx
    exact ground_composite_jet_on _ _ x J k hk (sheetSigned_open a) op (inside hx) into
      (materialSheetReader_smooth a) regular v.property one
      (fun j hj=>price.2 a j (hj.trans hk) _ (body (inside hx)))
      (fun j _ hj=>rawFee.2 j (hj.trans hk) x hx)
  exact weighted_jet_apply (materialSheetReader a ∘ raw) (fun z=>(base,target z)) op
    ((materialSheetReader_smooth a).comp regular into) (contDiffOn_const.prodMk smooth) inside v J rd
    (weighted_jet_pair (fun _:Model=>base) target op contDiffOn_const smooth inside v J
      (weighted_jet_constant base Z v J) paid)


/-- The finite early label bound pays every active subset, even though
the chosen subset and its enumeration first appear in the reached room. -/
def materialSheetPrice (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (n maxCount:ℕ) (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) : ℝ :=
  ∑m∈Finset.range (maxCount+1),materialSheetJetFee V n m M₀ γ positive J

theorem materialSheetJetFee_le (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (n maxCount m:ℕ) (hm:m≤maxCount) (M₀ γ:ℝ) (positive:0<γ) (J:ℕ) :
    materialSheetJetFee V n m M₀ γ positive J≤materialSheetPrice V n maxCount M₀ γ positive J := by
  exact Finset.single_le_sum
    (f:=fun k=>materialSheetJetFee V n k M₀ γ positive J)
    (fun k _=>(exists_material_sheet_jet_fee V n k M₀ γ positive J).choose_spec.1.le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

/-- Apply a common kernel-coordinate change to the reader of each
original sheet. The covectors, mask, guard and enumeration stay fixed. -/
def materialReaderCoordinates (A:Model≃L[ℝ]Model) (p:MaterialSelectorHost V n m₀) :
    MaterialSelectorHost V n m₀ :=
  fun a=>((p a).1,A.toContinuousLinearMap.comp (p a).2.1,(p a).2.2)

end ScalarSheetPrices

/-- Pull both the uncut tensor and its growing-cut remainder through
one joint parameter map at the original offset. Only positive-order
derivatives of the map enter the prefactor. Its output norm and
quadratic damping decide membership in the preselected compact set. -/
theorem ground_parameter_price_comp {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (rate cap:ℝ) (positive:0<rate) (ν:ℝ) (posν:0<ν)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (N q:ℕ)
    (pull:X→GroundParameterSpace n×Model) (smooth:ContDiff ℝ ∞ pull)
    (x:X) (v L:ℝ) (hv:0<v) (one:1≤L)
    (member:(pull x).1∈(groundParameterMenu n rate cap positive).parameters)
    (jets:∀j,1≤j→j≤N→v^j*‖iteratedFDeriv ℝ j pull x‖≤L) :
    let menu:=groundParameterMenu n rate cap positive
    let B:=(N.factorial:ℝ)*groundParameterPrice rate cap positive ν posν test slot N q*L^N
    ∀k≤N,v^k*‖iteratedFDeriv ℝ k ((translatedPacketSlot menu slot)∘pull) x‖≤
        B*Real.exp (-(rate/2)*‖(pull x).2‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,v^k*‖iteratedFDeriv ℝ k
        ((cutTranslatedPacketSlot menu slot (d^ν)-translatedPacketSlot menu slot)∘pull) x‖≤
        d^q*(B*Real.exp (-(rate/2)*‖(pull x).2‖^2)) := by
  intro menu B k hk
  have w:=(ground_parameter_slot_prices rate cap positive ν posν test slot N q).choose_spec.2
    (pull x).1 member (pull x).2
  have flat:=groundParameterMenu_plateau (n:=n) rate cap positive
  have full:ContDiff ℝ ∞ (translatedPacketSlot menu slot):=by
    cases slot with
    | inl uv=>exact menu.fullSlot_smooth uv.1 uv.2
    | inr dir=>exact (positionMassRead_price menu flat test dir N).1
  have innerB:=fun j h hj=>jets j h (le_trans hj hk)
  constructor
  · have est:=ground_composite_jet _ pull x N k hk full smooth hv one
      (fun j hj=>(w j (hj.trans hk)).1) innerB
    exact est.trans_eq (by dsimp [B,groundParameterPrice];ring)
  · intro d hd
    have cut:ContDiff ℝ ∞ (cutTranslatedPacketSlot menu slot (d^ν)-translatedPacketSlot menu slot):=
      (cutTranslatedPacketSlot_regular menu test slot (d^ν)).sub full
    have est:=ground_composite_jet _ pull x N k hk cut smooth hv one
      (fun j hj=>(w j (hj.trans hk)).2 d hd) innerB
    exact est.trans_eq (by dsimp [B,groundParameterPrice];ring)

/-- Coordinates of an actual signed mark in the fixed parameter set.
The normalizing factor acts only on the scalar weight. -/
def normalizedGroundParameter (gain:ℝ) (mark:PolynomialMark (Fin 1) n (criticalDim n)) : GroundParameterSpace n :=
  ((mark.width,mark.weight/gain),mark.frequency,mark.damping,mark.chirp,mark.realCoeff 0,mark.imagCoeff 0)

theorem normalizedGroundParameter_mark (gain:ℝ) (mark:PolynomialMark (Fin 1) n (criticalDim n)) :
    parameterMark (normalizedGroundParameter gain mark)={mark with weight:=mark.weight/gain} := by
  have re:(fun _:Fin 1=>mark.realCoeff 0)=mark.realCoeff:=by
    funext j
    rw [Subsingleton.elim j 0]
  have im:(fun _:Fin 1=>mark.imagCoeff 0)=mark.imagCoeff:=by
    funext j
    rw [Subsingleton.elim j 0]
  cases mark
  dsimp only [normalizedGroundParameter,parameterMark] at re im ⊢
  rw [re,im]

theorem normalizedGroundParameter_mem (gain rate cap:ℝ) (mark:PolynomialMark (Fin 1) n (criticalDim n))
    (positive:0<gain) (w:|mark.width|≤1) (density:|mark.weight|≤gain)
    (value:‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff 0,mark.imagCoeff 0))))‖≤cap)
    (floor:∀y:Model,rate*‖y‖^2≤mark.damping y y) :
    normalizedGroundParameter gain mark∈groundParameterBody n rate cap := by
  refine ⟨?_,Set.mem_iInter.mpr floor⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  have h:|mark.weight/gain|≤1:=by
    rw [abs_div,abs_of_pos positive,div_le_one positive]
    exact density
  change max (max ‖mark.width‖ ‖mark.weight/gain‖) _≤max 1 cap
  exact max_le (le_trans (max_le (by simpa only [Real.norm_eq_abs] using w)
    (by simpa only [Real.norm_eq_abs] using h)) (le_max_left _ _)) (value.trans (le_max_right _ _))

theorem normalized_parameter_smooth {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m:X→PolynomialMark (Fin 1) n (criticalDim n)) (sm:PolynomialMarkSmooth m) (gain:ℝ) :
    ContDiff ℝ ∞ (fun p=>normalizedGroundParameter gain (m p)) :=
  (sm.width.prodMk (sm.weight.div_const gain)).prodMk
    (sm.frequency.prodMk (sm.damping.prodMk (sm.chirp.prodMk ((sm.realCoeff 0).prodMk (sm.imagCoeff 0)))))

/-- A true original slot, either uncut or growing, is linear in the
signed density. The mixed slot differentiates the offset at fixed
parameters, so the normalization contributes no extra offset derivative. -/
theorem ground_parameter_cut_slot {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A:GrowingPrimaryMenu (Fin 1) X n) (rate cap:ℝ) (pos:0<rate) (gain:ℝ) (hp:0<gain)
    (cut:A.cutoff=(groundParameterMenu n rate cap pos).cutoff)
    (coords:A.coordinate=(groundParameterMenu n rate cap pos).coordinate)
    (levels:A.grade=(groundParameterMenu n rate cap pos).grade)
    (powers:A.powers=(groundParameterMenu n rate cap pos).powers)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (b:ℝ) (x:X) (y:Model) :
    let menu:=groundParameterMenu n rate cap pos
    let h:=normalizedGroundParameter gain (A.mark x)
    cutTranslatedPacketSlot A slot b (x,y)=gain*cutTranslatedPacketSlot menu slot b (h,y) := by
  intro menu h
  have mark:menu.mark h={A.mark x with weight:=(A.mark x).weight/gain}:=
    normalizedGroundParameter_mark gain (A.mark x)
  have scalar (z:ℝ): (A.mark x).weight*z=gain*((A.mark x).weight/gain*z):=by
    field_simp [hp.ne'] <;> ring
  cases slot with
  | inl uv =>
    change (A.mark x).cutSlot A.cutoff A.coordinate A.grade A.powers b y uv.1 uv.2=
      gain*(menu.mark h).cutSlot menu.cutoff menu.coordinate menu.grade menu.powers b y uv.1 uv.2
    rw [cut,coords,levels,powers,mark]
    exact scalar _
  | inr dir =>
    cases dir with
    | none =>
      change packetCutMass A b (x,y)=gain*packetCutMass menu b (h,y)
      dsimp only [packetCutMass]
      rw [cut,coords,levels,powers,mark]
      simp only [mul_assoc]
      exact scalar _
    | some w =>
      rw [packetCutMass_mixed A test b x y w,packetCutMass_mixed menu test b h y w,
        cut,coords,levels,powers,mark]
      dsimp only
      simp only [mul_assoc]
      exact scalar _

theorem cut_slot_at_zero {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A:GrowingPrimaryMenu (Fin 1) X n) (test:Fin n) (slot:(Model×Model)⊕Option Model) :
    cutTranslatedPacketSlot A slot 0=translatedPacketSlot A slot := by
  cases slot with
  | inl uv=>rfl
  | inr dir=>cases dir <;> rfl

/-- The offset projection is unbounded at order zero; its first
derivative has norm at most one and all higher derivatives vanish.
Thus appending the offset costs no power of its norm in the chain rule. -/
private theorem ground_augmented_derivatives {X Y:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f:X→Y) (regular:ContDiff ℝ ∞ f) (v:{s:ℝ//0<s}) (small:(v:ℝ)≤1)
    (N:ℕ) {Z:Set X} {L:ℝ} (paid:WeightedJetBound N v Z f L) (x:X) (hx:x∈Z) (y:Model) :
    ∀j,1≤j→j≤N→(v:ℝ)^j*‖iteratedFDeriv ℝ j (fun p:X×Model=>(f p.1,p.2)) (x,y)‖≤max L 1 := by
  let fst:=ContinuousLinearMap.fst ℝ X Model
  let snd:=ContinuousLinearMap.snd ℝ X Model
  have fstNorm:‖fst‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
    simpa only [one_mul] using (le_max_left ‖p.1‖ ‖p.2‖))
  have sndNorm:‖snd‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p=>by
    simpa only [one_mul] using (le_max_right ‖p.1‖ ‖p.2‖))
  have left:=weighted_jet_precompose_contraction fst fstNorm f (B:=Z) (K:=fst ⁻¹' Z)
    isOpen_univ regular.contDiffOn (subset_univ _) (fun _ h=>h) v N paid
  intro j hj jN
  have right:(v:ℝ)^j*‖iteratedFDeriv ℝ j (snd:X×Model→Model) (x,y)‖≤1:=by
    cases j with
    | zero=>omega
    | succ k=>cases k with
      | zero=>
        rw [norm_iteratedFDeriv_one,snd.fderiv,pow_one]
        exact (mul_le_of_le_one_left (norm_nonneg snd) small).trans sndNorm
      | succ k=>
        have eqn:fderiv ℝ (snd:X×Model→Model)=(fun _=>snd):=funext fun z=>snd.fderiv
        rw [←norm_iteratedFDeriv_fderiv,eqn,iteratedFDeriv_succ_const,norm_zero,mul_zero]
        exact zero_le_one
  change (v:ℝ)^j*‖iteratedFDeriv ℝ j (fun p=>((f∘fst) p,snd p)) (x,y)‖≤_
  rw [iteratedFDeriv_prodMk (regular.comp fst.contDiff).contDiffAt snd.contDiff.contDiffAt
    (by simp : (j:ℕ∞ω)≤∞),ContinuousMultilinearMap.opNorm_prod,
    mul_max_of_nonneg _ _ (pow_nonneg v.property.le _)]
  exact max_le_max (left.2 j jN (x,y) hx) right

/-- The prefactor for a late signed material menu uses the earlier
compact Gaussian price. Its only additional factors are the explicitly
normalized intensity and the paid jets of the normalized parameters. -/
theorem physical_ground_slot_price {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A:GrowingPrimaryMenu (Fin 1) X n) (rate cap:ℝ) (positive:0<rate)
    (cut:A.cutoff=(groundParameterMenu n rate cap positive).cutoff)
    (coords:A.coordinate=(groundParameterMenu n rate cap positive).coordinate)
    (levels:A.grade=(groundParameterMenu n rate cap positive).grade)
    (powers:A.powers=(groundParameterMenu n rate cap positive).powers)
    (ν:ℝ) (posν:0<ν) (test:Fin n) (slot:(Model×Model)⊕Option Model) (N q:ℕ)
    (v:{s:ℝ//0<s}) (small:(v:ℝ)≤1) (gain L:ℝ) (gainPos:0<gain) {Z:Set X}
    (hostCost:WeightedJetBound N v Z (fun p=>normalizedGroundParameter gain (A.mark p)) L)
    (point:∀p∈Z, |(A.mark p).width| ≤ 1 ∧ |(A.mark p).weight| ≤ gain ∧
      ‖((A.mark p).frequency,((A.mark p).damping,((A.mark p).chirp,
        ((A.mark p).realCoeff 0,(A.mark p).imagCoeff 0))))‖≤cap ∧
      ∀y:Model,rate*‖y‖^2≤(A.mark p).damping y y) :
    let B:=gain*((N.factorial:ℝ)*groundParameterPrice rate cap positive ν posν test slot N q*(max L 1)^N)
    ∀p∈Z,∀y:Model,∀k≤N,
      (v:ℝ)^k*‖iteratedFDeriv ℝ k (translatedPacketSlot A slot) (p,y)‖≤
        B*Real.exp (-(rate/2)*‖y‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,(v:ℝ)^k*‖iteratedFDeriv ℝ k
        (cutTranslatedPacketSlot A slot (d^ν)-translatedPacketSlot A slot) (p,y)‖≤
        d^q*(B*Real.exp (-(rate/2)*‖y‖^2)) := by
  intro B p hp y k hk
  let menu:=groundParameterMenu n rate cap positive
  let param:=fun z:X=>normalizedGroundParameter gain (A.mark z)
  let pull:=fun z:X×Model=>(param z.1,z.2)
  have sm:=normalized_parameter_smooth A.mark A.smoothMark gain
  have sp:ContDiff ℝ ∞ pull:=(sm.comp contDiff_fst).prodMk contDiff_snd
  have member:=point p hp
  have bound:=ground_parameter_price_comp rate cap positive ν posν test slot N q pull sp (p,y) v
    (max L 1) v.property (le_max_right _ _) (normalizedGroundParameter_mem gain rate cap (A.mark p)
      gainPos member.1 member.2.1 member.2.2.1 member.2.2.2)
    (ground_augmented_derivatives param sm v small N hostCost p hp y) k hk
  have read (b:ℝ):cutTranslatedPacketSlot A slot b=
      gain • ((cutTranslatedPacketSlot menu slot b)∘pull):=by
    funext z
    exact ground_parameter_cut_slot A rate cap positive gain gainPos cut coords levels powers
      test slot b z.1 z.2
  have full:translatedPacketSlot A slot=gain • ((translatedPacketSlot menu slot)∘pull):=by
    simpa only [cut_slot_at_zero A test slot,cut_slot_at_zero menu test slot] using read 0
  have sf:ContDiff ℝ ∞ (translatedPacketSlot menu slot):=by
    rw [←cut_slot_at_zero menu test slot]
    exact cutTranslatedPacketSlot_regular menu test slot 0
  have normalize (f g:X×Model→ℝ) (reg:ContDiff ℝ ∞ g) (h:f=gain • g) :
      (v:ℝ)^k*‖iteratedFDeriv ℝ k f (p,y)‖=gain*((v:ℝ)^k*‖iteratedFDeriv ℝ k g (p,y)‖):=by
    rw [h,iteratedFDeriv_const_smul_apply' (reg.contDiffAt.of_le (by simp)),norm_smul,Real.norm_eq_abs,abs_of_pos gainPos]
    ring
  constructor
  · rw [normalize _ _ (sf.comp sp) full]
    exact (mul_le_mul_of_nonneg_left bound.1 gainPos.le).trans_eq (by dsimp [B,pull];ring)
  · intro d hd
    have co:cutTranslatedPacketSlot A slot (d^ν)-translatedPacketSlot A slot=
        gain • ((cutTranslatedPacketSlot menu slot (d^ν)-translatedPacketSlot menu slot)∘pull):=by
      rw [read,full]
      funext z
      exact (mul_sub gain _ _).symm
    rw [normalize _ _ (((cutTranslatedPacketSlot_regular menu test slot (d^ν)).sub sf).comp sp) co]
    exact (mul_le_mul_of_nonneg_left (bound.2 d hd) gainPos.le).trans_eq (by dsimp [B,pull];ring)

theorem normalized_density_jets {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f:X→ℝ) (reg:ContDiff ℝ ∞ f) (Z:Set X) (v:{s:ℝ//0<s}) (N:ℕ) (fee:ℝ)
    (paid:WeightedJetBound N v Z f fee) :
    WeightedJetBound N v Z (fun x=>f x/max 1 fee) 1 := by
  let gain:=max 1 fee
  have gp:0<gain:=zero_lt_one.trans_le (le_max_left _ _)
  have eqn:(fun x=>f x/gain)=gain⁻¹ • f:=by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  refine ⟨zero_le_one,?_⟩
  intro k hk x hx
  change (v:ℝ)^k*‖iteratedFDeriv ℝ k (fun z=>f z/gain) x‖≤1
  rw [eqn,iteratedFDeriv_const_smul_apply' (reg.contDiffAt.of_le (by simp)),norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr gp)]
  calc
    _ = ((v:ℝ)^k*‖iteratedFDeriv ℝ k f x‖)/gain:=by ring
    _ ≤ 1:=(div_le_one gp).mpr ((paid.2 k hk x hx).trans (le_max_right _ _))

end FixedGaussianPrice

section SpatialJetReading

open Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/- Currying a derivative preserves the operator norm also when
higher derivatives are subsequently taken. -/


variable {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] {Kθ:Set Ω}
local notation "PacketSpace" => ((Ω×(ℝ×Model))×Model)

private def spatialJetInclusion : Model→L[ℝ]PacketSpace :=
  ((0:Model→L[ℝ]Ω).prod ((0:Model→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ Model))).prod 0

private def spatialJetProjection (r:ℕ) :
    (PacketSpace [×r]→L[ℝ] ℝ) →L[ℝ] (Model [×r]→L[ℝ] ℝ) :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _:Fin r=>spatialJetInclusion (n:=n) (Ω:=Ω))

private theorem spatialJetProjection_norm (r:ℕ) : ‖spatialJetProjection (n:=n) (Ω:=Ω) r‖≤1 := by
  let L:=spatialJetInclusion (n:=n) (Ω:=Ω)
  have nL:‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(((0:Ω),((0:ℝ),x)),(0:Model))‖≤1*‖x‖
    simp [Prod.norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro jet
  apply (jet.norm_compContinuousLinearMap_le (fun _:Fin r=>L)).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)

def packetCenterJet (r:ℕ) (F:PacketSpace→ℝ) : PacketSpace→Model [×r]→L[ℝ] ℝ :=
  (spatialJetProjection r) ∘ iteratedFDeriv ℝ r F

theorem packetCenterJet_smooth (r:ℕ) {F:PacketSpace→ℝ} (smooth:ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (packetCenterJet r F) :=
  (spatialJetProjection r).contDiff.comp (smooth.iteratedFDeriv_right (m:=∞) (i:=r) (by simp))

theorem packetCenterJet_mixed_bound (r k:ℕ) (F:PacketSpace→ℝ) (smooth:ContDiff ℝ ∞ F) (x:PacketSpace) :
    ‖iteratedFDeriv ℝ k (packetCenterJet r F) x‖ ≤ ‖iteratedFDeriv ℝ (r+k) F x‖ := by
  let P:=spatialJetProjection (n:=n) (Ω:=Ω) r
  have sf:=smooth.iteratedFDeriv_right (m:=∞) (i:=r) (by simp)
  change ‖iteratedFDeriv ℝ k (P ∘ iteratedFDeriv ℝ r F) x‖≤_
  rw [P.iteratedFDeriv_comp_left sf.contDiffAt (by simp : (k:ℕ∞ω)≤∞)]
  apply (P.norm_compContinuousMultilinearMap_le _).trans
  rw [spatial_nested_derivative_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (spatialJetProjection_norm _)

private def frozenOffsetInclusion : Model→L[ℝ]PacketSpace :=
  ContinuousLinearMap.inr ℝ (Ω×(ℝ×Model)) Model

private def frozenOffsetProjection (r:ℕ) :
    (PacketSpace [×r]→L[ℝ] ℝ) →L[ℝ] (Model [×r]→L[ℝ] ℝ) :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _:Fin r=>frozenOffsetInclusion (n:=n) (Ω:=Ω))

private theorem frozenOffsetProjection_norm (r:ℕ) : ‖frozenOffsetProjection (n:=n) (Ω:=Ω) r‖≤1 := by
  let L:=frozenOffsetInclusion (n:=n) (Ω:=Ω)
  have nL:‖L‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖((0:Ω×(ℝ×Model)),x)‖≤1*‖x‖
    simp [Prod.norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro jet
  apply (jet.norm_compContinuousLinearMap_le (fun _:Fin r=>L)).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)

def packetFrozenJet (r:ℕ) (F:PacketSpace→ℝ) : PacketSpace→Model [×r]→L[ℝ] ℝ :=
  (frozenOffsetProjection r) ∘ iteratedFDeriv ℝ r F

theorem packetFrozenJet_smooth (r:ℕ) {F:PacketSpace→ℝ} (smooth:ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (packetFrozenJet r F) :=
  (frozenOffsetProjection r).contDiff.comp (smooth.iteratedFDeriv_right (m:=∞) (i:=r) (by simp))

private theorem packetFrozenJet_mixed_bound (r k:ℕ) (F:PacketSpace→ℝ) (smooth:ContDiff ℝ ∞ F) (x:PacketSpace) :
    ‖iteratedFDeriv ℝ k (packetFrozenJet r F) x‖ ≤ ‖iteratedFDeriv ℝ (r+k) F x‖ := by
  let P:=frozenOffsetProjection (n:=n) (Ω:=Ω) r
  have sf:=smooth.iteratedFDeriv_right (m:=∞) (i:=r) (by simp)
  change ‖iteratedFDeriv ℝ k (P ∘ iteratedFDeriv ℝ r F) x‖≤_
  rw [P.iteratedFDeriv_comp_left sf.contDiffAt (by simp : (k:ℕ∞ω)≤∞)]
  apply (P.norm_compContinuousMultilinearMap_le _).trans
  rw [spatial_nested_derivative_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (frozenOffsetProjection_norm _)

theorem packetFrozenJet_read (k:ℕ) (F:PacketSpace→ℝ) (reg:ContDiff ℝ ∞ F)
    (p:Ω×(ℝ×Model)) (y:Model) :
    iteratedFDeriv ℝ k (fun v:Model=>F (p,v)) y=packetFrozenJet k F (p,y) := by
  let L:=frozenOffsetInclusion (n:=n) (Ω:=Ω)
  have add_inr (v:Model): (p,(0:Model))+L v=(p,v):=by simp [L,frozenOffsetInclusion]
  simpa only [add_inr] using material_affine_slice_jet F reg (p,0) L y k

/-- The offset derivative at a named physical center is taken before the
width is varied along the translated material segment. -/
def frozenSlotTrack (μ:Measure ↥Kθ) (F:PacketSpace→ℝ) (k:ℕ) (z y:Model) (s:ℝ) :
    Model [×k]→L[ℝ] ℝ :=
  ∫ θ:Kθ, packetFrozenJet k F ((θ.val,(s,z-s•y)),y) ∂μ

theorem frozenSlotTrack_eq (μ:Measure ↥Kθ) [IsFiniteMeasure μ] (compact:IsCompact Kθ)
    (F:PacketSpace→ℝ) (reg:ContDiff ℝ ∞ F) (k:ℕ) (z y:Model) (s:ℝ) :
    frozenSlotTrack μ F k z y s =
      iteratedFDeriv ℝ k (fun u:Model=>∫θ:Kθ,F ((θ.val,(s,z-s•y)),u) ∂μ) y := by
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp compact
  let key:=fun θ:↥Kθ=>(θ.val,(s,z-s•y))
  let obs : NativeMeanObservation ↥Kθ Model ℝ k :=
    { domain:=univ,openDomain:=isOpen_univ,window:=∅,compact:=isCompact_empty,inside:=empty_subset _
      field:=fun θ u=>F (key θ,u)
      regular:=fun θ=>(reg.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
      joint:=by
        intro j _
        let get:=fun w:Model×↥Kθ=>(key w.2,w.1)
        have cg:Continuous get:=by dsimp [get,key]; fun_prop
        apply (((packetFrozenJet_smooth j reg).continuous.comp cg).continuousOn).congr
        intro w _
        exact packetFrozenJet_read j F reg (key w.2) w.1 }
  simpa only [frozenSlotTrack,NativeMeanObservation.mean,NativeMeanObservation.jet,obs,key,
    packetFrozenJet_read _ _ reg] using (obs.mean_jet μ k le_rfl (mem_univ y)).symm

private theorem frozen_material_segment {Z:Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K:Set Z} (convex:Convex ℝ K) {z y:Z} {d s:ℝ} (pos:0<d)
    (hz:z∈K) (hc:z-d•y∈K) (hs:s∈Icc (0:ℝ) d) : z-s•y∈K := by
  let b:=s/d
  have hb:0≤b:=div_nonneg hs.1 pos.le
  have h₁:b≤1:=(div_le_one pos).mpr hs.2
  have mul:b*d=s:=div_mul_cancel₀ s pos.ne'
  have eqn:(1-b)•z+b•(z-d•y)=z-s•y:=by
    rw [sub_smul,one_smul,smul_sub,smul_smul,mul]
    abel
  exact eqn ▸ convex hz hc (sub_nonneg.mpr h₁) hb (sub_add_cancel 1 b)

/-- The cutoff and the full packet differ on the same frozen offset
slots, including all native tangent directions at the fixed site. -/
private theorem frozenSlotTrack_cut_difference (μ:Measure ↥Kθ) [IsFiniteMeasure μ] (compact:IsCompact Kθ)
    (F H:PacketSpace→ℝ) (sf:ContDiff ℝ ∞ F) (sh:ContDiff ℝ ∞ H)
    (k:ℕ) (z y:Model) (d bound:ℝ)
    (price:∀θ∈Kθ,‖iteratedFDeriv ℝ k (F-H) ((θ,(d,z-d•y)),y)‖≤bound) :
    ‖frozenSlotTrack μ F k z y d-frozenSlotTrack μ H k z y d‖≤bound*μ.real univ := by
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp compact
  let read:=fun θ:↥Kθ=>((θ.val,(d,z-d•y)),y)
  have cr:Continuous read:=by dsimp [read]; fun_prop
  have c₁:=((packetFrozenJet_smooth k sf).continuous.comp cr).integrable_of_hasCompactSupport
    (μ:=μ) (isClosed_tsupport _).isCompact
  have c₂:=((packetFrozenJet_smooth k sh).continuous.comp cr).integrable_of_hasCompactSupport
    (μ:=μ) (isClosed_tsupport _).isCompact
  unfold frozenSlotTrack
  rw [←integral_sub c₁ c₂]
  apply norm_integral_le_of_norm_le_const (ae_of_all _ ?_)
  intro θ
  let «π»:=frozenOffsetProjection (Ω:=Ω) (n:=n) k
  change ‖«π» _-«π» _‖≤bound
  rw [←map_sub,←iteratedFDeriv_sub_apply (sf.contDiffAt.of_le (by simp)) (sh.contDiffAt.of_le (by simp))]
  exact ((«π».le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (frozenOffsetProjection_norm _))).trans
    (price θ.val θ.property)


private theorem packetCenterJet_read (r:ℕ) (F:PacketSpace→ℝ) (smooth:ContDiff ℝ ∞ F)
    (θ:Ω) (s:ℝ) (z y:Model) :
    iteratedFDeriv ℝ r (fun u:Model=>F ((θ,(s,u-s•y)),y)) z=
      packetCenterJet r F ((θ,(s,z-s•y)),y) := by
  let L:=spatialJetInclusion (n:=n) (Ω:=Ω)
  let base:PacketSpace:=((θ,(s,-(s•y))),y)
  have shift (u:Model) : base+L u=((θ,(s,u-s•y)),y) := by
    change ((θ+0,(s+0,-(s•y)+u)),y+0)=_
    rw [add_zero,add_zero,add_zero,show -(s•y)+u=u-s•y by abel]
  simpa only [shift] using material_affine_slice_jet F smooth base L z r

/-- Reading the spatial derivative of the angular integral keeps the
original law and every tangent direction of the native coordinate. -/
theorem angular_packetCenterJet (μ:Measure ↥Kθ) [IsFiniteMeasure μ] (compact:IsCompact Kθ)
    (r:ℕ) (F:PacketSpace→ℝ) (smooth:ContDiff ℝ ∞ F) (s:ℝ) (y z:Model) :
    iteratedFDeriv ℝ r (fun x:Model=>∫θ:Kθ,F ((θ.val,(s,x-s•y)),y) ∂μ) z=
      ∫θ:Kθ,packetCenterJet r F ((θ.val,(s,z-s•y)),y) ∂μ := by
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp compact
  let obs : NativeMeanObservation ↥Kθ Model ℝ r :=
    { domain:=univ,openDomain:=isOpen_univ,window:=∅,compact:=isCompact_empty,inside:=empty_subset _
      field:=fun θ x=>F ((θ.val,(s,x-s•y)),y)
      regular:=fun θ=>(smooth.comp (show ContDiff ℝ ∞ (fun x:Model=>((θ.val,(s,x-s•y)),y)) by fun_prop)).contDiffOn
      joint:=by
        intro k _
        let get:=fun x:Model×↥Kθ=>((x.2.val,(s,x.1-s•y)),y)
        have cg : Continuous get:=by dsimp [get]; fun_prop
        apply (((packetCenterJet_smooth k smooth).continuous.comp cg).continuousOn).congr
        intro x _
        exact packetCenterJet_read k F smooth x.2.val s x.1 y }
  simpa only [NativeMeanObservation.mean,NativeMeanObservation.jet,obs,packetCenterJet_read _ _ smooth] using
    obs.mean_jet μ r le_rfl (mem_univ z)


variable {L I : Type*} [Fintype I] [Fintype L] {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}

/-- All native spatial directions of the angular integral, using the
material center translated by the same offset at each width. -/
def movingSlotSpatialJet (a:I) (E₁:G.Coefficients a t) (slot:(Model×Model)⊕Option Model)
    (k:ℕ) (z y:Model) (d:ℝ) : Model [×k]→L[ℝ] ℝ :=
  iteratedFDeriv ℝ k (fun x=>movingAngularSlot G a E₁ slot x y d) z

def movingCutSlotSpatialJet (a:I) (E₁:G.Coefficients a t) (slot:(Model×Model)⊕Option Model)
    (k:ℕ) (d ρ:ℝ) (z y:Model) : Model [×k]→L[ℝ] ℝ :=
  iteratedFDeriv ℝ k (fun x=>movingCutAngularSlot G a E₁ slot d ρ x y) z

private theorem spatialJet_cut_difference (k:ℕ) (F H:PacketSpace→ℝ) (sf:ContDiff ℝ ∞ F)
    (sh:ContDiff ℝ ∞ H) (x:PacketSpace) :
    ‖packetCenterJet k F x-packetCenterJet k H x‖≤‖iteratedFDeriv ℝ k (F-H) x‖ := by
  rw [iteratedFDeriv_sub_apply (sf.contDiffAt.of_le (by simp)) (sh.contDiffAt.of_le (by simp))]
  change ‖(spatialJetProjection k) _-(spatialJetProjection k) _‖≤_
  rw [←map_sub]
  exact ((spatialJetProjection k).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (spatialJetProjection_norm _))


/-- The physical cutoff support fixes a single offset bound for all derivative
orders and all intensities attached to this label. -/
private def materialCutoffNorms (a:I) : Set ℝ :=
  insert 1 ((fun y:Model=>‖y‖) '' tsupport (G.menu a).cutoff)

private theorem materialCutoffNorms_bounded (a:I) : BddAbove (materialCutoffNorms G a) := by
  obtain ⟨b,hb⟩:=(G.menu a).compactCutoff.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  refine ⟨max 1 b,?_⟩
  rintro v (hv|⟨y,hy,rfl⟩)
  · rw [hv]
    exact le_max_left _ _
  · exact (hb y hy).trans (le_max_right _ _)

noncomputable def materialCutoffBound (a:I) : ℝ := sSup (materialCutoffNorms G a)

theorem materialCutoffBound_one (a:I) : 1 ≤ materialCutoffBound G a :=
  le_csSup (materialCutoffNorms_bounded G a) ((Or.inl rfl))

theorem materialCutoffBound_support (a:I) (y:Model) (hy:y∈tsupport (G.menu a).cutoff) :
    ‖y‖≤materialCutoffBound G a :=
  le_csSup (materialCutoffNorms_bounded G a) (Or.inr ⟨y,hy,rfl⟩)

theorem materialCutoffBound_le (a:I) {b:ℝ} (one:1≤b)
    (upper:∀y∈tsupport (G.menu a).cutoff,‖y‖≤b) : materialCutoffBound G a≤b := by
  apply csSup_le (show (materialCutoffNorms G a).Nonempty from ⟨1,(Or.inl rfl)⟩)
  rintro v (hv|⟨y,hy,rfl⟩)
  · rcases hv with rfl
    exact one
  · exact upper y hy

/-- A width interval on which the original signed mark is paid. The
last condition uses the actual radius and the occupied cutoff. -/
structure MaterialWidthSlab (a:I) (row:G.Coefficients a t) (c:Model) (r ν cap:ℝ) : Prop where
  positive : 0<cap
  one : cap≤1
  buffer : ∀d, |d|≤cap→∀z∈closedBall c r,(d,z)∈row.buffer
  damping : ∀θ∈Kθ,∀d,|d|≤cap→∀z∈closedBall c r,∀y:Model,
    (row.floor.choose/2)*‖y‖^2≤(row.raw (θ,(d,z))).damping y y
  track : ∀d∈Ioc (0:ℝ) cap,∀z∈closedBall c (r/2),∀y:Model,‖d^ν • y‖≤materialCutoffBound G a→
    ∀s∈Icc (0:ℝ) d,z-s•y∈closedBall c r

theorem exists_material_width_slab (ν:ℝ) (small:ν<1) (a:I) (row:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃cap,MaterialWidthSlab G a row c r ν cap := by
  obtain ⟨base,hb,one,buffer,damping⟩:=positive_original_material_tube G a row _ (isCompact_closedBall _ _) inside
  obtain ⟨v,hv,_,track⟩:=positive_power_offset_collar c hr
    (zero_lt_one.trans_le (materialCutoffBound_one G a)) ν small
  exact ⟨min base v,lt_min hb hv,(min_le_left _ _).trans one,
    fun d hd=>buffer d (hd.trans (min_le_left _ _)),
    fun θ hθ d hd=>damping θ hθ d (hd.trans (min_le_left _ _)),
    fun d hd=>track d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩⟩

private theorem spatial_jet_taylor_inside_fixed (ν:ℝ) (small:ν<1) (a : I) (E₁ : G.Coefficients a t)
    (c:Model) {r cap:ℝ} (hr:0<r) (W:MaterialWidthSlab G a E₁ c r ν cap)
    (rate:ℝ) (ratePos:0<rate) (slot:(Model×Model)⊕Option Model) (k q:ℕ) (B:ℝ) (hB:0<B)
    (smooth:ContDiff ℝ ∞ (translatedPacketSlot (originalPositionMenu G a E₁) slot))
    (price:∀θ∈Kθ,∀s,|s|≤cap→∀x∈closedBall c r,∀y:Model,∀l≤k+(q+1),
      ‖iteratedFDeriv ℝ l (translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(s,x)),y)‖≤
        B*Real.exp (-(rate/4)*‖y‖^2)) :
    let P:=(1+G.law₀.real univ)*(B*(((q+1).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))))
    0<P ∧ Integrable (fun y:Model=>P*Real.exp (-(rate/8)*‖y‖^2)) ∧
      (∀ z∈closedBall c (r/2),∀ y:Model,∀ j≤q+1,
        ‖iteratedDeriv j (movingSlotSpatialJet G a E₁ slot k z y) 0‖ ≤ P*Real.exp (-(rate/8)*‖y‖^2)) ∧
      ∀d∈Ioc (0:ℝ) cap,∀z∈closedBall c (r/2),∀ y:Model,‖d^ν • y‖≤materialCutoffBound G a →
        ‖movingSlotSpatialJet G a E₁ slot k z y d -
          materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖
          ≤ (P*Real.exp (-(rate/8)*‖y‖^2))*d^(q+1)/(q.factorial:ℝ) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  intro P
  let read := translatedPacketSlot (originalPositionMenu G a E₁) slot
  let jet:=packetCenterJet k read
  have sj : ContDiff ℝ ∞ jet:=packetCenterJet_smooth k smooth
  have read_eq (z y:Model) : movingSlotSpatialJet G a E₁ slot k z y =
      (fun s:ℝ=>∫θ:Kθ,jet ((θ.val,(s,z-s•y)),y) ∂G.law₀) := by
    funext s
    exact angular_packetCenterJet G.law₀ G.compactAngle k read smooth s y z
  have «hλ» : 0<rate/4 := div_pos ratePos (by norm_num)
  obtain ⟨hP,hi,paid⟩ := angular_translated_line_price_fixed G.law₀ G.compactAngle jet sj
    (closedBall c r) «hλ» hB (q+1) (fun θ hθ s hs x hx y j hj=>
      (packetCenterJet_mixed_bound k j read smooth _).trans (price θ hθ s hs x hx y (k+j) (by omega)))
  rw [show rate/4/2=rate/8 by ring] at hi paid
  refine ⟨hP,hi,?_,?_⟩
  · intro z hz y j hj
    rw [read_eq]
    apply paid z y 0 (by simpa using W.positive.le) _ j hj
    simpa using (closedBall_subset_closedBall (show r/2≤r by linarith) hz)
  intro d hd z hz y hy
  rw [read_eq]
  have cts : ContDiff ℝ ∞ (fun s:ℝ=>∫θ:Kθ,jet ((θ.val,(s,z-s•y)),y) ∂G.law₀) :=
    (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val jet sj).comp
      (show ContDiff ℝ ∞ (fun s:ℝ=>((s,z-s•y),y)) by fun_prop)
  apply materialTaylor_remainder _ hd.1 (fun s _=>cts.contDiffAt.of_le (by simp)) _ ⟨hd.1.le,le_rfl⟩
  intro s hs
  exact paid z y s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans hd.2)
    (W.track d hd z hz y hy s hs) (q+1) le_rfl

private theorem spatial_jet_taylor_inside (ν:ℝ) (small:ν<1) (a : I) (E₁ : G.Coefficients a t)
    (c:Model) {r cap:ℝ} (hr:0<r) (W:MaterialWidthSlab G a E₁ c r ν cap)
    (rate:ℝ) (ratePos:0<rate) (damping:∀θ∈Kθ,∀d,|d|≤cap→∀z∈closedBall c r,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ),
      ∃ P>0, Integrable (fun y:Model=>P*Real.exp (-(rate/8)*‖y‖^2)) ∧
      (∀ z∈closedBall c (r/2),∀ y:Model,∀ j≤q+1,
        ‖iteratedDeriv j (movingSlotSpatialJet G a E₁ slot k z y) 0‖ ≤ P*Real.exp (-(rate/8)*‖y‖^2)) ∧
      ∀d∈Ioc (0:ℝ) cap,∀z∈closedBall c (r/2),∀ y:Model,‖d^ν • y‖≤materialCutoffBound G a →
        ‖movingSlotSpatialJet G a E₁ slot k z y d -
          materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖
          ≤ (P*Real.exp (-(rate/8)*‖y‖^2))*d^(q+1)/(q.factorial:ℝ) := by
  intro test slot k q
  obtain ⟨smooth,B,hB,price⟩:=original_slot_price_at_width_of_floor G a E₁ (closedBall c r)
    (isCompact_closedBall _ _) cap rate ratePos damping test slot (k+(q+1))
  exact ⟨_,spatial_jet_taylor_inside_fixed G ν small a E₁ c hr W rate ratePos slot k q B hB smooth price⟩

private theorem angular_power_cut_jet_fixed (ν:ℝ) (a:I) (E₁:G.Coefficients a t) (K:Set Model)
    (u rate:ℝ) (slot:(Model×Model)⊕Option Model) (test:Fin n) (k q:ℕ) (B:ℝ) (hn:0≤B)
    (bd:∀d∈Ioc (0:ℝ) u,∀θ∈Kθ,∀x∈K,∀y:Model,
      ‖iteratedFDeriv ℝ k (cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)-
        translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(d,x)),y)‖≤
          d^(q+1)*(B*Real.exp (-(rate/4)*‖y‖^2))) :
    ∀d∈Ioc (0:ℝ) u,∀z y:Model,z-d•y∈K →
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-movingSlotSpatialJet G a E₁ slot k z y d‖ ≤
        d^(q+1)*(((1+G.law₀.real univ)*B)*Real.exp (-(rate/4)*‖y‖^2)) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let menu:=originalPositionMenu G a E₁
  let mass:=G.law₀.real univ
  have hm : 0≤mass := ENNReal.toReal_nonneg
  intro d hd z y hx
  let x:=z-d•y
  let get:=fun θ:Kθ=>((θ.val,(d,x)),y)
  have getCont : Continuous get := (continuous_subtype_val.prodMk continuous_const).prodMk continuous_const
  have reg : ContDiff ℝ ∞ (translatedPacketSlot menu slot) := by
    cases slot with
    | inl uv => exact menu.fullSlot_smooth _ _
    | inr dir => exact (positionMassRead_price menu (G.menu a).plateau test dir 0).1
  let full:=translatedPacketSlot menu slot
  let realCut:=cutTranslatedPacketSlot menu slot (d^ν)
  have sc : ContDiff ℝ ∞ realCut:=cutTranslatedPacketSlot_regular menu test slot (d^ν)
  have h1 := (((packetCenterJet_smooth k sc).continuous.comp getCont).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact : Integrable _ G.law₀)
  have h2 := (((packetCenterJet_smooth k reg).continuous.comp getCont).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact : Integrable _ G.law₀)
  unfold movingCutSlotSpatialJet movingSlotSpatialJet movingCutAngularSlot movingAngularSlot
  rw [angular_packetCenterJet G.law₀ G.compactAngle k realCut sc,
    angular_packetCenterJet G.law₀ G.compactAngle k full reg,←integral_sub h1 h2]
  have point (θ:Kθ) := (spatialJet_cut_difference k realCut full sc reg (get θ)).trans
    (bd d hd θ.val θ.property x hx y)
  have b:=norm_integral_le_of_norm_le_const (μ:=G.law₀) (ae_of_all _ point)
  apply b.trans
  change _*mass≤_
  have nonneg : 0≤d^(q+1)*B*Real.exp (-(rate/4)*‖y‖^2) := by positivity
  nlinarith only [nonneg]

private theorem angular_power_cut_jet_difference (ν:ℝ) (hν:0<ν) (a:I) (E₁:G.Coefficients a t) (K:Set Model)
    (compact:IsCompact K) (u:ℝ) (one:u≤1) (rate:ℝ) (ratePos:0<rate)
    (floor:∀θ∈Kθ,∀d,|d|≤u→∀z∈K,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) : ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ),
    ∃B>0,∀d∈Ioc (0:ℝ) u,∀z y:Model,z-d•y∈K →
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-movingSlotSpatialJet G a E₁ slot k z y d‖ ≤
      d^(q+1)*(B*Real.exp (-(rate/4)*‖y‖^2)) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let menu := GaussianSourcePlan.angularMenu (G.menu a) E₁.raw E₁.smooth E₁.density E₁.smoothDensity
    (Kθ ×ˢ (Icc (-u) u ×ˢ K)) (G.compactAngle.prod (isCompact_Icc.prod compact))
    (rate/2) (half_pos ratePos) (by
      rintro ⟨θ,d,x⟩ ⟨hθ,hd,hx⟩ y
      exact floor θ hθ d (abs_le.mpr hd) x hx y)
  intro test slot k q
  have old : translatedPacketSlot (originalPositionMenu G a E₁) slot=translatedPacketSlot menu slot := by
    cases slot <;> rfl
  have cut (ρ:ℝ) : cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot ρ=cutTranslatedPacketSlot menu slot ρ := by
    cases slot <;> rfl
  obtain ⟨B,positive,bd⟩ := power_cut_packet_mixed ν hν menu (G.menu a).plateau test slot k (q+1)
  let mass:=G.law₀.real univ
  have hm : 0≤mass := ENNReal.toReal_nonneg
  refine ⟨(1+mass)*B,mul_pos (by linarith) positive,?_⟩
  intro d hd z y hx
  let x:=z-d•y
  let get:=fun θ:Kθ=>((θ.val,(d,x)),y)
  have getCont : Continuous get := (continuous_subtype_val.prodMk continuous_const).prodMk continuous_const
  have reg : ContDiff ℝ ∞ (translatedPacketSlot menu slot) := by
    cases slot with
    | inl uv => exact menu.fullSlot_smooth _ _
    | inr dir => exact (positionMassRead_price menu (G.menu a).plateau test dir 0).1
  let full:=translatedPacketSlot menu slot
  let realCut:=cutTranslatedPacketSlot menu slot (d^ν)
  have sc : ContDiff ℝ ∞ realCut:=cutTranslatedPacketSlot_regular menu test slot (d^ν)
  have h1 := (((packetCenterJet_smooth k sc).continuous.comp getCont).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact : Integrable _ G.law₀)
  have h2 := (((packetCenterJet_smooth k reg).continuous.comp getCont).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact : Integrable _ G.law₀)
  unfold movingCutSlotSpatialJet movingSlotSpatialJet movingCutAngularSlot movingAngularSlot
  rw [cut,old,angular_packetCenterJet G.law₀ G.compactAngle k realCut sc,
    angular_packetCenterJet G.law₀ G.compactAngle k full reg,←integral_sub h1 h2]
  have point (θ:Kθ) := (spatialJet_cut_difference k realCut full sc reg (get θ)).trans
    (bd d ⟨hd.1,hd.2.trans one⟩ (θ.val,(d,x))
      ⟨θ.property,⟨by linarith [hd.1],hd.2⟩,hx⟩ y k le_rfl)
  have e : menu.dampingFloor/2=rate/4 := by change rate/2/2=_; ring
  have b:=norm_integral_le_of_norm_le_const (μ:=G.law₀) (ae_of_all _ point)
  rw [e] at b
  apply b.trans
  change _*mass≤_
  have nonneg : 0≤d^(q+1)*B*Real.exp (-(rate/4)*‖y‖^2) := by positivity
  nlinarith only [nonneg]

/-- The complete spatial multilinear derivative of the finite-radius physical slot has an integrable Taylor error on every offset, at every order. -/
private theorem power_spatial_jet_slab_join (ν:ℝ) (hν:0<ν) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r η:ℝ} (W:MaterialWidthSlab G a E₁ c r ν η) (rate:ℝ) (ratePos:0<rate)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ) (P B:ℝ) (hP:0<P) (hB:0<B)
    (coeff:∀z∈closedBall c (r/2),∀y:Model,∀j≤q+1,
      ‖iteratedDeriv j (movingSlotSpatialJet G a E₁ slot k z y) 0‖≤P*Real.exp (-(rate/8)*‖y‖^2))
    (inner:∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,‖d^ν • y‖≤materialCutoffBound G a →
      ‖movingSlotSpatialJet G a E₁ slot k z y d-materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖≤
        (P*Real.exp (-(rate/8)*‖y‖^2))*d^(q+1)/(q.factorial:ℝ))
    (cutPrice:∀d∈Ioc (0:ℝ) η,∀z y:Model,z-d•y∈closedBall c r →
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-movingSlotSpatialJet G a E₁ slot k z y d‖≤
        d^(q+1)*(B*Real.exp (-(rate/4)*‖y‖^2))) :
    let C:=B+P+((q+1:ℕ):ℝ)*P*(((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*(rate/8))))
    0<C ∧ Integrable (fun y:Model=>C*Real.exp (-(rate/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(rate/16)*‖y‖^2)) := by
  let L₀:=materialCutoffBound G a
  have hL:1≤L₀:=materialCutoffBound_one G a
  have ηone:=W.one
  let «λ₀»:=rate/8
  have «hλ» : 0<«λ₀»:=div_pos ratePos (by norm_num)
  let H:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*«λ₀»))
  have hH : 0<H:= by dsimp [H]; positivity
  let outsideFee:=((q+1:ℕ):ℝ)*P*H
  have hW : 0≤outsideFee:= by dsimp [outsideFee]; positivity
  intro C
  have hC : 0<C:=by change 0<B+P+outsideFee; linarith
  have half : rate/16=«λ₀»/2 := by dsimp [«λ₀»]; ring
  refine ⟨hC,(integrable_floor_gaussian n (div_pos ratePos (by norm_num : 0<(16:ℝ)))).const_mul C,?_⟩
  intro d hd z hz y
  let g:=Real.exp (-(«λ₀»/2)*‖y‖^2)
  have leG (b:ℝ) (hb:«λ₀»/2≤b) : Real.exp (-b*‖y‖^2)≤g := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hb) (sq_nonneg _)
  have gpos : 0≤g := (Real.exp_pos _).le
  rw [half]
  by_cases hit : ‖(d^ν) • y‖≤L₀
  · have hx:=W.track d hd z hz y hit d ⟨hd.1.le,le_rfl⟩
    have hcut:=cutPrice d hd z y hx
    have hrec:=inner d hd z hz y hit
    let pow:=d^(q+1)
    have hp : 0≤pow:=pow_nonneg hd.1.le _
    have cutFee : ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-movingSlotSpatialJet G a E₁ slot k z y d‖≤pow*(B*g) :=
      hcut.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (leG _ (by dsimp [«λ₀»]; linarith [ratePos])) hB.le) hp)
    have fpos : (1:ℝ)≤(q.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos q
    have innerFee : ‖movingSlotSpatialJet G a E₁ slot k z y d-materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖≤pow*(P*g) := by
      apply hrec.trans
      calc
        _ ≤ (P*Real.exp (-«λ₀»*‖y‖^2))*pow := div_le_self (by positivity) fpos
        _ ≤ (P*g)*pow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (leG «λ₀» (by linarith)) hP.le) hp
        _ = _ := mul_comm _ _
    have triangle := dist_triangle (movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y)
      (movingSlotSpatialJet G a E₁ slot k z y d) (materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d)
    simp only [dist_eq_norm] at triangle
    apply triangle.trans
    apply (add_le_add cutFee innerFee).trans
    change pow*(B*g)+pow*(P*g)≤pow*(C*g)
    have fee : B+P≤C := by change B+P≤B+P+outsideFee; linarith
    calc
      _ = pow*((B+P)*g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fee gpos) hp
  · have esc : L₀<‖(d^ν) • y‖:=lt_of_not_ge hit
    have off : (d^ν) • y∉tsupport (G.menu a).cutoff := by
      intro h
      exact (not_le_of_gt esc) (materialCutoffBound_support G a _ h)
    have zero : movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y=0 := by
      have vanished : (fun x=>movingCutAngularSlot G a E₁ slot d (d^ν) x y)=0 := by
        funext x
        unfold movingCutAngularSlot
        rw [show (fun θ:Kθ=>cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)
          ((θ.val,(d,x-d•y)),y))=0 by funext θ; exact cutTranslatedPacketSlot_off _ test slot off]
        simp
      unfold movingCutSlotSpatialJet
      rw [vanished]
      simp
    rw [zero,zero_sub,norm_neg]
    have poly:=original_taylor_polynomial_bound (movingSlotSpatialJet G a E₁ slot k z y) q
      ⟨hd.1.le,hd.2.trans ηone⟩ (mul_nonneg hP.le (Real.exp_pos _).le)
      (fun j hj=>coeff z hz y j (by omega))
    apply poly.trans
    have tail:=escaping_power_gaussian ν hν (q+1) «hλ» ⟨hd.1,hd.2.trans ηone⟩ y (hL.trans esc.le)
    have e:=mul_le_mul_of_nonneg_left tail (show 0≤((q+1:ℕ):ℝ)*P by positivity)
    change _ ≤ d^(q+1)*(C*g)
    calc
      _ ≤ d^(q+1)*(outsideFee*g) := by dsimp [outsideFee,H,g]; convert e using 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (show outsideFee≤C by change outsideFee≤B+P+outsideFee; linarith) gpos) (pow_nonneg hd.1.le _)

theorem power_spatial_jet_on_slab_at_floor (ν:ℝ) (hν:0<ν) (small:ν<1) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r η:ℝ} (hr:0<r) (W:MaterialWidthSlab G a E₁ c r ν η)
    (rate:ℝ) (ratePos:0<rate) (damping:∀θ∈Kθ,∀d,|d|≤η→∀z∈closedBall c r,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ),
      ∃C>0,Integrable (fun y:Model=>C*Real.exp (-(rate/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(rate/16)*‖y‖^2)) := by
  let L₀:=materialCutoffBound G a
  have hL:1≤L₀:=materialCutoffBound_one G a
  have priced:=spatial_jet_taylor_inside G ν small a E₁ c hr W rate ratePos damping
  have cut:=angular_power_cut_jet_difference G ν hν a E₁ (closedBall c r) (isCompact_closedBall _ _) η W.one rate ratePos damping
  have ηone:=W.one
  intro test slot k q
  obtain ⟨P,hP,_,coeff,inner⟩:=priced test slot k q
  obtain ⟨B,hB,cutPrice⟩:=cut test slot k q
  exact ⟨_,power_spatial_jet_slab_join G ν hν a E₁ c W rate ratePos test slot k q P B hP hB coeff inner cutPrice⟩

/-- The constants from following a moving center through the angular integral
and crossing the finite-radius Gaussian cutoff. They depend only on the
prescribed band exponent, the common quadratic damping and the Taylor order. -/
def materialTaylorOffsetFactor (ν rate:ℝ) (q:ℕ) : ℝ :=
  let along:=((q+1).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))
  let tail:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*(rate/8)))
  1+along+((q+1:ℕ):ℝ)*along*tail

/-- A weighted bound for the two physical slots pays the whole moving-center
remainder. The angular law enters only by its total mass. Each missing
Taylor order costs one ratio between the physical width and the length at
which the joint mark was differentiated. -/
theorem power_spatial_jet_from_slot_prices (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r)
    (W:MaterialWidthSlab G a E₁ c r ν η) (rate:ℝ) (ratePos:0<rate)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ)
    (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1) (B:ℝ) (bpos:0<B)
    (paid:∀θ∈Kθ,∀s,|s|≤η→∀x∈closedBall c r,∀y:Model,∀j≤k+(q+1),
      (v:ℝ)^j*‖iteratedFDeriv ℝ j (translatedPacketSlot (originalPositionMenu G a E₁) slot)
        ((θ,(s,x)),y)‖≤B*Real.exp (-(rate/2)*‖y‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,(v:ℝ)^j*‖iteratedFDeriv ℝ j
        (cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)-
         translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(s,x)),y)‖≤
          d^(q+1)*(B*Real.exp (-(rate/2)*‖y‖^2))) :
    ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      (v:ℝ)^k*‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖≤
        (d/(v:ℝ))^(q+1)*((1+G.law₀.real univ)*B*materialTaylorOffsetFactor ν rate q*
          Real.exp (-(rate/16)*‖y‖^2)) := by
  let m:=k+(q+1)
  let unit:=B/(v:ℝ)^m
  have vp:0<(v:ℝ)^m:=pow_pos v.property _
  have up:0<unit:=div_pos bpos vp
  have weaken (y:Model) : Real.exp (-(rate/2)*‖y‖^2)≤Real.exp (-(rate/4)*‖y‖^2):=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [ratePos]) (sq_nonneg _))
  have full:∀θ∈Kθ,∀s,|s|≤η→∀x∈closedBall c r,∀y:Model,∀j≤m,
      ‖iteratedFDeriv ℝ j (translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(s,x)),y)‖≤
        unit*Real.exp (-(rate/4)*‖y‖^2):=by
    intro θ hθ s hs x hx y j hj
    calc
      _ ≤ (B*Real.exp (-(rate/4)*‖y‖^2))/(v:ℝ)^m := by
        apply (le_div_iff₀ vp).mpr
        rw [mul_comm _ ((v:ℝ)^m)]
        exact ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one v.property.le one hj) (norm_nonneg _)).trans
          ((paid θ hθ s hs x hx y j hj).1)).trans (mul_le_mul_of_nonneg_left (weaken y) bpos.le)
      _ = _ := by dsimp [unit]; ring
  have cut:∀d∈Ioc (0:ℝ) η,∀θ∈Kθ,∀x∈closedBall c r,∀y:Model,
      ‖iteratedFDeriv ℝ k (cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)-
        translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(d,x)),y)‖≤
        d^(q+1)*(unit*Real.exp (-(rate/4)*‖y‖^2)):=by
    intro d hd θ hθ x hx y
    have hk:k≤m:=by dsimp only [m]; omega
    have h:|d|≤η:=by simpa only [abs_of_pos hd.1] using hd.2
    have bd:=(paid θ hθ d h x hx y k hk).2 d ⟨hd.1,hd.2.trans W.one⟩
    calc
      _ ≤ (d^(q+1)*(B*Real.exp (-(rate/4)*‖y‖^2)))/(v:ℝ)^m := by
        apply (le_div_iff₀ vp).mpr
        rw [mul_comm _ ((v:ℝ)^m)]
        exact ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one v.property.le one hk) (norm_nonneg _)).trans bd).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (weaken y) bpos.le) (pow_nonneg hd.1.le _))
      _ = _ := by dsimp [unit]; ring
  have regular:ContDiff ℝ ∞ (translatedPacketSlot (originalPositionMenu G a E₁) slot):=by
    cases slot with
    | inl uv => exact (originalPositionMenu G a E₁).fullSlot_smooth _ _
    | inr dir => exact (positionMassRead_price _ (G.menu a).plateau test dir 0).1
  have ⟨hp,_,coeff,inside⟩:=spatial_jet_taylor_inside_fixed G ν small a E₁ c hr W rate ratePos slot k q unit up regular full
  have cprice:=angular_power_cut_jet_fixed G ν a E₁ (closedBall c r) η rate slot test k q unit up.le cut
  have mass:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
  have cb:0<(1+G.law₀.real univ)*unit:=mul_pos (by linarith) up
  have ⟨_,_,remainder⟩:=power_spatial_jet_slab_join G ν hν a E₁ c W rate ratePos test slot k q
    _ _ hp cb coeff inside cprice
  intro d hd z hz y
  apply (mul_le_mul_of_nonneg_left (remainder d hd z hz y) (pow_nonneg v.property.le _)).trans_eq
  dsimp only [unit,m,materialTaylorOffsetFactor]
  simp only [div_pow,pow_add]
  field_simp [v.property.ne'] <;> ring

theorem frozen_slot_taylor_on_centers (ν:ℝ) (hν:0<ν) (small:ν<1)
    (a:I) (E₁:G.Coefficients a t) (c:Model) {r η:ℝ} (hr:0<r)
    (W:MaterialWidthSlab G a E₁ c r ν η) (rate:ℝ) (ratePos:0<rate)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ)
    (v:{s:ℝ//0<s}) (one:(v:ℝ)≤1) (B:ℝ) (bpos:0<B)
    (paid:∀θ∈Kθ,∀s,|s|≤η→∀x∈closedBall c r,∀y:Model,∀j≤k+(q+1),
      (v:ℝ)^j*‖iteratedFDeriv ℝ j (translatedPacketSlot (originalPositionMenu G a E₁) slot)
        ((θ,(s,x)),y)‖≤B*Real.exp (-(rate/2)*‖y‖^2) ∧
      ∀d∈Ioc (0:ℝ) 1,(v:ℝ)^j*‖iteratedFDeriv ℝ j
        (cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)-
         translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(s,x)),y)‖≤
          d^(q+1)*(B*Real.exp (-(rate/2)*‖y‖^2))) :
    let F:=translatedPacketSlot (originalPositionMenu G a E₁) slot
    let fee:=(1+G.law₀.real univ)*B*
      (1+((q+1).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))/(q.factorial:ℝ))
    ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c r,∀y:Model,z-d•y∈closedBall c r →
      (v:ℝ)^k*‖frozenSlotTrack G.law₀ (cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)) k z y d-
        materialTaylorPolynomial q (frozenSlotTrack G.law₀ F k z y) d‖≤
        (d/(v:ℝ))^(q+1)*fee*Real.exp (-(rate/8)*‖y‖^2) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ:=isCompact_iff_compactSpace.mp G.compactAngle
  intro F fee
  let m:=k+(q+1)
  let unit:=B/(v:ℝ)^m
  have vp:0<(v:ℝ)^m:=pow_pos v.property _
  have up:0<unit:=div_pos bpos vp
  have weaken (y:Model) : Real.exp (-(rate/2)*‖y‖^2)≤Real.exp (-(rate/4)*‖y‖^2):=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [ratePos]) (sq_nonneg _))
  have full:∀θ∈Kθ,∀s,|s|≤η→∀x∈closedBall c r,∀y:Model,∀j≤m,
      ‖iteratedFDeriv ℝ j (translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(s,x)),y)‖≤
        unit*Real.exp (-(rate/4)*‖y‖^2):=by
    intro θ hθ s hs x hx y j hj
    calc
      _ ≤ (B*Real.exp (-(rate/4)*‖y‖^2))/(v:ℝ)^m := by
        apply (le_div_iff₀ vp).mpr
        rw [mul_comm _ ((v:ℝ)^m)]
        exact ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one v.property.le one hj) (norm_nonneg _)).trans
          ((paid θ hθ s hs x hx y j hj).1)).trans (mul_le_mul_of_nonneg_left (weaken y) bpos.le)
      _ = _ := by dsimp [unit]; ring
  have cut:∀d∈Ioc (0:ℝ) η,∀θ∈Kθ,∀x∈closedBall c r,∀y:Model,
      ‖iteratedFDeriv ℝ k (cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)-
        translatedPacketSlot (originalPositionMenu G a E₁) slot) ((θ,(d,x)),y)‖≤
        d^(q+1)*(unit*Real.exp (-(rate/4)*‖y‖^2)):=by
    intro d hd θ hθ x hx y
    have hk:k≤m:=by dsimp only [m]; omega
    have h:|d|≤η:=by simpa only [abs_of_pos hd.1] using hd.2
    have bd:=(paid θ hθ d h x hx y k hk).2 d ⟨hd.1,hd.2.trans W.one⟩
    calc
      _ ≤ (d^(q+1)*(B*Real.exp (-(rate/4)*‖y‖^2)))/(v:ℝ)^m := by
        apply (le_div_iff₀ vp).mpr
        rw [mul_comm _ ((v:ℝ)^m)]
        exact ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one v.property.le one hk) (norm_nonneg _)).trans bd).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (weaken y) bpos.le) (pow_nonneg hd.1.le _))
      _ = _ := by dsimp [unit]; ring
  have regular:ContDiff ℝ ∞ (translatedPacketSlot (originalPositionMenu G a E₁) slot):=by
    cases slot with
    | inl uv => exact (originalPositionMenu G a E₁).fullSlot_smooth _ _
    | inr dir => exact (positionMassRead_price _ (G.menu a).plateau test dir 0).1
  let Φ:=fun y:Model=>Real.exp (-(rate/8)*‖y‖^2)
  let H:=((q+1).factorial:ℝ)*Real.exp (1+1/(2*(rate/4)))
  let P₁:=(1+G.law₀.real univ)*(unit*H)
  have sj:=packetFrozenJet_smooth k regular
  have «hλ»:0<rate/4:=by linarith
  obtain ⟨_,_,line⟩:=angular_translated_line_price_fixed G.law₀ G.compactAngle (packetFrozenJet k F) sj
    (closedBall c r) «hλ» up (q+1) (fun θ hθ s hs x hx y j hj=>
      (packetFrozenJet_mixed_bound k j F regular _).trans (full θ hθ s hs x hx y (k+j) (by dsimp [m]; omega)))
  rw [show rate/4/2=rate/8 by ring] at line
  intro d hd z hz y hc
  have cts:ContDiff ℝ ∞ (frozenSlotTrack G.law₀ F k z y):=
    (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val _ sj).comp
      (show ContDiff ℝ ∞ (fun s:ℝ=>((s,z-s•y),y)) by fun_prop)
  have tail:‖frozenSlotTrack G.law₀ F k z y d-materialTaylorPolynomial q
      (frozenSlotTrack G.law₀ F k z y) d‖≤(P₁*Φ y)*d^(q+1)/(q.factorial:ℝ):=by
    apply materialTaylor_remainder _ hd.1 (fun s _=>cts.contDiffAt.of_le (by simp)) _ ⟨hd.1.le,le_rfl⟩
    intro s hs
    exact line z y s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans hd.2)
      (frozen_material_segment (convex_closedBall c r) hd.1 hz hc hs) (q+1) le_rfl
  let Fcut:=cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot (d^ν)
  have diff:=frozenSlotTrack_cut_difference G.law₀ G.compactAngle Fcut F
    (cutTranslatedPacketSlot_regular _ test slot _) regular k z y d _ (fun θ hθ=>cut d hd θ hθ _ hc y)
  have hn:0≤G.law₀.real univ:=ENNReal.toReal_nonneg
  have decay:Real.exp (-(rate/4)*‖y‖^2)≤Φ y:=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [ratePos]) (sq_nonneg _))
  have cutBound:=diff.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left decay up.le) (pow_nonneg hd.1.le _))
    hn)
  have enlarged:=cutBound.trans (mul_le_mul_of_nonneg_left
    (show G.law₀.real univ≤1+G.law₀.real univ by linarith) (by dsimp [Φ];positivity))
  have result:=(norm_sub_le (frozenSlotTrack G.law₀ Fcut k z y d) (frozenSlotTrack G.law₀ F k z y d)
    (materialTaylorPolynomial q (frozenSlotTrack G.law₀ F k z y) d)).trans (add_le_add enlarged tail)
  apply (mul_le_mul_of_nonneg_left result (pow_nonneg v.property.le _)).trans_eq
  dsimp only [Fcut,fee,P₁,H,unit,m,Φ]
  simp only [div_pow,pow_add]
  field_simp [v.property.ne'] <;> ring


theorem power_spatial_jet_on_slab (ν:ℝ) (hν:0<ν) (small:ν<1) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r η:ℝ} (hr:0<r) (W:MaterialWidthSlab G a E₁ c r ν η) :
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ),
      ∃C>0,Integrable (fun y:Model=>C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) :=
  power_spatial_jet_on_slab_at_floor G ν hν small a E₁ c hr W E₁.floor.choose E₁.floor.choose_spec.1 W.damping


theorem power_spatial_jet_full_remainder (ν:ℝ) (hν:0<ν) (small:ν<1) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d, |d|≤η → ∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (k q:ℕ),
      ∃C>0,Integrable (fun y:Model=>C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutSlotSpatialJet G a E₁ slot k d (d^ν) z y-
        materialTaylorPolynomial q (movingSlotSpatialJet G a E₁ slot k z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) := by
  obtain ⟨η,W⟩:=exists_material_width_slab G ν small a E₁ c hr inside
  exact ⟨η,W.positive,W.one,W.buffer,power_spatial_jet_on_slab G ν hν small a E₁ c hr W⟩

end SpatialJetReading

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
