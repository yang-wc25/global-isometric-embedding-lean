import CriticalEmbedding.Coefficients.Shape.GaussianIntensities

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

section PositiveMaterialWidth

open Endpoint GaussianPrimary MeasureTheory Metric CriticalEmbedding.Convergence
open scoped ENNReal NNReal

variable {Ω L I : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [Fintype I] [Fintype L] {Kθ : Set Ω}
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}

/-- The original signed density and mark agree with their certified
material values on a whole positive-width collar. The same collar
retains half the original quadratic damping floor at every angle. -/
theorem positive_original_material_tube (a : I) (E₁ : G.Coefficients a t)
    (K : Set Model) (compact : IsCompact K) (inside : K ⊆ N.domain) :
    ∃ cap > 0, cap ≤ 1 ∧
      (∀ d, |d| ≤ cap → ∀ z ∈ K, (d,z) ∈ E₁.buffer) ∧
      ∀ θ ∈ Kθ, ∀ d, |d| ≤ cap → ∀ z ∈ K, ∀ y : Model,
        (E₁.floor.choose/2)*‖y‖^2 ≤ (E₁.raw (θ,(d,z))).damping y y := by
  let c := E₁.floor.choose
  have hc : 0 < c := E₁.floor.choose_spec.1
  let shift := fun q : ℝ × (Ω × Model) =>
    (E₁.raw (q.2.1,(q.1,q.2.2))).damping - (E₁.raw (q.2.1,(0,q.2.2))).damping
  have cont : Continuous shift := by
    apply Continuous.sub
    · exact E₁.smooth.damping.continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    · exact E₁.smooth.damping.continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
  obtain ⟨u,hu,V,_,all,«near»⟩ := exists_material_track_tube (Kθ ×ˢ K)
    (G.compactAngle.prod compact) (Iio (c/2)) isOpen_Iio
    (fun q=>‖shift q‖) (fun _ _=>cont.norm.continuousAt) (by
      rintro ⟨θ,z⟩ _
      change ‖(E₁.raw (θ,(0,z))).damping - (E₁.raw (θ,(0,z))).damping‖ < c/2
      simpa using half_pos hc)
  obtain ⟨v,hv,W,_,contains,buffer⟩ := exists_material_width_tube K compact E₁.buffer E₁.openBuffer
    (fun z hz=>E₁.centers z (inside hz))
  let cap := min 1 (min u v)
  have underU : cap≤u := (min_le_right _ _).trans (min_le_left _ _)
  have underV : cap≤v := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨cap,lt_min one_pos (lt_min hu hv),min_le_left _ _,
    fun d hd z hz=>buffer d (hd.trans underV) z (contains hz),?_⟩
  intro θ hθ d hd z hz y
  let T := shift (d,(θ,z))
  have normT : ‖T‖ ≤ c/2 := («near» d (hd.trans underU) (θ,z) (all ⟨hθ,hz⟩)).le
  have lower := E₁.floor.choose_spec.2 (θ,((0:ℝ),z)) ⟨hθ,rfl,E₁.contains (inside hz)⟩ y
  have err : ‖T y y‖ ≤ (c/2)*‖y‖^2 := calc
    ‖T y y‖ ≤ ‖T y‖*‖y‖ := (T y).le_opNorm y
    _ ≤ (‖T‖*‖y‖)*‖y‖ := mul_le_mul_of_nonneg_right (T.le_opNorm y) (norm_nonneg _)
    _ ≤ (c/2*‖y‖)*‖y‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right normT (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring
  have value : T y y = (E₁.raw (θ,(d,z))).damping y y - (E₁.raw (θ,(0,z))).damping y y := rfl
  have e := (neg_le_abs (T y y)).trans (show |T y y| ≤ (c/2)*‖y‖^2 by exact err)
  rw [value] at e
  change c*‖y‖^2≤_ at lower
  change (c/2)*‖y‖^2≤_
  linarith

/-- One tag reads either a full two-slot Hermitian mean or one of the
two position terms in the derivative of the actual material amplitude. -/
def translatedPacketSlot {J P : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (menu : GrowingPrimaryMenu J P n)
    (slot : (Model × Model) ⊕ Option Model) : P × Model → ℝ :=
  match slot with
  | .inl uv => menu.fullSlot uv.1 uv.2
  | .inr v => positionMassRead menu v

/-- Price the actual derivatives on any prescribed compact width
interval having the indicated physical damping floor. The width is
an input and is independent of the derivative and Taylor orders. -/
theorem original_slot_price_at_width_of_floor (a:I) (E₁:G.Coefficients a t) (K:Set Model) (compact:IsCompact K)
    (cap rate:ℝ) (ratePos:0<rate) (coercive:∀θ∈Kθ,∀d,|d|≤cap→∀z∈K,∀y:Model,
      (rate/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (order:ℕ),
      let read:=translatedPacketSlot (originalPositionMenu G a E₁) slot
      ContDiff ℝ ∞ read ∧ ∃B>0,∀θ∈Kθ,∀d,|d|≤cap→∀z∈K,∀y:Model,∀j≤order,
        ‖iteratedFDeriv ℝ j read ((θ,(d,z)),y)‖≤B*Real.exp (-(rate/4)*‖y‖^2) := by
  let U := Kθ ×ˢ (Icc (-cap) cap ×ˢ K)
  let menu := GaussianSourcePlan.angularMenu (G.menu a) E₁.raw E₁.smooth E₁.density E₁.smoothDensity U
    (G.compactAngle.prod (isCompact_Icc.prod compact)) (rate/2)
    (half_pos ratePos) (by
      rintro ⟨θ,d,x⟩ ⟨hθ,hd,hx⟩ y
      exact coercive θ hθ d (abs_le.mpr hd) x hx y)
  intro test slot order read
  have paid : ContDiff ℝ ∞ (translatedPacketSlot menu slot) ∧
      ∃ B>0,∀p∈menu.parameters,∀ y:Model,∀ j≤order,
        ‖iteratedFDeriv ℝ j (translatedPacketSlot menu slot) (p,y)‖
          ≤B*Real.exp (-(menu.dampingFloor/2)*‖y‖^2) := by
    cases slot with
    | inl uv => exact ⟨menu.fullSlot_smooth uv.1 uv.2,menu.fullSlot_mixed_price (G.menu a).plateau uv.1 uv.2 order⟩
    | inr v => exact positionMassRead_price menu (G.menu a).plateau test v order
  have agree : read = translatedPacketSlot menu slot := by cases slot <;> rfl
  rw [agree]
  obtain ⟨smooth,B,hB,bound⟩ := paid
  refine ⟨smooth,B,hB,?_⟩
  intro θ hθ d hd x hx y j hj
  have h := bound (θ,(d,x)) ⟨hθ,abs_le.mp hd,hx⟩ y j hj
  change _ ≤ B*Real.exp (-(rate/2/2)*‖y‖^2) at h
  rwa [show rate/2/2=rate/4 by ring] at h

theorem original_slot_price_at_width (a:I) (E₁:G.Coefficients a t) (K:Set Model) (compact:IsCompact K)
    (cap:ℝ) (coercive:∀θ∈Kθ,∀d,|d|≤cap→∀z∈K,∀y:Model,
      (E₁.floor.choose/2)*‖y‖^2≤(E₁.raw (θ,(d,z))).damping y y) :
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (order:ℕ),
      let read:=translatedPacketSlot (originalPositionMenu G a E₁) slot
      ContDiff ℝ ∞ read ∧ ∃B>0,∀θ∈Kθ,∀d,|d|≤cap→∀z∈K,∀y:Model,∀j≤order,
        ‖iteratedFDeriv ℝ j read ((θ,(d,z)),y)‖≤B*Real.exp (-(E₁.floor.choose/4)*‖y‖^2) :=
  original_slot_price_at_width_of_floor G a E₁ K compact cap E₁.floor.choose E₁.floor.choose_spec.1 coercive


theorem positive_original_slot_price (a : I) (E₁ : G.Coefficients a t)
    (K : Set Model) (compact : IsCompact K) (inside : K ⊆ N.domain) :
    ∃ cap > 0, cap ≤ 1 ∧ (∀ d, |d|≤cap → ∀ x∈K, (d,x)∈E₁.buffer) ∧
      ∀ (test : Fin n) (slot : (Model × Model) ⊕ Option Model) (order : ℕ),
        let read := translatedPacketSlot (originalPositionMenu G a E₁) slot
        ContDiff ℝ ∞ read ∧ ∃ B>0,∀θ∈Kθ,∀ d, |d|≤cap → ∀ x∈K,∀ y : Model,∀ j≤order,
          ‖iteratedFDeriv ℝ j read ((θ,(d,x)),y)‖ ≤ B*Real.exp (-(E₁.floor.choose/4)*‖y‖^2) := by
  obtain ⟨cap,pos,one,buffer,coercive⟩ := positive_original_material_tube G a E₁ K compact inside
  exact ⟨cap,pos,one,buffer,original_slot_price_at_width G a E₁ K compact cap coercive⟩

/-- All intermediate centers of a packet whose scaled offset meets
the actual compact cutoff stay in the paid material ball. The radius
is independent of the subsequently chosen offset. -/
theorem positive_offset_collar (c:Model) {r L:ℝ} (hr:0<r) (hL:0<L) :
    ∃ η>0, η≤1 ∧ ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖Real.sqrt d • y‖≤L → ∀s∈Icc (0:ℝ) d,z-s•y∈closedBall c r := by
  let a := r/(2*L)
  have ha : 0<a := div_pos hr (by positivity)
  refine ⟨min 1 (a^2),lt_min one_pos (pow_pos ha _),min_le_left _ _,?_⟩
  intro d hd z hz y hy s hs
  have hsq : Real.sqrt d ≤ a := by
    simpa [Real.sqrt_sq ha.le] using Real.sqrt_le_sqrt (hd.2.trans (min_le_right _ _))
  have hprod : Real.sqrt d * ‖y‖≤L := by
    simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg d)] using hy
  have dh : d*‖y‖ ≤ r/2 := calc
    _ = Real.sqrt d * (Real.sqrt d * ‖y‖) := by rw [← mul_assoc,Real.mul_self_sqrt hd.1.le]
    _ ≤ a*L := mul_le_mul hsq hprod (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ha.le
    _ = _ := by dsimp [a]; field_simp [hL.ne'] <;> ring
  have ds : _root_.Dist.dist (z-s•y) z ≤ r/2 := by
    rw [dist_eq_norm,show z-s•y-z= -(s•y) by abel,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans dh
  exact (dist_triangle (z-s•y) z c).trans (by
    have := mem_closedBall.mp hz
    linarith)

/-- With inverse radius d^ν the material displacement is at most
(d/d^ν)L whenever the cutoff sees the offset. The strict upper bound
on ν pays this before integrating any translated Taylor derivative. -/
theorem power_offset_collar_of_ratio (c:Model) {r L d ρ:ℝ} (hd:0<d) (hρ:0<ρ)
    (ratio:(d/ρ)*L≤r/2) {z y:Model} (hz:z∈closedBall c (r/2)) (hy:‖ρ•y‖≤L)
    {s:ℝ} (hs:s∈Icc (0:ℝ) d) : z-s•y∈closedBall c r := by
  have scale:ρ*‖y‖≤L:=by simpa [norm_smul,Real.norm_eq_abs,abs_of_pos hρ] using hy
  have dmag:d*‖y‖≤r/2:=calc
    _ = (d/ρ)*(ρ*‖y‖):=by rw [←mul_assoc,div_mul_cancel₀ d hρ.ne']
    _ ≤ (d/ρ)*L:=mul_le_mul_of_nonneg_left scale (div_nonneg hd.le hρ.le)
    _ ≤ _ :=ratio
  have bound:_root_.Dist.dist (z-s•y) z≤r/2:=by
    rw [dist_eq_norm,show z-s•y-z= -(s•y) by abel,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans dmag
  exact (dist_triangle (z-s•y) z c).trans (by have := mem_closedBall.mp hz; linarith)

theorem positive_power_offset_collar (c:Model) {r L:ℝ} (hr:0<r) (hL:0<L)
    (ν:ℝ) (small:ν<1) :
    ∃η>0,η≤1 ∧ ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,‖d^ν • y‖≤L →
      ∀s∈Icc (0:ℝ) d,z-s•y∈closedBall c r := by
  let cap:=(r/(2*L))^((1-ν)⁻¹)
  have pos:0<cap:=Real.rpow_pos_of_pos (div_pos hr (by positivity)) _
  refine ⟨min 1 cap,lt_min one_pos pos,min_le_left _ _,?_⟩
  intro d hd z hz y hy s hs
  have exp:0<1-ν:=sub_pos.mpr small
  have bounded:=Real.rpow_le_rpow hd.1.le (hd.2.trans (min_le_right 1 cap)) exp.le
  change d^(1-ν)≤((r/(2*L))^((1-ν)⁻¹))^(1-ν) at bounded
  rw [Real.rpow_inv_rpow (div_nonneg hr.le (by positivity)) exp.ne',Real.rpow_sub hd.1,Real.rpow_one] at bounded
  apply power_offset_collar_of_ratio c hd.1 (Real.rpow_pos_of_pos hd.1 ν) _ hz hy hs
  apply (mul_le_mul_of_nonneg_right bounded hL.le).trans_eq
  field_simp [hL.ne']
  <;> ring

end PositiveMaterialWidth

section TranslatedGaussianRemainder

open Endpoint GaussianPrimary MeasureTheory Metric CriticalEmbedding.Convergence
open scoped ENNReal NNReal

variable {Ω : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω]
  [FiniteDimensional ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω] {Kθ : Set Ω}

/-- A material derivative along the translated center inserts exactly
the vector with width component one and center component minus y. -/
private theorem material_translated_line_price
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (read : (Ω × (ℝ × Model)) × Model → B) (smooth : ContDiff ℝ ∞ read)
    (θ : Ω) (z y : Model) (s : ℝ) (j : ℕ) :
    ‖iteratedDeriv j (fun d:ℝ=>read ((θ,(d,z-d•y)),y)) s‖ ≤
      ‖iteratedFDeriv ℝ j read ((θ,(s,z-s•y)),y)‖ * (1+‖y‖)^j := by
  let base : (Ω × (ℝ × Model)) × Model := ((θ,(0,z)),y)
  let vec : (Ω × (ℝ × Model)) × Model := ((0,(1,-y)),0)
  have eq (d : ℝ) : base+d•vec=((θ,(d,z-d•y)),y) := by
    simp [base,vec,Prod.smul_mk,sub_eq_add_neg]
  have line : (fun d:ℝ=>read ((θ,(d,z-d•y)),y)) = GlobalEmbedding.Offline.lineProfile read base vec := by
    funext d
    change _ = read (base+d•vec)
    rw [eq]
  have nv : ‖vec‖ ≤ 1+‖y‖ := by
    dsimp only [vec,Prod.norm_mk,norm_zero,norm_one,norm_neg]
    exact max_le (max_le (by positivity) (max_le (by simp) (by linarith))) (by positivity)
  rw [line,GlobalEmbedding.Offline.lineProfile_iteratedDeriv smooth base vec j (by simp) s,eq]
  apply ((iteratedFDeriv ℝ j read ((θ,(s,z-s•y)),y)).le_opNorm (fun _=>vec)).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nv _) (norm_nonneg _)

/-- One integrable Gaussian bounds the width derivatives of the
original angular integral, uniformly in the translated center. -/
theorem angular_translated_line_price_fixed
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (μ : Measure ↥Kθ) [IsFiniteMeasure μ] (compact : IsCompact Kθ)
    (read : (Ω × (ℝ × Model)) × Model → Y) (smooth : ContDiff ℝ ∞ read)
    (K : Set Model) {cap «λ₀» B : ℝ} («hλ» : 0<«λ₀») (hB : 0<B) (order : ℕ)
    (price : ∀θ∈Kθ,∀s, |s|≤cap → ∀x∈K,∀y : Model,∀j≤order,
      ‖iteratedFDeriv ℝ j read ((θ,(s,x)),y)‖ ≤ B*Real.exp (-«λ₀»*‖y‖^2)) :
    let P:=(1+μ.real univ)*(B*((order.factorial:ℝ)*Real.exp (1+1/(2*«λ₀»))))
    0<P ∧ Integrable (fun y:Model=>P*Real.exp (-(«λ₀»/2)*‖y‖^2)) ∧
      ∀z y : Model,∀s:ℝ,|s|≤cap → z-s•y∈K → ∀ j≤order,
        ‖iteratedDeriv j (fun d:ℝ=>∫θ:Kθ, read ((θ.val,(d,z-d•y)),y) ∂μ) s‖ ≤
          P*Real.exp (-(«λ₀»/2)*‖y‖^2) := by
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp compact
  let H := (order.factorial:ℝ)*Real.exp (1+1/(2*«λ₀»))
  intro P
  have hH : 0<H := by dsimp [H]; positivity
  have pm : 0≤μ.real univ := ENNReal.toReal_nonneg
  have hP : 0<P := mul_pos (by linarith) (mul_pos hB hH)
  refine ⟨hP,(integrable_floor_gaussian n (half_pos «hλ»)).const_mul P,?_⟩
  intro z y s hs hx j hj
  let g := fun q : Ω × ℝ => read ((q.1,(q.2,z-q.2•y)),y)
  have sg : ContDiff ℝ ∞ g := smooth.comp (by dsimp; fun_prop)
  rw [show (fun d:ℝ=>∫θ:Kθ,read ((θ.val,(d,z-d•y)),y) ∂μ)=
    (fun d:ℝ=>∫θ:Kθ,g (θ.val,d) ∂μ) from rfl,
    compactAngle_deriv μ ((↑):Kθ→Ω) continuous_subtype_val g sg]
  let maj := B*H*Real.exp (-(«λ₀»/2)*‖y‖^2)
  have point (θ : ↥Kθ) : ‖iteratedDeriv j (fun d:ℝ=>g (θ.val,d)) s‖≤maj := by
    calc
      _ ≤ ‖iteratedFDeriv ℝ j read ((θ.val,(s,z-s•y)),y)‖*(1+‖y‖)^j :=
        material_translated_line_price read smooth θ.val z y s j
      _ ≤ (B*Real.exp (-«λ₀»*‖y‖^2))*(1+‖y‖)^order :=
        mul_le_mul (price θ.val θ.property s hs _ hx y j hj)
          (pow_le_pow_right₀ (by simp) hj) (by positivity) (by positivity)
      _ ≤ _ := by
        have q := mul_le_mul_of_nonneg_left (absorb_gaussian_power order «hλ» ‖y‖ (norm_nonneg _)) hB.le
        dsimp [maj,H]
        convert q using 1 <;> ring
  have bound : ‖∫ θ:Kθ,iteratedDeriv j (fun d:ℝ=>g (θ.val,d)) s ∂μ‖ ≤ maj*μ.real univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ point)
  have hm : 0≤maj := mul_nonneg (mul_nonneg hB.le hH.le) (Real.exp_pos _).le
  calc
    _ ≤ _ := bound
    _ ≤ P*Real.exp (-(«λ₀»/2)*‖y‖^2) := by
      change maj*μ.real univ≤(1+μ.real univ)*(B*H)*Real.exp (-(«λ₀»/2)*‖y‖^2)
      dsimp only [maj] at *
      nlinarith only [hm]

private theorem angular_translated_line_price
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (μ : Measure ↥Kθ) [IsFiniteMeasure μ] (compact : IsCompact Kθ)
    (read : (Ω × (ℝ × Model)) × Model → Y) (smooth : ContDiff ℝ ∞ read)
    (K : Set Model) {cap «λ₀» B : ℝ} («hλ» : 0<«λ₀») (hB : 0<B) (order : ℕ)
    (price : ∀θ∈Kθ,∀s, |s|≤cap → ∀x∈K,∀y : Model,∀j≤order,
      ‖iteratedFDeriv ℝ j read ((θ,(s,x)),y)‖ ≤ B*Real.exp (-«λ₀»*‖y‖^2)) :
    ∃ P>0, Integrable (fun y:Model=>P*Real.exp (-(«λ₀»/2)*‖y‖^2)) ∧
      ∀z y : Model,∀s:ℝ,|s|≤cap → z-s•y∈K → ∀ j≤order,
        ‖iteratedDeriv j (fun d:ℝ=>∫θ:Kθ, read ((θ.val,(d,z-d•y)),y) ∂μ) s‖ ≤
          P*Real.exp (-(«λ₀»/2)*‖y‖^2) := by
  exact ⟨_,angular_translated_line_price_fixed μ compact read smooth K «hλ» hB order price⟩

variable {L I : Type*} [Fintype I] [Fintype L] {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}

/-- The actual integral in the original angular law before the offset
integration. All three readings retain the same signed density. -/
def movingAngularSlot (a : I) (E₁ : G.Coefficients a t) (slot : (Model × Model) ⊕ Option Model)
    (z y : Model) (d : ℝ) : ℝ :=
  ∫ θ:Kθ, translatedPacketSlot (originalPositionMenu G a E₁) slot ((θ.val,(d,z-d•y)),y) ∂G.law₀

/-- The same positive width works for all three kinds of slots and
every Taylor order. At offsets touched by the growing cutoff, the
Taylor error along the actual moving center has an integrable majorant
of order d^(q+1). The coefficient bound at width zero holds also on
the complement of the cutoff. -/
theorem power_spatial_taylor_on_cutoff (ν:ℝ) (small:ν<1) (a : I) (E₁ : G.Coefficients a t)
    (c:Model) {r L₀:ℝ} (hr:0<r) (hl:0<L₀)
    (inside:closedBall c r ⊆ N.domain) :
    ∃η>0, η≤1 ∧ (∀ d, |d|≤η → ∀ x∈closedBall c r, (d,x)∈E₁.buffer) ∧
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),
      ∃ P>0, Integrable (fun y:Model=>P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2)) ∧
      (∀ z∈closedBall c (r/2),∀ y:Model,∀ j≤q+1,
        ‖iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0‖ ≤ P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2)) ∧
      ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀ y:Model,‖d^ν • y‖≤L₀ →
        ‖movingAngularSlot G a E₁ slot z y d -
          materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d‖
          ≤ (P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2))*d^(q+1)/(q.factorial:ℝ) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  obtain ⟨cap,hcap,one,buffer,slots⟩ := positive_original_slot_price G a E₁ (closedBall c r)
    (isCompact_closedBall _ _) inside
  obtain ⟨v,hv,_,track⟩ := positive_power_offset_collar c hr hl ν small
  refine ⟨min cap v,lt_min hcap hv,(min_le_left _ _).trans one,
    fun d hd x hx=>buffer d (hd.trans (min_le_left _ _)) x hx,?_⟩
  intro test slot q
  let read := translatedPacketSlot (originalPositionMenu G a E₁) slot
  obtain ⟨smooth,B,hB,price⟩ := slots test slot (q+1)
  have «hλ» : 0<E₁.floor.choose/4 := div_pos E₁.floor.choose_spec.1 (by norm_num)
  obtain ⟨P,hP,hi,paid⟩ := angular_translated_line_price G.law₀ G.compactAngle read smooth
    (closedBall c r) «hλ» hB (q+1) price
  rw [show E₁.floor.choose/4/2=E₁.floor.choose/8 by ring] at hi paid
  refine ⟨P,hP,hi,?_,?_⟩
  · intro z hz y j hj
    apply paid z y 0 (by simpa using hcap.le) _ j hj
    simpa using (closedBall_subset_closedBall (show r/2≤r by linarith) hz)
  intro d hd z hz y hy
  have cts : ContDiff ℝ ∞ (movingAngularSlot G a E₁ slot z y) :=
    (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val read smooth).comp
      (show ContDiff ℝ ∞ (fun s:ℝ=>((s,z-s•y),y)) by fun_prop)
  apply materialTaylor_remainder _ hd.1 (fun s _=>cts.contDiffAt.of_le (by simp)) _ ⟨hd.1.le,le_rfl⟩
  intro s hs
  exact paid z y s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans (hd.2.trans (min_le_left _ _)))
    (track d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩ z hz y hy s hs) (q+1) le_rfl

theorem original_spatial_taylor_on_cutoff (a : I) (E₁ : G.Coefficients a t)
    (c:Model) {r L₀:ℝ} (hr:0<r) (hl:0<L₀)
    (inside:closedBall c r ⊆ N.domain) :
    ∃η>0, η≤1 ∧ (∀ d, |d|≤η → ∀ x∈closedBall c r, (d,x)∈E₁.buffer) ∧
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),
      ∃ P>0, Integrable (fun y:Model=>P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2)) ∧
      (∀ z∈closedBall c (r/2),∀ y:Model,∀ j≤q+1,
        ‖iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0‖ ≤ P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2)) ∧
      ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀ y:Model,‖Real.sqrt d • y‖≤L₀ →
        ‖movingAngularSlot G a E₁ slot z y d -
          materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d‖
          ≤ (P*Real.exp (-(E₁.floor.choose/8)*‖y‖^2))*d^(q+1)/(q.factorial:ℝ) := by
  simpa only [Real.sqrt_eq_rpow] using
    power_spatial_taylor_on_cutoff G (1/2) (by norm_num) a E₁ c hr hl inside

end TranslatedGaussianRemainder

section GrowingCutoffSlots

open Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric

variable {J P : Type*} [Fintype J] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def packetCutGram (menu : GrowingPrimaryMenu J P n) (u v : Model) (ρ : ℝ)
    (q : P × Model) : ℝ :=
  (menu.mark q.1).cutSlot menu.cutoff menu.coordinate menu.grade menu.powers ρ q.2 u v

private def packetOffsetDerivative (dir:Option Model) (H:P × Model → ℝ) (q:P × Model) : ℝ :=
  match dir with
  | none => H q
  | some w => fderiv ℝ H q (0,w)

/-- Read the original finite-radius cutoff, including the derivative
of the cutoff in the mixed position and velocity term. -/
def cutTranslatedPacketSlot (menu : GrowingPrimaryMenu J P n)
    (slot : (Model × Model) ⊕ Option Model) (ρ:ℝ) : P × Model → ℝ :=
  match slot with
  | .inl uv => packetCutGram menu uv.1 uv.2 ρ
  | .inr dir => packetOffsetDerivative dir (packetCutMass menu ρ)

theorem gram_cut_mass (menu:GrowingPrimaryMenu J P n) (test:Fin n) (ρ:ℝ) :
    let w:=nativeSlotBasis n test
    let ξ:=((nativeSlotBasis n).coord test).toContinuousLinearMap
    packetCutGram (positionMassMenu menu ξ) w w ρ = packetCutMass menu ρ := by
  intro w ξ
  have one : ξ w=1 := by simp [ξ,w,Module.Basis.coord_apply]
  funext q
  let m:=menu.mark q.1
  let c:=(positionMassMark m menu.grade ξ).chartAmplitude menu.cutoff menu.coordinate (fun _=>0) menu.powers true
  change m.weight*kernel ξ (c false ρ) (c true ρ) 0 q.2 w w=_
  rw [zero_width,one,←envelope_sq]
  change m.weight*(1/2:ℝ)*envelope q.2^2*(_+_)=_
  dsimp only [c]
  rw [positionMassMark_amplitude,positionMassMark_amplitude]
  rfl

theorem packetCutGram_regular (menu:GrowingPrimaryMenu J P n) (u v:Model) (ρ:ℝ) :
    ContDiff ℝ ∞ (packetCutGram menu u v ρ) :=
  PolynomialMark.cutSlot_joint menu.mark menu.smoothMark menu.cutoff menu.smoothCutoff
    menu.coordinate menu.grade menu.powers (fun _=>ρ) contDiff_const u v

theorem cutTranslatedPacketSlot_regular (menu:GrowingPrimaryMenu J P n)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (ρ:ℝ) :
    ContDiff ℝ ∞ (cutTranslatedPacketSlot menu slot ρ) := by
  cases slot with
  | inl uv => exact packetCutGram_regular menu uv.1 uv.2 ρ
  | inr dir =>
    have mass : ContDiff ℝ ∞ (packetCutMass menu ρ) := by
      rw [← gram_cut_mass menu test ρ]
      exact packetCutGram_regular _ _ _ _
    cases dir with
    | none => exact mass
    | some w => exact (mass.fderiv_right (by simp)).clm_apply contDiff_const

theorem packetCutMass_mixed (menu:GrowingPrimaryMenu J P n) (test:Fin n) (ρ:ℝ) (p:P) (y w:Model) :
    cutTranslatedPacketSlot menu (.inr (some w)) ρ (p,y)=
      let m:=menu.mark p
      let c:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true
      m.weight*envelope y^2*(inner ℝ (c false ρ y) (envelopeRow (c false ρ) y w) +
        inner ℝ (c true ρ y) (envelopeRow (c true ρ) y w)) := by
  have sm : ContDiff ℝ ∞ (packetCutMass menu ρ) := by
    rw [←gram_cut_mass menu test ρ]
    exact packetCutGram_regular _ _ _ _
  let L:=ContinuousLinearMap.inr ℝ P Model
  have dh : HasFDerivAt (fun z:Model=>(p,z)) L y := by
    have affine : (fun z:Model=>(p,z))=fun z=>(p,0)+L z:=by funext z; simp [L]
    rw [affine]
    simpa only [zero_add] using L.hasFDerivAt.const_add (p,0)
  have deriv:=((sm.differentiable (by simp) (p,y)).hasFDerivAt.comp y dh).fderiv
  change fderiv ℝ (fun z:Model=>packetCutMass menu ρ (p,z)) y=(fderiv ℝ (packetCutMass menu ρ) (p,y)).comp L at deriv
  exact (congrArg (fun R:Model→L[ℝ]ℝ=>R w) deriv).symm.trans (packetCutMass_offset menu ρ p y w)

/-- For the true finite cutoff, assembling the three Taylor readers
recovers the Hermitian tensor of the amplitude-weighted physical wave.
The mixed reader differentiates both the Gaussian and its cutoff. -/
theorem cutTranslatedPacketSlot_masked (menu:GrowingPrimaryMenu J P n) (test:Fin n)
    (ρ:ℝ) (p:P) (y:Model) (α:ℝ) (dα:Model→L[ℝ]ℝ) (u v:Model) :
    let m:=menu.mark p
    let c:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true
    let d:=m.width
    m.weight*spatialAmplitudeKernel m.frequency (c false ρ) (c true ρ) d y α dα u v=
      α^2*cutTranslatedPacketSlot menu (.inl (u,v)) ρ (p,y)+
      d^3*((1/2:ℝ)*α*(dα u*cutTranslatedPacketSlot menu (.inr (some v)) ρ (p,y)+
        dα v*cutTranslatedPacketSlot menu (.inr (some u)) ρ (p,y)))+
      d^4*(dα u*dα v*cutTranslatedPacketSlot menu (.inr none) ρ (p,y)) := by
  intro m c d
  rw [packetCutMass_mixed menu test ρ p y v,packetCutMass_mixed menu test ρ p y u]
  change m.weight*spatialAmplitudeKernel m.frequency (c false ρ) (c true ρ) d y α dα u v=
    α^2*(m.weight*kernel m.frequency (c false ρ) (c true ρ) d y u v)+_+_
  simp only [spatialAmplitudeKernel,cutTranslatedPacketSlot,packetOffsetDerivative,packetCutMass,
    real_inner_self_eq_norm_sq,m,c,d]
  ring

private theorem packetCutGram_off (menu:GrowingPrimaryMenu J P n) (u v:Model)
    {ρ:ℝ} {x:P × Model} (off:ρ•x.2∉tsupport menu.cutoff) :
    packetCutGram menu u v ρ =ᶠ[𝓝 x] (fun _=>0) := by
  have c : Continuous (fun q:P×Model=>ρ•q.2) := continuous_const.smul continuous_snd
  filter_upwards [c.continuousAt.preimage_mem_nhds ((isClosed_tsupport menu.cutoff).isOpen_compl.mem_nhds off)]
    with q hq
  let m:=menu.mark q.1
  let a:=m.chartAmplitude menu.cutoff menu.coordinate menu.grade menu.powers true
  have «near» : ∀ᶠ y in 𝓝 q.2, ρ•y∉tsupport menu.cutoff :=
    (continuous_const.smul continuous_id).continuousAt.preimage_mem_nhds
      ((isClosed_tsupport menu.cutoff).isOpen_compl.mem_nhds hq)
  have vanish (b:Bool) : a b ρ =ᶠ[𝓝 q.2] fun _=>0 := by
    filter_upwards [«near»] with y hy
    simp [a,PolynomialMark.chartAmplitude,image_eq_zero_of_notMem_tsupport hy]
  change m.weight * kernel m.frequency (a false ρ) (a true ρ) m.width q.2 u v=0
  simp [kernel,realRow,imagRow,envelopeRow,(vanish false).fderiv_eq (𝕜:=ℝ),
    (vanish true).fderiv_eq (𝕜:=ℝ),(vanish false).eq_of_nhds,(vanish true).eq_of_nhds]

theorem cutTranslatedPacketSlot_off (menu:GrowingPrimaryMenu J P n)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) {ρ:ℝ} {x:P×Model}
    (off:ρ•x.2∉tsupport menu.cutoff) : cutTranslatedPacketSlot menu slot ρ x=0 := by
  cases slot with
  | inl uv => exact (packetCutGram_off menu uv.1 uv.2 off).eq_of_nhds
  | inr dir =>
    have vanish : packetCutMass menu ρ =ᶠ[𝓝 x] fun _=>0 := by
      rw [← gram_cut_mass menu test ρ]
      exact packetCutGram_off _ _ _ off
    cases dir with
    | none => exact vanish.eq_of_nhds
    | some w =>
      change fderiv ℝ (packetCutMass menu ρ) x (0,w)=0
      rw [vanish.fderiv_eq]
      simp

def gaussianEscapeOrder (ν:ℝ) (k:ℕ) : ℕ := ⌈(k:ℝ)/ν⌉₊

private theorem gaussianEscapeOrder_spec {ν:ℝ} (pos:0<ν) (k:ℕ) :
    (k:ℝ)≤(gaussianEscapeOrder ν k:ℝ)*ν :=
  (div_le_iff₀ pos).mp (Nat.le_ceil _)

theorem radius_power_gain {ν d:ℝ} (pos:0<ν) (hd:d∈Ioc (0:ℝ) 1) (k:ℕ) :
    d^((gaussianEscapeOrder ν k:ℝ)*ν)≤d^k := by
  rw [← Real.rpow_natCast d k]
  exact Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 (gaussianEscapeOrder_spec pos k)

private theorem cutGram_power_tail_price (ν:ℝ) (hν:0<ν) (menu:GrowingPrimaryMenu J P n)
    (flat:∀y:Model,‖y‖<1→menu.cutoff y=1) (u v:Model) (dir:Option Model) (q:ℕ) :
    ∃C>0,∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,
      ‖packetOffsetDerivative dir (packetCutGram menu u v (d^ν)) (p,y) -
        packetOffsetDerivative dir (menu.fullSlot u v) (p,y)‖ ≤
      d^(q+1)*(C*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
  let H:=fun w:(ℝ×P)×Model=>(menu.mark w.1.2).windowDifference menu.cutoff menu.coordinate
    menu.grade menu.powers u v w.1.1 w.2
  have diff (ρ:ℝ) : (fun x:P×Model=>H ((ρ,x.1),x.2))=packetCutGram menu u v ρ-menu.fullSlot u v := by
    funext x
    simp [H,PolynomialMark.windowDifference,GrowingPrimaryMenu.fullSlot,packetCutGram,PolynomialMark.cutSlot,
      PolynomialMark.chartAmplitude,flat 0 (by simp),mul_sub]
  obtain ⟨B,hB,_,_,reg,bound⟩ := finite_polynomial_growing_tail menu.mark menu.smoothMark menu.cutoff
    menu.compactCutoff menu.smoothCutoff flat menu.coordinate menu.grade menu.powers u v menu.parameters
    menu.compactParameters menu.positive menu.coercive 1 (gaussianEscapeOrder ν (q+1))
  let factor:=1+‖dir.getD 0‖
  have hf : 0<factor := by dsimp [factor]; positivity
  refine ⟨factor*B,mul_pos hf hB,?_⟩
  intro d hd p hp y
  let ρ:=d^ν
  have cost (j:ℕ) (hj:j≤1) : ‖iteratedFDeriv ℝ j H ((ρ,p),y)‖ ≤
      d^(q+1)*(B*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
    have h:=bound (h:=d) (ν:=ν) hd hν.le p hp y j hj
    change ‖iteratedFDeriv ℝ j H ((ρ,p),y)‖ ≤ d^((gaussianEscapeOrder ν (q+1):ℝ)*ν)*_ at h
    exact h.trans (mul_le_mul_of_nonneg_right (radius_power_gain hν hd _) (by positivity))
  have regH : DifferentiableAt ℝ H ((ρ,p),y) := (reg ρ p hp y).differentiableAt (by simp)
  cases dir with
  | none =>
    have e:=congrFun (diff ρ) (p,y)
    have b:=cost 0 (by omega)
    rw [norm_iteratedFDeriv_zero,e] at b
    simpa [factor,packetOffsetDerivative] using b
  | some w =>
    let V:=((0:P×Model→L[ℝ]ℝ).prod (ContinuousLinearMap.fst ℝ P Model)).prod
      (ContinuousLinearMap.snd ℝ P Model)
    have has : HasFDerivAt (fun z:P×Model=>((ρ,z.1),z.2)) V (p,y) :=
      ((hasFDerivAt_const ρ _).prodMk (ContinuousLinearMap.fst ℝ P Model).hasFDerivAt).prodMk
        (ContinuousLinearMap.snd ℝ P Model).hasFDerivAt
    have hcomp := regH.hasFDerivAt.comp (p,y) has
    have dcut := ((packetCutGram_regular menu u v ρ).differentiable (by simp) (p,y)).hasFDerivAt
    have dfull := ((menu.fullSlot_smooth u v).differentiable (by simp) (p,y)).hasFDerivAt
    have df : fderiv ℝ (packetCutGram menu u v ρ-menu.fullSlot u v) (p,y) =
        (fderiv ℝ H ((ρ,p),y)).comp V := by
      rw [← diff ρ]
      exact hcomp.fderiv
    rw [(dcut.sub dfull).fderiv] at df
    have e:=congrArg (fun L:P×Model→L[ℝ]ℝ=>L (0,w)) df
    change fderiv ℝ (packetCutGram menu u v ρ) (p,y) (0,w)-fderiv ℝ (menu.fullSlot u v) (p,y) (0,w)=
      fderiv ℝ H ((ρ,p),y) ((0,0),w) at e
    change ‖fderiv ℝ (packetCutGram menu u v ρ) (p,y) (0,w)-fderiv ℝ (menu.fullSlot u v) (p,y) (0,w)‖≤_
    rw [e]
    have b:=cost 1 le_rfl
    rw [norm_iteratedFDeriv_one] at b
    have nv : ‖(((0:ℝ),(0:P)),w)‖ ≤ 1+‖w‖ := by simp [Prod.norm_def]
    apply ((fderiv ℝ H ((ρ,p),y)).le_opNorm (((0:ℝ),(0:P)),w)).trans
    have m:=mul_le_mul b nv (norm_nonneg _) (by positivity)
    dsimp [factor] at *
    convert m using 1 <;> ring

/-- The error of introducing the growing cutoff is super-algebraic
for each original row and for the actual offset derivative of the
position mass. Its Gaussian is uniform throughout the paid menu. -/
theorem powerCutTranslatedPacketSlot_tail (ν:ℝ) (hν:0<ν) (menu:GrowingPrimaryMenu J P n)
    (flat:∀ y:Model,‖y‖<1→menu.cutoff y=1) (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ) :
    ∃C>0, ∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,
      ‖cutTranslatedPacketSlot menu slot (d^ν) (p,y)-translatedPacketSlot menu slot (p,y)‖ ≤
        d^(q+1)*(C*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
  cases slot with
  | inl uv => exact cutGram_power_tail_price ν hν menu flat uv.1 uv.2 none q
  | inr dir =>
    let w:=nativeSlotBasis n test
    let ξ:=((nativeSlotBasis n).coord test).toContinuousLinearMap
    let B:=positionMassMenu menu ξ
    have one : ξ w=1 := by simp [ξ,w,Module.Basis.coord_apply]
    have mf : B.fullSlot w w=positionMassDensity menu := mass_slot menu ξ w one
    change ∃C>0,∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,
      ‖packetOffsetDerivative dir (packetCutMass menu (d^ν)) (p,y)-
        positionMassRead menu dir (p,y)‖≤_
    have eq : positionMassRead menu dir=packetOffsetDerivative dir (positionMassDensity menu) := by cases dir <;> rfl
    simp_rw [eq,← gram_cut_mass menu test,←mf]
    exact cutGram_power_tail_price ν hν B flat w w dir q

theorem cutTranslatedPacketSlot_tail (menu:GrowingPrimaryMenu J P n)
    (flat:∀ y:Model,‖y‖<1→menu.cutoff y=1) (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ) :
    ∃C>0, ∀d∈Ioc (0:ℝ) 1,∀p∈menu.parameters,∀y:Model,
      ‖cutTranslatedPacketSlot menu slot (Real.sqrt d) (p,y)-translatedPacketSlot menu slot (p,y)‖ ≤
        d^(q+1)*(C*Real.exp (-(menu.dampingFloor/2)*‖y‖^2)) := by
  simpa only [Real.sqrt_eq_rpow] using
    powerCutTranslatedPacketSlot_tail (1/2) (by norm_num) menu flat test slot q

end GrowingCutoffSlots

section FullOffsetRemainder

open Endpoint GaussianPrimary CriticalEmbedding.Convergence MeasureTheory Metric
open scoped NNReal ENNReal

theorem escaping_power_gaussian (ν:ℝ) (pos:0<ν) (k:ℕ) {«λ₀»:ℝ} («hλ»:0<«λ₀»)
    {d:ℝ} (hd:d∈Ioc (0:ℝ) 1) (y:Model) (outer:1≤‖d^ν • y‖) :
    Real.exp (-«λ₀»*‖y‖^2) ≤ d^k *
      (((gaussianEscapeOrder ν k).factorial:ℝ)*Real.exp (1+1/(2*«λ₀»))*Real.exp (-(«λ₀»/2)*‖y‖^2)) := by
  let m:=gaussianEscapeOrder ν k
  have hs : 1≤d^ν*‖y‖:=by
    simpa [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hd.1 ν)] using outer
  have p:=one_le_pow₀ (n:=m) hs
  rw [mul_pow,←Real.rpow_natCast (d^ν) m,←Real.rpow_mul hd.1.le,mul_comm ν (m:ℝ)] at p
  have gain:=radius_power_gain pos hd k
  have on : 1≤d^k*‖y‖^m:=p.trans (mul_le_mul_of_nonneg_right gain (by positivity))
  have hp : ‖y‖^m≤(1+‖y‖)^m:=pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
  calc
    _ ≤ (d^k*‖y‖^m)*Real.exp (-«λ₀»*‖y‖^2):=le_mul_of_one_le_left (Real.exp_pos _).le on
    _ ≤ d^k*((1+‖y‖)^m*Real.exp (-«λ₀»*‖y‖^2)):=by rw [mul_assoc]; gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (absorb_gaussian_power _ «hλ» _ (norm_nonneg _)) (pow_nonneg hd.1.le _)

theorem original_taylor_polynomial_bound {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f:ℝ→Y) (q:ℕ) {d B:ℝ} (hd:d∈Icc (0:ℝ) 1) (hb:0≤B)
    (coeff:∀ j≤q, ‖iteratedDeriv j f 0‖≤B) :
    ‖materialTaylorPolynomial q f d‖ ≤ (q+1:ℕ)*B := by
  unfold materialTaylorPolynomial
  calc
    _ ≤ ∑ j∈Finset.range (q+1), ‖(d^j*(j.factorial:ℝ)⁻¹) • iteratedDeriv j f 0‖ := norm_sum_le _ _
    _ ≤ ∑ _j∈Finset.range (q+1), B := by
      apply Finset.sum_le_sum
      intro j hj
      have h1 : (1:ℝ)≤(j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
      have gain : d^j*(j.factorial:ℝ)⁻¹≤1 :=
        mul_le_one₀ (pow_le_one₀ hd.1 hd.2) (by positivity) (inv_le_one_of_one_le₀ h1)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤d^j*(j.factorial:ℝ)⁻¹)]
      exact (mul_le_mul gain (coeff _ (by have := Finset.mem_range.mp hj; omega))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

variable {Ω L I : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [Fintype I] [Fintype L] {Kθ : Set Ω}
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M→CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I) {t : MeanIntensityField A}

def movingCutAngularSlot (a:I) (E₁:G.Coefficients a t) (slot:(Model×Model)⊕Option Model)
    (d ρ:ℝ) (z y:Model) : ℝ :=
  ∫θ:Kθ,cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot ρ ((θ.val,(d,z-d•y)),y) ∂G.law₀

private theorem angular_power_cut_difference (ν:ℝ) (hν:0<ν) (a:I) (E₁:G.Coefficients a t) (K:Set Model)
    (compact:IsCompact K) (inside:K⊆N.domain) :
    ∃u>0,u≤1 ∧ ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),
    ∃B>0,∀d∈Ioc (0:ℝ) u,∀z y:Model,z-d•y∈K →
      ‖movingCutAngularSlot G a E₁ slot d (d^ν) z y-movingAngularSlot G a E₁ slot z y d‖ ≤
      d^(q+1)*(B*Real.exp (-(E₁.floor.choose/4)*‖y‖^2)) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  obtain ⟨u,hu,one,_,floor⟩ := positive_original_material_tube G a E₁ K compact inside
  let menu := GaussianSourcePlan.angularMenu (G.menu a) E₁.raw E₁.smooth E₁.density E₁.smoothDensity
    (Kθ ×ˢ (Icc (-u) u ×ˢ K)) (G.compactAngle.prod (isCompact_Icc.prod compact))
    (E₁.floor.choose/2) (half_pos E₁.floor.choose_spec.1) (by
      rintro ⟨θ,d,x⟩ ⟨hθ,hd,hx⟩ y
      exact floor θ hθ d (abs_le.mpr hd) x hx y)
  refine ⟨u,hu,one,?_⟩
  intro test slot q
  have old : translatedPacketSlot (originalPositionMenu G a E₁) slot=translatedPacketSlot menu slot := by
    cases slot <;> rfl
  have cut (ρ:ℝ) : cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot ρ=cutTranslatedPacketSlot menu slot ρ := by
    cases slot <;> rfl
  obtain ⟨B,positive,bd⟩ := powerCutTranslatedPacketSlot_tail ν hν menu (G.menu a).plateau test slot q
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
  have h1 := (((cutTranslatedPacketSlot_regular menu test slot (d^ν)).continuous.comp getCont)
    .integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact : Integrable _ G.law₀)
  have h2 := ((reg.continuous.comp getCont).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact :
    Integrable _ G.law₀)
  unfold movingCutAngularSlot movingAngularSlot
  rw [cut,old,← integral_sub h1 h2]
  have p (θ:Kθ) := bd d ⟨hd.1,hd.2.trans one⟩ (θ.val,(d,x))
    ⟨θ.property,⟨by linarith [hd.1],hd.2⟩,hx⟩ y
  have e : menu.dampingFloor/2=E₁.floor.choose/4 := by change E₁.floor.choose/2/2=_; ring
  have b := norm_integral_le_of_norm_le_const (μ:=G.law₀) (ae_of_all _ p)
  rw [e] at b
  apply b.trans
  change _*mass≤_
  have nonneg : 0≤ d^(q+1)*B*Real.exp (-(E₁.floor.choose/4)*‖y‖^2) := by positivity
  nlinarith only [nonneg]

/-- On the full offset space, the moving finite-width physical reading
differs from its width-zero Taylor polynomial by a power times one
integrable Gaussian. Outside the true compact offset support the cut
reading vanishes. In particular no damping hypothesis is imposed on
the raw material at centers outside the collar. -/
theorem power_spatial_full_offset_remainder (ν:ℝ) (hν:0<ν) (small:ν<1) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d, |d|≤η → ∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),
      ∃C>0,Integrable (fun y:Model=>C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutAngularSlot G a E₁ slot d ((d^ν)) z y-
        materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) := by
  obtain ⟨L0,out⟩ := (G.menu a).compactCutoff.exists_bound_of_continuousOn (f:=id) continuous_id.continuousOn
  let L₀:=1+|L0|
  have hL : 1≤L₀ := by dsimp [L₀]; linarith [abs_nonneg L0]
  have hLp : 0<L₀ := zero_lt_one.trans_le hL
  obtain ⟨v,hv,one,buffer,priced⟩:=power_spatial_taylor_on_cutoff G ν small a E₁ c hr hLp inside
  obtain ⟨t₀,ht,_,track⟩:=positive_power_offset_collar c hr hLp ν small
  obtain ⟨u,hu,u1,cut⟩:=angular_power_cut_difference G ν hν a E₁ (closedBall c r) (isCompact_closedBall _ _) inside
  let η:=min v (min u t₀)
  have lowV : η≤v:=min_le_left _ _
  have lowU : η≤u:=(min_le_right _ _).trans (min_le_left _ _)
  have lowT : η≤t₀:=(min_le_right _ _).trans (min_le_right _ _)
  have ηone:=lowV.trans one
  refine ⟨η,lt_min hv (lt_min hu ht),ηone,fun d hd z hz=>buffer d (hd.trans lowV) z hz,?_⟩
  intro test slot q
  obtain ⟨P,hP,_,coeff,inner⟩:=priced test slot q
  obtain ⟨B,hB,cutPrice⟩:=cut test slot q
  let «λ₀»:=E₁.floor.choose/8
  have «hλ» : 0<«λ₀»:=div_pos E₁.floor.choose_spec.1 (by norm_num)
  let H:=((gaussianEscapeOrder ν (q+1)).factorial:ℝ)*Real.exp (1+1/(2*«λ₀»))
  have hH : 0<H:= by dsimp [H]; positivity
  let W:=((q+1:ℕ):ℝ)*P*H
  have hW : 0≤W:= by dsimp [W]; positivity
  let C:=B+P+W
  have hC : 0<C:=by dsimp [C]; linarith
  have half : E₁.floor.choose/16=«λ₀»/2 := by dsimp [«λ₀»]; ring
  refine ⟨C,hC,(integrable_floor_gaussian n (div_pos E₁.floor.choose_spec.1 (by norm_num : 0<(16:ℝ)))).const_mul C,?_⟩
  intro d hd z hz y
  let g:=Real.exp (-(«λ₀»/2)*‖y‖^2)
  have leG (b:ℝ) (hb:«λ₀»/2≤b) : Real.exp (-b*‖y‖^2)≤g := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg hb) (sq_nonneg _)
  have gpos : 0≤g := (Real.exp_pos _).le
  rw [half]
  by_cases hit : ‖(d^ν) • y‖≤L₀
  · have d1 : d∈Ioc (0:ℝ) v := ⟨hd.1,hd.2.trans lowV⟩
    have d2 : d∈Ioc (0:ℝ) u := ⟨hd.1,hd.2.trans lowU⟩
    have hx:=track d ⟨hd.1,hd.2.trans lowT⟩ z hz y hit d ⟨hd.1.le,le_rfl⟩
    have hcut:=cutPrice d d2 z y hx
    have hrec:=inner d d1 z hz y hit
    let pow:=d^(q+1)
    have hp : 0≤pow:=pow_nonneg hd.1.le _
    have cutFee : ‖movingCutAngularSlot G a E₁ slot d ((d^ν)) z y-movingAngularSlot G a E₁ slot z y d‖≤pow*(B*g) :=
      hcut.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (leG _ (by dsimp [«λ₀»]; linarith [E₁.floor.choose_spec.1])) hB.le) hp)
    have fpos : (1:ℝ)≤(q.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos q
    have innerFee : ‖movingAngularSlot G a E₁ slot z y d-materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d‖≤pow*(P*g) := by
      apply hrec.trans
      calc
        _ ≤ (P*Real.exp (-«λ₀»*‖y‖^2))*pow := div_le_self (by positivity) fpos
        _ ≤ (P*g)*pow := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (leG «λ₀» (by linarith)) hP.le) hp
        _ = _ := mul_comm _ _
    have triangle := dist_triangle (movingCutAngularSlot G a E₁ slot d ((d^ν)) z y)
      (movingAngularSlot G a E₁ slot z y d) (materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d)
    simp only [dist_eq_norm] at triangle
    apply triangle.trans
    apply (add_le_add cutFee innerFee).trans
    change pow*(B*g)+pow*(P*g)≤pow*(C*g)
    have fee : B+P≤C := by dsimp [C]; linarith
    calc
      _ = pow*((B+P)*g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fee gpos) hp
  · have esc : L₀<‖(d^ν) • y‖:=lt_of_not_ge hit
    have off : (d^ν) • y∉tsupport (G.menu a).cutoff := by
      intro h
      have b:=out _ h
      change ‖(d^ν) • y‖≤L0 at b
      dsimp [L₀] at esc
      linarith [le_abs_self L0]
    have zero : movingCutAngularSlot G a E₁ slot d ((d^ν)) z y=0 := by
      unfold movingCutAngularSlot
      rw [show (fun θ:Kθ=>cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot ((d^ν))
        ((θ.val,(d,z-d•y)),y))=fun _=>0 by funext θ; exact cutTranslatedPacketSlot_off _ test slot off]
      simp
    rw [zero,zero_sub,norm_neg]
    have poly:=original_taylor_polynomial_bound (movingAngularSlot G a E₁ slot z y) q
      ⟨hd.1.le,hd.2.trans ηone⟩ (mul_nonneg hP.le (Real.exp_pos _).le)
      (fun j hj=>coeff z hz y j (by omega))
    apply poly.trans
    have tail:=escaping_power_gaussian ν hν (q+1) «hλ» ⟨hd.1,hd.2.trans ηone⟩ y (hL.trans esc.le)
    have e:=mul_le_mul_of_nonneg_left tail (show 0≤((q+1:ℕ):ℝ)*P by positivity)
    change _ ≤ d^(q+1)*(C*g)
    calc
      _ ≤ d^(q+1)*(W*g) := by dsimp [W,H,g]; convert e using 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (show W≤C by dsimp [C]; linarith) gpos) (pow_nonneg hd.1.le _)

theorem original_spatial_full_offset_remainder (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d, |d|≤η → ∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀ (test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),
      ∃C>0,Integrable (fun y:Model=>C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) ∧
      ∀ d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),∀y:Model,
      ‖movingCutAngularSlot G a E₁ slot d (Real.sqrt d) z y-
        materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d‖ ≤
        d^(q+1)*(C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)) := by
  simpa only [Real.sqrt_eq_rpow] using
    power_spatial_full_offset_remainder G (1/2) (by norm_num) (by norm_num) a E₁ c hr inside

private theorem movingAngularSlot_derivative_continuous (a:I) (E₁:G.Coefficients a t)
    (test:Fin n) (slot:(Model×Model)⊕Option Model) (z:Model) (j:ℕ) :
    Continuous (fun y:Model=>iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0) := by
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  let menu:=originalPositionMenu G a E₁
  have regular : ContDiff ℝ ∞ (translatedPacketSlot menu slot) := by
    cases slot with
    | inl uv => exact menu.fullSlot_smooth _ _
    | inr v => exact (positionMassRead_price menu (G.menu a).plateau test v 0).1
  let H:=fun w:ℝ×Model=>movingAngularSlot G a E₁ slot z w.2 w.1
  have sf : ContDiff ℝ ∞ H :=
    (angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val _ regular).comp
      (show ContDiff ℝ ∞ (fun w:ℝ×Model=>((w.1,z-w.1•w.2),w.2)) by fun_prop)
  let v:ℝ×Model:=(1,0)
  let ev:=ContinuousMultilinearMap.apply ℝ (fun _:Fin j=>ℝ×Model) ℝ (fun _=>v)
  have eq (y:Model) : iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0 = ev (iteratedFDeriv ℝ j H (0,y)) := by
    have path : movingAngularSlot G a E₁ slot z y=GlobalEmbedding.Offline.lineProfile H (0,y) v := by
      funext s
      change _=H ((0,y)+s•v)
      simp [H,v,Prod.smul_mk]
    rw [path,GlobalEmbedding.Offline.lineProfile_iteratedDeriv sf _ _ _ (by simp) 0]
    simp [ev]
  simp_rw [eq]
  exact ev.continuous.comp (((sf.iteratedFDeriv_right (m:=∞) (i:=j) (by simp)).continuous).comp
    (continuous_const.prodMk continuous_id))

/-- The positive-width continuum spatial integral and every signed
Taylor coefficient use the same original angle law and Lebesgue
offset measure. The single error price works throughout the material
half-ball and before choice of the positive width. -/
theorem power_integrated_spatial_remainder (ν:ℝ) (hν:0<ν) (small:ν<1) (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),
        Integrable (movingCutAngularSlot G a E₁ slot d ((d^ν)) z) ∧
        (∀j≤q,Integrable (fun y:Model=>iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0)) ∧
        ‖(∫y:Model,movingCutAngularSlot G a E₁ slot d ((d^ν)) z y)-
          ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
            ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0)‖ ≤ B*d^(q+1) := by
  classical
  letI := G.law₀_finite
  letI : CompactSpace ↥Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  obtain ⟨η,hη,one,buffer,program⟩:=power_spatial_full_offset_remainder G ν hν small a E₁ c hr inside
  obtain ⟨_,_,_,_,baseJet⟩:=power_spatial_taylor_on_cutoff G ν small a E₁ c hr (by norm_num : 0<(1:ℝ)) inside
  refine ⟨η,hη,one,buffer,?_⟩
  intro test slot q
  obtain ⟨C,hC,intg,err⟩:=program test slot q
  obtain ⟨P,_,intp,jets,_⟩:=baseJet test slot q
  let g:=fun y:Model=>C*Real.exp (-(E₁.floor.choose/16)*‖y‖^2)
  let fee:=∫y:Model,g y
  have positive : 0≤fee:=integral_nonneg (fun y=>mul_nonneg hC.le (Real.exp_pos _).le)
  refine ⟨1+fee,by linarith,?_⟩
  intro d hd z hz
  let slotAt:=movingCutAngularSlot G a E₁ slot d ((d^ν)) z
  let coeff:=fun j (y:Model)=>iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0
  let poly:=fun y:Model=>materialTaylorPolynomial q (movingAngularSlot G a E₁ slot z y) d
  have coefInt (j) (hj:j≤q) : Integrable (coeff j) :=
    intp.mono' (movingAngularSlot_derivative_continuous G a E₁ test slot z j).aestronglyMeasurable
      (.of_forall fun y=>jets z hz y j (by omega))
  have terms (j) (hj:j∈Finset.range (q+1)) :
      Integrable (fun y=> (d^j*(j.factorial:ℝ)⁻¹) • coeff j y) :=
    (coefInt _ (by have := Finset.mem_range.mp hj; omega)).smul _
  have ip : Integrable poly := integrable_finsetSum _ terms
  let cut:=cutTranslatedPacketSlot (originalPositionMenu G a E₁) slot ((d^ν))
  have cts : Continuous slotAt :=
    ((angularIntegral_smooth G.law₀ ((↑):Kθ→Ω) continuous_subtype_val cut
      (cutTranslatedPacketSlot_regular _ test slot _)).continuous).comp
      (show Continuous (fun y:Model=>((d,z-d•y),y)) by fun_prop)
  have errInt : Integrable (fun y=>slotAt y-poly y) :=
    (intg.const_mul (d^(q+1))).mono' (cts.aestronglyMeasurable.sub ip.aestronglyMeasurable)
      (.of_forall (err d hd z hz))
  have icut : Integrable slotAt := by
    convert errInt.add ip using 1
    funext y
    exact (sub_add_cancel (slotAt y) (poly y)).symm
  have integralPoly : (∫y,poly y)=∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*(∫y,coeff j y)) := by
    change (∫y,∑j∈Finset.range (q+1),(d^j*(j.factorial:ℝ)⁻¹) • coeff j y)=_
    rw [integral_finsetSum _ terms]
    apply Finset.sum_congr rfl
    intro j _
    simp [integral_smul,mul_assoc]
  refine ⟨icut,coefInt,?_⟩
  change ‖(∫y,slotAt y)-_‖≤_
  rw [←integralPoly,←integral_sub icut ip]
  calc
    _ ≤ ∫y,‖slotAt y-poly y‖:=norm_integral_le_integral_norm _
    _ ≤ ∫y,d^(q+1)*g y:=integral_mono errInt.norm (intg.const_mul _) (err d hd z hz)
    _ = d^(q+1)*fee:=integral_const_mul _ _
    _ ≤ (1+fee)*d^(q+1):=by nlinarith only [pow_nonneg hd.1.le (q+1)]

theorem original_integrated_spatial_remainder (a:I) (E₁:G.Coefficients a t)
    (c:Model) {r:ℝ} (hr:0<r) (inside:closedBall c r⊆N.domain) :
    ∃η>0,η≤1 ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
    ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),∃B>0,
      ∀d∈Ioc (0:ℝ) η,∀z∈closedBall c (r/2),
        Integrable (movingCutAngularSlot G a E₁ slot d (Real.sqrt d) z) ∧
        (∀j≤q,Integrable (fun y:Model=>iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0)) ∧
        ‖(∫y:Model,movingCutAngularSlot G a E₁ slot d (Real.sqrt d) z y)-
          ∑j∈Finset.range (q+1),d^j*((j.factorial:ℝ)⁻¹*
            ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0)‖ ≤ B*d^(q+1) := by
  simpa only [Real.sqrt_eq_rpow] using
    power_integrated_spatial_remainder G (1/2) (by norm_num) (by norm_num) a E₁ c hr inside

end FullOffsetRemainder

section PhysicalBandGaussianPlans

open Endpoint GaussianPrimary MeasureTheory Metric CriticalEmbedding.Convergence
open scoped ENNReal NNReal

variable {Ω L I : Type*} [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [FiniteDimensional ℝ Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [Fintype I] [Fintype L] {Kθ : Set Ω}
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {index : L}
  {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] {h : ℕ}
  {F : M→CriticalEmbedding.E (criticalDim n)} {σ : ℝ} {N : NormalMeanChart S h F (site.chart index) σ}
  {A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site) (i:=index) A I)

/-- The original tube pays exactly the observation width and the
ratio of that width to the power cutoff. This numerical cap records
both tests, so admission of a fixed amplitude is checkable directly. -/
def powerPlanCap (tube ν:ℝ) : ℝ:=min tube (tube^((1-ν)⁻¹))

theorem powerPlanCap_iff {tube ν d:ℝ} (ht:0<tube) (hd:0<d) (hν:ν<1) :
    d≤powerPlanCap tube ν ↔ d≤tube ∧ d/d^ν≤tube := by
  let t:=1-ν
  have hp:0<t:=sub_pos.mpr hν
  have drel:d^t=d/d^ν:=by rw [show t=1-ν from rfl,Real.rpow_sub hd,Real.rpow_one]
  constructor
  · intro bound
    obtain ⟨one,two⟩:=le_min_iff.mp bound
    have ratio:=Real.rpow_le_rpow hd.le two hp.le
    rw [Real.rpow_inv_rpow ht.le hp.ne',drel] at ratio
    exact ⟨one,ratio⟩
  · rintro ⟨one,ratio⟩
    apply le_min one
    have gain:=Real.rpow_le_rpow (Real.rpow_nonneg hd.le t) (drel.trans_le ratio) (inv_nonneg.mpr hp.le)
    rwa [Real.rpow_rpow_inv hd.le hp.ne'] at gain

/-- Choose the radius of the positive-width positions on a material
tube already purchased for the original family. The mark, angles,
center domain, Jacobian, and tensor transport stay literal data of
that same family. The new cap is bought before using any positions. -/
def powerGaussianPlan (a:I) (ν:ℝ) (small:ν<1) :
    GaussianSourcePlan (G.menu a) site index (G.centers a) (G.offsets a) (fun d:ℝ=>d^ν) := by
  let T:=(G.plan a).tube
  refine {
    tube:=T,cap:=powerPlanCap T.cap ν,positive:=lt_min T.positive
      (Real.rpow_pos_of_pos T.positive _),observeScale:=min_le_left _ _,cutoffScale:=?_ }
  intro d hd
  have positive:=Real.rpow_pos_of_pos hd.1 ν
  refine ⟨positive.ne',?_⟩
  rw [abs_of_nonneg (div_nonneg hd.1.le positive.le)]
  exact ((powerPlanCap_iff T.positive hd.1 small).mp hd.2).2

def powerGaussianFamily (ν:ℝ) (pos:0<ν) (small:ν<1) : SpatialGaussianFamily (site:=site) (i:=index) A I :=
  { G with
    radius:=fun _ d=>d^ν,plan:=fun a=>powerGaussianPlan G a ν small,
    shrink:=fun _=>gaussian_inverseRadius_tendsto
      (show Tendsto (fun d:ℝ=>d) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds) pos }

variable (ν:ℝ) (pos:0<ν) (small:ν<1)
local notation "powered" => powerGaussianFamily G ν pos small
variable (pol:∀a,GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

/-- The original polarization identities are on the center tube and
zero-width mark. They apply directly to the chosen power schedule. -/
def powerGaussianEnergy (a:I) : GaussianSourcePlan.EnergyAgreement ((powered).plan a) ((powered).measureData a) :=
  ⟨(pol a).active,(pol a).leading⟩

/-- Transport the actual chosen primitive extension. This keeps its
buffer, signed density, operator, and every raw coefficient, including
values outside the physical center window used for differentiation. -/
def powerGaussianCoefficients {a:I} {t:MeanIntensityField A} (E₁:G.Coefficients a t) :
    (powered).Coefficients a t where
  buffer:=E₁.buffer
  openBuffer:=E₁.openBuffer
  centers:=E₁.centers
  inside:=E₁.inside
  placed:=E₁.placed
  raw:=E₁.raw
  smooth:=E₁.smooth
  marks:=E₁.marks
  density:=E₁.density
  smoothDensity:=E₁.smoothDensity
  certified:=E₁.certified
  compactCenters:=E₁.compactCenters
  compact:=E₁.compact
  contains:=E₁.contains
  definite:=E₁.definite

theorem powerGaussian_resolved (a:I) :
    ((powered).mother (powerGaussianEnergy G ν pos small pol) a).resolved =
      (G.mother pol a).resolved := rfl

/-- Both tables have the same Taylor *operator* in every grade even
though their true positive-width positions use different cutoffs. -/
theorem powerGaussian_table_operator :
    ((powered).table (powerGaussianEnergy G ν pos small pol)).operator=(G.table pol).operator := by
  funext k t z
  unfold MaterialPrimaryTable.operator
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have same :
      (((powered).table (powerGaussianEnergy G ν pos small pol)).source z i j).toTaylor =
        ((G.table pol).source z i j).toTaylor := rfl
  rw [same]

theorem powerGaussian_position_row {a:I} {t:MeanIntensityField A} (E₁:G.Coefficients a t)
    (slot:(Model×Model)⊕Option Model) (θ:Kθ) (s:ℝ) (x y:Model) :
    translatedPacketSlot (originalPositionMenu powered a (powerGaussianCoefficients G ν pos small E₁))
      slot ((θ.val,(s,x)),y) =
    translatedPacketSlot (originalPositionMenu G a E₁) slot ((θ.val,(s,x)),y) := by
  cases slot <;> rfl

theorem physical_band_radius {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    0<2*P.β/x ∧ 2*P.β/x<1 ∧ ∀ h₀:ℝ,0<h₀ →
      (Real.sqrt (h₀^x))^(2*P.β/x)=h₀^P.β ∧
      Real.sqrt (h₀^x)/(Real.sqrt (h₀^x))^(2*P.β/x)=h₀^(x/2-P.β) := by
  have gap:=P.growing_radius_exponent band
  have hx:0<x:=by linarith only [gap,P.beta_pos]
  refine ⟨div_pos (mul_pos (by norm_num) P.beta_pos) hx,(div_lt_iff₀ hx).mpr (by linarith),?_⟩
  intro h₀ hh
  have radius : (Real.sqrt (h₀^x))^(2*P.β/x)=h₀^P.β := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le,←Real.rpow_mul hh.le]
    congr 1
    field_simp [hx.ne']
    <;> ring
  exact ⟨radius,by rw [radius]; exact P.growing_radius_identity hh⟩

/-- The support of the true power cutoff is contained in the elected
source chart and its physical window at every admitted band width. -/
theorem physical_band_cutoff_fits {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (a:I) {h₀:ℝ} (hh:0<h₀) :
    let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let d₀:{s:ℝ // 0<s}:=⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)⟩
    ∀z∈(Q.plan a).tube.centerWindow, (d₀:ℝ)∈Ioc 0 (Q.plan a).cap →
      let K:=primaryCutoffBody (fun y:Model=>(G.menu a).cutoff ((h₀^P.β)•y)) z d₀
      K⊆(site.chart index).target ∧ (site.chart index).symm '' K⊆site.window index := by
  intro Q d₀ z hz hd K
  have «matches» : (Q.radius a d₀)=h₀^P.β:=((physical_band_radius P band).2.2 h₀ hh).1
  have s:=(Q.plan a).cutoffScale _ hd
  rw [«matches»] at s
  have full : K⊆CenteredGaussianMenu.sourceInterior site index :=
    (Q.plan a).tube.cutoff_body (G.menu a).cutoff subset_union_left z hz d₀ s.1 s.2
  exact ⟨fun v hv=>(interior_subset (full hv)).1,by rintro _ ⟨v,hv,rfl⟩; exact (interior_subset (full hv)).2⟩

/-- The quantity handed to the native growing-material constructor is
exactly the preselected h^β for the given band. The reference family
provides the stationary input, while this plan supplies both actual
positive-width fields, with its own cap and center window. -/
theorem physical_band_growing_material {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} {t:MeanIntensityField A} (E₁:G.Coefficients a t) {h₀:ℝ} (hh:0<h₀) :
    let exponent:=2*P.β/x
    let Q:=powerGaussianFamily G exponent (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let d₀:{s:ℝ // 0<s}:=⟨Real.sqrt (h₀^x),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)⟩
    let r₀:{s:ℝ // 0<s}:=⟨h₀^P.β,Real.rpow_pos_of_pos hh _⟩
    ∀(z:Model) (hd:(d₀:ℝ)∈Ioc 0 (Q.plan a).cap) (hz:z∈(Q.plan a).tube.centerWindow)
      (hbuf:((d₀:ℝ),z)∈E₁.buffer) (θ:Kθ)
      (fit:primaryCutoffBody (fun y:Model=>(G.menu a).cutoff ((r₀:ℝ)•y)) z d₀⊆(site.chart index).target)
      (win:(site.chart index).symm '' primaryCutoffBody (fun y:Model=>(G.menu a).cutoff ((r₀:ℝ)•y)) z d₀⊆site.window index),
      growingPrimary_material (E₁.raw (θ.val,((d₀:ℝ),z))) (G.menu a).cutoff (G.menu a).compactCutoff
        (G.menu a).regularCutoff (G.menu a).coordinate (G.menu a).grade (G.menu a).multi site index
        z d₀ r₀ fit win = (Q.plan a).selected d₀ hd z hz θ := by
  intro exponent Q d₀ r₀ z hd hz hbuf θ fit win
  let E' := powerGaussianCoefficients G exponent (physical_band_radius P band).1
    (physical_band_radius P band).2.1 E₁
  exact Q.growingMaterial_eq_selected E' hd hz hbuf θ r₀
    ((physical_band_radius P band).2.2 h₀ hh).1.symm fit win

/-- Quantitative all-offset remainder at the actual spatial band width.
The cutoff argument is literally h^β in the new family. Its zeroth
material data, hence the Taylor coefficients on the right, are the
original full resolved readings. -/
theorem physical_band_integrated_remainder {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    {a:I} {t:MeanIntensityField A} (E₁:G.Coefficients a t) (c:Model) {r:ℝ} (hr:0<r)
    (inside:closedBall c r⊆N.domain) :
    let ν:=2*P.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1
    let E':=powerGaussianCoefficients G ν (physical_band_radius P band).1 (physical_band_radius P band).2.1 E₁
    ∃η>0,η≤(Q.plan a).cap ∧ (∀d,|d|≤η→∀z∈closedBall c r,(d,z)∈E₁.buffer) ∧
      ∀(test:Fin n) (slot:(Model×Model)⊕Option Model) (q:ℕ),∃B>0,
      ∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→∀z∈closedBall c (r/2),
        let d₀:=Real.sqrt (h₀^x)
        Integrable (movingCutAngularSlot Q a E' slot d₀ (h₀^P.β) z) ∧
        ‖(∫y:Model,movingCutAngularSlot Q a E' slot d₀ (h₀^P.β) z y)-
          ∑j∈Finset.range (q+1),d₀^j*((j.factorial:ℝ)⁻¹*
            ∫y:Model,iteratedDeriv j (movingAngularSlot G a E₁ slot z y) 0)‖
            ≤ B*h₀^(x*(q+1:ℕ)/2) := by
  intro ν Q E'
  have posν:0<ν:=(physical_band_radius P band).1
  have hiν:ν<1:=(physical_band_radius P band).2.1
  obtain ⟨u,hu,_,buffer,priced⟩:=power_integrated_spatial_remainder Q ν posν hiν a E' c hr inside
  let η:=min u (Q.plan a).cap
  refine ⟨η,lt_min hu (Q.plan a).positive,min_le_right _ _,
    fun d hd z hz=>buffer d (hd.trans (min_le_left _ _)) z hz,?_⟩
  intro test slot q
  obtain ⟨B,hB,fee⟩:=priced test slot q
  refine ⟨B,hB,?_⟩
  intro h₀ hh below z hz d₀
  have hd: d₀∈Ioc (0:ℝ) u:=⟨Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _),below.trans (min_le_left _ _)⟩
  obtain ⟨ic,_,bound⟩:=fee d₀ hd z hz
  have «matches» : d₀^ν=h₀^P.β:=((physical_band_radius P band).2.2 h₀ hh).1
  rw [«matches»] at ic bound
  have same (y:Model) : movingAngularSlot Q a E' slot z y=movingAngularSlot G a E₁ slot z y := by
    funext d
    apply integral_congr_ae
    exact .of_forall fun θ=>powerGaussian_position_row G ν posν hiν E₁ slot θ d (z-d•y) y
  simp_rw [same] at bound
  have power : d₀^(q+1)=h₀^(x*(q+1:ℕ)/2) := by
    dsimp [d₀]
    rw [←Real.rpow_natCast _ (q+1),Real.sqrt_eq_rpow,←Real.rpow_mul hh.le,←Real.rpow_mul hh.le]
    congr 1
    ring
  rw [power] at bound
  exact ⟨ic,bound⟩

end PhysicalBandGaussianPlans

section ReachedBandPositions

open Endpoint GaussianPrimary MeasureTheory Metric IsManifold CriticalEmbedding.Convergence
open scoped ENNReal NNReal

variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M→L}
  {tensor : S≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S≃L[ℝ] StrongDual ℝ S} {H : L→Type*}
  {law : ∀ i,H i→∀ k,Measure (NativeMarkSource 96 k)} {body : ∀ i,H i→∀ k,Set (NativeMarkSource 96 k)} {r : ℝ}
  (R : ∀ x:M,OriginalSpatialSiteRoom (h:=h) site (owner x) tensor metric (law (owner x)) (body (owner x)) r x)
  (E₀ : ReachedGaussianPartition R)

/-- A physical band uses its prescribed cutoff h^β and the single
global target history with the previously fixed scalar C. The two
global positions and their Hermitian tensor are those of this band's
actual plan. Its cap and the positivity cap are intersected before
testing the already given physical scale. -/
theorem ReachedGaussianPartition.sharedTargets_band_positions
    (order p:ℕ) (C:ℝ) {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {s:ℝ}
    (band:s=blockExponent stage ∨ s=blockExponent stage+2*P.β) :
    let N:=E₀.equation R
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    let ν:=2*P.β/s
    let Q:=fun i:↥E₀.labels=>powerGaussianFamily (G i) ν (physical_band_radius P band).1
      (physical_band_radius P band).2.1
    (∀i a (z:(N i).domain),z.val∈K i →
      0<(stages 0).intensities R E₀ 0 C i z ((G i).labels z a).1 ((G i).labels z a).2) →
    (∀i,((Q i).table (powerGaussianEnergy (G i) ν (physical_band_radius P band).1
      (physical_band_radius P band).2.1 (E₀.energy R order i))).operator=(E₀.table R order i).operator) ∧
    ∃η>0,η≤1 ∧ (∀ i a, η≤((Q i).plan a).cap) ∧
      ∀ h₀:ℝ,0<h₀→Real.sqrt (h₀^s)≤η →
      ∀ (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (x:(N i).domain),x.val∈K i →
      let d₀:=Real.sqrt (h₀^s)
      let μ₀:=∑k:Fin (p+1),d₀^k.val*(stages k.val).intensities R E₀ k.val C i x
        ((G i).labels x a).1 ((G i).labels x a).2
      let e:=site.chart (owner i.val)
      let plan:=(Q i).plan a
      let V:=plan.family d₀ x.val
      let α:=E₀.amplitude R i
      let pair:=(materialAmplitudePrimary V α ((E₀.amplitude_data R).1 i).1).reweight (fun _=>μ₀)
      0<μ₀ ∧ (Q i).radius a d₀=h₀^P.β ∧ d₀/(Q i).radius a d₀=h₀^(s/2-P.β) ∧
      ∀θ y u v,let z:=x.val+d₀•y
        let m:=((G i).menu a).mark θ (d₀,x.val)
        let c:=m.chartAmplitude ((G i).menu a).cutoff ((G i).menu a).coordinate
          ((G i).menu a).grade ((G i).menu a).multi true
        z∈e.target →
        pair.realPosition θ (e.symm z)=Real.sqrt μ₀ • (α (e.symm z) • V.realPosition θ (e.symm z)) ∧
        pair.imagPosition θ (e.symm z)=Real.sqrt μ₀ • (α (e.symm z) • V.imagPosition θ (e.symm z)) ∧
        pair.chartMean e θ z u v=μ₀*spatialAmplitudeKernel m.frequency
          (c false (h₀^P.β)) (c true (h₀^P.β)) d₀ y (α (e.symm z)) (fderiv ℝ (α∘(e.symm:Model→M)) z) u v := by
  classical
  intro N G stages K ν Q leading
  refine ⟨fun i=>powerGaussian_table_operator (G i) ν (physical_band_radius P band).1
    (physical_band_radius P band).2.1 (E₀.energy R order i),?_⟩
  obtain ⟨u,hu,one,_,density⟩:=E₀.sharedTargets_positive_of_initial R order C leading p
  have small : ∀ᶠ d in 𝓝[>] (0:ℝ),∀i:↥E₀.labels,∀a:Fin (R i.val).packet.count,d<((Q i).plan a).cap :=
    eventually_all.mpr fun i=>eventually_all.mpr fun a=>
      (eventually_lt_nhds ((Q i).plan a).positive).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ d in 𝓝[>] (0:ℝ),0<d := self_mem_nhdsWithin
  obtain ⟨u',hu',prices⟩:=(pos.and small).exists
  let η:=min u u'
  have cap (i:↥E₀.labels) (a:Fin (R i.val).packet.count) : η≤((Q i).plan a).cap :=
    (min_le_right _ _).trans (prices i a).le
  refine ⟨η,lt_min hu hu',(min_le_left _ _).trans one,cap,?_⟩
  intro h₀ hh below i a x hx d₀ μ₀ e plan V α pair
  have dd : 0<d₀:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have paid : d₀∈Ioc (0:ℝ) plan.cap:=⟨dd,below.trans (cap i a)⟩
  have occupied : x.val∈plan.tube.centerWindow:=plan.tube.centers (subset_closure x.property)
  have positive : 0<μ₀:=density d₀ ⟨dd.le,below.trans (min_le_left _ _)⟩ i a x hx
  have «matches»:=(physical_band_radius P band).2.2 h₀ hh
  refine ⟨positive,«matches».1,«matches».2,?_⟩
  intro θ y u v z m c hit
  refine ⟨rfl,rfl,?_⟩
  let masked:=materialAmplitudePrimary V α ((E₀.amplitude_data R).1 i).1
  have law₀:=masked.chartMean_reweight (fun _=>μ₀) (fun _=>positive.le) e θ z
  change pair.chartMean e θ z u v=μ₀*_
  rw [law₀]
  apply congrArg (μ₀*·)
  have native:=materialAmplitudePrimary_gaussian plan α ((E₀.amplitude_data R).1 i).1 paid occupied θ y u v hit
  change masked.chartMean e θ z u v=spatialAmplitudeKernel m.frequency
    (c false ((Q i).radius a d₀)) (c true ((Q i).radius a d₀)) d₀ y (α (e.symm z)) _ u v at native
  rw [show (Q i).radius a d₀=h₀^P.β from «matches».1] at native
  exact native

end ReachedBandPositions

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
