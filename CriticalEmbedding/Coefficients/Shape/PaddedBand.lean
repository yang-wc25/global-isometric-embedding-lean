import CriticalEmbedding.Coefficients.Shape.InitialDemand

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

/-- The powered plan on an admitted physical band integrates to the
four finite-width terms of the original mark with the purchased cutoff.
This identity is on the whole open observation ball. -/
theorem ReachedGaussianTarget.powered_mean_eq_slots (order j:ℕ) (C:ℝ) (i:↥E₀.labels)
    (a:Fin (R i.val).packet.count) {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (test:Fin n) (u v:Model)
    {h:ℝ} (hp:0<h) (bandAdmitted:E₀.admitsBand R order P x h i a) :
    let G:=E₀.gaussian R order i
    let row:=H₁.coefficient R E₀ order j C i a
    let α:=E₀.amplitude R i
    let d:=Real.sqrt (h^x)
    EqOn (bandHermitianMean G P band a row α ((E₀.amplitude_data R).1 i).1 u v d)
      (finiteWidthMaskedSlot G a row (materialChartPart (site.chart (owner i.val)) α) u v d (h^P.β))
      (ball (R i.val).center (E₀.width i.val/2)) := by
  intro G row α d z hz
  let ν:=2*P.β/x
  have ex:=physical_band_radius P band
  let Q:=powerGaussianFamily G ν ex.1 ex.2.1
  let E':=powerGaussianCoefficients G ν ex.1 ex.2.1 row
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  obtain ⟨localCap,planCap⟩:=(E₀.admitsBand_iff R order P band hp i a).mp bandAdmitted
  have slab:=H₁.coefficient_material_slab R E₀ order j C i a ν ex.2.1
  have full:z∈closedBall (R i.val).center (E₀.width i.val):=
    Metric.closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (Metric.ball_subset_closedBall hz)
  have target:=(E₀.equation R i).inside ((E₀.buffer i.val).2 full).1
  have eqn:=materialPlanHermitian_integral Q a E' α ((E₀.amplitude_data R).1 i).1
    test u v (d:=d) ⟨dd,planCap⟩ z target
  have zeroInside:∀y:Model,(Q.radius a d)•y∈tsupport (Q.menu a).cutoff→(d,z-d•y)∈E'.buffer:=by
    intro y cut
    have offset:‖d^ν • y‖≤materialCutoffBound G a:=materialCutoffBound_support G a _ cut
    have centered:=slab.track d ⟨dd,localCap⟩ z (Metric.ball_subset_closedBall hz) y offset d ⟨dd.le,le_rfl⟩
    exact slab.buffer d (by rwa [abs_of_pos dd]) _ centered
  have integrable (k:Fin 4):Integrable (movingCutAngularSlot Q a E' (maskedMomentSlot u v k)
      d (Q.radius a d) z):=
    moving_cut_integrable_at_radius Q a E' test _ z d (d^ν) (Real.rpow_pos_of_pos dd _)
  have radius:Q.radius a d=h^P.β:=(ex.2.2 h hp).1
  change (∫y:Model,∫θ,materialPlanHermitianRead Q a E' α ((E₀.amplitude_data R).1 i).1 u v d z y θ ∂Q.law₀)=_
  rw [eqn zeroInside integrable,radius]
  rfl

private theorem material_weighted_finite_sum {κ:Type*} [Fintype κ] {O:Set Model}
    (opened:IsOpen O) (w:{s:ℝ//0<s}) (J:ℕ) (f:κ→Model→ℝ) (B:κ→ℝ)
    (each:∀i,ContDiffOn ℝ J (f i) O ∧ WeightedJetBound J w O (f i) (B i)) :
    ContDiffOn ℝ J (fun z=>∑i,f i z) O ∧
      WeightedJetBound J w O (fun z=>∑i,f i z) (∑i,B i) := by
  classical
  refine ⟨ContDiffOn.sum (s:=Finset.univ) (fun i _=>(each i).1),
    Finset.sum_nonneg (fun i _=>(each i).2.1),?_⟩
  intro k hk z hz
  rw [iteratedFDeriv_fun_sum_apply (f:=f) (u:=Finset.univ)
    (fun i _ => ((each i).1.contDiffAt (opened.mem_nhds hz)).of_le (by exact_mod_cast hk))]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg w.property.le _)).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=>(each i).2.2 k hk z hz)

/-- The two positive-width positions use one finite Taylor polynomial
per density degree, padded by four terms for the Hermitian slots. The
price depends on a pre-purchased bound for the number of labels. -/
theorem ReachedGaussianPartition.padded_positive_band (order p N J:ℕ) (orderPaid:N+p+5≤J)
    (C:ℝ) (i:↥E₀.labels) (count:ℕ) (counted:(R i.val).packet.count≤count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (u₀ u₁:Fin n) (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (mass joint:ℝ) (mpos:1≤mass) (prices:ℕ→ℝ) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    let c:=(R i.val).center
    let width:=E₀.width i.val
    let O:=(E₀.equation R i).domain
    let V:=ball c (width/2)
    let e:=site.chart (owner i.val)
    let u:=nativeSlotBasis n u₀
    let v:=nativeSlotBasis n u₁
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
    let ν:=2*P.β/x
    let fee:=fun j:Fin (p+1)=>physicalPaddedTaylorPrice N (p-j.val) u v u₀ mask mass (prices j.val)
      joint rate value ν positive (physical_band_radius P band).1
    G.law₀.real univ≤mass → (∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice J w K joint) →
    (∀j≤p,∀a,WeightedJetBound (J-j) w O (fun z=>(w:ℝ)^j •
      (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    ∀h:ℝ,0<h→(∀a,E₀.admitsBand R order P x h i a)→
    let d:=Real.sqrt (h^x)
    (∀a,∀z∈closedBall c width,0≤E₀.actualStrength R order p C i a d z) →
    let physical:=fun z=>∑a,E₀.positiveBandMean R order p C P band i a u v d z
    let padded:=fun z=>∑j:Fin (p+1),d^j.val*∑l∈Finset.range (p-j.val+4+1),d^l*
      chartTensorField e ((stages j.val).contribution R E₀ order j.val l C i).val z u v
    ContDiffOn ℝ N (physical-padded) V ∧ WeightedJetBound N w V (physical-padded)
      ((d/(w:ℝ))^(p+5)*((count:ℝ)*∑j:Fin (p+1),|fee j|)) := by
  classical
  intro G stages c width O V e u v amp mask ν fee lawMass sheetMass gaussian weights h hh admitted d floorAt physical padded
  let β:=materialChartPart e (E₀.amplitude R i)
  let row:=fun (j:Fin (p+1)) (a:Fin (R i.val).packet.count)=>
    (stages j.val).coefficient R E₀ order j.val C i a
  let term:=fun (j:Fin (p+1)) (a:Fin (R i.val).packet.count) (z:Model)=>d^j.val •
    ((finiteWidthMaskedSlot G a (row j a) β u v d (h^P.β)-
      truncatedMaskedSlot G a (row j a) β u v (p-j.val+4) d) z)
  let ratio:=d/(w:ℝ)
  have rn:0≤ratio:=div_nonneg (Real.sqrt_nonneg _) w.property.le
  have each (j:Fin (p+1)) (a:Fin (R i.val).packet.count):
      ContDiffOn ℝ N (term j a) V ∧ WeightedJetBound N w V (term j a) (ratio^(p+5)*|fee j|):=by
    have hj:j.val≤p:=by omega
    have need:N+(p-j.val+5)≤J-j.val:=by omega
    have raw:=weights j.val hj a
    have price:WeightedJetBound (N+(p-j.val+5)) w O (fun z=>(w:ℝ)^j.val •
        (stages j.val).densityRead R E₀ order j.val C i a z) (prices j.val):=
      ⟨raw.1,fun k hk=>raw.2 k (hk.trans need)⟩
    have reduced:∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (N+(p-j.val+5)) w K joint:=by
      intro K sub label size original same l
      have paid:=gaussian K sub label size original same l
      exact ⟨paid.1,fun k hk=>paid.2 k (hk.trans (by omega))⟩
    have body:=(stages j.val).padded_physical_position R E₀ order p j.val hj C i a
      cut P band rate value positive early u₀ u v N w one bumps siteSmall mass (prices j.val) joint
      mpos lawMass (sheetMass a) price reduced h hh (admitted a)
    have major:=mul_le_mul_of_nonneg_left (le_abs_self (fee j)) (pow_nonneg rn (p+5))
    exact ⟨body.1,body.2.1.trans major,fun k hk z hz=>(body.2.2 k hk z hz).trans major⟩
  have eachGrade (j:Fin (p+1)):=material_weighted_finite_sum isOpen_ball w N (term j)
    (fun _=>ratio^(p+5)*|fee j|) (each j)
  have total:=material_weighted_finite_sum isOpen_ball w N (fun j:Fin (p+1)=>fun z=>∑a,term j a z)
    (fun j=>∑_:Fin (R i.val).packet.count,ratio^(p+5)*|fee j|) eachGrade
  have same:EqOn (physical-padded) (fun z=>∑j:Fin (p+1),∑a,term j a z) V:=by
    intro z hz
    have «near»:z∈O:=((E₀.buffer i.val).2 ((Metric.closedBall_subset_closedBall
      (half_le_self (E₀.buffer i.val).1.le)) (Metric.ball_subset_closedBall hz))).1
    have positiveRows (a:Fin (R i.val).packet.count):= (E₀.positiveBandMean_admitted R order p C
      P band i a h hh (admitted a) (floorAt a) z hz u v u₀).2
    have exactRow (j:Fin (p+1)) (a:Fin (R i.val).packet.count):=
      (stages j.val).powered_mean_eq_slots R E₀ order j.val C i a P band u₀ u v hh (admitted a) hz
    have coefficients (j:Fin (p+1)):= (stages j.val).truncated_contribution R E₀ order j.val
      (p-j.val+4) C d i ⟨z,«near»⟩ u₀ u₁
    simp only [Pi.sub_apply,physical,padded,positiveRows]
    rw [Finset.sum_comm]
    simp only [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [←coefficients j,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    change d^j.val*_-d^j.val*_=d^j.val*(_-_)
    rw [exactRow j a,mul_sub]
  have cardBound:(∑j:Fin (p+1),∑_:Fin (R i.val).packet.count,ratio^(p+5)*|fee j|)≤
      ratio^(p+5)*((count:ℝ)*∑j:Fin (p+1),|fee j|):=by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have eqn:(∑j:Fin (p+1),((R i.val).packet.count:ℝ)*(ratio^(p+5)*|fee j|))=
        ratio^(p+5)*(((R i.val).packet.count:ℝ)*∑j:Fin (p+1),|fee j|):=by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [eqn]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast counted)
      (Finset.sum_nonneg (fun j _=>abs_nonneg (fee j)))) (pow_nonneg rn _)
  refine ⟨total.1.congr same,total.2.1.trans cardBound,?_⟩
  intro k hk z hz
  rw [((eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) same).iteratedFDeriv ℝ k).eq_of_nhds]
  exact (total.2.2 k hk z hz).trans cardBound

def materialBasisSlot (u v:Model) : ChartForm Model→L[ℝ]ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (Model→L[ℝ]ℝ) u)

private theorem material_four_above (f:ℕ→ℝ) (q:ℕ) :
    ∑k∈Finset.range (q+4+1),f k =
      (∑k∈Finset.range (q+1),f k)+∑b:Fin 4,f (q+1+b.val) := by
  rw [show q+4+1=q+1+4 by omega,Finset.sum_range_add,Fin.sum_univ_eq_sum_range]

private theorem material_ratio_power (t:ℝ) (hn:0≤t) (ho:t≤1) {a b:ℕ} (h:a≤b) :
    t^b≤t^a := by
  calc
    t^b=t^a*t^(b-a):=by rw [←pow_add,show a+(b-a)=b by omega]
    _≤t^a:=mul_le_of_le_one_right (pow_nonneg hn _) (pow_le_one₀ hn ho)

/-- The first omitted physical Taylor degrees are priced with the same
normalized tensor that supplies the triangular material recursion. -/
private theorem ReachedGaussianTarget.material_above_price (order j l p N:ℕ)
    (above:p+1≤j+l) (C:ℝ) (i:↥E₀.labels) (u v:Model)
    (w:{s:ℝ//0<s}) {d:ℝ} (dn:0≤d) (dw:d≤w) (bound:ℝ)
    (paid:WeightedJetBound N w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^(j+l) • H₁.localPrimary R E₀ order j l C i z) bound) :
    let e:=site.chart (owner i.val)
    let O:=(E₀.equation R i).domain
    let term:=fun z=>d^j*(d^l*chartTensorField e (H₁.contribution R E₀ order j l C i).val z u v)
    ContDiffOn ℝ N term O ∧ WeightedJetBound N w O term
      ((d/(w:ℝ))^(p+1)*(‖materialBasisSlot u v‖*bound)) := by
  intro e O term
  let F:=fun z=>(w:ℝ)^(j+l) • H₁.localPrimary R E₀ order j l C i z
  let ev:=materialBasisSlot u v
  let t:=d/(w:ℝ)
  have nonneg:0≤t:=div_nonneg dn w.property.le
  have small:t≤1:=(div_le_one w.property).2 dw
  have opened:IsOpen O:=(E₀.equation R i).openDomain
  have smooth:ContDiff ℝ ∞ F:=(H₁.localPrimary_regular R E₀ order j l C i).const_smul _
  have read:=weighted_jet_linear_image ev F opened smooth.contDiffOn Subset.rfl w N le_rfl paid
  have S:ContDiff ℝ ∞ (ev ∘ F):=ev.contDiff.comp smooth
  have source:JetBudget N w O O (ev ∘ F) (‖ev‖*bound):=⟨S.contDiffOn.of_le (by simp),read⟩
  have valued:=gain_material_jet opened source (t^(j+l)) (pow_nonneg nonneg _)
  have same:EqOn term (fun z=>t^(j+l)*(ev (F z))) O:=by
    intro z hz
    dsimp only [term]
    rw [H₁.own_tensor_chart R E₀ order j l C i ((E₀.equation R i).inside hz)]
    change d^j*(d^l*_)=t^(j+l)*((w:ℝ)^(j+l)*_)
    rw [←mul_assoc,←pow_add,←mul_assoc,show t^(j+l)*(w:ℝ)^(j+l)=d^(j+l) by
      dsimp only [t]; rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ w.property.ne')]]
  have major:=mul_le_mul_of_nonneg_right (material_ratio_power t nonneg small above) read.1
  refine ⟨valued.1.congr same,valued.2.1.trans major,?_⟩
  intro k hk z hz
  rw [((eventuallyEq_of_mem (opened.mem_nhds hz) same).iteratedFDeriv ℝ k).eq_of_nhds]
  exact (valued.2.2 k hk z hz).trans major

/-- Drop the four degrees used to expand the Hermitian mask. Every removed
coefficient has total width degree above the original truncation. Its
normalized native tensor bound pays the full observation derivative. -/
theorem ReachedGaussianPartition.triangular_positive_band (order p N J:ℕ) (orderPaid:N+p+5≤J)
    (C:ℝ) (i:↥E₀.labels) (count:ℕ) (counted:(R i.val).packet.count≤count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (rate value:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate value)
    (u₀ u₁:Fin n) (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w)
    (siteSmall:(site.scale:ℝ)≤1) (mass joint:ℝ) (mpos:1≤mass) (prices:ℕ→ℝ) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    let c:=(R i.val).center
    let width:=E₀.width i.val
    let O:=(E₀.equation R i).domain
    let V:=ball c (width/2)
    let e:=site.chart (owner i.val)
    let u:=nativeSlotBasis n u₀
    let v:=nativeSlotBasis n u₁
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let mask:=(max 1 (max ‖u‖ ‖v‖))^2*(2^N*amp*amp)
    let ν:=2*P.β/x
    let fee:=fun j:Fin (p+1)=>physicalPaddedTaylorPrice N (p-j.val) u v u₀ mask mass (prices j.val)
      joint rate value ν positive (physical_band_radius P band).1
    let «over»:=fun (j:Fin (p+1)) (b:Fin 4)=>
      ‖materialBasisSlot u v‖*((1+mass*|prices j.val|)*
        nativeMaterialCoefficientPrice n count N (p-j.val+1+b.val) amp mass joint rate value positive)
    G.law₀.real univ≤mass → (∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice J w K joint) →
    (∀j≤p,∀a,WeightedJetBound (J-j) w O (fun z=>(w:ℝ)^j •
      (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    ∀h:ℝ,0<h→(∀a,E₀.admitsBand R order P x h i a)→
    let d:=Real.sqrt (h^x)
    d≤w → (∀a,∀z∈closedBall c width,0≤E₀.actualStrength R order p C i a d z) →
    let physical:=fun z=>∑a,E₀.positiveBandMean R order p C P band i a u v d z
    let low:=fun z=>∑j:Fin (p+1),d^j.val*∑l∈Finset.range (p-j.val+1),d^l*
      chartTensorField e ((stages j.val).contribution R E₀ order j.val l C i).val z u v
    ContDiffOn ℝ N (physical-low) V ∧ WeightedJetBound N w V (physical-low)
      ((d/(w:ℝ))^(p+1)*(((count:ℝ)*∑j:Fin (p+1),|fee j|)+
        ∑j:Fin (p+1),∑b:Fin 4,«over» j b)) := by
  classical
  intro G stages c width O V e u v amp mask ν fee «over» lawMass sheetMass gaussian weights h hh admitted d dw floorAt physical low
  let t:=d/(w:ℝ)
  have dn:0≤d:=Real.sqrt_nonneg _
  have tn:0≤t:=div_nonneg dn w.property.le
  have to₁:t≤1:=(div_le_one w.property).2 dw
  have inO:V⊆O:=fun z hz=>
    ((E₀.buffer i.val).2 (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le)
      (ball_subset_closedBall hz))).1
  let degree:=fun (j:Fin (p+1)) (b:Fin 4)=>p-j.val+1+b.val
  let cf:=fun (j:Fin (p+1)) (l:ℕ) (z:Model)=>
    d^l*chartTensorField e ((stages j.val).contribution R E₀ order j.val l C i).val z u v
  let padded:=fun z=>∑j:Fin (p+1),d^j.val*∑l∈Finset.range (p-j.val+4+1),cf j l z
  let extra:=fun (j:Fin (p+1)) (b:Fin 4) (z:Model)=>d^j.val*cf j (degree j b) z
  let A:=(count:ℝ)*∑j:Fin (p+1),|fee j|
  let B:=∑j:Fin (p+1),∑b:Fin 4,«over» j b
  have starts:=E₀.padded_positive_band R order p N J orderPaid C i count counted cut P band
    rate value positive early u₀ u₁ w one bumps siteSmall mass joint mpos prices lawMass sheetMass
    gaussian weights h hh admitted floorAt
  have An:0≤A:=mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun j _=>abs_nonneg _))
  have reduce:=mul_le_mul_of_nonneg_right (material_ratio_power t tn to₁ (show p+1≤p+5 by omega)) An
  have base:JetBudget N w V V (physical-padded) (t^(p+1)*A):=
    ⟨starts.1,starts.2.1.trans reduce,fun k hk z hz=>(starts.2.2 k hk z hz).trans reduce⟩
  have high (j:Fin (p+1)) (b:Fin 4) :
      JetBudget N w V V (extra j b) (t^(p+1)*«over» j b):=by
    let l:=degree j b
    have hj:j.val≤p:=by omega
    have need:N+l≤J-j.val:=by dsimp only [l,degree]; have hb:=b.isLt; omega
    have absPrice (a:Fin (R i.val).packet.count):
        WeightedJetBound (N+l) w O (fun z=>(w:ℝ)^j.val •
          (stages j.val).densityRead R E₀ order j.val C i a z) |prices j.val|:=by
      have v₀:=weights j.val hj a
      exact ⟨abs_nonneg _,fun k hk z hz=>(v₀.2 k (hk.trans need) z hz).trans (le_abs_self _)⟩
    have read:=fun a=>unscale_material_source (E₀.equation R i).openDomain _
      ((stages j.val).densityRead_spec R E₀ order j.val C i a).1.contDiffOn w j.val _ (absPrice a)
    have grad:∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice (N+l) w K joint:=by
      intro K fits a size field same ix
      have charged:=gaussian K fits a size field same ix
      exact ⟨charged.1,fun k hk=>charged.2 k (hk.trans (by omega))⟩
    have body:=(stages j.val).normalized_native_tensor R E₀ order j.val l C i count counted cut
      rate value positive early N w w le_rfl one bumps siteSmall mass |prices j.val| joint
      mpos (abs_nonneg _) lawMass sheetMass read grad
    have above:p+1≤j.val+l:=by dsimp only [l,degree]; omega
    have use:=(stages j.val).material_above_price R E₀ order j.val l p N above C i u v w dn dw _ body
    exact ⟨use.1.mono inO,use.2.1,fun k hk z hz=>use.2.2 k hk _ (inO hz)⟩
  have inner (j:Fin (p+1)):=material_weighted_finite_sum isOpen_ball w N (extra j)
    (fun b=>t^(p+1)*«over» j b) (high j)
  let tail:=fun z=>∑j:Fin (p+1),∑b:Fin 4,extra j b z
  have tailPrice:JetBudget N w V V tail (t^(p+1)*B):=by
    have sum:=material_weighted_finite_sum isOpen_ball w N
      (fun j:Fin (p+1)=>fun z=>∑b:Fin 4,extra j b z)
      (fun j=>∑b:Fin 4,t^(p+1)*«over» j b) inner
    simpa only [tail,B,Finset.mul_sum] using sum
  have arith (z:Model):padded z=low z+tail z:=by
    simp only [padded,low,tail,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [material_four_above (fun l=>cf j l z) (p-j.val),mul_add]
    congr 1
    exact Finset.mul_sum _ _ _
  let f:Fin 2→Model→ℝ:=![physical-padded,tail]
  let cost:Fin 2→ℝ:=![t^(p+1)*A,t^(p+1)*B]
  have each (b:Fin 2):JetBudget N w V V (f b) (cost b):=by
    fin_cases b
    · exact base
    · exact tailPrice
  have both:=material_weighted_finite_sum isOpen_ball w N f cost each
  have field:(fun z=>∑b:Fin 2,f b z)=physical-low:=by
    funext z
    change (∑b:Fin 2,(![physical-padded,tail] b) z)=physical z-low z
    simp [Fin.sum_univ_succ,Pi.sub_apply]
    rw [arith z]
    ring
  have sumCost:(∑b:Fin 2,cost b)=t^(p+1)*(A+B):=by simp [cost,Fin.sum_univ_succ,mul_add]
  rw [field,sumCost] at both
  exact both

/-- On the actual positive-width plan the two real position germs use the
same Gaussian phase and physical cutoff. The material mask is evaluated
at the observation point, and the positive intensity is evaluated at the
translated packet center. The formula also identifies the whole
Hermitian tensor there, including both derivatives of the material mask. -/
theorem ReachedGaussianPartition.positive_powered_positions_at_offset
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hp:0<h)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a) :
    let G:=E₀.gaussian R order i
    let Q:=powerGaussianFamily G (2*par.β/x) (physical_band_radius par band).1
      (physical_band_radius par band).2.1
    let d:=Real.sqrt (h^x)
    let e:=site.chart (owner i.val)
    let α:=E₀.amplitude R i
    let smooth:=((E₀.amplitude_data R).1 i).1
    let strength:=E₀.actualStrength R order p C i a d
    (∀z:(E₀.equation R i).domain,(1/2:ℝ)≤∑k:Fin (p+1),
      d^k.val*(E₀.sharedTargets R order C k.val).intensities R E₀ k.val C i z
        (G.labels z a).1 (G.labels z a).2) →
    ∀z∈ball (R i.val).center (E₀.width i.val/2),
    ∀y:Model,(h^par.β)•y∈tsupport (Q.menu a).cutoff →
      let c:=z-d•y
      let V:=(Q.plan a).family d c
      let pair:=(materialAmplitudePrimary V α smooth).reweight (fun _=>max 0 (strength c))
      (1/2:ℝ)≤strength c ∧ ∀θ:(R i.val).packet.commonBody,
        let m:=(Q.menu a).mark θ (d,c)
        let A:=m.chartAmplitude (Q.menu a).cutoff (Q.menu a).coordinate
          (Q.menu a).grade (Q.menu a).multi true
        let ar:=A false (h^par.β)
        let ai:=A true (h^par.β)
        let re:=fun q=>Real.sqrt (strength c) • (α (e.symm q) • realPosition m.frequency ar ai c d q)
        let im:=fun q=>Real.sqrt (strength c) • (α (e.symm q) • imagPosition m.frequency ar ai c d q)
        (pair.realPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 z] re ∧
        (pair.imagPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 z] im ∧
        (∀k:ℕ,iteratedFDeriv ℝ k (pair.realPosition θ ∘ (e.symm:Model→M)) z=iteratedFDeriv ℝ k re z ∧
          iteratedFDeriv ℝ k (pair.imagPosition θ ∘ (e.symm:Model→M)) z=iteratedFDeriv ℝ k im z) ∧
        ∀u v:Model,pair.chartMean e θ z u v=strength c*spatialAmplitudeKernel m.frequency ar ai
          d y (α (e.symm z)) (fderiv ℝ (α ∘ (e.symm:Model→M)) z) u v := by
  classical
  intro G Q d e α smooth strength floor z hz y hit c V pair
  let K:=closedBall (R i.val).center (E₀.width i.val)
  have inside:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have zIn:z∈(E₀.equation R i).domain:=inside (closedBall_subset_closedBall
    (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz))
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have radius:Q.radius a d=h^par.β:=((physical_band_radius par band).2.2 h hp).1
  have occupied:Q.radius a d • y∈tsupport (Q.menu a).cutoff:=by rwa [radius]
  obtain ⟨track,nativeCap⟩:=(E₀.admitsBand_iff R order par band hp i a).mp admitted
  have trackData:=(E₀.sharedTargets R order C 0).coefficient_material_slab R E₀ order 0 C i a
    (2*par.β/x) (physical_band_radius par band).2.1
  have offset:‖d^(2*par.β/x) • y‖≤materialCutoffBound G a:=materialCutoffBound_support G a _ occupied
  have hc:c∈K:=trackData.track d ⟨dd,track⟩ z (ball_subset_closedBall hz) y offset d ⟨dd.le,le_rfl⟩
  have cIn:c∈(E₀.equation R i).domain:=inside hc
  have floorAt:(1/2:ℝ)≤strength c:=by
    change _≤E₀.actualStrength R order p C i a d (⟨c,cIn⟩:(E₀.equation R i).domain).val
    rw [E₀.actualStrength_eq]
    exact floor ⟨c,cIn⟩
  have nn:0≤strength c:=(by norm_num : (0:ℝ)≤1/2).trans floorAt
  have cWindow:c∈(Q.plan a).tube.centerWindow:=(Q.plan a).tube.centers (subset_closure cIn)
  have evaluated:c+d•y=z:=sub_add_cancel _ _
  have target:c+d•y∈e.target:=by
    rw [evaluated]
    exact (E₀.equation R i).inside zIn
  refine ⟨floorAt,?_⟩
  intro θ m A ar ai re im
  obtain ⟨hr,hi⟩:=(Q.plan a).family_chart_germs ⟨dd,nativeCap⟩ cWindow θ target
  change (V.realPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 (c+d•y)]
    realPosition m.frequency (A false (Q.radius a d)) (A true (Q.radius a d)) c d at hr
  change (V.imagPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 (c+d•y)]
    imagPosition m.frequency (A false (Q.radius a d)) (A true (Q.radius a d)) c d at hi
  rw [evaluated,radius] at hr hi
  have realNear:(pair.realPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 z] re:=by
    filter_upwards [hr] with q hq
    change Real.sqrt (max 0 (strength c)) • (α (e.symm q) • V.realPosition θ (e.symm q))=_
    rw [max_eq_right nn]
    exact congrArg (fun ξ:CriticalEmbedding.E (criticalDim n)=>Real.sqrt (strength c) • (α (e.symm q) • ξ)) hq
  have imagNear:(pair.imagPosition θ ∘ (e.symm:Model→M))=ᶠ[𝓝 z] im:=by
    filter_upwards [hi] with q hq
    change Real.sqrt (max 0 (strength c)) • (α (e.symm q) • V.imagPosition θ (e.symm q))=_
    rw [max_eq_right nn]
    exact congrArg (fun ξ:CriticalEmbedding.E (criticalDim n)=>Real.sqrt (strength c) • (α (e.symm q) • ξ)) hq
  refine ⟨realNear,imagNear,fun k=>⟨(realNear.iteratedFDeriv ℝ k).eq_of_nhds,
    (imagNear.iteratedFDeriv ℝ k).eq_of_nhds⟩,?_⟩
  intro u v
  have metricAt:=materialAmplitudePrimary_gaussian (Q.plan a) α smooth ⟨dd,nativeCap⟩ cWindow θ y u v target
  change (materialAmplitudePrimary V α smooth).chartMean e θ (c+d•y) u v=spatialAmplitudeKernel
    m.frequency (A false (Q.radius a d)) (A true (Q.radius a d)) d y
    (α (e.symm (c+d•y))) (fderiv ℝ (α ∘ (e.symm:Model→M)) (c+d•y)) u v at metricAt
  rw [evaluated,radius] at metricAt
  have rescale:=(materialAmplitudePrimary V α smooth).chartMean_reweight
    (fun _=>max 0 (strength c)) (fun _=>le_max_left _ _) e θ z
  change ((materialAmplitudePrimary V α smooth).reweight _).chartMean e θ z u v=_
  rw [rescale]
  change max 0 (strength c)*(materialAmplitudePrimary V α smooth).chartMean e θ z u v=_
  rw [max_eq_right nn,metricAt]


/-- A center outside the purchased closed ball contributes zero on the inner
observation ball.  This assertion uses the cutoff of the powered mother. -/
theorem ReachedGaussianPartition.powered_center_off (order p:ℕ) (C:ℝ)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hh:0<h₀)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (test:Fin n) (bandAdmitted:E₀.admitsBand R order par x h₀ i a) :
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let d:=Real.sqrt (h₀^x)
    ∀c∉closedBall (R i.val).center (E₀.width i.val),
    ∀z∈ball (R i.val).center (E₀.width i.val/2),∀θ:(R i.val).packet.commonBody,∀u v:Model,
      reachedPositiveHermitianRead Q a unit (E₀.actualStrength R order p C i a d)
        (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 u v d z (d⁻¹ • (z-c)) θ=0 := by
  intro G ν Q unit d c outside z hz θ u v
  have hd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  let y:=d⁻¹ • (z-c)
  have center:z-d•y=c:=by dsimp only [y]; rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]; abel
  obtain ⟨track,cap⟩:=(E₀.admitsBand_iff R order par band hh i a).mp bandAdmitted
  have allowed:=physical_band_radius par band
  have slab:=(E₀.sharedTargets R order C 0).coefficient_material_slab R E₀ order 0 C i a ν allowed.2.1
  have off:(Q.radius a d)•y∉tsupport (Q.menu a).cutoff:=by
    intro occupied
    have size:‖d^ν • y‖≤materialCutoffBound G a:=materialCutoffBound_support G a _ occupied
    have hc:=slab.track d ⟨hd,track⟩ z (ball_subset_closedBall hz) y size d ⟨hd.le,le_rfl⟩
    exact outside (center ▸ hc)
  have valid:z∈(E₀.equation R i).domain:=((E₀.buffer i.val).2.trans inter_subset_left)
    (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall hz))
  rw [reachedPositiveHermitianRead_scale,materialPlanHermitianRead_off Q a unit _ _ test u v
    ⟨hd,cap⟩ z y ((E₀.equation R i).inside valid) off θ,mul_zero]

/-- A specified spatial mesh and the admitted positive-width source give
one finite list of global complex positions.  The spatial Jacobian, the
original density of the sheet, and its actual truncated intensity enter
once in the square of each position amplitude.  All sites and labels
share the same positive Haar quadrature for every observer and derivative. -/
theorem ReachedGaussianPartition.powered_lattice_primary_atoms
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hh:0<h₀)
    (i:↥E₀.labels) (bandAdmitted:∀a,E₀.admitsBand R order par x h₀ i a)
    (mesh:{r₀:ℝ//0<r₀}) (m observers:ℕ) (ob:Fin observers→OpenPartialHomeomorph M Model)
    (atlas:∀b,ob b∈maximalAtlas IM ∞ M) (W:Fin observers→Set Model)
    (compact:∀b,IsCompact (W b)) (inside:∀b,W b⊆(ob b).target) :
    let G:=E₀.gaussian R order i
    let packet:=(R i.val).packet
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=fun a=>powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let d:=Real.sqrt (h₀^x)
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let grid:=physicalLatticeSites K (isCompact_closedBall _ _) mesh
    let layout:=Fin packet.count × ↥grid
    let names:Fin (Fintype.card layout)≃layout:=(Fintype.equivFin layout).symm
    let slot:=fun l=>(names l).1
    let point:=fun l=>physicalLatticeSite mesh.val (names l).2.val
    let jac:=(mesh.val/d)^n
    let strength:=fun a=>E₀.actualStrength R order p C i a d
    let gain:=fun l=>jac*(packet.density (slot l):ℝ)*strength (slot l) (point l)
    let α:=E₀.amplitude R i
    let smooth:=((E₀.amplitude_data R).1 i).1
    let prim:=fun l=>(materialAmplitudePrimary ((Q.plan (slot l)).family d (point l)) α smooth).reweight
      (fun _=>gain l)
    (∀a c,c∈K→(1/2:ℝ)≤strength a c) →
    (∀l,0<gain l) ∧
    (∀l (θ:packet.commonBody) z u v,(prim l).chartMean (site.chart (owner i.val)) θ z u v=
      jac*reachedPositiveHermitianRead Q (slot l) (unit (slot l)) (strength (slot l)) α smooth
        u v d z (d⁻¹ • (z-point l)) θ) ∧
    ∃ A:GlobalPrimaryObservations (Fin (Fintype.card layout)) (Fin observers) packet.commonBody n M m,
      A.primary=prim ∧ A.chart=ob ∧ A.window=W ∧
      ∀vmax ε:ℝ,0≤vmax→0<ε→∃atoms:OriginalAngularAtoms Q.law₀,
      (∀j,0<Real.sqrt (atoms.weight j)) ∧
      (∑j,(Real.sqrt (atoms.weight j))^2=Q.law₀.real univ) ∧
      (∀b z,z∈W b→∀k≤m,∀v:ℝ,0≤v→v≤vmax→
        v^k*‖iteratedFDeriv ℝ k (fun z'=>∑l:Fin (Fintype.card layout),
          (atoms.diagonal (prim l) (ob b)-A.continuum Q.law₀ l b) z') z‖<ε) ∧
      ∀ l (wave:Fin atoms.count→ℝ) (carrier:WeightCarrierTable (atoms.weightField (prim l) wave)),
        ∀b z u v,(∑j:Fin (atoms.weightField (prim l) wave).count,
          fourierHermitianPair (weightFourierVelocity (atoms.weightField (prim l) wave) carrier.phase
            (ob b) (some j) z u) (weightFourierVelocity (atoms.weightField (prim l) wave) carrier.phase
            (ob b) (some j) z v))=atoms.diagonal (prim l) (ob b) z u v := by
  classical
  intro G packet ν Q unit d K grid layout names slot point jac strength gain α smooth prim floor
  let e:=site.chart (owner i.val)
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have jacPos:0<jac:=pow_pos (div_pos mesh.property dd) _
  have hit(l):point l∈K:=(mem_physicalLatticeSites K (isCompact_closedBall _ _) mesh _).mp (names l).2.property
  have dom(l):point l∈(E₀.equation R i).domain:=((E₀.buffer i.val).2.trans inter_subset_left) (hit l)
  have positive(l):0<strength (slot l) (point l):=
    (by norm_num : (0:ℝ)<1/2).trans_le (floor _ _ (hit l))
  have gp(l):0<gain l:=mul_pos (mul_pos jacPos
    (packet.density_strict (R i.val).haar (R i.val).compact (slot l))) (positive l)
  have buf(l):(d,point l)∈(unit (slot l)).buffer:=by
    change (d,point l)∈(E₀.unitPacket R order i (slot l)).buffer
    rw [(E₀.unitPacket_cylinder R order i (slot l)).1]
    exact dom l
  refine ⟨gp,?_,?_⟩
  · intro l θ z u v
    let a:=slot l
    let c:=point l
    let base:=materialAmplitudePrimary ((Q.plan a).family d c) α smooth
    have back:z-d•(d⁻¹ • (z-c))=c:=by rw [smul_smul,mul_inv_cancel₀ dd.ne',one_smul]; abel
    let level:=E₀.sharedTargets R order C 0
    let row:=level.coefficient R E₀ order 0 C i a
    have thick:c∈row.compactCenters:=interior_subset
      ((level.thick R E₀ order 0 C i a) (subset_closure (dom l)))
    have raw:=(level.coefficient_original_parameters R E₀ order 0 C i a).1 θ c thick d
    have wt:((unit a).raw (θ.val,(d,c))).weight=1:=congrArg PolynomialMark.weight raw.eq_of_nhds
    have mw:((Q.menu a).mark θ (d,c)).weight=1:=
      (congrArg PolynomialMark.weight ((unit a).marks (d,c) (buf l) θ)).symm.trans wt
    have dens:(unit a).density (θ.val,(d,c))=(packet.density a:ℝ):=by
      change (E₀.unitPacket R order i a).density _=_
      rw [(E₀.unitPacket_cylinder R order i a).2]
    have lhs:=base.chartMean_reweight (fun _=>gain l) (fun _=>(gp l).le) e θ z
    have rhs:=base.chartMean_reweight (fun _=>max 0 (strength a c)) (fun _=>le_max_left _ _) e θ z
    change (base.reweight (fun _=>gain l)).chartMean e θ z u v=_
    have actual:reachedPositiveHermitianRead Q a (unit a) (strength a) α smooth u v d z
          (d⁻¹ • (z-c)) θ=(packet.density a:ℝ)*(max 0 (strength a c)*base.chartMean e θ z u v):=by
      unfold reachedPositiveHermitianRead
      rw [back,mw,dens,mul_one]
      change (packet.density a:ℝ)*(base.reweight _).chartMean e θ z u v=_
      rw [rhs] <;> rfl
    rw [lhs,actual]
    change gain l*base.chartMean e θ z u v=jac*((packet.density a:ℝ)*
      (max 0 (strength a c)*base.chartMean e θ z u v))
    rw [max_eq_right (positive l).le]
    dsimp only [gain,a,c]
    ring
  · have joint (l:Fin (Fintype.card layout)) (b:Fin observers) (k:ℕ) :
        ContinuousOn (fun p:Model×packet.commonBody=>iteratedFDeriv ℝ k ((prim l).chartMean (ob b) p.2) p.1)
          ((ob b).target ×ˢ univ):=by
      let a:=slot l
      let row:=unit a
      let insert:=fun θ : ((j:Fin packet.count)→NativeMarkSource 96 (packet.arity j))=>(θ,(d,point l))
      have si:ContDiff ℝ ∞ insert:=contDiff_id.prodMk contDiff_const
      have mark:PolynomialMarkSmooth (row.raw ∘ insert):=
        ⟨row.smooth.width.comp si,row.smooth.weight.comp si,row.smooth.frequency.comp si,
          row.smooth.damping.comp si,row.smooth.chirp.comp si,
          fun j=>(row.smooth.realCoeff j).comp si,fun j=>(row.smooth.imagCoeff j).comp si⟩
      have foot:tsupport α⊆e.source:=by
        rw [show tsupport α=tsupport (E₀.part i : M→ℝ) from ((E₀.amplitude_data R).1 i).2.2.1]
        exact (E₀.subordinate i).trans inter_subset_left
      have cap:=((E₀.admitsBand_iff R order par band hh i a).mp (bandAdmitted a)).2
      exact gaussian_amplitude_observer_jets (Q.plan a) ⟨dd,cap⟩ (row.placed _ (buf l))
        (row.raw ∘ insert) mark (row.marks _ (buf l)) α smooth foot (gain l) (ob b) (atlas b) k
    let A:=finiteRoomObservations prim ob atlas W compact inside m joint
    letI : CompactSpace packet.commonBody:=isCompact_iff_compactSpace.mp Q.compactAngle
    letI := Q.law₀_finite
    refine ⟨A,rfl,rfl,rfl,?_⟩
    intro vmax ε hv hε
    let count:=Fintype.card layout
    let tol:=ε/(count+1:ℝ)
    have countPos:0<(count+1:ℝ):=by positivity
    have ht:0<tol:=div_pos hε countPos
    obtain ⟨atoms,amp,mass,errs,diag⟩:=exists_positive_global_primary_weight A Q.law₀ vmax tol hv ht
    refine ⟨atoms,amp,mass,?_,diag⟩
    intro b z hz k hk v hv₀ hv₁
    let err:=fun l:Fin count=>atoms.diagonal (prim l) (ob b)-A.continuum Q.law₀ l b
    have reg(l:Fin count):ContDiffAt ℝ k (err l) z:=by
      have rg:ContDiffOn ℝ m (A.continuum Q.law₀ l b) (ob b).target:=
        (A.family.atInput l b).mean_regular Q.law₀
      have localJet:ContDiffAt ℝ k (atoms.diagonal (prim l) (ob b)) z:=
        ((atoms.diagonal_smooth (prim l) (ob b) (atlas b)).of_le (by simp)).contDiffAt
          ((ob b).open_target.mem_nhds (inside b hz))
      exact localJet.sub ((rg.of_le (by exact_mod_cast hk)).contDiffAt
        ((ob b).open_target.mem_nhds (inside b hz)))
    change v^k*‖iteratedFDeriv ℝ k (fun z'=>∑l:Fin count,err l z') z‖<ε
    rw [iteratedFDeriv_fun_sum_apply (fun l _=>reg l)]
    calc
      _≤∑l:Fin count,v^k*‖iteratedFDeriv ℝ k (err l) z‖:=by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hv₀ k)
      _≤∑_:Fin count,tol:=Finset.sum_le_sum fun l _=>(errs l b z hz k hk v hv₀ hv₁).le
      _=(count:ℝ)*tol:=by simp [nsmul_eq_mul]
      _<(count+1:ℝ)*tol:=mul_lt_mul_of_pos_right (lt_add_one _) ht
      _=ε:=by dsimp [tol]; field_simp [countPos.ne']



section PoweredLatticePacket

variable {I₁:Type*} [Fintype I₁] {angle:I₁→Type*} [∀i,MeasurableSpace (angle i)]
  {law₁:∀i,Measure (angle i)} {points:I₁→ℕ}

/-- Index the real and imaginary positions of every occupied chart, spatial
site, sheet and positive angular atom in one physical weight. -/
def originalLatticeWeight
    (atoms:∀i,OriginalAngularAtoms (law₁ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (angle i) n M)
    (wave:(Σi:I₁,Fin (points i) × Fin (atoms i).count)→ℝ) : QuarticWeight n M :=
  let layout:=Σi:I₁,Fin (points i) × Fin (atoms i).count
  let enum:Fin (Fintype.card layout)≃layout:=(Fintype.equivFin layout).symm
  let choose:=fun j:layout=>(atoms j.1).positions (prim j.1 j.2.1)
  ⟨Fintype.card layout,0,fun j=>(choose (enum j)).realPosition (enum j).2.2,
    fun j=>(choose (enum j)).imagPosition (enum j).2.2,contMDiff_const,
    fun j=>(choose (enum j)).realSmooth (enum j).2.2,fun j=>wave (enum j)⟩

theorem originalLatticeWeight_hermitian
    (atoms:∀i,OriginalAngularAtoms (law₁ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (angle i) n M)
    (wave:(Σi:I₁,Fin (points i) × Fin (atoms i).count)→ℝ)
    (carrier:WeightCarrierTable (originalLatticeWeight atoms prim wave))
    (e:OpenPartialHomeomorph M Model) (z u v:Model) :
    let weight:=originalLatticeWeight atoms prim wave
    (∑j:Fin weight.count,fourierHermitianPair
      (weightFourierVelocity weight carrier.phase e (some j) z u)
      (weightFourierVelocity weight carrier.phase e (some j) z v))=
      ∑i:I₁,∑l:Fin (points i),(atoms i).diagonal (prim i l) e z u v:=by
  classical
  intro weight
  let layout:=Σi:I₁,Fin (points i) × Fin (atoms i).count
  let enum:Fin (Fintype.card layout)≃layout:=(Fintype.equivFin layout).symm
  let ground:=fun j:layout=>((atoms j.1).positions (prim j.1 j.2.1)).chartMean e j.2.2 z u v
  calc
    _=∑j:Fin (Fintype.card layout),ground (enum j):=by
      apply Finset.sum_congr rfl
      intro j _
      exact hermitianPair_demodulated (carrier.phase j z) (carrier.unit j z)
        (weightChartVelocity e (weight.realField j) z u) (weightChartVelocity e (weight.imagField j) z u)
        (weightChartVelocity e (weight.realField j) z v) (weightChartVelocity e (weight.imagField j) z v)
    _=∑j:layout,ground j:=enum.sum_comp ground
    _=∑i:I₁,∑l:Fin (points i),(atoms i).diagonal (prim i l) e z u v:=by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type]
      simp only [ground,OriginalAngularAtoms.diagonal,ContinuousLinearMap.sum_apply]

/-- Flatten a positive angular rule separately at every original sheet and lattice site.
The singleton primary in the existing weight constructor only carries its stored site. -/
def originalSiteLatticeWeight
    (atoms:∀i,Fin (points i)→OriginalAngularAtoms (law₁ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (angle i) n M)
    (waves:(Σ j:(Σi:I₁,Fin (points i)),Fin (atoms j.1 j.2).count)→ℝ) : QuarticWeight n M :=
  originalLatticeWeight (I₁:=Σi:I₁,Fin (points i)) (angle:=fun j=>angle j.1)
      (law₁:=fun j=>law₁ j.1) (points:=fun _=>1)
    (fun j=>atoms j.1 j.2) (fun j _=>prim j.1 j.2) (fun a=>waves ⟨a.1,a.2.2⟩)

/-- The Hermitian diagonal of the single flat Fourier register is the original nested sum,
also when neighboring sites chose different nodes or masses. -/
theorem originalSiteLatticeWeight_hermitian
    (atoms:∀i,Fin (points i)→OriginalAngularAtoms (law₁ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (angle i) n M)
    (waves:(Σj:(Σi:I₁,Fin (points i)),Fin (atoms j.1 j.2).count)→ℝ)
    (carrier:WeightCarrierTable (originalSiteLatticeWeight atoms prim waves))
    (e:OpenPartialHomeomorph M Model) (z u v:Model) :
    let weight:=originalSiteLatticeWeight atoms prim waves
    (∑a:Fin weight.count,fourierHermitianPair
      (weightFourierVelocity weight carrier.phase e (some a) z u)
      (weightFourierVelocity weight carrier.phase e (some a) z v))=
      ∑i:I₁,∑l:Fin (points i),(atoms i l).diagonal (prim i l) e z u v:=by
  classical
  simpa only [Fintype.sum_sigma,Fin.sum_univ_one] using
    originalLatticeWeight_hermitian (I₁:=Σi:I₁,Fin (points i)) (angle:=fun j=>angle j.1)
      (law₁:=fun j=>law₁ j.1) (points:=fun _=>1)
      (fun j=>atoms j.1 j.2) (fun j _=>prim j.1 j.2) (fun a=>waves ⟨a.1,a.2.2⟩) carrier e z u v

private theorem lattice_singleton_positions (q:ℕ) (field:GlobalSamplingPrimary (Fin q) n M) :
    (fixedLabelCells q).positions (primaryAtomicLaw (fun _:Fin q=>(1:ℝ))) id field=field:=by
  have one:(fixedLabelCells q).weight (primaryAtomicLaw (fun _:Fin q=>(1:ℝ)))=(fun _=>1):=
    funext fun j=>primaryAtomicLaw_cell_weight (fun _:Fin q=>(1:ℝ)) (fun _=>zero_le_one) j
  cases field with
  | mk re im sre sim =>
    simp only [MeanSamplingCells.positions,GlobalSamplingPrimary.select,GlobalSamplingPrimary.reweight,
      one,id_eq,Real.sqrt_one,one_smul]

/-- The once-weighted positions have an exact countable-register description.
Rolling them into singleton labels leaves both components and every wavelength
unchanged, including when some of the selected angles coincide. -/
theorem originalLatticeWeight_registered_zero
    (atoms:∀i,OriginalAngularAtoms (law₁ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (angle i) n M)
    (waves:(Σi:I₁,Fin (points i) × Fin (atoms i).count)→ℝ)
    (phase:(ℕ⊕ℕ)→Model→ℝ) («λ₀»:(ℕ⊕ℕ)→ℝ)
    (e:OpenPartialHomeomorph M Model) (z u v:Model) :
    let weight:=originalLatticeWeight atoms prim waves
    let lifted:=LiftedWeightCarriers.integer weight sampledPrimaryLabel phase «λ₀»
    formalTrigMean (physicalGramCoefficients lifted lifted e z u v)=
      ∑i:I₁,∑l:Fin (points i),(atoms i).diagonal (prim i l) e z u v:=by
  classical
  intro weight lifted
  let layout:=Σi:I₁,Fin (points i) × Fin (atoms i).count
  let num:=Fintype.card layout
  let enum:Fin num≃layout:=(Fintype.equivFin layout).symm
  let chosen:=fun j:layout=>(atoms j.1).positions (prim j.1 j.2.1)
  let flat:GlobalSamplingPrimary (Fin num) n M:=
    ⟨fun j=>(chosen (enum j)).realPosition (enum j).2.2,
     fun j=>(chosen (enum j)).imagPosition (enum j).2.2,
     fun j=>(chosen (enum j)).realSmooth (enum j).2.2,
     fun j=>(chosen (enum j)).imagSmooth (enum j).2.2⟩
  let cells:=fixedLabelCells num
  let law₂:=primaryAtomicLaw (fun _:Fin num=>(1:ℝ))
  have same:cells.positions law₂ id flat=flat:=lattice_singleton_positions num flat
  have packed:cells.weightField law₂ id flat (fun j=>waves (enum j))=weight:=by
    unfold MeanSamplingCells.weightField
    rw [same] <;> rfl
  have registered:=sampled_registered_zero_coefficient cells law₂ id flat (fun j=>waves (enum j))
    phase «λ₀» e z u v
  dsimp only at registered
  rw [packed,same] at registered
  let ground:=fun j:layout=>(chosen j).chartMean e j.2.2 z u v
  calc
    _=∑j:Fin num,ground (enum j):=registered
    _=∑j:layout,ground j:=enum.sum_comp ground
    _=∑i:I₁,∑l:Fin (points i),(atoms i).diagonal (prim i l) e z u v:=by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type]
      simp only [ground,chosen,OriginalAngularAtoms.diagonal,ContinuousLinearMap.sum_apply]

/-- In the chart lift the formal zero mode is the prescribed demand
minus the diagonal of these same powered lattice positions. -/
theorem originalLatticeWeight_mixed_formalMean
    (atoms:∀i,OriginalAngularAtoms (law₁ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (angle i) n M)
    (waves:(Σi:I₁,Fin (points i) × Fin (atoms i).count)→ℝ)
    (live:MixedPhysicalSite (ℕ⊕ℕ) L n M) (phase:(ℕ⊕ℕ)→M→ℝ) («λ₀»:(ℕ⊕ℕ)→ℝ)
    (b:L) (z u v:Model) :
    let site₁:=live.withMaterialPhases phase «λ₀»
    let packed:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    (mixedChartLift site₁ packed packed packed (0:Fin 2).castSucc).formalMean b (site₁.chart b) u v z=
      quarticPacketComponent (site₁.chart b) u v site₁.demand.val z-
        ∑i:I₁,∑l:Fin (points i),(atoms i).diagonal (prim i l) (site₁.chart b) z u v:=by
  intro site₁ packed
  exact congrArg (fun q:ℝ=>quarticPacketComponent (site₁.chart b) u v site₁.demand.val z-q)
    (originalLatticeWeight_registered_zero atoms prim waves (site₁.phase b) (site₁.wavelength b)
      (site₁.chart b) z u v)

/-- Discharge the native broad mean factory with the actual lattice
weight and its registered labels. The first error is measured against
the chosen continuum, and the second against the strain of the same
finite normal field supplied to the source constructor. -/
def originalLatticeWeight_grid_mean {q cnt:ℕ} {BIdx F₀:Type*} {S₀:Type}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (stress:S₀≃ₗ[ℝ] SymmetricSquare Model) (βbasis:Module.Basis BIdx ℝ (StrongDual ℝ Model))
    (basis:Module.Basis BIdx ℝ F₀) (live:MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (phase:(ℕ⊕ℕ)→M→ℝ) («λ₀»:(ℕ⊕ℕ)→ℝ)
    (stage order:ℕ) (rates:Fin 3→MixedInverseRates) (raw₀:NativeGridSeedCosts)
    (means:Fin cnt→QuarticMeanField n M)
    (source:SpatialNormalMeanSources (q:=q) stress βbasis basis live phase «λ₀» stage order rates raw₀
      (0:Fin 2).castSucc cnt means 0)
    (atoms:∀i,OriginalAngularAtoms (law₁ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (angle i) n M)
    (waves:(Σi:I₁,Fin (points i) × Fin (atoms i).count)→ℝ)
    (continuum:L→Model→ChartForm Model) :
    let site₁:=live.withMaterialPhases phase «λ₀»
    let win:MixedPriceGeometry live.atlas:=⟨live.window,live.closed,live.inside⟩
    let params:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) stress βbasis basis live.atlas win stage order rates raw₀
    let grade:=quarticFeedbackBase order (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let movement:ℝ≥0:=((grade+3:ℕ):ℝ≥0)*(raw₀.mean 0).coefficient
    let err:=(raw₀.meanError 0:ℝ)*live.amplitude^(1+1/8:ℝ)
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    let sampled:=fun (b:L) (z u v:Model)=>∑i:I₁,∑l:Fin (points i),
      (atoms i).diagonal (prim i l) (site₁.chart b) z u v
    live.exponent=blockExponent stage+2*params.β → (raw₀.mean 0).loss=0 → movement≤raw₀.meanMovement 0 →
    (∀b z,z∈site₁.obs b→∀k≤grade,∀u v:Model,∃left right:ℝ,left+right≤err*(‖u‖*‖v‖) ∧
      Nonempty (QuarticComponentJet (fun y=>continuum b y u v-sampled b y u v) z k site₁.δ left) ∧
      Nonempty (QuarticComponentJet (fun y=>quarticPacketComponent (site₁.chart b) u v site₁.demand.val y-
        quarticPacketComponent (site₁.chart b) u v
          (linearStrain (I:=IM) site₁.slope site₁.G (finiteNormalMean Finset.univ means).field) y-
        continuum b y u v) z k site₁.δ right)) →
    MaterialGridMeanData (q:=q) stress βbasis basis live phase «λ₀» stage order rates raw₀ U U U
      (0:Fin 2).castSucc:=by
  classical
  intro site₁ win params grade movement err U sampled width loss reserve prices
  apply MaterialGridMeanData.of_broad_physical_error_jets (q:=q) stress βbasis basis live phase «λ₀»
    stage order rates raw₀ U U U means source width loss reserve
  intro b z hz k hk u v
  obtain ⟨left,right,paid,first,second⟩:=prices b z hz k hk u v
  let target:=fun y=>quarticPacketComponent (site₁.chart b) u v site₁.demand.val y
  let normal:=fun y=>quarticPacketComponent (site₁.chart b) u v
    (linearStrain (I:=IM) site₁.slope site₁.G (finiteNormalMean Finset.univ means).field) y
  let diff:=fun y=>target y-continuum b y u v
  refine ⟨diff,left,right,paid,?_,?_⟩
  · have same:(fun y=>(mixedChartLift site₁ U U U (0:Fin 2).castSucc).formalMean b (site₁.chart b) u v y-
          diff y)=(fun y=>continuum b y u v-sampled b y u v):=by
      funext y
      have reg:=originalLatticeWeight_mixed_formalMean atoms prim waves live phase «λ₀» b y u v
      change (mixedChartLift site₁ U U U (0:Fin 2).castSucc).formalMean b (site₁.chart b) u v y=
        target y-sampled b y u v at reg
      rw [reg]
      dsimp only [diff]
      ring
    rw [same]
    exact first
  · change Nonempty (QuarticComponentJet (fun y=>diff y-normal y) z k site₁.δ right)
    have same:(fun y=>diff y-normal y)=(fun y=>target y-normal y-continuum b y u v):=by
      funext y
      dsimp only [diff]
      ring
    rw [same]
    exact second

/-- Use the reached source and its actual site-dependent rule for both broad mean errors. -/
def originalSiteLatticeWeight_grid_mean {q cnt:ℕ} {BIdx F₀:Type*} {S₀:Type}
    [DecidableEq L] [Fintype BIdx] [DecidableEq BIdx] [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [FiniteDimensional ℝ S₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    (stress:S₀≃ₗ[ℝ] SymmetricSquare Model) (βbasis:Module.Basis BIdx ℝ (StrongDual ℝ Model))
    (basis:Module.Basis BIdx ℝ F₀) (live:MixedPhysicalSite (ℕ⊕ℕ) L n M)
    (phase:(ℕ⊕ℕ)→M→ℝ) («λ₀»:(ℕ⊕ℕ)→ℝ)
    (stage order:ℕ) (rates:Fin 3→MixedInverseRates) (raw₀:NativeGridSeedCosts)
    (means:Fin cnt→QuarticMeanField n M)
    (source:SpatialNormalMeanSources (q:=q) stress βbasis basis live phase «λ₀» stage order rates raw₀
      (0:Fin 2).castSucc cnt means 0)
    (atoms:∀i,Fin (points i)→OriginalAngularAtoms (law₁ i))
    (prim:∀i,Fin (points i)→GlobalSamplingPrimary (angle i) n M)
    (waves:(Σj:(Σi:I₁,Fin (points i)),Fin (atoms j.1 j.2).count)→ℝ)
    (continuum:L→Model→ChartForm Model) :
    let site₁:=live.withMaterialPhases phase «λ₀»
    let win:MixedPriceGeometry live.atlas:=⟨live.window,live.closed,live.inside⟩
    let params:=pricedGridParameters (κ:=ℕ⊕ℕ) (q:=q) stress βbasis basis live.atlas win stage order rates raw₀
    let grade:=quarticFeedbackBase order (nativeGridFeedbackDepth n stage) (0:Fin 2).castSucc
    let movement:ℝ≥0:=((grade+3:ℕ):ℝ≥0)*(raw₀.mean 0).coefficient
    let err:=(raw₀.meanError 0:ℝ)*live.amplitude^(1+1/8:ℝ)
    let U:MixedPhysicalWeight (ℕ⊕ℕ) n M:=⟨originalSiteLatticeWeight atoms prim waves,sampledPrimaryLabel⟩
    let sampled:=fun (b:L) (z u v:Model)=>∑i:I₁,∑l:Fin (points i),
      (atoms i l).diagonal (prim i l) (site₁.chart b) z u v
    live.exponent=blockExponent stage+2*params.β → (raw₀.mean 0).loss=0 → movement≤raw₀.meanMovement 0 →
    (∀b z,z∈site₁.obs b→∀k≤grade,∀u v:Model,∃left right:ℝ,left+right≤err*(‖u‖*‖v‖) ∧
      Nonempty (QuarticComponentJet (fun y=>continuum b y u v-sampled b y u v) z k site₁.δ left) ∧
      Nonempty (QuarticComponentJet (fun y=>quarticPacketComponent (site₁.chart b) u v site₁.demand.val y-
        quarticPacketComponent (site₁.chart b) u v
          (linearStrain (I:=IM) site₁.slope site₁.G (finiteNormalMean Finset.univ means).field) y-
        continuum b y u v) z k site₁.δ right)) →
    MaterialGridMeanData (q:=q) stress βbasis basis live phase «λ₀» stage order rates raw₀ U U U
      (0:Fin 2).castSucc:=by
  classical
  intro site₁ win params grade movement err U sampled width loss reserve prices
  apply originalLatticeWeight_grid_mean (I₁:=Σi:I₁,Fin (points i)) (angle:=fun j=>angle j.1)
    (law₁:=fun j=>law₁ j.1) (points:=fun _=>1)
    (q:=q) stress βbasis basis live phase «λ₀» stage order rates raw₀ means source
    (fun j=>atoms j.1 j.2) (fun j _=>prim j.1 j.2) (fun a=>waves ⟨a.1,a.2.2⟩)
    continuum width loss reserve
  simpa only [Fintype.sum_sigma,Fin.sum_univ_one] using prices


end PoweredLatticePacket

/-- The admitted band on the actual partition, at a common prescribed mesh.
A single finite physical weight realizes the complete diagonal on every
observer. Its continuum comparison integrates the original angular law in
each room at exactly the same finite spatial sites. -/
theorem ReachedGaussianPartition.powered_lattice_weight
    (order p:ℕ) (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hh:0<h₀)
    (bandAdmitted:∀i a,E₀.admitsBand R order par x h₀ i a)
    (mesh:{r₀:ℝ//0<r₀}) (m observers:ℕ) (ob:Fin observers→OpenPartialHomeomorph M Model)
    (atlas:∀b,ob b∈maximalAtlas IM ∞ M) (W:Fin observers→Set Model)
    (compact:∀b,IsCompact (W b)) (inside:∀b,W b⊆(ob b).target)
    (vmax ε:ℝ) (vpos:0≤vmax) (eps:0<ε) :
    let G:=E₀.gaussian R order
    let ν:=2*par.β/x
    let Q:=fun i=>powerGaussianFamily (G i) ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let d:=Real.sqrt (h₀^x)
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    let grid:=fun i=>physicalLatticeSites (K i) (isCompact_closedBall _ _) mesh
    let layout:=fun i:↥E₀.labels=>Fin (R i.val).packet.count × ↥(grid i)
    let names:=fun i=>(Fintype.equivFin (layout i)).symm
    let slot:=fun i l=>(names i l).1
    let point:=fun i l=>physicalLatticeSite mesh.val (names i l).2.val
    let jac:=(mesh.val/d)^n
    let gain:=fun i l=>jac*((R i.val).packet.density (slot i l):ℝ)*
      E₀.actualStrength R order p C i (slot i l) d (point i l)
    let prim:=fun i l=>(materialAmplitudePrimary (((Q i).plan (slot i l)).family d (point i l))
      (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1).reweight (fun _=>gain i l)
    (∀ (i:↥E₀.labels) a (z:(E₀.equation R i).domain),(1/2:ℝ)≤
      ∑j:Fin (p+1),d^j.val*(E₀.sharedTargets R order C j.val).intensities R E₀ j.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2) →
    (∀i l,0<gain i l) ∧
    (∀i l (θ:(R i.val).packet.commonBody) z u v,
      let a:=slot i l
      let unit:=powerGaussianCoefficients (G i) ν (physical_band_radius par band).1
        (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
      (prim i l).chartMean (site.chart (owner i.val)) θ z u v=
        jac*reachedPositiveHermitianRead (Q i) a unit (E₀.actualStrength R order p C i a d)
          (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 u v d z (d⁻¹ • (z-point i l)) θ) ∧
    ∃ A:∀i:↥E₀.labels,GlobalPrimaryObservations (Fin (Fintype.card (layout i))) (Fin observers)
        (R i.val).packet.commonBody n M m,
    ∃ atoms:∀i:↥E₀.labels,OriginalAngularAtoms (Q i).law₀,
      (∀i,(A i).primary=prim i ∧ (A i).chart=ob ∧ (A i).window=W ∧
        (∀j,0<Real.sqrt ((atoms i).weight j)) ∧
        (∑j,(Real.sqrt ((atoms i).weight j))^2=(Q i).law₀.real univ)) ∧
      (∀b z,z∈W b→∀k≤m,∀v:ℝ,0≤v→v≤vmax→
        v^k*‖iteratedFDeriv ℝ k (fun z'=>∑i:↥E₀.labels,∑l:Fin (Fintype.card (layout i)),
          ((atoms i).diagonal (prim i l) (ob b)-(A i).continuum (Q i).law₀ l b) z') z‖<ε) ∧
      ∀wave:(Σi:↥E₀.labels,Fin (Fintype.card (layout i)) × Fin (atoms i).count)→ℝ,
      let weight:=originalLatticeWeight atoms prim wave
      ∀carrier:WeightCarrierTable weight,∀b z u v,(∑j:Fin weight.count,fourierHermitianPair
        (weightFourierVelocity weight carrier.phase (ob b) (some j) z u)
        (weightFourierVelocity weight carrier.phase (ob b) (some j) z v))=
          ∑i:↥E₀.labels,∑l:Fin (Fintype.card (layout i)),(atoms i).diagonal (prim i l) (ob b) z u v:=by
  classical
  intro G ν Q d K grid layout names slot point jac gain prim floor
  have floorAt(i:↥E₀.labels)(a:Fin (R i.val).packet.count)(c:Model)(zc:c∈K i):
      (1/2:ℝ)≤E₀.actualStrength R order p C i a d c:=by
    have hdom:c∈(E₀.equation R i).domain:=((E₀.buffer i.val).2.trans inter_subset_left) zc
    rw [E₀.actualStrength_eq R order p C i a d ⟨c,hdom⟩]
    exact floor i a ⟨c,hdom⟩
  have paid(i:↥E₀.labels):=E₀.powered_lattice_primary_atoms R order p C par band hh i
    (bandAdmitted i) mesh m observers ob atlas W compact inside (floorAt i)
  refine ⟨fun i=>(paid i).1,fun i=>(paid i).2.1,?_⟩
  choose A primEq chart window sample using fun i=>(paid i).2.2
  let count:=Fintype.card ↥E₀.labels
  let tol:=ε/(count+1:ℝ)
  have denom:0<(count+1:ℝ):=by positivity
  have pos:0<tol:=div_pos eps denom
  choose atoms positive mass error realized using fun i=>sample i vmax tol vpos pos
  refine ⟨A,atoms,fun i=>⟨primEq i,chart i,window i,positive i,mass i⟩,?_,?_⟩
  · intro b z hz k hk v hv small
    let delta:=fun (i:↥E₀.labels)(l:Fin (Fintype.card (layout i)))=>
      (atoms i).diagonal (prim i l) (ob b)-(A i).continuum (Q i).law₀ l b
    let diff:=fun (i:↥E₀.labels)(q:Model)=>∑l:Fin (Fintype.card (layout i)),delta i l q
    have regular(i:↥E₀.labels):ContDiffAt ℝ k (diff i) z:=by
      letI := (Q i).law₀_finite
      have jet(l:Fin (Fintype.card (layout i))):ContDiffOn ℝ k (delta i l) (ob b).target:=by
        have cont:ContDiffOn ℝ m ((A i).continuum (Q i).law₀ l b) ((A i).chart b).target:=
          ((A i).family.atInput l b).mean_regular (Q i).law₀
        rw [chart i] at cont
        have sampled:ContDiffOn ℝ k ((atoms i).diagonal (prim i l) (ob b)) (ob b).target:=
          ((atoms i).diagonal_smooth (prim i l) (ob b) (atlas b)).of_le (by simp)
        exact sampled.sub (cont.of_le (by exact_mod_cast hk))
      exact (ContDiffOn.sum (s:=Finset.univ) (fun l _=>jet l)).contDiffAt
        ((ob b).open_target.mem_nhds (inside b hz))
    change v^k*‖iteratedFDeriv ℝ k (fun q=>∑i:↥E₀.labels,diff i q) z‖<ε
    rw [iteratedFDeriv_fun_sum_apply (fun i _=>regular i)]
    calc
      _≤∑i:↥E₀.labels,v^k*‖iteratedFDeriv ℝ k (diff i) z‖:=by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hv k)
      _≤∑_:↥E₀.labels,tol:=Finset.sum_le_sum fun i _=>(error i b z hz k hk v hv small).le
      _=(count:ℝ)*tol:=by simp [count,nsmul_eq_mul]
      _<(count+1:ℝ)*tol:=mul_lt_mul_of_pos_right (lt_add_one _) pos
      _=ε:=by dsimp [tol]; field_simp [denom.ne'] <;> ring
  · intro wave weight carrier b z u v
    exact originalLatticeWeight_hermitian atoms prim wave carrier (ob b) z u v


/-- Read an observed, globally placed mother as a native angular integral.
Both covariant slots use the actual change of chart. Off the owner chart
the physical mask vanishes on a neighborhood, so its first derivative
and both mixed position terms vanish as well. -/
private theorem masked_lattice_observer_read {Γ₁ B₁ Θ : Type*}
    [PseudoMetricSpace Γ₁] [CompactSpace Γ₁] [Fintype B₁] [MetricSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] {m₁:ℕ}
    (A:GlobalPrimaryObservations Γ₁ B₁ Θ n M m₁) (key:Γ₁) (b:B₁)
    (μ₁:Measure Θ) [IsFiniteMeasure μ₁] (base:GlobalSamplingPrimary Θ n M)
    (α:M→ℝ) (smooth:ContMDiff IM 𝓘(ℝ,ℝ) ∞ α) (gain jac:ℝ) (gn:0≤gain)
    (same:A.primary key=(materialAmplitudePrimary base α smooth).reweight (fun _=>gain))
    (e:OpenPartialHomeomorph M Model) (emax:e∈maximalAtlas IM ∞ M) (foot:tsupport α⊆e.source)
    (material:Θ→Model→Model→Model→ℝ)
    (native:∀θ z u v,(A.primary key).chartMean e θ z u v=jac*material θ z u v)
    (u v:Model) :
    let ob:=A.chart b
    let transition:Model→Model:=(e:M→Model) ∘ (ob.symm:Model→M)
    let actual:=fun z:Model=>if ob.symm z∈e.source then jac*∫θ,
      material θ (transition z) (fderiv ℝ transition z u) (fderiv ℝ transition z v) ∂μ₁ else 0
    EqOn (fun z=>(A.continuum μ₁ key b z) u v) actual ob.target ∧
    ∀k:ℕ,EqOn (iteratedFDeriv ℝ k (fun z=>(A.continuum μ₁ key b z) u v))
      (iteratedFDeriv ℝ k actual) ob.target:=by
  classical
  intro ob transition actual
  have read:EqOn (fun z=>(A.continuum μ₁ key b z) u v) actual ob.target:=by
    intro z hz
    let obs:=A.family.atInput key b
    have tested:z∈obs.domain:=hz
    let forget:=continuousMultilinearCurryFin0 ℝ Model (ChartForm Model)
    have q:=forget.toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp
      (obs.jet_integrable μ₁ 0 (by omega) tested)
    have sumOk:Integrable (fun θ=>(A.primary key).chartMean ob θ z) μ₁:=by
      change Integrable (fun θ=>forget (forget.symm ((A.primary key).chartMean ob θ z))) μ₁ at q
      simpa only [LinearIsometryEquiv.apply_symm_apply] using q
    let ev:=bilinearEvaluation u v
    have slot:(A.continuum μ₁ key b z) u v=∫θ,(A.primary key).chartMean ob θ z u v ∂μ₁:=
      (ev.integral_comp_comm sumOk).symm
    rw [slot]
    by_cases hit:ob.symm z∈e.source
    · change _=if ob.symm z∈e.source then _ else _
      rw [if_pos hit,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with θ
      let T:=physicalHermitianMeanTensor ((A.primary key).realPosition θ) ((A.primary key).imagPosition θ)
      exact (quarticPacketComponent_chart_transition e ob emax (A.maximal b) T.val z u v hz hit).trans
        (native θ (transition z) (fderiv ℝ transition z u) (fderiv ℝ transition z v))
    · change _=if ob.symm z∈e.source then _ else _
      rw [if_neg hit]
      have far:ob.symm z∉tsupport α:=fun h=>hit (foot h)
      have gone:α ∘ (ob.symm:Model→M)=ᶠ[𝓝 z] (0:Model→ℝ):=by
        have notSupport:∀ᶠ q in 𝓝 z,ob.symm q∉tsupport α:=
          (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).preimage_mem_nhds
            ((isClosed_tsupport _).isOpen_compl.mem_nhds far)
        exact notSupport.mono fun q hq=>image_eq_zero_of_notMem_tsupport hq
      have dz:fderiv ℝ (α ∘ (ob.symm:Model→M)) z=0:=by
        rw [gone.fderiv_eq (𝕜:=ℝ)] <;> simp
      have zero(θ:Θ):(A.primary key).chartMean ob θ z u v=0:=by
        rw [same,(materialAmplitudePrimary base α smooth).chartMean_reweight (fun _=>gain)
          (fun _=>gn) ob θ z]
        change gain*(materialAmplitudePrimary base α smooth).chartMean ob θ z u v=0
        rw [materialAmplitudePrimary_mean base α smooth ob (A.maximal b) θ hz]
        simp [image_eq_zero_of_notMem_tsupport far,dz]
      simp only [zero,integral_zero]
  exact ⟨read,fun k z hz=>((read.eventuallyEq_of_mem (ob.open_target.mem_nhds hz)).iteratedFDeriv ℝ k).eq_of_nhds⟩

/-- For the actual positive-width lattice slot, the Bochner continuum is
the integral of the original four Hermitian terms in an arbitrary observer,
including all jets of the chart transition. The equality applies to the
observation and angular nodes already chosen in the common quadrature. -/
theorem ReachedGaussianPartition.powered_lattice_observer_read
    {keys observers m₁:ℕ} (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h₀:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hh:0<h₀)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (c:Model)
    (inside:c∈(E₀.equation R i).domain) (mesh:{s:ℝ//0<s})
    (A:GlobalPrimaryObservations (Fin keys) (Fin observers) (R i.val).packet.commonBody n M m₁)
    (key:Fin keys) (b:Fin observers) (u v:Model) :
    let G:=E₀.gaussian R order i
    let ν:=2*par.β/x
    let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
    let unit:=powerGaussianCoefficients G ν (physical_band_radius par band).1
      (physical_band_radius par band).2.1 (E₀.unitPacket R order i a)
    let d:=Real.sqrt (h₀^x)
    let α:=E₀.amplitude R i
    let sm:=((E₀.amplitude_data R).1 i).1
    let strength:=E₀.actualStrength R order p C i a d
    let jac:=(mesh.val/d)^n
    let gain:=jac*((R i.val).packet.density a:ℝ)*strength c
    let e:=site.chart (owner i.val)
    let ob:=A.chart b
    let changeChart:Model→Model:=(e:M→Model) ∘ (ob.symm:Model→M)
    let actual:=fun z:Model=>if ob.symm z∈e.source then jac*∫θ,
      reachedPositiveHermitianRead Q a unit strength α sm (fderiv ℝ changeChart z u) (fderiv ℝ changeChart z v)
        d (changeChart z) (d⁻¹ • (changeChart z-c)) θ ∂Q.law₀ else 0
    0≤strength c →
    A.primary key=(materialAmplitudePrimary ((Q.plan a).family d c) α sm).reweight (fun _=>gain) →
    EqOn (fun z=>(A.continuum Q.law₀ key b z) u v) actual ob.target ∧
      ∀k:ℕ,EqOn (iteratedFDeriv ℝ k (fun z=>(A.continuum Q.law₀ key b z) u v))
        (iteratedFDeriv ℝ k actual) ob.target:=by
  classical
  intro G ν Q unit d α sm strength jac gain e ob changeChart actual nonneg chosen
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _)
  have gn:0≤gain:=mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg mesh.property.le dd.le) n)
    ((R i.val).packet.density a).property) nonneg
  have chart:e∈maximalAtlas IM ∞ M:=original_mixed_chart_maximal (site:=site) (owner i.val)
  have foot:tsupport α⊆e.source:=by
    rw [show tsupport α=tsupport (E₀.part i : M→ℝ) from ((E₀.amplitude_data R).1 i).2.2.1]
    exact (E₀.subordinate i).trans inter_subset_left
  let stage₀:=E₀.sharedTargets R order C 0
  let row:=stage₀.coefficient R E₀ order 0 C i a
  have thick:c∈row.compactCenters:=interior_subset
    ((stage₀.thick R E₀ order 0 C i a) (subset_closure inside))
  have buf:(d,c)∈unit.buffer:=by
    change (d,c)∈(E₀.unitPacket R order i a).buffer
    rw [(E₀.unitPacket_cylinder R order i a).1]
    exact inside
  letI : CompactSpace (R i.val).packet.commonBody:=isCompact_iff_compactSpace.mp Q.compactAngle
  letI := Q.law₀_finite
  apply masked_lattice_observer_read A key b Q.law₀ ((Q.plan a).family d c) α sm gain jac gn
    chosen e chart foot (fun θ z u₀ v₀=>reachedPositiveHermitianRead Q a unit strength α sm u₀ v₀
      d z (d⁻¹ • (z-c)) θ) _ u v
  intro θ z u₀ v₀
  let base:=materialAmplitudePrimary ((Q.plan a).family d c) α sm
  have raw:=((stage₀.coefficient_original_parameters R E₀ order 0 C i a).1 θ c thick d).eq_of_nhds
  have wt:(unit.raw (θ.val,(d,c))).weight=1:=congrArg PolynomialMark.weight raw
  have mark:((Q.menu a).mark θ (d,c)).weight=1:=
    (congrArg PolynomialMark.weight (unit.marks (d,c) buf θ)).symm.trans wt
  have dens:unit.density (θ.val,(d,c))=((R i.val).packet.density a:ℝ):=by
    change (E₀.unitPacket R order i a).density _=_
    rw [(E₀.unitPacket_cylinder R order i a).2]
  have back:z-d•(d⁻¹ • (z-c))=c:=by rw [smul_smul,mul_inv_cancel₀ dd.ne',one_smul]; abel
  rw [chosen,base.chartMean_reweight (fun _=>gain) (fun _=>gn) e θ z]
  unfold reachedPositiveHermitianRead
  rw [back,mark,dens,mul_one,base.chartMean_reweight (fun _=>max 0 (strength c))
    (fun _=>le_max_left _ _) e θ z,max_eq_right nonneg]
  change gain*base.chartMean e θ z u₀ v₀=jac*(((R i.val).packet.density a:ℝ)*
    (strength c*base.chartMean e θ z u₀ v₀))
  dsimp only [gain]
  ring

end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
