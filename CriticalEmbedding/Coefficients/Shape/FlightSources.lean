import CriticalEmbedding.Coefficients.Shape.PaddedBand
import CriticalEmbedding.Coefficients.Shape.PositiveSamples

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

/-- All spatial observer jets of the full finite positive positions
are compared to the intrinsic shared Taylor stages at the supplied amplitude. -/
theorem ReachedGaussianPartition.admitted_positive_band_remainder (order p:ℕ) (C:ℝ)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    ∀J q:ℕ,∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤1→
      (∀i a,E₀.admitsBand R order P x h₀ i a)→
      (∀i a z,z∈K i→0≤E₀.actualStrength R order p C i a (Real.sqrt (h₀^x)) z)→
      ∀i:↥E₀.labels,∀p₀ p₁:Fin n,
      let O:=ball (R i.val).center (E₀.width i.val/2)
      let diff:=E₀.physicalBandDifference R order p q C P band i p₀ p₁ h₀
      ContDiffOn ℝ J diff O ∧ ∀z∈O,∀k≤J,‖iteratedFDeriv ℝ k diff z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  classical
  intro G stages K J q
  obtain ⟨B,positive,receipt⟩:=E₀.admitted_shared_plan_remainder R order p C P band J q
  refine ⟨B,positive,?_⟩
  intro h₀ hh hd adm strength i b₀ b₁ O diff
  let d:=Real.sqrt (h₀^x)
  let u:=nativeSlotBasis n b₀
  let v:=nativeSlotBasis n b₁
  let α:=E₀.amplitude R i
  let e:=site.chart (owner i.val)
  let sm:=((E₀.amplitude_data R).1 i).1
  let coeff:=fun (j:Fin (p+1))=>(stages j.val).coefficient R E₀ order j.val C i
  let term (j:Fin (p+1)) (a:Fin (R i.val).packet.count):=bandHermitianMean (G i) P band a (coeff j a) α sm u v d
  let target:=fun z:Model=>∑j:Fin (p+1),d^j.val*∑l∈Finset.range (q+4+1),d^l*
    chartTensorField e ((stages j.val).contribution R E₀ order j.val l C i).val z u v
  let approximate:=fun z:Model=>(∑j:Fin (p+1),d^j.val*∑a,term j a z)-target z
  have same:EqOn diff approximate O:=by
    intro z hz
    change (∑a,E₀.positiveBandMean R order p C P band i a u v d z)-target z=_
    apply congrArg (·-target z)
    calc
      _ = ∑a,∑j:Fin (p+1),d^j.val*term j a z:=Finset.sum_congr rfl (fun a _=>
        (E₀.positiveBandMean_admitted R order p C P band i a h₀ hh (adm i a)
          (strength i a) z hz u v b₀).2)
      _ = _:=by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have paid:=receipt h₀ hh hd adm i b₀ b₁
  refine ⟨paid.1.congr same,?_⟩
  intro z hz k hk
  have germ:diff=ᶠ[𝓝 z] approximate:=eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) same
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  exact paid.2 z hz k hk




/-- Price both finite geometric tests. The same price serves both bands
and every Taylor stage in these fixed material rooms. -/

private def ReachedGaussianPartition.bandRoomPrice (order:ℕ)
    (key:Σi:↥E₀.labels,Fin (R i.val).packet.count) : ℝ :=
  let G:=E₀.gaussian R order key.1
  max (((G.plan key.2).tube.cap)⁻¹) ((2*materialCutoffBound G key.2)/(E₀.width key.1.val))

private def ReachedGaussianPartition.finiteBandPrices (order:ℕ) : Finset ℝ :=
  insert 1 (Finset.univ.image (E₀.bandRoomPrice R order))

def ReachedGaussianPartition.bandGeometryPrice (order:ℕ) : ℝ :=
  (E₀.finiteBandPrices R order).max' ⟨1,Finset.mem_insert_self _ _⟩

theorem ReachedGaussianPartition.bandGeometryPrice_le {order:ℕ} {budget:ℝ} (one:1≤budget)
    (caps:∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),
      (((E₀.gaussian R order i).plan a).tube.cap)⁻¹≤budget)
    (offsets:∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),
      (2*materialCutoffBound (E₀.gaussian R order i) a)/(E₀.width i.val)≤budget) :
    E₀.bandGeometryPrice R order≤budget := by
  apply Finset.max'_le
  intro cost has
  change cost∈insert 1 (Finset.univ.image (E₀.bandRoomPrice R order)) at has
  rcases Finset.mem_insert.mp has with h|h
  · rcases h with rfl
    exact one
  · obtain ⟨⟨i,a⟩,_,rfl⟩:=Finset.mem_image.mp h
    exact max_le (caps i a) (offsets i a)

theorem ReachedGaussianPartition.bandGeometryPrice_spec (order:ℕ) :
    0<E₀.bandGeometryPrice R order ∧ ∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),
      let G:=E₀.gaussian R order i
      ((G.plan a).tube.cap)⁻¹≤E₀.bandGeometryPrice R order ∧
        (2*materialCutoffBound G a)/(E₀.width i.val)≤E₀.bandGeometryPrice R order := by
  classical
  let total:=E₀.finiteBandPrices R order
  have low:1≤E₀.bandGeometryPrice R order:=Finset.le_max' total 1 (Finset.mem_insert_self _ _)
  refine ⟨zero_lt_one.trans_le low,?_⟩
  intro i a G
  let key:Σj:↥E₀.labels,Fin (R j.val).packet.count:=⟨i,a⟩
  have h:E₀.bandRoomPrice R order key≤E₀.bandGeometryPrice R order:=
    Finset.le_max' total _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ key)))
  exact ⟨(le_max_left _ _).trans h,(le_max_right _ _).trans h⟩


/-- On the chosen finite partition the two geometric costs are at most
eight divided by the originally supplied source radius. All angular
labels share that estimate independently of their number. -/
theorem ReachedGaussianPartition.band_geometry_on_original_balls (order:ℕ)
    (kept:E₀.width=(fun x=>(R x).radius/2))
    (collars:∀i:↥E₀.labels,Metric.closedBall (R i.val).center (2*(R i.val).radius)
      ⊆CenteredGaussianMenu.sourceInterior site (owner i.val)) :
    let G:=E₀.gaussian R order
    ∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),
      ((G i).plan a).tube.cap=(R i.val).radius/8 ∧
      materialCutoffBound (G i) a≤2 ∧
      (2*materialCutoffBound (G i) a)/(E₀.width i.val)≤8/(R i.val).radius := by
  intro G i a
  let room:=R i.val
  have tube:=room.ground.plan_tube_cap (site:=site) (i:=owner i.val) room.positive room.source (collars i) a
  have cut:materialCutoffBound (G i) a≤2:=by
    apply materialCutoffBound_le (G i) a (by norm_num)
    intro v hv
    have full:=room.ground.cutSupport hv
    simpa only [Metric.mem_closedBall,dist_zero_right] using full
  refine ⟨tube,cut,?_⟩
  have w:E₀.width i.val=room.radius/2:=congrFun kept i.val
  rw [w]
  apply (div_le_div_iff₀ (half_pos room.positive) room.positive).mpr
  nlinarith only [mul_le_mul_of_nonneg_right cut room.positive.le]

/-- In an enlarged feedback room of radius at least
`b * h^(x/2-β-extra) / 4`, the original source threshold pays
`h^extra` once. The estimate is evaluated at the amplitude already
belonging to the state. -/
theorem ReachedGaussianPartition.admitsBand_on_feedback_balls (order:ℕ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x h₀ b extra:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) (hh:0<h₀)
    (hb:0<b) (he:0<extra) (paid:h₀≤fixedSourceThreshold 32 extra b)
    (kept:E₀.width=(fun x=>(R x).radius/2))
    (collars:∀i:↥E₀.labels,closedBall (R i.val).center (2*(R i.val).radius)
      ⊆CenteredGaussianMenu.sourceInterior site (owner i.val))
    (roomFloor:∀i:↥E₀.labels,b*h₀^(x/2-P.β-extra)/4≤(R i.val).radius) :
    Real.sqrt (h₀^x)≤1 ∧ ∀i a,E₀.admitsBand R order P x h₀ i a := by
  have threshold:=fixedSourceThreshold_spec (by norm_num:0≤(32:ℝ)) he hb
  have hOne:h₀≤1:=paid.trans threshold.2.1.le
  have cash:h₀^extra*32≤b:=by
    simpa only [one_mul,pow_one] using threshold.2.2 h₀ 1 hh paid one_pos le_rfl 1 le_rfl 32 (by norm_num) le_rfl
  have flight:0<x/2-P.β:=by have :=P.growing_radius_exponent band; linarith
  have eqPow:h₀^(x/2-P.β-extra)*h₀^extra=h₀^(x/2-P.β):=by
    rw [←Real.rpow_add hh]
    congr 1
    ring
  have small:Real.sqrt (h₀^x)≤h₀^(x/2-P.β):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    apply Real.rpow_le_rpow_of_exponent_ge hh hOne
    linarith only [P.beta_pos]
  have done:=small.trans (Real.rpow_le_one hh.le hOne flight.le)
  refine ⟨done,?_⟩
  intro i a
  have radius:8*h₀^(x/2-P.β)≤(R i.val).radius:=by
    have price:=mul_le_mul_of_nonneg_left cash (Real.rpow_nonneg hh.le (x/2-P.β-extra))
    rw [←mul_assoc,eqPow] at price
    nlinarith only [price,roomFloor i]
  obtain ⟨tube,cut,_⟩:=E₀.band_geometry_on_original_balls R order kept collars i a
  have native:h₀^(x/2-P.β)≤((E₀.gaussian R order i).plan a).tube.cap:=by rw [tube]; linarith only [radius]
  have offset:=mul_le_mul_of_nonneg_left cut (Real.rpow_nonneg hh.le (x/2-P.β))
  have width:=congrFun kept i.val
  refine ⟨done,small.trans native,native,?_⟩
  rw [width]
  nlinarith only [offset,radius]

/-- A single original fixed-source threshold suffices for both physical
widths. A previously purchased upper bound may be used in place of the
attained price. -/
theorem ReachedGaussianPartition.admitsBand_of_fixed_threshold (order:ℕ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {budget h₀:ℝ} (hh:0<h₀)
    (upper:E₀.bandGeometryPrice R order≤budget)
    (paid:h₀≤fixedSourceThreshold budget (blockExponent stage/2-P.β) 1) :
    ∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*P.β)→
      Real.sqrt (h₀^x)≤1 ∧ ∀i a,E₀.admitsBand R order P x h₀ i a := by
  let gain:=blockExponent stage/2-P.β
  have pos:0<gain:=by
    have gap:=P.growing_radius_exponent (Or.inl rfl:blockExponent stage=blockExponent stage ∨ blockExponent stage=blockExponent stage+2*P.β)
    dsimp [gain]
    linarith
  obtain ⟨cost,prices⟩:=E₀.bandGeometryPrice_spec R order
  have spec:=fixedSourceThreshold_spec (cost.le.trans upper) pos (by norm_num:0<(1:ℝ))
  have hOne:h₀≤1:=paid.trans spec.2.1.le
  have cash:h₀^gain*budget≤1:=by
    simpa only [one_mul,pow_one] using spec.2.2 h₀ 1 hh paid one_pos le_rfl 1 le_rfl budget (cost.le.trans upper) le_rfl
  intro x band
  have expo:blockExponent stage≤x:=by rcases band with rfl|rfl <;> linarith only [P.beta_pos]
  have rootEq:Real.sqrt (h₀^x)=h₀^(x/2):=by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hh.le]
    congr 1
    ring
  have dsmall:Real.sqrt (h₀^x)≤h₀^gain:=by
    rw [rootEq]
    apply Real.rpow_le_rpow_of_exponent_ge hh hOne
    dsimp [gain]
    linarith only [expo,P.beta_pos]
  have dOne:=dsmall.trans (Real.rpow_le_one hh.le hOne pos.le)
  have rs:h₀^(x/2-P.β)≤h₀^gain:=
    Real.rpow_le_rpow_of_exponent_ge hh hOne (by dsimp [gain]; linarith only [expo])
  refine ⟨dOne,?_⟩
  intro i a
  let G:=E₀.gaussian R order i
  let tube:=(G.plan a).tube.cap
  let L:=materialCutoffBound G a
  let width:=E₀.width i.val
  have ht:0<tube:=(G.plan a).tube.positive
  have hw:0<width:=(E₀.buffer i.val).1
  have nonneg:0≤h₀^gain:=Real.rpow_nonneg hh.le _
  have scale:h₀^gain≤tube:=by
    have h:=((mul_le_mul_of_nonneg_left ((prices i a).1.trans upper) nonneg).trans cash)
    change h₀^gain*tube⁻¹≤1 at h
    rw [←div_eq_mul_inv] at h
    simpa only [one_mul] using (div_le_iff₀ ht).mp h
  have collar:h₀^gain*L≤width/2:=by
    have h:=((mul_le_mul_of_nonneg_left ((prices i a).2.trans upper) nonneg).trans cash)
    change h₀^gain*(2*L/width)≤1 at h
    rw [←mul_div_assoc] at h
    have value:=(div_le_iff₀ hw).mp h
    nlinarith only [value]
  exact ⟨dOne,dsmall.trans scale,rs.trans scale,
    (mul_le_mul_of_nonneg_right rs (zero_le_one.trans (materialCutoffBound_one G a))).trans collar⟩

/-- Original positions from both bands at the given amplitude, with all
observer derivatives and the shared material Taylor coefficients.
The two purchases are made for the installation geometry and for the
positive solved density on the same finite bodies. -/
theorem ReachedGaussianPartition.fixed_source_positive_band_remainder (order p stage J q:ℕ) (C:ℝ)
    (P:PhysicalFeedbackParameters n stage) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    ∃B>0,∀(loss prior:Fin p→ℝ) (m L₀ s budget h₀:ℝ),0<m→0<L₀→0<s→0<h₀→(∀j,0≤prior j)→
      (∀j:Fin p,loss j+s≤((j.val+1:ℕ):ℝ)*blockExponent stage/2)→
      (∀i a (z:(E₀.equation R i).domain),z.val∈K i→m≤(stages 0).intensities R E₀ 0 C i z
        ((G i).labels z a).1 ((G i).labels z a).2)→
      (∀i a z,z∈K i→‖E₀.actualResponse R order i a z‖≤L₀)→
      (∀i (j:Fin p) z,z∈K i→‖E₀.previousMaterialRows R order C j.val i z‖≤prior j*h₀^(-loss j))→
      E₀.bandGeometryPrice R order≤budget→
      h₀≤min (fixedSourceThreshold budget (blockExponent stage/2-P.β) 1)
        (fixedSourceThreshold (L₀*∑j,prior j) s (m/2))→
      ∀x:ℝ,∀band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β,
      ∀i:↥E₀.labels,∀p₀ p₁:Fin n,
      let O:=ball (R i.val).center (E₀.width i.val/2)
      let diff:=E₀.physicalBandDifference R order p q C P band i p₀ p₁ h₀
      ContDiffOn ℝ J diff O ∧ ∀z∈O,∀k≤J,‖iteratedFDeriv ℝ k diff z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  intro G stages K
  obtain ⟨lo,lpos,low⟩:=E₀.admitted_positive_band_remainder R order p C P (Or.inl rfl) J q
  obtain ⟨hi,hpos,high⟩:=E₀.admitted_positive_band_remainder R order p C P (Or.inr rfl) J q
  refine ⟨max lo hi,lpos.trans_le (le_max_left _ _),?_⟩
  intro loss prior m L₀ s budget h₀ hm hL hs hh nn gap leading response history geometry entry x band
  obtain ⟨done,adm⟩:=E₀.admitsBand_of_fixed_threshold R order P hh geometry (entry.trans (min_le_left _ _)) x band
  have paid:=E₀.positive_at_fixed_source_threshold R order p stage C P loss prior hm hL hs hh nn gap leading
    response history (entry.trans (min_le_right _ _)) x band
  have strength (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (z:Model) (hz:z∈K i):
      0≤E₀.actualStrength R order p C i a (Real.sqrt (h₀^x)) z:=by
    let center:(E₀.equation R i).domain:=⟨z,((E₀.buffer i.val).2 hz).1⟩
    have lower:=paid (Real.sqrt (h₀^x)) ⟨Real.sqrt_nonneg _,le_rfl⟩ i a center hz
    rw [E₀.actualStrength_eq R order p C i a _ center]
    exact (half_pos hm).le.trans lower
  intro i p₀ p₁ O diff
  rcases band with ex|ex
  · subst x
    obtain ⟨reg,bd⟩:=low h₀ hh done adm strength i p₀ p₁
    exact ⟨reg,fun z hz k hk=>(bd z hz k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hh.le _))⟩
  · subst x
    obtain ⟨reg,bd⟩:=high h₀ hh done adm strength i p₀ p₁
    exact ⟨reg,fun z hz k hk=>(bd z hz k hk).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hh.le _))⟩

/-- Finitely many genuine labels have a common positive cap. This
specialization recovers the qualitative interfaces from the fixed
width estimates, including when the set of material rooms is empty. -/
private theorem ReachedGaussianPartition.common_admitted_band (order:ℕ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    let G:=E₀.gaussian R order
    let ν:=2*P.β/x
    let Q:=fun i:↥E₀.labels=>powerGaussianFamily (G i) ν
      (physical_band_radius P band).1 (physical_band_radius P band).2.1
    ∃η>0,η≤1 ∧ (∀i a,η≤((Q i).plan a).cap) ∧
      ∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→∀i a,E₀.admitsBand R order P x h₀ i a := by
  classical
  intro G ν Q
  let cap (i:↥E₀.labels) (a:Fin (R i.val).packet.count):=
    min (materialTrackCap (E₀.width i.val) (materialCutoffBound (G i) a) ν) ((Q i).plan a).cap
  have pos (i:↥E₀.labels) (a:Fin (R i.val).packet.count):0<cap i a:=
    lt_min (materialTrackCap_positive (E₀.buffer i.val).1 (zero_lt_one.trans_le (materialCutoffBound_one (G i) a)))
      ((Q i).plan a).positive
  have allCaps:∀ᶠ d:ℝ in 𝓝[>] 0,∀(i:↥E₀.labels) (a:Fin (R i.val).packet.count),d<cap i a:=
    eventually_all.mpr fun i=>eventually_all.mpr fun a=>(eventually_lt_nhds (pos i a)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hδ,all⟩:=((self_mem_nhdsWithin:∀ᶠ d:ℝ in 𝓝[>] 0,0<d).and allCaps).exists
  let η:=min 1 δ
  have below (i:↥E₀.labels) (a:Fin (R i.val).packet.count):η≤cap i a:=(min_le_right _ _).trans (all i a).le
  refine ⟨η,lt_min one_pos hδ,min_le_left _ _,fun i a=>(below i a).trans (min_le_right _ _),?_⟩
  intro h₀ hh hd i a
  exact (E₀.admitsBand_iff R order P band hh i a).mpr (le_min_iff.mp (hd.trans (below i a)))

/-- Every retained room, Taylor stage and native matrix entry uses one
physical width. The estimate compares the integrated, amplitude-weighted
positions with the intrinsic tensor fields from the same global recursion.
The observation order is chosen after the common positive width threshold. -/
theorem ReachedGaussianPartition.sharedTargets_plan_remainder (order p:ℕ) (C:ℝ)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let coeff:=fun (i:↥E₀.labels) (j:Fin (p+1))=>(stages j.val).coefficient R E₀ order j.val C i
    let Q:=fun i:↥E₀.labels=>powerGaussianFamily (G i) (2*P.β/x)
      (physical_band_radius P band).1 (physical_band_radius P band).2.1
    ∃η>0,η≤1 ∧ (∀i a,η≤((Q i).plan a).cap) ∧
    ∀J q:ℕ,∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→∀i:↥E₀.labels,∀p₀ p₁:Fin n,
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
  intro G stages coeff Q
  obtain ⟨η,positive,one,plans,admitted⟩:=E₀.common_admitted_band R order P band
  refine ⟨η,positive,one,plans,?_⟩
  intro J q
  obtain ⟨B,hB,price⟩:=E₀.admitted_shared_plan_remainder R order p C P band J q
  exact ⟨B,hB,fun h₀ hh hd=>price h₀ hh (hd.trans one) (admitted h₀ hh hd)⟩


/-- The signed stage integrals used in the Taylor proof equal the
mean of one physically placed position pair, weighted by the square
root of the total positive intensity. On the offset support the
translated center lies in the original collar and the positive part
equals the original solved intensity there. -/
theorem ReachedGaussianPartition.positiveBandMean_eq (order p:ℕ) (C:ℝ) {stage:ℕ}
    (P:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β)
    (i:↥E₀.labels) (a:Fin (R i.val).packet.count) :
    let G:=E₀.gaussian R order i
    let stages:=E₀.sharedTargets R order C
    let K:=closedBall (R i.val).center (E₀.width i.val)
    let Q:=powerGaussianFamily G (2*P.β/x) (physical_band_radius P band).1 (physical_band_radius P band).2.1
    ∃η>0,η≤(Q.plan a).cap ∧ ∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→
      let d:=Real.sqrt (h₀^x)
      let strength:=E₀.actualStrength R order p C i a d
      (∀z∈K,0≤strength z)→∀z∈ball (R i.val).center (E₀.width i.val/2),∀(u v:Model) (test:Fin n),
        (∀y:Model,(Q.radius a d)•y∈tsupport (Q.menu a).cutoff→z-d•y∈K ∧
          max 0 (strength (z-d•y))=strength (z-d•y)) ∧
        E₀.positiveBandMean R order p C P band i a u v d z=
          ∑j:Fin (p+1),d^j.val*bandHermitianMean G P band a ((stages j.val).coefficient R E₀ order j.val C i a)
            (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 u v d z := by
  intro G stages K Q
  obtain ⟨η,hη,_,native,admitted⟩:=E₀.common_admitted_band R order P band
  exact ⟨η,hη,native i a,fun h₀ hh hd=>E₀.positiveBandMean_admitted R order p C P band i a h₀ hh (admitted h₀ hh hd i a)⟩


/-- The solved positive amplitudes have the full observer Taylor
estimate once the original zeroth density is positive on the actual
collars. Equality with the signed calculation is established on an
open room before taking any spatial derivative. -/
theorem ReachedGaussianPartition.positive_band_observation_remainder (order p:ℕ) (C:ℝ)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*P.β) :
    let G:=E₀.gaussian R order
    let stages:=E₀.sharedTargets R order C
    let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
    (∀i a (z:(E₀.equation R i).domain),z.val∈K i→0<(stages 0).intensities R E₀ 0 C i z
      ((G i).labels z a).1 ((G i).labels z a).2) →
    ∃η>0,η≤1 ∧ ∀J q:ℕ,∃B>0,∀h₀:ℝ,0<h₀→Real.sqrt (h₀^x)≤η→∀i:↥E₀.labels,∀p₀ p₁:Fin n,
      let O:=ball (R i.val).center (E₀.width i.val/2)
      let diff:=E₀.physicalBandDifference R order p q C P band i p₀ p₁ h₀
      ContDiffOn ℝ J diff O ∧ ∀z∈O,∀k≤J,‖iteratedFDeriv ℝ k diff z‖≤B*h₀^(x*(q+5:ℕ)/2) := by
  classical
  intro G stages K initial
  obtain ⟨v,hv,one,_,admitted⟩:=E₀.common_admitted_band R order P band
  obtain ⟨w,hw,_,_,funded⟩:=E₀.sharedTargets_positive_of_initial R order C initial p
  refine ⟨min v w,lt_min hv hw,(min_le_left _ _).trans one,?_⟩
  intro J q
  obtain ⟨B,pos,price⟩:=E₀.admitted_positive_band_remainder R order p C P band J q
  refine ⟨B,pos,?_⟩
  intro h₀ hh hd
  let d:=Real.sqrt (h₀^x)
  apply price h₀ hh (hd.trans ((min_le_left _ _).trans one)) (admitted h₀ hh (hd.trans (min_le_left _ _)))
  intro i a z hz
  let ξ:(E₀.equation R i).domain:=⟨z,((E₀.buffer i.val).2 hz).1⟩
  rw [E₀.actualStrength_eq R order p C i a d ξ]
  exact (funded d ⟨Real.sqrt_nonneg _,hd.trans (min_le_right _ _)⟩ i a ξ hz).le

end ReachedPhysicalCoefficients

#print axioms ReachedGaussianPartition.admitsBand_on_feedback_balls
#print axioms exists_reached_gaussian_partition_with_width
#print axioms ReachedGaussianPartition.fixed_source_positive_band_remainder
#print axioms ReachedGaussianPartition.admitsBand_of_fixed_threshold
#print axioms ReachedGaussianPartition.admitted_positive_band_remainder
#print axioms ReachedGaussianTarget.admitted_plan_rows
#print axioms ReachedGaussianTarget.admitted_plan_rows_at_floor
#print axioms ReachedGaussianTarget.coefficient_sheet_damping
#print axioms power_spatial_jet_on_slab_at_floor
#print axioms ReachedGaussianTarget.coefficient_material_slab
#print axioms ReachedGaussianPartition.band_plan_admission
#print axioms ReachedGaussianPartition.band_stage_offset_buffer
#print axioms ReachedGaussianTarget.coefficient_full_width_jet_price
#print axioms ReachedGaussianPartition.positive_band_observation_remainder
#print axioms ReachedGaussianPartition.positiveBandMean_eq
section
variable {names}

section PurchasedFlightSource
open scoped NNReal
open CriticalEmbedding.NewBatch09 Endpoint GaussianPrimary MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Upgrade
  Convergence Convergence.Smoothing Installation.TerminalShapeBudget Correction.Phase1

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
local notation:max "preparedᶠ" i:arg y:arg start:arg => alignNativeWindow ({start with t:=τ,eOld:=cap}:Local)
  y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))
local notation:max "fundedᶠ" i:arg y:arg start:arg => workAt i (preparedᶠ i y start) (fun _=>fund) (fun _=>pulseWidth)
local notation:max "roomBaseᶠ" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a/8)
local notation:max "frameᶠ" a:arg i:arg w:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
  place.smooth hh place.immersive place.door rooms names seeds width αₑ pulseWidth αp doors a (pullₑ i) (w).point
local notation "stateᶠ" => PhysicalIterationState (n:=n) (M:=M)
local notation:max "stampᶠ" c:arg e:arg x:arg => ((extChartAt IM c) x,centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x,
  nominalPulseRepresentative ((pulseWidth:ℝ)⁻¹*(innerData).pulsePhase x))
local notation:max "kernelᶠ" e:arg x:arg => materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (electionRawDecode (n := n) q)
  (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) e x,speedₑ x)


/-- The unnormalised Haar mass of one purchased angular anchor. -/
def OriginalTerminalTemplates.Anchors.anchorSheetMass {i:«ι»} (key:anchors.Label i true) : ℝ :=
  let adr:=anchors.frozen key
  let sheet:=adr.haarSheet (registry:=book)
  let arity:=adr.haarArity (registry:=book)
  (laws i sheet arity).real (bodies i sheet arity)

/-- The bound is chosen before the active subset, its observations and all
band widths. It includes the inverse masses used in the unused factors of
the common product law. -/
def OriginalTerminalTemplates.Anchors.productMassBase : ℝ :=
  1+∑i:«ι»,∑l:anchors.Label i true,max (anchors.anchorSheetMass l) (anchors.anchorSheetMass l)⁻¹

def OriginalTerminalTemplates.Anchors.productMassFee : ℝ :=
  anchors.productMassBase^(∑i:«ι»,Fintype.card (anchors.Label i true))

theorem OriginalTerminalTemplates.Anchors.productMassBase_spec :
    1≤anchors.productMassBase ∧ ∀i,∀l:anchors.Label i true,
      anchors.anchorSheetMass l≤anchors.productMassBase ∧ (anchors.anchorSheetMass l)⁻¹≤anchors.productMassBase := by
  classical
  let weight:=fun (i:«ι») (l:anchors.Label i true)=>max (anchors.anchorSheetMass l) (anchors.anchorSheetMass l)⁻¹
  have nn (i:«ι») (l:anchors.Label i true) : 0≤weight i l :=
    (ENNReal.toReal_nonneg : 0≤anchors.anchorSheetMass l).trans (le_max_left _ _)
  have each (i:«ι») : 0≤∑l,weight i l := Finset.sum_nonneg (fun l _=>nn i l)
  have total:0≤∑i:«ι»,∑l,weight i l:=Finset.sum_nonneg (fun i _=>each i)
  have cap:anchors.productMassBase=1+∑i:«ι»,∑l,weight i l:=rfl
  rw [cap]
  refine ⟨by linarith,?_⟩
  intro i l
  have one:=Finset.single_le_sum (f:=weight i) (fun l _=>nn i l) (Finset.mem_univ l)
  have two:=Finset.single_le_sum (f:=fun i=>∑l,weight i l) (fun i _=>each i) (Finset.mem_univ i)
  have bd:weight i l≤1+∑i:«ι»,∑l,weight i l:=by linarith
  exact ⟨(le_max_left _ _).trans bd,(le_max_right _ _).trans bd⟩

theorem OriginalTerminalTemplates.Anchors.productMassFee_one : 1≤anchors.productMassFee :=
  one_le_pow₀ anchors.productMassBase_spec.1

/-- Both the law used by the physical offset integral and the scalar
multiplying the selected intensity are controlled by the same finite book. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.product_mass_bounds
    {i:«ι»} {x:M} (hx:x∈(extChartAt IM (chart i)).source)
    (stamp:HeldChartMark Model (n/20)) (ker:Set (Old x))
    (frame:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]Nrm u)
    {F:M→Target} {e:OpenPartialHomeomorph M Model} {σ:ℝ} {y:Model}
    {N:NormalMeanChart Vg qFrame F e σ} {packet:MaterialHaarRoom (laws i) (bodies i) N y}
    {angularScale:ℝ} (menu:anchors.HaarMenu hx stamp ker frame packet angularScale)
    (haar:∀j,(laws i (packet.sheet j) (packet.arity j)).IsAddHaarMeasure)
    (compact:∀j,IsCompact (bodies i (packet.sheet j) (packet.arity j))) :
    (compactMaterialHaar packet.commonBody packet.commonHaar).real univ≤anchors.productMassFee ∧
      ∀j,(packet.density j:ℝ)≤anchors.productMassFee := by
  classical
  let mass:=fun j:Fin packet.count=>(laws i (packet.sheet j) (packet.arity j)).real
    (bodies i (packet.sheet j) (packet.arity j))
  have equal (j:Fin packet.count) : mass j=anchors.anchorSheetMass (menu.index j).val:=by
    dsimp only [mass,OriginalTerminalTemplates.Anchors.anchorSheetMass]
    rw [menu.sheet_eq j,menu.arity_eq j]
  let base:=anchors.productMassBase
  have cap:=anchors.productMassBase_spec
  have bf (s:Finset (Fin packet.count)) (f:Fin packet.count→ℝ) (pos:∀j,0≤f j) (bd:∀j,f j≤base) :
      ∏j∈s,f j≤anchors.productMassFee:=by
    calc
      _ ≤ ∏_j∈s,base := Finset.prod_le_prod₀ (fun j _=>pos j) (fun j _=>bd j)
      _ = base^s.card := by simp
      _ ≤ _ := pow_le_pow_right₀ cap.1 ((Finset.card_le_univ s).trans (by
        simpa only [Fintype.card_fin] using menu.count_uniform anchors hx stamp ker frame))
  obtain ⟨whole,scales⟩:=packet.product_masses haar compact
  refine ⟨whole.le.trans (bf Finset.univ mass (fun _=>ENNReal.toReal_nonneg) (fun j=>?_)),?_⟩
  · exact (equal j).le.trans (cap.2 i (menu.index j).val).1
  · intro j
    apply (scales j).le.trans (bf (Finset.univ.erase j) (fun k=>(mass k)⁻¹)
      (fun _=>inv_nonneg.mpr ENNReal.toReal_nonneg) (fun k=>?_))
    rw [equal k]
    exact (cap.2 i (menu.index k).val).2

include hh rawSmooth in
/-- Buy one source program at the coarser flight radius. Its original
chart, full Haar menu, low-order kernel and spatial estimates serve
both physical wavelengths. The amplitude ceiling and the raw jet fee
are fixed before the incoming state or any material label is given. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_flight_program (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.WholeHaarFloor δ₁ strength 3 physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (allOrders:∀ J:ℕ,∃ fee>0,book.WholeHaarPrice δ₁ 3 J fee)
    (rate gaussianValue:ℝ) (gaussian:book.GaussianBounds δ₁ 3 rate gaussianValue)
    (gaussianPrices:∀ J:ℕ,∃fee>0,book.GaussianJets δ₁ 3 J fee)
    (geometry:MixedPriceGeometry atlas) (buy:∀ i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (slopePos:0<αt) (slopeOne:αt≤1) (keepFloor:Bool:=false) :
    ∃ scalar>0,∃ angularCap>0,∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (par:PhysicalFeedbackParameters n stage) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      ∃ pJ>0,book.WholeHaarPrice δ₁ 3 J pJ ∧ ∃ jointFee>0,book.GaussianJets δ₁ 3 J jointFee ∧
      let H:=max 1 (tol+Kfast+η)
      let host:=max (max anchors.stemBudget (max H H)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*H)^J)
      let slow:=max columnFee (max readerFee 1)
      1≤slow ∧ ∃ unit:ℝ≥0,
      ∃ entry>0,∀ (a:M),a∈rooms.centers → ∀ (centers:«ι»→Model) (start:Local)
        (small:(terminalWidth:ℝ)≤1) (state:stateᶠ) (low:ℝ),
      PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout
        ((terminalWidth:ℝ)*αt) stage state →
      PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ low stage (quarticFeedbackOrder m₁ returns) state →
      (blocks.block stage).ε=blockExponent stage/2048 →
      state.amplitude≤entry →
      let i := rooms.chart a
      let native := TransferAtlas.ofBufferedScalarAtlas atlas centers terminalWidth small
      let e := native.chart i
      let β := state.width*state.amplitude^(blocks.block stage).ε
      let σ := (terminalWidth:ℝ)*αt
      let Fn := installedPosition Fout state.position σ
      let Din := originalTransferDemand g Fn σ state.amplitude
      let pair := smoothedCorrectionPair (blocks.block stage).grade β native.part native.chart
        native.cutoff state.position Din
      let Fbar := installedPosition Fout pair.1 σ
      let w₀ := fundedᶠ i (centers i) start
      let V := w₀.point ⁻¹' roomBaseᶠ a
      let w := workingShapeWindow w₀ V V
      let frame := frameᶠ a i w
      let f₀ := nativePosition (Fout ∘ (pullₑ i)) (centers i) terminalWidth
      let f₁ := nativePosition (Fbar ∘ (pullₑ i)) (centers i) terminalWidth
      let base := terminalCarrierFrame w frame
      let strength₁ := terminalHeldStrength frame w.C
      let moved := carrierTransportedFrame f₀ f₁ base
      let actual := fun z => (moved z).comp (strength₁ z)
      let field := originalSmoothedPolarOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) j₀ blocks a centers start small stage state
      OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
        (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
        (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a (centers i) start →
      ∀ y:Model,y∈V → ∀ xm:M,∀ hx:xm∈(extChartAt IM (chart i)).source,
      centers i+(terminalWidth:ℝ) • y∈(extChartAt IM (chart i)).target →
      (extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y)=xm →
      OriginalTrueKernelNodes (width:=width) (pulseWidth:=pulseWidth) (names:=names) (place:=place)
        (doors:=doors) (hh:=hh) (g:=g) (atlas:=atlas) (terminalWidth:=terminalWidth)
        (fields:=fields) (spray:=spray) j₀ basis₀ met eb chart laws bodies r i xm hx (field y) (fderiv ℝ field y) →
      let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ i a (centers i) y
      let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U)
        (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q) (seeds:=seeds)
        (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a (centers i) y
      _root_.Dist.dist (physicalShapeJetAt field y) (old,fast)<tol →
      ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength:«ι»→(ℕ⊕ℕ)→ℝ),
      let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
        smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wavelength
      let t:=(1+b)*state.amplitude^(blockExponent stage/2-par.β-par.η)
      let source:=integerFeedbackStressRead j₀ ∘ chartTensorField e pair.2.val
      ∃ R:OriginalSpatialSiteRoom (h:=qFrame) site i j₀ met (laws i) (bodies i) r xm,
        R.center=y ∧ R.radius=t/4 ∧ R.packet.window=Metric.ball y t ∧
        R.normal.row y=field y ∧ fderiv ℝ R.normal.row y=fderiv ℝ field y ∧
        Metric.closedBall R.center (2*R.radius)⊆CenteredGaussianMenu.sourceInterior site i ∧
        (∀ (x:ℝ), (x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          8*state.amplitude^(x/2-par.β)≤R.radius) ∧
        ∃ menu:anchors.HaarMenu hx (stampᶠ (chart i) terminalWidth xm)
          (kernelᶠ terminalWidth xm : Set (Old xm)) (seeds.basis a) R.packet,
          Nonempty (menu.WindowReceipt anchors hx _ _ _ source) ∧
          ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
            (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),
          W.domain=R.packet.window ∧ (∀ (bslow:{t:ℝ // 0<t}), (bslow:ℝ)≤2*t → ∀ Z⊆W.domain,
            WeightedJetBound J bslow Z (R.packet.templateRaw (menu.slots anchors hx _ _ _)) slow) ∧
          R.packet.PolynomialGaussianBounds r rate gaussianValue ∧
          (∀ (bslow:{u:ℝ//0<u}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
            R.packet.JointCoefficientPrice J bslow Z ((J.factorial:ℝ)*jointFee*
              (1+((J:ℝ)+1)*max (r*max angularCap 1) (max (max anchors.stemBudget (max H H)) 2))^J)) ∧
          ((compactMaterialHaar R.packet.commonBody R.packet.commonHaar).real univ≤anchors.productMassFee ∧
            ∀l,(R.packet.density l:ℝ)≤anchors.productMassFee) ∧
          R.active⊆site.obs i ∧ ((blocks.block stage).grade=Checks.outputGrade (blockExponent stage) →
            R.packet.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J
              ⟨Real.sqrt (state.amplitude^blockExponent stage),Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
              scalar (unit:ℝ) (keepFloor:=keepFloor)) ∧ R.ground.cut=physicalGroundCutoff n := by
  obtain ⟨scalar,hscalar,angularCap,capPos,osc,ho,change,Kfast,hfast,chooseRaw⟩:=anchors.first_gaussian_material_and_coefficient_prices (keepFloor:=keepFloor)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
    hγ hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices
  refine ⟨scalar,hscalar,angularCap,capPos,osc,ho,change,Kfast,hfast,?_⟩
  intro stage m₁ par K δread tol η b hη ηle hb enough hhalf hread returns J bought
  obtain ⟨pJ,hpJ,all,jointFee,jfp,gJets,oneSlow,unit,entry,he,use⟩:=
    chooseRaw stage m₁ K δread tol η b hη ηle hb enough hhalf hread bought
  have thresh:=fixedSourceThreshold_spec (by norm_num:0≤(32:ℝ)) par.eta_pos hb
  refine ⟨pJ,hpJ,all,jointFee,jfp,gJets,?_⟩
  intro H host columnFee readerFee slow
  refine ⟨oneSlow,unit,min entry (fixedSourceThreshold 32 par.η b),lt_min he thresh.1,?_⟩
  intro a ha centers start small state low standard highOrder exp paid i native e β σ Fn Din pair Fbar
    w₀ V w frame f₀ f₁ base strength₁ moved actual field columns normals y hy xm hx atChart atPoint
    nodes old fast «near» phase wavelength site t source
  have budget:=le_min_iff.mp paid
  let coarse:=blockExponent stage
  obtain ⟨ht,N,aff,stress,metN,val,der,P,window,original,graph,menu,receipt,W,observed,same,sign,rawJet,damping,joint,pricePlan⟩:=
    use a ha centers start small state low standard highOrder exp budget.1 columns normals y hy
      xm hx atChart atPoint nodes «near» par coarse par.η (Or.inl rfl) par.eta_pos.le (by linarith only [par.eta_pos])
  have size:(1+b)*Real.sqrt (state.amplitude^(coarse-2*par.β-2*par.η))=t:=by
    rw [gaussian_flight_wavelength state.positive]
  rw [size] at ht window observed rawJet joint
  have chartBack:(site.chart i).symm y=xm:=by
    change (atlas.chart i).symm (centers i+(terminalWidth:ℝ) • y)=xm
    exact (congrArg (fun e:PartialEquiv M Model=>e.symm (centers i+(terminalWidth:ℝ) • y)) (charts i)).trans atPoint
  have sourceBall:Metric.closedBall y (t/2)⊆CenteredGaussianMenu.sourceInterior site i:=
    observed_flight_ball_source site chart charts buy i ht observed
  let room:=OriginalSpatialSiteRoom.ofFirstBall (site:=site) (i:=i) N P chartBack stress metN
    menu.radius original (fun j=>isHaar i _ _) (fun j=>compact i _ _) t ht window sourceBall
    (fun z hz=>sign z (by rwa [same]))
  have cash:state.amplitude^par.η*32≤b:=by
    simpa only [one_mul,pow_one] using
      thresh.2.2 state.amplitude 1 state.positive budget.2 one_pos le_rfl 1 le_rfl 32 (by norm_num) le_rfl
  have prices (x:ℝ) (band:x=coarse ∨ x=coarse+2*par.β):8*state.amplitude^(x/2-par.β)≤t/4:=by
    have cmp:coarse≤x:=by rcases band with h|h <;> rw [h] <;> linarith only [par.beta_pos]
    have smaller:=Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (show coarse/2-par.β≤x/2-par.β by linarith)
    have prod:state.amplitude^(coarse/2-par.β-par.η)*state.amplitude^par.η=state.amplitude^(coarse/2-par.β):=by
      rw [←Real.rpow_add state.positive]
      congr 1
      ring
    have scaled:=mul_le_mul_of_nonneg_left cash
      (Real.rpow_nonneg state.positive.le (coarse/2-par.β-par.η))
    rw [←mul_assoc,prod] at scaled
    change 8*state.amplitude^(x/2-par.β)≤(1+b)*state.amplitude^(coarse/2-par.β-par.η)/4
    nlinarith only [scaled,smaller,Real.rpow_nonneg state.positive.le (coarse/2-par.β-par.η)]
  have collar:Metric.closedBall y (2*(t/4))⊆CenteredGaussianMenu.sourceInterior site i:=by
    rwa [show 2*(t/4)=t/2 by ring]
  have activeObs:room.active⊆site.obs i:=by
    intro z hz
    have inside:z∈Metric.closedBall y (2*t):=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith only [ht]:t/4≤2*t))) hz
    exact (observed inside).1
  have earlyAt : P.PolynomialGaussianBounds r rate gaussianValue :=
    (congrArg (fun radius=>P.PolynomialGaussianBounds radius rate gaussianValue) menu.radius).mp damping
  exact ⟨room,rfl,rfl,window,val,der,collar,prices,menu,receipt,W,same,rawJet,earlyAt,joint,
    menu.product_mass_bounds anchors hx _ _ _ room.haar room.compact,activeObs,
    pricePlan geometry slopePos slopeOne par.β par.beta_pos.le par.fine_width phase wavelength,rfl⟩

include hh rawSmooth in
/-- On the reached measured run, choose all original rooms once and form
one finite square partition. Every angular label of both frequency bands
uses that partition, and every retained template keeps its spatial fee. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_partition (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.WholeHaarFloor δ₁ strength 3 physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (allOrders:∀ J:ℕ,∃ fee>0,book.WholeHaarPrice δ₁ 3 J fee)
    (rate gaussianValue:ℝ) (gaussian:book.GaussianBounds δ₁ 3 rate gaussianValue)
    (gaussianPrices:∀ J:ℕ,∃fee>0,book.GaussianJets δ₁ 3 J fee)
    (geometry:MixedPriceGeometry atlas) (buy:∀ i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (slopePos:0<αt) (slopeOne:αt≤1) (keepFloor:Bool:=false) :
    ∃ scalar>0,∃ angularCap>0,∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (par:PhysicalFeedbackParameters n stage) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      ∃ pJ>0,book.WholeHaarPrice δ₁ 3 J pJ ∧ ∃ jointFee>0,book.GaussianJets δ₁ 3 J jointFee ∧
      let H:=max 1 (tol+Kfast+η)
      let host:=max (max anchors.stemBudget (max H H)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*H)^J)
      let slow:=max columnFee (max readerFee 1)
      1≤slow ∧ ∃ unit:ℝ≥0,
      ∃ entry>0,∀ (starts:«ι»→Model→Local) (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard),
      (∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center) ∧
        OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center)) →
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j₀ basis₀ met eb chart laws bodies r request guard hg starts L α₀ tol true →
      ∃ slot:M→M,(∀ xm,slot xm∈rooms.centers) ∧ ∀ centers:«ι»→Model,
      ∃ small:(terminalWidth:ℝ)≤1,∃ caps:ℕ→ℝ,
      (∀k,0<caps k ∧ caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀ (state:stateᶠ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
        state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
        ‖state.low atlas centers terminalWidth‖≤guard →
        PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage
          (quarticFeedbackOrder m₁ returns) state →
        (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤entry →
        ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength:«ι»→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
          smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wavelength
        let t:=(1+b)*state.amplitude^(blockExponent stage/2-par.β-par.η)
        let own:=fun xm:M=>rooms.chart (slot xm)
        ∃ centersOn:M→Model,∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met (laws (own xm)) (bodies (own xm)) r xm,
        ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun xm=>(R xm).radius/2) ∧
          E₀.PhysicalBumps R (t/128) ∧
          (∀J₀ o,∃positive:0<t/128,∀i:↥E₀.labels,
            WeightedJetBound J₀ (⟨t/128,positive⟩:{s:ℝ//0<s}) (site.obs o)
              ((E₀.amplitude R i) ∘ ((site.chart o).symm:Model→M))
              (materialNativeAmplitudePrice atlas geometry J₀)) ∧
          (∀ (H₁:ReachedGaussianTarget R E₀) (order k:ℕ) (scalar₀:ℝ) (i:↥E₀.labels)
              (v:{s:ℝ//0<s}),(v:ℝ)≤2*t → ∀Z⊆(E₀.equation R i).domain,∀ targetFee:ℝ,
              WeightedJetBound J v Z (H₁.chartRead i) targetFee → ∀l:Fin (R i.val).packet.count,
              WeightedJetBound J v Z (H₁.densityRead R E₀ order k scalar₀ i l)
                (2^J*((J.factorial:ℝ)*materialSheetPrice (StrongDual ℝ Vg) n
                   (∑j:«ι»,Fintype.card (anchors.Label j true))
                   (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1)
                   (γ/2) (half_pos hγ) J*slow^J)*max ‖if k=0 then scalar₀ else 0‖ targetFee)) ∧
          (∀ xm,(R xm).center=centersOn xm ∧ (R xm).radius=t/4 ∧ (R xm).packet.window=Metric.ball (centersOn xm) t ∧
              (R xm).ground.cut=physicalGroundCutoff n) ∧
          (∀(order:ℕ) (x:ℝ),(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
            Real.sqrt (state.amplitude^x)≤1 ∧ ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
          (((blocks.block stage).grade=Checks.outputGrade (blockExponent stage)) →
            ∀ (order:ℕ) (i:↥E₀.labels),let N:=E₀.equation R i;let A:=E₀.cover R i;let G:=E₀.gaussian R order i
              let v:{s:ℝ//0<s}:=⟨Real.sqrt (state.amplitude^blockExponent stage),
                Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
              ForcingJet J v N.domain (N.domain∩site.obs (own i.val))
                (N.materialMeanDifference A (E₀.table R order i) site.demand scalar 0) (unit:ℝ) ∧
              ∀ (a:Fin (R i.val).packet.count) (z:N.domain),
                0<(E₀.sharedTargets R order scalar 0).intensities R E₀ 0 scalar i z
                  (G.labels z a).1 (G.labels z a).2) ∧
          ∀xm:M,let a:=slot xm;let i:=own xm;let y:=centersOn xm
            let old:=originalPolarTerminalModel (width:=width) (pulseWidth:=pulseWidth) (names:=names)
              (rooms:=rooms) (U:=U) (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
              (q:=q) (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ i a (centers i) y
            let fast:=originalPolarFastOperator (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
              (U:=U) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray)
              (q:=q) (seeds:=seeds) (terminalWidth:=terminalWidth) j₀ basis₀ (chart i) a (centers i) y
            ∃ hx:xm∈(extChartAt IM (chart i)).source,
              ∃ menu:anchors.HaarMenu hx (stampᶠ (chart i) terminalWidth xm)
                (kernelᶠ terminalWidth xm:Set (Old xm)) (seeds.basis a) (R xm).packet,
                Nonempty (menu.WindowReceipt anchors hx _ _ _
                  (integerFeedbackStressRead j₀ ∘ chartTensorField (site.chart i) site.demand.val)) ∧
                ∃ W:menu.TemplateWindow anchors hx _ _ _ (old,fast) 3
                  (max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1) (γ/2),
                W.domain=(R xm).packet.window ∧ (∀ bslow:{u:ℝ//0<u},(bslow:ℝ)≤2*t →
                  ∀ Z⊆W.domain,WeightedJetBound J bslow Z
                    ((R xm).packet.templateRaw (menu.slots anchors hx _ _ _)) slow) ∧
                (R xm).packet.PolynomialGaussianBounds r rate gaussianValue ∧
                (∀ (bslow:{u:ℝ//0<u}),(bslow:ℝ)≤2*t → (bslow:ℝ)≤1 → ∀ Z⊆W.domain,
                  (R xm).packet.JointCoefficientPrice J bslow Z ((J.factorial:ℝ)*jointFee*
                    (1+((J:ℝ)+1)*max (r*max angularCap 1) (max (max anchors.stemBudget (max H H)) 2))^J)) ∧
                ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤anchors.productMassFee ∧
                  ∀l,((R xm).packet.density l:ℝ)≤anchors.productMassFee) ∧
                (R xm).active⊆site.obs i ∧ ((blocks.block stage).grade=Checks.outputGrade (blockExponent stage) →
                  (R xm).packet.PhysicalMeanPrice (menu.slots anchors hx _ _ _) site i J
                    ⟨Real.sqrt (state.amplitude^blockExponent stage),Real.sqrt_pos.2 (Real.rpow_pos_of_pos state.positive _)⟩
                    scalar (unit:ℝ) (keepFloor:=keepFloor)) := by
  classical
  obtain ⟨scalar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,chooseFirst⟩:=anchors.first_spatial_flight_program (keepFloor:=keepFloor)
    (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
    (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
    (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
    (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
    hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
    hγ hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices geometry buy slopePos slopeOne
  refine ⟨scalar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,?_⟩
  intro stage m₁ par K δread tol η b hη ηle hb enough hhalf hread returns J bought
  obtain ⟨pJ,posJ,all,jointFee,jfp,gJets,oneSlow,unit,entry,he,each⟩:=
    chooseFirst stage m₁ par K δread tol η b hη ηle hb enough hhalf hread bought
  refine ⟨pJ,posJ,all,jointFee,jfp,gJets,?_⟩
  intro H host columnFee readerFee slow
  let exponent:=blockExponent stage/2-par.β-par.η
  have exponentPos:0<exponent:=by
    have coarse:=gaussian_flight_exponent par (x:=blockExponent stage) (loss:=par.η) (Or.inl rfl)
      (by linarith only [par.eta_pos] : par.η≤2*par.η)
    dsimp [exponent]
    linarith only [coarse,blockExponent_pos stage]
  have guardFee:=fixedSourceThreshold_spec (by positivity : 0≤1+b) exponentPos (by norm_num:0<(128:ℝ))
  refine ⟨oneSlow,unit,min entry (fixedSourceThreshold (1+b) exponent 128),lt_min he guardFee.1,?_⟩
  intro starts request guard hg initials signed
  obtain ⟨slot,hslot,states⟩:=signed
  refine ⟨slot,fun xm=>(hslot xm).1,?_⟩
  intro centers
  obtain ⟨small,caps,capsPos,capsZero,firstBudget,reference,points⟩:=states centers
  refine ⟨small,caps,capsPos,capsZero,firstBudget,reference,?_⟩
  intro state standard amplitude withinBudget low highOrder exp paid phase wavelength site t own
  have under:state.amplitude≤entry:=paid.trans (min_le_left _ _)
  have tpos:0<t:=mul_pos (by positivity) (Real.rpow_pos_of_pos state.positive _)
  have t_le:t≤128:=by
    have limit:=guardFee.2.2 state.amplitude 1 state.positive (paid.trans (min_le_right _ _))
      one_pos le_rfl 1 le_rfl (1+b) (by positivity) le_rfl
    change (1+b)*state.amplitude^exponent≤128
    simpa only [pow_one,one_mul,mul_one,mul_comm] using limit
  choose y coord hx reached using points
  let get (xm:M) :=
    let a:=slot xm
    let i:=own xm
    have member:a∈rooms.centers:=(hslot xm).1
    have target:centers i+(terminalWidth:ℝ) • y xm∈(extChartAt IM (chart i)).target:=by
      rw [coord xm]
      simpa only [show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)] using (extChartAt IM (chart i)).map_source (hx xm)
    have back:(extChartAt IM (chart i)).symm (centers i+(terminalWidth:ℝ) • y xm)=xm:=by
      rw [coord xm,show (atlas.chart i) xm=(extChartAt IM (chart i)) xm from
        congrArg (fun e:PartialEquiv M Model=>e xm) (charts i)]
      exact (extChartAt IM (chart i)).left_inv (hx xm)
    have inner:centers i+(terminalWidth:ℝ) • y xm∈roomBaseᶠ a:=by
      rw [coord xm]
      exact (hslot xm).2
    have info:=reached xm stage state standard amplitude withinBudget low
    have cols:=initials a member (centers i)
    each a member centers (starts i (centers i)) small state guard standard highOrder exp under
      cols.2 cols.1 (y xm) inner xm (hx xm) target back info.2.1.2 info.2.2 phase wavelength
  let R:=fun xm:M=>(get xm).choose
  have report (xm:M):=(get xm).choose_spec
  obtain ⟨E₀,kept,bumps⟩:=exists_reached_gaussian_partition_on_flight R (t/128)
    (by positivity) (by linarith only [t_le]) (fun x=>by rw [(report x).2.1]; ring)
  refine ⟨y,R,E₀,kept,bumps,?_,?_,?_,?_,?_,?_⟩
  · intro J₀ o
    exact E₀.physical_amplitude_observer R (t/128) bumps small J₀ o (site.obs o)
      (observed_inside_physical_source site chart charts buy o)
  · intro H₁ order k scalar₀ i v fits Z inRoom targetFee target
    obtain ⟨_,_,_,_,_,_,_,menu,_,W,equals,rawPrice,_,_,_,_,_,_⟩:=report i.val
    let slots:=menu.slots anchors (hx i.val) _ _ _
    have legal:(E₀.equation R i).domain⊆W.domain:=by rw [equals]; exact (R i.val).subset
    have count: Fintype.card menu.active≤∑j:«ι»,Fintype.card (anchors.Label j true):=by
      have eqn:Fintype.card (Fin (Fintype.card ↥menu.active))=Fintype.card (Fin (R i.val).packet.count):=
        Fintype.card_congr slots
      simp only [Fintype.card_fin] at eqn
      exact eqn.le.trans (menu.count_uniform anchors (hx i.val) _ _ _)
    exact H₁.densityRead_paid R E₀ order k scalar₀ i slots _ count _ (γ/2) (half_pos hγ) J v Z
      inRoom slow targetFee oneSlow (fun z hz=>W.cost z (legal hz))
      (fun z hz a u hu=>W.margin z (legal hz) a u hu) (rawPrice v fits Z (inRoom.trans legal)) target
  · intro xm
    obtain ⟨center,rad,win,_,_,_,_,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan,cut⟩:=report xm
    exact ⟨center,rad,win,cut⟩
  · intro order x band
    have lower:0<x:=by rcases band with h|h <;> rw [h] <;> linarith only [blockExponent_pos stage,par.beta_pos]
    have done:Real.sqrt (state.amplitude^x)≤1:=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      exact Real.rpow_le_one state.positive.le state.small.le (by positivity)
    refine ⟨done,?_⟩
    intro i a
    have full:∀j:↥E₀.labels,Metric.closedBall (R j.val).center (2*(R j.val).radius)⊆
        CenteredGaussianMenu.sourceInterior site (own j.val):=fun j=>(report j.val).2.2.2.2.2.1
    obtain ⟨capEq,cut,_⟩:=E₀.band_geometry_on_original_balls R order kept full i a
    have price:=((report i.val).2.2.2.2.2.2.1) x band
    have dLe:Real.sqrt (state.amplitude^x)≤state.amplitude^(x/2-par.β):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul state.positive.le]
      apply Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      linarith only [par.beta_pos]
    have capOk:state.amplitude^(x/2-par.β)≤((E₀.gaussian R order i).plan a).tube.cap:=by
      rw [capEq]
      linarith only [price]
    have offset:=mul_le_mul_of_nonneg_left cut (Real.rpow_nonneg state.positive.le (x/2-par.β))
    refine ⟨done,dLe.trans capOk,capOk,?_⟩
    rw [congrFun kept i.val]
    nlinarith only [offset,price]
  · intro grade order i N A G v
    obtain ⟨center,rad,win,val,der,collar,price,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan,cut⟩:=report i.val
    let part:=materialChartPart (site.chart (own i.val)) (E₀.part i)
    have strictPrice:(R i.val).packet.PhysicalMeanPrice (menu.slots anchors (hx i.val) _ _ _) site (own i.val) J v scalar (unit:ℝ):=by
      have bought:=pricePlan grade
      cases keepFloor with
      | false => exact bought
      | true =>
        intro h N' eqN subset labels _ _ _ _ _ obs A' G' pol' matched
        obtain ⟨f,c,fee'⟩:=bought h N' eqN subset labels obs A' G' pol' matched
        exact ⟨f,fun z hz a hs=>zero_lt_one.trans_le (c z hz a hs),fee'⟩
    have actual:=(R i.val).divided_material_price part (E₀.charts i).1 (E₀.charts i).2.1
      (E₀.charts i).2.2.1 (menu.slots anchors (hx i.val) _ _ _) order J v scalar (unit:ℝ) strictPrice
    refine ⟨actual.1,?_⟩
    intro a z
    change 0<(A z).selected 0 scalar (N.readGlobalMeanTensor (E₀.sharedTargets R order scalar 0).tensorField z.val)
      (G.labels z a).1 (G.labels z a).2
    rw [E₀.sharedTargets_zero R order scalar]
    exact actual.2.1 z (obs z.property) a rfl
  · intro xm a i yy old fast
    obtain ⟨center,rad,win,val,der,collar,price,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan,cut⟩:=report xm
    exact ⟨hx xm,menu,receipt,W,eq,cost,damping,joint,massBound,obs,pricePlan⟩

include hh rawSmooth in
/-- Buy one stage price and a positive entry amplitude before any
realized state. The resulting atlas, physical tensor targets, and
positive intensity polynomials use the same Haar menus for both bands. -/
theorem OriginalTerminalTemplates.Anchors.first_spatial_positive_stages (charts : ∀ i,(atlas.chart i).toPartialEquiv=extChartAt IM (chart i))
    (solve : HistoryCoordinates.solvedWindow «D» raw z m ρ θ d ds δ C code ε)
    (hs : 1≤strength) (rangeχ : ∀ h,Set.range (χ h)⊆Icc 0 1)
    (marked : ∀ h,tsupport (d h)⊆interior {x | χ h x=1})
    (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x)) (rad : ℝ)
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code basis₀ g weight rad)
    (rot : OriginalFourRotation basis₀ «D» raw z m ρ sf θ d ds δ C code ε orderₚ radius₁ B imm q)
    (hd : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d h)) (hsf : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf h))
    (hds : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds h)) (hw : ∀ h,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight h))
    (L α₀:ℝ) (hα:0<α₀) (smoothFout:ContMDiff IM 𝓘(ℝ,Target) ∞ Fout)
    (positive:∀ Q:Vg,Q≠0→0<met Q Q)
    (isHaar:∀ i l k,(laws i l k).IsAddHaarMeasure)
    (compact:∀ i l k,IsCompact (bodies i l k)) (mass:∀ i l k,0<laws i l k (bodies i l k))
    (physical γ M₀ K₀ K₁ price ρ₁:ℝ) (hγ:0<γ) (hM:0≤M₀) (hK:0≤K₁) (hp:0≤price)
    (floor:book.WholeHaarFloor δ₁ strength 3 physical) (value:book.WholeHaarPrice δ₁ 3 0 M₀)
    (one:book.WholeHaarPrice δ₁ 3 1 price) (coordinate:anchors.CoordinateMargin physical γ)
    (zeroJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 0 δ₁ K₀)
    (firstJet:∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
      weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
      (originalCutoffBody atlas chart i) qFrame met 1 ρ₁ K₁)
    (allOrders:∀ J:ℕ,∃ fee>0,book.WholeHaarPrice δ₁ 3 J fee)
    (rate gaussianValue:ℝ) (gaussian:book.GaussianBounds δ₁ 3 rate gaussianValue)
    (gaussianPrices:∀ J:ℕ,∃fee>0,book.GaussianJets δ₁ 3 J fee)
    (geometry:MixedPriceGeometry atlas) (buy:∀ i,originalCutoffBody atlas chart i⊆interior (geometry.window i))
    (slopePos:0<αt) (slopeOne:αt≤1) (ratePos:0<rate) :
    ∃ scalar>0,∃ angularCap>0,∃ osc>0,(‖met.symm.toContinuousLinearMap‖*K₁)*(price+M₀)*osc<γ/2 ∧
    ∃ Kfast>0,∀ (stage m₁:ℕ) (par:PhysicalFeedbackParameters n stage) (K δread tol η b:ℝ), 0<η → η≤osc → 0<b → η+tol≤δread → δread≤δ₁/2 → δread≤ρ₁ →
      let returns := nativeGridFeedbackDepth n stage
      let J := quarticFeedbackBase m₁ returns (0:Fin 2).castSucc+3
      (∀ i,NominalMeanReaderJetsAt basis₀ «D» raw z m ρ sf θ d ds ε δ C code
        weight (fun _ _=>1) B spray q (fun h x=>(fields.2.1 h x).2) (chart i) j₀ g
        (originalCutoffBody atlas chart i) qFrame met (J+513) δread K) →
      ∃ pJ>0,book.WholeHaarPrice δ₁ 3 J pJ ∧ ∃ jointFee>0,book.GaussianJets δ₁ 3 J jointFee ∧
      let H:=max 1 (tol+Kfast+η)
      let host:=max (max anchors.stemBudget (max H H)) 2
      let columnFee:=(J.factorial:ℝ)*pJ*(1+((J:ℝ)+1)*host)^J
      let readerFee:=‖met.symm.toContinuousLinearMap‖*((J.factorial:ℝ)*K*(1+((J:ℝ)+1)*H)^J)
      let slow:=max columnFee (max readerFee 1)
      let count:=∑j:«ι»,Fintype.card (anchors.Label j true)
      let bound:=max M₀ (max (‖met.symm.toContinuousLinearMap‖*K₀) 1)+1
      let joint:=(J.factorial:ℝ)*jointFee*(1+((J:ℝ)+1)*
        max (r*max angularCap 1) (max (max anchors.stemBudget (max H H)) 2))^J
      ∃ tensorPrice≥0,
      let fee:=physicalSolvedSourcePrices atlas geometry j₀ J count
        (‖integerFeedbackStressRead j₀‖*tensorPrice) anchors.productMassFee joint rate gaussianValue
        bound (γ/2) slow scalar ratePos (half_pos hγ)
      ∃ entry>0,∀ (starts:«ι»→Model→Local) (request:ℕ→ℝ) (guard:ℝ) (hg:0<guard),
      (∀ a∈rooms.centers,∀ center:Model,let i:=rooms.chart a
        OriginalPolarInitialNormalsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center) ∧
        OriginalPolarColumnsAt (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
          (hh:=hh) (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
          (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U) (fund:=fund)
          (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) i a center (starts i center)) →
      OriginalRoomSignedIteration (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms)
        (seed:=seed) (hh:=hh) (place:=place) (doors:=doors) (spray:=spray) (q:=q)
        (seeds:=seeds) (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (U:=U)
        (fund:=fund) (cap:=cap) (τ:=τ) (terminalWidth:=terminalWidth) (blocks:=blocks)
        j₀ basis₀ met eb chart laws bodies r request guard hg starts L α₀ tol true →
      ∃ slot:M→M,(∀ xm,slot xm∈rooms.centers) ∧ ∀ centers:«ι»→Model,
      ∃ small:(terminalWidth:ℝ)≤1,∃ caps:ℕ→ℝ,
      (∀k,0<caps k ∧ caps k≤request k) ∧ caps 0=request 0 ∧
      installedQuarticAmplitude atlas blocks caps guard hg=installedQuarticAmplitude atlas blocks request guard hg ∧
      EndpointReferenceTable atlas blocks centers terminalWidth Fout caps guard hg ∧
      ∀ (state:stateᶠ),
        PhysicalIterationStandard atlas centers terminalWidth small blocks.block g Fout ((terminalWidth:ℝ)*αt) stage state →
        state.amplitude≤installedQuarticAmplitude atlas blocks request guard hg →
        state.amplitude≤finiteExitCap atlas blocks caps guard hg stage →
        ‖state.low atlas centers terminalWidth‖≤guard →
        PhysicalCorrectionOrderAt atlas centers terminalWidth blocks.block g Fout αt L α₀ guard stage
          (quarticFeedbackOrder m₁ returns) state →
        (blocks.block stage).ε=blockExponent stage/2048 → state.amplitude≤entry →
        ∀ (phase:«ι»→(ℕ⊕ℕ)→Model→ℝ) (wavelength:«ι»→(ℕ⊕ℕ)→ℝ),
        let site:=physicalMixedSite atlas geometry centers terminalWidth small (blocks.block stage) g Fout
          smoothFout αt slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wavelength
        let t:=(1+b)*state.amplitude^(blockExponent stage/2-par.β-par.η)
        let own:=fun xm:M=>rooms.chart (slot xm)
        ∃ centersOn:M→Model,∃ R:∀xm:M,OriginalSpatialSiteRoom (h:=qFrame) site (own xm) j₀ met
          (laws (own xm)) (bodies (own xm)) r xm,
        ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun xm=>(R xm).radius/2) ∧
          E₀.PhysicalBumps R (t/128) ∧ (∀xm,(R xm).center=centersOn xm ∧ (R xm).radius=t/4) ∧
          (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
            ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
          ∃ wpos:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,wpos⟩
          ∀order:ℕ,let targets:=E₀.sharedTargets R order scalar
          let G:=E₀.gaussian R order
          (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
            WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (targets k).chartRead i z) (fee k).1 ∧
            ∀a,WeightedJetBound (J-k) w O
              (fun z=>(w:ℝ)^k • (targets k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
          ((blocks.block stage).grade=Checks.outputGrade (blockExponent stage) →
            ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
            ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
            (1/2:ℝ)≤∑k:Fin (p+1),d^k.val*(targets k.val).intensities R E₀ k.val scalar i z
              ((G i).labels z a).1 ((G i).labels z a).2) := by
  classical
  obtain ⟨scalar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,program⟩:=
    anchors.first_spatial_partition (keepFloor:=true)
      (width:=width) (pulseWidth:=pulseWidth) (names:=names) (rooms:=rooms) (U:=U) (hh:=hh)
      (place:=place) (seed:=seed) (spray:=spray) (q:=q) (seeds:=seeds) (doors:=doors)
      (rawSmooth:=rawSmooth) (core:=core) (copies:=copies) (fund:=fund) (cap:=cap) (τ:=τ)
      (terminalWidth:=terminalWidth) (blocks:=blocks) charts solve hs rangeχ marked imm rad geom rot
      hd hsf hds hw L α₀ hα smoothFout positive isHaar compact mass physical γ M₀ K₀ K₁ price ρ₁
      hγ hM hK hp floor value one coordinate zeroJet firstJet allOrders rate gaussianValue gaussian gaussianPrices
      geometry buy slopePos slopeOne
  refine ⟨scalar,hscalar,angularCap,capPos,osc,ho,motion,Kfast,hfast,?_⟩
  intro stage m₁ par K δread tol η b hη ηle hb enough hhalf hread returns J bought
  obtain ⟨pJ,posJ,all,jointFee,jfp,gJets,oneSlow,unit,entry,he,each⟩:=
    program stage m₁ par K δread tol η b hη ηle hb enough hhalf hread bought
  refine ⟨pJ,posJ,all,jointFee,jfp,gJets,?_⟩
  intro H host columnFee readerFee slow count bound joint
  obtain ⟨tensorPrice,tp,tensorLaw⟩:=exists_physicalMixedSite_demand_forcingJet_bound
    (κ:=ℕ⊕ℕ) atlas (blocks.block stage).grade J
  refine ⟨tensorPrice,tp,?_⟩
  intro fee
  have finances:=physicalObserverEntry_spec par b atlas.radius hb.le atlas.radius_pos
  have pde:=physicalSharedDensityEntry_spec par b atlas.radius fee J hb.le atlas.radius_pos
  refine ⟨min entry (physicalSharedDensityEntry par b atlas.radius fee J),
    lt_min he pde.1,?_⟩
  intro starts request guard hg initial run
  obtain ⟨slot,member,centersLaw⟩:=each starts request guard hg initial run
  refine ⟨slot,member,?_⟩
  intro centers
  obtain ⟨small,caps,cp,cz,amount,reference,states⟩:=centersLaw centers
  refine ⟨small,caps,cp,cz,amount,reference,?_⟩
  intro state standard amp exit low high exp inEntry phase wavelength site t own
  have oldEntry:=inEntry.trans (min_le_left _ _)
  have inPDE:state.amplitude≤physicalSharedDensityEntry par b atlas.radius fee J:=inEntry.trans (min_le_right _ _)
  have obsEntry:=(pde.2 _ state.positive inPDE).1
  have tailEntry:=inPDE.trans (min_le_right _ _)
  obtain ⟨y,R,E₀,kept,bumps,amplitude,sheets,geometry₀,bandAdmitted,strict,phys⟩:=
    states state standard amp exit low high exp oldEntry phase wavelength
  refine ⟨y,R,E₀,kept,bumps,fun xm=>⟨(geometry₀ xm).1,(geometry₀ xm).2.1⟩,
    fun order x band=>(bandAdmitted order x band).2,bumps.choose,?_⟩
  intro w order stages G
  let hx:=fun xm:M=>(phys xm).choose
  let menu:=fun xm:M=>(phys xm).choose_spec.choose
  let W:=fun xm:M=>(phys xm).choose_spec.choose_spec.2.choose
  have wr (xm:M):=(phys xm).choose_spec.choose_spec.2.choose_spec
  let slots:=fun i:↥E₀.labels=>(menu i.val).slots anchors (hx i.val) _ _ _
  let mN:=fun i:↥E₀.labels=>Fintype.card ↥((menu i.val).active)
  let O:=fun i:↥E₀.labels=>(E₀.equation R i).domain
  have within:(w:ℝ)≤2*t:=by change t/128≤2*t; linarith only [bumps.choose]
  have wOne:(w:ℝ)≤1:=bumps.choose_spec.1
  have inWindow (i:↥E₀.labels):O i⊆(R i.val).packet.window:=(R i.val).subset
  have legal (i:↥E₀.labels):O i⊆(W i.val).domain:=by rw [(wr i.val).1]; exact inWindow i
  have nBound (i:↥E₀.labels):mN i≤count:=by
    have c:=Fintype.card_congr (slots i)
    rw [Fintype.card_fin,Fintype.card_fin] at c
    exact c.le.trans ((menu i.val).count_uniform anchors (hx i.val) _ _ _)
  have report (i:↥E₀.labels):=(wr i.val).2
  have arms:=finances.2 state.amplitude state.positive state.small.le obsEntry state.incomingExponent
    (blocks.block stage).ε exp state.width_le_one (standard.feedback_margin exp)
  have source:∀o,ForcingJet J w (site.chart o).target (site.obs o)
      (chartTensorField (site.chart o) site.demand.val) tensorPrice:=
    tensorLaw geometry centers terminalWidth small (blocks.block stage) rfl g Fout smoothFout αt slopePos slopeOne
      stage par.β par.beta_pos.le par.fine_width state phase wavelength standard.1 arms.2 w arms.1
  have observed (i:↥E₀.labels):O i⊆site.obs (own i.val):=(report i).2.2.2.2.1
  have leading:=E₀.initial_from_physical_demand R order J scalar w tensorPrice observed source
  have computed:=E₀.paid_shared_source_jets R order J scalar (‖integerFeedbackStressRead j₀‖*tensorPrice)
    w w le_rfl wOne bumps small count rate gaussianValue anchors.productMassFee joint bound (γ/2) slow
    ratePos anchors.productMassFee_one (half_pos hγ) oneSlow mN slots nBound
    (fun i=>(geometry₀ i.val).2.2.2) (fun i=>(report i).2.1)
    (fun i=>(report i).2.2.2.1.1) (fun i=>(report i).2.2.2.1.2)
    (fun i z hz=>(W i.val).cost z (legal i hz))
    (fun i z hz a u hu=>(W i.val).margin z (legal i hz) a u hu)
    (fun i=>(report i).1 w within (O i) (legal i))
    (fun i Z subset=>(report i).2.2.1 w within wOne Z (by rw [(wr i.val).1]; exact subset)) leading
  have paid:∀k≤J,∀i:↥E₀.labels,WeightedJetBound (J-k) w (O i)
        (fun z=>(w:ℝ)^k • (stages k).chartRead i z) (fee k).1 ∧
      ∀a,WeightedJetBound (J-k) w (O i) (fun z=>(w:ℝ)^k •
        (stages k).densityRead R E₀ order k scalar i a z) (fee k).2:=computed
  refine ⟨paid,?_⟩
  intro grade p plen
  have floorOne (i:↥E₀.labels) a (z:(E₀.equation R i).domain):
      1≤(stages 0).intensities R E₀ 0 scalar i z ((G i).labels z a).1 ((G i).labels z a).2:=by
    let part:=materialChartPart (site.chart (own i.val)) (E₀.part i)
    have primitive:=(R i.val).divided_material_price_with_floor part (E₀.charts i).1 (E₀.charts i).2.1
      (E₀.charts i).2.2.1 (slots i) order J _ scalar (unit:ℝ) ((report i).2.2.2.2.2 grade)
    let N:=E₀.equation R i
    let A:=E₀.cover R i
    change 1≤(A z).selected 0 scalar (N.readGlobalMeanTensor (stages 0).tensorField z.val)
      ((G i).labels z a).1 ((G i).labels z a).2
    rw [E₀.sharedTargets_zero R order scalar]
    exact primitive.2.1 z (observed i z.property) a rfl
  exact E₀.fixed_positive_density_from_paid_jets R order p stage scalar 1 one_pos par b hb.le w
    state.amplitude state.positive rfl (fun s=>J-(s.val+1)) (fun s=>(fee (s.val+1)).2)
    (physicalSharedTailPrice J fee) (physicalSharedTailPrice_prefix J fee plen)
    floorOne (fun s i a=>(paid _ ((Nat.succ_le_of_lt s.isLt).trans plen) i).2 a) tailEntry

end PurchasedFlightSource

#print axioms OriginalTerminalTemplates.Anchors.HaarMenu.product_mass_bounds
#print axioms ReachedGaussianPartition.physical_amplitude_observer
#print axioms exists_reached_gaussian_partition_on_flight
#print axioms ReachedGaussianTarget.densityRead_in_moving_coordinates
#print axioms ReachedGaussianTarget.densityRead_paid_in_moving_coordinates
#print axioms ReachedGaussianTarget.densityRead_paid
#print axioms fixed_width_masked_slot_price
#print axioms ReachedGaussianPartition.selected_mask_prices
#print axioms physicalDemandJetFee_at_entry
#print axioms ReachedGaussianPartition.shared_density_at_prepaid_entry
#print axioms physicalSharedDensityEntry_spec
#print axioms ReachedGaussianPartition.paid_shared_source_jets
#print axioms ReachedGaussianTarget.normalized_sheet_price
#print axioms ReachedGaussianPartition.feedback_from_native_densities
#print axioms ReachedGaussianPartition.feedback_from_observed_rows
#print axioms ReachedGaussianTarget.paid_native_tensor
#print axioms ReachedGaussianTarget.paid_physical_position
#print axioms ReachedGaussianTarget.paid_contribution_slot
#print axioms ReachedGaussianTarget.paid_taylor_row
#print axioms ReachedGaussianTarget.paid_masked_position
#print axioms ReachedGaussianTarget.paid_integrated_source_from_center
#print axioms OriginalTerminalTemplates.Anchors.first_spatial_positive_stages
#print axioms ReachedGaussianPartition.fixed_positive_density_from_paid_jets
#print axioms ReachedGaussianPartition.initial_from_physical_demand
#print axioms physicalObserverEntry_spec
#print axioms OriginalTerminalTemplates.Anchors.first_spatial_partition
#print axioms OriginalTerminalTemplates.Anchors.first_spatial_flight_program

#print axioms ReachedGaussianPartition.attained_fixed_density_threshold
#print axioms ReachedGaussianPartition.positive_at_fixed_source_threshold
#print axioms ReachedGaussianPartition.attained_previous_prices
#print axioms ReachedGaussianPartition.intensity_polynomial_response
#print axioms ReachedGaussianPartition.sharedTargets_plan_remainder
#print axioms physical_band_room_hermitian_regular
#print axioms ReachedGaussianTarget.truncated_contribution
#print axioms material_table_masked_coefficient
#print axioms material_table_gram_coefficient
#print axioms materialPlanHermitianRead_slots
#print axioms physical_band_plan_hermitian_remainder
#print axioms power_masked_hermitian_remainder
#print axioms power_integrated_observation_remainder
#print axioms physical_band_observation_remainder
#print axioms power_spatial_jet_full_remainder
#print axioms power_cut_packet_mixed
#print axioms cutTranslatedPacketSlot_masked
#print axioms power_integrated_spatial_remainder
#print axioms physical_band_integrated_remainder
#print axioms powerGaussian_table_operator
#print axioms physical_band_cutoff_fits
#print axioms ReachedGaussianPartition.physical_diagonal_placement
#print axioms ReachedGaussianPartition.triangular_physical_leading
#print axioms ReachedGaussianPartition.triangular_positive_band
#print axioms ReachedGaussianPartition.finite_positive_band_observer_price
#print axioms ReachedGaussianPartition.powered_center_off
#print axioms ReachedGaussianPartition.powered_lattice_primary_atoms
#print axioms originalLatticeWeight_hermitian
#print axioms originalLatticeWeight_registered_zero
#print axioms originalLatticeWeight_mixed_formalMean
#print axioms originalLatticeWeight_grid_mean
#print axioms ReachedGaussianPartition.powered_lattice_weight
#print axioms ReachedGaussianPartition.powered_lattice_observer_read
#print axioms physical_band_growing_material
#print axioms ReachedGaussianPartition.sharedTargets_positive_of_initial
#print axioms ReachedGaussianPartition.sharedTargets_band_positions
#print axioms cutTranslatedPacketSlot_tail
#print axioms original_spatial_full_offset_remainder
#print axioms original_integrated_spatial_remainder
#print axioms positive_original_material_tube
#print axioms positive_original_slot_price
#print axioms original_spatial_taylor_on_cutoff
#print axioms gaussian_amplitude_observer_jets
#print axioms ReachedGaussianPartition.sharedTargets_observations

#print axioms nativePositionCoefficient_moving_read

#print axioms positionMassRead_moving_coefficient
#print axioms moving_native_coefficient
#print axioms ReachedGaussianPartition.place_common_tensor
#print axioms ReachedGaussianPartition.sharedTargets_positive
#print axioms ReachedGaussianPartition.sharedTargets_primaries
#print axioms ReachedGaussianPartition.sharedTargets_zero
#print axioms ReachedGaussianPartition.sharedTargets_succ
#print axioms ReachedGaussianTarget.paid_ground_slot
#print axioms ground_parameter_slot_prices
#print axioms OriginalSpatialSiteRoom.gaussian_unit_with_prices
#print axioms ReachedGaussianTarget.coefficient_original_parameters
#print axioms ReachedGaussianTarget.paid_integrated_source
#print axioms ReachedGaussianTarget.admitted_source_envelope
#print axioms ReachedGaussianPartition.sharedTargets_placed
#print axioms ReachedGaussianTarget.contribution_slot
#print axioms materialPatchTensor_regular
#print axioms materialAmplitudeCorrection_regular
#print axioms sampledPositionMoment_regular
#print axioms positionMassRead_masked_slot
#print axioms positionMassDensity_price
#print axioms positionMassDensity_offset
#print axioms materialAmplitudePrimary_gaussian
#print axioms spatialAmplitudeKernel_remainder
#print axioms mixed_divided_strain_observer
#print axioms OriginalSpatialSiteRoom.divided_template_readings
#print axioms OriginalSpatialSiteRoom.divided_table_reads
#print axioms OriginalSpatialSiteRoom.divided_stage_coefficients
#print axioms OriginalSpatialSiteRoom.recursive_intensities
#print axioms OriginalSpatialSiteRoom.positive_grade_price
#print axioms OriginalSpatialSiteRoom.initialCoefficient
#print axioms OriginalSpatialSiteRoom.geometry_prices
#print axioms OriginalSpatialSiteRoom.positive_intensity
#print axioms OriginalSpatialSiteRoom.gaussian_unit
#print axioms exists_reached_gaussian_partition
#print axioms ReachedGaussianPartition.amplitude_data
#print axioms ReachedGaussianPartition.place_tables
#print axioms ReachedGaussianPartition.place_positive_tables
#print axioms ReachedGaussianPartition.charged_site_fixed_moment_error
#print axioms groundFixedWidthSlot_prices
#print axioms ReachedGaussianPartition.unit_fixed_moment_slot
#print axioms ReachedGaussianPartition.occupied_material_cells
#print axioms OriginalNormalMeanIteration.reached_spatial_program
#print axioms exists_original_mixed_price_geometry
#print axioms OriginalNormalMeanState.original_spatial_tables
#print axioms MaterialHaarRoom.elected_spatial_tables
#print axioms MaterialHaarRoom.spatial_table_selected_field
#print axioms MaterialHaarRoom.spatial_table_placed
#print axioms MaterialHaarRoom.spatialEnergy

#print axioms materialProductLaw_project
#print axioms MaterialHaarRoom.common_column

end
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
