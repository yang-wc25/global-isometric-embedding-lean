import CriticalEmbedding.Coefficients.Shape.PositiveSamples
import CriticalEmbedding.Coefficients.Shape.IntegratedTensors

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

private theorem ReachedGaussianPartition.triangleMean_value (order p:ℕ) (C d:ℝ) (hd:0≤d)
    (w:{s:ℝ//0<s}) (bumps:E₀.PhysicalBumps R w) (fee:Fin (p+1)→ℝ) (nn:∀j,0≤fee j)
    (value:∀j i,∀z∈(E₀.equation R i).domain,
      ‖(E₀.triangleFields R order p C j i).field ((site.chart (owner i.val)).symm z)‖≤
        fee j/(w:ℝ)^j.val) (x:M) :
    ‖(E₀.triangleMean R order p C d).field x‖≤
      (physicalMaterialOverlap (n:=n) M L:ℝ)*∑j:Fin (p+1),(d/(w:ℝ))^j.val*fee j := by
  classical
  let F:=E₀.triangleFields R order p C
  let I:=Finset.univ.filter (fun i:↥E₀.labels=>x∈tsupport (E₀.amplitude R i))
  have card:I.card≤physicalMaterialOverlap (n:=n) M L:=by
    obtain ⟨hw,_,_,_,«over»,support,_⟩:=bumps
    have same (i:↥E₀.labels):=(materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (support i)
    change (Finset.univ.filter (fun i:↥E₀.labels=>x∈tsupport (materialSquareAmplitude E₀.amplitudeBase i))).card≤_
    simp_rw [same]
    exact «over» x
  have single (j:Fin (p+1)) (i:↥E₀.labels) : ‖(F j i).field x‖≤
      if x∈tsupport (E₀.amplitude R i) then fee j/(w:ℝ)^j.val else 0 := by
    by_cases hit:x∈tsupport (E₀.amplitude R i)
    · rw [if_pos hit]
      rw [((E₀.amplitude_data R).1 i).2.2.1] at hit
      have loc:=E₀.subordinate i hit
      let e:=site.chart (owner i.val)
      have live:e x∈(E₀.equation R i).domain:=((E₀.buffer i.val).2
        (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp loc.2).le.trans (half_le_self (E₀.buffer i.val).1.le)))).1
      simpa only [e.left_inv loc.1] using value j i (e x) live
    · have off:x∉tsupport (F j i).field:=fun q=>hit
        (E₀.triangleFields_support R order p C j i q)
      have zero:(F j i).field x=0:=
        (notMem_tsupport_iff_eventuallyEq.mp off).eq_of_nhds
      rw [if_neg hit,zero,norm_zero]
  have grade (j:Fin (p+1)) : ‖∑i:↥E₀.labels,(F j i).field x‖≤
      (physicalMaterialOverlap (n:=n) M L:ℝ)*(fee j/(w:ℝ)^j.val) := by
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun i _=>single j i)).trans
    rw [←Finset.sum_filter]
    simpa only [Finset.sum_const,nsmul_eq_mul,I] using
      mul_le_mul_of_nonneg_right (show (I.card:ℝ)≤(physicalMaterialOverlap (n:=n) M L:ℝ) by exact_mod_cast card)
        (div_nonneg (nn j) (pow_nonneg w.property.le _))
  have evaluate : (E₀.triangleMean R order p C d).field x =
      ∑ j:Fin (p+1),d^j.val • ∑i:↥E₀.labels,(F j i).field x := by
    simp only [ReachedGaussianPartition.triangleMean,materialScaledMean,finiteNormalMean,F,
      Finset.sum_apply,Pi.smul_apply]
  rw [evaluate]
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hd _)]
  apply (mul_le_mul_of_nonneg_left (grade j) (pow_nonneg hd _)).trans_eq
  rw [div_pow]
  ring

theorem ReachedGaussianPartition.triangleMean_observation_from_paid_sources
    (order p J depth:ℕ) (enough:J+1+p≤depth) (C:ℝ)
    (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (count:ℕ) (counts:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    (rate value mass joint:ℝ) (positive:0<rate)
    (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value) (mpos:1≤mass)
    (B K:ℝ) (hK:0≤K) (fee:ℕ→ℝ×ℝ) :
    let A:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (J+1+1)
    let V:=nativeMaterialCoefficientPrice n count (J+1) 0 A mass joint rate value positive
    let Kgeo:=normalMeanGeometryPrice n J ((1+‖materialEntryDecode tensor‖*K)⁻¹)
      (∑l:Fin h,‖physicalNormalColumnRead tensor l‖*B) 2
    let q:=fun j:Fin (p+1)=>(2:ℝ)^(J+1)*(2^(J+1)*A*A)*(fee j.val).1+
      ‖integerFeedbackStressRead tensor‖*((1+mass*|(fee j.val).2|)*V)
    let PV:=fun j:Fin (p+1)=>|K*q j|
    let PJ:=fun j:Fin (p+1)=>|Kgeo*(‖normalMeanStressReader tensor‖*q j)|
    (∀i:↥E₀.labels,WeightedJetBound (J+1) w (R i.val).active (R i.val).normal.row B ∧
      WeightedJetBound (J+1) w (R i.val).active (R i.val).normal.frame 2 ∧
      (∀z∈(R i.val).active,FullMetricRowJetPrice metric 0 K ((R i.val).normal.row z))) →
    (∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀i:↥E₀.labels,∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀i:↥E₀.labels,∀Z⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice depth w Z joint) →
    (∀j≤depth,∀i:↥E₀.labels,
      WeightedJetBound (depth-j) w (E₀.equation R i).domain
        (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).chartRead i z) (fee j).1 ∧
      ∀a,WeightedJetBound (depth-j) w (E₀.equation R i).domain
        (fun z=>(w:ℝ)^j • (E₀.sharedTargets R order C j).densityRead R E₀ order j C i a z) (fee j).2) →
    ∀ d:ℝ,0≤d → ∀ b:L,∀ z∈site.obs b,
      let base:=(physicalMaterialOverlap (n:=n) M L:ℝ)*∑j:Fin (p+1),(d/(w:ℝ))^j.val*PV j
      let vel:=(((physicalMaterialOverlap (n:=n) M L:ℝ)*(normalMeanChartPrice site J:ℝ))/(w:ℝ))*
        ∑j:Fin (p+1),(d/(w:ℝ))^j.val*PJ j
      let f:=(E₀.triangleMean R order p C d).field ∘ ((site.chart b).symm:Model→M)
      (∀ k≤J,(w:ℝ)^k*‖iteratedFDeriv ℝ (k+1) f z‖≤vel) ∧
      ∀ m, m+2≤J → ∀ δ:ℝ, 0≤δ → δ≤w →
        meanObservationPrice f z m δ ≤ max base (((m+3:ℕ):ℝ)*vel) := by
  classical
  intro A V Kgeo q PV PJ shape lawMass sheetMass gaussian all d hd b z hz base vel f
  have both (j:Fin (p+1)) (i:↥E₀.labels) :
      (∀y∈(E₀.equation R i).domain, ‖(E₀.triangleFields R order p C j i).field
        ((site.chart (owner i.val)).symm y)‖≤PV j/(w:ℝ)^j.val) ∧
      ForcingJet J w (E₀.equation R i).domain (E₀.equation R i).domain
        (fderiv ℝ ((E₀.triangleFields R order p C j i).field ∘ ((site.chart (owner i.val)).symm:Model→M)))
        (PJ j/(w:ℝ)^(j.val+1)) := by
    have hj:j.val≤depth:=by have hj₀:=j.isLt; omega
    have read:=E₀.triangle_material_source_pair R order p J depth enough C i j w one bumps siteSmall
      count (counts i) (cut i) rate value mass joint positive (early i) mpos fee
      (lawMass i) (sheetMass i) (gaussian i) (all j.val hj i)
    have u:=E₀.triangleField_native_from_room R order p J C i j w bumps siteSmall B K
      (fee j.val).1 ((1+mass*|(fee j.val).2|)*V) hK
      (shape i).1 (shape i).2.1 (shape i).2.2 read.1 read.2
    refine ⟨fun y hy=>(u.1 y hy).trans
      (div_le_div_of_nonneg_right (le_abs_self _) (pow_nonneg w.property.le _)),?_⟩
    refine ⟨u.2.smooth,u.2.budget.1,
      div_nonneg (abs_nonneg _) (pow_nonneg w.property.le _),?_⟩
    intro k hk y hy
    exact (u.2.budget.2.2 k hk y hy).trans
      (div_le_div_of_nonneg_right (le_abs_self _) (pow_nonneg w.property.le _))
  have zero:‖f z‖≤base:=E₀.triangleMean_value R order p C d hd w bumps PV (fun j=>abs_nonneg _)
    (fun j i=>(both j i).1) ((site.chart b).symm z)
  have next (k:ℕ) (hk:k≤J) : (w:ℝ)^k*‖iteratedFDeriv ℝ (k+1) f z‖≤vel :=
    E₀.spatialGradeSum_observed R p J d hd w w one bumps (E₀.triangleFields R order p C) PJ
      (fun j=>abs_nonneg _) (E₀.triangular_physical_leading_with_germs R order p C).choose_spec.1
      (fun j i=>(both j i).2) b z hz k hk
  refine ⟨next,?_⟩
  intro m hm δ hδ within
  unfold meanObservationPrice
  apply max_le_max zero
  calc
    _≤∑ _j:Fin (m+3),vel := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_iteratedFDeriv_fderiv]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ within j.val) (norm_nonneg _)).trans
        (next j.val (by have hj:=j.isLt; omega))
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

private theorem ReachedGaussianPartition.continuous_primary_balance (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (d:ℝ) (o:L) :
    let ob:=site.chart o
    let leading:=chartTensorField ob site.demand.val-chartTensorField ob
      (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
    let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
    EqOn (physical-leading) (fun z=>∑i:↥E₀.labels,E₀.observedRoomTriangle R order p C par band i o d z)
      ob.target := by
  classical
  intro ob leading physical
  let stages:=E₀.sharedTargets R order C
  let field:=fun i:↥E₀.labels=>E₀.observedRoomTriangle R order p C par band i o d
  have same:EqOn (physical-leading) (fun z=>∑i,field i z) ob.target:=by
    intro z hz
    have eqn:=((E₀.triangular_physical_leading_with_germs R order p C).choose_spec.2.2 d o).1 hz
    change physical z-leading z=_
    rw [show leading z=∑j:Fin (p+1),d^j.val • ∑l∈Finset.range (p-j.val+1),d^l •
      ∑i:↥E₀.labels,chartTensorField ob ((stages j.val).contribution R E₀ order j.val l C i).val z from eqn]
    dsimp only [physical,field,ReachedGaussianPartition.observedRoomTriangle]
    rw [Finset.sum_sub_distrib]
    congr 1
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
  exact same

/-- The error in the positive continuous Gaussian primary is measured
against the original demand minus the linear strain of the placed normal
field. Only the support multiplicity of the elected partition enters the
observer price. -/
theorem ReachedGaussianPartition.positive_primary_observer_price (order p N J:ℕ)
    (orderPaid:N+p+5≤J) (C:ℝ) (count:ℕ) (counted:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass joint:ℝ) (mpos:1≤mass) (prices:ℕ→ℝ) :
    let stages:=E₀.sharedTargets R order C
    let d:=Real.sqrt (h^x)
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let ν:=2*par.β/x
    let basisFee:=fun ab:Fin n×Fin n=>physicalTriangleBasisFee p N count ab.1 ab.2 amp mass joint
      rate value ν positive (physical_band_radius par band).1 prices
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
    let observerFee:=(physicalMaterialOverlap (n:=n) M L:ℝ)*materialTensorPullbackPrice N A*
      (‖materialSlotAssembler (n:=n)‖*∑ab,|basisFee ab|)
    (∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀i:↥E₀.labels,∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀i:↥E₀.labels,∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice J w K joint) →
    (∀i:↥E₀.labels,∀j≤p,∀a,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    (∀i:↥E₀.labels,∀a,E₀.admitsBand R order par x h i a)→d≤w →
    (∀i:↥E₀.labels,∀a,∀z∈closedBall (R i.val).center (E₀.width i.val),
      0≤E₀.actualStrength R order p C i a d z) →
    ∀o:L,let ob:=site.chart o
    let leading:=chartTensorField ob site.demand.val-chartTensorField ob
      (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
    let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
    WeightedJetBound N w (CenteredGaussianMenu.sourceInterior site o) (physical-leading)
      ((d/(w:ℝ))^(p+1)*observerFee) := by
  classical
  intro stages d amp ν basisFee A observerFee lawMass sheetMass gaussian weights bandAdmitted within floorAt o ob leading physical
  let Z:=CenteredGaussianMenu.sourceInterior site o
  let field:=fun i:↥E₀.labels=>E₀.observedRoomTriangle R order p C par band i o d
  let base:=(d/(w:ℝ))^(p+1)*(‖materialSlotAssembler (n:=n)‖*∑ab,|basisFee ab|)
  let fee:=materialTensorPullbackPrice N A*base
  have Ann:1≤A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose_spec.1
  have dn:0≤d:=Real.sqrt_nonneg _
  have nn:0≤fee:=mul_nonneg (materialTensorPullbackPrice_pos N Ann).le
    (mul_nonneg (pow_nonneg (div_nonneg dn w.property.le) _) (mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg (fun ab _=>abs_nonneg _))))
  have target:Z⊆ob.target:=fun _ hz=>(interior_subset hz).1
  have native (i:↥E₀.labels):WeightedJetBound N w (ball (R i.val).center (E₀.width i.val/2))
      (E₀.roomTriangleError R order p C par band i d) base:=
    E₀.room_tensor_triangle_price R order p N J orderPaid C i count (counted i) (cut i) par band
      hh rate value positive (early i) w one bumps siteSmall mass joint mpos prices (lawMass i)
      (sheetMass i) (gaussian i) (weights i) (bandAdmitted i) within (floorAt i)
  have per (i:↥E₀.labels):WeightedJetBound N w Z (field i) fee:=by
    refine ⟨nn,?_⟩
    intro k hk z hz
    by_cases live:ob.symm z∈tsupport (E₀.amplitude R i)
    · exact (E₀.observed_triangle_at R order p C par band hh i o w one siteSmall N base
        (bandAdmitted i) (floorAt i) (native i) z hz live).2 k hk z (mem_singleton z)
    · have «near»:=E₀.observed_triangle_off R order p C par band i o d z (target hz) live
      have zero:iteratedFDeriv ℝ k (field i) z=0:=by
        simpa only [iteratedFDeriv_zero,Pi.zero_apply] using («near».iteratedFDeriv ℝ k).eq_of_nhds
      rw [zero,norm_zero,mul_zero]
      exact nn
  obtain ⟨hw,small,inner,covered,overlap,support,form⟩:=bumps
  have total:=weighted_jet_sum_overlap field ob.open_target
    (fun i=>E₀.observed_triangle_regular R order p C par band hh i o (bandAdmitted i) (floorAt i))
    target w N (physicalMaterialOverlap (n:=n) M L) per nn (by
      intro z hz
      let patch:=fun i:↥E₀.labels=>materialPhysicalBump (site.chart (owner i.val)) (R i.val).center
        (⟨(w:ℝ),hw⟩:{s:ℝ//0<s})
      apply le_trans (b:=((Finset.univ:Finset ↥E₀.labels).filter (fun i=>ob.symm z∈tsupport (patch i))).card)
      · apply Finset.card_le_card
        intro i hi
        have live:ob.symm z∈tsupport (E₀.amplitude R i):=by
          by_contra gone
          have «near»:=E₀.observed_triangle_off R order p C par band i o d z (target hz) gone
          exact (notMem_tsupport_iff_eventuallyEq.mpr «near») (Finset.mem_filter.mp hi).2
        have same:tsupport (E₀.amplitude R i)=tsupport (patch i):=
          (materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (support i)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,same ▸ live⟩
      · exact overlap (ob.symm z))
  have same:=E₀.continuous_primary_balance R order p C par band d o
  have costs:(physicalMaterialOverlap (n:=n) M L:ℝ)*fee=(d/(w:ℝ))^(p+1)*observerFee:=by
    dsimp only [fee,base,observerFee]
    ring
  refine ⟨costs ▸ total.1,?_⟩
  intro k hk z hz
  have «near»:=eventuallyEq_of_mem (ob.open_target.mem_nhds (target hz)) same
  rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds,←costs]
  exact total.2 k hk z hz

private def ReachedGaussianPartition.chargedGridErrorForm (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (d:ℝ) (step:{t:ℝ//0<t}) (z:Model):ChartForm Model:=
  materialSlotForm (fun uv:Fin n×Fin n=>∑a:Fin (R i.val).packet.count,
    E₀.chargedPhysicalGridMean R order p C par band i a d step (nativeSlotBasis n uv.1) (nativeSlotBasis n uv.2) z-
      E₀.positiveBandMean R order p C par band i a (nativeSlotBasis n uv.1) (nativeSlotBasis n uv.2) d z)

private theorem ReachedGaussianPartition.charged_grid_symmetric (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (d:ℝ) (step:{t:ℝ//0<t}) (z u v:Model) :
    E₀.chargedGridErrorForm R order p C par band i d step z u v=
      E₀.chargedGridErrorForm R order p C par band i d step z v u := by
  apply materialSlotForm_symmetric
  intro j k
  apply Finset.sum_congr rfl
  intro a _
  rw [E₀.positive_mean_symmetric R order p C par band i a d z (nativeSlotBasis n j) (nativeSlotBasis n k)]
  apply congrArg (·-_)
  apply Finset.sum_congr rfl
  intro m _
  apply integral_congr_ae
  filter_upwards [] with θ
  change (1/2:ℝ)*(inner ℝ _ _+inner ℝ _ _)=(1/2:ℝ)*(inner ℝ _ _+inner ℝ _ _)
  exact congrArg ((1/2:ℝ)*·) (congrArg₂ (·+·) (real_inner_comm _ _) (real_inner_comm _ _))

/-- The intrinsic difference of the physical lattice and the center
integral in the original room. Its two slots are built in the actual
owner chart. -/
def ReachedGaussianPartition.chargedGridErrorTensor (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (d:ℝ) (step:{t:ℝ//0<t}):SymmetricTensorSection (I:=IM) (M:=M):=
  materialPatchTensor (site.chart (owner i.val)) (E₀.chargedGridErrorForm R order p C par band i d step)
    (E₀.charged_grid_symmetric R order p C par band i d step)

private theorem ReachedGaussianPartition.charged_grid_off (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) {d:ℝ} (hd:0<d) (step:{t:ℝ//0<t}) (z:Model) (hz:z∈(site.chart (owner i.val)).target)
    (off:(site.chart (owner i.val)).symm z∉tsupport (E₀.amplitude R i)):
    E₀.chargedGridErrorForm R order p C par band i d step z=0 := by
  let e:=site.chart (owner i.val)
  let α:=E₀.amplitude R i
  let sm:=((E₀.amplitude_data R).1 i).1
  have dz:fderiv ℝ (α ∘ (e.symm:Model→M)) z=0:=by
    have «near»:∀ᶠ y in 𝓝 z,e.symm y∉tsupport α:=
      (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hz)).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds off)
    have zero:α ∘ (e.symm:Model→M)=ᶠ[𝓝 z] (0:Model→ℝ):=«near».mono fun _ h=>image_eq_zero_of_notMem_tsupport h
    rw [zero.fderiv_eq];simp
  have gone {Θ:Type} (V:GlobalSamplingPrimary Θ n M) (a:ℝ) (pos:0≤a) (θ:Θ) (u v:Model):
      ((materialAmplitudePrimary V α sm).reweight (fun _=>a)).chartMean e θ z u v=0:=by
    rw [(materialAmplitudePrimary V α sm).chartMean_reweight (fun _=>a) (fun _=>pos) e θ z]
    change a*(materialAmplitudePrimary V α sm).chartMean e θ z u v=0
    rw [materialAmplitudePrimary_mean V α sm e (original_mixed_chart_maximal (site:=site) _) θ hz]
    simp [image_eq_zero_of_notMem_tsupport off,dz]
  apply chartForm_eq_of_slots
  intro l k
  change materialSlotForm _ _ _=0
  rw [materialSlotForm_read]
  apply Finset.sum_eq_zero
  intro a _
  rw [E₀.positive_mean_off R order p C par band i a d z _ _ hz off,sub_zero]
  apply Finset.sum_eq_zero
  intro m _
  rw [show (∫θ,(E₀.chargedBandPrimary R order p C par band i a d (((step:ℝ)/d)^n)
      (physicalLatticeSite (step:ℝ) m)).chartMean e θ z (nativeSlotBasis n l) (nativeSlotBasis n k) ∂(E₀.gaussian R order i).law₀)=
      (∫_:((R i.val).packet.commonBody),(0:ℝ) ∂(E₀.gaussian R order i).law₀) by
    apply integral_congr_ae
    filter_upwards [] with θ
    apply gone
    exact mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg step.property.le hd.le) _) ((R i.val).packet.density a).property)
      (le_max_left _ _)]
  exact integral_zero _

private theorem ReachedGaussianPartition.charged_grid_form_regular_price (order p N J Ngrid:ℕ) (fit:N+p+1≤J)
    (C:ℝ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hp:0<h) (i:↥E₀.labels) (count:ℕ) (counted:(R i.val).packet.count≤count)
    (cut:(R i.val).ground.cut=physicalGroundCutoff n)
    (rate cap:ℝ) (positive:0<rate) (early:(R i.val).packet.PolynomialGaussianBounds r rate cap)
    (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass joint:ℝ) (prices:ℕ→ℝ) (step:{t:ℝ//0<t}):
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let stages:=E₀.sharedTargets R order C
    let d:=Real.sqrt (h^x)
    let V:=ball (R i.val).center (E₀.width i.val/2)
    let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let ν:=2*par.β/x
    let f:=fun uv:Fin n×Fin n=>physicalFrozenGridBasisFee p N Ngrid count uv.1 uv.2 amp mass joint rate cap ν
      positive (physical_band_radius par band).1 prices
    let sc:= (d/(w:ℝ))^(p+1)+((step:ℝ)/d)^Ngrid
    G.law₀.real univ≤mass → (∀a,(P.density a:ℝ)≤mass) → (∀U⊆P.window,P.JointCoefficientPrice J w U joint) →
    (∀j≤p,∀a,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    (∀a,E₀.admitsBand R order par x h i a)→ d≤(w:ℝ)→(step:ℝ)≤d →
    (∀a,∀c∈closedBall (R i.val).center (E₀.width i.val),0≤E₀.actualStrength R order p C i a d c) →
    let F:=E₀.chargedGridErrorForm R order p C par band i d step
    ContDiffOn ℝ ∞ F (site.chart (owner i.val)).target ∧
      WeightedJetBound N ⟨h^x,Real.rpow_pos_of_pos hp _⟩ V F
        (sc*(‖materialSlotAssembler (n:=n)‖*∑uv:Fin n×Fin n,|f uv|)) := by
  classical
  intro G P stages d V amp ν f sc lawMass sheetMass gaussian weights admitted within mesh floor F
  let e:=site.chart (owner i.val)
  let δ:{s:ℝ//0<s}:=⟨h^x,Real.rpow_pos_of_pos hp _⟩
  let g:=fun (b:Fin n×Fin n) (a:Fin P.count) (z:Model)=>
    E₀.chargedPhysicalGridMean R order p C par band i a d step (nativeSlotBasis n b.1) (nativeSlotBasis n b.2) z-
    E₀.positiveBandMean R order p C par band i a (nativeSlotBasis n b.1) (nativeSlotBasis n b.2) d z
  let slot:=fun b:Fin n×Fin n=>fun z:Model=>∑a:Fin P.count,g b a z
  have oneRow(b:Fin n×Fin n)(a:Fin P.count):=E₀.charged_grid_mean_price R order p N J Ngrid fit C par band i a cut rate cap positive
    early b.1 (nativeSlotBasis n b.1) (nativeSlotBasis n b.2) w one bumps siteSmall mass joint prices lawMass (sheetMass a) gaussian
    (fun j hj=>weights j hj a) h hp (admitted a) within (floor a) step mesh
  have regular(b:Fin n×Fin n):ContDiffOn ℝ ∞ (slot b) V:=ContDiffOn.sum fun a _=>(oneRow b a).1
  have ownerReg:ContDiffOn ℝ ∞ F V:=materialSlotForm_smooth _ (fun j k=>regular (j,k))
  have dd:0<d:=Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hp _)
  have nn:0≤sc:=add_nonneg (pow_nonneg (div_nonneg dd.le w.property.le) _)
    (pow_nonneg (div_nonneg step.property.le dd.le) _)
  have rr:ContDiffOn ℝ ∞ F e.target:=by
    intro z hz
    by_cases live:e.symm z∈tsupport (E₀.amplitude R i)
    · have active:=E₀.subordinate i (by rwa [←((E₀.amplitude_data R).1 i).2.2.1])
      have inV:z∈V:=by simpa only [e.right_inv hz] using active.2
      exact (ownerReg.contDiffAt (isOpen_ball.mem_nhds inV)).contDiffWithinAt
    · have gone:∀ᶠ y in 𝓝 z,e.symm y∉tsupport (E₀.amplitude R i):=
        (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hz)).preimage_mem_nhds
          ((isClosed_tsupport _).isOpen_compl.mem_nhds live)
      have zero:F=ᶠ[𝓝 z] 0:=by
        filter_upwards [gone,e.open_target.mem_nhds hz] with y off mem
        exact E₀.charged_grid_off R order p C par band i dd step y mem off
      exact (contDiffAt_const.congr_of_eventuallyEq zero).contDiffWithinAt
  refine ⟨rr,?_⟩
  let cap₁:=sc*∑b:Fin n×Fin n,|f b|
  have capNN:0≤cap₁:=mul_nonneg nn (Finset.sum_nonneg fun b _=>abs_nonneg _)
  have per(b:Fin n×Fin n):WeightedJetBound N δ V (slot b) cap₁:=by
    refine ⟨capNN,?_⟩
    intro k hk z hz
    change (δ:ℝ)^k*‖iteratedFDeriv ℝ k (fun y=>∑a:Fin P.count,g b a y) z‖≤_
    rw [iteratedFDeriv_fun_sum_apply (fun a _=>((oneRow b a).1.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp))]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg δ.property.le _)).trans
    rw [Finset.mul_sum]
    let price:=∑j:Fin (p+1),∑s:Fin 4,
      (2^N*((max 1 (max ‖nativeSlotBasis n b.1‖ ‖nativeSlotBasis n b.2‖))^2*(2^N*amp*amp))*(1+mass*prices j.val))*
      ((∑l:Fin (N+1),(originalFrozenGridFees n N (p-j.val) l.val Ngrid b.1 (maskedMomentSlot
        (nativeSlotBasis n b.1) (nativeSlotBasis n b.2) s) rate cap ν mass joint positive (physical_band_radius par band).1).1)+
       (∑l:Fin (N+1),(originalFrozenGridFees n N (p-j.val) l.val Ngrid b.1 (maskedMomentSlot
        (nativeSlotBasis n b.1) (nativeSlotBasis n b.2) s) rate cap ν mass joint positive (physical_band_radius par band).1).2))
    calc
      _≤∑_a:Fin P.count, sc*|price|:=Finset.sum_le_sum fun a _=>
        ((oneRow b a).2.2 k hk z hz).trans (mul_le_mul_of_nonneg_left (le_abs_self price) nn)
      _=sc*((P.count:ℝ)*|price|):=by simp [nsmul_eq_mul];ring
      _≤sc*|f b|:=by
        change _≤sc*|((count:ℝ)*price)|
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg count)]
        gcongr
        exact_mod_cast counted
      _≤cap₁:=mul_le_mul_of_nonneg_left (material_fee_le_sum (fun b=>|f b|) (fun _=>abs_nonneg _) b) nn
  have all:=weighted_jet_finite_family slot isOpen_ball regular (Subset.rfl : V⊆V) δ N cap₁ capNN per
  have whole:=weighted_jet_linear_image materialSlotAssembler (fun z b=>slot b z) isOpen_ball
    (contDiffOn_pi.mpr regular) (Subset.rfl : V⊆V) δ N le_rfl all
  simpa only [cap₁,mul_comm,mul_left_comm,mul_assoc] using whole

theorem ReachedGaussianPartition.sum_funded_patch_jets (i₀:L) (w δ:{t:ℝ//0<t})
    (bumps:E₀.PhysicalBumps R w) (small:(δ:ℝ)≤1) (siteSmall:(site.scale:ℝ)≤1) (N:ℕ)
    (F:↥E₀.labels→Model→ChartForm Model) (sym:∀i z u v,F i z u v=F i z v u)
    (smooth:∀i,ContDiffOn ℝ ∞ (F i) (site.chart (owner i.val)).target)
    (gone:∀i z,z∈(site.chart (owner i.val)).target→
      (site.chart (owner i.val)).symm z∉tsupport (E₀.amplitude R i)→F i z=0)
    (B:ℝ) (nn:0≤B) (native:∀i,WeightedJetBound N δ (ball (R i.val).center (E₀.width i.val/2)) (F i) B) :
    let ob:=site.chart i₀
    let e:=fun i:↥E₀.labels=>site.chart (owner i.val)
    let Xi:=fun i=>materialPatchTensor (e i) (F i) (sym i)
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
    WeightedJetBound N δ (CenteredGaussianMenu.sourceInterior site i₀)
      (fun z=>∑i:↥E₀.labels,chartTensorField ob (Xi i).val z)
      ((physicalMaterialOverlap (n:=n) M L:ℝ)*(materialTensorPullbackPrice N A*B)) := by
  classical
  intro ob e Xi A
  let Z:=CenteredGaussianMenu.sourceInterior site i₀
  let field:=fun i:↥E₀.labels=>chartTensorField ob (Xi i).val
  let bill:=compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun l=>(site.closed l).isCompact) site.inside (N+1)
  have Apos:1≤A:=bill.choose_spec.1
  have feeNN:0≤materialTensorPullbackPrice N A*B:=mul_nonneg (materialTensorPullbackPrice_pos N Apos).le nn
  have target:Z⊆ob.target:=fun z hz=>(interior_subset hz).1
  have support(i:↥E₀.labels):tsupport (E₀.amplitude R i)⊆(e i).source:=by
    rw [((E₀.amplitude_data R).1 i).2.2.1]
    exact (E₀.subordinate i).trans inter_subset_left
  have reg(i:↥E₀.labels):ContDiffOn ℝ ∞ (field i) ob.target:=
    materialPatchTensor_regular (e i) (original_mixed_chart_maximal (site:=site) _) (F i) (sym i)
      (smooth i) (tsupport (E₀.amplitude R i)) (isClosed_tsupport _) (support i) (gone i)
      ob (original_mixed_chart_maximal (site:=site) _)
  have outside(i:↥E₀.labels)(z:Model)(hz:z∈ob.target)(off:ob.symm z∉tsupport (E₀.amplitude R i)):
      field i=ᶠ[𝓝 z] 0:=by
    have far:∀ᶠ y in 𝓝 z,ob.symm y∉tsupport (E₀.amplitude R i):=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds off)
    filter_upwards [far,ob.open_target.mem_nhds hz] with t far target'
    by_cases source:ob.symm t∈(e i).source
    · change chartTensorField ob (materialPatchTensor (e i) (F i) (sym i)).val t=0
      rw [materialPatchTensor_observed (e i) ob (original_mixed_chart_maximal (site:=site) _)
        (original_mixed_chart_maximal (site:=site) _) _ _ target' source]
      rw [gone i (e i (ob.symm t)) ((e i).map_source source) (by simpa only [(e i).left_inv source] using far)]
      ext u v
      rfl
    · ext u v
      change (if ob.symm t∈(e i).source then forgetScalarForm _ else 0)
        (inverseChartTangent ob t u) (inverseChartTangent ob t v)=0
      simp [source]
  have per(i:↥E₀.labels):WeightedJetBound N δ Z (field i) (materialTensorPullbackPrice N A*B):=by
    refine ⟨feeNN,?_⟩
    intro k hk z hz
    by_cases live:ob.symm z∈tsupport (E₀.amplitude R i)
    · let g:Model→Model:=(e i:M→Model) ∘ (ob.symm:Model→M)
      let Ω:=ob.target ∩ (ob.symm:Model→M) ⁻¹' (e i).source
      have op:IsOpen Ω:=ob.isOpen_inter_preimage_symm (e i).open_source
      have active:=E₀.subordinate i (by rwa [←((E₀.amplitude_data R).1 i).2.2.1])
      have here:z∈Ω:=⟨target hz,active.1⟩
      have inRoom:g z∈(E₀.equation R i).domain:=((E₀.buffer i.val).2
        (closedBall_subset_closedBall (half_le_self (E₀.buffer i.val).1.le) (ball_subset_closedBall active.2))).1
      have src:=(R i.val).source (subset_closure inRoom)
      have inCore:ob.symm z∈site.window (owner i.val):=by
        have h:(e i).symm (e i (ob.symm z))∈site.window (owner i.val):=(interior_subset src).2
        rwa [(e i).left_inv active.1] at h
      have derivative(j:ℕ)(first:1≤j)(last:j≤N+1):‖iteratedFDeriv ℝ j g z‖≤A^j:=
        bill.choose_spec.2 (owner i.val) i₀ (site.center (owner i.val)) (site.center i₀) site.scale
          siteSmall j first last z here.1 ⟨inCore,(interior_subset hz).2⟩
      have sg:ContDiffOn ℝ ∞ g Ω:=maximalTransition_contDiffOn
        (original_mixed_chart_maximal (site:=site) (owner i.val)) (original_mixed_chart_maximal (site:=site) i₀)
      have ats:WeightedJetBound N δ ({g z}:Set Model) (F i) B:=by
        refine ⟨nn,?_⟩
        intro j hj u hu
        rw [Set.mem_singleton_iff.mp hu]
        exact (native i).2 j hj _ active.2
      have pull:=material_tensor_pullback_point_price g (F i) op (e i).open_target sg (smooth i)
        z here ((e i).map_source active.1) δ small N Apos ats derivative
      have same:field i=ᶠ[𝓝 z] (fun y=>(F i (g y)).bilinearComp (fderiv ℝ g y) (fderiv ℝ g y)):=by
        filter_upwards [op.mem_nhds here] with u hu
        exact materialPatchTensor_observed (e i) ob (original_mixed_chart_maximal (site:=site) _)
          (original_mixed_chart_maximal (site:=site) _) (F i) (sym i) hu.1 hu.2
      rw [(same.iteratedFDeriv ℝ k).eq_of_nhds]
      exact pull.2 k hk z (mem_singleton z)
    · have zero:iteratedFDeriv ℝ k (field i) z=0:=by
        simpa only [iteratedFDeriv_zero,Pi.zero_apply] using ((outside i z (target hz) live).iteratedFDeriv ℝ k).eq_of_nhds
      rw [zero,norm_zero,mul_zero]
      exact feeNN
  obtain ⟨hw,_,_,_,overlap,supportEq,_⟩:=bumps
  apply weighted_jet_sum_overlap field ob.open_target reg target δ N _ per feeNN
  intro z hz
  let patch:=fun i:↥E₀.labels=>materialPhysicalBump (e i) (R i.val).center (⟨(w:ℝ),hw⟩:{s:ℝ//0<s})
  apply le_trans (b:=((Finset.univ:Finset ↥E₀.labels).filter (fun i=>ob.symm z∈tsupport (patch i))).card)
  · apply Finset.card_le_card
    intro i hi
    have live:ob.symm z∈tsupport (E₀.amplitude R i):=by
      by_contra off
      exact (notMem_tsupport_iff_eventuallyEq.mpr (outside i z (target hz) off)) (Finset.mem_filter.mp hi).2
    have agree:tsupport (E₀.amplitude R i)=tsupport (patch i):=(materialSquareAmplitude_tsupport E₀.amplitudeBase i).trans (supportEq i)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,agree ▸ live⟩
  · exact overlap (ob.symm z)

/-- The spatial lattice error in every genuine observation chart. The
multiplicity is the paid physical overlap and both covariant slots
are transported before the derivatives of the error are taken. -/
theorem ReachedGaussianPartition.charged_grid_observer_price (order p N J Ngrid:ℕ) (fit:N+p+1≤J)
    (C:ℝ) (count:ℕ) (counted:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n)
    {stage:ℕ} (par:PhysicalFeedbackParameters n stage) {x h:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (hh:0<h)
    (rate cap:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate cap)
    (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass joint:ℝ) (prices:ℕ→ℝ) (step:{s:ℝ//0<s}) :
    let stages:=E₀.sharedTargets R order C
    let d:=Real.sqrt (h^x)
    let H₀:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
    let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
      (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
    let ν:=2*par.β/x
    let fee:=physicalFrozenGridObserverFee n p N Ngrid count H₀ A rate cap ν mass joint positive
      (physical_band_radius par band).1 prices (physicalMaterialOverlap (n:=n) M L)
    (∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀i:↥E₀.labels,∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀i:↥E₀.labels,∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice J w K joint) →
    (∀i:↥E₀.labels,∀j≤p,∀a,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    (∀i:↥E₀.labels,∀a,E₀.admitsBand R order par x h i a) → d≤w → (step:ℝ)≤d →
    (∀i:↥E₀.labels,∀a,∀z∈closedBall (R i.val).center (E₀.width i.val),
      0≤E₀.actualStrength R order p C i a d z) →
    ∀o:L,let ob:=site.chart o
    WeightedJetBound N ⟨h^x,Real.rpow_pos_of_pos hh _⟩ (CenteredGaussianMenu.sourceInterior site o)
      (fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.chargedGridErrorTensor R order p C par band i d step).val z)
      (((d/(w:ℝ))^(p+1)+((step:ℝ)/d)^Ngrid)*fee) := by
  classical
  intro stages d H₀ A ν fee lawMass sheetMass gaussian weights admitted within mesh floor o ob
  let Z:=CenteredGaussianMenu.sourceInterior site o
  let F:=fun i:↥E₀.labels=>E₀.chargedGridErrorForm R order p C par band i d step
  let sc:=(d/(w:ℝ))^(p+1)+((step:ℝ)/d)^Ngrid
  let f:=fun ab:Fin n×Fin n=>physicalFrozenGridBasisFee p N Ngrid count ab.1 ab.2 H₀ mass joint rate cap ν positive
    (physical_band_radius par band).1 prices
  let B:=sc*(‖materialSlotAssembler (n:=n)‖*∑ab:Fin n×Fin n,|f ab|)
  let δ:{t:ℝ//0<t}:=⟨h^x,Real.rpow_pos_of_pos hh _⟩
  have dd:0<d:=Real.sqrt_pos.mpr δ.property
  have small:δ.val≤1:=by
    change h^x≤1
    rw [←Real.sq_sqrt δ.property.le]
    exact pow_le_one₀ dd.le (within.trans one)
  have bound(i:↥E₀.labels):=E₀.charged_grid_form_regular_price R order p N J Ngrid fit C par band hh i count (counted i)
    (cut i) rate cap positive (early i) w one bumps siteSmall mass joint prices step (lawMass i) (sheetMass i)
    (gaussian i) (weights i) (admitted i) within mesh (floor i)
  have nn:0≤B:=mul_nonneg (add_nonneg (pow_nonneg (div_nonneg dd.le w.property.le) _)
      (pow_nonneg (div_nonneg step.property.le dd.le) _))
    (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun uv _=>abs_nonneg _)))
  have total:=E₀.sum_funded_patch_jets R o w δ bumps small siteSmall N F
    (fun i=>E₀.charged_grid_symmetric R order p C par band i d step)
    (fun i=>(bound i).1) (fun i=>E₀.charged_grid_off R order p C par band i dd step)
    B nn (fun i=>(bound i).2)
  have eqn:(physicalMaterialOverlap (n:=n) M L:ℝ)*(materialTensorPullbackPrice N A*B)=sc*fee:=by
    dsimp only [B,fee,physicalFrozenGridObserverFee,f]
    ring
  rw [←eqn]
  exact total

/-- The Bochner sum in the observer is taken at the very same physical
sites. In particular the phase and spatial chart are not frozen before
differentiation. -/
def ReachedGaussianPartition.chargedGridObserverMean (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (d:ℝ) (step:{s:ℝ//0<s}) (ob:OpenPartialHomeomorph M Model) (z:Model):ChartForm Model:=
  let K:=closedBall (R i.val).center (E₀.width i.val)
  let G:=E₀.gaussian R order i
  ∑a:Fin (R i.val).packet.count,∑m∈physicalLatticeSites K (isCompact_closedBall _ _) step,
    ∫θ,(E₀.chargedBandPrimary R order p C par band i a d (((step:ℝ)/d)^n)
      (physicalLatticeSite (step:ℝ) m)).chartMean ob θ z ∂G.law₀

theorem ReachedGaussianPartition.charged_grid_angular_jets (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a)
    (ob:OpenPartialHomeomorph M Model) (maximal:ob∈maximalAtlas IM ∞ M)
    (c:Model) (hc:c∈(E₀.equation R i).domain) (jac:ℝ) (k:ℕ) :
    let d:=Real.sqrt (h^x)
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let U:=E₀.chargedBandPrimary R order p C par band i a d jac c
    ContinuousOn (fun q:Model×P.commonBody=>iteratedFDeriv ℝ k (U.chartMean ob q.2) q.1) (ob.target ×ˢ univ):=by
  intro d G P U
  let ν:=2*par.β/x
  let Q:=powerGaussianFamily G ν (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let row:=E₀.unitPacket R order i a
  let Θ:=(l:Fin P.count)→NativeMarkSource 96 (P.arity l)
  let mark:=fun θ:Θ=>row.raw (θ,(d,c))
  have buf:(d,c)∈row.buffer:=by rw [(E₀.unitPacket_cylinder R order i a).1];exact hc
  have legal:d∈Ioc 0 (Q.plan a).cap:=⟨Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hh _),
    ((E₀.admitsBand_iff R order par band hh i a).mp admitted).2⟩
  have sr:PolynomialMarkSmooth mark:=by
    let Φ:=fun θ:Θ=>(θ,(d,c))
    have smooth:ContDiff ℝ ∞ Φ:=contDiff_id.prodMk contDiff_const
    exact ⟨row.smooth.width.comp smooth,row.smooth.weight.comp smooth,row.smooth.frequency.comp smooth,
      row.smooth.damping.comp smooth,row.smooth.chirp.comp smooth,
      fun l=>(row.smooth.realCoeff l).comp smooth,fun l=>(row.smooth.imagCoeff l).comp smooth⟩
  have footprint:tsupport (E₀.amplitude R i)⊆(site.chart (owner i.val)).source:=by
    rw [((E₀.amplitude_data R).1 i).2.2.1];exact (E₀.subordinate i).trans inter_subset_left
  let gain:=jac*(P.density a:ℝ)*max 0 (E₀.actualStrength R order p C i a d c)
  exact gaussian_amplitude_observer_jets (Q.plan a) legal (row.placed _ buf) mark sr (row.marks _ buf)
    (E₀.amplitude R i) ((E₀.amplitude_data R).1 i).1 footprint gain ob maximal k

theorem ReachedGaussianPartition.charged_grid_angular_integrable (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (a:Fin (R i.val).packet.count) (admitted:E₀.admitsBand R order par x h i a)
    (ob:OpenPartialHomeomorph M Model) (maximal:ob∈maximalAtlas IM ∞ M) (z:Model) (hz:z∈ob.target)
    (c:Model) (hc:c∈(E₀.equation R i).domain) (jac:ℝ) :
    let d:=Real.sqrt (h^x)
    let G:=E₀.gaussian R order i
    let P:=(R i.val).packet
    let U:=E₀.chargedBandPrimary R order p C par band i a d jac c
    Integrable (fun θ=>U.chartMean ob θ z) G.law₀:=by
  intro d G P U
  have smooth:=E₀.charged_grid_angular_jets R order p C par band hh i a admitted ob maximal c hc jac 0
  let forget:=continuousMultilinearCurryFin0 ℝ Model (ChartForm Model)
  have atSite:Continuous (fun θ:P.commonBody=>iteratedFDeriv ℝ 0 (U.chartMean ob θ) z):=
    smooth.comp_continuous (continuous_const.prodMk continuous_id) (fun θ=>⟨hz,mem_univ _⟩)
  have cont:=forget.continuous.comp atSite
  change Continuous (fun θ:P.commonBody=>forget (forget.symm (U.chartMean ob θ z))) at cont
  simp only [LinearIsometryEquiv.apply_symm_apply] at cont
  letI:CompactSpace P.commonBody:=isCompact_iff_compactSpace.mp G.compactAngle
  letI:=G.law₀_finite
  exact cont.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

/-- All material derivatives of the actual integrated grid exist in every original observing chart.
The finite angular rule is absent from this statement. -/
theorem ReachedGaussianPartition.charged_grid_observer_regular (order p m:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (admitted:∀a,E₀.admitsBand R order par x h i a)
    (step:{s:ℝ//0<s}) (ob:OpenPartialHomeomorph M Model) (maximal:ob∈maximalAtlas IM ∞ M) :
    ContDiffOn ℝ m (E₀.chargedGridObserverMean R order p C par band i (Real.sqrt (h^x)) step ob) ob.target := by
  classical
  let d:=Real.sqrt (h^x)
  let G:=E₀.gaussian R order i
  let law:=G.law₀
  let P:=(R i.val).packet
  let K:=closedBall (R i.val).center (E₀.width i.val)
  let sites:=physicalLatticeSites K (isCompact_closedBall _ _) step
  let loc:=physicalLatticeSite (step:ℝ)
  let jac:=((step:ℝ)/d)^n
  letI : CompactSpace P.commonBody:=isCompact_iff_compactSpace.mp G.compactAngle
  letI : IsFiniteMeasure law:=G.law₀_finite
  apply ContDiffOn.sum (s:=Finset.univ)
  intro a _
  apply ContDiffOn.sum (s:=sites)
  intro m₁ hm
  let U:=E₀.chargedBandPrimary R order p C par band i a d jac (loc m₁)
  have active:loc m₁∈(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
    ((mem_physicalLatticeSites K (isCompact_closedBall _ _) step _).mp hm)
  let integral:NativeMeanObservation P.commonBody Model (ChartForm Model) m:=
    U.observed ob maximal ∅ isCompact_empty (empty_subset _)
      (fun k _=>E₀.charged_grid_angular_jets R order p C par band hh i a (admitted a)
        ob maximal (loc m₁) active jac k)
  exact integral.mean_regular law

/-- The intrinsic error section reads as the full installed spatial
lattice minus the continuous positive tensor in every observer, even
on the complement of the native chart. -/
theorem ReachedGaussianPartition.charged_grid_observer_read (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (i:↥E₀.labels) (admitted:∀a,E₀.admitsBand R order par x h i a)
    (step:{s:ℝ//0<s}) (ob:OpenPartialHomeomorph M Model) (maximal:ob∈maximalAtlas IM ∞ M) :
    let d:=Real.sqrt (h^x)
    let F:=E₀.chargedGridErrorTensor R order p C par band i d step
    let full:=E₀.integratedRoomTensor R order p C par band i d
    EqOn (chartTensorField ob F.val) (E₀.chargedGridObserverMean R order p C par band i d step ob-
      chartTensorField ob full.val) ob.target := by
  classical
  intro d F full z hz
  let e:=site.chart (owner i.val)
  let K:=closedBall (R i.val).center (E₀.width i.val)
  let sites:=physicalLatticeSites K (isCompact_closedBall _ _) step
  let jac:=((step:ℝ)/d)^n
  let loc:=physicalLatticeSite (step:ℝ)
  let G:=E₀.gaussian R order i
  let U:=fun (a:Fin (R i.val).packet.count) (m:Fin n→ℤ)=>E₀.chargedBandPrimary R order p C par band i a d jac (loc m)
  let Ψ:=fun (a:Fin (R i.val).packet.count) (m:Fin n→ℤ) (θ:(R i.val).packet.commonBody)=>
    physicalHermitianMeanTensor ((U a m).realPosition θ) ((U a m).imagPosition θ)
  let grid:=E₀.chargedGridObserverMean R order p C par band i d step
  let Δ:=E₀.chargedGridErrorForm R order p C par band i d step
  let avg:=E₀.integratedRoomForm R order p C par band i d
  have own:e∈maximalAtlas IM ∞ M:=original_mixed_chart_maximal (site:=site) _
  have into:K⊆(E₀.equation R i).domain:=(E₀.buffer i.val).2.trans inter_subset_left
  have inside(m:Fin n→ℤ)(hm:m∈sites):loc m∈(E₀.equation R i).domain:=into
    ((mem_physicalLatticeSites K (isCompact_closedBall _ _) step m).mp hm)
  have ev (chart:OpenPartialHomeomorph M Model) (hc:chart∈maximalAtlas IM ∞ M)
      (t:Model) (ht:t∈chart.target) (u v:Model):
      grid chart t u v=∑a:Fin (R i.val).packet.count,∑m∈sites,∫θ,(U a m).chartMean chart θ t u v ∂G.law₀:=by
    dsimp only [grid,ReachedGaussianPartition.chargedGridObserverMean]
    simp only [ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro m hm
    exact ((bilinearEvaluation u v).integral_comp_comm
      (E₀.charged_grid_angular_integrable R order p C par band hh i a (admitted a) chart hc t ht (loc m) (inside m hm) jac)).symm
  have combine(t:Model)(ht:t∈e.target):Δ t+avg t=grid e t:=by
    apply chartForm_eq_of_slots
    intro a b
    change materialSlotForm _ (nativeSlotBasis n a) (nativeSlotBasis n b)+
      materialSlotForm _ (nativeSlotBasis n a) (nativeSlotBasis n b)=_
    rw [materialSlotForm_read,materialSlotForm_read,ev e own t ht,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact sub_add_cancel _ _
  by_cases active:ob.symm z∈e.source
  · let g:Model→Model:=(e:M→Model) ∘ (ob.symm:Model→M)
    have et:g z∈e.target:=e.map_source active
    have moved: grid ob z=(grid e (g z)).bilinearComp (fderiv ℝ g z) (fderiv ℝ g z):=by
      ext u v
      change grid ob z u v=grid e (g z) (fderiv ℝ g z u) (fderiv ℝ g z v)
      rw [ev ob maximal z hz,ev e own (g z) et]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro m _
      apply integral_congr_ae
      exact ae_of_all _ (fun θ=>quarticPacketComponent_chart_transition e ob own maximal
        (Ψ a m θ).val z u v hz active)
    have eΔ:=materialPatchTensor_observed e ob own maximal Δ
      (E₀.charged_grid_symmetric R order p C par band i d step) hz active
    have ef:=materialPatchTensor_observed e ob own maximal avg
      (E₀.integrated_room_symmetric R order p C par band i d) hz active
    change chartTensorField ob (materialPatchTensor e Δ _).val z=grid ob z-chartTensorField ob (materialPatchTensor e avg _).val z
    rw [eΔ,ef,moved,←combine (g z) et]
    ext u v
    change Δ (g z) _ _=(Δ (g z) _ _+avg (g z) _ _)-avg (g z) _ _
    ring
  · have vanish (A:Model→ChartForm Model) (sA:∀t u v,A t u v=A t v u):
        chartTensorField ob (materialPatchTensor e A sA).val z=0:=by
      ext u v
      change (if ob.symm z∈e.source then forgetScalarForm _ else 0)
        (inverseChartTangent ob z u) (inverseChartTangent ob z v)=0
      simp [active]
    change chartTensorField ob (materialPatchTensor e Δ _).val z=grid ob z-chartTensorField ob (materialPatchTensor e avg _).val z
    rw [vanish,vanish,sub_zero]
    symm
    let α:=E₀.amplitude R i
    let sm:=((E₀.amplitude_data R).1 i).1
    have foot:tsupport α⊆e.source:=by
      rw [((E₀.amplitude_data R).1 i).2.2.1]
      exact (E₀.subordinate i).trans inter_subset_left
    have dead:ob.symm z∉tsupport α:=fun h=>active (foot h)
    have «near»:∀ᶠ q in 𝓝 z,ob.symm q∉tsupport α:=
      (ob.symm.continuousOn.continuousAt (ob.open_target.mem_nhds hz)).preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds dead)
    have zero:α ∘ (ob.symm:Model→M)=ᶠ[𝓝 z] (0:Model→ℝ):=«near».mono fun _ q=>image_eq_zero_of_notMem_tsupport q
    have dz:fderiv ℝ (α ∘ (ob.symm:Model→M)) z=0:=by rw [zero.fderiv_eq];simp
    have gone {Θ:Type}(V:GlobalSamplingPrimary Θ n M)(b:ℝ)(nn:0≤b)(θ:Θ)(u v:Model):
        ((materialAmplitudePrimary V α sm).reweight (fun _=>b)).chartMean ob θ z u v=0:=by
      rw [(materialAmplitudePrimary V α sm).chartMean_reweight (fun _=>b) (fun _=>nn) ob θ z]
      change b*(materialAmplitudePrimary V α sm).chartMean ob θ z u v=0
      rw [materialAmplitudePrimary_mean V α sm ob maximal θ hz]
      simp [image_eq_zero_of_notMem_tsupport dead,dz]
    ext u v
    rw [ev ob maximal z hz]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro m _
    have value (θ:(R i.val).packet.commonBody):(U a m).chartMean ob θ z u v=0:=by
      apply gone
      exact mul_nonneg (mul_nonneg (pow_nonneg (div_nonneg step.property.le (Real.sqrt_nonneg _)) _) ((R i.val).packet.density a).property)
        (le_max_left _ _)
    simp only [value,integral_zero]

/-- The continuous half of the broad physical component test at the prescribed
time scale. Its scalar price includes both operator arguments and the
same linear strain used by the MTJ mean constructor. -/
theorem ReachedGaussianPartition.positive_primary_component_at_entry (order p N J:ℕ)
    (orderPaid:N+p+5≤J) (C:ℝ) (count:ℕ) (counted:∀i:↥E₀.labels,(R i.val).packet.count≤count)
    (cut:∀i:↥E₀.labels,(R i.val).ground.cut=physicalGroundCutoff n) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (rate value:ℝ) (positive:0<rate) (early:∀i:↥E₀.labels,(R i.val).packet.PolynomialGaussianBounds r rate value)
    (w:{s:ℝ//0<s}) (one:(w:ℝ)≤1) (bumps:E₀.PhysicalBumps R w) (siteSmall:(site.scale:ℝ)≤1)
    (mass joint:ℝ) (mpos:1≤mass) (prices:ℕ→ℝ) (tolerance:ℝ) :
    let stages:=E₀.sharedTargets R order C
    let d:=Real.sqrt (h^x)
    let pair:=physicalPositivePrimaryPairFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N count par
      mass joint rate value positive prices
    pair*(d/(w:ℝ))^(p+1)≤tolerance*h^(9/8:ℝ) →
    (∀i:↥E₀.labels,(E₀.gaussian R order i).law₀.real univ≤mass) →
    (∀i:↥E₀.labels,∀a,((R i.val).packet.density a:ℝ)≤mass) →
    (∀i:↥E₀.labels,∀K⊆(R i.val).packet.window,(R i.val).packet.JointCoefficientPrice J w K joint) →
    (∀i:↥E₀.labels,∀j≤p,∀a,WeightedJetBound (J-j) w (E₀.equation R i).domain
      (fun z=>(w:ℝ)^j • (stages j).densityRead R E₀ order j C i a z) (prices j)) →
    (∀i:↥E₀.labels,∀a,E₀.admitsBand R order par x h i a)→d≤w →
    (∀i:↥E₀.labels,∀a,∀z∈closedBall (R i.val).center (E₀.width i.val),
      0≤E₀.actualStrength R order p C i a d z) →
    ∀o:L,let ob:=site.chart o
    let leading:=chartTensorField ob site.demand.val-chartTensorField ob
      (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
    let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
    ∀z∈CenteredGaussianMenu.sourceInterior site o,∀k≤N,∀u v:Model,
      Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h^x)
        ((tolerance*h^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  classical
  intro stages d pair budget lawMass sheetMass gaussian weights bandAdmitted within floorAt o ob leading physical z hz k hk u v
  let Z:=CenteredGaussianMenu.sourceInterior site o
  let base:=physicalPositivePrimaryFee site.atlas ⟨site.window,site.closed,site.inside⟩ p N count
    mass joint rate value (2*par.β/x) positive (physical_band_radius par band).1 prices
  have native:WeightedJetBound N w Z (physical-leading) ((d/(w:ℝ))^(p+1)*base):=
    E₀.positive_primary_observer_price R order p N J orderPaid C count counted cut par band hh rate value
      positive early w one bumps siteSmall mass joint mpos prices lawMass sheetMass gaussian weights
      bandAdmitted within floorAt o
  have paid:base≤pair:=physicalPositivePrimaryFee_le_pair site.atlas ⟨site.window,site.closed,site.inside⟩
    p N count par mass joint rate value positive prices band
  let δ₀:{s:ℝ//0<s}:=⟨h^x,Real.rpow_pos_of_pos hh _⟩
  have dn:0≤d:=Real.sqrt_nonneg _
  have sq:d^2=h^x:=Real.sq_sqrt (Real.rpow_nonneg hh.le _)
  have δw:(δ₀:ℝ)≤1*(w:ℝ):=by
    change h^x≤1*(w:ℝ)
    rw [←sq,pow_two,one_mul]
    exact (mul_le_of_le_one_right dn (within.trans one)).trans within
  have down:=weighted_jet_scale_comparison (physical-leading) Z w δ₀ N native (cap:=1) le_rfl δw
  have bill:((d/(w:ℝ))^(p+1)*base)≤tolerance*h^(9/8:ℝ):=by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right paid (pow_nonneg (div_nonneg dn w.property.le) _)).trans budget
  have smooth:ContDiffOn ℝ ∞ (physical-leading) ob.target:=
    (ContDiffOn.sum (s:=Finset.univ) (fun i _=>
      E₀.observed_triangle_regular R order p C par band hh i o (bandAdmitted i) (floorAt i))).congr
      (E₀.continuous_primary_balance R order p C par band d o)
  have hzO:z∈ob.target:=(interior_subset hz).1
  have reg:ContDiffAt ℝ k (physical-leading) z:=
    (smooth.contDiffAt (ob.open_target.mem_nhds hzO)).of_le (by simp)
  have reading:(fun y=>leading y-physical y)=(-1:ℝ) • (physical-leading):=by
    funext y
    simp only [Pi.smul_apply,Pi.sub_apply,neg_one_smul,neg_sub]
  apply quadrature_bilinear_jet ob.open_target hzO
    (f:=fun y=>leading y-physical y) (by rw [reading]; exact (reg.const_smul _).contDiffWithinAt) δ₀.property.le _ u v
  rw [reading,iteratedFDeriv_const_smul_apply' reg,norm_smul,Real.norm_eq_abs,abs_neg,abs_one,one_mul]
  have bound:=down.2 k hk z hz
  rw [one_pow,one_mul] at bound
  exact bound.trans bill

/-- The original sheet index paired with an actual point of the paid spatial lattice. -/
abbrev ReachedGaussianPartition.chargedGridIndex (i:↥E₀.labels) (step:{s:ℝ//0<s}) :=
  Fin (R i.val).packet.count × ↥(physicalLatticeSites (closedBall (R i.val).center (E₀.width i.val))
    (isCompact_closedBall _ _) step)

/-- Enumerate the positive physical positions once, retaining their center and sheet. -/
def ReachedGaussianPartition.chargedGridPrimary (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β) (i:↥E₀.labels)
    (d:ℝ) (step:{s:ℝ//0<s}) (l:Fin (Fintype.card (E₀.chargedGridIndex R i step))) :
    GlobalSamplingPrimary ((R i.val).packet.commonBody) n M :=
  let a:=((Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l)
  E₀.chargedBandPrimary R order p C par band i a.1 d (((step:ℝ)/d)^n)
    (physicalLatticeSite (step:ℝ) a.2.val)

/-- Reindexing the actual centers also reindexes their continuum angular integrals. -/
theorem ReachedGaussianPartition.charged_grid_reindex (order p:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (i:↥E₀.labels) (d:ℝ) (step:{s:ℝ//0<s}) (ob:OpenPartialHomeomorph M Model) (y:Model) :
    let prim:=E₀.chargedGridPrimary R order p C par band i d step
    (∑l:Fin (Fintype.card (E₀.chargedGridIndex R i step)),∫θ,(prim l).chartMean ob θ y ∂(E₀.gaussian R order i).law₀)=
      E₀.chargedGridObserverMean R order p C par band i d step ob y := by
  classical
  intro prim
  let I:=E₀.chargedGridIndex R i step
  let enum:Fin (Fintype.card I)≃I:=(Fintype.equivFin I).symm
  let value:=fun a:I=>∫θ,(E₀.chargedBandPrimary R order p C par band i a.1 d (((step:ℝ)/d)^n)
    (physicalLatticeSite (step:ℝ) a.2.val)).chartMean ob θ y ∂(E₀.gaussian R order i).law₀
  change (∑l,value (enum l))=_
  rw [enum.sum_comp]
  change (∑a:Fin (R i.val).packet.count × ↥(physicalLatticeSites
    (closedBall (R i.val).center (E₀.width i.val)) (isCompact_closedBall _ _) step),value a)=_
  rw [Fintype.sum_prod_type]
  simp only [value,Finset.sum_coe_sort,ReachedGaussianPartition.chargedGridObserverMean]

/-- Choose one angular measure per occupied room for every source observation, at the requested
spatial order. The comparison is against the Haar integrals of these same enumerated physical sites. -/
theorem ReachedGaussianPartition.charged_grid_angular_selection (order p N:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x h:ℝ} (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (hh:0<h) (step:{s:ℝ//0<s}) (ε:ℝ) (eps:0<ε)
    (admitted:∀i a,E₀.admitsBand R order par x h i a) :
    let G:=E₀.gaussian R order
    let d:=Real.sqrt (h^x)
    let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
    (∀ (i:↥E₀.labels) a (z:(E₀.equation R i).domain),(1/2:ℝ)≤
      ∑j:Fin (p+1),d^j.val*(E₀.sharedTargets R order C j.val).intensities R E₀ j.val C i z
        ((G i).labels z a).1 ((G i).labels z a).2) →
    ∃atoms:∀i:↥E₀.labels,OriginalAngularAtoms (G i).law₀,
      (∀i,(∀j,0<Real.sqrt ((atoms i).weight j)) ∧
        (∑j,(Real.sqrt ((atoms i).weight j))^2=(G i).law₀.real univ)) ∧
      ∀o:L,let ob:=site.chart o
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i).diagonal (prim i l) ob z
      let grid:=fun z=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p C par band i d step ob z
      ContDiffOn ℝ N (sampled-grid) ob.target ∧
        ∀z∈site.obs o,∀k≤N,(h^x)^k*‖iteratedFDeriv ℝ k (sampled-grid) z‖<ε := by
  classical
  intro G d prim floor
  let labels:=Fintype.equivFin L
  let ob:=fun b:Fin (Fintype.card L)=>site.chart (labels.symm b)
  let W:=fun b:Fin (Fintype.card L)=>site.obs (labels.symm b)
  have compact(b):IsCompact (W b):=
    nativeOuterCutoff_hasCompactSupport (site.atlas.compactCutoff (labels.symm b)) _ _
  have inside(b):W b⊆(ob b).target:=nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff _) _ _
  have ax(b):ob b∈maximalAtlas IM ∞ M:=original_mixed_chart_maximal (site:=site) _
  let K:=fun i:↥E₀.labels=>closedBall (R i.val).center (E₀.width i.val)
  let loc:=fun (i:↥E₀.labels)(l:Fin (Fintype.card (E₀.chargedGridIndex R i step)))=>
    (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l
  have hit(i l):physicalLatticeSite (step:ℝ) (loc i l).2.val∈(E₀.equation R i).domain:=
    (E₀.buffer i.val).2.trans inter_subset_left
      ((mem_physicalLatticeSites (K i) (isCompact_closedBall _ _) step _).mp (loc i l).2.property)
  have pos(i l):0≤E₀.actualStrength R order p C i (loc i l).1 d (physicalLatticeSite (step:ℝ) (loc i l).2.val):=by
    rw [E₀.actualStrength_eq R order p C i (loc i l).1 d ⟨_,hit i l⟩]
    exact (by norm_num : (0:ℝ)≤1/2).trans (floor i (loc i l).1 _)
  let Q:=fun i:↥E₀.labels=>powerGaussianFamily (G i) (2*par.β/x)
    (physical_band_radius par band).1 (physical_band_radius par band).2.1
  let original:=fun (i:↥E₀.labels)(l:Fin (Fintype.card (E₀.chargedGridIndex R i step)))=>
    let a:=loc i l
    let c:=physicalLatticeSite (step:ℝ) a.2.val
    (materialAmplitudePrimary (((Q i).plan a.1).family d c) (E₀.amplitude R i)
      ((E₀.amplitude_data R).1 i).1).reweight
        (fun _=>(((step:ℝ)/d)^n)*((R i.val).packet.density a.1:ℝ)*E₀.actualStrength R order p C i a.1 d c)
  have same(i):original i=prim i:=by
    funext l
    change _=(materialAmplitudePrimary _ _ _).reweight
      (fun _=>(((step:ℝ)/d)^n)*((R i.val).packet.density (loc i l).1:ℝ)*
        max 0 (E₀.actualStrength R order p C i (loc i l).1 d (physicalLatticeSite (step:ℝ) (loc i l).2.val)))
    rw [max_eq_right (pos i l)]
  let prior:=E₀.powered_lattice_weight R order p C par band hh admitted step N (Fintype.card L)
    ob ax W compact inside (h^x) ε (Real.rpow_nonneg hh.le _) eps
  obtain ⟨_,_,A,atoms,chosen,approx,_⟩:=prior floor
  have pn(i): (A i).primary=prim i:=((chosen i).1.trans (same i))
  have charts(i):(A i).chart=ob:=(chosen i).2.1
  refine ⟨atoms,fun i=>(chosen i).2.2.2,?_⟩
  intro o ob₀ sampled grid
  let b:=labels o
  have bo:ob b=ob₀:=by dsimp only [b,ob,ob₀];rw [Equiv.symm_apply_apply]
  have bw:W b=site.obs o:=by dsimp only [W,b];rw [Equiv.symm_apply_apply]
  let err:=fun (i:↥E₀.labels)(l:Fin (Fintype.card (E₀.chargedGridIndex R i step)))=>
    (atoms i).diagonal (prim i l) ob₀-(A i).continuum (G i).law₀ l b
  have reg(i l):ContDiffOn ℝ N (err i l) ob₀.target:=by
    letI : CompactSpace (R i.val).packet.commonBody:=isCompact_iff_compactSpace.mp (G i).compactAngle
    letI: IsFiniteMeasure (G i).law₀:=(G i).law₀_finite
    have smooth:=((A i).family.atInput l b).mean_regular (G i).law₀
    change ContDiffOn ℝ N ((A i).continuum (G i).law₀ l b) ((A i).chart b).target at smooth
    rw [charts i,bo] at smooth
    have atom:ContDiffOn ℝ N ((atoms i).diagonal (prim i l) ob₀) ob₀.target:=
      ((atoms i).diagonal_smooth (prim i l) ob₀ (original_mixed_chart_maximal (site:=site) o)).of_le (by simp)
    exact atom.sub smooth
  have integral(i l y):(A i).continuum (G i).law₀ l b y=
      ∫θ,(prim i l).chartMean ob₀ θ y ∂(G i).law₀:=by
    change (∫θ,((A i).primary l).chartMean ((A i).chart b) θ y ∂(G i).law₀)=_
    rw [pn i,charts i,bo]
  have exactRead:(fun y=>∑i:↥E₀.labels,∑l,err i l y)=sampled-grid:=by
    funext y
    dsimp only [sampled,grid,Pi.sub_apply]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [err,Pi.sub_apply,Finset.sum_sub_distrib,integral]
    rw [E₀.charged_grid_reindex R order p C par band i d step ob₀ y]
  refine ⟨exactRead ▸ ContDiffOn.sum (s:=Finset.univ) (fun i _=>
    ContDiffOn.sum (s:=Finset.univ) (fun l _=>reg i l)),?_⟩
  intro z hz k hk
  rw [←exactRead]
  have observed:=approx b z (bw.symm ▸ hz) k hk (h^x) (Real.rpow_nonneg hh.le _) le_rfl
  change (h^x)^k*‖iteratedFDeriv ℝ k (fun y=>∑i:↥E₀.labels,∑l,
    ((atoms i).diagonal (original i l) (ob b)-(A i).continuum (G i).law₀ l b) y) z‖<ε at observed
  simpa only [same,bo,err] using observed

/-- Total grid fee for the two actual physical powers of the same feedback parameters. -/
def physicalFrozenGridPairFee {L₀:Type*} [Fintype L₀] (base:BufferedScalarAtlas L₀ n M)
    (window:MixedPriceGeometry base) (p N Ngrid count:ℕ) {stage:ℕ} (par:PhysicalFeedbackParameters n stage)
    (mass joint rate cap:ℝ) (positive:0<rate) (prices:ℕ→ℝ) : ℝ :=
  let amp:=materialNativeAmplitudePrice base window (N+1)
  let transition:=(compact_material_native_transition_price base.chart base.smoothChart window.window
    (fun l=>(window.closed l).isCompact) window.inside (N+1)).choose
  let fee:=fun x (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)=>
    physicalFrozenGridObserverFee n p N Ngrid count amp transition rate cap (2*par.β/x) mass joint
      positive (physical_band_radius par band).1 prices (physicalMaterialOverlap (n:=n) M L₀)
  max 1 (max (fee _ (Or.inl rfl)) (fee _ (Or.inr rfl)))

/-- A positive moment rule can be fixed independently at each charged sheet and
lattice site. The two errors refer to its own registered diagonal in every observer. -/
def ReachedGaussianPartition.SitewisePrimaryReturn (order p N:ℕ) (C:ℝ) {stage:ℕ}
    (par:PhysicalFeedbackParameters n stage) {x:ℝ}
    (band:x=blockExponent stage ∨ x=blockExponent stage+2*par.β)
    (h d:ℝ) (step:{s:ℝ//0<s}) (angular leftBound rightBound:ℝ) : Prop :=
  let G:=E₀.gaussian R order
  let prim:=fun i=>E₀.chargedGridPrimary R order p C par band i d step
  ∀ atoms:∀ i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (G i).law₀,
    (∀o:L,let ob:=site.chart o
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let grid:=fun z=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p C par band i d step ob z
      ∀ z∈site.obs o,∀ k≤N,(h^x)^k*‖iteratedFDeriv ℝ k (sampled-grid) z‖≤angular) →
    ∀o:L,let ob:=site.chart o
    let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
    let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
    let leading:=chartTensorField ob site.demand.val-chartTensorField ob
      (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
    ∀z∈site.obs o,∀k≤N,∀u v:Model,
      Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (h^x)
        (leftBound*(‖u‖*‖v‖))) ∧
      Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h^x)
        (rightBound*(‖u‖*‖v‖)))

/-- Pay both parts of the broad Fourier mean on one realized state. Its first component
compares the continuous spatial primary to the genuine positive spatial and angular lattice.
Its second component uses the same physical tensor and the same intrinsic strain. -/
theorem ReachedGaussianPartition.charged_grid_component_jets_of_site_atoms (order p N J Ngrid:ℕ) (fit:N+p+5≤J)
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
    ∀atoms:∀i:↥E₀.labels,Fin (Fintype.card (E₀.chargedGridIndex R i step))→OriginalAngularAtoms (G i).law₀,
      (∀o:L,let ob:=site.chart o
        let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
        let grid:=fun z=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p C par band i d step ob z
        ∀z∈site.obs o,∀k≤N,(h^x)^k*‖iteratedFDeriv ℝ k (sampled-grid) z‖≤angular) →
      ∀o:L,let ob:=site.chart o
      let physical:=fun z=>∑i:↥E₀.labels,chartTensorField ob (E₀.integratedRoomTensor R order p C par band i d).val z
      let sampled:=fun z=>∑i:↥E₀.labels,∑l,(atoms i l).diagonal (prim i l) ob z
      let leading:=chartTensorField ob site.demand.val-chartTensorField ob
        (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order p C d).field)
      ∀z∈site.obs o,z∈CenteredGaussianMenu.sourceInterior site o→∀k≤N,∀u v:Model,
        Nonempty (QuarticComponentJet (fun y=>(physical y-sampled y) u v) z k (h^x)
          ((leftFee*h^(9/8:ℝ))*(‖u‖*‖v‖))) ∧
        Nonempty (QuarticComponentJet (fun y=>(leading y-physical y) u v) z k (h^x)
          ((rightFee*h^(9/8:ℝ))*(‖u‖*‖v‖))) := by
  classical
  intro stages G d prim gridFee contFee leftCap rightCap lawMass sheetMass gaussian weights
    admitted within mesh floor atoms angle
  have success(i:↥E₀.labels)(a)(z:Model)(hz:z∈closedBall (R i.val).center (E₀.width i.val)):
      0≤E₀.actualStrength R order p C i a d z:=by
    let pt:(E₀.equation R i).domain:=⟨z,(E₀.buffer i.val).2.trans inter_subset_left hz⟩
    rw [E₀.actualStrength_eq R order p C i a d pt]
    exact (by norm_num : (0:ℝ)≤1/2).trans (floor i a pt)
  let amp:=materialNativeAmplitudePrice site.atlas ⟨site.window,site.closed,site.inside⟩ (N+1)
  let A:=(compact_material_native_transition_price site.atlas.chart site.atlas.smoothChart site.window
    (fun l=>(site.closed l).isCompact) site.inside (N+1)).choose
  let localFee:=physicalFrozenGridObserverFee n p N Ngrid count amp A rate cap (2*par.β/x) mass joint
    positive (physical_band_radius par band).1 prices (physicalMaterialOverlap (n:=n) M L)
  have feeLe:localFee≤gridFee:=by
    rcases band with rfl|rfl
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  let sc:=(d/(w:ℝ))^(p+1)+((step:ℝ)/d)^Ngrid
  have scNonneg:0≤sc:=
    add_nonneg (pow_nonneg (div_nonneg (Real.sqrt_nonneg _) w.property.le) _)
      (pow_nonneg (div_nonneg step.property.le (Real.sqrt_nonneg _)) _)
  intro o ob physical sampled leading z hz observed k hk u v
  have continuousPart:=E₀.positive_primary_component_at_entry R order p N J fit C count counted cut
    par band hh rate cap positive early w one bumps siteSmall mass joint mpos prices rightFee rightCap
    lawMass sheetMass gaussian weights admitted within success o z observed k hk u v
  refine ⟨?_,continuousPart⟩
  let grid:=fun y=>∑i:↥E₀.labels,E₀.chargedGridObserverMean R order p C par band i d step ob y
  let Δ:=fun y=>∑i:↥E₀.labels,chartTensorField ob (E₀.chargedGridErrorTensor R order p C par band i d step).val y
  have obMax:=original_mixed_chart_maximal (site:=site) o
  have oz:z∈ob.target:=(interior_subset observed).1
  have «near»:Δ=ᶠ[𝓝 z] grid-physical:=by
    filter_upwards [ob.open_target.mem_nhds oz] with y hy
    change (∑i:↥E₀.labels,_)=(∑i:↥E₀.labels,_)-(∑i:↥E₀.labels,_)
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _=>
      E₀.charged_grid_observer_read R order p C par band hh i (admitted i) step ob obMax hy
  have localGrid:=(E₀.charged_grid_observer_price R order p N J Ngrid (by omega) C count counted cut
    par band hh rate cap positive early w one bumps siteSmall mass joint prices step lawMass sheetMass gaussian
    weights admitted within mesh success o).2 k hk z observed
  change (h^x)^k*‖iteratedFDeriv ℝ k Δ z‖≤sc*localFee at localGrid
  rw [(«near».iteratedFDeriv ℝ k).eq_of_nhds] at localGrid
  have observedAtoms:(h^x)^k*‖iteratedFDeriv ℝ k (sampled-grid) z‖≤angular:=
    angle o z hz k hk
  have sr:ContDiffOn ℝ ∞ sampled ob.target:=
    ContDiffOn.sum (s:=Finset.univ) fun i _=>ContDiffOn.sum (s:=Finset.univ) fun l _=>
      (atoms i l).diagonal_smooth (prim i l) ob obMax
  have sampledReg:ContDiffAt ℝ k sampled z:=(sr.contDiffAt (ob.open_target.mem_nhds oz)).of_le (by simp)
  have gr:ContDiffOn ℝ k grid ob.target:=ContDiffOn.sum (s:=Finset.univ) fun i _=>
    E₀.charged_grid_observer_regular R order p k C par band hh i (admitted i) step ob obMax
  have gridReg:ContDiffAt ℝ k grid z:=gr.contDiffAt (ob.open_target.mem_nhds oz)
  have angleReg:ContDiffAt ℝ k (sampled-grid) z:=sampledReg.sub gridReg
  have pr:ContDiffOn ℝ ∞ physical ob.target:=by
    apply ContDiffOn.sum (s:=Finset.univ)
    intro i _
    let e:=site.chart (owner i.val)
    have source:tsupport (E₀.amplitude R i)⊆e.source:=by
      rw [((E₀.amplitude_data R).1 i).2.2.1]
      exact (E₀.subordinate i).trans inter_subset_left
    have full:=materialPatchTensor_regular e (original_mixed_chart_maximal (site:=site) _)
      (E₀.integratedRoomForm R order p C par band i d) (E₀.integrated_room_symmetric R order p C par band i d)
      (E₀.integrated_room_smooth R order p C par band hh i (admitted i) (success i)).2
      (tsupport (E₀.amplitude R i)) (isClosed_tsupport _) source (E₀.integrated_room_off R order p C par band i d)
      ob obMax
    exact full
  have physReg:ContDiffAt ℝ k physical z:=(pr.contDiffAt (ob.open_target.mem_nhds oz)).of_le (by simp)
  have reading:(physical-sampled)=(-1:ℝ) • ((grid-physical)+(sampled-grid)):=by
    rw [neg_one_smul]
    abel
  apply quadrature_bilinear_jet ob.open_target oz (f:=physical-sampled) (physReg.sub sampledReg).contDiffWithinAt
    (Real.rpow_nonneg hh.le _) _ u v
  rw [reading,iteratedFDeriv_const_smul_apply' ((gridReg.sub physReg).add angleReg),
    norm_smul,Real.norm_eq_abs,abs_neg,abs_one,one_mul,iteratedFDeriv_add_apply (gridReg.sub physReg) angleReg]
  calc
    _≤(h^x)^k*(‖iteratedFDeriv ℝ k (grid-physical) z‖+‖iteratedFDeriv ℝ k (sampled-grid) z‖):=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (Real.rpow_nonneg hh.le _) _)
    _≤sc*localFee+angular:=by rw [mul_add];exact add_le_add localGrid observedAtoms
    _≤leftFee*h^(9/8:ℝ):=(add_le_add_right (mul_le_mul_of_nonneg_left feeLe scNonneg) _).trans leftCap

end ReachedPhysicalCoefficients
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
