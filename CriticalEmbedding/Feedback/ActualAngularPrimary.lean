import CriticalEmbedding.Feedback.ActualGroupedPrimary
import CriticalEmbedding.Feedback.FinePaidLattice

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
section ActualKeptPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}

section RegisteredGroupedPrimary
open Metric Filter Convergence.Smoothing
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 82000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 4096
local notation "Y" => CriticalEmbedding.E (criticalDim n)
variable {L : Type*} [Fintype L] [DecidableEq L]

@[reducible] private local instance registeredWeightedGroupFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredWeightedGroupFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))


variable {site : MixedPhysicalSite (ℕ⊕ℕ) L n M}

/-- Charge the physical slots of the revised lattice itself. No price is
charged for derivatives on the complement of the closed position support. -/
theorem registered_weighted_primary
    (A : MixedPhysicalWeight (ℕ⊕ℕ) n M) (zero : A.weight.mean = 0)
    (J : ℕ) (a : Fin A.weight.count → ℝ) (count count' : ℝ) (cp : 0 < count)
    (active : ∀ x : M, ((registeredFineReplaceActive Finset.univ
      A.weight.realField A.weight.imagField x).card:ℝ) ≤ count')
    (budget : ∀ i, |a i|*registeredClosedMultiplicity n (Fintype.card L)*count' ≤ count)
    (rows : ∀ i, RegisteredFineWeightedSlot site (A.weight.realField i)
      (A.weight.imagField i) J ⟨1,one_pos⟩ count (a i))
    (joint : ∀ m : ℕ, m+3 ≤ J →
      RegisteredFineJointAt site (∑ i, A.weight.realField i) (∑ i, A.weight.imagField i)
        (m+2) ⟨1,one_pos⟩)
    (φ : (ℕ⊕ℕ) → M → ℝ) (ω : (ℕ⊕ℕ) → ℝ) :
    let installed := site.withMaterialPhases φ ω
    ∀ m : ℕ, m+3 ≤ J → ∃ p : PrimaryFeedbackComponents installed m 1 1, p.selected = A ∧
      ∀ o, p.data.carrier o = (registeredPrimaryCarrierTable installed p.selected o).phase := by
  classical
  intro installed m order
  let F := A.weight.realField
  let H := A.weight.imagField
  let B := registeredClosedMultiplicity n (Fintype.card L)
  let S := fun i => tsupport (F i) ∪ tsupport (H i)
  let speed := site.amplitude^(-(1:ℝ)/40)
  let b := max count' 1
  have bp : 0 < b := zero_lt_one.trans_le (le_max_right _ _)
  have ns : 0 ≤ speed := Real.rpow_nonneg site.positive.le _
  have total : A.weight.field = ∑ i, F i := by
    change A.weight.mean + (∑ i, F i) = _
    rw [zero,zero_add]
  refine registered_joint_primary (site:=site) A zero m (∑ i, F i) (∑ i, H i) total
    (joint m order) ?_ φ ω
  intro o z hz
  let ob := site.chart o
  let x := ob.symm z
  have hit : z ∈ ob.target :=
    nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _ hz
  let bill := fun i => if x ∈ S i then speed/b else 0
  have cap : (∑ i, bill i) ≤ speed := by
    have card : ((Finset.univ.filter fun i => x ∈ S i).card:ℝ) ≤ b :=
      (active x).trans (le_max_left _ _)
    dsimp only [bill]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right card (div_nonneg ns bp.le)).trans_eq ?_
    rw [mul_comm,div_mul_cancel₀ _ bp.ne']
  refine le_trans ?_ cap
  apply Finset.sum_le_sum
  intro i _
  apply (registered_primary_position_price_le site A m o z i _).mpr
  have raw := ((rows i).1 m order o).2.2.2.2 z hz
  by_cases here : x ∈ S i
  · have fits : |a i|*B*(speed/count) ≤ speed/b :=
      registered_fine_supported_quote S (fun j => |a j|*B) (bound:=count') cp active budget i x here speed ns
    have eq : bill i = speed/b := if_pos here
    rw [eq]
    exact ⟨raw.1.1.trans fits,fun j hj => (raw.1.2 j hj).trans fits⟩
  have eq : bill i = 0 := if_neg here
  rw [eq]
  exact nativePacketBound_off_support (F i) ob z hit (fun h => here (Or.inl h)) (m+2) site.δ

#print axioms registered_weighted_primary

end RegisteredGroupedPrimary

section RegisteredFineAssemblyFields
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
open Function Filter IsManifold GaussianPrimary Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))
variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}


section RegisteredFineContributions
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open Metric Filter
set_option maxHeartbeats 164000000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false

@[reducible] private local instance registeredWeightedPaidFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance registeredWeightedPaidFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

/-- The actual joint position and strain purchase has the original
grade, unit constants and the same table as the paid two-band velocities.
The representatives of repeated marks are chosen before the gain. -/
theorem OriginalTerminalTemplates.registered_fine_angular_primary [DecidableEq L]
    (geometry : MixedPriceGeometry atlas)
    {stage dim degree : ℕ} {pow₀ : Pos} (par : PhysicalFeedbackParameters n stage)
    (grade tags : ℕ) (seed : NativeGridSeedCosts) (request : RegisteredPhysicalQuote)
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)} {a₀ material : ℕ}
    (budget : RegisteredHermiteBudget ids 7
      (quarticFeedbackBase grade (nativeGridFeedbackDepth n stage) 0+3)
      (2*nativeGridFeedbackDepth n stage+1) par dim pow₀ a₀ material degree) :
    let depth := nativeGridFeedbackDepth n stage
    let J := quarticFeedbackBase grade depth 0+3
    let L₀ := 2*depth+1
    ∀ (floor freq : ℝ) (fee solution : Fin (L₀+1) → ℝ)
    {radius : ℝ} {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
    (rooms : ∀ p : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner p) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner p))) (nativeRadialBodies (ordinaryBody (owner p))) radius p)
    (part : ReachedGaussianPartition rooms) (positionPrice : ℝ)
    (same : site.atlas = atlas) (windows : site.window = geometry.window)
    (width : site.exponent = blockExponent stage+2*par.β)
    (bought : OriginalTerminalTemplates.registeredFineGridFieldsWith
      (parameter:=parameter) cbk (J:=J) (L₀:=L₀) (dim:=dim) (degree:=degree)
      (pow₀:=pow₀) par floor freq (registeredFineTransitionTolerance atlas geometry J (⟨1,one_pos⟩ : Pos))
      fee solution (site:=site) (owner:=owner) rooms part positionPrice true)
    (order : ℕ) (step : Pos)
    (arity : ∀ i : ↥part.labels, Fin (rooms i.val).packet.count → ℕ)
    (selected : ∀ i, (rooms i.val).packet.arity = fun j => arity i j+1)
    {slots : ℕ}
    (packets : ∀ _b : Fin 2, ∀ z : Σ i : ↥part.labels, part.chargedGridIndex rooms i step,
      RadialFixedMomentPacket (arity z.1) degree slots)
    {halo : ℝ} (haloNN : 0 ≤ halo),
    let Node := Σ i : ↥part.labels, part.chargedGridIndex rooms i step × Fin slots
    let Key := Σ _b : Fin 2, Node
    let center := fun a : Key => physicalLatticeSite (step:ℝ) a.2.2.1.2.val
    let zone := chargedVisibleClusterZone site.chart (fun a : Key => owner a.2.1.val)
      center (fun a => (rooms a.2.1.val).packet.window) halo
    let ratio := fun a : Key => (rooms a.2.1.val).packet.fieldRatio a.2.2.1.1 (center a) ∘
      (rooms a.2.1.val).packet.key a.2.2.1.1 ∘ radialMomentCommonRead (rooms a.2.1.val).packet.sheet
        (rooms a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
    let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
    (∀ a, a ∈ zone a → draw a ∉ Endpoint.spectralFailure (ratio a) (site.amplitude^par.η)) →
    ∀ (fresh : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M)
      (other : (ℕ⊕ℕ) → M → ℝ) (later : (ℕ⊕ℕ) → ℝ),
    let h₀ := site.amplitude
    let mesh : Pos := ⟨Real.sqrt (h₀^blockExponent stage),Real.sqrt_pos.mpr
      (Real.rpow_pos_of_pos site.positive _)⟩
    let v : Pos := ⟨Real.sqrt (h₀^(blockExponent stage+2*par.β)),
      Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => dim) (fun _ => pow₀)) : ℝ)
    let count := h₀^(-(4*C₀*(par.β+par.η)))
    let index := fun i : ↥part.labels => (Fintype.equivFin (part.chargedGridIndex rooms i step)).symm
    let atoms := fun i l => part.radialSiteMomentAtoms rooms order i (arity i) (selected i)
      (packets 0 ⟨i,index i l⟩)
    let W : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
      ⟨originalSiteLatticeWeight atoms fresh (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
    let wave := chargedWaveRegister W.weight.count v later
    ∀ src : Fin W.weight.count → FixedGaussianMaterial site,
    let phase := chargedPhaseRegister src other
    let actual := site.withMaterialPhases phase wave
    let groups := part.chargedGridRoom rooms order step atoms
    let number : Node ≃ Fin W.weight.count :=
      registered_actual_ticket (fun i => part.chargedGridIndex rooms i step) slots
    ∀ cover : MixedPrimaryCover actual W,
    part.ChargedBufferedLayout rooms cover src (part.chargedGridPhaseData rooms order step v atoms) groups →
    (∀ a, groups (number a) = a.1) →
    ∀ {Cut : Type*} [Fintype Cut] [DecidableEq Cut] (G : RegisteredGridSpectrum actual W W W 0 Cut)
      (origins : L → X) (idx : Cut → Fin n → ℤ),
    (∀ q, G.body q = physicalGridSourceBody site.atlas site.center site.scale origins
      mesh (G.origin q) (idx q)) →
    (∀ q, (G.partition q : M → ℝ) = physicalGridMask site.atlas site.center site.scale
      origins mesh (G.origin q) (idx q)) →
    RegisteredGridSpectrum.roomPaletteBound site phase wave G cover →
    Function.Injective (fun q => (G.origin q,idx q)) →
    ∀ (degree₀ J₁ : ℕ) (scalar : ℝ) (fees : ℕ → ℝ × ℝ) (M₀ : ℝ≥0)
      (w : Pos), (v:ℝ) ≤ w → (step:ℝ) = (v:ℝ)*h₀^par.β →
    part.PhysicalBumps rooms w →
    (∀ i : ↥part.labels, (rooms i.val).ground.cut = physicalGroundCutoff n) →
    ∀ lower : 0 < floor, 0 ≤ freq →
    (∀ i : ↥part.labels, (rooms i.val).packet.PolynomialGaussianBounds radius floor freq) →
    ∀ Kright α : ℝ, 0 < Kright → 0 < α →
    (∀ i : ↥part.labels, (part.gaussian rooms order i).law₀.real univ ≤ M₀) →
    (∀ (i : ↥part.labels) a, ((rooms i.val).packet.density a:ℝ) ≤ M₀) →
    (∀ (i : ↥part.labels) a j, j ≤ degree₀ →
      WeightedJetBound (J₁-j) w (part.equation rooms i).domain
        (fun z => (w:ℝ)^j • (part.sharedTargets rooms order scalar j).densityRead
          rooms part order j scalar i a z) (fees j).2) →
    let mass : ℝ≥0 := ⟨2*Real.sqrt M₀,by positivity⟩
    let intensity : ℝ≥0 := ⟨Real.sqrt ((M₀:ℝ)*physicalDensityPolynomialFee degree₀ 0 fees),
      Real.sqrt_nonneg _⟩
    let N := quarticFeedbackOrder grade depth
    let signal := (2:ℝ)^(N+1) * materialNativeAmplitudePrice atlas geometry (N+1) *
      ((groundParameterMenu n floor freq lower).positionPrice (N+1):ℝ)
    let shape := (registeredReturnTariff N signal freq (Kright/α)).toNNReal
    let reply := { request with mass := mass, intensity := intensity, shape := shape,
      frequency := freq.toNNReal }
    let cost := registeredFirstMovement (registeredPhysicalAtomsFrom geometry stage grade
      tags slots seed dim pow₀ request.pre mass intensity shape freq.toNNReal)
    let rate := cost.primaryCount.coefficient
    RegisteredFineQuotePaid geometry par grade tags slots dim pow₀ seed reply positionPrice h₀ →
    cover.countRate = rate →
    (cover.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(par.β+par.η) →
    (∀ q : ℕ, (q:ℝ) ≤ registeredClosedMultiplicity n (Fintype.card L)*8*
      (rate:ℝ)*h₀^(-(C₀*(par.β+par.η))) → (q:ℝ) ≤ count) →
    let Used := registeredFineSlotsUsed (site:=site) (phase:=phase) (wave:=wave) G
    let live := fun (i : ↥part.labels) (l : Fin (Fintype.card (part.chargedGridIndex rooms i step)))
        (θ : (rooms i.val).packet.commonBody) (q : Cut) =>
      ∃ j : Fin slots, (atoms i l).point j = θ ∧
        ∃ p : Used, p.val.1 = q ∧ p.val.2 = number ⟨i,index i l,j⟩
    let receipt := fun (i : ↥part.labels) (l : Fin (Fintype.card (part.chargedGridIndex rooms i step)))
        (θ : (rooms i.val).packet.commonBody) (F H : M → Y) =>
      let D := {q : Cut // live i l θ q}
      let loc := index i l
      let a := loc.1
      let c := physicalLatticeSite (step:ℝ) loc.2.val
      let P := (rooms i.val).packet
      let field := P.original a
      let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key a θ).val)
      let o := owner i.val
      let ob := site.chart o
      let d₀ := registeredPrimaryWidth v
      let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
        (fun _ : Unit => fun x => ξ (x-c)) (fun _ : Unit => (d₀:ℝ)^2)
      ∃ (guard : D → Set X) (U V : D → M → Y),
        F = ∑ q, U q ∧ H = ∑ q, V q ∧
        ∀ q : D,
          let b := G.origin q.val
          let mask := physicalGridMask site.atlas site.center site.scale origins mesh b (idx q.val)
          let source := ob.target.indicator (mask ∘ (ob.symm : X → M))
          (tsupport (G.partition q.val)).Nonempty ∧
          RegisteredFineContribution site o b
            (nativeGridCenter (origins b) mesh (idx q.val)) (materialGridRadius n mesh)
            J (⟨1,one_pos⟩ : Pos) count v c ξ (guard q) (U q) (V q) ∧
          (rooms i.val).RegisteredFineVisits a θ c v L₀ source (guard q) (U q) (V q) ∧
          guard q ⊆ closedBall (rooms i.val).center (part.width i.val) ∧
          RegisteredFineSharpClock ob (J+registeredFineMoments par) d₀ carrier (U q) (V q) (guard q) (positionPrice*h₀^(-par.η))
    let centre := fun i l => physicalLatticeSite (step:ℝ) (index i l).2.val
    let jac := ((step:ℝ)/(v:ℝ))^n
    let strength := fun (i : ↥part.labels) l => ((rooms i.val).packet.density (index i l).1:ℝ) *
      max 0 (part.actualStrength rooms order degree₀ scalar i (index i l).1 v (centre i l))
    ∃ raw : ∀ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step)) →
        GlobalSamplingPrimary ((rooms i.val).packet.commonBody) n M,
      (∀ i l, ∀ θ ∈ range (atoms i l).point,
        receipt i l θ ((raw i l).realPosition θ) ((raw i l).imagPosition θ)) ∧
      ∀ gain : part.registeredSheetIndex rooms step → ℝ, (∀ i, gain i ≤ 2) →
      let base := fun i l => (raw i l).reweight (fun _ => jac*strength i l)
      let revised := fun i l => (base i l).reweight (fun _ => gain ⟨i,l⟩)
      let R : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
        ⟨originalSiteLatticeWeight atoms revised (fun _ => (v:ℝ)^2),sampledPrimaryLabel⟩
      let F : Fin W.weight.count → M → Y := R.weight.realField
      let H : Fin W.weight.count → M → Y := R.weight.imagField
      let layout₁ := Σ a : (Σ i : ↥part.labels, Fin (Fintype.card (part.chargedGridIndex rooms i step))),
        Fin 1 × Fin (atoms a.1 a.2).count
      let enum : Fin W.weight.count ≃ layout₁ := (Fintype.equivFin layout₁).symm
      let source := fun s => owner (enum s).1.1.val
      let mag := fun s =>
        let i := (enum s).1.1
        let l := (enum s).1.2
        let j := (enum s).2.2
        Real.sqrt (gain ⟨i,l⟩)*(Real.sqrt jac*Real.sqrt ((atoms i l).weight j * strength i l))
      let full := J+registeredFineMoments par
      let price := |positionPrice|*h₀^(-par.η)
      let B := registeredClosedMultiplicity n (Fintype.card L)
      (∀ s,
        let i := (enum s).1.1
        let l := (enum s).1.2
        let θ := (atoms i l).point (enum s).2.2
        (0 ≤ mag s ∧ mag s ≤ h₀^((n:ℝ)*par.β/2)*((mass*intensity:ℝ≥0):ℝ) ∧
          mag s ≤ ((mass*intensity:ℝ≥0):ℝ)) ∧
        F s = mag s • (raw i l).realPosition θ ∧ H s = mag s • (raw i l).imagPosition θ) ∧
      (∀ s, ContMDiff IM 𝓘(ℝ,Y) ∞ (H s) ∧
        RegisteredFineWeightedSlot site (F s) (H s) J (⟨1,one_pos⟩ : Pos) count (mag s)) ∧
      (∀ s, |mag s|*B*((slots:ℝ)*B*8*(rate:ℝ)*h₀^(-(C₀*(par.β+par.η)))) ≤ count) ∧
      (∀ s, ∀ x ∈ tsupport (F s) ∪ tsupport (H s), Nonempty Used) ∧
      let bill := ((mass*intensity:ℝ≥0):ℝ)*(B*price)
      registeredFineReplace W Finset.univ F H R.weight.realSmooth = R ∧
      RegisteredFineReplacementRows site phase wave W source F H R.weight.realSmooth full v bill ∧
      (∀ x : M, ((registeredFineReplaceActive Finset.univ F H x).card:ℝ) ≤
        (slots:ℝ)*B*8*(rate:ℝ)*h₀^(-(C₀*(par.β+par.η)))) ∧
      (∀ m : ℕ, m+3 ≤ J → RegisteredFineJointAt site (∑ s, F s) (∑ s, H s) (m+2) (⟨1,one_pos⟩ : Pos)) ∧
      (∃ P : PrimaryFeedbackComponents actual grade 1 1, P.selected = R ∧
        ∀ o, P.data.carrier o = (registeredPrimaryCarrierTable actual P.selected o).phase) ∧
      ∀ j : Fin 3,
      let k := quarticFeedbackSourceOrder grade depth j
      ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
      let width₁ : Pos := ⟨Real.sqrt (h₀^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
      ∀ o : L, ∀ z ∈ site.obs o,
      let active := registeredFineReplaceActive Finset.univ F H ((site.chart o).symm z)
      let charge := (active.card:ℝ)*registeredFineObserverFee site k v width₁ bill
      cost.primary.Pays h₀ site.δ (par.β+par.η) 0 charge ∧
        actual.observedVelocityWindow R o k width₁ cost.primary (par.β+par.η) 0 z := by
  classical
  intro depth J L₀ floor freq fee solution radius site owner rooms part positionPrice same
    windows width bought order step arity selected slots packets halo haloNN
    Node Key center zone ratio draw tested fresh other later h₀ mesh v C₀ count index atoms
    W wave src phase actual groups number cover layout read Cut finiteCut decCut G origins idx body masks
    palette distinct degree₀ J₁ scalar fees M₀ w within spacing bumps cut lower high early
    Kright α kpos hα lawBound sheetMass density mass intensity N signal shape reply cost rate
    entryQuote amount loss ticket Used live receipt centre jac strength
  obtain ⟨raw,paid,table⟩ :=
    OriginalTerminalTemplates.registered_fine_paid_lattice
      (parameter:=parameter) (cbk:=cbk) (dim:=dim) (degree:=degree) (pow₀:=pow₀)
      (site:=site) (owner:=owner) (radius:=radius)
      geometry par grade tags seed request budget floor freq ⟨1,one_pos⟩ fee solution
      rooms part positionPrice same windows width bought order step arity selected packets haloNN
      tested fresh other later src cover layout read G origins idx body masks palette distinct
      degree₀ J₁ scalar fees M₀ w within spacing bumps cut lower high early Kright α kpos hα
      lawBound sheetMass density entryQuote amount loss ticket
  refine ⟨raw,paid,?_⟩
  intro gain upper base revised R F H layout₁ enum source mag full price B
  obtain ⟨realized,perSlot,charge,used,tableEq,rows,counted,joint,window⟩ := table gain upper
  refine ⟨realized,perSlot,charge,used,?_⟩
  intro bill
  refine ⟨tableEq,rows,counted,joint,?_,window⟩
  have fit : grade+3 ≤ J := Nat.add_le_add_right (quarticFeedbackBase_ge grade depth 0) 3
  exact registered_weighted_primary (site:=site) R rfl J mag count
    ((slots:ℝ)*B*8*(rate:ℝ)*h₀^(-(C₀*(par.β+par.η)))) (Real.rpow_pos_of_pos site.positive _)
    counted charge (fun i => (perSlot i).2) joint phase wave grade fit

#print axioms OriginalTerminalTemplates.registered_fine_angular_primary

end RegisteredFineContributions
end RegisteredFineAssemblyFields
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
