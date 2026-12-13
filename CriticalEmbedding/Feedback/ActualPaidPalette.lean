import CriticalEmbedding.Feedback.ActualHermiteRenewal
import CriticalEmbedding.Feedback.ActualGroupedPrimary
import CriticalEmbedding.Feedback.ActualSlopePrice
import CriticalEmbedding.Feedback.ActualGridShift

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
section ActualPaidPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}

section RegisteredJointCharges

variable {L : Type*} [Fintype L] {h : ℕ}
    {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "JointSite" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M
local notation "JointWeight" => MixedPhysicalWeight (ℕ ⊕ ℕ) n M
local notation "JointLetter" => (ℕ ⊕ ℕ)

/-- Measure the actual tensor after summing all owners, before
taking the supremum over points and charts. -/
def registeredNormalKernelCharge (site : JointSite) (U : JointWeight)
    (P : QuarticMeanField n M) (m : ℕ) : ℝ :=
  sSup (insert 0 {c : ℝ | ∃ a z, z ∈ site.obs a ∧
    c = registeredExactNormalKernel site U P m a z})

set_option maxHeartbeats 20000000 in
theorem registered_normal_kernel_charge_le (site : JointSite) (U : JointWeight)
    (P : QuarticMeanField n M) (m : ℕ) (price : ℝ) :
    registeredNormalKernelCharge site U P m ≤ price ↔
      0 ≤ price ∧ ∀ a z, z ∈ site.obs a →
        registeredExactNormalKernel site U P m a z ≤ price := by
  classical
  let D := insert 0 {c : ℝ | ∃ a z, z ∈ site.obs a ∧
    c = registeredExactNormalKernel site U P m a z}
  let T := registeredPrimaryOpposite site (registeredWithMean U P)
  let d : Pos := ⟨site.δ,Real.rpow_pos_of_pos site.positive _⟩
  let quote := fun a => registeredWindowCost m d (site.obs a)
    (chartTensorField (site.chart a) T.val)
  have received (a : L) : ForcingJet m d (site.chart a).target (site.obs a)
      (chartTensorField (site.chart a) T.val) (quote a) := by
    have he := nativeChart_mem_maximalAtlas (site.atlas.smoothChart a) (site.center a) site.scale
    have compact : IsCompact (site.obs a) :=
      nativeOuterCutoff_hasCompactSupport (site.atlas.compactCutoff a) _ _
    have sub : site.obs a ⊆ (site.chart a).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _
    exact (registered_window_jet m d _ _ _ compact (site.chart a).open_target sub
      (registered_primary_opposite_smooth site (registeredWithMean U P) _ he)).1
  have nn (a : L) : 0 ≤ quote a := (received a).budget.2.1
  have bounded : BddAbove D := by
    refine ⟨∑ a, quote a,?_⟩
    intro c hc
    rcases hc with rfl | ⟨a,z,hz,rfl⟩
    · exact Finset.sum_nonneg (fun a _ => nn a)
    have hit : z ∈ (site.chart a).target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) _ _ hz
    apply le_trans _ (Finset.single_le_sum (fun a _ => nn a) (Finset.mem_univ a))
    apply (registered_window_jet m d {z} (site.chart a).target
      (chartTensorField (site.chart a) T.val) isCompact_singleton (site.chart a).open_target
      (singleton_subset_iff.mpr hit) (received a).smooth).2
    refine ⟨(received a).smooth,(received a).budget.1,nn a,?_⟩
    intro k hk y hy
    rw [mem_singleton_iff.mp hy]
    exact (received a).budget.2.2 k hk z hz
  have zero : (0:ℝ) ∈ D := Set.mem_insert _ _
  constructor
  · intro upper
    refine ⟨(le_csSup bounded zero).trans upper,?_⟩
    intro a z hz
    exact (le_csSup bounded (show registeredExactNormalKernel site U P m a z ∈ D from
      Or.inr ⟨a,z,hz,rfl⟩)).trans upper
  · rintro ⟨nonneg,paid⟩
    change sSup D ≤ price
    apply csSup_le ⟨0,zero⟩
    intro c hc
    rcases hc with rfl | ⟨a,z,hz,rfl⟩
    · exact nonneg
    exact paid a z hz

#print axioms registered_normal_kernel_charge_le

variable {site : JointSite} {owner : M → L}
    {tensor : S ≃ₗ[ℝ] SymmetricSquare X} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*}
    {law : ∀ i, H i → ∀ k, Measure (NativeMarkSource 96 k)}
    {body : ∀ i, H i → ∀ k, Set (NativeMarkSource 96 k)} {radius : ℝ}
    (R : ∀ x : M, OriginalSpatialSiteRoom (h:=h) (Hh:=H (owner x)) site (owner x) tensor metric
      (law (owner x)) (body (owner x)) radius x)
    (E₀ : ReachedGaussianPartition R)

set_option maxHeartbeats 20000000 in
/-- Install the actual mean and build the primary. At fixed position
budget the displayed nonnegative comparison price is the least one. -/
theorem ReachedGaussianPartition.registered_normal_primary_charged
    (hn : 0 < n) (U : JointWeight) (zero : U.weight.mean = 0) (P : QuarticMeanField n M)
    (placed : P.field = ∑ i, normalTensorPosition (registeredOwnerChart R E₀ i)
      (registeredPrimaryOpposite site U) (E₀.part i))
    (m : ℕ) (cap : ℝ)
    (normal : ∀ a z, z ∈ site.obs a →
      registeredPrimaryMeanPrice site (registeredWithMean U P) m a z ≤ cap)
    (movement : ∀ a z, z ∈ site.obs a →
      (∑ j, registeredPrimaryPositionPrice site U m a z j) ≤
        (Real.sqrt (1/2:ℝ)/2)*site.amplitude^(-1/40:ℝ)) :
    let K := Real.sqrt (1/2:ℝ)/2 + cap/site.amplitude^(-1/40:ℝ)
    let price := registeredNormalKernelCharge site U P m/site.amplitude^(13/8:ℝ)
    ∀ (phase : JointLetter → M → ℝ) (wave : JointLetter → ℝ),
    let installed := site.withMaterialPhases phase wave
    let purchase := fun (budget fee : ℝ) =>
      ∃ p : PrimaryFeedbackComponents installed m budget fee, p.selected = registeredWithMean U P ∧
        ∀ a, p.data.carrier a = (registeredPrimaryCarrierTable installed p.selected a).phase
    0 ≤ price ∧ purchase K price ∧ ∀ budget fee, 0 ≤ fee → purchase budget fee → price ≤ fee := by
  intro K price phase wave installed purchase
  have hp := Real.rpow_pos_of_pos site.positive (13/8:ℝ)
  have pm := Real.rpow_pos_of_pos site.positive (-1/40:ℝ)
  have bounds := (registered_normal_kernel_charge_le site U P m _).mp le_rfl
  refine ⟨div_nonneg bounds.1 hp.le,?_,?_⟩
  · apply (E₀.registered_exact_primary_iff R hn U zero P placed phase wave m K price).mpr
    constructor
    · intro a z hz
      apply le_trans (add_le_add (normal a z hz) (movement a z hz))
      dsimp only [K]
      rw [add_mul,div_mul_cancel₀ _ pm.ne',add_comm] <;> exact le_rfl
    · intro a z hz
      dsimp only [price]
      rw [div_mul_cancel₀ _ hp.ne']
      exact bounds.2 a z hz
  · intro amount fee nn paid
    have seen := ((E₀.registered_exact_primary_iff R hn U zero P placed
      phase wave m amount fee).mp paid).2
    exact (div_le_iff₀ hp).mpr ((registered_normal_kernel_charge_le site U P m _).mpr
      ⟨mul_nonneg nn hp.le,seen⟩)

#print axioms ReachedGaussianPartition.registered_normal_primary_charged

end RegisteredJointCharges

set_option maxHeartbeats 210000000 in
/-- A single paid failure buys both the signed material mean and the
three native velocity windows on the actual selected angular grid. -/
abbrev RegisteredRadialData.PaletteRoomObstructionWithMeanRows (reserveMean retainNormal : Bool)
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook) : Prop :=
    let atlas := data.preferredAtlas
    let chart := fun i : ↥data.indices => i.val
    let r := data.radius
    let tol := data.tolerance
    ∃ Kright : ℝ, 0 < Kright ∧
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true true ∧
    ∃ physical > 0, ∃ γ:ℝ, ∃ hγ:0<γ, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) metric atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∃ δ₀ : ℝ, ∃ hδ₀ : 0 < δ₀, ∃ A : ℝ, ∃ hA : 1 ≤ A, ChargedAtlasComparisonNear atlas geometry δ₀ A ∧
    ∀ (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
      (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
      (early : ℕ → Fin 3 → MixedInverseRates) (det : ℕ → Fin 3 → {x:ℝ // 0<x})
      (required : ℕ → ℝ),
    ∃ d : ℕ, ∃ power : {x:ℝ // 0<x},
    let p := fun k => nativeGridFeedbackDepth n k - 520
    let N := fun k => quarticFeedbackOrder (Checks.outputGrade (blockExponent (k+1))) (nativeGridFeedbackDepth n k)
    let parAt := fun k => registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (Checks.outputGrade (blockExponent (k+1))) (early k) (registeredPhysicalSeed (det k)) d power
    let costs := fun k => registeredPhysicalSeed (det k)

    ∃ q trunc material : ℕ → ℕ,
    (∀ k, (9/8:ℝ) < (parAt k).β*((q k:ℝ)+1) ∧ 0 < trunc k ∧
      registeredIntegralDepth n (q k) (N k+q k+5) (trunc k) + p k ≤ material k ∧
      registeredIntegralDepth n (q k) (N k+q k+5) (trunc k) + 1 ≤ material k) ∧
    let wanted := fun k => max 1 (material k)+514
    ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius →
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ aux : ℕ → TransferBlock,
    ∃ collar : PrefixChartCollars atlas data.inventory.beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch data.P),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧ ∃ initialFee:ℝ,
    ∃ highSlow : ℕ → ℝ → ℝ → ℝ, (∀ k B I, 1 ≤ highSlow k B I) ∧

    (∀ k, parAt k = registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (chosen.block (k+1)).grade (early k) (registeredPhysicalSeed (det k)) d power) ∧
    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      registeredIterateDegree (parAt k) (material k) 0 ≤ degrees k ∧
      (blockExponent k/2+2*(parAt k).β)*(n:ℝ) + (parAt k).β*((q k:ℝ)+1) ≤
        (parAt k).β*((degrees k:ℝ)+1)) ∧
    ∃ slots : ℕ → ℕ, ∃ reserve speeds : ℕ → ℝ,
    (∀ k, 0 < slots k ∧ 0 < reserve k ∧ 0 < speeds k ∧
      ∀ c ≤ ∑ i : (↥data.indices), Fintype.card (bank.Label i true), ∀ arity : Fin c → ℕ,
        (∀ j, arity j ≤ bank.momentArityBound) →
        RadialMomentStrata arity (degrees k) (slots k) (reserve k) ∧
        Real.sqrt ((radialMomentHaar arity).real univ)*Real.sqrt (slots k) ≤ speeds k) ∧
    let observer := fun k => quarticFeedbackBase (chosen.block (k+1)).grade
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc
    let orders := fun k => quarticFeedbackBase
      ((PaidMaterialGrades.fixedFlight n).grade k (chosen.block (k+1)).grade)
      (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc+3
    ∃ coord : ℝ, ∃ angular : ℕ → ℝ, bank.RadialAngularInventory degrees observer coord angular ∧

    ∃ bigCoord : ℝ, ∃ bigAngular : ℕ → ℝ, bank.RadialAngularInventory degrees material bigCoord bigAngular ∧
    let demandFee := fun k => (exists_physicalMixedSite_demand_forcingJet_bound (κ:=ℕ⊕ℕ)
      atlas (Checks.outputGrade (blockExponent k)) (material k)).choose

    let count₀ := ∑ o : (↥data.indices), Fintype.card (bank.Label o true)
    let M₀ : ℝ≥0 := ⟨bank.productMassFee,zero_le_one.trans bank.productMassFee_one⟩
    let value := radialMaterialValueFee n r quote.gaussianValue
    let rp : 0<quote.«λ» := quote.numbers.2.2.2.2.2.2.2.2.1
    let rawBound := max quote.M₀ (max (‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*quote.K₀) 1)+1

    ∃ rightFee : ℕ→ℝ→ℝ, ∃ base gridLimit : ℕ→ℝ→ℕ→ℝ, ∃ nn : ∀ k z J, 0 ≤ gridLimit k z J,
    ∃ higher : ∀ k, 9/8 < (parAt k).β*((q k:ℝ)+1),
    let table := fun k B I z => registeredTableFee geometry (parAt k) (p k) (q k) (N k) (trunc k)
      (degrees k) count₀ r α z quote.«λ» value (bigAngular k) bigCoord rp M₀ scalar rawBound (γ/2)
      (highSlow k B I) (demandFee k) (half_pos hγ) (rightFee k z) (base k z) (gridLimit k z) (nn k z)
    let bills := fun (k:ℕ) (B I _s _j z:ℝ) => (table k B I z).charges
    let cutoff := fun k B I z => (registered_return_threshold (higher k) (table k B I z).remainder).choose
    let normalFee := fun k B I z => registeredNormalMotionPrice geometry count₀ (N k+q k+5) (q k)
      (observer k+2) quote.«λ» value M₀ z rawBound (γ/2) (highSlow k B I) (table k B I z).total B I rp (half_pos hγ)

    let tags := registeredCoarseCount n (3 * registeredAtlasMeshPrice atlas geometry) M (↥data.indices) count₀
    let massCap : ℝ≥0 := ⟨2*Real.sqrt M₀,by positivity⟩
    let intensity := fun k s j =>
      (⟨Real.sqrt ((M₀:ℝ)*physicalDensityPolynomialFee (p k) 0
        (quote.radialStageSourceFees geometry k (orders k) s j)),Real.sqrt_nonneg _⟩:ℝ≥0)
    let signal := fun k : ℕ => (2:ℝ)^k * materialNativeAmplitudePrice atlas geometry k *
      ((groundParameterMenu n quote.«λ» value rp).positionPrice k:ℝ)
    let tariffAt := fun k => registeredReturnTariff
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))
      (signal (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k)+1)) value (Kright/α)
    let firstFee := fun k B I s j => registeredFirstSourcePrice (criticalDim n-n)
      (registeredMaterialTensor n) atlas geometry (p k) (observer k) count₀ quote.«λ» value M₀
      (radialMaterialJointFee n (orders k) r quote.gaussianValue j) rp B I
      (quote.radialStageSourceFees geometry k (orders k) s j)
    let pre := fun k B I s j z =>
      ((firstFee k B I s j).toNNReal:ℝ) + ((normalFee k B I z).toNNReal:ℝ)
    ∀ gain : ℕ → ℝ → ℝ → ℝ, (∀ k B I, 0 ≤ gain k B I) →
    ∀ K : ℝ, 0 ≤ K →
    ∀ (charges : RegisteredRadialCharges)
      (requests : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote),
    let count := fun _ : ℕ => tags
    let quoteAt := fun k B I s j z =>
      { requests k B I s j z with
        pre := pre k B I s j z
        mass := massCap
        intensity := intensity k s j
        shape := (tariffAt k).toNNReal
        frequency := value.toNNReal
        tags := tags*slots k
        halo := 2
        radius := massCap * intensity k s j }
    ∀ (budgetAt : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
      (fourthCap : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}),
    ∃ (W : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
      (limit : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}),
    (∀ k B K slow joint higher, (limit k B K slow joint higher:ℝ) ≤ (fourthCap k B K slow joint higher:ℝ)) ∧
    (∀ k B I s j h, |budgetAt k B I s j h| ≤ |W k B I s j h|) ∧
    ∀ upperBound > (0:ℝ), ∃ mc : ℝ, ∃ hmc : 0 < mc, WeightMetricAllowance metric atlas mc ∧
    ∀ request : ℕ → ℝ, ∀ req : (∀ k, 0 < request k),
    let initial := weightInitialAllowance request mc
    let h₀ := installedQuarticAmplitude atlas chosen initial room positive
    0 < h₀ ∧ h₀ < 1 ∧ h₀ ≤ request 0 ∧ h₀ ≤ upperBound ∧
    ∃ (Fout : M → CriticalEmbedding.E (criticalDim n))
      (e : Installation.FiniteInstallationFamily.Scale) (widthSmall : (e:ℝ) ≤ 1)
      (slope : ℝ) (slopePos : 0 < slope) (slopeOne : slope ≤ 1)
      (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout),
    ∃ rowCost inverseCost : ℕ → ℝ,
      rowCost 0 = max 1 (tol+quote.Kfast+quote.η) ∧ inverseCost 0 = quote.K ∧
    ∃ slow joint : ℕ → ℝ, (joint 0 = quote.initialJointFee ∧ slow 0 = quote.initialSlowFee) ∧
    ∃ integralPrice : ℕ → ℝ,
    RegisteredSourceFields retainNormal (integralPrice 0 = initialFee)
      (RegisteredTerminalHighJets atlas e Fout slope material integralPrice) ∧
    ∃ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k ∧ ceiling k ≤ 1 ∧
      ceiling k ≤ (limit k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k) : ℝ) ∧
      |W k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)| * ceiling k ≤ 1) ∧
    ∃ slot : M → M, (∀ xm, slot xm ∈ rooms.centers) ∧
    ∀ centers : (↥data.indices) → CriticalEmbedding.E n,
    ∃ caps : ℕ → ℝ, (∀ k, 0 < caps k ∧ caps k ≤ initial k) ∧ caps 0 = initial 0 ∧
    installedQuarticAmplitude atlas chosen caps room positive = h₀ ∧
    (∀ k, k ≠ 0 → caps k ≤ ceiling k) ∧
    EndpointReferenceTable atlas chosen centers e Fout caps room positive ∧
    ∃ failed : RegisteredFailedStage atlas chosen centers e widthSmall metric Fout
        ((e:ℝ)*slope) fourthExitSlope h₀ room (finiteExitCap atlas chosen caps room positive),
    let stage := failed.stage
    let state := failed.state
    let k := stage
    let h := state.amplitude

    h ≤ (fourthCap k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k):ℝ) ∧

    h ≤ (cutoff k (rowCost k) (inverseCost k) (integralPrice k):ℝ) ∧
    RegisteredTailCharges.Paid (parAt k) (p k) (N k+q k+5) (trunc k) (material k) (degrees k)
      (hδ.le.trans small) (bills k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)) h ∧
    (h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      h ≤ ceiling k ∧
      (∀ cost gain : ℝ, cost ≤ max 1 |W k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)| →
        1/40 ≤ gain → cost*h^gain ≤ ceiling k) ∧
      RegisteredPhysicalQuote.PaidFailure (q:=criticalDim n-n) (registeredMaterialTensor n)
        dual basis geometry k (chosen.block (k+1)).grade (count k) (slots k) (det k) d power
        (parAt k) (quoteAt k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k))
        (rowCost k) (inverseCost k) (ceiling k) chosen centers e widthSmall metric Fout smooth
        slope slopePos slopeOne state ∧
      PhysicalCorrectionOrderAt atlas centers e chosen.block metric Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      PhysicalCorrectionOrderAt atlas centers e (registeredIntegralBlocks chosen.block aux) metric Fout
        slope weightL α room stage (max (chosen.block (stage+1)).grade (wanted stage)) state ∧
      ∀ (phase:(↥data.indices)→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:(↥data.indices)→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) metric Fout
        smooth slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)

      let baseWidth : {s:ℝ // 0<s} := ⟨Real.sqrt (h^blockExponent stage),
        Real.sqrt_pos.mpr (Real.rpow_pos_of_pos state.positive _)⟩
      (∀ o, ForcingJet (material stage) baseWidth (site.chart o).target (site.obs o)
        (chartTensorField (site.chart o) site.demand.val) (demandFee stage)) ∧
      ∃ R : ∀ xm : M, OriginalSpatialSiteRoom (h:=criticalDim n-n)
        (Hh:=nominalUnitChartCore (f:=data.P) data.b data.inventory data.raw' data.z data.m data.ρ data.sf data.θ data.d data.ds data.ε 1 data.C data.code data.weight (fun _ _=>1)
          data.B' data.p (fun i x=>(data.fields.2.1 i x).2) (chart (own xm)) (registeredMaterialTensor n)
          metric (originalCutoffBody atlas chart (own xm)))
        site (own xm) (registeredMaterialTensor n) (registeredStressCoordinateMetric n)
        (nativeRadialLaws (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
        (nativeRadialBodies (fun _ k=>nativeSamplingUnitBall k)) (r*state.amplitude^par.β) xm,
      (∀ xm : M, ∀ z ∈ (R xm).normal.domain, Function.Injective
        (fderiv ℝ (site.reference ∘ ((site.chart (own xm)).symm : CriticalEmbedding.E n → M)) z)) ∧
      ∃ E₀:ReachedGaussianPartition R,E₀.width=(fun x=>(R x).radius/2) ∧
        E₀.PhysicalBumps R (t/128) ∧
        (∀order x,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀i a,E₀.admitsBand R order par x state.amplitude i a) ∧
        (∀xm:M,(R xm).packet.count≤∑o:(↥data.indices),Fintype.card (bank.Label o true)) ∧

        (∀ xm : M, let A := R xm
          (∀ l ≤ material stage, A.packet.FrozenAngularJets (degrees stage+1+l) (bigAngular stage)) ∧
          ∃ a : Fin A.packet.count → ℕ, A.packet.arity = (fun j ↦ a j+1) ∧
            (‖(nativeMomentEuclidean (fun j ↦ a j+1)).toContinuousLinearMap‖ ≤ bigCoord ∧
             ‖(nativeMomentEuclidean (fun j ↦ a j+1)).symm.toContinuousLinearMap‖ ≤ bigCoord) ∧
            RadialMomentStrata a (degrees stage) (slots stage) (reserve stage) ∧
            Real.sqrt ((radialMomentHaar a).real univ)*Real.sqrt (slots stage) ≤ speeds stage ∧
            Nonempty (RadialFixedMomentPacket a (degrees stage) (slots stage))) ∧
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage)) ∧
          (R xm).packet.window=Metric.ball (R xm).center t ∧
          (∀ hw:0<t/128,∀ Z⊆(R xm).packet.window,
            (R xm).packet.JointCoefficientPrice (material stage) ⟨t/128,hw⟩ Z (integralPrice stage)) ∧
          ∀ (v:{s:ℝ // 0<s}), (v:ℝ)≤1 → (v:ℝ)≤2*t → ∀ Z ⊆ (R xm).packet.window,
            (R xm).packet.JointCoefficientPrice (material stage) v Z (integralPrice stage)) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        1 ≤ slow stage ∧
        (∃ vMean:{s:ℝ // 0<s}, ∃ uMean:ℝ, ∀ xm : M, let A := R xm
          A.radius = t/4 ∧ Metric.closedBall A.center (2*A.radius) ⊆
            CenteredGaussianMenu.sourceInterior site (own xm) ∧ A.active ⊆ site.obs (own xm) ∧
          ∃ c : ℕ, ∃ f : Fin c ≃ Fin A.packet.count,
            c ≤ ∑ o : (↥data.indices), Fintype.card (bank.Label o true) ∧
            (∀ z ∈ A.active, ‖A.packet.templateRaw f z‖ ≤ max quote.M₀
              (max (‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*quote.K₀) 1)+1) ∧
            (∀ z ∈ A.active, ∀ a : Fin c, ∀ u : CriticalEmbedding.E n, ‖u‖ = 1 →
              let p := A.packet.templateRaw f z a
              ∃ j, γ/2 ≤ inner ℝ (p.2.1 (p.1 j)) u) ∧
            WeightedJetBound J w A.active (A.packet.templateRaw f) (slow stage) ∧
            A.packet.PhysicalMeanPrice f site (own xm) J vMean scalar uMean true ∧
            WeightedJetBound (material stage) w A.active (A.packet.templateRaw f)
              (highSlow stage (rowCost stage) (inverseCost stage))) ∧
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧

        (∀order:ℕ,
          let picked := table stage (rowCost stage) (inverseCost stage) (integralPrice stage)
          let x := blockExponent stage+2*par.β
          let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
          let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          let τ := site.amplitude^par.β
          let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
          ∃ arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ,
          ∃ selected : ∀ i, (R i.val).packet.arity = fun j => arity i j+1,
          (∀ i, RadialMomentStrata (arity i) (degrees stage) (slots stage) (reserve stage) ∧
            Real.sqrt ((radialMomentHaar (arity i)).real univ)*Real.sqrt (slots stage) ≤ speeds stage ∧
            Nonempty (RadialFixedMomentPacket (arity i) (degrees stage) (slots stage))) ∧
          ∃ traces : ∀ a : M, OriginalRadialRoomTrace (δ₁:=δ₁) bank (R a) true,
          let xAt := fun _ : Fin 2 => x
          let stepAt := fun _ : Fin 2 => step
          let price := chargedReferenceJacobianPrice atlas geometry
          let factor := 4*((n:ℝ)+1)*(1+A*(A*2+2))
          let C₁ := A*factor
          let e := blockExponent stage
          let h₀ := site.amplitude
          let span := (C₁+1)*(C₁*(2*(n+1:ℝ))+2*Real.sqrt (n:ℝ))
          let halo := span*h₀^(e/2-par.β)
          let big := factor*Real.sqrt (h₀^e)
          let dAt:=fun t:Fin 2=>(⟨Real.sqrt (h₀^(xAt t)),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩:{s:ℝ//0<s})
          let Sites:=fun t:Fin 2=>Σi:↥E₀.labels,E₀.chargedGridIndex R i (stepAt t)
          let Key:=Σt:Fin 2,Σi:↥E₀.labels,E₀.chargedGridIndex R i (stepAt t)×Fin (slots stage)
          let center:=fun a:Key=>physicalLatticeSite (stepAt a.1:ℝ) a.2.2.1.2.val
          let zone:=chargedVisibleClusterZone site.chart (fun a:Key=>own a.2.1.val) center
            (fun a:Key=>(R a.2.1.val).packet.window) halo
          let ownNode := fun a : Key => own a.2.1.val
          let ref := fun (a k : Key) => site.chart (ownNode k) ((site.chart (ownNode a)).symm (center a))
          let baseRadius := ((n:ℝ)+1)*Real.sqrt (h₀^e)
          let sheet := fun a : Key => (traces a.2.1.val).registered_sheet (anchors:=bank) a.2.2.1.1
          0 ≤ halo ∧ halo ≤ (w:ℝ) ∧ ∃ b : Pos, (b:ℝ) = big ∧
          (site.scale:ℝ)*(A*(2*baseRadius)+2*baseRadius) ≤ δ₀ ∧
          2*materialGridRadius n b ≤ site.atlas.radius ∧
          (site.scale:ℝ)*((2*(n+1:ℝ))*(b:ℝ)) ≤ δ₀ ∧ A*((2*(n+1:ℝ))*(b:ℝ)) ≤ 4*(w:ℝ) ∧
          ∃ coords : Key → Key → StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
          let idv := ContinuousLinearEquiv.refl ℝ (StrongDual ℝ Model)
          let chartRead := fun a k => if a=k then idv else
            if ‖(coords a k).symm.toContinuousLinearMap‖ ≤ price then coords a k else idv
          let rf := fun a k => if ref a k ∈ (R k.2.1.val).packet.window then
            fun t : radialMomentBody (arity k.2.1) =>
              chartRead a k ((sheet k).momentFrequency (ref a k) (arity k.2.1) (selected k.2.1) t)
            else fun _ => 0
          let ticket := fun a : Key => a.2.2.1.1
          let ratio := fun a : Key => (R a.2.1.val).packet.fieldRatio (ticket a) (center a) ∘
            (R a.2.1.val).packet.key (ticket a) ∘ radialMomentCommonRead (R a.2.1.val).packet.sheet
              (R a.2.1.val).packet.arity (arity a.2.1) (selected a.2.1)
          let fine := fun _ : Key => true
          let waveAt := fun t : Bool => if t then h₀^(blockExponent stage+2*par.β) else h₀^(blockExponent stage)
          ∃ packets : ∀ t:Fin 2,∀ v:Sites t, RadialFixedMomentPacket (arity v.1) (degrees stage) (slots stage),
            let draw := fun a : Key ↦ (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
            (∀ a, a∈zone a → draw a ∉ spectralFailure (ratio a) (h₀^par.η)) ∧
            (∀ (sg : Fin 4 → Fin 3) (letters : Fin 4 → Key),
              (some sg,letters) ∈ registeredClusterTests zone →
              let word := quarticOccurrenceWord sg letters
              let fast := decide (∃ l∈word.support,fine l=true)
              ∃ a∈word.support, ∃ visible : ref a a ∈ (R a.2.1.val).packet.window,
                let frame := (R a.2.1.val).packet.actualKernelCoordinates (ref a a) visible
                (gain stage (rowCost stage) (inverseCost stage))*h₀^par.detLoss < |(materialGridCenterMatrix (registeredMaterialTensor n) dual basis ((R a.2.1.val).normal.row (ref a a))
                  frame (∑ k∈word.support,((word k:ℝ)*(waveAt fast/waveAt (fine k))) • rf a k (draw k))).det| ) ∧
            let rules := fun (i:↥E₀.labels) (l:Fin (Fintype.card (E₀.chargedGridIndex R i step))) =>
              packets 0 ⟨i,(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l⟩
            let atoms := fun i l => E₀.radialSiteMomentAtoms R order i (arity i) (selected i) (rules i l)
            let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
              GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
            let grid := fun (prim : Family) (F : ℕ → ℝ) =>
              E₀.RegisteredMaskedGrid R order (p stage) scalar step atoms par band prim F
            let output := fun j:ℕ => if j = trunc stage then N stage+q stage+5
              else registeredIntegralDepth n (q stage) (N stage+q stage+5) (trunc stage-(j+1)) + q stage
            let O := fun i : ↥E₀.labels => (E₀.equation R i).domain
            let η := h^(blockExponent failed.stage/2)
            let F := fun k => registeredGaugeNodePrice k τ
              (registeredNodeSignalPrice site quote.«λ» value rp (k+1)) value (rightFee stage (integralPrice stage)/α)
            ∃ prim : Family, grid prim F ∧
            let seed := fun j : E₀.registeredSheetIndex R step =>
              E₀.registeredNormalizedColumn R d₀ (atoms j.1 j.2)
                (E₀.chargedGridPrimary R order (p stage) scalar par band j.1 d₀ step j.2) (prim j.1 j.2)
            let I₀ := E₀.registeredSheetIndex R step
            let loc := fun j : I₀ => (Fintype.equivFin (E₀.chargedGridIndex R j.1 step)).symm j.2
            let c := fun j : I₀ => physicalLatticeSite (step:ℝ) (loc j).2.val
            let strength := fun j : I₀ => E₀.actualStrength R order (p stage) scalar j.1 (loc j).1 d₀ (c j)
            let row := fun j m (i : ↥E₀.labels) (a : Fin (R i.val).packet.count) =>
              ((seed j).registeredSignedStage R E₀ order m).densityRead R E₀ order 1 0 i a
            let den := fun j m (i : I₀) => row j m i.1 (loc i).1 (c i)
            let response := fun i j => (d₀:ℝ)^2 * registeredSignedResponse (q stage) d₀ den i j
            let term := fun k : ℕ => ((registeredNeumannRow strength response)^k) (fun _ => 1)

            let bill := fun k => (((d₀:ℝ)^2)^k * picked.ticket k) * picked.charge k
            (∀ j, 1/2 ≤ strength j ∧ |strength j| ≤ picked.entry) ∧
            0 < η ∧ η < 1/2 ∧ (∀ i, ∑ j, |response i j| ≤ η * strength i) ∧
            (∀ k ≤ (trunc stage), ∀ i, WeightedJetBound (output k) baseWidth (O i)
              (fun z => ∑ j, term k j • (seed j).chartRead i z) (bill k)) ∧
            ∃ u : I₀ → ℝ, (∀ i, 0 < u i) ∧ (∀ i, |u i - 1| ≤ η/(1-η)) ∧
              (∀ i, u i * strength i = strength i - ∑ j, u j * response i j) ∧

              let T := E₀.registeredAggregateTarget R seed u
              let W := fun m => T.registeredWeightedStage R E₀ order d₀ m
              let δ : {s : ℝ // 0<s} := ⟨(d₀:ℝ)^2,pow_pos d₀.property _⟩
              (∀ i, WeightedJetBound (N stage+q stage+5) baseWidth (O i) (T.chartRead i) picked.total) ∧
              ∃ fields : Fin ((q stage)+1) → ↥E₀.labels → QuarticMeanField n M,
                (∀ j i, tsupport (fields j i).field ⊆ tsupport (E₀.amplitude R i)) ∧
                (∀ j, E₀.PlacedMaterialGerms R order 1 0
                  (T.registeredSignedStage R E₀ order j.val).tensorField (fields j)) ∧
                let normal := finiteNormalMean Finset.univ (fun j : Fin ((q stage)+1) =>
                  registeredSignedMeanScale ((d₀:ℝ)^j.val) (finiteNormalMean Finset.univ (fields j)))
                let fresh := fun i l => (prim i l).reweight (fun _ => u ⟨i,l⟩)
                let frozen := fun i => E₀.chargedGridPrimary R order (p stage) scalar par band i d₀ step
                (∀ i, u i ≤ 2) ∧
                (∀ o : ↥data.indices, ∀ z ∈ site.obs o, ∀ j ≤ observer stage+2,
                  (baseWidth:ℝ)^j * ‖iteratedFDeriv ℝ (j+1) ((registeredSignedMeanScale ((d₀:ℝ)^2) normal).field ∘
                    ((site.chart o).symm : CriticalEmbedding.E n → M)) z‖ ≤ h^(blockExponent stage/4)) ∧
                (∀ (other : (ℕ⊕ℕ)→M→ℝ) (later : (ℕ⊕ℕ)→ℝ),
                  let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms fresh (fun _=>(d₀:ℝ)^2),sampledPrimaryLabel⟩
                  let wave := chargedWaveRegister U.weight.count d₀ later
                  ∃src:Fin U.weight.count→FixedGaussianMaterial site,
                    let phase:=chargedPhaseRegister src other
                    let observed:=site.withMaterialPhases phase wave

                    let grade := (chosen.block (stage+1)).grade
                    let depth := nativeGridFeedbackDepth n stage
                    let reply := quoteAt stage (rowCost stage) (inverseCost stage)
                      (slow stage) (joint stage) (integralPrice stage)
                    let cost := registeredFirstMovement (registeredPhysicalAtoms geometry stage grade tags
                      (slots stage) (det stage) d power reply.pre reply.mass reply.intensity reply.shape reply.frequency)
                    let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
                    let geo := E₀.chargedGridPhaseData R order step d₀ atoms
                    let groups := E₀.chargedGridRoom R order step atoms
                    (if reserveMean then
                      E₀.RegisteredReplacementWindow R order step atoms prim (p stage) (q stage)
                        scalar par band η u ∧
                      3 ≤ (cost.meanError 0:ℝ) ∧
                      (∀ o z, z ∈ site.obs o →
                        (∑ a, registeredPrimaryPositionPrice site U grade o z a) ≤
                          (Real.sqrt (1/2:ℝ)/2)*site.amplitude^(-1/40:ℝ)) ∧
                      RegisteredSourceFields retainNormal
                        (∀ (installedPhase : (ℕ⊕ℕ) → M → ℝ) (installedWave : (ℕ⊕ℕ) → ℝ),
                          Nonempty (MaterialGridMeanData (q:=criticalDim n-n) (registeredMaterialTensor n)
                            dual basis site installedPhase installedWave stage grade rates
                            (registeredFirstMeanShare cost 2) U U U (0:Fin 2).castSucc))
                        ((∀ i, WeightedJetBound (N stage+q stage+5) baseWidth (O i)
                          (T.chartRead i) (picked.total - 3/4)) ∧
                        E₀.RegisteredPaidShiftWindow R order step atoms prim (p stage) (q stage)
                          scalar par band u (N stage+q stage+5) baseWidth
                          (registeredNodeSignalPrice site quote.«λ» value rp) value
                          (rightFee stage (integralPrice stage)/α) M₀ picked.entry picked.total ∧
                        E₀.RegisteredRenewedFirst (codim:=criticalDim n-n) R dual basis order step atoms
                          (p stage) (q stage) (N stage) scalar par picked.total grade rates cost ∧
                         let live := physicalMaterialOverlap (n:=n) M (↥data.indices)*count₀*slots stage
                         let slopeCost := registeredSlopePrice atlas (chosen.block stage).grade (N stage+2)
                           weightL (integralPrice stage) room
                         let coeff := registeredSlopeCoefficient atlas geometry (N stage+1) live
                           slopeCost quote.«λ» value Kright α rp (registeredStrainRadius M₀ M₀ (p stage) fee)
                         let price := coeff * site.amplitude^(x-2*par.β-spatialPrimaryLoss n par.β par.β)
                         let lifted := registeredFourthFieldPrice (criticalDim n-n) (N stage+1)
                           (registeredMaterialTensor n) atlas geometry (rowCost stage+1)
                           (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage)) price
                         ∃ P : QuarticMeanField n M,
                           P.field = ∑ i, normalTensorPosition (registeredOwnerChart R E₀ i)
                             (registeredPrimaryOpposite site U) (E₀.part i) ∧
                           let cap := lifted/site.δ
                           let W := registeredWithMean U P
                           let move := (1:ℝ)
                           let charge := registeredNormalKernelCharge site U P grade/site.amplitude^(13/8:ℝ)
                           cap ≤ (1/2:ℝ)*site.amplitude^(-1/40:ℝ) ∧
                           (∀ o z, z ∈ site.obs o →
                             registeredPrimaryMeanPrice site W grade o z ≤ (1/2:ℝ)*site.amplitude^(-1/40:ℝ)) ∧
                           RegisteredActualWindowRead observed U P (N stage) baseWidth cost.primary (par.β+par.η)
                             (((baseWidth:ℝ)/site.δ)^(N stage) * cap) ∧
                           ∀ (φ : (ℕ⊕ℕ) → M → ℝ) (wave₉ : (ℕ⊕ℕ) → ℝ),
                             let install := site.withMaterialPhases φ wave₉
                             (∃ p : PrimaryFeedbackComponents install grade move charge, p.selected = W ∧
                               ∀ a, p.data.carrier a = (registeredPrimaryCarrierTable install p.selected a).phase) ∧
                             ∀ V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M,
                               let J₀ := quarticFeedbackBase grade depth (0:Fin 2).castSucc
                               ∃ allowance : ℝ≥0,
                                 (allowance:ℝ) ≤ 2 + ((2:ℝ)^J₀*cap^2)/site.amplitude^(9/8:ℝ) ∧
                                 Nonempty (MaterialGridMeanData (q:=criticalDim n-n) (registeredMaterialTensor n)
                                   dual basis site φ wave₉ stage grade rates
                                   (registeredFirstMeanShare cost allowance) W V Z (0:Fin 2).castSucc) ∧
                                 (allowance ≤ cost.meanError 0 →
                                   Nonempty (MaterialGridMeanData (q:=criticalDim n-n) (registeredMaterialTensor n)
                                     dual basis site φ wave₉ stage grade rates cost W V Z (0:Fin 2).castSucc)))
                    else Nonempty (MaterialGridMeanData (q:=criticalDim n-n) (registeredMaterialTensor n)
                      dual basis site phase wave stage grade rates cost U U U (0:Fin 2).castSucc)) ∧
                      (∀ j : Fin 3,
                      ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:(↥data.indices),∀z∈site.obs o,
                        let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                        observed.observedVelocityWindow U o (quarticFeedbackSourceOrder grade depth j) v cost.primary (par.β+par.η) 0 z) ∧
                      ∃ cover : MixedPrimaryCover observed U,
                        E₀.ChargedBufferedLayout R cover src geo groups ∧
                      (∀ a,cover.body a ⊆ Metric.closedBall (E₀.chargedGridPhaseData R order step d₀ atoms a).2.1
                        (Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/site.amplitude^par.β)))) ∧
                      (let Node := Σ i:↥E₀.labels,E₀.chargedGridIndex R i (step) × Fin (slots stage)
                      let emb : Node → Key := fun a => ⟨0,a⟩
                      let number : Node ≃ Fin U.weight.count :=
                        registered_actual_ticket (fun i => E₀.chargedGridIndex R i (step)) (slots stage)
                      let room := E₀.chargedGridRoom R order (step) (atoms)
                      let geometry := E₀.chargedGridPhaseData R order (step) (d₀) (atoms)
                      let draw := fun a : Key => (packets a.1 ⟨a.2.1,a.2.2.1⟩).rule.node a.2.2.2
                      let reach := Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/h₀^par.β))
                      ((∀ a : Node,
                        room (number a) = a.1 ∧ (src (number a)).center = center (emb a) ∧
                        cover.body (number a) ⊆ Metric.closedBall (center (emb a)) reach ∧
                        center (emb a) ∈ Metric.closedBall (R a.1.val).center (E₀.width a.1.val) ∧
                        (geometry (number a)).1 = ownNode (emb a) ∧ ‖(geometry (number a)).2.2‖ ≤ value) ∧
                      ∀ (origins:(↥data.indices)→Model) (o:(↥data.indices)) (idx:Fin n→ℤ),
                        (physicalGridSourceBody site.atlas site.center site.scale origins b o idx).Nonempty →
                        let z₀ := nativeGridCenter (origins o) b idx
                        let hit := fun a : Node => ∃ y ∈ nativeGridPaletteWindow site origins b o idx,
                          (site.chart o).symm y ∈ (site.chart (cover.source (number a))).symm '' cover.body (number a)
                        let J := fun a : Node => fderiv ℝ ((site.chart (ownNode (emb a)):M→Model) ∘ ((site.chart o).symm:Model→M)) z₀
                        ∀ a k, hit a → hit k →
                          emb k ∈ zone (emb a) ∧ ref (emb a) (emb a) = center (emb a) ∧
                          ‖(geometry (number k)).2.2.comp (J k) - (rf (emb a) (emb k) (draw (emb k))).comp (J a)‖ ≤ h₀^par.detLoss/4)) ∧
                        (∀ l,tsupport (U.weight.realField l) ∪ tsupport (U.weight.imagField l) ⊆
                          tsupport (E₀.amplitude R (groups l))) ∧
                        cover.countRate = cost.primaryCount.coefficient ∧
                        (cover.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(par.β+par.η) ∧
                        (baseWidth:ℝ) ≤ 1 ∧
                        (∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
                          Real.sqrt (site.amplitude^y) ≤ baseWidth) ∧
                        ∀ o : (↥data.indices) → X, ∃ box : Finset (Fin n → ℤ),
                        ∃ enough : ∀ a x, x ∈ tsupport (site.atlas.part a) →
                          gridCardinalStencil (nativeChart (site.chart a) (o a) baseWidth x) ⊆ box,
                        let cuts := (Finset.univ ×ˢ box : Finset ((↥data.indices) × (Fin n → ℤ)))
                        let part := physicalGridPartition site.atlas site.center site.scale o baseWidth box enough
                        let origin := fun c : ↥cuts ↦ c.val.1
                        let idx := fun c : ↥cuts ↦ c.val.2
                        let room := fun c : ↥cuts ↦ tsupport (part c)
                        let window := fun c : ↥cuts ↦ (site.chart (origin c)).symm ''
                          (nativeGridPaletteWindow site o baseWidth (origin c) (idx c) ∪
                            Metric.closedBall (nativeGridCenter (o (origin c)) baseWidth (idx c)) (materialGridRadius n baseWidth))
                        ∃ inside : ∀ c, tsupport (part c) ⊆ (observed.chart (origin c)).source,
                          (∀ c, room c ⊆ window c) ∧
                          ∀ (V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin 3)
                            (two : 1 ≤ i.val → V.hasLetterOrder 2) (three : 2 ≤ i.val → Z.hasLetterOrder 3),
                            let G := RegisteredGridSpectrum.on_rooms observed U V Z i cover.hasLetterOrder two three origin part inside
                            (∀ x, (G.partition.fintsupport x).card ≤ Fintype.card (↥data.indices) * 2^n) ∧
                            (∀ c, G.body c = physicalGridSourceBody site.atlas site.center site.scale o baseWidth (G.origin c) (idx c)) ∧
                            (∀ c, (G.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale o baseWidth (G.origin c) (idx c)) ∧
                            (∀ c, G.palette c = occupiedFeedbackPalette U V Z i (room c)) ∧
                            (∀ (v : Fin G.count → ℝ) (mean : QuarticMeanField n M)
                                (modes : Fin G.count → QuarticModeField n M),
                              (∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
                                let c := mixedGridCell G.labels a
                                RegisteredCutoffMode (observed.chart (origin c))
                                  (nativeGridCenter (o (origin c)) baseWidth (idx c)) (materialGridRadius n baseWidth) (modes a)) →
                              (∀ a, 2 ≤ (mixedGridLabel G.labels a).support.card →
                                tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
                                  room (mixedGridCell G.labels a)) →
                              let out : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨QuarticWeight.fromComponents v mean modes,mixedGridLabel G.labels⟩
                              out.hasLetterOrder (i.val+2) ∧
                              out.carriedByRooms window (fun c => occupiedFeedbackPalette U V Z i (room c))) ∧
                            ((1 ≤ i.val → V.carriedByRooms window (fun c ↦ U.occupiedLetters (room c))) →
                             (2 ≤ i.val → Z.carriedByRooms window (fun c ↦ U.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
                             RegisteredGridSpectrum.roomPaletteBound site phase wave G cover)) ∧
                ∀ o : (↥data.indices),
                  let ob := site.chart o
                  let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
                  let original := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
                  let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
                    (registeredSignedMeanScale ((d₀:ℝ)^2) normal).field)
                  let residual := fun z => (d₀:ℝ)^2 • ∑ m : Fin ((q stage)+1), ∑ i : ↥E₀.labels,
                    (W m.val).registeredOwnerDifference R E₀ order (p stage) ((q stage)-m.val) scalar
                      par band step i (atoms i) ob z
                  let leading := chartTensorField ob site.demand.val - chartTensorField ob
                    (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order (p stage) scalar d₀).field)
                  (∀ z ∈ site.obs o, ∀ j ≤ observer stage, ∀ a b : CriticalEmbedding.E n,
                    Nonempty (QuarticComponentJet (fun y => (leading y-changed y-strain y) a b)
                      z j (h^x) ((3*h^(9/8:ℝ))*(‖a‖*‖b‖)))) ∧
                  ForcingJet (N stage) δ ob.target (site.obs o) (changed - original + strain)
                    (h^(9/8:ℝ)) ∧
                  EqOn (changed - original + strain) residual ob.target ∧
                  ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - original + strain) ob.target)
                    (iteratedFDerivWithin ℝ k residual ob.target) ob.target) ∧
        ∀order:ℕ,let target:=E₀.sharedTargets R order scalar
        let G:=E₀.gaussian R order
        (∀k≤J,∀i:↥E₀.labels,let O:=(E₀.equation R i).domain
          WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k • (target k).chartRead i z) (fee k).1 ∧
          ∀a,WeightedJetBound (J-k) w O (fun z=>(w:ℝ)^k •
            (target k).densityRead R E₀ order k scalar i a z) (fee k).2) ∧
        ∀p≤J,∀x:ℝ,(x=blockExponent stage ∨ x=blockExponent stage+2*par.β) →
          ∀d∈Icc (0:ℝ) (Real.sqrt (state.amplitude^x)),∀(i:↥E₀.labels) a (z:(E₀.equation R i).domain),
          (1/2:ℝ)≤∑ k : Fin (p+1), d^k.val*(target k.val).intensities R E₀ k.val scalar i z
            ((G i).labels z a).1 ((G i).labels z a).2

abbrev RegisteredRadialData.PaletteRoomObstructionWithMean (reserveMean : Bool)
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook) : Prop :=
  RegisteredRadialData.PaletteRoomObstructionWithMeanRows reserveMean false data book

set_option maxHeartbeats 210000000 in
/-- A single paid failure buys both the signed material mean and the
three native velocity windows on the actual selected angular grid. -/
abbrev RegisteredRadialData.PaletteRoomObstructionAt
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook) : Prop :=
  RegisteredRadialData.PaletteRoomObstructionWithMean false data book

set_option maxHeartbeats 650000000 in
theorem RegisteredRadialData.actual_palette_room_with_mean_rows (reserveMean retainNormal : Bool)
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    (quad : ∀ i side room,(book.template i side room).QuadraticWindows)
    (pivots : ∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius))
    (actual : OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book)
    (paid : data.ActualTableRoomObstructionRows book retainNormal) :
    RegisteredRadialData.PaletteRoomObstructionWithMeanRows reserveMean retainNormal data book := by
  classical
  unfold RegisteredRadialData.PaletteRoomObstructionWithMeanRows
  intro atlas chart r tol
  obtain ⟨Kright,kpos,readRight⟩:=actual
  refine ⟨Kright,kpos,?_⟩
  obtain ⟨δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,serve⟩ := paid
  refine ⟨δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,?_⟩
  obtain ⟨δ₀,hδ₀,A,hA,compare⟩:=original_charged_chart_displacement_near atlas geometry
  refine ⟨δ₀,hδ₀,A,hA,compare,?_⟩
  intro dual basis early det required
  obtain ⟨ε₀,thin,mₑ,d,hm,hd,pex,buy⟩ := bank.exists_charged_mixed_grid_packets_full_late_gain
    dual basis quad pivots ((by decide : 2 ≤ 7).trans data.h7)
  let power : Pos := ⟨min (1/(2*(mₑ:ℝ))) (1/(4*(n:ℝ))),pex⟩
  refine ⟨d,power,?_⟩
  intro p N parAt costs

  obtain ⟨q,trunc,material,budget,select⟩:=serve dual basis early det d power p N required
  refine ⟨q,trunc,material,fun k => ⟨(budget k).1,
    RegisteredSourceFields.original (budget k).2.1,(budget k).2.2⟩,?_⟩
  intro wanted
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,roomsAt⟩:=select
  refine ⟨weightL,α,radius,hL,hα,hr,one,below,?_⟩
  intro room positive within
  obtain ⟨chosen,prices,source,aux,collar,rooms,quote,law,initialFee,highSlow,highOne,calibrated,
    degrees,gap,slots,reserve,speeds,layout,rest⟩:=roomsAt room positive within
  refine ⟨chosen,prices,source,aux,collar,rooms,quote,RegisteredSourceFields.original law,
    initialFee,highSlow,highOne,calibrated,
    degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  obtain ⟨coord,angular,inventory,bigCoord,bigAngular,large,plans⟩:=rest
  refine ⟨coord,angular,inventory,bigCoord,bigAngular,large,?_⟩
  intro demandFee count₀ M₀ value rp rawBound
  obtain ⟨rightFee,base,gridLimit,nn,higher,ask⟩:=plans
  refine ⟨rightFee,base,gridLimit,nn,higher,?_⟩
  intro table bills cutoff normalFee tags massCap intensity signal tariffAt firstFee pre gain gainNN
    K hK charges requests count quoteAt budgetAt fourthCap
  choose barrier settle using fun (k:ℕ) (B I z:ℝ)=>registered_motion_cap k (normalFee k B I z)
  let inv := chargedReferenceJacobianPrice atlas geometry
  have invOne : 1 ≤ inv := (compact_material_native_transition_price atlas.chart atlas.smoothChart
    geometry.window (fun i=>(geometry.closed i).isCompact) geometry.inside 2).choose_spec.1.trans (le_max_right _ _)
  have invNN := zero_le_one.trans invOne
  have vNN : 0 ≤ value := by
    have rr : 0 < r := hδ.trans_le small
    have val : 0 < quote.gaussianValue := quote.numbers.2.2.2.2.2.2.2.2.2.1
    dsimp only [value,radialMaterialValueFee]
    positivity
  choose single pair elect using fun (k:ℕ) (B I:ℝ) => buy count₀ bank.momentArityBound inv (gain k B I) invOne (gainNN k B I)
  let hold := fun k => (⟨reserve k,(layout k).2.1.le⟩:ℝ≥0)
  have trials (k:ℕ) (B I:ℝ) := (registered_fine_reference_entry (registeredMaterialTensor n) dual basis geometry
    k (Checks.outputGrade (blockExponent (k+1))) count₀ (slots k) (early k) (det k) d power ε₀ thin
    (single k B I) (pair k B I) (hold k) (show (0:ℝ)<reserve k from (layout k).2.1) A hA (criticalDim n-n)).2
  let bill := fun z:ℝ => |z| * inv + value*inv^3
  have billNN (z:ℝ) : 0 ≤ bill z := add_nonneg (mul_nonneg (abs_nonneg _) invNN)
    (mul_nonneg vNN (pow_nonneg invNN 3))
  have window (k:ℕ) (z:ℝ) := (registered_wide_word_entry (parAt k) A δ₀ atlas.radius (bill z)
    hA hδ₀ atlas.radius_pos (billNN z)).2.2
  let entry (k:ℕ) (B I s j z:ℝ) : Pos :=
    ⟨min (fourthCap k B I s j z:ℝ) (min (barrier k B I z:ℝ)
      (min (1/2) (min (trials k B I).choose (window k z).choose))),
      lt_min (fourthCap k B I s j z).property (lt_min (barrier k B I z).property
        (lt_min (by norm_num) (lt_min (trials k B I).choose_spec.1 (window k z).choose_spec.1)))⟩
  let slopeEntry (k : ℕ) (B I s j z : ℝ) : Pos :=
    let live := physicalMaterialOverlap (n:=n) M (↥data.indices)*count₀*slots k
    let slopeCost := registeredSlopePrice atlas (chosen.block k).grade (N k+2) weightL z room
    let coeff := registeredSlopeCoefficient atlas geometry (N k+1) live slopeCost quote.«λ» value Kright α rp
      (registeredStrainRadius M₀ M₀ (p k) (quote.radialStageSourceFees geometry k (orders k) s j))
    registeredNormalMoveEntry (registeredFourthFieldPrice (criticalDim n-n) (N k+1)
      (registeredMaterialTensor n) atlas geometry (B+1)
      (registeredMaterialInversePrice n (material k) B I) coeff)
  let combinedEntry (k : ℕ) (B I s j z : ℝ) : Pos :=
    ⟨min (entry k B I s j z:ℝ) (slopeEntry k B I s j z:ℝ),
      lt_min (entry k B I s j z).property (slopeEntry k B I s j z).property⟩
  obtain ⟨W,limit,combinedLimited,dominates,accepted⟩:=ask K hK charges count quoteAt budgetAt combinedEntry
  have limited (k : ℕ) (B I s j z : ℝ) : (limit k B I s j z:ℝ) ≤ (entry k B I s j z:ℝ) :=
    (combinedLimited k B I s j z).trans (min_le_left _ _)
  refine ⟨W,limit,fun k B I s j z=>(limited k B I s j z).trans (min_le_left _ _),dominates,?_⟩
  intro upperBound hUpper
  obtain ⟨mc,hmc,allow,respond⟩:=accepted upperBound hUpper
  refine ⟨mc,hmc,allow,?_⟩
  intro request req initial h₀
  obtain ⟨hp,h1,step,globalBound,Fout,e,widthSmall,slope,slopePos,slopeOne,smooth,rowCost,inverseCost,
    rowZero,inverseZero,slow,joint,feesAtZero,integralPrice,feeAtZero,ceiling,bound,slot,inRooms,atCenters⟩ :=
    respond request req
  refine ⟨hp,h1,step,globalBound,Fout,e,widthSmall,slope,slopePos,slopeOne,smooth,rowCost,inverseCost,
    rowZero,inverseZero,slow,joint,feesAtZero,integralPrice,feeAtZero,ceiling,bound,slot,inRooms,?_⟩
  intro centers
  obtain ⟨caps,capBounds,atZero,same,successor,reference,failed,actual⟩:=atCenters centers
  refine ⟨caps,capBounds,atZero,same,successor,reference,failed,?_⟩
  intro stage state k h

  obtain ⟨combinedCap,ready,paidHere,charged,entered,spend,price,sourceHere,integral,fields⟩:=actual
  have cap : h ≤ (entry k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k):ℝ) :=
    combinedCap.trans (min_le_left _ _)
  have slopeLow : h ≤ (slopeEntry k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k):ℝ) :=
    combinedCap.trans (min_le_right _ _)
  have capBound := (bound k).2.2.1.trans (limited k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k))
  have quarter : ceiling stage ≤ 1/4 :=
    registered_frozen_ceiling_reserve (bound k).1 (bound k).2.1
      (settle k (rowCost k) (inverseCost k) (integralPrice k)
        (ceiling k) (bound k).1 (le_min_iff.mp (le_min_iff.mp capBound).2).1).1
  have extra := (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp cap).2).2).2
  obtain ⟨smallTest,_,dependency⟩ := (trials k (rowCost k) (inverseCost k)).choose_spec.2.2 h state.positive (le_min_iff.mp extra).1
  have paidWindow := (le_min_iff.mp extra).2
  obtain ⟨comparison,normalPrice⟩:=settle k (rowCost k) (inverseCost k) (integralPrice k)
    h state.positive (le_min_iff.mp (le_min_iff.mp cap).2).1
  refine ⟨cap.trans (min_le_left _ _),ready,paidHere,charged,entered,spend,price,sourceHere,integral,?_⟩
  have funded := price.2.2.1
  have movement := price.2.2.2.2.2.2.1
  have reserveLoss := price.2.1
  have moveCap := price.2.2.2.2.2.2.2.2.1
  intro phase wave par J fee site t own baseWidth
  obtain ⟨force,R,immersion,E₀,eq,bumps,bands,counts,angles,trace,hw,oneSlow,
    ⟨vMean,uMean,receipts⟩,mass,actualGrids,targets⟩:=fields phase wave
  have ball (y : M) : (R y).packet.window = Metric.ball (R y).center t := by
    have known := (trace y).2.2.1
    cases retainNormal with
    | false => exact known
    | true => exact known.1
  refine ⟨force,R,immersion,E₀,eq,bumps,bands,counts,angles,
    fun y => ⟨(trace y).1,(trace y).2.1,ball y,(trace y).2.2.2⟩,hw,?_⟩
  intro v
  refine ⟨oneSlow,⟨vMean,uMean,receipts⟩,mass,?_,targets⟩
  intro order picked x band d₀ τ step
  obtain ⟨arity,selected,strata,runGrid⟩:=actualGrids order
  refine ⟨arity,selected,strata,?_⟩
  let traces := fun a:M => (trace a).1
  refine ⟨traces,?_⟩
  intro xAt stepAt price factor C₁ e₁ h₁ span halo big dAt Sites Key center zone ownNode ref baseRadius sheet
  have scale : (v:ℝ)=33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 := by
    simpa only [show (1+32:ℝ)=33 by norm_num] using charged.2.2.1.registered_width.1
  have widths (y:M) : E₀.width y=16*(v:ℝ) := by
    rw [eq]
    change (R y).radius/2=16*(v:ℝ)
    rw [(receipts y).1]
    change t/4/2=16*(t/128)
    ring
  have eight (i:↥E₀.labels) : 8*(v:ℝ)≤E₀.width i.val := by
    rw [widths]
    linarith only [v.property]
  have carried (o:↥data.indices) : tsupport (atlas.part o) ⊆ geometry.window o :=
    (registered_part_carried atlas chart data.charted o).trans ((covering o).trans interior_subset)
  have arityBound (i:↥E₀.labels) (j:Fin (R i.val).packet.count) : arity i j ≤ bank.momentArityBound := by
    have old := OriginalRadialRoomTrace.to_unregistered (anchors:=bank) (traces i.val)
    obtain ⟨y,N₁,P,hx,stamp,kernel,frame,menu,_,labels,_,_,_,_,shape,_⟩:=old
    have size := menu.arity_le bank hx stamp kernel frame (labels.symm j)
    have same := (shape (labels.symm j)).1
    simp only [labels.apply_symm_apply,selected i] at same
    omega
  have low : 1 ≤ material stage := (Nat.le_add_left 1 _).trans (budget stage).2.2.2
  obtain ⟨_,_,_,observe⟩ := registered_actual_ticket_window (fullBank:=bank)
    R E₀ traces order (p stage) (material stage) count₀ (degrees stage) (slots stage) scalar par xAt
    (fun _=>band) stepAt (fun _=>rfl) v scale
    (fun _=>(charged.2.2.1.registered_width.2.2.2 x band).1) bumps eight widthSmall
    (fun i=>counts i.val) (fun i=>(mass i.val).1) quote.«λ» value rp (fun i=>(mass i.val).2.1)
    (fun _=>bands order x band) arity selected A δ₀ |integralPrice stage| hA hδ₀ (abs_nonneg _)
    vNN compare carried low (by
      intro i Z sub a c₀ coeff agrees l
      have jets := (trace i.val).2.2.2.1 hw Z sub a c₀ coeff agrees l
      exact ⟨abs_nonneg _,fun j hj y hy=>(jets.2 j hj y hy).trans (le_abs_self _)⟩)
  obtain ⟨nnHalo,smallHalo,b,bigEq,path,fits,collar₁,mesh,coords,read⟩ := observe paidWindow
  refine ⟨nnHalo,smallHalo,b,bigEq,path,fits,collar₁,mesh,coords,?_⟩
  intro idv chartRead rf ticket ratio fineTrial waveAt
  obtain ⟨packets,ordinary,passed⟩ := elect stage (rowCost stage) (inverseCost stage) stage par (site:=site) smallTest own R E₀ traces
    v bumps (fun y=>(widths y).le) stepAt (degrees stage) (slots stage) (hold stage)
    (show (0:ℝ)<reserve stage from (layout stage).2.1) (fun i=>counts i.val) arity selected
    arityBound (fun i=>(strata i).1) halo nnHalo smallHalo dependency coords fineTrial
  refine ⟨packets,?_⟩
  intro draw
  refine ⟨ordinary,passed,?_⟩
  intro rules atoms Family grid output O η F
  obtain ⟨prim,masked,bounds,ep,es,rows,iters,u,pos,close,solve,aggregate,fields,supp,germs,old⟩:=runGrid rules
  refine ⟨prim,masked,?_⟩
  intro seed I₀ loc c strength row den response term bill
  refine ⟨bounds,ep,es,rows,iters,u,pos,close,solve,?_⟩
  intro T W₀ δ
  refine ⟨aggregate,fields,supp,germs,?_⟩
  intro normal fresh frozen
  let m₀ := fun i:↥E₀.labels => (receipts i.val).2.2.2.choose
  let name := fun i:↥E₀.labels => (receipts i.val).2.2.2.choose_spec.choose
  have template (i:↥E₀.labels) := (receipts i.val).2.2.2.choose_spec.choose_spec

  have orderBound := registered_radial_order_bounds n stage (chosen.block (stage+1)).grade
  have fitStage : observer stage+p stage+5 ≤ J := orderBound.1
  have high : observer stage ≤ N stage := by
    have upper : max 1 (J+513)+1 ≤ N stage := by
      have rank : max 1 (J+513)+1 ≤ quarticFeedbackOrder (chosen.block (stage+1)).grade
          (nativeGridFeedbackDepth n stage) := orderBound.2
      rw [(prices.prices (stage+1)).1] at rank
      exact rank
    omega
  have depthOK : N stage+q stage+5 ≤ material stage := by
    let last := N stage+q stage+5
    have lower : registeredIntegralDepth n (q stage) last (trunc stage-trunc stage) ≤
        registeredIntegralDepth n (q stage) last (trunc stage) :=
      (registered_integral_depth_schedule n (q stage) last (trunc stage)).2.2 (trunc stage) le_rfl
    rw [Nat.sub_self,registeredIntegralDepth] at lower
    have upper : registeredIntegralDepth n (q stage) last (trunc stage)+p stage ≤ material stage :=
      (budget stage).2.2.1
    change last ≤ material stage
    omega
  have fine : (d₀:ℝ) ≤ baseWidth := Real.sqrt_le_sqrt
    (Real.rpow_le_rpow_of_exponent_ge state.positive state.small.le
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) par.beta_pos.le)))
  have narrow : (baseWidth:ℝ) ≤ v :=
    (charged.2.2.1.registered_width.2.2.2 (blockExponent stage) (Or.inl rfl)).1
  have oneV : (v:ℝ) ≤ 1 := charged.2.2.1.registered_width.2.2.1
  have pair : (baseWidth:ℝ) ≤ 2*t := narrow.trans (by change t/128≤2*t; linarith only [hw])
  have compareFor (fresh : Family) (normal : QuarticMeanField n M)
      (correction :
        ∀ o : (↥data.indices),
          let ob := site.chart o
          let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
          let original := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
          let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
            (registeredSignedMeanScale ((d₀:ℝ)^2) normal).field)
          ForcingJet (N stage) δ ob.target (site.obs o) (changed - original + strain)
            (h^(9/8:ℝ))) :
      ∀ o : (↥data.indices),
        let ob := site.chart o
        let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
        let original := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
        let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
          (registeredSignedMeanScale ((d₀:ℝ)^2) normal).field)
        let leading := chartTensorField ob site.demand.val - chartTensorField ob
          (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order (p stage) scalar d₀).field)
        (∀ z ∈ site.obs o, ∀ j ≤ observer stage, ∀ a b : CriticalEmbedding.E n,
          Nonempty (QuarticComponentJet (fun y => (leading y-changed y-strain y) a b)
            z j (h^x) ((2*h^(9/8:ℝ))*(‖a‖*‖b‖)))) := by
    intro o ob changed original strain leading
    intro z hz j hj u₀ v₀
    let packets := fun a : (Σ i : ↥E₀.labels,E₀.chargedGridIndex R i step) =>
      rules a.1 (Fintype.equivFin _ a.2)
    have frozenEstimate := (registered_frozen_primary_return (q:=data.p) (bank:=bank)
      (chosen:=chosen) (costs:=costs stage) (charges:=charges) (degrees:=degrees)
      quote data.charted covering par (slots stage) widthSmall smooth slopePos slopeOne state phase wave
      own inventory charged R E₀ bumps bands counts (fun y=>(trace y).1) hw mass targets order x band
      arity selected packets).2 o z hz j hj u₀ v₀
    let stored := fun i : ↥E₀.labels => fun l => E₀.radialSiteMomentAtoms R order i (arity i)
      (selected i) (packets ⟨i,(Fintype.equivFin (E₀.chargedGridIndex R i step)).symm l⟩)
    have sameAtoms : stored=atoms := by
      funext i l
      dsimp only [stored,packets,atoms]
      rw [Equiv.apply_symm_apply]
    have originalEq : original = fun y=>∑ i,∑ l,(stored i l).diagonal (frozen i l) ob y := by
      rw [sameAtoms]
      exact E₀.registered_grid_tensor_chart R order step atoms frozen ob
    let physical := fun y => ∑ i : ↥E₀.labels,
      chartTensorField ob (E₀.integratedRoomTensor R order (p stage) scalar par band i d₀).val y
    have obs : site.obs o ⊆ ob.target :=
      nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
    refine registered_fine_reserved_comparison (physical:=physical) (leading:=leading) (original:=original)
      (changed:=changed) (strain:=strain) (width:=δ) ob.open_target (obs hz) hz state.positive
      quarter (Real.sq_sqrt (Real.rpow_nonneg state.positive.le _))
      (hj.trans high) u₀ v₀ ?_ frozenEstimate.2 (correction o)
    rw [originalEq]
    exact frozenEstimate.1
  have evaluated :
      ∀ o : (↥data.indices),
        let ob := site.chart o
        let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
        let original := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
        let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
          (registeredSignedMeanScale ((d₀:ℝ)^2) normal).field)
        let residual := fun z => (d₀:ℝ)^2 • ∑ m : Fin ((q stage)+1), ∑ i : ↥E₀.labels,
          (W₀ m.val).registeredOwnerDifference R E₀ order (p stage) ((q stage)-m.val) scalar
            par band step i (atoms i) ob z
        let leading := chartTensorField ob site.demand.val - chartTensorField ob
          (linearStrain (I:=IM) site.σ site.reference (E₀.triangleMean R order (p stage) scalar d₀).field)
        (∀ z ∈ site.obs o, ∀ j ≤ observer stage, ∀ a b : CriticalEmbedding.E n,
          Nonempty (QuarticComponentJet (fun y => (leading y-changed y-strain y) a b)
            z j (h^x) ((2*h^(9/8:ℝ))*(‖a‖*‖b‖)))) ∧
        ForcingJet (N stage) δ ob.target (site.obs o) (changed - original + strain)
          (h^(9/8:ℝ)) ∧
        EqOn (changed - original + strain) residual ob.target ∧
        ∀ k : ℕ, EqOn (iteratedFDerivWithin ℝ k (changed - original + strain) ob.target)
          (iteratedFDerivWithin ℝ k residual ob.target) ob.target := by
    intro o ob changed original strain residual leading
    exact ⟨compareFor fresh normal (fun i => (old i).1) o,old o⟩
  refine ⟨?_,?_,?_,fun o => ⟨fun z hz l hl a b =>
    registered_fine_reserved_relax (u:=a) (v:=b) state.positive ((evaluated o).1 z hz l hl a b),
    (evaluated o).2⟩⟩
  · intro i
    have l := le_trans (le_abs_self _) (close i)
    have upper : η/(1-η) ≤ 1 := (div_le_iff₀ (by linarith only [es])).mpr (by linarith only [es])
    linarith only [l,upper]
  · intro o z hz j hj
    have shape (i:↥E₀.labels) :
        WeightedJetBound (observer stage+2+1) baseWidth (R i.val).active (R i.val).normal.row (rowCost stage) ∧
        WeightedJetBound (observer stage+2+1) baseWidth (R i.val).active (R i.val).normal.frame 2 ∧
        (∀ y ∈ (R i.val).active, FullMetricRowJetPrice metric 0 |inverseCost stage| ((R i.val).normal.row y)) := by
      have rank : observer stage+2+1 ≤ J := by omega
      obtain ⟨row₀,_,frame⟩ := (trace i.val).2.1.2 baseWidth pair (R i.val).active (R i.val).subset
      refine ⟨⟨row₀.1,fun k hk => row₀.2 k (hk.trans rank)⟩,
        ⟨frame.1,fun k hk => frame.2 k (hk.trans rank)⟩,?_⟩
      intro y hy
      obtain ⟨onto,right,bd,jets⟩ := (trace i.val).2.1.1 y ((R i.val).subset hy)
      exact ⟨onto,right,bd.trans (le_abs_self _),fun k hk =>
        (jets k (hk.trans (Nat.zero_le _))).trans (le_abs_self _)⟩
    have normalControl := T.registered_aggregate_normal R E₀ order (N stage+q stage+5)
      (q stage) (observer stage+2) picked.total v baseWidth narrow (narrow.trans oneV) bumps widthSmall
      count₀ quote.«λ» value M₀ (integralPrice stage) rawBound (γ/2)
      (highSlow stage (rowCost stage) (inverseCost stage)) rp bank.productMassFee_one (half_pos hγ)
      (highOne _ _ _) m₀ name (fun i=>(template i).1) (fun i=>(mass i.val).1)
      (fun i=>(mass i.val).2.1) d₀ fine (by omega) fields supp germs (rowCost stage) |inverseCost stage|
      (abs_nonneg _) (fun i=>(shape i).1) (fun i=>(shape i).2.1) (fun i=>(shape i).2.2)
      (fun i=>(mass i.val).2.2.1.1) (fun i=>(mass i.val).2.2.1.2)
      (fun i=>(template i).2.1) (fun i=>(template i).2.2.1) (by
        intro i
        have jets := (template i).2.2.2.2.2
        exact ⟨jets.1,fun l hl y hy=>
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ baseWidth.property.le narrow l) (norm_nonneg _)).trans
            (jets.2 l (hl.trans depthOK) y hy)⟩) (by
        intro i Z sub a c₁ coeff agrees l
        have jets := (trace i.val).2.2.2.2 baseWidth (narrow.trans oneV) pair Z sub a c₁ coeff agrees l
        exact ⟨jets.1, fun m hm => jets.2 m (hm.trans depthOK)⟩) aggregate o z hz j hj
    refine registered_motion_width fine ?_ ?_ ?_ normalControl
    · exact mul_nonneg (Nat.cast_nonneg _) (normalMeanChartPrice site (observer stage+2)).property
    · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact normalPrice

  · intro other later U wave₁
    have right := (readRight bank R E₀ (fun y=>(trace y).1)).1
    have floor := RegisteredFailedStage.radial_slow_floor failed smooth slopePos slopeOne par
      geometry phase wave sourceHere
    obtain ⟨src,cover,amount,loss,geom,reach,velocity⟩ := E₀.registered_actual_band_velocity_reach R order (p stage) (N stage) J count₀ (slots stage)
      scalar par band site.small step rfl v (fine.trans narrow) bumps widthSmall (fun i=>counts i.val)
      (fun i=>(mass i.val).1) quote.«λ» value rp (fun i=>(mass i.val).2.1) (bands order x band)
      atoms prim F masked u (weight:=weightL) hα (fun i=>right i.val)
      (fun i z hz=>floor (own i.val) z ((receipts i.val).2.2.1 hz)) es close (fun _ _=>le_rfl)
      other later fee M₀ M₀ (fun i=>(mass i.val).2.2.1.1) (fun i=>(mass i.val).2.2.1.2)
      (fun i a j hj=>((targets order).1 j (by omega) i).2 a)

    refine ⟨src,?_⟩
    intro phase₁ observed grade depth reply cost rates geo groups
    have exp : site.exponent = blockExponent stage + 2 *
        (registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis
          geometry stage grade (early stage) (registeredPhysicalSeed (det stage)) d power).β := by
      rw [← calibrated stage] <;> rfl
    refine ⟨?_,?_⟩
    · have reserveFor (T : ReachedGaussianTarget R E₀)
          (aggregate : ∀ i, WeightedJetBound (N stage+q stage+5) baseWidth (O i) (T.chartRead i) picked.total)
          (fields : Fin ((q stage)+1) → ↥E₀.labels → QuarticMeanField n M)
          (supp : ∀ j i, tsupport (fields j i).field ⊆ tsupport (E₀.amplitude R i))
          (germs : ∀ j, E₀.PlacedMaterialGerms R order 1 0
            (T.registeredSignedStage R E₀ order j.val).tensorField (fields j)) :
          let normal := finiteNormalMean Finset.univ (fun j : Fin ((q stage)+1) =>
            registeredSignedMeanScale ((d₀:ℝ)^j.val) (finiteNormalMean Finset.univ (fields j)))
          ∀ fresh : Family,
          (
            ∀ o : (↥data.indices),
              let ob := site.chart o
              let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
              let original := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
              let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
                (registeredSignedMeanScale ((d₀:ℝ)^2) normal).field)
              ForcingJet (N stage) δ ob.target (site.obs o) (changed - original + strain)
                (h^(9/8:ℝ))) →
          let U₁ : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
            ⟨originalSiteLatticeWeight atoms fresh (fun _ => (d₀:ℝ)^2),sampledPrimaryLabel⟩
          3 ≤ (cost.meanError 0:ℝ) ∧
          ∀ (φ : (ℕ⊕ℕ) → M → ℝ) (ω : (ℕ⊕ℕ) → ℝ),
            Nonempty (MaterialGridMeanData (q:=criticalDim n-n) (registeredMaterialTensor n)
              dual basis site φ ω stage grade rates (registeredFirstMeanShare cost 2) U₁ U₁ U₁
              (0:Fin 2).castSucc) := by
        intro normal fresh correction U₁
        obtain ⟨c,means,⟨sourcePaid⟩,combined,widthPaid,lossPaid,movePaid,errPaid⟩ :=
          T.registered_elected_table_sources (codim:=criticalDim n-n) (spatialLoss:=0) R E₀ dual basis
            phase₁ wave₁ stage grade order (N stage+q stage+5) (q stage) picked.total
            rates (early stage) (det stage) d power tags (slots stage)
            reply.mass reply.intensity reply.shape reply.frequency (p stage) J scalar t hw bumps widthSmall
            count₀ quote.«λ» value M₀ (integralPrice stage) rawBound (γ/2)
            (highSlow stage (rowCost stage) (inverseCost stage)) rp bank.productMassFee_one (half_pos hγ)
            (highOne _ _ _) m₀ name (fun i=>(template i).1) fields supp germs (rowCost stage) (inverseCost stage)
            (radialMaterialJointFee n J r quote.gaussianValue (joint stage)) fee
            (fun y=>(trace y).2.1) counts exp narrow (by
              change observer stage+2+1+q stage ≤ N stage+q stage+5
              omega) fitStage mass (targets order).1
            (fun i=>(template i).2.1) (fun i=>(template i).2.2.1) (by
              intro i
              have jets := (template i).2.2.2.2.2
              exact ⟨jets.1,fun l hl y hy=>
                (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ baseWidth.property.le narrow l) (norm_nonneg _)).trans
                  (jets.2 l (hl.trans depthOK) y hy)⟩) (by
              intro i Z sub a c₁ coeff agrees l
              have jets := (trace i.val).2.2.2.2 baseWidth (narrow.trans oneV) pair Z sub a c₁ coeff agrees l
              exact ⟨jets.1, fun m hm => jets.2 m (hm.trans depthOK)⟩) aggregate
            movement
        have tight := E₀.registered_elected_mean_two (q:=criticalDim n-n) R dual basis
          phase₁ wave₁ stage grade order rates
          (registeredPhysicalAtoms geometry stage grade tags (slots stage) (det stage) d power
            reply.pre reply.mass reply.intensity reply.shape reply.frequency)
          lossPaid (E₀.triangleMean R order (p stage) scalar (d₀:ℝ))
          (registeredSignedMeanScale ((d₀:ℝ)^2) normal) means sourcePaid combined step atoms fresh
          widthPaid movePaid movement (compareFor fresh normal correction) (fun _ => (d₀:ℝ)^2)
        exact ⟨errPaid,tight⟩
      obtain ⟨errPaid,tight⟩ := reserveFor T aggregate fields supp germs fresh (fun o => (old o).1)
      cases reserveMean with
      | false =>
        exact registered_first_mean_forget_share (q:=criticalDim n-n) (raw:=cost) (portion:=2)
          (by norm_num <;> exact (by norm_num : (2:ℝ) ≤ 3).trans errPaid) (tight phase₁ wave₁)
      | true =>
        refine ⟨E₀.registered_replacement_window R order step atoms prim (p stage) (q stage)
          scalar par band η u (fun j => lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (bounds j).1)
          rows solve,?_⟩
        let liveCore (o : ↥data.indices) : Type _ :=
          ↥(nominalUnitChartCore (f:=data.P) data.b data.inventory data.raw'
            data.z data.m data.ρ data.sf data.θ data.d data.ds data.ε 1 data.C data.code
            data.weight (fun _ _=>1) data.B' data.p (fun i x=>(data.fields.2.1 i x).2)
            (chart o) (registeredMaterialTensor n) metric (originalCutoffBody atlas chart o))
        have enough : N stage+2+1 ≤ max (chosen.block (stage+1)).grade (wanted stage) := by
          change N stage+2+1 ≤ max (chosen.block (stage+1)).grade (max 1 (material stage)+514)
          omega
        have pBound : p stage ≤ J :=
          (Nat.le_add_left (p stage) (observer stage)).trans
            ((Nat.le_add_right _ 5).trans fitStage)
        have gridRead := RegisteredFailedStage.registered_grid_strain
          (aux:=aux) (h:=criticalDim n-n) (tensor:=registeredMaterialTensor n)
          (metric:=registeredStressCoordinateMetric n)
          (H:=liveCore)
          (laws:=fun o => nativeRadialLaws (H:=liveCore o)
            (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
          (body:=fun o => nativeRadialBodies (H:=liveCore o)
            (fun _ k=>nativeSamplingUnitBall k))
          (r:=r*state.amplitude^par.β)
          (weightL:=weightL) (α:=α) (orderCap:=max (chosen.block (stage+1)).grade (wanted stage))
          failed smooth slopePos slopeOne par geometry phase wave (prices.prices stage).2.1
          integral (N stage+2) enough (x:=x) band (own:=own) R E₀ (fun y => (receipts y).2.2.1) eq
          order (p stage) scalar step atoms v (fine.trans narrow) bumps (fun i => (mass i.val).1)
          quote.«λ» value rp (fun i => (mass i.val).2.1) Kright hα (fun i => right i.val)
          (bands order x band) prim F masked rfl count₀ (slots stage)
          (fun i => counts i.val) (fun _ _ => le_rfl) J fee M₀ M₀
          (fun i => (mass i.val).2.2.1.1) (fun i => (mass i.val).2.2.1.2)
          (fun i a j hj => ((targets order).1 j (hj.trans pBound) i).2 a) u η es close
        have purchased :
            spatialPrimaryTotalPrice n (tags*slots stage) 1 2
              (massCap*intensity stage (slow stage) (joint stage)) *
            (packetTransitionPrice (site.transition (quarticFeedbackOrder grade depth))
              (quarticFeedbackOrder grade depth) *
              spatialPrimaryNativePrice (quarticFeedbackOrder grade depth)
                value.toNNReal (tariffAt stage).toNNReal) *
            site.amplitude^(3/160:ℝ) ≤ 1 := moveCap
        have position := registered_grid_position_half_band site U par
          ((by decide : 0 < 7).trans_le data.h7) grade (3 * registeredAtlasMeshPrice atlas geometry)
          count₀ (slots stage) (p stage) M₀ M₀ fee quote.«λ» value Kright α
          rp vNN kpos hα reserveLoss purchased gridRead.1
        cases retainNormal with
        | false => exact ⟨errPaid,position,tight⟩
        | true =>
          obtain ⟨_,densityPaid,tailEntry,collectTail⟩ := paidHere
          have reservedAggregate := E₀.registered_masked_old_reserve R order (p stage)
            (N stage+q stage+5) (q stage) (trunc stage) scalar step atoms par prim
            (registeredNodeSignalPrice site quote.«λ» value rp) value (rightFee stage (integralPrice stage)/α)
            M₀ picked.entry picked.ticket picked.charge M₀.property
            (fun i => (mass i.val).2.2.1.1) (fun i => (mass i.val).2.2.1.2)
            v bumps count₀ (fun i => counts i.val) picked.charges.K picked.charges.kn
            masked rfl (narrow.trans oneV) tailEntry collectTail es bounds response u rows solve iters
          have shiftWindow : E₀.RegisteredPaidShiftWindow R order step atoms prim (p stage) (q stage)
            scalar par band u (N stage+q stage+5) baseWidth
            (registeredNodeSignalPrice site quote.«λ» value rp) value
            (rightFee stage (integralPrice stage)/α) M₀ picked.entry picked.total := by
            intro purchase
            have qDepth : q stage ≤ material stage :=
              le_trans (by omega : q stage ≤ N stage+q stage+5) depthOK
            have fineWidth : (d₀:ℝ) = (baseWidth:ℝ)*site.amplitude^par.β := by
              change Real.sqrt (site.amplitude^(blockExponent stage+2*par.β)) =
                Real.sqrt (site.amplitude^blockExponent stage)*site.amplitude^par.β
              rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul site.positive.le,
                ← Real.rpow_mul site.positive.le,← Real.rpow_add site.positive]
              congr 1
              ring
            exact E₀.registered_paid_shift R order step atoms prim (p stage) (q stage) scalar par band
              u purchase (N stage+q stage+5) count₀ v baseWidth narrow rfl bumps (fun i => counts i.val)
              quote.«λ» value M₀ (integralPrice stage) rawBound (γ/2)
              (highSlow stage (rowCost stage) (inverseCost stage)) rp bank.productMassFee_one
              (half_pos hγ) (highOne _ _ _) m₀ name (fun i => (template i).1)
              (fun i => (mass i.val).1) (fun i => (mass i.val).2.1)
              (rightFee stage (integralPrice stage)/α) picked.entry picked.total rfl fineWidth tailEntry
              (fun i => (mass i.val).2.2.1.1) (fun i => (mass i.val).2.2.1.2)
              (fun i => (template i).2.1) (fun i => (template i).2.2.1) (by
                intro i
                have jets := (template i).2.2.2.2.2
                exact ⟨jets.1,fun l hl => jets.2 l (hl.trans qDepth)⟩) (by
                intro i Z sub a c₁ coeff agrees l
                have jets := (trace i.val).2.2.2.1 hw Z sub a c₁ coeff agrees l
                exact ⟨jets.1,fun m hm => jets.2 m (hm.trans qDepth)⟩) bounds solve reservedAggregate
          have renew : E₀.RegisteredRenewedFirst (codim:=criticalDim n-n) R dual basis order step atoms
            (p stage) (q stage) (N stage) scalar par picked.total grade rates cost := by
            have arityPrice (i : ↥E₀.labels) :
                ‖(nativeMomentEuclidean (fun j => arity i j+1)).toContinuousLinearMap‖ ≤ bigCoord ∧
                ‖(nativeMomentEuclidean (fun j => arity i j+1)).symm.toContinuousLinearMap‖ ≤ bigCoord := by
              obtain ⟨a,num,coordPaid,_⟩ := (angles i.val).2
              have same : arity i = a := by
                funext j
                exact Nat.succ.inj (congrFun ((selected i).symm.trans num) j)
              rw [same]
              exact coordPaid
            have roomEq (y : M) : (R y).radius = 32*(v:ℝ) := by
              rw [(receipts y).1]
              change t/4=32*(t/128)
              ring
            have residualPaid := registered_renewed_residual
              (site:=site) (owner:=own) (H:=liveCore) (h:=criticalDim n-n)
              (tensor:=registeredMaterialTensor n) (metric:=registeredStressCoordinateMetric n)
              (r:=r) par R E₀ order (p stage) (q stage) (N stage) (trunc stage) (material stage)
              (budget stage).2.2.1 (degrees stage) count₀ scalar (integralPrice stage)
              quote.«λ» value (bigAngular stage) bigCoord rp M₀ bank.productMassFee_one
              (hδ.le.trans small) (higher stage) (gap stage).2.2.2.2 v bumps eq roomEq
              (fun y => (receipts y).2.2.1) (fun i => counts i.val)
              (fun i => (mass i.val).2.2.1.1) (fun i => (mass i.val).2.2.1.2)
              (fun i => (mass i.val).1) (fun i => (mass i.val).2.1)
              (fun i => (trace i.val).2.2.2.1 hw) arity selected (fun i => (angles i.val).1)
              large.1 (fun i => (arityPrice i).1) (fun i => (arityPrice i).2)
              rawBound (γ/2) (highSlow stage (rowCost stage) (inverseCost stage)) (demandFee stage)
              (half_pos hγ) (highOne _ _ _) m₀ name (fun i => (template i).1) picked.total narrow
              (bands order x band) (slots stage) rules (fun i => (template i).2.1)
              (fun i => (template i).2.2.1) (fun i => (template i).2.2.2.2.2) force
              vMean uMean J (fun i => (template i).2.2.2.2.1) ready (le_min_iff.mp densityPaid).2
            unfold ReachedGaussianPartition.RegisteredRenewedFirst
            intro x₁ band₁ w₁ d₁ frozen₁ T₁ aggregate₁ fields₁ support₁ germ₁ normal₁ W₁ applied identity₁ U₁ φ ω
            obtain ⟨budget₁,tight₁⟩ := reserveFor T₁ aggregate₁ fields₁ support₁ germ₁ applied (by
              intro o ob changed original strain
              have obs : site.obs o ⊆ ob.target :=
                nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
              exact ForcingJet.congr ob.open_target obs (residualPaid T₁ aggregate₁ o) (identity₁ o))
            refine ⟨tight₁ φ ω,?_⟩
            intro V Z
            obtain ⟨receipt₁⟩ := registered_first_mean_forget_share (q:=criticalDim n-n) (raw:=cost) (portion:=2)
              (by norm_num <;> exact (by norm_num : (2:ℝ) ≤ 3).trans budget₁) (tight₁ φ ω)
            exact ⟨⟨receipt₁.count,receipt₁.summands,receipt₁.value,receipt₁.error,receipt₁.movement,receipt₁.remaining,
              receipt₁.paidPosition,receipt₁.paidError,receipt₁.jets⟩⟩
          refine ⟨errPaid,position,tight,reservedAggregate,shiftWindow,renew,?_⟩
          intro live slopeCost coeff price₁ lifted
          have buffer := (physicalUniformThreshold_buffer atlas chosen.block caps room positive stage
            state.positive (failed.exit.trans (finiteExitCap_le_uniform atlas chosen caps room positive stage))
            state.width_pos state.width_le_one).2.2
          have support : RegisteredSlopeRows site (N stage+2) x slopeCost :=
            RegisteredFailedStage.registered_slope_rows (aux:=aux) failed smooth slopePos slopeOne par geometry
              phase wave (prices.prices stage).2.1 integral (N stage+2) enough (material stage+1)
              (by omega) (integralPrice stage) (feeAtZero.2.2 stage centers) buffer band
          have slopeRead := RegisteredFailedStage.registered_grid_strain_divided
            (aux:=aux) (h:=criticalDim n-n) (tensor:=registeredMaterialTensor n)
            (metric:=registeredStressCoordinateMetric n)
            (H:=liveCore)
            (laws:=fun o => nativeRadialLaws (H:=liveCore o)
              (fun _ k=>(volume:Measure (NativeMarkSource 96 k))))
            (body:=fun o => nativeRadialBodies (H:=liveCore o)
              (fun _ k=>nativeSamplingUnitBall k))
            (r:=r*state.amplitude^par.β)
            (weightL:=weightL) (α:=α) (orderCap:=max (chosen.block (stage+1)).grade (wanted stage))
            failed smooth slopePos slopeOne par geometry phase wave (prices.prices stage).2.1
            integral (N stage+2) enough (x:=x) band slopeCost support (own:=own) R E₀ (fun y => (receipts y).2.2.1) eq
            order (p stage) scalar step atoms v (fine.trans narrow) bumps (fun i => (mass i.val).1)
            quote.«λ» value rp (fun i => (mass i.val).2.1) Kright hα (fun i => right i.val)
            (bands order x band) prim F masked rfl count₀ (slots stage)
            (fun i => counts i.val) (fun _ _ => le_rfl) J fee M₀ M₀
            (fun i => (mass i.val).2.2.1.1) (fun i => (mass i.val).2.2.1.2)
            (fun i a j hj => ((targets order).1 j (hj.trans pBound) i).2 a) u η es close
          have hn : 0 < n := (by decide : 0 < 7).trans_le data.h7
          have hd : site.δ ≤ (baseWidth:ℝ) := by
            have sq : site.δ ≤ (d₀:ℝ)^2 := (registered_strain_band_scale site par rfl band).1
            have smallD : (d₀:ℝ) ≤ 1 := fine.trans (narrow.trans oneV)
            apply sq.trans
            rw [pow_two]
            exact (mul_le_of_le_one_right d₀.property.le smallD).trans fine
          let inv₁ := registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage)
          have rowReceipt (y : M) : PurchasedNormalRowBounds (R y).normal
              (registeredStressCoordinateMetric n) (N stage+1) (R y).packet.window t
              (rowCost stage+1) inv₁ :=
            (trace y).2.2.1.2.2.2 (N stage+1) (by omega)
          have inside (o : ↥data.indices) : site.obs o ⊆ CenteredGaussianMenu.sourceInterior site o :=
            observed_inside_physical_source site chart data.charted covering o
          obtain ⟨P,placed,_,_,_,_⟩ := E₀.registered_primary_normal R U rfl
          have actualNormal := E₀.registered_actual_window_normal R U hn (N stage)
            baseWidth v hd (narrow.trans oneV) narrow bumps (rowCost stage+1) inv₁ t price₁
            pair rowReceipt inside (fun a z hz =>
              (slopeRead.2.1 (N stage+1) (Nat.lt_succ_self _) a z hz).2) P placed
          refine ⟨P,placed,?_⟩
          intro normalCap newWeight moving comparisonFee
          have highRank : quarticFeedbackOrder grade depth = N stage := by
            dsimp only [grade,depth]
            rw [(prices.prices (stage+1)).1] <;> rfl
          have enoughMean : grade+2 ≤ N stage := by
            rw [← highRank]
            unfold quarticFeedbackOrder
            omega
          have normalHalf : normalCap ≤ (1/2:ℝ)*site.amplitude^(-1/40:ℝ) :=
            registered_slope_normal_half site par x rfl band reserveLoss (criticalDim n-n)
              (N stage+1) (registeredMaterialTensor n) atlas geometry (rowCost stage+1) inv₁ coeff slopeLow
          refine ⟨normalHalf,fun o z hz =>
            ((actualNormal o z hz).1 grade enoughMean).trans normalHalf,?_,?_⟩
          swap
          · intro φ wave₉ install
            have primary := E₀.registered_normal_primary_charged R hn U rfl P placed grade normalCap
              (fun a z hz => (actualNormal a z hz).1 grade enoughMean) position φ wave₉
            refine ⟨?_,?_⟩
            · apply (E₀.registered_exact_primary_iff R hn U rfl P placed φ wave₉ grade 1 comparisonFee).mpr
              have oldTests := (E₀.registered_exact_primary_iff R hn U rfl P placed φ wave₉ grade
                (Real.sqrt (1/2:ℝ)/2+normalCap/site.amplitude^(-1/40:ℝ)) comparisonFee).mp primary.2.1
              refine ⟨?_,oldTests.2⟩
              intro a z hz
              have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
              have root : Real.sqrt (1/2:ℝ) ≤ 1 := by nlinarith only [sq]
              have ratio := (div_le_iff₀ (Real.rpow_pos_of_pos site.positive (-1/40:ℝ))).mpr normalHalf
              exact (oldTests.1 a z hz).trans
                (mul_le_mul_of_nonneg_right (by linarith only [root,ratio])
                  (Real.rpow_nonneg site.positive.le _))
            intro V Z J₀
            obtain ⟨saved⟩ := tight φ wave₉
            obtain ⟨allowance,_,limit,meanData,covered⟩ := registered_narrow_exact_first
              (q:=criticalDim n-n) (raw:=cost) (site:=site) (P:=P) (cap:=normalCap)
              (fun a z hz k hk => (actualNormal a z hz).2.1 k (hk.trans highRank.le))
              rfl rfl V Z saved
            exact ⟨allowance,limit,meanData,covered⟩
          intro o z hz mean
          refine ⟨(actualNormal o z hz).2.2,?_⟩
          let ledger := returnedVelocityAtlasBudget site.atlas site.window site.closed site.inside grade depth
          let singleRate := primaryGridCountRate n live 2 2
          let rawRate := fun k => sampledPrimarySeedRate singleRate (reply.mass*reply.intensity)
            (registeredReturnTariff k (registeredNodeSignalPrice site quote.«λ» value rp (k+1))
              value (Kright/α)).toNNReal value.toNNReal ledger k
          have rank : quarticFeedbackOrder grade depth = N stage := by
            dsimp only [grade,depth]
            rw [(prices.prices (stage+1)).1] <;> rfl
          have first : quarticFeedbackSourceOrder grade depth 0 = N stage :=
            (quarticFeedbackSourceOrder_values grade depth).1.trans rank
          have fits : returnedVelocityChartPrice
              (site.atlas.returnedVelocityTransition site.window site.closed site.inside (N stage)) (N stage)
              ≤ ledger := by
            rw [← first]
            exact returnedVelocityAtlasBudget_covers site grade depth 0
          have old : observed.observedVelocityWindow U o (N stage) baseWidth (rawRate (N stage)) par.β 0 z :=
            velocity (N stage) le_rfl ledger fits (blockExponent stage) (Or.inl rfl) o z hz
          rw [congrArg rawRate rank.symm] at old
          have factor : (2:ℝ≥0)^n*singleRate.coefficient ≤ cost.primaryCount.coefficient :=
            registered_window_actual_count (n:=n) (M:=M) (L:=↥data.indices)
              (3*registeredAtlasMeshPrice atlas geometry) count₀ (slots stage)
          have loss₀ : singleRate.loss ≤ cost.primaryCount.loss := by
            change (n:ℝ≥0)*2 ≤ (n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)
            exact le_add_of_nonneg_right (zero_le _)
          have spare : (2:ℝ≥0)^n*(rawRate (quarticFeedbackOrder grade depth)).coefficient ≤
              cost.primary.coefficient := by
            let unit := ledger*((reply.mass*reply.intensity)*reply.shape*
              (1+(2:ℝ≥0)^(quarticFeedbackOrder grade depth)*reply.frequency))
            change (2:ℝ≥0)^n*(singleRate.coefficient*unit) ≤ cost.primaryCount.coefficient*unit
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right factor (zero_le _)
          have slack : (rawRate (quarticFeedbackOrder grade depth)).loss ≤ cost.primary.loss :=
            add_le_add loss₀ (le_refl (quarticFeedbackOrder grade depth : ℝ≥0))
          exact registered_actual_window_receipt observed U P rfl par.beta_pos.le par.eta_pos.le
            spare slack old
    · have rank : quarticFeedbackOrder grade depth = N stage := by
        dsimp only [grade,depth]
        rw [(prices.prices (stage+1)).1] <;> rfl
      have receipt := E₀.registered_actual_native_palette R order (p stage) count₀ (slots stage)
        scalar par band site.small step rfl v (fine.trans narrow) bumps widthSmall (fun i=>counts i.val)
        (fun i=>(mass i.val).1) quote.«λ» value rp (fun i=>(mass i.val).2.1) (bands order x band)
        atoms prim F masked u (weight:=weightL) hα (fun i=>right i.val)
        (fun i z hz=>floor (own i.val) z ((receipts i.val).2.2.1 hz)) (fun _ _=>le_rfl)
        other later grade ((by decide : 0<7).trans_le data.h7) (det stage) d power reply.pre
        rfl funded scale (fun i=>(widths i.val).ge) rfl chart data.charted covering fee M₀ M₀
        src cover amount loss geom
      obtain ⟨speeds,newCover,newLayout,active,srcEq,bodyEq,primaryEq,paidCount,rest⟩ :=
        receipt (by
          intro k hk
          change k ≤ quarticFeedbackOrder grade depth at hk
          rw [rank] at hk
          change ∀ chart:ℝ≥0,
            returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
            ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:(↥data.indices),∀z∈site.obs o,
              let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
              observed.observedVelocityWindow U o k v (sampledPrimarySeedRate (primaryGridCountRate n (physicalMaterialOverlap (n:=n) M (↥data.indices)*count₀*(slots stage)) 2 2) (reply.mass*reply.intensity)
                (registeredReturnTariff (quarticFeedbackOrder grade depth) (registeredNodeSignalPrice site quote.«λ» value rp (quarticFeedbackOrder grade depth+1)) value (Kright/α)).toNNReal value.toNNReal chart (quarticFeedbackOrder grade depth)) par.β 0 z
          rw [rank]
          exact velocity k hk)
      have newReach : ∀ a, newCover.body a ⊆ Metric.closedBall (geo a).2.1
          (Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/site.amplitude^par.β))) := by
        rw [bodyEq]
        exact reach
      have nodes := read packets other later 0 fresh src newCover newLayout newReach
      exact ⟨speeds,newCover,newLayout,newReach,nodes,active,paidCount,rest⟩

#print axioms RegisteredRadialData.actual_palette_room_with_mean_rows

set_option maxHeartbeats 650000000 in
theorem RegisteredRadialData.actual_palette_room_with_mean (reserveMean : Bool)
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    (quad : ∀ i side room,(book.template i side room).QuadraticWindows)
    (pivots : ∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius))
    (actual : OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book)
    (paid : data.ActualTableRoomObstructionAt book) :
    RegisteredRadialData.PaletteRoomObstructionWithMean reserveMean data book := by
  exact RegisteredRadialData.actual_palette_room_with_mean_rows reserveMean false data book quad pivots actual paid

#print axioms RegisteredRadialData.actual_palette_room_with_mean

set_option maxHeartbeats 650000000 in
theorem RegisteredRadialData.actual_palette_room
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    (quad : ∀ i side room,(book.template i side room).QuadraticWindows)
    (pivots : ∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius))
    (actual : OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book)
    (paid : data.ActualTableRoomObstructionAt book) :
    data.PaletteRoomObstructionAt book := by
  exact RegisteredRadialData.actual_palette_room_with_mean false data book quad pivots actual paid

#print axioms RegisteredRadialData.actual_palette_room

theorem _root_.CriticalEmbedding.Endpoint.original_metric_palette_fields
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.PaletteRoomObstructionAt book := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩

  obtain ⟨data,book,bills,windows,pivots,actual,paid⟩:=
    CriticalEmbedding.Endpoint.original_metric_actual_table_fields g dimension absent
  exact ⟨data,book,bills,windows,pivots,actual,data.actual_palette_room book windows pivots actual paid⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_palette_fields

theorem _root_.CriticalEmbedding.Endpoint.original_metric_reserved_first_mean_fields
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      RegisteredRadialData.PaletteRoomObstructionWithMean true data book := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩

  obtain ⟨data,book,bills,windows,pivots,actual,paid⟩:=
    CriticalEmbedding.Endpoint.original_metric_actual_table_fields g dimension absent
  exact ⟨data,book,bills,windows,pivots,actual,RegisteredRadialData.actual_palette_room_with_mean true data book windows pivots actual paid⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_reserved_first_mean_fields

set_option maxHeartbeats 650000000 in
theorem _root_.CriticalEmbedding.Endpoint.original_metric_charged_normal_fields
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      RegisteredRadialData.PaletteRoomObstructionWithMeanRows true true data book := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩

  obtain ⟨data,book,bills,windows,pivots,actual,paid⟩:=
    CriticalEmbedding.Endpoint.original_metric_actual_table_fields_reserved_row_orders true
      g dimension absent (fun _ => 0)
  exact ⟨data,book,bills,windows,pivots,actual,RegisteredRadialData.actual_palette_room_with_mean_rows true true data book windows pivots actual paid⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_charged_normal_fields

end ActualPaidPalette

end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
