import CriticalEmbedding.Feedback.MixedHarmonicBook
import CriticalEmbedding.Feedback.RegisteredTickets

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

variable {q : ℕ} {Idx F : Type*} [Fintype Idx] [DecidableEq Idx]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {atlas : BufferedScalarAtlas L n M}
  (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (dual : Module.Basis Idx ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis Idx ℝ F)
  (geometry : MixedPriceGeometry atlas)

local notation "Pos" => {s : ℝ // 0 < s}

variable [DecidableEq L]

/-- The two rates supplied to the radial cap. The sheet count, slot count,
grade, physical atoms and inverse schedules coincide with those used by
the failed stage. Only the uniform native harmonic constants remain as
numerical input. -/
def registeredCoarseSplitFeeAt
    (chosen : PhysicalTransferBlocks atlas) (sheets : ℕ) (slots sector : ℕ → ℕ)
    (det : ℕ → Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (replyAt : ℕ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote)
    (fixedAt : ℕ → ℝ → ℝ → ℝ → ℝ → Fin 2 → ℝ≥0)
    (stage : ℕ) (rowCost invCost slow jointCost : ℝ)
    (i : Fin 2) (spatialLoss : ℕ → ℕ := fun _ => 0) : ForcingSeedRate :=
  let reply := replyAt stage rowCost invCost slow jointCost
  let slotCount := slots stage
  let total := registeredCoarseCount n (sector stage) M L sheets
  let N := (chosen.block (stage+1)).grade
  let initialCost := registeredPhysicalAtomsFrom geometry stage N total slotCount
    (registeredReservedSeed (det stage) (spatialLoss stage)) dv power
    reply.pre reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement initialCost
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  registeredCoarseSplitPrice (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis stage N rates cost Q (fixedAt stage rowCost invCost slow jointCost) i

#print axioms registeredCoarseSplitFeeAt

def registeredSplitExitFeeAt
    (chosen : PhysicalTransferBlocks atlas) (sheets : ℕ) (slots sector : ℕ → ℕ)
    (det : ℕ → Fin 3 → Pos) (dv : ℕ) (power : Pos)
    (replyAt : ℕ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote)
    (fixedAt : ℕ → ℝ → ℝ → ℝ → ℝ → Fin 2 → ℝ≥0)
    (stage : ℕ) (rowCost invCost slow jointCost : ℝ)
    (i : Fin 2) (spatialLoss : ℕ → ℕ := fun _ => 0) : ForcingSeedRate :=
  let reply := replyAt stage rowCost invCost slow jointCost
  let slotCount := slots stage
  let total := registeredCoarseCount n (sector stage) M L sheets
  let N := (chosen.block (stage+1)).grade
  let initialCost := registeredPhysicalAtomsFrom geometry stage N total slotCount
    (registeredReservedSeed (det stage) (spatialLoss stage)) dv power
    reply.pre reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement initialCost
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  registeredSplitExitPrices (κ:=ℕ⊕ℕ) («ι»:=L) (q:=q) (M:=M)
    tensor dual basis stage N rates cost Q (fixedAt stage rowCost invCost slow jointCost) i

#print axioms registeredSplitExitFeeAt
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

open GaussianPrimary Metric
open scoped MeasureTheory
@[reducible] private local instance (priority := 2500) registeredSequentialRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "Pos" => {s:ℝ // 0<s}
local notation "X" => CriticalEmbedding.E n

section OriginalRegisterReading
open SignedPencils SignedPencils.P03 SignedPencils.P04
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
variable (fullBank : cbk.Anchors δ₁ δpos δsmall)

section RegisteredFourthMaterial
open Installation.PolarGap
local notation "MaterialWeight" => MixedPhysicalWeight (ℕ⊕ℕ) n M

section RegisteredFourthReturn
variable [DecidableEq L] {tol physicalFee γ floorFee : ℝ} {firstGrade : ℕ}
  (quote : fullBank.WeakMaterialQuote tol physicalFee γ floorFee firstGrade)
  (geometry : MixedPriceGeometry atlas) (chosen : PhysicalTransferBlocks atlas)
  (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ Model)) (basis : Module.Basis (Fin n) ℝ Model)
  (parAt : ∀ k, PhysicalFeedbackParameters n k)
  (degrees slots sector : ℕ → ℕ) (coord : ℝ) (angular : ℕ → ℝ)
  (det : ℕ → Fin 3 → Pos) (dv : ℕ) (power : Pos)
  (replyAt : ℕ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote)


variable (fixedAt : ℕ → ℝ → ℝ → ℝ → ℝ → Fin 2 → ℝ≥0)

set_option maxHeartbeats 28000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

local notation:max "exitFees" loss:arg => registeredSplitExitFeeAt (q:=qFrame) (spatialLoss:=loss) j₀ dual basis geometry chosen
  (∑ o : L, Fintype.card (fullBank.Label o true)) slots sector det dv power replyAt fixedAt
local notation:max "exitLimit" loss:arg => registeredRadialRepricedCap (fullBank:=fullBank) (spatialLoss:=loss) quote geometry chosen
  dual basis parAt degrees slots sector coord angular det dv power replyAt (exitFees loss)


/-- Buy the cubic grid after the first increase, including its full
schedule discount. No choice of state, width, or actual grid is needed. -/
def registeredSequentialGate (stage : ℕ) (rowCost invCost slow jointCost : ℝ)
    (spatialLoss : ℕ → ℕ := fun _ => 0) : Pos :=
  let reply := replyAt stage rowCost invCost slow jointCost
  let sheets := ∑ o : L, Fintype.card (fullBank.Label o true)
  let slotCount := slots stage
  let total := registeredCoarseCount n (sector stage) M L sheets
  let N := (chosen.block (stage+1)).grade
  let depth := nativeGridFeedbackDepth n stage
  let initialCost := registeredPhysicalAtomsFrom geometry stage N total slotCount
    (registeredReservedSeed (det stage) (spatialLoss stage)) dv power
    reply.pre reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement initialCost
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  let buffered := fun i : Fin 3 => (rates i).buffered
  let start := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis N depth buffered Q (nativeGridCountRate L n)
  let fixed := fixedAt stage rowCost invCost slow jointCost
  let fee := registeredCoarseSplitPrice (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis stage N rates cost Q fixed 0
  let extra := ((fee.coefficient:ℝ)-((start.2 1).coefficient:ℝ)).toNNReal
  let updated := cost.registeredSplitReserve 0 extra
  let bought := updated.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  let fraction := commonMaterialSpectralFraction
    (fun i => (reply.kernel i).spectralFraction j₀ dual basis (reply.inverse i))
  let grid := pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry
    stage N rates updated fraction
  let P := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry stage N rates updated
  let table := prepaidGridRates (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis stage N depth buffered bought (nativeGridCountRate L n) P
  let early := earlyMixedWeightPrices (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry N depth
    buffered table updated.primaryCount.coefficient
  let debit := ∑ a, ((early a).1^2 + (early a).2^2)
  let old := exitLimit spatialLoss stage rowCost invCost slow jointCost
  let discount := fixedSourceThreshold |debit| (1/40) 1
  have hg := (pricedGridAmplitudeCap_spec (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry
    stage N rates updated fraction).1
  have hd := (fixedSourceThreshold_spec (abs_nonneg debit) (by norm_num : (0:ℝ)<1/40) zero_lt_one).1
  ⟨min (old:ℝ) (min grid discount),lt_min old.property (lt_min hg hd)⟩

local notation:max "splitGate" loss:arg => registeredSequentialGate (fullBank:=fullBank) (spatialLoss:=loss) quote geometry chosen
  dual basis parAt degrees slots sector coord angular det dv power replyAt fixedAt

theorem registered_sequential_gate_paid (stage : ℕ) (rowCost invCost slow jointCost : ℝ)
    {spatialLoss : ℕ → ℕ}
    {a : ℝ} (hp : 0 < a) (below : a ≤ (splitGate spatialLoss stage rowCost invCost slow jointCost:ℝ)) :
  let reply := replyAt stage rowCost invCost slow jointCost
  let sheets := ∑ o : L, Fintype.card (fullBank.Label o true)
  let slotCount := slots stage
  let total := registeredCoarseCount n (sector stage) M L sheets
  let N := (chosen.block (stage+1)).grade
  let depth := nativeGridFeedbackDepth n stage
  let initialCost := registeredPhysicalAtomsFrom geometry stage N total slotCount
    (registeredReservedSeed (det stage) (spatialLoss stage)) dv power
    reply.pre reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement initialCost
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  let buffered := fun i : Fin 3 => (rates i).buffered
  let start := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis N depth buffered Q (nativeGridCountRate L n)
  let fixed := fixedAt stage rowCost invCost slow jointCost
  let fee := registeredCoarseSplitPrice (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis stage N rates cost Q fixed 0
  let extra := ((fee.coefficient:ℝ)-((start.2 1).coefficient:ℝ)).toNNReal
  let updated := cost.registeredSplitReserve 0 extra
  let bought := updated.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  let fraction := commonMaterialSpectralFraction
    (fun i => (reply.kernel i).spectralFraction j₀ dual basis (reply.inverse i))
  let grid := pricedGridAmplitudeCap (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry
    stage N rates updated fraction
  let P := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry stage N rates updated
  let table := prepaidGridRates (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis stage N depth buffered bought (nativeGridCountRate L n) P
  let early := earlyMixedWeightPrices (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry N depth
    buffered table updated.primaryCount.coefficient
  let debit := ∑ a, ((early a).1^2 + (early a).2^2)
  let prior := pricedGridParameters (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry stage N rates cost
  let original := prepaidGridRates (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis stage N depth buffered Q (nativeGridCountRate L n) prior
  let short := { (original 0) with gap := 2*physicalFeedbackGain stage }
  let first := earlyMixedPrice (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry (buffered 0) short
    (quarticFeedbackBase N depth 0) (depth-520) 2 cost.primaryCount.coefficient
  let fourth := registeredRepricedFourth (q:=qFrame) j₀ dual basis geometry stage N total slotCount
    (det stage) dv power reply (exitFees spatialLoss stage rowCost invCost slow jointCost) (spatialLoss stage)
  P = prior ∧ a ≤ grid ∧
  (∀ coeff gain : ℝ, coeff ≤ debit → 1/40 ≤ gain → coeff*a^gain ≤ 1) ∧
  (first.1*a^(3/160:ℝ) ≤ 1 ∧ first.2*a^(3/160:ℝ) ≤ 1) ∧
  (fourth.coefficient:ℝ)*a^(blockExponent stage/64) ≤ 1 := by
  intro reply sheets slotCount total N depth initialCost cost rates Q buffered start
    fixed fee extra updated bought fraction grid P table early debit prior original short first fourth
  let old := registeredRadialFourthCap (fullBank:=fullBank) quote geometry chosen dual basis parAt
    degrees slots sector coord angular det dv power replyAt stage rowCost invCost slow jointCost spatialLoss
  have paid : a ≤ (registeredRepricedCap stage fourth old:ℝ) :=
    below.trans (min_le_left _ _)
  have reached := registered_repriced_cap_paid stage fourth old hp paid
  have fine : a ≤ min grid (fixedSourceThreshold |debit| (1/40) 1) :=
    below.trans (min_le_right _ _)
  have sm := fine.trans (min_le_left _ _)
  refine ⟨?_,sm,?_,?_,reached.2⟩
  · apply original_native_grid_parameters_of_losses
      (Key₁:=ℕ⊕ℕ) (Atlas₁:=L) (codim₁:=qFrame) (Manifold₁:=M) j₀ dual basis stage N
    · intro i
      rfl
    · rfl
    · rfl
    · intro i
      fin_cases i <;> rfl
  · intro coeff gain hc hg
    have small := sm.trans (pricedGridAmplitudeCap_spec (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis
      atlas geometry stage N rates updated fraction).2.1.le
    have buy := (fixedSourceThreshold_spec (abs_nonneg debit) (by norm_num : (0:ℝ)<1/40)
      zero_lt_one).2.2 a 1 hp (fine.trans (min_le_right _ _)) zero_lt_one le_rfl 1 le_rfl
      |debit| (abs_nonneg _) le_rfl
    rw [one_mul,pow_one,mul_comm] at buy
    exact (mul_le_mul (hc.trans (le_abs_self _)) (Real.rpow_le_rpow_of_exponent_ge hp small hg)
      (Real.rpow_nonneg hp.le _) (abs_nonneg _)).trans buy
  · let initial := registeredQuadraticVelocity (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis stage N buffered Q
    let K := (cost.registeredQuadraticReserve initial.coefficient).physicalAtlasPrices
      atlas geometry.window geometry.closed geometry.inside stage N
    let pars := nativeGridFeedbackParameters (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis stage N buffered K (nativeGridCountRate L n)
    let later := prepaidGridRates (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis stage N depth buffered K (nativeGridCountRate L n) pars
    let last := earlyMixedWeightPrices (κ:=ℕ⊕ℕ) (q:=qFrame) j₀ dual basis atlas geometry N depth
      buffered later cost.primaryCount.coefficient 1
    have pair : a ≤ (radialPairLimit first last:ℝ) := reached.1.trans (min_le_left _ _)
    exact (radial_pair_discounts first last hp pair).1

#print axioms registered_sequential_gate_paid

/-- Read both stages in the sequence in which their coefficients were
bought. Only the cubic stage's unchanged mean account is transported
back. The output field and the velocity read on it are left intact. -/
theorem RegisteredFailedStage.radial_sequential_return
    {centers : L → Model} {eScale : Pos} {small : (eScale:ℝ) ≤ 1}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {μ h₀ room : ℝ} {exitCap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers eScale small g Fout
      ((eScale:ℝ)*μ) fourthExitSlope h₀ room exitCap)
    (smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (rowAt invAt slowAt jointAt ceiling : ℕ → ℝ)
    {spatialLoss : ℕ → ℕ}
    (below : ∀ k, ceiling k ≤ (splitGate spatialLoss k (rowAt k) (invAt k) (slowAt k) (jointAt k):ℝ))
    (entered : failed.state.amplitude ≤ ceiling failed.stage)
    (charted : ∀ i, (atlas.chart i).toPartialEquiv = extChartAt IM (chart i))
    (covering : ∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i))
    (inventory : fullBank.RadialAngularInventory degrees
      (fun k => quarticFeedbackBase (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k) (0:Fin 2).castSucc)
      coord angular)
    (reserve speed : ℝ) (positive : 0 < reserve)
    (layouts : ∀ c ≤ ∑ o : L, Fintype.card (fullBank.Label o true), ∀ ar : Fin c → ℕ,
      (∀ j, ar j ≤ fullBank.momentArityBound) →
        RadialMomentStrata ar (degrees failed.stage) (slots failed.stage) reserve ∧
        Real.sqrt ((radialMomentHaar ar).real univ)*Real.sqrt (slots failed.stage) ≤ speed)
    (phase₀ : L → (ℕ⊕ℕ) → Model → ℝ) (wave₀ : L → (ℕ⊕ℕ) → ℝ)
    (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)
    (U : MaterialWeight) (uLabel : U.label = sampledPrimaryLabel)
    {Cut₂ Cut₃ : Type*} [Fintype Cut₂] [Fintype Cut₃]
    {owner : M → L} :
  let stage := failed.stage
  let rowCost := rowAt stage
  let invCost := invAt stage
  let slow := slowAt stage
  let jointCost := jointAt stage
  let reply := replyAt stage rowCost invCost slow jointCost
  let sheets := ∑ o : L, Fintype.card (fullBank.Label o true)
  let slotCount := slots stage
  let total := registeredCoarseCount n (sector stage) M L sheets
  let par := parAt stage
  let N := (chosen.block (stage+1)).grade
  let deg := degrees stage
  let mass := fullBank.productMassFee
  let depth := nativeGridFeedbackDepth n stage
  let J₀ := quarticFeedbackBase ((PaidMaterialGrades.fixedFlight n).grade stage N)
    depth (0:Fin 2).castSucc+3
  let joint := radialMaterialJointFee n J₀ r quote.gaussianValue jointCost
  let rate := quote.«λ»
  let value := radialMaterialValueFee n r quote.gaussianValue
  let cap := max quote.M₀ (max (‖met.symm.toContinuousLinearMap‖*quote.K₀) 1)+1
  let hr : 0 < rate := quote.numbers.2.2.2.2.2.2.2.2.1
  let hγ : 0 < γ := quote.margin_pos
  let initialCost := registeredPhysicalAtomsFrom geometry stage N total slotCount
    (registeredReservedSeed (det stage) (spatialLoss stage)) dv power
    reply.pre reply.mass reply.intensity reply.shape reply.frequency
  let cost := registeredFirstMovement initialCost
  let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
  let materials := registeredRadialMaterialCap qFrame j₀ atlas geometry N deg sheets par mass joint
    rate value cap γ slow r (angular stage) coord hr hγ rowCost invCost
  let returns := registeredRadialReturnCap (κ:=ℕ⊕ℕ) (q:=qFrame) atlas geometry stage N rates cost j₀ dual basis
  let Q := cost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
  let buffered := fun i : Fin 3 => (rates i).buffered
  let start := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
    j₀ dual basis N depth buffered Q (nativeGridCountRate L n)
  let site := physicalMixedSite atlas geometry centers eScale small (chosen.block stage) g Fout smooth
    μ hμ hμ₁ stage par.β par.beta_pos.le par.fine_width failed.state phase₀ wave₀
  let installed := site.withMaterialPhases phase wave
  let a := site.amplitude
  let e := blockExponent stage
  let p := depth-520
  (reply.withPrimaryCount total slotCount).PaidFailure (q:=qFrame) j₀ dual basis geometry stage N
    total slotCount (det stage) dv power par rowCost invCost (ceiling stage) chosen centers eScale small
    g Fout smooth μ hμ hμ₁ failed.state (spatialLoss stage) →
  RegisteredFlightGain par a → 1 ≤ slow →
  ∀ degree : (9/8:ℝ) < ((deg+1:ℕ):ℝ)*par.β,
  ∀ R : ∀ x : M, OriginalSpatialSiteRoom (h:=qFrame) site (owner x) j₀ met
      (nativeRadialLaws (ordinaryLaw (owner x))) (nativeRadialBodies (ordinaryBody (owner x)))
      (r*a^par.β) x,
    let t := (1+32:ℝ)*a^(e/2-par.β-(e/640-par.β))
    ∀ ht : 0 < t/128,
    (∀ x : M, (R x).packet.count ≤ sheets) →
    (∀ x : M, OriginalRadialRoomTrace (δ₁:=δ₁) fullBank (R x) true ∧
      PurchasedNormalRowBounds (R x).normal met J₀ (R x).packet.window t rowCost invCost) →
    (∀ x : M, (R x).FourthReceipt J₀ sheets ⟨t/128,ht⟩ t cap γ slow) →
    (∀ x : M, (R x).ground.cut = physicalGroundCutoff n ∧
      (R x).packet.PolynomialGaussianBounds (r*a^par.β) rate value ∧
      ((compactMaterialHaar (R x).packet.commonBody (R x).packet.commonHaar).real univ ≤ mass ∧
        ∀ l, ((R x).packet.density l:ℝ) ≤ mass) ∧
      ∀ «D» ⊆ (R x).packet.window, (R x).packet.JointCoefficientPrice J₀ ⟨t/128,ht⟩ «D» joint) →
    let J := N+p+5
    let w : Pos := ⟨Real.sqrt (a^e),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
    let gain := (a^e)^(-3:ℝ)*a^(-(e/32))
    let d₀ := Real.sqrt (secondaryAmplitude a^e)
    let prices := registeredFourthPrices j₀ site.atlas geometry J sheets mass joint rate value
      cap (γ/2) slow hr (half_pos hγ)
    let scalar := gain*prices.1
    let step : Pos := ⟨d₀*a^par.β,(registered_fourth_charges par site.positive site.small degree).2.2.1⟩
    let fixed := fixedAt stage rowCost invCost slow jointCost
    let fee := registeredCoarseSplitPrice (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis stage N rates cost Q fixed 0
    let extra := ((fee.coefficient:ℝ)-((start.2 1).coefficient:ℝ)).toNNReal
    let updated := cost.registeredSplitReserve 0 extra
    let bought := updated.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
    let secondBook := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis N depth buffered bought (nativeGridCountRate L n)
    let fee₃ := registeredCoarseSplitPrice (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis stage N rates updated bought fixed 1
    let increment := ((fee₃.coefficient:ℝ)-((secondBook.2 2).coefficient:ℝ)).toNNReal
    let finalCost := updated.registeredSplitReserve 1 increment
    let last := finalCost.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside stage N
    let thirdBook := prepaidGridBook (κ:=ℕ⊕ℕ) («ι»:=L) (q:=qFrame) (M:=M)
      j₀ dual basis N depth buffered last (nativeGridCountRate L n)
    ∀ (second : RegisteredSplitStage (q:=qFrame) j₀ dual basis site phase wave stage N rates cost U U U 0 Cut₂)
      (third : RegisteredSplitStage (q:=qFrame) j₀ dual basis site phase wave stage N rates updated U second.output U 1 Cut₃),
    let V := second.output
    let Z := third.output
    let base := site.fourthExit stage
    let live := base.withMaterialPhases phase wave
    let T := mixedFourthZeroTensor live U V Z
    let H := quarticFeedbackSourceOrder N depth 2
    (∀ o z, z ∈ site.obs o → installed.observedVelocityWindow U o H w (start.2 0) (par.β+par.η) 0 z) →
    (∀ o z, z ∈ site.obs o → installed.observedVelocityWindow V o H w (secondBook.2 1) (par.β+par.η) 1 z) →
    (∀ o z, z ∈ site.obs o → installed.observedVelocityWindow Z o H w (thirdBook.2 2) (par.β+par.η) 2 z) →
    Z.hasLetterOrder 3 ∧
      (∀ i, ∃ (o : L) (palette : Finset (ℕ⊕ℕ)) (O : Set Model),
        V.label i ∈ selectedReturnWordSet palette 2 O (live.forcing U U U 0 o)) ∧
      (∀ i, ∃ (o : L) (palette : Finset (ℕ⊕ℕ)) (O : Set Model),
        Z.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U V U 1 o)) ∧
    ∃ reg : ∀ ob : OpenPartialHomeomorph M X, ob ∈ maximalAtlas IM ∞ M →
      ContDiffOn ℝ ∞ (chartTensorField ob T.val) ob.target,
    ∃ fit : ∀ x : M, 32*(w:ℝ) ≤ (R x).radius,
    let F := fun x ↦ (R x).fourthCell stage T reg w (fit x)
    ∃ E₀ : ReachedGaussianPartition F, E₀.width = (fun x ↦ (F x).radius/2) ∧
      E₀.PhysicalBumps F w ∧
    (∀ i : ↥E₀.labels, ∀ j : ℕ, ∀ ell : Pos, (ell:ℝ) ≤ base.δ → ∀ O Z₀ : Set X,
      ForcingJet j ell O Z₀ (materialChartPart (site.chart (owner i.val)) (E₀.amplitude F i))
        (materialNativeAmplitudePrice site.atlas geometry j)) ∧
    ∃ arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ,
    ∃ layout : ∀ i, (R i.val).packet.arity = fun j ↦ arity i j+1,
    (∀ i, RadialMomentStrata (arity i) deg slotCount reserve ∧
      Real.sqrt ((radialMomentHaar (arity i)).real univ)*Real.sqrt slotCount ≤ speed) ∧
    Nonempty (∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      RadialFixedMomentPacket (arity i) deg slotCount) ∧
    ∀ (order : ℕ) (packets : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex F i step)) →
      RadialFixedMomentPacket (arity i) deg slotCount),
    let prim := fun i : ↥E₀.labels ↦ E₀.chargedGridPrimary F order p scalar par.secondary
      (x:=e) (Or.inl rfl) i d₀ step
    let atoms := fun i l ↦ E₀.radialSiteMomentAtoms F order i (arity i) (layout i) (packets i l)
    let W := secondarySiteLatticeWeight atoms prim (fun _ => base.δ)
    W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
    (let exit := {(site.fourthExit stage) with demand := T}
     let d : Pos := ⟨Real.sqrt exit.δ,Real.sqrt_pos.mpr (Real.rpow_pos_of_pos exit.positive _)⟩
     let roomAt := E₀.chargedGridRoom F order step atoms
     let address := E₀.chargedGridPhaseData F order step d atoms
     let H₀ := quarticFeedbackOrder N depth
     let radius := reply.mass*reply.intensity
     ∀ (src : Fin W.weight.count → FixedGaussianMaterial exit) (t : Fin W.weight.count → ℝ),
      (∀ a, (src a).width = d) →
      (∀ a, (src a).source = (address a).1 ∧
        (src a).chart.symm '' (src a).body ⊆ tsupport (E₀.amplitude F (roomAt a)) ∧
        ∀ y ∈ (src a).body, ∀ j, |(y-(address a).2.1) j| ≤ (d:ℝ)*(3/site.amplitude^par.β)) →
      (∀ a, t a ≤ (radius:ℝ)^2) →
      ∀ raw : ∀ a, SampledGaussianMaterial (src a).chart (src a).body
        ((src a).onManifold (src a).nativeReal) ((src a).onManifold (src a).nativeImag)
        ((src a).extension.phase ∘ ((src a).chart.symm : X → M)) (((src a).width:ℝ)^2) H₀,
      (∀ a, (raw a).profile ≤ reply.shape) → (∀ a, ‖(raw a).frequency‖ ≤ reply.frequency) →
      (∀ a, ∀ x ∈ (src a).body, ∀ u v : X,
        ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
          ForcingJet N ⟨exit.δ,Real.rpow_pos_of_pos exit.positive _⟩ O {x}
            ((src a).spatialSite.sourceProjection site.reference site.σ u v)
            ((site.amplitude^(2:ℝ))*((reply.error:ℝ)*‖u‖*‖v‖))) →
      let ρ := fun a => Real.sqrt (site.amplitude^((n:ℝ)*par.β))*Real.sqrt (t a)
      (∀ a, W.weight.realField a = ρ a • (src a).onManifold (src a).nativeReal) →
      (∀ a, W.weight.imagField a = ρ a • (src a).onManifold (src a).nativeImag) →
      W.weight.mean = 0 ∧ W.label = secondaryRegisterLabel ∧
      ∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
        site.reference (site.chart b) z N (Real.sqrt site.amplitude) site.σ site.amplitude
          (site.fourthExit stage).δ 11 11)) ∧
    ∀ C₀ : MaterialWeight, C₀.weight.mean = 0 →
    (∀ i, ∃ (b : L) (palette : Finset (ℕ⊕ℕ)) (O : Set X),
      C₀.label i ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)) →
    RadialTerminal site phase wave stage N U V Z W C₀ := by
  intro stage rowCost invCost slow jointCost reply sheets slotCount total par N deg mass depth J₀
    joint rate value cap hr hγ initialCost cost rates materials returns Q buffered start site installed
    a e p paid flight oneSlow degree R t ht counts traced receipts rooms J w gain d₀ prices scalar step
    fixed fee extra updated bought secondBook fee₃ increment finalCost last thirdBook second third
    V Z base live T H primary readV readZ
  have retained := registered_split_exit_prices (q:=qFrame) j₀ dual basis site stage N rates cost fixed
  obtain ⟨original,same,_⟩ := RegisteredSplitStage.restore_cubic (q:=qFrame)
    j₀ dual basis site phase wave stage N rates cost extra third
  have limit : ∀ k b i s j, (splitGate spatialLoss k b i s j:ℝ) ≤ (exitLimit spatialLoss k b i s j:ℝ) :=
    fun _ _ _ _ _ => min_le_left _ _
  have returned := RegisteredFailedStage.radial_repriced_return (fullBank:=fullBank) (spatialLoss:=spatialLoss)
    (Cut₂:=Cut₂) (Cut₃:=Cut₃) (owner:=owner)
    quote geometry chosen dual basis parAt degrees slots sector coord angular det dv power replyAt
    failed smooth hμ hμ₁ rowAt invAt slowAt jointAt ceiling (exitFees spatialLoss) (splitGate spatialLoss) limit below
    entered charted covering inventory reserve speed positive layouts phase₀ wave₀ phase wave U uLabel
    paid flight oneSlow degree R ht counts traced receipts rooms retained.2.2 second original
  rw [same] at returned
  exact returned primary readV readZ

#print axioms RegisteredFailedStage.radial_sequential_return

/-- The final price coordinate is supplied by the integral observer. It
can be abstracted at purchase time, then specialized simultaneously in
the physical reply and in the two native harmonic tariffs. -/
def registeredIntegralSplitGate
    (reply : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote)
    (fixed : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Fin 2 → ℝ≥0)
    (k : ℕ) (b i s j z : ℝ)
    (spatialLoss : ℕ → ℕ := fun _ => 0) : Pos :=
  registeredSequentialGate (fullBank:=fullBank) quote geometry chosen dual basis parAt
    degrees slots sector coord angular det dv power (fun t B I S J => reply t B I S J z)
    (fun t B I S J => fixed t B I S J z) k b i s j spatialLoss

theorem registered_integral_split_entered
    (reply : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote)
    (fixed : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Fin 2 → ℝ≥0)
    (limit : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Pos)
    {spatialLoss : ℕ → ℕ}
    (paid : ∀ k b i s j z, (limit k b i s j z:ℝ) ≤
      (registeredIntegralSplitGate (fullBank:=fullBank) quote geometry chosen dual basis parAt
        degrees slots sector coord angular det dv power reply fixed k b i s j z spatialLoss:ℝ))
    (row invAt slow joint integral ceiling : ℕ → ℝ)
    (small : ∀ k, ceiling k ≤ (limit k (row k) (invAt k) (slow k) (joint k) (integral k):ℝ)) :
    ∀ k, ceiling k ≤ (registeredSequentialGate (fullBank:=fullBank) quote geometry chosen
      dual basis parAt degrees slots sector coord angular det dv power
      (fun t B I S J => reply t B I S J (integral t))
      (fun t B I S J => fixed t B I S J (integral t)) k (row k) (invAt k) (slow k) (joint k) spatialLoss:ℝ) :=
  fun k => (small k).trans (paid k (row k) (invAt k) (slow k) (joint k) (integral k))

#print axioms registered_integral_split_entered
end RegisteredFourthReturn
end RegisteredFourthMaterial

end OriginalRegisterReading
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

end
