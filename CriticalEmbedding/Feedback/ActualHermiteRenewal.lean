import CriticalEmbedding.Feedback.ActualVisitRemainder
import CriticalEmbedding.Feedback.ActualClockPrices
import CriticalEmbedding.Feedback.ActualSplitDifference
import CriticalEmbedding.Feedback.ActualSplitInstallation
import CriticalEmbedding.Feedback.ActualCarrierCenters
import CriticalEmbedding.Feedback.ActualMeasuredRay
import CriticalEmbedding.Feedback.ActualTiltTests
import CriticalEmbedding.Feedback.ActualSplitDeterminants
import CriticalEmbedding.Feedback.ActualMirror
import CriticalEmbedding.Feedback.ActualDensityTests
import CriticalEmbedding.Feedback.ActualUnionPalette
import CriticalEmbedding.Feedback.ActualPrimaryCover
import CriticalEmbedding.Feedback.ActualPrimaryPalette
import CriticalEmbedding.Feedback.ActualPrimaryWindow
import CriticalEmbedding.Feedback.ActualPrimaryOwnerPrice
import CriticalEmbedding.Feedback.ActualPrimaryProjection
import CriticalEmbedding.Feedback.ActualPrimaryMoment
import CriticalEmbedding.Feedback.ActualPrimaryNested
import CriticalEmbedding.Feedback.ActualPrimaryQuadratic
import CriticalEmbedding.Feedback.ActualPrimaryRowPrice
import CriticalEmbedding.Feedback.ActualPrimaryOffset
import CriticalEmbedding.Feedback.ActualPrimaryKernelSource
import CriticalEmbedding.Feedback.ActualPrimaryProjectionPrice
import CriticalEmbedding.Feedback.ActualPrimaryKernelPrice
import CriticalEmbedding.Feedback.ActualPrimaryForced
import CriticalEmbedding.Feedback.ActualPrimaryCarrier
import CriticalEmbedding.Feedback.ActualPrimaryIterated
import CriticalEmbedding.Feedback.ActualPrimaryProfile
import CriticalEmbedding.Feedback.ActualPrimaryInitialPrice
import CriticalEmbedding.Feedback.ActualPrimaryInitial
import CriticalEmbedding.Feedback.ActualPrimaryFlight
import CriticalEmbedding.Feedback.ActualPrimaryBilled
import CriticalEmbedding.Feedback.ActualPrimaryRetainedPrice
import CriticalEmbedding.Feedback.ActualPrimaryVisitFiber
import CriticalEmbedding.Feedback.ActualPrimaryVisitSource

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

open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 36000

/-- Select the unit tolerance for the angular witness. This is the very
same plan, so all its position and subsequent entry choices are retained. -/
theorem registered_angular_unit_plan
    {deliver : (ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → Pos) →
      (∀ k : ℕ, ℝ → ℝ → ℝ → ℝ → ℝ → Fin (2*nativeGridFeedbackDepth n k+1+1) → ℝ) →
      (∀ k : ℕ, ℝ → ℝ → ℝ → ℝ → ℝ → Fin (2*nativeGridFeedbackDepth n k+1+1) → ℝ) → Prop}
    (plan : RegisteredFinePlan n true deliver) :
    ∃ fee solution : ∀ k : ℕ, ℝ → ℝ → ℝ → ℝ → ℝ → Fin (2*nativeGridFeedbackDepth n k+1+1) → ℝ,
      (∀ k B I s j z p, 0 ≤ fee k B I s j z p ∧ 0 ≤ solution k B I s j z p) ∧
      deliver (fun _ _ _ _ _ _ => ⟨1,one_pos⟩) fee solution :=
  plan (fun _ _ _ _ _ _ => ⟨1,one_pos⟩)

#print axioms registered_angular_unit_plan

set_option maxHeartbeats 245000000 in
/-- Keep the original motion data, including the exact elected packets.
The extra clause before that election pays the first mean for every
quadrature on this same partition. In particular it can be specialized
to the elected rules and the correction in the measured shift window. -/
abbrev RegisteredRadialData.RenewedHermiteGrid
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    (spatialLoss : ℕ → ℕ) (minimum : Option (ℕ → ℕ))
    (record : Option (∀ k, PhysicalFeedbackParameters n k → ℕ → Pos → ℕ → ℕ → ℕ → Prop))
    : Prop :=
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
      (early : ℕ → Fin 3 → MixedInverseRates) (required : ℕ → ℝ),
    let det := fun (_ : ℕ) (_ : Fin 3) => (⟨1,one_pos⟩ : Pos)
    ∃ d : ℕ, ∃ power : {x:ℝ // 0<x},
    let p := fun k => nativeGridFeedbackDepth n k - 520
    let N := fun k => quarticFeedbackOrder (Checks.outputGrade (blockExponent (k+1))) (nativeGridFeedbackDepth n k)
    let parAt := fun k => registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (Checks.outputGrade (blockExponent (k+1))) (early k) (registeredReservedSeed (det k) (spatialLoss k)) d power
    let costs := fun k => registeredReservedSeed (det k) (spatialLoss k)

    ∃ q trunc material : ℕ → ℕ,
    (∀ k, (9/8:ℝ) < (parAt k).β*((q k:ℝ)+1) ∧
      RegisteredSourceFields true (0 < trunc k)
        (registeredFineNeed (M:=M) (parAt k) + 1 ≤ q k) ∧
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
    RegisteredSourceFields true (quote.AngularStageLaw (anchors:=bank) true)
      (∀ k, CorrectionSourceObservation atlas (registeredIntegralBlocks chosen.block aux k)
        (max (chosen.block (k+1)).grade (wanted k))) ∧ ∃ initialFee:ℝ,
    ∃ highSlow : ℕ → ℝ → ℝ → ℝ, (∀ k B I, 1 ≤ highSlow k B I) ∧

    (∀ k, parAt k = registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (chosen.block (k+1)).grade (early k) (registeredReservedSeed (det k) (spatialLoss k)) d power) ∧
    ∃ degrees : ℕ → ℕ, (∀ k, registeredKeptDegree record k (parAt k) d power (q k) (material k) (degrees k)
      (0 < degrees k ∧
      registeredStageDemand minimum k (required k) < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      registeredIterateDegree (parAt k) (material k) 0 ≤ degrees k ∧
      (blockExponent k/2+2*(parAt k).β)*(n:ℝ) + (parAt k).β*((q k:ℝ)+1) ≤
        (parAt k).β*((degrees k:ℝ)+1))) ∧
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
    ∃ inverse : ℕ → ℝ → ℝ → Fin 3 → MixedInverseRates,
    ∃ kernel : ℕ → ℝ → ℝ → Fin 3 → MaterialGridKernelCosts,
    ∃ gain : ℕ → ℝ → ℝ → ℝ, (∀ k B I, 0 ≤ gain k B I) ∧
    let profileBook := fun (sh : book.originalOuterShell) (upper : 0 ≤ value) (m : ℕ) (inv : ℝ) =>
      OriginalTerminalTemplates.originalOuterShell.registered_profiles_cost
        (parameter:=data.p) (cbk:=book) sh m
        (exists_physical_double_rows_uniform_rectangle
          (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
        (exists_priced_registered_feedback_profiles_uniform
          (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)
          quote.«λ» value rp upper).choose value inv
    let profileCap := fun sh upper m inv => (profileBook sh upper m inv).choose
    let flightGate := fun k => book.originalOuterShell ∧
      RegisteredHermiteBudget
        (exists_physical_double_rows_uniform_rectangle
          (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose 7
        (quarticFeedbackBase (Checks.outputGrade (blockExponent (k+1))) (nativeGridFeedbackDepth n k) 0+3)
        (2*nativeGridFeedbackDepth n k+1) (parAt k) d power (q k) (material k) (degrees k)
    ∃ Ksupport : ℝ, 0 < Ksupport ∧
    ∀ K : ℝ, 0 ≤ K →
    ∀ (charges : RegisteredRadialCharges)
      (requests : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote),
    let count := fun _ : ℕ => tags
    let quoteAt := fun k B I s j z =>
      { requests k B I s j z with
        inverse := inverse k B I
        kernel := kernel k B I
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
    RegisteredFinePlan n true fun fineErr fineFee fineProfile =>
    RegisteredFinePositionPlan true fun finePosition =>
    RegisteredFineEntryPlan true fun fineEntry =>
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
    RegisteredSourceFields true (integralPrice 0 = initialFee)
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

    RegisteredSourceFields true
      (h ≤ (fourthCap k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k):ℝ))
      (h ≤ (fineEntry k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k):ℝ)) ∧

    RegisteredFineQuotePaid geometry (parAt k) (chosen.block (k+1)).grade tags (slots k)
      d power (costs k) (quoteAt k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k))
      (finePosition k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)) h ∧
    h ≤ (cutoff k (rowCost k) (inverseCost k) (integralPrice k):ℝ) ∧
    RegisteredTailCharges.Paid (parAt k) (p k) (N k+q k+5) (trunc k) (material k) (degrees k)
      (hδ.le.trans small) (bills k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)) h ∧
    (h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      h ≤ ceiling k ∧
      h ≤ (registeredUnionThreshold (parAt k) (Fintype.card (↥data.indices)) (tags*slots k):ℝ) ∧
      (∀ cost gain : ℝ, cost ≤ max 1 |W k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)| →
        1/40 ≤ gain → cost*h^gain ≤ ceiling k) ∧
      RegisteredPhysicalQuote.PaidFailure (q:=criticalDim n-n) (registeredMaterialTensor n)
        dual basis geometry k (chosen.block (k+1)).grade (count k) (slots k) (det k) d power
        (parAt k) (quoteAt k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k))
        (rowCost k) (inverseCost k) (ceiling k) chosen centers e widthSmall metric Fout smooth
        slope slopePos slopeOne state (spatialLoss k) ∧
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
          RegisteredMaterialWindow true (R xm).normal (R xm).packet.window (R xm).center
            t t (material stage) (rowCost stage) (inverseCost stage) ∧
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
        RegisteredSourceFields true
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage)))
          (let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
           let rate := ((samplingGridCountRate n (tags*slots stage) 2
             (fun _ : Unit => d) (fun _ => power)).coefficient:ℝ)
           let scale := registeredClosedMultiplicity n (Fintype.card (↥data.indices))*8
           (∀ q₀ : ℕ, (q₀:ℝ) ≤ scale*rate*h^(-(C₀*(par.β+par.η))) →
             (q₀:ℝ) ≤ h^(-(4*C₀*(par.β+par.η)))) ∧
           OriginalTerminalTemplates.registeredFineGridFieldsWith (parameter:=data.p) book
          (J:=quarticFeedbackBase (Checks.outputGrade (blockExponent (stage+1)))
            (nativeGridFeedbackDepth n stage) 0+3)
          (L₀:=2*nativeGridFeedbackDepth n stage+1) (dim:=d) (degree:=degrees stage) (pow₀:=power)
          par quote.«λ» value
          (if true then registeredFineTransitionTolerance atlas geometry
            (quarticFeedbackBase (Checks.outputGrade (blockExponent (stage+1)))
              (nativeGridFeedbackDepth n stage) 0+3)
            (fineErr stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
           else (fineErr stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage)))
          (fineFee stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
          (fineProfile stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
          (site:=site) (owner:=own) R E₀
          (finePosition stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage)) true) ∧
        OriginalTerminalTemplates.registeredActualFineGridFieldsWhen (parameter:=data.p) book
          (J:=quarticFeedbackBase (Checks.outputGrade (blockExponent (stage+1)))
            (nativeGridFeedbackDepth n stage) 0+3)
          (L₀:=2*nativeGridFeedbackDepth n stage+1) (dim:=d) (degree:=degrees stage) (pow₀:=power)
          par quote.«λ» value
          (registeredFineTransitionTolerance atlas geometry
            (quarticFeedbackBase (Checks.outputGrade (blockExponent (stage+1)))
              (nativeGridFeedbackDepth n stage) 0+3)
            (fineErr stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage)))
          (fineFee stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
          (fineProfile stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
          (site:=site) (owner:=own) R E₀
          (finePosition stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
          (flightGate stage) ∧

        (∀order:ℕ,
          let picked := table stage (rowCost stage) (inverseCost stage) (integralPrice stage)
          let x := blockExponent stage+2*par.β
          let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
          let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x),
            Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
          let τ := site.amplitude^par.β
          let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
          ∀ arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ,
          ∀ selected : ∀ i, (R i.val).packet.arity = fun j => arity i j+1,
          ∀ rules : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
            RadialFixedMomentPacket (arity i) (degrees stage) (slots stage),
          let atoms := fun i l => E₀.radialSiteMomentAtoms R order i (arity i) (selected i) (rules i l)
          let grade := (chosen.block (stage+1)).grade
          let reply := quoteAt stage (rowCost stage) (inverseCost stage)
            (slow stage) (joint stage) (integralPrice stage)
          let cost := registeredFirstMovement (registeredPhysicalAtomsFrom geometry stage grade tags
            (slots stage) (registeredReservedSeed (det stage) (spatialLoss stage)) d power
            reply.pre reply.mass reply.intensity reply.shape reply.frequency)
          let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
          E₀.RegisteredRenewedFirst (codim:=criticalDim n-n) R dual basis order step atoms
            (p stage) (q stage) (N stage) scalar par picked.total grade rates cost) ∧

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
                    let cost := registeredFirstMovement (registeredPhysicalAtomsFrom geometry stage grade tags
                      (slots stage) (registeredReservedSeed (det stage) (spatialLoss stage)) d power reply.pre reply.mass reply.intensity reply.shape reply.frequency)
                    let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
                    let geo := E₀.chargedGridPhaseData R order step d₀ atoms
                    let groups := E₀.chargedGridRoom R order step atoms
                    RegisteredSourceFields true
                      (Nonempty (MaterialGridMeanData (q:=criticalDim n-n) (registeredMaterialTensor n)
                      dual basis site phase wave stage grade rates cost U U U (0:Fin 2).castSucc))
                      (E₀.RegisteredReplacementWindow R order step atoms prim (p stage) (q stage)
                        scalar par band η u ∧
                       (∀ i, WeightedJetBound (N stage+q stage+5) baseWidth (O i)
                         (T.chartRead i) (picked.total - 3/4)) ∧
                       E₀.RegisteredPaidShiftWindow R order step atoms prim (p stage) (q stage)
                         scalar par band u (N stage+q stage+5) baseWidth
                         (registeredNodeSignalPrice site quote.«λ» value rp) value
                         (rightFee stage (integralPrice stage)/α) M₀ picked.entry picked.total ∧
                       3 ≤ (cost.meanError 0:ℝ) ∧
                       (∀ o z, z ∈ site.obs o →
                         (∑ a, registeredPrimaryPositionPrice site U grade o z a) ≤
                           (Real.sqrt (1/2:ℝ)/2)*site.amplitude^(-1/40:ℝ)) ∧
                       ∀ (installedPhase : (ℕ⊕ℕ) → M → ℝ) (installedWave : (ℕ⊕ℕ) → ℝ),
                         Nonempty (MaterialGridMeanData (q:=criticalDim n-n) (registeredMaterialTensor n)
                           dual basis site installedPhase installedWave stage grade rates
                           (registeredFirstMeanShare cost 2) U U U (0:Fin 2).castSucc)) ∧
                      RegisteredSourceFields true
                      (∀ j : Fin 3,
                      ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:(↥data.indices),∀z∈site.obs o,
                        let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                        observed.observedVelocityWindow U o (quarticFeedbackSourceOrder grade depth j) v cost.primary (par.β+par.η) 0 z)
                      (∀ a transit : ℕ, ∀ y : ℝ,
                        (y = blockExponent stage ∨ y = blockExponent stage+2*par.β) →
                        (a ≤ transit + spatialLoss stage ∨ (transit = 0 ∧ y = x)) →
                        let chartFee := returnedVelocityChartPrice
                          (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside a) a
                        let tariff := registeredReturnTariff a (signal (a+1)) value (Kright/α)
                        let rawCost := registeredPrimaryWidthRate
                          (primaryGridCountRate n (physicalMaterialOverlap (n:=n) M (↥data.indices)*count₀*(slots stage)) 2 2)
                          (reply.mass*reply.intensity) tariff.toNNReal value.toNNReal chartFee a transit
                        ∀ o : ↥data.indices, ∀ z ∈ site.obs o,
                          let v : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                          observed.observedVelocityWindow U o a v rawCost (par.β+par.η) 0 z) ∧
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
                        (let mirror := registeredMirrorWeight U
                         ∃ key : Fin mirror.weight.count → Fin U.weight.count,
                           let twinPhase := chargedPhaseRegister (site:=site) (src ∘ key) other
                           let twinWave := chargedWaveRegister mirror.weight.count d₀ later
                           let twinSite := site.withMaterialPhases twinPhase twinWave
                           (∀ a : Fin mirror.weight.count,
                             twinPhase (Sum.inl a.val) = phase (Sum.inl (key a).val) ∧
                             twinWave (Sum.inl a.val) = wave (Sum.inl (key a).val)) ∧
                           ∃ P : MixedPrimaryCover twinSite mirror,
                             E₀.ChargedBufferedLayout R P (src ∘ key) (geo ∘ key) (groups ∘ key) ∧
                             (∀ a, P.body a ⊆ Metric.closedBall (geo (key a)).2.1
                               (Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/site.amplitude^par.β)))) ∧
                             P.countRate = cost.primaryCount.coefficient ∧
                             (P.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(par.β+par.η) ∧
                             (∀ j : Fin 3, ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
                               ∀ o z, z ∈ site.obs o →
                               let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr
                                 (Real.rpow_pos_of_pos site.positive _)⟩
                               twinSite.observedVelocityWindow mirror o (quarticFeedbackSourceOrder grade depth j) w
                                 cost.primary (par.β+par.η) 0 z) ∧
                             RegisteredMirrorFirst (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis
                               site twinPhase twinWave stage grade rates cost U) ∧
                        RegisteredStrainDecision (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis
                          site stage grade rates cost U ∧
                        RegisteredTiltFirst (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis
                          site stage grade rates cost U ∧
                        (∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
                         let mirror := registeredTiltWeight U a b
                         ∃ key : Fin mirror.weight.count → Fin U.weight.count,
                           key = registeredTiltKey U a b ∧
                           let twinPhase := chargedPhaseRegister (site:=site) (src ∘ key) other
                           let twinWave := chargedWaveRegister mirror.weight.count d₀ later
                           let twinSite := site.withMaterialPhases twinPhase twinWave
                           (∀ a : Fin mirror.weight.count,
                             twinPhase (Sum.inl a.val) = phase (Sum.inl (key a).val) ∧
                             twinWave (Sum.inl a.val) = wave (Sum.inl (key a).val)) ∧
                           ∃ P : MixedPrimaryCover twinSite mirror,
                             E₀.ChargedBufferedLayout R P (src ∘ key) (geo ∘ key) (groups ∘ key) ∧
                             (∀ a, P.body a ⊆ Metric.closedBall (geo (key a)).2.1
                               (Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/site.amplitude^par.β)))) ∧
                             P.countRate = cost.primaryCount.coefficient ∧
                             (P.loss:ℝ) = (cost.primaryCount.loss:ℝ)*(par.β+par.η) ∧
                             (∀ j : Fin 3, ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
                               ∀ o z, z ∈ site.obs o →
                               let w : Pos := ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr
                                 (Real.rpow_pos_of_pos site.positive _)⟩
                               twinSite.observedVelocityWindow mirror o (quarticFeedbackSourceOrder grade depth j) w
                                 cost.primary (par.β+par.η) 0 z) ∧
                             (∀ o z, z ∈ site.obs o →
                               twinSite.observedVelocityWindow mirror o (quarticFeedbackOrder grade depth) baseWidth
                                 (registeredSplitHalf cost.primary) (par.β+par.η) 0 z) ∧
                             (∀ direction : Fin mirror.weight.count → M → ℝ,
                               (∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (direction j)) →
                               ∃ rad : ℝ, 0 < rad ∧ ∀ t : ℝ, |t| ≤ rad →
                                 let perturbed := registeredSplitPhase twinPhase direction t
                                 let live := site.withMaterialPhases perturbed twinWave
                                 ∀ o : (↥data.indices), ∀ z ∈ site.obs o,
                                   ∀ m ≤ quarticFeedbackOrder grade depth, ∀ w : Pos, (w:ℝ) ≤ baseWidth →
                                     live.observedVelocityWindow mirror o m w cost.primary (par.β+par.η) 0 z) ∧
                             RegisteredTiltSplit site U a b src other later d₀ (quarticFeedbackOrder grade depth)
                               baseWidth cost.primary (par.β+par.η) ∧
                             E₀.RegisteredSplitInstallation R mirror (src ∘ key) (geo ∘ key) (groups ∘ key)
                               other later d₀ (quarticFeedbackOrder grade depth) baseWidth
                               cost.primary (par.β+par.η) P) ∧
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
                          (fineErr stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage) = (⟨1,one_pos⟩ : Pos) →
                            let G := RegisteredGridSpectrum.on_rooms observed U U U 0 cover.hasLetterOrder
                              (by simp) (by simp) origin part inside
                            let order₁ := quarticFeedbackBase grade depth 0+3
                            let L₀ := 2*depth+1
                            let positionPrice := finePosition stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage)
                            let C₀ := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
                            let count := h₀^(-(4*C₀*(par.β+par.η)))
                            let index := fun i : ↥E₀.labels => (Fintype.equivFin (E₀.chargedGridIndex R i step)).symm
                            let Node := Σ i : ↥E₀.labels, E₀.chargedGridIndex R i step × Fin (slots stage)
                            let number : Node ≃ Fin U.weight.count :=
                              registered_actual_ticket (fun i => E₀.chargedGridIndex R i step) (slots stage)
                            let Used := registeredFineSlotsUsed (site:=site) (phase:=phase) (wave:=wave) G
                            let live := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
                                (θ : (R i.val).packet.commonBody) (q : (↥cuts)) =>
                              ∃ j : Fin (slots stage), (atoms i l).point j = θ ∧
                                ∃ p : Used, p.val.1 = q ∧ p.val.2 = number ⟨i,index i l,j⟩
                            let visitOrder : ℕ → ℕ :=
                              let ids₀ := (exists_physical_double_rows_uniform_rectangle
                                (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
                              let grid := registeredFineSlots ids₀
                              let moments := registeredFineMoments par
                              fun p => registeredPrimaryOrder grid (registeredPrimarySectionSlots grid) moments order₁ (L₀+1-p)
                            let visitBill : Fin (L₀+1) → ℝ :=
                              let ids₀ := (exists_physical_double_rows_uniform_rectangle
                                (n:=n) (M:=M) (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
                              let rect := registeredPrimaryRectangles (registeredFineSlots ids₀) (registeredFineMoments par) order₁ (L₀+1)
                              let initial := ∑ q ∈ rect 0, registeredVacuumPrice n quote.«λ» value q.1 q.2
                              let vals := registeredFineValues (fineFee stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage)) site.amplitude par.η (7*(blockExponent stage/5120)) initial
                              let d₁ := registeredPrimaryWidth d₀
                              fun p => fineProfile stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage) p*site.amplitude^(-par.η)*((d₁:ℝ)^3*vals p.val)
                            let receipt := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step)))
                                (θ : (R i.val).packet.commonBody)
                                (raw₀ : GlobalSamplingPrimary (R i.val).packet.commonBody n M) =>
                              let F := raw₀.realPosition θ
                              let H := raw₀.imagPosition θ
                              let D := {q : (↥cuts) // live i l θ q}
                              let loc := index i l
                              let a := loc.1
                              let c := physicalLatticeSite (step:ℝ) loc.2.val
                              let P := (R i.val).packet
                              let field := P.original a
                              let ξ := field.frequency (c,field.offset c+P.samplingRadius • (P.key a θ).val)
                              let chartIdx := own i.val
                              let ob := site.chart chartIdx
                              let clock := registeredPrimaryWidth d₀
                              let carrier := materialIntegerPhase (Finsupp.single () (2:ℤ))
                                (fun _ : Unit => fun x => ξ (x-c)) (fun _ : Unit => (clock:ℝ)^2)
                              ∃ (guard : D → Set X) (U V : D → M → (CriticalEmbedding.E (criticalDim n))),
                                F = ∑ q, U q ∧ H = ∑ q, V q ∧
                                (R i.val).RegisteredActualVisitFiber a θ c d₀ L₀ visitOrder visitBill
                                  positionPrice (flightGate stage) (registeredFineNeed (M:=M) par+1)
                                  (α^2) (max weightL 1) value Ksupport (rowCost stage+1)
                                  (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))
                                  (min (registeredClosedMultiplicity n (Fintype.card (↥data.indices))) count)
                                  guard U V F H ∧
                                (∀ j, (atoms i l).point j = θ →
                                  let sources := fun q : D =>
                                    let b := G.origin q.val
                                    let mask := physicalGridMask site.atlas site.center site.scale o baseWidth b (idx q.val)
                                    ob.target.indicator (mask ∘ (ob.symm : X → M))
                                  E₀.RegisteredVisitFiber R order (p stage) scalar step atoms par band prim
                                    i l j L₀ order₁ positionPrice visitBill
                                    (min (registeredClosedMultiplicity n (Fintype.card (↥data.indices))) count)
                                    raw₀ sources guard U V) ∧
                                ∀ q : D,
                                  let b := G.origin q.val
                                  let mask := physicalGridMask site.atlas site.center site.scale o baseWidth b (idx q.val)
                                  let source := ob.target.indicator (mask ∘ (ob.symm : X → M))
                                  (tsupport (G.partition q.val)).Nonempty ∧
                                  RegisteredFineContribution site chartIdx b
                                    (nativeGridCenter (o b) baseWidth (idx q.val)) (materialGridRadius n baseWidth)
                                    order₁ (⟨1,one_pos⟩ : Pos) count d₀ c ξ (guard q) (U q) (V q) ∧
                                  (R i.val).RegisteredFineVisits a θ c d₀ L₀ source (guard q) (U q) (V q) ∧
                                  (R i.val).RegisteredBilledVisits a θ c d₀ L₀ source (guard q) (U q) (V q)
                                    visitOrder visitBill order₁ positionPrice ∧
                                  (R i.val).RetainedBilledVisits a θ c d₀ L₀ source (guard q) (U q) (V q)
                                    visitOrder visitBill order₁ positionPrice stage (flightGate stage) ∧
                                  (R i.val).RegisteredActualRetainedPrices a θ c d₀ L₀ source (guard q)
                                    (U q) (V q) visitOrder visitBill order₁ positionPrice stage (flightGate stage)
                                    (registeredFineNeed (M:=M) par+1) (α^2) (max weightL 1) value Ksupport
                                    (rowCost stage+1)
                                    (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage)) ∧
                                  (∀ j, (atoms i l).point j = θ →
                                    E₀.RegisteredTangentialComparison R order (p stage) scalar step atoms par band prim
                                      i l j source (U q) (V q) ∧
                                    E₀.RegisteredVisitSymbol R order (p stage) scalar step atoms par band prim
                                      i l j L₀ order₁ positionPrice source (U q) (V q) visitBill) ∧
                                  guard q ⊆ Metric.closedBall (R i.val).center (E₀.width i.val) ∧
                                  RegisteredFineSharpClock ob (order₁+registeredFineMoments par) clock carrier (U q) (V q) (guard q) (positionPrice*h₀^(-par.η))
                            let centre := fun i l => physicalLatticeSite (step:ℝ) (index i l).2.val
                            let jac := ((step:ℝ)/(d₀:ℝ))^n
                            let strength := fun (i : ↥E₀.labels) l => ((R i.val).packet.density (index i l).1:ℝ) *
                              max 0 (E₀.actualStrength R order (p stage) scalar i (index i l).1 d₀ (centre i l))
                            ((registeredPrimaryWidth d₀:ℝ)*visitBill 0 +
                              (∑ p : Fin (L₀+1) with 0 < p.val, visitBill p) ≤
                              (registeredPrimaryWidth d₀:ℝ)^3*site.amplitude^(blockExponent stage/1024)) ∧
                            ∃ raw : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
                                GlobalSamplingPrimary ((R i.val).packet.commonBody) n M,
                              (∀ i l, ∀ θ ∈ range (atoms i l).point,
                                receipt i l θ (raw i l)) ∧
                              let nextGrid := fun i l => (raw i l).reweight (fun _ => jac*strength i l)
                              let frozen := fun i => E₀.chargedGridPrimary R order (p stage) scalar par band i d₀ step
                              let placedGrid := fun j : E₀.registeredSheetIndex R step =>
                                (atoms j.1 j.2).positions (nextGrid j.1 j.2)
                              let D := fun (j : E₀.registeredSheetIndex R step) (o : (↥data.indices)) =>
                                (atoms j.1 j.2).diagonal (frozen j.1 j.2) (site.chart o) -
                                  (atoms j.1 j.2).diagonal (nextGrid j.1 j.2) (site.chart o)
                              let seen := fun j => ⋃ a, (tsupport ((placedGrid j).realPosition a) ∪ tsupport ((placedGrid j).imagPosition a))
                              let Live := fun j => {b | E₀.registeredFeedbackLive R step d₀ par.β b j} ∪ seen j
                              ((∀ j, IsClosed (Live j)) ∧
                               (∀ j o z, z ∈ (site.chart o).target → (site.chart o).symm z ∉ Live j → D j o z = 0) ∧
                               (∀ size : ℕ, (∀ i : ↥E₀.labels, (R i.val).packet.count ≤ size) →
                                 ∀ b : M, ((Finset.univ.filter (fun j => b ∈ Live j)).card:ℝ) ≤
                                   (registeredReturnCount n M (↥data.indices) size:ℝ)*(9^n*h₀^(-(blockExponent stage/1024)))) ∧
                               ∀ (m : ℕ) (fee₀ : ℝ),
                                 E₀.RegisteredMeasuredColumnsOn R order step d₀ par.β atoms frozen nextGrid Live m fee₀ ↔
                                 ∀ j (i : ↥E₀.labels), registeredWindowCost m d₀ (E₀.equation R i).domain
                                   (fun z => integerFeedbackStressRead (E₀.equation R i).stress (D j (own i.val) z)) ≤
                                     (d₀:ℝ)^2*(fee₀/(h₀^par.β)^2)) ∧
                              (∀ a transit : ℕ, ∀ y : ℝ,
                                (y = blockExponent stage ∨ y = blockExponent stage+2*par.β) →
                                (a ≤ transit + spatialLoss stage ∨ (transit = 0 ∧ y = x)) →
                                let chartFee := returnedVelocityChartPrice
                                  (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside a) a
                                let tariff := registeredReturnTariff a (signal (a+1)) value (Kright/α)
                                let rawCost := registeredPrimaryWidthRate
                                  (primaryGridCountRate n (physicalMaterialOverlap (n:=n) M (↥data.indices)*count₀*(slots stage)) 2 2)
                                  (reply.mass*reply.intensity) tariff.toNNReal value.toNNReal chartFee a transit
                                let w : Pos := ⟨Real.sqrt (site.amplitude^y),
                                  Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                                ∀ i : ↥E₀.labels,
                                  E₀.RegisteredRawShiftPurchase R order step d₀ atoms prim nextGrid u i
                                    phase wave a w rawCost (par.β+par.η)) ∧
                              E₀.RegisteredTrialOutcome (codim:=criticalDim n-n) R dual basis order step atoms
                                (p stage) (q stage) scalar par nextGrid (N stage) picked.total grade rates cost phase wave ∧
                              E₀.RegisteredTrialComparison (codim:=criticalDim n-n) R dual basis order step atoms
                                (p stage) (q stage) scalar par nextGrid prim u (N stage) picked.total grade rates cost phase wave ∧
                              (∀ shape : ∀ i : ↥E₀.labels,
                                  Fin (Fintype.card (E₀.chargedGridIndex R i step)) → (R i.val).packet.commonBody → ℝ,
                                (∀ i l θ, 0 ≤ shape i l θ ∧ shape i l θ ≤ 1) →
                                let weighted := fun i l => (nextGrid i l).reweight (shape i l)
                                E₀.RegisteredPointComparison (codim:=criticalDim n-n) R dual basis order step atoms
                                  (p stage) (q stage) scalar par weighted prim u (N stage) picked.total grade rates cost phase wave) ∧
                              E₀.RegisteredCommonOutcome (codim:=criticalDim n-n) R dual basis order step atoms
                                (p stage) (q stage) scalar par nextGrid prim u (N stage) picked.total grade rates cost phase wave ∧
                              E₀.RegisteredAngularOutcome (codim:=criticalDim n-n) R dual basis order step atoms prim
                                (p stage) (q stage) scalar par u (N stage) (registeredNodeSignalPrice site quote.«λ» value rp)
                                value (rightFee stage (integralPrice stage)/α) M₀ picked.entry picked.total grade rates cost
                                phase wave nextGrid ∧
                              ∀ gain : E₀.registeredSheetIndex R step → ℝ, (∀ i, gain i ≤ 2) →
                              let base := nextGrid
                              let revised := fun i l => (base i l).reweight (fun _ => gain ⟨i,l⟩)
                              let elected : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
                                ⟨originalSiteLatticeWeight atoms revised (fun _ => (d₀:ℝ)^2),sampledPrimaryLabel⟩
                              let F : Fin U.weight.count → M → (CriticalEmbedding.E (criticalDim n)) := elected.weight.realField
                              let H : Fin U.weight.count → M → (CriticalEmbedding.E (criticalDim n)) := elected.weight.imagField
                              let layout₁ := Σ a : (Σ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step))),
                                Fin 1 × Fin (atoms a.1 a.2).count
                              let enum : Fin U.weight.count ≃ layout₁ := (Fintype.equivFin layout₁).symm
                              let source := fun s => own (enum s).1.1.val
                              let mag := fun s =>
                                let i := (enum s).1.1
                                let l := (enum s).1.2
                                let j := (enum s).2.2
                                Real.sqrt (gain ⟨i,l⟩)*(Real.sqrt jac*Real.sqrt ((atoms i l).weight j * strength i l))
                              let full := order₁+registeredFineMoments par
                              let price := |positionPrice|*h₀^(-par.η)
                              let B := registeredClosedMultiplicity n (Fintype.card (↥data.indices))
                              ((∀ s,
                                let i := (enum s).1.1
                                let l := (enum s).1.2
                                let θ := (atoms i l).point (enum s).2.2
                                (0 ≤ mag s ∧ mag s ≤ h₀^((n:ℝ)*par.β/2)*((massCap*reply.intensity:ℝ≥0):ℝ) ∧
                                  mag s ≤ ((massCap*reply.intensity:ℝ≥0):ℝ)) ∧
                                F s = mag s • (raw i l).realPosition θ ∧ H s = mag s • (raw i l).imagPosition θ) ∧
                              (∀ s, ContMDiff IM 𝓘(ℝ,(CriticalEmbedding.E (criticalDim n))) ∞ (H s) ∧
                                RegisteredFineWeightedSlot site (F s) (H s) order₁ (⟨1,one_pos⟩ : Pos) count (mag s)) ∧
                              (∀ s, |mag s|*B*(((slots stage):ℝ)*B*8*(cost.primaryCount.coefficient:ℝ)*h₀^(-(C₀*(par.β+par.η)))) ≤ count) ∧
                              (∀ s, ∀ x ∈ tsupport (F s) ∪ tsupport (H s), Nonempty Used) ∧
                              let bill := ((massCap*reply.intensity:ℝ≥0):ℝ)*(B*price)
                              registeredFineReplace U Finset.univ F H elected.weight.realSmooth = elected ∧
                              RegisteredFineReplacementRows site phase wave U source F H elected.weight.realSmooth full d₀ bill ∧
                              (∀ x : M, ((registeredFineReplaceActive Finset.univ F H x).card:ℝ) ≤
                                ((slots stage):ℝ)*B*8*(cost.primaryCount.coefficient:ℝ)*h₀^(-(C₀*(par.β+par.η)))) ∧
                              (∀ m : ℕ, m+3 ≤ order₁ → RegisteredFineJointAt site (∑ s, F s) (∑ s, H s) (m+2) (⟨1,one_pos⟩ : Pos)) ∧
                              (∃ P : PrimaryFeedbackComponents observed grade 1 1, P.selected = elected ∧
                                ∀ chartIdx, P.data.carrier chartIdx = (registeredPrimaryCarrierTable observed P.selected chartIdx).phase) ∧
                              ∀ j : Fin 3,
                              let k := quarticFeedbackSourceOrder grade depth j
                              ∀ y : ℝ, y = blockExponent stage ∨ y = blockExponent stage+2*par.β →
                              let width₁ : Pos := ⟨Real.sqrt (h₀^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                              ∀ chartIdx : (↥data.indices), ∀ z ∈ site.obs chartIdx,
                              let active := registeredFineReplaceActive Finset.univ F H ((site.chart chartIdx).symm z)
                              let charge := (active.card:ℝ)*registeredFineObserverFee site k d₀ width₁ bill
                              cost.primary.Pays h₀ site.δ (par.β+par.η) 0 charge ∧
                                observed.observedVelocityWindow elected chartIdx k width₁ cost.primary (par.β+par.η) 0 z) ∧
                              (∀ s : Fin U.weight.count,
                                let chartIdx := own (groups s).val
                                let tab := WeightCarrierTable.integer elected.weight elected.label
                                  (observed.phase chartIdx) (observed.wavelength chartIdx)
                                let fullClock := fun z => fullIntegerVelocityOperators tab (site.chart chartIdx) z (some s)
                                (R (groups s).val).RegisteredActualVisitSlot (src s).center d₀ L₀ visitOrder visitBill
                                  positionPrice (flightGate stage) (registeredFineNeed (M:=M) par+1)
                                  (α^2) (max weightL 1) value Ksupport (rowCost stage+1)
                                  (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))
                                  (min B count) (mag s) fullClock) ∧
                              ∃ coverR : MixedPrimaryCover observed elected,
                                coverR.source = source ∧ coverR.countRate = cover.countRate ∧
                                coverR.loss = cover.loss ∧
                                (∀ s, (observed.chart (source s)).symm '' coverR.body s =
                                  tsupport (F s) ∪ tsupport (H s)) ∧
                                ChargedPhaseLayout coverR src geo ∧
                                (∀ S : Set M, elected.occupiedLetters S ⊆
                                  U.occupiedLetters (returnSourceRegion room window S)) ∧
                                (∀ (V Z : MixedPhysicalWeight (ℕ⊕ℕ) n M) (i : Fin 3)
                                  (two : 1 ≤ i.val → V.hasLetterOrder 2)
                                  (three : 2 ≤ i.val → Z.hasLetterOrder 3),
                                let Gnew := RegisteredGridSpectrum.on_rooms observed elected V Z i
                                  coverR.hasLetterOrder two three origin part inside
                                (∀ x, (Gnew.partition.fintsupport x).card ≤ Fintype.card (↥data.indices) * 2^n) ∧
                                (∀ c, Gnew.body c = physicalGridSourceBody site.atlas site.center site.scale
                                  o baseWidth (Gnew.origin c) (idx c)) ∧
                                (∀ c, (Gnew.partition c : M → ℝ) = physicalGridMask site.atlas site.center site.scale
                                  o baseWidth (Gnew.origin c) (idx c)) ∧
                                (∀ c, Gnew.palette c = occupiedFeedbackPalette elected V Z i (room c)) ∧
                                (∀ (v : Fin Gnew.count → ℝ) (mean : QuarticMeanField n M)
                                    (modes : Fin Gnew.count → QuarticModeField n M),
                                  (∀ a, (mixedGridLabel Gnew.labels a).support.card ≤ 1 →
                                    let c := mixedGridCell Gnew.labels a
                                    RegisteredCutoffMode (observed.chart (origin c))
                                      (nativeGridCenter (o (origin c)) baseWidth (idx c))
                                      (materialGridRadius n baseWidth) (modes a)) →
                                  (∀ a, 2 ≤ (mixedGridLabel Gnew.labels a).support.card →
                                    tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆
                                      room (mixedGridCell Gnew.labels a)) →
                                  let out : MixedPhysicalWeight (ℕ⊕ℕ) n M :=
                                    ⟨QuarticWeight.fromComponents v mean modes,mixedGridLabel Gnew.labels⟩
                                  out.hasLetterOrder (i.val+2) ∧ out.carriedByRooms window
                                    (fun c => occupiedFeedbackPalette elected V Z i (room c))) ∧
                                ((1 ≤ i.val → V.carriedByRooms window (fun c => elected.occupiedLetters (room c))) →
                                (2 ≤ i.val → Z.carriedByRooms window
                                  (fun c => elected.occupiedLetters (room c) ∪ V.occupiedLetters (room c))) →
                                RegisteredGridSpectrum.roomPaletteBound site phase wave Gnew coverR ∧
                                (∀ a : Fin Gnew.count,
                                  let c := mixedGridCell Gnew.labels a
                                  let m := mixedGridLabel Gnew.labels a
                                  let largeOrigins := fun _ : (↥data.indices) =>
                                    nativeGridCenter (o (origin c)) baseWidth (idx c)
                                  let zero := fun _ : Fin n => (0:ℤ)
                                  nativeGridCenter (largeOrigins (origin c)) b zero =
                                    nativeGridCenter (o (origin c)) baseWidth (idx c) ∧
                                  (physicalGridSourceBody site.atlas site.center site.scale
                                    largeOrigins b (origin c) zero).Nonempty ∧
                                  m ∈ integerPrimaryWords
                                    (fourierCellPrimaryPalette observed U cover (origin c)
                                      (nativeGridPaletteWindow observed largeOrigins b (origin c) zero)) (i.val+2) ∧
                                  ∀ slot : Fin U.weight.count, Sum.inl slot.val ∈ m.support →
                                    (∃ z ∈ nativeGridPaletteWindow observed largeOrigins b (origin c) zero,
                                      (observed.chart (origin c)).symm z ∈
                                        (observed.chart (cover.source slot)).symm '' cover.body slot) ∧
                                    ∀ z ∈ Metric.closedBall
                                        (nativeGridCenter (o (origin c)) baseWidth (idx c)) (materialGridRadius n baseWidth),
                                      ChargedLatticeLetterAt site (own (groups slot).val)
                                        (R (groups slot).val).center (src slot).center (w:ℝ)
                                        (A*((2*(n+1:ℝ))*(b:ℝ)))
                                        (Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/site.amplitude^par.β)))
                                        ((site.chart (origin c)).symm z)) ∧
                                ∀ N : ℕ, ∃ θ : (↥cuts) → M → ℝ,
                                  (∀ c, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (θ c) ∧
                                    ∀ x ∈ tsupport (physicalGridMask site.atlas site.center site.scale
                                        o baseWidth (origin c) (idx c)), θ c =ᶠ[𝓝 x] fun _ => 1) ∧
                                  ∀ a : Fin Gnew.count,
                                    let c := mixedGridCell Gnew.labels a
                                    let W₀ := (site.chart (origin c)).symm '' Metric.ball
                                      (nativeGridCenter (o (origin c)) baseWidth (idx c))
                                      (materialGridRadius n baseWidth)
                                    let mask₀ := physicalGridMask site.atlas site.center site.scale
                                      o baseWidth (origin c) (idx c)
                                    ∀ slot : Fin U.weight.count,
                                      Sum.inl slot.val ∈ (mixedGridLabel Gnew.labels a).support →
                                      RegisteredActualOwnerPrice site N baseWidth W₀ mask₀ (θ c)
                                        (own (groups slot).val) ∧
                                      ∃ anchor ∈ tsupport mask₀,
                                        RegisteredActualProjectionWindow site par w (own (groups slot).val)
                                          (R (groups slot).val).center (E₀.width (groups slot).val)
                                          (R (groups slot).val).packet.window W₀ mask₀ anchor ∧
                                        RegisteredActualSlotMomentBound site par A x (src slot).center
                                          (site.chart (own (groups slot).val) anchor) ∧
                                        RegisteredActualNestedGates site par N (own (groups slot).val)
                                          mask₀ (θ c) anchor ∧
                                        RegisteredActualDoubleRowPrices site phase wave elected par
                                          (quarticFeedbackSourceOrder grade depth 0) N slot (own (groups slot).val)
                                          mask₀ anchor cost.primary ∧
                                        RegisteredActualDoubleOffsetPrices site phase wave elected par
                                          (quarticFeedbackSourceOrder grade depth 0) N slot (own (groups slot).val)
                                          mask₀ anchor cost.primary (src slot).center d₀ ∧
                                        RegisteredActualDoubleOffsetPrices site phase wave elected par
                                          (quarticFeedbackSourceOrder grade depth 0) N slot (own (groups slot).val)
                                          mask₀ anchor cost.primary (src slot).center (registeredPrimaryWidth d₀) ∧
                                        RegisteredActualDoubleUnitOffsetPrices site phase wave elected par
                                          (quarticFeedbackSourceOrder grade depth 0) N slot (own (groups slot).val)
                                          mask₀ anchor cost.primary (src slot).center d₀ 1 ∧
                                        RegisteredActualDoubleUnitOffsetPrices site phase wave elected par
                                          (quarticFeedbackSourceOrder grade depth 0) N slot (own (groups slot).val)
                                          mask₀ anchor cost.primary (src slot).center (registeredPrimaryWidth d₀) 2 ∧
                                        RegisteredActualDoubleKernelSource site (own (groups slot).val)
                                          (R (groups slot).val).packet elected src other wave slot mask₀
                                          (src slot).center d₀ ∧
                                        RegisteredActualProjectionPrices site par (R (groups slot).val).packet
                                          (quarticFeedbackSourceOrder grade depth 0) (rowCost stage+1)
                                          (registeredMaterialInversePrice n (material stage)
                                            (rowCost stage) (inverseCost stage)) anchor ∧
                                        RegisteredActualPricedKernelSource site par (own (groups slot).val)
                                          (R (groups slot).val).packet elected src other wave slot mask₀ anchor cost.primary
                                          (quarticFeedbackSourceOrder grade depth 0) N
                                          (quarticFeedbackSourceOrder grade depth 0) (rowCost stage+1)
                                          (registeredMaterialInversePrice n (material stage)
                                            (rowCost stage) (inverseCost stage)) (src slot).center d₀ 1 ∧
                                        RegisteredActualFullKernelPrice site par (own (groups slot).val)
                                          (R (groups slot).val).packet elected src other wave slot mask₀ anchor
                                          (((massCap*reply.intensity:ℝ≥0):ℝ)*(B*price)) (full-1) N
                                          (rowCost stage+1) (registeredMaterialInversePrice n (material stage)
                                            (rowCost stage) (inverseCost stage)) (src slot).center d₀ ∧
                                        (R (groups slot).val).RegisteredActualProjectedVisits par elected src other wave
                                          slot mask₀ anchor (src slot).center d₀ L₀ visitOrder visitBill positionPrice
                                          (flightGate stage) (registeredFineNeed (M:=M) par+1)
                                          (α^2) (max weightL 1) value Ksupport (rowCost stage+1)
                                          (registeredMaterialInversePrice n (material stage)
                                            (rowCost stage) (inverseCost stage)) (min B count) (mag slot) N ∧
                                        ∃ upper : 0 ≤ value,
                                        ∃ j : Fin (R (groups slot).val).packet.count,
                                        ∃ mark : (R (groups slot).val).packet.commonBody,
                                        ∃ centerIn : (src slot).center ∈ (R (groups slot).val).packet.window,
                                          j = (number.symm slot).2.1.1 ∧
                                          mark = radialMomentCommonRead (R (groups slot).val).packet.sheet
                                            (R (groups slot).val).packet.arity (arity (groups slot))
                                            (selected (groups slot)) (draw ⟨0,number.symm slot⟩) ∧
                                          (src slot).frequency =
                                            ((R (groups slot).val).packet.original j).frequency
                                              ((src slot).center,
                                                ((R (groups slot).val).packet.original j).offset (src slot).center+
                                                  (R (groups slot).val).packet.samplingRadius •
                                                    ((R (groups slot).val).packet.key j mark).val) ∧
                                          EqOn (materialIntegerPhase (Finsupp.single (Sum.inl slot.val : ℕ⊕ℕ) (2:ℤ))
                                            (observed.phase (own (groups slot).val))
                                            (observed.wavelength (own (groups slot).val)))
                                            (materialIntegerPhase (Finsupp.single () (2:ℤ))
                                              (fun _ : Unit => fun z =>
                                                ((R (groups slot).val).packet.original j).frequency
                                                  ((src slot).center,
                                                    ((R (groups slot).val).packet.original j).offset (src slot).center+
                                                      (R (groups slot).val).packet.samplingRadius •
                                                        ((R (groups slot).val).packet.key j mark).val)
                                                  (z-(src slot).center))
                                              (fun _ : Unit => (d₀:ℝ)^2)) (src slot).body ∧
                                          RegisteredActualForcedKernelSource site par (own (groups slot).val)
                                            (R (groups slot).val).packet elected src other wave slot mask₀ anchor cost.primary
                                            (quarticFeedbackSourceOrder grade depth 0) N
                                            (quarticFeedbackSourceOrder grade depth 0) (rowCost stage+1)
                                            (registeredMaterialInversePrice n (material stage)
                                              (rowCost stage) (inverseCost stage)) (src slot).center d₀ 1
                                            quote.«λ» value (site.amplitude^par.η) rp upper j centerIn
                                            ((R (groups slot).val).packet.key j mark)
                                            ((site.chart (own (groups slot).val)).target.indicator
                                              ((θ c) ∘ ((site.chart (own (groups slot).val)).symm : X → M))) ∧
                                          RegisteredActualIteratedKernelSource site par (own (groups slot).val)
                                            (R (groups slot).val).packet elected src other wave slot mask₀ (θ c)
                                            anchor cost.primary (quarticFeedbackSourceOrder grade depth 0) N
                                            (quarticFeedbackSourceOrder grade depth 0) (rowCost stage+1)
                                            (registeredMaterialInversePrice n (material stage)
                                              (rowCost stage) (inverseCost stage)) (src slot).center d₀ 1
                                            quote.«λ» value (site.amplitude^par.η) rp upper j centerIn
                                            ((R (groups slot).val).packet.key j mark) ∧
                                          RegisteredActualFullForcedKernelSource site par (own (groups slot).val)
                                            (R (groups slot).val).packet elected src other wave slot mask₀ anchor
                                            cost.primary (quarticFeedbackSourceOrder grade depth 0) N
                                            (quarticFeedbackSourceOrder grade depth 0) (rowCost stage+1)
                                            (registeredMaterialInversePrice n (material stage)
                                              (rowCost stage) (inverseCost stage)) (src slot).center d₀ 1
                                            quote.«λ» value (site.amplitude^par.η) rp upper j centerIn
                                            ((R (groups slot).val).packet.key j mark)
                                            ((site.chart (own (groups slot).val)).target.indicator
                                              ((θ c) ∘ ((site.chart (own (groups slot).val)).symm : X → M)))
                                            (((massCap*reply.intensity:ℝ≥0):ℝ)*(B*price)) (full-1) ∧
                                          RegisteredActualInitialKernelSource site par (own (groups slot).val)
                                            (R (groups slot).val).packet elected src other wave slot mask₀ (θ c) anchor
                                            cost.primary (quarticFeedbackSourceOrder grade depth 0) N
                                            (quarticFeedbackSourceOrder grade depth 0) (rowCost stage+1)
                                            (registeredMaterialInversePrice n (material stage)
                                              (rowCost stage) (inverseCost stage)) (src slot).center d₀ 1
                                            quote.«λ» value (site.amplitude^par.η) rp upper j centerIn
                                            ((R (groups slot).val).packet.key j mark)
                                            (((massCap*reply.intensity:ℝ≥0):ℝ)*(B*price)) A
                                            (((massCap*reply.intensity:ℝ≥0):ℝ)*(B*|positionPrice|))
                                            order₁ L₀ d power (q stage) (material stage) (degrees stage) ∧
                                          (R (groups slot).val).RegisteredActualInitialVisits par elected
                                            src other wave slot mask₀ (θ c) anchor cost.primary
                                            (quarticFeedbackSourceOrder grade depth 0) N
                                            (quarticFeedbackSourceOrder grade depth 0) (rowCost stage+1)
                                            (registeredMaterialInversePrice n (material stage)
                                              (rowCost stage) (inverseCost stage)) (src slot).center d₀ 1
                                            quote.«λ» value (site.amplitude^par.η) rp upper j centerIn
                                            ((R (groups slot).val).packet.key j mark)
                                            (((massCap*reply.intensity:ℝ≥0):ℝ)*(B*price)) A
                                            (((massCap*reply.intensity:ℝ≥0):ℝ)*(B*|positionPrice|))
                                            order₁ L₀ d power (q stage) (material stage) (degrees stage)
                                            visitOrder visitBill positionPrice (flightGate stage)
                                            (registeredFineNeed (M:=M) par+1) (α^2) (max weightL 1)
                                            Ksupport (min B count) (mag slot) ∧
                                          ∀ sh : book.originalOuterShell,
                                            MaterialHaarRoom.RegisteredActualProfilePrices
                                              (R (groups slot).val).packet j (src slot).center centerIn
                                              ((R (groups slot).val).packet.key j mark)
                                              ((R (groups slot).val).packet.registered_visit_basis
                                                (src slot).center centerIn).toBasis
                                              (site.amplitude^par.η)
                                              (exists_physical_double_rows_uniform_rectangle
                                                (n:=n) (M:=M) (Vg:=StressCoordinateModel n)
                                                (qFrame:=criticalDim n-n)).choose
                                              (exists_priced_registered_feedback_profiles_uniform
                                                (n:=n) (M:=M) (Vg:=StressCoordinateModel n)
                                                (qFrame:=criticalDim n-n) quote.«λ» value rp upper).choose
                                              site.amplitude par.η (fun m => profileCap sh upper m
                                                (registeredMaterialInversePrice n (material stage)
                                                  (rowCost stage) (inverseCost stage))))) ∧
                                let Gzero := RegisteredGridSpectrum.on_rooms observed elected elected elected
                                  (0 : Fin 3) coverR.hasLetterOrder (by simp) (by simp) origin part inside
                                ∀ a : Fin Gzero.count,
                                  (mixedGridLabel Gzero.labels a).support.card ≤ 1 →
                                  let c := mixedGridCell Gzero.labels a
                                  let m := mixedGridLabel Gzero.labels a
                                  ∃ slot : Fin elected.weight.count,
                                    let l := (Sum.inl slot.val : ℕ⊕ℕ)
                                    let s := Finsupp.single l (2:ℤ)
                                    l ∈ Gzero.palette c ∧ (m = s ∨ m = -s) ∧
                                    (∃ z ∈ Gzero.body c, ∃ u v,
                                      foldedIntegerSource (observed.forcing elected elected elected 0
                                        (Gzero.origin c) u v z) s ≠ 0) ∧
                                    (∀ o : ↥data.indices, ∀ z u v : X,
                                      let slotVelocity := elected.observedSlot (observed.phase o)
                                        (observed.wavelength o) (observed.chart o) z
                                      let f := observed.forcing elected elected elected 0 o u v z
                                      (foldedIntegerSource f s).re =
                                        -registeredActualDoubleCos (slotVelocity u slot) (slotVelocity v slot) ∧
                                      (foldedIntegerSource f s).im =
                                        registeredActualDoubleSin (slotVelocity u slot) (slotVelocity v slot)) ∧
                                    ∀ o : ↥data.indices, ∀ z u v : X, z ∈ (site.chart o).target →
                                      let carrier := materialIntegerPhase s (observed.phase o)
                                        (observed.wavelength o) z
                                      let slotVelocity := elected.observedSlot (observed.phase o)
                                        (observed.wavelength o) (observed.chart o) z
                                      Gzero.entry a o z u v = Gzero.partition c ((site.chart o).symm z) *
                                        (carrier.re * (-registeredActualDoubleCos
                                          (slotVelocity u slot) (slotVelocity v slot)) -
                                        carrier.im * registeredActualDoubleSin
                                          (slotVelocity u slot) (slotVelocity v slot))) ∧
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
                             RegisteredGridSpectrum.roomPaletteBound site phase wave G cover ∧
                             ∀ reserve : Fin 2 → ForcingSeedRate,
                              let book : NativeGridSeedCosts := {cost with mean := reserve}
                              let label := mixedGridLabel G.labels
                              let cell := mixedGridCell G.labels
                              let many := fun a : Fin G.count => 2 ≤ (label a).support.card
                              let ownerAt := fun a => G.origin (cell a)
                              let N := quarticFeedbackSourceOrder grade depth i
                              let rows := if i = 0 then quarticFeedbackBase grade depth 0+3+(depth-520) else N
                              let prices := book.physicalAtlasPrices atlas geometry.window geometry.closed geometry.inside
                                stage grade
                              let amounts := prepaidGridBook (κ:=(ℕ⊕ℕ)) («ι»:=(↥data.indices)) (q:=(criticalDim n-n)) (M:=M) (registeredMaterialTensor n) dual basis
                                grade depth (fun t => (rates t).buffered) prices (nativeGridCountRate (↥data.indices) n)
                              let τ := par.β+par.η
                              let velocity := fun (Y : MixedPhysicalWeight (ℕ⊕ℕ) n M) (rate : ForcingSeedRate) (prior : ℕ) =>
                                ∀ y : ℝ, y = (blockExponent stage) ∨ y = (blockExponent stage)+2*par.β → ∀ o z, z ∈ observed.obs o →
                                  let v : Pos := ⟨Real.sqrt (observed.amplitude^y), Real.sqrt_pos.mpr
                                    (Real.rpow_pos_of_pos observed.positive _)⟩
                                  observed.observedVelocityWindow Y o N v rate τ prior z
                              (1 ≤ i.val → velocity V (amounts.2 1) 1) →
                              (2 ≤ i.val → velocity Z (amounts.2 2) 2) →
                              ∃ shape : (↥cuts) → ((ℕ⊕ℕ) →₀ ℤ) → MixedIntegerWord (ℕ⊕ℕ) (↥data.indices) (StressCoordinateModel n) Model n (criticalDim n-n),
                                let base := mixedGridWord observed G.labels G.origin shape
                                let maskAt := fun (a : Fin G.count) (y : Model) =>
                                  G.partition (cell a) ((observed.chart (ownerAt a)).symm y)
                                (∀ a, many a →
                                  (rates i).buffered.words (registeredMaterialTensor n) dual basis
                                    ({(base a).blank with seed := 1} : MixedIntegerWord (ℕ⊕ℕ) (↥data.indices) (StressCoordinateModel n) Model n (criticalDim n-n))
                                    (observed.chart (ownerAt a)) observed.G observed.slope observed.amplitude rows) ∧
                                (∀ a, many a → (base a).domain ∩ tsupport (maskAt a) ⊆ (base a).outerBody) ∧
                                (∀ a, many a → (base a).samples = G.body (cell a)) ∧
                                (∀ a, many a → G.body (cell a) ⊆ (base a).domain) ∧
                                (∀ a, many a → (observed.chart (ownerAt a)).symm '' (base a).outerBody ⊆ observed.window (ownerAt a)) ∧
                                (∀ a, many a → (base a).exponent = (blockExponent stage) ∨ (base a).exponent = (blockExponent stage)+2*par.β) ∧
                                (∀ a, many a → observed.amplitude^par.detLoss ≤ (prices.det i:ℝ)*(base a).determinant) ∧
                                 ∀ a, many a → ∀ z ∈ (base a).samples ∩ tsupport (maskAt a),
                                   Nonempty (MixedCellPointTables (base a) observed U V Z i N (maskAt a)
                                     (prices.mask i) (amounts.2 0) (amounts.2 1) (amounts.2 2) τ z))) ∧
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

#print axioms RegisteredRadialData.RenewedHermiteGrid

set_option maxHeartbeats 650000000 in
/-- Strengthen the detailed Hermite receipt at its original failure.
The smaller ceiling is requested before the early position prices.
All choices of the subsequent entry request remain available. -/
theorem RegisteredRadialData.renewed_hermite_grid
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    {spatialLoss : ℕ → ℕ} {minimum : Option (ℕ → ℕ)}
    {ids : ℕ → ℕ → Finset (ℕ × ℕ)}
    (actualFields : OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book)
    (paid : data.KeptPaletteRoomObstructionGridWith book true spatialLoss minimum
      (some (fun k par d power a material degree =>
        RegisteredHermiteBudget ids 7
          (quarticFeedbackBase (Checks.outputGrade (blockExponent (k+1))) (nativeGridFeedbackDepth n k) 0+3)
          (2*nativeGridFeedbackDepth n k+1) par d power a material degree)) true true) :
    data.RenewedHermiteGrid book spatialLoss minimum (some (fun k par d power a material degree =>
        RegisteredHermiteBudget ids 7
          (quarticFeedbackBase (Checks.outputGrade (blockExponent (k+1))) (nativeGridFeedbackDepth n k) 0+3)
          (2*nativeGridFeedbackDepth n k+1) par d power a material degree)) := by
  classical
  unfold RegisteredRadialData.KeptPaletteRoomObstructionGridWith at paid
  unfold RegisteredRadialData.RenewedHermiteGrid
  intro atlas chart r tol
  obtain ⟨Kright,kpos,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,δ₀,hδ₀,A,hA,compare,serve⟩ := paid
  have atlasCompare := compare
  refine ⟨Kright,kpos,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,δ₀,hδ₀,A,hA,compare,?_⟩
  intro dual basis early required det
  obtain ⟨d,power,q,trunc,material,budget,select⟩ := serve dual basis early required
  refine ⟨d,power,?_⟩
  intro p N parAt costs
  refine ⟨q,trunc,material,budget,?_⟩
  intro wanted
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,roomsAt⟩ := select
  refine ⟨weightL,α,radius,hL,hα,hr,one,below,?_⟩
  intro room positive within
  obtain ⟨chosen,prices,source,aux,collar,rooms,quote,law,initialFee,highSlow,highOne,calibrated,
    degrees,gap,slots,reserve,speeds,layout,rest⟩:=roomsAt room positive within
  refine ⟨chosen,prices,source,aux,collar,rooms,quote,law,initialFee,highSlow,highOne,calibrated,
    degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  obtain ⟨coord,angular,inventory,bigCoord,bigAngular,large,plans⟩:=rest
  refine ⟨coord,angular,inventory,bigCoord,bigAngular,large,?_⟩
  intro demandFee count₀ M₀ value rp rawBound
  obtain ⟨rightFee,base,gridLimit,nn,higher,ask⟩:=plans
  refine ⟨rightFee,base,gridLimit,nn,higher,?_⟩
  intro table bills cutoff normalFee tags massCap intensity signal tariffAt firstFee pre
  obtain ⟨inverse,kernel,gain,gainNN,purchase⟩ := ask
  refine ⟨inverse,kernel,gain,gainNN,?_⟩
  intro profileBook profileCap flightGate
  obtain ⟨Ksupport,kpSupport,readSupport⟩ := actualFields
  refine ⟨Ksupport,kpSupport,?_⟩
  intro K hK charges requests count quoteAt budgetAt fourthCap
  have dimensionPos : 0 < n := (by decide : 0 < 7).trans_le data.h7
  let liveCap (k : ℕ) : Pos :=
    registeredUnionThreshold (parAt k) (Fintype.card (↥data.indices)) (tags*slots k)
  let primaryCap (k : ℕ) : Pos :=
    registeredActualPrimaryCap (parAt k) (Fintype.card (↥data.indices)) (slots k) d power dimensionPos
  let paletteBox := 4*registeredAtlasMeshPrice atlas geometry
  let paletteCap (k : ℕ) : Pos :=
    registeredActualPaletteCap (parAt k) (Fintype.card (↥data.indices)) (slots k)
      paletteBox d power dimensionPos
  let pairedCap (k : ℕ) : Pos :=
    ⟨min (liveCap k:ℝ) (min (primaryCap k:ℝ) (paletteCap k:ℝ)),
      lt_min (liveCap k).property (lt_min (primaryCap k).property (paletteCap k).property)⟩
  let earlyCap (k : ℕ) (B I s j z : ℝ) : Pos :=
    ⟨min (fourthCap k B I s j z:ℝ) (min (min (1/4) (pairedCap k:ℝ)) (registeredTrialThreshold k:ℝ)),
      lt_min (fourthCap k B I s j z).property (lt_min (lt_min (by norm_num) (pairedCap k).property) (registeredTrialThreshold k).property)⟩
  intro fineErr
  obtain ⟨baseFee,baseProfile,baseNonneg,positions⟩ :=
    purchase K hK charges requests budgetAt earlyCap fineErr
  obtain ⟨basePosition,basePositionNN,entry⟩ := positions
  let visitIds := (exists_physical_double_rows_uniform_rectangle (n:=n) (M:=M)
    (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
  have gaussianNN : 0 ≤ value := by
    have rr : 0 < r := hδ.trans_le small
    have val : 0 < quote.gaussianValue := quote.numbers.2.2.2.2.2.2.2.2.2.1
    dsimp only [value,radialMaterialValueFee]
    positivity
  let flightOffer := fun (k : ℕ) (B I s j z : ℝ) (enabled : flightGate k) =>
    OriginalTerminalTemplates.originalOuterShell.registered_actual_fine_grid_positions
      (parameter:=data.p) (cbk:=book)
      (J:=quarticFeedbackBase (Checks.outputGrade (blockExponent (k+1))) (nativeGridFeedbackDepth n k) 0+3)
      (L₀:=2*nativeGridFeedbackDepth n k+1)
      (dim:=d) (pow₀:=power) (a₀:=q k) (material:=material k) (degree:=degrees k)
      geometry enabled.1 rfl (parAt k) rfl quote.«λ» value (α^2) (max weightL 1)
      (B+1) (registeredMaterialInversePrice n (material k) B I)
      rp gaussianNN (pow_pos hα _) (zero_le_one.trans (le_max_right _ _))
      (earlyCap k B I s j z)
      (registeredFineTransitionTolerance atlas geometry
        (quarticFeedbackBase (Checks.outputGrade (blockExponent (k+1))) (nativeGridFeedbackDepth n k) 0+3)
        (fineErr k B I s j z)) enabled.2
      (registered_fine_flight_orders (M:=M) (parAt k) (budget k)).2.1
  let flightLimit := fun (k : ℕ) (B I s j z : ℝ) =>
    if enabled : flightGate k then (flightOffer k B I s j z enabled).choose
    else earlyCap k B I s j z
  let fineFee := fun (k : ℕ) (B I s j z : ℝ) =>
    if enabled : flightGate k then (flightOffer k B I s j z enabled).choose_spec.choose
    else baseFee k B I s j z
  let fineProfile := fun (k : ℕ) (B I s j z : ℝ) =>
    if enabled : flightGate k then (flightOffer k B I s j z enabled).choose_spec.choose_spec.choose
    else baseProfile k B I s j z
  let finePosition := fun (k : ℕ) (B I s j z : ℝ) =>
    if enabled : flightGate k then (flightOffer k B I s j z enabled).choose_spec.choose_spec.choose_spec.choose
    else basePosition k B I s j z
  have quoteNN (k : ℕ) (B I s j z : ℝ) :
      (∀ p, 0 ≤ fineFee k B I s j z p) ∧ (∀ p, 0 ≤ fineProfile k B I s j z p) ∧
        0 ≤ finePosition k B I s j z := by
    by_cases enabled : flightGate k
    · simp only [fineFee,fineProfile,finePosition,dif_pos enabled]
      have paid := (flightOffer k B I s j z enabled).choose_spec.choose_spec.choose_spec.choose_spec
      exact ⟨paid.1,paid.2.1,paid.2.2.1⟩
    · simp only [fineFee,fineProfile,finePosition,dif_neg enabled]
      exact ⟨fun p => (baseNonneg k B I s j z p).1,
        fun p => (baseNonneg k B I s j z p).2,basePositionNN k B I s j z⟩
  have nonneg (k : ℕ) (B I s j z : ℝ) (p) :=
    And.intro ((quoteNN k B I s j z).1 p) ((quoteNN k B I s j z).2.1 p)
  have positionNN (k : ℕ) (B I s j z : ℝ) := (quoteNN k B I s j z).2.2
  refine ⟨fineFee,fineProfile,nonneg,?_⟩
  refine ⟨finePosition,positionNN,?_⟩
  intro fineEntry
  choose selectedEntry quoteProof using fun (k : ℕ) (B I s j z : ℝ) =>
    registered_fine_entry_quote geometry (parAt k) ((by decide : 0 < 7).trans_le data.h7)
      (chosen.block (k+1)).grade tags (slots k) d power (costs k) (quoteAt k B I s j z)
      (finePosition k B I s j z) (fineEntry k B I s j z)
  have visitBudget (k : ℕ) : RegisteredHermiteBudget ids 7
      (quarticFeedbackBase (Checks.outputGrade (blockExponent (k+1))) (nativeGridFeedbackDepth n k) 0+3)
      (2*nativeGridFeedbackDepth n k+1) (parAt k) d power (q k) (material k) (degrees k) :=
    (gap k).2
  choose purchasedEntry revisitProof using fun (k : ℕ) (B I s j z : ℝ) =>
    (visitBudget k).fine_revisit_entry rfl visitIds quote.«λ» value
      (fineFee k B I s j z) (fineProfile k B I s j z) (nonneg k B I s j z)
      (selectedEntry k B I s j z)
  let enteredFlight := fun (k : ℕ) (B I s j z : ℝ) =>
    (⟨min (flightLimit k B I s j z:ℝ) (purchasedEntry k B I s j z:ℝ),
      lt_min (flightLimit k B I s j z).property (purchasedEntry k B I s j z).property⟩ : Pos)
  obtain ⟨W,limit,limited,dominates,accepted⟩ := entry enteredFlight
  refine ⟨W,limit,fun k B I s j z =>
    (limited k B I s j z).trans (min_le_left _ _),dominates,?_⟩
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
  obtain ⟨both,ready,paidHere,charged,entered,spend,price,sourceHere,integral,fields⟩ := actual
  have jointCap : ceiling k ≤ min (min (1/4) (pairedCap k:ℝ)) (registeredTrialThreshold k:ℝ) :=
    ((bound k).2.2.1.trans
      (limited k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k))).trans
        (min_le_right _ _)
  have bought := jointCap.trans (min_le_left _ _)
  have cheap : h ≤ (registeredTrialThreshold k:ℝ) := entered.trans (jointCap.trans (min_le_right _ _))
  have quarter : ceiling stage ≤ 1/4 := bought.trans (min_le_left _ _)
  have prepaid : h ≤ min (liveCap k:ℝ) (min (primaryCap k:ℝ) (paletteCap k:ℝ)) :=
    entered.trans (bought.trans (min_le_right _ _))
  obtain ⟨enteredUnion,bothPrimary⟩ := le_min_iff.mp prepaid
  obtain ⟨enteredPrimary,enteredPalette⟩ := le_min_iff.mp bothPrimary
  have spec₁ := quoteProof k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)
  have purchased := revisitProof k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)
  have flightPaid : h ≤ (flightLimit k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k):ℝ) :=
    both.2.trans (min_le_left _ _)
  have revisitEntered : h ≤ (purchasedEntry k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k):ℝ) :=
    both.2.trans (min_le_right _ _)
  have revisitPaid := purchased.2 h state.positive revisitEntered
  have quoted := revisitEntered.trans purchased.1
  have paidQuote := spec₁.2 h state.positive quoted
  refine ⟨RegisteredSourceFields.mk true (both.1.trans (min_le_left _ _)) (quoted.trans spec₁.1),
    paidQuote,ready,paidHere,charged,entered,enteredUnion,spend,price,sourceHere,integral,?_⟩
  have movement := price.2.2.2.2.2.2.1
  obtain ⟨_,densityPaid,_,_⟩ := paidHere
  intro phase wave par J fee site t own baseWidth
  have enteredHere : site.amplitude ≤
      (registeredActualPrimaryCap par (Fintype.card (↥data.indices)) (slots stage) d power dimensionPos:ℝ) :=
    enteredPrimary
  have enteredPaletteHere : site.amplitude ≤
      (registeredActualPaletteCap par (Fintype.card (↥data.indices)) (slots stage)
        (4*registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩) d power dimensionPos:ℝ) :=
    enteredPalette
  obtain ⟨force,R,immersion,E₀,eq,bumps,bands,counts,angles,trace,hw,oneSlow,
    ⟨vMean,uMean,receipts⟩,baseMotion,actualGrids,targets⟩ := fields phase wave
  refine ⟨force,R,immersion,E₀,eq,bumps,bands,counts,angles,trace,hw,?_⟩
  intro v
  have mass := baseMotion.1
  have fineRun : OriginalTerminalTemplates.registeredActualFineGridFieldsWhen
      (parameter:=data.p) book
      (J:=quarticFeedbackBase (Checks.outputGrade (blockExponent (stage+1))) (nativeGridFeedbackDepth n stage) 0+3)
      (L₀:=2*nativeGridFeedbackDepth n stage+1) (dim:=d) (degree:=degrees stage) (pow₀:=power)
      par quote.«λ» value
      (registeredFineTransitionTolerance atlas geometry
        (quarticFeedbackBase (Checks.outputGrade (blockExponent (stage+1))) (nativeGridFeedbackDepth n stage) 0+3)
        (fineErr stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage)))
      (fineFee stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
      (fineProfile stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
      (site:=site) (owner:=own) R E₀
      (finePosition stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
      (flightGate stage) := by
    by_cases enabled : flightGate stage
    · have quoted := (flightOffer stage (rowCost stage) (inverseCost stage)
        (slow stage) (joint stage) (integralPrice stage) enabled).choose_spec.choose_spec.choose_spec.choose_spec
      have entered : site.amplitude ≤ (flightOffer stage (rowCost stage) (inverseCost stage)
          (slow stage) (joint stage) (integralPrice stage) enabled).choose := by
        simpa only [flightLimit,dif_pos enabled] using flightPaid
      obtain ⟨sameAtlas,sameWindow,carried,scale,_,pay⟩ :=
        failed.registered_fine_flight (aux:=aux) smooth slopePos slopeOne hα par
          geometry chart data.charted covering phase wave prices
          (registered_fine_flight_orders (M:=M) par (budget stage)).2.1
          sourceHere integral v rfl
      have byOwner (xm : M) :=
        pay (R xm) (receipts xm).1 (congrFun eq xm) (receipts xm).2.2.1 (trace xm).2.2.1
      have strong := quoted.2.2.2.2 bank (site:=site) (owner:=own) R E₀ (fun y => (trace y).1)
        (fun i => (mass i.val).2.1) entered sameAtlas sameWindow price.2.2.1 carried
        (τ:=t) v rfl scale (fun i => ⟨(receipts i.val).1,congrFun eq i.val,(byOwner i.val).2⟩)
      simpa only [fineFee,fineProfile,finePosition,dif_pos enabled] using
        (OriginalTerminalTemplates.registeredActualFineGridFieldsWhen.of_weak_strong
          (Gate:=flightGate stage) strong.forget (fun _ => strong))
    · simpa only [fineFee,fineProfile,finePosition,dif_neg enabled] using
        (OriginalTerminalTemplates.registeredActualFineGridFieldsWhen.of_weak_strong
          (Gate:=flightGate stage) baseMotion.2.2 (fun bad => (enabled bad).elim))
  have motion := And.intro baseMotion.1 (And.intro baseMotion.2.1 fineRun.forget)
  let liveCore (o : ↥data.indices) : Type _ :=
    ↥(nominalUnitChartCore (f:=data.P) data.b data.inventory data.raw'
      data.z data.m data.ρ data.sf data.θ data.d data.ds data.ε 1 data.C data.code
      data.weight (fun _ _=>1) data.B' data.p (fun i x=>(data.fields.2.1 i x).2)
      (chart o) (registeredMaterialTensor n) metric (originalCutoffBody atlas chart o))
  have materialOrder : N stage+1 ≤ material stage := by
    have low := registered_tail_depth n (q stage) (N stage+q stage+5) (trunc stage)
    have high := (budget stage).2.2.2
    omega
  have sourceOrder : N stage+1 ≤ max (chosen.block (stage+1)).grade (wanted stage) :=
    materialOrder.trans (((le_max_right 1 _).trans (Nat.le_add_right _ 514)).trans (le_max_right _ _))
  have offsetData := (registered_offset_active_source (J:=N stage) (aux:=aux)
    geometry smooth slopePos slopeOne hα par failed.standard (prices.prices stage).2.1
    sourceOrder integral phase wave v rfl).2.2.2
  have ownerGeometry (xm : M) := registered_offset_actual_owner (w:=v) (R xm) rfl hα
    materialOrder (immersion xm) (trace xm).2.2.1
    (offsetData (own xm) (R xm).active (receipts xm).2.2.1)
  have highRank := registered_fine_flight_orders (M:=M) par (budget stage)
  have highSourceOrder : registeredFineNeed (M:=M) par+1 ≤
      max (chosen.block (stage+1)).grade (wanted stage) :=
    highRank.2.1.trans (((le_max_right 1 _).trans (Nat.le_add_right _ 514)).trans (le_max_right _ _))
  have highOffsetData := (registered_offset_active_source (J:=registeredFineNeed (M:=M) par) (aux:=aux)
    geometry smooth slopePos slopeOne hα par failed.standard (prices.prices stage).2.1
    highSourceOrder integral phase wave v rfl).2.2.2
  have highOwnerGeometry (xm : M) := registered_offset_actual_owner (w:=v) (R xm) rfl hα
    highRank.2.1 (immersion xm) (trace xm).2.2.1
    (highOffsetData (own xm) (R xm).active (receipts xm).2.2.1)
  have renew :
      ∀order:ℕ,
        let picked := table stage (rowCost stage) (inverseCost stage) (integralPrice stage)
        let x := blockExponent stage+2*par.β
        let band : x = blockExponent stage ∨ x = blockExponent stage+2*par.β := Or.inr rfl
        let d₀ : {s:ℝ // 0<s} := ⟨Real.sqrt (site.amplitude^x),
          Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        let τ := site.amplitude^par.β
        let step : {s:ℝ // 0<s} := ⟨(d₀:ℝ)*τ,mul_pos d₀.property (Real.rpow_pos_of_pos site.positive _)⟩
        ∀ arity : ∀ i : ↥E₀.labels, Fin (R i.val).packet.count → ℕ,
        ∀ selected : ∀ i, (R i.val).packet.arity = fun j => arity i j+1,
        ∀ rules : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
          RadialFixedMomentPacket (arity i) (degrees stage) (slots stage),
        let atoms := fun i l => E₀.radialSiteMomentAtoms R order i (arity i) (selected i) (rules i l)
        let grade := (chosen.block (stage+1)).grade
        let reply := quoteAt stage (rowCost stage) (inverseCost stage)
          (slow stage) (joint stage) (integralPrice stage)
        let cost := registeredFirstMovement (registeredPhysicalAtomsFrom geometry stage grade tags
          (slots stage) (registeredReservedSeed (det stage) (spatialLoss stage)) d power
          reply.pre reply.mass reply.intensity reply.shape reply.frequency)
        let rates := fun i : Fin 3 => MaterialGridKernelCosts.rates basis (reply.inverse i)
        E₀.RegisteredRenewedFirst (codim:=criticalDim n-n) R dual basis order step atoms
          (p stage) (q stage) (N stage) scalar par picked.total grade rates cost := by
    intro order picked x band d₀ τ step arity selected rules atoms grade reply cost rates
    let Family := ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
      GlobalSamplingPrimary ((R i.val).packet.commonBody) n M
    let frozen := fun i => E₀.chargedGridPrimary R order (p stage) scalar par band i d₀ step
    let δ : Pos := ⟨(d₀:ℝ)^2,pow_pos d₀.property _⟩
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
    have exp : site.exponent = blockExponent stage + 2 *
        (registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis
          geometry stage grade (early stage) (registeredReservedSeed (det stage) (spatialLoss stage)) d power).β := by
      rw [← calibrated stage] <;> rfl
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
      (hδ.le.trans small) (higher stage) (gap stage).1.2.2.2.2 v bumps eq roomEq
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
    intro x₁ band₁ w₁ d₁ frozen₁ T aggregate fields supp germs normal W₁ fresh identity₁ U₁ φ ω
    have components := compareFor fresh normal (by
      intro o ob changed original strain
      have obs : site.obs o ⊆ ob.target :=
        nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff o) _ _
      exact ForcingJet.congr ob.open_target obs (residualPaid T aggregate o) (identity₁ o))
    obtain ⟨c,means,⟨sourcePaid⟩,combined,widthPaid,lossPaid,movePaid,errPaid⟩ :=
      T.registered_elected_table_sources (codim:=criticalDim n-n)
        (spatialLoss:=spatialLoss stage) R E₀ dual basis
        φ ω stage grade order (N stage+q stage+5) (q stage) picked.total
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
      φ ω stage grade order rates
      (registeredPhysicalAtomsFrom geometry stage grade tags (slots stage) (registeredReservedSeed (det stage) (spatialLoss stage)) d power
        reply.pre reply.mass reply.intensity reply.shape reply.frequency)
      lossPaid (E₀.triangleMean R order (p stage) scalar (d₀:ℝ))
      (registeredSignedMeanScale ((d₀:ℝ)^2) normal) means sourcePaid combined step atoms fresh
      widthPaid movePaid movement components (fun _ => (d₀:ℝ)^2)
    refine ⟨tight φ ω,?_⟩
    intro V Z
    obtain ⟨receipt₁⟩ := registered_first_mean_forget_share (q:=criticalDim n-n) (raw:=cost) (portion:=2)
      (by norm_num <;> exact (by norm_num : (2:ℝ) ≤ 3).trans errPaid) (tight φ ω)
    exact ⟨⟨receipt₁.count,receipt₁.summands,receipt₁.value,receipt₁.error,receipt₁.movement,
      receipt₁.remaining,receipt₁.paidPosition,receipt₁.paidError,receipt₁.jets⟩⟩
  refine ⟨oneSlow,⟨vMean,uMean,receipts⟩,motion,fineRun,renew,?_,targets⟩
  · intro order picked x band d₀ τ step
    obtain ⟨arity,selected,strata,traces,nnHalo,smallHalo,b,bigEq,path,fits,collar₁,mesh,coords,
      packets,tested,passed,prim,masked,bounds,ep,es,rows,iters,u,pos,close,solve,aggregate,fields,supp,
      germs,bounded,normalMove,elected,identity⟩ := actualGrids order
    refine ⟨arity,selected,strata,traces,?_⟩
    intro xAt stepAt price₀ factor C₁ e₁ h₁ span halo big dAt Sites Key center zone ownNode ref baseRadius sheet
    refine ⟨nnHalo,smallHalo,b,bigEq,path,fits,collar₁,mesh,coords,?_⟩
    intro idv chartRead rf ticket ratio fineTrial waveAt
    refine ⟨packets,?_⟩
    intro draw
    refine ⟨tested,passed,?_⟩
    intro rules atoms Family grid output O η F
    refine ⟨prim,masked,?_⟩
    intro seed I₀ loc c strength row den response term bill
    refine ⟨bounds,ep,es,rows,iters,u,pos,close,solve,?_⟩
    intro T W₀ δ
    refine ⟨aggregate,fields,supp,germs,?_⟩
    intro normal fresh frozen
    refine ⟨bounded,normalMove,?_,identity⟩
    intro other later U wave₁
    obtain ⟨src,means,velocity,cover,held,reach,nodes,active,amount,loss,oneBase,roots,grids⟩ :=
      elected other later
    refine ⟨src,?_⟩
    intro phase₁ observed grade depth reply cost rates geo groups
    have rightSupport := (readSupport bank R E₀ (fun y => (trace y).1)).1
    have floorSupport := RegisteredFailedStage.radial_slow_floor failed smooth slopePos slopeOne par
      geometry phase wave sourceHere
    have narrow : (baseWidth:ℝ) ≤ v :=
      (charged.2.2.1.registered_width.2.2.2 (blockExponent stage) (Or.inl rfl)).1
    obtain ⟨Q,amount₀,loss₀,prior,layout₀,reach₀,_⟩ :=
      E₀.registered_return_native_reach R order (p stage) 0 count₀ (slots stage) scalar par band
        site.small step rfl v ((roots x band).trans narrow) bumps widthSmall (fun i => counts i.val)
        (fun i => (mass i.val).1) quote.«λ» value rp (fun i => (mass i.val).2.1)
        (bands order x band) atoms prim F masked u (weight:=weightL) (K:=Ksupport) hα
        (fun i => rightSupport i.val)
        (fun i z hz => floorSupport (own i.val) z ((receipts i.val).2.2.1 hz))
        (fun _ _ => le_rfl) other later
    let top := quarticFeedbackOrder grade depth
    have highest := velocity.2 top top (blockExponent stage) (Or.inl rfl)
      (Or.inl (Nat.le_add_right _ (spatialLoss stage)))
    have paired :=
      E₀.registered_pairwise_velocity R U rfl rfl
        (registered_mirror_lattice_smooth atoms fresh (fun _ => (d₀:ℝ)^2))
        src prior geo groups other later d₀ cover held Q layout₀ par
        ((by decide : 0 < 7).trans_le data.h7) grade (3 * registeredAtlasMeshPrice atlas geometry)
        count₀ (slots stage) (costs stage) d power reply.pre reply.mass reply.intensity
        reply.shape reply.frequency amount₀ loss₀ highest
    refine ⟨means,velocity,cover,held,reach,nodes,active,amount,loss,oneBase,roots,?_,?_,?_,?_,?_⟩
    · intro mirror
      obtain ⟨key,twinLetters,P,twinLayout,bodies,twinCount,twinLoss,twinVelocity⟩ :=
        (paired (registeredMirrorPair U) (registered_mirror_pair_units U)).2.1
      refine ⟨key,?_⟩
      intro twinPhase twinWave twinSite
      refine ⟨twinLetters,P,twinLayout,?_,twinCount,twinLoss,twinVelocity,?_⟩
      · intro a
        rw [bodies a]
        exact reach₀ (key a)
      exact registered_mirror_acquire (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis
        site stage grade rates cost atoms fresh (fun _ => (d₀:ℝ)^2)
        means.2.2.2.2.1 means.2.2.2.2.2.1 means.2.2.2.2.2.2 twinPhase twinWave
    · exact registered_strain_decision (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis
        site stage grade rates cost U rfl rfl
        (registered_mirror_lattice_smooth atoms fresh (fun _ => (d₀:ℝ)^2))
        means.2.2.2.2.1 means.2.2.2.2.2.1 means.2.2.2.2.2.2
    · exact registered_tilt_acquire (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis
        site stage grade rates cost atoms fresh (fun _ => (d₀:ℝ)^2)
        means.2.2.2.2.1 means.2.2.2.2.2.1 means.2.2.2.2.2.2
    · intro a b ha hb twin
      obtain ⟨key,indexed,unshifted,reserved⟩ :=
        (paired (registeredTiltPair U a b) (registered_tilt_pair_units U a b ha hb)).2.2
      have exactKey : key = registeredTiltKey U a b := funext fun l => Fin.ext (indexed l)
      have halfPaid := reserved ((by decide : 2 ≤ 7).trans data.h7)
      obtain ⟨twinLetters,P,twinLayout,bodies,twinCount,twinLoss,twinVelocity⟩ := unshifted
      refine ⟨key,exactKey,?_⟩
      intro twinPhase twinWave twinSite
      refine ⟨twinLetters,P,twinLayout,?_,twinCount,twinLoss,twinVelocity,halfPaid,?_,?_,?_⟩
      · intro l
        rw [bodies l]
        exact reach₀ (key l)
      · exact registered_split_paid site twin rfl twinPhase twinWave top baseWidth oneBase
          cost.primary (par.β+par.η) halfPaid
      · rw [exactKey] at halfPaid
        exact registered_tilt_split site U a b src other later d₀ top baseWidth oneBase
          cost.primary (par.β+par.η) halfPaid
      exact E₀.registered_split_install R twin rfl (src ∘ key) (geo ∘ key) (groups ∘ key)
        other later d₀ top baseWidth cost.primary (par.β+par.η) P twinLayout halfPaid
    intro origins
    obtain ⟨box,enough,inside,contained,all⟩ := grids origins
    refine ⟨box,enough,?_⟩
    intro cuts part origin idx cellRoom window
    refine ⟨inside,contained,?_,all⟩
    intro unitErr G order₁ L₀ positionPrice C₀ count index Node number
    obtain ⟨overlap,body,masks,alphabet,_,palette⟩ := all U U 0 (by simp) (by simp)
    have roomsPaid := (palette (by simp) (by simp)).1
    have distinct : Function.Injective (fun c => (G.origin c,idx c)) := by
      intro a b h
      apply Subtype.ext
      exact h
    have gradeEq : grade = Checks.outputGrade (blockExponent (stage+1)) :=
      (prices.prices (stage+1)).1
    have actualSourceOrder : quarticFeedbackSourceOrder grade depth 0 = N stage := by
      exact (registered_fine_sharp_order_eq grade depth).1.trans
        (congrArg (fun g => quarticFeedbackOrder g depth) gradeEq)
    have projectionRows (xm : M) := RegisteredMaterialWindow.feedback_rows
      (w:=v) (N:=N stage) (q:=q stage) (trunc:=trunc stage)
      (trace xm).2.2.1 (budget stage).2.2.2 rfl
    have highProjectionRows (xm : M) := registered_fine_purchased_rows highRank.2.1
      (trace xm).2.2.1 (w:=v) rfl
    have projectionOrder : quarticFeedbackSourceOrder grade depth 0 ≤ N stage+1 := by
      exact actualSourceOrder.le.trans (Nat.le_succ _)
    have samples (key : Key) := OriginalTerminalTemplates.Anchors.registered_fine_sample
      (parameter:=data.p) (cbk:=book) bank R E₀ traces par stepAt arity selected packets nnHalo tested key
    have budget₁ : RegisteredHermiteBudget ids 7 order₁ L₀ par d power (q stage)
        (material stage) (degrees stage) := by
      dsimp only [order₁]
      rw [gradeEq]
      exact (gap stage).2
    have retained : OriginalTerminalTemplates.registeredActualFineGridFieldsWhen
        (parameter:=data.p) book (J:=order₁) (L₀:=L₀) (dim:=d) (degree:=degrees stage) (pow₀:=power)
        par quote.«λ» value (registeredFineTransitionTolerance atlas geometry order₁ (⟨1,one_pos⟩ : Pos))
        (fineFee stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
        (fineProfile stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
        (site:=site) (owner:=own) R E₀ positionPrice (flightGate stage) := by
      have kept := fineRun
      rw [unitErr] at kept
      dsimp only [order₁]
      rw [gradeEq]
      exact kept
    have vNN : 0 ≤ value := by
      have rr : 0 < r := hδ.trans_le small
      have val : 0 < quote.gaussianValue := quote.numbers.2.2.2.2.2.2.2.2.2.1
      dsimp only [value,radialMaterialValueFee]
      positivity
    have orderBound := registered_radial_order_bounds n stage grade
    have pBound : p stage ≤ J :=
      (Nat.le_add_left (p stage) (observer stage)).trans ((Nat.le_add_right _ 5).trans orderBound.1)
    have scale : (v:ℝ) = 33*site.amplitude^(blockExponent stage/2-blockExponent stage/640)/128 := by
      simpa only [show (1+32:ℝ)=33 by norm_num] using charged.2.2.1.registered_width.1
    have halfMesh : 2*(baseWidth:ℝ) ≤ 1 := by
      have hp := Real.rpow_le_one site.positive.le site.small
        (show 0 ≤ blockExponent stage/2-blockExponent stage/640 by
          linarith only [blockExponent_pos stage])
      apply (mul_le_mul_of_nonneg_left narrow (by norm_num : (0:ℝ) ≤ 2)).trans
      rw [scale]
      linarith only [hp]
    have dLe : (d₀:ℝ) ≤ baseWidth := roots x band
    have doubleSquare : 2*(d₀:ℝ)^2 ≤ (baseWidth:ℝ) := by
      rw [sq,← mul_assoc]
      have short : 2*(d₀:ℝ) ≤ 1 :=
        (mul_le_mul_of_nonneg_left dLe (by norm_num : (0:ℝ) ≤ 2)).trans halfMesh
      exact ((mul_le_mul_of_nonneg_right short d₀.property.le).trans_eq (one_mul _)).trans dLe
    have firstSquare : (d₀:ℝ)^2 ≤ (baseWidth:ℝ) := by
      linarith only [doubleSquare,sq_nonneg (d₀:ℝ)]
    have secondSquare : (registeredPrimaryWidth d₀:ℝ)^2 ≤ (baseWidth:ℝ) :=
      (registeredPrimaryWidth_sq d₀).trans_le doubleSquare
    have secondWidth : (registeredPrimaryWidth d₀:ℝ) ≤ 2*(baseWidth:ℝ) := by
      have double : (registeredPrimaryWidth d₀:ℝ) ≤ 2*(d₀:ℝ) := by
        apply (sq_le_sq₀ (registeredPrimaryWidth d₀).property.le
          (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) d₀.property.le)).mp
        rw [registeredPrimaryWidth_sq,mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 2^2) (sq_nonneg _)
      exact double.trans (mul_le_mul_of_nonneg_left dLe (by norm_num))
    have widths (y : M) : E₀.width y = 16*(v:ℝ) := by
      rw [eq]
      change (R y).radius/2 = 16*(v:ℝ)
      rw [(receipts y).1]
      change t/4/2 = 16*(t/128)
      ring
    have funded := price.2.2.1
    have fourCount := E₀.registered_actual_four_count R order (p stage) count₀ (slots stage) scalar
      par band site.small step rfl v ((roots x band).trans narrow) bumps site.smallScale
      (fun i => counts i.val) (fun i => (mass i.val).1) quote.«λ» value rp
      (fun i => (mass i.val).2.1) (bands order x band) atoms prim F masked u
      (weight:=weightL) (K:=Ksupport) hα (fun i => rightSupport i.val)
      (fun i z hz => floorSupport (own i.val) z ((receipts i.val).2.2.1 hz))
      (fun _ _ => le_rfl) dimensionPos rfl funded scale (fun i => (widths i.val).ge)
      rfl chart data.charted covering (Cut:=↥cuts) (phase:=phase₁) (wave:=wave₁) G origins idx masks
    intro Used live visitOrder visitBill receipt centre jac strength₁
    have orderedCharge : RegisteredFineRevisitPaid visitIds order₁ par quote.«λ» value
        (fineFee stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
        (fineProfile stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
        site.amplitude site.positive := by
      dsimp only [order₁]
      rw [gradeEq]
      exact revisitPaid
    have visitCharge : (registeredPrimaryWidth d₀:ℝ)*visitBill 0 +
        (∑ p : Fin (L₀+1) with 0 < p.val, visitBill p) ≤
        (registeredPrimaryWidth d₀:ℝ)^3*site.amplitude^(blockExponent stage/1024) :=
      orderedCharge
    have billNN : ∀ i, 0 ≤ visitBill i :=
      registered_actual_visit_bill_nonneg (L₀:=L₀) par visitIds order₁ quote.«λ» value
        (fineFee stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
        (fineProfile stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
        (nonneg stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
        site.amplitude site.positive site.small d₀
    obtain ⟨raw,paidRaw,support,withCount⟩ :=
      OriginalTerminalTemplates.registered_fine_angular_live_retained (Gate:=flightGate stage)
        (parameter:=data.p) (cbk:=book) (dim:=d) (degree:=degrees stage) (pow₀:=power)
        (site:=site) (owner:=own) (radius:=r*state.amplitude^par.β)
        geometry par grade tags (costs stage) reply budget₁ quote.«λ» value
        (fineFee stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
        (fineProfile stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
        R E₀ positionPrice rfl rfl rfl retained order step arity selected packets nnHalo tested
        prim u other later src cover held (fun a => (nodes.1 a).1) G origins idx body masks roomsPaid distinct
        (p stage) J scalar fee M₀ v ((roots x band).trans narrow) rfl bumps (fun i => (mass i.val).1)
        rp vNN (fun i => (mass i.val).2.1) Kright α kpos hα
        (fun i => (mass i.val).2.2.1.1) (fun i => (mass i.val).2.2.1.2)
        (fun i a j hj => ((targets order).1 j (hj.trans pBound) i).2 a) paidQuote amount loss motion.2.1
        count₀ F (fun i => counts i.val) (bands order x band) masked weightL Ksupport
        (fun i => rightSupport i.val)
        (fun i z hz => floorSupport (own i.val) z ((receipts i.val).2.2.1 hz))
        funded scale (fun i => (widths i.val).ge) data.charted covering alphabet enteredUnion
    let fullTable := fun gain upper => (withCount gain upper).1
    have pricedRaw : ∀ i l, ∀ θ ∈ range (atoms i l).point, receipt i l θ (raw i l) := by
      intro i l θ hθ
      let location := index i l
      let center₀ := physicalLatticeSite (step:ℝ) location.2.val
      let packet₀ := (R i.val).packet
      have centerIn : center₀ ∈ Metric.closedBall (R i.val).center (E₀.width i.val) := by
        simpa only [Endpoint.mem_physicalLatticeSites] using location.2.property
      have room₀ : center₀ ∈ packet₀.window :=
        (R i.val).subset ((E₀.buffer i.val).2 centerIn).1
      have symbols := packet₀.registered_visit_symbols (mass i.val).2.1 (R i.val).sample_eq.le
        (rightSupport i.val) location.1 center₀ room₀ (packet₀.key location.1 θ)
      have smallFit : (v:ℝ) ≤ 2*t := by
        change t/128 ≤ 2*t
        linarith only [show 0 < t/128 from v.2]
      obtain ⟨guard,U₁,V₁,eu,ev,cells⟩ := paidRaw i l θ hθ
      refine ⟨guard,U₁,V₁,eu,ev,?_,?_,?_⟩
      · let sources₀ := fun q : {q : ↥cuts // live i l θ q} =>
          let b := G.origin q.val
          let mask := physicalGridMask site.atlas site.center site.scale origins baseWidth b (idx q.val)
          (site.chart (own i.val)).target.indicator
            (mask ∘ ((site.chart (own i.val)).symm : X → M))
        refine (R i.val).actual_visit_fiber (phase:=phase₁) (wave:=wave₁)
          G cover roomsPaid (C₀:=C₀) (β:=par.β) (η:=par.η) amount loss motion.2.1
          origins baseWidth idx distinct (live i l θ) (J:=order₁) (stage:=stage)
          (err:=(⟨1,one_pos⟩:Pos)) (count:=count)
          (ξ:=(packet₀.original location.1).frequency
            (center₀,(packet₀.original location.1).offset center₀+
              packet₀.samplingRadius • (packet₀.key location.1 θ).val))
          sources₀ guard U₁ V₁ eu ev vNN billNN ?_
        intro cell
        obtain ⟨occupied,contrib,visits,home,_⟩ := cells cell
        obtain ⟨_,_,used,where₀,_⟩ := cell.property
        refine ⟨occupied,contrib,⟨used,where₀⟩,?_⟩
        exact visits.weighted (highOwnerGeometry i.val).2.1 (highOwnerGeometry i.val).1
          scale smallFit (pow_pos hα _) (zero_le_one.trans (le_max_right _ _))
          (packet₀.inDomain room₀) symbols.2 symbols.1
          (fun _ hz => ((E₀.buffer i.val).2 (home hz)).1)
      · intro j same sources
        subst θ
        refine E₀.registered_visit_fiber R order (p stage) scalar step atoms par band prim
          i l j L₀ order₁ positionPrice visitBill (raw i l) (phase:=phase₁) (wave:=wave₁)
          G cover roomsPaid (C₀:=C₀) (β₀:=par.β) (η₀:=par.η) amount loss motion.2.1
          origins baseWidth idx distinct (live i l ((atoms i l).point j)) count sources guard U₁ V₁ eu ev ?_
        intro t
        obtain ⟨active,contrib,visits,_,_⟩ := cells t
        obtain ⟨h,_,used,where₀,_⟩ := t.property
        refine ⟨active,contrib,⟨used,where₀⟩,?_⟩
        exact E₀.registered_guarded_symbol R order (p stage) scalar step atoms par band prim F masked
          i l j L₀ order₁ positionPrice (sources t) (U₁ t) (V₁ t) visitOrder visitBill (guard t)
          (positionNN stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
          (immersion i.val) visitCharge visits.forget
      intro t b mask source
      obtain ⟨active,contrib,visits,home,clock⟩ := cells t
      have weighted := visits.weighted (highOwnerGeometry i.val).2.1 (highOwnerGeometry i.val).1
        scale smallFit (pow_pos hα _) (zero_le_one.trans (le_max_right _ _))
        (packet₀.inDomain room₀) symbols.2 symbols.1
        (fun _ hz => ((E₀.buffer i.val).2 (home hz)).1)
      refine ⟨active,contrib,visits.forget.forget,visits.forget,visits,weighted,?_,home,clock⟩
      intro j same
      subst θ
      exact ⟨E₀.registered_tangential_comparison R order (p stage) scalar step atoms par band prim
        F masked i l j L₀ visitOrder visitBill source (U₁ t) (V₁ t) (guard t) (immersion i.val) visitCharge visits.forget,
        E₀.registered_visit_symbol R order (p stage) scalar step atoms par band prim F masked
          i l j L₀ order₁ positionPrice source (U₁ t) (V₁ t) visitOrder visitBill (guard t)
          (positionNN stage (rowCost stage) (inverseCost stage) (slow stage) (joint stage) (integralPrice stage))
          (immersion i.val) visitCharge visits.forget⟩
    refine ⟨visitCharge,raw,pricedRaw,?_⟩
    intro nextGrid frozen₁ A₁ D seen Live
    have trial := E₀.registered_trial_purchase (codim:=criticalDim n-n) R dual basis
      order step atoms (p stage) (q stage) scalar par nextGrid (N stage) picked.total
      grade rates cost phase₁ wave₁
      (fun i => (by norm_num : (0:ℝ) < 1/2).trans_le (bounds i).1)
      (fun i => (aggregate i).1) (renew order arity selected rules) (by
        intro gain bound
        obtain ⟨_,_,_,_,_,_,_,_,ok,run⟩ := fullTable gain bound
        exact ⟨ok,fun j y hy o z hz => (run j y hy o z hz).2⟩)
    have compare := E₀.registered_trial_compare (codim:=criticalDim n-n) R dual basis order step
      atoms (p stage) (q stage) scalar par nextGrid prim u (N stage) picked.total grade rates cost
      phase₁ wave₁ (fun j => registered_trial_margin stage state.positive cheap (u j) (close j))
      solve means.2.2.1 trial
    have shaped : ∀ shape : ∀ i : ↥E₀.labels,
        Fin (Fintype.card (E₀.chargedGridIndex R i step)) → (R i.val).packet.commonBody → ℝ,
      (∀ i l θ, 0 ≤ shape i l θ ∧ shape i l θ ≤ 1) →
      let weighted := fun i l => (nextGrid i l).reweight (shape i l)
      E₀.RegisteredPointComparison (codim:=criticalDim n-n) R dual basis order step atoms
        (p stage) (q stage) scalar par weighted prim u (N stage) picked.total grade rates cost phase₁ wave₁ := by
      intro shape range₁ weighted
      let mult := registeredClosedMultiplicity n (Fintype.card (↥data.indices))
      let cap₁ := ((slots stage):ℝ)*mult*8*(cost.primaryCount.coefficient:ℝ)*
        site.amplitude^(-(C₀*(par.β+par.η)))
      have fit₁ : grade+3 ≤ order₁ := Nat.add_le_add_right (quarticFeedbackBase_ge grade depth 0) 3
      have maxTable := fullTable (fun _ => 2) (fun _ => le_rfl)
      obtain ⟨_,_,_,_,_,_,counted,_,_,windows₁⟩ := maxTable
      have buy := registered_point_purchase (I:=↥E₀.labels)
        (angle:=fun i => (R i.val).packet.commonBody)
        (law₁:=fun i => (E₀.gaussian R order i).law₀)
        (points:=fun i => Fintype.card (E₀.chargedGridIndex R i step))
        atoms nextGrid d₀ site phase₁ wave₁ grade order₁ fit₁ count cap₁
        (Real.rpow_pos_of_pos site.positive _) (by
          intro t ht s
          obtain ⟨_,perSlot,priceAt,_⟩ := fullTable (fun _ => t) (fun _ => ht)
          exact ⟨(perSlot s).1,_,priceAt s,(perSlot s).2⟩) counted
      refine E₀.registered_point_compare (codim:=criticalDim n-n) R dual basis order step atoms
        (p stage) (q stage) scalar par weighted prim u (N stage) picked.total grade rates cost
        phase₁ wave₁ ?_
      refine E₀.registered_trial_compare (codim:=criticalDim n-n) R dual basis order step atoms
        (p stage) (q stage) scalar par weighted prim u (N stage) picked.total grade rates cost
        phase₁ wave₁ (fun j => registered_trial_margin stage state.positive cheap (u j) (close j))
        solve means.2.2.1 ?_
      refine E₀.registered_trial_purchase (codim:=criticalDim n-n) R dual basis order step atoms
        (p stage) (q stage) scalar par weighted (N stage) picked.total grade rates cost phase₁ wave₁
        (fun i => (by norm_num : (0:ℝ) < 1/2).trans_le (bounds i).1)
        (fun i => (aggregate i).1) (renew order arity selected rules) ?_
      intro gain limit
      let g := fun (i : ↥E₀.labels) (l : Fin (Fintype.card (E₀.chargedGridIndex R i step))) θ => gain ⟨i,l⟩ * shape i l θ
      have high (i l θ) : g i l θ ≤ 2 :=
        (mul_le_mul_of_nonneg_right (limit ⟨i,l⟩) (range₁ i l θ).1).trans
          (mul_le_of_le_one_right (by norm_num) (range₁ i l θ).2)
      obtain ⟨ok,run⟩ := buy g high
      have same : (fun i l => (weighted i l).reweight (fun _ => gain ⟨i,l⟩)) =
          (fun i l => (nextGrid i l).reweight (g i l)) := by
        funext i l
        exact registered_primary_point_product (nextGrid i l) (shape i l) (gain ⟨i,l⟩)
          (fun θ => (range₁ i l θ).1)
      let installed₁ := (⟨originalSiteLatticeWeight atoms
        (fun i l => (weighted i l).reweight (fun _ => gain ⟨i,l⟩))
        (fun _ => (d₀:ℝ)^2),sampledPrimaryLabel⟩ : MixedPhysicalWeight (ℕ⊕ℕ) n M)
      have eq : installed₁ = (⟨originalSiteLatticeWeight atoms
          (fun i l => (nextGrid i l).reweight (g i l)) (fun _ => (d₀:ℝ)^2),
          sampledPrimaryLabel⟩ : MixedPhysicalWeight (ℕ⊕ℕ) n M) := by
        unfold installed₁
        rw [same]
      refine ⟨?_,?_⟩
      · obtain ⟨p,sel,carr⟩ := ok
        exact ⟨p,sel.trans eq.symm,carr⟩
      · intro j y hy o z hz
        let width₁ : {t:ℝ//0<t} :=
          ⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
        change observed.observedVelocityWindow installed₁ o (quarticFeedbackSourceOrder grade depth j)
          width₁ cost.primary (par.β+par.η) 0 z
        rw [eq]
        exact run o (quarticFeedbackSourceOrder grade depth j) width₁ cost.primary (par.β+par.η)
          0 z (windows₁ j y hy o z hz).2
    have commonChoice := E₀.registered_angular_choice (codim:=criticalDim n-n) R dual basis
      order step atoms (p stage) (q stage) scalar par nextGrid prim u (N stage) picked.total
      grade rates cost phase₁ wave₁
      (fun j => registered_trial_margin stage state.positive cheap (u j) (close j))
      solve means.2.2.1 shaped
    refine ⟨support,?_,trial,compare,shaped,commonChoice,?_,?_⟩
    · intro a transit y hy room chartFee tariff rawCost w i
      have upper := registered_fine_primary_gain_solved es close
      refine E₀.registered_raw_shift_purchase R order step d₀ atoms prim nextGrid u
        (fun j => (pos j).le) upper i (receipts i.val).2.2.1 phase₁ wave₁ a w rawCost
        (par.β+par.η) (quarticFeedbackSourceOrder grade depth 0) d₀ cost.primary
        (fun z hz => velocity.2 a transit y hy room (own i.val) z hz) ?_
      intro newGain boundedGain z hz
      obtain ⟨_,_,_,_,_,_,_,_,_,speeds₁⟩ := fullTable newGain boundedGain
      exact (speeds₁ 0 x band (own i.val) z hz).2
    refine E₀.registered_angular_tests (codim:=criticalDim n-n) R dual basis order step atoms prim
      (p stage) (q stage) scalar par u (N stage) (registeredNodeSignalPrice site quote.«λ» value rp)
      value (rightFee stage (integralPrice stage)/α) M₀ picked.entry picked.total grade rates cost
      phase₁ wave₁ means.2.1 means.2.2.2.1 (renew order arity selected rules) nextGrid
      ?_ support.1 support.2.1 support.2.2.1
    intro newGain boundedGain
    obtain ⟨_,_,_,_,_,_,_,_,primary₁,speeds₁⟩ := fullTable newGain boundedGain
    exact ⟨primary₁,fun j y hy o z hz => (speeds₁ j y hy o z hz).2⟩
    intro gain upper base revised elected F H layout₁ enum source mag full price B
    have fullPositive : 0 < full := by
      change 0 < order₁+registeredFineMoments par
      dsimp only [order₁]
      omega
    have fullOrder : full+1 ≤ registeredFineNeed (M:=M) par := by
      have visits := registered_fine_visit_order (registeredFineSlots visitIds)
        (registeredFineMoments par) order₁ L₀ (0 : Fin (L₀+1))
      change order₁+registeredFineMoments par+1 ≤ _
      dsimp only [order₁] at visits ⊢
      rw [gradeEq] at visits ⊢
      exact (Nat.succ_le_succ visits.1).trans (highRank.2.2 0)
    have slotVisits (s : Fin U.weight.count) :
        let chartIdx := own (groups s).val
        let tab := WeightCarrierTable.integer elected.weight elected.label
          (observed.phase chartIdx) (observed.wavelength chartIdx)
        let fullClock := fun z => fullIntegerVelocityOperators tab (site.chart chartIdx) z (some s)
        (R (groups s).val).RegisteredActualVisitSlot (src s).center d₀ L₀ visitOrder visitBill
          positionPrice (flightGate stage) (registeredFineNeed (M:=M) par+1)
          (α^2) (max weightL 1) value Ksupport (rowCost stage+1)
          (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))
          (min B count) (mag s) fullClock := by
      intro chartIdx tab fullClock
      let i := (enum s).1.1
      let l := (enum s).1.2
      let j := (enum s).2.2
      let loc₁ := index i l
      let mark := (atoms i l).point j
      let c₁ := physicalLatticeSite (step:ℝ) loc₁.2.val
      let packet₁ := (R i.val).packet
      let field := packet₁.original loc₁.1
      let ξ := field.frequency (c₁,field.offset c₁+packet₁.samplingRadius • (packet₁.key loc₁.1 mark).val)
      obtain ⟨guard,U₁,V₁,eu,ev,fiber,_,perCell⟩ := pricedRaw i l mark ⟨j,rfl⟩
      have node := nodes.1 (number.symm s)
      rw [number.apply_symm_apply] at node
      have center₁ : (src s).center = c₁ := node.2.1
      have address : geo s = (own i.val,c₁,ξ) :=
        (Endpoint.charged_grid_ordinary_address (site:=site) (owner:=own)
          (tensor:=registeredMaterialTensor n) (met:=registeredStressCoordinateMetric n)
          (H:=liveCore) (r:=r*state.amplitude^par.β)
          (law:=fun _ => nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
          (body:=fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
          R E₀ order step d₀ atoms s).1
      have own₁ : (src s).source = own i.val := (held.2 s).1
      have frequency₁ : (src s).frequency = ξ :=
        (held.1 s).2.2.2.1.trans (congrArg (fun p => p.2.2) address)
      obtain ⟨_,_,⟨region,opened,bodyRegion,clock⟩,read⟩ :=
        (registered_fine_primary_clock atoms fresh revised site d₀).2.2.2.2 src other later s
      change EqOn ((WeightCarrierTable.integer elected.weight elected.label
        (observed.phase (src s).source) (observed.wavelength (src s).source)).phase s)
        (materialIntegerPhase (Finsupp.single () (2:ℤ))
          (fun _ : Unit => fun z => (src s).frequency (z-(src s).center))
          (fun _ : Unit => (registeredPrimaryWidth d₀:ℝ)^2)) region at clock
      rw [own₁,frequency₁,center₁] at clock
      have covers : ∀ q, guard q ⊆ region := by
        intro q z hz
        apply bodyRegion
        rw [(held.2 s).2.1]
        obtain ⟨_,_,_,_,_,_,_,home,_⟩ := perCell q
        exact home hz
      have installed := (fullTable gain upper).1 s
      rw [center₁]
      exact fiber.slot U s (observed.phase chartIdx) (observed.wavelength chartIdx)
        (mag s) (F s) (H s) (elected.weight.realSmooth s) installed.2.1 installed.2.2
        region opened covers
        (fun z hz => (congrFun (read chartIdx).2.1 z).symm.trans (clock hz))
        fullClock ((read chartIdx).2.2 (site.chart chartIdx))
    refine ⟨fullTable gain upper,slotVisits,?_⟩
    have rateEq : (cost.primaryCount.coefficient:ℝ) = ((tags*slots stage:ℕ):ℝ)*9^n := by
      change ((samplingGridCountRate n (tags*slots stage) 2
        (fun _ : Unit => d) (fun _ => power)).coefficient:ℝ) = _
      rw [samplingGridCountRate_coefficient]
      norm_num
    have counted (x : M) :
        ((registeredFineReplaceActive Finset.univ F H x).card:ℝ) ≤
          (cover.countRate:ℝ)*observed.amplitude^(-(cover.loss:ℝ)) := by
      rw [amount,loss]
      have measured : ((registeredFineReplaceActive Finset.univ F H x).card:ℝ) ≤
          ((slots stage):ℝ)*(B*8*(cost.primaryCount.coefficient:ℝ)*site.amplitude^(-((n:ℝ)*2*par.β))) := by
        rw [rateEq]
        exact (withCount gain upper).2.1 x
      exact measured.trans (registered_actual_primary_absorb par
        (Fintype.card (↥data.indices)) (slots stage) d power dimensionPos
        cost.primaryCount.coefficient site.positive enteredHere)
    let coverR := registeredActualPrimaryCover observed elected source
      (fun s => (src s).body) rfl (withCount gain upper).2.2.2.1
      cover.countRate cover.loss counted
    refine ⟨coverR,rfl,rfl,rfl,?_,?_,(withCount gain upper).2.2.2.2,?_,?_⟩
    · exact registered_actual_primary_body_image observed elected source
        (fun s => (src s).body) (withCount gain upper).2.2.2.1
    · intro s
      exact ⟨rfl,(held.1 s).2.1.trans (held.1 s).1,
        (held.1 s).2.2.1,(held.1 s).2.2.2.1,inter_subset_left⟩
    · intro V Z i two three Gnew
      have spec := RegisteredGridSpectrum.on_rooms_spec observed elected V Z i
        coverR.hasLetterOrder two three origin part inside
      have sourceEq (t) : Gnew.palette t = occupiedFeedbackPalette elected V Z i (cellRoom t) :=
        (spec.2.2 t).2
      have newBody (t) : Gnew.body t = physicalGridSourceBody site.atlas site.center site.scale
          origins baseWidth (Gnew.origin t) (idx t) := body t
      refine ⟨overlap,newBody,masks,sourceEq,?_,?_⟩
      · intro weights mean modes single mixed out
        have placed := registered_split_mode_windows observed Gnew origins baseWidth idx
          funded.2.2.2.1 (fun c _ hx => newBody c ▸ hx) modes single mixed
        exact ⟨Gnew.hasLetterOrder weights mean modes,
          Gnew.output_carried weights mean modes window
            (fun c => occupiedFeedbackPalette elected V Z i (cellRoom c))
            (fun c _ hx => sourceEq c ▸ hx) placed.2.1⟩
      intro second third
      refine ⟨?_,?_⟩
      · refine RegisteredGridSpectrum.roomPaletteBound_of_supports site phase₁ wave₁ Gnew coverR
          cellRoom window window second third (fun t _ ht => sourceEq t ▸ ht) ?_
        intro z Bx
        let A := returnSourceRegion cellRoom window (returnSourceRegion cellRoom window Bx)
        let factor := registeredActualPaletteFactor n (Fintype.card (↥data.indices))
          (4*registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩)
        have lifted : ((elected.occupiedModes A).card:ℝ) ≤
            ((U.occupiedModes (returnSourceRegion cellRoom window A)).card:ℝ)*((slots stage):ℝ) := by
          exact_mod_cast (withCount gain upper).2.2.1 A
        change ((elected.occupiedModes A).card:ℝ) ≤
          (cover.countRate:ℝ)*site.amplitude^(-(cover.loss:ℝ))
        refine lifted.trans ?_
        rw [amount,loss]
        have spatial : ((U.occupiedModes (returnSourceRegion cellRoom window A)).card:ℝ) ≤
            (factor:ℝ)*(((tags*slots stage:ℕ):ℝ)*9^n)*site.amplitude^(-((n:ℝ)*2*par.β)) :=
          fourCount z
        have measured : ((U.occupiedModes (returnSourceRegion cellRoom window A)).card:ℝ)*((slots stage):ℝ) ≤
            ((slots stage):ℝ)*((factor:ℝ)*(cost.primaryCount.coefficient:ℝ)*site.amplitude^(-((n:ℝ)*2*par.β))) := by
          rw [rateEq]
          exact (mul_le_mul_of_nonneg_right spatial (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
        exact measured.trans (registered_actual_palette_absorb par (Fintype.card (↥data.indices))
          (slots stage) (4*registeredAtlasMeshPrice site.atlas ⟨site.window,site.closed,site.inside⟩)
          d power dimensionPos cost.primaryCount.coefficient site.positive enteredPaletteHere)
      · have labelData : ∀ a : Fin Gnew.count,
            let c := mixedGridCell Gnew.labels a
            let m := mixedGridLabel Gnew.labels a
            let largeOrigins := fun _ : (↥data.indices) =>
              nativeGridCenter (origins (origin c)) baseWidth (idx c)
            let zero := fun _ : Fin n => (0:ℤ)
            nativeGridCenter (largeOrigins (origin c)) b zero =
              nativeGridCenter (origins (origin c)) baseWidth (idx c) ∧
            (physicalGridSourceBody site.atlas site.center site.scale
              largeOrigins b (origin c) zero).Nonempty ∧
            m ∈ integerPrimaryWords
              (fourierCellPrimaryPalette observed U cover (origin c)
                (nativeGridPaletteWindow observed largeOrigins b (origin c) zero)) (i.val+2) ∧
            ∀ slot : Fin U.weight.count, Sum.inl slot.val ∈ m.support →
              (∃ z ∈ nativeGridPaletteWindow observed largeOrigins b (origin c) zero,
                (observed.chart (origin c)).symm z ∈
                  (observed.chart (cover.source slot)).symm '' cover.body slot) ∧
              ∀ z ∈ Metric.closedBall
                  (nativeGridCenter (origins (origin c)) baseWidth (idx c)) (materialGridRadius n baseWidth),
                ChargedLatticeLetterAt site (own (groups slot).val)
                  (R (groups slot).val).center (src slot).center (v:ℝ)
                  (A*((2*(n+1:ℝ))*(b:ℝ)))
                  (Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/site.amplitude^par.β)))
                  ((site.chart (origin c)).symm z) := by
          intro a c m largeOrigins zero
          have carry (o : ↥data.indices) : tsupport (observed.atlas.part o) ⊆ observed.window o :=
            (registered_part_carried atlas chart data.charted o).trans ((covering o).trans interior_subset)
          have roomFit : 4*(baseRadius+A*(A*(2*baseRadius)+2*baseRadius)) ≤ (b:ℝ) := by
            rw [bigEq]
            dsimp only [baseRadius,big,factor]
            exact le_of_eq (by ring)
          have selected : m ∈ selectedReturnWordSet (Gnew.palette c) (i.val+2)
              (Gnew.body c) (observed.forcing elected V Z i (Gnew.origin c)) :=
            (mixedGridIndex Gnew.labels a).2.property
          rw [sourceEq c,newBody c] at selected
          obtain ⟨eqLarge,largeLive,admitted⟩ :=
            registered_actual_selected_word_window observed U elected V Z cover coverR
            (fun _ => rfl) carry origins baseWidth origin idx funded.2.2.2.1 δ₀ A hA atlasCompare
            chart data.charted covering b fits i c path roomFit (withCount gain upper).2.2.2.2
            second third m selected
          refine ⟨eqLarge,largeLive,admitted,?_⟩
          intro slot hs
          have hit := registered_actual_primary_letter_hit cover (fun _ => rfl) (origin c)
            (nativeGridPaletteWindow observed largeOrigins b (origin c) zero) (i.val+2) m admitted slot hs
          refine ⟨hit,?_⟩
          intro z hz
          have ann : 0 ≤ A := zero_le_one.trans hA
          have radiusNN : 0 ≤ baseRadius := by
            change 0 ≤ ((n:ℝ)+1)*(baseWidth:ℝ)
            exact mul_nonneg (by positivity) baseWidth.property.le
          have twiceNN : 0 ≤ 2*baseRadius := mul_nonneg (by norm_num) radiusNN
          have spreadNN : 0 ≤ A*(A*(2*baseRadius)+2*baseRadius) :=
            mul_nonneg ann (add_nonneg (mul_nonneg ann twiceNN) twiceNN)
          have smallRadius : (baseWidth:ℝ) ≤ baseRadius := by
            change (baseWidth:ℝ) ≤ ((n:ℝ)+1)*(baseWidth:ℝ)
            nlinarith only [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) baseWidth.property.le]
          have smallLarge : (baseWidth:ℝ) ≤ (b:ℝ) := smallRadius.trans
            ((show baseRadius ≤ 4*baseRadius by linarith only [radiusNN]).trans
              ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right spreadNN)
                (by norm_num : (0:ℝ) ≤ 4)).trans roomFit))
          have radiusBound : materialGridRadius n baseWidth ≤ materialGridRadius n b :=
            mul_le_mul_of_nonneg_left smallLarge (add_nonneg (Real.sqrt_nonneg _) zero_le_one)
          have largeBall : z ∈ Metric.closedBall (nativeGridCenter (largeOrigins (origin c)) b zero)
              (materialGridRadius n b) := by
            rw [eqLarge]
            exact Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hz).trans radiusBound)
          have smallBody : cover.body slot ⊆ Metric.closedBall (src slot).center
              (Real.sqrt (n:ℝ)*((d₀:ℝ)*(2/site.amplitude^par.β))) := by
            rw [(held.1 slot).2.2.1]
            exact reach slot
          have node := nodes.1 (number.symm slot)
          rw [number.apply_symm_apply] at node
          have atCenter : (src slot).center ∈ Metric.closedBall (R (groups slot).val).center
              (E₀.width (groups slot).val) := by
            rw [node.1,node.2.1]
            exact node.2.2.2.1
          exact E₀.charged_lattice_letter_at R phase₁ wave₁ cover src geo groups held v bumps
            (fun i => by rw [widths i.val]; linarith only [v.property])
            δ₀ A hA atlasCompare carry largeOrigins b (origin c) zero collar₁ mesh
            slot hit largeLive fits z largeBall _ smallBody atCenter
        refine ⟨labelData,?_⟩
        intro N
        have buy (c : ↥cuts) := registered_actual_owner_grid_price site N baseWidth
          oneBase funded.2.2.2.1 origins (origin c) (idx c)
        choose θ smoothθ flatθ pricesθ using buy
        refine ⟨θ,fun c => ⟨smoothθ c,flatθ c⟩,?_⟩
        intro a c W₀ mask₀ slot hs
        have letterSelected : mixedGridLabel Gnew.labels a ∈ selectedReturnWordSet (Gnew.palette c)
            (i.val+2) (Gnew.body c) (observed.forcing elected V Z i (Gnew.origin c)) :=
          (mixedGridIndex Gnew.labels a).2.property
        obtain ⟨z,hz,_⟩ := (selectedReturnWordSet_spec letterSelected).2.2.2
        rw [newBody c] at hz
        have live : (tsupport mask₀).Nonempty := by
          obtain ⟨p,hp,_⟩ := hz
          exact ⟨p,hp⟩
        have win : W₀ ⊆ site.window (own (groups slot).val) := by
          rintro _ ⟨z,hz,rfl⟩
          exact (((labelData a).2.2.2 slot hs).2 z (Metric.ball_subset_closedBall hz)).ownerWindow
        have ownerPrice := pricesθ c (own (groups slot).val) live win
        refine ⟨ownerPrice,?_⟩
        let anchor := (site.chart (origin c)).symm z
        have atCell : anchor ∈ tsupport mask₀ := by
          change anchor ∈ tsupport (physicalGridMask site.atlas site.center site.scale
            origins baseWidth (origin c) (idx c))
          rw [← physicalGridSourceBody_inverse_image site origins baseWidth (origin c) (idx c)]
          exact ⟨z,hz,rfl⟩
        have footprint := ((labelData a).2.2.2 slot hs).2 z (Metric.ball_subset_closedBall
          (physicalGridSourceBody_ball site origins baseWidth (origin c) (idx c) hz))
        have nearAnchor : _root_.Dist.dist (site.chart (own (groups slot).val) anchor)
            (R (groups slot).val).center ≤ E₀.width (groups slot).val/2 := by
          refine footprint.toRoom.trans ?_
          rw [widths (groups slot).val]
          linarith only [mesh]
        have carry (o : ↥data.indices) : tsupport (site.atlas.part o) ⊆ site.window o :=
          (registered_part_carried atlas chart data.charted o).trans ((covering o).trans interior_subset)
        have projection := registered_actual_projection_window (site:=site) (owner:=own)
          (Host:=liveCore) (h:=criticalDim n-n) (tensor:=registeredMaterialTensor n)
          (met:=registeredStressCoordinateMetric n) (rad:=r*state.amplitude^par.β)
          (law:=fun _ => nativeRadialLaws (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
          (body:=fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
          R E₀ (groups slot) par funded v scale (widths (groups slot).val).ge carry
          origins (origin c) (idx c) N (θ c) anchor atCell nearAnchor win ownerPrice
        have projectionPrices : RegisteredActualProjectionPrices site par (R (groups slot).val).packet
            (quarticFeedbackSourceOrder grade depth 0) (rowCost stage+1)
            (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage)) anchor := by
          unfold RegisteredActualProjectionPrices
          intro mesh₀ cmp r₀ O₀ m hm width₀ fits₀
          obtain ⟨_,_,_,_,_,_,_,_,_,window₀,_⟩ := projection
          have boughtWidth : (width₀:ℝ) ≤ 2*(128*(v:ℝ)) := fits₀.trans (by
            change 2*(baseWidth:ℝ) ≤ 2*(128*(v:ℝ))
            linarith only [narrow,v.property])
          exact registered_actual_projection_price site (own (groups slot).val)
            (R (groups slot).val).packet (R (groups slot).val).metric_eq
            (projectionRows (groups slot).val) m (hm.trans projectionOrder) width₀ boughtWidth
            O₀ Metric.isOpen_ball (window₀.trans inter_subset_left)
        have slotMoment := registered_actual_slot_moment_bound site par band A hA b bigEq (src slot).center
          (site.chart (own (groups slot).val) anchor) footprint.toLattice
        refine ⟨anchor,atCell,projection,slotMoment,?_,?_⟩
        · exact registered_actual_nested_gates site par N (own (groups slot).val)
            mask₀ (θ c) anchor ownerPrice projection
        · obtain ⟨_,_,_,_,_,_,_,_,_,speeds₁⟩ := fullTable gain upper
          have rowPrices := registered_actual_primary_row_prices site phase₁ wave₁ elected par
            (quarticFeedbackSourceOrder grade depth 0) N slot (own (groups slot).val)
            mask₀ anchor cost.primary rfl carry oneBase ownerPrice projection
            (fun o z hz => (speeds₁ 0 (blockExponent stage) (Or.inl rfl) o z hz).2)
          have kernelSource : RegisteredActualDoubleKernelSource site (own (groups slot).val)
              (R (groups slot).val).packet elected src other wave₁ slot mask₀ (src slot).center d₀ := by
            obtain ⟨_,weights,_⟩ := fullTable gain upper
            obtain ⟨_,_,_,_,_,_,_,compact,_,_,_,_,cut,_⟩ := ownerPrice
            obtain ⟨_,_,_,_,_,_,held,under,_,window,_⟩ := projection
            exact registered_actual_primary_kernel_source site (own (groups slot).val)
              (R (groups slot).val).packet elected src other wave₁ rfl (fun a => (weights a).1)
              slot mask₀ (src slot).center d₀ (contDiffOn_univ.mp cut.smooth) compact
              (held.trans (under.trans window))
          have firstUnit := registered_actual_primary_unit_offset_prices site phase₁ wave₁ elected par
            (quarticFeedbackSourceOrder grade depth 0) N slot (own (groups slot).val)
            mask₀ anchor cost.primary (src slot).center d₀ 1 rowPrices le_rfl (by simpa only [one_mul] using dLe)
          have secondUnit := registered_actual_primary_unit_offset_prices site phase₁ wave₁ elected par
            (quarticFeedbackSourceOrder grade depth 0) N slot (own (groups slot).val)
            mask₀ anchor cost.primary (src slot).center (registeredPrimaryWidth d₀) 2 rowPrices
            (by norm_num) secondWidth
          have pricedKernel := registered_actual_priced_kernel_source site par (own (groups slot).val)
            (R (groups slot).val).packet elected src other wave₁ slot mask₀ anchor cost.primary
            (quarticFeedbackSourceOrder grade depth 0) N (quarticFeedbackSourceOrder grade depth 0)
            (rowCost stage+1) (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))
            (src slot).center d₀ 1 kernelSource firstUnit projectionPrices
            (dLe.trans (le_mul_of_one_le_left baseWidth.property.le (by norm_num : (1:ℝ) ≤ 2))) (by
              obtain ⟨_,_,_,_,_,_,held,under,_⟩ := projection
              exact held.trans under)
          have highProjection : RegisteredActualProjectionPrices site par (R (groups slot).val).packet
              (full-1) (rowCost stage+1)
              (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage)) anchor := by
            unfold RegisteredActualProjectionPrices
            intro mesh₀ cmp r₀ O₀ m hm width₀ fits₀
            obtain ⟨_,_,_,_,_,_,_,_,_,window₀,_⟩ := projection
            have boughtWidth : (width₀:ℝ) ≤ 2*(128*(v:ℝ)) := fits₀.trans (by
              change 2*(baseWidth:ℝ) ≤ 2*(128*(v:ℝ))
              linarith only [narrow,v.property])
            exact registered_actual_projection_price site (own (groups slot).val)
              (R (groups slot).val).packet (R (groups slot).val).metric_eq
              (highProjectionRows (groups slot).val (registeredFineNeed (M:=M) par) le_rfl)
              m (by omega) width₀ boughtWidth O₀ Metric.isOpen_ball (window₀.trans inter_subset_left)
          have fullPrice : RegisteredActualFullKernelPrice site par (own (groups slot).val)
              (R (groups slot).val).packet elected src other wave₁ slot mask₀ anchor
              (((massCap*reply.intensity:ℝ≥0):ℝ)*(B*price)) (full-1) N (rowCost stage+1)
              (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))
              (src slot).center d₀ := by
            apply registered_actual_full_kernel_price site par (own (groups slot).val)
              (R (groups slot).val).packet elected src other wave₁ slot mask₀ anchor
              (((massCap*reply.intensity:ℝ≥0):ℝ)*(B*price)) (full-1) N (rowCost stage+1)
              (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))
              (src slot).center d₀ rfl highProjection dLe ownerPrice projection
            intro m hm
            obtain ⟨_,_,_,_,_,rowsHi,_⟩ := fullTable gain upper
            have paid := (rowsHi slot).2 m (by omega)
            have clock := (((registered_fine_primary_clock atoms fresh revised site d₀).2.2.2.2
              src other later slot).2.2.2 (source slot)).2.2
            exact ⟨ForcingJet.congr (site.chart (source slot)).open_target Subset.rfl paid.1
                (fun y _ => congrArg Prod.fst (clock (site.chart (source slot)) y)),
              ForcingJet.congr (site.chart (source slot)).open_target Subset.rfl paid.2
                (fun y _ => congrArg Prod.snd (clock (site.chart (source slot)) y))⟩
          have projectedVisits : (R (groups slot).val).RegisteredActualProjectedVisits
              par elected src other wave₁ slot mask₀ anchor (src slot).center d₀ L₀ visitOrder visitBill
              positionPrice (flightGate stage) (registeredFineNeed (M:=M) par+1)
              (α^2) (max weightL 1) value Ksupport (rowCost stage+1)
              (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))
              (min B count) (mag slot) N := by
            unfold OriginalSpatialSiteRoom.RegisteredActualProjectedVisits
            intro actual₀ chart₀ source₀ tab₀ clock₀ proj₀ mesh₀ cmp₀ radius₀ O₀
            obtain ⟨_,_,_,_,_,_,_,compact₀,_,_,_,_,cut₀,_,_⟩ := ownerPrice
            obtain ⟨_,_,_,_,_,_,held₀,under₀,_,window₀,_⟩ := projection
            have cut : ForcingJet N d₀ O₀ O₀ source₀
                (registeredOldCellJetPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N) := by
              simpa only [max_eq_left ((div_le_one baseWidth.property).mpr dLe),one_pow,one_mul] using
                cut₀.change_width (v:=d₀) (le_rfl : N ≤ N) (subset_univ O₀) (subset_univ O₀)
            have overlapNN : 0 ≤ min B count := le_min
              (by unfold B registeredClosedMultiplicity; positivity)
              (Real.rpow_nonneg site.positive.le _)
            refine (slotVisits slot).source vNN billNN overlapNN source₀ proj₀ O₀ Metric.isOpen_ball
              (window₀.trans inter_subset_right) compact₀ (held₀.trans under₀) cut
              (fun m => registeredActualProjectionPrice n m (rowCost stage+1)
                (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))) ?_
            intro m hm
            have smallFit : (v:ℝ) ≤ 2*t := by
              change t/128 ≤ 2*t
              linarith only [show 0 < t/128 from v.2]
            exact registered_actual_projection_price site (own (groups slot).val)
              (R (groups slot).val).packet (R (groups slot).val).metric_eq
              (highOwnerGeometry (groups slot).val).1 m (by omega) d₀
              (dLe.trans (narrow.trans smallFit)) O₀ Metric.isOpen_ball (window₀.trans inter_subset_left)
          refine ⟨rowPrices,
            registered_actual_primary_offset_prices site phase₁ wave₁ elected par
              (quarticFeedbackSourceOrder grade depth 0) N slot (own (groups slot).val)
              mask₀ anchor cost.primary (src slot).center d₀ rowPrices firstSquare,
            registered_actual_primary_offset_prices site phase₁ wave₁ elected par
              (quarticFeedbackSourceOrder grade depth 0) N slot (own (groups slot).val)
              mask₀ anchor cost.primary (src slot).center (registeredPrimaryWidth d₀) rowPrices secondSquare,
            firstUnit,secondUnit,kernelSource,projectionPrices,pricedKernel,fullPrice,projectedVisits,?_⟩
          let keyNode : Key := ⟨0,number.symm slot⟩
          let packet := (R (groups slot).val).packet
          let jSlot : Fin packet.count := keyNode.2.2.1.1
          let mark : packet.commonBody := radialMomentCommonRead packet.sheet packet.arity
            (arity (groups slot)) (selected (groups slot)) (draw keyNode)
          let sampled := packet.key jSlot mark
          have node := nodes.1 (number.symm slot)
          rw [number.apply_symm_apply] at node
          let ξ := (packet.original jSlot).frequency ((src slot).center,
            (packet.original jSlot).offset (src slot).center+packet.samplingRadius • sampled.val)
          have address : geo slot = (own (groups slot).val,(src slot).center,ξ) := by
            unfold ξ
            rw [node.2.1]
            exact (Endpoint.charged_grid_ordinary_address (site:=site) (owner:=own)
              (tensor:=registeredMaterialTensor n) (met:=registeredStressCoordinateMetric n)
              (H:=liveCore) (r:=r*state.amplitude^par.β)
              (law:=fun _ => nativeRadialLaws
                (fun _ k => (volume : Measure (NativeMarkSource 96 k))))
              (body:=fun _ => nativeRadialBodies (fun _ k => nativeSamplingUnitBall k))
              R E₀ order step d₀ atoms slot).1
          have frequency : (src slot).frequency = ξ :=
            (held.1 slot).2.2.2.1.trans (congrArg (fun p => p.2.2) address)
          have centerIn : (src slot).center ∈ packet.window := by
            rw [node.2.1]
            exact (samples keyNode).2.1
          have roomCenter : (src slot).center ∈ Metric.closedBall (R (groups slot).val).center
              (E₀.width (groups slot).val) := by
            rw [node.2.1]
            exact (samples keyNode).1
          have separated : Endpoint.SpectralSeparated
              (packet.fieldRatio jSlot (src slot).center sampled) (site.amplitude^par.η) := by
            rw [node.2.1]
            exact (samples keyNode).2.2.1
          have rank : Module.finrank ℝ (mixedStressPencil (R (groups slot).val).normal.stress
              ((R (groups slot).val).normal.row (src slot).center)
              ((packet.original jSlot).frequency ((src slot).center,
                (packet.original jSlot).offset (src slot).center+packet.samplingRadius • sampled.val))).ker = 2 := by
            rw [node.2.1]
            exact (samples keyNode).2.2.2
          let χ := (site.chart (own (groups slot).val)).target.indicator
            ((θ c) ∘ ((site.chart (own (groups slot).val)).symm : X → M))
          obtain ⟨_,_,_,_,maskSupport,_,gateSupport,_,compactGate,_,gateFlat,_,_,gateJet,_⟩ := ownerPrice
          obtain ⟨_,_,_,_,radiusPositive,_,_,_,home,window,_,gates⟩ := projection
          have gateHeld := (gates χ gateSupport).2.1
          have std : packet.basis = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis :=
            (traces (groups slot).val).basis_eq (anchors:=bank) (q:=data.p)
          have gaussian : packet.PolynomialGaussianBounds packet.samplingRadius quote.«λ» value := by
            change (R (groups slot).val).packet.PolynomialGaussianBounds
              (R (groups slot).val).packet.samplingRadius quote.«λ» value
            rw [(R (groups slot).val).sample_eq]
            exact (mass (groups slot).val).2.1
          have fixedMetric : ∀ z ∈ packet.window ∩ (site.chart (own (groups slot).val)).target,
              (R (groups slot).val).normal.metric z = (R (groups slot).val).normal.metric (src slot).center := by
            intro z _
            rw [(R (groups slot).val).metric_eq]
          obtain ⟨_,_,gramPositive,paidGeometry⟩ := ownerGeometry (groups slot).val
          have carrierSame := registered_actual_primary_carrier src other later d₀ slot
            (own (groups slot).val) (src slot).center ξ (src slot).body
            (held.2 slot).1 rfl frequency (Subset.refl _)
          have forced : RegisteredActualForcedKernelSource site par (own (groups slot).val) packet elected
              src other wave₁ slot mask₀ anchor cost.primary (quarticFeedbackSourceOrder grade depth 0) N
              (quarticFeedbackSourceOrder grade depth 0) (rowCost stage+1)
              (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))
              (src slot).center d₀ 1 quote.«λ» value (site.amplitude^par.η) rp vNN jSlot centerIn sampled χ := by
            apply registered_actual_forced_kernel_source site par (own (groups slot).val) packet elected
              src other wave₁ slot mask₀ anchor cost.primary (quarticFeedbackSourceOrder grade depth 0) N
              (quarticFeedbackSourceOrder grade depth 0) (rowCost stage+1)
              (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))
              (src slot).center d₀ 1 quote.«λ» value (site.amplitude^par.η) rp vNN jSlot centerIn sampled χ
              pricedKernel (fun z hz => (gateFlat z (maskSupport hz)).eq_of_nhds)
              (fun z hz => carrierSame (by rw [(held.2 slot).2.1]; exact home (gateHeld hz)))
            intro m mN mJ seed mesh₀ cmp r₀ basis₀ ids₀ fee₀
            have lowCut : ForcingJet (m+1) baseWidth univ univ χ
                (registeredOldCellJetPrice site.atlas ⟨site.window,site.closed,site.inside⟩ N) := by
              simpa only [div_self baseWidth.property.ne',max_self,one_pow,one_mul] using
                gateJet.change_width (v:=baseWidth) mN (Subset.refl univ) (Subset.refl univ)
            exact packet.registered_actual_seed_solve (J:=m) std jSlot (src slot).center centerIn sampled basis₀
              rp vNN (Real.rpow_pos_of_pos site.positive _) separated gaussian χ compactGate
              (window.trans inter_subset_left)
              (fun _ hz => ((E₀.buffer (groups slot).val).2 (home hz)).1) gateHeld fixedMetric paidGeometry
              (Nat.succ_le_succ (mJ.trans_eq actualSourceOrder)) v.property gramPositive
              (contDiffOn_univ.mp gateJet.smooth) lowCut rank d₀ (dLe.trans oneBase)
              (site.chart (own (groups slot).val) anchor)
              (Metric.mem_ball_self (by linarith only [radiusPositive])) seed
          have fullForced := registered_actual_full_forced_kernel_source site par
            (own (groups slot).val) packet elected src other wave₁ slot mask₀ anchor cost.primary
            (quarticFeedbackSourceOrder grade depth 0) N (quarticFeedbackSourceOrder grade depth 0)
            (rowCost stage+1) (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))
            (src slot).center d₀ 1 quote.«λ» value (site.amplitude^par.η) rp vNN jSlot centerIn sampled χ
            (((massCap*reply.intensity:ℝ≥0):ℝ)*(B*price)) (full-1) forced fullPrice
          obtain ⟨_,_,_,highGeometry⟩ := highOwnerGeometry (groups slot).val
          have fullIterated : RegisteredActualFullIteratedKernelSource site par (own (groups slot).val)
              packet elected src other wave₁ slot mask₀ (θ c) anchor cost.primary
              (quarticFeedbackSourceOrder grade depth 0) N (quarticFeedbackSourceOrder grade depth 0)
              (rowCost stage+1) (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))
              (src slot).center d₀ 1 quote.«λ» value (site.amplitude^par.η) rp vNN jSlot centerIn sampled
              (((massCap*reply.intensity:ℝ≥0):ℝ)*(B*price)) (full-1) := by
            apply registered_actual_full_iterated_kernel_source site par (own (groups slot).val)
              packet elected src other wave₁ slot mask₀ (θ c) anchor cost.primary
              (quarticFeedbackSourceOrder grade depth 0) N (quarticFeedbackSourceOrder grade depth 0)
              (rowCost stage+1) (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))
              (src slot).center d₀ 1 quote.«λ» value (site.amplitude^par.η) rp vNN jSlot centerIn sampled
              (((massCap*reply.intensity:ℝ≥0):ℝ)*(B*price)) (full-1) fullForced
              (registered_actual_nested_gates site par N (own (groups slot).val) mask₀ (θ c) anchor
                ownerPrice projection)
              (fun z hz => carrierSame (by rw [(held.2 slot).2.1]; exact home (gateHeld hz)))
            intro m mN mJ mesh₀ cmp r₀ basis₀ ids₀ fee₀ cutoff cutPrice compact₀ inside₀ smooth₀ jets₀ seed
            exact packet.registered_actual_seed_solve (J:=m) std jSlot (src slot).center centerIn sampled basis₀
              rp vNN (Real.rpow_pos_of_pos site.positive _) separated gaussian cutoff compact₀
              (window.trans inter_subset_left)
              (fun _ hz => ((E₀.buffer (groups slot).val).2 (home hz)).1) inside₀ fixedMetric highGeometry
              (Nat.succ_le_succ (show m ≤ registeredFineNeed (M:=M) par by omega)) v.property gramPositive
              smooth₀ jets₀ rank d₀ (dLe.trans oneBase) (site.chart (own (groups slot).val) anchor)
              (Metric.mem_ball_self (by linarith only [radiusPositive])) seed
          have initialSource := registered_actual_initial_kernel_source site par (own (groups slot).val)
            packet elected src other wave₁ slot mask₀ (θ c) anchor cost.primary
            (quarticFeedbackSourceOrder grade depth 0) N (quarticFeedbackSourceOrder grade depth 0)
            (rowCost stage+1) (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))
            (src slot).center d₀ 1 quote.«λ» value (site.amplitude^par.η) rp vNN jSlot centerIn sampled
            (((massCap*reply.intensity:ℝ≥0):ℝ)*(B*price)) A
            (((massCap*reply.intensity:ℝ≥0):ℝ)*(B*|positionPrice|))
            order₁ L₀ d power (q stage) (material stage) (degrees stage)
            fullIterated (R (groups slot).val).tensor_eq (x:=x) rfl slotMoment (by dsimp only [price]; ring)
          have initialVisits := (R (groups slot).val).registered_actual_initial_visits par elected
            src other wave₁ slot mask₀ (θ c) anchor cost.primary
            (quarticFeedbackSourceOrder grade depth 0) N (quarticFeedbackSourceOrder grade depth 0)
            (rowCost stage+1) (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))
            (src slot).center d₀ 1 quote.«λ» value (site.amplitude^par.η) rp vNN jSlot centerIn sampled
            (((massCap*reply.intensity:ℝ≥0):ℝ)*(B*price)) A
            (((massCap*reply.intensity:ℝ≥0):ℝ)*(B*|positionPrice|))
            order₁ L₀ d power (q stage) (material stage) (degrees stage)
            visitOrder visitBill positionPrice (flightGate stage) (registeredFineNeed (M:=M) par+1)
            (α^2) (max weightL 1) Ksupport (min B count) (mag slot) rfl (by
              obtain ⟨_,_,_,_,_,_,held₀,under₀,_,window₀,_⟩ := projection
              exact held₀.trans (under₀.trans (window₀.trans inter_subset_right))) initialSource projectedVisits
          refine ⟨vNN,jSlot,mark,centerIn,rfl,rfl,frequency,carrierSame,forced,?_,fullForced,
            initialSource,initialVisits,?_⟩
          · apply registered_actual_iterated_kernel_source site par (own (groups slot).val) packet elected
              src other wave₁ slot mask₀ (θ c) anchor cost.primary (quarticFeedbackSourceOrder grade depth 0) N
              (quarticFeedbackSourceOrder grade depth 0) (rowCost stage+1)
              (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))
              (src slot).center d₀ 1 quote.«λ» value (site.amplitude^par.η) rp vNN jSlot centerIn sampled forced
              (registered_actual_nested_gates site par N (own (groups slot).val) mask₀ (θ c) anchor
                ownerPrice projection)
              (fun z hz => carrierSame (by rw [(held.2 slot).2.1]; exact home (gateHeld hz)))
            intro m mN mJ mesh₀ cmp r₀ basis₀ ids₀ fee₀ cutoff cutPrice compact₀ inside₀ smooth₀ jets₀ seed
            exact packet.registered_actual_seed_solve (J:=m) std jSlot (src slot).center centerIn sampled basis₀
              rp vNN (Real.rpow_pos_of_pos site.positive _) separated gaussian cutoff compact₀
              (window.trans inter_subset_left)
              (fun _ hz => ((E₀.buffer (groups slot).val).2 (home hz)).1) inside₀ fixedMetric paidGeometry
              (Nat.succ_le_succ (mJ.trans_eq actualSourceOrder)) v.property gramPositive
              smooth₀ jets₀ rank d₀ (dLe.trans oneBase) (site.chart (own (groups slot).val) anchor)
              (Metric.mem_ball_self (by linarith only [radiusPositive])) seed
          · intro sh
            apply MaterialHaarRoom.RegisteredActualProfilePrice.with_adjacent
            unfold MaterialHaarRoom.RegisteredActualProfilePrice
            intro m cutoff point radius fine seed dst U₁ V₁ a₁ b₁ total drift basisFee stepData
              field addr physical tests slotBook request amount reading w hw
            exact (profileBook sh vNN m
              (registeredMaterialInversePrice n (material stage) (rowCost stage) (inverseCost stage))).choose_spec.2
              bank R E₀ traces quote.«λ» (fun i => (mass i.val).2.1)
              (groups slot) jSlot (src slot).center roomCenter sampled (projectionRows (groups slot).val)
              par site.amplitude site.positive site.small 1 seed U₁ V₁ a₁ b₁ stepData reading
              (fun bad => (Nat.succ_ne_zero 0 bad).elim) w hw
    · intro Gzero a small c m
      have zeroBody (t) : Gzero.body t = physicalGridSourceBody site.atlas site.center site.scale
          origins baseWidth (Gzero.origin t) (idx t) := body t
      have insideCell := registered_fine_anchor_domain (site:=site) (phase:=phase₁) (wave:=wave₁)
        Gzero origins baseWidth idx zeroBody c
      obtain ⟨slot,inPalette,orient,live⟩ :=
        Gzero.quadratic_double_slot coverR rfl (fun _ => rfl) a small insideCell
      refine ⟨slot,inPalette,orient,live,?_,?_⟩
      · intro o z u v slotVelocity f
        exact registered_actual_double_source observed elected elected elected rfl slot o z u v
      · intro o z u v hz carrier slotVelocity
        exact registered_actual_double_entry site phase₁ wave₁ elected Gzero rfl a slot orient o z u v hz

#print axioms RegisteredRadialData.renewed_hermite_grid

set_option maxHeartbeats 210000000 in
/-- The Hermite motion and the first means for the retuned angular grids
are obtained from one call of the original motion theorem. -/
theorem _root_.CriticalEmbedding.Endpoint.original_metric_hermite_grid_renewed
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    let N := fun _ : ℕ => 7
    let J := fun k => quarticFeedbackBase (Checks.outputGrade (blockExponent (k+1)))
      (nativeGridFeedbackDepth n k) 0+3
    let ℓ := fun k => 2*nativeGridFeedbackDepth n k+1
    let ids := (exists_physical_double_rows_uniform_rectangle (n:=n) (M:=M)
      (Vg:=StressCoordinateModel n) (qFrame:=criticalDim n-n)).choose
    let reserve := fun k => registeredPrimaryReserve ids (N k) (J k) (ℓ k+1)
    let top := fun k => registeredPrimaryOrder ids (registeredPrimarySectionSlots ids)
      (N k) (J k) (ℓ k+1+1)
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.RenewedHermiteGrid book reserve (some top)
        (some (fun k par d power a material degree =>
          RegisteredHermiteBudget ids (N k) (J k) (ℓ k) par d power a material degree)) := by
  intro N J ℓ ids reserve top
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨data,book,bills,windows,pivots,actual,paid⟩ :=
    CriticalEmbedding.Endpoint.original_metric_hermite_grid_motion g dimension absent
  exact ⟨data,book,bills,windows,pivots,actual,data.renewed_hermite_grid (ids:=ids) book actual paid⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_hermite_grid_renewed

end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
