import CriticalEmbedding.Feedback.ActualFineLayers
import CriticalEmbedding.Feedback.ActualSpeed
import CriticalEmbedding.Feedback.PaidPalette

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

/-- The Taylor and signed column prices share their table with both
numerical entry tests. None of the fields depends on an amplitude. -/
structure RegisteredTableFee where
  charges : RegisteredTailCharges
  remainder : ℝ
  entry : ℝ
  charge : ℕ → ℝ
  ticket : ℕ → ℝ
  total : ℝ

set_option maxHeartbeats 60000000 in
/-- On a physical mixed site the chart transition and signal prices are
functions of the fixed atlas and geometry alone. The iterate target is
zero, so the charge contains the constant one, even before the exit. -/
def registeredTableFee {L:Type*} [Fintype L] [DecidableEq L]
    {atlas:BufferedScalarAtlas L n M} (geometry:MixedPriceGeometry atlas)
    {stage:ℕ} (P:PhysicalFeedbackParameters n stage)
    (p q N trunc degree count₀:ℕ) (r α fee rate value cost coord : ℝ)
    (rp : 0<rate) (M₀:ℝ≥0) (scalar bound γ slow demandFee:ℝ) (hγ:0<γ)
    (rightFee:ℝ) (base limit:ℕ→ℝ) (nn:∀ J,0≤limit J) : RegisteredTableFee :=
  let Ngrid := q+1
  let x := blockExponent stage+2*P.β
  let band : x = blockExponent stage ∨ x = blockExponent stage+2*P.β := Or.inr rfl
  let A := fun k => (compact_material_native_transition_price atlas.chart atlas.smoothChart geometry.window
    (fun i => (geometry.closed i).isCompact) geometry.inside (k+1)).choose
  let observer := fun k => materialTensorPullbackPrice k (A k) * registeredNodeAssemblyPrice n
  let obsNN : ∀ k, 0 ≤ observer k := by
    intro k
    have nnA : 0 ≤ A k := zero_le_one.trans (compact_material_native_transition_price atlas.chart
      atlas.smoothChart geometry.window (fun i => (geometry.closed i).isCompact) geometry.inside
      (k+1)).choose_spec.1
    apply mul_nonneg _ (registered_node_assembly_nonneg _)
    dsimp only [materialTensorPullbackPrice]
    positivity
  let signal := fun k : ℕ => (2:ℝ)^k * materialNativeAmplitudePrice atlas geometry k *
    ((groundParameterMenu n rate value rp).positionPrice k:ℝ)
  let output := fun k : ℕ => if k = trunc then (N+q+5) else registeredIntegralDepth n q (N+q+5) (trunc-(k+1)) + q
  let need := fun k : ℕ => registeredIntegralDepth n q (N+q+5) (trunc-k)
  let ampFee := fun k => materialNativeAmplitudePrice atlas geometry (k+1)
  let sheet := fun k : ℕ => (2:ℝ)^k*((k.factorial:ℝ)*
    materialSheetPrice (StrongDual ℝ (StressCoordinateModel n)) n count₀ bound γ hγ k*slow^k)
  let tensorFee := fun k b => materialTensorPullbackPrice k (A k)*
    nativeMaterialCoefficientPrice n count₀ k b (ampFee k) M₀ fee rate value rp
  let reader := ‖integerFeedbackStressRead (registeredMaterialTensor n)‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
  let depth := need 0+p
  let initial := ‖integerFeedbackStressRead (registeredMaterialTensor n)‖*demandFee
  let price := materialFeedbackPrice initial M₀ reader sheet tensorFee scalar depth
  let fees := fun j : ℕ => ((0:ℝ), sheet (depth-j)*max ‖scalar‖ (price j))
  let entry := ∑ j : Fin (p+1), (fees j.val).2
  let nextFee := fun k : ℕ =>
    let lev := need (k+1)+q
    let hist := materialFeedbackPrice 1 M₀ reader sheet tensorFee 0 lev
    ∑ m : Fin (q+1), sheet (lev-m.val)*max ‖(0:ℝ)‖ (hist m.val)
  let unitPrice := fun k => registeredGaugeNodePrice k 1
    (signal (k+1)) value (rightFee/α)
  let column := fun k => ‖integerFeedbackStressRead (registeredMaterialTensor n)‖ * ((M₀:ℝ) *
    ((M₀:ℝ) * |entry| * unitPrice k * observer k))
  let hist := materialFeedbackPrice (column q) M₀ reader sheet tensorFee 0 q
  let K := ∑ m : Fin (q+1), |sheet (q-m.val)*max ‖(0:ℝ)‖ (hist m.val)|
  let C := (registeredReturnCount n M L count₀:ℝ)*9^n
  let cn : 0 ≤ C := by dsimp only [C]; positivity
  let kn : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let cp : 0 ≤ column (N+q+5) := mul_nonneg (norm_nonneg _) (mul_nonneg M₀.property
    (mul_nonneg (mul_nonneg (mul_nonneg M₀.property (abs_nonneg _))
      (registeredGaugeNodePrice_nonneg _ _ _ _ _)) (obsNN (N+q+5))))
  let charge := fun k =>
    1+|‖integerFeedbackStressRead (registeredMaterialTensor n)‖ * ((physicalMaterialOverlap (n:=n) M L:ℝ) *
      (materialTensorPullbackPrice (output k) (A (output k)) *
        (registeredRoomAssemblyPrice n*(base (output k)+1))))|
  let ticket := registeredIteratePrice entry charge nextFee
  let total := (∑ k ∈ Finset.range trunc, |ticket k * charge k|) + 1
  let last := N+q+5
  let tick := materialFeedbackPrice total M₀ reader sheet tensorFee 0 last
  let denFee := fun m => sheet (last-m)*max ‖(0:ℝ)‖ (tick m)
  let uniform := fun (m : Fin (q+1)) (b : Fin n × Fin n) =>
    registeredOwnerLimit N (q-m.val) Ngrid count₀ rate value rp P band degree cost coord
      b.1 b.2 M₀ (denFee m.val) fee (ampFee N) r
  let transFee := atlas.integerPacketTransitionCost geometry.window geometry.closed geometry.inside N
  let chargeAt := fun m => (physicalMaterialOverlap (n:=n) M L:ℝ) *
    (materialTensorPullbackPrice N transFee *
      (registeredRoomAssemblyPrice n * registeredOwnerCap (uniform m)))

  ⟨⟨limit,nn,fees,C,K,column (N+q+5),cn,kn,cp⟩,∑ m, |chargeAt m|,entry,charge,ticket,total⟩

#print axioms registeredTableFee


set_option maxHeartbeats 180000000 in
/-- For any actual degree and feedback order request, prepay the table
and all four cutoffs before asking for the installed family. Every later
rule on that partition yields the positive reweighting and signed return. -/
abbrev RegisteredRadialData.ActualTableRoomObstructionRows
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook) (retainRows : Bool)
    (spatialLoss : ℕ → ℕ := fun _ => 0) : Prop :=
    let atlas := data.preferredAtlas
    let chart := fun i : ↥data.indices => i.val
    let r := data.radius
    let tol := data.tolerance
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true true ∧
    ∃ physical > 0, ∃ γ:ℝ, ∃ hγ:0<γ, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) metric atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
      (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
      (early : ℕ → Fin 3 → MixedInverseRates) (det : ℕ → Fin 3 → {x:ℝ // 0<x})
      (d : ℕ) (power : {x:ℝ // 0<x}) (p N : ℕ → ℕ) (required : ℕ → ℝ),
    let parAt := fun k => registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (Checks.outputGrade (blockExponent (k+1))) (early k) (registeredReservedSeed (det k) (spatialLoss k)) d power
    let costs := fun k => registeredReservedSeed (det k) (spatialLoss k)

    ∃ q trunc material : ℕ → ℕ,
    (∀ k, (9/8:ℝ) < (parAt k).β*((q k:ℝ)+1) ∧
      RegisteredSourceFields retainRows (0 < trunc k)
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
    RegisteredSourceFields retainRows (quote.AngularStageLaw (anchors:=bank) true)
      (∀ k, CorrectionSourceObservation atlas (registeredIntegralBlocks chosen.block aux k)
        (max (chosen.block (k+1)).grade (wanted k))) ∧ ∃ initialFee:ℝ,
    ∃ highSlow : ℕ → ℝ → ℝ → ℝ, (∀ k B I, 1 ≤ highSlow k B I) ∧

    (∀ k, parAt k = registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (chosen.block (k+1)).grade (early k) (registeredReservedSeed (det k) (spatialLoss k)) d power) ∧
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
    ∀ K : ℝ, 0 ≤ K →
    ∀ (charges : RegisteredRadialCharges) (count : ℕ → ℕ)
      (quoteAt : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote)
      (budgetAt : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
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
    RegisteredSourceFields retainRows (integralPrice 0 = initialFee)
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
          RegisteredMaterialWindow retainRows (R xm).normal (R xm).packet.window (R xm).center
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
          ∀ rules : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
            RadialFixedMomentPacket (arity i) (degrees stage) (slots stage),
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
              ∀ o : (↥data.indices),
                let ob := site.chart o
                let changed := chartTensorField ob (E₀.registeredGridTensor R order step atoms fresh).val
                let original := chartTensorField ob (E₀.registeredGridTensor R order step atoms frozen).val
                let strain := chartTensorField ob (linearStrain (I:=IM) site.σ site.reference
                  (registeredSignedMeanScale ((d₀:ℝ)^2) normal).field)
                let residual := fun z => (d₀:ℝ)^2 • ∑ m : Fin ((q stage)+1), ∑ i : ↥E₀.labels,
                  (W m.val).registeredOwnerDifference R E₀ order (p stage) ((q stage)-m.val) scalar
                    par band step i (atoms i) ob z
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

abbrev RegisteredRadialData.ActualTableRoomObstructionAt
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    (spatialLoss : ℕ → ℕ := fun _ => 0) : Prop :=
  data.ActualTableRoomObstructionRows book false spatialLoss

set_option maxHeartbeats 450000000 in
theorem RegisteredRadialData.actual_table_room_row_orders (retainRows : Bool)
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    (shell : book.originalOuterShell) {spatialLoss : ℕ → ℕ} (paid : data.CappedMaterialRoomObstructionRows book retainRows spatialLoss) :
    data.ActualTableRoomObstructionRows book retainRows spatialLoss := by
  classical
  unfold RegisteredRadialData.ActualTableRoomObstructionRows
  intro atlas chart r tol
  obtain ⟨δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,serve⟩ := paid
  refine ⟨δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro dual basis early det d power p N required parAt costs

  obtain ⟨q,trunc,material,budget,select⟩:=serve dual basis early det d power p N required
  refine ⟨q,trunc,material,budget,?_⟩
  intro wanted
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,roomsAt⟩:=select
  refine ⟨weightL,α,radius,hL,hα,hr,one,below,?_⟩
  intro room positive within
  obtain ⟨chosen,prices,source,aux,collar,rooms,quote,law,initialFee,highSlow,highOne,calibrated,
    degrees,gap,slots,reserve,speeds,layout,rest⟩:=roomsAt room positive within
  refine ⟨chosen,prices,source,aux,collar,rooms,quote,law,initialFee,highSlow,highOne,calibrated,
    degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  obtain ⟨coord,angular,inventory,bigCoord,bigAngular,large,ask⟩:=rest
  refine ⟨coord,angular,inventory,bigCoord,bigAngular,large,?_⟩
  intro demandFee count₀ M₀ value rp rawBound
  choose rightFee base gridLimit nn buy using fun (k:ℕ) (z:ℝ) =>
    OriginalTerminalTemplates.registered_actual_small (parameter:=data.p) (cbk:=book) shell
      (p k) (q k) (N k) (q k+1) (trunc k) (material k) (RegisteredSourceFields.original (budget k).2.1) (budget k).2.2.1
      (budget k).2.2.2 (degrees k) count₀ weightL α z quote.«λ» value (bigAngular k) bigCoord
      hα rp geometry M₀ bank.productMassFee_one
  have higher (k:ℕ) := (budget k).1
  refine ⟨rightFee,base,gridLimit,nn,higher,?_⟩
  intro table bills cutoff K hK charges count quoteAt budgetAt fourthCap
  let entry (k:ℕ) (B I s j z:ℝ) : {v:ℝ // 0<v} :=
    ⟨min (fourthCap k B I s j z:ℝ) (cutoff k B I z:ℝ),
      lt_min (fourthCap k B I s j z).property (cutoff k B I z).property⟩
  obtain ⟨W,limit,limited,dominates,accepted⟩:=ask bills K hK charges count quoteAt budgetAt entry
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

  obtain ⟨cap,paidHere,charged,entered,spend,price,sourceHere,integral,fields⟩:=actual
  have ready : h ≤ (cutoff k (rowCost k) (inverseCost k) (integralPrice k):ℝ) :=
    cap.trans (min_le_right _ _)
  refine ⟨cap.trans (min_le_left _ _),ready,paidHere,charged,entered,spend,price,sourceHere,integral,?_⟩
  obtain ⟨high,under,tail,smallTail⟩:=paidHere
  intro phase wave par J fee site t own baseWidth
  obtain ⟨force,R,immersion,E₀,eq,bumps,bands,counts,angles,trace,hw,oneSlow,
    ⟨vMean,uMean,receipts⟩,mass,targets⟩:=fields phase wave
  refine ⟨force,R,immersion,E₀,eq,bumps,bands,counts,angles,trace,hw,?_⟩
  intro v
  refine ⟨oneSlow,⟨vMean,uMean,receipts⟩,mass,?_,targets⟩
  intro order picked x band d₀ τ step
  let arity := fun i:↥E₀.labels => (angles i.val).2.choose
  have shape (i:↥E₀.labels) := (angles i.val).2.choose_spec
  have selected (i:↥E₀.labels) : (R i.val).packet.arity = fun j => arity i j+1 := (shape i).1
  refine ⟨arity,selected,fun i=>(shape i).2.2,?_⟩
  intro rules
  let m₀ := fun i:↥E₀.labels => (receipts i.val).2.2.2.choose
  let name := fun i:↥E₀.labels => (receipts i.val).2.2.2.choose_spec.choose
  have template (i:↥E₀.labels) := (receipts i.val).2.2.2.choose_spec.choose_spec
  have fullOrder : material stage ≤ max (chosen.block (stage+1)).grade (wanted stage) :=
    ((le_max_right 1 (material stage)).trans (Nat.le_add_right _ 514)).trans (le_max_right _ _)
  have width (y:M) : (R y).radius = 32*(v:ℝ) := by
    rw [(receipts y).1]
    change t/4=32*(t/128)
    ring
  have purchased := buy stage (integralPrice stage) bank failed smooth slopePos slopeOne par
    phase wave prices (orderCap:=max (chosen.block (stage+1)).grade (wanted stage)) (aux:=aux) fullOrder charged.2.1 integral R E₀
    (fun y=>(trace y).1) (fun y=>(receipts y).2.2.1) order scalar v rfl bumps eq width
    (fun i=>counts i.val) (fun i=>(mass i.val).2.2.1.1) (fun i=>(mass i.val).2.2.1.2)
    (fun i=>(mass i.val).1) (fun i=>(mass i.val).2.1)
    (fun i=>(trace i.val).2.2.2.1 hw) arity selected (fun i=>(angles i.val).1)
    large.1 (fun i=>(shape i).2.1.1) (fun i=>(shape i).2.1.2)
    (bands order x band) (slots stage) rules rawBound (γ/2)
    (highSlow stage (rowCost stage) (inverseCost stage)) (demandFee stage) (half_pos hγ)
    (highOne _ _ _) m₀ name (fun i=>(template i).1) (fun i=>(template i).2.1)
    (fun i=>(template i).2.2.1) (fun i=>(template i).2.2.2.2.2) force
    vMean uMean J (fun i=>(template i).2.2.2.2.1)
    high (higher stage) le_rfl (gap stage).2.2.2.2
  simp only [Real.rpow_zero] at purchased
  exact purchased ready under tail smallTail

#print axioms RegisteredRadialData.actual_table_room_row_orders

set_option maxHeartbeats 450000000 in
theorem RegisteredRadialData.actual_table_room
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    (shell : book.originalOuterShell) {spatialLoss : ℕ → ℕ} (paid : data.CappedMaterialRoomObstructionAt book spatialLoss) :
    data.ActualTableRoomObstructionAt book spatialLoss :=
  RegisteredRadialData.actual_table_room_row_orders false data book shell (spatialLoss:=spatialLoss) paid

#print axioms RegisteredRadialData.actual_table_room

theorem _root_.CriticalEmbedding.Endpoint.original_metric_actual_table_fields_reserved_row_orders (retainRows : Bool)
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F)
    (spatialLoss : ℕ → ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.ActualTableRoomObstructionRows book retainRows spatialLoss := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩

  obtain ⟨data,book,bills,windows,pivots,actual,paid⟩:=
    CriticalEmbedding.Endpoint.original_metric_capped_material_fields_reserved_row_orders retainRows g dimension absent spatialLoss
  exact ⟨data,book,bills,windows,pivots,actual,RegisteredRadialData.actual_table_room_row_orders retainRows data book bills.1 (spatialLoss:=spatialLoss) paid⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_actual_table_fields_reserved_row_orders

theorem _root_.CriticalEmbedding.Endpoint.original_metric_actual_table_fields_reserved
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F)
    (spatialLoss : ℕ → ℕ) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist IM x y).toReal
    ∃ data : RegisteredRadialData g distance, ∃ book : data.RoomBook,
      (book.originalOuterShell ∧ OriginalTerminalTemplates.registeredShellBills (parameter:=data.p) book ∧
        OriginalTerminalTemplates.registeredRightBills (parameter:=data.p) book) ∧
      (∀ i side room,(book.template i side room).QuadraticWindows) ∧
      (∀ i side room,(book.template i side room).ShapePivotRadius (2*data.radius)) ∧
      OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book ∧
      data.ActualTableRoomObstructionAt book spatialLoss :=
  CriticalEmbedding.Endpoint.original_metric_actual_table_fields_reserved_row_orders false g dimension absent spatialLoss

#print axioms CriticalEmbedding.Endpoint.original_metric_actual_table_fields_reserved

theorem _root_.CriticalEmbedding.Endpoint.original_metric_actual_table_fields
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
      data.ActualTableRoomObstructionAt book := by
  exact CriticalEmbedding.Endpoint.original_metric_actual_table_fields_reserved g dimension absent (fun _ => 0)

#print axioms CriticalEmbedding.Endpoint.original_metric_actual_table_fields


open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass

theorem registered_motion_cap (stage : ℕ) (fee : ℝ) :
    ∃ cap : {s:ℝ // 0<s}, ∀ h : ℝ, 0 < h → h ≤ (cap:ℝ) →
      4*h^(9/8:ℝ) ≤ h ∧ Real.sqrt (h^blockExponent stage)*fee ≤ h^(blockExponent stage/4) := by
  have pay (a b : ℝ) (ap : 0<a) :
      ∃ c : {s:ℝ // 0<s}, ∀ h : ℝ, 0 < h → h ≤ (c:ℝ) → h^a*b ≤ 1 := by
    have spend := fixedSourceThreshold_spec (abs_nonneg b) ap one_pos
    refine ⟨⟨_,spend.1⟩,?_⟩
    intro h hp under
    apply (mul_le_mul_of_nonneg_left (le_abs_self b) (Real.rpow_nonneg hp.le a)).trans
    simpa only [one_mul,mul_one,pow_one,mul_comm] using
      spend.2.2 h 1 hp under one_pos le_rfl 1 le_rfl |b| (abs_nonneg _) le_rfl
  obtain ⟨c,first⟩ := pay (1/8) 4 (by norm_num)
  obtain ⟨d,second⟩ := pay (blockExponent stage/4) fee (by linarith only [blockExponent_pos stage])
  refine ⟨⟨min (c:ℝ) (d:ℝ),lt_min c.property d.property⟩,?_⟩
  intro h hp under
  constructor
  · have e : h^(9/8:ℝ)=h*h^(1/8:ℝ) := by
      rw [show (9/8:ℝ)=1+1/8 by norm_num,Real.rpow_add hp,Real.rpow_one]
    rw [e]
    nlinarith only [mul_le_mul_of_nonneg_left (first h hp (under.trans (min_le_left _ _))) hp.le]
  · have e : Real.sqrt (h^blockExponent stage)=h^(blockExponent stage/4)*h^(blockExponent stage/4) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_add hp]
      congr 1
      ring
    rw [e,mul_assoc]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hp.le _) (second h hp (under.trans (min_le_right _ _)))

theorem registered_motion_jets {f g : CriticalEmbedding.E n → ℝ}
    {z : CriticalEmbedding.E n} {k : ℕ} {δ a b : ℝ} (hp : 0 ≤ δ)
    (first : Nonempty (QuarticComponentJet f z k δ a))
    (second : Nonempty (QuarticComponentJet g z k δ b)) :
    Nonempty (QuarticComponentJet (f+g) z k δ (a+b)) ∧
    Nonempty (QuarticComponentJet (f-g) z k δ (a+b)) := by
  obtain ⟨p⟩ := first
  obtain ⟨q⟩ := second
  let O := p.window ∩ q.window
  have op : IsOpen O := p.isOpen.inter q.isOpen
  have mem : z ∈ O := ⟨p.mem,q.mem⟩
  have pf := p.reg.mono (show O ⊆ p.window from inter_subset_left)
  have qf := q.reg.mono (show O ⊆ q.window from inter_subset_right)
  have paid := add_le_add (p.restrict_bound op mem) (q.restrict_bound op mem)
  rw [← mul_add] at paid
  constructor
  · refine ⟨⟨O,op,mem,pf.add qf,?_⟩⟩
    rw [iteratedFDerivWithin_add_apply pf qf op.uniqueDiffOn mem]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hp _)).trans paid
  · refine ⟨⟨O,op,mem,pf.sub qf,?_⟩⟩
    rw [iteratedFDerivWithin_sub_apply pf qf op.uniqueDiffOn mem]
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hp _)).trans paid


private theorem registered_motion_comparison
    {physical leading original changed strain : CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n)}
    {O Z : Set (CriticalEmbedding.E n)} {z : CriticalEmbedding.E n} {N k : ℕ}
    {δ h eps : ℝ} {width : {s:ℝ//0<s}}
    (op : IsOpen O) (mem : z ∈ O) (hz : z ∈ Z) (hp : 0<h) (small : eps≤1)
    (cap : 4*h^(9/8:ℝ) ≤ h) (eq : (width:ℝ)=δ) (hk : k ≤ N)
    (u v : CriticalEmbedding.E n)
    (first : Nonempty (QuarticComponentJet (fun y => (physical y-original y) u v) z k δ
      ((2*eps*h^(9/8:ℝ))*(‖u‖*‖v‖))))
    (second : Nonempty (QuarticComponentJet (fun y => (leading y-physical y) u v) z k δ
      ((eps*h^(9/8:ℝ))*(‖u‖*‖v‖))))
    (third : ForcingJet N width O Z (changed-original+strain) (h^(9/8:ℝ))) :
    Nonempty (QuarticComponentJet (fun y => (leading y-changed y-strain y) u v) z k δ
      (h*(‖u‖*‖v‖))) := by
  subst δ
  have last := quadrature_bilinear_jet (k:=k) op mem ((third.smooth z mem).of_le (by simp))
    width.property.le (third.budget.2.2 k hk z hz) u v
  obtain ⟨p⟩ := (registered_motion_jets width.property.le
    (registered_motion_jets width.property.le first second).1 last).2
  have same : (fun y => (leading y-changed y-strain y) u v) =
      ((fun y => (physical y-original y) u v)+(fun y => (leading y-physical y) u v)-
        (fun y => (changed-original+strain) y u v)) := by
    funext y
    simp only [Pi.sub_apply,Pi.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply]
    ring
  rw [same]
  refine ⟨⟨p.window,p.isOpen,p.mem,p.reg,p.bound.trans ?_⟩⟩
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  nlinarith only [cap,mul_le_mul_of_nonneg_right small (Real.rpow_nonneg hp.le (9/8:ℝ))]

theorem registered_motion_width {d w : {s:ℝ//0<s}} {T S h y : ℝ}
    (fine : (d:ℝ) ≤ w) (t : 0≤T) (s : 0≤S) (paid : (w:ℝ)*(T*S) ≤ h)
    (jet : y ≤ (d:ℝ)^2*(T/(w:ℝ)*S)) : y ≤ h := by
  have wp := w.property
  apply jet.trans
  calc
    _ ≤ (w:ℝ)^2*(T/(w:ℝ)*S) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ d.property.le fine _) (mul_nonneg (div_nonneg t wp.le) s)
    _ = (w:ℝ)*(T*S) := by field_simp
    _ ≤ h := paid

def registeredNormalMotionPrice {L:Type*} [Fintype L] [DecidableEq L]
    {atlas:BufferedScalarAtlas L n M} (geometry:MixedPriceGeometry atlas)
    (count depth q J : ℕ) (rate value mass joint M₀ γ slow initial B K : ℝ)
    (positive:0<rate) (hγ:0<γ) : ℝ :=
  let A := fun k => (compact_material_native_transition_price atlas.chart atlas.smoothChart geometry.window
    (fun i => (geometry.closed i).isCompact) geometry.inside (k+1)).choose
  let ampFee:=fun k=>materialNativeAmplitudePrice atlas geometry (k+1)
  let sheet:=fun k:ℕ=>(2:ℝ)^k*((k.factorial:ℝ)*materialSheetPrice (StrongDual ℝ (StressCoordinateModel n)) n count M₀ γ hγ k*slow^k)
  let tensorFee:=fun k b=>materialTensorPullbackPrice k (A k)*
    nativeMaterialCoefficientPrice n count k b (ampFee k) mass joint rate value positive
  let reader:=‖integerFeedbackStressRead (registeredMaterialTensor n)‖*(physicalMaterialOverlap (n:=n) M L:ℝ)
  let price:=materialFeedbackPrice initial mass reader sheet tensorFee 0 depth
  let Dₜ := fun m : Fin (q+1) => price m.val
  let density := fun m : Fin (q+1) => sheet (depth-m.val)*max ‖(0:ℝ)‖ (price m.val)
  let Dₙ := fun m => (1+mass*|density m|)*nativeMaterialCoefficientPrice n count (J+1) 0
    (ampFee (J+1)) mass joint rate value positive
  let amp := materialNativeAmplitudePrice atlas geometry (J+1+1)
  let force := fun m => (2:ℝ)^(J+1)*(2^(J+1)*amp*amp)*Dₜ m+‖integerFeedbackStressRead (registeredMaterialTensor n)‖*Dₙ m
  let cost := fun m => |originalMeanGeometryFee (h:=criticalDim n-n) (registeredMaterialTensor n) J B 2 |K| * force m|
  let transport := (physicalMaterialOverlap (n:=n) M L : ℝ)*(returnedVelocityChartPrice (atlas.returnedVelocityTransition geometry.window geometry.closed geometry.inside J) J : ℝ)
  transport * ∑ m, cost m

set_option maxHeartbeats 180000000 in
abbrev RegisteredRadialData.MotionTableRoomObstructionAt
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
    ∀ (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
      (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
      (early : ℕ → Fin 3 → MixedInverseRates) (det : ℕ → Fin 3 → {x:ℝ // 0<x})
      (d : ℕ) (power : {x:ℝ // 0<x}) (required : ℕ → ℝ),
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
      (observer k) quote.«λ» value M₀ z rawBound (γ/2) (highSlow k B I) (table k B I z).total B I rp (half_pos hγ)
    ∀ K : ℝ, 0 ≤ K →
    ∀ (charges : RegisteredRadialCharges) (count : ℕ → ℕ)
      (quoteAt : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote)
      (budgetAt : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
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
    ∃ integralPrice : ℕ → ℝ, integralPrice 0=initialFee ∧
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
          ∀ rules : ∀ i : ↥E₀.labels, Fin (Fintype.card (E₀.chargedGridIndex R i step)) →
            RadialFixedMomentPacket (arity i) (degrees stage) (slots stage),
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
              (∀ o : ↥data.indices, ∀ z ∈ site.obs o, ∀ j ≤ observer stage,
                (baseWidth:ℝ)^j * ‖iteratedFDeriv ℝ (j+1) ((registeredSignedMeanScale ((d₀:ℝ)^2) normal).field ∘
                  ((site.chart o).symm : CriticalEmbedding.E n → M)) z‖ ≤ h^(blockExponent stage/4)) ∧
              (∀ (other : (ℕ⊕ℕ)→M→ℝ) (later : (ℕ⊕ℕ)→ℝ),
                let U : MixedPhysicalWeight (ℕ⊕ℕ) n M := ⟨originalSiteLatticeWeight atoms fresh (fun _=>(d₀:ℝ)^2),sampledPrimaryLabel⟩
                let mass:ℝ≥0 := ⟨2*Real.sqrt M₀,by positivity⟩
                let material:ℝ≥0 := ⟨Real.sqrt ((M₀:ℝ)*physicalDensityPolynomialFee (p stage) 0 fee),Real.sqrt_nonneg _⟩
                let tariff := registeredReturnTariff (N stage) (registeredNodeSignalPrice site quote.«λ» value rp ((N stage)+1))
                  value (Kright/α)
                let count := primaryGridCountRate n (physicalMaterialOverlap (n:=n) M (↥data.indices)*count₀*(slots stage)) 2 2
                let wave := chargedWaveRegister U.weight.count d₀ later
                ∃src:Fin U.weight.count→FixedGaussianMaterial site,
                  let phase:=chargedPhaseRegister src other
                  let observed:=site.withMaterialPhases phase wave
                  ∃cover:MixedPrimaryCover observed U,cover.countRate=count.coefficient ∧
                    cover.loss=count.loss*⟨par.β,par.beta_pos.le⟩ ∧
                    E₀.ChargedBufferedLayout R cover src (E₀.chargedGridPhaseData R order step d₀ atoms) (E₀.chargedGridRoom R order step atoms) ∧
                    ∀k≤(N stage),∀chart:ℝ≥0,
                    returnedVelocityChartPrice (site.atlas.returnedVelocityTransition site.window site.closed site.inside k) k≤chart →
                    ∀y:ℝ,(y=blockExponent stage ∨ y=blockExponent stage+2*par.β)→∀o:(↥data.indices),∀z∈site.obs o,
                      let v:{t:ℝ//0<t}:=⟨Real.sqrt (site.amplitude^y),Real.sqrt_pos.mpr (Real.rpow_pos_of_pos site.positive _)⟩
                      observed.observedVelocityWindow U o k v (sampledPrimarySeedRate count (mass*material)
                        tariff.toNNReal value.toNNReal chart (N stage)) par.β 0 z) ∧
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
                    z j (h^x) (h*(‖a‖*‖b‖)))) ∧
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

set_option maxHeartbeats 450000000 in
theorem RegisteredRadialData.actual_motion_room
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    (actual : OriginalTerminalTemplates.registeredActualFields (parameter:=data.p) book)
    (paid : data.ActualTableRoomObstructionAt book) :
    data.MotionTableRoomObstructionAt book := by
  classical
  unfold RegisteredRadialData.MotionTableRoomObstructionAt
  intro atlas chart r tol
  obtain ⟨Kright,kpos,readRight⟩:=actual
  refine ⟨Kright,kpos,?_⟩
  obtain ⟨δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,serve⟩ := paid
  refine ⟨δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro dual basis early det d power required p N parAt costs

  obtain ⟨q,trunc,material,budget,select⟩:=serve dual basis early det d power p N required
  refine ⟨q,trunc,material,budget,?_⟩
  intro wanted
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,roomsAt⟩:=select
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
  intro table bills cutoff normalFee K hK charges count quoteAt budgetAt fourthCap
  choose barrier settle using fun (k:ℕ) (B I z:ℝ)=>registered_motion_cap k (normalFee k B I z)
  let entry (k:ℕ) (B I s j z:ℝ) : {v:ℝ // 0<v} :=
    ⟨min (fourthCap k B I s j z:ℝ) (barrier k B I z:ℝ),
      lt_min (fourthCap k B I s j z).property (barrier k B I z).property⟩
  obtain ⟨W,limit,limited,dominates,accepted⟩:=ask K hK charges count quoteAt budgetAt entry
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

  obtain ⟨cap,ready,paidHere,charged,entered,spend,price,sourceHere,integral,fields⟩:=actual
  obtain ⟨comparison,normalPrice⟩:=settle k (rowCost k) (inverseCost k) (integralPrice k)
    h state.positive (cap.trans (min_le_right _ _))
  refine ⟨cap.trans (min_le_left _ _),ready,paidHere,charged,entered,spend,price,sourceHere,integral,?_⟩
  intro phase wave par J fee site t own baseWidth
  obtain ⟨force,R,immersion,E₀,eq,bumps,bands,counts,angles,trace,hw,oneSlow,
    ⟨vMean,uMean,receipts⟩,mass,actualGrids,targets⟩:=fields phase wave
  refine ⟨force,R,immersion,E₀,eq,bumps,bands,counts,angles,trace,hw,?_⟩
  intro v
  refine ⟨oneSlow,⟨vMean,uMean,receipts⟩,mass,?_,targets⟩
  intro order picked x band d₀ τ step
  obtain ⟨arity,selected,strata,runGrid⟩:=actualGrids order
  refine ⟨arity,selected,strata,?_⟩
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
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have l := le_trans (le_abs_self _) (close i)
    have upper : η/(1-η) ≤ 1 := (div_le_iff₀ (by linarith only [es])).mpr (by linarith only [es])
    linarith only [l,upper]
  · intro o z hz j hj
    have shape (i:↥E₀.labels) :
        WeightedJetBound (observer stage+1) baseWidth (R i.val).active (R i.val).normal.row (rowCost stage) ∧
        WeightedJetBound (observer stage+1) baseWidth (R i.val).active (R i.val).normal.frame 2 ∧
        (∀ y ∈ (R i.val).active, FullMetricRowJetPrice metric 0 |inverseCost stage| ((R i.val).normal.row y)) := by
      have rank : observer stage+1 ≤ J := by omega
      obtain ⟨row₀,_,frame⟩ := (trace i.val).2.1.2 baseWidth pair (R i.val).active (R i.val).subset
      refine ⟨⟨row₀.1,fun k hk => row₀.2 k (hk.trans rank)⟩,
        ⟨frame.1,fun k hk => frame.2 k (hk.trans rank)⟩,?_⟩
      intro y hy
      obtain ⟨onto,right,bd,jets⟩ := (trace i.val).2.1.1 y ((R i.val).subset hy)
      exact ⟨onto,right,bd.trans (le_abs_self _),fun k hk =>
        (jets k (hk.trans (Nat.zero_le _))).trans (le_abs_self _)⟩
    have normalControl := T.registered_aggregate_normal R E₀ order (N stage+q stage+5)
      (q stage) (observer stage) picked.total v baseWidth narrow (narrow.trans oneV) bumps widthSmall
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
    · exact mul_nonneg (Nat.cast_nonneg _) (normalMeanChartPrice site (observer stage)).property
    · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact normalPrice

  · intro other later
    have right := (readRight bank R E₀ (fun y=>(trace y).1)).1
    have floor := RegisteredFailedStage.radial_slow_floor failed smooth slopePos slopeOne par
      geometry phase wave sourceHere
    exact E₀.registered_actual_band_velocity R order (p stage) (N stage) J count₀ (slots stage)
      scalar par band site.small step rfl v (fine.trans narrow) bumps widthSmall (fun i=>counts i.val)
      (fun i=>(mass i.val).1) quote.«λ» value rp (fun i=>(mass i.val).2.1) (bands order x band)
      atoms prim F masked u (weight:=weightL) hα (fun i=>right i.val)
      (fun i z hz=>floor (own i.val) z ((receipts i.val).2.2.1 hz)) es close (fun _ _=>le_rfl)
      other later fee M₀ M₀ (fun i=>(mass i.val).2.2.1.1) (fun i=>(mass i.val).2.2.1.2)
      (fun i a j hj=>((targets order).1 j (by omega) i).2 a)
  · intro o ob changed original strain residual leading
    refine ⟨?_,old o⟩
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
    refine registered_motion_comparison (physical:=physical) (leading:=leading) (original:=original)
      (changed:=changed) (strain:=strain) (width:=δ) ob.open_target (obs hz) hz state.positive
      (bound stage).2.1 comparison (Real.sq_sqrt (Real.rpow_nonneg state.positive.le _))
      (hj.trans high) u₀ v₀ ?_ frozenEstimate.2 (old o).1
    rw [originalEq]
    exact frozenEstimate.1

#print axioms RegisteredRadialData.actual_motion_room

theorem _root_.CriticalEmbedding.Endpoint.original_metric_motion_table_fields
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
      data.MotionTableRoomObstructionAt book := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩

  obtain ⟨data,book,bills,windows,pivots,actual,paid⟩:=
    CriticalEmbedding.Endpoint.original_metric_actual_table_fields g dimension absent
  exact ⟨data,book,bills,windows,pivots,actual,data.actual_motion_room book actual paid⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_motion_table_fields

end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
