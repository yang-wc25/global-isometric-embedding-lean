import CriticalEmbedding.Feedback.ShortFeedback

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.MasterGroup Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open SmallEndpoint Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint
  PolynomialEndpoint
open Incidence.ActualCopies DirectedMasterFunding Endpoint Endpoint.InvoicePrimitives
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference Convergence Convergence.Smoothing Correction.Phase1 Correction.IntegerCarriers
  NewBatch01 NewBatch06 NewBatch09 SignedPencils.P04
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
open Endpoint.GaussianPrimary Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram

attribute [local instance 2500] registeredRootRiemannianENorm

/-- Consequences of failure after electing the physical prices. Each
later numerical quote is evaluated on its own installed row, inverse,
slow and joint fees, before the centers or the state are supplied. -/
def RegisteredRadialData.PaidObstruction
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) : Prop :=
    let atlas := data.preferredAtlas
    let chart := fun i : ↥data.indices => i.val
    let r := data.radius
    let tol := data.tolerance
    ∃ book : OriginalTerminalTemplates (names:=inventoryMeasuredRowNames data.inventory) (atlas:=atlas)
      (g:=metric) (spray:=data.live) (q:=data.p) (fields:=data.fields) (registeredMaterialTensor n) data.b chart
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) r,
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true true ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) metric atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ shapeOrder : ℕ, ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius →
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen registeredBlockComparison registeredBlockVelocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ collar : PrefixChartCollars atlas data.inventory.beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch data.P),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧
    ∀ (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
      (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
      (early : ℕ → Fin 3 → MixedInverseRates) (det : ℕ → Fin 3 → {x:ℝ // 0<x})
      (d : ℕ) (power : {x:ℝ // 0<x}) (required : ℕ → ℝ),
    let parAt := fun k => registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (chosen.block (k+1)).grade (early k) (registeredPhysicalSeed (det k)) d power
    let costs := fun k => registeredPhysicalSeed (det k)

    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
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
    ∀ K : ℝ, 0 ≤ K →
    ∀ (charges : RegisteredRadialCharges) (count : ℕ → ℕ)
      (quoteAt : ℕ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote),
    ∃ (W : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
      (limit : ℕ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}),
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
    ∃ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k ∧ ceiling k ≤ 1 ∧
      ceiling k ≤ (limit k (rowCost k) (inverseCost k) (slow k) (joint k) : ℝ) ∧
      |W k (rowCost k) (inverseCost k) (slow k) (joint k)| * ceiling k ≤ 1) ∧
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
    (h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      h ≤ ceiling k ∧
      (∀ cost gain : ℝ, cost ≤ max 1 |W k (rowCost k) (inverseCost k) (slow k) (joint k)| →
        1/40 ≤ gain → cost*h^gain ≤ ceiling k) ∧
      RegisteredPhysicalQuote.PaidFailure (q:=criticalDim n-n) (registeredMaterialTensor n)
        dual basis geometry k (chosen.block (k+1)).grade (count k) (slots k) (det k) d power
        (parAt k) (quoteAt k (rowCost k) (inverseCost k) (slow k) (joint k))
        (rowCost k) (inverseCost k) (ceiling k) chosen centers e widthSmall metric Fout smooth
        slope slopePos slopeOne state ∧
      PhysicalCorrectionOrderAt atlas centers e chosen.block metric Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      ∀ (phase:(↥data.indices)→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:(↥data.indices)→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) metric Fout
        smooth slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)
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
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧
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

/-- The prescribed metric fixes both the measured installation and its
failed physical test. No witness or stage supplier is assumed. -/
theorem RegisteredRadialData.paid_obstruction
    {target : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData target distance) (pivot : data.PivotInstallation)
    (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
       ⟨target.toRiemannianMetric⟩
     distance = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness target F) :
    data.PaidObstruction := by
  classical
  have old := RegisteredRadialData.failure_at_every_price_using (registeredFineExit n) data pivot hdist absent
  unfold RegisteredRadialData.PaidObstruction
  intro atlas chart r tol
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,serve⟩ := old
  refine ⟨book,δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,cover,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,select⟩ := serve shapeOrder
  refine ⟨weightL,α,radius,hL,hα,hr,one,below,?_⟩
  intro room positive within
  obtain ⟨chosen,prices,source,collar,rooms,quote,law,entries⟩ :=
    select room positive within registeredBlockComparison registeredBlockVelocity
  refine ⟨chosen,prices,source,collar,rooms,quote,law,?_⟩
  intro dual basis early det d power required parAt costs
  obtain ⟨degrees,gap,slots,reserve,speeds,layout,extra⟩ := entries parAt required
  refine ⟨degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  obtain ⟨coord,angular,inventory,ask⟩ := extra
  refine ⟨coord,angular,inventory,?_⟩
  intro K hK charges count quoteAt
  choose W limit spend using fun (k : ℕ) (B I slow joint : ℝ) =>
    registered_paid_failure (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis geometry
      k (chosen.block (k+1)).grade (count k) (slots k) (det k) d power (early k)
      (quoteAt k B I slow joint) B I
  refine ⟨W,limit,?_⟩
  intro upperBound hUpper
  obtain ⟨mc,hmc,metric,respond⟩ := ask K hK costs charges W limit upperBound hUpper
  refine ⟨mc,hmc,metric,?_⟩
  intro request req initial h₀
  obtain ⟨hp,h1,requested,upper,Fout,e,widthSmall,slope,sp,so,smooth,
    rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,ceiling,bounds,slot,inRooms,atCenters⟩ :=
    respond request req
  refine ⟨hp,h1,requested,upper,Fout,e,widthSmall,slope,sp,so,smooth,
    rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,ceiling,bounds,slot,inRooms,?_⟩
  intro centers
  obtain ⟨caps,capBounds,atZero,same,successor,reference,failed,atStage⟩ := atCenters centers
  refine ⟨caps,capBounds,atZero,same,successor,reference,failed,?_⟩
  intro stage state k h
  have paid := spend k (rowCost k) (inverseCost k) (slow k) (joint k)
    (ceiling k) (bounds k).2.1 (bounds k).2.2.1 chosen prices.prices rfl centers e widthSmall
    target Fout smooth slope sp so state atStage.2.1 atStage.2.2.1 failed.failure
  exact ⟨atStage.1,atStage.2.1,atStage.2.2.1,paid,atStage.2.2.2⟩

#print axioms RegisteredRadialData.paid_obstruction

open SignedPencils SignedPencils.P03
open scoped Manifold

/-- Extract all of the paid failed-state data directly from a prescribed
metric having no witness. The installed reference, distances and pivot
are those of the original election. -/
theorem _root_.CriticalEmbedding.Endpoint.original_metric_paid_obstruction
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal
    ∃ data : RegisteredRadialData g distance, data.PivotInstallation ∧ data.PaidObstruction := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨data,pivot⟩ :=
    CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_pivot g dimension
  exact ⟨data,pivot,RegisteredRadialData.paid_obstruction data pivot rfl absent⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_paid_obstruction

/-- The extra price is fixed before the room program is evaluated.
It covers a second list of modes at the finer observation scale. -/
def registeredRoomComparison (r : ℕ) : ℝ≥0 :=
  ⟨4*16 + (2:ℝ)^(Checks.outputGrade (blockExponent (r+1))) * (10*16^2),by positivity⟩

def registeredRoomVelocity (_ : ℕ) : ℝ≥0 := ⟨4*16,by norm_num⟩

theorem registered_room_budgets {I : Type*} [Fintype I] {A : BufferedScalarAtlas I n M}
    {B : PhysicalTransferBlocks A} (prices : QuarticBlockPrices B registeredRoomComparison registeredRoomVelocity)
    (r : ℕ) :
    4*(16:ℝ) ≤ (B.block r).velocityPrice ∧
    4*16+(2:ℝ)^(B.block (r+1)).grade*(10*16^2) ≤ (B.block r).comparisonPrice := by
  rw [(prices r).2.2.2,(prices r).2.2.1,(prices (r+1)).1]
  exact ⟨le_rfl,le_rfl⟩

private theorem registered_room_initial_budget {I : Type*} [Fintype I] {A : BufferedScalarAtlas I n M}
    (B : PhysicalTransferBlocks A) (prices : QuarticBlockPrices B registeredRoomComparison registeredRoomVelocity)
    (r : ℕ) :
    4*(4:ℝ) ≤ (B.block r).velocityPrice ∧
    4*4+(2:ℝ)^(B.block (r+1)).grade*(10*4^2) ≤ (B.block r).comparisonPrice := by
  have initial := registered_room_budgets prices r
  refine ⟨le_trans ?_ initial.1, le_trans ?_ initial.2⟩
  · norm_num
  · exact add_le_add (by norm_num) (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))

#print axioms registered_room_budgets

/-- A jointly priced family contradicts the obstruction on this very
state. In particular pure modes need no auxiliary all-word inverse. -/
theorem RegisteredFailedStage.reject_components
    {L : Type*} [Fintype L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → CriticalEmbedding.E n}
    {e : {v : ℝ // 0 < v}} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    {κ : Type*} [DecidableEq κ] (windows : FeedbackMaterialWindows atlas κ)
    (phase : κ → M → ℝ) (wave : κ → ℝ) (price : ℝ≥0)
    (budget : 4*(price:ℝ) ≤ (chosen.block failed.stage).velocityPrice ∧
      4*(price:ℝ) + (2:ℝ)^(chosen.block (failed.stage+1)).grade * (10*(price:ℝ)^2) ≤
        (chosen.block failed.stage).comparisonPrice)
    (C : FeedbackComponentWeights
      ((reachedMixedPhysicalSite atlas chosen centers e small g Fout smooth μ hμ hμ₁
        failed.stage P failed.state windows).withMaterialPhases phase wave)
      (chosen.block (failed.stage+1)).grade (fun _ ↦ price) (fun _ ↦ price)) : False := by
  let site := reachedMixedPhysicalSite atlas chosen centers e small g Fout smooth μ hμ hμ₁
    failed.stage P failed.state windows
  let installed := site.withMaterialPhases phase wave
  apply failed.failure
  apply PhysicalQuarticPacketSolve.atFourthExit P
  refine ⟨QuarticPacketFamily.ofWeights C.weights, ?_⟩
  intro a z hz
  change z ∈ installed.obs a at hz
  refine ⟨quarticPacketPrices_of_weightPrices C.weights
    installed.demand installed.reference (installed.chart a) z (chosen.block failed.stage)
    (chosen.block (failed.stage+1)).grade (Real.sqrt installed.amplitude)
    installed.σ installed.amplitude installed.δ price price price.property budget.1 budget.2 ?_⟩
  intro i
  exact (C.prices i a z hz).some

#print axioms RegisteredFailedStage.reject_components

/-- The installed room prices already pay for the two disjoint mode
sums. Use the actual failed state as the input of all three returns. -/
theorem RegisteredFailedStage.reject_split_stages
    {L : Type*} [Fintype L] [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → CriticalEmbedding.E n}
    {e : {v : ℝ // 0 < v}} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (prices : QuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    {κ : Type*} [DecidableEq κ] (windows : FeedbackMaterialWindows atlas κ)
    (phase : κ → M → ℝ) (wave : κ → ℝ)
    {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
    (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {C₂ C₃ C₄ : Type*} [Fintype C₂] [Fintype C₃] [Fintype C₄] :
    let r := failed.stage
    let m := (chosen.block (r+1)).grade
    let site := reachedMixedPhysicalSite atlas chosen centers e small g Fout smooth μ hμ hμ₁
      r P failed.state windows
    ∀ (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m 1 1)
      (second : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost
        primary.selected primary.selected primary.selected 0 C₂)
      (third : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost
        primary.selected second.output primary.selected 1 C₃),
      RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost
        primary.selected second.output third.output 2 C₄ → False := by
  intro r m site primary second third fourth
  obtain ⟨parts,_⟩ := feedbackComponents_of_split_stages (q:=q) tensor dual basis
    site phase wave r m raw cost primary second third fourth
  have budget := registered_room_budgets prices r
  refine failed.reject_components smooth hμ hμ₁ P windows phase wave 5 ?_ parts
  constructor
  · refine le_trans ?_ budget.1
    norm_num
  · refine le_trans ?_ budget.2
    exact add_le_add (by norm_num) (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))

#print axioms RegisteredFailedStage.reject_split_stages

/-- Consume the actual chartwise phases of RoomObstruction, before the registered
    material pullback. Keep the elected primary field through both cross terms. -/
theorem RegisteredFailedStage.reject_room_grid
    {L : Type*} [Fintype L] [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → CriticalEmbedding.E n}
    {e : {v : ℝ // 0 < v}} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (prices : ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    {κ : Type*} [DecidableEq κ] (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → κ → CriticalEmbedding.E n → ℝ) (wave₀ : L → κ → ℝ)
    (phase : κ → M → ℝ) (wave : κ → ℝ)
    {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
    (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {C₂ C₃ C₄ : Type*} [Fintype C₂] [Fintype C₃] [Fintype C₄] :
    let r := failed.stage
    let m := (chosen.block (r+1)).grade
    let site := physicalMixedSite atlas geometry centers e small (chosen.block r) g Fout smooth
      μ hμ hμ₁ r P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    let installed := site.withMaterialPhases phase wave
    ∀ U : MixedPhysicalWeight κ n M,
      (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) →
      ∀ (second : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost
        U U U 0 C₂)
      (third : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost
        U second.output U 1 C₃),
      RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost
        U second.output third.output 2 C₄ → False := by
  intro r m site installed U charged
  obtain ⟨primary,rfl⟩ := charged
  intro second third fourth
  let windows : FeedbackMaterialWindows atlas κ := ⟨geometry,phase₀,wave₀⟩
  exact RegisteredFailedStage.reject_split_stages
    (μ:=μ) (κ:=κ) (q:=q) (C₂:=C₂) (C₃:=C₃) (C₄:=C₄)
    failed prices.prices smooth hμ hμ₁ P windows phase wave
    tensor dual basis raw cost primary second third fourth

#print axioms RegisteredFailedStage.reject_room_grid

/-- At the last weight use the solved cross and self blocks directly.
The failure and the four realized weights refer to the same site. -/
theorem RegisteredFailedStage.reject_terminal_solve
    {L : Type*} [Fintype L] [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → CriticalEmbedding.E n}
    {e : {v : ℝ // 0 < v}} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (prices : ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    {κ : Type*} [DecidableEq κ] (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → κ → CriticalEmbedding.E n → ℝ) (wave₀ : L → κ → ℝ)
    (phase : κ → M → ℝ) (wave : κ → ℝ)
    {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
    (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {C₂ C₃ : Type*} [Fintype C₂] [Fintype C₃] :
    let r := failed.stage
    let m := (chosen.block (r+1)).grade
    let site := physicalMixedSite atlas geometry centers e small (chosen.block r) g Fout smooth
      μ hμ hμ₁ r P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    let installed := site.withMaterialPhases phase wave
    ∀ U : MixedPhysicalWeight κ n M,
      (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) →
      ∀ (second : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost
        U U U 0 C₂)
      (third : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost
        U second.output U 1 C₃) (last : QuarticWeight n M),
      QuarticComponentSolve installed.chart installed.obs 3
        (mixedLowerForcing installed.demand U.weight second.output.weight third.output.weight 2)
        installed.reference m (Real.sqrt installed.amplitude) installed.σ installed.amplitude
        installed.δ 5 5 {last} → False := by
  intro r m site installed U charged
  obtain ⟨primary,rfl⟩ := charged
  intro second third last fourth
  let windows : FeedbackMaterialWindows atlas κ := ⟨geometry,phase₀,wave₀⟩
  obtain ⟨parts,_⟩ := feedbackComponents_of_terminal_solve (q:=q)
    tensor dual basis site phase wave r m raw cost primary second third last fourth
  have budget := registered_room_budgets prices.prices r
  refine failed.reject_components smooth hμ hμ₁ P windows phase wave 5 ?_ parts
  constructor
  · exact le_trans (by norm_num) budget.1
  · refine le_trans ?_ budget.2
    exact add_le_add (by norm_num) (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))

#print axioms RegisteredFailedStage.reject_terminal_solve

/-- Keep the first three estimates on the sampling chart and only
require the final cross and self solve at the exit width. -/
theorem RegisteredFailedStage.reject_exit_solve
    {L : Type*} [Fintype L] [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → CriticalEmbedding.E n}
    {e : {v : ℝ // 0 < v}} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (prices : ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    {κ : Type*} [DecidableEq κ] (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → κ → CriticalEmbedding.E n → ℝ) (wave₀ : L → κ → ℝ)
    (phase : κ → M → ℝ) (wave : κ → ℝ)
    {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
    (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {C₂ C₃ : Type*} [Fintype C₂] [Fintype C₃] :
    let r := failed.stage
    let m := (chosen.block (r+1)).grade
    let site := physicalMixedSite atlas geometry centers e small (chosen.block r) g Fout smooth
      μ hμ hμ₁ r P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    let installed := site.withMaterialPhases phase wave
    ∀ U : MixedPhysicalWeight κ n M,
      (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) →
      ∀ (second : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost
        U U U 0 C₂)
      (third : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost
        U second.output U 1 C₃) (last : QuarticWeight n M),
      QuarticComponentSolve installed.chart installed.obs 3
        (mixedLowerForcing installed.demand U.weight second.output.weight third.output.weight 2)
        installed.reference m (Real.sqrt installed.amplitude) installed.σ installed.amplitude
        (failed.state.amplitude^(blockExponent r + 2*(fourthExitSlope r))) 5 5 {last} → False := by
  intro r m site installed U charged
  obtain ⟨primary,rfl⟩ := charged
  intro second third last fourth
  let windows : FeedbackMaterialWindows atlas κ := ⟨geometry,phase₀,wave₀⟩
  have budget := registered_room_budgets prices.prices r
  apply failed.failure
  exact physicalPacket_of_split_exit (q:=q) tensor dual basis atlas chosen centers e small g
    Fout smooth μ hμ hμ₁ r P failed.state windows phase wave raw cost
    budget primary second third last fourth

#print axioms RegisteredFailedStage.reject_exit_solve

section RadialExit
universe uEndpointCut

set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
local notation "RKey" => (ℕ ⊕ ℕ)
local notation "RWeight" => MixedPhysicalWeight RKey n M

/-- Use the actual secondary and mixed cubic additions at the failed
stage. The transfer block pays 16, leaving 11 for each additional list.
No new prices are requested for the three original output fields. -/
theorem RegisteredFailedStage.reject_radial_terminal
    {L : Type*} [Fintype L] [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → CriticalEmbedding.E n}
    {e : {v : ℝ // 0 < v}} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (prices : ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    {Cut : Type uEndpointCut} [Fintype Cut] (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → RKey → CriticalEmbedding.E n → ℝ) (wave₀ : L → RKey → ℝ)
    (phase : RKey → M → ℝ) (wave : RKey → ℝ)
    {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
    (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {C₂ C₃ : Type*} [Fintype C₂] [Fintype C₃] :
    let r := failed.stage
    let m := (chosen.block (r+1)).grade
    let site := physicalMixedSite atlas geometry centers e small (chosen.block r) g Fout smooth
      μ hμ hμ₁ r P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    let installed := site.withMaterialPhases phase wave
    ∀ U : MixedPhysicalWeight RKey n M,
      (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) →
      ∀ (second : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost
        U U U 0 C₂)
      (third : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost
        U second.output U 1 C₃)
    (W C : RWeight),
    let base := site.fourthExit r
    let live := base.withMaterialPhases phase wave
    let V := second.output
    let Z := third.output
    RadialTerminal.{uEndpointCut,_,_} site phase wave r m U V Z W C →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude base.δ 11 11)) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2 (quarticThirdForcing U.weight W.weight)
      C.weight site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude base.δ 11 11)) →
    ∀ (G : RegisteredGridSpectrum live U (V.appendModes W) (Z.appendModes C) 2 Cut)
      (data : QuarticComponentData n L G.count), (∀ a, G.reads data a) →
    ∀ modes : Fin G.count → QuarticModeField n M,
    (∀ a, data.ModeReady site.chart site.obs site.reference site.σ site.δ m a (modes a)) →
    quarticModeBill live 3 m (data.exitPrices site.δ base.δ)
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) →
    quarticModeBill live 3 m (data.exitPrices site.δ base.δ)
      (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card) → False := by
  intro r m site installed U charged
  obtain ⟨primary,rfl⟩ := charged
  intro second third W C base live V Z terminal secondary mixed G data read modes ready one many
  obtain ⟨P₄,solve⟩ := terminal
  let Y₄ := QuarticWeight.fromComponents data.wavelength P₄ modes
  have final := solve G data read modes ready one many
  have budget := registered_room_budgets prices.prices r
  obtain ⟨u,hu,p₁⟩ := QuarticComponentSolve.exists_weight primary.componentSolve
  obtain ⟨v,hv,p₂⟩ := QuarticComponentSolve.exists_weight second.solve
  obtain ⟨z,hz,p₃⟩ := QuarticComponentSolve.exists_weight third.solve
  have eu : u = primary.selected.weight := hu
  have ev : v = V.weight := hv
  have ez : z = Z.weight := hz
  subst u v z
  have pay := final.2 (chosen.block r) 16 (by norm_num) budget p₁ p₂ p₃
    (by rw [show (16:ℝ)-5=11 by norm_num]; exact secondary)
    (by rw [show (16:ℝ)-5=11 by norm_num]; exact mixed)
  let ws : Fin 4 → QuarticWeight n M :=
    ![primary.selected.weight,(V.appendModes W).weight,(Z.appendModes C).weight,Y₄]
  apply failed.failure
  exact ⟨QuarticPacketFamily.ofWeights ws,pay⟩

#print axioms RegisteredFailedStage.reject_radial_terminal
/-- The two purchased returns also suffice when they originate from
the material word construction. Preserve their carriers, use the
quadratic source certificate for the cubic stage, and lower both
observation orders before combining the additional fields. -/
theorem RegisteredFailedStage.reject_paid_radial_terminal
    {L : Type*} [Fintype L] [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → CriticalEmbedding.E n}
    {e : {v : ℝ // 0 < v}} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (prices : ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    {Cut : Type uEndpointCut} [Fintype Cut] (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → RKey → CriticalEmbedding.E n → ℝ) (wave₀ : L → RKey → ℝ)
    (phase : RKey → M → ℝ) (wave : RKey → ℝ) :
    let r := failed.stage
    let m := (chosen.block (r+1)).grade
    let site := physicalMixedSite atlas geometry centers e small (chosen.block r) g Fout smooth
      μ hμ hμ₁ r P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    let installed := site.withMaterialPhases phase wave
    ∀ U : MixedPhysicalWeight RKey n M,
      (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) →
      ∀ (second : PaidQuarticStage installed (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0)
        U U U 0 (4,4))
      (third : PaidQuarticStage installed (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 1)
        U second.output U 1 (4,4))
    (W C : RWeight),
    let base := site.fourthExit r
    let live := base.withMaterialPhases phase wave
    let V := second.output
    let Z := third.output
    RadialTerminal.{uEndpointCut,_,_} site phase wave r m U V Z W C →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude base.δ 11 11)) →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2 (quarticThirdForcing U.weight W.weight)
      C.weight site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude base.δ 11 11)) →
    ∀ (G : RegisteredGridSpectrum live U (V.appendModes W) (Z.appendModes C) 2 Cut)
      (data : QuarticComponentData n L G.count), (∀ a, G.reads data a) →
    ∀ modes : Fin G.count → QuarticModeField n M,
    (∀ a, data.ModeReady site.chart site.obs site.reference site.σ site.δ m a (modes a)) →
    quarticModeBill live 3 m (data.exitPrices site.δ base.δ)
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) →
    quarticModeBill live 3 m (data.exitPrices site.δ base.δ)
      (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card) → False := by
  intro r m site installed U charged
  obtain ⟨primary,rfl⟩ := charged
  intro second third W C base live V Z terminal secondary mixed G data read modes ready one many
  obtain ⟨P₄,solve⟩ := terminal
  let Y₄ := QuarticWeight.fromComponents data.wavelength P₄ modes
  have final := solve G data read modes ready one many
  have budget := registered_room_budgets prices.prices r
  obtain ⟨u,hu,p₁⟩ := QuarticComponentSolve.exists_weight primary.componentSolve
  have eu : u = primary.selected.weight := hu
  subst u
  have hp : 0 ≤ site.δ := Real.rpow_nonneg site.positive.le _
  have four_le_five : (4:ℝ) ≤ 5 := by norm_num
  have p₂ (b : L) (z : CriticalEmbedding.E n) (hz : z ∈ site.obs b) :
      Nonempty (QuarticWeightPrices 1 (quarticSecondForcing site.demand primary.selected.weight)
        V.weight site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ
        site.amplitude site.δ 5 5) := by
    obtain ⟨v⟩ := second.weightPrices (fun bad ↦ by omega) (fun bad ↦ by omega) b z hz
    exact ⟨(v.lower_order (quarticFeedbackBase_ge m (nativeGridFeedbackDepth n r) 0)).enlarge
      site.positive.le hp four_le_five four_le_five⟩
  have p₃ (b : L) (z : CriticalEmbedding.E n) (hz : z ∈ site.obs b) :
      Nonempty (QuarticWeightPrices 2 (quarticThirdForcing primary.selected.weight V.weight)
        Z.weight site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ
        site.amplitude site.δ 5 5) := by
    obtain ⟨z₃⟩ := third.weightPrices (fun _ ↦ second.usesSource) (fun bad ↦ by omega) b z hz
    exact ⟨(z₃.lower_order (quarticFeedbackBase_ge m (nativeGridFeedbackDepth n r) 1)).enlarge
      site.positive.le hp four_le_five four_le_five⟩
  have pay := final.2 (chosen.block r) 16 (by norm_num) budget p₁ p₂ p₃
    (by rw [show (16:ℝ)-5=11 by norm_num]; exact secondary)
    (by rw [show (16:ℝ)-5=11 by norm_num]; exact mixed)
  let ws : Fin 4 → QuarticWeight n M :=
    ![primary.selected.weight,(V.appendModes W).weight,(Z.appendModes C).weight,Y₄]
  apply failed.failure
  exact ⟨QuarticPacketFamily.ofWeights ws,pay⟩

#print axioms RegisteredFailedStage.reject_paid_radial_terminal
/-- Choose the supplementary cubic field from the mixed spectrum.
Every admissible placement of the fourth modes would contradict the
failure at this same state. The selection of the cubic field precedes
the fourth partition and fixes its labels and both observation prices. -/
theorem RegisteredFailedStage.radial_mixed_obstruction
    {L : Type*} [Fintype L] [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → CriticalEmbedding.E n}
    {e : {v : ℝ // 0 < v}} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (prices : ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    {Cut : Type uEndpointCut} [Fintype Cut] (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → RKey → CriticalEmbedding.E n → ℝ) (wave₀ : L → RKey → ℝ)
    (phase : RKey → M → ℝ) (wave : RKey → ℝ)
    {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
    (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {Cut₃ : Type*} [Fintype Cut₃] :
    let r := failed.stage
    let m := (chosen.block (r+1)).grade
    let site := physicalMixedSite atlas geometry centers e small (chosen.block r) g Fout smooth
      μ hμ hμ₁ r P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    let installed := site.withMaterialPhases phase wave
    ∀ U : MixedPhysicalWeight RKey n M,
      (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) →
      ∀ (second : PaidQuarticStage installed (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0)
        U U U 0 (4,4))
      (third : PaidQuarticStage installed (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 1)
        U second.output U 1 (4,4))
    (W : RWeight),
    let base := site.fourthExit r
    let live := base.withMaterialPhases phase wave
    let V := second.output
    let Z := third.output
    U.label = sampledPrimaryLabel → U.weight.mean = 0 →
    W.label = secondaryRegisterLabel → W.weight.mean = 0 →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude base.δ 11 11)) →
    let selected := fun C : RWeight ↦ ∀ a, ∃ (b : L) (palette : Finset RKey)
      (O : Set (CriticalEmbedding.E n)),
      C.label a ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)
    (∀ C : RWeight, C.weight.mean = 0 → selected C →
      RadialTerminal.{uEndpointCut,_,_} site phase wave r m U V Z W C) →
    ∀ (H : RegisteredGridSpectrum live U W U 1 Cut₃)
      (prices₃ : QuarticComponentData n L H.count), (∀ a, H.reads prices₃ a) →
    ∀ responses : Fin H.count → QuarticModeField n M,
    (∀ a, 2 ≤ (mixedGridLabel H.labels a).support.card →
      prices₃.ModeReady site.chart site.obs site.reference site.σ site.δ m a (responses a)) →
    quarticModeBill live 2 m (prices₃.exitPrices site.δ base.δ)
      (fun a ↦ 2 ≤ (mixedGridLabel H.labels a).support.card) →
    ∃ C : RWeight, C.weight.mean = 0 ∧ C.hasLetterOrder 3 ∧ selected C ∧
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2 (quarticThirdForcing U.weight W.weight)
      C.weight site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude base.δ 11 11)) ∧
    ∀ (G : RegisteredGridSpectrum live U (V.appendModes W) (Z.appendModes C) 2 Cut)
      (data : QuarticComponentData n L G.count), (∀ a, G.reads data a) →
    ∀ modes : Fin G.count → QuarticModeField n M,
    (∀ a, data.ModeReady site.chart site.obs site.reference site.σ site.δ m a (modes a)) →
    quarticModeBill live 3 m (data.exitPrices site.δ base.δ)
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) →
    quarticModeBill live 3 m (data.exitPrices site.δ base.δ)
      (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card) → False := by
  intro r m site installed U charged second third W base live V Z
    old zu fresh zw secondary selected terminal H prices₃ reads responses ready paid
  have fit : base.δ ≤ site.δ := (site.fourthExit_width P rfl).2
  obtain ⟨C,zero,order,labels,price⟩ := secondary_cubic_of_mixed_exit_bill (q:=q)
    tensor dual basis base phase wave r m raw cost U W old fresh zu zw H prices₃ reads
    responses site.δ fit ready paid
  refine ⟨C,zero,order,labels,price,?_⟩
  exact RegisteredFailedStage.reject_paid_radial_terminal (Cut:=Cut) failed prices smooth
    hμ hμ₁ P geometry phase₀ wave₀ phase wave U charged second third W C
    (terminal C zero labels) secondary price

#print axioms RegisteredFailedStage.radial_mixed_obstruction

set_option maxHeartbeats 8000000 in
/-- Keep the split solutions through the final rejection. The cross term
only requires a mixed solve on its own selected grid. -/
theorem RegisteredFailedStage.radial_split_mixed_obstruction
    {L : Type*} [Fintype L] [DecidableEq L] {atlas : BufferedScalarAtlas L n M}
    {chosen : PhysicalTransferBlocks atlas} {centers : L → CriticalEmbedding.E n}
    {e : {v : ℝ // 0 < v}} {small : (e:ℝ) ≤ 1} {g : Reference.Draft.Metric n M}
    {Fout : M → CriticalEmbedding.E (criticalDim n)} {μ h₀ room : ℝ} {cap : ℕ → ℝ}
    (failed : RegisteredFailedStage atlas chosen centers e small g Fout
      ((e:ℝ)*μ) fourthExitSlope h₀ room cap)
    (prices : ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity)
    (smooth : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Fout)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (P : PhysicalFeedbackParameters n failed.stage)
    {Cut : Type uEndpointCut} [Fintype Cut] (geometry : MixedPriceGeometry atlas)
    (phase₀ : L → RKey → CriticalEmbedding.E n → ℝ) (wave₀ : L → RKey → ℝ)
    (phase : RKey → M → ℝ) (wave : RKey → ℝ)
    {J S F : Type*} {q : ℕ} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
    (dual : Module.Basis J ℝ (StrongDual ℝ (CriticalEmbedding.E n))) (basis : Module.Basis J ℝ F)
    (raw : Fin 3 → MixedInverseRates) (cost : NativeGridSeedCosts)
    {C₂ C₃ : Type*} [Fintype C₂] [Fintype C₃]
    {Cut₃ : Type*} [Fintype Cut₃] :
    let r := failed.stage
    let m := (chosen.block (r+1)).grade
    let site := physicalMixedSite atlas geometry centers e small (chosen.block r) g Fout smooth
      μ hμ hμ₁ r P.β P.beta_pos.le P.fine_width failed.state phase₀ wave₀
    let installed := site.withMaterialPhases phase wave
    ∀ U : MixedPhysicalWeight RKey n M,
      (∃ primary : PrimaryFeedbackComponents installed m 1 1, primary.selected = U) →
      ∀ (second : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost
        U U U 0 C₂)
      (third : RegisteredSplitStage (q:=q) tensor dual basis site phase wave r m raw cost
        U second.output U 1 C₃)
    (W : RWeight),
    let base := site.fourthExit r
    let live := base.withMaterialPhases phase wave
    let V := second.output
    let Z := third.output
    U.label = sampledPrimaryLabel → U.weight.mean = 0 →
    W.label = secondaryRegisterLabel → W.weight.mean = 0 →
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 0 0 W.weight
      site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude base.δ 11 11)) →
    let selected := fun C : RWeight ↦ ∀ a, ∃ (b : L) (palette : Finset RKey)
      (O : Set (CriticalEmbedding.E n)),
      C.label a ∈ selectedReturnWordSet palette 3 O (live.forcing U W U 1 b)
    (∀ C : RWeight, C.weight.mean = 0 → selected C →
      RadialTerminal.{uEndpointCut,_,_} site phase wave r m U V Z W C) →
    ∀ (H : RegisteredGridSpectrum live U W U 1 Cut₃)
      (prices₃ : QuarticComponentData n L H.count), (∀ a, H.reads prices₃ a) →
    ∀ responses : Fin H.count → QuarticModeField n M,
    (∀ a, 2 ≤ (mixedGridLabel H.labels a).support.card →
      prices₃.ModeReady site.chart site.obs site.reference site.σ site.δ m a (responses a)) →
    quarticModeBill live 2 m (prices₃.exitPrices site.δ base.δ)
      (fun a ↦ 2 ≤ (mixedGridLabel H.labels a).support.card) →
    ∃ C : RWeight, C.weight.mean = 0 ∧ C.hasLetterOrder 3 ∧ selected C ∧
    (∀ b z, z ∈ site.obs b → Nonempty (QuarticWeightPrices 2 (quarticThirdForcing U.weight W.weight)
      C.weight site.reference (site.chart b) z m (Real.sqrt site.amplitude) site.σ site.amplitude base.δ 11 11)) ∧
    ∀ (G : RegisteredGridSpectrum live U (V.appendModes W) (Z.appendModes C) 2 Cut)
      (data : QuarticComponentData n L G.count), (∀ a, G.reads data a) →
    ∀ modes : Fin G.count → QuarticModeField n M,
    (∀ a, data.ModeReady site.chart site.obs site.reference site.σ site.δ m a (modes a)) →
    quarticModeBill live 3 m (data.exitPrices site.δ base.δ)
      (fun a ↦ (mixedGridLabel G.labels a).support.card ≤ 1) →
    quarticModeBill live 3 m (data.exitPrices site.δ base.δ)
      (fun a ↦ 2 ≤ (mixedGridLabel G.labels a).support.card) → False := by
  intro r m site installed U charged second third W base live V Z
    old zu fresh zw secondary selected terminal H prices₃ reads responses ready paid
  have fit : base.δ ≤ site.δ := (site.fourthExit_width P rfl).2
  obtain ⟨C,zero,order,labels,price⟩ := secondary_cubic_of_mixed_exit_bill (q:=q)
    tensor dual basis base phase wave r m raw cost U W old fresh zu zw H prices₃ reads
    responses site.δ fit ready paid
  refine ⟨C,zero,order,labels,price,?_⟩
  exact RegisteredFailedStage.reject_radial_terminal (Cut:=Cut) (q:=q) failed prices smooth
    hμ hμ₁ P geometry phase₀ wave₀ phase wave tensor dual basis raw cost U charged second third W C
    (terminal C zero labels) secondary price

#print axioms RegisteredFailedStage.radial_split_mixed_obstruction

end RadialExit

/-- The exact terminal template type for one election, before choosing the anchors. -/
abbrev RegisteredRadialData.RoomBook
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) :=
  OriginalTerminalTemplates (names:=inventoryMeasuredRowNames data.inventory) (atlas:=data.preferredAtlas)
      (g:=metric) (spray:=data.live) (q:=data.p) (fields:=data.fields) (registeredMaterialTensor n) data.b (fun i : ↥data.indices => i.val)
      (registeredStressCoordinateMetric n) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (fun _ _ k => (volume : Measure (NativeMarkSource 96 k))) (fun _ _ k => nativeSamplingUnitBall k) data.radius

/-- Retain the actual book in the result of the failure construction. -/
abbrev RegisteredRadialData.RoomObstructionAt
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook) : Prop :=
    let atlas := data.preferredAtlas
    let chart := fun i : ↥data.indices => i.val
    let r := data.radius
    let tol := data.tolerance
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true true ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) metric atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ shapeOrder : ℕ, ∃ weightL α radius : ℝ, 0 < weightL ∧ 0 < α ∧ 0 < radius ∧
    radius ≤ 1 ∧ radius ≤ cap₂ ∧
    ∀ room : ℝ, ∀ positive : 0 < room, room ≤ radius →
    ∃ chosen : PhysicalTransferBlocks atlas, ObservedQuarticBlockPrices chosen registeredRoomComparison registeredRoomVelocity ∧
    (∀ k, CorrectionSourceObservation atlas (chosen.block k)
      (quarticFeedbackOrder (chosen.block (k+1)).grade (nativeGridFeedbackDepth n k))) ∧
    ∃ collar : PrefixChartCollars atlas data.inventory.beforePulse,
    ∃ rooms : FundedPolarChartCover atlas collar (referencePolarPatch data.P),
    ∃ quote : bank.WeakMaterialQuote tol physical γ scalar
      ((PaidMaterialGrades.fixedFlight n).grade 0 (chosen.block 1).grade),
    quote.AngularStageLaw (anchors:=bank) true ∧
    ∀ (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
      (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
      (early : ℕ → Fin 3 → MixedInverseRates) (det : ℕ → Fin 3 → {x:ℝ // 0<x})
      (d : ℕ) (power : {x:ℝ // 0<x}) (required : ℕ → ℝ),
    let parAt := fun k => registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (chosen.block (k+1)).grade (early k) (registeredPhysicalSeed (det k)) d power
    let costs := fun k => registeredPhysicalSeed (det k)

    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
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
    ∀ K : ℝ, 0 ≤ K →
    ∀ (charges : RegisteredRadialCharges) (count : ℕ → ℕ)
      (quoteAt : ℕ → ℝ → ℝ → ℝ → ℝ → RegisteredPhysicalQuote)
      (fourthCap : ℕ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}),
    ∃ (W : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
      (limit : ℕ → ℝ → ℝ → ℝ → ℝ → {v : ℝ // 0 < v}),
    (∀ k B K slow joint, (limit k B K slow joint:ℝ) ≤ (fourthCap k B K slow joint:ℝ)) ∧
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
    ∃ ceiling : ℕ → ℝ, (∀ k, 0 < ceiling k ∧ ceiling k ≤ 1 ∧
      ceiling k ≤ (limit k (rowCost k) (inverseCost k) (slow k) (joint k) : ℝ) ∧
      |W k (rowCost k) (inverseCost k) (slow k) (joint k)| * ceiling k ≤ 1) ∧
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
    (h ≤ (charges.cap atlas geometry (parAt k) (slow k) (joint k) (ceiling k):ℝ) ∧
      RegisteredFlightGain (parAt k) h ∧
      OriginalChargedRowReturnAt (parAt k) (commonMaterialDeterminantPrice (costs k).determinant) h ∧
      quote.RadialPrimaryBudget geometry (parAt k) (nativeGridFeedbackDepth n k-520) (observer k)
        (orders k) (degrees k) (slow k) (joint k) (angular k) coord (ceiling k) h) ∧
      h ≤ ceiling k ∧
      (∀ cost gain : ℝ, cost ≤ max 1 |W k (rowCost k) (inverseCost k) (slow k) (joint k)| →
        1/40 ≤ gain → cost*h^gain ≤ ceiling k) ∧
      RegisteredPhysicalQuote.PaidFailure (q:=criticalDim n-n) (registeredMaterialTensor n)
        dual basis geometry k (chosen.block (k+1)).grade (count k) (slots k) (det k) d power
        (parAt k) (quoteAt k (rowCost k) (inverseCost k) (slow k) (joint k))
        (rowCost k) (inverseCost k) (ceiling k) chosen centers e widthSmall metric Fout smooth
        slope slopePos slopeOne state ∧
      PhysicalCorrectionOrderAt atlas centers e chosen.block metric Fout slope weightL α room stage
        (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state ∧
      ∀ (phase:(↥data.indices)→(ℕ⊕ℕ)→CriticalEmbedding.E n→ℝ) (wave:(↥data.indices)→(ℕ⊕ℕ)→ℝ),
      let par:=parAt stage
      let J:=orders stage
      let fee:=quote.radialStageSourceFees geometry stage J (slow stage) (joint stage)
      let site:=physicalMixedSite atlas geometry centers e widthSmall (chosen.block stage) metric Fout
        smooth slope slopePos slopeOne stage par.β par.beta_pos.le par.fine_width state phase wave
      let t:=(1+32:ℝ)*state.amplitude^(blockExponent stage/2-par.β-(blockExponent stage/640-par.β))
      let own:=fun xm:M=>rooms.chart (slot xm)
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
        (∀xm:M,OriginalRadialRoomTrace (δ₁:=δ₁) bank (R xm) true ∧
          (PurchasedNormalRowBounds (R xm).normal (registeredStressCoordinateMetric n) J (R xm).packet.window t (rowCost stage) (inverseCost stage))) ∧
        ∃ hw:0<t/128,let w:{s:ℝ//0<s}:=⟨t/128,hw⟩
        1 ≤ slow stage ∧
        (∀ xm : M, let A := R xm
          A.radius = t/4 ∧ Metric.closedBall A.center (2*A.radius) ⊆
            CenteredGaussianMenu.sourceInterior site (own xm) ∧ A.active ⊆ site.obs (own xm) ∧
          ∃ c : ℕ, ∃ f : Fin c ≃ Fin A.packet.count,
            c ≤ ∑ o : (↥data.indices), Fintype.card (bank.Label o true) ∧
            (∀ z ∈ A.active, ‖A.packet.templateRaw f z‖ ≤ max quote.M₀
              (max (‖(registeredStressCoordinateMetric n).symm.toContinuousLinearMap‖*quote.K₀) 1)+1) ∧
            (∀ z ∈ A.active, ∀ a : Fin c, ∀ u : CriticalEmbedding.E n, ‖u‖ = 1 →
              let p := A.packet.templateRaw f z a
              ∃ j, γ/2 ≤ inner ℝ (p.2.1 (p.1 j)) u) ∧
            WeightedJetBound J w A.active (A.packet.templateRaw f) (slow stage)) ∧
        (∀xm:M,(R xm).ground.cut=physicalGroundCutoff n ∧
          (R xm).packet.PolynomialGaussianBounds (r*state.amplitude^par.β) quote.«λ» (radialMaterialValueFee n r quote.gaussianValue) ∧
          ((compactMaterialHaar (R xm).packet.commonBody (R xm).packet.commonHaar).real univ≤bank.productMassFee ∧
            ∀a,((R xm).packet.density a:ℝ)≤bank.productMassFee) ∧
          ∀Z⊆(R xm).packet.window,(R xm).packet.JointCoefficientPrice J w Z (radialMaterialJointFee n J r quote.gaussianValue (joint stage))) ∧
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

/-- Keep the coarse material templates and a fourth-order cap evaluated
at the actual row, inverse, slow and joint prices, including stage zero. -/
def RegisteredRadialData.RoomObstruction
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) : Prop :=
  ∃ book : data.RoomBook, data.RoomObstructionAt book

private abbrev RegisteredRadialData.roomPivotKeeping
    {g : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (elected : RegisteredRadialData g distance) (receipt : elected.RoomBook → Prop) : Prop :=
  OriginalRadialPrimaryInstallationWithShellReceipt true true (tol:=elected.tolerance)
    (j₀:=registeredMaterialTensor n) (basis₀:=elected.b) (chart:=fun i : ↥elected.indices ↦ i.val)
    (met:=registeredStressCoordinateMetric n) (eb:=(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    (laws:=fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
    (bodies:=fun _ _ k ↦ nativeSamplingUnitBall k)
    (hh:=elected.hh) (seed:=elected.seed) (spray:=elected.live) (q:=elected.p)
    (g:=g) (g₀:=elected.reserved) (h₇:=elected.h7) (height:=elected.heightMap) (s:=elected.scale) (dist:=distance)
    (cb:=elected.chord) (db:=elected.gap) (lim:=elected.lim) (χ:=elected.χ) (weight:=elected.weight) (weak:=elected.weak) (fields:=elected.fields)
    (rawSmooth:=elected.smoothRaw) (core:=elected.core) (copies:=elected.copies)
    (atlas:=elected.preferredAtlas) (names:=inventoryMeasuredRowNames elected.inventory) elected.radius
    receipt

-- The original receipt belongs to the book used to construct the failed
-- state.  Never choose a second installation after obtaining that state.
theorem RegisteredRadialData.room_obstruction_keeping
    {target : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData target distance) (receipt : data.RoomBook → Prop)
    (pivot : data.roomPivotKeeping receipt)
    (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
       ⟨target.toRiemannianMetric⟩
     distance = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness target F) :
    ∃ book : data.RoomBook, receipt book ∧ data.RoomObstructionAt book := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,retained,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,serve⟩ := pivot
  refine ⟨book,retained,?_⟩
  unfold RegisteredRadialData.RoomObstructionAt
  intro atlas chart r tol
  obtain ⟨_,_,guardBound,guardPos,_,_,run⟩ := exists_registered_obstruction_using
    (registeredFineExit n) target data.h7 atlas data.unitCut data.bounds.1 data.bounds.2.1 absent
  refine ⟨δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro shapeOrder
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,select⟩ := serve shapeOrder
  refine ⟨weightL,α,min radius guardBound,hL,hα,lt_min hr guardPos,
    (min_le_left _ _).trans one,(min_le_left _ _).trans below,?_⟩
  intro room positive within
  obtain ⟨chosen,prices,source,grade,collar,rooms,charge,hc,quote,law,depthPaid,readerPaid,
    earlyPrice,hEarly,entries⟩ := select room positive (within.trans (min_le_left _ _))
      registeredRoomComparison registeredRoomVelocity
  refine ⟨chosen,prices,source,collar,rooms,quote,law,?_⟩
  intro dual basis early det d power required parAt costs
  obtain ⟨degrees,gap⟩ := registered_degree_schedule parAt required
  obtain ⟨slots,reserve,speeds,layout,coord,angular,inventory,ask⟩ := entries parAt degrees
  refine ⟨degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  refine ⟨coord,angular,inventory,?_⟩
  intro K hK charges count quoteAt fourthCap
  choose W firstLimit purchase using fun (k : ℕ) (B I slow joint : ℝ) =>
    registered_paid_failure_budget (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis geometry
      registeredRoomComparison registeredRoomVelocity registered_room_initial_budget
      k (chosen.block (k+1)).grade (count k) (slots k) (det k) d power (early k)
      (quoteAt k B I slow joint) B I
  let limit (k : ℕ) (B I slow joint : ℝ) : {v : ℝ // 0 < v} :=
    ⟨min (firstLimit k B I slow joint:ℝ) (fourthCap k B I slow joint:ℝ),
      lt_min (firstLimit k B I slow joint).property (fourthCap k B I slow joint).property⟩
  refine ⟨W,limit,fun _ _ _ _ _ => min_le_right _ _,?_⟩
  intro upperBound hUpper
  obtain ⟨tolerance,ht,_,cut⟩ := registered_calibrated_ceilings limit W
    (max 1 (tol+quote.Kfast+quote.η)) quote.K quote.initialSlowFee quote.initialJointFee
  let loss := fun _ : ℕ => (17/20:ℝ)
  let bill := charges.reserve_mass loss
  obtain ⟨refined,_,_,back₀⟩ := bill.with_flight_gain parAt
  have back := back₀ atlas geometry
  have order := registered_charge_at (ask K tolerance hK ht costs) refined
  obtain ⟨taylor,hT,belowT,mesh,grid,ratio,budget,Λ,hΛ,geo,hgeo,geoOne,buffer,fieldsAt,
    mc,hmc,mcGeo,mcPDE,metric,respond⟩ := order upperBound hUpper
  refine ⟨mc,hmc,metric,?_⟩
  intro request req initial h₀
  obtain ⟨⟨numeric,firstRows,firstBudget⟩,minHeld,heldOne,chooseHeld⟩ := respond request req
  have firstSmall : h₀ ≤ taylor :=
    numeric.2.2.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have spec := installedQuarticAmplitude_spec atlas chosen initial
    (weightInitialAllowance_pos req hmc) room positive
  refine ⟨numeric.1,spec.2.1,numeric.2.1,firstSmall.trans (belowT.trans (min_le_right _ _)),?_⟩
  obtain ⟨axis,hx,initialPrice,hi,upper,lower,hl,stages,hst,column,hcol,fund,hfund,hist,fees,
    charge₀,hb,H,hH,maxμ,hmaxμ,firstBand,chooseRatio⟩ := chooseHeld minHeld le_rfl
  obtain ⟨τ,hτ,tauCap,t,htime,maxA,hA,byAmp,fee,hfee,pick⟩ :=
    chooseRatio 1 zero_lt_one 1 zero_lt_one
  obtain ⟨η,hη,u,pl,μpos,μone,μmax,windows⟩ := pick (maxA/2) ⟨half_pos hA,half_lt_self hA⟩
  obtain ⟨seeds,last,hlast,narrow⟩ := windows
  obtain ⟨base,_,baseOne,_,horizontal,widths,pulse,e,_,pulseBase,ePulse,_,_,measured,installed⟩ :=
    narrow 1 zero_lt_one
  obtain ⟨doors,correction,installedHeight,firstTable,savedCap,_,starts,_,_,
    rowCost,inverseCost,rowZero,inverseZero,density⟩ := installed
  obtain ⟨slow,joint,feesAtZero,schedule⟩ := density
  let rat := fun k : Fin data.inventory.beforePulse => prefixRatio t k.castSucc
  let rp₀ := prefixRatio t (Fin.last data.inventory.beforePulse)
  let rt₀ := totalRatio τ t
  let slope := maxA/2*rt₀
  let Fout := originalMeasuredTerminalMap (hh:=data.hh) (place:=pl) (seed:=data.seed)
    (q:=data.p) (spray:=data.live) (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=minHeld)
    (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
    (rawSmooth:=data.smoothRaw) (core:=data.core) (copies:=data.copies)
  have widthSmall : (e:ℝ) ≤ 1 := ePulse.trans (pulseBase.trans baseOne)
  have start : EmbeddedMetricStart (g:=target) (h₇:=data.h7) (blocks:=chosen) (analytic:=initial)
      (hα:=weightInitialAllowance_pos req hmc) (guard:=room) (hg:=positive)
      (fun x => data.scale • data.heightMap x) data.chord data.gap Fout e slope := by
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
      ⟨target.toRiemannianMetric⟩
    obtain ⟨margin,closed⟩ := installedHeight.2.2 hdist
    refine ⟨installedHeight.1,closed,margin,?_,correction⟩
    obtain ⟨I,len,_,_⟩ := installedHeight.2.1
    have projected : criticalHeightReadout n data.h7 ∘
        (criticalGraphCoordinates n data.h7 ∘ referenceGraph u data.heightMap data.scale) =
        (fun x => data.scale • data.heightMap x) :=
      funext (criticalHeightReadout_graph data.h7 u data.heightMap data.scale)
    rw [← projected]
    exact ⟨I,(show 2 ≤ data.inventory.beforePulse+2 by omega).trans_eq len.symm⟩
  refine ⟨Fout,e,widthSmall,slope,μpos,μone,start.1,rowCost,inverseCost,rowZero,inverseZero,
    slow,joint,feesAtZero,?_⟩
  obtain ⟨ceiling,ceilingPos,zero,bound⟩ :=
    cut rowCost inverseCost slow joint rowZero inverseZero feesAtZero.2 feesAtZero.1
  obtain ⟨slot,inRooms,atCenters⟩ := schedule ceiling ceilingPos
  refine ⟨ceiling,fun k => ⟨ceilingPos k,bound k⟩,slot,inRooms,?_⟩
  intro centers
  obtain ⟨_,old,oldBounds,oldZero,_,successor,reference,states⟩ := atCenters centers
  obtain ⟨_,feedback⟩ := measured.2
  obtain ⟨_,extra,extraBounds,extraZero,_,_,read⟩ := feedback.2 centers
  let caps := fun k => min (old k) (extra k)
  have left (k : ℕ) : caps k ≤ old k := min_le_left _ _
  have right (k : ℕ) : caps k ≤ extra k := min_le_right _ _
  have capBounds (k : ℕ) : 0 < caps k ∧ caps k ≤ initial k :=
    ⟨lt_min (oldBounds k).1 (extraBounds k).1,(left k).trans (oldBounds k).2⟩
  have atZero : caps 0 = initial 0 := by simp only [caps,oldZero,extraZero,min_self]
  have same := installedQuarticAmplitude_initial_congr atlas chosen caps initial room positive atZero
  have oldExit := finiteExitCap_mono atlas chosen caps old room positive left
  have extraExit := finiteExitCap_mono atlas chosen caps extra room positive right
  have table : EndpointReferenceTable atlas chosen centers e Fout caps room positive := by
    intro stage amp w pos paid wp wone i k hk high y hy
    exact reference stage amp w pos (paid.trans (oldExit (stage+1))) wp wone i k hk high y hy
  obtain ⟨failed⟩ := run registeredRoomComparison registeredRoomVelocity chosen prices room positive
    (within.trans (min_le_right _ _)) initial (weightInitialAllowance_pos req hmc) parAt
    (fun x => data.scale • data.heightMap x) Fout e slope μpos μone start centers widthSmall caps
    (fun k => (capBounds k).1) atZero table
  refine ⟨caps,capBounds,atZero,same,fun k hk => (left k).trans (successor k hk).1,table,failed,?_⟩
  intro stage state k h
  have paid : ∀ i : ℕ, let entry := if i = 0 then h₀ else finiteExitCap atlas chosen caps room positive i
      0 < entry ∧ ∀ a : ℝ, 0 < a → a ≤ entry →
      a ≤ (bill.cap atlas geometry (parAt i) (slow i) (joint i) (ceiling i):ℝ) ∧
      RegisteredFlightGain (parAt i) a ∧
      OriginalChargedRowReturnAt (parAt i) (commonMaterialDeterminantPrice (costs i).determinant) a ∧
      quote.RadialPrimaryBudget geometry (parAt i) (nativeGridFeedbackDepth n i-520) (observer i)
        (orders i) (degrees i) (slow i) (joint i) (angular i) coord (ceiling i) a := by
    intro i entry
    by_cases hi : i = 0
    · subst i
      have eq : entry = h₀ := if_pos rfl
      refine ⟨numeric.1.trans_eq eq.symm,?_⟩
      intro a hp hle
      have used : a ≤ h₀ := hle.trans_eq eq
      have fixed := registered_row_at (firstRows a hp used)
      rw [feesAtZero.1,feesAtZero.2,zero]
      have actual := back 0 quote.initialSlowFee quote.initialJointFee tolerance a hp fixed.1
      exact ⟨actual.1,actual.2,fixed.2,firstBudget (gap 0).2.2 a hp used⟩
    · have eq : entry = finiteExitCap atlas chosen caps room positive i := if_neg hi
      have pos := (finiteExitCap_spec atlas chosen (fun _ => 0) ⟨1,zero_lt_one⟩ le_rfl
        caps (fun j => (capBounds j).1) room positive i).1
      refine ⟨pos.trans_eq eq.symm,?_⟩
      intro a hp hle
      have used := (successor i hi).2 a hp ((hle.trans_eq eq).trans (oldExit i))
      have fixed := registered_row_at used.1
      have actual := back i (slow i) (joint i) (ceiling i) a hp fixed.1
      exact ⟨actual.1,actual.2,fixed.2,used.2 (gap i).2.2⟩
  have consumed := failed.payment paid
  obtain ⟨original,weighted⟩ := charges.read_reserved_mass loss atlas geometry (parAt k)
    (slow k) (joint k) (ceiling k) h (ceilingPos k) state.positive (by norm_num [loss]) consumed.1
  let debit := |W k (rowCost k) (inverseCost k) (slow k) (joint k)|
  have fitDebit : max 1 debit * ceiling k ≤ 1 := by
    rcases le_total 1 debit with bigger | smaller
    · rw [max_eq_right bigger]
      exact (bound k).2.2
    · rw [max_eq_left smaller,one_mul]
      exact (bound k).1
  have spend := registered_power_reserve state.positive state.small.le (le_max_left 1 debit)
    fitDebit weighted
  have entered : h ≤ ceiling k := by
    simpa only [Real.rpow_one,one_mul] using spend 1 1 (le_max_left _ _) (by norm_num)
  have payCap : ceiling k ≤ (firstLimit k (rowCost k) (inverseCost k) (slow k) (joint k):ℝ) :=
    (bound k).2.1.trans (min_le_left _ _)
  have price := purchase k (rowCost k) (inverseCost k) (slow k) (joint k) (ceiling k)
    (bound k).1 payCap chosen prices.prices rfl centers e widthSmall
    target Fout start.1 slope μpos μone state entered spend failed.failure
  have actual := states stage state failed.standard failed.initial (failed.exit.trans (oldExit stage)) failed.low.le
  have high := read stage state failed.standard failed.initial (failed.exit.trans (extraExit stage)) failed.low.le
  have sourceHere : PhysicalCorrectionOrderAt atlas centers e chosen.block target Fout slope weightL α room stage
      (quarticFeedbackOrder (chosen.block (stage+1)).grade (nativeGridFeedbackDepth n stage)) state :=
    (grade stage) ▸ high
  refine ⟨⟨original,consumed.2⟩,entered,spend,price,sourceHere,?_⟩
  intro phase wave par J fee₀ site t₀ own
  obtain ⟨R,partition⟩ := actual phase wave
  refine ⟨R,?_,partition⟩
  intro xm z hz
  exact registered_sheet_immersion sourceHere geometry widthSmall start.1 μpos μone
    par phase wave (own xm) z ((R xm).normal.inside hz)

/-- Test both physical budgets at the very same failed state, retaining
all raw center prices and the extra cap needed for the finer exit. -/
theorem RegisteredRadialData.room_obstruction
    {target : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData target distance) (pivot : data.RoomPivot)
    (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
       ⟨target.toRiemannianMetric⟩
     distance = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness target F) :
    data.RoomObstruction := by
  have withBook : data.roomPivotKeeping (fun _ => True) := by
    obtain ⟨book,δ₁,hδ,small,bank,fit,cash,installed⟩ := pivot
    exact ⟨book,δ₁,hδ,small,bank,fit,cash,trivial,installed⟩
  obtain ⟨book,_,failed⟩ := RegisteredRadialData.room_obstruction_keeping data
    (fun _ => True) withBook hdist absent
  exact ⟨book,failed⟩

#print axioms RegisteredRadialData.room_obstruction

/-- Extract all of the paid failed-state data directly from a prescribed
metric having no witness. The installed reference, distances and pivot
are those of the original election. -/
theorem _root_.CriticalEmbedding.Endpoint.original_metric_room_obstruction
    (g : Reference.Draft.Metric n M)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal
    ∃ data : RegisteredRadialData g distance, data.RoomPivot ∧ data.RoomObstruction := by
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨data,pivot⟩ :=
    CriticalEmbedding.Endpoint.absoluteEndpoint_original_metric_registered_radial_data_with_rooms g dimension
  exact ⟨data,pivot,RegisteredRadialData.room_obstruction data pivot rfl absent⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_room_obstruction

abbrev RegisteredRadialData.MaterialRoomObstructionRows
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook) (retainRows : Bool)
    (spatialLoss : ℕ → ℕ := fun _ => 0) : Prop :=
    let atlas := data.preferredAtlas
    let chart := fun i : ↥data.indices => i.val
    let r := data.radius
    let tol := data.tolerance
    ∃ δ₁ : ℝ, ∃ hδ : 0 < δ₁, ∃ small : δ₁ ≤ r, ∃ bank : book.Anchors δ₁ hδ small,
    tol ≤ δ₁/8 ∧ bank.sampledBookPricesAt true true ∧
    ∃ physical > 0, ∃ γ > 0, ∃ scalar > 0, ∃ geometry : MixedPriceGeometry atlas,
    (∀ i, originalCutoffBody atlas chart i ⊆ interior (geometry.window i)) ∧
    ∃ cap₂ > (0:ℝ), cap₂ ≤ 1 ∧
    OriginalTwoColumnSmoothing (q:=criticalDim n-n) metric atlas (registeredMaterialTensor n) tol cap₂ ∧
    ∀ material : ℕ → ℕ, let wanted := fun k => max 1 (material k)+514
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
    ∀ (dual : Module.Basis (Fin n) ℝ (StrongDual ℝ (CriticalEmbedding.E n)))
      (basis : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
      (early : ℕ → Fin 3 → MixedInverseRates) (det : ℕ → Fin 3 → {x:ℝ // 0<x})
      (d : ℕ) (power : {x:ℝ // 0<x}) (required : ℕ → ℝ),
    let parAt := fun k => registeredCalibratedStart (q:=criticalDim n-n) (registeredMaterialTensor n)
      dual basis geometry k (chosen.block (k+1)).grade (early k) (registeredReservedSeed (det k) (spatialLoss k)) d power
    let costs := fun k => registeredReservedSeed (det k) (spatialLoss k)

    ∃ degrees : ℕ → ℕ, (∀ k, 0 < degrees k ∧
      required k < ((degrees k+1:ℕ):ℝ)*(parAt k).β ∧
      (9/8:ℝ) < ((degrees k+1:ℕ):ℝ)*(parAt k).β) ∧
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

abbrev RegisteredRadialData.MaterialRoomObstructionAt
    {metric : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData metric distance) (book : data.RoomBook)
    (spatialLoss : ℕ → ℕ := fun _ => 0) : Prop :=
  data.MaterialRoomObstructionRows book false spatialLoss

set_option maxHeartbeats 70000000 in
theorem RegisteredRadialData.material_room_obstruction_row_orders (retainRows : Bool)
    {target : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData target distance) (pivot : data.JointShellInstallation)
    (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
       ⟨target.toRiemannianMetric⟩
     distance = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness target F)
    (spatialLoss : ℕ → ℕ := fun _ => 0) :
    ∃ book : data.RoomBook, book.originalOuterShell ∧ data.MaterialRoomObstructionRows book retainRows spatialLoss := by
  classical
  obtain ⟨book,δ₁,hδ,small,bank,fit,cash,retained,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,serve⟩ :=
    OriginalRadialPrimaryInstallationWithJointShell.registered_stage_material_receipts_row_orders retainRows
      (hh:=data.hh) (seed:=data.seed) (rawSmooth:=data.smoothRaw) (core:=data.core) (copies:=data.copies) («D»:=data.inventory) (live:=data.live) data.unitCut pivot
  refine ⟨book,retained,?_⟩
  unfold RegisteredRadialData.MaterialRoomObstructionRows
  intro atlas chart r tol
  obtain ⟨_,_,guardBound,guardPos,_,_,run⟩ := exists_registered_obstruction_using
    (registeredFineExit n) target data.h7 atlas data.unitCut data.bounds.1 data.bounds.2.1 absent
  refine ⟨δ₁,hδ,small,bank,fit,cash,physical,hphys,γ,hγ,scalar,hs,geometry,covering,
    cap₂,hcap,capOne,smoothed,?_⟩
  intro material wanted
  obtain ⟨weightL,α,radius,hL,hα,hr,one,below,select⟩:=serve material
  refine ⟨weightL,α,min radius guardBound,hL,hα,lt_min hr guardPos,
    (min_le_left _ _).trans one,(min_le_left _ _).trans below,?_⟩
  intro room positive within
  obtain ⟨chosen,prices,source,aux,collar,rooms,quote,law,initialFee,highSlow,highOne,entries⟩:=
    select room positive (within.trans (min_le_left _ _)) registeredRoomComparison registeredRoomVelocity
  refine ⟨chosen,prices,source,aux,collar,rooms,quote,law,initialFee,highSlow,highOne,?_⟩
  intro dual basis early det d power required parAt costs
  obtain ⟨degrees,gap,slots,reserve,speeds,layout,extra⟩ := entries parAt required
  refine ⟨degrees,gap,slots,reserve,speeds,layout,?_⟩
  intro observer orders
  obtain ⟨coord,angular,inventory,ask⟩ := extra
  refine ⟨coord,angular,inventory,?_⟩
  intro K hK charges count quoteAt budgetAt fourthCap
  choose W₀ firstLimit purchase using fun (k:ℕ) (B I slow joint higher:ℝ) =>
    registered_paid_failure_budget (q:=criticalDim n-n) (registeredMaterialTensor n) dual basis geometry
      registeredRoomComparison registeredRoomVelocity registered_room_initial_budget
      k (chosen.block (k+1)).grade (count k) (slots k) (det k) d power (early k)
      (quoteAt k B I slow joint higher) B I (spatialLoss k)
  let W (k:ℕ) (B I s j h:ℝ):=max |W₀ k B I s j h| |budgetAt k B I s j h|
  have firstLe (k:ℕ) (B I s j h:ℝ): |W₀ k B I s j h|≤|W k B I s j h| :=
    (le_max_left _ _).trans (le_abs_self _)
  let limit (k : ℕ) (B I slow joint higher : ℝ) : {v : ℝ // 0 < v} :=
    ⟨min (min (firstLimit k B I slow joint higher:ℝ) (registered_material_width_cap k).choose)
        (fourthCap k B I slow joint higher:ℝ),
      lt_min (lt_min (firstLimit k B I slow joint higher).property
        (registered_material_width_cap k).choose_spec.1) (fourthCap k B I slow joint higher).property⟩
  refine ⟨W,limit,fun _ _ _ _ _ _=>min_le_right _ _,
    fun _ _ _ _ _ _=>(le_max_right _ _).trans (le_abs_self _),?_⟩
  intro upperBound hUpper
  obtain ⟨tolerance,ht,_,cut⟩ := registered_material_ceilings limit W
    (max 1 (tol+quote.Kfast+quote.η)) quote.K quote.initialSlowFee quote.initialJointFee initialFee
  let loss := fun _ : ℕ => (17/20:ℝ)
  let bill := charges.reserve_mass loss
  obtain ⟨mc,hmc,metric,respond⟩:=ask K tolerance hK ht costs bill upperBound hUpper
  refine ⟨mc,hmc,metric,?_⟩
  intro request req initial h₀
  obtain ⟨hp,h1,first,upper,held,τ,t,A,price,η,u,rawPlan⟩ := respond request req
  obtain ⟨pl,slopePos,slopeOne,widths,pulse,e,widthSmall,doors,correction,installedHeight,
    embedded,_,_,rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,integralPrice,feeAtZero,schedule⟩ :=
      rawPlan
  have start := embedded hdist
  let rat := fun k : Fin data.inventory.beforePulse => prefixRatio t k.castSucc
  let rp₀ := prefixRatio t (Fin.last data.inventory.beforePulse)
  let rt₀ := totalRatio τ t
  let slope := A*rt₀
  let Fout := originalMeasuredTerminalMap (hh:=data.hh) (place:=pl) (seed:=data.seed)
    (q:=data.p) (spray:=data.live) (ratios:=rat) (rp:=rp₀) (rt:=rt₀) (strength:=held)
    (width:=widths) (pulseWidth:=pulse) (terminalWidth:=e) (doors:=doors)
    (rawSmooth:=data.smoothRaw) (core:=data.core) (copies:=data.copies)
  refine ⟨hp,h1,first,upper,Fout,e,widthSmall,slope,slopePos,slopeOne,start.1,
    rowCost,inverseCost,rowZero,inverseZero,slow,joint,feesAtZero,integralPrice,feeAtZero,?_⟩
  obtain ⟨ceiling,ceilingPos,zero,bound⟩ :=
    cut rowCost inverseCost slow joint integralPrice rowZero inverseZero feesAtZero.2 feesAtZero.1
      (RegisteredSourceFields.original feeAtZero)
  obtain ⟨slot,inRooms,atCenters⟩:=schedule ceiling ceilingPos zero
  refine ⟨ceiling,fun k => ⟨ceilingPos k,bound k⟩,slot,inRooms,?_⟩
  intro centers
  obtain ⟨caps,capBounds,atZero,same,successor,reference,_,_,paid,states⟩ := atCenters centers
  obtain ⟨failed⟩ := run registeredRoomComparison registeredRoomVelocity chosen prices room positive
    (within.trans (min_le_right _ _)) initial (weightInitialAllowance_pos req hmc) parAt
    (fun x => data.scale • data.heightMap x) Fout e slope slopePos slopeOne start centers widthSmall caps
    (fun k => (capBounds k).1) atZero reference
  refine ⟨caps,capBounds,atZero,same,successor,reference,failed,?_⟩
  intro stage state k h
  have consumed := failed.payment paid
  obtain ⟨original,weighted⟩ := charges.read_reserved_mass loss atlas geometry (parAt k)
    (slow k) (joint k) (ceiling k) h (ceilingPos k) state.positive (by norm_num [loss]) consumed.1
  let debit := |W k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)|
  have fitDebit : max 1 debit * ceiling k ≤ 1 := by
    rcases le_total 1 debit with bigger | smaller
    · rw [max_eq_right bigger]
      exact (bound k).2.2
    · rw [max_eq_left smaller,one_mul]
      exact (bound k).1
  have spend := registered_power_reserve state.positive state.small.le (le_max_left 1 debit)
    fitDebit weighted
  have entered : h ≤ ceiling k := by
    simpa only [Real.rpow_one,one_mul] using spend 1 1 (le_max_left _ _) (by norm_num)
  have payCap : ceiling k ≤ (firstLimit k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k):ℝ) :=
    ((bound k).2.1.trans (min_le_left _ _)).trans (min_le_left _ _)
  have widthCap : h ≤ (registered_material_width_cap k).choose :=
    ((entered.trans (bound k).2.1).trans (min_le_left _ _)).trans (min_le_right _ _)
  have price := purchase k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k) (ceiling k)
    (bound k).1 payCap chosen prices.prices rfl centers e widthSmall
    target Fout start.1 slope slopePos slopeOne state entered
      (fun c v hc hv=>spend c v (hc.trans (max_le_max le_rfl (firstLe k (rowCost k) (inverseCost k) (slow k) (joint k) (integralPrice k)))) hv) failed.failure
  obtain ⟨sourceHere,integral,actual⟩:=states stage state failed.standard failed.initial failed.exit failed.low.le
  refine ⟨⟨original,consumed.2⟩,entered,spend,price,sourceHere,integral,?_⟩
  intro phase wave par J fee₀ site t₀ own
  obtain ⟨R,partition⟩ := actual phase wave
  have widthEq : min t₀ (1/2) = t₀ :=
    (registered_material_width_cap k).choose_spec.2 h state.positive widthCap par.β
  rw [widthEq] at partition
  refine ⟨R,?_,partition⟩
  intro xm z hz
  exact registered_sheet_immersion sourceHere geometry widthSmall start.1 slopePos slopeOne
    par phase wave (own xm) z ((R xm).normal.inside hz)

#print axioms RegisteredRadialData.material_room_obstruction_row_orders

set_option maxHeartbeats 70000000 in
theorem RegisteredRadialData.material_room_obstruction
    {target : Reference.Draft.Metric n M} {distance : M → M → ℝ}
    (data : RegisteredRadialData target distance) (pivot : data.JointShellInstallation)
    (hdist : letI : RiemannianBundle (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _) :=
       ⟨target.toRiemannianMetric⟩
     distance = (fun x y : M => (riemannianEDist 𝓘(ℝ,CriticalEmbedding.E n) x y).toReal))
    (absent : ¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness target F)
    (spatialLoss : ℕ → ℕ := fun _ => 0) :
    ∃ book : data.RoomBook, book.originalOuterShell ∧ data.MaterialRoomObstructionAt book spatialLoss :=
  RegisteredRadialData.material_room_obstruction_row_orders false data pivot hdist absent spatialLoss

#print axioms RegisteredRadialData.material_room_obstruction

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
