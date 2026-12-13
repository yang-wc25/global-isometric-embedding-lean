import CriticalEmbedding.Feedback.FundedTailAggregate
import CriticalEmbedding.Feedback.FundedOwnerSelection

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

section FundedKernelSelection
open CriticalEmbedding.Phase1 Correction.IntegerCarriers
open scoped Classical
open Installation.FirstJetClass
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedKernelChoiceFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedKernelChoiceFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
open CriticalEmbedding.Reference CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 260000

variable {idx J F M : Type*} {S : Type} {n q : ℕ} [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
local notation "X" => E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
variable (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (collar : MaterialPhaseCollar ag (spatialObservedPriceGeometry ag).window)
  (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n)
  (heightMap : M → E ((n-2)*(n-1)/2)) (chord gap L α guard : ℝ) (hg : 0 < guard) (rowBound : ℝ)
  (origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X)


/-- The same reached state, with a true predecessor. In positive blocks
only the two original-metric kernel tests can cause failure. -/
def FundedKernelState (extra : Endpoint.FundedTailCharge ag) (τ₀ σ₀ ε₀ : ℝ) (J₀ : ℕ) (high : ℕ → ℕ → ℝ)
    (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ)
    (t : ℝ) (target : {v : ℝ // 0 < v}) (tag : FundedSlot idx n) (src : FundedOrigin) : Prop :=
  let geometry := spatialObservedPriceGeometry ag
  let grade := fun k : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (k+1))
  let rates := fun k (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (plan.inverse k i)
  let sampling := fun k ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geometry k
    (grade k) (rates k) (plan.seed k)
  let book := fun k ↦ spatialFeedbackPrices (q:=q) j dual basis ag geometry k
    (grade k) (plan.inverse k) (plan.seed k)
  let K : ℕ → Fin 4 → ℝ≥0 := fun k ↦ Fin.cases (plan.primaryK k) (fun i ↦ (book k i).1.toNNReal)
  let fee : ℕ → Fin 4 → ℝ≥0 := fun k ↦ Fin.cases (plan.primaryFee k) (fun i ↦ (book k i).2.toNNReal)
  let depth := nativeGridFeedbackDepth n
  let windows : FeedbackMaterialWindows ag Key := ⟨geometry,fun _ _ _ ↦ 0,fun _ _ ↦ 0⟩
  ObservedQuarticBlockPrices blocks (fun k ↦ quarticBlockComparisonPrice (grade k) (K k) (fee k))
    (fun k ↦ quarticBlockVelocityPrice (K k)) ∧
  ∃ (h : ℝ) (hp : 0 < h) (hsmall : h < 1) (Fstar : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ Fstar)
    (s : {v : ℝ // 0 < v}) (μ : ℝ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (I : FiniteInstallationTo g heightMap (criticalHeightReadout n h7) Fstar (chord/2) (gap/4)),
    2 ≤ I.K ∧ Endpoint.FundedRightInverseRows ag j q Fstar s μ guard rowBound ∧
    let c := origin blocks h Fstar s μ
    ∃ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ),
      (∀ k, 0 < budget k ∧ finiteExitCap ag blocks budget guard hg k ≤ SpatialGridPriceBook.fundedCap (q:=q) j dual basis ag geometry collar plan k) ∧
      EndpointCorrectionOrderReader ag blocks (allQuarticOrders blocks depth) c s hs
        g Fstar μ L α h budget guard hg ∧
      let β := fun k ↦ (sampling k).β
      let σ := (s:ℝ)*μ
      let limitAt := finiteExitCap ag blocks budget guard hg
      let sys := finiteExitSystem ag c s hs blocks.block g Fstar σ β limitAt guard
      let record := ExecutedQuarticWeights ag c s hs blocks.block g Fstar σ K fee β
      ∃ p, sys.Reached record (PhysicalIterationState.first h hp hsmall) r p ∧
        sys.standard r p ∧ p.amplitude ≤ h ∧ p.amplitude ≤ limitAt r ∧
        limitAt r ≤ t ∧ ‖p.low ag c s‖ < guard ∧
        PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r (allQuarticOrders blocks depth r) p ∧
        QuarticFeedbackPassRows ag blocks depth c s hs g Fstar μ guard r p ∧
        IncomingReferenceRows ag blocks.block c s Fstar (fun _ _ ↦ fundedReferencePrice ag L guard)
          (fun _ _ ↦ fundedReferencePrice ag L guard) r p ∧
        FirstBlockFeedbackHessianAt ag blocks (allQuarticOrders blocks depth) c s Fstar r p ∧
        let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows
        let m := grade r
        let P := sampling r
        let fourth := installedSpatialGramRate (q:=q) j dual basis ag geometry r m (plan.inverse r) (plan.seed r)
        (fourth.coefficient:ℝ)*p.amplitude^(blockExponent r/64) ≤ min (target:ℝ) 1 ∧
        FundedBandRows ag P (plan.seed r).buffered (allQuarticOrders blocks depth r) L target site ∧
        ¬ FundedQuietDemand site r m (plan.seed r) ∧
        (∀ phase wave, FundedNormalTest (q:=q) j dual basis site phase wave r m
          (plan.inverse r) (plan.seed r)) ∧
        FundedSlotViolation ag g (installedPosition Fstar p.position σ) μ p.amplitude r m (plan.seed r) tag ∧
        FundedEntrySource ag I c s hs blocks μ guard hg budget β K fee h hp hsmall r p tag
          (((plan.seed r).meanError 0:ℝ) / fundedRawDemandPrice ag r m / fundedSlotPrice n) target src ∧
        FundedPhysicalDefect ag g (installedPosition Fstar p.position σ) μ p.amplitude r m (plan.seed r) ∧
        (1 ≤ ((plan.seed r).meanError 0:ℝ) → FundedDemandTest site r m (plan.seed r)) ∧
        ∃ (rooms : Finset M) (chart : ↥rooms → idx)
          (part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M)), (∀ x : M, ∑ l, part l x = 1) ∧
          (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
        let owner := fun l : ↥rooms ↦ ag.nativeCharts c s (chart l)
        ∃ N : ∀ l, NormalMeanChart S q site.reference (owner l) σ,
          (∀ l, (N l).support = owner l '' tsupport (part l) ∧
            (N l).stress = j ∧ FundedStableRoom site g j rowBound (chart l) (N l)) ∧
          (∃ fullPrice : ↥rooms → ℝ, (r = 0 ∨ t^σ₀ * |extra plan blocks r τ₀ Fstar s μ rooms chart fullPrice| < ε₀) ∧
            μ * (1 + ∑ l, |fullPrice l|)^(J₀+1) < 1 ∧
            ∀ l, FundedShapeComparison J₀ (N l).domain μ (p.width*p.amplitude^(blocks.block r).ε)
              (nativeReferenceMap ag c s Fstar (chart l)) (nativeReferenceMap ag c s site.reference (chart l))
              (fullPrice l) (high (blocks.block r).grade J₀)) ∧
          FundedMetricEscape j site r m (plan.seed r) chart part N g rowBound (P.β+P.η) 1 ∧
          (r = 0 ∨ FundedTailKernels j site r m (quarticFeedbackOrder m (nativeGridFeedbackDepth n r)) 1 (plan.seed r) chart part N g rowBound (P.β+P.η))

end FundedKernelSelection
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open Correction.Phase1

@[reducible] private local instance (priority := 2500) fundedTailRiemannianENorm
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _)] (x : M) :
    ENorm (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
  letI : NormedAddCommGroup (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

universe u
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
section FundedGrid
set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

/-- Select the full installation price before seeking the physical failure.
A nonzero block can fail only at the demand or negative Gram kernel. -/
theorem _root_.CriticalEmbedding.Endpoint.original_metric_kernel_obstruction
    {F J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    (dual : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (dimension : max exactNativeGroupThreshold (max originalFourThreshold physicalSchurThreshold) ≤ n)
    (g : Reference.Draft.Metric n M) (requestedJ : ℕ)
    (absent : ¬ ∃ f : M → Y, PrescribedMetricWitness g f) :
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    let distance := fun x y : M ↦ (riemannianEDist IM x y).toReal
    ∃ (h7 : 7 ≤ n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (scale : ℝ), 0 < scale ∧
    ∃ (chord gap : ℝ) (bounds : Reference.Draft.heightMargins (fun x ↦ scale • height x) distance chord gap),
    ∃ (idx : Type u) (finite : Fintype idx) (decideIdx : DecidableEq idx),
      letI := finite
      letI := decideIdx
      ∃ (ag : BufferedScalarAtlas idx n M) (cut : ∀ i y, |ag.cutoff i y| ≤ 1),
      ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ ∃ hα : 0 < α,
        guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
          (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
      let geometry := spatialObservedPriceGeometry ag
      ∃ collar : MaterialPhaseCollar ag geometry.window,
      ∃ (b : Module.Basis (Fin n) ℝ X) (beforePulse : ℕ) (rowBound : ℝ), 0 ≤ rowBound ∧
      let j := (NativeStress.coordinateEquiv b).toLinearEquiv.symm
      let qFrame := Fintype.card (Fin beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
      qFrame+n = criticalDim n ∧
      ∃ high : ℕ → ℕ → ℝ, (∀ m₀ d, 0 ≤ high m₀ d) ∧
      ∀ center : PhysicalTransferBlocks ag → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X,
      ∀ extra : Endpoint.FundedTailCharge ag,
        FundedMeanObservation (T:=FundedSlot idx n × FundedOrigin) ag g (fun plan r tag ↦
          ∃ blocks : PhysicalTransferBlocks ag,
            (∀ k, CorrectionSourceObservation ag (blocks.block k)
              (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
            let m := Convergence.Checks.outputGrade (blockExponent (r+1))
            tag.2 ≠ none ∧
            ∀ (decay : {a : ℝ // 0 < a}) (fee ε : ℝ), 0 < ε →
            let σ := min (decay:ℝ) (physicalFeedbackMargin r)
            ∃ τ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ (τ:ℝ) ∧ (τ:ℝ) ≤ ε ∧
              (t:ℝ)^σ * (1 + |fee| + high (blocks.block r).grade
                (Endpoint.fundedNormalOrder n requestedJ)) < ε ∧
              FundedKernelState (q:=qFrame) j dual basis ag collar g h7 (fun x ↦ scale • height x)
                chord gap L α guard hg rowBound (fun blocks _ ↦ center blocks)
                extra τ σ ε (Endpoint.fundedNormalOrder n requestedJ) high plan blocks r
                (t:ℝ) t tag.1 tag.2) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let J₀ := Endpoint.fundedNormalOrder n requestedJ
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,dim,high,nn,blocked⟩ :=
      Endpoint.original_metric_tail_obstruction dual basis dimension g requestedJ absent
  letI := finite
  letI := decideIdx
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,?_⟩
  intro j qFrame
  refine ⟨dim,high,nn,?_⟩
  intro center extra
  let order := fun (_ : SpatialGridPriceBook) (_ : PhysicalTransferBlocks ag) (r : ℕ) ↦
    quarticFeedbackOrder (Convergence.Checks.outputGrade (blockExponent (r+1))) (nativeGridFeedbackDepth n r)
  let bill : Endpoint.FundedTailCharge ag := fun plan blocks r τ Fstar s μ rooms chart fullPrice ↦
    |fundedTailAggregatePrice qFrame ag g j μ rowBound L α hα (order plan blocks r)| +
      |extra plan blocks r τ Fstar s μ rooms chart fullPrice|
  refine funded_mean_observation_of_cofinal_imp (fun _ ↦ 0) (blocked center order bill) ?_
  intro plan r tag k _ _ later
  obtain ⟨blocks,observed,nextSource,persist⟩ := later
  refine ⟨blocks,observed,?_⟩
  intro m
  refine ⟨nextSource,?_⟩
  intro decay fee ε pos σ
  have hσ : 0 < σ := lt_min decay.2 (physicalFeedbackMargin_pos r)
  have gain : σ ≤ physicalFeedbackMargin r := min_le_right _ _
  have unit : min ε 1 ≤ ((1:ℝ≥0):ℝ) := by simpa only [NNReal.coe_one] using min_le_right ε (1:ℝ)
  obtain ⟨τ,t,ht,hτ,scaled,limit,motion,metric,failure⟩ :=
    persist 1 ⟨σ,hσ⟩ fee (min ε 1) (lt_min pos zero_lt_one)
  refine ⟨τ,t,ht,hτ.trans (min_le_left _ _),scaled.trans_le (min_le_left _ _),?_⟩
  obtain ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,hs,budget,bounded,reader,
    p,reached,std,start,small,tight,low,correction,pass,incoming,hess,
    gram,jet,loud,obstruction,signedSlot,charged,defect,detect,mesh,
    rooms,chart,part,total,inside,N,means,prepaid,mapped,placedTest,diff,metricRows,proj,formula,
    returned,again,fourth,contact,excess,other,give⟩ := failure
  obtain ⟨J',_,H',_,⟨sameJ,sameH⟩,fullPrice,⟨cheap,funds⟩,per⟩ := prepaid
  subst J'
  subst H'
  have escape := ((give dim motion).2 hα 1 limit).2.2 metric
  let K := fundedTailAggregatePrice qFrame ag g j μ rowBound L α hα (order plan blocks r)
  let extraAt := extra plan blocks r τ Fstar s μ rooms chart fullPrice
  let offeredPrice := bill plan blocks r τ Fstar s μ rooms chart fullPrice
  have left : K ≤ |offeredPrice| :=
    ((le_abs_self K).trans (le_add_of_nonneg_right (abs_nonneg extraAt))).trans (le_abs_self _)
  have right : |extraAt| ≤ |offeredPrice| :=
    (le_add_of_nonneg_left (abs_nonneg K)).trans (le_abs_self _)
  refine ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,hs,budget,bounded,reader,
    p,reached,std,start,small,tight,low,correction,pass,incoming,hess,
    gram,jet,loud,obstruction,signedSlot,charged,defect,detect,
    rooms,chart,part,total,inside,N,fun l ↦ ⟨(mapped l).1,(mapped l).2.1,(per l).2.2.2.2⟩,
    ⟨fullPrice,?_,cheap,fun l ↦ (per l).2.1⟩,escape,?_⟩
  · rcases funds with zero | paid
    · exact Or.inl zero
    exact Or.inr ((mul_le_mul_of_nonneg_left right (Real.rpow_nonneg t.2.le σ)).trans_lt
      (paid.1.trans_le (min_le_left _ _)))
  rcases funds with zero | paid
  · exact Or.inl zero
  refine Or.inr ?_
  let rates := fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
  let P := pricedGridParameters (κ:=Key) (q:=qFrame) j dual basis ag geometry r m rates (plan.seed r)
  let windows : FeedbackMaterialWindows ag Key := ⟨geometry,fun _ _ _ ↦ 0,fun _ _ ↦ 0⟩
  exact paid.kernels (q:=qFrame) (ha:=hα) (B:=rowBound) (j:=j) (g:=g) (price:=1)
    left hs smooth hμ hμ₁ P windows correction dim std (ticket.prices r).2.1
    low.le (small.trans tight) hσ.le gain unit (fundedTailEscape_order n r m)
    (plan.seed r) (P.β+P.η) chart part N inside (fun l ↦ (mapped l).1)
    (fun l ↦ (mapped l).2.1) (fun l ↦ (per l).2.2.2.2) escape

#print axioms CriticalEmbedding.Endpoint.original_metric_kernel_obstruction

end FundedGrid
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
