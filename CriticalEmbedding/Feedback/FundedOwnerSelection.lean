import CriticalEmbedding.Feedback.FundedTailPurchase
import CriticalEmbedding.Feedback.FundedGeometricFailure

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

section FundedCofinalPaid
open CriticalEmbedding.Reference CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {idx M T : Type*} {n : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,E n) M]
  {ag : BufferedScalarAtlas idx n M} {g : Reference.Draft.Metric n M}
  {hard nextHard : SpatialGridPriceBook → ℕ → T → Prop}

/-- Raise the requested index after fixing the stage. The resulting plan,
payment and observation have the same index and the same tag. -/
theorem funded_mean_observation_of_cofinal_imp
    (price : ℕ → ℝ) (observed : FundedMeanObservation ag g hard)
    (step : ∀ (plan : SpatialGridPriceBook) (r : ℕ) (tag : T) (k : ℕ),
      price r ≤ (k:ℝ) →
      FundedAllMeansPaid (n:=n) r (Checks.outputGrade (blockExponent (r+1))) k (plan.seed r) →
      hard plan r tag → nextHard plan r tag) :
    FundedMeanObservation ag g nextHard := by
  obtain ⟨r,past,offers⟩ := observed
  obtain ⟨bound,hbound⟩ := exists_nat_ge (price r)
  refine ⟨r,past,?_⟩
  intro offer
  obtain ⟨tag,offersAt⟩ := offers offer
  refine ⟨tag,?_⟩
  intro N
  obtain ⟨k,hk,plan,prior,hK,hfee,hInv,hKer,hSeed,paid,one,quote,later⟩ :=
    offersAt (max N bound)
  have large : price r ≤ (k:ℝ) :=
    hbound.trans (Nat.cast_le.mpr ((le_max_right N bound).trans hk))
  exact ⟨k,(le_max_left N bound).trans hk,plan,prior,hK,hfee,hInv,hKer,hSeed,paid,one,quote,
    step plan r tag k large paid later⟩

#print axioms funded_mean_observation_of_cofinal_imp

end FundedCofinalPaid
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

@[reducible] private local instance (priority := 2500) fundedOwnerRiemannianENorm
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

set_option maxHeartbeats 8800000 in

theorem _root_.CriticalEmbedding.Endpoint.original_metric_differential_obstruction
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
      ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧
        guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
          (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
      let geometry := spatialObservedPriceGeometry ag
      ∃ collar : MaterialPhaseCollar ag geometry.window,
      ∃ (b : Module.Basis (Fin n) ℝ X) (beforePulse : ℕ) (rowBound : ℝ), 0 ≤ rowBound ∧
      let j := (NativeStress.coordinateEquiv b).toLinearEquiv.symm
      let qFrame := Fintype.card (Fin beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
      qFrame+n = criticalDim n ∧
      ∀ origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X,
        FundedMeanObservation (T:=FundedSlot idx n × FundedOrigin) ag g (fun plan r tag ↦
          ∃ blocks : PhysicalTransferBlocks ag,
            (∀ k, CorrectionSourceObservation ag (blocks.block k)
              (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
            ∀ ε : ℝ, 0 < ε → ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧
              FundedGeometricFailure (q:=qFrame) j dual basis ag collar g h7
                (fun x ↦ scale • height x) chord gap L α guard hg rowBound origin plan blocks r
                (t:ℝ) t tag.1 tag.2) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,dim,blocked⟩ :=
      Endpoint.original_metric_inverse_selected dual basis dimension g requestedJ absent
  letI := finite
  letI := decideIdx
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,?_⟩
  intro j qFrame
  refine ⟨dim,?_⟩
  intro origin
  refine funded_mean_observation_of_cofinal_imp
    (fun r ↦ max 1 (fundedOwnerPrice ag j r rowBound)) (blocked origin) ?_
  intro plan r tag k large paid later
  obtain ⟨blocks,observed,persist⟩ := later
  refine ⟨blocks,observed,?_⟩
  intro ε pos
  let cap := fundedFourthValueLimit rowBound ‖integerFeedbackStressRead j‖ (plan.seed r)
  obtain ⟨t,small,failed⟩ := persist (min ε (cap:ℝ)) (lt_min pos cap.2)
  have real : (1:ℝ) ≤ (k:ℝ) := (le_max_left _ _).trans large
  have hk : 1 ≤ k := by exact_mod_cast real
  exact ⟨t,small.trans (min_le_left _ _),
    SelectedGridFailureWithInverse.actual_differential_violation (q:=qFrame) j dual basis ag collar
      g h7 (fun x ↦ scale • height x) chord gap L α guard hg rowBound origin plan blocks r
      (t:ℝ) t tag.1 tag.2 failed paid ((le_max_right _ _).trans large) hk (small.trans (min_le_right _ _))⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_differential_obstruction

set_option maxHeartbeats 8800000 in

theorem _root_.CriticalEmbedding.Endpoint.original_metric_motion_obstruction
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
      ∃ (L α guard : ℝ) (hg : 0 < guard), 0 < L ∧ 0 < α ∧
        guard ≤ ((exists_uniform_waveform_priced_evaluator g g ag cut).choose_spec.2
          (criticalHeightReadout n h7) (half_pos bounds.1) (half_pos bounds.2.1)).choose ∧
      let geometry := spatialObservedPriceGeometry ag
      ∃ collar : MaterialPhaseCollar ag geometry.window,
      ∃ (b : Module.Basis (Fin n) ℝ X) (beforePulse : ℕ) (rowBound : ℝ), 0 ≤ rowBound ∧
      let j := (NativeStress.coordinateEquiv b).toLinearEquiv.symm
      let qFrame := Fintype.card (Fin beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
      qFrame+n = criticalDim n ∧
      ∀ origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X,
        FundedMeanObservation (T:=FundedSlot idx n × FundedOrigin) ag g (fun plan r tag ↦
          ∃ blocks : PhysicalTransferBlocks ag,
            (∀ k, CorrectionSourceObservation ag (blocks.block k)
              (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
            ∀ ε : ℝ, 0 < ε → ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧
              FundedMotionReceipt ag j rowBound r (Convergence.Checks.outputGrade (blockExponent (r+1)))
                (plan.seed r) (t:ℝ) (t:ℝ) ∧
              FundedGeometricFailure (q:=qFrame) j dual basis ag collar g h7
                (fun x ↦ scale • height x) chord gap L α guard hg rowBound origin plan blocks r
                (t:ℝ) t tag.1 tag.2) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,dim,blocked⟩ :=
      Endpoint.original_metric_differential_obstruction dual basis dimension g requestedJ absent
  letI := finite
  letI := decideIdx
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,?_⟩
  intro j qFrame
  refine ⟨dim,?_⟩
  intro origin
  refine funded_mean_observation_of_cofinal_imp
    (fun r ↦ fundedQuadraticPrice ag j r (Convergence.Checks.outputGrade (blockExponent (r+1))) rowBound)
    (blocked origin) ?_
  intro plan r tag k large paid later
  obtain ⟨blocks,observed,persist⟩ := later
  refine ⟨blocks,observed,?_⟩
  intro ε pos
  obtain ⟨η,hη,small,quote⟩ := paid.motion large pos
  obtain ⟨t,limit,failed⟩ := persist η hη
  exact ⟨t,limit.trans small,quote t limit,failed⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_motion_obstruction

set_option maxHeartbeats 8800000 in

theorem _root_.CriticalEmbedding.Endpoint.original_metric_normal_obstruction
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
      ∀ origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X,
        FundedMeanObservation (T:=FundedSlot idx n × FundedOrigin) ag g (fun plan r tag ↦
          ∃ blocks : PhysicalTransferBlocks ag,
            (∀ k, CorrectionSourceObservation ag (blocks.block k)
              (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
            let m := Convergence.Checks.outputGrade (blockExponent (r+1))
            let par := pricedGridParameters (κ:=Key) (q:=qFrame) j dual basis ag geometry r m
              (fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)) (plan.seed r)
            ∀ (price : ℝ≥0) (ε : ℝ), 0 < ε → ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧
              (t:ℝ) ≤ (fundedEscapeLimit ag m par (plan.seed r) L α hα price:ℝ) ∧
              FundedMotionReceipt ag j rowBound r (Convergence.Checks.outputGrade (blockExponent (r+1)))
                (plan.seed r) (t:ℝ) (t:ℝ) ∧
              FundedGeometricFailure (q:=qFrame) j dual basis ag collar g h7
                (fun x ↦ scale • height x) chord gap L α guard hg rowBound origin plan blocks r
                (t:ℝ) t tag.1 tag.2) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,dim,blocked⟩ :=
      Endpoint.original_metric_motion_obstruction dual basis dimension g requestedJ absent
  letI := finite
  letI := decideIdx
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,?_⟩
  intro j qFrame
  refine ⟨dim,?_⟩
  intro origin
  refine funded_mean_observation_of_cofinal_imp (fun _ ↦ 0) (blocked origin) ?_
  intro plan r tag k _ _ later
  obtain ⟨blocks,observed,persist⟩ := later
  refine ⟨blocks,observed,?_⟩
  intro m par price ε pos
  let cap := fundedEscapeLimit ag m par (plan.seed r) L α hα price
  obtain ⟨t,small,paid,failed⟩ := persist (min ε (cap:ℝ)) (lt_min pos cap.2)
  exact ⟨t,small.trans (min_le_left _ _),small.trans (min_le_right _ _),paid,failed⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_normal_obstruction
theorem _root_.CriticalEmbedding.Endpoint.original_metric_single_room_obstruction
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
      ∀ origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X,
        FundedMeanObservation (T:=FundedSlot idx n × FundedOrigin) ag g (fun plan r tag ↦
          ∃ blocks : PhysicalTransferBlocks ag,
            (∀ k, CorrectionSourceObservation ag (blocks.block k)
              (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
            let m := Convergence.Checks.outputGrade (blockExponent (r+1))
            let par := pricedGridParameters (κ:=Key) (q:=qFrame) j dual basis ag geometry r m
              (fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)) (plan.seed r)
            ∀ (price : ℝ≥0) (ε : ℝ), 0 < ε → ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧
              (t:ℝ) ≤ (fundedEscapeLimit ag m par (plan.seed r) L α hα price:ℝ) ∧
              FundedMotionReceipt ag j rowBound r (Convergence.Checks.outputGrade (blockExponent (r+1)))
                (plan.seed r) (t:ℝ) (t:ℝ) ∧
              FundedMetricReceipt qFrame ag g j rowBound r m (plan.seed r) (t:ℝ) (t:ℝ) ∧
              FundedGeometricFailure (q:=qFrame) j dual basis ag collar g h7
                (fun x ↦ scale • height x) chord gap L α guard hg rowBound origin plan blocks r
                (t:ℝ) t tag.1 tag.2) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,dim,blocked⟩ :=
      Endpoint.original_metric_normal_obstruction dual basis dimension g requestedJ absent
  letI := finite
  letI := decideIdx
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,?_⟩
  intro j qFrame
  refine ⟨dim,?_⟩
  intro origin
  refine funded_mean_observation_of_cofinal_imp
    (fun r ↦ fundedMetricEscapeReserve qFrame ag g j rowBound r
      (Convergence.Checks.outputGrade (blockExponent (r+1)))) (blocked origin) ?_
  intro plan r tag k large paid later
  obtain ⟨blocks,observed,persist⟩ := later
  refine ⟨blocks,observed,?_⟩
  intro m par price ε pos
  obtain ⟨η,hη,small,quote⟩ := paid.metric_window large pos
  obtain ⟨t,le,limit,receipt,failed⟩ := persist price η hη
  exact ⟨t,le.trans small,limit,receipt,quote t le,failed⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_single_room_obstruction

/-- The order and the complete smoothing quote precede the origin and
price book. After fixing the same blocks, one can prescribe any positive
decay power, scalar fee and jet threshold before choosing the failure. -/
theorem _root_.CriticalEmbedding.Endpoint.original_metric_priced_order_obstruction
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
      ∀ origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X,
        FundedMeanObservation (T:=FundedSlot idx n × FundedOrigin) ag g (fun plan r tag ↦
          ∃ blocks : PhysicalTransferBlocks ag,
            (∀ k, CorrectionSourceObservation ag (blocks.block k)
              (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
            let m := Convergence.Checks.outputGrade (blockExponent (r+1))
            let par := pricedGridParameters (κ:=Key) (q:=qFrame) j dual basis ag geometry r m
              (fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)) (plan.seed r)
            ∀ (price : ℝ≥0) (exponent : {a : ℝ // 0 < a}) (fee ε : ℝ), 0 < ε → ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧
              (t:ℝ)^(exponent:ℝ) * (1 + |fee| +
                high (blocks.block r).grade (Endpoint.fundedNormalOrder n requestedJ)) < ε ∧
              (t:ℝ) ≤ (fundedEscapeLimit ag m par (plan.seed r) L α hα price:ℝ) ∧
              FundedMotionReceipt ag j rowBound r (Convergence.Checks.outputGrade (blockExponent (r+1)))
                (plan.seed r) (t:ℝ) (t:ℝ) ∧
              FundedMetricReceipt qFrame ag g j rowBound r m (plan.seed r) (t:ℝ) (t:ℝ) ∧
              FundedGeometricFailureAt (q:=qFrame) j dual basis ag collar g h7
                (fun x ↦ scale • height x) chord gap L α guard hg rowBound origin
                (fun J₀ H ↦ J₀ = Endpoint.fundedNormalOrder n requestedJ ∧ H = high) plan blocks r
                (t:ℝ) t tag.1 tag.2) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let J₀ := Endpoint.fundedNormalOrder n requestedJ
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,dim,high,nn,blocked⟩ :=
      Endpoint.original_metric_slope_selected dual basis dimension g requestedJ absent
  letI := finite
  letI := decideIdx
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,?_⟩
  intro j qFrame
  refine ⟨dim,high,nn,?_⟩
  intro origin
  let reserve := fun r ↦
    let m := Convergence.Checks.outputGrade (blockExponent (r+1))
    max (fundedMetricEscapeReserve qFrame ag g j rowBound r m)
      (max (fundedOwnerPrice ag j r rowBound) (fundedQuadraticPrice ag j r m rowBound))
  refine funded_mean_observation_of_cofinal_imp reserve (blocked origin) ?_
  intro plan r tag k large paid later
  obtain ⟨blocks,observed,persist⟩ := later
  refine ⟨blocks,observed,?_⟩
  intro m par price exponent fee ε pos
  have gPaid : fundedMetricEscapeReserve qFrame ag g j rowBound r m ≤ (k:ℝ) :=
    (le_max_left _ _).trans large
  have orig : max (fundedOwnerPrice ag j r rowBound) (fundedQuadraticPrice ag j r m rowBound) ≤
      (k:ℝ) := (le_max_right _ _).trans large
  have one : (1:ℝ) ≤ (k:ℝ) := (le_max_left _ _).trans gPaid
  have hk : 1 ≤ k := by exact_mod_cast one
  let K := 1 + |fee| + high (blocks.block r).grade J₀
  have hp : 0 ≤ K := add_nonneg (by positivity) (nn _ _)
  let low := fundedEscapeLimit ag m par (plan.seed r) L α hα price
  let old := fundedFourthValueLimit rowBound ‖integerFeedbackStressRead j‖ (plan.seed r)
  let stop := fixedSourceThreshold K (exponent:ℝ) (ε/2)
  have usable := fixedSourceThreshold_spec hp exponent.property (half_pos pos)
  obtain ⟨η,hη,dη,common⟩ := paid.metric_window gPaid (lt_min pos low.2)
  obtain ⟨ζ,hζ,dζ,move⟩ := paid.motion ((le_max_right _ _).trans orig)
    (lt_min hη (lt_min old.2 usable.1))
  obtain ⟨t,tiny,failed⟩ := persist ζ hζ
  have sizes : (t:ℝ) ≤ min η (min (old:ℝ) stop) := tiny.trans dζ
  have compact := sizes.trans (min_le_left _ _)
  have tail := sizes.trans (min_le_right _ _)
  have scaled : (t:ℝ)^(exponent:ℝ) * K < ε := by
    have small := usable.2.2 t 1 t.2 (tail.trans (min_le_right _ _)) zero_lt_one le_rfl
      1 le_rfl K hp le_rfl
    simpa only [one_mul,pow_one] using small.trans_lt (half_lt_self pos)
  refine ⟨t,compact.trans (dη.trans (min_le_left _ _)),scaled,
    compact.trans (dη.trans (min_le_right _ _)),move t tiny,common t compact,?_⟩
  refine SelectedGridFailureWithRows.actual_priced_violation (q:=qFrame) j dual basis ag collar
    g h7 (fun x ↦ scale • height x) chord gap L α guard hg rowBound origin
    (fun J' high' ↦ J' = J₀ ∧ high' = high) (Endpoint.FundedPowerRows ag j qFrame J₀ high)
    ?_ plan blocks r t t tag.1 tag.2 failed paid ((le_max_left _ _).trans orig) hk
    (tail.trans (min_le_left _ _))
  intro Fstar s μ rowsAt
  exact ⟨J₀,le_max_right _ _,high,nn,⟨rfl,rfl⟩,rowsAt⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_priced_order_obstruction

/-- A failure has a real predecessor. On every positive block the very
same installation pays the requested observed arrays and any extra
installation cost, after the common plan and before picking the state. -/
theorem _root_.CriticalEmbedding.Endpoint.original_metric_tail_obstruction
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
      ∀ order : SpatialGridPriceBook → PhysicalTransferBlocks ag → ℕ → ℕ,
      ∀ cost : Endpoint.FundedTailCharge ag,
        FundedMeanObservation (T:=FundedSlot idx n × FundedOrigin) ag g (fun plan r tag ↦
          ∃ blocks : PhysicalTransferBlocks ag,
            (∀ k, CorrectionSourceObservation ag (blocks.block k)
              (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
            let m := Convergence.Checks.outputGrade (blockExponent (r+1))
            let par := pricedGridParameters (κ:=Key) (q:=qFrame) j dual basis ag geometry r m
              (fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)) (plan.seed r)
            tag.2 ≠ none ∧
            ∀ (price : ℝ≥0) (exponent : {a : ℝ // 0 < a}) (fee ε : ℝ), 0 < ε →
            ∃ (τ t : {v : ℝ // 0 < v}), (t:ℝ) ≤ (τ:ℝ) ∧ (τ:ℝ) ≤ ε ∧
              (t:ℝ)^(exponent:ℝ) * (1 + |fee| +
                high (blocks.block r).grade (Endpoint.fundedNormalOrder n requestedJ)) < ε ∧
              (t:ℝ) ≤ (fundedEscapeLimit ag m par (plan.seed r) L α hα price:ℝ) ∧
              FundedMotionReceipt ag j rowBound r (Convergence.Checks.outputGrade (blockExponent (r+1)))
                (plan.seed r) (t:ℝ) (t:ℝ) ∧
              FundedMetricReceipt qFrame ag g j rowBound r m (plan.seed r) (t:ℝ) (t:ℝ) ∧
              FundedGeometricChargedAt (q:=qFrame) j dual basis ag collar g h7
                (fun x ↦ scale • height x) chord gap L α guard hg rowBound
                (fun blocks _ ↦ center blocks)
                (fun J₀ H ↦ J₀ = Endpoint.fundedNormalOrder n requestedJ ∧ H = high)
                (fun J₀ Fstar s μ rooms chart fullPrice ↦
                  μ * (1 + ∑ l, |fullPrice l|)^(J₀+1) < 1 ∧
                  (r = 0 ∨ FundedTailPaid ag blocks r (order plan blocks r) (center blocks Fstar s μ)
                    s Fstar L hg t τ (cost plan blocks r τ Fstar s μ rooms chart fullPrice) exponent ε))
                plan blocks r
                (t:ℝ) t tag.1 tag.2) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  let J₀ := Endpoint.fundedNormalOrder n requestedJ
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,dim,high,nn,blocked⟩ :=
      Endpoint.original_metric_tail_selected dual basis dimension g requestedJ absent
  letI := finite
  letI := decideIdx
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,idx,finite,decideIdx,ag,cut,L,α,guard,hg,hL,hα,
    within,collar,b,beforePulse,rowBound,nonneg,?_⟩
  intro j qFrame
  refine ⟨dim,high,nn,?_⟩
  intro center order cost
  let origin := fun blocks (_ : ℝ) ↦ center blocks
  let charge := fundedTailBill ag L hg center order cost
  let reserve := fun r ↦
    let m := Convergence.Checks.outputGrade (blockExponent (r+1))
    max (fundedMetricEscapeReserve qFrame ag g j rowBound r m)
      (max (fundedOwnerPrice ag j r rowBound) (fundedQuadraticPrice ag j r m rowBound))
  refine funded_mean_observation_of_cofinal_imp reserve (blocked origin charge) ?_
  intro plan r tag k large paid later
  obtain ⟨blocks,observed,persist⟩ := later
  refine ⟨blocks,observed,?_⟩
  intro m par
  have gPaid : fundedMetricEscapeReserve qFrame ag g j rowBound r m ≤ (k:ℝ) :=
    (le_max_left _ _).trans large
  have orig : max (fundedOwnerPrice ag j r rowBound) (fundedQuadraticPrice ag j r m rowBound) ≤
      (k:ℝ) := (le_max_right _ _).trans large
  have one : (1:ℝ) ≤ (k:ℝ) := (le_max_left _ _).trans gPaid
  have hk : 1 ≤ k := by exact_mod_cast one
  have unit0 : 1 ≤ ((plan.seed r).meanError 0:ℝ) := by
    have energy := (paid.2.1 0).2
    exact one.trans (by exact_mod_cast energy)
  constructor
  · obtain ⟨_,_,_,_,laterSource,_⟩ := persist 1 zero_lt_one
    exact laterSource unit0
  intro price exponent fee ε pos
  let K := 1 + |fee| + high (blocks.block r).grade J₀
  have hp : 0 ≤ K := add_nonneg (by positivity) (nn _ _)
  let low := fundedEscapeLimit ag m par (plan.seed r) L α hα price
  let old := fundedFourthValueLimit rowBound ‖integerFeedbackStressRead j‖ (plan.seed r)
  let stop := fixedSourceThreshold K (exponent:ℝ) (ε/2)
  have usable := fixedSourceThreshold_spec hp exponent.property (half_pos pos)
  obtain ⟨η,hη,dη,common⟩ := paid.metric_window gPaid (lt_min pos low.2)
  obtain ⟨ζ,hζ,dζ,move⟩ := paid.motion ((le_max_right _ _).trans orig)
    (lt_min hη (lt_min old.2 usable.1))
  obtain ⟨τ,hτ,t,ht,_,failed⟩ := persist (min ζ (min 1 (exponent:ℝ)))
    (lt_min hζ (lt_min zero_lt_one exponent.2))
  have outer : (τ:ℝ) ≤ ζ := hτ.trans (min_le_left _ _)
  have tight : (τ:ℝ) ≤ min 1 (exponent:ℝ) := hτ.trans (min_le_right _ _)
  have tiny := ht.trans outer
  have goal : (τ:ℝ) ≤ ε :=
    outer.trans (dζ.trans ((min_le_left _ _).trans (dη.trans (min_le_left _ _))))
  have sizes : (t:ℝ) ≤ min η (min (old:ℝ) stop) := tiny.trans dζ
  have compact := sizes.trans (min_le_left _ _)
  have tail := sizes.trans (min_le_right _ _)
  have scaled : (t:ℝ)^(exponent:ℝ) * K < ε := by
    have small := usable.2.2 t 1 t.2 (tail.trans (min_le_right _ _)) zero_lt_one le_rfl
      1 le_rfl K hp le_rfl
    simpa only [one_mul,pow_one] using small.trans_lt (half_lt_self pos)
  refine ⟨τ,t,ht,goal,scaled,
    compact.trans (dη.trans (min_le_right _ _)),move t tiny,common t compact,?_⟩
  refine SelectedGridFailureWithRows.actual_charged_violation (q:=qFrame) j dual basis ag collar
    g h7 (fun x ↦ scale • height x) chord gap L α guard hg rowBound origin
    (fun J' high' ↦ J' = J₀ ∧ high' = high)
    (fun J' Fstar s μ rooms chart fullPrice ↦
      μ * (1 + ∑ l, |fullPrice l|)^(J'+1) < 1 ∧
      (r = 0 ∨ FundedTailPaid ag blocks r (order plan blocks r) (center blocks Fstar s μ)
        s Fstar L hg t τ (cost plan blocks r τ Fstar s μ rooms chart fullPrice) exponent ε))
    (Endpoint.FundedTailRows ag j qFrame J₀ high charge plan blocks r t τ)
    ?_ plan blocks r t t tag.1 tag.2 failed paid ((le_max_left _ _).trans orig) hk
    (tail.trans (min_le_left _ _))
  intro Fstar s μ rowsAt
  obtain ⟨rooms,chart,fullPrice,extra,cheap,actual⟩ := rowsAt
  refine ⟨J₀,le_max_right _ _,high,nn,⟨rfl,rfl⟩,rooms,chart,fullPrice,⟨cheap,?_⟩,cheap,actual⟩
  rcases extra with zero | purchase
  · exact Or.inl zero
  exact Or.inr (fundedTailPaid_of_price hg ht (tight.trans (min_le_left _ _))
    (tight.trans (min_le_right _ _)) goal purchase)

#print axioms CriticalEmbedding.Endpoint.original_metric_tail_obstruction

end FundedGrid
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
