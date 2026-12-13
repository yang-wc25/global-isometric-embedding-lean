import CriticalEmbedding.Feedback.FundedSlopeJets
import CriticalEmbedding.Feedback.FundedInverseSelection

noncomputable section
namespace CriticalEmbedding.Endpoint
open Set Manifold Bundle GlobalEmbedding.Paper
open Convergence Convergence.Smoothing Installation Installation.FirstJetClass Installation.PolarGap
  Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
  Installation.TerminalMetricBudget.InstalledPacket CriticalEmbedding.Phase1
  Correction.Phase1 Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open scoped Classical BigOperators ContDiff Topology

variable {n q : ℕ} {M idx S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- Keep both the old order and every update price in the parameters.
Only the finite rooms and their prices are chosen by this installation. -/
def FundedPowerRows (ag : BufferedScalarAtlas idx n M) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (q J : ℕ) (high : ℕ → ℕ → ℝ) (F : M → Y) (s : {v : ℝ // 0 < v}) (μ guard B : ℝ) : Prop :=
  ∃ (rooms : Finset M) (chart : ↥rooms → idx) (fullPrice : ↥rooms → ℝ),
    μ * (1 + ∑ l, |fullPrice l|)^(J+1) < 1 ∧
    FundedNormalInverseRows ag j q F s μ guard B J high rooms chart fullPrice

theorem FundedPowerRows.toInverse
    {ag : BufferedScalarAtlas idx n M} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {J : ℕ} {high : ℕ → ℕ → ℝ} {F : M → Y} {s : {v : ℝ // 0 < v}} {μ guard B : ℝ}
    (rows : FundedPowerRows ag j q J high F s μ guard B)
    (order : physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1 ≤ J)
    (nn : ∀ m N, 0 ≤ high m N) :
    FundedRightInverseRows ag j q F s μ guard B := by
  obtain ⟨rooms,chart,fullPrice,cheap,normal⟩ := rows
  exact normal.toInverse order nn cheap

#print axioms FundedPowerRows.toInverse
end CriticalEmbedding.Endpoint
end

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

section SlopeGridConsumer
open CriticalEmbedding.Reference CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

variable {idx J S F M : Type*} {n q : ℕ} [Fintype idx] [DecidableEq idx]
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

local notation "Rows" => ((M → Y) → {v : ℝ // 0 < v} → ℝ → ℝ → ℝ → Prop)
local notation "traceRows" => SelectedGridFailureWithRows (q:=q) j dual basis ag collar
  g h7 heightMap chord gap L α guard hg rowBound origin

/-- Weaken only a receipt on the installed map, retaining every observation. -/
theorem SelectedGridFailureWithRows.map_room_rows
    {plan : SpatialGridPriceBook} {blocks : PhysicalTransferBlocks ag} {r : ℕ} {t : ℝ}
    {target : {v : ℝ // 0 < v}} {tag : FundedSlot idx n} {src : FundedOrigin}
    {rows nextRows : Rows}
    (step : ∀ Fstar s μ, rows Fstar s μ guard rowBound → nextRows Fstar s μ guard rowBound)
    (bad : traceRows plan blocks r t target tag src rows) :
    traceRows plan blocks r t target tag src nextRows := by
  obtain ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,receipt,tail⟩ := bad
  unfold SelectedGridFailureWithRows
  exact ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,step Fstar s μ receipt,tail⟩

/-- First select the actual state and then keep a fixed finite observation
at arbitrarily small thresholds. The predicate on that state is arbitrary. -/
theorem funded_selected_fixed_rows (rows : Rows)
    (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ)
    (persist : ∀ t : ℝ, 0 < t →
      SpatialGridPriceBook.FailedWithRows (q:=q) j dual basis ag (spatialObservedPriceGeometry ag) collar
        g h7 heightMap chord gap L α guard hg rowBound origin plan blocks r t rows) :
    ∃ tag : FundedSlot idx n × FundedOrigin, ∀ ε : ℝ, 0 < ε →
      ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧ traceRows plan blocks r (t:ℝ) t tag.1 tag.2 rows := by
  apply funded_small_colour (fun (tag : FundedSlot idx n × FundedOrigin) t ↦
    traceRows plan blocks r (t:ℝ) t tag.1 tag.2 rows)
  intro t
  obtain ⟨limit,pos,_,selectAt⟩ := exists_selected_grid_limit_with_rows (q:=q)
    j dual basis ag collar g h7 heightMap chord gap L α guard hg rowBound origin rows plan r (t:ℝ) t.2 t
  obtain ⟨slot,src,found⟩ := selectAt blocks (persist limit pos)
  exact ⟨(slot,src),found⟩

#print axioms SelectedGridFailureWithRows.map_room_rows
#print axioms funded_selected_fixed_rows

end SlopeGridConsumer
end CriticalEmbedding.Convergence
end

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal BigOperators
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

@[reducible] private local instance (priority := 2500) fundedSlopeRiemannianENorm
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
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 12800000 in
/-- The high prices are fixed before the center rule and the chosen plan.
The order is exactly the one used for the original installation. -/
theorem _root_.CriticalEmbedding.Endpoint.original_metric_slope_selected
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
      ∃ high : ℕ → ℕ → ℝ, (∀ m N, 0 ≤ high m N) ∧
      ∀ origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X,
        FundedMeanObservation (T:=FundedSlot idx n × FundedOrigin) ag g (fun plan r tag ↦
          ∃ blocks : PhysicalTransferBlocks ag,
            (∀ k, CorrectionSourceObservation ag (blocks.block k)
              (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
            ∀ ε : ℝ, 0 < ε → ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧
              SelectedGridFailureWithRows (q:=qFrame) j dual basis ag collar g h7
                (fun x ↦ scale • height x) chord gap L α guard hg rowBound origin plan blocks r
                (t:ℝ) t tag.1 tag.2
                (Endpoint.FundedPowerRows ag j qFrame (Endpoint.fundedNormalOrder n requestedJ) high)) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,hpos,inventory,b,Tg,ag,cut,L,α,guard,hg,hL,hα,
    within,rowBound,nonneg,high,highNN,buy⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_schedules_with_normal_price
      (κ:=Key) (g:=g) (requestedJ:=requestedJ) dimension
  refine ⟨h7,height,scale,posScale,chord,gap,bounds,Tg.ids,inferInstance,inferInstance,ag,cut,L,α,guard,hg,hL,hα,within,?_⟩
  intro geometry
  obtain ⟨collar⟩ := exists_materialPhaseCollar ag geometry.window geometry.closed geometry.inside
  refine ⟨collar,b,inventory.beforePulse,rowBound,nonneg,?_⟩
  intro j qFrame
  constructor
  · have slots : qFrame = inventory.beforePulse+(1+((2*n-1)-n)) := by simp [qFrame]
    have held := inventory.heldCount
    have total := CriticalEmbedding.Coefficients.stressHeldCount hpos
    have count := CriticalEmbedding.Coefficients.stressCoordinateCount n
    omega
  refine ⟨high,highNN,?_⟩
  intro origin
  apply funded_mean_observation
  apply funded_blocked_prefix
  intro plan
  let grade := fun r : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (r+1))
  let rates := fun r (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
  let sampling := fun r ↦ pricedGridParameters (κ:=Key) (q:=qFrame) j dual basis ag geometry r (grade r) (rates r) (plan.seed r)
  let book := fun r ↦ spatialFeedbackPrices (q:=qFrame) j dual basis ag geometry r (grade r) (plan.inverse r) (plan.seed r)
  let K : ℕ → Fin 4 → ℝ≥0 := fun r ↦ Fin.cases (plan.primaryK r) (fun i ↦ (book r i).1.toNNReal)
  let fee : ℕ → Fin 4 → ℝ≥0 := fun r ↦ Fin.cases (plan.primaryFee r) (fun i ↦ (book r i).2.toNNReal)
  let depth := nativeGridFeedbackDepth n
  let windows : FeedbackMaterialWindows ag Key := ⟨geometry, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩
  obtain ⟨blocks,⟨ticket,observed⟩,mc,mcPos,allowance,install⟩ :=
    (buy K fee sampling).slopeWindow
  let J₀ := Endpoint.fundedNormalOrder n requestedJ
  let rowsAt := Endpoint.FundedPowerRows ag j qFrame J₀ high
  let bad := fun r t ↦ SpatialGridPriceBook.FailedWithRows (q:=qFrame) j dual basis ag geometry collar
    g h7 (fun x ↦ scale • height x) chord gap L α guard hg rowBound origin plan blocks r t rowsAt
  suffices ∃ r, ∀ t : ℝ, 0 < t → bad r t by
    obtain ⟨r,persist⟩ := this
    obtain ⟨tag,uniform⟩ := funded_selected_fixed_rows (q:=qFrame) j dual basis ag collar
      g h7 (fun x ↦ scale • height x) chord gap L α guard hg rowBound origin rowsAt plan blocks r persist
    exact ⟨r,tag,blocks,observed,uniform⟩
  apply funded_recurs bad
  intro limit pos
  let request := fun r ↦ min (SpatialGridPriceBook.fundedCap (q:=qFrame) j dual basis ag geometry collar plan r)
    (limit r)
  have positive (r : ℕ) : 0 < request r := lt_min
    (SpatialGridPriceBook.fundedCap_pos (q:=qFrame) j dual basis ag geometry collar plan r) (pos r)
  let initial := weightInitialAllowance request mc
  let h := installedQuarticAmplitude ag blocks initial guard hg
  have spec := installedQuarticAmplitude_spec ag blocks initial (weightInitialAllowance_pos positive mcPos) guard hg
  obtain ⟨_,rooms,chart,fullPrice,maxA,ratio,_,_,atPrice⟩ := install request positive
  let bill := (1 + ∑ l, |fullPrice l|)^(J₀+1)
  obtain ⟨u,hu,atSlope⟩ := atPrice 1 zero_lt_one bill
  let μ := u/2
  have hμ : 0 < μ := half_pos hu
  obtain ⟨_,paid,_,_,A,hA,slope,Fstar,smooth,s,hμ₁,I,length,normal,atCenter⟩ :=
    atSlope μ ⟨hμ,half_lt_self hu⟩
  have cheap : μ * bill < 1 :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hμ.le).trans_lt paid
  have rows : rowsAt Fstar s μ guard rowBound := ⟨rooms,chart,fullPrice,cheap,normal⟩
  let c := origin blocks h Fstar s μ
  obtain ⟨hs,budget,rowPrice,under,atZero,same,rowPos,reference,measured,reader,hessian,run⟩ := atCenter c
  have bounded (r : ℕ) : finiteExitCap ag blocks budget guard hg r ≤ request r :=
    ((CriticalEmbedding.Endpoint.finiteExitCap_le_uniform ag blocks budget guard hg r).trans
      (min_le_left _ _)).trans ((under r).2.trans (min_le_left _ _))
  by_contra noFailure
  apply absent
  refine (run ?_).exists_prescribed_metric
  unfold ReachedFeedbackComponents
  intro β σ limitAt sys record r p reached std small low correction pass incoming hess
  by_contra missing
  apply noFailure
  have startBound : p.amplitude ≤ h := reached_weight_amplitude_le_initial (A:=ag) (B:=blocks)
    (c:=c) (s:=s) (hs:=hs) (g:=g) (Fstar:=Fstar) (μ:=μ) (ρ:=guard) (hρ:=hg)
    (h:=h) (hp:=spec.1) (hsmall:=spec.2.1) (analytic:=budget) (β:=β)
    (record:=record) (r:=r) (p:=p) reached
  have uniform := funded_reference_price_uniform (blocks:=blocks) (budget:=budget)
    (depth:=nativeGridFeedbackDepth n) hs smooth hμ hμ₁ hg small low.le correction incoming hess
  refine ⟨r,?_⟩
  unfold bad SpatialGridPriceBook.FailedWithRows
  refine ⟨ticket,h,spec.1,spec.2.1,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,hs,budget,
    fun k ↦ ⟨(under k).1,(bounded k).trans (min_le_left _ _)⟩,reader,p,reached,std,startBound,small,
    (bounded r).trans (min_le_right _ _),low,correction,pass,uniform,hess,?_⟩
  intro site m possible
  obtain ⟨phase,wave,box,primary,cover,many,⟨hist⟩⟩ := possible
  apply missing
  obtain ⟨actual,_,parts,_⟩ := reached_feedback_components_of_spatial_history (q:=qFrame) j dual basis ag
    blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) windows (plan.inverse r) (plan.seed r)
    (plan.primaryK r) (plan.primaryFee r) p phase wave box primary cover many hist
  let price := fun m ↦ spatialFeedbackPrices (q:=qFrame) j dual basis ag geometry r m (plan.inverse r) (plan.seed r)
  let kAt : ℕ → Fin 4 → ℝ≥0 := fun m ↦ Fin.cases (plan.primaryK r) (fun i ↦ (price m i).1.toNNReal)
  let feeAt : ℕ → Fin 4 → ℝ≥0 := fun m ↦ Fin.cases (plan.primaryFee r) (fun i ↦ (price m i).2.toNNReal)
  have gradeEq : (blocks.block (r+1)).grade = grade r := (ticket.prices (r+1)).1
  have hk : K r = kAt (blocks.block (r+1)).grade := congrArg kAt gradeEq.symm
  have hf : fee r = feeAt (blocks.block (r+1)).grade := congrArg feeAt gradeEq.symm
  refine ⟨actual,?_⟩
  rw [hk,hf]
  exact ⟨parts⟩

#print axioms CriticalEmbedding.Endpoint.original_metric_slope_selected

end FundedGrid
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
