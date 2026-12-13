import CriticalEmbedding.Feedback.FundedInstallation
import CriticalEmbedding.Feedback.FundedInverseSchedule

noncomputable section
namespace CriticalEmbedding.Endpoint

open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open Convergence Convergence.Smoothing Installation Installation.FirstJetClass Installation.PolarGap
  Installation.NativeAccelerationJets Installation.TerminalMetricBudget Installation.TerminalShapeBudget
  Installation.TerminalMetricBudget.InstalledPacket CriticalEmbedding.Phase1
  Correction.Phase1 Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open scoped BigOperators ContDiff Topology NNReal Classical
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {M idx S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [Fintype idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- The funded partition is fixed before the centers and the old chart
before the state. The block cap pays the width of the actual smoothing
pair, so the comparison in every material window has the original row bound. -/
theorem FundedRightInverseRows.at_reached_normal_sites
    {ag : BufferedScalarAtlas idx n M} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {F : M → Y} {s : {v : ℝ // 0 < v}} {μ guard rowBound : ℝ}
    (funded : FundedRightInverseRows ag j q F s μ guard rowBound)
    (blocks : PhysicalTransferBlocks ag) (g : Reference.Draft.Metric n M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    {κ : Type*} [DecidableEq κ] :
    ∃ J : ℕ, physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1 ≤ J ∧
    ∃ high : ℕ → ℕ → ℝ, (∀ m N, 0 ≤ high m N) ∧
    ∃ (rooms : Finset M) (chart : ↥rooms → idx) (fullPrice : ↥rooms → ℝ)
      (part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M)),
      μ * (1 + ∑ l, |fullPrice l|)^(J+1) < 1 ∧ (∀ x : M, ∑ l, part l x = 1) ∧
      (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
      ∀ (c : idx → X) (r NOrd : ℕ) (l : ↥rooms),
        let i := chart l
        let ep := ag.nativeCharts c s i
        let f₀ := nativeReferenceMap ag c s F i
        ∃ (old : NormalMeanChart S q F ep ((s:ℝ)*μ))
          (ef : X → CriticalEmbedding.E q →L[ℝ] Y)
          (gainF : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q),
          old.support = ep '' tsupport (part l) ∧ old.stress = j ∧
          old.frame = (fun z ↦ (ef z).comp (gainF z)) ∧
          old.row = physicalMaterialShapeRow j μ f₀ ef gainF ∧
          Installation.TerminalSampledShape.NativeFundedFullNormalRoomJet J old.domain μ f₀ (fullPrice l) ∧
          ∀ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (p : PhysicalIterationState (n:=n) (M:=M)),
            p.amplitude ≤ finiteExitCap ag blocks budget guard hg r → ‖p.low ag c s‖ ≤ guard →
            ∀ (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ),
            let site := reachedMixedPhysicalSite ag blocks c s hs g F smooth μ hμ hμ₁ r sampling p windows
            let fbar := nativeReferenceMap ag c s site.reference i
            let moved := carrierTransportedFrame f₀ fbar ef
            ∃ upd : NormalMeanChart S q site.reference ep ((s:ℝ)*μ),
              upd.domain = old.domain ∧ upd.support = old.support ∧ upd.metric = old.metric ∧
              upd.stress = old.stress ∧ upd.frame = (fun z ↦ (moved z).comp (gainF z)) ∧
              upd.row = physicalMaterialShapeRow j μ fbar moved gainF ∧
              upd.support ⊆ site.obs i ∧
              FundedShapeLow upd.domain (site.obs i) μ f₀ fbar ∧
              (∀ x ∈ upd.domain, ∀ d ≤ NOrd,
                (p.width*p.amplitude^(blocks.block r).ε)^(d-1) *
                  ‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian (μ⁻¹ • (fbar-f₀))) x‖ ≤
                    high (blocks.block r).grade NOrd) ∧
              ∀ x ∈ upd.domain, ‖upd.row x‖ ≤ rowBound ∧
                ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (upd.row x)‖ ≤ rowBound ∧ ‖upd.frame x‖ ≤ 1 ∧
                ‖fderiv ℝ (fun y ↦ metricKernelProjection
                  (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (upd.row y)) x‖ ≤ rowBound ∧
                ∀ h v, v ∈ (upd.row x).ker → ‖fderiv ℝ upd.row x h v‖ ≤ rowBound * ‖h‖ * ‖v‖ := by
  obtain ⟨J,order,high,nn,rooms,chart,fullPrice,cheap,part,total,inside,updates⟩ := funded
  refine ⟨J,order,high,nn,rooms,chart,fullPrice,part,cheap,total,inside,?_⟩
  intro c r NOrd l i ep f₀
  obtain ⟨old,ef,gainF,support,stress,frame,row,normal,move⟩ :=
    updates (blocks.block r).grade NOrd c l
  refine ⟨old,ef,gainF,support,stress,frame,row,normal,?_⟩
  intro hs budget p entry low sampling windows site
  let b := p.width*p.amplitude^(blocks.block r).ε
  have width := physicalUniformThreshold_buffer ag blocks.block budget guard hg r p.positive
    (entry.trans (finiteExitCap_le_uniform ag blocks budget guard hg r)) p.width_pos p.width_le_one
  let σ := (s:ℝ)*μ
  let demand := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  have placement : site.reference = physicalSourceComparison ag s (blocks.block r) g F μ p :=
    (physicalMixedSite_sourceComparison ag windows.geometry c s hs (blocks.block r) g F smooth μ hμ hμ₁
      r sampling.β sampling.beta_pos.le sampling.fine_width p windows.phase windows.wavelength).1
  rw [placement]
  exact move p low b width.1 width.2.1 width.2.2 demand

#print axioms CriticalEmbedding.Endpoint.FundedRightInverseRows.at_reached_normal_sites

/-- The funded partition is fixed before the centers and the old chart
before the state. The block cap pays the width of the actual smoothing
pair, so the comparison in every material window has the original row bound. -/
theorem FundedRightInverseRows.at_reached_sites
    {ag : BufferedScalarAtlas idx n M} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {F : M → Y} {s : {v : ℝ // 0 < v}} {μ guard rowBound : ℝ}
    (funded : FundedRightInverseRows ag j q F s μ guard rowBound)
    (blocks : PhysicalTransferBlocks ag) (g : Reference.Draft.Metric n M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hg : 0 < guard)
    {κ : Type*} [DecidableEq κ] :
    ∃ (rooms : Finset M) (chart : ↥rooms → idx)
      (part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M)), (∀ x : M, ∑ l, part l x = 1) ∧
      (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
      ∀ (c : idx → X) (r : ℕ) (l : ↥rooms),
        let i := chart l
        let ep := ag.nativeCharts c s i
        let f₀ := nativeReferenceMap ag c s F i
        ∃ (old : NormalMeanChart S q F ep ((s:ℝ)*μ))
          (ef : X → CriticalEmbedding.E q →L[ℝ] Y)
          (gainF : X → CriticalEmbedding.E q →L[ℝ] CriticalEmbedding.E q),
          old.support = ep '' tsupport (part l) ∧ old.stress = j ∧
          old.frame = (fun z ↦ (ef z).comp (gainF z)) ∧
          old.row = physicalMaterialShapeRow j μ f₀ ef gainF ∧
          ∀ (hs : (s:ℝ) ≤ 1) (budget : ℕ → ℝ) (p : PhysicalIterationState (n:=n) (M:=M)),
            p.amplitude ≤ finiteExitCap ag blocks budget guard hg r → ‖p.low ag c s‖ ≤ guard →
            ∀ (sampling : PhysicalFeedbackParameters n r) (windows : FeedbackMaterialWindows ag κ),
            let site := reachedMixedPhysicalSite ag blocks c s hs g F smooth μ hμ hμ₁ r sampling p windows
            let fbar := nativeReferenceMap ag c s site.reference i
            let moved := carrierTransportedFrame f₀ fbar ef
            ∃ upd : NormalMeanChart S q site.reference ep ((s:ℝ)*μ),
              upd.domain = old.domain ∧ upd.support = old.support ∧ upd.metric = old.metric ∧
              upd.stress = old.stress ∧ upd.frame = (fun z ↦ (moved z).comp (gainF z)) ∧
              upd.row = physicalMaterialShapeRow j μ fbar moved gainF ∧
              upd.support ⊆ site.obs i ∧
              ∀ x ∈ upd.domain, ‖upd.row x‖ ≤ rowBound ∧
                ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (upd.row x)‖ ≤ rowBound ∧ ‖upd.frame x‖ ≤ 1 ∧
                ‖fderiv ℝ (fun y ↦ metricKernelProjection
                  (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (upd.row y)) x‖ ≤ rowBound ∧
                ∀ h v, v ∈ (upd.row x).ker → ‖fderiv ℝ upd.row x h v‖ ≤ rowBound * ‖h‖ * ‖v‖ := by
  obtain ⟨_,_,_,_,rooms,chart,_,part,_,total,inside,updates⟩ :=
    funded.at_reached_normal_sites (κ:=κ) blocks g smooth hμ hμ₁ hg
  refine ⟨rooms,chart,part,total,inside,?_⟩
  intro c r l i ep f₀
  obtain ⟨old,ef,gainF,support,stress,frame,row,_,move⟩ := updates c r 0 l
  refine ⟨old,ef,gainF,support,stress,frame,row,?_⟩
  intro hs budget p entry low sampling windows site fbar moved
  obtain ⟨upd,domain,supp,metric,st,fr,rr,seen,_,_,prices⟩ :=
    move hs budget p entry low sampling windows
  exact ⟨upd,domain,supp,metric,st,fr,rr,seen,prices⟩

#print axioms CriticalEmbedding.Endpoint.FundedRightInverseRows.at_reached_sites

end CriticalEmbedding.Endpoint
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

@[reducible] private local instance (priority := 2500) fundedFailureRiemannianENorm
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

section FundedEntry
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {idx S F J : Type*} [Fintype idx] [DecidableEq idx]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
  (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
  (basis : Module.Basis J ℝ F) (ag : BufferedScalarAtlas idx n M)
  (geometry : MixedPriceGeometry ag) (collar : MaterialPhaseCollar ag geometry.window)

local notation "capAt" => SpatialGridPriceBook.fundedCap (q:=q) j dual basis ag geometry collar

variable (g : Reference.Draft.Metric n M) (h7 : 7 ≤ n)
  (heightMap : M → CriticalEmbedding.E ((n-2)*(n-1)/2))
  (chord gap L α guard : ℝ) (hg : 0 < guard) (rowBound : ℝ)

/-- The right inverse belongs to the same installed map, scale and slope as
the failed execution. -/
def SpatialGridPriceBook.FailedWithInverse
    (origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X)
    (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ) (t : ℝ) : Prop :=
  SpatialGridPriceBook.FailedWithRows (q:=q) j dual basis ag geometry collar
    g h7 heightMap chord gap L α guard hg rowBound origin plan blocks r t
    (Endpoint.FundedRightInverseRows ag j q)

theorem SpatialGridPriceBook.FailedWithInverse.toFailedOn
    (origin : PhysicalTransferBlocks ag → ℝ → (M → Y) → {v : ℝ // 0 < v} → ℝ → idx → X)
    (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ) (t : ℝ)
    (bad : SpatialGridPriceBook.FailedWithInverse (q:=q) j dual basis ag geometry collar
      g h7 heightMap chord gap L α guard hg rowBound origin plan blocks r t) :
    SpatialGridPriceBook.FailedOn (q:=q) j dual basis ag geometry collar
      g h7 heightMap chord gap L α guard hg rowBound origin plan blocks r t := by
  obtain ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,tail⟩ := bad
  unfold SpatialGridPriceBook.FailedOn SpatialGridPriceBook.FailedWithRows
  exact ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,
    Endpoint.FundedRightInverseRows.toRows rows,tail⟩

#print axioms SpatialGridPriceBook.FailedWithInverse.toFailedOn

end FundedEntry

set_option maxHeartbeats 8800000 in
/-- The atlas and both operator bounds are fixed before the centre rule.
For every offer at the blocked slot one plan and one observed family of
blocks suffice for all positive failure thresholds. -/
theorem _root_.CriticalEmbedding.Endpoint.original_metric_inverse_blocked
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
        SpatialGridPriceBook.BlockedPrefix (fun plan r ↦
          ∃ blocks : PhysicalTransferBlocks ag,
            (∀ k, CorrectionSourceObservation ag (blocks.block k)
              (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
            ∀ t : ℝ, 0 < t → SpatialGridPriceBook.FailedWithInverse (q:=qFrame) j dual basis ag geometry collar
              g h7 (fun x ↦ scale • height x) chord gap L α guard hg rowBound origin plan blocks r t) := by
  classical
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨h7,height,scale,posScale,chord,gap,bounds,hpos,inventory,b,Tg,ag,cut,L,α,guard,hg,hL,hα,
    within,rowBound,nonneg,buy⟩ :=
    Endpoint.absoluteEndpoint_original_metric_atlas_schedules_with_inverse_price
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
  intro origin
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
  obtain ⟨blocks,⟨ticket,observed⟩,mc,mcPos,allowance,install⟩ := buy K fee sampling
  let bad := SpatialGridPriceBook.FailedWithInverse (q:=qFrame) j dual basis ag geometry collar
    g h7 (fun x ↦ scale • height x) chord gap L α guard hg rowBound origin plan blocks
  suffices ∃ r, ∀ t : ℝ, 0 < t → bad r t by
    obtain ⟨r,persist⟩ := this
    exact ⟨r,blocks,observed,persist⟩
  apply funded_recurs bad
  intro limit pos
  let request := fun r ↦ min (SpatialGridPriceBook.fundedCap (q:=qFrame) j dual basis ag geometry collar plan r)
    (limit r)
  have positive (r : ℕ) : 0 < request r := lt_min
    (SpatialGridPriceBook.fundedCap_pos (q:=qFrame) j dual basis ag geometry collar plan r) (pos r)
  let initial := weightInitialAllowance request mc
  let h := installedQuarticAmplitude ag blocks initial guard hg
  have spec := installedQuarticAmplitude_spec ag blocks initial (weightInitialAllowance_pos positive mcPos) guard hg
  obtain ⟨Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,atCenter⟩ := install request positive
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
  unfold bad SpatialGridPriceBook.FailedWithInverse SpatialGridPriceBook.FailedWithRows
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

#print axioms CriticalEmbedding.Endpoint.original_metric_inverse_blocked

end FundedGrid
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
