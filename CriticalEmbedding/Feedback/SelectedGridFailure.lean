import CriticalEmbedding.Feedback.FundedNormalHistory
import CriticalEmbedding.Feedback.FundedPredecessor
import CriticalEmbedding.Feedback.PrimaryGeneration

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

section InstalledGridConsumer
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

/-- The same reached state pays both sampling bands, the fourth Gram
price and the collared mesh. The determinant price for the jet estimate
is the buffered price used by the actual selected grid words. -/
abbrev SelectedGridFailureWithState (later : Bool) (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ)
    (t : ℝ) (target : {v : ℝ // 0 < v}) (tag : FundedSlot idx n) (src : FundedOrigin)
    (roomRows : (M → Y) → {v : ℝ // 0 < v} → ℝ → ℝ → ℝ → Prop) : Prop :=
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
    2 ≤ I.K ∧ roomRows Fstar s μ guard rowBound ∧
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
        sys.standard r p ∧ FundedStartBound later plan r h hp hsmall p ∧ p.amplitude ≤ limitAt r ∧
        limitAt r ≤ t ∧ ‖p.low ag c s‖ < guard ∧
        PhysicalCorrectionOrderAt ag c s blocks.block g Fstar μ L α guard r (allQuarticOrders blocks depth r) p ∧
        QuarticFeedbackPassRows ag blocks depth c s hs g Fstar μ guard r p ∧
        IncomingReferenceRows ag blocks.block c s Fstar (fun _ _ ↦ fundedReferencePrice ag L guard)
          (fun _ _ ↦ fundedReferencePrice ag L guard) r p ∧
        FirstBlockFeedbackHessianAt ag blocks (allQuarticOrders blocks depth) c s Fstar r p ∧
        let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows
        let m := grade r
        let P := sampling r
        let fraction := SpatialGridPriceBook.fundedFraction j dual basis ag geometry collar plan r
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
        ∃ b : {t : ℝ // 0 < t},
          (b:ℝ) = physicalGridSpacing p.amplitude p.width (blocks.block r).ε P.detLoss fraction ∧
          (b:ℝ) ≤ 1 ∧ 2*materialGridRadius n b ≤ ag.radius ∧ 2*materialGridRadius n b ≤ collar.radius ∧
          (∀ y, y = blockExponent r ∨ y = blockExponent r+2*P.β → Real.sqrt (site.amplitude^y) ≤ b) ∧
          (∀ Δ : ℝ, site.amplitude^P.detLoss ≤ (commonMaterialDeterminantPrice (plan.seed r).determinant:ℝ)*Δ →
            materialGridRadius n b ≤ (commonMaterialSpectralFraction
              (fun i ↦ (plan.kernel r i).spectralFraction j dual basis (plan.inverse r i)):ℝ)*Δ) ∧
          (∀ (i : Fin 3) (Δ : ℝ), site.amplitude^P.detLoss ≤ ((plan.seed r).determinant i:ℝ)*Δ →
            (b:ℝ) ≤ Δ ∧ materialGridRadius n b ≤
              ((plan.kernel r i).spectralFraction j dual basis (plan.inverse r i):ℝ)*Δ) ∧
          ∀ o : idx → E n, ∃ box : Finset (Fin n → ℤ),
            ∃ stencil : ∀ a z, z ∈ tsupport (site.atlas.part a) →
              gridCardinalStencil (nativeChart (site.chart a) (o a) b z) ⊆ box,
            (∀ z, ((physicalGridPartition site.atlas site.center site.scale o b box stencil).fintsupport z).card ≤
              Fintype.card idx*2^n) ∧
            SelectedSpatialSourceObstruction (q:=q) j dual basis site r m (plan.inverse r) (plan.seed r)
              (plan.primaryK r) (plan.primaryFee r) o b box ∧
            FailedSpatialSourceReturn (q:=q) j dual basis site r m (plan.inverse r) (plan.seed r)
              (plan.primaryK r) (plan.primaryFee r) o b box (target:ℝ)

def SelectedGridFailureWithRows (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ)
    (t : ℝ) (target : {v : ℝ // 0 < v}) (tag : FundedSlot idx n) (src : FundedOrigin)
    (roomRows : (M → Y) → {v : ℝ // 0 < v} → ℝ → ℝ → ℝ → Prop) : Prop :=
  SelectedGridFailureWithState (q:=q) j dual basis ag collar
    g h7 heightMap chord gap L α guard hg rowBound origin false plan blocks r t target tag src roomRows

def SelectedGridFailureWithOrigin (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ)
    (t : ℝ) (target : {v : ℝ // 0 < v}) (tag : FundedSlot idx n) (src : FundedOrigin) : Prop :=
  SelectedGridFailureWithRows (q:=q) j dual basis ag collar
    g h7 heightMap chord gap L α guard hg rowBound origin plan blocks r t target tag src
    (Endpoint.FundedUpdatedRoomRows ag j q)

local notation "traceAt" => SelectedGridFailureWithOrigin (q:=q) j dual basis ag collar
  g h7 heightMap chord gap L α guard hg rowBound origin

def SelectedGridFailureAtSlot (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ)
    (t : ℝ) (target : {v : ℝ // 0 < v}) (tag : FundedSlot idx n) : Prop :=
  ∃ src, traceAt plan blocks r t target tag src

local notation "markedAt" => SelectedGridFailureAtSlot (q:=q) j dual basis ag collar
  g h7 heightMap chord gap L α guard hg rowBound origin

def SelectedGridFailureOn (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ)
    (t : ℝ) (target : {v : ℝ // 0 < v}) : Prop :=
  ∃ tag, markedAt plan blocks r t target tag

local notation "selectedAt" => SelectedGridFailureOn (q:=q) j dual basis ag collar
  g h7 heightMap chord gap L α guard hg rowBound origin
local notation "occursAt" => SpatialGridPriceBook.FailedOn (q:=q) j dual basis ag
  (spatialObservedPriceGeometry ag) collar g h7 heightMap chord gap L α guard hg rowBound origin

/-- The threshold depends only on the public data and the current entry.
It works for every transfer system meeting that threshold. -/
theorem exists_selected_grid_limit_with_state (later : Bool)
    (roomRows : (M → Y) → {v : ℝ // 0 < v} → ℝ → ℝ → ℝ → Prop)
    (plan : SpatialGridPriceBook) (r : ℕ)
    (t : ℝ) (pos : 0 < t) (target : {v : ℝ // 0 < v}) :
    ∃ limit : ℝ, 0 < limit ∧ limit ≤ t ∧
      ∀ blocks : PhysicalTransferBlocks ag,
        SpatialGridPriceBook.FailedWithState (q:=q) j dual basis ag (spatialObservedPriceGeometry ag) collar
          g h7 heightMap chord gap L α guard hg rowBound later origin plan blocks r limit roomRows →
        ∃ tag src, SelectedGridFailureWithState (q:=q) j dual basis ag collar
          g h7 heightMap chord gap L α guard hg rowBound origin later plan blocks r t target tag src roomRows := by
  let geom := spatialObservedPriceGeometry ag
  let m := Checks.outputGrade (blockExponent (r+1))
  let raw := fun i ↦ MaterialGridKernelCosts.rates basis (plan.inverse r i)
  let P := pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geom r m raw (plan.seed r)
  let fourth := installedSpatialGramRate (q:=q) j dual basis ag geom r m (plan.inverse r) (plan.seed r)
  let cost := installedSpatialGramLimit r fourth (target:ℝ) target.2
  let fit := installedSpatialCollarLimit P (plan.seed r)
  let band := fundedBandLimit r (plan.seed r).buffered target
  let test := fundedTestLimit ag r m
  let prior := fundedEarlierLimit ag r target
  let limit := min (min t (min (test:ℝ) (prior:ℝ))) (min (cost:ℝ) (min (fit:ℝ) (band:ℝ)))
  have ht : limit ≤ t := (min_le_left _ _).trans (min_le_left _ _)
  have near : limit ≤ min (test:ℝ) (prior:ℝ) := (min_le_left _ _).trans (min_le_right _ _)
  have htest : limit ≤ (test:ℝ) := near.trans (min_le_left _ _)
  have hprior : limit ≤ (prior:ℝ) := near.trans (min_le_right _ _)
  refine ⟨limit,lt_min (lt_min pos (lt_min test.2 prior.2)) (lt_min cost.2 (lt_min fit.2 band.2)),ht,?_⟩
  intro blocks bad
  obtain ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,hs,budget,bounded,reader,
    p,reached,std,start,small,tight,low,correction,pass,incoming,hess,missing⟩ := bad
  have all : p.amplitude ≤ min (cost:ℝ) (min (fit:ℝ) (band:ℝ)) :=
    small.trans (tight.trans (min_le_right _ _))
  have paid := le_min_iff.mp all
  have both := le_min_iff.mp paid.2
  have gram := installedSpatialGramLimit_spec r fourth (target:ℝ) target.2 p.positive paid.1
  let c := origin blocks h Fstar s μ
  let windows : FeedbackMaterialWindows ag Key := ⟨geom,fun _ _ _ ↦ 0,fun _ _ ↦ 0⟩
  have jet := PhysicalIterationStandard.funded_band_rows (g:=g) (c:=c) (s:=s) (p:=p)
    (budget:=budget) ticket hs smooth hμ hμ₁ hg std small correction P windows (plan.seed r).buffered target both.2
  obtain ⟨b,spacing,one,atlas,collared,bands,span,sizes,grids⟩ :=
    PhysicalIterationStandard.exists_failed_spatial_mesh (q:=q) j dual basis ag collar plan
      (c:=c) (s:=s) (hs:=hs) (g:=g) (r:=r) (p:=p)
      ticket smooth hμ hμ₁ std (small.trans (bounded r).2) both.1 missing
  let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r P p windows
  have loud : ¬ FundedQuietDemand site r m (plan.seed r) := by
    intro quiet
    let o : idx → X := fun _ ↦ 0
    obtain ⟨box,stencil,_⟩ := grids o
    let phase : Key → M → ℝ := fun _ _ ↦ 0
    let wave : Key → ℝ := fun _ ↦ 0
    let live := site.withMaterialPhases phase wave
    let primary := fundedEmptyPrimary live m (plan.primaryK r) (plan.primaryFee r)
    let cover := fundedEmptyCover live m (plan.primaryK r) (plan.primaryFee r)
    have few : cover.countRate ≤ (plan.seed r).primaryCount.coefficient := by
      change (0:ℝ≥0) ≤ _
      exact bot_le
    let fraction := SpatialGridPriceBook.fundedFraction j dual basis ag geom collar plan r
    have price := pricedGridAmplitudeCap_spec (κ:=Key) (q:=q) j dual basis ag geom r m raw (plan.seed r) fraction
    have eligible := small.trans (bounded r).2
    have hist := funded_quiet_history (q:=q) j dual basis site phase wave r m (plan.inverse r) (plan.seed r)
      (plan.primaryK r) (plan.primaryFee r) o b box stencil one bands rfl (eligible.trans price.2.2.2)
      (spatialObservedPriceGeometry_carries ag) quiet
    apply missing
    have gradeEq : (blocks.block (r+1)).grade = m := (ticket.prices (r+1)).1
    rw [gradeEq]
    exact ⟨phase,wave,box,primary,cover,few,hist⟩
  have obstruction (phase : Key → M → ℝ) (wave : Key → ℝ) :
      FundedNormalTest (q:=q) j dual basis site phase wave r m (plan.inverse r) (plan.seed r) := by
    let o : idx → X := fun _ ↦ 0
    obtain ⟨box,stencil,_⟩ := grids o
    let live := site.withMaterialPhases phase wave
    let primary := fundedEmptyPrimary live m (plan.primaryK r) (plan.primaryFee r)
    let cover := fundedEmptyCover live m (plan.primaryK r) (plan.primaryFee r)
    have denied : ¬ Nonempty (SpatialQuarticHistory (q:=q) j dual basis site phase wave r m
        (plan.inverse r) (plan.seed r) box primary.selected cover) := by
      intro history
      have few : cover.countRate ≤ (plan.seed r).primaryCount.coefficient := by
        change (0:ℝ≥0) ≤ _
        exact bot_le
      apply missing
      have gradeEq : (blocks.block (r+1)).grade = m := (ticket.prices (r+1)).1
      rw [gradeEq]
      exact ⟨phase,wave,box,primary,cover,few,history⟩
    let fraction := SpatialGridPriceBook.fundedFraction j dual basis ag geom collar plan r
    have price := pricedGridAmplitudeCap_spec (κ:=Key) (q:=q) j dual basis ag geom r m raw (plan.seed r) fraction
    have eligible := small.trans (bounded r).2
    intro placed B
    obtain ⟨lost,i,z,hz,k,hk,large⟩ := funded_normal_jet_obstruction (q:=q)
      j dual basis site phase wave r m (plan.inverse r) (plan.seed r)
      (plan.primaryK r) (plan.primaryFee r) o b box stencil one bands rfl (eligible.trans price.2.2.2)
      (spatialObservedPriceGeometry_carries ag) placed denied
    refine ⟨lost,i,z,hz,k,hk,?_⟩
    intro c₀
    refine ⟨large,?_⟩
    intro paidFourth
    apply funded_low_grade (q:=q) j dual basis site r m (plan.inverse r) (plan.seed r) rfl k
    by_contra high
    exact (not_lt_of_ge (FundedDemandMeanData.high_fourth (q:=q) j dual basis
      site phase wave r m (plan.inverse r) (plan.seed r) placed paidFourth i z hz k hk high)) large
  have defect := PhysicalIterationStandard.funded_physical_defect
    (g:=g) (c:=c) (s:=s) (p:=p) (budget:=budget) ticket hs smooth hμ hμ₁ hg std small P windows m (plan.seed r) loud
  have detect : 1 ≤ ((plan.seed r).meanError 0:ℝ) → FundedDemandTest site r m (plan.seed r) := by
    intro unit
    exact (PhysicalIterationStandard.funded_test_or_quiet (g:=g) (c:=c) (s:=s) (p:=p) (budget:=budget)
      ticket hs smooth hμ hμ₁ hg std small P windows m (plan.seed r) unit (small.trans (tight.trans htest))).resolve_right loud
  obtain ⟨tag,signedSlot⟩ := PhysicalIterationStandard.funded_signed_violation
    (g:=g) (c:=c) (s:=s) (p:=p) (budget:=budget) ticket hs smooth hμ hμ₁ hg std small P windows m (plan.seed r) loud
  let grade := fun k : ℕ ↦ Convergence.Checks.outputGrade (blockExponent (k+1))
  let rates := fun k (i : Fin 3) ↦ MaterialGridKernelCosts.rates basis (plan.inverse k i)
  let sampling := fun k ↦ pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geom k
    (grade k) (rates k) (plan.seed k)
  let book := fun k ↦ spatialFeedbackPrices (q:=q) j dual basis ag geom k
    (grade k) (plan.inverse k) (plan.seed k)
  let K : ℕ → Fin 4 → ℝ≥0 := fun k ↦ Fin.cases (plan.primaryK k) (fun i ↦ (book k i).1.toNNReal)
  let fee : ℕ → Fin 4 → ℝ≥0 := fun k ↦ Fin.cases (plan.primaryFee k) (fun i ↦ (book k i).2.toNNReal)
  obtain ⟨src,charged⟩ := funded_entry_source (r:=r) (p:=p) ticket I smooth c s hs hμ hg
    budget (fun k ↦ (sampling k).β) K fee hp hsmall target
      (small.trans (tight.trans hprior)) signedSlot reached
  refine ⟨tag,src,?_⟩
  unfold SelectedGridFailureWithState
  refine ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,hs,budget,
    bounded,reader,p,reached,std,start,small,tight.trans ht,low,correction,pass,incoming,hess,
    gram,jet,loud,obstruction,signedSlot,charged,defect,detect,b,spacing,one,atlas,collared,bands,span,sizes,?_⟩
  intro o
  obtain ⟨box,stencil,overlap,blocked⟩ := grids o
  refine ⟨box,stencil,overlap,blocked,?_⟩
  exact SelectedSpatialSourceObstruction.failed_return (q:=q) («ι»:=idx) (M:=M) j dual basis _ r m
    (plan.inverse r) (plan.seed r) (plan.primaryK r) (plan.primaryFee r) o b box (target:ℝ) blocked gram

theorem exists_selected_grid_limit_with_rows
    (roomRows : (M → Y) → {v : ℝ // 0 < v} → ℝ → ℝ → ℝ → Prop)
    (plan : SpatialGridPriceBook) (r : ℕ)
    (t : ℝ) (pos : 0 < t) (target : {v : ℝ // 0 < v}) :
    ∃ limit : ℝ, 0 < limit ∧ limit ≤ t ∧
      ∀ blocks : PhysicalTransferBlocks ag,
        SpatialGridPriceBook.FailedWithRows (q:=q) j dual basis ag (spatialObservedPriceGeometry ag) collar
          g h7 heightMap chord gap L α guard hg rowBound origin plan blocks r limit roomRows →
        ∃ tag src, SelectedGridFailureWithRows (q:=q) j dual basis ag collar
          g h7 heightMap chord gap L α guard hg rowBound origin plan blocks r t target tag src roomRows :=
  exists_selected_grid_limit_with_state (q:=q) j dual basis ag collar
    g h7 heightMap chord gap L α guard hg rowBound origin false roomRows plan r t pos target

/-- The first-state exclusion rules out the initial charge. The original
trace can be consumed unchanged with this separate origin receipt. -/
theorem exists_selected_grid_limit_with_later_rows
    (roomRows : (M → Y) → {v : ℝ // 0 < v} → ℝ → ℝ → ℝ → Prop)
    (plan : SpatialGridPriceBook) (r : ℕ)
    (t : ℝ) (pos : 0 < t) (target : {v : ℝ // 0 < v}) :
    ∃ limit : ℝ, 0 < limit ∧ limit ≤ t ∧
      ∀ blocks : PhysicalTransferBlocks ag,
        SpatialGridPriceBook.FailedWithLaterRows (q:=q) j dual basis ag (spatialObservedPriceGeometry ag) collar
          g h7 heightMap chord gap L α guard hg rowBound origin plan blocks r limit roomRows →
        ∃ tag src, (1 ≤ ((plan.seed r).meanError 0:ℝ) → src ≠ none) ∧
          SelectedGridFailureWithRows (q:=q) j dual basis ag collar
          g h7 heightMap chord gap L α guard hg rowBound origin plan blocks r t target tag src roomRows := by
  obtain ⟨limit,h₀,h₁,select⟩ := exists_selected_grid_limit_with_state (q:=q)
    j dual basis ag collar g h7 heightMap chord gap L α guard hg rowBound origin
    true roomRows plan r t pos target
  refine ⟨limit,h₀,h₁,?_⟩
  intro blocks bad
  obtain ⟨tag,src,found⟩ := select blocks bad
  obtain ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,hs,budget,bounded,reader,
    p,reached,std,start,small,tight,low,correction,pass,incoming,hess,
    gram,jet,loud,obstruction,signedSlot,charged,tail⟩ := found
  change p.amplitude ≤ h ∧ (1 ≤ ((plan.seed r).meanError 0:ℝ) →
    r = 0 → p ≠ PhysicalIterationState.first h hp hsmall) at start
  refine ⟨tag,src,?_,?_⟩
  · intro unit eq
    rcases charged with ⟨_,zero,first,_⟩ | ⟨_,_,_,_,_,nextSource,_⟩
    · exact start.2 unit zero first
    · rw [eq] at nextSource
      cases nextSource
  · exact ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,hs,budget,bounded,reader,
      p,reached,std,start.1,small,tight,low,correction,pass,incoming,hess,
      gram,jet,loud,obstruction,signedSlot,charged,tail⟩

#print axioms exists_selected_grid_limit_with_state
#print axioms exists_selected_grid_limit_with_later_rows

#print axioms exists_selected_grid_limit_with_rows

theorem exists_selected_grid_limit (plan : SpatialGridPriceBook) (r : ℕ)
    (t : ℝ) (pos : 0 < t) (target : {v : ℝ // 0 < v}) :
    ∃ limit : ℝ, 0 < limit ∧ limit ≤ t ∧
      ∀ blocks : PhysicalTransferBlocks ag, occursAt plan blocks r limit →
        selectedAt plan blocks r t target :=
  exists_selected_grid_limit_with_rows (q:=q) j dual basis ag collar
    g h7 heightMap chord gap L α guard hg rowBound origin
    (Endpoint.FundedUpdatedRoomRows ag j q) plan r t pos target

#print axioms exists_selected_grid_limit

/-- The complete book precedes all tolerances. Under failure of blanket
selection the transfer blocks may still depend on the tolerances. -/
theorem blocked_selected_grid_of_no_funding
    (nonePaid : ¬ ∃ plan : SpatialGridPriceBook,
      Endpoint.FundedSpatialGridHistories (q:=q) j dual basis ag (spatialObservedPriceGeometry ag) collar
        g h7 heightMap chord gap L α guard hg rowBound plan) :
    SpatialGridPriceBook.BlockedPrefix (fun plan r ↦
      ∀ t : ℝ, 0 < t → ∀ target : {v : ℝ // 0 < v},
      ∃ blocks : PhysicalTransferBlocks ag, selectedAt plan blocks r t target) := by
  obtain ⟨r,past,blocked⟩ := SpatialGridPriceBook.blocked_prefix_of_no_funding (q:=q)
    j dual basis ag (spatialObservedPriceGeometry ag) collar
    g h7 heightMap chord gap L α guard hg rowBound origin nonePaid
  refine ⟨r,past,?_⟩
  intro offer
  obtain ⟨plan,earlier,agree,persist⟩ := blocked offer
  refine ⟨plan,earlier,agree,?_⟩
  intro t ht target
  obtain ⟨limit,pos,_,convertAt⟩ := exists_selected_grid_limit (q:=q) j dual basis ag collar
    g h7 heightMap chord gap L α guard hg rowBound origin plan r t ht target
  obtain ⟨blocks,failed⟩ := persist limit pos
  exact ⟨blocks,convertAt blocks failed⟩

/-- On the original metric schedule the entire transfer system can
also be selected before the two positive tolerances. -/
theorem blocked_selected_grid_of_installed
    (failed : ∀ plan : SpatialGridPriceBook,
      Endpoint.InstalledSpatialBookFailure (q:=q) j dual basis ag (spatialObservedPriceGeometry ag)
        g h7 heightMap chord gap L α guard hg rowBound plan) :
    SpatialGridPriceBook.BlockedPrefix (fun plan r ↦
      ∃ blocks : PhysicalTransferBlocks ag,
        (∀ k, CorrectionSourceObservation ag (blocks.block k)
          (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
        ∀ t : ℝ, 0 < t → ∀ target : {v : ℝ // 0 < v}, selectedAt plan blocks r t target) := by
  obtain ⟨r,past,blocked⟩ := SpatialGridPriceBook.blocked_prefix_of_installed (q:=q)
    j dual basis ag (spatialObservedPriceGeometry ag) collar
    g h7 heightMap chord gap L α guard hg rowBound origin failed
  refine ⟨r,past,?_⟩
  intro offer
  obtain ⟨plan,earlier,agree,blocks,observed,persist⟩ := blocked offer
  refine ⟨plan,earlier,agree,blocks,observed,?_⟩
  intro t ht target
  obtain ⟨limit,pos,_,convertAt⟩ := exists_selected_grid_limit (q:=q) j dual basis ag collar
    g h7 heightMap chord gap L α guard hg rowBound origin plan r t ht target
  exact convertAt blocks (persist limit pos)

#print axioms blocked_selected_grid_of_no_funding
#print axioms blocked_selected_grid_of_installed
/-- Freeze a physical chart, two Euclidean basis indices and one sign.
An arbitrarily large comparison price is still exceeded in this same
slot. The blocks precede the accuracy in the original metric case. -/
def FundedFixedObservation {T : Type*} (ag : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M)
    (hard : SpatialGridPriceBook → ℕ → T → Prop) : Prop :=
  ∃ r : ℕ, ∃ past : SpatialGridPriceBook, ∀ offer : SpatialGridPriceBook,
    ∃ tag : T, ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
    let m := Checks.outputGrade (blockExponent (r+1))
    let R := (k:ℝ) * fundedSlotPrice n / (fundedOriginalMetricPrice ag g)^2
    ∃ plan : SpatialGridPriceBook, (∀ t < r, plan.AgreesAt past t) ∧
      plan.primaryK r = offer.primaryK r ∧ plan.primaryFee r = offer.primaryFee r ∧
      plan.inverse r = offer.inverse r ∧ plan.kernel r = offer.kernel r ∧
      plan.seed r = fundedMetricReserve ag g r m R (offer.seed r) ∧
      1 ≤ ((plan.seed r).meanError 0:ℝ) ∧
      (k:ℝ) ≤ ((plan.seed r).meanError 0:ℝ) / fundedRawDemandPrice ag r m / fundedSlotPrice n ∧
      hard plan r tag

theorem funded_fixed_observation {T : Type*} [Fintype T] (ag : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M)
    (hard : SpatialGridPriceBook → ℕ → T → Prop)
    (blocked : SpatialGridPriceBook.BlockedPrefix (fun plan r ↦ ∃ tag, hard plan r tag)) :
    FundedFixedObservation ag g hard := by
  obtain ⟨r,past,offers⟩ := funded_blocked_metric ag g blocked
  refine ⟨r,past,?_⟩
  intro offer
  apply funded_frequent_colour (T:=T)
  intro k
  let m := Checks.outputGrade (blockExponent (r+1))
  let R := (k:ℝ) * fundedSlotPrice n / (fundedOriginalMetricPrice ag g)^2
  obtain ⟨plan,prior,hK,hfee,hInv,hKer,hSeed,hunit,hpay,tag,later⟩ := offers offer R
  refine ⟨tag,plan,prior,hK,hfee,hInv,hKer,hSeed,hunit,?_,later⟩
  have hb := sq_pos_of_pos (fundedOriginalMetricPrice_pos ag g)
  have due := (le_div_iff₀ hb).mp hpay
  dsimp only [R] at due
  rw [div_mul_cancel₀ _ hb.ne'] at due
  exact (le_div_iff₀ (fundedSlotPrice_pos n)).mpr due

#print axioms funded_fixed_observation

def FundedFixedSlot (ag : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M)
    (hard : SpatialGridPriceBook → ℕ → FundedSlot idx n → Prop) : Prop :=
  FundedFixedObservation ag g hard

theorem funded_fixed_slot (ag : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M)
    (hard : SpatialGridPriceBook → ℕ → FundedSlot idx n → Prop)
    (blocked : SpatialGridPriceBook.BlockedPrefix (fun plan r ↦ ∃ tag, hard plan r tag)) :
    FundedFixedSlot ag g hard := funded_fixed_observation ag g hard blocked

#print axioms funded_fixed_slot

theorem fixed_slot_of_no_funding
    (nonePaid : ¬ ∃ plan : SpatialGridPriceBook,
      Endpoint.FundedSpatialGridHistories (q:=q) j dual basis ag (spatialObservedPriceGeometry ag) collar
        g h7 heightMap chord gap L α guard hg rowBound plan) :
    FundedFixedSlot ag g (fun plan r tag ↦
      ∀ ε : ℝ, 0 < ε → ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧
        ∃ blocks : PhysicalTransferBlocks ag, markedAt plan blocks r (t:ℝ) t tag) := by
  apply funded_fixed_slot
  obtain ⟨r,past,offers⟩ := blocked_selected_grid_of_no_funding (q:=q)
    j dual basis ag collar g h7 heightMap chord gap L α guard hg rowBound origin nonePaid
  refine ⟨r,past,?_⟩
  intro offer
  obtain ⟨plan,prior,agree,persist⟩ := offers offer
  refine ⟨plan,prior,agree,?_⟩
  apply funded_small_colour (fun tag t ↦ ∃ blocks : PhysicalTransferBlocks ag, markedAt plan blocks r (t:ℝ) t tag)
  intro t
  obtain ⟨blocks,tag,found⟩ := persist (t:ℝ) t.2 t
  exact ⟨tag,blocks,found⟩

theorem fixed_slot_of_installed
    (failed : ∀ plan : SpatialGridPriceBook,
      Endpoint.InstalledSpatialBookFailure (q:=q) j dual basis ag (spatialObservedPriceGeometry ag)
        g h7 heightMap chord gap L α guard hg rowBound plan) :
    FundedFixedSlot ag g (fun plan r tag ↦
      ∃ blocks : PhysicalTransferBlocks ag,
        (∀ k, CorrectionSourceObservation ag (blocks.block k)
          (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧ markedAt plan blocks r (t:ℝ) t tag) := by
  apply funded_fixed_slot
  obtain ⟨r,past,offers⟩ := blocked_selected_grid_of_installed (q:=q)
    j dual basis ag collar g h7 heightMap chord gap L α guard hg rowBound origin failed
  refine ⟨r,past,?_⟩
  intro offer
  obtain ⟨plan,prior,agree,blocks,observed,persist⟩ := offers offer
  obtain ⟨tag,uniform⟩ := funded_small_colour
    (fun tag t ↦ markedAt plan blocks r (t:ℝ) t tag) (fun t ↦ persist (t:ℝ) t.2 t)
  exact ⟨plan,prior,agree,tag,blocks,observed,uniform⟩

#print axioms fixed_slot_of_no_funding
#print axioms fixed_slot_of_installed


theorem fixed_source_of_no_funding
    (nonePaid : ¬ ∃ plan : SpatialGridPriceBook,
      Endpoint.FundedSpatialGridHistories (q:=q) j dual basis ag (spatialObservedPriceGeometry ag) collar
        g h7 heightMap chord gap L α guard hg rowBound plan) :
    FundedFixedObservation (T:=FundedSlot idx n × FundedOrigin) ag g (fun plan r tag ↦
      ∀ ε : ℝ, 0 < ε → ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧
        ∃ blocks : PhysicalTransferBlocks ag, traceAt plan blocks r (t:ℝ) t tag.1 tag.2) := by
  apply funded_fixed_observation
  obtain ⟨r,past,offers⟩ := blocked_selected_grid_of_no_funding (q:=q)
    j dual basis ag collar g h7 heightMap chord gap L α guard hg rowBound origin nonePaid
  refine ⟨r,past,?_⟩
  intro offer
  obtain ⟨plan,prior,agree,persist⟩ := offers offer
  refine ⟨plan,prior,agree,?_⟩
  apply funded_small_colour (fun (tag : FundedSlot idx n × FundedOrigin) t ↦ ∃ blocks : PhysicalTransferBlocks ag, traceAt plan blocks r (t:ℝ) t tag.1 tag.2)
  intro t
  obtain ⟨blocks,tag,source,found⟩ := persist (t:ℝ) t.2 t
  exact ⟨(tag,source),blocks,found⟩

theorem fixed_source_of_installed
    (failed : ∀ plan : SpatialGridPriceBook,
      Endpoint.InstalledSpatialBookFailure (q:=q) j dual basis ag (spatialObservedPriceGeometry ag)
        g h7 heightMap chord gap L α guard hg rowBound plan) :
    FundedFixedObservation (T:=FundedSlot idx n × FundedOrigin) ag g (fun plan r tag ↦
      ∃ blocks : PhysicalTransferBlocks ag,
        (∀ k, CorrectionSourceObservation ag (blocks.block k)
          (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧ traceAt plan blocks r (t:ℝ) t tag.1 tag.2) := by
  apply funded_fixed_observation
  obtain ⟨r,past,offers⟩ := blocked_selected_grid_of_installed (q:=q)
    j dual basis ag collar g h7 heightMap chord gap L α guard hg rowBound origin failed
  refine ⟨r,past,?_⟩
  intro offer
  obtain ⟨plan,prior,agree,blocks,observed,persist⟩ := offers offer
  obtain ⟨tag,uniform⟩ := funded_small_colour
    (fun (tag : FundedSlot idx n × FundedOrigin) t ↦ traceAt plan blocks r (t:ℝ) t tag.1 tag.2) (by
      intro t
      obtain ⟨slot,src,found⟩ := persist (t:ℝ) t.2 t
      exact ⟨(slot,src),found⟩)
  exact ⟨plan,prior,agree,tag,blocks,observed,uniform⟩

#print axioms fixed_source_of_no_funding
#print axioms fixed_source_of_installed

/-- The three movement prices, the three mean errors and both coarse
prices are fixed together. The fourth error also buys the high orders
of the Gram of the second mean. No loss exponent is changed. -/
def fundedAllMeans (r m k : ℕ) (cost : NativeGridSeedCosts) : NativeGridSeedCosts :=
  let d := quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0
  let charge := ((d+3:ℕ):ℝ≥0)*max (cost.mean 0).coefficient (k:ℝ≥0)
  fundedFourthReserve (n:=n) r m {cost with
    meanMovement := fun i ↦ max charge (max (cost.meanMovement i) (k:ℝ≥0))
    meanError := fun i ↦ max (cost.meanError i) (k:ℝ≥0)
    mean := fun i ↦ ⟨max (cost.mean i).coefficient (k:ℝ≥0),(cost.mean i).loss⟩}

def FundedAllMeansPaid (r m k : ℕ) (cost : NativeGridSeedCosts) : Prop :=
  fundedFourthBudget (n:=n) r m cost ∧
    (∀ i, (k:ℝ≥0) ≤ cost.meanMovement i ∧ (k:ℝ≥0) ≤ cost.meanError i) ∧
    fundedMovementBudget (n:=n) r m cost ∧ ∀ i, (k:ℝ≥0) ≤ (cost.mean i).coefficient

theorem fundedAllMeans_paid (r m k : ℕ) (cost : NativeGridSeedCosts) :
    FundedAllMeansPaid (n:=n) r m k (fundedAllMeans (n:=n) r m k cost) := by
  refine ⟨fundedFourthReserve_paid (n:=n) _ _ _,?_,le_max_left _ _,fun _ ↦ le_max_right _ _⟩
  intro i
  refine ⟨(le_max_right _ _).trans (le_max_right _ _),?_⟩
  by_cases two : i = 2
  · subst i
    exact (le_max_right _ _).trans (le_max_left _ _)
  · simp only [fundedAllMeans,fundedFourthReserve,if_neg two]
    exact le_max_right _ _

theorem fundedAllMeans_parameters
    (r m k : ℕ) (cost : NativeGridSeedCosts) (rates : Fin 3 → MixedInverseRates)
    (fraction : {v : ℝ // 0 < v}) :
    let geom := spatialObservedPriceGeometry ag
    let updated := fundedAllMeans (n:=n) r m k cost
    pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geom r m rates updated =
      pricedGridParameters (κ:=Key) (q:=q) j dual basis ag geom r m rates cost ∧
    pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geom r m rates updated fraction =
      pricedGridAmplitudeCap (κ:=Key) (q:=q) j dual basis ag geom r m rates cost fraction := by
  intro geom updated
  refine ⟨?_,rfl⟩
  let loss := fun data : NativeGridSeedCosts ↦ nativeGridParameterLoss
    (κ:=Key) («ι»:=idx) (q:=q) (M:=M) j dual basis r m (fun i ↦ (rates i).buffered)
    (data.physicalAtlasPrices ag geom.window geom.closed geom.inside r m) (nativeGridCountRate idx n)
  have equal : loss updated = loss cost := by funext i; fin_cases i <;> rfl
  exact congrArg (fun terms : Fin 3 → ℝ ↦ physicalSamplingParameters n r (feedbackLossTotal Finset.univ terms)
    (feedbackLossTotal_nonneg Finset.univ terms)) equal

#print axioms fundedAllMeans_paid
#print axioms fundedAllMeans_parameters

theorem fundedMetricReserve_paid_all (r m k : ℕ) (R : ℝ) (cost : NativeGridSeedCosts)
    (paid : FundedAllMeansPaid (n:=n) r m k cost) :
    FundedAllMeansPaid (n:=n) r m k (fundedMetricReserve ag g r m R cost) := by
  refine ⟨paid.1,?_,paid.2.2⟩
  intro i
  refine ⟨(paid.2.1 i).1,(paid.2.1 i).2.trans ?_⟩
  fin_cases i
  · exact (fundedMetricReserve_spec ag g r m R cost).1
  · exact le_rfl
  · exact le_rfl

#print axioms fundedMetricReserve_paid_all

/-- With the same sampling exponents and cap, request simultaneous
increases of all mean prices before choosing the state. -/
def FundedMeanObservation {T : Type*} (ag : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M)
    (hard : SpatialGridPriceBook → ℕ → T → Prop) : Prop :=
  ∃ r : ℕ, ∃ past : SpatialGridPriceBook, ∀ offer : SpatialGridPriceBook,
    ∃ tag : T, ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
    let m := Checks.outputGrade (blockExponent (r+1))
    let R := (k:ℝ) * fundedSlotPrice n / (fundedOriginalMetricPrice ag g)^2
    ∃ plan : SpatialGridPriceBook, (∀ t < r, plan.AgreesAt past t) ∧
      plan.primaryK r = offer.primaryK r ∧ plan.primaryFee r = offer.primaryFee r ∧
      plan.inverse r = offer.inverse r ∧ plan.kernel r = offer.kernel r ∧
      plan.seed r = fundedMetricReserve ag g r m R (fundedAllMeans (n:=n) r m k (offer.seed r)) ∧
      FundedAllMeansPaid (n:=n) r m k (plan.seed r) ∧
      1 ≤ ((plan.seed r).meanError 0:ℝ) ∧
      (k:ℝ) ≤ ((plan.seed r).meanError 0:ℝ) / fundedRawDemandPrice ag r m / fundedSlotPrice n ∧
      hard plan r tag

theorem funded_mean_observation {T : Type*} [Fintype T] (ag : BufferedScalarAtlas idx n M) (g : Reference.Draft.Metric n M)
    (hard : SpatialGridPriceBook → ℕ → T → Prop)
    (blocked : SpatialGridPriceBook.BlockedPrefix (fun plan r ↦ ∃ tag, hard plan r tag)) :
    FundedMeanObservation ag g hard := by
  obtain ⟨r,past,offers⟩ := funded_blocked_metric ag g blocked
  refine ⟨r,past,?_⟩
  intro offer
  apply funded_frequent_colour (T:=T)
  intro k
  let m := Checks.outputGrade (blockExponent (r+1))
  let R := (k:ℝ) * fundedSlotPrice n / (fundedOriginalMetricPrice ag g)^2
  let quote : SpatialGridPriceBook :=
    {offer with seed := fun i ↦ fundedAllMeans (n:=n) i (Checks.outputGrade (blockExponent (i+1))) k (offer.seed i)}
  obtain ⟨plan,prior,hK,hfee,hInv,hKer,hSeed,hunit,hpay,tag,later⟩ := offers quote R
  have bought : FundedAllMeansPaid (n:=n) r m k (plan.seed r) := by
    rw [hSeed]
    exact fundedMetricReserve_paid_all ag g r m k R _ (fundedAllMeans_paid (n:=n) r m k (offer.seed r))
  refine ⟨tag,plan,prior,hK,hfee,hInv,hKer,hSeed,bought,hunit,?_,later⟩
  have hb := sq_pos_of_pos (fundedOriginalMetricPrice_pos ag g)
  have due := (le_div_iff₀ hb).mp hpay
  dsimp only [R] at due
  rw [div_mul_cancel₀ _ hb.ne'] at due
  exact (le_div_iff₀ (fundedSlotPrice_pos n)).mpr due

#print axioms funded_mean_observation

theorem fixed_mean_source_of_no_funding
    (nonePaid : ¬ ∃ plan : SpatialGridPriceBook,
      Endpoint.FundedSpatialGridHistories (q:=q) j dual basis ag (spatialObservedPriceGeometry ag) collar
        g h7 heightMap chord gap L α guard hg rowBound plan) :
    FundedMeanObservation (T:=FundedSlot idx n × FundedOrigin) ag g (fun plan r tag ↦
      ∀ ε : ℝ, 0 < ε → ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧
        ∃ blocks : PhysicalTransferBlocks ag, traceAt plan blocks r (t:ℝ) t tag.1 tag.2) := by
  apply funded_mean_observation
  obtain ⟨r,past,offers⟩ := blocked_selected_grid_of_no_funding (q:=q)
    j dual basis ag collar g h7 heightMap chord gap L α guard hg rowBound origin nonePaid
  refine ⟨r,past,?_⟩
  intro offer
  obtain ⟨plan,prior,agree,persist⟩ := offers offer
  refine ⟨plan,prior,agree,?_⟩
  apply funded_small_colour (fun (tag : FundedSlot idx n × FundedOrigin) t ↦ ∃ blocks : PhysicalTransferBlocks ag, traceAt plan blocks r (t:ℝ) t tag.1 tag.2)
  intro t
  obtain ⟨blocks,tag,source,found⟩ := persist (t:ℝ) t.2 t
  exact ⟨(tag,source),blocks,found⟩

theorem fixed_mean_source_of_installed
    (failed : ∀ plan : SpatialGridPriceBook,
      Endpoint.InstalledSpatialBookFailure (q:=q) j dual basis ag (spatialObservedPriceGeometry ag)
        g h7 heightMap chord gap L α guard hg rowBound plan) :
    FundedMeanObservation (T:=FundedSlot idx n × FundedOrigin) ag g (fun plan r tag ↦
      ∃ blocks : PhysicalTransferBlocks ag,
        (∀ k, CorrectionSourceObservation ag (blocks.block k)
          (allQuarticOrders blocks (nativeGridFeedbackDepth n) k)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ t : {v : ℝ // 0 < v}, (t:ℝ) ≤ ε ∧ traceAt plan blocks r (t:ℝ) t tag.1 tag.2) := by
  apply funded_mean_observation
  obtain ⟨r,past,offers⟩ := blocked_selected_grid_of_installed (q:=q)
    j dual basis ag collar g h7 heightMap chord gap L α guard hg rowBound origin failed
  refine ⟨r,past,?_⟩
  intro offer
  obtain ⟨plan,prior,agree,blocks,observed,persist⟩ := offers offer
  obtain ⟨tag,uniform⟩ := funded_small_colour
    (fun (tag : FundedSlot idx n × FundedOrigin) t ↦ traceAt plan blocks r (t:ℝ) t tag.1 tag.2) (by
      intro t
      obtain ⟨slot,src,found⟩ := persist (t:ℝ) t.2 t
      exact ⟨(slot,src),found⟩)
  exact ⟨plan,prior,agree,tag,blocks,observed,uniform⟩

#print axioms fixed_mean_source_of_no_funding
#print axioms fixed_mean_source_of_installed

end InstalledGridConsumer

end CriticalEmbedding.Convergence

end

noncomputable section

namespace CriticalEmbedding.Convergence

open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped ContDiff Topology NNReal

/-- Consume one generated spatial history on this state. Its cover belongs
to the selected primary. Its three later weights use the same windows and
the same price schedule as the chosen physical blocks. -/
theorem physicalQuarticPacketSolve_of_spatial_generation
    {«ι» J S F M : Type*} {n q : ℕ} [Fintype «ι»] [DecidableEq «ι»]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
    [T2Space M] [CompactSpace M]
    (j : S ≃ₗ[ℝ] SymmetricSquare (E n)) (dual : Module.Basis J ℝ (StrongDual ℝ (E n)))
    (basis : Module.Basis J ℝ F) (atlas : BufferedScalarAtlas «ι» n M)
    (geometry : MixedPriceGeometry atlas) (inverse : ℕ → Fin 3 → MixedInverseRates)
    (cost : ℕ → NativeGridSeedCosts) (primaryK primaryFee : ℕ → ℝ≥0)
    (chosen : PhysicalTransferBlocks atlas) (centers : «ι» → E n)
    (e : {v : ℝ // 0 < v}) (small : (e:ℝ) ≤ 1)
    (g : Reference.Draft.Metric n M) (Fout : M → E (criticalDim n))
    (smooth : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ Fout)
    (μ : ℝ) (μpos : 0 < μ) (μone : μ ≤ 1)
    (r : ℕ) (sampling : PhysicalFeedbackParameters n r)
    (state : PhysicalIterationState (n:=n) (M:=M))
    (phase₀ : «ι» → (ℕ ⊕ ℕ) → E n → ℝ) (wave₀ : «ι» → (ℕ ⊕ ℕ) → ℝ) :
    let grade := fun k => Checks.outputGrade (blockExponent (k+1))
    let book := fun k m => spatialFeedbackPrices (q:=q) j dual basis atlas geometry k m (inverse k) (cost k)
    let K := fun k m => (Fin.cases (primaryK k) (fun i => (book k m i).1.toNNReal) : Fin 4 → ℝ≥0)
    let fee := fun k m => (Fin.cases (primaryFee k) (fun i => (book k m i).2.toNNReal) : Fin 4 → ℝ≥0)
    QuarticBlockPrices chosen
      (fun k => quarticBlockComparisonPrice (grade k) (K k (grade k)) (fee k (grade k)))
      (fun k => quarticBlockVelocityPrice (K k (grade k))) →
    let m := (chosen.block (r+1)).grade
    let site := physicalMixedSite atlas geometry centers e small (chosen.block r) g Fout smooth
      μ μpos μone r sampling.β sampling.beta_pos.le sampling.fine_width state phase₀ wave₀
    (∃ (phase : (ℕ ⊕ ℕ) → M → ℝ) (wave : (ℕ ⊕ ℕ) → ℝ) (box : Finset (Fin n → ℤ))
       (primary : PrimaryFeedbackComponents (site.withMaterialPhases phase wave) m (primaryK r) (primaryFee r))
       (cover : MixedPrimaryCover (site.withMaterialPhases phase wave) primary.selected),
       cover.countRate ≤ (cost r).primaryCount.coefficient ∧
       Nonempty (SpatialQuarticHistory (q:=q) j dual basis site phase wave r m
         (inverse r) (cost r) box primary.selected cover)) →
    PhysicalQuarticPacketSolve atlas centers e small chosen.block g Fout ((e:ℝ)*μ) r sampling.β state := by
  intro grade book K fee prices m site generation
  obtain ⟨phase,wave,box,primary,cover,many,⟨history⟩⟩ := generation
  let windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ) := ⟨geometry,phase₀,wave₀⟩
  obtain ⟨selected,raw⟩ := reached_quartic_components_of_spatial_history (q:=q)
    j dual basis atlas chosen centers e small g Fout smooth μ μpos μone r sampling windows
    (inverse r) (cost r) (primaryK r) (primaryFee r) state phase wave box primary cover many history
  have same : m = grade r := (prices (r+1)).1
  have velocity : quarticBlockVelocityPrice (K r m) ≤ (chosen.block r).velocityPrice := by
    rw [same]
    exact (prices r).2.2.2.ge
  have comparison : quarticBlockComparisonPrice m (K r m) (fee r m) ≤ (chosen.block r).comparisonPrice := by
    rw [same]
    exact (prices r).2.2.1.ge
  exact physicalQuarticPacketSolve_of_components atlas centers e small chosen.block g Fout
    ((e:ℝ)*μ) r sampling.β state (K r m) (fee r m) velocity comparison (selected:=selected) raw

#print axioms physicalQuarticPacketSolve_of_spatial_generation

end CriticalEmbedding.Convergence

end
