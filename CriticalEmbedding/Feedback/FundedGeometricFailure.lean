import CriticalEmbedding.Feedback.FundedMetricProjection
import CriticalEmbedding.Feedback.ElectionCosts
import CriticalEmbedding.Feedback.FundedOwnerPositions
import CriticalEmbedding.Feedback.FundedMetricEscape
import CriticalEmbedding.Feedback.FundedInverseSelection
import CriticalEmbedding.Feedback.FundedFirstPrices
import CriticalEmbedding.Feedback.FundedSlopeSelection

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open Endpoint Installation Correction.Phase1 Smoothing
open scoped BigOperators ContDiff Topology NNReal

section SelectedOwnerContact
open CriticalEmbedding.Phase1 Correction.IntegerCarriers
open scoped Classical
open Installation.FirstJetClass
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance fundedContactFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance fundedContactFormSpace (n : ℕ) :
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


/-- Only kernel jets, the sum of derivative prices, or a fourth-order failure remain. -/
def FundedDifferentialViolation (site : MixedPhysicalSite Key idx n M) {cnt : ℕ}
    (summands : Fin cnt → QuarticMeanField n M) (K : idx → X → X → X → ℝ)
    (r m : ℕ) (τ : ℝ) (cost : NativeGridSeedCosts) : Prop :=
  let d := nativeGridFeedbackDepth n r
  let G₀ := quarticFeedbackBase m d 0
  let G₄ := quarticFeedbackBase m d 2
  let P := finiteNormalMean Finset.univ summands
  let «D» := fun (a : idx) (z : X) (i : Fin cnt) (k : ℕ) ↦
    Real.sqrt (site.amplitude^(blockExponent r))^k *
      ‖iteratedFDeriv ℝ (k+1) ((summands i).field ∘ ((site.chart a).symm : X → M)) z‖
  (∃ a z, z ∈ site.obs a ∧ ∃ k ≤ G₀, ∃ u v : X,
    ((cost.meanError 0:ℝ)*site.amplitude^(9/8:ℝ))*(‖u‖*‖v‖) <
      site.δ^k * ‖iteratedFDeriv ℝ k (K a u v) z‖) ∨
  (∃ a z, z ∈ site.obs a ∧ ∃ k : Fin cnt → ℕ, (∀ i, k i ≤ G₀+2) ∧
    (cost.mean 0).value site.amplitude site.δ τ 1 < ∑ i, «D» a z i (k i)) ∨
  (¬ Nonempty (FundedFourthPlacement site r m cost P.field) ∧
    ∃ a z, z ∈ site.obs a ∧ ∃ k ≤ G₄, blockExponent r * (k:ℝ) < 67/400 ∧
      let c := site.δ^k * ‖iteratedFDeriv ℝ (k+1) (P.field ∘ ((site.chart a).symm : X → M)) z‖
      (cost.meanError 2:ℝ)*site.amplitude^(1/8:ℝ) < (2:ℝ)^G₄*c*c)

/-- An actual blocked execution with both solves on the same rooms.
The two zeroth order movement tests have been discharged. -/
def FundedGeometricChargedAt
    (booked : ℕ → (ℕ → ℕ → ℝ) → Prop)
    (funded : ℕ → (M → Y) → {v : ℝ // 0 < v} → ℝ →
      (rooms : Finset M) → (↥rooms → idx) → (↥rooms → ℝ) → Prop)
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
        (∃ b : {t : ℝ // 0 < t},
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
              (plan.primaryK r) (plan.primaryFee r) o b box (target:ℝ)) ∧
        ∃ (rooms : Finset M) (chart : ↥rooms → idx)
          (part : SmoothPartitionOfUnity (↥rooms) IM M (univ : Set M)), (∀ x : M, ∑ l, part l x = 1) ∧
          (∀ l, tsupport (part l) ⊆ (ag.chart (chart l)).source) ∧
        let owner := fun l : ↥rooms ↦ ag.nativeCharts c s (chart l)
        ∃ (N : ∀ l, NormalMeanChart S q site.reference (owner l) σ) (means : ↥rooms → QuarticMeanField n M),
          (∃ J₀ : ℕ, physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1 ≤ J₀ ∧
            ∃ high : ℕ → ℕ → ℝ, (∀ m₀ d, 0 ≤ high m₀ d) ∧
            booked J₀ high ∧ ∃ fullPrice : ↥rooms → ℝ,
            funded J₀ Fstar s μ rooms chart fullPrice ∧ ∀ l,
              FundedShapeLow (N l).domain (site.obs (chart l)) μ
                (nativeReferenceMap ag c s Fstar (chart l))
                (nativeReferenceMap ag c s site.reference (chart l)) ∧
              FundedShapeComparison J₀ (N l).domain μ (p.width*p.amplitude^(blocks.block r).ε)
                (nativeReferenceMap ag c s Fstar (chart l))
                (nativeReferenceMap ag c s site.reference (chart l))
                (fullPrice l) (high (blocks.block r).grade J₀) ∧
              FundedObservedFirstPrice (site.obs (chart l)) (N l).domain α L μ (fullPrice l)
                (high (blocks.block r).grade J₀) (nativeReferenceMap ag c s Fstar (chart l))
                (nativeReferenceMap ag c s site.reference (chart l)) ∧
              FundedWeightedShape J₀ (site.obs (chart l)) (N l).domain α L μ
                (high (blocks.block r).grade J₀) (nativeReferenceMap ag c s site.reference (chart l)) ∧
              FundedStableRoom site g j rowBound (chart l) (N l)) ∧
          (∀ l, (N l).support = owner l '' tsupport (part l) ∧ (N l).stress = j ∧
            (∀ x ∈ (N l).domain, ‖(N l).row x‖ ≤ rowBound) ∧ tsupport (means l).field ⊆ tsupport (part l)) ∧
          let cnt := Fintype.card ↥rooms
          let name : Fin cnt ≃ ↥rooms := (Fintype.equivFin ↥rooms).symm
          let summands := fun i : Fin cnt ↦ means (name i)
          let kernelCheck := fun (a : idx) (u v z : X) ↦
            let ob := site.chart a
            ∑ l,
              let back := (owner l : M → X) ∘ (ob.symm : X → M)
              let J := fderiv ℝ back z
              let t := (N l).stress.symm (symmetricSquareProduct X (J u) (J v))
              part l (ob.symm z) * (N l).readGlobalMeanTensor site.demand (back z) ((N l).kernelPart (back z) t)
          FundedPlacementTest site summands kernelCheck ∧
          FundedDifferentialViolation site summands kernelCheck r m (P.β+P.η) (plan.seed r) ∧
          (∀ l z, (N l).metric z = (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv) ∧
          (∀ l, ∀ x ∈ (N l).domain, ‖fderiv ℝ (fun y ↦
            metricKernelProjection ((N l).metric y) ((N l).row y)) x‖ ≤ rowBound ∧
            ∀ h v, v ∈ ((N l).row x).ker → ‖fderiv ℝ (N l).row x h v‖ ≤ rowBound * ‖h‖ * ‖v‖) ∧
          FundedOwnerFormula site part owner N site.demand means ∧
          let placed := finiteNormalMean Finset.univ summands
          ∃ returned : ↥rooms → QuarticMeanField n M,
            FundedOwnerFormula site part owner N (fundedNegativeGram placed) returned ∧
            (¬ Nonempty (FundedFourthPlacement site r m (plan.seed r) placed.field) →
              FundedFourthDifferential j dual basis site r m (plan.inverse r) (plan.seed r) chart part N means returned) ∧
            FundedInverseContact site part owner N j rowBound (plan.seed r) means returned ∧
            (q+n = criticalDim n →
              FundedPlacementTest site (fun _ : Fin 1 ↦ placed) kernelCheck ∧
              FundedTotalExcess site placed kernelCheck r m (P.β+P.η) (plan.seed r)) ∧
            (¬ Nonempty (FundedFourthPlacement site r m (plan.seed r) placed.field) →
              FundedFourthTotal j dual basis site r m (plan.inverse r) (plan.seed r) chart part N means returned) ∧
            (q+n = criticalDim n → FundedMotionReceipt ag j rowBound r m (plan.seed r) t (target:ℝ) →
              FundedMeasuredMotion site chart part N placed kernelCheck r m (P.β+P.η) (plan.seed r) ∧
              ∀ (hα : 0 < α) (price : ℝ≥0),
                t ≤ (fundedEscapeLimit ag m P (plan.seed r) L α hα price:ℝ) →
                FundedNormalEscape site chart part N placed kernelCheck r m (P.β+P.η) (plan.seed r) price ∧
                FundedShapeEscape (fundedShapePrice j rowBound) site chart part N placed kernelCheck
                  r m (P.β+P.η) (plan.seed r) price ∧
                (FundedMetricReceipt q ag g j rowBound r m (plan.seed r) t (target:ℝ) →
                  FundedMetricEscape j site r m (plan.seed r) chart part N g rowBound (P.β+P.η) price))

def FundedGeometricFailureAt
    (booked : ℕ → (ℕ → ℕ → ℝ) → Prop)
    (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ)
    (t : ℝ) (target : {v : ℝ // 0 < v}) (tag : FundedSlot idx n) (src : FundedOrigin) : Prop :=
  FundedGeometricChargedAt (q:=q) j dual basis ag collar g h7 heightMap chord gap L α guard hg
    rowBound origin booked (fun J₀ _ _ μ _ _ fullPrice ↦ μ * (1 + ∑ l, |fullPrice l|)^(J₀+1) < 1)
    plan blocks r t target tag src

def FundedGeometricFailure
    (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ)
    (t : ℝ) (target : {v : ℝ // 0 < v}) (tag : FundedSlot idx n) (src : FundedOrigin) : Prop :=
  FundedGeometricFailureAt (q:=q) j dual basis ag collar g h7 heightMap chord gap L α guard hg
    rowBound origin (fun _ _ ↦ True) plan blocks r t target tag src

/-- The first room solves the demand, the second solves the negative Gram
of that very answer. All row data are retained, including their germs. -/
theorem SelectedGridFailureWithRows.actual_charged_violation
    (booked : ℕ → (ℕ → ℕ → ℝ) → Prop)
    (funded : ℕ → (M → Y) → {v : ℝ // 0 < v} → ℝ →
      (rooms : Finset M) → (↥rooms → idx) → (↥rooms → ℝ) → Prop)
    (rowsAt : (M → Y) → {v : ℝ // 0 < v} → ℝ → ℝ → ℝ → Prop)
    (readRows : ∀ Fstar s μ, rowsAt Fstar s μ guard rowBound →
      ∃ J₀ : ℕ, physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1 ≤ J₀ ∧
      ∃ high : ℕ → ℕ → ℝ, (∀ m₀ d, 0 ≤ high m₀ d) ∧ booked J₀ high ∧
        ∃ (rooms : Finset M) (chart : ↥rooms → idx) (fullPrice : ↥rooms → ℝ),
        funded J₀ Fstar s μ rooms chart fullPrice ∧
        μ * (1 + ∑ l, |fullPrice l|)^(J₀+1) < 1 ∧
        Endpoint.FundedNormalInverseRows ag j q Fstar s μ guard rowBound J₀ high rooms chart fullPrice)
    (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ)
    (t : ℝ) (target : {v : ℝ // 0 < v}) (tag : FundedSlot idx n) (src : FundedOrigin)
    (failed : SelectedGridFailureWithRows (q:=q) j dual basis ag collar g h7 heightMap chord gap
      L α guard hg rowBound origin plan blocks r t target tag src rowsAt)
    {k : ℕ} (bought : FundedAllMeansPaid (n:=n) r (Checks.outputGrade (blockExponent (r+1))) k (plan.seed r))
    (reserve : fundedOwnerPrice ag j r rowBound ≤ (k:ℝ))
    (hk : 1 ≤ k)
    (cut : t ≤ (fundedFourthValueLimit rowBound ‖integerFeedbackStressRead j‖ (plan.seed r):ℝ)) :
    FundedGeometricChargedAt (q:=q) j dual basis ag collar g h7 heightMap chord gap L α guard hg
      rowBound origin booked funded plan blocks r t target tag src := by
  unfold FundedGeometricChargedAt
  classical
  intro geometry grade rates sampling book K fee depth windows
  obtain ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,entryRows,hs,budget,bounded,reader,
    p,reached,std,start,small,tight,low,correction,pass,incoming,hess,
    gram,jet,loud,obstruction,signedSlot,charged,defect,detect,mesh⟩ := failed
  let c := origin blocks h Fstar s μ
  have buffer := physicalUniformThreshold_buffer ag blocks.block budget guard hg r p.positive
    (small.trans (finiteExitCap_le_uniform ag blocks budget guard hg r)) p.width_pos p.width_le_one
  obtain ⟨J₀,prepaid,high,nn,early,rooms,chart,fullPrice,chargedAt,cheap,installed⟩ :=
    readRows Fstar s μ entryRows
  have rows := installed.toInverse prepaid nn cheap
  obtain ⟨part,total,inside,atRoom⟩ :=
    installed.at_reached_priced_sites (κ:=Key) blocks g smooth hμ hμ₁ hg
  let site := reachedMixedPhysicalSite ag blocks c s hs g Fstar smooth μ hμ hμ₁ r (sampling r) p windows
  let owner := fun l : ↥rooms ↦ ag.nativeCharts c s (chart l)
  have per (l : ↥rooms) : ∃ model : NormalMeanChart S q site.reference (owner l) site.σ,
      (FundedShapeLow model.domain (site.obs (chart l)) μ
        (nativeReferenceMap ag c s Fstar (chart l)) (nativeReferenceMap ag c s site.reference (chart l)) ∧
      FundedShapeComparison J₀ model.domain μ (p.width*p.amplitude^(blocks.block r).ε)
        (nativeReferenceMap ag c s Fstar (chart l)) (nativeReferenceMap ag c s site.reference (chart l))
        (fullPrice l) (high (blocks.block r).grade J₀)) ∧
      model.support = owner l '' tsupport (part l) ∧ model.stress = j ∧
      model.support ⊆ site.obs (chart l) ∧
      (∀ x ∈ model.domain, ‖model.row x‖ ≤ rowBound ∧
        ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
          (model.row x)‖ ≤ rowBound ∧ ‖model.frame x‖ ≤ 1 ∧
        ‖fderiv ℝ (fun y ↦ metricKernelProjection
          (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv (model.row y)) x‖ ≤ rowBound ∧
        ∀ h v, v ∈ (model.row x).ker → ‖fderiv ℝ model.row x h v‖ ≤ rowBound * ‖h‖ * ‖v‖) := by
    obtain ⟨old,_,_,mapped,stress,_,_,normal,_,move⟩ := atRoom c r J₀ l
    obtain ⟨model,domain,supp,_,stress',_,_,seen,lowJet,jetPrice,_,price⟩ := move hs budget p small low.le (sampling r) windows
    refine ⟨model,⟨lowJet,buffer.1,buffer.2.1,?_,jetPrice⟩,supp.trans mapped,stress'.trans stress,seen,price⟩
    rw [domain]
    exact normal
  choose physical saved using per
  have info := fun l ↦ (saved l).2
  let N := fun l : ↥rooms ↦ (physical l).fundedOrthogonal
  have inverse (l : ↥rooms) (x : X) (hx : x ∈ (N l).domain) :
      ‖metricRowRightInverse ((N l).metric x) ((N l).row x)‖ ≤ rowBound :=
    ((info l).2.2.2 x hx).2.1
  have observedFirst (l : ↥rooms) :
      FundedObservedFirstPrice (site.obs (chart l)) (N l).domain α L μ (fullPrice l)
        (high (blocks.block r).grade J₀) (nativeReferenceMap ag c s Fstar (chart l))
        (nativeReferenceMap ag c s site.reference (chart l)) := by
    intro ha x hx hz
    have one : 1 ≤ J₀ := (Nat.succ_le_succ (Nat.zero_le _)).trans prepaid
    have baseline := (saved l).1.1
    have updated := (saved l).1.2
    obtain ⟨df,dg,value,j₁,slots⟩ := correction.funded_observed_shape
      blocks smooth hμ hμ₁ hs (sampling r) windows (chart l) (N l).openDomain (N l).inside
      ha one baseline updated x hx hz
    exact ⟨df,dg,value,FundedShapeComparison.undivided l updated baseline (N l).openDomain hx hz hμ one cheap,j₁,
      fun hL ↦ funded_first_price_unscale hμ ha hL (funded_room_sqrt_price hμ one cheap l) _ x j₁,
      slots⟩
  have stable (l : ↥rooms) : FundedStableRoom site g j rowBound (chart l) (N l) :=
    funded_stable_room site g j rowBound (chart l) (N l) (info l).2.2.1 (info l).2.1
      (fun y hy ↦ ⟨((info l).2.2.2 y hy).2.2.1,inverse l y hy⟩)
      (fun y hy ↦ ((info l).2.2.2 y hy).2.2.2.1) (fun _ ↦ rfl)
  have valid (l : ↥rooms) : owner l ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (ag.smoothChart (chart l)) (c (chart l)) s
  have regular (e : OpenPartialHomeomorph M X) (he : e ∈ maximalAtlas IM ∞ M) :
      ContDiffOn ℝ ∞ (chartTensorField e site.demand.val) e.target := by
    let σ := (s:ℝ)*μ
    let atlas := TransferAtlas.ofBufferedScalarAtlas ag c s hs
    let demand := originalTransferDemand g (installedPosition Fstar p.position σ) σ p.amplitude
    have current : ContMDiff IM 𝓘(ℝ,Y) ∞ (installedPosition Fstar p.position σ) :=
      smooth.add (contMDiff_const_rescale _ p.smooth σ)
    have tensor := incoming_tensor_total_contMDiff g (installedPosition Fstar p.position σ)
      current p.positive.ne' demand (originalTransferDemand_spec g _ σ p.amplitude p.positive)
    have pair := smoothedCorrectionPair_spec (blocks.block r).grade (p.width*p.amplitude^(blocks.block r).ε)
      atlas.part atlas.chart atlas.maximal atlas.subordinate atlas.cutoff (fun i ↦ (atlas.regular i).1)
      (fun i ↦ (atlas.regular i).2.1) (fun i ↦ (atlas.regular i).2.2) p.position p.smooth demand tensor
    exact chartTensorField_contDiffOn e he site.demand.val pair.2.2.2
  obtain ⟨means,first,test,returned,second,supply⟩ :=
    funded_room_pair site part owner N total inside valid (fun l ↦ (info l).1) regular r (grade r) (plan.seed r)
  have contact := funded_inverse_contact site part owner N j rowBound (plan.seed r)
    inside valid (fun l ↦ (info l).1) (fun l ↦ (info l).2.1) inverse means returned first second
  let phase : Key → M → ℝ := fun _ _ ↦ 0
  let wave : Key → ℝ := fun _ ↦ 0
  have violation := FundedPlacementTest.failed (q:=q) test j dual basis phase wave r (grade r)
    (plan.inverse r) (plan.seed r) rfl bought.2.2.1 bought.1 (obstruction phase wave)
  let P := finiteNormalMean Finset.univ (fun i ↦ means ((Fintype.equivFin ↥rooms).symm i))
  have paid : ∀ a z, z ∈ site.obs a →
      (Real.sqrt site.amplitude)^2 * ‖P.field ((site.chart a).symm z)‖ ≤
        ((plan.seed r).meanMovement 0:ℝ)*(site.amplitude^(1-1/40:ℝ)*site.δ^(-3/2:ℝ)) := by
    intro a z hz
    apply le_of_not_gt
    intro high
    obtain ⟨l,_,_,_,support,domain,_,amount⟩ := contact.demand a z hz high
    have supportSeen := (info l).2.2.1 support
    have price := (info l).2.2.2 _ domain
    have nonnegative : 0 ≤ rowBound := (norm_nonneg _).trans price.1
    exact (not_le_of_gt amount)
      (fundedOwnerPrice_covers jet bought reserve (chart l) _ supportSeen nonnegative price.2.2.1)
  have cap : site.amplitude ≤ (fundedFourthValueLimit rowBound
      ‖integerFeedbackStressRead j‖ (plan.seed r):ℝ) := small.trans (tight.trans cut)
  have excess (lost : ¬ Nonempty (FundedFourthPlacement site r (grade r) (plan.seed r) P.field)) :
      FundedFourthRoomExcess site part owner N P r (grade r) (plan.seed r) returned := by
    by_contra quiet
    obtain ⟨last,_⟩ := supply quiet
    exact lost ⟨last⟩
  refine ⟨ticket,h,hp,hsmall,Fstar,smooth,s,μ,hμ,hμ₁,I,length,rows,hs,budget,bounded,reader,
    p,reached,std,start,small,tight,low,correction,pass,incoming,hess,
    gram,jet,loud,obstruction,signedSlot,charged,defect,detect,mesh,rooms,chart,part,total,inside,N,means,
    ⟨J₀,prepaid,high,nn,early,fullPrice,chargedAt,fun l ↦
      ⟨(saved l).1.1,(saved l).1.2,observedFirst l,
        FundedObservedFirstPrice.power_bound l (observedFirst l) hμ hμ₁ (nn _ _) cheap,stable l⟩⟩,
    fun l ↦ ⟨(info l).1,(info l).2.1,fun x hx ↦ ((info l).2.2.2 x hx).1,(first l).1⟩,
    test,?_,fun _ _ ↦ rfl,fun l x hx ↦ ((info l).2.2.2 x hx).2.2.2,
    first,returned,second,?_,contact,?_,?_,?_⟩
  · rcases violation with ⟨a,z,hz,high⟩ | differential
    · exact ((not_le_of_gt high) (paid a z hz)).elim
    · exact differential
  · intro lost
    unfold FundedFourthDifferential
    intro cnt name summands P₀ Q d L₂ V K noVelocity
    exact funded_fourth_without_value j dual basis site r (grade r) (plan.inverse r) (plan.seed r)
      chart part N means returned contact (fun l ↦ (info l).2.2.1)
      (fun l y hy ↦ ((info l).2.2.2 y hy).2.2.1) (bought.fourth_unit hk) cap noVelocity (excess lost)
  · intro dim
    have single := test.combine dim (correction.native_source hs).2.1 part owner N total inside valid
      (fun l ↦ (info l).1)
    have reduced := FundedPlacementTest.failed (q:=q) single j dual basis phase wave r (grade r)
      (plan.inverse r) (plan.seed r) rfl bought.2.2.1 bought.1 (obstruction phase wave)
    exact ⟨single,funded_single_excess reduced paid⟩
  · intro lost
    exact funded_fourth_after_total j dual basis site r (grade r) (plan.inverse r) (plan.seed r)
      chart part N means returned contact (fun l ↦ (info l).2.2.1)
      (fun l y hy ↦ ((info l).2.2.2 y hy).2.2.1) (bought.fourth_unit hk) cap (excess lost)
  · intro dim receipt
    let residual := fundedRoomResidual site part owner N site.demand
    suffices measured : FundedMeasuredMotion site chart part N P residual r (grade r)
        ((sampling r).β+(sampling r).η) (plan.seed r) by
      refine ⟨measured,?_⟩
      intro hα price cutoff
      have gradeEq : (blocks.block (r+1)).grade = grade r := (ticket.prices (r+1)).1
      have enough : quarticFeedbackBase (grade r) (depth r) 0 + 3 ≤
          allQuarticOrders blocks depth r := by
        unfold allQuarticOrders
        rw [gradeEq,(quarticFeedbackBase_values (grade r) (depth r)).1]
        unfold quarticFeedbackOrder
        omega
      have seed : 1 ≤ ((plan.seed r).mean 0).coefficient := by
        exact (show (1:ℝ≥0) ≤ (k:ℝ≥0) by exact_mod_cast hk).trans (bought.2.2.2 0)
      have unit : 1 ≤ (((plan.seed r).mean 0).coefficient:ℝ) := by exact_mod_cast seed
      have normal := funded_normal_escape_of_measured j dual basis site r (grade r) (plan.inverse r)
        (plan.seed r) chart part N means returned hα jet receipt.2.1 receipt.1 rfl inside
        (fun l ↦ (info l).1) (fun l ↦ (info l).2.2.1) (fun l ↦ (info l).2.1)
        (fun l y hy ↦ ((info l).2.2.2 y hy).2.2.1) inverse (bought.fourth_unit hk)
        (small.trans (tight.trans receipt.2.2)) unit price (small.trans (tight.trans cutoff))
        (fun a z hz ↦ (correction.funded_native_tangent_data blocks smooth hμ hμ₁ hs
          (sampling r) windows a z hz).1)
        enough (fun a ↦ regular (site.chart a) (nativeChart_mem_maximalAtlas
          (ag.smoothChart a) (c a) s)) P first second residual measured
      have slots := funded_shape_escape_of_normal j dual basis site r (grade r) (plan.inverse r)
        (plan.seed r) chart part N hα jet receipt.2.1 rfl dim (correction.native_source hs).2.1
        total inside (fun l ↦ (info l).1) (fun l ↦ (info l).2.1)
        (fun l y hy ↦ ((info l).2.2.2 y hy).2.2.1) inverse (bought.fourth_unit hk)
        unit price (small.trans (tight.trans cutoff))
        (fun a ↦ regular (site.chart a) (nativeChart_mem_maximalAtlas
          (ag.smoothChart a) (c a) s)) P residual normal
      refine ⟨normal,slots,?_⟩
      intro paidMetric
      have here : FundedMetricReceipt q ag g j rowBound r (grade r) (plan.seed r)
          site.amplitude (target:ℝ) :=
        ⟨paidMetric.1,small.trans (tight.trans paidMetric.2.1),
          paidMetric.2.2.1,paidMetric.2.2.2.1,small.trans (tight.trans paidMetric.2.2.2.2)⟩
      exact funded_metric_escape_of_actual j dual basis site r (grade r) (plan.inverse r)
        (plan.seed r) chart part N g hα price dim (correction.native_source hs).2.1 jet rfl
        obstruction total inside (fun l ↦ (info l).1) (fun l ↦ (info l).2.2.1)
        (fun l ↦ (info l).2.1) (fun l y hy ↦ ((info l).2.2.2 y hy).2.2.1) inverse regular
        (fun a z hz ↦ (correction.funded_native_tangent_data blocks smooth hμ hμ₁ hs
          (sampling r) windows a z hz).1) enough here (small.trans (tight.trans cutoff))
    have single := test.combine dim (correction.native_source hs).2.1 part owner N total inside valid
      (fun l ↦ (info l).1)
    have reduced := FundedPlacementTest.failed (q:=q) single j dual basis phase wave r (grade r)
      (plan.inverse r) (plan.seed r) rfl bought.2.2.1 bought.1 (obstruction phase wave)
    have one := funded_single_excess reduced paid
    by_cases velocity : FundedTotalVelocity site P r (grade r) ((sampling r).β+(sampling r).η) (plan.seed r)
    · right
      left
      exact funded_quadratic_motion_of_total site chart part N jet receipt.2.1 rfl j
        (grade r) rowBound receipt.1 inside (fun l ↦ (info l).1)
        (fun l ↦ (info l).2.2.1) (fun l ↦ (info l).2.1)
        (fun l y hy ↦ ((info l).2.2.2 y hy).2.2.1) inverse
        (fun a ↦ regular (site.chart a)
          (nativeChart_mem_maximalAtlas (ag.smoothChart a) (c a) s)) means first velocity
    rcases one with kernel | speed | ⟨lost,witness⟩
    · exact Or.inl kernel
    · exact (velocity speed).elim
    have totalFourth := funded_fourth_after_total j dual basis site r (grade r)
      (plan.inverse r) (plan.seed r) chart part N means returned contact (fun l ↦ (info l).2.2.1)
      (fun l y hy ↦ ((info l).2.2.2 y hy).2.2.1) (bought.fourth_unit hk) cap (excess lost)
    have quote : site.amplitude ≤ (fundedFourthMotionLimit site.atlas j r (grade r) (plan.seed r) rowBound:ℝ) :=
      small.trans (tight.trans receipt.2.2)
    have motion := funded_fourth_motion_of_total j dual basis site r (grade r)
      (plan.inverse r) (plan.seed r) chart part N means returned contact inside
      (fun l ↦ (info l).1) (fun l ↦ (info l).2.2.1) (fun l ↦ (info l).2.1)
      (fun l y hy ↦ ((info l).2.2.2 y hy).2.2.1) (bought.fourth_unit hk) quote rfl second totalFourth
    exact Or.inr (Or.inr ⟨lost,witness,velocity,motion velocity⟩)

#print axioms SelectedGridFailureWithRows.actual_charged_violation

theorem SelectedGridFailureWithRows.actual_priced_violation
    (booked : ℕ → (ℕ → ℕ → ℝ) → Prop)
    (rowsAt : (M → Y) → {v : ℝ // 0 < v} → ℝ → ℝ → ℝ → Prop)
    (readRows : ∀ Fstar s μ, rowsAt Fstar s μ guard rowBound →
      ∃ J₀ : ℕ, physicalQuarticFeedbackOrder 0 (nativeGridFeedbackDepth n 0)+1 ≤ J₀ ∧
      ∃ high : ℕ → ℕ → ℝ, (∀ m₀ d, 0 ≤ high m₀ d) ∧ booked J₀ high ∧
        Endpoint.FundedPowerRows ag j q J₀ high Fstar s μ guard rowBound)
    (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ)
    (t : ℝ) (target : {v : ℝ // 0 < v}) (tag : FundedSlot idx n) (src : FundedOrigin)
    (failed : SelectedGridFailureWithRows (q:=q) j dual basis ag collar g h7 heightMap chord gap
      L α guard hg rowBound origin plan blocks r t target tag src rowsAt)
    {k : ℕ} (bought : FundedAllMeansPaid (n:=n) r (Checks.outputGrade (blockExponent (r+1))) k (plan.seed r))
    (reserve : fundedOwnerPrice ag j r rowBound ≤ (k:ℝ))
    (hk : 1 ≤ k)
    (cut : t ≤ (fundedFourthValueLimit rowBound ‖integerFeedbackStressRead j‖ (plan.seed r):ℝ)) :
    FundedGeometricFailureAt (q:=q) j dual basis ag collar g h7 heightMap chord gap L α guard hg
      rowBound origin booked plan blocks r t target tag src := by
  refine SelectedGridFailureWithRows.actual_charged_violation (q:=q) j dual basis ag collar
    g h7 heightMap chord gap L α guard hg rowBound origin booked
    (fun J₀ _ _ μ _ _ fullPrice ↦ μ * (1 + ∑ l, |fullPrice l|)^(J₀+1) < 1)
    rowsAt ?_ plan blocks r t target tag src failed bought reserve hk cut
  intro Fstar s μ entered
  obtain ⟨J₀,prepaid,high,nn,early,rooms,chart,fullPrice,cheap,installed⟩ := readRows Fstar s μ entered
  exact ⟨J₀,prepaid,high,nn,early,rooms,chart,fullPrice,cheap,cheap,installed⟩

#print axioms SelectedGridFailureWithRows.actual_priced_violation

theorem SelectedGridFailureWithInverse.actual_differential_violation
    (plan : SpatialGridPriceBook) (blocks : PhysicalTransferBlocks ag) (r : ℕ)
    (t : ℝ) (target : {v : ℝ // 0 < v}) (tag : FundedSlot idx n) (src : FundedOrigin)
    (failed : SelectedGridFailureWithInverse (q:=q) j dual basis ag collar g h7 heightMap chord gap
      L α guard hg rowBound origin plan blocks r t target tag src)
    {k : ℕ} (bought : FundedAllMeansPaid (n:=n) r (Checks.outputGrade (blockExponent (r+1))) k (plan.seed r))
    (reserve : fundedOwnerPrice ag j r rowBound ≤ (k:ℝ))
    (hk : 1 ≤ k)
    (cut : t ≤ (fundedFourthValueLimit rowBound ‖integerFeedbackStressRead j‖ (plan.seed r):ℝ)) :
    FundedGeometricFailure (q:=q) j dual basis ag collar g h7 heightMap chord gap L α guard hg
      rowBound origin plan blocks r t target tag src := by
  refine SelectedGridFailureWithRows.actual_priced_violation (q:=q) j dual basis ag collar
    g h7 heightMap chord gap L α guard hg rowBound origin (fun _ _ ↦ True)
    (Endpoint.FundedRightInverseRows ag j q) ?_ plan blocks r t target tag src failed bought reserve hk cut
  intro Fstar s μ purchased
  obtain ⟨J₀,prepaid,high,nn,normal⟩ := purchased
  exact ⟨J₀,prepaid,high,nn,trivial,normal⟩

#print axioms SelectedGridFailureWithInverse.actual_differential_violation

end SelectedOwnerContact
end CriticalEmbedding.Convergence
end
