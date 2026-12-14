import CriticalEmbedding.Feedback.MeasuredFirstBeforeTail
import CriticalEmbedding.Convergence.PhysicalCorrectionOrderBudget

/-!
# An actual block choice for the measured first run

Buy every specified finite source order with the given comparison
and velocity prices. Each next-grade test then reads the same block.
The height reserve and source orders precede installation. One paid
first movement works on all later tails.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Endpoint
open Convergence Installation Correction.Phase1 Convergence.Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance measuredGridFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance measuredGridFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

@[reducible] private local instance (priority := 2500) measuredGridRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

/-- All displayed edges below are attained at the original metric. -/
def MeasuredGridExecution (g : Reference.Draft.Metric n M)
    (atlas : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks atlas)
    (K fee : ℕ → Fin 4 → ℝ≥0) (guard : ℝ) (hg : 0 < guard)
    (request common β : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r)
    (Fstar : M → CriticalEmbedding.E (criticalDim n)) (s : Pos) (μ : ℝ) : Prop :=
    let paid := nativeFirstGridBudget atlas blocks request common guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request common req pos guard hg
    let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
    let σ := (s:ℝ)*μ
    ∀ c : idx → CriticalEmbedding.E n, ∃ hs : (s:ℝ) ≤ 1,
    ∀ (windows : FeedbackMaterialWindows atlas (ℕ ⊕ ℕ)),
    let packet := ExecutedPacketFamily atlas c s hs blocks.block g Fstar σ β
    let weights := ExecutedQuarticWeights atlas c s hs blocks.block g Fstar σ K fee β
    ∃ (first : PhysicalIterationState (n:=n) (M:=M)) (W : Fin 4 → QuarticWeight n M),
      PricedQuarticWeights atlas c s hs blocks.block g Fstar σ 0 (β 0) start (K 0) (fee 0) W ∧
      PricedPacketFamily atlas c s hs blocks.block g Fstar σ 0 (β 0) start
        (QuarticPacketFamily.ofWeights W) ∧
      start.move first = (QuarticPacketFamily.ofWeights W).displacement (Real.sqrt h) ∧
      ∀ (tail : ℕ → ℝ), (∀ r, 0 < tail r ∧ tail r ≤ paid r) → h ≤ tail 0 → h ≤ tail 1 →
      let clipped := fun r ↦ min (min (tail r) (common r)) h
      let cap := finiteExitCap atlas blocks clipped guard hg
      let sys := finiteExitSystem atlas c s hs blocks.block g Fstar σ β cap guard
      sys.raw 0 start first ∧
      passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) first ∧
      sys.Reached weights start 1 first ∧
      ((¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) →
      let trace := prescribedFirstEdge packet start first
      let eligible := fun r (p : PhysicalIterationState (n:=n) (M:=M)) ↦
        sys.Reached trace start r p ∧ sys.standard r p ∧
        p.amplitude ≤ h^(65/32:ℝ) ∧ p.amplitude ≤ cap r ∧ ‖p.low atlas c s‖ < guard
      ∃ r p, 0 < r ∧ eligible r p ∧ sys.Reached packet start r p ∧
        (finiteExitSystem atlas c s hs blocks.block g Fstar σ β
          (finiteExitCap atlas blocks tail guard hg) guard).Reached packet start r p ∧
        p.amplitude ≤ request r ∧ p.amplitude ≤ common r ∧ p.amplitude ≤ h ∧
        ¬ PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ r (β r) p ∧
        (∀ i, 0 < i → i < r → ∀ x, eligible i x →
          PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ i (β i) x))

/-- Select the measured block family after its exact derivative orders,
but before the analytic budget and the installed reference. -/
theorem exists_measured_grid_execution
    (g : Reference.Draft.Metric n M)
    (atlas : BufferedScalarAtlas idx n M) (cut : ∀ i z, |atlas.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧
    ∀ {a : ℕ} (project : CriticalEmbedding.E (criticalDim n) →L[ℝ] CriticalEmbedding.E a)
      {cb db : ℝ}, 0 < cb → 0 < db →
    ∃ reserve : ℝ, 0 < reserve ∧ (‖project‖*price)*reserve < cb ∧
      2*((‖project‖*price)*reserve) < db ∧
    ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
    ∀ (K fee : ℕ → Fin 4 → ℝ≥0) (orders : ℕ → ℕ),
    ∃ blocks : PhysicalTransferBlocks atlas,
      QuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1)))
          (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) ∧
      (∀ r, CorrectionSourceObservation atlas (blocks.block r)
        (max (orders r) (blocks.block (r+1)).grade)) ∧
    ∀ (request common β : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r),
      request 0 ≤ measuredExitCap atlas blocks 0 →
      (∀ r, 0 ≤ β r) → (∀ r, 2*β r ≤ blockExponent r/4096) →
    ∀ (G : ℕ), (blocks.block 1).grade ≤ G →
    ∀ (ε : Pos), (ε:ℝ) ≤ (fee 0 1:ℝ) →
    let paid := nativeFirstGridBudget atlas blocks request common guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request common req pos guard hg
    ∀ (Fstar : M → CriticalEmbedding.E (criticalDim n)), ContMDiff IM IY ∞ Fstar →

    ∀ (s : Pos) (μ : ℝ), 0 < μ → μ ≤ 1 →
    let σ := (s:ℝ)*μ
    (∀ c : idx → CriticalEmbedding.E n, ∃ _hs : (s:ℝ) ≤ 1,
      ∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ k ≤ G,
        ‖iteratedFDeriv ℝ k (chartHistoryTensor g σ Fstar (atlas.nativeCharts c s i)) z‖ ≤ h) →
    (∀ (c : idx → CriticalEmbedding.E n) i, ∀ z ∈ atlas.observationSet c s i,
      ‖chartHistoryTensor g σ Fstar (atlas.nativeCharts c s i) z‖ ≤
        (firstDemandPrice atlas (blocks.block 1).grade ε ⟨h,spec.1⟩:ℝ)*h) →
    letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
    Reference.Draft.heightMargins (project ∘ Fstar)
      (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
    MeasuredGridExecution g atlas blocks K fee guard hg request common β req pos Fstar s μ := by
  classical
  obtain ⟨price,live,buy⟩ := measured_original_packet_failure_before_tail g g atlas cut
  refine ⟨price,live,?_⟩
  intro a project cb db hcb hdb
  obtain ⟨reserve,gain,chord,gap,use⟩ := buy project hcb hdb
  refine ⟨reserve,gain,chord,gap,?_⟩
  intro guard hg inside K fee orders
  let comparison := fun r ↦ quarticBlockComparisonPrice
    (Checks.outputGrade (blockExponent (r+1))) (K r) (fee r)
  let velocity := fun r ↦ quarticBlockVelocityPrice (K r)
  choose family grades exps comps vels cover using fun r : ℕ ↦
    exists_correctionOrder_block atlas r
      (max (orders r) (Checks.outputGrade (blockExponent (r+1)))) (comparison r) (velocity r)
  have source (r : ℕ) : CorrectionSourceObservation atlas (family r)
      (max (orders r) (family (r+1)).grade) := by
    rw [grades (r+1)]
    exact cover r
  have observe (c : idx → CriticalEmbedding.E n) (s : Pos) (hs : (s:ℝ) ≤ 1)
      (r : ℕ) (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ atlas.observationSet c s i) :=
    (source r c s hs i z hz).lower_grade (le_max_right _ _)
  let blocks := physicalTransferBlocksOfExitFamily atlas family grades observe
  have prices : QuarticBlockPrices blocks comparison velocity :=
    fun r ↦ ⟨grades r,exps r,comps r,vels r⟩
  refine ⟨blocks,prices,source,?_⟩
  intro request common β req pos limit nonneg fine G high ε slot paid h spec Fstar smooth
    s μ hμ unit σ rows zero
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro margins
  unfold MeasuredGridExecution
  intro paid₀ h₀ spec₀ start σ₀ c
  obtain ⟨hs,raw⟩ := rows c
  refine ⟨hs,?_⟩
  intro windows packet weights
  obtain ⟨first,W,separate,joined,move,run⟩ :=
    use K fee blocks prices guard hg inside request common β req pos limit nonneg fine
      G high ε slot Fstar smooth c s hs (observe c s hs) μ hμ unit raw (zero c) windows
  refine ⟨first,W,separate,joined,move,?_⟩
  intro tail bounds a₀ a₁ clipped cap sys
  obtain ⟨edge,tests,path,fail⟩ := run tail bounds a₀ a₁
  exact ⟨edge,tests,path,fail margins⟩

#print axioms exists_measured_grid_execution
end CriticalEmbedding.Endpoint
end
