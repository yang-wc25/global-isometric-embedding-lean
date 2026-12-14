import CriticalEmbedding.Feedback.PrescribedFirstFailure
import CriticalEmbedding.Feedback.MeasuredInitialExecution

/-!
# Execute the measured first packet before the tail budget

The ordinary installed rows and the finer zeroth metric residual buy
one actual first packet. Its four fields and successor are fixed before
every later tail. The same packet is then replayed on each admissible
tail, and the original-metric obstruction retains that first edge.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal ENNReal

namespace CriticalEmbedding.Endpoint
open Convergence Installation Correction.Phase1 Convergence.Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance beforeTailFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance beforeTailFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M] [CompactSpace M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

@[reducible] private local instance (priority := 2500) beforeTailRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

/-- Choose one measured first packet before all later tail budgets.
Both price records, the physical displacement, and the least failed
positive continuation use that same choice of fields and successor. -/
theorem measured_original_packet_failure_before_tail
    (g auxiliary : Reference.Draft.Metric n M)
    (atlas : BufferedScalarAtlas idx n M) (cut : ∀ i z, |atlas.cutoff i z| ≤ 1) :
    ∃ price : ℝ, 0 < price ∧
    ∀ {a : ℕ} (project : CriticalEmbedding.E (criticalDim n) →L[ℝ] CriticalEmbedding.E a)
      {cb db : ℝ}, 0 < cb → 0 < db →
    ∃ reserve : ℝ, 0 < reserve ∧ (‖project‖*price)*reserve < cb ∧
      2*((‖project‖*price)*reserve) < db ∧
    ∀ (K fee : ℕ → Fin 4 → ℝ≥0) (blocks : PhysicalTransferBlocks atlas),
      QuarticBlockPrices blocks
        (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1)))
          (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)) →
    ∀ (guard : ℝ) (hg : 0 < guard), guard ≤ reserve →
    ∀ (request common β : ℕ → ℝ) (req : ∀ r, 0 < request r) (pos : ∀ r, 0 < common r),
      request 0 ≤ measuredExitCap atlas blocks 0 →
      (∀ r, 0 ≤ β r) → (∀ r, 2*β r ≤ blockExponent r/4096) →
    ∀ (G : ℕ), (blocks.block 1).grade ≤ G →
    ∀ (ε : Pos), (ε:ℝ) ≤ (fee 0 1:ℝ) →
    let paid := nativeFirstGridBudget atlas blocks request common guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks request common req pos guard hg
    let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
    ∀ (Fstar : M → CriticalEmbedding.E (criticalDim n)), ContMDiff IM IY ∞ Fstar →
    ∀ (c : idx → CriticalEmbedding.E n) (s : Pos) (hs : (s:ℝ) ≤ 1),
      (∀ r i z, z ∈ atlas.observationSet c s i → ExitObservation
        (TransferAtlas.ofBufferedScalarAtlas atlas c s hs) (blocks.block r)
        (blocks.block (r+1)).grade (atlas.nativeCharts c s i) z) →
    ∀ (μ : ℝ), 0 < μ → μ ≤ 1 →
    let σ := (s:ℝ)*μ
    (∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ k ≤ G,
      ‖iteratedFDeriv ℝ k (chartHistoryTensor g σ Fstar (atlas.nativeCharts c s i)) z‖ ≤ h) →
    (∀ i, ∀ z ∈ atlas.observationSet c s i,
      ‖chartHistoryTensor g σ Fstar (atlas.nativeCharts c s i) z‖ ≤
        (firstDemandPrice atlas (blocks.block 1).grade ε ⟨h,spec.1⟩:ℝ)*h) →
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
      letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
      Reference.Draft.heightMargins (project ∘ Fstar)
        (fun x y ↦ (riemannianEDist IM x y).toReal) cb db →
      (¬ ∃ F : M → CriticalEmbedding.E (criticalDim n), PrescribedMetricWitness g F) →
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
          PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ i (β i) x) := by
  classical
  obtain ⟨price,live,buy⟩ := exists_prescribed_first_packet_failure g auxiliary atlas cut
  refine ⟨price,live,?_⟩
  intro a project cb db hcb hdb
  obtain ⟨reserve,gain,chord,gap,use⟩ := buy project hcb hdb
  refine ⟨reserve,gain,chord,gap,?_⟩
  intro K fee blocks prices guard hg inside request common β req pos early nonneg fine G high
    ε slot paid h spec start Fstar smooth c s hs observe μ hμ unit σ rows zeroth windows packet weights
  let input := fun r ↦ min (request r) (common r)
  have valid (r : ℕ) : 0 < input r := lt_min (req r) (pos r)
  have limited : input 0 ≤ measuredExitCap atlas blocks 0 := (min_le_left _ _).trans early
  have zero (i : idx) (z : CriticalEmbedding.E n) (hz : z ∈ atlas.observationSet c s i) :
      ‖chartTensorField (atlas.nativeCharts c s i)
        (originalTransferDemand g Fstar σ h).val z‖ ≤
        (firstDemandPrice atlas (blocks.block 1).grade ε ⟨h,spec.1⟩:ℝ) := by
    exact (measured_initial_demand_iff (ag:=atlas) (s:=s) (c:=c) (g:=g)
      smooth σ ⟨h,spec.1⟩ (firstDemandPrice atlas (blocks.block 1).grade ε ⟨h,spec.1⟩:ℝ)
      i z hz hs).mpr (zeroth i z hz)
  obtain ⟨first,W,step,separate,joined,move,passed,_,_⟩ :=
    first_execution_of_installed_rows (blocks:=blocks) (budget:=input) (hg:=hg)
      (g:=g) (hs:=hs) cut K fee prices smooth hμ unit ⟨h,spec.1⟩ spec.2.1 valid
      limited le_rfl β (nonneg 0) (fine 0) (observe 0) windows high rows ε slot zero
  have saved : packet 0 start first := ⟨_,joined,move⟩
  have record : weights 0 start first := ⟨_,separate,move⟩
  refine ⟨first,W,separate,joined,move,?_⟩
  intro tail bounds firstSlot secondSlot clipped cap sys
  obtain ⟨admissible,_,_,_,_,_,_⟩ :=
    nativeFirstGridBudget_clip atlas blocks request common req pos guard hg tail bounds firstSlot secondSlot
  obtain ⟨actual,below⟩ := first_physical_step_on_native_grid (A:=atlas) (B:=blocks)
    (c:=c) (s:=s) (hs:=hs) (g:=g) (F:=Fstar) (μ:=σ) (β:=β)
    (previous:=finiteExitCap atlas blocks paid guard hg)
    request common req pos guard hg tail bounds firstSlot secondSlot step rfl
  have priced : passesNextGrade (sys.residual 0) (sys.placement 0) sys.amplitude (cap 1) first :=
    ⟨passed.1,passed.2.1,below⟩
  refine ⟨actual,priced,LocalCorrectionSystem.Reached.exit .initial actual record priced.1 priced.2.1,?_⟩
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height hard trace eligible
  obtain ⟨r,p,strict,real,reached,missing,earlier⟩ :=
    use blocks (fun r ↦ (prices r).1) (fun r ↦ (prices r).2.1) guard hg inside
      β nonneg fine Fstar smooth c s hs observe μ hμ unit h spec.1 spec.2.1 first saved
      clipped (fun r ↦ (admissible r).1) actual priced height hard
  have tighter (i : ℕ) : clipped i ≤ tail i := (min_le_left _ _).trans (min_le_left _ _)
  have transferred := LocalCorrectionSystem.Reached.lift_physical_cap
    (A:=atlas) (c:=c) (s:=s) (hs:=hs) (b:=blocks.block) (g:=g) (Fstar:=Fstar) (σ:=σ)
    (ρ:=guard) (β:=β) (cap:=cap) (upper:=finiteExitCap atlas blocks tail guard hg)
    (record:=packet) (start:=start) (p:=p) (r:=r) reached
    (finiteExitCap_mono atlas blocks clipped tail guard hg tighter)
  have amount : p.amplitude ≤ clipped r := real.2.2.2.1.trans
    ((finiteExitCap_le_uniform atlas blocks clipped guard hg r).trans (min_le_left _ _))
  exact ⟨r,p,strict,real,reached,transferred,amount.trans (admissible r).2.1,
    amount.trans (admissible r).2.2.1,amount.trans (admissible r).2.2.2,missing,earlier⟩

#print axioms measured_original_packet_failure_before_tail

end CriticalEmbedding.Endpoint
end
