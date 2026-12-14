import CriticalEmbedding.Feedback.RecordedDemandValue
import CriticalEmbedding.Feedback.MeasuredFirstBeforeTail

/-!
# A Taylor value of the actual failed packet

The quiet construction uses the prescribed smoothed demand, its original
Taylor windows, and the four separate fees of the same physical state.
If those weights do not exist, a value of that demand exceeds the part
of the second fee purchased before the state. A packet obstruction gives
the same witness by aggregating the constructed weights without changing
their fields or their individual prices.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal

namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

@[reducible] private local instance failedValueFormNorm (n : ℕ) :
    NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))
@[reducible] private local instance failedValueFormSpace (n : ℕ) :
    NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) :=
  inferInstanceAs (NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] StrongDual ℝ (CriticalEmbedding.E n)))

universe u v
variable {n r : ℕ} {idx : Type v} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))
local notation "Pos" => {x : ℝ // 0 < x}

variable {ag : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks ag}
  {c : idx → CriticalEmbedding.E n} {s : Pos} {hs : (s:ℝ) ≤ 1}
  {g : Reference.Draft.Metric n M} {Fstar : M → CriticalEmbedding.E (criticalDim n)}
  {μ guard : ℝ} {hg : 0 < guard} {budget : ℕ → ℝ}
  {comparison velocity : ℕ → ℝ≥0}

/-- Failure of the four separately priced weights produces an actual
point on an original Taylor window, even when the index type or source
manifold was not assumed nonempty. The site uses exactly the failed
state, exponent, installation, and prescribed metric. -/
theorem PhysicalIterationStandard.taylor_value_of_unpriced_weights
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (prices : QuarticBlockPrices blocks comparison velocity)
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (ε : Pos) (small : p.amplitude ≤ (demandValueEntry ag r ε:ℝ))
    (K fee : Fin 4 → ℝ≥0) (slot : (ε:ℝ) ≤ (fee 1:ℝ))
    (missing : ¬ ∃ W : Fin 4 → QuarticWeight n M,
      PricedQuarticWeights ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r β p K fee W) :
    let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth μ hμ hμ₁
      r β positive fine p windows.phase windows.wavelength
    ∃ i w, w ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius ∧
      (demandValueAllowance ag r ε:ℝ) * p.amplitude^(9/8:ℝ) <
        ‖chartTensorField (site.chart i) site.demand.val w‖ := by
  classical
  intro site
  by_contra none
  have values (i : idx) (w : CriticalEmbedding.E n)
      (hw : w ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius) :
      ‖chartTensorField (site.chart i) site.demand.val w‖ ≤
        (demandValueAllowance ag r ε:ℝ) * p.amplitude^(9/8:ℝ) :=
    le_of_not_gt (fun heavy ↦ none ⟨i,w,hw,heavy⟩)
  obtain ⟨parts,paid⟩ := PhysicalIterationStandard.components_of_demand_values
    (budget:=budget) (hg:=hg) prices smooth hμ hμ₁ std entry β positive fine
    windows ε small K fee slot values
  exact missing ⟨parts.weights,paid⟩

/-- The same point follows from failure of an actual packet solve. The
comparison and velocity bills are those of the same four slot records;
the proof never replaces separate component prices by a new tariff. -/
theorem PhysicalIterationStandard.taylor_value_of_packet_failure
    {p : PhysicalIterationState (n:=n) (M:=M)}
    (K fee : ℕ → Fin 4 → ℝ≥0)
    (prices : QuarticBlockPrices blocks
      (fun r ↦ quarticBlockComparisonPrice (Checks.outputGrade (blockExponent (r+1)))
        (K r) (fee r)) (fun r ↦ quarticBlockVelocityPrice (K r)))
    (smooth : ContMDiff IM IY ∞ Fstar) (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (std : PhysicalIterationStandard ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r p)
    (entry : p.amplitude ≤ finiteExitCap ag blocks budget guard hg r)
    (β : ℝ) (positive : 0 ≤ β) (fine : 2*β ≤ blockExponent r/4096)
    (windows : FeedbackMaterialWindows ag (ℕ ⊕ ℕ))
    (ε : Pos) (small : p.amplitude ≤ (demandValueEntry ag r ε:ℝ))
    (slot : (ε:ℝ) ≤ (fee r 1:ℝ))
    (missing : ¬ PhysicalQuarticPacketSolve ag c s hs blocks.block g Fstar ((s:ℝ)*μ) r β p) :
    let site := physicalMixedSite ag windows.geometry c s hs (blocks.block r) g Fstar smooth μ hμ hμ₁
      r β positive fine p windows.phase windows.wavelength
    ∃ i w, w ∈ atlasTaylorWindow ag.part (ag.nativeCharts c s) i ag.radius ∧
      (demandValueAllowance ag r ε:ℝ) * p.amplitude^(9/8:ℝ) <
        ‖chartTensorField (site.chart i) site.demand.val w‖ := by
  apply PhysicalIterationStandard.taylor_value_of_unpriced_weights
    (budget:=budget) (hg:=hg) prices smooth hμ hμ₁ std entry β positive fine
    windows ε small (K r) (fee r) slot
  rintro ⟨W,paid⟩
  have speed : quarticBlockVelocityPrice (K r) ≤ (blocks.block r).velocityPrice :=
    (prices r).2.2.2.ge
  have compare : quarticBlockComparisonPrice (blocks.block (r+1)).grade (K r) (fee r) ≤
      (blocks.block r).comparisonPrice := by
    rw [(prices (r+1)).1]
    exact (prices r).2.2.1.ge
  exact missing ⟨QuarticPacketFamily.ofWeights W,
    PricedQuarticWeights.packet ag c s hs blocks.block g Fstar ((s:ℝ)*μ) (W:=W) paid speed compare⟩

#print axioms PhysicalIterationStandard.taylor_value_of_unpriced_weights
#print axioms PhysicalIterationStandard.taylor_value_of_packet_failure

variable [CompactSpace M]

@[reducible] private local instance (priority := 2500) failedValueRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

/-- Buy the value entry gates before the measured first packet. The same
first successor and four weights work for every admissible tail. Under
an original-metric obstruction, the actual positive failed continuation
retains its original records and yields a Taylor value at that same state.
The separate second-slot portions are paid before any state is chosen. -/
theorem measured_taylor_failure_before_tail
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
      ∀ (nonneg : ∀ r, 0 ≤ β r) (fine : ∀ r, 2*β r ≤ blockExponent r/4096),
    ∀ (G : ℕ), (blocks.block 1).grade ≤ G →
    ∀ (ε : ℕ → Pos), (∀ r, (ε r:ℝ) ≤ (fee r 1:ℝ)) →
    let gated := fun r ↦ min (request r) (demandValueEntry atlas r (ε r):ℝ)
    let valid := fun r ↦ lt_min (req r) (demandValueEntry atlas r (ε r)).property
    let paid := nativeFirstGridBudget atlas blocks gated common guard hg
    let h := installedQuarticAmplitude atlas blocks paid guard hg
    let spec := nativeFirstGridBudget_entrance atlas blocks gated common valid pos guard hg
    let start := PhysicalIterationState.first (n:=n) (M:=M) h spec.1 spec.2.1
    ∀ (Fstar : M → CriticalEmbedding.E (criticalDim n)) (smooth : ContMDiff IM IY ∞ Fstar),
    ∀ (c : idx → CriticalEmbedding.E n) (s : Pos) (hs : (s:ℝ) ≤ 1),
      (∀ r i z, z ∈ atlas.observationSet c s i → ExitObservation
        (TransferAtlas.ofBufferedScalarAtlas atlas c s hs) (blocks.block r)
        (blocks.block (r+1)).grade (atlas.nativeCharts c s i) z) →
    ∀ (μ : ℝ) (hμ : 0 < μ) (unit : μ ≤ 1),
    let σ := (s:ℝ)*μ
    (∀ i, ∀ z ∈ atlas.observationSet c s i, ∀ k ≤ G,
      ‖iteratedFDeriv ℝ k (chartHistoryTensor g σ Fstar (atlas.nativeCharts c s i)) z‖ ≤ h) →
    (∀ i, ∀ z ∈ atlas.observationSet c s i,
      ‖chartHistoryTensor g σ Fstar (atlas.nativeCharts c s i) z‖ ≤
        (firstDemandPrice atlas (blocks.block 1).grade (ε 0) ⟨h,spec.1⟩:ℝ)*h) →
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
          PhysicalQuarticPacketSolve atlas c s hs blocks.block g Fstar σ i (β i) x) ∧
        let site := physicalMixedSite atlas windows.geometry c s hs (blocks.block r) g Fstar
          smooth μ hμ unit r (β r)
          (nonneg r) (fine r) p
          windows.phase windows.wavelength
        ∃ i w, w ∈ atlasTaylorWindow atlas.part (atlas.nativeCharts c s) i atlas.radius ∧
          (demandValueAllowance atlas r (ε r):ℝ) * p.amplitude^(9/8:ℝ) <
            ‖chartTensorField (site.chart i) site.demand.val w‖ := by
  classical
  obtain ⟨price,live,buy⟩ := measured_original_packet_failure_before_tail g auxiliary atlas cut
  refine ⟨price,live,?_⟩
  intro a project cb db hcb hdb
  obtain ⟨reserve,gain,chord,gap,use⟩ := buy project hcb hdb
  refine ⟨reserve,gain,chord,gap,?_⟩
  intro K fee blocks prices guard hg inside request common β req pos early nonneg fine G high
    ε slot gated valid paid h spec start Fstar smooth c s hs observe μ hμ unit σ rows zeroth
    windows packet weights
  have early' : gated 0 ≤ measuredExitCap atlas blocks 0 := (min_le_left _ _).trans early
  obtain ⟨first,W,separate,joined,move,next⟩ :=
    use K fee blocks prices guard hg inside gated common β valid pos early' nonneg fine
      G high (ε 0) (slot 0) Fstar smooth c s hs observe μ hμ unit rows zeroth windows
  refine ⟨first,W,separate,joined,move,?_⟩
  intro tail bounds firstSlot secondSlot clipped cap sys
  obtain ⟨actual,passed,reached,obstruction⟩ := next tail bounds firstSlot secondSlot
  refine ⟨actual,passed,reached,?_⟩
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨auxiliary.toRiemannianMetric⟩
  intro height hard trace eligible
  obtain ⟨r,p,strict,real,packetRun,tailRun,requested,commonBound,amplitude,missing,earlier⟩ :=
    obstruction height hard
  have small : p.amplitude ≤ (demandValueEntry atlas r (ε r):ℝ) :=
    requested.trans (min_le_right _ _)
  have heavy := PhysicalIterationStandard.taylor_value_of_packet_failure
    (ag:=atlas) (blocks:=blocks) (budget:=clipped) (hg:=hg)
    K fee prices smooth hμ unit real.2.1 real.2.2.2.1 (β r) (nonneg r) (fine r)
    windows (ε r) small (slot r) missing
  exact ⟨r,p,strict,real,packetRun,tailRun,requested.trans (min_le_left _ _),commonBound,
    amplitude,missing,earlier,heavy⟩

#print axioms measured_taylor_failure_before_tail

end CriticalEmbedding.Convergence
end
