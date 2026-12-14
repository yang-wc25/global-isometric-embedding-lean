import CriticalEmbedding.Coefficients.NativeInstalledEndpointData
import CriticalEmbedding.Endpoint.NativeInstalledReferencePrice
import CriticalEmbedding.Endpoint.NativePrepaidTailRun
import CriticalEmbedding.Endpoint.QuarticFeedbackEndpoint

/-!
# One analytic budget for every admissible feedback width

The measured installation can have strictly smaller error than the
amplitude of block zero. Its physical tensor bounds start the iteration
at that amplitude on the refined budget. The original map still supplies
the reference jets, the metric estimate and the height margins.
-/

noncomputable section

open Set Filter Manifold Bundle Topology GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff BigOperators NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open CriticalEmbedding.Reference _root_.CriticalEmbedding.Endpoint Convergence Convergence.Smoothing Installation Correction.Phase1

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2100) seriesFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {«ι» : Type*} [Fintype «ι»]

local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)

@[reducible] private local instance (priority := 2500) seriesRiemannianENorm
    [RiemannianBundle (TangentSpace IM : M → Type _)] (x : M) :
    ENorm (TangentSpace IM x) :=
  letI : NormedAddCommGroup (TangentSpace IM x) :=
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  SeminormedAddGroup.toESeminormedAddMonoid.toENorm

variable {A : BufferedScalarAtlas «ι» n M} {B : PhysicalTransferBlocks A}
  {g : Draft.Metric n M} {F : M → CriticalEmbedding.E (criticalDim n)}
  {c : «ι» → CriticalEmbedding.E n} {s : {r : ℝ // 0 < r}} {hs : (s : ℝ) ≤ 1}
  {μ L α guard : ℝ} {hg : 0 < guard} {initial finer : ℕ → ℝ}
  {h₇ : 7 ≤ n} {height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)}
  {cb db : ℝ} {K fee : ℕ → Fin 4 → ℝ≥0} {finePos : ∀ r, 0 < finer r}

/-- Change the starting amplitude using the actual chart tensor estimate.
Only the zeroth slot of the new analytic tail is used here. -/
theorem EmbeddedMetricStart.entrance_at_amplitude
    (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=finer) (hα:=finePos)
      (guard:=guard) (hg:=hg) height cb db F s μ)
    (c : «ι» → CriticalEmbedding.E n) (hs : (s : ℝ) ≤ 1)
    {h : ℝ} (hp : 0 < h) (hsmall : h < 1)
    (accuracy : installedQuarticAmplitude A B finer guard hg ≤ h)
    {budget : ℕ → ℝ} (cap : h ≤ finiteExitCap A B budget guard hg 0) :
    BlockEntrance (PhysicalIterationStandard A c s hs B.block g F ((s : ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low A c s)
      0 (finiteExitCap A B budget guard hg) guard 0 (PhysicalIterationState.first h hp hsmall) := by
  obtain ⟨_,jets,_⟩ := installed.2.2.2.2 c
  refine ⟨?_,hp,hsmall,cap,?_⟩
  · apply physicalIterationStandard_first A c s hs B.block g F ((s : ℝ)*μ) installed.1 h hp hsmall
    intro i y hy j hj
    exact (jets i y (A.native_window_subset_cutoff c s hs i (subset_closure hy)) j hj).trans accuracy
  · rw [PhysicalIterationState.first_low]
    simp only [Finset.range_zero,Finset.sum_empty,dist_self,le_refl]

private theorem next_grade_covered {m d G : ℕ}
    (enough : quarticFeedbackOrder m d ≤ G) : max 1 m ≤ G := by
  unfold quarticFeedbackOrder at enough
  omega

section Refinement

variable {G : ℕ}
    (refinement : OriginalFeedbackRefinement A B g F c s hs μ L α guard hg initial G)
    (positive : ∀ r, 0 < initial r)
    (cut : ∀ i y, |A.cutoff i y| ≤ 1) (hcb : 0 < cb) (hdb : 0 < db)
    (within : guard ≤ ((exists_uniform_waveform_priced_evaluator g g A cut).choose_spec.2
      (criticalHeightReadout n h₇) (half_pos hcb) (half_pos hdb)).choose)
    (prices : QuarticBlockPrices B (fun r ↦ quarticBlockComparisonPrice
      (Convergence.Checks.outputGrade (blockExponent (r+1))) (K r) (fee r))
      (fun r ↦ quarticBlockVelocityPrice (K r)))
    (observations : ∀ r, CorrectionSourceObservation A (B.block r)
      (quarticFeedbackOrder (B.block (r+1)).grade (nativeGridFeedbackDepth n r)))
    (extra : allQuarticOrders B (nativeGridFeedbackDepth n) 0+1 ≤ G)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (installed : EmbeddedMetricStart (g:=g) (h₇:=h₇) (blocks:=B) (analytic:=finer) (hα:=finePos)
      (guard:=guard) (hg:=hg) height cb db F s μ)
    (accuracy : installedQuarticAmplitude A B finer guard hg ≤ installedQuarticAmplitude A B initial guard hg)
    (rows : ∀ i, ∀ y ∈ A.observationSet c s i, ∀ j : ℕ, 1 ≤ j → j ≤ G →
      ‖iteratedFDeriv ℝ (j+1) (nativePosition (F ∘ ((A.chart i).symm : CriticalEmbedding.E n → M))
        (c i) s) y‖ ≤ 1/2)

include refinement positive cut hcb hdb within prices observations extra hμ hμ₁ installed accuracy rows

/-- The same measured installation starts every positive restriction of
the later allowances. Both this restriction and the widths may be chosen
after the common analytic budget and the first reference arrays. -/
theorem OriginalFeedbackRefinement.prepaid_native_tail_series :
    let h := installedQuarticAmplitude A B initial guard hg
    let spec := installedQuarticAmplitude_spec A B initial positive guard hg
    let orders := allQuarticOrders B (nativeGridFeedbackDepth n)
    let price := nativeInstalledReferencePrice g A
    ∃ budget : ℕ → ℝ, (∀ r, 0 < budget r ∧ budget r ≤ initial r) ∧ budget 0 = initial 0 ∧
      installedQuarticAmplitude A B budget guard hg = h ∧ 0 ≤ price ∧
      EndpointReferenceTable A B c s F budget guard hg ∧
      InstalledReferenceRows A B.block c s F h (fun _ _ ↦ price) (fun _ _ ↦ price) ∧
      EndpointCorrectionOrderReader A B orders c s hs g F μ L α h budget guard hg ∧
      FeedbackReferenceTables A c s F (installedQuarticAmplitude A B budget guard hg)
        (B.block 0).ε (orders 0) ∧
      ∀ tail : ℕ → ℝ, (∀ r, 0 < tail r ∧ tail r ≤ budget r) → tail 0 = budget 0 →
        installedQuarticAmplitude A B tail guard hg = h ∧
        EndpointReferenceTable A B c s F tail guard hg ∧
        EndpointCorrectionOrderReader A B orders c s hs g F μ L α h tail guard hg ∧
        ∀ β : ℕ → ℝ, (∀ r, 0 ≤ β r) → (∀ r, 2*β r ≤ blockExponent r/4096) →
          FiniteFeedbackPricedQuarticProvider A B orders g F μ c s hs K fee tail β
            guard hg h spec.1 spec.2.1 L α price →
          UniformFeedbackPhysicalSeries A B orders g F μ c s hs K fee tail β
            guard hg h spec.1 spec.2.1 L α price := by
  letI : RiemannianBundle (TangentSpace IM : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro h spec orders price
  have full : quarticFeedbackOrder (B.block 1).grade (nativeGridFeedbackDepth n 0) ≤ G :=
    (Nat.le_succ _).trans extra
  have rowBound := nativeInstalledReferencePrice_spec g A
  obtain ⟨_,_,_,elliptic,_⟩ := installed.2.2.2.2 c
  have measured := rowBound.2 F installed.1 elliptic.relative B.block c s G (next_grade_covered full)
    rows h spec.1.le spec.2.1.le
  have hessian : FeedbackReferenceTables A c s F h (B.block 0).ε (orders 0) :=
    native_feedback_hessian_of_position A c s F installed.1 spec.2.1.le (B.block 0).ε_pos.le extra rows
  obtain ⟨budget,under,atZero,same,reference,order⟩ := refinement.at_quartic_order full
  have reader : EndpointCorrectionOrderReader A B orders c s hs g F μ L α h budget guard hg := order
  have entered := installed.entrance_at_amplitude c hs spec.1 spec.2.1 accuracy spec.2.2
  have evaluator := ((exists_uniform_waveform_priced_evaluator g g A cut).choose_spec.2
    (criticalHeightReadout n h₇) (half_pos hcb) (half_pos hdb)).choose_spec.2.2.2 K fee B prices
    (fun r c' e he i y hy ↦
      (observations r c' e he i y hy).lower_grade (by unfold quarticFeedbackOrder; omega))
  refine ⟨budget,under,atZero,same,zero_le_one.trans rowBound.1,reference,measured,reader,
    feedback_reference_preserved_at_initial same hessian,?_⟩
  intro tail smaller zero
  exact reader.prepaid_tail_series (hp:=spec.1) (hsmall:=spec.2.1) (initial:=initial)
    (price:=price) (K:=K) (fee:=fee) reference measured hessian evaluator within
    installed.1 hμ hμ₁ installed.2.2.1 entered atZero tail smaller zero

/-- At the prescribed feedback order a single refined budget works for
every later choice of admissible widths. Each reached provider and the
recorded series use the same metric price and the same installed map. -/
theorem OriginalFeedbackRefinement.prepaid_native_series :
    let h := installedQuarticAmplitude A B initial guard hg
    let spec := installedQuarticAmplitude_spec A B initial positive guard hg
    let orders := allQuarticOrders B (nativeGridFeedbackDepth n)
    let price := nativeInstalledReferencePrice g A
    ∃ budget : ℕ → ℝ, (∀ r, 0 < budget r ∧ budget r ≤ initial r) ∧ budget 0 = initial 0 ∧
      installedQuarticAmplitude A B budget guard hg = h ∧ 0 ≤ price ∧
      EndpointReferenceTable A B c s F budget guard hg ∧
      InstalledReferenceRows A B.block c s F h (fun _ _ ↦ price) (fun _ _ ↦ price) ∧
      EndpointCorrectionOrderReader A B orders c s hs g F μ L α h budget guard hg ∧
      FeedbackReferenceTables A c s F (installedQuarticAmplitude A B budget guard hg)
        (B.block 0).ε (orders 0) ∧
      ∀ β : ℕ → ℝ, (∀ r, 0 ≤ β r) → (∀ r, 2*β r ≤ blockExponent r/4096) →
        FiniteFeedbackPricedQuarticProvider A B orders g F μ c s hs K fee budget β
          guard hg h spec.1 spec.2.1 L α price →
        UniformFeedbackPhysicalSeries A B orders g F μ c s hs K fee budget β
          guard hg h spec.1 spec.2.1 L α price := by
  intro h spec orders price
  obtain ⟨budget,under,atZero,_,nonnegative,_,measured,_,table,rerun⟩ :=
    refinement.prepaid_native_tail_series (K:=K) (fee:=fee) (h₇:=h₇)
      (finer:=finer) (finePos:=finePos) (height:=height)
      positive cut hcb hdb within prices observations extra hμ hμ₁ installed accuracy rows
  obtain ⟨same,reference,reader,run⟩ := rerun budget (fun r ↦ ⟨(under r).1,le_rfl⟩) rfl
  exact ⟨budget,under,atZero,same,nonnegative,reference,measured,reader,table,run⟩

end Refinement

#print axioms OriginalFeedbackRefinement.prepaid_native_tail_series
#print axioms EmbeddedMetricStart.entrance_at_amplitude
#print axioms OriginalFeedbackRefinement.prepaid_native_series

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
