import CriticalEmbedding.Coefficients.NativePreterminalGramElection
import CriticalEmbedding.Convergence.PhysicalRawGraphEntry
import CriticalEmbedding.Endpoint.ReferencePriceEndpoint

/-!
# Two accuracies on the same installed chart

The first transfer uses the original amplitude h. Purchase a finer
installation at t ≤ h before selecting the graph. The graph, collars,
widths and projection doors in the finer receipt pay the original
purchase too. At the first transfer the actual tensor jets then cost
at most t / h, whereas all later entrances still use the original caps.
-/

noncomputable section
open Set Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Installation Installation.NativeAccelerationJets Installation.FiniteInstallationFamily
  Installation.FiniteStageMetricBudget Convergence Convergence.Smoothing Endpoint

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance (priority := 2100) firstAccuracyFormNorm {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] : SeminormedAddCommGroup (ChartForm Z) :=
  inferInstanceAs (SeminormedAddCommGroup (Z →L[ℝ] (Z →L[ℝ] ℝ)))

variable {n m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {idx : Type*} [Fintype idx]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

theorem raw_horizontal_at_outer_accuracy
    {atlas : BufferedScalarAtlas idx n M} {g : Reference.Draft.Metric n M}
    {H : CriticalEmbedding.Phase1.CovariantTwoTensorField n M} {u : M → CriticalEmbedding.E (2*n-1)}
    {μ t h r : ℝ} {J : ℕ} (paid : RawHorizontalNativeTables atlas g H u μ t J r)
    (le : t ≤ h) : RawHorizontalNativeTables atlas g H u μ h J r where
  tensor := fun i c s hs y hy j hj =>
    (paid.tensor i c s hs y hy j hj).trans (div_le_div_of_nonneg_right le (by norm_num))
  horizontal := fun i c s hs y hy j lo hi =>
    (paid.horizontal i c s hs y hy j lo hi).trans (div_le_div_of_nonneg_right le (by norm_num))

theorem prefix_cap_at_outer_accuracy {m : ℕ} {τ a b : ℝ} (le : a ≤ b) :
    τ^2*a/((m:ℝ)+2) ≤ τ^2*b/((m:ℝ)+2) :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (sq_nonneg τ)) (by positivity)

theorem NativePrefixPayment.at_outer_accuracy {atlas : BufferedScalarAtlas idx n M}
    {U : PrefixChartCollars atlas m} {data : Recipe M m k} {bank : InitialColumns M (criticalDim n) m k}
    {F : M → CriticalEmbedding.E (criticalDim n)} {J : ℕ} {t : Fin (m+1) → ℝ} {τ a b A : ℝ}
    {base : FiniteInstallationFamily.Scale} {width : Fin m → FiniteInstallationFamily.Scale}
    {p e : FiniteInstallationFamily.Scale}
    (paid : NativePrefixPayment U data bank F J t τ a A base width p e) (le : a ≤ b) :
    NativePrefixPayment U data bank F J t τ b A base width p e where
  ordinary_width := paid.ordinary_width
  pulse_width := paid.pulse_width
  terminal_width := paid.terminal_width
  terminal_to_pulse := paid.terminal_to_pulse
  ordinary_nesting := paid.ordinary_nesting
  pulse_nesting := paid.pulse_nesting
  terminal_below_pulse := paid.terminal_below_pulse
  terminal_below_base := paid.terminal_below_base
  smooth_immersed := paid.smooth_immersed
  doors := paid.doors
  carries := paid.carries
  prefix_gram := fun i => JetBudget.le (paid.prefix_gram i)
    (mul_le_mul_of_nonneg_right le (sq_nonneg _))
  chart_readings := by
    obtain ⟨upper,lower,hlo,cost,hc,cap,read⟩ := paid.chart_readings
    exact ⟨upper,lower,hlo,cost,hc,cap,fun i =>
      ⟨(read i).1.trans (prefix_cap_at_outer_accuracy le),(read i).2⟩⟩

theorem FixedPrefixChartPrices.at_outer_accuracy {atlas : BufferedScalarAtlas idx n M}
    {U : PrefixChartCollars atlas m} {data : Recipe M m k} {bank : InitialColumns M (criticalDim n) m k}
    {F : M → CriticalEmbedding.E (criticalDim n)} {J : ℕ} {t : Fin (m+1) → ℝ} {τ a b A : ℝ}
    {base : FiniteInstallationFamily.Scale} {width : Fin m → FiniteInstallationFamily.Scale}
    {p : FiniteInstallationFamily.Scale} {upper lower stages column error : ℝ}
    (paid : FixedPrefixChartPrices U data bank F J t τ a A base width p upper lower stages column error)
    (le : a ≤ b) :
    FixedPrefixChartPrices U data bank F J t τ b A base width p upper lower stages column error := by
  obtain ⟨cap,read⟩ := paid.2
  exact ⟨paid.1,cap,fun i => ⟨(read i).1.trans (prefix_cap_at_outer_accuracy le),(read i).2⟩⟩

/-- The target normalized tensor price is chosen before any graph or
finite width. Positive-stage requests are unchanged. -/
theorem first_installation_request
    (atlas : BufferedScalarAtlas idx n M) (blocks : PhysicalTransferBlocks atlas)
    (initial : ℕ → ℝ) (hp : ∀ j, 0 < initial j) (guard : ℝ) (hg : 0 < guard)
    (price : {v : ℝ // 0 < v}) :
    let h := installedQuarticAmplitude atlas blocks initial guard hg
    ∃ fine : ℕ → ℝ, (∀ j, 0 < fine j) ∧ (∀ j, fine j ≤ initial j) ∧
      (∀ j, 0 < j → fine j = initial j) ∧
      let t := installedQuarticAmplitude atlas blocks fine guard hg
      t ≤ h ∧ t/h ≤ (price:ℝ) := by
  intro h
  have pos : 0 < h := (installedQuarticAmplitude_spec atlas blocks initial hp guard hg).1
  let fine := fun j : ℕ => if j = 0 then min (initial j) (min h ((price:ℝ)*h)) else initial j
  have valid (j : ℕ) : 0 < fine j ∧ fine j ≤ initial j := by
    by_cases eq : j = 0
    · simp only [fine,if_pos eq]
      exact ⟨lt_min (hp j) (lt_min pos (mul_pos price.property pos)),min_le_left _ _⟩
    · simp only [fine,if_neg eq]
      exact ⟨hp j,le_rfl⟩
  refine ⟨fine,fun j => (valid j).1,fun j => (valid j).2,fun j hj => if_neg hj.ne',?_⟩
  let t := installedQuarticAmplitude atlas blocks fine guard hg
  have spec := installedQuarticAmplitude_spec atlas blocks fine (fun j => (valid j).1) guard hg
  have small : t ≤ fine 0 := spec.2.2.trans
    ((finiteExitCap_le_uniform atlas blocks fine guard hg 0).trans (min_le_left _ _))
  have both : t ≤ min h ((price:ℝ)*h) :=
    small.trans ((show fine 0 = min (initial 0) (min h ((price:ℝ)*h)) from if_pos rfl).le.trans
      (min_le_right _ _))
  exact ⟨both.trans (min_le_left _ _),(div_le_iff₀ pos).mpr (both.trans (min_le_right _ _))⟩

/-- Rebuild the actual first entrance with the original cap, and keep
the stronger bound on every normalized chart derivative. -/
theorem first_entrance_at_outer_accuracy
    {atlas : BufferedScalarAtlas idx n M} {blocks : PhysicalTransferBlocks atlas}
    {c : idx → CriticalEmbedding.E n} {s : {v : ℝ // 0 < v}} (hs : (s : ℝ) ≤ 1)
    {g : Reference.Draft.Metric n M} {F : M → CriticalEmbedding.E (criticalDim n)}
    (smooth : ContMDiff IM IY ∞ F) {μ guard t : ℝ} {initial : ℕ → ℝ}
    (hp : ∀ j, 0 < initial j) (hg : 0 < guard)
    (fine : t ≤ installedQuarticAmplitude atlas blocks initial guard hg)
    (jets : ∀ i y, y ∈ atlas.observationSet c s i → ∀ j ≤ (blocks.block 0).grade,
      ‖iteratedFDeriv ℝ j (chartHistoryTensor g ((s:ℝ)*μ) F (atlas.nativeCharts c s i)) y‖ ≤ t) :
    let h := installedQuarticAmplitude atlas blocks initial guard hg
    let spec := installedQuarticAmplitude_spec atlas blocks initial hp guard hg
    BlockEntrance (PhysicalIterationStandard atlas c s hs blocks.block g F ((s:ℝ)*μ))
      PhysicalIterationState.amplitude (PhysicalIterationState.low atlas c s) 0
      (finiteExitCap atlas blocks initial guard hg) guard 0
      (PhysicalIterationState.first h spec.1 spec.2.1) ∧
    ∀ i y, y ∈ atlas.observationSet c s i → ∀ j ≤ (blocks.block 0).grade,
      ‖iteratedFDeriv ℝ j (chartTensorField (atlas.nativeCharts c s i)
        (originalTransferDemand g F ((s:ℝ)*μ) h).val) y‖ ≤ t/h := by
  intro h spec
  refine ⟨⟨?_,spec.1,spec.2.1,spec.2.2,?_⟩,?_⟩
  · apply physicalIterationStandard_first atlas c s hs blocks.block g F ((s:ℝ)*μ)
      smooth h spec.1 spec.2.1
    intro i y hy j hj
    have obs := atlas.native_window_subset_cutoff c s hs i (subset_closure hy)
    exact (jets i y obs j hj).trans fine
  · simp only [PhysicalIterationState.first_low,dist_self,Finset.sum_range_zero,le_refl]
  · intro i y hy j hj
    let G := TransferAtlas.ofBufferedScalarAtlas atlas c s hs
    have measured := normalizedTransferDemand_jet_eq g F ((s:ℝ)*μ) smooth (G.chart i) (G.maximal i)
      y ((G.regular i).2.2 hy) j 1 spec.1
    rw [one_pow,one_mul,one_mul] at measured
    exact measured.le.trans (div_le_div_of_nonneg_right (jets i y hy j hj) spec.1.le)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
