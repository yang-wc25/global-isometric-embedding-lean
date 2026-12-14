import CriticalEmbedding.Coefficients.NativeQuantitativePhysicalBumps
import CriticalEmbedding.Convergence.PhysicalMixedBlockPrices
import CriticalEmbedding.Endpoint.GaussianSourcePlacement

/-! A single early price for the actual mean-table weight. Its support
includes the boundary of the original four-radius bump. On its owner's
chart the price is for the square of the normalized amplitude, extended
by zero on the whole model. The same partition can be read at any
number of orders without selecting new centers or changing amplitudes. -/

noncomputable section
open Set Function Filter Metric Manifold IsManifold GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Installation
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence.Smoothing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000

universe uMask uM uIdx
variable {n : ℕ} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [T2Space M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {idx : Type uIdx} [Fintype idx] [DecidableEq idx]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}

private theorem owner_amplitude_full_price
    (e : OpenPartialHomeomorph M X) (f : M → ℝ) (inside : tsupport f ⊆ e.source)
    {O : Set X} (seen : O ⊆ e.target) (live : e '' tsupport f ⊆ O)
    {J : ℕ} {u : Pos} {C : ℝ}
    (paid : WeightedJetBound J u O (f ∘ (e.symm : X → M)) C) :
    WeightedJetBound J u univ (materialChartPart e f) C := by
  refine ⟨paid.1,?_⟩
  intro k hk z _
  by_cases onBody : z ∈ tsupport (materialChartPart e f)
  · rw [materialChartPart_tsupport e f inside] at onBody
    have hz := live onBody
    have same : materialChartPart e f =ᶠ[𝓝 z] f ∘ (e.symm : X → M) := by
      filter_upwards [e.open_target.mem_nhds (seen hz)] with x hx
      exact materialChartPart_on_target e f hx
    rw [(same.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
    exact paid.2 k hk z hz
  · have off : materialChartPart e f =ᶠ[𝓝 z] (fun _ : X => (0:ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp onBody
    rw [(off.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds,
      iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    exact paid.1

theorem registered_partition_price (atlas : BufferedScalarAtlas idx n M)
    (win : MixedPriceGeometry atlas) (J K : ℕ) :
    ∃ C > (0:ℝ), ∀ site : MixedPhysicalSite (ℕ ⊕ ℕ) idx n M,
      site.atlas = atlas → site.window = win.window →
      ∀ {κ : Type uMask} [Fintype κ] (owner : κ → idx) (center : κ → X)
        (u : Pos), (u:ℝ) ≤ 1 →
      (∀ j, ball (center j) (32*(u:ℝ)) ⊆ site.obs (owner j)) →
      (∀ j, closedBall (center j) (64*(u:ℝ)) ⊆ CenteredGaussianMenu.sourceInterior site (owner j)) →
      let e := fun j => site.chart (owner j)
      let bump := fun j => materialPhysicalBump (e j) (center j) u
      (∀ x : M, ∃ j, bump j x = 1) →
      (∀ x : M, (Finset.univ.filter (fun j => x ∈ tsupport (bump j))).card ≤ K) →
      ∀ P : SmoothPartitionOfUnity κ IM M (univ : Set M),
      (∀ j, tsupport (P j : M → ℝ) = tsupport (bump j)) →
      (∀ j x, materialSquareAmplitude P j x =
        bump j x * (Real.sqrt (∑ i, (bump i x)^2))⁻¹) →
      let mask := fun j => (materialSquarePartition P j : M → ℝ)
      (∀ x : M, ∑ j, mask j x = 1) ∧
      (∀ x : M, (Finset.univ.filter (fun j => x ∈ tsupport (mask j))).card ≤ K) ∧
      ∀ j,
        let cut := materialChartPart (e j) (mask j)
        ContMDiff IM 𝓘(ℝ,ℝ) ∞ (mask j) ∧
        EqOn cut (mask j ∘ ((e j).symm : X → M)) (e j).target ∧
        ContDiff ℝ ∞ cut ∧ (∀ x, cut x ∈ Icc (0:ℝ) 1) ∧
        tsupport (mask j) ⊆ (e j).source ∩ (e j) ⁻¹' closedBall (center j) (4*(u:ℝ)) ∧
        tsupport cut ⊆ closedBall (center j) (4*(u:ℝ)) ∧
        WeightedJetBound J u univ cut C := by
  let A := atlas.integerPacketTransitionCost win.window win.closed win.inside J
  have one : 1 ≤ A := (atlas.integerPacketTransitionCost_spec win.window win.closed win.inside J).1
  obtain ⟨B,bp,read⟩ := quantitative_material_amplitude_observer_prices.{uM,uMask}
    (n:=n) (M:=M) J K A one
  refine ⟨(2:ℝ)^J*B*B,by positivity,?_⟩
  intro site sameAtlas sameWindow κ _ owner center u small seen source e bump cover overlap P body
    normalized mask
  have maximal (j : κ) : e j ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart (owner j)) (site.center (owner j)) site.scale
  have actual (j : κ) (z : X) (hz : z ∈ closedBall (center j) (4*(u:ℝ))) :
      z ∈ (e j).target ∧ (e j).symm z ∈ site.window (owner j) :=
    show z ∈ (e j).target ∩ ((e j).symm ⁻¹' site.window (owner j)) from
      interior_subset (source j (closedBall_subset_closedBall (by linarith only [u.property]) hz))
  have buffer (j : κ) : closedBall (center j) (4*(u:ℝ)) ⊆ (e j).target :=
    fun z hz => (actual j z hz).1
  have inWindow (j : κ) : tsupport (bump j) ⊆ site.window (owner j) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := materialPhysicalBump_tsupport (e j) (center j) u (buffer j) hx
    exact (actual j z hz).2
  have supp (j : κ) : tsupport (mask j) = tsupport (bump j) :=
    (materialSquarePartition_tsupport P j).trans (body j)
  refine ⟨materialSquareAmplitude_sum_sq P,?_,?_⟩
  · intro x
    simp only [supp]
    exact overlap x
  intro j cut
  let O := closedBall (center j) (4*(u:ℝ))
  have viewed : O ⊆ site.obs (owner j) :=
    (closedBall_subset_ball (by linarith only [u.property])).trans (seen j)
  have sub : tsupport (mask j) ⊆ (e j).source ∩ (e j) ⁻¹' O := by
    rw [supp]
    intro x live
    obtain ⟨src,short⟩ := materialPhysicalBump_support_read (e j) (center j) u (buffer j) live
    exact ⟨src,mem_closedBall.mpr short⟩
  have src : tsupport (mask j) ⊆ (e j).source := sub.trans inter_subset_left
  have image : e j '' tsupport (mask j) ⊆ O := by
    rintro _ ⟨x,hx,rfl⟩
    exact (sub hx).2
  have reg : ContMDiff IM 𝓘(ℝ,ℝ) ∞ (mask j) := (materialSquarePartition P j).contMDiff
  refine ⟨reg,materialChartPart_on_target _ _,
    (materialChartPart_regular _ (maximal j) _ reg src).1,?_,sub,?_,?_⟩
  · intro x
    by_cases hx : x ∈ (e j).target
    · rw [show cut x = mask j ((e j).symm x) from materialChartPart_on_target _ _ hx]
      change (materialSquareAmplitude P j ((e j).symm x))^2 ∈ Icc (0:ℝ) 1
      exact ⟨sq_nonneg _,pow_le_one₀ (materialSquareAmplitude_nonneg P j _)
        (materialSquareAmplitude_le_one P j _)⟩
    · change (e j).target.indicator (mask j ∘ ((e j).symm : X → M)) x ∈ Icc (0:ℝ) 1
      rw [indicator_of_notMem hx]
      exact ⟨le_rfl,zero_le_one⟩
  · exact (materialChartPart_tsupport _ _ src).subset.trans image
  have transitions := site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside J
  have cost : site.transition J = A := mixedSite_transition_eq_early atlas win site sameAtlas sameWindow J
  have paid := read e maximal center u small buffer cover overlap P normalized
    (e j) (maximal j) O (buffer j) (by
      intro i z hz live k hk hi
      rw [← cost]
      exact transitions.2 site.center site.scale site.smallScale (owner i) (owner j) z
        (viewed hz) (inWindow i live) k hk (by omega)) j
  let amp := materialSquareAmplitude P j
  have eq : tsupport amp = tsupport (mask j) :=
    (materialSquareAmplitude_tsupport P j).trans (materialSquarePartition_tsupport P j).symm
  have support : tsupport amp ⊆ (e j).source := eq.subset.trans src
  have fits : e j '' tsupport amp ⊆ O := by rw [eq]; exact image
  have price := owner_amplitude_full_price (e j) amp support (buffer j) fits paid
  let f := materialChartPart (e j) amp
  have smooth : ContDiff ℝ ∞ f :=
    (materialChartPart_regular _ (maximal j) _ (materialSquareAmplitude_contMDiff P j) support).1
  have square := weighted_jet_scalar_product f f isOpen_univ smooth.contDiffOn smooth.contDiffOn
    Subset.rfl u J price price
  change WeightedJetBound J u univ (materialChartPart (e j) (materialSquarePartition P j)) _
  rw [materialSquarePartition_chart_square]
  simpa only [pow_two,smul_eq_mul] using square

#print axioms registered_partition_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
