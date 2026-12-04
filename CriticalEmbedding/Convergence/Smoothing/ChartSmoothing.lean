module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Buffered chart smoothing of one ambient displacement
The outer cutoff acts on the coordinate representative of the actual map.
The inner partition recombines the convolutions on the manifold. The kernel
argument is the kernel at the chosen width, so the width need not be inserted
again in the integration variable.
-/

@[expose] public section
open Function Set MeasureTheory Manifold IsManifold Filter
open scoped ContDiff Topology Convolution BigOperators

namespace CriticalEmbedding.Convergence.Smoothing
noncomputable section

variable {E F M ι : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [TopologicalSpace M] [ChartedSpace E M]

/-- The outer cutoff extends the coordinate expression by zero. -/
def cutoffCoordinateInput (e : OpenPartialHomeomorph M E) (θ : E → ℝ)
    (u : M → F) (y : E) : F := θ y • u (e.symm y)

omit [NormedSpace ℝ E] [ChartedSpace E M] in
theorem cutoffCoordinateInput_tsupport_subset (e : OpenPartialHomeomorph M E)
    (θ : E → ℝ) (u : M → F) :
    tsupport (cutoffCoordinateInput e θ u) ⊆ tsupport θ :=
  tsupport_smul_subset_left θ (u ∘ e.symm)

omit [NormedSpace ℝ E] [ChartedSpace E M] in
theorem cutoffCoordinateInput_hasCompactSupport (e : OpenPartialHomeomorph M E)
    {θ : E → ℝ} (hθ : HasCompactSupport θ) (u : M → F) :
    HasCompactSupport (cutoffCoordinateInput e θ u) :=
  hθ.smul_right

theorem cutoffCoordinateInput_contDiff {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) {θ : E → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hbuffer : tsupport θ ⊆ e.target)
    {u : M → F} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u) :
    ContDiff ℝ ∞ (cutoffCoordinateInput e θ u) := by
  apply contMDiff_iff_contDiff.mp
  apply contMDiff_of_tsupport
  intro y hy
  have hmem := hbuffer (cutoffCoordinateInput_tsupport_subset e θ u hy)
  exact hθ.contMDiff.contMDiffAt.smul
    (hu.contMDiffAt.comp y (contMDiffAt_symm_of_mem_maximalAtlas he hmem))

omit [NormedSpace ℝ E] [ChartedSpace E M] in
/-- On a buffered integration ball the extended and unmodified data agree. -/
theorem cutoffCoordinateInput_on_plateau (e : OpenPartialHomeomorph M E)
    (θ : E → ℝ) (u : M → F) {z y : E} {b : ℝ}
    (hplateau : Metric.ball z b ⊆ {w | θ w = 1}) (hy : ‖y‖ < b) :
    cutoffCoordinateInput e θ u (z - y) = u (e.symm (z - y)) := by
  have hmem : z - y ∈ Metric.ball z b := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  simp [cutoffCoordinateInput, show θ (z-y) = 1 from hplateau hmem]

/-- A compact inner coordinate set admits a genuine smooth outer cutoff,
identically one on an open neighborhood and supported inside the target.
This choice needs no nonemptiness of the inner set. -/
theorem exists_buffer_cutoff [FiniteDimensional ℝ E] {inner target : Set E}
    (hi : IsCompact inner) (ht : IsOpen target) (hit : inner ⊆ target) :
    ∃ (θ : E → ℝ) (V : Set E), ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ target ∧ (∀ y, θ y ∈ Icc (0 : ℝ) 1) ∧
      IsOpen V ∧ inner ⊆ V ∧ EqOn θ (fun _ => 1) V := by
  obtain ⟨A, hA, hIA, hAt⟩ := exists_compact_between hi ht hit
  obtain ⟨B, hB, hAB, hBt⟩ := exists_compact_between hA ht hAt
  obtain ⟨θ, hθ, hr, hs, hOne⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_interior (s := B)) hA.isClosed hAB
  have hsupport : tsupport θ ⊆ B := by
    change closure (support θ) ⊆ B
    rw [hs]
    exact closure_minimal interior_subset hB.isClosed
  exact ⟨θ, interior A, hθ, hB.of_isClosed_subset isClosed_closure hsupport,
    hsupport.trans hBt, fun y => hr (mem_range_self y), isOpen_interior, hIA,
    fun y hy => (hOne y).mp (interior_subset hy)⟩

variable [MeasurableSpace E]

/-- Evaluate the coordinate convolution in the same chart used for the input. -/
def chartConvolution (μ : Measure E) (kernel : E → ℝ)
    (e : OpenPartialHomeomorph M E) (θ : E → ℝ) (u : M → F) (x : M) : F :=
  (kernel ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] cutoffCoordinateInput e θ u) (e x)

/-- Smooth partition weights localize the genuine coordinate convolutions. -/
def chartSmoothing (μ : Measure E) (kernel : E → ℝ)
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M univ)
    (e : ι → OpenPartialHomeomorph M E) (θ : ι → E → ℝ) (u : M → F) (x : M) : F :=
  ∑ᶠ i, π i x • chartConvolution μ kernel (e i) (θ i) u x

theorem chartSmoothing_eq_sum [Fintype ι] (μ : Measure E) (kernel : E → ℝ)
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M univ)
    (e : ι → OpenPartialHomeomorph M E) (θ : ι → E → ℝ) (u : M → F) (x : M) :
    chartSmoothing μ kernel π e θ u x =
      ∑ i, π i x • chartConvolution μ kernel (e i) (θ i) u x :=
  finsum_eq_sum_of_fintype _

theorem chartConvolution_term_tsupport_subset (μ : Measure E) (kernel : E → ℝ)
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M univ)
    (e : ι → OpenPartialHomeomorph M E) (θ : ι → E → ℝ) (u : M → F) (i : ι) :
    tsupport (fun x => π i x • chartConvolution μ kernel (e i) (θ i) u x) ⊆
      tsupport (π i) :=
  tsupport_smul_subset_left _ _

variable [BorelSpace E]

theorem modelConvolution_contDiff (μ : Measure E) {kernel : E → ℝ} (hK : LocallyIntegrable kernel μ)
    {f : E → F} (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (kernel ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hK hf

theorem chartConvolution_contMDiffAt (μ : Measure E) {kernel : E → ℝ}
    (hK : LocallyIntegrable kernel μ) {e : OpenPartialHomeomorph M E}
    (he : e ∈ maximalAtlas 𝓘(ℝ, E) ∞ M) {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ e.target)
    {u : M → F} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    {x : M} (hx : x ∈ e.source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (chartConvolution μ kernel e θ u) x := by
  have hext := cutoffCoordinateInput_contDiff he hθ hs hu
  have hconv := (cutoffCoordinateInput_hasCompactSupport e hc u).contDiff_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hK hext
  exact hconv.comp_contMDiffAt (contMDiffAt_of_mem_maximalAtlas he hx)

theorem chartConvolution_term_contMDiff (μ : Measure E) {kernel : E → ℝ}
    (hK : LocallyIntegrable kernel μ) (π : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M univ)
    {e : ι → OpenPartialHomeomorph M E} (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hπ : π.IsSubordinate (fun i => (e i).source))
    {θ : ι → E → ℝ} (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    {u : M → F} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u) (i : ι) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞
      (fun x => π i x • chartConvolution μ kernel (e i) (θ i) u x) := by
  apply π.contMDiff_smul
  intro x hx
  exact chartConvolution_contMDiffAt μ hK (he i) (hθ i) (hc i) (hs i) hu (hπ i hx)

theorem chartSmoothing_contMDiff (μ : Measure E) {kernel : E → ℝ}
    (hK : LocallyIntegrable kernel μ) (π : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M univ)
    {e : ι → OpenPartialHomeomorph M E} (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hπ : π.IsSubordinate (fun i => (e i).source))
    {θ : ι → E → ℝ} (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    {u : M → F} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (chartSmoothing μ kernel π e θ u) := by
  apply π.contMDiff_finsum_smul
  intro i x hx
  exact chartConvolution_contMDiffAt μ hK (he i) (hθ i) (hc i) (hs i) hu (hπ i hx)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Choose the inner partition on the supplied finite buffered chart cover
before using the convolution formula for each input. -/
theorem exists_chart_partition [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] [T2Space M] (V : ι → Set M) (hV : ∀ i, IsOpen (V i))
    (hc : univ ⊆ ⋃ i, V i) :
    ∃ π : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M univ, π.IsSubordinate V :=
  SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ V hV hc

omit [MeasurableSpace E] [BorelSpace E] in
/-- A finite cover of a fixed compact manifold admits one common positive
sampling width and compact chart cutoffs which equal one on all sampled
balls. These choices precede the moment order. Quantitative uniformity
over a family of rescaled atlases requires their stipulated atlas bounds. -/
theorem exists_finite_chart_buffers [Finite ι] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
    (e : ι → OpenPartialHomeomorph M E) (V : ι → Set M) (hV : ∀ i, IsOpen (V i))
    (hcover : univ ⊆ ⋃ i, V i) (hsub : ∀ i, V i ⊆ (e i).source) :
    ∃ (π : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M univ) (θ : ι → E → ℝ) (b : ℝ),
      π.IsSubordinate V ∧ 0 < b ∧ ∀ i, ContDiff ℝ ∞ (θ i) ∧ HasCompactSupport (θ i) ∧
        tsupport (θ i) ⊆ (e i).target ∧ (∀ y, θ i y ∈ Icc (0 : ℝ) 1) ∧
        ∀ x ∈ tsupport (π i), EqOn (θ i) (fun _ => 1) (Metric.ball (e i x) b) := by
  classical
  obtain ⟨π, hπ⟩ := exists_chart_partition (E := E) V hV hcover
  let A (i : ι) := (e i) '' tsupport (π i)
  have hs (i : ι) : tsupport (π i) ⊆ (e i).source := (hπ i).trans (hsub i)
  have hA (i : ι) : IsCompact (A i) :=
    (isClosed_tsupport (π i)).isCompact.image_of_continuousOn ((e i).continuousOn.mono (hs i))
  have htarget (i : ι) : A i ⊆ (e i).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (e i).map_source (hs i hx)
  choose θ U hθ hcompact hsupport hrange hU hAU hplateau using
    fun i => exists_buffer_cutoff (hA i) (e i).open_target (htarget i)
  choose δ hδ hδU using fun i => (hA i).exists_thickening_subset_open (hU i) (hAU i)
  have hnear : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ i, b < δ i :=
    eventually_all.2 (fun i => (eventually_lt_nhds (hδ i)).filter_mono nhdsWithin_le_nhds)
  have hpos : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b := self_mem_nhdsWithin
  obtain ⟨b, hb, hsmall⟩ := (hpos.and hnear).exists
  refine ⟨π, θ, b, hπ, hb, fun i => ⟨hθ i, hcompact i, hsupport i, hrange i, ?_⟩⟩
  intro x hx
  exact (hplateau i).mono ((Metric.ball_subset_ball (hsmall i).le).trans
    ((Metric.ball_subset_thickening (show e i x ∈ A i from ⟨x, hx, rfl⟩) (δ i)).trans (hδU i)))

#print axioms exists_finite_chart_buffers

#print axioms exists_buffer_cutoff
#print axioms exists_chart_partition
#print axioms cutoffCoordinateInput_contDiff
#print axioms chartSmoothing_contMDiff

end
end CriticalEmbedding.Convergence.Smoothing
