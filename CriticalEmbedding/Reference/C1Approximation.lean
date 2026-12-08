import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.MetricSpace.Thickening
import CriticalEmbedding.Reference.InterfaceDraft
import CriticalEmbedding.Reference.MetricReserve
import CriticalEmbedding.Reference.PrimitiveMetricIdentity
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section

open Set Metric MeasureTheory Filter
open scoped ContDiff Topology Convolution Pointwise BigOperators

namespace CriticalEmbedding.Reference

/-- One compactly supported smooth convolution controls a C¹ map and its
derivative, and stays inside the prescribed open support neighborhood. -/
theorem exists_smooth_c1_approximation_supported_in_open
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (hf : ContDiff ℝ 1 f) (hK : HasCompactSupport f)
    {U : Set E} (hU : IsOpen U) (hKU : tsupport f ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E → F, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ U ∧
      (∀ x, ‖u x - f x‖ < ε) ∧ ∀ x, ‖fderiv ℝ u x - fderiv ℝ f x‖ < ε := by
  classical
  borelize E
  let μ : Measure E := .addHaar
  have hDf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hfuc := hf.continuous.uniformContinuous_of_tendsto_cocompact hK.is_zero_at_infty
  have hDuc := hDf.uniformContinuous_of_tendsto_cocompact (hK.fderiv ℝ).is_zero_at_infty
  obtain ⟨δ₁, hδ₁, hosc₁⟩ := Metric.uniformContinuous_iff.mp hfuc (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hosc₂⟩ := Metric.uniformContinuous_iff.mp hDuc (ε / 2) (half_pos hε)
  obtain ⟨ρ, hρ, hbuffer⟩ := hK.isCompact.exists_cthickening_subset_open hU hKU
  let r : ℝ := min ρ (min δ₁ δ₂)
  have hr : 0 < r := lt_min hρ (lt_min hδ₁ hδ₂)
  have hr₁ : r ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₂ : r ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  let φ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  let u : E → F := φ.normed μ ⋆[L, μ] f
  have hbil : L.precompR E =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] F)) := by
    ext a A v
    rfl
  have hdu (x : E) : fderiv ℝ u x =
      (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] fderiv ℝ f) x := by
    rw [← hbil]
    exact (hK.hasFDerivAt_convolution_right L
      (φ.continuous_normed.locallyIntegrable (μ := μ)) hf x).fderiv
  have hsupport : Function.support u ⊆ Metric.cthickening ρ (tsupport f) := by
    have hs : Function.support u ⊆ Function.support (φ.normed μ) + Function.support f :=
      MeasureTheory.support_convolution_subset L
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hs hx
    have ha' : ‖a‖ < r := by
      rw [φ.support_normed_eq] at ha
      simpa only [Metric.mem_ball, dist_zero_right] using ha
    apply Metric.closedBall_subset_cthickening (subset_tsupport f hb) ρ
    simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right] using
      ha'.le.trans (min_le_left ρ (min δ₁ δ₂))
  refine ⟨u, φ.hasCompactSupport_normed.contDiff_convolution_left L φ.contDiff_normed
    (hf.continuous.locallyIntegrable (μ := μ)), φ.hasCompactSupport_normed.convolution L hK,
    (closure_minimal hsupport Metric.isClosed_cthickening).trans hbuffer, ?_, ?_⟩
  · intro x
    have h := φ.dist_normed_convolution_le (μ := μ) (x₀ := x) hf.continuous.aestronglyMeasurable
      (fun y hy ↦ (hosc₁ ((Metric.mem_ball.mp hy).trans_le hr₁)).le)
    simpa only [dist_eq_norm] using h.trans_lt (half_lt_self hε)
  · intro x
    rw [hdu]
    have h := φ.dist_normed_convolution_le (μ := μ) (x₀ := x) hDf.aestronglyMeasurable
      (fun y hy ↦ (hosc₂ ((Metric.mem_ball.mp hy).trans_le hr₂)).le)
    simpa only [dist_eq_norm] using h.trans_lt (half_lt_self hε)

open Manifold Bundle
open scoped Manifold Bundle

private noncomputable def c1ChartLift {X Y V : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Zero V] (e : OpenPartialHomeomorph X Y) (g : Y → V) : X → V :=
  e.source.indicator (g ∘ e)

private theorem c1ChartLift_germ {X Y V : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Zero V] (e : OpenPartialHomeomorph X Y) (g : Y → V)
    {x : X} (hx : x ∈ e.source) :
    c1ChartLift e g =ᶠ[𝓝 x] g ∘ e := by
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact Set.indicator_of_mem hy _

private theorem c1ChartLift_support {X Y V : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [Zero V] (e : OpenPartialHomeomorph X Y) (g : Y → V)
    {K : Set Y} (hK : IsCompact K) (hg : tsupport g ⊆ K) (he : K ⊆ e.target) :
    tsupport (c1ChartLift e g) ⊆ e.symm '' K := by
  apply closure_minimal _ (hK.image_of_continuousOn (e.continuousOn_symm.mono he)).isClosed
  intro x hx
  by_cases hs : x ∈ e.source
  · have hn : g (e x) ≠ 0 := by
      simpa only [Function.mem_support, c1ChartLift, Set.indicator_of_mem hs,
        Function.comp_apply] using hx
    exact ⟨e x, hg (subset_closure hn), e.left_inv hs⟩
  · exact False.elim (hx (Set.indicator_of_notMem hs _))

private theorem c1ChartLift_smooth {n : ℕ} {X Y V : Type*}
    [TopologicalSpace X] [T2Space X] [ChartedSpace (E n) X]
    [TopologicalSpace Y] [ChartedSpace (E n) Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ∞ω} (e : OpenPartialHomeomorph X Y) (g : Y → V) {K : Set Y}
    (hK : IsCompact K) (hsupp : tsupport g ⊆ K) (he : K ⊆ e.target)
    (hc : ContMDiffOn 𝓘(ℝ, E n) 𝓘(ℝ, E n) k e e.source)
    (hg : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, V) k g) :
    ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, V) k (c1ChartLift e g) := by
  intro x
  by_cases hx : x ∈ e.source
  · exact ((hg (e x)).comp x (hc.contMDiffAt (e.open_source.mem_nhds hx))).congr_of_eventuallyEq
      (c1ChartLift_germ e g hx)
  · have ho : x ∉ e.symm '' K := by
      rintro ⟨y, hy, rfl⟩
      exact hx (e.map_target (he hy))
    have hclosed := (hK.image_of_continuousOn (e.continuousOn_symm.mono he)).isClosed
    apply (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
    filter_upwards [hclosed.isOpen_compl.mem_nhds ho] with y hy
    by_contra hn
    exact hy (c1ChartLift_support e g hK hsupp he (subset_closure hn))

private theorem c1ChartLift_back {X Y V : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Zero V] (e : OpenPartialHomeomorph X Y) (g : X → V)
    {x : X} (hx : x ∈ e.source) : c1ChartLift e.symm g (e x) = g x := by
  change e.target.indicator (g ∘ e.symm) (e x) = g x
  rw [Set.indicator_of_mem (e.map_source hx)]
  exact congrArg g (e.left_inv hx)

private theorem c1Chart_mvfderiv_congr {n : ℕ} {M V : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : M → V} {x : M} (h : f =ᶠ[𝓝 x] g) :
    mvfderiv 𝓘(ℝ, E n) f x = mvfderiv 𝓘(ℝ, E n) g x := by
  ext v
  exact congrArg (fun L : TangentSpace 𝓘(ℝ, E n) x →L[ℝ] TangentSpace 𝓘(ℝ, V) (f x) ↦
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)) (L v))
    (h.mfderiv_eq (I := 𝓘(ℝ, E n)) (I' := 𝓘(ℝ, V)))

private theorem c1Chart_approximate_piece {n : ℕ} {M V : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [T2Space M] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _)]
    [IsContinuousRiemannianBundle (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _)]
    (p : M) (h : M → V) (hh : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, V) 1 h)
    (hs : HasCompactSupport h) (hchart : tsupport h ⊆ (chartAt (E n) p).source)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : M → V, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, V) ∞ w ∧
      (∀ x, ‖w x - h x‖ ≤ ε) ∧
      ∀ x v, ‖mvfderiv 𝓘(ℝ, E n) (w - h) x v‖ ≤ ε * ‖v‖ := by
  classical
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (E n) M
  let I := 𝓘(ℝ, E n)
  let e := chartAt (E n) p
  let g := c1ChartLift e.symm h
  obtain ⟨K, hK, hsK, hKe⟩ := exists_compact_between hs.isCompact e.open_source hchart
  have hKe' : interior K ⊆ e.source := interior_subset.trans hKe
  have hg1 : ContDiff ℝ 1 g :=
    (c1ChartLift_smooth e.symm h hs.isCompact Subset.rfl hchart
      (contMDiffOn_chart_symm (I := I) (x := p)) hh).contDiff
  have hgS : tsupport g ⊆ e '' tsupport h :=
    c1ChartLift_support e.symm h hs.isCompact Subset.rfl hchart
  have hgK : HasCompactSupport g :=
    (hs.isCompact.image_of_continuousOn (e.continuousOn.mono hchart)).of_isClosed_subset
      (isClosed_tsupport _) hgS
  have he1 : ContMDiffOn I I 1 e e.source := contMDiffOn_chart
  obtain ⟨C, hC, hbound⟩ := exists_bound_mvfderiv_on_compact hK (e : M → E n)
    (fun x hx ↦ he1.contMDiffAt (e.open_source.mem_nhds (hKe hx)))
  let q := ε / (C + 1)
  have hd : 0 < C + 1 := by linarith
  have hq : 0 < q := div_pos hε hd
  have hbudget : q * (C + 1) = ε := div_mul_cancel₀ ε hd.ne'
  have hqε : q ≤ ε := by nlinarith [mul_nonneg hq.le hC]
  have hqC : q * C ≤ ε := by nlinarith
  obtain ⟨u, hu, huK, huS, hup, hud⟩ :=
    exists_smooth_c1_approximation_supported_in_open g hg1 hgK
      (e.isOpen_image_of_subset_source isOpen_interior hKe') (hgS.trans (image_mono hsK)) hq
  have huT : tsupport u ⊆ e.target := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := huS hz
    exact e.map_source (hKe' hx)
  let w := c1ChartLift e u
  have hws : tsupport w ⊆ K := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := c1ChartLift_support e u huK.isCompact Subset.rfl huT hx
    obtain ⟨y, hy, rfl⟩ := huS hz
    simpa only [e.left_inv (hKe' hy)] using interior_subset hy
  have haway {x : M} (hx : x ∉ K) : (w - h) x = 0 := by
    have hw : w x = 0 := by
      by_contra hn
      exact hx (hws (subset_closure hn))
    have hh' : h x = 0 := by
      by_contra hn
      exact hx (interior_subset (hsK (subset_closure hn)))
    simp [hw, hh']
  have hcomp {x : M} (hx : x ∈ e.source) :
      (w - h) =ᶠ[𝓝 x] (u - g) ∘ e := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    change c1ChartLift e u y - h y = u (e y) - c1ChartLift e.symm h (e y)
    rw [(c1ChartLift_germ e u hy).self_of_nhds, c1ChartLift_back e h hy]
    rfl
  refine ⟨w, c1ChartLift_smooth e u huK.isCompact Subset.rfl huT contMDiffOn_chart
    hu.contMDiff, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ K
    · change ‖(w - h) x‖ ≤ ε
      rw [(hcomp (hKe hx)).self_of_nhds]
      exact (hup (e x)).le.trans hqε
    · change ‖(w - h) x‖ ≤ ε
      simpa only [haway hx, norm_zero] using hε.le
  · intro x v
    by_cases hx : x ∈ K
    · have hx' := (he1.contMDiffAt (e.open_source.mem_nhds (hKe hx))).mdifferentiableAt
          (by simp)
      have h₁ := (hu.differentiable (by simp)).differentiableAt (x := e x)
      have h₂ := (hg1.differentiable one_ne_zero).differentiableAt (x := e x)
      rw [c1Chart_mvfderiv_congr (hcomp (hKe hx)), mvfderiv_comp_apply x
        (h₁.sub h₂).mdifferentiableAt hx', mvfderiv_eq_fderiv, fderiv_sub h₁ h₂]
      change ‖(fderiv ℝ u (e x) - fderiv ℝ g (e x)) (mvfderiv I e x v)‖ ≤ ε * ‖v‖
      calc
        _ ≤ ‖fderiv ℝ u (e x) - fderiv ℝ g (e x)‖ * ‖mvfderiv I e x v‖ :=
          (fderiv ℝ u (e x) - fderiv ℝ g (e x)).le_opNorm _
        _ ≤ q * (C * ‖v‖) := mul_le_mul (hud (e x)).le (hbound x hx v) (norm_nonneg _) hq.le
        _ ≤ ε * ‖v‖ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hqC (norm_nonneg _)
    · have hgerm : w - h =ᶠ[𝓝 x] fun _ ↦ (0 : V) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact haway hy
      rw [c1Chart_mvfderiv_congr hgerm, mvfderiv_const]
      simpa only [ContinuousLinearMap.zero_apply, norm_zero] using mul_nonneg hε.le (norm_nonneg v)

private theorem c1Chart_sum_derivative {n : ℕ} {M V ι : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (s : Finset ι) (d : ι → M → V)
    (hd : ∀ i, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, V) 1 (d i)) (x : M)
    (v : TangentSpace 𝓘(ℝ, E n) x) :
    mvfderiv 𝓘(ℝ, E n) (fun y ↦ ∑ i ∈ s, d i y) x v =
      ∑ i ∈ s, mvfderiv 𝓘(ℝ, E n) (d i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | @insert i s hi ih =>
    have hs : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, V) 1 (fun y ↦ ∑ j ∈ s, d j y) :=
      contMDiff_finsetSum (fun j _ ↦ hd j)
    have h := mvfderiv_add ((hd i x).mdifferentiableAt one_ne_zero)
      ((hs x).mdifferentiableAt one_ne_zero)
    simp only [Finset.sum_insert hi]
    change mvfderiv 𝓘(ℝ, E n) (d i + (fun y ↦ ∑ j ∈ s, d j y)) x v = _
    rw [h, ContinuousLinearMap.add_apply, ih]

/-- Uniform first-order smooth approximation in the prescribed tangent metric. -/
theorem exists_smooth_metric_c1_approximation {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [CompactSpace M] [T2Space M] (g : Draft.Metric n M) (f : M → E N)
    (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : M → E N, ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ u ∧
      (∀ x, ‖u x - f x‖ < ε) ∧ ∀ x (v : TangentSpace 𝓘(ℝ, E n) x),
        ‖mvfderiv 𝓘(ℝ, E n) (fun y ↦ u y - f y) x v‖ ≤ ε * Real.sqrt (g.inner x v v) := by
  classical
  let I := 𝓘(ℝ, E n)
  let J := 𝓘(ℝ, E N)
  letI : RiemannianBundle (TangentSpace 𝓘(ℝ, E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  obtain ⟨t, ht⟩ := finite_cover_nhds (U := fun p : M ↦ (chartAt (E n) p).source)
    (fun p ↦ (chartAt (E n) p).open_source.mem_nhds (mem_chart_source (E n) p))
  let U (i : ↥t) : Set M := (chartAt (E n) i.val).source
  have hcover : (univ : Set M) ⊆ ⋃ i : ↥t, U i := by
    intro x _
    have hx : x ∈ ⋃ p ∈ t, (chartAt (E n) p).source := ht.symm ▸ mem_univ x
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩
  obtain ⟨θ, hθ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U
    (fun i ↦ (chartAt (E n) i.val).open_source) hcover
  let h (i : ↥t) (x : M) : E N := θ i x • f x
  have hh (i : ↥t) : ContMDiff I J 1 (h i) :=
    θ.contMDiff_smul (fun x _ ↦ hf x)
  have hsum (x : M) : ∑ i, h i x = f x := by
    change ∑ i : ↥t, θ i x • f x = f x
    rw [← Finset.sum_smul, θ.sum_finsupport' x (mem_univ x) (Finset.subset_univ _), one_smul]
  let q := ε / ((Fintype.card ↥t : ℝ) + 1)
  have hden : 0 < (Fintype.card ↥t : ℝ) + 1 := by positivity
  have hq : 0 < q := div_pos hε hden
  have hbudget : q * ((Fintype.card ↥t : ℝ) + 1) = ε := div_mul_cancel₀ _ hden.ne'
  have hlt : (Fintype.card ↥t : ℝ) * q < ε := by nlinarith
  have hpiece (i : ↥t) := c1Chart_approximate_piece i.val (h i) (hh i)
    (isClosed_tsupport (h i)).isCompact ((tsupport_smul_subset_left _ _).trans (hθ i)) hq
  choose w hw hwp hwd using hpiece
  let u (x : M) := ∑ i, w i x
  let d (i : ↥t) := w i - h i
  have hd (i : ↥t) : ContMDiff I J 1 (d i) := ((hw i).of_le (by simp)).sub (hh i)
  have hid : (fun y ↦ u y - f y) = (fun y ↦ ∑ i, d i y) := by
    funext y
    calc
      _ = (∑ i, w i y) - ∑ i, h i y := congrArg (fun z ↦ u y - z) (hsum y).symm
      _ = _ := by
        change (∑ i, w i y) - ∑ i, h i y = ∑ i, (w i y - h i y)
        rw [Finset.sum_sub_distrib]
  refine ⟨u, contMDiff_finsetSum (fun i _ ↦ hw i), ?_, ?_⟩
  · intro x
    calc
      ‖u x - f x‖ = ‖∑ i, d i x‖ := congrArg norm (congrFun hid x)
      _ ≤ ∑ i, ‖d i x‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ↥t, q := Finset.sum_le_sum fun i _ ↦ hwp i x
      _ < ε := by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hlt
  · intro x v
    have hg : g.inner x v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    rw [hid, c1Chart_sum_derivative _ d hd x v, hg, Real.sqrt_sq (norm_nonneg v)]
    calc
      _ ≤ ∑ i, ‖mvfderiv I (d i) x v‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ↥t, q * ‖v‖ := Finset.sum_le_sum fun i _ ↦ hwd i x v
      _ ≤ ε * ‖v‖ := by
        simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right hlt.le (norm_nonneg v)

/-- Contract a single smooth approximation at scale `σ²`.  Its normalized metric
defect has prescribed relative accuracy with respect to the realized metric. -/
theorem exists_normalized_reference_contraction {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [CompactSpace M] [T2Space M] (g : Draft.Metric n M) {f : M → E (2*n-1)}
    (hf : Draft.c1Realizes g f) {θ : ℝ} (hθ : 0 < θ) :
    ∃ σ₀ C : ℝ, 0 < σ₀ ∧ 0 < C ∧ ∀ σ : ℝ, 0 < σ → σ < σ₀ →
      ∃ P : M → E (2*n-1), ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) ∞ P ∧
        (∀ x, Function.Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2*n-1)) P x)) ∧
        (∀ x v, |g.inner x v v - GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) P x v v -
          σ^2 * g.inner x v v| ≤ θ * σ^2 * g.inner x v v) ∧
        (∀ x, ‖P x - f x‖ ≤ C * σ^2) ∧ ∀ x v,
          GlobalEmbedding.Paper.inducedMetric (I := 𝓘(ℝ, E n)) (P-f) x v v ≤
            (C * σ^2)^2 * g.inner x v v := by
  classical
  let I := 𝓘(ℝ, E n)
  let V := E (2*n-1)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.1.continuous.continuousOn
  let C := |B| + 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨1/2, C, by norm_num, hC, ?_⟩
  intro σ hσ hσsmall
  let κ := min (θ / 4) (1 / 8)
  let η := κ * σ^2
  let t := Real.sqrt (1 - σ^2)
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  have hκ₁ : κ ≤ 1/8 := min_le_right _ _
  have hκθ : κ ≤ θ/4 := min_le_left _ _
  have hs : 0 < σ^2 := sq_pos_of_pos hσ
  have hs1 : σ^2 < 1 := by nlinarith [mul_pos hσ (show 0 < 1/2 - σ by linarith)]
  have hη : 0 < η := mul_pos hκ hs
  have hηs : η ≤ σ^2 := (mul_le_mul_of_nonneg_right (show κ ≤ 1 by linarith) hs.le).trans_eq (one_mul _)
  have hη₁ : η < 1 := hηs.trans_lt hs1
  have hηθ : 3 * η ≤ θ * σ^2 := by
    have h := mul_le_mul_of_nonneg_right (show 3*κ ≤ θ by linarith) hs.le
    simpa only [η, mul_assoc] using h
  have htpos : 0 < t := Real.sqrt_pos.2 (sub_pos.2 hs1)
  have ht2 : t^2 = 1 - σ^2 := Real.sq_sqrt (sub_nonneg.2 hs1.le)
  have ht1 : t ≤ 1 := by nlinarith [sq_nonneg (t-1)]
  have htshort : 1 - t ≤ σ^2 := by nlinarith [mul_nonneg htpos.le (sub_nonneg.mpr ht1)]
  obtain ⟨w, hw, hwpos, hwder⟩ := exists_smooth_metric_c1_approximation g f hf.1 hη
  let P : M → V := fun x ↦ t • w x
  have htmap : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M ↦ t) := contMDiff_const
  have hP : ContMDiff I 𝓘(ℝ, V) ∞ P := htmap.smul hw
  have hscale (x : M) (v : TangentSpace I x) :
      mvfderiv I P x v = t • mvfderiv I w x v :=
    congrArg (fun L : TangentSpace I x →L[ℝ] V ↦ L v) (mvfderiv_const_scale w t hw x)
  have hfn (x : M) (v : TangentSpace I x) : ‖mvfderiv I f x v‖^2 = g.inner x v v := by
    have h := congrArg (fun b : Draft.Form n M ↦ b x v v) hf.2.2
    change inner ℝ (mvfderiv I f x v) (mvfderiv I f x v) = g.inner x v v at h
    simpa only [real_inner_self_eq_norm_sq] using h
  have hclose (x : M) (v : TangentSpace I x) :
      ‖mvfderiv I w x v - mvfderiv I f x v‖ ≤ η * ‖mvfderiv I f x v‖ := by
    have h := hwder x v
    change ‖mvfderiv I (w-f) x v‖ ≤ η * Real.sqrt (g.inner x v v) at h
    rw [mvfderiv_sub (hw.mdifferentiableAt (by simp)) (hf.1.mdifferentiableAt one_ne_zero),
      ContinuousLinearMap.sub_apply, ← hfn x v, Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  have hshift (W F : V) : ‖t • W - F‖ ≤ ‖W - F‖ + σ^2 * ‖F‖ := by
    have he : t • W - F = t • (W - F) + (t - 1) • F := by module
    rw [he]
    calc
      _ ≤ ‖t • (W-F)‖ + ‖(t-1) • F‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos htpos,
          abs_of_nonpos (sub_nonpos.2 ht1), neg_sub]
        exact add_le_add ((mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)).trans_eq (one_mul _))
          (mul_le_mul_of_nonneg_right htshort (norm_nonneg _))
  have hgram (W F : V) (h : ‖W-F‖ ≤ η * ‖F‖) :
      |‖F‖^2 - ‖W‖^2| ≤ θ * σ^2 * ‖F‖^2 := by
    have hdif : |‖F‖-‖W‖| ≤ η * ‖F‖ := (abs_norm_sub_norm_le F W).trans
      (by simpa only [norm_sub_rev F W] using h)
    have hsum : ‖F‖ + ‖W‖ ≤ 3*‖F‖ := by
      have h' := (norm_sub_norm_le W F).trans h
      linarith [mul_le_mul_of_nonneg_right hη₁.le (norm_nonneg F)]
    rw [show ‖F‖^2 - ‖W‖^2 = (‖F‖-‖W‖)*(‖F‖+‖W‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc
      _ ≤ (η * ‖F‖) * (3 * ‖F‖) :=
        mul_le_mul hdif hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hη.le (norm_nonneg _))
      _ = (3 * η) * ‖F‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hηθ (sq_nonneg _)
  refine ⟨P, hP, ?_, ?_, ?_, ?_⟩
  · intro x
    have hwker (v : TangentSpace I x) (hv : mvfderiv I w x v = 0) : v = 0 := by
      have h := hclose x v
      rw [hv, zero_sub, norm_neg] at h
      have hz : mvfderiv I f x v = 0 := by
        by_contra hn
        have hlt := mul_lt_mul_of_pos_right hη₁ (norm_pos_iff.mpr hn)
        linarith
      have hi : Function.Injective (mvfderiv I f x) := hf.2.1 x
      exact hi (hz.trans (map_zero _).symm)
    intro v z hvz
    change mvfderiv I P x v = mvfderiv I P x z at hvz
    rw [hscale, hscale] at hvz
    exact sub_eq_zero.mp (hwker (v-z) (by rw [map_sub, (smul_right_inj htpos.ne').mp hvz, sub_self]))
  · intro x v
    change |g.inner x v v - inner ℝ (mvfderiv I P x v) (mvfderiv I P x v) -
      σ^2 * g.inner x v v| ≤ θ * σ^2 * g.inner x v v
    rw [real_inner_self_eq_norm_sq, hscale, norm_smul, Real.norm_eq_abs, abs_of_pos htpos, ← hfn]
    let F := mvfderiv I f x v
    let W := mvfderiv I w x v
    change |‖F‖^2 - (t * ‖W‖)^2 - σ^2 * ‖F‖^2| ≤ θ*σ^2*‖F‖^2
    rw [show ‖F‖^2 - (t*‖W‖)^2 - σ^2*‖F‖^2 = t^2*(‖F‖^2-‖W‖^2) by
      rw [mul_pow, ht2]; ring, abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact ((mul_le_mul_of_nonneg_right (show t^2 ≤ 1 by linarith) (abs_nonneg _)).trans_eq
      (one_mul _)).trans (hgram W F (hclose x v))
  · intro x
    calc
      _ ≤ ‖w x-f x‖ + σ^2*‖f x‖ := hshift _ _
      _ ≤ η + σ^2*|B| := add_le_add (hwpos x).le
        (mul_le_mul_of_nonneg_left ((hB x (mem_univ x)).trans (le_abs_self B)) hs.le)
      _ ≤ C * σ^2 := by dsimp [C]; nlinarith
  · intro x v
    change inner ℝ (mvfderiv I (P-f) x v) (mvfderiv I (P-f) x v) ≤ _
    rw [real_inner_self_eq_norm_sq, mvfderiv_sub (hP.mdifferentiableAt (by simp))
      (hf.1.mdifferentiableAt one_ne_zero), ContinuousLinearMap.sub_apply, hscale, ← hfn, ← mul_pow]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hC.le hs.le) (norm_nonneg _))).2
    calc
      _ ≤ ‖mvfderiv I w x v - mvfderiv I f x v‖ + σ^2 * ‖mvfderiv I f x v‖ := hshift _ _
      _ ≤ η * ‖mvfderiv I f x v‖ + σ^2 * ‖mvfderiv I f x v‖ := add_le_add_right (hclose x v) _
      _ ≤ (C * σ^2) * ‖mvfderiv I f x v‖ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith [mul_nonneg (abs_nonneg B) hs.le]) (norm_nonneg _)

end CriticalEmbedding.Reference
