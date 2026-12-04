import CriticalEmbedding.Convergence.Smoothing.ChartSmoothing
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import CriticalEmbedding.Convergence.Smoothing.ConvolutionBounds

/-!
# Bounds on the actual partition-weighted convolutions
At order zero partition positivity removes the number of charts completely.
For differentiated sums the local index set consists of topological supports
meeting the evaluation point, so its cardinality records overlap.
-/

open Function Set MeasureTheory Manifold IsManifold Filter GlobalEmbedding.Offline
open scoped ContDiff Topology Convolution BigOperators

namespace CriticalEmbedding.Convergence.Smoothing
noncomputable section

variable {E F M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
variable [ChartedSpace E M] [MeasurableSpace E]

omit [ChartedSpace E M] [NormedSpace ℝ E] in
theorem chartConvolution_norm_le (μ : Measure E) {kernel : E → ℝ}
    (hK : Integrable (fun t => |kernel t|) μ) (e : OpenPartialHomeomorph M E)
    {θ : E → ℝ} (hθ : ∀ y, |θ y| ≤ 1)
    {u : M → F} {C : ℝ} (hu : ∀ x, ‖u x‖ ≤ C) (x : M) :
    ‖chartConvolution μ kernel e θ u x‖ ≤ (∫ t, |kernel t| ∂μ) * C := by
  rw [chartConvolution, convolution_def]
  change ‖∫ t, kernel t • cutoffCoordinateInput e θ u (e x - t) ∂μ‖ ≤ _
  calc
    _ ≤ ∫ t, |kernel t| * C ∂μ := by
      apply norm_integral_le_of_norm_le (hK.mul_const C)
      filter_upwards with t
      rw [norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [cutoffCoordinateInput, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hθ _) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hu (e.symm (e x - t)))
    _ = _ := integral_mul_const _ _

theorem chartSmoothing_norm_le (μ : Measure E) {kernel : E → ℝ}
    (hK : Integrable (fun t => |kernel t|) μ)
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M univ)
    (e : ι → OpenPartialHomeomorph M E) {θ : ι → E → ℝ} (hθ : ∀ i y, |θ i y| ≤ 1)
    {u : M → F} {C : ℝ} (hu : ∀ x, ‖u x‖ ≤ C) (x : M) :
    ‖chartSmoothing μ kernel π e θ u x‖ ≤ (∫ t, |kernel t| ∂μ) * C := by
  let R := (∫ t, |kernel t| ∂μ) * C
  have hball := π.finsum_smul_mem_convex
    (g := fun i => chartConvolution μ kernel (e i) (θ i) u)
    (x := x) (mem_univ x) (t := Metric.closedBall (0 : F) R)
    (fun i _ => by simpa [Metric.mem_closedBall, R] using
      chartConvolution_norm_le μ hK (e i) (hθ i) hu x)
    (convex_closedBall (0 : F) R)
  simpa [chartSmoothing, Metric.mem_closedBall, R] using hball

/-- Subtracting the partition reconstruction produces the local *differences*
whose derivatives are estimated by the moment/Taylor argument. -/
theorem chartSmoothing_sub_input [Fintype ι] (μ : Measure E) (kernel : E → ℝ)
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ) (e : ι → OpenPartialHomeomorph M E)
    (θ : ι → E → ℝ) (u : M → F) (x : M) :
    chartSmoothing μ kernel π e θ u x - u x =
      ∑ i, π i x • (chartConvolution μ kernel (e i) (θ i) u x - u x) := by
  have hπ : ∑ i, π i x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using π.sum_eq_one (mem_univ x)
  simp only [chartSmoothing_eq_sum, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, hπ, one_smul]

/-- The active indices in the entire germ are taken at the center. No global
upper bound on the number of material charts is used. -/
theorem chartSmoothing_eventuallyEq_activeSum (μ : Measure E) (kernel : E → ℝ)
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M univ)
    (e : ι → OpenPartialHomeomorph M E) (θ : ι → E → ℝ) (u : M → F) (x : M) :
    chartSmoothing μ kernel π e θ u =ᶠ[𝓝 x] fun y =>
      ∑ i ∈ π.fintsupport x, π i y • chartConvolution μ kernel (e i) (θ i) u y := by
  classical
  filter_upwards [π.eventually_finsupport_subset x] with y hy
  rw [chartSmoothing, ← π.sum_finsupport_smul_eq_finsum y
    (fun i => chartConvolution μ kernel (e i) (θ i) u)]
  apply Finset.sum_subset hy
  intro i _ hi
  have hzero : π i y = 0 := by
    by_contra hne
    exact hi ((π.mem_finsupport y).2 hne)
  simp [hzero]

omit [MeasurableSpace E] in
/-- Pointwise price for multiplication by a chart partition and composition
with a coordinate change. The input bounds concern the unweighted outer
function, partition derivatives, and derivatives of the coordinate change. -/
theorem partition_transition_jet_le {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U)
    {p : E → ℝ} {T : E → E} {g : E → F}
    (hp : ContDiffOn ℝ ∞ p U) (hT : ContDiffOn ℝ ∞ T U) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) {P C D : ℝ}
    (hP : ∀ a ≤ n, ‖iteratedFDeriv ℝ a p x‖ ≤ P)
    (hC : ∀ k ≤ n, ‖iteratedFDeriv ℝ k g (T x)‖ ≤ C)
    (hD : ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k T x‖ ≤ D ^ k) :
    ‖iteratedFDeriv ℝ n (fun z => p z • g (T z)) x‖ ≤
      ∑ a ∈ Finset.range (n+1), (n.choose a : ℝ) * P *
        (((n-a).factorial : ℝ) * C * D ^ (n-a)) := by
  have hcomp : ContDiffOn ℝ ∞ (g ∘ T) U :=
    hg.contDiffOn.comp hT (mapsTo_univ _ _)
  rw [← iteratedFDerivWithin_of_isOpen n hU hx]
  apply (norm_iteratedFDerivWithin_smul_le hp hcomp hU.uniqueDiffOn hx
    (n := n) (by simp)).trans
  apply Finset.sum_le_sum
  intro a ha
  have han : a ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
  have hpa := hP a han
  rw [← iteratedFDerivWithin_of_isOpen a hU hx] at hpa
  have hb := norm_iteratedFDerivWithin_comp_le
    (n := n-a) (s := U) (t := (univ : Set E)) hg.contDiffOn hT (by simp)
    uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) hx
    (C := C) (D := D)
    (fun k hk => by simpa only [iteratedFDerivWithin_univ] using hC k (hk.trans (Nat.sub_le _ _)))
    (fun k h1 hk => by
      rw [iteratedFDerivWithin_of_isOpen k hU hx]
      exact hD k h1 (hk.trans (Nat.sub_le _ _)))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpa (by positivity)) hb (norm_nonneg _)
    (mul_nonneg (by positivity) ((norm_nonneg _).trans hpa))

/-- All derivatives are taken in one observation chart. Active chart jets are
transported by the actual transitions eᵢ ∘ d⁻¹ before multiplication by the
corresponding partition. The final factor is local overlap. -/
theorem chartSmoothing_observed_jet_le [BorelSpace E]
    (μ : Measure E) {kernel : E → ℝ} (hK : LocallyIntegrable kernel μ)
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ, E) M univ)
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hπ : π.IsSubordinate (fun i => (e i).source))
    (θ : ι → E → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hc : ∀ i, HasCompactSupport (θ i)) (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (u : M → F) (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ u)
    (d : OpenPartialHomeomorph M E) (hd : d ∈ maximalAtlas 𝓘(ℝ, E) ∞ M)
    {z : E} (hz : z ∈ d.target) (n : ℕ) {P C D : ℝ}
    (hP : ∀ i ∈ π.fintsupport (d.symm z), ∀ a ≤ n,
      ‖iteratedFDeriv ℝ a ((π i) ∘ d.symm) z‖ ≤ P)
    (hD : ∀ i ∈ π.fintsupport (d.symm z), ∀ k, 1 ≤ k → k ≤ n →
      ‖iteratedFDeriv ℝ k ((e i) ∘ d.symm) z‖ ≤ D ^ k)
    (hC : ∀ i ∈ π.fintsupport (d.symm z), ∀ k ≤ n,
      ‖iteratedFDeriv ℝ k
        (kernel ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] cutoffCoordinateInput (e i) (θ i) u)
        (e i (d.symm z))‖ ≤ C) :
    ‖iteratedFDeriv ℝ n ((chartSmoothing μ kernel π e θ u) ∘ d.symm) z‖ ≤
      ((π.fintsupport (d.symm z)).card : ℝ) *
        ∑ a ∈ Finset.range (n+1), (n.choose a : ℝ) * P *
          (((n-a).factorial : ℝ) * C * D ^ (n-a)) := by
  classical
  let active := π.fintsupport (d.symm z)
  let piece (i : ι) (w : E) :=
    π i (d.symm w) • chartConvolution μ kernel (e i) (θ i) u (d.symm w)
  have hgerm : chartSmoothing μ kernel π e θ u ∘ d.symm =ᶠ[𝓝 z]
      fun w => ∑ i ∈ active, piece i w :=
    (chartSmoothing_eventuallyEq_activeSum μ kernel π e θ u (d.symm z)).comp_tendsto
      (d.continuousAt_symm hz)
  have hpiece (i : ι) : ContDiffAt ℝ n (piece i) z := by
    have h := (chartConvolution_term_contMDiff μ hK π he hπ hθ hc hs hu i).contMDiffAt (x := d.symm z)
    exact ((h.comp z (contMDiffAt_symm_of_mem_maximalAtlas hd hz)).contDiffAt).of_le (by simp)
  rw [(hgerm.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_sum_apply (fun i _ => hpiece i)]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i hi
  let U := d.target ∩ d.symm ⁻¹' (e i).source
  have hU : IsOpen U := d.isOpen_inter_preimage_symm (e i).open_source
  have hzU : z ∈ U := ⟨hz, hπ i ((π.mem_fintsupport_iff _ i).mp hi)⟩
  have hp : ContDiffOn ℝ ∞ ((π i) ∘ d.symm) U := by
    intro w hw
    exact (((π i).contMDiff.contMDiffAt.comp w
      (contMDiffAt_symm_of_mem_maximalAtlas hd hw.1)).contDiffAt).contDiffWithinAt
  have ht : ContDiffOn ℝ ∞ ((e i) ∘ d.symm) U := by
    intro w hw
    exact (((contMDiffAt_of_mem_maximalAtlas (he i) hw.2).comp w
      (contMDiffAt_symm_of_mem_maximalAtlas hd hw.1)).contDiffAt).contDiffWithinAt
  have hg := (cutoffCoordinateInput_hasCompactSupport (e i) (hc i) u).contDiff_convolution_right
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hK
    (cutoffCoordinateInput_contDiff (he i) (hθ i) (hs i) hu)
  exact partition_transition_jet_le hU hzU hp ht hg n (hP i hi) (hC i hi) (hD i hi)

/-- A common buffered radius and a unit-support template control the assembled
jet by derivatives of the original coordinate representatives. The cutoff
equals one on the doubled ball, including every point sampled when the
observation moves in the inner ball. The kernel cost L is independent of the
partition and the moment order when L is taken to be 2. -/
theorem chartSmoothing_native_jet_le [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hcompact : HasCompactSupport K)
    (hunit : tsupport K ⊆ Metric.ball 0 1) {L : ℝ} (hL : (∫ y, |K y| ∂μ) ≤ L)
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ)
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hπ : π.IsSubordinate (fun i => (e i).source))
    (θ : ι → E → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hc : ∀ i, HasCompactSupport (θ i)) (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (u : M → F) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ u)
    (d : OpenPartialHomeomorph M E) (hd : d ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {z : E} (hz : z ∈ d.target) (n : ℕ) {b : ℝ} (hb : 0 < b)
    {P B D : ℝ} (hB0 : 0 ≤ B)
    (hP : ∀ i ∈ π.fintsupport (d.symm z), ∀ a ≤ n,
      ‖iteratedFDeriv ℝ a ((π i) ∘ d.symm) z‖ ≤ P)
    (hD : ∀ i ∈ π.fintsupport (d.symm z), ∀ k, 1 ≤ k → k ≤ n →
      ‖iteratedFDeriv ℝ k ((e i) ∘ d.symm) z‖ ≤ D ^ k)
    (hplateau : ∀ i ∈ π.fintsupport (d.symm z),
      EqOn (θ i) (fun _ => 1) (Metric.ball (e i (d.symm z)) (2*b)))
    (hsource : ∀ i ∈ π.fintsupport (d.symm z), ∀ j ≤ n,
      ∀ w ∈ Metric.ball (e i (d.symm z)) (2*b),
        ‖iteratedFDeriv ℝ j (u ∘ (e i).symm) w‖ ≤ B) :
    ‖iteratedFDeriv ℝ n ((chartSmoothing μ (scaledMomentKernel b K) π e θ u) ∘ d.symm) z‖ ≤
      ((π.fintsupport (d.symm z)).card : ℝ) *
        ∑ a ∈ Finset.range (n+1), (n.choose a : ℝ) * P *
          (((n-a).factorial : ℝ) * (L*B) * D ^ (n-a)) := by
  apply chartSmoothing_observed_jet_le μ
    ((scaledMomentKernel_contDiff hK b).continuous.locallyIntegrable) π e he hπ θ hθ hc hs
    u hu d hd hz n hP hD
  intro i hi j hj
  let t := e i (d.symm z)
  let V := Metric.ball t (2*b)
  have hbuffer : ∀ x ∈ Metric.ball t b, ∀ y ∈ tsupport K, x - b • y ∈ V := by
    intro x hx y hy
    have hy' : ‖y‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hunit hy
    have hxy : dist (x - b • y) x < b := by
      simpa [dist_eq_norm, norm_smul, abs_of_pos hb] using (mul_lt_mul_of_pos_left hy' hb)
    exact (dist_triangle (x-b•y) x t).trans_lt (by linarith [Metric.mem_ball.mp hx])
  apply nativeConvolution_low_jet_le μ hK hcompact hb Metric.isOpen_ball Metric.isOpen_ball
    (cutoffCoordinateInput_contDiff (he i) (hθ i) (hs i) hu).contDiffOn hbuffer n hB0 hL
    _ j hj t (Metric.mem_ball_self hb)
  intro k hk w hw
  have germ : cutoffCoordinateInput (e i) (θ i) u =ᶠ[𝓝 w] u ∘ (e i).symm := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with q hq
    simp [cutoffCoordinateInput, hplateau i hi hq]
  rw [(germ.iteratedFDeriv ℝ k).eq_of_nhds]
  exact hsource i hi k hk w hw

/-- One constant for orders zero through three, depending only on the
multiplicity of the native cover and the partition and transition budgets. -/
def atlasC3Cost (O : ℕ) (P D : ℝ) : ℝ :=
  (O : ℝ) * 2 * ∑ k ∈ Finset.range 4, ∑ a ∈ Finset.range (k+1),
    (k.choose a : ℝ) * P * ((k-a).factorial * D ^ (k-a))

theorem chartSmoothing_native_C3_le [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K : E → ℝ}
    (hK : ContDiff ℝ ∞ K) (hcompact : HasCompactSupport K)
    (hunit : tsupport K ⊆ Metric.ball 0 1) (hL : (∫ y, |K y| ∂μ) ≤ 2)
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M univ)
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hπ : π.IsSubordinate (fun i => (e i).source))
    (θ : ι → E → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hc : ∀ i, HasCompactSupport (θ i)) (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (u : M → F) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ u)
    (d : OpenPartialHomeomorph M E) (hd : d ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {z : E} (hz : z ∈ d.target) {n : ℕ} (hn : n ≤ 3) {b : ℝ} (hb : 0 < b)
    (O : ℕ) {P B D : ℝ} (hP0 : 0 ≤ P) (hB0 : 0 ≤ B) (hD0 : 0 ≤ D)
    (hO : (π.fintsupport (d.symm z)).card ≤ O)
    (hP : ∀ i ∈ π.fintsupport (d.symm z), ∀ a ≤ 3,
      ‖iteratedFDeriv ℝ a ((π i) ∘ d.symm) z‖ ≤ P)
    (hD : ∀ i ∈ π.fintsupport (d.symm z), ∀ k, 1 ≤ k → k ≤ 3 →
      ‖iteratedFDeriv ℝ k ((e i) ∘ d.symm) z‖ ≤ D ^ k)
    (hplateau : ∀ i ∈ π.fintsupport (d.symm z),
      EqOn (θ i) (fun _ => 1) (Metric.ball (e i (d.symm z)) (2*b)))
    (hsource : ∀ i ∈ π.fintsupport (d.symm z), ∀ j ≤ 3,
      ∀ w ∈ Metric.ball (e i (d.symm z)) (2*b),
        ‖iteratedFDeriv ℝ j (u ∘ (e i).symm) w‖ ≤ B) :
    ‖iteratedFDeriv ℝ n ((chartSmoothing μ (scaledMomentKernel b K) π e θ u) ∘ d.symm) z‖ ≤
      atlasC3Cost O P D * B := by
  have h := chartSmoothing_native_jet_le μ hK hcompact hunit hL π e he hπ θ hθ hc hs u hu
    d hd hz n hb hB0 (fun i hi a ha => hP i hi a (ha.trans hn))
    (fun i hi k hk1 hk => hD i hi k hk1 (hk.trans hn)) hplateau
    (fun i hi k hk => hsource i hi k (hk.trans hn))
  let price (k : ℕ) : ℝ := ∑ a ∈ Finset.range (k+1),
    (k.choose a : ℝ) * P * ((k-a).factorial * D ^ (k-a))
  have hpos (k : ℕ) : 0 ≤ price k := by dsimp [price]; positivity
  have hsum : price n ≤ ∑ k ∈ Finset.range 4, price k :=
    Finset.single_le_sum (fun k _ => hpos k) (Finset.mem_range.mpr (by omega))
  have split : ∑ a ∈ Finset.range (n+1), (n.choose a : ℝ) * P *
        ((n-a).factorial * (2*B) * D ^ (n-a)) = price n * (2*B) := by
    dsimp only [price]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [split] at h
  apply h.trans
  change _ ≤ (O : ℝ) * 2 * (∑ k ∈ Finset.range 4, price k) * B
  calc
    _ ≤ (O : ℝ) * ((∑ k ∈ Finset.range 4, price k) * (2*B)) :=
      mul_le_mul (by exact_mod_cast hO) (mul_le_mul_of_nonneg_right hsum (by positivity))
        (mul_nonneg (hpos n) (by positivity)) (by positivity)
    _ = _ := by ring

#print axioms chartSmoothing_native_C3_le

#print axioms chartSmoothing_native_jet_le
#print axioms chartSmoothing_observed_jet_le

#print axioms chartSmoothing_norm_le
#print axioms chartSmoothing_eventuallyEq_activeSum
#print axioms partition_transition_jet_le

end
end CriticalEmbedding.Convergence.Smoothing
