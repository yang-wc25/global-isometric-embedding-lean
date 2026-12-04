import CriticalEmbedding.Convergence.Smoothing.ChartApproximation

/-!
# Actual manifold displacement approximation in an observing chart

All Taylor segments stay in the genuine plateau. The source is the original
map in each chart, the kernel is `smoothingKernel d m`, and derivatives of the
partition and transition are paid before reducing lower-order remainder
powers. This supplies the geometric sum in TeX 3548--3556 for ambient maps.
-/

noncomputable section
open Function Set MeasureTheory Manifold IsManifold Filter GlobalEmbedding.Offline
open scoped ContDiff Topology Convolution BigOperators

namespace CriticalEmbedding.Convergence.Smoothing

/-- A unit-support kernel and an inner radius b have all their Taylor
segments in the outer radius 2b. -/
theorem unit_kernel_ball_segment_buffer {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : E → ℝ}
    (hunit : tsupport K ⊆ Metric.ball 0 1) {b : ℝ} (hb : 0 < b) (c : E) :
    ∀ x ∈ Metric.ball c b, ∀ y ∈ tsupport K,
      ∀ t ∈ Icc (0 : ℝ) 1, x - t • (b • y) ∈ Metric.ball c (2*b) := by
  intro x hx y hy t ht
  have hy' : ‖y‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hunit hy
  have hbase : ‖b • y‖ < b := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hb, mul_one] using
      mul_lt_mul_of_pos_left hy' hb
  have ht' : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hpart : ‖t • (b • y)‖ ≤ ‖b • y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht' (norm_nonneg (b • y))
  have hstep : dist (x - t • (b • y)) x < b := by
    simpa [dist_eq_norm] using hpart.trans_lt hbase
  exact (dist_triangle (x - t • (b • y)) x c).trans_lt
    (by linarith [Metric.mem_ball.mp hx])

/-- Explicit finite order cost for the actual overlap, partition and
observing transition. It contains no total atlas cardinality. -/
def atlasJetCost (O : ℕ) (P D : ℝ) (n : ℕ) : ℝ :=
  (O : ℝ) * ∑ a ∈ Finset.range (n+1),
    (n.choose a : ℝ) * P * ((n-a).factorial * D ^ (n-a))

variable {F N ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [TopologicalSpace N]

/-- The full displacement approximation includes order zero and retains its
extra three source orders. Lower derivatives landing on the partition or
transition are absorbed using b ≤ 1, after subtracting the true input. -/
theorem chartSmoothing_displacement_error_jet_le
    (d m n : ℕ) (hn : n ≤ m + 2)
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ,EuclideanSpace ℝ (Fin d)) N univ)
    (e : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,EuclideanSpace ℝ (Fin d)) ∞ N)
    (hπ : π.IsSubordinate (fun i => (e i).source))
    (θ : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (u : N → F) (hu : ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin d)) 𝓘(ℝ,F) ∞ u)
    (a : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (ha : a ∈ maximalAtlas 𝓘(ℝ,EuclideanSpace ℝ (Fin d)) ∞ N)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ a.target)
    {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (O : ℕ)
    {P B D : ℝ} (hP0 : 0 ≤ P) (hB0 : 0 ≤ B) (hD0 : 0 ≤ D)
    (hO : (π.fintsupport (a.symm z)).card ≤ O)
    (hP : ∀ i ∈ π.fintsupport (a.symm z), ∀ k ≤ n,
      ‖iteratedFDeriv ℝ k ((π i) ∘ a.symm) z‖ ≤ P)
    (hD : ∀ i ∈ π.fintsupport (a.symm z), ∀ k, 1 ≤ k → k ≤ n →
      ‖iteratedFDeriv ℝ k ((e i) ∘ a.symm) z‖ ≤ D ^ k)
    (hchartbuffer : ∀ i ∈ π.fintsupport (a.symm z),
      Metric.ball (e i (a.symm z)) (2*b) ⊆ (e i).target)
    (hplateau : ∀ i ∈ π.fintsupport (a.symm z),
      EqOn (θ i) (fun _ => 1) (Metric.ball (e i (a.symm z)) (2*b)))
    (hsource : ∀ i ∈ π.fintsupport (a.symm z),
      ∀ w ∈ Metric.ball (e i (a.symm z)) (2*b),
        ‖iteratedFDeriv ℝ (m+3) (u ∘ (e i).symm) w‖ ≤ B) :
    ‖iteratedFDeriv ℝ n
      (fun t => chartSmoothing volume (scaledMomentKernel b (smoothingKernel d m))
        π e θ u (a.symm t) - u (a.symm t)) z‖ ≤
      atlasJetCost O P D n * (2 * B * b ^ (m+3-n)) := by
  have hspec := smoothingKernel_spec d m
  have hK : LocallyIntegrable (scaledMomentKernel b (smoothingKernel d m)) volume :=
    (scaledMomentKernel_contDiff hspec.1 b).continuous.locallyIntegrable
  have hmain := chartSmoothing_error_observed_jet_le volume hK π e he hπ θ hθ hc hs
    u hu a ha hz n hP hD (C := 2 * B * b ^ (m+3-n)) (by
      intro i hi k hk
      let t := e i (a.symm z)
      let V := Metric.ball t (2*b)
      let U := Metric.ball t b
      let f := u ∘ (e i).symm
      have htU : t ∈ U := Metric.mem_ball_self hb
      have htV : t ∈ V := Metric.mem_ball_self (by positivity)
      have hf : ContDiffOn ℝ ∞ f V := by
        intro w hw
        exact ((hu.contMDiffAt.comp w
          (contMDiffAt_symm_of_mem_maximalAtlas (he i) (hchartbuffer i hi hw))).contDiffAt).contDiffWithinAt
      have hbuf := unit_kernel_ball_segment_buffer hspec.2.2.1 hb t
      have hconv : ContDiff ℝ ∞
          (nativeConvolution volume (smoothingKernel d m) b
            (cutoffCoordinateInput (e i) (θ i) u)) := by
        exact (cutoffCoordinateInput_hasCompactSupport (e i) (hc i) u).contDiff_convolution_right
          (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hK
          (cutoffCoordinateInput_contDiff (he i) (hθ i) (hs i) hu)
      change ‖iteratedFDeriv ℝ k
        (nativeConvolution volume (smoothingKernel d m) b
          (cutoffCoordinateInput (e i) (θ i) u) - f) t‖ ≤ _
      rw [iteratedFDeriv_sub_apply
        (hconv.contDiffAt.of_le (show (k : ℕ∞ω) ≤ ∞ by simp))
        ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds htV)).of_le
          (show (k : ℕ∞ω) ≤ ∞ by simp))]
      have hlocal := buffered_displacement_full_jet_error d m k (hk.trans hn) hb (θ i)
        Metric.isOpen_ball Metric.isOpen_ball (hplateau i hi) hf hbuf htU hB0
        (hsource i hi)
      apply hlocal.trans
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hb.le hb1 (by omega)) (by positivity))
  let price : ℝ := ∑ k ∈ Finset.range (n+1),
    (n.choose k : ℝ) * P * ((n-k).factorial * D ^ (n-k))
  have hprice : 0 ≤ price := by dsimp [price]; positivity
  have split : ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * P *
        ((n-k).factorial * (2*B*b^(m+3-n)) * D^(n-k)) =
      price * (2*B*b^(m+3-n)) := by
    dsimp only [price]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [split] at hmain
  apply hmain.trans
  change _ ≤ (O : ℝ) * price * (2*B*b^(m+3-n))
  calc
    _ ≤ (O : ℝ) * (price * (2*B*b^(m+3-n))) :=
      mul_le_mul_of_nonneg_right
        (show ((π.fintsupport (a.symm z)).card : ℝ) ≤ (O : ℝ) by exact_mod_cast hO)
        (mul_nonneg hprice (by positivity))
    _ = _ := by ring

#print axioms unit_kernel_ball_segment_buffer
#print axioms chartSmoothing_displacement_error_jet_le

end CriticalEmbedding.Convergence.Smoothing
