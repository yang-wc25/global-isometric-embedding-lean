import CriticalEmbedding.Convergence.Smoothing.ChartSmoothing

/-! The finite atlas cutoffs determine two open sampling regions independently
of the width and the kernel. Every Taylor segment of every sufficiently small
unit-support kernel remains in the outer region. -/

noncomputable section
open Function Set Manifold IsManifold
open scoped ContDiff Topology

namespace CriticalEmbedding.Convergence.Smoothing

variable {E N ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N]

/-- The support of the original tensor or map plays no role in this region.
The centers come from the topological support of the partition weight. -/
def atlasTaylorWindow (π : SmoothPartitionOfUnity ι 𝓘(ℝ,E) N univ)
    (e : ι → OpenPartialHomeomorph N E) (i : ι) (r : ℝ) : Set E :=
  Metric.thickening r ((e i) '' tsupport (π i))

/-- Fixed inner and outer regions for both smoothers and all future widths.
Each outer closure lies in its own chart, even for an empty active set. -/
theorem atlasTaylorWindow_spec
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ,E) N univ) (e : ι → OpenPartialHomeomorph N E)
    (θ : ι → E → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (hone : ∀ i, ∀ x ∈ tsupport (π i), EqOn (θ i) (fun _ => 1) (Metric.ball (e i x) ρ)) :
    let U i := atlasTaylorWindow π e i (ρ/2)
    let V i := atlasTaylorWindow π e i ρ
    (∀ i, IsOpen (U i)) ∧ (∀ i, IsOpen (V i)) ∧ (∀ i, U i ⊆ V i) ∧
    (∀ i, closure (V i) ⊆ (e i).target) ∧ (∀ i, EqOn (θ i) (fun _ => 1) (V i)) ∧
    (∀ i, ∀ x ∈ tsupport (π i), e i x ∈ U i) ∧
    (∀ i, ∀ x ∈ tsupport (π i), ∀ b : ℝ, 2*b ≤ ρ → Metric.ball (e i x) (2*b) ⊆ V i) ∧
    ∀ (K : E → ℝ), tsupport K ⊆ Metric.ball 0 1 → ∀ b : ℝ, 0 < b → 2*b ≤ ρ →
      ∀ i, ∀ w ∈ U i, ∀ y ∈ tsupport K, ∀ t ∈ Icc (0:ℝ) 1, w-t•(b•y) ∈ V i := by
  let A i := (e i) '' tsupport (π i)
  have hplateau i : EqOn (θ i) (fun _ => 1) (Metric.thickening ρ (A i)) := by
    intro w hw
    obtain ⟨_, ⟨x, hx, rfl⟩, hdist⟩ := Metric.mem_thickening_iff.mp hw
    exact hone i x hx (Metric.mem_ball.mpr hdist)
  have hclosure i : closure (Metric.thickening ρ (A i)) ⊆ (e i).target :=
    (closure_minimal (fun w hw => subset_tsupport (θ i) (by
      exact ne_of_eq_of_ne (show θ i w = 1 from hplateau i hw) one_ne_zero)) (isClosed_tsupport _)).trans (hs i)
  refine ⟨fun _ => Metric.isOpen_thickening, fun _ => Metric.isOpen_thickening,
    fun i => Metric.thickening_mono (by linarith : ρ/2 ≤ ρ) (A i),
    hclosure, hplateau, ?_, ?_, ?_⟩
  · intro i x hx
    exact Metric.mem_thickening_iff.mpr ⟨e i x, ⟨x,hx,rfl⟩, by simpa using half_pos hρ⟩
  · intro i x hx b hsmall
    exact (Metric.ball_subset_ball hsmall).trans
      (Metric.ball_subset_thickening (show e i x ∈ A i from ⟨x,hx,rfl⟩) ρ)
  · intro K hK b hb hsmall i w hw y hy t ht
    obtain ⟨c, hc, hd⟩ := Metric.mem_thickening_iff.mp hw
    have hy' : ‖y‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hK hy
    have hstep : ‖t • (b • y)‖ ≤ b := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
      calc
        _ ≤ 1 * (b * 1) := mul_le_mul ht.2 (mul_le_mul_of_nonneg_left hy'.le hb.le)
          (mul_nonneg hb.le (norm_nonneg _)) zero_le_one
        _ = b := by ring
    refine Metric.mem_thickening_iff.mpr ⟨c, hc, (dist_triangle _ w c).trans_lt ?_⟩
    have hdist : dist (w - t • (b • y)) w ≤ b := by simpa [dist_eq_norm] using hstep
    linarith

/-- The common finite cover supplies one partition, one cutoff family and
one positive plateau radius before the observation point or kernel is chosen. -/
theorem exists_atlasTaylorWindows [Finite ι] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ,E) ∞ N] [CompactSpace N] [T2Space N]
    (e : ι → OpenPartialHomeomorph N E) (cover : ι → Set N) (hc : ∀ i, IsOpen (cover i))
    (hall : univ ⊆ ⋃ i, cover i) (hsub : ∀ i, cover i ⊆ (e i).source) :
    ∃ (π : SmoothPartitionOfUnity ι 𝓘(ℝ,E) N univ) (θ : ι → E → ℝ) (ρ : ℝ),
      π.IsSubordinate cover ∧ 0 < ρ ∧
      (∀ i, ContDiff ℝ ∞ (θ i) ∧ HasCompactSupport (θ i) ∧ tsupport (θ i) ⊆ (e i).target ∧
        ∀ w, θ i w ∈ Icc (0:ℝ) 1) ∧
      (∀ i, IsOpen (atlasTaylorWindow π e i (ρ/2))) ∧ (∀ i, IsOpen (atlasTaylorWindow π e i ρ)) ∧
      (∀ i, atlasTaylorWindow π e i (ρ/2) ⊆ atlasTaylorWindow π e i ρ) ∧
      (∀ i, IsCompact (closure (atlasTaylorWindow π e i ρ)) ∧
        closure (atlasTaylorWindow π e i ρ) ⊆ (e i).target) ∧
      (∀ i, EqOn (θ i) (fun _ => 1) (atlasTaylorWindow π e i ρ)) ∧
      (∀ i, ∀ x ∈ tsupport (π i), e i x ∈ atlasTaylorWindow π e i (ρ/2)) ∧
      (∀ i, ∀ x ∈ tsupport (π i), ∀ b : ℝ, 2*b ≤ ρ →
        Metric.ball (e i x) (2*b) ⊆ atlasTaylorWindow π e i ρ) ∧
      ∀ (K : E → ℝ), tsupport K ⊆ Metric.ball 0 1 → ∀ b : ℝ, 0 < b → 2*b ≤ ρ →
        ∀ i, ∀ w ∈ atlasTaylorWindow π e i (ρ/2), ∀ y ∈ tsupport K, ∀ t ∈ Icc (0:ℝ) 1,
          w - t • (b • y) ∈ atlasTaylorWindow π e i ρ := by
  obtain ⟨π, θ, ρ, hπ, hρ, ht⟩ := exists_finite_chart_buffers e cover hc hall hsub
  obtain ⟨hU, hV, hUV, htarget, hone, hmem, hball, hsegment⟩ :=
    atlasTaylorWindow_spec π e θ hρ (fun i => (ht i).2.2.1) (fun i => (ht i).2.2.2.2)
  refine ⟨π, θ, ρ, hπ, hρ, fun i => ⟨(ht i).1,(ht i).2.1,(ht i).2.2.1,(ht i).2.2.2.1⟩,
    hU,hV,hUV,fun i => ⟨?_,htarget i⟩,hone,hmem,hball,hsegment⟩
  apply (ht i).2.1.of_isClosed_subset isClosed_closure
  refine closure_minimal (fun w hw => subset_tsupport (θ i) ?_) (isClosed_tsupport _)
  exact ne_of_eq_of_ne (show θ i w = 1 from hone i hw) one_ne_zero

/-- Once the atlas radius and a block exponent are fixed, one amplitude
threshold works for every incoming width in (0,1] and every order. -/
theorem atlasTaylorWidth_threshold {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ h u : ℝ, 0 < h → h ≤ η → 0 < u → u ≤ 1 →
      0 < u*h^ε ∧ u*h^ε ≤ 1 ∧ 2*(u*h^ε) ≤ ρ := by
  refine ⟨min 1 ((ρ/2)^ε⁻¹), lt_min zero_lt_one (Real.rpow_pos_of_pos (half_pos hρ) _),
    min_le_left _ _, ?_⟩
  intro h u hh hsmall hu hu1
  have hp := Real.rpow_pos_of_pos hh ε
  have houter : h^ε ≤ ρ/2 := by
    have H := Real.rpow_le_rpow hh.le (hsmall.trans (min_le_right _ _)) hε.le
    rwa [Real.rpow_inv_rpow (half_pos hρ).le hε.ne'] at H
  have hunit : h^ε ≤ 1 := Real.rpow_le_one hh.le (hsmall.trans (min_le_left _ _)) hε.le
  have hwidth : u*h^ε ≤ h^ε := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu1 hp.le
  exact ⟨mul_pos hu hp, hwidth.trans hunit, by linarith⟩

#print axioms atlasTaylorWindow
#print axioms atlasTaylorWidth_threshold
#print axioms atlasTaylorWindow_spec
#print axioms exists_atlasTaylorWindows

end CriticalEmbedding.Convergence.Smoothing
