import CriticalEmbedding.Foundations.Target
import CriticalEmbedding.Convergence.Smoothing.ChartTensorFrames

/-!
# Uniform comparison of the prescribed metric in an inverse chart

Both constants come from the given metric on the actual inverse-chart tangent
vectors over a fixed compact block. They precede all maps, later chart centers
and native radii. The unit-sphere argument also covers an empty block and a
zero-dimensional model.
-/

noncomputable section

open Bundle Manifold Set Metric
open scoped ContDiff

namespace CriticalEmbedding.Installation

open Convergence.Smoothing

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]

/-- Inverse chart tangent map on ordinary Euclidean coordinate vectors. -/
abbrev inverseChartDifferential (e : OpenPartialHomeomorph M (E n)) (z : E n) :
    E n →L[ℝ] TangentSpace 𝓘(ℝ, E n) (e.symm z) :=
  backwardChartFrame e z

theorem inverseChartDifferential_injective (e : OpenPartialHomeomorph M (E n))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M) (z : E n) (hz : z ∈ e.target) :
    Function.Injective (inverseChartDifferential e z) := by
  exact ((maximalChart_mdifferentiable he).symm.mfderiv_injective hz).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.injective

variable [IsManifold 𝓘(ℝ, E n) ∞ M]

/-- On its genuine domain, the metric evaluated on the inverse chart tangent
vector is jointly continuous in the coordinate point and direction. -/
theorem continuousOn_native_metric_diagonal
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _))
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M) :
    ContinuousOn (fun p : E n × E n => g.inner (e.symm p.1)
      (inverseChartDifferential e p.1 p.2) (inverseChartDifferential e p.1 p.2)) (e.target ×ˢ univ) := by
  let Q := maximalTensorCoordinates e g.inner
  have hQ : ContDiffOn ℝ ∞ Q e.target := maximalTensorCoordinates_contDiffOn he g.contMDiff
  have hcoeff : ContinuousOn (fun p : E n × E n => Q p.1) (e.target ×ˢ univ) :=
    hQ.continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  exact (hcoeff.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn

/-- On a fixed compact block in the chart, the actual inverse-chart quadratic
form of the prescribed metric has a strictly positive floor and a finite
ceiling, simultaneously in every coordinate direction. -/
theorem exists_native_metric_bounds
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _))
    (e : OpenPartialHomeomorph M (E n)) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (K : Set (E n)) (hK : IsCompact K) (hKe : K ⊆ e.target) :
    ∃ B > (0 : ℝ), ∃ a > (0 : ℝ), ∀ z ∈ K, ∀ v : E n,
      a ^ 2 * ‖v‖ ^ 2 ≤ g.inner (e.symm z) (inverseChartDifferential e z v) (inverseChartDifferential e z v) ∧
      g.inner (e.symm z) (inverseChartDifferential e z v) (inverseChartDifferential e z v) ≤ B ^ 2 * ‖v‖ ^ 2 := by
  let Q := fun p : E n × E n => g.inner (e.symm p.1)
    (inverseChartDifferential e p.1 p.2) (inverseChartDifferential e p.1 p.2)
  let L := K ×ˢ sphere (0 : E n) 1
  have hL : IsCompact L := hK.prod (isCompact_sphere _ _)
  have hcont : ContinuousOn Q L := (continuousOn_native_metric_diagonal g e he).mono
    (fun _ h => ⟨hKe h.1, mem_univ _⟩)
  have hpos (p : E n × E n) (hp : p ∈ L) : 0 < Q p := by
    have hv : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
    have hne : p.2 ≠ 0 := fun h => by simp [h] at hv
    apply g.pos
    intro hzero
    exact hne ((inverseChartDifferential_injective e he p.1 (hKe hp.1))
      (hzero.trans (map_zero _).symm))
  obtain ⟨d, hd, hmin⟩ := hL.exists_forall_le' (f := Q) hcont hpos
  obtain ⟨C, hmax⟩ := hL.bddAbove_image hcont
  have hc : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Real.sqrt (max 1 C), Real.sqrt_pos.2 hc, Real.sqrt d, Real.sqrt_pos.2 hd, ?_⟩
  intro z hz v
  rw [Real.sq_sqrt hd.le, Real.sq_sqrt hc.le]
  change d * ‖v‖ ^ 2 ≤ Q (z,v) ∧ Q (z,v) ≤ max 1 C * ‖v‖ ^ 2
  by_cases hv : v = 0
  · simp [hv, Q]
  let u := ‖v‖⁻¹ • v
  have hn := norm_pos_iff.mpr hv
  have hunit : ‖u‖ = 1 := by
    rw [show u = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have hu : (z, u) ∈ L := ⟨hz, mem_sphere_zero_iff_norm.mpr hunit⟩
  have hrestore : ‖v‖ • u = v := by simp only [u, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hrec : Q (z,v) = ‖v‖ ^ 2 * Q (z,u) := calc
    Q (z,v) = Q (z,‖v‖ • u) := by rw [hrestore]
    _ = ‖v‖ ^ 2 * Q (z,u) := by simp [Q, map_smul, smul_eq_mul]; ring
  rw [hrec]
  constructor
  · simpa only [mul_comm d] using mul_le_mul_of_nonneg_left (hmin _ hu) (sq_nonneg ‖v‖)
  · have hupper : Q (z,u) ≤ max 1 C := (hmax ⟨(z,u), hu, rfl⟩).trans (le_max_right _ _)
    simpa only [mul_comm (max 1 C)] using mul_le_mul_of_nonneg_left hupper (sq_nonneg ‖v‖)

/-- On a fixed finite family the same positive upper and lower constants
serve every block, before any later native charts or maps are selected. -/
theorem exists_finite_native_metric_bounds {ι : Type*} [Finite ι]
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (TangentSpace 𝓘(ℝ, E n) : M → Type _))
    (e : ι → OpenPartialHomeomorph M (E n))
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M)
    (K : ι → Set (E n)) (hK : ∀ i, IsCompact (K i)) (hKe : ∀ i, K i ⊆ (e i).target) :
    ∃ B > (0 : ℝ), ∃ a > (0 : ℝ), ∀ i, ∀ z ∈ K i, ∀ v : E n,
      let D := inverseChartDifferential (e i) z
      a ^ 2 * ‖v‖ ^ 2 ≤ g.inner ((e i).symm z) (D v) (D v) ∧
        g.inner ((e i).symm z) (D v) (D v) ≤ B ^ 2 * ‖v‖ ^ 2 := by
  classical
  choose B hB a ha hbound using fun i => exists_native_metric_bounds g (e i) (he i) (K i) (hK i) (hKe i)
  obtain ⟨d, hd, hmin⟩ := (Set.finite_range a).isCompact.exists_forall_le' (f := id)
    (a := (0 : ℝ)) continuousOn_id (by rintro _ ⟨i, rfl⟩; exact ha i)
  obtain ⟨C, hmax⟩ := (Set.finite_range B).bddAbove
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), d, hd, ?_⟩
  intro i z hz v
  have hlo : d ^ 2 ≤ a i ^ 2 := pow_le_pow_left₀ hd.le (hmin _ ⟨i,rfl⟩) _
  have hhi : B i ^ 2 ≤ (max 1 C) ^ 2 := pow_le_pow_left₀ (hB i).le
    ((hmax ⟨i,rfl⟩).trans (le_max_right _ _)) _
  exact ⟨(mul_le_mul_of_nonneg_right hlo (sq_nonneg _)).trans (hbound i z hz v).1,
    (hbound i z hz v).2.trans (mul_le_mul_of_nonneg_right hhi (sq_nonneg _))⟩

#print axioms inverseChartDifferential_injective
#print axioms continuousOn_native_metric_diagonal
#print axioms exists_native_metric_bounds
#print axioms exists_finite_native_metric_bounds

end CriticalEmbedding.Installation
