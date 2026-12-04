import CriticalEmbedding.Foundations.Phase1.ManifoldKernel
import CriticalEmbedding.Foundations.Phase1.MetricProjection

/-!
# Metric projections for rows of constant rank

The row may take values in a larger ambient space than its image. Restricting
its codomain to its actual range defines the metric projection pointwise.
Constant rank supplies a fixed center-range compression locally; rank-nullity
proves that this compression has exactly the original kernel. The local Gram
formula therefore proves smoothness of the actual projection without ambient
surjectivity. This is the distinction required at TeX 29--35 and 2523--2527.
-/

noncomputable section
open Set Manifold
open scoped ContDiff

namespace CriticalEmbedding.Phase1

section Fiber

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private theorem row_range_surjective (B : V →L[ℝ] W) :
    Function.Surjective B.rangeRestrict := by
  rintro ⟨w, v, hv⟩
  exact ⟨v, Subtype.ext hv⟩

private theorem row_range_kernel (B : V →L[ℝ] W) : B.rangeRestrict.ker = B.ker := by
  ext v
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

/-- Projection onto the actual kernel, using the metric and the actual row
range. No surjectivity to the displayed ambient target is assumed. -/
def rangeMetricProjection (H : V ≃L[ℝ] StrongDual ℝ V) (B : V →L[ℝ] W) : V →L[ℝ] V :=
  metricKernelProjection H B.rangeRestrict

theorem rangeMetricProjection_mem (H : V ≃L[ℝ] StrongDual ℝ V)
    (hp : ∀ v : V, v ≠ 0 → 0 < H v v) (B : V →L[ℝ] W) (v : V) :
    rangeMetricProjection H B v ∈ B.ker := by
  rw [← row_range_kernel B]
  exact metricKernelProjection_mem H hp B.rangeRestrict (row_range_surjective B) v

theorem rangeMetricProjection_of_mem (H : V ≃L[ℝ] StrongDual ℝ V)
    (B : V →L[ℝ] W) (q : V) (hq : q ∈ B.ker) : rangeMetricProjection H B q = q := by
  apply metricKernelProjection_of_mem
  simpa only [row_range_kernel] using hq

theorem rangeMetricProjection_orthogonal (H : V ≃L[ℝ] StrongDual ℝ V)
    (B : V →L[ℝ] W) (v q : V) (hq : q ∈ B.ker) :
    H (v - rangeMetricProjection H B v) q = 0 := by
  apply metricKernelProjection_orthogonal
  simpa only [row_range_kernel] using hq

/-- A surjective compressed row with exactly the original kernel yields the
same operator, even when its target differs from the original ambient target. -/
theorem rangeMetricProjection_eq_of_kernel {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (H : V ≃L[ℝ] StrongDual ℝ V) (hp : ∀ v : V, v ≠ 0 → 0 < H v v)
    (B : V →L[ℝ] W) (C : V →L[ℝ] Z) (hs : Function.Surjective C)
    (hk : B.ker = C.ker) : rangeMetricProjection H B = metricKernelProjection H C := by
  ext v
  apply metricKernelProjection_unique H hp C hs
  · rw [← hk]
    exact rangeMetricProjection_mem H hp B v
  · intro q hq
    exact rangeMetricProjection_orthogonal H B v q (hk ▸ hq)

end Fiber

section Family

variable {S W X EX HX : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]

/-- Near a point of a constant-rank row family, compression to the center
range is surjective and retains exactly the original kernel. -/
theorem exists_local_centerRangeRow
    (B : X → S →L[ℝ] W) {O : Set X} (hO : IsOpen O)
    (hB : ContMDiffOn IX 𝓘(ℝ, S →L[ℝ] W) ∞ B O)
    {x₀ : X} (hx₀ : x₀ ∈ O)
    (hrank : ∀ x ∈ O, Module.finrank ℝ (B x).range =
      Module.finrank ℝ (B x₀).range) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ O ∧
      ∀ x ∈ U, Function.Surjective (centerRangeRow (B x₀) (B x)) ∧
        (B x).ker = (centerRangeRow (B x₀) (B x)).ker := by
  let C : X → S →L[ℝ] (B x₀).range := fun x => centerRangeRow (B x₀) (B x)
  have hC : ContMDiffOn IX 𝓘(ℝ, S →L[ℝ] (B x₀).range) ∞ C O :=
    contMDiffOn_const.clm_comp hB
  obtain ⟨U, hU, hxU, hUO, A, _, hchart⟩ :=
    exists_local_kernel_chart_over_manifold C hO hC hx₀ (centerRangeRow_surjective (B x₀))
  refine ⟨U, hU, hxU, hUO, ?_⟩
  intro x hx
  obtain ⟨φ, _, _⟩ := hchart x hx
  have hφ : Module.finrank ℝ (C x₀).ker = Module.finrank ℝ (C x).ker :=
    φ.toLinearEquiv.finrank_eq
  have hc₀ : (C x₀).ker = (B x₀).ker := centerRangeRow_ker (B x₀)
  rw [hc₀] at hφ
  have h₀ := (B x₀).toLinearMap.finrank_range_add_finrank_ker
  have hc := (C x).toLinearMap.finrank_range_add_finrank_ker
  have hs : Function.Surjective (C x) := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    omega
  refine ⟨hs, ?_⟩
  have hle : (B x).ker ≤ (C x).ker := by
    intro v hv
    change (B x₀).range.orthogonalProjectionOnto (B x v) = 0
    rw [show B x v = 0 from hv, map_zero]
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hxrank := (B x).toLinearMap.finrank_range_add_finrank_ker
  have hr := hrank x (hUO hx)
  omega

/-- The actual metric projection is smooth for a constant-rank row family
over any smooth parameter manifold. The target may contain unused normal or
ambient directions; the given metric may vary with every parameter. -/
theorem contMDiffOn_rangeMetricProjection
    (H : X → S ≃L[ℝ] StrongDual ℝ S) (B : X → S →L[ℝ] W)
    {O : Set X} (hO : IsOpen O)
    (hH : ContMDiffOn IX 𝓘(ℝ, S →L[ℝ] StrongDual ℝ S) ∞
      (fun x => (H x).toContinuousLinearMap) O)
    (hB : ContMDiffOn IX 𝓘(ℝ, S →L[ℝ] W) ∞ B O)
    (hp : ∀ x ∈ O, ∀ v : S, v ≠ 0 → 0 < H x v v)
    (hrank : ∀ x ∈ O, ∀ y ∈ O,
      Module.finrank ℝ (B x).range = Module.finrank ℝ (B y).range) :
    ContMDiffOn IX 𝓘(ℝ, S →L[ℝ] S) ∞ (fun x => rangeMetricProjection (H x) (B x)) O := by
  intro x hx
  obtain ⟨U, hU, hxU, hUO, hC⟩ := exists_local_centerRangeRow B hO hB hx
    (fun y hy => hrank y hy x hx)
  let C : X → S →L[ℝ] (B x).range := fun y => centerRangeRow (B x) (B y)
  have hCsm : ContMDiffOn IX 𝓘(ℝ, S →L[ℝ] (B x).range) ∞ C U :=
    contMDiffOn_const.clm_comp (hB.mono hUO)
  have hP := contMDiffOn_metricKernelProjection H C (hH.mono hUO) hCsm
    (fun y hy => hp y (hUO hy)) (fun y hy => (hC y hy).1)
  have hactual : ContMDiffOn IX 𝓘(ℝ, S →L[ℝ] S) ∞
      (fun y => rangeMetricProjection (H y) (B y)) U := by
    apply hP.congr
    intro y hy
    exact rangeMetricProjection_eq_of_kernel (H y) (hp y (hUO hy))
      (B y) (C y) (hC y hy).1 (hC y hy).2
  exact (hactual.contMDiffAt (hU.mem_nhds hxU)).contMDiffWithinAt

end Family

end CriticalEmbedding.Phase1
