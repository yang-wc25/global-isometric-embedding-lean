import CriticalEmbedding.Foundations.Phase1.ConstantRankProjection

/-!
# Derivative of the actual metric projection at constant rank

The right inverse is taken on the actual row range, then extended by its
fixed ambient orthogonal projection. The derivative identity concerns a
vector in the actual kernel at the marked point. No ambient surjectivity,
fixed metric, global frame, or identification with frame readings is used.
-/

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace CriticalEmbedding.Phase1

variable {S W : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The weighted inverse on the actual row range, extended to the ambient
target by projection onto that range. -/
def rangeMetricRightInverse (H : S ≃L[ℝ] StrongDual ℝ S) (B : S →L[ℝ] W) : W →L[ℝ] S :=
  (metricRowRightInverse H (centerRangeRow B B)).comp B.range.orthogonalProjectionOnto

theorem rangeMetricProjection_splitting (H : S ≃L[ℝ] StrongDual ℝ S)
    (hp : ∀ v : S, v ≠ 0 → 0 < H v v) (B : S →L[ℝ] W) :
    rangeMetricProjection H B =
      ContinuousLinearMap.id ℝ S - (rangeMetricRightInverse H B).comp B := by
  rw [rangeMetricProjection_eq_of_kernel H hp B (centerRangeRow B B)
    (centerRangeRow_surjective B) (centerRangeRow_ker B).symm]
  ext v
  rfl

/-- It is an actual right inverse on the range, which can be smaller than W. -/
theorem rangeMetricRightInverse_on_range (H : S ≃L[ℝ] StrongDual ℝ S)
    (hp : ∀ v : S, v ≠ 0 → 0 < H v v) (B : S →L[ℝ] W)
    (w : W) (hw : w ∈ B.range) : B (rangeMetricRightInverse H B w) = w := by
  let y : B.range := ⟨w, hw⟩
  have h := metricRowRightInverse_rightInverse H hp (centerRangeRow B B)
    (centerRangeRow_surjective B) y
  have hz : B.range.orthogonalProjectionOnto w = y :=
    B.range.orthogonalProjectionOnto_mem_subspace_eq_self y
  have hv (v : S) :
      (B.range.orthogonalProjectionOnto (B v) : W) = B v := by
    exact congrArg Subtype.val
      (B.range.orthogonalProjectionOnto_mem_subspace_eq_self
        (⟨B v, ⟨v, rfl⟩⟩ : B.range))
  have h' := congrArg Subtype.val h
  change (B.range.orthogonalProjectionOnto
    (B (metricRowRightInverse H (centerRangeRow B B) y)) : W) = w at h'
  rw [hv] at h'
  change B (metricRowRightInverse H (centerRangeRow B B)
    (B.range.orthogonalProjectionOnto w)) = w
  rw [hz]
  exact h'

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- TeX 1939 with a constant-rank ambient row. The metric varies smoothly
with every parameter and the derivative is of the actual projection. -/
theorem fderiv_rangeMetricProjection_apply_of_mem
    (H : X → S ≃L[ℝ] StrongDual ℝ S) (B : X → S →L[ℝ] W)
    {O : Set X} (hO : IsOpen O)
    (hH : ContDiffOn ℝ ∞ (fun x => (H x).toContinuousLinearMap) O)
    (hB : ContDiffOn ℝ ∞ B O)
    (hp : ∀ x ∈ O, ∀ v : S, v ≠ 0 → 0 < H x v v)
    (hrank : ∀ x ∈ O, ∀ y ∈ O,
      Module.finrank ℝ (B x).range = Module.finrank ℝ (B y).range)
    {x : X} (hx : x ∈ O) (k : X) (q : S) (hq : q ∈ (B x).ker) :
    fderiv ℝ (fun y => rangeMetricProjection (H y) (B y)) x k q =
      -rangeMetricRightInverse (H x) (B x) (fderiv ℝ B x k q) := by
  let P := fun y => rangeMetricProjection (H y) (B y)
  have hP : ContDiffOn ℝ ∞ P O :=
    (contMDiffOn_rangeMetricProjection H B hO hH.contMDiffOn hB.contMDiffOn hp hrank).contDiffOn
  have hdP : DifferentiableAt ℝ P x :=
    (hP.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hdB : DifferentiableAt ℝ B x :=
    (hB.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  refine fderiv_projection_apply_of_local_splitting P B (rangeMetricRightInverse (H x) (B x))
    hdP hdB ?_ ?_ (rangeMetricProjection_splitting (H x) (hp x hx) (B x)) k q hq
  · filter_upwards [hO.mem_nhds hx] with y hy
    ext v
    exact rangeMetricProjection_of_mem (H y) (B y) (P y v)
      (rangeMetricProjection_mem (H y) (hp y hy) (B y) v)
  · filter_upwards [hO.mem_nhds hx] with y hy
    ext v
    exact rangeMetricProjection_mem (H y) (hp y hy) (B y) v

/-- At constant rank, the row derivative on a kernel vector lands in the
actual row range. This justifies the range inverse in the preceding formula. -/
theorem fderiv_row_apply_kernel_mem_range
    (H : X → S ≃L[ℝ] StrongDual ℝ S) (B : X → S →L[ℝ] W)
    {O : Set X} (hO : IsOpen O)
    (hH : ContDiffOn ℝ ∞ (fun x => (H x).toContinuousLinearMap) O)
    (hB : ContDiffOn ℝ ∞ B O)
    (hp : ∀ x ∈ O, ∀ v : S, v ≠ 0 → 0 < H x v v)
    (hrank : ∀ x ∈ O, ∀ y ∈ O,
      Module.finrank ℝ (B x).range = Module.finrank ℝ (B y).range)
    {x : X} (hx : x ∈ O) (k : X) (q : S) (hq : q ∈ (B x).ker) :
    fderiv ℝ B x k q ∈ (B x).range := by
  let Q : X → S := fun y => rangeMetricProjection (H y) (B y) q
  have hP := (contMDiffOn_rangeMetricProjection H B hO hH.contMDiffOn
    hB.contMDiffOn hp hrank).contDiffOn
  have hdQ : DifferentiableAt ℝ Q x :=
    ((hP.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const q)
  have hdB : DifferentiableAt ℝ B x :=
    (hB.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hzero : (fun y => B y (Q y)) =ᶠ[𝓝 x] fun _ => (0 : W) := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact rangeMetricProjection_mem (H y) (hp y hy) (B y) q
  have he := congrArg (fun A : X →L[ℝ] W => A k) (fderiv_clm_apply hdB hdQ)
  change fderiv ℝ (fun y => B y (Q y)) x k =
    B x (fderiv ℝ Q x k) + fderiv ℝ B x k (Q x) at he
  rw [hzero.fderiv_eq, fderiv_const_apply, zero_apply,
    show Q x = q from rangeMetricProjection_of_mem (H x) (B x) q hq] at he
  refine ⟨-(fderiv ℝ Q x k), ?_⟩
  rw [map_neg]
  exact (neg_eq_iff_add_eq_zero).mpr he.symm

end CriticalEmbedding.Phase1
