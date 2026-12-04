import CriticalEmbedding.Foundations.Phase1.StressMetric
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Riesz maps for a given metric on any finite-dimensional smooth bundle

The source bundle may be a material pullback or an already constructed kernel
bundle. Its original norm and topology are kept. In particular, its chosen
model need not have a Hilbert norm: the given bilinear form, rather than that
model norm, supplies the Riesz map. This supports the marked base of TeX 35
and the single metric/dual metric convention at TeX 2514.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff

namespace CriticalEmbedding.Phase1

variable {EB HB B S : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {F : B → Type*} [∀ x, NormedAddCommGroup (F x)] [∀ x, NormedSpace ℝ (F x)]
  [TopologicalSpace (TotalSpace S F)] [FiberBundle S F] [VectorBundle ℝ S F]
  (g : ContMDiffRiemannianMetric IB ∞ S F)

include S in
private theorem metricBundleFiberFinite (x : B) : FiniteDimensional ℝ (F x) := by
  let e := (trivializationAt S F x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt S F x)
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

/-- Positivity of the actual given metric makes its flat map injective. -/
theorem bundleMetric_inner_injective (x : B) : Function.Injective (g.inner x) := by
  apply (injective_iff_map_eq_zero (g.inner x)).mpr
  intro v hv
  by_contra hn
  have hz : g.inner x v v = 0 := congrArg (fun l : StrongDual ℝ (F x) => l v) hv
  exact (ne_of_gt (g.pos x v hn)) hz

/-- The actual Riesz identification for the original finite-dimensional
fiber topology. The model's original norm is not changed. -/
def bundleMetricFlat (x : B) : F x ≃L[ℝ] StrongDual ℝ (F x) := by
  letI : FiniteDimensional ℝ (F x) := metricBundleFiberFinite (S := S) x
  have he : Module.finrank ℝ (F x) = Module.finrank ℝ (StrongDual ℝ (F x)) := by
    calc
      _ = Module.finrank ℝ (Module.Dual ℝ (F x)) := Subspace.dual_finrank_eq.symm
      _ = _ := (LinearMap.toContinuousLinearMap :
        Module.Dual ℝ (F x) ≃ₗ[ℝ] StrongDual ℝ (F x)).finrank_eq
  exact ((g.inner x).toLinearMap.linearEquivOfInjective
    (bundleMetric_inner_injective g x) he).toContinuousLinearEquiv

@[simp] theorem bundleMetricFlat_apply (x : B) (v w : F x) :
    bundleMetricFlat g x v w = g.inner x v w := rfl

theorem bundleMetricFlat_toContinuousLinearMap (x : B) :
    (bundleMetricFlat g x).toContinuousLinearMap = g.inner x := by
  ext v w
  rfl

/-- Smoothness of the complete flat Hom section is supplied by the actual
metric's smoothness field, without an additional regularity assumption. -/
theorem contMDiff_bundleMetricFlat :
    ContMDiff IB (IB.prod 𝓘(ℝ, S →L[ℝ] StrongDual ℝ S)) ∞
      (fun x => TotalSpace.mk' (S →L[ℝ] StrongDual ℝ S)
        x (bundleMetricFlat g x).toContinuousLinearMap) := by
  simpa only [bundleMetricFlat_toContinuousLinearMap] using g.contMDiff

/-- The inverse Riesz map is smooth in the genuine reversed Hom bundle. -/
theorem contMDiff_bundleMetricSharp :
    ContMDiff IB (IB.prod 𝓘(ℝ, StrongDual ℝ S →L[ℝ] S)) ∞
      (fun x => TotalSpace.mk' (StrongDual ℝ S →L[ℝ] S)
        x (bundleMetricFlat g x).symm.toContinuousLinearMap) :=
  contMDiff_bundle_inverse (bundleMetricFlat g) (contMDiff_bundleMetricFlat g)

end CriticalEmbedding.Phase1
