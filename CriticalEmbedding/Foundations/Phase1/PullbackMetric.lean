import CriticalEmbedding.Foundations.Phase1.BundleSmooth
import Mathlib.Geometry.Manifold.VectorBundle.Pullback

/-!
# The same smooth fiber metric on a parameter pullback

The marked base in TeX 35 and 2514 is a parameter extension of the material
manifold. Its stresses belong to the pullback of the material stress bundle,
not to the symmetric square of the larger base's tangent bundle. This general
construction preserves the original fibers, their topologies, and the given
bilinear form while proving smoothness in the actual pullback bundle charts.
-/

noncomputable section
open Bundle Manifold Set Filter
open scoped ContDiff Topology

namespace CriticalEmbedding.Phase1

variable {EB HB B EX HX X V : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : B → Type*} [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [∀ x, TopologicalSpace (F x)] [TopologicalSpace (TotalSpace V F)]
  [∀ x, IsTopologicalAddGroup (F x)] [∀ x, ContinuousSMul ℝ (F x)]
  [FiberBundle V F] [VectorBundle ℝ V F] [ContMDiffVectorBundle ∞ V F IB]

private local instance pullbackMetricGroup (f : X → B) (x : X) :
    AddCommGroup ((f *ᵖ F) x) := inferInstanceAs (AddCommGroup (F (f x)))

private local instance pullbackMetricModule (f : X → B) (x : X) :
    Module ℝ ((f *ᵖ F) x) := inferInstanceAs (Module ℝ (F (f x)))

private local instance pullbackMetricTopologicalAddGroup (f : X → B) (x : X) :
    IsTopologicalAddGroup ((f *ᵖ F) x) := inferInstanceAs (IsTopologicalAddGroup (F (f x)))

private local instance pullbackMetricContinuousSMul (f : X → B) (x : X) :
    ContinuousSMul ℝ ((f *ᵖ F) x) := inferInstanceAs (ContinuousSMul ℝ (F (f x)))

/-- Pull back an independently given smooth metric without changing any of
its fiberwise values or the topologies of the fibers. -/
def pullbackRiemannianMetric
    (g : ContMDiffRiemannianMetric IB ∞ V F) (f : ContMDiffMap IX IB X B ∞) :
    ContMDiffRiemannianMetric IX ∞ V ((f : X → B) *ᵖ F) := by
  refine {
    inner := fun x => g.inner (f x)
    symm := fun x => g.symm (f x)
    pos := fun x => g.pos (f x)
    isVonNBounded := fun x => g.isVonNBounded (f x)
    contMDiff := ?_ }
  intro x₀
  apply contMDiffAt_bilinear_bundle_of_chart_evaluations
    (F := (f : X → B) *ᵖ F) (fun x => g.inner (f x)) x₀
  intro v w
  let e := trivializationAt V F (f x₀)
  have he : f x₀ ∈ e.baseSet := mem_baseSet_trivializationAt V F (f x₀)
  have hv := contMDiffAt_inverse_frame_vector (IB := IB) (k := ∞) e he v
  have hw := contMDiffAt_inverse_frame_vector (IB := IB) (k := ∞) e he w
  have hg : ContMDiffAt IB (IB.prod 𝓘(ℝ, ℝ)) ∞
      (fun y => TotalSpace.mk' ℝ (E := fun _ : B => ℝ) y
        (g.inner y (e.symmL ℝ y v) (e.symmL ℝ y w))) (f x₀) :=
    ContMDiffAt.clm_bundle_apply₂ (F₁ := V) (F₂ := V) (g.contMDiff (f x₀)) hv hw
  have hs := ((contMDiffAt_totalSpace.mp hg).2).comp x₀ (f.contMDiff x₀)
  apply hs.congr_of_eventuallyEq
  filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds he)] with x hx
  change g.inner (f x) ((e.pullback f).symm x v) ((e.pullback f).symm x w) =
    g.inner (f x) (e.symmL ℝ (f x) v) (e.symmL ℝ (f x) w)
  rw [e.symmL_apply hx, e.symmL_apply hx]
  have hp (u : V) : (e.pullback f).symm x u = e.symm (f x) u := by
    rw [(e.pullback f).symm_apply (show x ∈ (e.pullback f).baseSet from hx)]
    rfl
  rw [hp v, hp w]

@[simp] theorem pullbackRiemannianMetric_inner
    (g : ContMDiffRiemannianMetric IB ∞ V F) (f : ContMDiffMap IX IB X B ∞)
    (x : X) (v w : F (f x)) :
    (pullbackRiemannianMetric g f).inner x v w = g.inner (f x) v w := rfl

end CriticalEmbedding.Phase1
