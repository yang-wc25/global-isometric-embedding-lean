import CriticalEmbedding.Foundations.Phase1.BundleMetricFlat
import CriticalEmbedding.Foundations.Phase1.BundleHomOperations

/-!
# Smooth metric retraction onto an actual smooth subbundle

Using the ambient and restricted Riesz maps, the retraction is
sharp_K composed with inclusion-transpose composed with flat_V. The ambient
projection is inclusion composed with that retraction. All fibers retain
their original norms and topologies; the models need no Hilbert norm.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff

namespace CriticalEmbedding.Phase1

variable {EB HB M S J : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace M] [ChartedSpace HB M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  (K : (x : M) → Submodule ℝ (V x))
  [TopologicalSpace (TotalSpace J (fun x => K x))] [FiberBundle J (fun x => K x)]
  [VectorBundle ℝ J (fun x => K x)]
  (g : ContMDiffRiemannianMetric IB ∞ S V)
  (h : ContMDiffRiemannianMetric IB ∞ J (fun x => K x))

/-- The metric adjoint of the actual subtype inclusion. -/
def submoduleMetricRetraction (x : M) : V x →L[ℝ] K x :=
  (bundleMetricFlat h x).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.precomp ℝ (K x).subtypeL).comp
      (bundleMetricFlat g x).toContinuousLinearMap)

/-- The ambient endomorphism obtained from that actual retraction. -/
def submoduleMetricProjection (x : M) : V x →L[ℝ] V x :=
  (K x).subtypeL.comp (submoduleMetricRetraction K g h x)

/-- Exact adjoint pairing between the two given metrics. -/
theorem submoduleMetricRetraction_pair (x : M) (v : V x) (q : K x) :
    h.inner x (submoduleMetricRetraction K g h x v) q = g.inner x v (q : V x) := by
  change bundleMetricFlat h x
    ((bundleMetricFlat h x).symm
      ((ContinuousLinearMap.precomp ℝ (K x).subtypeL) (bundleMetricFlat g x v))) q = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- If the second metric is the literal restriction, the adjoint is a retraction. -/
theorem submoduleMetricRetraction_comp_subtype
    (hres : ∀ x (q r : K x), h.inner x q r = g.inner x (q : V x) (r : V x)) (x : M) :
    (submoduleMetricRetraction K g h x).comp (K x).subtypeL =
      ContinuousLinearMap.id ℝ (K x) := by
  apply ContinuousLinearMap.ext
  intro q
  apply (bundleMetricFlat h x).injective
  apply ContinuousLinearMap.ext
  intro r
  exact (submoduleMetricRetraction_pair K g h x (q : V x) r).trans (hres x q r).symm

theorem submoduleMetricProjection_mem (x : M) (v : V x) :
    submoduleMetricProjection K g h x v ∈ K x :=
  (submoduleMetricRetraction K g h x v).property

theorem submoduleMetricProjection_of_mem
    (hres : ∀ x (q r : K x), h.inner x q r = g.inner x (q : V x) (r : V x))
    (x : M) (v : V x) (hv : v ∈ K x) : submoduleMetricProjection K g h x v = v := by
  have he := congrArg (fun A : K x →L[ℝ] K x => A (⟨v, hv⟩ : K x))
    (submoduleMetricRetraction_comp_subtype K g h hres x)
  exact congrArg Subtype.val he

theorem submoduleMetricProjection_idem
    (hres : ∀ x (q r : K x), h.inner x q r = g.inner x (q : V x) (r : V x)) (x : M) :
    (submoduleMetricProjection K g h x).comp (submoduleMetricProjection K g h x) =
      submoduleMetricProjection K g h x := by
  ext v
  exact submoduleMetricProjection_of_mem K g h hres x _
    (submoduleMetricProjection_mem K g h x v)

theorem submoduleMetricProjection_orthogonal
    (hres : ∀ x (q r : K x), h.inner x q r = g.inner x (q : V x) (r : V x))
    (x : M) (v : V x) (q : K x) :
    g.inner x (v - submoduleMetricProjection K g h x v) (q : V x) = 0 := by
  rw [map_sub, ContinuousLinearMap.sub_apply]
  change g.inner x v (q : V x) -
    g.inner x (submoduleMetricRetraction K g h x v : V x) (q : V x) = 0
  rw [← hres, submoduleMetricRetraction_pair, sub_self]

theorem submoduleMetricProjection_selfAdjoint
    (hres : ∀ x (q r : K x), h.inner x q r = g.inner x (q : V x) (r : V x))
    (x : M) (v w : V x) :
    g.inner x (submoduleMetricProjection K g h x v) w =
      g.inner x v (submoduleMetricProjection K g h x w) := by
  let R := submoduleMetricRetraction K g h x
  calc
    _ = g.inner x w (R v : V x) := g.symm x _ _
    _ = h.inner x (R w) (R v) := (submoduleMetricRetraction_pair K g h x w (R v)).symm
    _ = h.inner x (R v) (R w) := h.symm x _ _
    _ = _ := submoduleMetricRetraction_pair K g h x v (R w)

variable [ContMDiffVectorBundle ∞ S V IB]
  [ContMDiffVectorBundle ∞ J (fun x => K x) IB]

/-- Smoothness is derived from the actual inclusion and both actual Riesz
maps, without assuming smoothness of the retraction or projection. -/
theorem contMDiff_submoduleMetricRetraction
    (hsub : ContMDiff IB (IB.prod 𝓘(ℝ, J →L[ℝ] S)) ∞
      (fun x => TotalSpace.mk' (J →L[ℝ] S) x (K x).subtypeL)) :
    ContMDiff IB (IB.prod 𝓘(ℝ, S →L[ℝ] J)) ∞
      (fun x => TotalSpace.mk' (S →L[ℝ] J) x (submoduleMetricRetraction K g h x)) := by
  have ht := contMDiff_bundle_transpose (I := IB) (S := J) (T := S)
    (fun x => (K x).subtypeL) hsub
  have hc := contMDiff_bundle_comp (I := IB) (S := S) (T := StrongDual ℝ S)
    (U := StrongDual ℝ J) (fun x => (bundleMetricFlat g x).toContinuousLinearMap)
    (fun x => ContinuousLinearMap.precomp ℝ (K x).subtypeL) (contMDiff_bundleMetricFlat g) ht
  exact contMDiff_bundle_comp (I := IB) (S := S) (T := StrongDual ℝ J) (U := J)
    (fun x => (ContinuousLinearMap.precomp ℝ (K x).subtypeL).comp
      (bundleMetricFlat g x).toContinuousLinearMap)
    (fun x => (bundleMetricFlat h x).symm.toContinuousLinearMap) hc (contMDiff_bundleMetricSharp h)

theorem contMDiff_submoduleMetricProjection
    (hsub : ContMDiff IB (IB.prod 𝓘(ℝ, J →L[ℝ] S)) ∞
      (fun x => TotalSpace.mk' (J →L[ℝ] S) x (K x).subtypeL)) :
    ContMDiff IB (IB.prod 𝓘(ℝ, S →L[ℝ] S)) ∞
      (fun x => TotalSpace.mk' (S →L[ℝ] S) x (submoduleMetricProjection K g h x)) :=
  contMDiff_bundle_comp (I := IB) (S := S) (T := J) (U := S)
    (submoduleMetricRetraction K g h) (fun x => (K x).subtypeL)
    (contMDiff_submoduleMetricRetraction K g h hsub) hsub

end CriticalEmbedding.Phase1
