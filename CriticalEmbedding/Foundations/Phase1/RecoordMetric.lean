import CriticalEmbedding.Foundations.Phase1.ModelTransport
import CriticalEmbedding.Foundations.Phase1.KernelMetric

/-!
# Keeping the prescribed fiber metric under a change of bundle model

A chart vector in the new model is the inverse image of its old coordinates
under the model equivalence. Testing the given metric on these vectors proves
smoothness in the new charts, with the original fiber topology and bilinear
form.
-/

noncomputable section
open Bundle Manifold Set Topology
open scoped ContDiff

namespace CriticalEmbedding.Phase1

section Transport

variable {EB HB M : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [TopologicalSpace M] [ChartedSpace HB M]
  (I : ModelWithCorners ℝ EB HB)
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  (a : VectorPrebundle ℝ F V) (t : F ≃L[ℝ] G) {k : ℕ∞ω} [a.IsContMDiff I k]

/-- The same prescribed metric on the same fibers, expressed in the atlas
obtained by postcomposing the original charts with a model equivalence. -/
def recoordRiemannianMetric :
    letI := a.totalSpaceTopology
    letI := a.toFiberBundle
    letI := a.toVectorBundle
    letI := (recoordVectorPrebundle a t).totalSpaceTopology
    letI := (recoordVectorPrebundle a t).toFiberBundle
    letI := (recoordVectorPrebundle a t).toVectorBundle
    ContMDiffRiemannianMetric I k F V → ContMDiffRiemannianMetric I k G V := by
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  letI := a.toVectorBundle
  letI := a.contMDiffVectorBundle (n := k) I
  letI := (recoordVectorPrebundle a t).totalSpaceTopology
  letI := (recoordVectorPrebundle a t).toFiberBundle
  letI := (recoordVectorPrebundle a t).toVectorBundle
  intro g
  refine {
    inner := g.inner
    symm := g.symm
    pos := g.pos
    isVonNBounded := g.isVonNBounded
    contMDiff := ?_ }
  intro i
  apply contMDiffAt_bilinear_bundle_of_chart_evaluations (V := G) (F := V) g.inner i
  intro v w
  let e := trivializationAt F V i
  let d := trivializationAt G V i
  have hi : i ∈ e.baseSet := mem_baseSet_trivializationAt F V i
  have hv := contMDiffAt_inverse_frame_vector (IB := I) (k := k) e hi (t.symm v)
  have hw := contMDiffAt_inverse_frame_vector (IB := I) (k := k) e hi (t.symm w)
  have hg : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) k
      (fun x ↦ TotalSpace.mk' ℝ (E := fun _ : M ↦ ℝ) x
        (g.inner x (e.symmL ℝ x (t.symm v)) (e.symmL ℝ x (t.symm w)))) i :=
    ContMDiffAt.clm_bundle_apply₂ (F₁ := F) (F₂ := F) (g.contMDiff i) hv hw
  apply (contMDiffAt_totalSpace.mp hg).2.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hi] with x hx
  have h (u : G) : d.symm x u = e.symmL ℝ x (t.symm u) := by
    rw [e.symmL_apply hx]
    exact recoordPretrivialization_symm t (a.pretrivializationAt i) hx u
  change g.inner x (d.symm x v) (d.symm x w) =
    g.inner x (e.symmL ℝ x (t.symm v)) (e.symmL ℝ x (t.symm w))
  rw [h v, h w]

/-- Transport leaves the bilinear form itself equal as a continuous linear
map on each pair of actual fiber vectors. -/
@[simp] theorem recoordRiemannianMetric_inner (x : M) :
    letI := a.totalSpaceTopology
    letI := a.toFiberBundle
    letI := a.toVectorBundle
    letI := (recoordVectorPrebundle a t).totalSpaceTopology
    letI := (recoordVectorPrebundle a t).toFiberBundle
    letI := (recoordVectorPrebundle a t).toVectorBundle
    ∀ g : ContMDiffRiemannianMetric I k F V,
      (recoordRiemannianMetric I a t g).inner x = g.inner x := by
  intro g
  rfl

end Transport

end CriticalEmbedding.Phase1
