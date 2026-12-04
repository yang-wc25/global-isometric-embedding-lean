import CriticalEmbedding.Foundations.Phase1.StressMetric
import CriticalEmbedding.Foundations.Phase1.BundleSmooth

/-!
# A smooth metric on the actual stress bundle

This module tests the scalar product on the actual inverse stress charts and
then reconstructs smoothness in the bundle of bilinear forms.  The tangent
metric is independently supplied data.  No tangent frame is chosen globally.
The source is TeX 25, 29--35 and 2514 of the fixed paper.
-/

noncomputable section

open Bundle Manifold Set Filter
open scoped ContDiff TensorProduct Topology
open GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms

namespace CriticalEmbedding.Phase1

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance geometryRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance geometrySquareNormed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

section Stress

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance stressGeometryNormed (x : M) :
    NormedAddCommGroup ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance stressGeometrySpace (x : M) :
    NormedSpace ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance stressGeometryFinite (x : M) :
    FiniteDimensional ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E))

private local instance stressGeometrySmooth : (stressBundleCore I M).IsContMDiff I ∞ :=
  stressBundleCore_isContMDiff I M

/-- The inverse stress chart acts on both slots by the actual inverse tangent
chart.  This records the chart identification used to prove metric smoothness. -/
theorem stressBundleCore_trivializationAt_symmL_product (x₀ x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (v w : E) :
    (trivializationAt (SymmetricSquare E) (stressBundleCore I M).Fiber x₀).symmL ℝ x
      (symmetricSquareProduct E v w) =
    (stressFiberEquiv I M x).symm (symmetricSquareProduct (TangentSpace I x)
      ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v)
      ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x w)) := by
  rw [(stressBundleCore I M).trivializationAt_symmL hx,
    TangentBundle.symmL_trivializationAt_eq_core hx]
  exact symmetricSquareMapL_product ((tangentBundleCore I M).coordChange
    (achart H x₀) (achart H x) x) v w

variable (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- All coordinate coefficients of the actual stress form are smooth.  The
proof expands arbitrary quotient tensors, rather than postulating a frame. -/
theorem contMDiff_stressMetricCLM :
    ContMDiff I (I.prod 𝓘(ℝ, SymmetricSquare E →L[ℝ] SymmetricSquare E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (SymmetricSquare E →L[ℝ] SymmetricSquare E →L[ℝ] ℝ)
        x (stressMetricCLM g x)) := by
  intro x₀
  let e := trivializationAt (SymmetricSquare E) (stressBundleCore I M).Fiber x₀
  let t := trivializationAt E (TangentSpace I : M → Type _) x₀
  have ht : x₀ ∈ t.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hprod (u v w z : E) : ContMDiffAt I 𝓘(ℝ) ∞
      (fun x => stressMetricCLM g x (e.symmL ℝ x (symmetricSquareProduct E u v))
        (e.symmL ℝ x (symmetricSquareProduct E w z))) x₀ := by
    have hs (v : E) : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun x => TotalSpace.mk' E x (t.symmL ℝ x v)) t.baseSet :=
      fun x hx => (contMDiffAt_inverse_frame_vector t hx v).contMDiffWithinAt
    have h := (contMDiffOn_stressMetricForm_product g _ _ _ _
      (hs u) (hs v) (hs w) (hs z) x₀ ht).contMDiffAt (t.open_baseSet.mem_nhds ht)
    apply h.congr_of_eventuallyEq
    filter_upwards [t.open_baseSet.mem_nhds ht] with x hx
    simp only [stressMetricCLM_apply, e, stressBundleCore_trivializationAt_symmL_product x₀ x hx]
    rfl
  have hall (q r : SymmetricSquare E) : ContMDiffAt I 𝓘(ℝ) ∞
      (fun x => stressMetricCLM g x (e.symmL ℝ x q) (e.symmL ℝ x r)) x₀ := by
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
      induction a using TensorProduct.inductionOn with
      | tmul u v =>
        induction r using Submodule.Quotient.induction_on with
        | _ b =>
          induction b using TensorProduct.inductionOn with
          | tmul w z => exact hprod u v w z
          | add a b ha hb =>
            change ContMDiffAt I 𝓘(ℝ) ∞ (fun x => stressMetricCLM g x
              (e.symmL ℝ x (symmetricSquareProduct E u v))
              (e.symmL ℝ x (symmetricSquareQuotient E (a + b)))) x₀
            apply (ha.add hb).congr_of_eventuallyEq
            exact Filter.Eventually.of_forall fun x => by
              simp only [symmetricSquareProduct_apply, symmetricSquareQuotient,
                Submodule.mkQ_apply, Pi.add_apply, map_add, add_apply]
      | add a b ha hb =>
        change ContMDiffAt I 𝓘(ℝ) ∞ (fun x => stressMetricCLM g x
          (e.symmL ℝ x (symmetricSquareQuotient E (a + b))) (e.symmL ℝ x r)) x₀
        apply (ha.add hb).congr_of_eventuallyEq
        exact Filter.Eventually.of_forall fun x => by
          simp only [symmetricSquareQuotient, Submodule.mkQ_apply, Pi.add_apply,
            map_add, add_apply]
  apply contMDiffAt_bilinear_bundle_of_chart_evaluations (stressMetricCLM g) x₀
  intro q r
  apply (hall q r).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt (SymmetricSquare E) (stressBundleCore I M).Fiber x₀)] with x hx
  simp only [e.symmL_apply hx]
  rfl

/-- A genuine smooth metric on `Sym² TM`, induced by the independently given
metric `g` and compatible with the existing stress bundle topology. -/
def stressRiemannianMetric :
    ContMDiffRiemannianMetric I ∞ (SymmetricSquare E) (stressBundleCore I M).Fiber where
  inner := stressMetricCLM g
  symm := stressMetricForm_symm g
  pos := stressMetricForm_pos g
  isVonNBounded := stressMetricForm_isVonNBounded g
  contMDiff := contMDiff_stressMetricCLM g

@[simp] theorem stressRiemannianMetric_inner (x : M)
    (q r : (stressBundleCore I M).Fiber x) :
    (stressRiemannianMetric g).inner x q r = stressMetricForm g x q r := rfl

/-- The actual Riesz map is a smooth Hom-bundle section. -/
theorem contMDiff_stressMetricFlat :
    ContMDiff I (I.prod 𝓘(ℝ, SymmetricSquare E →L[ℝ] StrongDual ℝ (SymmetricSquare E))) ∞
      (fun x => TotalSpace.mk' (SymmetricSquare E →L[ℝ] StrongDual ℝ (SymmetricSquare E))
        x (stressMetricFlat g x).toContinuousLinearMap) := by
  simpa only [stressMetricFlat_toContinuousLinearMap] using contMDiff_stressMetricCLM g

/-- Its inverse is smooth in the reverse Hom bundle with the original topologies. -/
theorem contMDiff_stressMetricSharp :
    ContMDiff I (I.prod 𝓘(ℝ, StrongDual ℝ (SymmetricSquare E) →L[ℝ] SymmetricSquare E)) ∞
      (fun x => TotalSpace.mk' (StrongDual ℝ (SymmetricSquare E) →L[ℝ] SymmetricSquare E)
        x (stressMetricFlat g x).symm.toContinuousLinearMap) :=
  contMDiff_bundle_inverse (stressMetricFlat g) (contMDiff_stressMetricFlat g)

end Stress

end CriticalEmbedding.Phase1
