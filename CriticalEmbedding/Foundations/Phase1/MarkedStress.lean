import CriticalEmbedding.Foundations.Phase1.PullbackMetric
import CriticalEmbedding.Foundations.Phase1.BundleMetricFlat
import CriticalEmbedding.Foundations.Phase1.BundleMetricProjection
import CriticalEmbedding.Foundations.Phase1.StressGeometry

/-!
# Material stresses on the actual marked parameter base

For a smooth material projection f : X -> M, the fiber is the actual stress
fiber at f(x). It is not the symmetric square of the tangent space of X.
The same independently given g supplies its metric and Riesz identification.
The row family in the last theorem may depend on every parameter in X;
it is not required to factor through f. This is the convention of TeX 35
and 2514--2527 for the marked base M times the parameter spaces.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff TensorProduct
open GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms

namespace CriticalEmbedding.Phase1

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance markedRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance markedSquareNormed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

variable {E H M EX HX X : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]

private local instance materialFiberNormed (x : M) :
    NormedAddCommGroup ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance materialFiberSpace (x : M) :
    NormedSpace ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance materialCoreSmooth : (stressBundleCore I M).IsContMDiff I ∞ :=
  stressBundleCore_isContMDiff I M

private local instance markedFiberNormed (f : X → M) (x : X) :
    NormedAddCommGroup ((f *ᵖ (stressBundleCore I M).Fiber) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance markedFiberSpace (f : X → M) (x : X) :
    NormedSpace ℝ ((f *ᵖ (stressBundleCore I M).Fiber) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

variable (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (f : ContMDiffMap IX I X M ∞)

/-- The actual smooth positive metric on the pullback material stress bundle. -/
def materialStressMetric : ContMDiffRiemannianMetric IX ∞ (SymmetricSquare E)
    ((f : X → M) *ᵖ (stressBundleCore I M).Fiber) :=
  pullbackRiemannianMetric (stressRiemannianMetric g) f

@[simp] theorem materialStressMetric_inner (x : X)
    (q r : (stressBundleCore I M).Fiber (f x)) :
    (materialStressMetric g f).inner x q r = stressMetricForm g (f x) q r := rfl

/-- The four metric entries belong to the material tangent space at f(x),
even when X contains additional interval or torus parameters. -/
theorem materialStressMetric_product (x : X) (u v w z : TangentSpace I (f x)) :
    (materialStressMetric g f).inner x
      ((stressFiberEquiv I M (f x)).symm (symmetricSquareProduct _ u v))
      ((stressFiberEquiv I M (f x)).symm (symmetricSquareProduct _ w z)) =
      (1 / 2 : ℝ) * (g.inner (f x) u w * g.inner (f x) v z +
        g.inner (f x) u z * g.inner (f x) v w) :=
  stressMetricForm_product g (f x) u v w z

/-- Riesz identification on the same material stress fibers. -/
def materialStressFlat (x : X) :
    ((f : X → M) *ᵖ (stressBundleCore I M).Fiber) x ≃L[ℝ]
      StrongDual ℝ (((f : X → M) *ᵖ (stressBundleCore I M).Fiber) x) :=
  bundleMetricFlat (materialStressMetric g f) x

theorem materialStressFlat_eq (x : X) :
    materialStressFlat g f x = stressMetricFlat g (f x) := by
  ext q r
  rfl

theorem contMDiff_materialStressFlat :
    ContMDiff IX (IX.prod 𝓘(ℝ, SymmetricSquare E →L[ℝ] StrongDual ℝ (SymmetricSquare E))) ∞
      (fun x => TotalSpace.mk' (SymmetricSquare E →L[ℝ] StrongDual ℝ (SymmetricSquare E))
        x (materialStressFlat g f x).toContinuousLinearMap) :=
  contMDiff_bundleMetricFlat (materialStressMetric g f)

theorem contMDiff_materialStressSharp :
    ContMDiff IX (IX.prod 𝓘(ℝ, StrongDual ℝ (SymmetricSquare E) →L[ℝ] SymmetricSquare E)) ∞
      (fun x => TotalSpace.mk' (StrongDual ℝ (SymmetricSquare E) →L[ℝ] SymmetricSquare E)
        x (materialStressFlat g f x).symm.toContinuousLinearMap) :=
  contMDiff_bundleMetricSharp (materialStressMetric g f)

variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {D : X → Type*} [∀ x, AddCommGroup (D x)] [∀ x, Module ℝ (D x)]
  [∀ x, TopologicalSpace (D x)] [∀ x, IsTopologicalAddGroup (D x)]
  [∀ x, ContinuousSMul ℝ (D x)] [TopologicalSpace (TotalSpace W D)]
  [FiberBundle W D] [VectorBundle ℝ W D] [ContMDiffVectorBundle ∞ W D IX]

/-- An arbitrary smooth onto marked row has a smooth projection on the
material stresses with the same g. The row may vary in all marked parameters. -/
theorem contMDiff_materialStressProjection
    (B : ∀ x, ((f : X → M) *ᵖ (stressBundleCore I M).Fiber) x →L[ℝ] D x)
    (hB : ContMDiff IX (IX.prod 𝓘(ℝ, SymmetricSquare E →L[ℝ] W)) ∞
      (fun x => TotalSpace.mk' (SymmetricSquare E →L[ℝ] W) x (B x)))
    (hs : ∀ x, Function.Surjective (B x)) :
    ContMDiff IX (IX.prod 𝓘(ℝ, SymmetricSquare E →L[ℝ] SymmetricSquare E)) ∞
      (fun x => TotalSpace.mk' (SymmetricSquare E →L[ℝ] SymmetricSquare E)
        x (bundleMetricProjection (materialStressMetric g f) W B x)) :=
  contMDiff_bundleMetricProjection (materialStressMetric g f) W B hB hs

end CriticalEmbedding.Phase1
