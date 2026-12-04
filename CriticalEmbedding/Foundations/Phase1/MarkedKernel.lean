import CriticalEmbedding.Foundations.Phase1.MarkedStress
import CriticalEmbedding.Foundations.Phase1.KernelMetric
import CriticalEmbedding.Foundations.Phase1.KernelLift
import CriticalEmbedding.Foundations.Phase1.KernelRank

/-!
# Actual marked material kernels with the prescribed metric

All stress fibers are pulled back from M along the material map f. The
surjective row B is allowed to depend independently on all marked parameters.
Its actual kernel gets a constructed smooth atlas and the literal restriction
of the stress metric induced by the independently given g (TeX 35, 2514--2527).
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff TensorProduct
open GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms

namespace CriticalEmbedding.Phase1

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance mkRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance mkSquareNormed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

private local instance mkSquareInner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : InnerProductSpace ℝ (SymmetricSquare V) :=
  Submodule.instQuotientInnerProductSpace (symmetricSquareRelations V)

variable {E H M EX HX X : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]

private local instance mkCoreNormed (x : M) : NormedAddCommGroup ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance mkCoreSpace (x : M) : NormedSpace ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance mkCoreSmooth : (stressBundleCore I M).IsContMDiff I ∞ :=
  stressBundleCore_isContMDiff I M

private local instance mkFiberNormed (f : X → M) (x : X) :
    NormedAddCommGroup ((f *ᵖ (stressBundleCore I M).Fiber) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance mkFiberSpace (f : X → M) (x : X) :
    NormedSpace ℝ ((f *ᵖ (stressBundleCore I M).Fiber) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

variable (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (f : ContMDiffMap IX I X M ∞)
  (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {D : X → Type*} [∀ x, NormedAddCommGroup (D x)] [∀ x, NormedSpace ℝ (D x)]
  [TopologicalSpace (TotalSpace W D)] [FiberBundle W D] [VectorBundle ℝ W D]
  [ContMDiffVectorBundle ∞ W D IX]
  (B : ∀ x, ((f : X → M) *ᵖ (stressBundleCore I M).Fiber) x →L[ℝ] D x)
  (hB : ContMDiff IX (IX.prod 𝓘(ℝ, SymmetricSquare E →L[ℝ] W)) ∞
    (fun x => TotalSpace.mk' (SymmetricSquare E →L[ℝ] W) x (B x)))
  (hs : ∀ x, Function.Surjective (B x))

local notation "S" => SymmetricSquare E
local notation "C" => Bundle.Pullback (f : X → M) (VectorBundleCore.Fiber (stressBundleCore I M))
local notation "Kₘ" => KernelAtlasModel S W

/-- A genuine prebundle on the actual kernel subtypes over the marked base. -/
def materialKernelPrebundle : VectorPrebundle ℝ Kₘ (fun x => (B x).ker) :=
  bundleKernelPrebundle S W IX C D B hB hs

theorem materialKernelPrebundle_isContMDiff :
    (materialKernelPrebundle f W B hB hs).IsContMDiff IX ∞ :=
  bundleKernelPrebundle_isContMDiff S W IX C D B hB hs

local notation "𝒜" => materialKernelPrebundle f W B hB hs

include hB hs in
/-- The rank is computed from the material dimension, not the dimension of X. -/
theorem materialKernel_finrank (x : X) :
    Module.finrank ℝ (B x).ker = criticalDim (Module.finrank ℝ E) - Module.finrank ℝ W := by
  rw [bundleKernel_finrank IX S W C D B hB x (hs x), symmetricSquare_finrank, criticalDim]

/-- The same prescribed material metric restricted to the actual marked kernel. -/
def materialKernelRiemannianMetric :
    let p := 𝒜
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ContMDiffRiemannianMetric IX ∞ Kₘ (fun x => (B x).ker) :=
  bundleKernelRiemannianMetric IX S W C D B hB hs (materialStressMetric g f)

@[simp] theorem materialKernelRiemannianMetric_inner (x : X) (q r : (B x).ker) :
    let p := 𝒜
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    (materialKernelRiemannianMetric g f W B hB hs).inner x q r =
      stressMetricForm g (f x) (q : C x) (r : C x) := rfl

/-- The actual projection, with codomain restricted to the actual marked kernel. -/
def materialKernelRetraction (x : X) : C x →L[ℝ] (B x).ker :=
  (bundleMetricProjection (materialStressMetric g f) W B x).codRestrict (B x).ker
    (bundleMetricProjection_mem (materialStressMetric g f) W B x (hs x))

theorem subtype_comp_materialKernelRetraction (x : X) :
    (B x).ker.subtypeL.comp (materialKernelRetraction g f W B hs x) =
      bundleMetricProjection (materialStressMetric g f) W B x := rfl

theorem materialKernelRetraction_comp_subtype (x : X) :
    (materialKernelRetraction g f W B hs x).comp (B x).ker.subtypeL =
      ContinuousLinearMap.id ℝ (B x).ker := by
  apply ContinuousLinearMap.ext
  intro q
  apply Subtype.ext
  exact bundleMetricProjection_of_mem (materialStressMetric g f) W B x q q.property

/-- Smoothness in the actual kernel atlas follows from the constructed
projection and the actual inclusion, with no extra regularity premise. -/
theorem contMDiff_materialKernelRetraction :
    let p := 𝒜
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    letI := materialKernelPrebundle_isContMDiff f W B hB hs
    letI := p.contMDiffVectorBundle (n := ∞) IX
    ContMDiff IX (IX.prod 𝓘(ℝ, S →L[ℝ] Kₘ)) ∞
      (fun x => TotalSpace.mk' (S →L[ℝ] Kₘ) x (materialKernelRetraction g f W B hs x)) :=
  bundleKernelCodRestrict_contMDiff IX S W C D B hB hs S C
    (bundleMetricProjection (materialStressMetric g f) W B)
    (fun x => bundleMetricProjection_mem (materialStressMetric g f) W B x (hs x))
    (contMDiff_materialStressProjection g f W B hB hs)

end CriticalEmbedding.Phase1
