import CriticalEmbedding.Foundations.Phase1.StressProjection
import CriticalEmbedding.Foundations.Phase1.KernelMetric
import CriticalEmbedding.Foundations.Phase1.KernelLift
import CriticalEmbedding.Foundations.Phase1.KernelRank

/-! # The smooth retraction to the metric kernel of an actual stress row

The existing normed target fibers are retained. Its finite-dimensional Hilbert
model is the model used by the kernel prebundle. The given smooth epimorphism
determines the kernel, and the original tangent metric determines its metric.
-/

noncomputable section

open Bundle Manifold Set
open scoped ContDiff TensorProduct Topology
open GlobalEmbedding.Paper GlobalEmbedding.Paper.SymmetricSquareNorms

namespace CriticalEmbedding.Phase1

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance stressKernelBundleRelationsClosed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance stressKernelBundleSquareNormed {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

private local instance stressKernelQuotientInner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : InnerProductSpace ℝ (SymmetricSquare V) :=
  Submodule.instQuotientInnerProductSpace (symmetricSquareRelations V)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance kernelAmbientFiberNormed (x : M) : NormedAddCommGroup ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance kernelAmbientFiberSpace (x : M) : NormedSpace ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance kernelAmbientFiberFinite (x : M) : FiniteDimensional ℝ ((stressBundleCore I M).Fiber x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E))

private local instance stressKernelBundleSmooth : (stressBundleCore I M).IsContMDiff I ∞ :=
  stressBundleCore_isContMDiff I M

variable (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {D : M → Type*} [∀ x, NormedAddCommGroup (D x)] [∀ x, NormedSpace ℝ (D x)]
  [TopologicalSpace (TotalSpace W D)] [FiberBundle W D] [VectorBundle ℝ W D]
  [ContMDiffVectorBundle ∞ W D I] (B : (x : M) → (stressBundleCore I M).Fiber x →L[ℝ] D x)
  (hB : ContMDiff I (I.prod 𝓘(ℝ, SymmetricSquare E →L[ℝ] W)) ∞
    (fun x => TotalSpace.mk' (SymmetricSquare E →L[ℝ] W) x (B x)))
  (hs : ∀ x, Function.Surjective (B x))

local notation "S" => SymmetricSquare E
local notation "C" => VectorBundleCore.Fiber (stressBundleCore I M)
local notation "Kₘ" => KernelAtlasModel S W
/-- The kernel prebundle of the supplied smooth surjective row on the stress core. -/
def stressKernelPrebundle : VectorPrebundle ℝ Kₘ (fun x => (B x).ker) :=
  bundleKernelPrebundle S W I C D B hB hs

theorem stressKernelPrebundle_isContMDiff : (stressKernelPrebundle W B hB hs).IsContMDiff I ∞ :=
  bundleKernelPrebundle_isContMDiff S W I C D B hB hs

local notation "𝒜" => stressKernelPrebundle W B hB hs

include I hB hs in
/-- Rank of the actual kernel in terms of the tangent-model dimension and the true row count. -/
theorem stressKernel_model_finrank (x : M) :
    Module.finrank ℝ (B x).ker = criticalDim (Module.finrank ℝ E) - Module.finrank ℝ W := by
  rw [bundleKernel_finrank I S W C D B hB x (hs x), symmetricSquare_finrank, criticalDim]

/-- The kernel metric is the restriction of the same stress metric already induced by the original `g`. -/
def stressKernelRiemannianMetric :
    let p := 𝒜
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ContMDiffRiemannianMetric I ∞ Kₘ (fun x => (B x).ker) :=
  bundleKernelRiemannianMetric I S W C D B hB hs (stressRiemannianMetric g)

@[simp] theorem stressKernelRiemannianMetric_inner (x : M) (q r : (B x).ker) :
    let p := 𝒜
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    (stressKernelRiemannianMetric g W B hB hs).inner x q r = stressMetricForm g x (q : C x) (r : C x) :=
  bundleKernelRiemannianMetric_inner I S W C D B hB hs (stressRiemannianMetric g) x q r

/-- The weighted metric projection with its codomain restricted to the true kernel subtype. -/
def stressKernelRetraction (x : M) : C x →L[ℝ] (B x).ker :=
  (stressKernelProjection g W B x).codRestrict (B x).ker (stressKernelProjection_mem g W B x (hs x))

theorem subtype_comp_stressKernelRetraction (x : M) :
    (B x).ker.subtypeL.comp (stressKernelRetraction g W B hs x) = stressKernelProjection g W B x := by
  ext v
  rfl

theorem stressKernelRetraction_comp_subtype (x : M) :
    (stressKernelRetraction g W B hs x).comp (B x).ker.subtypeL = ContinuousLinearMap.id ℝ (B x).ker := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  exact stressKernelProjection_of_mem g W B x v v.property

/-- The retraction is adjoint to the inclusion for the restricted and ambient metrics. -/
theorem stressKernelRetraction_pair (x : M) (v : C x) (q : (B x).ker) :
    let p := 𝒜
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    (stressKernelRiemannianMetric g W B hB hs).inner x (stressKernelRetraction g W B hs x v) q =
      (stressRiemannianMetric g).inner x v (q : C x) := by
  change stressMetricForm g x (stressKernelProjection g W B x v) (q : C x) = stressMetricForm g x v (q : C x)
  simpa only [stressKernelProjection_of_mem g W B x (q : C x) q.property] using
    stressKernelProjection_selfAdjoint g W B x (hs x) v (q : C x)

/-- The exact squared-length identity uses the restricted metric on the kernel component. -/
theorem stressKernelRetraction_pythagoras (x : M) (v : C x) :
    let p := 𝒜
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    (stressRiemannianMetric g).inner x v v =
      (stressKernelRiemannianMetric g W B hB hs).inner x (stressKernelRetraction g W B hs x v)
        (stressKernelRetraction g W B hs x v) +
      stressMetricForm g x (v - stressKernelProjection g W B x v) (v - stressKernelProjection g W B x v) := by
  let p := stressKernelProjection g W B x v
  let r := v - p
  have hsum : p + r = v := by dsimp [r]; abel
  have hrp : stressMetricForm g x r p = 0 :=
    stressKernelProjection_orthogonal g W B x v p (stressKernelProjection_mem g W B x (hs x) v)
  have hpr : stressMetricForm g x p r = 0 := (stressMetricForm_symm g x p r).trans hrp
  change stressMetricForm g x v v = stressMetricForm g x p p + stressMetricForm g x r r
  calc
    _ = stressMetricForm g x (p + r) (p + r) := by rw [hsum]
    _ = _ := by simp only [map_add, LinearMap.add_apply, hpr, hrp, add_zero, zero_add]

/-- The retraction is smooth as a map into the kernel prebundle built from the actual row. -/
theorem contMDiff_stressKernelRetraction :
    let p := 𝒜
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] Kₘ)) ∞ (fun x =>
      TotalSpace.mk' (S →L[ℝ] Kₘ) x (stressKernelRetraction g W B hs x)) :=
  bundleKernelCodRestrict_contMDiff I S W C D B hB hs S C (stressKernelProjection g W B)
    (fun x => stressKernelProjection_mem g W B x (hs x)) (contMDiff_stressKernelProjection g W B hB hs)

/-- The same retraction is smooth on total spaces with the chosen kernel topology. -/
theorem contMDiff_stressKernelTotalRetraction :
    let p := 𝒜
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ContMDiff (I.prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, Kₘ)) ∞ (fun p : TotalSpace S C =>
      TotalSpace.mk' Kₘ (E := fun x => (B x).ker) p.1 (stressKernelRetraction g W B hs p.1 p.2)) := by
  let p := 𝒜
  letI := p.totalSpaceTopology
  letI := p.toFiberBundle
  letI := p.toVectorBundle
  letI : p.IsContMDiff I ∞ := stressKernelPrebundle_isContMDiff W B hB hs
  letI := p.contMDiffVectorBundle (n := ∞) I
  have h := contMDiff_stressKernelRetraction g W B hB hs
  have hπ : ContMDiff (I.prod 𝓘(ℝ, S)) I ∞ (TotalSpace.proj (F := S) (E := C)) := contMDiff_proj C
  have hv : ContMDiff (I.prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, S)) ∞ (id : TotalSpace S C → _) := contMDiff_id
  exact ContMDiff.clm_bundle_apply (F₁ := S) (E₁ := C) (F₂ := Kₘ) (E₂ := fun x => (B x).ker)
    (IB := I) (IM := I.prod 𝓘(ℝ, S)) (b := TotalSpace.proj (F := S) (E := C))
    (v := fun p : TotalSpace S C => p.2) (ϕ := fun p : TotalSpace S C => stressKernelRetraction g W B hs p.1)
    (h.comp hπ) hv

end CriticalEmbedding.Phase1
