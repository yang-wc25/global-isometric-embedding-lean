import CriticalEmbedding.Foundations.Phase1.KernelSubbundle
import CriticalEmbedding.Foundations.Phase1.BundleSmooth

/-!
# Restricting an independently given source metric to the actual kernel

The metric is the literal restriction of the given bilinear form. The norm on
a kernel subtype is its ambient norm, hence the original bound for the metric
unit ball also bounds the restricted unit ball.
-/

noncomputable section
open Bundle Manifold Set Topology
open scoped ContDiff

namespace CriticalEmbedding.Phase1

variable {EB HB M : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [TopologicalSpace M] [ChartedSpace HB M]
  (I : ModelWithCorners ℝ EB HB)
  (S W : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (V T : M → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, NormedAddCommGroup (T x)] [∀ x, NormedSpace ℝ (T x)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace W T)] [FiberBundle W T] [VectorBundle ℝ W T]
  [ContMDiffVectorBundle ∞ S V I] [ContMDiffVectorBundle ∞ W T I]
  (L : ∀ x, V x →L[ℝ] T x)
  (hL : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
    (fun x ↦ TotalSpace.mk' (S →L[ℝ] W) x (L x)))
  (honto : ∀ x, Function.Surjective (L x))
  (g : ContMDiffRiemannianMetric I ∞ S V)

local notation "𝒜" => bundleKernelPrebundle S W I V T L hL honto
local notation "Kₘ" => KernelAtlasModel S W

/-- The restricted metric evaluated on kernel vectors in both inputs. -/
def bundleKernelMetricForm (x : M) : (L x).ker →L[ℝ] (L x).ker →L[ℝ] ℝ :=
  (g.inner x).bilinearComp (L x).ker.subtypeL (L x).ker.subtypeL

/-- The fiberwise restricted metric unit ball is bounded in the actual submodule topology. -/
theorem bundleKernelMetricForm_isVonNBounded (x : M) :
    Bornology.IsVonNBounded ℝ
      {v : (L x).ker | bundleKernelMetricForm I S V T L g x v v < 1} := by
  obtain ⟨r, hr⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp (g.isVonNBounded x)
  exact (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨r, fun v hv ↦ hr (v : V x) hv⟩

/-- The actual kernel is a smooth metric bundle with the metric prescribed on
the ambient source, evaluated on its original kernel vectors. -/
def bundleKernelRiemannianMetric :
    letI := (𝒜).totalSpaceTopology
    letI := (𝒜).toFiberBundle
    letI := (𝒜).toVectorBundle
    letI := bundleKernelPrebundle_isContMDiff S W I V T L hL honto
    letI := (𝒜).contMDiffVectorBundle (n := ∞) I
    ContMDiffRiemannianMetric I ∞ Kₘ (fun x ↦ (L x).ker) := by
  letI := (𝒜).totalSpaceTopology
  letI := (𝒜).toFiberBundle
  letI := (𝒜).toVectorBundle
  letI := bundleKernelPrebundle_isContMDiff S W I V T L hL honto
  letI := (𝒜).contMDiffVectorBundle (n := ∞) I
  refine {
    inner := bundleKernelMetricForm I S V T L g
    symm := fun x v w ↦ g.symm x v w
    pos := fun x v hv ↦ g.pos x v (fun h ↦ hv (Subtype.ext h))
    isVonNBounded := bundleKernelMetricForm_isVonNBounded I S V T L g
    contMDiff := ?_ }
  have hsub := bundleKernelSubtype_contMDiff I S W V T L hL honto
  intro i
  apply contMDiffAt_bilinear_bundle_of_chart_evaluations (V := Kₘ)
    (F := fun x ↦ (L x).ker) (bundleKernelMetricForm I S V T L g) i
  intro v w
  let e := trivializationAt Kₘ (fun x ↦ (L x).ker) i
  have hi : i ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hv := contMDiffAt_inverse_frame_vector (IB := I) (k := ∞) e hi v
  have hw := contMDiffAt_inverse_frame_vector (IB := I) (k := ∞) e hi w
  have huv := ContMDiffAt.clm_bundle_apply (F₁ := Kₘ) (hsub i) hv
  have huw := ContMDiffAt.clm_bundle_apply (F₁ := Kₘ) (hsub i) hw
  have hg : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ℝ (E := fun _ : M ↦ ℝ) x
        (g.inner x (e.symmL ℝ x v : V x) (e.symmL ℝ x w : V x))) i :=
    ContMDiffAt.clm_bundle_apply₂ (F₁ := S) (F₂ := S) (g.contMDiff i) huv huw
  apply (contMDiffAt_totalSpace.mp hg).2.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hi] with x hx
  change g.inner x (e.symm x v : V x) (e.symm x w : V x) =
    g.inner x (e.symmL ℝ x v : V x) (e.symmL ℝ x w : V x)
  simp only [e.symmL_apply hx]

@[simp] theorem bundleKernelRiemannianMetric_inner (x : M) (v w : (L x).ker) :
    letI := (𝒜).totalSpaceTopology
    letI := (𝒜).toFiberBundle
    letI := (𝒜).toVectorBundle
    (bundleKernelRiemannianMetric I S W V T L hL honto g).inner x v w =
      g.inner x (v : V x) (w : V x) := rfl

end CriticalEmbedding.Phase1
