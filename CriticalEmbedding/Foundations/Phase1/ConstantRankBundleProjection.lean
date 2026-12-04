import CriticalEmbedding.Foundations.Phase1.ConstantRankKernelMetric
import CriticalEmbedding.Foundations.Phase1.SubbundleProjection
import CriticalEmbedding.Foundations.Phase1.ConstantRankProjection

/-! # Metric projection for a constant-rank morphism of actual vector bundles

The adjoint of the true kernel inclusion for the given and restricted metrics
provides a smooth retraction and a smooth ambient projection. The original
row need not surject onto the ambient target. The range-restricted Gram
formula agrees in every fiber with the operator built from the kernel atlas.
-/

noncomputable section
open Bundle Manifold Set Topology
open scoped ContDiff

namespace CriticalEmbedding.Phase1

variable {EB HB M : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [TopologicalSpace M] [ChartedSpace HB M]
  (I : ModelWithCorners ℝ EB HB)
  (S W : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (V T : M → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [∀ x, NormedAddCommGroup (T x)] [∀ x, NormedSpace ℝ (T x)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  [TopologicalSpace (TotalSpace W T)] [FiberBundle W T] [VectorBundle ℝ W T]
  [ContMDiffVectorBundle ∞ S V I] [ContMDiffVectorBundle ∞ W T I]
  (L : ∀ x, V x →L[ℝ] T x) (r : ℕ)

local notation "Z" => Fin (Module.finrank ℝ S - r) → ℝ

variable (hL : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) ∞
    (fun x => TotalSpace.mk' (S →L[ℝ] W) x (L x)))
  (hr : ∀ x, Module.finrank ℝ (L x).range = r)

local notation "𝒜" => constantRankBundleKernelPrebundle I S W V T L r hL hr
variable (g : ContMDiffRiemannianMetric I ∞ S V)

local notation "gK" => constantRankBundleKernelRiemannianMetric I S W V T L r hL hr g

/-- Adjoint of the actual kernel inclusion for the metric restricted from g. -/
def constantRankBundleRetraction (x : M) : V x →L[ℝ] (L x).ker := by
  let p := 𝒜
  letI := p.totalSpaceTopology
  letI := p.toFiberBundle
  letI := p.toVectorBundle
  exact submoduleMetricRetraction (fun x => (L x).ker) g gK x

local notation "R" => constantRankBundleRetraction I S W V T L r hL hr g

/-- Orthogonal projection as an endomorphism of the original source fiber. -/
def constantRankBundleProjection (x : M) : V x →L[ℝ] V x :=
  (L x).ker.subtypeL.comp (R x)

local notation "P" => constantRankBundleProjection I S W V T L r hL hr g

theorem constantRankBundleRetraction_pair (x : M) (v : V x) (q : (L x).ker) :
    g.inner x (R x v : V x) (q : V x) = g.inner x v (q : V x) := by
  let p := 𝒜
  letI := p.totalSpaceTopology
  letI := p.toFiberBundle
  letI := p.toVectorBundle
  exact submoduleMetricRetraction_pair (fun x => (L x).ker) g gK x v q

theorem constantRankBundleRetraction_comp_subtype (x : M) :
    (R x).comp (L x).ker.subtypeL = ContinuousLinearMap.id ℝ (L x).ker := by
  let p := 𝒜
  letI := p.totalSpaceTopology
  letI := p.toFiberBundle
  letI := p.toVectorBundle
  exact submoduleMetricRetraction_comp_subtype (fun x => (L x).ker) g gK (fun _ _ _ => rfl) x

theorem constantRankBundleProjection_mem (x : M) (v : V x) : P x v ∈ (L x).ker :=
  (R x v).property

theorem constantRankBundleProjection_of_mem (x : M) (v : V x) (hv : v ∈ (L x).ker) : P x v = v := by
  let p := 𝒜
  letI := p.totalSpaceTopology
  letI := p.toFiberBundle
  letI := p.toVectorBundle
  exact submoduleMetricProjection_of_mem (fun x => (L x).ker) g gK (fun _ _ _ => rfl) x v hv

theorem constantRankBundleProjection_range (x : M) : (P x).range = (L x).ker := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact constantRankBundleProjection_mem I S W V T L r hL hr g x u
  · intro hv
    exact ⟨v, constantRankBundleProjection_of_mem I S W V T L r hL hr g x v hv⟩

theorem constantRankBundleProjection_idem (x : M) : (P x).comp (P x) = P x := by
  ext v
  exact constantRankBundleProjection_of_mem I S W V T L r hL hr g x _ (R x v).property

theorem constantRankBundleProjection_orthogonal (x : M) (v : V x) (q : (L x).ker) :
    g.inner x (v - P x v) (q : V x) = 0 := by
  rw [map_sub, sub_apply, ← constantRankBundleRetraction_pair I S W V T L r hL hr g x v q]
  exact sub_self _

theorem constantRankBundleProjection_selfAdjoint (x : M) (v w : V x) :
    g.inner x (P x v) w = g.inner x v (P x w) := by
  let p := 𝒜
  letI := p.totalSpaceTopology
  letI := p.toFiberBundle
  letI := p.toVectorBundle
  exact submoduleMetricProjection_selfAdjoint (fun x => (L x).ker) g gK (fun _ _ _ => rfl) x v w

/-- In each original fiber, restricting the row to its own range and applying the
Gram formula gives exactly the projection constructed on the global kernel bundle. -/
theorem constantRankBundleProjection_eq_rangeMetricProjection (x : M) :
    let d := (trivializationAt W T x).continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt W T x)
    letI : FiniteDimensional ℝ (T x) := FiniteDimensional.of_injective d.toLinearMap d.injective
    P x = rangeMetricProjection (bundleMetricFlat g x) (L x) := by
  let d := (trivializationAt W T x).continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt W T x)
  letI : FiniteDimensional ℝ (T x) := FiniteDimensional.of_injective d.toLinearMap d.injective
  ext v
  apply metricKernelProjection_unique (bundleMetricFlat g x) (g.pos x) (L x).rangeRestrict
  · rintro ⟨_,u,rfl⟩
    exact ⟨u,rfl⟩
  · exact Subtype.ext (show L x (P x v) = 0 from (R x v).property)
  · intro q hq
    have h : L x q = 0 := congrArg Subtype.val hq
    exact constantRankBundleProjection_orthogonal I S W V T L r hL hr g x v ⟨q,h⟩

theorem contMDiff_constantRankBundleRetraction :
    let p := 𝒜
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] Z)) ∞ (fun x => TotalSpace.mk' (S →L[ℝ] Z) x (R x)) := by
  let p := 𝒜
  letI := p.totalSpaceTopology
  letI := p.toFiberBundle
  letI := p.toVectorBundle
  letI : p.IsContMDiff I ∞ := constantRankBundleKernelPrebundle_isContMDiff I S W V T L r hL hr
  letI := p.contMDiffVectorBundle (n := ∞) I
  exact contMDiff_submoduleMetricRetraction (fun x => (L x).ker) g gK (constantRankBundleKernelSubtype_contMDiff I S W V T L r hL hr)

theorem contMDiff_constantRankBundleProjection :
    ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] S)) ∞ (fun x => TotalSpace.mk' (S →L[ℝ] S) x (P x)) := by
  let p := 𝒜
  letI := p.totalSpaceTopology
  letI := p.toFiberBundle
  letI := p.toVectorBundle
  letI : p.IsContMDiff I ∞ := constantRankBundleKernelPrebundle_isContMDiff I S W V T L r hL hr
  letI := p.contMDiffVectorBundle (n := ∞) I
  exact contMDiff_submoduleMetricProjection (fun x => (L x).ker) g gK (constantRankBundleKernelSubtype_contMDiff I S W V T L r hL hr)

theorem contMDiff_constantRankBundleTotalRetraction :
    let p := 𝒜
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ContMDiff (I.prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, Z)) ∞ (fun v : TotalSpace S V =>
      TotalSpace.mk' Z (E := fun x => (L x).ker) v.1 (R v.1 v.2)) := by
  let p := 𝒜
  letI := p.totalSpaceTopology
  letI := p.toFiberBundle
  letI := p.toVectorBundle
  letI : p.IsContMDiff I ∞ := constantRankBundleKernelPrebundle_isContMDiff I S W V T L r hL hr
  letI := p.contMDiffVectorBundle (n := ∞) I
  have h := contMDiff_constantRankBundleRetraction I S W V T L r hL hr g
  exact ContMDiff.clm_bundle_apply (F₁ := S) (E₁ := V) (F₂ := Z) (E₂ := fun x => (L x).ker)
    (IB := I) (IM := I.prod 𝓘(ℝ, S)) (b := TotalSpace.proj (F := S) (E := V))
    (v := fun v : TotalSpace S V => v.2) (ϕ := fun v : TotalSpace S V => R v.1)
    (h.comp (contMDiff_proj V)) contMDiff_id

theorem contMDiff_constantRankBundleTotalProjection :
    ContMDiff (I.prod 𝓘(ℝ, S)) (I.prod 𝓘(ℝ, S)) ∞ (fun v : TotalSpace S V =>
      TotalSpace.mk' S (E := V) v.1 (P v.1 v.2)) := by
  have h := contMDiff_constantRankBundleProjection I S W V T L r hL hr g
  exact ContMDiff.clm_bundle_apply (F₁ := S) (E₁ := V) (F₂ := S) (E₂ := V)
    (IB := I) (IM := I.prod 𝓘(ℝ, S)) (b := TotalSpace.proj (F := S) (E := V))
    (v := fun v : TotalSpace S V => v.2) (ϕ := fun v : TotalSpace S V => P v.1)
    (h.comp (contMDiff_proj V)) contMDiff_id

end CriticalEmbedding.Phase1
