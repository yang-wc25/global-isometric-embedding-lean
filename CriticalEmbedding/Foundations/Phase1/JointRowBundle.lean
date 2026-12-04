import CriticalEmbedding.Foundations.Phase1.ModelTransport
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.VectorBundle.Constructions

/-!
# The Hilbert model for a pair of actual row bundles

The actual fiber is the ordinary product of the two target fibers. Its chart
first takes the usual product coordinates and then expresses them in the
Hilbert model with the Euclidean product norm.
-/

noncomputable section
open Bundle Manifold Set Topology
open scoped ContDiff

namespace CriticalEmbedding.Phase1

section Centers

variable {M : Type*} [TopologicalSpace M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : M → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- The actual distinguished charts of a vector bundle, available as a
prebundle for a subsequent change of fiber model. -/
def centeredVectorPrebundle : VectorPrebundle ℝ F V where
  pretrivializationAtlas := Set.range fun i ↦ (trivializationAt F V i).toPretrivialization
  pretrivialization_linear' := by rintro _ ⟨i, rfl⟩; infer_instance
  pretrivializationAt := fun i ↦ (trivializationAt F V i).toPretrivialization
  mem_base_pretrivializationAt := mem_baseSet_trivializationAt F V
  pretrivialization_mem_atlas := fun i ↦ ⟨i, rfl⟩
  exists_coordChange := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    let e := trivializationAt F V i
    let d := trivializationAt F V j
    exact ⟨fun x ↦ (e.coordChangeL ℝ d x : F →L[ℝ] F), continuousOn_coordChange ℝ e d,
      fun x hx v ↦ e.coordChangeL_apply d hx v⟩
  totalSpaceMk_isInducing := by
    intro x
    let e := trivializationAt F V x
    have hx := mem_baseSet_trivializationAt F V x
    let a := e.continuousLinearEquivAt ℝ x hx
    have h : IsInducing (fun v : V x ↦ (x, a v)) :=
      isInducing_const_prod.mpr a.toHomeomorph.isInducing
    convert h using 1
    funext v
    exact e.apply_eq_prod_continuousLinearEquivAt ℝ x hx v

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [ChartedSpace HB M] (I : ModelWithCorners ℝ EB HB)
  {k : ℕ∞ω} [ContMDiffVectorBundle k F V I]

theorem centeredVectorPrebundle_isContMDiff : (centeredVectorPrebundle F V).IsContMDiff I k where
  exists_contMDiffCoordChange := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    let e := trivializationAt F V i
    let d := trivializationAt F V j
    exact ⟨fun x ↦ (e.coordChangeL ℝ d x : F →L[ℝ] F), contMDiffOn_coordChangeL e d,
      fun x hx v ↦ e.coordChangeL_apply d hx v⟩

end Centers

section Product

variable {EB HB M : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] [TopologicalSpace M] [ChartedSpace HB M] (I : ModelWithCorners ℝ EB HB)
  (W D : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  (T R : M → Type*) [∀ x, NormedAddCommGroup (T x)] [∀ x, NormedSpace ℝ (T x)]
  [∀ x, NormedAddCommGroup (R x)] [∀ x, NormedSpace ℝ (R x)]
  [TopologicalSpace (TotalSpace W T)] [FiberBundle W T] [VectorBundle ℝ W T]
  [TopologicalSpace (TotalSpace D R)] [FiberBundle D R] [VectorBundle ℝ D R]
  {k : ℕ∞ω} [ContMDiffVectorBundle k W T I] [ContMDiffVectorBundle k D R I]

set_option backward.defeqAttrib.useBackward true in
/-- The usual product atlas is smooth; its transition is the product of the
two ordinary bundle transitions. -/
theorem jointProduct_isContMDiffVectorBundle :
    ContMDiffVectorBundle k (W × D) (T ×ᵇ R) I where
  contMDiffOn_coordChangeL := by
    rintro _ _ ⟨e₁, e₂, he₁, he₂, rfl⟩ ⟨d₁, d₂, hd₁, hd₂, rfl⟩
    let u := (e₁.prod e₂).baseSet ∩ (d₁.prod d₂).baseSet
    have h₁ : u ⊆ e₁.baseSet ∩ d₁.baseSet := fun _ hx ↦ ⟨hx.1.1, hx.2.1⟩
    have h₂ : u ⊆ e₂.baseSet ∩ d₂.baseSet := fun _ hx ↦ ⟨hx.1.2, hx.2.2⟩
    have h := ((contMDiffOn_coordChangeL (IB := I) (n := k) e₁ d₁).mono h₁).clm_prodMap
      ((contMDiffOn_coordChangeL (IB := I) (n := k) e₂ d₂).mono h₂)
    apply h.congr
    intro x hx
    exact Trivialization.coordChangeL_prod ℝ e₁ d₁ e₂ d₂ hx

/-- The ordinary product target fibers with the Hilbert model required for
the joint operator's kernel atlas. -/
def jointHilbertPrebundle : VectorPrebundle ℝ (WithLp 2 (W × D)) (T ×ᵇ R) :=
  recoordVectorPrebundle (centeredVectorPrebundle (W × D) (T ×ᵇ R))
    (WithLp.prodContinuousLinearEquiv 2 ℝ W D).symm

theorem jointHilbertPrebundle_isContMDiff : (jointHilbertPrebundle W D T R).IsContMDiff I k := by
  letI := jointProduct_isContMDiffVectorBundle I W D T R (k := k)
  letI := centeredVectorPrebundle_isContMDiff (W × D) (T ×ᵇ R) I (k := k)
  exact recoordVectorPrebundle_isContMDiff I _ _

variable (S : Type*) [NormedAddCommGroup S] [NormedSpace ℝ S]
  (V : M → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace S V)] [FiberBundle S V] [VectorBundle ℝ S V]
  (H : ∀ x, V x →L[ℝ] T x) (C : ∀ x, V x →L[ℝ] R x)

local notation "P" => WithLp 2 (W × D)
local notation "𝒜" => jointHilbertPrebundle W D T R

/-- Smoothness of the genuine stacked row in the constructed Hilbert-model
product atlas follows from smoothness of the two supplied component rows. -/
theorem jointHilbertRows_contMDiff
    (hH : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] W)) k
      (fun x ↦ TotalSpace.mk' (S →L[ℝ] W) x (H x)))
    (hC : ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] D)) k
      (fun x ↦ TotalSpace.mk' (S →L[ℝ] D) x (C x))) :
    letI := (𝒜).totalSpaceTopology
    letI := (𝒜).toFiberBundle
    letI := (𝒜).toVectorBundle
    ContMDiff I (I.prod 𝓘(ℝ, S →L[ℝ] P)) k
      (fun x ↦ TotalSpace.mk' (S →L[ℝ] P) x ((H x).prod (C x))) := by
  let a := centeredVectorPrebundle (W × D) (T ×ᵇ R)
  let t := (WithLp.prodContinuousLinearEquiv 2 ℝ W D).symm
  letI := a.totalSpaceTopology
  letI := a.toFiberBundle
  letI := a.toVectorBundle
  letI := (𝒜).totalSpaceTopology
  letI := (𝒜).toFiberBundle
  letI := (𝒜).toVectorBundle
  apply recoord_hom_target_contMDiff I a t (fun x ↦ (H x).prod (C x))
  intro i
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_id, ?_⟩
  have h₁ : ContMDiffAt I 𝓘(ℝ, S →L[ℝ] W) k
      (fun x ↦ ContinuousLinearMap.inCoordinates S V W T i x i x (H x)) i :=
    ((contMDiffAt_hom_bundle _).mp (hH i)).2
  have h₂ : ContMDiffAt I 𝓘(ℝ, S →L[ℝ] D) k
      (fun x ↦ ContinuousLinearMap.inCoordinates S V D R i x i x (C x)) i :=
    ((contMDiffAt_hom_bundle _).mp (hC i)).2
  let b : (S →L[ℝ] W) × (S →L[ℝ] D) ≃ₗᵢ[ℝ] S →L[ℝ] W × D := ContinuousLinearMap.prodₗᵢ ℝ
  apply (b.toContinuousLinearEquiv.contDiff.comp_contMDiffAt (h₁.prodMk_space h₂)).congr_of_eventuallyEq
  filter_upwards [(trivializationAt S V i).open_baseSet.mem_nhds (mem_baseSet_trivializationAt S V i),
    (trivializationAt W T i).open_baseSet.mem_nhds (mem_baseSet_trivializationAt W T i),
    (trivializationAt D R i).open_baseSet.mem_nhds (mem_baseSet_trivializationAt D R i)] with x hv ht hr
  have hp : x ∈ (trivializationAt (W × D) (T ×ᵇ R) i).baseSet := ⟨ht, hr⟩
  change ContinuousLinearMap.inCoordinates S V (W × D) (T ×ᵇ R) i x i x ((H x).prod (C x)) =
    (ContinuousLinearMap.inCoordinates S V W T i x i x (H x)).prod
      (ContinuousLinearMap.inCoordinates S V D R i x i x (C x))
  rw [ContinuousLinearMap.inCoordinates_eq hv hp, ContinuousLinearMap.inCoordinates_eq hv ht,
    ContinuousLinearMap.inCoordinates_eq hv hr]
  apply ContinuousLinearMap.ext
  intro u
  rfl

end Product

end CriticalEmbedding.Phase1
