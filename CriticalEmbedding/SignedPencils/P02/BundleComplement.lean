import CriticalEmbedding.SignedPencils.P02.BundleSplitting
import CriticalEmbedding.SignedPencils.P02.ProjectorCharts
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection

/-! # Finite trivial complements of complex vector bundles

Compactness gives finitely many of the actual bundle charts. Their partition
of unity produces a split embedding into a trivial bundle. For a finite model
fiber, the associated idempotent varies continuously in operator norm.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P02

open Bundle Set
open scoped Topology Bundle

section Compact

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]

theorem exists_finite_trivial_splitting [CompactSpace B] [T2Space B] :
    ∃ s : Finset B,
      ∃ (J : ∀ b, E b →ₗ[ℂ] (s → F)) (L : ∀ b, (s → F) →ₗ[ℂ] E b),
      Continuous (fun z : TotalSpace F E => (z.proj, J z.proj z.2)) ∧
      Continuous (fun z : B × (s → F) => TotalSpace.mk' F z.1 (L z.1 z.2)) ∧
      ∀ b, (L b).comp (J b) = LinearMap.id := by
  classical
  let U (b : B) := (trivializationAt F E b).baseSet
  have hU : (univ : Set B) ⊆ ⋃ b, U b := fun b _ =>
    mem_iUnion.mpr ⟨b, mem_baseSet_trivializationAt F E b⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun b => (trivializationAt F E b).open_baseSet) hU
  have hcover : (univ : Set B) ⊆ ⋃ i : s, U i := by
    intro b hb
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hb)
    obtain ⟨his, hbi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,his⟩, hbi⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ
    (fun i : s => U i) (fun i => (trivializationAt F E i.val).open_baseSet)
    (locallyFinite_of_finite _) hcover
  exact ⟨s, bundleEmbedding (E := E) Subtype.val ρ, bundleRetraction (E := E) Subtype.val ρ,
    continuous_bundleEmbedding Subtype.val ρ hρ, continuous_bundleRetraction Subtype.val ρ hρ,
    bundleRetraction_embedding Subtype.val ρ hρ⟩

end Compact

section Projector

variable {B F : Type*} [TopologicalSpace B] {E : B → Type*}
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [TopologicalSpace (TotalSpace F E)]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (J : ∀ b, E b →ₗ[ℂ] W) (L : ∀ b, W →ₗ[ℂ] E b)

/-- The projection onto the copy of the given bundle inside the trivial bundle. -/
def splittingProjector (b : B) : W →L[ℂ] W := ((J b).comp (L b)).toContinuousLinearMap

theorem continuous_splittingProjector
    (hJ : Continuous (fun z : TotalSpace F E => (z.proj, J z.proj z.2)))
    (hL : Continuous (fun z : B × W => TotalSpace.mk' F z.1 (L z.1 z.2))) :
    Continuous (splittingProjector J L) := by
  apply continuous_clm_apply.mpr
  intro w
  exact (hJ.snd.comp hL).comp (continuous_id.prodMk (continuous_const (y := w)))

omit [TopologicalSpace B] in
theorem splittingProjector_isIdempotent (h : ∀ b, (L b).comp (J b) = LinearMap.id) (b : B) :
    IsIdempotentElem (splittingProjector J L b) := by
  ext w
  change J b (L b (J b (L b w))) = J b (L b w)
  exact congrArg (J b) (LinearMap.congr_fun (h b) (L b w))

omit [TopologicalSpace B] in
theorem splittingProjector_range (h : ∀ b, (L b).comp (J b) = LinearMap.id) (b : B) :
    (splittingProjector J L b).range = (J b).range := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨L b v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨J b v, congrArg (J b) (LinearMap.congr_fun (h b) v)⟩

omit [TopologicalSpace B] in
theorem splittingProjector_ker (h : ∀ b, (L b).comp (J b) = LinearMap.id) (b : B) :
    (splittingProjector J L b).ker = (L b).ker := by
  ext w
  change J b (L b w) = 0 ↔ L b w = 0
  constructor
  · intro hzero
    calc L b w = L b (J b (L b w)) := (LinearMap.congr_fun (h b) (L b w)).symm
         _ = 0 := by rw [hzero, map_zero]
  · intro hzero
    rw [hzero, map_zero]

omit [TopologicalSpace B] in
theorem isCompl_embedding_range_retraction_ker (h : ∀ b, (L b).comp (J b) = LinearMap.id) (b : B) :
    IsCompl (J b).range (L b).ker := by
  have hp : IsIdempotentElem (splittingProjector J L b).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap (splittingProjector_isIdempotent J L h b)
  rw [← splittingProjector_range J L h b, ← splittingProjector_ker J L h b]
  exact LinearMap.IsIdempotentElem.isCompl hp

/-- The kernel is itself the range of a norm-continuous family of idempotents. -/
theorem complementary_projectors
    (hJ : Continuous (fun z : TotalSpace F E => (z.proj, J z.proj z.2)))
    (hL : Continuous (fun z : B × W => TotalSpace.mk' F z.1 (L z.1 z.2)))
    (h : ∀ b, (L b).comp (J b) = LinearMap.id) :
    Continuous (fun b => 1 - splittingProjector J L b) ∧
    ∀ b, IsIdempotentElem (1 - splittingProjector J L b) ∧
      (1 - splittingProjector J L b).range = (L b).ker := by
  refine ⟨continuous_const.sub (continuous_splittingProjector J L hJ hL), fun b => ?_⟩
  have hp := splittingProjector_isIdempotent J L h b
  have hp' : IsIdempotentElem (splittingProjector J L b).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap hp
  exact ⟨hp.one_sub, (LinearMap.IsIdempotentElem.ker_eq_range_one_sub hp').symm.trans (splittingProjector_ker J L h b)⟩

/-- The complementary fibers are locally trivialized by actual complex-linear
ambient changes of coordinates and their continuous inverses. -/
theorem retraction_kernel_local_charts
    (hJ : Continuous (fun z : TotalSpace F E => (z.proj, J z.proj z.2)))
    (hL : Continuous (fun z : B × W => TotalSpace.mk' F z.1 (L z.1 z.2)))
    (h : ∀ b, (L b).comp (J b) = LinearMap.id) (b : B) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ C D : U → W →L[ℂ] W, Continuous C ∧ Continuous D ∧
        (∀ y, C y * D y = 1 ∧ D y * C y = 1) ∧
        ∀ y : U, (L b).ker.map (C y).toLinearMap = (L y.val).ker := by
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  have ⟨hQ, hq⟩ := complementary_projectors J L hJ hL h
  obtain ⟨U,hU,hb,C,D,hC,hD,hCD,_,hr⟩ :=
    projector_local_chart _ hQ (fun x => (hq x).1) b
  refine ⟨U,hU,hb,C,D,hC,hD,hCD,fun y => ?_⟩
  rw [← (hq b).2, ← (hq y.val).2]
  exact hr y

end Projector

end CriticalEmbedding.SignedPencils.P02

#print axioms CriticalEmbedding.SignedPencils.P02.exists_finite_trivial_splitting
#print axioms CriticalEmbedding.SignedPencils.P02.continuous_splittingProjector
#print axioms CriticalEmbedding.SignedPencils.P02.splittingProjector_isIdempotent
#print axioms CriticalEmbedding.SignedPencils.P02.splittingProjector_range
#print axioms CriticalEmbedding.SignedPencils.P02.splittingProjector_ker
#print axioms CriticalEmbedding.SignedPencils.P02.isCompl_embedding_range_retraction_ker

#print axioms CriticalEmbedding.SignedPencils.P02.complementary_projectors

#print axioms CriticalEmbedding.SignedPencils.P02.retraction_kernel_local_charts
