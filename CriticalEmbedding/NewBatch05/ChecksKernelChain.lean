import CriticalEmbedding.NewBatch05.KernelRiemannianStructure
import CriticalEmbedding.NewBatch05.PullbackKernelAtlas
import CriticalEmbedding.NewBatch05.HeldPrefixAtlas
import CriticalEmbedding.NewBatch05.PullbackStableEquivalence
import CriticalEmbedding.NewBatch05.FiniteLineCancellation
import CriticalEmbedding.NewBatch05.HeldPrefixStableSplitting

/-! Independent consumers of the actual prefix atlases, split rows and finite cancellation. -/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold

namespace CriticalEmbedding.NewBatch05.ChecksKernelChain

section Held

variable {G HB B F : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ G HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

local notation "E₀" => EuclideanSpace ℝ (Fin 0)
local notation "K₀" => Phase1.KernelAtlasModel F E₀

/-- The native kernel of an empty held table has the ambient total space
as its smooth model, and both directions use the same physical vector. -/
theorem empty_table_native_kernel_is_ambient
    (H : (x : B) → V x →L[ℝ] E₀)
    (hH : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E₀)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E₀) x (H x))) :
    let ho : ∀ x, Function.Surjective (H x) := fun _ _ => ⟨0, Subsingleton.elim _ _⟩
    let A := Phase1.bundleKernelPrebundle F E₀ I V (Bundle.Trivial B E₀) H hH ho
    letI := A.totalSpaceTopology
    letI := A.toFiberBundle
    ∃ e : Diffeomorph (I.prod 𝓘(ℝ, K₀)) (I.prod 𝓘(ℝ, F))
        (TotalSpace K₀ (fun x => (H x).ker)) (TotalSpace F V) ∞,
      (∀ z, e z = TotalSpace.mk' F z.proj (z.snd : V z.proj)) ∧
      ∀ z, TotalSpace.mk' F (e.symm z).proj ((e.symm z).snd : V (e.symm z).proj) = z := by
  let ho : ∀ x, Function.Surjective (H x) := fun _ _ => ⟨0, Subsingleton.elim _ _⟩
  let A := Phase1.bundleKernelPrebundle F E₀ I V (Bundle.Trivial B E₀) H hH ho
  let P := fun x => heldPrefixRow (H x) (Nat.zero_le 0)
  let AP := Phase1.bundleKernelPrebundle F E₀ I V (Bundle.Trivial B E₀) P
    (contMDiff_heldPrefixRow H hH (Nat.zero_le 0))
    (fun x => heldPrefixRow_surjective (H x) (ho x) (Nat.zero_le 0))
  let _ := A.totalSpaceTopology
  let _ := A.toFiberBundle
  let _ := AP.totalSpaceTopology
  let _ := AP.toFiberBundle
  exact ⟨(heldPrefixFullDiffeomorph H hH ho).symm.trans (heldPrefixZeroDiffeomorph H hH ho),
    fun _ => rfl, fun _ => rfl⟩

variable {q j : ℕ} (H : (x : B) → V x →L[ℝ] EuclideanSpace ℝ (Fin q))
  (hH : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] EuclideanSpace ℝ (Fin q))) ∞
    (fun x => TotalSpace.mk' (F →L[ℝ] EuclideanSpace ℝ (Fin q)) x (H x)))
  (ho : ∀ x, Function.Surjective (H x)) (g : ContMDiffRiemannianMetric I ∞ F V)

private theorem named_reading_of_split {i : ℕ} (hi : i < q) (x : B)
    (w : (heldPrefixRow (H x) (Nat.succ_le_of_lt hi)).ker) (t : ℝ) :
    heldNextRow (H x) hi (heldPrefixStableSplitting H hH ho g hi x (w, t) : V x) = t := by
  have h := (heldPrefixStableSplitting_symm_apply H hH ho g hi x
    (heldPrefixStableSplitting H hH ho g hi x (w, t))).2
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h.symm

/-- In two successive splittings, the earlier axis may contribute to the
later original row. Both readings are evaluated on the same ambient vector. -/
theorem adjacent_splits_original_readings (hj : j + 1 < q) (x : B)
    (w : (heldPrefixRow (H x) (Nat.succ_le_of_lt hj)).ker) (t u : ℝ) :
    let hi := Nat.lt_of_succ_lt hj
    let y := heldPrefixStableSplitting H hH ho g hj x (w, u)
    let v := heldPrefixStableSplitting H hH ho g hi x (y, t)
    heldNextRow (H x) hi (v : V x) = t ∧
      heldNextRow (H x) hj (v : V x) = u + t * heldNextRow (H x) hj
        (heldPrefixStableAxis H hH ho g hi x : V x) := by
  let hi := Nat.lt_of_succ_lt hj
  let y := heldPrefixStableSplitting H hH ho g hj x (w, u)
  refine ⟨named_reading_of_split H hH ho g hi x y t, ?_⟩
  change heldNextRow (H x) hj (heldPrefixStableSplitting H hH ho g hi x (y, t) : V x) = _
  rw [heldPrefixStableSplitting_apply H hH ho g hi x y t, map_add, map_smul]
  simp only [show heldNextRow (H x) hj (y : V x) = u from
    named_reading_of_split H hH ho g hj x w u, smul_eq_mul]

end Held

section NoTransitions

open scoped unitInterval

variable {G A S F : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace A] [ChartedSpace G A] [IsManifold 𝓘(ℝ, G) ∞ A] [T2Space A] [CompactSpace A]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {U : A × I → Type*} [∀ b, NormedAddCommGroup (U b)] [∀ b, NormedSpace ℝ (U b)]
  [TopologicalSpace (TotalSpace S U)] [FiberBundle S U] [VectorBundle ℝ S U]
  {E : A → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℝ (E a)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, G)] [IsContMDiffRiemannianBundle 𝓘(ℝ, G) ∞ F E]

include G

local notation "Ep" => (Prod.fst : A × I → A) *ᵖ E

/-- An empty split sequence accepts arbitrary rank and needs only the
initial equivalence. Its output homeomorphism lies over the cylinder in both directions. -/
theorem no_transition_preserves_each_base_point
    (D₀ : (b : A × I) → U b ≃L[ℝ] E b.1)
    (hD : Continuous (fun z : TotalSpace S U =>
      TotalSpace.mk' F (E := Ep) z.proj (D₀ z.proj z.snd)))
    (hDi : Continuous (fun z : TotalSpace F Ep =>
      TotalSpace.mk' S z.proj ((D₀ z.proj).symm z.snd))) :
    ∃ e : TotalSpace S U ≃ₜ TotalSpace F Ep,
      (∀ z, (e z).proj = z.proj) ∧ ∀ z, (e.symm z).proj = z.proj := by
  obtain ⟨_, _, _, e, he, hi⟩ := exists_finite_line_cancellation (q := 0) (G := G)
    (fun _ => S) (fun _ => F) (fun _ => U) (fun _ => E)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) D₀ hD hDi
  exact ⟨e, fun z => congrArg (fun p : TotalSpace F Ep => p.proj) (he z),
    fun z => congrArg (fun p : TotalSpace S U => p.proj) (hi z)⟩

end NoTransitions

#print axioms compatibleSmoothMetric
#print axioms compatibleSmoothMetric_inner
#print axioms euclideanKernel_inheritedRiemannian
#print axioms contMDiff_into_pullback_iff
#print axioms pullbackKernel_param_contMDiff_iff
#print axioms pullbackKernelDiffeomorph
#print axioms pullbackKernelDiffeomorph_apply
#print axioms pullbackKernelDiffeomorph_symm_apply
#print axioms kernelTotalDiffeomorphOfEq
#print axioms kernelTotalDiffeomorphOfEq_apply
#print axioms kernelTotalDiffeomorphOfEq_symm_apply
#print axioms kernelTotalDiffeomorphOfTop
#print axioms kernelTotalDiffeomorphOfTop_apply
#print axioms kernelTotalDiffeomorphOfTop_symm_apply_coe
#print axioms heldPrefixZeroDiffeomorph
#print axioms heldPrefixFullDiffeomorph
#print axioms heldPrefixZeroDiffeomorph_apply
#print axioms heldPrefixFullDiffeomorph_apply_coe
#print axioms heldPrefixSuccessorDiffeomorph
#print axioms continuous_pullback_stable_equivalence
#print axioms exists_finite_line_cancellation
#print axioms heldPrefixStableAxis
#print axioms heldPrefixStableSplitting
#print axioms heldPrefixStableAxis_read
#print axioms heldPrefixStableSplitting_apply
#print axioms heldPrefixStableSplitting_symm_apply
#print axioms heldPrefixStableSplitting_axis
#print axioms continuous_heldPrefixStableSplitting
#print axioms empty_table_native_kernel_is_ambient
#print axioms adjacent_splits_original_readings
#print axioms no_transition_preserves_each_base_point

end CriticalEmbedding.NewBatch05.ChecksKernelChain
