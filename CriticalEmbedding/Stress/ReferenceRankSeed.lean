import CriticalEmbedding.Stress.ReferenceNormalVariations
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Independent kernel-pair incidence for the reference rank-three seed

A four-column operator of rank below three annihilates two independent input
vectors. At any such marked pair, arbitrary ambient parameter changes fill
two copies of the same true reference normal fiber. This is the rank of the
parameter derivative used by the avoidance argument. -/

noncomputable section
namespace CriticalEmbedding.Stress

open Manifold GlobalEmbedding.Paper
open scoped ContDiff

private abbrev RAmbient (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev RCols (m : ℕ) := RAmbient 4 →L[ℝ] RAmbient m

/-- Extend prescribed values on independent inputs to a single whole operator. -/
theorem exists_operator_on_independent_inputs {D V ι : Type*}
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : ι → D) (hr : LinearIndependent ℝ r) (b : ι → V) :
    ∃ a : D →L[ℝ] V, ∀ i, a (r i) = b i := by
  classical
  let S := Submodule.span ℝ (Set.range r)
  let h : S →ₗ[ℝ] V := (Finsupp.linearCombination ℝ b).comp hr.repr
  let a := (h.comp S.orthogonalProjectionOnto.toLinearMap).toContinuousLinearMap
  refine ⟨a, fun i ↦ ?_⟩
  let u : S := ⟨r i, Submodule.subset_span (Set.mem_range_self i)⟩
  change h (S.orthogonalProjectionOnto u) = b i
  rw [S.orthogonalProjectionOnto_mem_subspace_eq_self]
  change Finsupp.linearCombination ℝ b (hr.repr u) = b i
  rw [hr.repr_eq_single i u rfl, Finsupp.linearCombination_single, one_smul]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {N : ℕ} (f : M → RAmbient N)

/-- The two ambient outputs use one four-column parameter and the normal
projection of exactly the chosen reference immersion. -/
def referenceMarkedPair (x : M) (r : Fin 2 → RAmbient 4) :
    RCols N →L[ℝ] (RAmbient N × RAmbient N) :=
  let P := (normalSpace (I := I) f x).starProjection
  (P.comp (ContinuousLinearMap.apply ℝ (RAmbient N) (r 0))).prod
    (P.comp (ContinuousLinearMap.apply ℝ (RAmbient N) (r 1)))

theorem referenceMarkedPair_apply (x : M) (r : Fin 2 → RAmbient 4) (a : RCols N) :
    referenceMarkedPair (I := I) f x r a =
      (referenceNormalFourColumns (I := I) f x a (r 0),
       referenceNormalFourColumns (I := I) f x a (r 1)) := rfl

/-- The range is precisely the product of the two actual normal subspaces. -/
theorem referenceMarkedPair_range (x : M) (r : Fin 2 → RAmbient 4) (hr : LinearIndependent ℝ r) :
    (referenceMarkedPair (I := I) f x r).toLinearMap.range =
      (normalSpace (I := I) f x).prod (normalSpace (I := I) f x) := by
  let S := normalSpace (I := I) f x
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨S.starProjection_apply_mem _, S.starProjection_apply_mem _⟩
  · intro hw
    obtain ⟨a, ha⟩ := exists_operator_on_independent_inputs r hr ![w.1, w.2]
    refine ⟨a, Prod.ext ?_ ?_⟩
    · change S.starProjection (a (r 0)) = w.1
      rw [show a (r 0) = w.1 from ha 0]
      exact Submodule.starProjection_eq_self_iff.mpr hw.1
    · change S.starProjection (a (r 1)) = w.2
      rw [show a (r 1) = w.2 from ha 1]
      exact Submodule.starProjection_eq_self_iff.mpr hw.2

/-- At fixed marks the actual first derivative is the displayed map, at every parameter. -/
theorem referenceMarkedPair_hasFDerivAt (x : M) (r : Fin 2 → RAmbient 4) (a : RCols N) :
    HasFDerivAt (fun b ↦ (referenceNormalFourColumns (I := I) f x b (r 0),
      referenceNormalFourColumns (I := I) f x b (r 1))) (referenceMarkedPair (I := I) f x r) a :=
  (referenceMarkedPair (I := I) f x r).hasFDerivAt

theorem referenceMarkedPair_finrank [FiniteDimensional ℝ E] (x : M) (r : Fin 2 → RAmbient 4)
    (hr : LinearIndependent ℝ r)
    (hinj : Function.Injective (mfderiv I 𝓘(ℝ, RAmbient N) f x)) :
    Module.finrank ℝ (referenceMarkedPair (I := I) f x r).toLinearMap.range =
      2 * (N - Module.finrank ℝ E) := by
  let S := normalSpace (I := I) f x
  rw [referenceMarkedPair_range f x r hr, (Submodule.prodEquiv S S).finrank_eq,
    Module.finrank_prod, immersion_normal_rank f x hinj]
  omega

/-- For any four-column operator, avoiding all independent pairs in its
kernel forces rank at least three. -/
theorem fourColumn_rank_three_of_no_kernel_pair {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : RAmbient 4 →L[ℝ] V)
    (hno : ∀ r : Fin 2 → RAmbient 4, LinearIndependent ℝ r →
      ¬ (L (r 0) = 0 ∧ L (r 1) = 0)) :
    3 ≤ Module.finrank ℝ L.toLinearMap.range := by
  classical
  by_contra hlow
  let K := L.toLinearMap.ker
  have hsum := L.toLinearMap.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace_fin] at hsum
  have htwo : 2 ≤ Module.finrank ℝ K := by
    change 2 ≤ Module.finrank ℝ L.toLinearMap.ker
    omega
  let b := Module.finBasis ℝ K
  let j := Fin.castLEEmb htwo
  let r := fun i : Fin 2 ↦ (b (j i) : RAmbient 4)
  have hr : LinearIndependent ℝ r :=
    (b.linearIndependent.map' K.subtype (Submodule.ker_subtype K)).comp j j.injective
  exact hno r hr ⟨(b (j 0)).property, (b (j 1)).property⟩

/-- The elementary numerical inequality for the unrestricted eight real
mark coordinates (two vectors in dimension four). -/
theorem referenceRankSeed_dimension {n : ℕ} (hn : 11 ≤ n) : n + 8 < 2*(n-1) := by omega

#print axioms exists_operator_on_independent_inputs
#print axioms referenceMarkedPair_apply
#print axioms referenceMarkedPair_range
#print axioms referenceMarkedPair_hasFDerivAt
#print axioms referenceMarkedPair_finrank
#print axioms fourColumn_rank_three_of_no_kernel_pair
#print axioms referenceRankSeed_dimension

end CriticalEmbedding.Stress
