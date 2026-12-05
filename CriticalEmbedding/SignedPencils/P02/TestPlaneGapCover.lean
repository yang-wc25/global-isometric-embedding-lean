import CriticalEmbedding.SignedPencils.P02.ProjectiveGapCover
import CriticalEmbedding.SignedPencils.Checks.PencilSignature

namespace CriticalEmbedding.SignedPencils.P02

open Set Module Metric

abbrev PencilCoordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {n m : ℕ}

/-- The chosen coordinates on a finite test plane induce a continuous
operator-valued linear pencil, even if the ambient `W` has no topology. -/
noncomputable def coordinatePencil (A : W →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (D : Submodule ℝ W) (e : PencilCoordinates m ≃ₗ[ℝ] D) :
    PencilCoordinates m →L[ℝ] (PencilCoordinates n →L[ℝ] PencilCoordinates n) :=
  ((LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap).comp
    (A.comp (D.subtype.comp e.toLinearMap))).toContinuousLinearMap

theorem coordinatePencil_rank (A : W →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (D : Submodule ℝ W) (e : PencilCoordinates m ≃ₗ[ℝ] D) (u : PencilCoordinates m) :
    finrank ℝ ((coordinatePencil A D e) u).toLinearMap.range = (A (e u : W)).rank :=
  ((A (e u : W)).rank_eq_finrank_range_toLin (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).symm

/-- From the negation of the actual rank-drop conclusion on `D`, obtain the
compact projective gap cover on a Euclidean model of the test plane. The sole
finite-dimensionality assumption is the prescribed nonzero dimension of `D`. -/
theorem testPlaneGapCover {c : ℕ} (hcn : c ≤ n)
    (A : W →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (D : Submodule ℝ W)
    (hD : finrank ℝ D = SignedPencilScratch.pencilTestDim c n + 1)
    (hNoDrop : ¬ ∃ v : D, v ≠ 0 ∧ (A (v : W)).rank + c ≤ n) :
    let m := SignedPencilScratch.pencilTestDim c n + 1
    ∃ (e : PencilCoordinates m ≃ₗ[ℝ] D) (Y : Fin c → Set (ProjectiveTestPlane (PencilCoordinates m))),
      (⋃ j, Y j = univ) ∧ (∀ j, IsClosed (Y j) ∧ IsCompact (Y j)) ∧
        ∀ j, Y j ⊆ {x | singularGap n j (fun i => projectiveSingularValue (coordinatePencil A D e) i x)} := by
  let m := SignedPencilScratch.pencilTestDim c n + 1
  let := SignedPencilScratch.finiteDimensional_testPlane_of_finrank D hD
  let b := Module.finBasisOfFinrankEq ℝ D hD
  let e : PencilCoordinates m ≃ₗ[ℝ] D :=
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.equiv b (Equiv.refl _)
  refine ⟨e, projectiveGapCover (coordinatePencil A D e) hcn finrank_euclideanSpace_fin ?_⟩
  intro u
  rw [coordinatePencil_rank]
  have hu : e u.val ≠ 0 := fun h => ne_zero_of_mem_unit_sphere u (e.map_eq_zero_iff.mp h)
  have h := not_le.mp (fun h => hNoDrop ⟨e u.val, hu, h⟩)
  have hr := (A (e u.val : W)).rank_le_card_width
  simp only [Fintype.card_fin] at hr
  omega

#print axioms testPlaneGapCover

end CriticalEmbedding.SignedPencils.P02
