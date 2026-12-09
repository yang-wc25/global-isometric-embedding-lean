import CriticalEmbedding.SignedPencils.P02.SingularValueContinuity
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace CriticalEmbedding.SignedPencils.P02

open Module

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- For square pencils the left and right Gram operators have identical
ordered eigenvalue lists, including all zeros with multiplicity. -/
theorem singularValues_adjoint_of_finrank_eq (T : E →ₗ[ℝ] F)
    (hdim : finrank ℝ E = finrank ℝ F) : T.adjoint.singularValues = T.singularValues := by
  let n := finrank ℝ E
  let bE := Module.finBasis ℝ E
  let bF := Module.finBasisOfFinrankEq ℝ F hdim.symm
  have he := (T.adjoint.isSymmetric_adjoint_comp_self.eigenvalues_eq_eigenvalues_iff
    (n := n) hdim.symm T.isSymmetric_adjoint_comp_self rfl).mpr (by
      rw [LinearMap.adjoint_adjoint, ← LinearMap.charpoly_toMatrix _ bF,
        ← LinearMap.charpoly_toMatrix _ bE, LinearMap.toMatrix_comp bF bE bF,
        LinearMap.toMatrix_comp bE bF bE, Matrix.charpoly_mul_comm])
  ext i
  by_cases hi : i < n
  · rw [T.adjoint.singularValues_of_lt hdim.symm hi, T.singularValues_of_lt rfl hi,
      he]
  · have hE : finrank ℝ E ≤ i := le_of_not_gt hi
    rw [T.singularValues_of_finrank_le hE, T.adjoint.singularValues_of_finrank_le (hdim ▸ hE)]

#print axioms singularValues_adjoint_of_finrank_eq

/-- A lower bound on the positive singular values gives a controlled section on the actual
range. Its extension to the whole target first takes the orthogonal projection onto that range. -/
theorem exists_bounded_range_section_of_singularValue_floor (A : E →ₗ[ℝ] F) {γ : ℝ}
    (hγ : 0 < γ) (hfloor : ∀ i < finrank ℝ A.range, γ ≤ A.singularValues i) :
    ∃ T : F →L[ℝ] E, (∀ f, A (T f) = A.range.starProjection f) ∧ ‖T‖ ≤ γ⁻¹ := by
  classical
  by_cases hz : finrank ℝ A.range = 0
  · have hbot : A.range = ⊥ := Submodule.finrank_eq_zero.mp hz
    exact ⟨0, fun f => by simp [hbot], by simpa using (inv_nonneg.mpr hγ.le)⟩
  have hr : 0 < finrank ℝ A.range := Nat.pos_of_ne_zero hz
  obtain ⟨R, hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (fun y => by
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩))
  let T : F →L[ℝ] E := A.kerᗮ.starProjection.comp
    (R.toContinuousLinearMap.comp A.range.orthogonalProjectionOnto)
  have hT (f : F) : A (T f) = A.range.starProjection f := by
    let u := A.range.orthogonalProjectionOnto f
    have hker : A (A.ker.starProjection (R u)) = 0 :=
      LinearMap.mem_ker.mp (A.ker.starProjection_apply_mem (R u))
    have hback : A.rangeRestrict (R u) = u := DFunLike.congr_fun hR u
    change A (A.kerᗮ.starProjection (R u)) = _
    rw [Submodule.starProjection_orthogonal_val, map_sub, hker, sub_zero]
    exact congrArg Subtype.val hback
  refine ⟨T, hT, T.opNorm_le_bound (inv_nonneg.mpr hγ.le) ?_⟩
  intro f
  have hmem : T f ∈ A.kerᗮ := A.kerᗮ.starProjection_apply_mem _
  have hbound : γ * ‖T f‖ ≤ ‖f‖ := calc
    γ * ‖T f‖ ≤ A.singularValues (finrank ℝ A.range - 1) * ‖T f‖ :=
      mul_le_mul_of_nonneg_right (hfloor _ (by omega)) (norm_nonneg _)
    _ ≤ ‖A (T f)‖ := singularValue_mul_norm_le_of_mem_ker_orthogonal A hr (T f) hmem
    _ = ‖A.range.starProjection f‖ := by rw [hT]
    _ ≤ ‖f‖ := A.range.norm_starProjection_apply_le f
  calc
    ‖T f‖ ≤ ‖f‖ / γ := (le_div_iff₀ hγ).mpr (by simpa [mul_comm] using hbound)
    _ = γ⁻¹ * ‖f‖ := by rw [div_eq_mul_inv, mul_comm]

#print axioms exists_bounded_range_section_of_singularValue_floor

/-- Choose sections for a continuous family of constant rank on a compact set, with one
operator-norm bound for the entire set. Each section solves in the range of its own operator. -/
theorem exists_uniform_range_section_of_constant_rank
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (A : X → E →L[ℝ] F) (hA : ContinuousOn A K) {r : ℕ}
    (hrank : ∀ x ∈ K, finrank ℝ (A x).toLinearMap.range = r) :
    ∃ price : ℝ, 0 < price ∧ ∃ T : X → F →L[ℝ] E, ∀ x ∈ K,
      (∀ f, A x (T x f) = (A x).toLinearMap.range.starProjection f) ∧ ‖T x‖ ≤ price := by
  classical
  obtain ⟨γ, hγ, hfloor⟩ := exists_uniform_singularValue_floor_of_constant_rank hK A hA hrank
  have hsection (x : X) (hx : x ∈ K) : ∃ S : F →L[ℝ] E,
      (∀ f, A x (S f) = (A x).toLinearMap.range.starProjection f) ∧ ‖S‖ ≤ γ⁻¹ :=
    exists_bounded_range_section_of_singularValue_floor (A x).toLinearMap hγ
      (fun i hi => hfloor x hx i ((hrank x hx) ▸ hi))
  let T (x : X) : F →L[ℝ] E := if hx : x ∈ K then (hsection x hx).choose else 0
  refine ⟨γ⁻¹, inv_pos.mpr hγ, T, ?_⟩
  intro x hx
  simpa only [T, dif_pos hx] using (hsection x hx).choose_spec

#print axioms exists_uniform_range_section_of_constant_rank

end CriticalEmbedding.SignedPencils.P02
