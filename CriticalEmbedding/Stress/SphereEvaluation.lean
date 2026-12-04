import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.StdBasis

/-!
# Sphere-tangent evaluation of the actual coefficient operator

For a coefficient A : D →ₗ[ℝ] E and an orthonormal energy basis of D, the
Frobenius tangent equation is the sum of the column pairings against A.
A prescribed restriction to S can be lifted into this tangent hyperplane
when the rank of A exceeds the dimension of S. The correction uses a
vector v perpendicular to S with A v ≠ 0, whose existence follows from
this rank inequality. In the four energy coordinates, take D to be
EuclideanSpace ℝ (Fin 4) with its basisFun.
-/

noncomputable section

namespace CriticalEmbedding.Stress

open scoped InnerProductSpace BigOperators

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι]

/-- The radial functional of the sum-of-squared-column-norms energy, divided by two. -/
def coefficientRadial (e : OrthonormalBasis ι ℝ D) (A : D →ₗ[ℝ] E) :
    (D →ₗ[ℝ] E) →ₗ[ℝ] ℝ where
  toFun H := ∑ i, ⟪A (e i), H (e i)⟫_ℝ
  map_add' H J := by simp [inner_add_right, Finset.sum_add_distrib]
  map_smul' t H := by simp [real_inner_smul_right, Finset.mul_sum]

/-- The radial value of the rank-one change x ↦ ⟪v,x⟫ w is ⟪A v,w⟫. -/
theorem coefficientRadial_rankOne (e : OrthonormalBasis ι ℝ D) (A : D →ₗ[ℝ] E)
    (v : D) (w : E) :
    coefficientRadial e A ((innerₗ D v).smulRight w) = ⟪A v, w⟫_ℝ := by
  have expand : ∑ i, ⟪e i, v⟫_ℝ • A (e i) = A v := by
    simpa only [map_sum, map_smul] using congrArg A (e.sum_repr' v)
  change (∑ i, ⟪A (e i), ⟪v, e i⟫_ℝ • w⟫_ℝ) = _
  calc
    _ = ∑ i, ⟪⟪e i, v⟫_ℝ • A (e i), w⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm v (e i)]
    _ = ⟪∑ i, ⟪e i, v⟫_ℝ • A (e i), w⟫_ℝ := (sum_inner _ _ _).symm
    _ = ⟪A v, w⟫_ℝ := by rw [expand]

/-- An orthogonal transition of the target fiber preserves the radial equation
and takes every chosen reading to its transported value, with the same H. -/
theorem coefficient_readings_on_overlap {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (U : E ≃ₗᵢ[ℝ] E') (e : OrthonormalBasis ι ℝ D) (A H : D →ₗ[ℝ] E) :
    coefficientRadial e (U.toLinearEquiv.toLinearMap.comp A)
      (U.toLinearEquiv.toLinearMap.comp H) = coefficientRadial e A H ∧
    ∀ r : D, (U.toLinearEquiv.toLinearMap.comp H) r = U (H r) := by
  constructor
  · change (∑ i, ⟪U (A (e i)), U (H (e i))⟫_ℝ) = ∑ i, ⟪A (e i), H (e i)⟫_ℝ
    exact Finset.sum_congr rfl fun i _ => U.inner_map_map _ _
  · intro r
    rfl

variable [FiniteDimensional ℝ D]

/-- If A vanishes on Sᗮ, its image is the image of S and has dimension at most dim S. -/
theorem exists_nonzero_on_orthogonal (A : D →ₗ[ℝ] E) (S : Submodule ℝ D)
    (hr : Module.finrank ℝ S < Module.finrank ℝ A.range) :
    ∃ v ∈ Sᗮ, A v ≠ 0 := by
  by_contra hn
  have hz (v : D) (hv : v ∈ Sᗮ) : A v = 0 := by
    by_contra hnz
    exact hn ⟨v, hv, hnz⟩
  have himage : A.range = S.map A := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨s, hs, z, hzS, hx⟩ := S.exists_add_mem_mem_orthogonal x
      exact ⟨s, hs, by rw [hx, map_add, hz z hzS, add_zero]⟩
    · rintro _ ⟨s, _, rfl⟩
      exact ⟨s, rfl⟩
  rw [himage] at hr
  exact (not_lt_of_ge (Submodule.finrank_map_le A S)) hr

/-- The rank hypothesis alone supplies a correction which fixes every reading on S. -/
theorem exists_tangent_extension (e : OrthonormalBasis ι ℝ D) (A : D →ₗ[ℝ] E)
    (S : Submodule ℝ D) (hr : Module.finrank ℝ S < Module.finrank ℝ A.range)
    (f : S →ₗ[ℝ] E) :
    ∃ H : D →ₗ[ℝ] E, coefficientRadial e A H = 0 ∧ ∀ x : S, H x = f x := by
  obtain ⟨v, hv, hAv⟩ := exists_nonzero_on_orthogonal A S hr
  let N := (innerₗ D v).smulRight (A v)
  let H₀ := f.comp S.orthogonalProjectionOnto.toLinearMap
  let L := coefficientRadial e A
  have hLN : L N ≠ 0 := by
    change coefficientRadial e A ((innerₗ D v).smulRight (A v)) ≠ 0
    rw [coefficientRadial_rankOne]
    exact (real_inner_self_pos.mpr hAv).ne'
  refine ⟨H₀ - (L H₀ / L N) • N, ?_, ?_⟩
  · change L (H₀ - (L H₀ / L N) • N) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hLN, sub_self]
  · intro x
    have hNx : N x = 0 := by
      change ⟪v, (x : D)⟫_ℝ • A v = 0
      rw [(S.mem_orthogonal' v).mp hv x x.property, zero_smul]
    change H₀ x - (L H₀ / L N) • N x = f x
    rw [hNx, smul_zero, sub_zero]
    change f (S.orthogonalProjectionOnto x) = f x
    rw [S.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Independent readings in fewer directions than the coefficient rank vary freely
within the Frobenius tangent. Values are prescribed on the same operator H. -/
theorem exists_tangent_evaluations {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis ι ℝ D) (A : D →ₗ[ℝ] E) (r : κ → D)
    (hi : LinearIndependent ℝ r) (hr : Fintype.card κ < Module.finrank ℝ A.range)
    (value : κ → E) :
    ∃ H : D →ₗ[ℝ] E, coefficientRadial e A H = 0 ∧ ∀ i, H (r i) = value i := by
  classical
  let S := Submodule.span ℝ (Set.range r)
  have hdim : Module.finrank ℝ S ≤ Fintype.card κ := finrank_range_le_card (R := ℝ) r
  let f : S →ₗ[ℝ] E := (Finsupp.linearCombination ℝ value).comp hi.repr
  obtain ⟨H, hH, hres⟩ := exists_tangent_extension e A S (hdim.trans_lt hr) f
  refine ⟨H, hH, fun i => ?_⟩
  let x : S := ⟨r i, Submodule.subset_span (Set.mem_range_self i)⟩
  calc
    H (r i) = f x := hres x
    _ = Finsupp.linearCombination ℝ value (hi.repr x) := rfl
    _ = value i := by rw [hi.repr_eq_single i x rfl, Finsupp.linearCombination_single, one_smul]

/-- Both readings of the four-column coefficient, in the exact energy coordinates
used for its prescribed sphere. This applies to an evaluation column and its derivative. -/
theorem exists_fourColumn_double_reading (A : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (r : Fin 2 → EuclideanSpace ℝ (Fin 4)) (hi : LinearIndependent ℝ r)
    (hr : 3 ≤ Module.finrank ℝ A.range) (value : Fin 2 → E) :
    ∃ H : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      (∑ i : Fin 4, ⟪A (EuclideanSpace.single i 1), H (EuclideanSpace.single i 1)⟫_ℝ) = 0
      ∧ ∀ i, H (r i) = value i := by
  have htwo : Fintype.card (Fin 2) < Module.finrank ℝ A.range := by
    rw [Fintype.card_fin]
    exact hr
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  obtain ⟨H, hH, hv⟩ := exists_tangent_evaluations e A r hi htwo value
  refine ⟨H, ?_, hv⟩
  change (∑ i, ⟪A (e i), H (e i)⟫_ℝ) = 0 at hH
  simpa only [e, EuclideanSpace.basisFun_apply] using hH

section Assembly

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {I : Type*} [Fintype I]

/-- The pointwise measurements separate stresses, so every linear map on W
factors through their joint reading. Expanding in the actual named coordinates
gives the coefficient vectors of the tensor sum. -/
theorem exists_tensor_sum_of_detects (t : I → W →ₗ[ℝ] ℝ)
    (ht : ∀ w, (∀ i, t i w = 0) → w = 0) (C : W →ₗ[ℝ] E) :
    ∃ v : I → E, ∀ w, ∑ i, t i w • v i = C w := by
  classical
  let T : W →ₗ[ℝ] (I → ℝ) := LinearMap.pi t
  have hker : LinearMap.ker T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hw' : T w = 0 := hw
    exact ht w (fun i => congrFun hw' i)
  obtain ⟨R, hR⟩ := T.exists_leftInverse_of_injective hker
  let F := C.comp R
  let b := Pi.basisFun ℝ I
  refine ⟨fun i => F (b i), fun w => ?_⟩
  have he : ∑ i, t i w • b i = T w := by
    simpa only [b, T, Pi.basisFun_repr, LinearMap.pi_apply] using (Pi.basisFun ℝ I).sum_repr (T w)
  have hw : R (T w) = w := LinearMap.congr_fun hR w
  calc
    ∑ i, t i w • F (b i) = F (T w) := by
      simpa only [map_sum, map_smul] using congrArg F he
    _ = C w := by
      change C (R (T w)) = C w
      rw [hw]

end Assembly

/-- On the actual stress fiber with a named masked-row Gram floor, every
compression variation and every derivative reading at that same mark can be
prescribed simultaneously using Frobenius-tangent four-column coefficients. -/
theorem exists_compression_tangent_of_gram_floor {W I : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype I]
    (t : I → W →ₗ[ℝ] ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hfloor : ∀ w, κ * ‖w‖ ^ 2 ≤ ∑ i, (t i w) ^ 2)
    (A : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
    (r : I → Fin 2 → EuclideanSpace ℝ (Fin 4))
    (hlin : ∀ i, LinearIndependent ℝ (r i)) (hr : ∀ i, 3 ≤ Module.finrank ℝ (A i).range)
    (C : W →ₗ[ℝ] E) (derivValue : I → E) :
    ∃ H : I → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E,
      (∀ i, (∑ a : Fin 4, ⟪A i (EuclideanSpace.single a 1),
                              H i (EuclideanSpace.single a 1)⟫_ℝ) = 0) ∧
      (∀ w, ∑ i, t i w • H i (r i 0) = C w) ∧
      ∀ i, H i (r i 1) = derivValue i := by
  classical
  have ht (w : W) (hw : ∀ i, t i w = 0) : w = 0 := by
    by_contra hn
    have hpos : 0 < κ * ‖w‖ ^ 2 := mul_pos hκ (pow_pos (norm_pos_iff.mpr hn) 2)
    exact (not_le_of_gt hpos) (by simpa [hw] using hfloor w)
  obtain ⟨v, hv⟩ := exists_tensor_sum_of_detects t ht C
  choose H hH hvalue using fun i =>
    exists_fourColumn_double_reading (A i) (r i) (hlin i) (hr i) ![v i, derivValue i]
  refine ⟨H, hH, ?_, fun i => hvalue i 1⟩
  intro w
  calc
    ∑ i, t i w • H i (r i 0) = ∑ i, t i w • v i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show H i (r i 0) = v i from hvalue i 0]
    _ = C w := hv w

#print axioms exists_tensor_sum_of_detects
#print axioms exists_compression_tangent_of_gram_floor
#print axioms coefficient_readings_on_overlap
#print axioms coefficientRadial_rankOne
#print axioms exists_nonzero_on_orthogonal
#print axioms exists_tangent_extension
#print axioms exists_tangent_evaluations
#print axioms exists_fourColumn_double_reading

end CriticalEmbedding.Stress
