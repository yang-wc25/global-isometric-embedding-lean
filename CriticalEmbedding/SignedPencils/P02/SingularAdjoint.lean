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

private theorem exists_rangeRestrict_section (A : E →ₗ[ℝ] F) :
    ∃ R : A.range →ₗ[ℝ] E, ∀ u, A.rangeRestrict (R u) = u := by
  obtain ⟨R, hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (fun y => by
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩))
  exact ⟨R, fun u => DFunLike.congr_fun hR u⟩

/-- The orthogonal range section of `A` lifts the range projection through `A` and
takes the representative orthogonal to its kernel. -/
noncomputable def orthogonalRangeSection (A : E →ₗ[ℝ] F) : F →L[ℝ] E :=
  A.kerᗮ.starProjection.comp
    ((exists_rangeRestrict_section A).choose.toContinuousLinearMap.comp
      A.range.orthogonalProjectionOnto)

theorem orthogonalRangeSection_mem_ker_orthogonal (A : E →ₗ[ℝ] F) (f : F) :
    orthogonalRangeSection A f ∈ A.kerᗮ :=
  A.kerᗮ.starProjection_apply_mem _

theorem apply_orthogonalRangeSection (A : E →ₗ[ℝ] F) (f : F) :
    A (orthogonalRangeSection A f) = A.range.starProjection f := by
  let R := (exists_rangeRestrict_section A).choose
  let u := A.range.orthogonalProjectionOnto f
  have hker : A (A.ker.starProjection (R u)) = 0 :=
    LinearMap.mem_ker.mp (A.ker.starProjection_apply_mem (R u))
  have hback : A.rangeRestrict (R u) = u := (exists_rangeRestrict_section A).choose_spec u
  change A (A.kerᗮ.starProjection (R u)) = _
  rw [Submodule.starProjection_orthogonal_val, map_sub, hker, sub_zero]
  exact congrArg Subtype.val hback

private theorem orthogonalRangeSection_eq_of_lift (A : E →ₗ[ℝ] F) (f : F) (u : E)
    (hu : u ∈ A.kerᗮ) (hback : A u = A.range.starProjection f) :
    orthogonalRangeSection A f = u := by
  have hker : orthogonalRangeSection A f - u ∈ A.ker :=
    LinearMap.mem_ker.mpr (by rw [map_sub, apply_orthogonalRangeSection, hback, sub_self])
  have horth := A.kerᗮ.sub_mem (orthogonalRangeSection_mem_ker_orthogonal A f) hu
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
    ((A.ker.mem_orthogonal _).mp horth _ hker))

/-- Scaling the row by a nonzero real scalar scales its orthogonal range section
by the inverse scalar. -/
theorem orthogonalRangeSection_smul (A : E →ₗ[ℝ] F) {a : ℝ} (ha : a ≠ 0) :
    orthogonalRangeSection (a • A) = a⁻¹ • orthogonalRangeSection A := by
  have hker : (a • A).ker = A.ker := by
    ext x
    change a • A x = 0 ↔ A x = 0
    simp [ha]
  have hrange : (a • A).range = A.range := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact A.range.smul_mem a ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      refine ⟨a⁻¹ • x, ?_⟩
      change a • A (a⁻¹ • x) = A x
      rw [map_smul, smul_smul, mul_inv_cancel₀ ha, one_smul]
  apply ContinuousLinearMap.ext
  intro f
  change orthogonalRangeSection (a • A) f = a⁻¹ • orthogonalRangeSection A f
  apply orthogonalRangeSection_eq_of_lift (a • A) f
  · rw [hker]
    exact A.kerᗮ.smul_mem _ (orthogonalRangeSection_mem_ker_orthogonal A f)
  · calc
      (a • A) (a⁻¹ • orthogonalRangeSection A f) = A.range.starProjection f := by
        change a • A (a⁻¹ • orthogonalRangeSection A f) = A.range.starProjection f
        rw [map_smul, smul_smul, mul_inv_cancel₀ ha, one_smul, apply_orthogonalRangeSection]
      _ = (a • A).range.starProjection f :=
        (congrArg (fun K : Submodule ℝ F => K.starProjection f) hrange).symm

theorem norm_orthogonalRangeSection_le_of_singularValue_floor (A : E →ₗ[ℝ] F) {γ : ℝ}
    (hγ : 0 < γ) (hfloor : ∀ i < finrank ℝ A.range, γ ≤ A.singularValues i) :
    ‖orthogonalRangeSection A‖ ≤ γ⁻¹ := by
  apply (orthogonalRangeSection A).opNorm_le_bound (inv_nonneg.mpr hγ.le)
  intro f
  by_cases hz : finrank ℝ A.range = 0
  · have hbot : A.range = ⊥ := Submodule.finrank_eq_zero.mp hz
    have hu (u : A.range) : u = 0 := by
      apply Subtype.ext
      have h : (u : F) ∈ (⊥ : Submodule ℝ F) := hbot.le u.property
      change (u : F) = 0 at h
      exact h
    have hzero : orthogonalRangeSection A f = 0 := by
      change A.kerᗮ.starProjection
        ((exists_rangeRestrict_section A).choose (A.range.orthogonalProjectionOnto f)) = 0
      rw [hu (A.range.orthogonalProjectionOnto f), map_zero, map_zero]
    rw [hzero, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hγ.le) (norm_nonneg f)
  have hr : 0 < finrank ℝ A.range := Nat.pos_of_ne_zero hz
  let T := orthogonalRangeSection A
  have hbound : γ * ‖T f‖ ≤ ‖f‖ := calc
    γ * ‖T f‖ ≤ A.singularValues (finrank ℝ A.range - 1) * ‖T f‖ :=
      mul_le_mul_of_nonneg_right (hfloor _ (by omega)) (norm_nonneg _)
    _ ≤ ‖A (T f)‖ := singularValue_mul_norm_le_of_mem_ker_orthogonal A hr (T f)
      (orthogonalRangeSection_mem_ker_orthogonal A f)
    _ = ‖A.range.starProjection f‖ :=
      congrArg (fun y : F => ‖y‖) (apply_orthogonalRangeSection A f)
    _ ≤ ‖f‖ := A.range.norm_starProjection_apply_le f
  calc
    ‖T f‖ ≤ ‖f‖ / γ := (le_div_iff₀ hγ).mpr (by simpa [mul_comm] using hbound)
    _ = γ⁻¹ * ‖f‖ := by rw [div_eq_mul_inv, mul_comm]

/-- A lower bound on the positive singular values gives a controlled section on the actual
range. Its extension to the whole target first takes the orthogonal projection onto that range. -/
theorem exists_bounded_range_section_of_singularValue_floor (A : E →ₗ[ℝ] F) {γ : ℝ}
    (hγ : 0 < γ) (hfloor : ∀ i < finrank ℝ A.range, γ ≤ A.singularValues i) :
    ∃ T : F →L[ℝ] E, (∀ f, A (T f) = A.range.starProjection f) ∧ ‖T‖ ≤ γ⁻¹ :=
  ⟨orthogonalRangeSection A, apply_orthogonalRangeSection A,
    norm_orthogonalRangeSection_le_of_singularValue_floor A hγ hfloor⟩

#print axioms exists_bounded_range_section_of_singularValue_floor

/-- On a compact constant-rank family the orthogonal range sections admit a common price. -/
theorem exists_uniform_orthogonalRangeSection_bound_of_constant_rank
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (A : X → E →L[ℝ] F) (hA : ContinuousOn A K) {r : ℕ}
    (hrank : ∀ x ∈ K, finrank ℝ (A x).toLinearMap.range = r) :
    ∃ price : ℝ, 0 < price ∧ ∀ x ∈ K, ‖orthogonalRangeSection (A x).toLinearMap‖ ≤ price := by
  obtain ⟨γ, hγ, hfloor⟩ := exists_uniform_singularValue_floor_of_constant_rank hK A hA hrank
  refine ⟨γ⁻¹, inv_pos.mpr hγ, ?_⟩
  intro x hx
  exact norm_orthogonalRangeSection_le_of_singularValue_floor (A x).toLinearMap hγ
    (fun i hi => hfloor x hx i ((hrank x hx) ▸ hi))

/-- Choose sections for a continuous family of constant rank on a compact set, with one
operator-norm bound for the entire set. Each section solves in the range of its own operator. -/
theorem exists_uniform_range_section_of_constant_rank
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (A : X → E →L[ℝ] F) (hA : ContinuousOn A K) {r : ℕ}
    (hrank : ∀ x ∈ K, finrank ℝ (A x).toLinearMap.range = r) :
    ∃ price : ℝ, 0 < price ∧ ∃ T : X → F →L[ℝ] E, ∀ x ∈ K,
      (∀ f, A x (T x f) = (A x).toLinearMap.range.starProjection f) ∧ ‖T x‖ ≤ price := by
  obtain ⟨price, hp, hbound⟩ := exists_uniform_orthogonalRangeSection_bound_of_constant_rank
    hK A hA hrank
  exact ⟨price, hp, fun x => orthogonalRangeSection (A x).toLinearMap, fun x hx =>
    ⟨apply_orthogonalRangeSection (A x).toLinearMap, hbound x hx⟩⟩

#print axioms exists_uniform_range_section_of_constant_rank

/-- Row and right-inverse norm bounds determine one compact set of surjective rows. -/
theorem exists_compact_surjective_set_of_bounded_rightInverses
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (M R : ℝ) :
    ∃ K : Set (E →L[ℝ] F), IsCompact K ∧ (∀ A ∈ K, Function.Surjective A) ∧
      ∀ (A : E →L[ℝ] F) (U : F →L[ℝ] E), ‖A‖ ≤ M → ‖U‖ ≤ R →
        A.comp U = ContinuousLinearMap.id ℝ F → A ∈ K := by
  let pairs : Set ((E →L[ℝ] F) × (F →L[ℝ] E)) :=
    (Metric.closedBall 0 M).prod (Metric.closedBall 0 R) ∩
      {p | p.1.comp p.2 = ContinuousLinearMap.id ℝ F}
  have closed : IsClosed {p : (E →L[ℝ] F) × (F →L[ℝ] E) |
      p.1.comp p.2 = ContinuousLinearMap.id ℝ F} :=
    isClosed_eq (continuous_fst.clm_comp continuous_snd) continuous_const
  have compact : IsCompact pairs :=
    ((isCompact_closedBall _ M).prod (isCompact_closedBall _ R)).inter_right closed
  refine ⟨Set.image Prod.fst pairs, compact.image continuous_fst, ?_, ?_⟩
  · rintro A ⟨p,hp,he⟩ y
    have right : p.1.comp p.2 = ContinuousLinearMap.id ℝ F := hp.2
    refine ⟨p.2 y, ?_⟩
    rw [← he]
    exact DFunLike.congr_fun right y
  · intro A U hA hU right
    refine ⟨(A,U), ⟨⟨?_, ?_⟩, right⟩, rfl⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hA
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hU

end CriticalEmbedding.SignedPencils.P02
