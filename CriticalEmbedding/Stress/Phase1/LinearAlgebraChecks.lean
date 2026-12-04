import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Ring

/-! Isolated phase-one checks for the coefficient-sphere and incidence computations. -/

namespace CriticalEmbedding.Stress.Phase1

open scoped InnerProductSpace

section Sphere

variable {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- A null direction with nonzero radial pairing corrects any lift to a sphere tangent. -/
theorem tangent_preimage (T : F →ₗ[ℝ] G) (hT : Function.Surjective T)
    (a b : F) (hb : T b = 0) (hab : ⟪a, b⟫_ℝ ≠ 0) (v : G) :
    ∃ u : F, T u = v ∧ ⟪a, u⟫_ℝ = 0 := by
  obtain ⟨u₀, hu₀⟩ := hT v
  refine ⟨u₀ - (⟪a, u₀⟫_ℝ / ⟪a, b⟫_ℝ) • b, ?_, ?_⟩
  · simp [hu₀, hb]
  · rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hab, sub_self]

/-- Rotation generator on the vector space of entire coefficients with its energy inner product. -/
noncomputable def skewGenerator (a v : F) : F →ₗ[ℝ] F :=
  (⟪a, a⟫_ℝ)⁻¹ • ((innerₗ F a).smulRight v - (innerₗ F v).smulRight a)

theorem skewGenerator_apply (a v x : F) :
    skewGenerator a v x = (⟪a, a⟫_ℝ)⁻¹ • (⟪a, x⟫_ℝ • v - ⟪v, x⟫_ℝ • a) := rfl

theorem skewGenerator_at (a v : F) (ha : a ≠ 0) (hv : ⟪v, a⟫_ℝ = 0) :
    skewGenerator a v a = v := by
  have hnorm : ⟪a, a⟫_ℝ ≠ 0 := (real_inner_self_pos.mpr ha).ne'
  rw [skewGenerator_apply, hv, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hnorm, one_smul]

theorem skewGenerator_antisymmetric (a v x y : F) :
    ⟪skewGenerator a v x, y⟫_ℝ = -⟪x, skewGenerator a v y⟫_ℝ := by
  simp only [skewGenerator_apply, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right]
  rw [real_inner_comm x v, real_inner_comm x a]
  ring

end Sphere

section Incidence

variable {A B D : Type*} [AddCommGroup A] [Module ℝ A]
  [AddCommGroup B] [Module ℝ B] [AddCommGroup D] [Module ℝ D]

/-- A projected tangent lifts uniquely precisely when its image lies in the mark image. -/
theorem unique_mark_tangent_iff (P : A →ₗ[ℝ] D) (Q : B →ₗ[ℝ] D)
    (hQ : Function.Injective Q) (a : A) :
    (∃! b : B, P a + Q b = 0) ↔ P a ∈ LinearMap.range Q := by
  constructor
  · rintro ⟨b, hb, _⟩
    exact ⟨-b, by rw [map_neg, eq_neg_of_add_eq_zero_right hb, neg_neg]⟩
  · rintro ⟨b, hb⟩
    refine ⟨-b, ?_, ?_⟩
    · change P a + Q (-b) = 0
      rw [map_neg, hb, add_neg_cancel]
    · intro c hc
      apply hQ
      rw [map_neg, hb]
      exact eq_neg_of_add_eq_zero_right hc

/-- The normal quotient on a simple-root incidence is the mark cokernel. -/
theorem incidence_normal_quotient (P : A →ₗ[ℝ] D) (Q : B →ₗ[ℝ] D)
    (hP : Function.Surjective P) :
    ∃ e : (A ⧸ ((LinearMap.range Q).comap P)) ≃ₗ[ℝ] (D ⧸ LinearMap.range Q),
      ∀ a : A, e (Submodule.Quotient.mk a) = Submodule.Quotient.mk (P a) := by
  let f := (LinearMap.range Q).mkQ.comp P
  have hf : Function.Surjective f := (LinearMap.range Q).mkQ_surjective.comp hP
  have hker : LinearMap.ker f = (LinearMap.range Q).comap P := by
    simp only [f, LinearMap.ker_comp, Submodule.ker_mkQ]
  rw [← hker]
  exact ⟨f.quotKerEquivOfSurjective hf, fun a => f.quotKerEquivOfSurjective_apply_mk hf a⟩

end Incidence

end CriticalEmbedding.Stress.Phase1

#print axioms CriticalEmbedding.Stress.Phase1.tangent_preimage
#print axioms CriticalEmbedding.Stress.Phase1.skewGenerator_apply
#print axioms CriticalEmbedding.Stress.Phase1.skewGenerator_at
#print axioms CriticalEmbedding.Stress.Phase1.skewGenerator_antisymmetric
#print axioms CriticalEmbedding.Stress.Phase1.unique_mark_tangent_iff
#print axioms CriticalEmbedding.Stress.Phase1.incidence_normal_quotient
