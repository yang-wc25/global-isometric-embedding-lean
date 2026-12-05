import CriticalEmbedding.NewBatch10.StableBundleRestriction
import CriticalEmbedding.NewBatch10.ProjectedStableInverse

/-!
# Independent checks for oblique stable splittings

The projected injection can have a different Gram form from the original
injection. The test below computes the loss in a unit tangent direction plus
one unit component along a named line. It uses both actual projection operators.
-/

noncomputable section

open Manifold Bundle
open scoped ContDiff

namespace CriticalEmbedding.NewBatch10.Checks

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Exact Gram error incurred when removing a pair of orthonormal directions
from arbitrary input vectors of the original stable trivialization. -/
theorem twoNormalProjection_gram (a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : inner ℝ a b = 0) (x y : V) :
    inner ℝ (twoNormalProjection a b x) (twoNormalProjection a b y) =
      inner ℝ x y - inner ℝ a x * inner ℝ a y - inner ℝ b x * inner ℝ b y := by
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hba : inner ℝ b a = 0 := (real_inner_comm _ _).trans hab
  simp only [twoNormalProjection_apply a b hab, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, haa, hbb, hab, hba]
  rw [real_inner_comm x a, real_inner_comm x b]
  ring

/-- When `w` lies in the common perpendicular, projecting `a+w` through
both columns removes exactly one unit from its squared Euclidean norm. -/
theorem oblique_gram_loss (a b w : V) (ha : ‖a‖ = 1)
    (haw : inner ℝ a w = 0) (hbw : inner ℝ b w = 0) :
    twoNormalProjection a b (a+w) = w ∧
      inner ℝ (a+w) (a+w) = 1 + inner ℝ w w := by
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hwa : inner ℝ w a = 0 := (real_inner_comm _ _).trans haw
  constructor
  · have hp : unitNormalProjection a (a+w) = w := by
      change a+w - inner ℝ a (a+w) • a = w
      rw [inner_add_right, haa, haw, add_zero, one_smul]
      abel
    change unitNormalProjection b (unitNormalProjection a (a+w)) = w
    rw [hp]
    change w - inner ℝ b w • b = w
    rw [hbw, zero_smul, sub_zero]
  · simp only [inner_add_left, inner_add_right, haa, haw, hwa, add_zero, zero_add]

/-- The oblique tangent line `t ↦ t(e₀+e₂)` is jointly injective with the
two named columns, although its squared unit speed falls from two to one. -/
theorem oblique_stable_splitting_example :
    let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
    let y := e 0 + e 2
    Function.Injective (fun q : ℝ × ℝ × ℝ ↦ q.1 • y + q.2.1 • e 0 + q.2.2 • e 1) ∧
    inner ℝ y y = 2 ∧ inner ℝ (twoNormalProjection (e 0) (e 1) y)
      (twoNormalProjection (e 0) (e 1) y) = 1 := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
  have ho : Orthonormal ℝ e := EuclideanSpace.orthonormal_single
  have hp := oblique_gram_loss (e 0) (e 1) (e 2) (ho.norm_eq_one _)
    (ho.inner_eq_zero (by decide)) (ho.inner_eq_zero (by decide))
  change Function.Injective (fun q : ℝ × ℝ × ℝ ↦ q.1 • (e 0 + e 2) + q.2.1 • e 0 + q.2.2 • e 1) ∧ _
  constructor
  · intro x y h
    have coord (i : Fin 3) := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z i) h
    have h₀ := coord 0
    have h₁ := coord 1
    have h₂ := coord 2
    simp [e] at h₀ h₁ h₂
    exact Prod.ext h₂ (Prod.ext (by linarith) h₁)
  · change inner ℝ (e 0 + e 2) (e 0 + e 2) = 2 ∧ _
    have ht : inner ℝ (e 2) (e 2) = 1 := by rw [real_inner_self_eq_norm_sq, ho.norm_eq_one, one_pow]
    constructor
    · rw [hp.2, ht]; norm_num
    · change inner ℝ (twoNormalProjection (e 0) (e 1) (e 0 + e 2))
        (twoNormalProjection (e 0) (e 1) (e 0 + e 2)) = 1
      rw [hp.1, ht]

/-- From the one supplied stable trivialization, recover the actual projected
tangent family and its total-space smoothness without any global tangent frame. -/
example {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] {U : M → Type*} [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)]
    (e : (x : M) → ((TangentSpace 𝓘(ℝ, E n) x × U x) × (ℝ × ℝ)) ≃ₗ[ℝ] E N)
    (he : ContMDiff ((𝓘(ℝ, E n)).tangent.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, E N) ∞
      (stableTangentRestriction e)) :
    ∃ (a b : M → E N) (A : (x : M) → TangentSpace 𝓘(ℝ, E n) x →L[ℝ] E N),
      (∀ x, A x = (twoNormalProjection (a x) (b x)).comp
        (stableTangentPart (e x)).toContinuousLinearMap) ∧
      ContMDiff (𝓘(ℝ, E n)).tangent 𝓘(ℝ, E N) ∞
        (fun z : TangentBundle 𝓘(ℝ, E n) M ↦ A z.proj z.2) ∧
      ∀ x, Function.Injective (A x) := by
  obtain ⟨a, b, A, _, _, _, _, hs, hsame, hi, _⟩ :=
    exists_orthogonal_tangent_data_of_stable_trivialization e he
  exact ⟨a, b, A, hsame, hs, hi⟩

#print axioms oblique_gram_loss
#print axioms twoNormalProjection_gram
#print axioms oblique_stable_splitting_example

#print axioms unitNormalProjection
#print axioms unitNormalProjection_eq_starProjection
#print axioms unitNormalProjection_range
#print axioms unitNormalProjection_mem
#print axioms unitNormalProjection_idempotent
#print axioms unitNormalProjection_eq_self
#print axioms unitNormalProjection_ker
#print axioms unitNormalProjection_comp_injective
#print axioms unitNormalProjection_range_comp
#print axioms unitNormalProjection_left_injective
#print axioms unitNormalProjection_left_range
#print axioms projectedStableEquiv
#print axioms projectedStableEquiv_apply
#print axioms contMDiff_unitNormalProjection

#print axioms twoNormalProjection
#print axioms twoNormalProjection_apply
#print axioms twoNormalProjection_range
#print axioms twoNormalProjection_ker
#print axioms twoNormalProjection_comp_injective
#print axioms contMDiff_twoNormalProjection

#print axioms exists_smooth_orthonormal_twoFrame

#print axioms jointStableMap
#print axioms jointStableMap_left_injective
#print axioms jointStableMap_columns_independent
#print axioms jointStableMap_transverse
#print axioms stableTangentPart
#print axioms stableFirstColumn
#print axioms stableSecondColumn
#print axioms stable_jointStableMap_apply
#print axioms stable_jointStableMap_injective

#print axioms exists_smooth_transverse_tangent_data

#print axioms stableTangentRestriction
#print axioms smooth_stable_columns_and_tangent
#print axioms exists_orthogonal_tangent_data_of_stable_trivialization

#print axioms stableSummandInclusion
#print axioms contMDiff_stableSummandInclusion
#print axioms contMDiff_stableTangentRestriction_of_full

#print axioms stableFst_projection
#print axioms projectedStableEquiv_symm_apply
#print axioms projectedStableContinuousEquiv
#print axioms projectedStableContinuousEquiv_apply
#print axioms projectedStableContinuousEquiv_symm_apply
#print axioms contMDiff_projectedStableInverse_eval

end CriticalEmbedding.NewBatch10.Checks
