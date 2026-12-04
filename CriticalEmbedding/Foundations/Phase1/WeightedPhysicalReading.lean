import CriticalEmbedding.Foundations.Phase1.PhysicalReading
import CriticalEmbedding.Foundations.Phase1.CovectorReading

/-!
# Mixed pencil readings in the prescribed metric

At the mark in TeX 1575 and 1927–1931, the mixed tensor defines a covector on
the original stress space. Its restriction to the true shape kernel is the
value of the pencil. In a right-null direction its unique row coefficient is
computed by the weighted Gram right inverse for the given metric.
-/

noncomputable section
open Filter GlobalEmbedding.Paper
open scoped Topology

namespace CriticalEmbedding.Phase1

variable {S V W : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The functional on arbitrary stresses given by the actual mixed contraction. -/
def mixedStressCovector (j : S ≃ₗ[ℝ] SymmetricSquare V) (ξ b : StrongDual ℝ V) :
    StrongDual ℝ S :=
  ξ.comp ((contractionKernelCovectorOperator j.toLinearMap) b)

@[simp] theorem mixedStressCovector_apply (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (ξ b : StrongDual ℝ V) (q : S) :
    mixedStressCovector j ξ b q = ξ (contractionKernelCovectorEval (j q) b) := rfl

/-- The pencil on the original normed spaces takes its values on the literal row kernel. -/
def normedMixedStressPencil (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (B : S →L[ℝ] W) (ξ : StrongDual ℝ V) :
    StrongDual ℝ V →L[ℝ] StrongDual ℝ B.ker :=
  ((ContinuousLinearMap.compL ℝ B.ker V ℝ) ξ).comp
    (contractionKernelCovectorOperator (j.toLinearMap.comp B.ker.subtype))

@[simp] theorem normedMixedStressPencil_apply (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (B : S →L[ℝ] W) (ξ b : StrongDual ℝ V) (q : B.ker) :
    normedMixedStressPencil j B ξ b q = mixedStressCovector j ξ b (q : S) := rfl

/-- The full continuous linear pencil agrees with the earlier Hilbert-space pencil. -/
theorem normedMixedStressPencil_eq_mixedStressPencil {T U : Type*}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    (j : T ≃ₗ[ℝ] SymmetricSquare V) (B : T →L[ℝ] U) (ξ : StrongDual ℝ V) :
    normedMixedStressPencil j B ξ = mixedStressPencil j B ξ := rfl

/-- The right kernel consists precisely of the mixed readings that vanish on every true stress. -/
theorem mem_normedMixedStressPencil_ker_iff (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (B : S →L[ℝ] W) (ξ b : StrongDual ℝ V) :
    b ∈ (normedMixedStressPencil j B ξ).ker ↔ ∀ q ∈ B.ker, mixedStressCovector j ξ b q = 0 := by
  constructor
  · intro hb q hq
    exact congrArg (fun a : StrongDual ℝ B.ker ↦ a ⟨q, hq⟩)
      (show normedMixedStressPencil j B ξ b = 0 from hb)
  · intro h
    change normedMixedStressPencil j B ξ b = 0
    ext q
    exact h q q.property

variable [FiniteDimensional ℝ W]

/-- A coefficient represents the marked mixed tensor exactly when it is the
covector obtained from the Gram right inverse in the chosen positive metric. -/
theorem mixedStressCovector_coefficient_iff (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (B : S →L[ℝ] W) (hs : Function.Surjective B)
    (H : S ≃L[ℝ] StrongDual ℝ S) (hH : ∀ q : S, q ≠ 0 → 0 < H q q)
    (ξ b : StrongDual ℝ V) (hb : b ∈ (normedMixedStressPencil j B ξ).ker)
    (e : StrongDual ℝ W) :
    e.comp B = mixedStressCovector j ξ b ↔
      e = metricRowCoefficient H B (mixedStressCovector j ξ b) := by
  have hc := metricRowCoefficient_comp H hH B hs (mixedStressCovector j ξ b)
    ((mem_normedMixedStressPencil_ker_iff j B ξ b).mp hb)
  constructor
  · intro he
    ext w
    obtain ⟨q, rfl⟩ := hs w
    exact (congrArg (fun L : StrongDual ℝ S ↦ L q) he).trans
      (congrArg (fun L : StrongDual ℝ S ↦ L q) hc).symm
  · rintro rfl
    exact hc

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The same marked coefficient reads the material derivative for every
differentiable local continuation in the moving true kernel. -/
theorem metricRowCoefficient_mixedStress_derivative (j : S ≃ₗ[ℝ] SymmetricSquare V)
    (B : X → S →L[ℝ] W) (Q : X → S) {x : X}
    (hB : DifferentiableAt ℝ B x) (hQ : DifferentiableAt ℝ Q x)
    (hzero : (fun y ↦ B y (Q y)) =ᶠ[𝓝 x] fun _ ↦ 0)
    (hs : Function.Surjective (B x))
    (H : S ≃L[ℝ] StrongDual ℝ S) (hH : ∀ q : S, q ≠ 0 → 0 < H q q)
    (ξ b : StrongDual ℝ V) (hb : b ∈ (normedMixedStressPencil j (B x) ξ).ker) (k : X) :
    -ξ (((fderiv ℝ (fun y ↦ contractionKernelCovectorEval (j (Q y))) x) k) b) =
      metricRowCoefficient H (B x) (mixedStressCovector j ξ b) (fderiv ℝ B x k (Q x)) := by
  rw [fderiv_stress_contraction_apply j Q hQ]
  exact metricRowCoefficient_kernel_section_reading B Q hB hQ hzero H hH hs
    (mixedStressCovector j ξ b) ((mem_normedMixedStressPencil_ker_iff j (B x) ξ b).mp hb) k

end CriticalEmbedding.Phase1
