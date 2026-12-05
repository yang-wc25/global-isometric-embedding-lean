module

public import CriticalEmbedding.NewBatch01.SchurCoordinateGerm
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Prod

/-!
# A genuine homogeneous quadratic in an affine projective chart

In coordinates adapted to a nonzero high-node covector the affine chart is
`x ↦ (1,x)`. Its constant, linear and quadratic parts are all constructed from
the same original homogeneous quadratic form. Vanishing of the chart polynomial
therefore implies vanishing in the whole ambient vector space.
-/

@[expose] public noncomputable section

open scoped Matrix.Norms.Frobenius

namespace CriticalEmbedding.NewBatch01

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def projectiveLinearPart (Q : QuadraticForm ℝ (ℝ × V)) : V →ₗ[ℝ] ℝ :=
  (Q.polarBilin (1, 0)).comp (LinearMap.inr ℝ ℝ V)

def projectiveQuadraticPart (Q : QuadraticForm ℝ (ℝ × V)) : QuadraticForm ℝ V :=
  Q.comp (LinearMap.inr ℝ ℝ V)

/-- The entire homogeneous quadratic is recovered from its affine chart parts. -/
theorem projectiveQuadratic_expand (Q : QuadraticForm ℝ (ℝ × V)) (t : ℝ) (x : V) :
    Q (t, x) = (t * t) * Q (1, 0) + t * projectiveLinearPart Q x +
      projectiveQuadraticPart Q x := by
  have hp : (t, x) = t • ((1 : ℝ), (0 : V)) + ((0 : ℝ), x) := by
    ext <;> simp
  rw [hp, QuadraticMap.map_add Q, Q.map_smul, Q.polar_smul_left]
  simp only [smul_eq_mul, projectiveLinearPart, LinearMap.comp_apply,
    LinearMap.inr_apply, QuadraticMap.polarBilin_apply_apply,
    projectiveQuadraticPart, QuadraticMap.comp_apply]
  ring

/-- This implication includes the hyperplane at infinity. -/
theorem quadratic_eq_zero_of_projective_parts (Q : QuadraticForm ℝ (ℝ × V))
    (hc : Q (1, 0) = 0) (hL : projectiveLinearPart Q = 0)
    (hQ : projectiveQuadraticPart Q = 0) : Q = 0 := by
  ext x
  rw [projectiveQuadratic_expand]
  simp [hc, hL, hQ]

variable {r d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The cone-germ detector applies to the original homogeneous quadratic on all
ambient covectors, via the actual affine projective chart. -/
theorem homogeneous_quadratic_eq_zero_on_schur_coordinate_germ
    (hr : 4 ≤ r)
    (φ : (Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)) → F)
    (A : (Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)) ≃L[ℝ] F)
    (hφ : HasFDerivAt φ A.toContinuousLinearMap 0) (h0 : φ 0 = 0)
    (U : Set (Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)))
    (hU : IsOpen U) (hU0 : (0 : Matrix (Fin r) (Fin r) ℝ × (Fin d → ℝ)) ∈ U)
    (Q : QuadraticForm ℝ (ℝ × F))
    (hz : ∀ v ∈ U, v ∈ schurCone r d → Q (1, φ v) = 0) : Q = 0 := by
  let L : F →L[ℝ] ℝ := (projectiveLinearPart Q).toContinuousLinearMap
  have hz' : ∀ v ∈ U, v ∈ schurCone r d →
      Q (1, 0) + L (φ v) + projectiveQuadraticPart Q (φ v) = 0 := by
    intro v hv hc
    have hh := hz v hv hc
    rw [projectiveQuadratic_expand] at hh
    simpa [L] using hh
  have h := affine_parts_eq_zero_on_schur_coordinate_germ hr φ A hφ h0 U hU hU0
    (Q (1, 0)) L (projectiveQuadraticPart Q) hz'
  apply quadratic_eq_zero_of_projective_parts Q h.1
  · exact congrArg ContinuousLinearMap.toLinearMap h.2.1
  · exact h.2.2

end CriticalEmbedding.NewBatch01
