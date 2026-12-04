import CriticalEmbedding.Incidence.AlgebraLemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Three funded squares for a pair of primary covectors

At manuscript lines 814–826 the directed shifts avoid the numerical wall
`a * c + b * d = 0`. The resulting decomposition applies to the original
covectors and to any material substitution of them.
-/

set_option autoImplicit false

namespace CriticalEmbedding.Incidence.Funded

/-- Explicit donor weights and the tangent term for the pair of primaries.
Only the scalar wall denominator is inverted. -/
theorem pair_payment_of_ne_zero {ι : Type*} (u v e : ι → ℝ)
    (a b c d : ℝ) (h : a * c + b * d ≠ 0) :
    symProduct u v =
      (c * d) • covectorSquare e
        - (a * d / (a * c + b * d)) • covectorSquare (fun i => u i - c * e i)
        - (b * c / (a * c + b * d)) • covectorSquare (fun i => v i - d * e i)
        + (a * c + b * d)⁻¹ • symProduct (fun i => a * u i + b * v i)
            (fun i => d * u i + c * v i - 2 * c * d * e i) := by
  ext i j
  have hEntry := congrArg (fun T : Matrix ι ι ℝ => T i j)
    (triple_payment ι u v e a b c d)
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hEntry ⊢
  generalize hden : a * c + b * d = denom at h hEntry ⊢
  rw [← hEntry]
  field_simp [h]
  ring

end CriticalEmbedding.Incidence.Funded
