import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Proposed finite algebra targets for the funded measurements

These are phase-one interface targets for the pinned manuscript, lines
515–534 and 781–826. The index type parametrizes a single coordinate chart
or a formal elementary space. No global coframe is assumed.
-/

noncomputable section

set_option autoImplicit false

namespace CriticalEmbedding.Incidence.Funded

universe u

/-- The symmetric product with the paper's factor of one half. -/
def symProduct {ι : Type u} (x y : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (x i * y j + y i * x j) / 2

/-- The matrix of the square of a covector in those same coordinates. -/
def covectorSquare {ι : Type u} (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => x i * x j

/-- Fourth forward difference at zero divided by 4!. -/
def fourthDifference (f : ℝ → ℝ) : ℝ :=
  (f 0 - 4 * f 1 + 6 * f 2 - 4 * f 3 + f 4) / 24

/-- Injectivity of the first five private moment equations at the five slots. -/
def FiveMomentTarget : Prop :=
  ∀ s₀ s₁ s₂ s₃ s₄ : ℝ,
    s₀ + s₁ + s₂ + s₃ + s₄ = 0 →
    s₁ + 2 * s₂ + 3 * s₃ + 4 * s₄ = 0 →
    s₁ + 4 * s₂ + 9 * s₃ + 16 * s₄ = 0 →
    s₁ + 8 * s₂ + 27 * s₃ + 64 * s₄ = 0 →
    s₁ + 16 * s₂ + 81 * s₃ + 256 * s₄ = 0 →
    s₀ = 0 ∧ s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0 ∧ s₄ = 0

/-- The actual measured first on a full-strength selector plateau. -/
def quintupleFirst {ι : Type u} (B D v β : ι → ℝ) (ε t : ℝ) (i : ι) : ℝ :=
  B i + t * D i + t ^ 2 * ε * v i + t ^ 3 * β i

/-- The tensor identity used to return the linear receiver interaction. -/
def QuintuplePaymentTarget (ι : Type u) : Prop :=
  ∀ (B D v β : ι → ℝ) (ε : ℝ),
    (Matrix.of fun i j =>
      fourthDifference (fun t => covectorSquare (quintupleFirst B D v β ε t) i j)) =
    ε ^ 2 • covectorSquare v +
      symProduct β (fun i => 2 * D i + 20 * ε * v i + 65 * β i)

/-- The homogeneous pair payment before dividing by the elected numeric
denominator. The two character inputs can specialize to any actual material
covectors, including dependent ones. -/
def TriplePaymentTarget (ι : Type u) : Prop :=
  ∀ (u₁ u₂ e : ι → ℝ) (a b c d : ℝ),
    ((a * c + b * d) • (symProduct u₁ u₂ - (c * d) • covectorSquare e)
      + (a * d) • covectorSquare (fun i => u₁ i - c * e i)
      + (b * c) • covectorSquare (fun i => u₂ i - d * e i)) =
    symProduct (fun i => a * u₁ i + b * u₂ i)
      (fun i => d * u₁ i + c * u₂ i - 2 * c * d * e i)

end CriticalEmbedding.Incidence.Funded
