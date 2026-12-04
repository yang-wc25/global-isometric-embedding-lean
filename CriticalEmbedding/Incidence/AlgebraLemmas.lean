import CriticalEmbedding.Incidence.AlgebraTargets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moment and payment identities for the funded measurements

The first identity concerns the five private coefficients in manuscript
lines 515–524. The two payment formulas at lines 800–823 hold on any
coordinate index type, including after substitution of dependent covectors.
-/

set_option autoImplicit false

namespace CriticalEmbedding.Incidence.Funded

/-- Five vanishing moments determine the five coefficients at the nodes 0 through 4. -/
theorem fiveMoment_injective : FiveMomentTarget := by
  intro s₀ s₁ s₂ s₃ s₄ h₀ h₁ h₂ h₃ h₄
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The normalized fourth difference pays the receiver square up to a symmetric product
with its primary covector. -/
theorem quintuple_payment (ι : Type*) : QuintuplePaymentTarget ι := by
  intro B D v β ε
  ext i j
  change fourthDifference
    (fun t => quintupleFirst B D v β ε t i * quintupleFirst B D v β ε t j) =
    ε ^ 2 * (v i * v j) +
      (β i * (2 * D j + 20 * ε * v j + 65 * β j) +
       (2 * D i + 20 * ε * v i + 65 * β i) * β j) / 2
  unfold fourthDifference quintupleFirst
  ring

/-- Homogeneous payment identity for two primaries and one shared donor. -/
theorem triple_payment (ι : Type*) : TriplePaymentTarget ι := by
  intro u₁ u₂ e a b c d
  ext i j
  change (a * c + b * d) * ((u₁ i * u₂ j + u₂ i * u₁ j) / 2 - c * d * (e i * e j)) +
    a * d * ((u₁ i - c * e i) * (u₁ j - c * e j)) +
    b * c * ((u₂ i - d * e i) * (u₂ j - d * e j)) =
    ((a * u₁ i + b * u₂ i) * (d * u₁ j + c * u₂ j - 2 * c * d * e j) +
     (d * u₁ i + c * u₂ i - 2 * c * d * e i) * (a * u₁ j + b * u₂ j)) / 2
  ring

end CriticalEmbedding.Incidence.Funded
