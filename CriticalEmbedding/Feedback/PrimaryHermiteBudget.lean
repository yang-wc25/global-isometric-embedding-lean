import CriticalEmbedding.Feedback.PrimaryOrderRequests
import CriticalEmbedding.Convergence.PhysicalSamplingParameterChoice

/-! The original complete purchased Hermite budget. Its existence is
still supplied by the original installation; this module changes only
where its full public definition is elaborated. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Convergence
open scoped Classical BigOperators NNReal
variable {n : ℕ}
local notation "Pos" => {s : ℝ // 0 < s}

/-- The two degrees belong to the same installation. The larger angular
request and the spare projection derivative are both visible here. -/
def RegisteredHermiteBudget (ids : ℕ → ℕ → Finset (ℕ × ℕ))
    (N J ℓ : ℕ) {k : ℕ} (par : PhysicalFeedbackParameters n k)
    (d : ℕ) (power : Pos) (a material degree : ℕ) : Prop :=
  let need := registeredPrimaryOrder ids (registeredPrimarySectionSlots ids) N J (ℓ+1)
  let rect := registeredPrimaryRectangles ids N J ℓ
  let K := registeredPrimaryReserve ids N J ℓ
  let C := (↑((n:ℝ≥0)*2 + finiteSpectralCalibration n (fun _ : Unit => d) (fun _ => power)) : ℝ)
  need ≤ a ∧ need+1 ≤ degree ∧ need+1 ≤ material ∧
    (∀ i, (rect i).sup Prod.fst + N ≤ need ∧ (rect i).sup Prod.snd ≤ need) ∧
    (K:ℝ)*par.β < par.η ∧
    ∀ s : ℕ, s ≤ ℓ+1 →
      (K:ℝ)*par.β + (s:ℝ)*par.η + 4*C*(par.β+par.η) ≤ 1/160

#print axioms RegisteredHermiteBudget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
