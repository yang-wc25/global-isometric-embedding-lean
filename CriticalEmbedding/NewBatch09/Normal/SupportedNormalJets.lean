import CriticalEmbedding.NewBatch09.Normal.SupportedNormalField
import CriticalEmbedding.Installation.Bridges

/-! The original local position jet table extends at the identical price
for the same canonical field supported inside its observation window. -/

noncomputable section
open Set

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false

variable {n p q : ℕ}
local notation "Form" => E n →L[ℝ] E n →L[ℝ] ℝ

/-- All ambient derivatives vanish outside the closed support. Hence a
paid position table on the supporting set is already a global table. -/
theorem inImageNormalDisplacement_weightedJetBound_univ (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) (W : E n → Form) {O : Set (E n)}
    (hbuf : tsupport W ⊆ O) (J : ℕ) (δ : {r : ℝ // 0 < r}) (B : ℝ)
    (hlocal : Installation.WeightedJetBound J δ O (inImageNormalDisplacement μ F U W) B) :
    Installation.WeightedJetBound J δ Set.univ (inImageNormalDisplacement μ F U W) B := by
  classical
  refine ⟨hlocal.1, ?_⟩
  intro k hk x _
  by_cases hx : x ∈ O
  · exact hlocal.2 k hk x hx
  · have hz : iteratedFDeriv ℝ k (inImageNormalDisplacement μ F U W) x = 0 := by
      by_contra h
      exact hx (hbuf (tsupport_inImageNormalDisplacement_subset μ F U W
        (support_iteratedFDeriv_subset (𝕜 := ℝ) k h)))
    simpa only [hz, norm_zero, mul_zero] using hlocal.1

end CriticalEmbedding.NewBatch09
