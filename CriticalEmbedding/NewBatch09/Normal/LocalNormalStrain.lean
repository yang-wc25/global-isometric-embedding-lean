import CriticalEmbedding.NewBatch09.Normal.LocalShapeRegularity
import CriticalEmbedding.NewBatch09.Normal.ProjectedNormalStrain

/-! Full-tensor normal strain of a finite-order immersion on an open
coordinate window. Injectivity of its actual differential on the window
provides the regularity of its moving second fundamental form. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped ContDiff BigOperators

namespace CriticalEmbedding.NewBatch09

open Installation

variable {n p : ℕ}
local notation "D" => E n
local notation "V" => E p

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-- The two mixed Gram terms of a true normal displacement are priced by
the projected shape of the same local immersion. -/
theorem normalMixedTensor_projected_jet_le_of_immersion
    (F N : D → V) {O : Set D} (hO : IsOpen O) (k : ℕ)
    (hF : ContDiffOn ℝ (k+2 : ℕ) F O) (hN : ContDiffOn ℝ (max 1 k : ℕ) N O)
    (hi : ∀ y ∈ O, Function.Injective (fderiv ℝ F y))
    (hn : ∀ y ∈ O, N y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) {x : D} (hx : x ∈ O) :
    ‖iteratedFDeriv ℝ k (normalMixedTensor F N) x‖ ≤
      2 * ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) * ‖iteratedFDeriv ℝ d N x‖ *
        ‖iteratedFDeriv ℝ (k-d) (nativeSecondFormArray F) x‖ := by
  have hF₂ : ContDiffOn ℝ 2 F O := hF.of_le (by exact_mod_cast (show 2 ≤ k+2 by omega))
  exact normalMixedTensor_projected_jet_le F N hO k hF₂ hN
    (contDiffOn_nativeSecondFormArray_of_injective_fderiv F hO k hF hi) hn hx

/-- At each nonnegative material scale, the two factors pay their own
derivative orders in the finite Leibniz sum. -/
theorem normalMixedTensor_projected_weighted_jet_le_of_immersion
    (F N : D → V) {O : Set D} (hO : IsOpen O) (k : ℕ)
    (hF : ContDiffOn ℝ (k+2 : ℕ) F O) (hN : ContDiffOn ℝ (max 1 k : ℕ) N O)
    (hi : ∀ y ∈ O, Function.Injective (fderiv ℝ F y))
    (hn : ∀ y ∈ O, N y ∈ (LinearMap.range (fderiv ℝ F y).toLinearMap)ᗮ) {x : D} (hx : x ∈ O)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    δ^k * ‖iteratedFDeriv ℝ k (normalMixedTensor F N) x‖ ≤
      2 * ∑ d ∈ Finset.range (k+1), (k.choose d : ℝ) *
        (δ^d * ‖iteratedFDeriv ℝ d N x‖) *
        (δ^(k-d) * ‖iteratedFDeriv ℝ (k-d) (nativeSecondFormArray F) x‖) := by
  have hF₂ : ContDiffOn ℝ 2 F O := hF.of_le (by exact_mod_cast (show 2 ≤ k+2 by omega))
  exact normalMixedTensor_projected_weighted_jet_le F N hO k hF₂ hN
    (contDiffOn_nativeSecondFormArray_of_injective_fderiv F hO k hF hi) hn hx δ hδ

end CriticalEmbedding.NewBatch09
