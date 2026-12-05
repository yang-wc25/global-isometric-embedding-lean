import CriticalEmbedding.Correction.Phase1.PhysicalDefectBounds
import CriticalEmbedding.Installation.Bridges

/-! Identify the native history error of two physical positions with the
observed difference of their displacements, then transfer its velocity table. -/

noncomputable section
open Set Filter
open CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1
open scoped Topology

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false

variable {n p : ℕ} {M : Type*} [TopologicalSpace M]
local notation "D" => E n
local notation "V" => E p

/-- Both physical positions use the same reference and nonzero scale on
the observing neighborhoods. Their difference identifies the history field. -/
theorem chartHistoryError_eventuallyEq
    (a : OpenPartialHomeomorph M D) (Fstar Wman SW : M → V) (F Fbar Werr : D → V)
    (μ : ℝ) (hμ : μ ≠ 0) (hdiff : F - Fbar = μ • Werr) {Q : Set D}
    (hcur : ∀ x ∈ Q, F =ᶠ[𝓝 x] (Fstar + μ • Wman) ∘ (a.symm : D → M))
    (hbar : ∀ x ∈ Q, Fbar =ᶠ[𝓝 x] (Fstar + μ • SW) ∘ (a.symm : D → M)) :
    ∀ x ∈ Q, Werr =ᶠ[𝓝 x] (Wman - SW) ∘ (a.symm : D → M) := by
  have hphysical := smoothed_iterate_displacement_difference Fstar Wman SW μ
  intro x hx
  filter_upwards [hcur x hx, hbar x hx] with y hFy hBy
  apply smul_right_injective V hμ
  calc
    μ • Werr y = F y - Fbar y := (congrFun hdiff y).symm
    _ = (Fstar + μ • Wman) (a.symm y) - (Fstar + μ • SW) (a.symm y) :=
      congrArg₂ (· - ·) hFy hBy
    _ = μ • (((Wman - SW) ∘ (a.symm : D → M)) y) := congrFun hphysical (a.symm y)

/-- Every derivative of the actual velocity agrees in the observing germ.
The original weighted table therefore retains its grade, width and price. -/
theorem chartHistoryVelocity_weightedJetBound_of_germs
    (a : OpenPartialHomeomorph M D) (Wman SW : M → V) (Werr : D → V) {Q : Set D}
    (hg : ∀ x ∈ Q, Werr =ᶠ[𝓝 x] (Wman - SW) ∘ (a.symm : D → M))
    (J : ℕ) (δ : {r : ℝ // 0 < r}) {H : ℝ}
    (hsrc : WeightedJetBound J δ Q
      (fderiv ℝ ((Wman - SW) ∘ (a.symm : D → M))) H) :
    WeightedJetBound J δ Q (fderiv ℝ Werr) H := by
  refine ⟨hsrc.1, ?_⟩
  intro j hj x hx
  have hd := (hg x hx).fderiv (𝕜 := ℝ)
  rw [(hd.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hsrc.2 j hj x hx

end CriticalEmbedding.NewBatch09
