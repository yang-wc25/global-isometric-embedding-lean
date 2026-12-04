module

public import CriticalEmbedding.Coefficients.Continuation.SmallCouplingInverse

/-! Uniform zeroth-order dependence of the actual inverse in manuscript lines 783–798. -/

@[expose] public section

namespace CriticalEmbedding.Coefficients.Continuation

open Set
open scoped ContDiff

/-- On the same interval where the measured system is invertible, both its inverse and
its solution for any right-hand side satisfy first-order-in-coupling error estimates. -/
theorem smallCouplingInverseLinearRate {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℕ∞ω}
    (L : X → E →L[ℝ] E) (U K : Set X)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hL : ContDiffOn ℝ r L U) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ε ∈ Icc (-δ) δ, ∀ x ∈ K,
      IsUnit (couplingOperator L (ε, x)) ∧
      ‖couplingInverse L (ε, x) - 1‖ ≤ |ε| * C ∧
      ∀ v : E, ‖couplingInverse L (ε, x) v - v‖ ≤ |ε| * C * ‖v‖ := by
  obtain ⟨δ, hδ, Ω, _, hsub, _, hunit, hinv⟩ := smallCouplingInverseOn L U K hU hK hKU hL
  let S : Set (ℝ × X) := Icc (-δ) δ ×ˢ K
  let weight (z : ℝ × X) := ‖couplingInverse L z‖ * ‖L z.2‖
  have hS : IsCompact S := isCompact_Icc.prod hK
  have hleft : ContinuousOn (couplingInverse L) S := hinv.continuousOn.mono hsub
  have hright : ContinuousOn (fun z : ℝ × X => L z.2) S :=
    hL.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hKU hz.2)
  have hw : ContinuousOn weight S := hleft.norm.mul hright.norm
  obtain ⟨M, hM⟩ := hS.bddAbove_image hw
  refine ⟨δ, max 1 M, hδ, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro ε hε x hx
  have hz : (ε, x) ∈ S := ⟨hε, hx⟩
  obtain ⟨hu, _, hinvA⟩ := hunit (ε, x) (hsub hz)
  let B := couplingInverse L (ε, x)
  have hcancel : B - B * (ε • L x) = 1 := by
    simpa only [couplingOperator, mul_sub, mul_one] using hinvA
  have hdifference : B - 1 = B * (ε • L x) := by
    calc
      B - 1 = B - (B - B * (ε • L x)) := congrArg (fun T => B - T) hcancel.symm
      _ = B * (ε • L x) := sub_sub_cancel _ _
  have hb : weight (ε, x) ≤ M := hM ⟨(ε, x), hz, rfl⟩
  have hbound : ‖B - 1‖ ≤ |ε| * max 1 M := by
    calc
      ‖B - 1‖ = ‖B * (ε • L x)‖ := congrArg norm hdifference
      _ ≤ ‖B‖ * ‖ε • L x‖ := norm_mul_le _ _
      _ = |ε| * weight (ε, x) := by
        change ‖B‖ * ‖ε • L x‖ = |ε| * (‖B‖ * ‖L x‖)
        rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
      _ ≤ |ε| * max 1 M :=
        mul_le_mul_of_nonneg_left (hb.trans (le_max_right _ _)) (abs_nonneg _)
  refine ⟨hu, hbound, ?_⟩
  intro v
  exact ((B - 1).le_opNorm v).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg v))

#print axioms smallCouplingInverseLinearRate

end CriticalEmbedding.Coefficients.Continuation
