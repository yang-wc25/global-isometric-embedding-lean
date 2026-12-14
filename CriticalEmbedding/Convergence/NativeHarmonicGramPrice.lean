import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

/-!
# Charging one annular factor to an ordered Gram price

The zero label and the two signed resonances retain their original
multiplicities. Either tangent slot can carry the full radial weight.
-/

noncomputable section
open Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff
namespace CriticalEmbedding.Convergence
open Endpoint Correction.Phase1

variable {n : ℕ} {M κ : Type*} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

private theorem native_resonance_div {I : Type*} [Fintype I] (N : ℕ)
    (k : I → κ →₀ ℤ) (p q a b : I → ℝ) (m : κ →₀ ℤ) (R : ℝ)
    (paid : ∀ i j, a i*b j = p i*q j/R) :
    forcingResonancePrice N k a b m = forcingResonancePrice N k p q m/R := by
  unfold forcingResonancePrice
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro j _
  have same : (2:ℝ)^N*a i*b j = (2:ℝ)^N*p i*q j/R := by
    rw [mul_assoc,paid,← mul_div_assoc,← mul_assoc]
  rw [add_div,same]
  split_ifs <;> first | rfl | simp only [zero_div]

variable {A B : QuarticWeight n M} {pa : WeightCarrierTable A} {pb : WeightCarrierTable B}
  (ka : LiftedWeightCarriers pa (κ →₀ ℤ)) (kb : LiftedWeightCarriers pb (κ →₀ ℤ))
  (N : ℕ) (a : Option (Fin A.count) → ℝ) (b : Option (Fin B.count) → ℝ)
  (m : κ →₀ ℤ) (R : ℝ)

/-- Use the annular jet only in the first tangent slot. This includes
the quadratic and the second-by-second products. -/
theorem native_integer_gram_div_left :
    integerGramSourcePrice ka kb N (fun i ↦ a i/R) b m = integerGramSourcePrice ka kb N a b m/R := by
  unfold integerGramSourcePrice
  apply native_resonance_div
  intro i j
  cases i <;> cases j <;> simp only [Sum.elim_inl,Sum.elim_inr,zero_mul,mul_zero,zero_div,div_mul_eq_mul_div]

/-- In the reversed mixed product, charge the same primary on the right
without changing the two physical velocity tables. -/
theorem native_integer_gram_div_right :
    integerGramSourcePrice ka kb N a (fun i ↦ b i/R) m = integerGramSourcePrice ka kb N a b m/R := by
  unfold integerGramSourcePrice
  apply native_resonance_div
  intro i j
  cases i <;> cases j <;> simp only [Sum.elim_inl,Sum.elim_inr,zero_mul,mul_zero,zero_div,mul_div_assoc]

#print axioms native_integer_gram_div_left
#print axioms native_integer_gram_div_right

end CriticalEmbedding.Convergence
end
