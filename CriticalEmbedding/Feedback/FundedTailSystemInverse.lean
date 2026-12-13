import CriticalEmbedding.Feedback.FundedTailSystem
import CriticalEmbedding.Feedback.FundedKernelBound
import CriticalEmbedding.Feedback.FundedTailInverse

noncomputable section
namespace CriticalEmbedding.Convergence
open Set Function Filter
open scoped ContDiff Topology InnerProductSpace

section FundedTailSystemInverse
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {Y X S : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
local notation "Inputs" => FundedTailInputs Y X S
local notation "Primal" => (Y × X × S)
local notation "Duals" => (StrongDual ℝ Y × StrongDual ℝ X × StrongDual ℝ S)
local notation "PosReal" => {v : ℝ // 0 < v}

/-- The fixed tangent and kernel bounds, the coercivity of the third
block and one common coefficient jet price suffice for a uniform
inverse jet price. All algebraic estimates are only needed at samples. -/
theorem exists_fundedTailSystem_inverse_price (N : ℕ) (D R c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ell : PosReal) (Ω Z : Set (E n)) (P : E n → Inputs),
      IsOpen Ω → Z ⊆ Ω → ForcingJet N ell Ω Z P D →
      (∀ x ∈ Z, ∀ u : X, ‖u‖ ≤ R * ‖(P x).1.flip u‖) →
      (∀ x ∈ Z, ∀ v : Y, (P x).1 v = 0 → ‖v‖ ≤ R * ‖(P x).2.1 v‖) →
      (∀ x ∈ Z, ∀ t : S, c * ‖t‖^2 ≤ (P x).2.2 t t) →
      ∃ O : Set (E n), IsOpen O ∧ Z ⊆ O ∧ O ⊆ Ω ∧
        (∀ x ∈ O, (fundedTailSystem (P x)).IsInvertible) ∧
        ForcingJet N ell O Z (fun x ↦ (fundedTailSystem (P x)).inverse) K := by
  let B := max 0 (max D R)
  have hB : 0 ≤ B := le_max_left _ _
  have dB : D ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have rB : R ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have bigger : B ≤ (1+B)^3 := by
    nlinarith only [hB,sq_nonneg B,pow_nonneg hB 3]
  obtain ⟨C,_,bound⟩ := exists_fundedTailSystem_bound (Y:=Y) (X:=X) (S:=S) D ((1+B)^3) c hc
  let assembly : Inputs →L[ℝ] Primal →L[ℝ] Duals := fundedTailAssembly
  obtain ⟨K,hK,buy⟩ := ForcingJet.exists_funded_sampled_inverse_price
    (n:=n) (V:=Primal) (W:=Duals) N (‖assembly‖*D) C
  refine ⟨K,hK,?_⟩
  intro ell Ω Z P op inside jet tangent kernel positive
  let T := fun x ↦ fundedTailSystem (P x)
  have samples (x : E n) (hx : x ∈ Z) : (T x).IsInvertible ∧ ‖(T x).inverse‖ ≤ C := by
    have normP : ‖P x‖ ≤ D := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        jet.budget.2.2 0 (Nat.zero_le N) x hx
    have price : ‖(P x).2.1‖ ≤ B := by
      rw [Prod.norm_def,Prod.norm_def] at normP
      exact (le_max_left _ _).trans ((le_max_right _ _).trans (normP.trans dB))
    have tan (u : X) : ‖u‖ ≤ B * ‖(P x).1.flip u‖ :=
      (tangent x hx u).trans (mul_le_mul_of_nonneg_right rB (norm_nonneg _))
    have core (v : Y) (zero : (P x).1 v = 0) : ‖v‖ ≤ B * ‖(P x).2.1 v‖ :=
      (kernel x hx v zero).trans (mul_le_mul_of_nonneg_right rB (norm_nonneg _))
    exact bound (P x) normP
      (fun u ↦ (tan u).trans (mul_le_mul_of_nonneg_right bigger (norm_nonneg _)))
      (funded_joint_kernel_bound (P x).1 (P x).2.1 hB price tan core)
      (positive x hx)
  have sold : ForcingJet N ell Ω Z T (‖assembly‖*D) := ForcingJet.linear op inside assembly jet
  exact buy ell Ω Z T op inside sold (fun x hx ↦ (samples x hx).1) (fun x hx ↦ (samples x hx).2)

#print axioms exists_fundedTailSystem_inverse_price

end FundedTailSystemInverse
end CriticalEmbedding.Convergence
end
