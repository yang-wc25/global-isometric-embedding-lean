import CriticalEmbedding.ThirdBatch07.StrongCoefficientBudgetChecks

noncomputable section
open scoped BigOperators ContDiff Topology
open CriticalEmbedding.Installation CriticalEmbedding.Installation.DonorGramJets
open CriticalEmbedding.Installation.NativeCircleJets CriticalEmbedding.Installation.NativeAccelerationJets
namespace CriticalEmbedding.ThirdBatch07
variable {n : ℕ} {ι : Type*}
local notation "D" => EuclideanSpace ℝ (Fin n)

example
    (J : ℕ) (I : Finset ι) (φ : ι → D → ℝ) (K Ω : Set D)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hφ : ∀ i ∈ I, ContDiffOn ℝ ∞ (φ i) Ω)
    (V : ι → ℝ) (hV : ∀ i ∈ I, 0 ≤ V i) :
    ∃ B > (0 : ℝ), ∀ (Q : ι → ℝ), (∀ i ∈ I, 0 ≤ Q i) →
      ∃ δ > (0 : ℝ), δ = (1 + ∑ i ∈ I, Q i)⁻¹ ∧ δ ≤ 1 ∧
      ∀ (c : D) (s : {w : ℝ // 0 < w}) (r : ι → {w : ℝ // 0 < w}),
        (s : ℝ) ≤ 1 → (∀ i ∈ I, (s : ℝ) / (r i : ℝ) ≤ δ) →
        ∀ (O S : Set D) (q : ι → D → ℝ) (angle : ι → ℝ),
          let point := fun y : D => c + (s : ℝ) • y
          IsOpen O → S ⊆ O → Set.MapsTo point O Ω → Set.MapsTo point S K →
          (∀ i ∈ I, ContDiffOn ℝ (J+1 : ℕ) (q i) Ω) →
          (∀ i ∈ I, ∀ z ∈ point '' S, |q i z| ≤ V i) →
          (∀ i ∈ I, ∀ k : ℕ, 1 ≤ k → k ≤ J+1 → ∀ z ∈ point '' S,
            (r i : ℝ)^k * ‖iteratedFDeriv ℝ k (q i) z‖ ≤ Q i) →
          JetBudget (J+1) nativeScale O S
            (fun y => ∑ i ∈ I, q i (point y) * Real.cos (angle i + nativePhase (φ i) c s y)) B := by
  exact CriticalEmbedding.ThirdBatch07.strong_coefficient_budget_consumer (n := n) (ι := ι)
    J I φ K Ω hK hΩ hKΩ hφ V hV

set_option pp.all true in
set_option pp.maxSteps 1000000 in
#check @CriticalEmbedding.ThirdBatch07.strong_coefficient_budget_consumer

set_option pp.all false in
set_option pp.universes false in
#print axioms CriticalEmbedding.ThirdBatch07.strong_coefficient_budget_consumer

end CriticalEmbedding.ThirdBatch07
