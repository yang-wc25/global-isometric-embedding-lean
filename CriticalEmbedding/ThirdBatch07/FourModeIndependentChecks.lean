import CriticalEmbedding.ThirdBatch07.FourModeResidualJets

/-! Independent consumer for the uniform budget of the actual residual primitive. -/

noncomputable section

open scoped ContDiff
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Installation.DonorGramJets

namespace CriticalEmbedding.ThirdBatch07.FourModeIndependentChecks

variable {n d : ℕ}
local notation "D" => EuclideanSpace ℝ (Fin n)
local notation "F" => EuclideanSpace ℝ (Fin d)

#check @CriticalEmbedding.ThirdBatch07.FourModeResidualJets.exists_fourModePrimitive_native_jetBudget
#print axioms CriticalEmbedding.ThirdBatch07.FourModeResidualJets.exists_fourModePrimitive_native_jetBudget

example
    (J : ℕ) (R : ℝ) (φ : D → ℝ) (K Ω : Set D) (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) (hφ : ContDiffOn ℝ ∞ φ Ω) :
    ∃ H > (0 : ℝ), ∀ (c : D) (s r : {w : ℝ // 0 < w}),
      (s : ℝ) ≤ 1 → (s : ℝ) ≤ (r : ℝ) →
      ∀ (O S : Set D) (u : D → (Fin 2 → F) × (Fin 2 → F)),
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) O Ω →
      Set.MapsTo (fun y : D => c + (s : ℝ) • y) S K →
      ContDiffOn ℝ ∞ u Ω →
      WeightedJetBound (J + 1) r ((fun y : D => c + (s : ℝ) • y) '' S) u R →
      ∀ angle : ℝ, JetBudget (J + 1) nativeScale O S
        (fun y =>
          let v := u (c + (s : ℝ) • y)
          harmonicPrimitive (Finset.univ : Finset (Fin 2))
            (fun i : Fin 2 => (i.val : ℤ) + 1) v.1 v.2
            (angle + nativePhase φ c s y)) H :=
  CriticalEmbedding.ThirdBatch07.FourModeResidualJets.exists_fourModePrimitive_native_jetBudget J R φ K Ω hK hΩ hKΩ hφ

end CriticalEmbedding.ThirdBatch07.FourModeIndependentChecks
