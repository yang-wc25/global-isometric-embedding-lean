import CriticalEmbedding.SignedPencils.P04.HermitianCrossing
import CriticalEmbedding.NewBatch06.TransverseSpectralCurve

/-! A direct consumer of the original team's published frame election.
The same witnesses are retained through the actual Hermitian and spectral tests. -/

noncomputable section
open scoped Topology ComplexOrder

namespace CriticalEmbedding.NewBatch06

theorem exists_selected_spectral_window
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Fin 3 → LinearMap.BilinForm ℝ X) (S : X →L[ℝ] X →L[ℝ] ℝ)
    (hA : ∀ i, (A i).IsAlt) (hS : S.toBilinForm.IsSymm)
    (P : Submodule ℝ X) [FiniteDimensional ℝ P] (hd : 5 ≤ Module.finrank ℝ P)
    (hP : ∀ x : X, x ∈ P → x ≠ 0 → 0 < S x x)
    (hgood : ∃ g, LinearIndependent ℝ (fun i => A i g)) :
    ∃ a c₀ c₁ : X, ∃ ε : ℝ, 0 < ε ∧
      LinearIndependent ℝ (fun i => A i a) ∧ 0 < S a a ∧
      ∀ t : ℝ, |t| < ε →
        let c := c₀ + t • c₁
        let Q := orderedPairPlane a c
        LinearIndependent ℝ ![a,c] ∧ (A 0).domRestrict₁₂ Q Q = 0 ∧
          (A 1).domRestrict₁₂ Q Q = 0 ∧
          (restrictedHermitianBlock S.toBilinForm (A 2) a c).PosDef ∧
          ((restrictedHermitianBlock S.toBilinForm (A 2) a c) 0 1).im = t ∧
          0 < deriv (planeSpectralRatio S.toBilinForm (A 2) a c₀ c₁) t := by
  obtain ⟨a, c₀, c₁, hind, ha, _, hc, hS₀, hread⟩ :=
    CriticalEmbedding.SignedPencils.P04.exists_positive_crossing_frame A S P hd hP hgood
  obtain ⟨ε, hε, hwin⟩ := transverse_spectral_window_of_readings
    (A 0) (A 1) (A 2) S.toBilinForm (hA 0) (hA 1) (hA 2) hS
    ha hc hS₀ hread
  exact ⟨a, c₀, c₁, ε, hε, hind, ha, hwin⟩

end CriticalEmbedding.NewBatch06
