import CriticalEmbedding.NewBatch06.PhysicalCompatibilityForms
import CriticalEmbedding.NewBatch06.PhysicalRightIndependence
import CriticalEmbedding.SignedPencils.P04.HermitianCrossing
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! The physical crossing frame, with its positivity, orthogonality and readings
on the entire parameter line. The real right pair realizes the common choice of
complex columns for both physical tables. -/

noncomputable section
open scoped ComplexConjugate Matrix

namespace CriticalEmbedding.NewBatch06

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Choose the physical tables and one crossing frame on which the three
readings, positivity and orthogonality hold together. -/
theorem exists_physical_crossing_certificate (X F : Matrix ι κ ℂ)
    (hrank : 9 ≤ ((phaseRowGram X F).map Complex.re).rank)
    (hgood : ∃ g : κ → ℝ, LinearIndependent ℝ (fun i => physicalReadingForms X F i g)) :
    ∃ X' F' : Matrix ι κ ℂ,
      ((X' = X ∧ F' = F) ∨ (X' = X.map conj ∧ F' = F.map conj)) ∧
      ∃ a c₀ c₁ : κ → ℝ,
        let S := physicalRealForm X' F'
        LinearIndependent ℝ (fun i => physicalReadingForms X' F' i a) ∧
          0 < S a a ∧ 0 < S c₀ c₀ ∧ S a c₀ = 0 ∧
          ∀ s : ℝ, physicalCompatibilityRealForm X' F' a (c₀ + s • c₁) = 0 ∧
            physicalCompatibilityImagForm X' F' a (c₀ + s • c₁) = 0 ∧
            physicalImagForm X' F' a (c₀ + s • c₁) = s := by
  obtain ⟨X', F', hchoice, P, hdim, hP⟩ := exists_positive_physical_columns X F hrank
  have hgood' : ∃ g : κ → ℝ,
      LinearIndependent ℝ (fun i => physicalReadingForms X' F' i g) := by
    rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hgood
    · obtain ⟨g, hg⟩ := hgood
      exact ⟨g, (physicalReadingForms_conjugate_independent_iff X F g).mpr hg⟩
  let S := (physicalRealForm X' F').toContinuousBilinearMap
  obtain ⟨a, c₀, c₁, hind, ha, _, hc, hac, hread⟩ :=
    CriticalEmbedding.SignedPencils.P04.exists_positive_crossing_frame
      (physicalReadingForms X' F') S P hdim hP hgood'
  exact ⟨X', F', hchoice, a, c₀, c₁, hind, ha, hc, hac, hread⟩

/-- Realize the common physical conjugation by choosing the sign of the second
right vector. The selected real right pair is independent and its two actual
tables share the complete crossing frame. -/
theorem exists_physical_right_crossing_certificate {W : Type*} [AddCommGroup W] [Module ℝ W]
    (X F : W →ₗ[ℝ] Matrix ι κ ℝ) (b₁ b₂ : W)
    (hrank : 9 ≤ ((phaseRowGram (columnsOfRealImag (X b₁) (X b₂))
      (columnsOfRealImag (F b₁) (F b₂))).map Complex.re).rank)
    (hgood : ∃ g : κ → ℝ, LinearIndependent ℝ (fun i =>
      physicalReadingForms (columnsOfRealImag (X b₁) (X b₂))
        (columnsOfRealImag (F b₁) (F b₂)) i g)) :
    ∃ d : W, (d = b₂ ∨ d = -b₂) ∧ LinearIndependent ℝ ![b₁, d] ∧
      ∃ a c₀ c₁ : κ → ℝ,
        let X' := columnsOfRealImag (X b₁) (X d)
        let F' := columnsOfRealImag (F b₁) (F d)
        let S := physicalRealForm X' F'
        LinearIndependent ℝ (fun i => physicalReadingForms X' F' i a) ∧
          0 < S a a ∧ 0 < S c₀ c₀ ∧ S a c₀ = 0 ∧
          ∀ s : ℝ, physicalCompatibilityRealForm X' F' a (c₀ + s • c₁) = 0 ∧
            physicalCompatibilityImagForm X' F' a (c₀ + s • c₁) = 0 ∧
            physicalImagForm X' F' a (c₀ + s • c₁) = s := by
  let C (M : W →ₗ[ℝ] Matrix ι κ ℝ) (d : W) := columnsOfRealImag (M b₁) (M d)
  obtain ⟨X', F', hchoice, hframe⟩ :=
    exists_physical_crossing_certificate (C X b₂) (C F b₂) hrank hgood
  have hpair := physical_right_pair_linearIndependent_of_rank_pos X F b₁ b₂
    (lt_of_lt_of_le (by decide : 0 < 9) hrank)
  rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨b₂, Or.inl rfl, hpair, hframe⟩
  · refine ⟨-b₂, Or.inr rfl, LinearIndependent.pair_neg_right_iff.mpr hpair, ?_⟩
    simpa only [C, map_neg, columnsOfRealImag_neg_im] using hframe

end CriticalEmbedding.NewBatch06
