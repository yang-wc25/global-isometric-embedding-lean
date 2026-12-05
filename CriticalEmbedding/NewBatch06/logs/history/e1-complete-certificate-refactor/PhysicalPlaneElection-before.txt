import CriticalEmbedding.NewBatch06.PhysicalCompatibilityForms
import CriticalEmbedding.NewBatch06.SpectralCenter
import CriticalEmbedding.SignedPencils.P04.HermitianCrossing
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! One election from the same physical table. The original frame producer is
called once, after the actual inertia conjugation, and its witnesses are
retained through compatibility, positivity and the spectral center. -/

noncomputable section
open Set
open scoped ComplexConjugate ComplexOrder

namespace CriticalEmbedding.NewBatch06

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem exists_physical_plane_election (X F : Matrix ι κ ℂ)
    (hrank : 9 ≤ ((phaseRowGram X F).map Complex.re).rank)
    (hgood : ∃ g : κ → ℝ,
      LinearIndependent ℝ (fun i => physicalReadingForms X F i g))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ X' F' : Matrix ι κ ℂ,
      ((X' = X ∧ F' = F) ∨ (X' = X.map conj ∧ F' = F.map conj)) ∧
      ∃ a c₀ c₁ : κ → ℝ,
        let S := physicalRealForm X' F'
        let J := physicalImagForm X' F'
        let R := planeSpectralRatio S J a c₀ c₁
        0 < planeDiscriminant S J a c₀ ∧
        LinearIndependent ℝ (fun i => physicalReadingForms X' F' i a) ∧
        ∃ l r : ℝ, ∃ q : ℚ, ∃ η t : ℝ,
          0 < l ∧ l < r ∧ r < δ ∧ 0 < η ∧ 0 < quadraticSurd q ∧
          R l + η < quadraticSurd q ∧ quadraticSurd q + η < R r ∧
          t ∈ Ioo l r ∧ R t = quadraticSurd q ∧
          (∀ s ∈ Icc l r, R s = quadraticSurd q ↔ s = t) ∧
          (∀ s ∈ Icc l r,
            |s - t| ≤ |R s - quadraticSurd q| /
              (1 / Real.sqrt (planeDiscriminant S J a c₀))) ∧
          ∀ s ∈ Icc l r,
            let P := realPairColumns a (c₀ + s • c₁)
            phaseCompatibilityMatrix (X' * P) (F' * P) = 0 ∧
              (phaseRowGram (X' * P) (F' * P)).PosDef ∧
              ((phaseRowGram (X' * P) (F' * P)) 0 1).im = s ∧
              1 / Real.sqrt (planeDiscriminant S J a c₀) < deriv R s := by
  obtain ⟨X', F', hchoice, P, hdim, hP⟩ := exists_positive_physical_columns X F hrank
  have hgood' : ∃ g : κ → ℝ,
      LinearIndependent ℝ (fun i => physicalReadingForms X' F' i g) := by
    rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hgood
    · obtain ⟨g, hg⟩ := hgood
      exact ⟨g, (physicalReadingForms_conjugate_independent_iff X F g).mpr hg⟩
  let S := (physicalRealForm X' F').toContinuousBilinearMap
  obtain ⟨a, c₀, c₁, hind, ha, _, hc, hS₀, hread⟩ :=
    CriticalEmbedding.SignedPencils.P04.exists_positive_crossing_frame
      (physicalReadingForms X' F') S P hdim hP hgood'
  have hA := physicalReadingForms_isAlt X' F' (0 : Fin 3)
  have hB := physicalReadingForms_isAlt X' F' (1 : Fin 3)
  have hJ := physicalImagForm_isAlt X' F'
  have hS := physicalRealForm_isSymm X' F'
  have hline : ∀ s : ℝ, physicalImagForm X' F' a (c₀ + s • c₁) = s :=
    fun s => (hread s).2.2
  have hd0 := (planeDiscriminant_window_of_readings
    (physicalRealForm X' F') (physicalImagForm X' F') ha hc hS₀ hline).1
  obtain ⟨l, r, q, η, t, hl, hlr, hr, hη, hq, hlo, hhi, ht, he, huniq, hbound, hw⟩ :=
    planeSpectralRatio_quadratic_center
      (physicalCompatibilityRealForm X' F') (physicalCompatibilityImagForm X' F')
      (physicalImagForm X' F') (physicalRealForm X' F') hA hB hJ hS
      ha hc hS₀ hread hδ
  refine ⟨X', F', hchoice, a, c₀, c₁, hd0, hind,
    l, r, q, η, t, hl, hlr, hr, hη, hq, hlo, hhi, ht, he, huniq, hbound, ?_⟩
  intro s hs
  obtain ⟨_, _, _, hpos, him, hfloor⟩ := hw s hs
  have hG := phaseRowGram_realPair_eq_block X' F' a (c₀ + s • c₁)
  refine ⟨(phaseCompatibilityMatrix_realPair_eq_zero_iff X' F' a _).mpr
    ⟨(hread s).1, (hread s).2.1⟩, hG.symm ▸ hpos, ?_, hfloor⟩
  rw [hG]
  exact him

end CriticalEmbedding.NewBatch06

