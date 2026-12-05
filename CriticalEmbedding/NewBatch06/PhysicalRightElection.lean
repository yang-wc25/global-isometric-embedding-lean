import CriticalEmbedding.NewBatch06.PhysicalPlaneElection
import CriticalEmbedding.NewBatch06.PhysicalLeftRestriction

/-! The elected real right pair determines the physical compatibility chart
at every parameter of the same noncentral spectral interval. -/

noncomputable section
open Set
open scoped ComplexConjugate ComplexOrder Matrix

namespace CriticalEmbedding.NewBatch06

variable {ι κ W : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [AddCommGroup W] [Module ℝ W]

/-- The position and covector maps share a right sign, a moving left plane
and one quadratic spectral center. At every fixed real plane parameter the
actual compatibility curve has a simple zero in its complex chart. -/
theorem exists_physical_right_election (X F : W →ₗ[ℝ] Matrix ι κ ℝ) (b₁ b₂ : W)
    (hrank : 9 ≤ ((phaseRowGram (columnsOfRealImag (X b₁) (X b₂))
      (columnsOfRealImag (F b₁) (F b₂))).map Complex.re).rank)
    (hgood : ∃ g : κ → ℝ, LinearIndependent ℝ (fun i =>
      physicalReadingForms (columnsOfRealImag (X b₁) (X b₂))
        (columnsOfRealImag (F b₁) (F b₂)) i g))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : W, (d = b₂ ∨ d = -b₂) ∧ ∃ a c₀ c₁ : κ → ℝ,
      let X' := columnsOfRealImag (X b₁) (X d)
      let F' := columnsOfRealImag (F b₁) (F d)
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
          (∀ s ∈ Icc l r, |s - t| ≤ |R s - quadraticSurd q| /
            (1 / Real.sqrt (planeDiscriminant S J a c₀))) ∧
          ∀ τ ∈ Icc l r,
            let c := c₀ + τ • c₁
            let U := physicalRightColumns (restrictPhysicalLeftPair X a c) ![b₁,d]
            let V := physicalRightColumns (restrictPhysicalLeftPair F a c) ![b₁,d]
            let slope : ℂ := ((-4 * τ : ℝ) : ℂ)
            phaseCompatibilityMatrix U V = 0 ∧ (phaseRowGram U V).PosDef ∧
              (phaseRowGram U V 0 1).im = τ ∧
              1 / Real.sqrt (planeDiscriminant S J a c₀) < deriv R τ ∧
              HasDerivAt (physicalCompatibilityCurve U V) slope 0 ∧ slope ≠ 0 ∧
              ∀ z : ℂ, physicalCompatibilityCurve U V z = 0 ↔ z = 0 := by
  let C (M : W →ₗ[ℝ] Matrix ι κ ℝ) (d : W) := columnsOfRealImag (M b₁) (M d)
  obtain ⟨X', F', hchoice, hwin⟩ :=
    exists_physical_plane_election (C X b₂) (C F b₂) hrank hgood hδ
  have hright : ∃ d : W, (d = b₂ ∨ d = -b₂) ∧ X' = C X d ∧ F' = C F d := by
    rcases hchoice with ⟨hX, hF⟩ | ⟨hX, hF⟩
    · exact ⟨b₂, Or.inl rfl, hX, hF⟩
    · refine ⟨-b₂, Or.inr rfl, ?_, ?_⟩
      · simpa only [C, map_neg, columnsOfRealImag_neg_im] using hX
      · simpa only [C, map_neg, columnsOfRealImag_neg_im] using hF
  obtain ⟨d, hd, rfl, rfl⟩ := hright
  obtain ⟨a, c₀, c₁, hdisc, hind, l, r, q, η, t, hl, hlr, hr, hη, hq,
    hlo, hhi, ht, he, huniq, hbound, hw⟩ := hwin
  refine ⟨d, hd, a, c₀, c₁, hdisc, hind, l, r, q, η, t, hl, hlr, hr, hη, hq,
    hlo, hhi, ht, he, huniq, hbound, ?_⟩
  intro τ hτ
  let c := c₀ + τ • c₁
  let b : Fin 2 → W := ![b₁,d]
  let U := physicalRightColumns (restrictPhysicalLeftPair X a c) b
  let V := physicalRightColumns (restrictPhysicalLeftPair F a c) b
  have hU : U = C X d * realPairColumns a c :=
    physicalRightColumns_restrictPhysicalLeftPair X b a c
  have hV : V = C F d * realPairColumns a c :=
    physicalRightColumns_restrictPhysicalLeftPair F b a c
  obtain ⟨hΩ, hT, him, hfloor⟩ := hw τ hτ
  rw [← hU, ← hV] at hΩ hT him
  have hroot : phaseCompatibilityMatrix U V 0 1 = 0 := congrFun (congrFun hΩ 0) 1
  have hnonzero : (phaseRowGram U V 0 1).im ≠ 0 := him.trans_ne (hl.trans_le hτ.1).ne'
  have hchart := physicalCompatibility_simple_root
    (restrictPhysicalLeftPair X a c) (restrictPhysicalLeftPair F a c) b hroot hnonzero
  change HasDerivAt (physicalCompatibilityCurve U V)
    ((-4 * (phaseRowGram U V 0 1).im : ℝ) : ℂ) 0 ∧
    ((-4 * (phaseRowGram U V 0 1).im : ℝ) : ℂ) ≠ 0 ∧
    (∀ z : ℂ, physicalCompatibilityCurve U V z = 0 ↔ z = 0) at hchart
  rw [him] at hchart
  exact ⟨hΩ, hT, him, hfloor, hchart⟩

end CriticalEmbedding.NewBatch06
