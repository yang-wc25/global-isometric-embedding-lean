import CriticalEmbedding.NewBatch06.PhysicalRightIndependence
import CriticalEmbedding.NewBatch06.PhysicalRightElection
import CriticalEmbedding.NewBatch06.PhysicalSpectralWindow

/-! # The elected right chart and its realized spectrum on a common interval

One choice of signed right pair, moving left plane and quadratic center is
retained through the smooth Hessian and all the tests on the inner interval.
The hypotheses concern the original physical position and covector tables.
-/

noncomputable section
open Set
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise Matrix

namespace CriticalEmbedding.NewBatch06

variable {ι κ W : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [AddCommGroup W] [Module ℝ W]

/-- From the physical rank and evaluation hypotheses, elect one right chart
and realize its signed spectrum in the same positive Hessian throughout a
closed bracket of the same quadratic center. -/
theorem exists_elected_physical_spectral_chart
    (X F : W →ₗ[ℝ] Matrix ι κ ℝ) (b₁ b₂ : W)
    (hrank : 9 ≤ ((phaseRowGram (columnsOfRealImag (X b₁) (X b₂))
      (columnsOfRealImag (F b₁) (F b₂))).map Complex.re).rank)
    (hgood : ∃ g : κ → ℝ, LinearIndependent ℝ (fun i =>
      physicalReadingForms (columnsOfRealImag (X b₁) (X b₂))
        (columnsOfRealImag (F b₁) (F b₂)) i g))
    {δ : ℝ} (hδ : 0 < δ) :
    LinearIndependent ℝ ![b₁, b₂] ∧
    ∃ d : W, (d = b₂ ∨ d = -b₂) ∧ LinearIndependent ℝ ![b₁, d] ∧
    ∃ a c₀ c₁ : κ → ℝ,
      let X' := columnsOfRealImag (X b₁) (X d)
      let F' := columnsOfRealImag (F b₁) (F d)
      let S := physicalRealForm X' F'
      let J := physicalImagForm X' F'
      let D := planeDiscriminant S J a c₀
      let μ := 1 / Real.sqrt D
      let plane := planeSpectralRatio S J a c₀ c₁
      0 < D ∧ LinearIndependent ℝ (fun i => physicalReadingForms X' F' i a) ∧
        ∃ l r : ℝ, ∃ q : ℚ, ∃ t : ℝ, ∃ H : ℝ → Matrix ι ι ℂ, ∃ L R η : ℝ,
          let weighted := fun s : ℝ => weightedPhysicalPair (H s) X' a (c₀ + s • c₁)
          let p := fun s => spectralPlus (gramCross (weighted s)) (gramDet (weighted s))
          let m := fun s => spectralMinus (gramCross (weighted s)) (gramDet (weighted s))
          let actual := fun s => p s / |m s|
          0 < l ∧ l < L ∧ L < t ∧ t < R ∧ R < r ∧ r < δ ∧ 0 < η ∧
            0 < quadraticSurd q ∧ Irrational (quadraticSurd q) ∧
            actual L + η < quadraticSurd q ∧ quadraticSurd q + η < actual R ∧
            actual t = quadraticSurd q ∧
            (∀ s ∈ Icc L R, actual s = quadraticSurd q ↔ s = t) ∧
            (∀ s ∈ Icc L R, |s - t| ≤ |actual s - quadraticSurd q| / μ) ∧
            ∀ τ ∈ Icc L R,
              let c := c₀ + τ • c₁
              let U := physicalRightColumns (restrictPhysicalLeftPair X a c) ![b₁, d]
              let V := physicalRightColumns (restrictPhysicalLeftPair F a c) ![b₁, d]
              let slope : ℂ := ((-4 * τ : ℝ) : ℂ)
              phaseCompatibilityMatrix U V = 0 ∧ (phaseRowGram U V).PosDef ∧
                (phaseRowGram U V 0 1).im = τ ∧
                HasDerivAt (physicalCompatibilityCurve U V) slope 0 ∧ slope ≠ 0 ∧
                (∀ z : ℂ, physicalCompatibilityCurve U V z = 0 ↔ z = 0) ∧
                μ < deriv plane τ ∧ μ ≤ deriv actual τ ∧ actual τ = plane τ ∧
                ContDiffAt ℝ ∞ H τ ∧ (H τ).transpose = H τ ∧ H τ * U = V ∧
                (phaseImaginaryWeight (H τ)).PosDef ∧ 0 < p τ ∧ m τ < 0 ∧
                (p τ : ℂ) ∈ spectrum ℂ (twoColumnOperator (weighted τ)) ∧
                (m τ : ℂ) ∈ spectrum ℂ (twoColumnOperator (weighted τ)) := by
  have hpair := physical_right_pair_linearIndependent_of_rank_pos X F b₁ b₂
    (lt_of_lt_of_le (by decide : 0 < 9) hrank)
  obtain ⟨d, hd, a, c₀, c₁, hD, hrows, l, r, q, _, t, hl, _, hr, _, hq,
    _, _, ht, hcenter, _, _, hold⟩ :=
    exists_physical_right_election X F b₁ b₂ hrank hgood hδ
  have hchosen : LinearIndependent ℝ ![b₁, d] := by
    rcases hd with rfl | rfl
    · exact hpair
    · have hind := linearIndependent_fin2.mp hpair
      change b₂ ≠ 0 ∧ ∀ k : ℝ, k • b₂ ≠ b₁ at hind
      apply linearIndependent_fin2.mpr
      change -b₂ ≠ 0 ∧ ∀ k : ℝ, k • -b₂ ≠ b₁
      refine ⟨neg_ne_zero.mpr hind.1, fun k hk => hind.2 (-k) ?_⟩
      simpa only [neg_smul, smul_neg] using hk
  let X' := columnsOfRealImag (X b₁) (X d)
  let F' := columnsOfRealImag (F b₁) (F d)
  let D := planeDiscriminant (physicalRealForm X' F') (physicalImagForm X' F') a c₀
  let μ := 1 / Real.sqrt D
  let P (s : ℝ) := realPairColumns a (c₀ + s • c₁)
  let U (s : ℝ) := physicalRightColumns (restrictPhysicalLeftPair X a (c₀ + s • c₁)) ![b₁, d]
  let V (s : ℝ) := physicalRightColumns (restrictPhysicalLeftPair F a (c₀ + s • c₁)) ![b₁, d]
  have hU (s : ℝ) : U s = X' * P s :=
    physicalRightColumns_restrictPhysicalLeftPair X ![b₁, d] a (c₀ + s • c₁)
  have hV (s : ℝ) : V s = F' * P s :=
    physicalRightColumns_restrictPhysicalLeftPair F ![b₁, d] a (c₀ + s • c₁)
  have hμ : 0 < μ := div_pos zero_lt_one (Real.sqrt_pos.mpr hD)
  have hwindow (s : ℝ) (hs : s ∈ Icc l r) :
      phaseCompatibilityMatrix (X' * P s) (F' * P s) = 0 ∧
      (phaseRowGram (X' * P s) (F' * P s)).PosDef := by
    rw [← hU, ← hV]
    exact ⟨(hold s hs).1, (hold s hs).2.1⟩
  obtain ⟨H, L, R, η, hlL, hLt, htR, hRr, hη, hlo, hhi, heq, huniq, hinv, hactual⟩ :=
    exists_physical_spectral_window_at_center X' F' a c₀ c₁ q ht hμ hcenter hwindow
      (fun s hs => (hold s hs).2.2.2.1.le)
  refine ⟨hpair, d, hd, hchosen, a, c₀, c₁, hD, hrows, l, r, q, t, H, L, R, η,
    hl, hlL, hLt, htR, hRr, hr, hη, hq, quadraticSurd_irrational q, hlo, hhi, heq,
    huniq, hinv, ?_⟩
  intro τ hτ
  have hτold : τ ∈ Icc l r := ⟨hlL.le.trans hτ.1, hτ.2.trans hRr.le⟩
  obtain ⟨hΩ, hT, him, hplane, hchart, hn, hzero⟩ := hold τ hτold
  obtain ⟨hf, hv, hsm, hsym, hphase, hpos, hp, hm, hsp, hsn⟩ := hactual τ hτ
  have hUV : H τ * U τ = V τ := by
    rw [hU, hV]
    exact hphase
  exact ⟨hΩ, hT, him, hchart, hn, hzero, hplane, hf, hv, hsm, hsym, hUV,
    hpos, hp, hm, hsp, hsn⟩

end CriticalEmbedding.NewBatch06
