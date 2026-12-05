import CriticalEmbedding.NewBatch06.SpectralCenter
import CriticalEmbedding.NewBatch06.PhysicalCompatibilityForms
import CriticalEmbedding.NewBatch06.PhysicalCompatibilityChart
import Mathlib.Analysis.Matrix.Normed

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

theorem exists_spectral_inputs_of_physical_crossing
    {P W ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [AddCommGroup W] [Module ℝ W]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X F : P × ℝ → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → W) (p₀ : P)
    (X₀ F₀ : Matrix ι κ ℂ) (a c₀ c₁ : κ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (ha : 0 < physicalRealForm X₀ F₀ a a)
    (hc : 0 < physicalRealForm X₀ F₀ c₀ c₀)
    (hac : physicalRealForm X₀ F₀ a c₀ = 0)
    (hread : ∀ s : ℝ,
      physicalCompatibilityRealForm X₀ F₀ a (c₀ + s • c₁) = 0 ∧
      physicalCompatibilityImagForm X₀ F₀ a (c₀ + s • c₁) = 0 ∧
      physicalImagForm X₀ F₀ a (c₀ + s • c₁) = s)
    (hX : ∀ v : Fin 2, ∀ᶠ z in 𝓝 (p₀, (0 : ℝ)),
      ContDiffAt ℝ ∞ (fun y => X y (b v)) z)
    (hF : ∀ v : Fin 2, ∀ᶠ z in 𝓝 (p₀, (0 : ℝ)),
      ContDiffAt ℝ ∞ (fun y => F y (b v)) z)
    (hmatch : ∀ᶠ s in 𝓝 (0 : ℝ),
      physicalRightColumns (X (p₀, s)) b = X₀ * realPairColumns a (c₀ + s • c₁) ∧
      physicalRightColumns (F (p₀, s)) b = F₀ * realPairColumns a (c₀ + s • c₁)) :
    ∃ q : ℚ, ∃ l t₀ r μ : ℝ,
      0 < l ∧ l < t₀ ∧ t₀ < r ∧ r < δ ∧ 0 < μ ∧
      (∀ v : Fin 2, ∀ᶠ z in 𝓝 (p₀, t₀),
        ContDiffAt ℝ ∞ (fun y => X y (b v)) z) ∧
      (∀ v : Fin 2, ∀ᶠ z in 𝓝 (p₀, t₀),
        ContDiffAt ℝ ∞ (fun y => F y (b v)) z) ∧
      (∀ᶠ s in 𝓝 t₀,
        physicalRightColumns (X (p₀, s)) b = X₀ * realPairColumns a (c₀ + s • c₁) ∧
        physicalRightColumns (F (p₀, s)) b = F₀ * realPairColumns a (c₀ + s • c₁)) ∧
      (∀ᶠ s in 𝓝 t₀, ∀ u : ℂ, physicalCompatibilityCurve
        (X₀ * realPairColumns a (c₀ + s • c₁))
        (F₀ * realPairColumns a (c₀ + s • c₁)) u = 0 ↔ u = 0) ∧
      (phaseRowGram (X₀ * realPairColumns a (c₀ + t₀ • c₁))
        (F₀ * realPairColumns a (c₀ + t₀ • c₁))).PosDef ∧
      (phaseRowGram (X₀ * realPairColumns a (c₀ + t₀ • c₁))
        (F₀ * realPairColumns a (c₀ + t₀ • c₁)) 0 1).im ≠ 0 ∧
      (∀ s ∈ Icc l r, μ ≤
        deriv (planeSpectralRatio (physicalRealForm X₀ F₀)
          (physicalImagForm X₀ F₀) a c₀ c₁) s) ∧
      planeSpectralRatio (physicalRealForm X₀ F₀) (physicalImagForm X₀ F₀)
        a c₀ c₁ t₀ = quadraticSurd q := by
  have hpath : Tendsto (fun s : ℝ => (p₀, s)) (𝓝 0) (𝓝 (p₀, (0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hXnear : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ v : Fin 2, ∀ᶠ z in 𝓝 (p₀, s),
      ContDiffAt ℝ ∞ (fun y => X y (b v)) z := by
    rw [eventually_all]
    intro v
    exact hpath.eventually (hX v).eventually_nhds
  have hFnear : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ v : Fin 2, ∀ᶠ z in 𝓝 (p₀, s),
      ContDiffAt ℝ ∞ (fun y => F y (b v)) z := by
    rw [eventually_all]
    intro v
    exact hpath.eventually (hF v).eventually_nhds
  obtain ⟨ε, hε, hhost⟩ :=
    Metric.eventually_nhds_iff.mp ((hXnear.and hFnear).and hmatch.eventually_nhds)
  have hA := physicalReadingForms_isAlt X₀ F₀ (0 : Fin 3)
  have hB := physicalReadingForms_isAlt X₀ F₀ (1 : Fin 3)
  have hJ := physicalImagForm_isAlt X₀ F₀
  have hS := physicalRealForm_isSymm X₀ F₀
  have hline : ∀ s : ℝ, physicalImagForm X₀ F₀ a (c₀ + s • c₁) = s :=
    fun s => (hread s).2.2
  have hd := (planeDiscriminant_window_of_readings
    (physicalRealForm X₀ F₀) (physicalImagForm X₀ F₀) ha hc hac hline).1
  have hμ : 0 < 1 / Real.sqrt
      (planeDiscriminant (physicalRealForm X₀ F₀) (physicalImagForm X₀ F₀) a c₀) :=
    div_pos zero_lt_one (Real.sqrt_pos.mpr hd)
  obtain ⟨l, r, q, η, t₀, hl, _, hr, _, _, _, _, ht, he, _, _, hw⟩ :=
    planeSpectralRatio_quadratic_center
      (physicalCompatibilityRealForm X₀ F₀) (physicalCompatibilityImagForm X₀ F₀)
      (physicalImagForm X₀ F₀) (physicalRealForm X₀ F₀) hA hB hJ hS
      ha hc hac hread (lt_min hδ hε)
  have htpos : 0 < t₀ := hl.trans ht.1
  have htε : t₀ < ε := ht.2.trans (hr.trans_le (min_le_right δ ε))
  have hdist : dist t₀ (0 : ℝ) < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos htpos] using htε
  obtain ⟨⟨hXt, hFt⟩, hmatcht⟩ := hhost hdist
  have hphysical (s : ℝ) (hs : s ∈ Icc l r) :
      phaseCompatibilityMatrix (X₀ * realPairColumns a (c₀ + s • c₁))
        (F₀ * realPairColumns a (c₀ + s • c₁)) = 0 ∧
      (phaseRowGram (X₀ * realPairColumns a (c₀ + s • c₁))
        (F₀ * realPairColumns a (c₀ + s • c₁))).PosDef ∧
      (phaseRowGram (X₀ * realPairColumns a (c₀ + s • c₁))
        (F₀ * realPairColumns a (c₀ + s • c₁)) 0 1).im = s ∧
      1 / Real.sqrt
        (planeDiscriminant (physicalRealForm X₀ F₀) (physicalImagForm X₀ F₀) a c₀) <
        deriv (planeSpectralRatio (physicalRealForm X₀ F₀)
          (physicalImagForm X₀ F₀) a c₀ c₁) s := by
    obtain ⟨_, _, _, hpos, him, hfloor⟩ := hw s hs
    have hG := phaseRowGram_realPair_eq_block X₀ F₀ a (c₀ + s • c₁)
    refine ⟨(phaseCompatibilityMatrix_realPair_eq_zero_iff X₀ F₀ a _).mpr
      ⟨(hread s).1, (hread s).2.1⟩, hG.symm ▸ hpos, ?_, hfloor⟩
    rw [hG]
    exact him
  have hzero : ∀ᶠ s in 𝓝 t₀, ∀ u : ℂ,
      physicalCompatibilityCurve (X₀ * realPairColumns a (c₀ + s • c₁))
        (F₀ * realPairColumns a (c₀ + s • c₁)) u = 0 ↔ u = 0 := by
    filter_upwards [hmatcht, Ioo_mem_nhds ht.1 ht.2] with s hm hs
    have hp := hphysical s ⟨hs.1.le, hs.2.le⟩
    have hroot : phaseCompatibilityMatrix (physicalRightColumns (X (p₀, s)) b)
        (physicalRightColumns (F (p₀, s)) b) 0 1 = 0 := by
      rw [hm.1, hm.2]
      exact congrFun (congrFun hp.1 0) 1
    have him : (phaseRowGram (physicalRightColumns (X (p₀, s)) b)
        (physicalRightColumns (F (p₀, s)) b) 0 1).im ≠ 0 := by
      rw [hm.1, hm.2, hp.2.2.1]
      exact (hl.trans hs.1).ne'
    have hz := (physicalCompatibility_simple_root (X (p₀, s)) (F (p₀, s)) b
      hroot him).2.2
    simpa only [hm.1, hm.2] using hz
  have hp := hphysical t₀ ⟨ht.1.le, ht.2.le⟩
  refine ⟨q, l, t₀, r, _, hl, ht.1, ht.2, hr.trans_le (min_le_left δ ε), hμ,
    hXt, hFt, hmatcht, hzero, hp.2.1, hp.2.2.1.trans_ne htpos.ne', ?_, he⟩
  intro s hs
  exact (hphysical s hs).2.2.2.le

end CriticalEmbedding.NewBatch06
