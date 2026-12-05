import CriticalEmbedding.NewBatch06.PhysicalRootWindow
import CriticalEmbedding.NewBatch06.PhysicalSpectralBounds

/-! The actual weighted spectrum and its continued ratio on one parameter ball. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

variable {P W ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [AddCommGroup W] [Module ℝ W] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The continued root, its Hessian and its quadratic target share one closed
parameter ball and one closed time interval. Both signed spectral values have
uniform magnitude bounds throughout that same interval. -/
theorem exists_uniform_continued_physical_spectral_reserve
    (X F : P × ℝ → W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) (b : Fin 2 → W) (p₀ : P)
    (X₀ F₀ : Matrix ι κ ℂ) (a c₀ c₁ : κ → ℝ) (q : ℚ) {l t₀ r μ : ℝ}
    (hlt : l < t₀) (htr : t₀ < r) (hμ : 0 < μ)
    (hX : ∀ v : Fin 2, ∀ᶠ z in 𝓝 (p₀, t₀), ContDiffAt ℝ ∞ (fun y => X y (b v)) z)
    (hF : ∀ v : Fin 2, ∀ᶠ z in 𝓝 (p₀, t₀), ContDiffAt ℝ ∞ (fun y => F y (b v)) z)
    (hmatch : ∀ᶠ s in 𝓝 t₀,
      physicalRightColumns (X (p₀, s)) b = X₀ * realPairColumns a (c₀ + s • c₁) ∧
      physicalRightColumns (F (p₀, s)) b = F₀ * realPairColumns a (c₀ + s • c₁))
    (hzero : ∀ᶠ s in 𝓝 t₀, ∀ u : ℂ, physicalCompatibilityCurve
      (X₀ * realPairColumns a (c₀ + s • c₁)) (F₀ * realPairColumns a (c₀ + s • c₁)) u = 0 ↔
        u = 0)
    (hbase : (phaseRowGram (X₀ * realPairColumns a (c₀ + t₀ • c₁))
      (F₀ * realPairColumns a (c₀ + t₀ • c₁))).PosDef)
    (him : (phaseRowGram (X₀ * realPairColumns a (c₀ + t₀ • c₁))
      (F₀ * realPairColumns a (c₀ + t₀ • c₁)) 0 1).im ≠ 0)
    (hfloor : ∀ s ∈ Icc l r, μ ≤
      deriv (planeSpectralRatio (physicalRealForm X₀ F₀) (physicalImagForm X₀ F₀) a c₀ c₁) s)
    (hcenter : planeSpectralRatio (physicalRealForm X₀ F₀) (physicalImagForm X₀ F₀)
      a c₀ c₁ t₀ = quadraticSurd q) :
    ∃ g : P × ℝ → ℂ, ∃ H : P × ℝ → Matrix ι ι ℂ, g (p₀, t₀) = 0 ∧
      (∀ᶠ w : (P × ℝ) × ℂ in 𝓝 ((p₀, t₀), 0), physicalCompatibilityCurve
        (physicalRightColumns (X w.1) b) (physicalRightColumns (F w.1) b) w.2 = 0 ↔
          g w.1 = w.2) ∧
      let U := fun y => rightChartColumns (physicalRightColumns (X y) b) (g y)
      let V := fun y => rightChartColumns (physicalRightColumns (F y) b) (g y)
      let Z := fun y => sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
      let actual := fun y => spectralRatio (gramCross (Z y)) (gramDet (Z y))
      let plane := planeSpectralRatio (physicalRealForm X₀ F₀) (physicalImagForm X₀ F₀) a c₀ c₁
      (fun s => actual (p₀, s)) =ᶠ[𝓝 t₀] plane ∧ actual (p₀, t₀) = quadraticSurd q ∧
      ∃ L R η c C ρ : ℝ, l < L ∧ L < t₀ ∧ t₀ < R ∧ R < r ∧ 0 < η ∧
        0 < c ∧ c < C ∧ 0 < ρ ∧ ∀ p : P, dist p p₀ ≤ ρ → actual (p, L) + η < quadraticSurd q ∧
          quadraticSurd q + η < actual (p, R) ∧
          (∀ s ∈ Icc L R,
            let y := (p, s)
            let T := phaseRowGram (U y) (V y)
            let pos := spectralPlus (gramCross (Z y)) (gramDet (Z y))
            let neg := spectralMinus (gramCross (Z y)) (gramDet (Z y))
            (μ / 2 < deriv (fun u => actual (p, u)) s ∧ ContDiffAt ℝ ∞ actual y ∧
              ContDiffAt ℝ ∞ g y ∧ ‖g y‖ < 1 ∧ ContDiffAt ℝ ∞ U y ∧ ContDiffAt ℝ ∞ V y ∧
              phaseCompatibilityMatrix (U y) (V y) = 0 ∧ ContDiffAt ℝ ∞ H y ∧
              (H y).transpose = H y ∧ H y * U y = V y ∧ (phaseImaginaryWeight (H y)).PosDef ∧
              LinearIndependent ℂ (U y).col ∧ T.PosDef ∧ twoColumnGram (Z y) = T ∧
              0 < T.det.re ∧ 0 < pos ∧ neg < 0 ∧
              (pos : ℂ) ∈ spectrum ℂ (twoColumnOperator (Z y)) ∧
              (neg : ℂ) ∈ spectrum ℂ (twoColumnOperator (Z y)) ∧
              pos / |neg| = spectralRatio (T 0 1).im T.det.re ∧ 0 < pos / |neg|) ∧
              c < pos ∧ pos < C ∧ c < |neg| ∧ |neg| < C) ∧
          ∃ u ∈ Ioo L R, actual (p, u) = quadraticSurd q ∧
            (∀ s ∈ Icc L R, actual (p, s) = quadraticSurd q ↔ s = u) ∧
            ∀ s ∈ Icc L R, |s - u| ≤ |actual (p, s) - quadraticSurd q| / (μ / 2) := by
  obtain ⟨g, H, hg₀, hjoint, hgerm, hbaseCenter, L, R, η, hlL, hLt, htR, hRr, hη, hwindow⟩ :=
    exists_uniform_continued_physical_ratio_bracket X F b p₀ X₀ F₀ a c₀ c₁ q
      hlt htr hμ hX hF hmatch hzero hbase him hfloor hcenter
  let U (y : P × ℝ) := rightChartColumns (physicalRightColumns (X y) b) (g y)
  let V (y : P × ℝ) := rightChartColumns (physicalRightColumns (F y) b) (g y)
  have hgood : ∀ᶠ p in 𝓝 p₀, ∀ s ∈ Icc L R,
      ContinuousAt U (p, s) ∧ ContinuousAt V (p, s) ∧
        (H (p, s)).transpose = H (p, s) ∧ H (p, s) * U (p, s) = V (p, s) ∧
        (phaseImaginaryWeight (H (p, s))).PosSemidef ∧
        (phaseRowGram (U (p, s)) (V (p, s))).PosDef := by
    filter_upwards [hwindow] with p hw
    intro s hs
    obtain ⟨_, _, _, _, hU, hV, _, _, hsym, hphase, hweight, _, hgram, _⟩ := hw.2.2.1 s hs
    exact ⟨hU.continuousAt, hV.continuousAt, hsym, hphase, hweight.posSemidef, hgram⟩
  obtain ⟨c, C, ρ₁, hc, hcC, hρ₁, hbounds⟩ :=
    exists_uniform_physical_signed_spectral_bounds U V H p₀ isCompact_Icc hgood
  obtain ⟨ρ₂, hρ₂, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hwindow
  refine ⟨g, H, hg₀, hjoint, hgerm, hbaseCenter, L, R, η, c, C, min ρ₁ ρ₂,
    hlL, hLt, htR, hRr, hη, hc, hcC, lt_min hρ₁ hρ₂, ?_⟩
  intro p hp
  have hinside : p ∈ Metric.closedBall p₀ ρ₂ := Metric.mem_closedBall.mpr (hp.trans (min_le_right _ _))
  obtain ⟨hleft, hright, hpoint, htime⟩ := hball hinside
  refine ⟨hleft, hright, ?_, htime⟩
  intro s hs
  obtain ⟨hposLo, hposHi, hnegLo, hnegHi, _⟩ := hbounds p (hp.trans (min_le_left _ _)) s hs
  exact ⟨hpoint s hs, hposLo, hposHi, hnegLo, hnegHi⟩

end CriticalEmbedding.NewBatch06
