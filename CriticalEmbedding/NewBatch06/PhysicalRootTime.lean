import CriticalEmbedding.NewBatch06.PhysicalRootReserve
import CriticalEmbedding.NewBatch06.SmoothBracketTime

/-! One smooth time for the same continued physical root and weighted spectrum. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

variable {P W ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [AddCommGroup W] [Module ℝ W] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Retain the same physical root, Hessian and spectral window while selecting
one smooth hitting time on a smaller closed parameter ball. -/
theorem exists_smooth_continued_physical_spectral_time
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
      ∃ L R η c C ρ : ℝ, ∃ τ : P → ℝ, l < L ∧ L < t₀ ∧ t₀ < R ∧ R < r ∧ 0 < η ∧
        0 < c ∧ c < C ∧ 0 < ρ ∧ τ p₀ = t₀ ∧ ∀ p : P, dist p p₀ ≤ ρ →
          ContDiffAt ℝ ∞ τ p ∧ actual (p, L) + η < quadraticSurd q ∧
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
          τ p ∈ Ioo L R ∧ actual (p, τ p) = quadraticSurd q ∧
            (∀ s ∈ Icc L R, actual (p, s) = quadraticSurd q ↔ s = τ p) ∧
            ∀ s ∈ Icc L R, |s - τ p| ≤ |actual (p, s) - quadraticSurd q| / (μ / 2) := by
  obtain ⟨g, H, hg₀, hjoint, hgerm, hbaseCenter, L, R, η, c, C, ρ,
    hlL, hLt, htR, hRr, hη, hc, hcC, hρ, hwindow⟩ :=
    exists_uniform_continued_physical_spectral_reserve X F b p₀ X₀ F₀ a c₀ c₁ q
      hlt htr hμ hX hF hmatch hzero hbase him hfloor hcenter
  let U (y : P × ℝ) := rightChartColumns (physicalRightColumns (X y) b) (g y)
  let Z (y : P × ℝ) := sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
  let actual (y : P × ℝ) := spectralRatio (gramCross (Z y)) (gramDet (Z y))
  obtain ⟨τ, hτsmooth, hτ⟩ :=
    exists_contDiffOn_bracket_time_of_residual actual
      (O := Metric.ball p₀ ρ) Metric.isOpen_ball L R (quadraticSurd q) (μ / 2)
      (half_pos hμ) (by
        intro p hp
        obtain ⟨_, _, hpoint, u, hu, hueq, _, hinv⟩ :=
          hwindow p (Metric.mem_ball.mp hp).le
        have hu' : u ∈ Icc L R := ⟨hu.1.le, hu.2.le⟩
        have hs := hpoint u hu'
        exact ⟨u, hu, hueq, hinv, hs.1.2.1, (lt_trans (half_pos hμ) hs.1.1).ne'⟩)
  have hp₀ : p₀ ∈ Metric.ball p₀ ρ := by
    simpa only [Metric.mem_ball, dist_self] using hρ
  have hτ₀ : τ p₀ = t₀ :=
    (((hτ p₀ hp₀).2.2.1 t₀ ⟨hLt.le, htR.le⟩).mp hbaseCenter).symm
  refine ⟨g, H, hg₀, hjoint, hgerm, hbaseCenter, L, R, η, c, C, ρ / 2, τ,
    hlL, hLt, htR, hRr, hη, hc, hcC, half_pos hρ, hτ₀, ?_⟩
  intro p hp
  have hpOpen : p ∈ Metric.ball p₀ ρ :=
    Metric.mem_ball.mpr (lt_of_le_of_lt hp (half_lt_self hρ))
  obtain ⟨hleft, hright, hpoint, _⟩ := hwindow p (Metric.mem_ball.mp hpOpen).le
  exact ⟨hτsmooth.contDiffAt (Metric.isOpen_ball.mem_nhds hpOpen),
    hleft, hright, hpoint, hτ p hpOpen⟩

end CriticalEmbedding.NewBatch06
