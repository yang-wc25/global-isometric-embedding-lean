import CriticalEmbedding.NewBatch06.PhysicalRootTime
import CriticalEmbedding.NewBatch06.QuadraticDiophantine

/-! The actual signed spectrum at the same smooth time has one shifted divisor reserve. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

variable {P W ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [AddCommGroup W] [Module ℝ W] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Preserve the entire continued physical window and add an arithmetic floor
at its single smooth quadratic hitting time, uniformly in the parameter. -/
theorem exists_uniform_physical_shifted_divisor_reserve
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
      ∃ L R η c C ρ ε : ℝ, ∃ τ : P → ℝ, l < L ∧ L < t₀ ∧ t₀ < R ∧ R < r ∧ 0 < η ∧
        0 < c ∧ c < C ∧ 0 < ρ ∧ 0 < ε ∧
        (∀ j : ℕ, 0 < j → ∀ i : ℤ,
          ε / (j : ℝ) ^ 2 ≤ |(j : ℝ) * quadraticSurd q - (i : ℝ)|) ∧
        τ p₀ = t₀ ∧ ∀ p : P, dist p p₀ ≤ ρ →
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
            (∀ s ∈ Icc L R, |s - τ p| ≤ |actual (p, s) - quadraticSurd q| / (μ / 2)) ∧
            let pos := spectralPlus (gramCross (Z (p, τ p))) (gramDet (Z (p, τ p)))
            let neg := spectralMinus (gramCross (Z (p, τ p))) (gramDet (Z (p, τ p)))
            ∀ u v : ℕ,
              c * ε / ((u : ℝ) + 1) ^ 2 ≤
                |((u : ℝ) + 1) * pos + ((v : ℝ) + 1) * neg| ∧
              0 < |((u : ℝ) + 1) * pos + ((v : ℝ) + 1) * neg| := by
  obtain ⟨g, H, hg₀, hjoint, hgerm, hbaseCenter, L, R, η, c, C, ρ, τ,
    hlL, hLt, htR, hRr, hη, hc, hcC, hρ, hτ₀, hwindow⟩ :=
    exists_smooth_continued_physical_spectral_time X F b p₀ X₀ F₀ a c₀ c₁ q
      hlt htr hμ hX hF hmatch hzero hbase him hfloor hcenter
  let U (y : P × ℝ) := rightChartColumns (physicalRightColumns (X y) b) (g y)
  let Z (y : P × ℝ) := sqrtWeightedColumns (phaseImaginaryWeight (H y)) (U y)
  let positive (p : P) := spectralPlus (gramCross (Z (p, τ p))) (gramDet (Z (p, τ p)))
  let negative (p : P) := spectralMinus (gramCross (Z (p, τ p))) (gramDet (Z (p, τ p)))
  have hdata : ∀ p ∈ Metric.closedBall p₀ ρ,
      negative p < 0 ∧ c ≤ |negative p| ∧ quadraticSurd q = positive p / |negative p| := by
    intro p hp
    obtain ⟨_, _, _, hpoint, ht, hhit, _, _⟩ :=
      hwindow p (Metric.mem_closedBall.mp hp)
    obtain ⟨hphysical, _, _, hnegative, _⟩ := hpoint (τ p) ⟨ht.1.le, ht.2.le⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hm, _⟩ := hphysical
    exact ⟨hm, hnegative.le, hhit.symm⟩
  obtain ⟨ε, hε, hdioph, hdivisor⟩ :=
    exists_uniform_quadratic_shifted_floor positive negative q (S := Metric.closedBall p₀ ρ)
      hc (fun p hp => (hdata p hp).1) (fun p hp => (hdata p hp).2.1)
      (fun p hp => (hdata p hp).2.2)
  refine ⟨g, H, hg₀, hjoint, hgerm, hbaseCenter, L, R, η, c, C, ρ, ε, τ,
    hlL, hLt, htR, hRr, hη, hc, hcC, hρ, hε, hdioph, hτ₀, ?_⟩
  intro p hp
  obtain ⟨hτsmooth, hleft, hright, hpoint, ht, hhit, huniq, hinv⟩ := hwindow p hp
  exact ⟨hτsmooth, hleft, hright, hpoint, ht, hhit, huniq, hinv,
    hdivisor p (Metric.mem_closedBall.mpr hp)⟩

end CriticalEmbedding.NewBatch06
