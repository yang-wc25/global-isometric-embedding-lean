import CriticalEmbedding.NewBatch06.FixedMaterialSpectralInputs
import CriticalEmbedding.NewBatch06.CrossingSpectralInputs
import CriticalEmbedding.NewBatch06.PhysicalRootDivisors

/-! The physical shifted-divisor estimate for a fixed material crossing. -/

noncomputable section
open Set Filter Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

namespace CriticalEmbedding.NewBatch06

/-- The crossing of the computed reference tables selects a quadratic target
inside the prescribed time budget. The actual readings attain it at one
smooth time, where the signed spectrum satisfies the shifted-divisor bound. -/
theorem exists_fixedMaterial_physical_shifted_divisor_reserve
    {P V S N T ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (Hmetric : S ≃L[ℝ] StrongDual ℝ S)
    (Bhat : S →L[ℝ] N) (Dshape : V →L[ℝ] S →L[ℝ] N) (e : Basis ι ℝ V)
    (target : Basis κ ℝ T) (red : Bhat.ker →L[ℝ] T)
    (ξ₀ : StrongDual ℝ V) (r₀ : Fin 2 → StrongDual ℝ V)
    (a c₀ c₁ : κ → ℝ) (p₀ : P) (δ : ℝ) (hδ : 0 < δ)
    (ξ : P × ℝ → StrongDual ℝ V) (r : P × ℝ → Fin 2 → StrongDual ℝ V)
    (left : P × ℝ → Fin 2 → StrongDual ℝ Bhat.ker)
    (hjoint : ∀ᶠ z in 𝓝 (p₀, (0 : ℝ)), ContDiffAt ℝ ∞ ξ z ∧
      (∀ ν, ContDiffAt ℝ ∞ (fun y => r y ν) z) ∧
      ∀ h, ContDiffAt ℝ ∞ (fun y => left y h) z)
    (hcentral :
      let row (v : κ → ℝ) : StrongDual ℝ Bhat.ker :=
        (target.dualBasis.equivFun.symm v).toContinuousLinearMap.comp red
      ∀ᶠ s in 𝓝 (0 : ℝ), ξ (p₀, s) = ξ₀ ∧ r (p₀, s) = r₀ ∧
        left (p₀, s) = ![row a, row (c₀ + s • c₁)]) :
    let A := contractionKernelCovectorOperator j.toLinearMap
    let Q (u : StrongDual ℝ Bhat.ker) : S :=
      ((InnerProductSpace.toDual ℝ Bhat.ker).symm u : Bhat.ker)
    let pos (β : StrongDual ℝ V) (u : StrongDual ℝ Bhat.ker) (i : ι) : ℝ :=
      (e.coord i) (A β (Q u))
    let cov (angle β : StrongDual ℝ V) (u : StrongDual ℝ Bhat.ker) (i : ι) : ℝ :=
      metricRowCoefficient Hmetric Bhat (mixedStressCovector j angle β)
        (Dshape (e i) (Q u))
    let rowRef (k : κ) : StrongDual ℝ Bhat.ker :=
      (target.coord k).toContinuousLinearMap.comp red
    let Xref (ν : Fin 2) : Matrix ι κ ℝ := fun i k => pos (r₀ ν) (rowRef k) i
    let Fref (ν : Fin 2) : Matrix ι κ ℝ := fun i k => cov ξ₀ (r₀ ν) (rowRef k) i
    let X₀ := columnsOfRealImag (Xref 0) (Xref 1)
    let F₀ := columnsOfRealImag (Fref 0) (Fref 1)
    let Xraw (z : P × ℝ) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => pos (r z ν) (left z h) i
    let Fraw (z : P × ℝ) (ν : Fin 2) : Matrix ι (Fin 2) ℝ :=
      fun i h => cov (ξ z) (r z ν) (left z h) i
    let X (z : P × ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ :=
      Fintype.linearCombination ℝ (Xraw z)
    let F (z : P × ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] Matrix ι (Fin 2) ℝ :=
      Fintype.linearCombination ℝ (Fraw z)
    let b (ν : Fin 2) : Fin 2 → ℝ := Pi.single ν 1
    (0 < physicalRealForm X₀ F₀ a a ∧
      0 < physicalRealForm X₀ F₀ c₀ c₀ ∧ physicalRealForm X₀ F₀ a c₀ = 0 ∧
      ∀ s : ℝ, physicalCompatibilityRealForm X₀ F₀ a (c₀ + s • c₁) = 0 ∧
        physicalCompatibilityImagForm X₀ F₀ a (c₀ + s • c₁) = 0 ∧
        physicalImagForm X₀ F₀ a (c₀ + s • c₁) = s) →
    ∃ q : ℚ, ∃ l t₀ r μ : ℝ,
      0 < l ∧ l < t₀ ∧ t₀ < r ∧ r < δ ∧ 0 < μ ∧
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
  obtain ⟨hX₀, hF₀, hmatch₀⟩ := fixedMaterial_spectral_input_germs
    j Hmetric Bhat Dshape e target red ξ₀ r₀ a c₀ c₁ p₀ 0 ξ r left hjoint hcentral
  intro A Q pos cov rowRef Xref Fref X₀ F₀ Xraw Fraw X F b hcertificate
  obtain ⟨ha, hc, hac, hread⟩ := hcertificate
  obtain ⟨q, l, t₀, tmax, μ, hl, hlt, htr, hδr, hμ, hX, hF, hmatch,
    hzero, hbase, him, hfloor, hcenter⟩ :=
    exists_spectral_inputs_of_physical_crossing X F b p₀ X₀ F₀ a c₀ c₁ δ hδ
      ha hc hac hread hX₀ hF₀ hmatch₀
  refine ⟨q, l, t₀, tmax, μ, hl, hlt, htr, hδr, hμ, ?_⟩
  exact exists_uniform_physical_shifted_divisor_reserve X F b p₀ X₀ F₀ a c₀ c₁ q
    hlt htr hμ hX hF hmatch hzero hbase him hfloor hcenter

end CriticalEmbedding.NewBatch06
