# H24: the same smooth physical spectrum has a uniform shifted divisor reserve

Frozen before implementation. Root owns only PhysicalRootDivisors.lean,
one public theorem. Use the exact section variables of PhysicalRootTime,
including its explicit CompleteSpace P instance. Every explicit input and
hypothesis is identical to H21; no arithmetic or desired divisor estimate
is added as an input.

## Complete signature

```lean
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
              0 < |((u : ℝ) + 1) * pos + ((v : ℝ) + 1) * neg|
```

## Proof and ownership boundary

Call H21 once for the same g,H,L,R,eta,c,C,rho,tau. At each p in this
same closed parameter ball, tau(p) belongs to the returned interior time
interval. Evaluate the retained pointwise spectral tuple at that time to
obtain the actual negative value <0 and its same lower magnitude reserve c.
The definition spectralRatio=positive/abs(negative), together with the
retained target equality, gives exactly the fixed quadratic ratio.

Apply H23 once to these actual signed-value functions on the same closed
parameter ball. Its epsilon, produced from q by H22 and Mathlib Liouville,
precedes every p and both occupations. Return all H21 witnesses unchanged
and append the original shifted denominator floor with the common factor
c*epsilon. Keep the arithmetic estimate itself in the output. The time
residual is parenthesized before the new conjunction, so the divisor
claim is at tau(p), independently of an auxiliary time s.

This does not change H21's CompleteSpace requirement, produce the upstream
joint physical X/F family, build a Hermite operator/inverse, or claim
nonresonance at all times in the continuous interval. The displayed shifted
values are the literal spectralPlus/spectralMinus of the same CFC-weighted
columns; no abstract substitute eigenvalues or fresh g/H/frame is introduced.
Original Q01 inverse and actual geometric producer ownership remains.

Fresh mainf0f965ac118b79ad2f1ed8d42d93ccee5dee058b and357 Issue comments
through7444556467 checked. Its1364 external baseline blobs were all verified,
and its28 owned changed files fully read back. H24 has no implementation
or actual compilation at this plan freeze; H20/H21/H22/H23 also retain
separate unfinished verification obligations.
