# H20/H21: smooth time on the same physical spectral window

Frozen before source implementation. H20 is assigned to the original reuse_bridge
agent and only SmoothBracketTime.lean. H21 is assigned to root and only
PhysicalRootTime.lean. No new agent or original-owner module is created.

H20 chooses one total time function from the existing pointwise residual
certificate. Outside the open host use an arbitrary constant. On the host,
the residual at the fixed time tau(p) proves continuity of the same selection;
then invoke the existing P04.smoothAt_implicit_branch once at each point,
for f-alpha. The actual vertical derivative is the nonzero scalar slice
derivative times the identity. No new implicit-function proof is introduced.
An empty open host is allowed; L<R, nonempty parameters, a preselected
continuous root or whole-line regularity are not additional inputs.

CompleteSpace P is required by the existing P04/Mathlib implicit API.
It holds for the actual real opening parameter and is not an added premise
of the unrestricted manifold theorem.

## H20 full signature

```lean
theorem exists_contDiffOn_bracket_time_of_residual
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (f : P × ℝ → ℝ) {O : Set P} (hO : IsOpen O) (L R α μ : ℝ) (hμ : 0 < μ)
    (hwin : ∀ p ∈ O, ∃ u ∈ Set.Ioo L R, f (p,u) = α ∧
      (∀ s ∈ Set.Icc L R, |s-u| ≤ |f (p,s)-α| / μ) ∧
      ContDiffAt ℝ ∞ f (p,u) ∧ deriv (fun s => f (p,s)) u ≠ 0) :
    ∃ τ : P → ℝ, ContDiffOn ℝ ∞ τ O ∧ ∀ p ∈ O,
      τ p ∈ Set.Ioo L R ∧ f (p,τ p) = α ∧
      (∀ s ∈ Set.Icc L R, f (p,s) = α ↔ s = τ p) ∧
      ∀ s ∈ Set.Icc L R, |s-τ p| ≤ |f (p,s)-α| / μ
```

## H21 full signature

Use exactly H17's section variables and inputs, with the additional section
instance [CompleteSpace P]. Every other input is unchanged.

```lean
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
            ∀ s ∈ Icc L R, |s - τ p| ≤ |actual (p, s) - quadraticSurd q| / (μ / 2)
```

H21 calls H17 once. Apply H20 to its same actual weighted ratio on the
returned open parameter ball, using the existing signed floor and residual
with mu/2. Return half the old ball radius so every displayed closed-ball
point has ambient ContDiffAt for the same tau. The original g,H,L,R,eta,
c,C and quadratic target do not change. At p0, the old unique-time property
and original center equality force tau(p0)=t0. All old endpoint margins,
whole-time-window physical/spectral bounds and inverse estimates remain.
No actual physical X/F family, absolute dimension, global atlas, time
nonresonance over a continuous interval or geometric opening is produced.

Main3e63b49e978619294777fbfe4bb9a4aef6423f16,1316 external Git blobs,
and337 Issue comments through7444316172 were checked. No production code
or compilation success is claimed at this freeze.
