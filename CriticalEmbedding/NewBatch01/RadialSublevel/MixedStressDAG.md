# AH27 candidate · radial sublevels on a produced mixed-stress host

One proposed declaration in `CriticalEmbedding/NewBatch01/RadialSublevel/MixedStress.lean`, under `CriticalEmbedding.NewBatch01`. This plan leaves the registered AH24 graph and its proof frozen. Registration currently covers AH24 alone.

## Dependencies and witnesses

| Input | Compiled producer | Use in this declaration |
| --- | --- | --- |
| Physical mixed-stress pencil and the normal-block surjection at `e (1,0)` | `UnitImmersion.MixedStress.exists_gram_unit_immersed_mixed_stress_host` in the project namespace | One application produces the guard, a chart at every ordinary point, the analytic left inverse, the raw jet menu, and the raw and Gram-unit angular sublevel bounds. |
| One selected chart, its actual inverse and angular bound | `RadialSublevel.Gram.mixedStress_gram_radial_model_and_image_sublevel_bound` in the project namespace | One application uses those same witnesses and supplies a positive radial floor, model and restricted-image bounds for each joint Haar measure. |
| Haar comparison and Hausdorff image estimate | AH22 and the B07 coordinate-measure and compact-immersion modules, through AH24 | Reuse the finished transfer without constructing a second chart or deriving the comparison again. |

The columns name each module and exported theorem separately. Both theorem constants themselves are in `CriticalEmbedding.NewBatch01`. The pinned mathematical source SHA256s are `3e33fd42ee7114323fa9ae5c975c94be9029b456300c34e55cf1af6749e17edf` for AH14b and `63d447100501eb149530988ae39af8edd3036144e4e6d7b8dbd67829870a8546` for AH24.

## Planned Lean header

The planned file imports `CriticalEmbedding.NewBatch01.UnitImmersion.MixedStress` and `CriticalEmbedding.NewBatch01.RadialSublevel.Gram`. The following is the full proposed type, including inherited typeclasses and the physical guard. The declaration body will be supplied after claim registration.

```lean
noncomputable section

open Module GlobalEmbedding.Paper GlobalEmbedding.Upgrade Set Filter Topology MeasureTheory Measure
open CriticalEmbedding.Phase1 CriticalEmbedding.Coefficients.Continuation
open scoped NNReal ENNReal

namespace CriticalEmbedding.NewBatch01

variable {V S W P : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem exists_mixedStress_radial_model_and_image_sublevel_host {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W) (hC : Function.Surjective C)
    (hdim : finrank ℝ S = finrank ℝ W + finrank ℝ V)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (G : QuadraticForm ℝ (StrongDual ℝ V)) (hG : G.PosDef)
    (hrank : finrank ℝ (mixedStressPencil j C (e (1,0))).ker = r)
    (hn : Function.Surjective ((rankQNormalBlock (mixedStressRieszPencil j C (e (1,0)))).comp
      (mixedStressRieszPencil j C))) :
    ∃ (d : ℕ) (U : Set P), IsOpen U ∧ 0 ∈ U ∧
      finrank ℝ (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) + 5 = finrank ℝ V ∧
      (0 : P) ∈ closure {p : P | finrank ℝ (mixedStressPencil j C (e (1,p))).ker = 2} ∧
      ∀ x ∈ U, finrank ℝ (mixedStressPencil j C (e (1,x))).ker = 2 →
        ∃ (H : OpenPartialHomeomorph (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
              {p : P // finrank ℝ (mixedStressPencil j C (e (1,p))).ker = 2})
          (Ψ : P → RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
          (z : RectPivotData (r - 2) 2 2 × (Fin d → ℝ))
          (δ : ℝ) (s : Finset (ℕ × (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))))
          (N : ℕ) (c : ℝ),
          0 < δ ∧ z ∈ H.source ∧ (H z).val = x ∧
          IsCompact (Metric.closedBall z δ) ∧ Metric.closedBall z δ ⊆ H.source ∧
          (∀ w ∈ Metric.closedBall z δ, (H w).val ∈ U) ∧
          (∀ u ∈ H.source,
            AnalyticAt ℝ (fun w => (H w).val) u ∧ AnalyticAt ℝ Ψ (H u).val ∧
            (Ψ ∘ (fun w => (H w).val) =ᶠ[𝓝 u] id) ∧
            (fderiv ℝ Ψ (H u).val).comp (fderiv ℝ (fun w => (H w).val) u) =
              ContinuousLinearMap.id ℝ _ ∧
            Function.Injective (fderiv ℝ (fun w => (H w).val) u)) ∧ 0 < c ∧
          (∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
            ∀ w ∈ Metric.closedBall z δ, ∃ j ∈ s, j.1 ≤ N ∧
              c < |iteratedFDeriv ℝ j.1 (fun v => Q (e (1,(H v).val))) w (fun _ => j.2)|) ∧
          let σ := fun w => (H w).val
          let ξ := fun w => e (1,σ w)
          let ν := fun w => (Real.sqrt (G (ξ w)))⁻¹ • ξ w
          let π := fun ζ : StrongDual ℝ V => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
          let Ω := Ψ ∘ π
          (∀ w, π (ν w) = σ w) ∧
          (∀ u ∈ H.source,
            AnalyticAt ℝ ν u ∧ AnalyticAt ℝ Ω (ν u) ∧
            (Ω ∘ ν =ᶠ[𝓝 u] id) ∧
            (fderiv ℝ Ω (ν u)).comp (fderiv ℝ ν u) = ContinuousLinearMap.id ℝ _ ∧
            Function.Injective (fderiv ℝ ν u) ∧
            0 < G (ξ u) ∧ G (ν u) = 1 ∧
            (mixedStressPencil j C (ν u)).ker = (mixedStressPencil j C (ξ u)).ker ∧
            ∀ Q : QuadraticForm ℝ (StrongDual ℝ V), Q (ν u) = (G (ξ u))⁻¹ * Q (ξ u)) ∧
          ∀ μ : Measure (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)), IsAddHaarMeasure μ →
            ∃ (C₀ ε : ℝ) (A : ℕ), 0 < C₀ ∧ 0 < ε ∧ 0 < A ∧
              (∀ Q : QuadraticForm ℝ (StrongDual ℝ V), homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                ∀ t : ℝ, 0 < t → t < ε →
                  μ {w ∈ Metric.closedBall z δ | |Q (e (1,(H w).val))| ≤ t} ≤
                    ENNReal.ofReal (C₀ * t ^ ((A : ℝ)⁻¹))) ∧
              let β := ((A : ℝ)⁻¹)
              ∃ mAng : ℝ, 0 < mAng ∧
                (∀ w ∈ Metric.closedBall z δ, mAng ≤ (G (ξ w))⁻¹) ∧
                0 < C₀ * mAng ^ (-β) ∧ 0 < mAng * ε ∧
                (∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                  homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                    ∀ t : ℝ, 0 < t → t < mAng * ε →
                      μ {w ∈ Metric.closedBall z δ | |Q (ν w)| ≤ t} ≤
                        ENNReal.ofReal ((C₀ * mAng ^ (-β)) * t ^ β)) ∧
                ∀ I : Set ℝ, IsCompact I → I ⊆ Ioi 0 →
                  let χ := fun w : ℝ × (RectPivotData (r - 2) 2 2 × (Fin d → ℝ)) =>
                    w.1 • ν w.2
                  let T := I ×ˢ Metric.closedBall z δ
                  let M := (Measure.hausdorffMeasure
                    (finrank ℝ (ℝ × (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))) : ℝ) :
                    Measure (StrongDual ℝ V)).restrict (χ '' T)
                  ∃ mRad : ℝ, 0 < mRad ∧ (∀ ρ ∈ I, mRad ≤ ρ ^ 2) ∧
                    0 < mRad * (mAng * ε) ∧
                    ∀ η : Measure (ℝ × (RectPivotData (r - 2) 2 2 × (Fin d → ℝ))),
                      IsAddHaarMeasure η →
                        ∃ (B : ℝ) (b : ℝ≥0), 0 < B ∧ 0 < b ∧
                          M ≤ (b : ℝ≥0∞) • (η.restrict T).map χ ∧
                          ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                            homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                              ∀ t : ℝ, 0 < t → t < mRad * (mAng * ε) →
                                η {w ∈ T | |Q (χ w)| ≤ t} ≤ ENNReal.ofReal (B * t ^ β) ∧
                                M {ζ | |Q ζ| ≤ t} ≤ ENNReal.ofReal (((b : ℝ) * B) * t ^ β)

end CriticalEmbedding.NewBatch01
```

## Thresholds, order and proof

1. Apply AH14b once to the input pencil. Fix its `d,U`. For each ordinary `x ∈ U`, forward its exact `H,Ψ,z,δ,s,N,c` and all the displayed identities. Set `K = Metric.closedBall z δ`, `σ w = (H w).val`. The actual analyticity on `H.source`, its left inverse germ there and `K ⊆ H.source` supply AH24's three local premises.
2. For each angular Haar measure `μ`, select AH14b's `C₀,ε,A,mAng` and let `β = (A : ℝ)⁻¹`. On the guard, `mAng ≤ (G (ξ w))⁻¹`. The raw bound uses `t < ε` and constant `C₀`. The bound on the actual Gram-unit covector uses `t < mAng * ε` and constant `C₀ * mAng ^ (-β)`. All four chosen quantities precede the choice of a radius set or a joint measure.
3. For each compact `I ⊆ Set.Ioi 0`, apply AH24 once, using exactly this angular measure, exponent, scaled constant and scaled threshold. It returns `mRad > 0` bounded above by every `ρ²` on `I`. Only then choose a joint Haar measure `η`, and take its `B,b` before quantifying over the original normalized `Q` and `0 < t < mRad * (mAng * ε)`. The same `χ,T,M` give both bounds; the image constant is `(b : ℝ) * B`.
4. The radial Hausdorff dimension is `finrank ℝ (ℝ × Z)` for the actual model `Z = RectPivotData (r - 2) 2 2 × (Fin d → ℝ)`. The physical chart still carries `finrank ℝ Z + 5 = finrank ℝ V`. The compact radius set may be empty or have zero volume. AH24 supplies positive constants in those cases, with no requirement that the radius set contain a positive-volume interval.

The inputs end at the normal-block surjection for the one fixed physical pencil. They include neither an angular sublevel hypothesis nor a requested measure bound. The proposed proof uses no independence or probability law and does not require a family of perturbed materials.
