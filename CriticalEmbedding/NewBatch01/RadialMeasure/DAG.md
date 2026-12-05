# AH22 area of the actual positive-radius Gram chart

Proposed single declaration in RadialMeasure/Gram.lean for root review.
The existing B01 team supplies the fixed-material physical chart. This
graph was written before any production source or Lean run for AH22.

## Reuse and claim review

The review covered all 380 Issue 1 comments through 7444994399, the
project tree synchronized at main 8b64fcae5097893c918758075c4a1e99a55d1535,
and the working AH20 source RadialImmersion/Gram.lean. At this revision,
the checked source inventory and claims contain three distinct measure
interfaces.

| Existing result | Scope and direct use |
| --- | --- |
| B01 `mixedStress_gram_radial_immersion_at`, registered in 7444753629 | Pointwise smooth germs, actual positive radial readback, split derivative and derivative injectivity for χ(t,z)=t • ν(z) |
| B07 `exists_compact_immersed_hausdorff_measure_bounds`, published under 2e634036 | Use once with this χ, its actual readout Λ, and exactly the compact set I ×ˢ K |
| B01 `mixedStress_gram_host_hausdorff_bounds` and B07 `ordinaryImmersionChart_hausdorff_bounds` | Existing unit-shell and raw ordinary measures use the angular model Z. Their maps and source dimensions differ from the positive-radius chart. |

Issue 7444352324 assigns the general parameter-uniform intrinsic
comparisons HD5/6 to B07. The proposed theorem fixes one material, with
the radial variable in the **source of χ**. The existing source and claim
review found no consumer performing this particular mixed-stress
positive-radius comparison.

## Proposed exact public header

The namespace is CriticalEmbedding.NewBatch01. The header uses
`GlobalEmbedding.Paper`, `CriticalEmbedding.Phase1`, `Set`, `Filter`,
`Topology`, `Module`, `MeasureTheory`, `Measure` and the usual ContDiff,
NNReal and ENNReal scopes. The measurable structure of the dual is
provided by Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap.

```lean
variable {V S W P Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]

theorem mixedStress_gram_radial_hausdorff_bounds
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] W)
    (e : (ℝ × P) ≃L[ℝ] StrongDual ℝ V)
    (G : QuadraticForm ℝ (StrongDual ℝ V)) (hG : G.PosDef)
    (σ : Z → P) (Ψ : P → Z)
    {I : Set ℝ} {K : Set Z} (hI : IsCompact I) (hpos : I ⊆ Ioi 0)
    (hK : IsCompact K)
    (hσ : ∀ z ∈ K, ContDiffAt ℝ ∞ σ z)
    (hΨ : ∀ z ∈ K, ContDiffAt ℝ ∞ Ψ (σ z))
    (hleft : ∀ z ∈ K, Ψ ∘ σ =ᶠ[𝓝 z] id) :
    let ξ := fun z => e (1, σ z)
    let ν := fun z => (Real.sqrt (G (ξ z)))⁻¹ • ξ z
    let χ := fun w : ℝ × Z => w.1 • ν w.2
    let π := fun ζ : StrongDual ℝ V => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
    let Λ := fun ζ : StrongDual ℝ V => (Real.sqrt (G ζ), Ψ (π ζ))
    let T := I ×ˢ K
    finrank ℝ (ℝ × Z) = 1 + finrank ℝ Z ∧
      LeftInvOn Λ χ T ∧ InjOn χ T ∧
      (∀ w ∈ T,
        (fderiv ℝ Λ (χ w)).comp (fderiv ℝ χ w) = ContinuousLinearMap.id ℝ (ℝ × Z) ∧
        Function.Injective (fderiv ℝ χ w)) ∧
      ∀ μ : Measure (ℝ × Z), IsAddHaarMeasure μ →
        let Pχ := (μ.restrict T).map χ
        let M := (Measure.hausdorffMeasure (finrank ℝ (ℝ × Z) : ℝ) :
          Measure (StrongDual ℝ V)).restrict (χ '' T)
        ∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧
          Pχ ≤ (a : ℝ≥0∞) • M ∧ M ≤ (b : ℝ≥0∞) • Pχ
```

## Proof and endpoint checks

1. For any w=(t,z) in T use t>0 from hpos and the supplied germs at z
   to invoke AH20. Its germ Λ ∘ χ =ᶠ id gives Λ(χ w)=w. Equivalently,
   AH20's global positive-radius readback gives (t,Ψ(σ z)), and hleft
   at z identifies the second coordinate. This proves LeftInvOn for the
   actual functions, hence InjOn by Set.LeftInvOn.injOn.
2. Keep AH20's split derivative and its injectivity at every w in T.
   Its actual smooth forward and inverse germs yield the C¹ assumptions
   of HD3. For y∈χ '' T, eliminate the image witness to obtain such a w.
3. Apply HD3 to μ, χ, Λ and the compact product hI.prod hK. The measure
   inequalities refer to the same χ '' T. Rewrite the model dimension by
   Module.finrank_prod and Module.finrank_self.
4. If either input set is empty, all pointwise obligations are vacuous.
   HD3 supplies positive finite factors for the resulting zero measures.
   If Z has dimension zero, the positive radial coordinate still has
   real dimension one. No witness point or nonzero element of Z is used.
   Positivity of the tested radii is needed for the square-root readout
   and the local split derivative. The origin and negative radii lie
   outside the stated domain.

The Haar measure μ is arbitrary on the full model ℝ × Z. The statement
requires neither a product decomposition nor probabilistic normalization.
It supplies no physical sampling density, independence, or material-family
comparison. AH22 adds no general Hausdorff comparison theorem. Strict
source, exact kernel query and release checks await registration and
implementation.
