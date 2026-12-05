# Proposed AH29 · radial estimates for a prescribed tangent cometric

The proposed single public theorem is
`CriticalEmbedding.NewBatch01.exists_reference_family_tangent_cometric_radial_sublevel_guard`
in `CriticalEmbedding/NewBatch01/NativeRadialSublevel/Reference.lean`.
This document precedes registration and implementation.

## Inputs and selected witnesses

| Source | Role in the proposed proof |
| --- | --- |
| AH25 `NativeSublevel.Reference` | Apply its one theorem once with the original metric, marking map, residual and inverse readout. Forward its material neighborhood, exactly the selected implicit family `ψ`, its reference identities and its original guard `K = Metric.closedBall z₀ δ`. AH25 gives the uniform angular estimate for each compact material set and chosen Haar measure. |
| AH23 `NativeGram.Tangent` | Apply its coefficient theorem to the same metric `g`, chart center `i = x p₀`, marking map `x`, material set `P'` and coordinate map prescribed by `e`. This recovers a coefficient regularity statement that is used internally by AH25 and absent from AH25's return. |
| AH28 `RadialFamilySublevel.Gram` | Apply its forward radial transfer to this `G,ψ,T,K`, instantiated on the open product `V₀ ×ˢ W`. Pass the C∞ coefficients from AH23 and the uniform bound supplied by AH25 for this very angular Haar measure. The resulting `χ p` and Hausdorff measure of its compact image use the same covectors. |

There is one physical family and one closed angular guard throughout. No
coefficient smoothness, chosen solution family, uniform angular estimate,
Lipschitz constant or image estimate is an input of the proposed theorem.

## Full proposed Lean type

```lean
import CriticalEmbedding.NewBatch01.NativeSublevel.Reference
import CriticalEmbedding.NewBatch01.RadialFamilySublevel.Gram

noncomputable section

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Bundle Manifold
open Set Filter Topology Module MeasureTheory Measure
open scoped ContDiff NNReal ENNReal

namespace CriticalEmbedding.NewBatch01

variable {D E F Z V S Y M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [Nontrivial Z] [MeasurableSpace Z] [BorelSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

theorem exists_reference_family_tangent_cometric_radial_sublevel_guard
    (R : D × E → F) (σ₀ : Z → E) (Ψ : E → Z) (p₀ : D) (z₀ : Z)
    {O : Set (D × E)} (hO : IsOpen O) (hbase : (p₀, σ₀ z₀) ∈ O)
    (hR : ContDiffOn ℝ ∞ R O)
    (hσ : AnalyticAt ℝ σ₀ z₀) (hΨ : AnalyticAt ℝ Ψ (σ₀ z₀))
    (hroot : (fun z => R (p₀, σ₀ z)) =ᶠ[𝓝 z₀] 0)
    (hleft : Ψ ∘ σ₀ =ᶠ[𝓝 z₀] id)
    (honto : Function.Surjective (fderiv ℝ (fun x => R (p₀, x)) (σ₀ z₀)))
    (hdim : finrank ℝ E = finrank ℝ F + finrank ℝ Z)
    {B : Set Z} (hB : IsOpen B) (hzB : z₀ ∈ B)
    (hquad : ∀ Q : QuadraticForm ℝ (ℝ × E), Q ≠ 0 → ∀ z ∈ B,
      ¬ (fun y => Q (1, σ₀ y)) =ᶠ[𝓝 z] 0)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (C : S →L[ℝ] Y)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V
      (TangentSpace 𝓘(ℝ, V) : M → Type _))
    (x : D → M) {P : Set D} (hP : IsOpen P) (hpP : p₀ ∈ P)
    (hx : ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ x P) :
    let Fₜ := (TangentSpace 𝓘(ℝ, V) : M → Type _)
    let i := x p₀
    let P' := P ∩ x ⁻¹' (trivializationAt V Fₜ i).baseSet
    let A := fun p : D => ContinuousLinearMap.inCoordinates V Fₜ
      (StrongDual ℝ V) (fun y => StrongDual ℝ (Fₜ y))
      i (x p) i (x p) (g.inner (x p))
    let G := fun p : D => LinearMap.BilinMap.toQuadraticMap
      (CriticalEmbedding.Phase1.dualMetricInCoordinates (A p)).toLinearMap₁₂
    IsOpen P' ∧ p₀ ∈ P' ∧
    (∀ p ∈ P', (G p).PosDef ∧ ∀ η : StrongDual ℝ V, G p η = η ((A p).inverse η)) ∧
    ∃ (U : Set D) (W : Set Z) (X : Set E) (ψ : D × Z → E),
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ z₀ ∈ W ∧ W ⊆ B ∧
      IsOpen X ∧ σ₀ z₀ ∈ X ∧ U ×ˢ X ⊆ O ∧
      ContDiffOn ℝ ∞ ψ (U ×ˢ W) ∧
      (∀ p ∈ U, ∀ z ∈ W, ψ (p, z) ∈ X ∧ R (p, ψ (p, z)) = 0 ∧
        Ψ (ψ (p, z)) = z ∧ ∀ x ∈ X, (R (p, x) = 0 ∧ Ψ x = z) ↔ ψ (p, z) = x) ∧
      (∀ z ∈ W, ψ (p₀, z) = σ₀ z) ∧ AnalyticOnNhd ℝ (fun z => ψ (p₀, z)) W ∧
      (∀ Q : QuadraticForm ℝ (StrongDual ℝ V), Q ≠ 0 → ∀ z ∈ W,
        ¬ (fun y => Q (e (1, ψ (p₀, y)))) =ᶠ[𝓝 z] 0) ∧
      ∃ δ : ℝ, 0 < δ ∧
        let K := Metric.closedBall z₀ δ
        IsCompact K ∧ K ⊆ W ∧
        ∃ V₀ : Set D, IsOpen V₀ ∧ p₀ ∈ V₀ ∧ V₀ ⊆ U ∩ P' ∧
          let ξ := fun w : D × Z => e (1, ψ w)
          let ν := fun w : D × Z => (Real.sqrt (G w.1 (ξ w)))⁻¹ • ξ w
          (∀ p ∈ V₀, ∀ z ∈ W, G p (ν (p, z)) = 1 ∧
            (mixedStressPencil j C (ν (p, z))).ker = (mixedStressPencil j C (ξ (p, z))).ker) ∧
          ∀ T : Set D, IsCompact T → T ⊆ V₀ →
            ∀ μ : Measure Z, IsAddHaarMeasure μ →
              ∃ (C₀ ε : ℝ) (N : ℕ), 0 < C₀ ∧ 0 < ε ∧ 0 < N ∧
                (∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                  homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                    ∀ t : ℝ, 0 < t → t < ε →
                      μ {z ∈ K | |Q (ν (p, z))| ≤ t} ≤
                        ENNReal.ofReal (C₀ * t ^ ((N : ℝ)⁻¹))) ∧
                ∀ I : Set ℝ, IsCompact I → I ⊆ Ioi 0 →
                  let χ := fun p : D => fun w : ℝ × Z => w.1 • ν (p, w.2)
                  let J := I ×ˢ K
                  let Marea := fun p : D =>
                    (Measure.hausdorffMeasure (finrank ℝ (ℝ × Z) : ℝ) :
                      Measure (StrongDual ℝ V)).restrict (χ p '' J)
                  ∃ mRad : ℝ, 0 < mRad ∧ (∀ ρ ∈ I, mRad ≤ ρ ^ 2) ∧
                    0 < mRad * ε ∧
                    ∀ η : Measure (ℝ × Z), IsAddHaarMeasure η →
                      ∃ (B₁ : ℝ) (b : ℝ≥0), 0 < B₁ ∧ 0 < b ∧
                        ∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                          homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                            ∀ t : ℝ, 0 < t → t < mRad * ε →
                              η {w ∈ J | |Q (χ p w)| ≤ t} ≤
                                  ENNReal.ofReal (B₁ * t ^ ((N : ℝ)⁻¹)) ∧
                                Marea p {ζ | |Q ζ| ≤ t} ≤
                                  ENNReal.ofReal (((b : ℝ) * B₁) * t ^ ((N : ℝ)⁻¹))

end CriticalEmbedding.NewBatch01
```

## Proof on the original product

1. Introduce the metric-coordinate definitions `Fₜ,i,P',A,G` exactly as in AH25. Apply `exists_reference_family_tangent_cometric_sublevel_guard` once and keep its `P'` assertions and its `U,W,X,ψ,δ,V₀`. Keep its unique implicit solution property on `X`, equality with the original chart on `W`, nonzero quadratic germs at the reference material, and both unit/kernel identities on the whole `V₀ ×ˢ W`.
2. Recover the actual coefficients in the chart at `i` by applying `tangentChart_cometric_posDef_and_contDiffOn_coefficients g i x` on `P'` with `hx.mono inter_subset_left`, `fun _ h => h.2` for the chart membership, and `(e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap` as its coordinate map. The theorem's internal definitions of `A,G` are definitionally equal to AH25's. Its second conjunct gives smooth coefficient functionals on `P'`. Pull them back to `O₁ = V₀ ×ˢ W` by `ContDiffOn.comp` with `contDiffOn_fst`, using `V₀ ⊆ U ∩ P'`. The first conjunct already exported by AH25 gives positivity of that same `G` on `O₁`.
3. Use `ContDiffOn.mono` on AH25's `U ×ˢ W` to get smoothness of this same `ψ` on `O₁`. For each compact `T ⊆ V₀`, the inclusions `T ⊆ V₀` and `K ⊆ W` give `T ×ˢ K ⊆ O₁`; the product of the two open sets is open and equals its interior. This pays every domain premise of AH28 on the original `δ`.
4. Apply `mixedStress_gram_family_radial_model_and_image_sublevel_bound` once to `j,C,e,G,ψ,T,K,O₁` and these witnesses. For the given angular Haar measure `μ`, take AH25's `C₀,ε,N` and return its angular assertion verbatim. For each compact `I ⊆ Ioi 0`, use AH28's common radial floor `mRad`, then specialize its angular premise to that same `μ,C₀,ε,N` and the retained actual bound. Each joint Haar measure `η` receives `B₁,b` before the variables `p,Q,t` are chosen.

## Constants and boundaries

The thresholds are `0 < t < ε` for the original Gram-unit angular estimate and `0 < t < mRad * ε` for both radial estimates. The common exponent is `(N : ℝ)⁻¹`. The model constant is `B₁` and the image constant is `(b : ℝ) * B₁`. Both are uniform for `p ∈ T`. The Hausdorff dimension in the conclusion is `finrank ℝ (ℝ × Z)`, including the radial coordinate. The material space needs completeness for the upstream implicit-function theorem. The source retains AH25's `Nontrivial Z` premise and its required finite-dimensional spaces. Empty compact choices of `T` and `I` and zero-volume compact `I` require no extra premises. Analyticity of the perturbations is unnecessary. Reverse area comparisons, weighted measures and physical sampling laws have their own upstream interfaces.

## Reuse and scope check

The read-only target revision was `29da96685ab360ed5a10128910627abda3fbb113`. The proposed production path was absent at that revision, verified by a direct path request. All 429 Issue 1 comments through `7445959117` were reviewed for overlap. AH23, AH25, AH27 and AH28 occupy their existing nodes. B07 HD5 and HD6 own the general uniform-area and weighted-pushforward nodes. This candidate only applies the actual angular and radial family interfaces to the native specified metric.

| Input | Verified plan or source SHA256 |
| --- | --- |
| AH23 `NativeGram/Tangent.lean` | `48298b973c777d2573e7a93a2310bd19318b87fc3734d42e9babef7d1d79af97` |
| AH25 `NativeSublevel/Reference.lean` | `a1ab2aa663ed775af786567d42462652783f81cfaa2094d33d50cd3d5fb7e5ed` |
| AH28 registered plan `RadialFamilySublevel/DAG.md` | `f2454d4aa78fc9fa6795cb45748bba1df46b7ed9fcc80fb8def7e5953e60817c` |

AH28 is a dependency in implementation at review time. The registered AH28 plan fixes its signature. A production build of the native consumer needs its actually checked object.
