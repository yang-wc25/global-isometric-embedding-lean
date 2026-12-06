# Anonymous interface check for the native radial readout

The proposed verification module is `CriticalEmbedding.NewBatch01.NativeOrdinaryFamily.Consumer`. It checks the reference family and the radial readout at the ordinary angle chosen by the caller. The only production declaration in this scope remains `exists_native_ordinary_family_at_elected_mixedStress_angle`.

## Complete type of the anonymous example

```lean
import CriticalEmbedding.NewBatch01.NativeOrdinaryFamily.Reference
import CriticalEmbedding.NewBatch01.NativeRadialImmersion.Reference

noncomputable section

open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients.Continuation Manifold
open Bundle (ContMDiffRiemannianMetric)
open Set Filter Topology Module
open scoped ContDiff

namespace CriticalEmbedding.NewBatch01

example
    {D E V S Y M : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
    {r : ℕ} (hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] Y) (p₀ : D)
    {O : Set D} (hO : IsOpen O) (hpO : p₀ ∈ O)
    (hB : ContDiffOn ℝ ∞ B O) (honto : Function.Surjective (B p₀))
    (hsquare : finrank ℝ S = finrank ℝ Y + finrank ℝ V)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (hcorank : finrank ℝ (mixedStressPencil j (B p₀) (e (1,0))).ker = r)
    (hn : Function.Surjective
      ((rankQNormalBlock (mixedStressRieszPencil j (B p₀) (e (1,0)))).comp
        (mixedStressRieszPencil j (B p₀)))) :
    let κ := fun p : D => fun θ : E =>
      finrank ℝ (mixedStressPencil j (B p) (e (1,θ))).ker
    ∃ (d : ℕ) (U₀ : Set E), IsOpen U₀ ∧ (0 : E) ∈ U₀ ∧
      (0 : E) ∈ closure (U₀ ∩ {θ : E | κ p₀ θ = 2}) ∧
      let Z := RectPivotData (r - 2) 2 2 × (Fin d → ℝ)
      finrank ℝ Z + 5 = finrank ℝ V ∧
      ∀ θ ∈ U₀, κ p₀ θ = 2 →
        ∃ (H : OpenPartialHomeomorph Z {y : E // κ p₀ y = 2})
          (Ψ : E → Z) (z₀ : Z),
          z₀ ∈ H.source ∧ (H z₀).val = θ ∧
          ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V
              (TangentSpace 𝓘(ℝ, V) : M → Type _))
            (x : D → M) (P : Set D), IsOpen P → p₀ ∈ P →
            ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ x P →
            let Fₜ := (TangentSpace 𝓘(ℝ, V) : M → Type _)
            let i := x p₀
            let A := fun p : D => ContinuousLinearMap.inCoordinates V Fₜ
              (StrongDual ℝ V) (fun y => StrongDual ℝ (Fₜ y))
              i (x p) i (x p) (g.inner (x p))
            let G := fun p : D => LinearMap.BilinMap.toQuadraticMap
              (CriticalEmbedding.Phase1.dualMetricInCoordinates (A p)).toLinearMap₁₂
            ∃ (U : Set D) (W : Set Z) (X : Set E) (ψ : D × Z → E) (δ : ℝ),
              0 < δ ∧ Metric.closedBall z₀ δ ⊆ W ∧
              (∀ z ∈ W, ψ (p₀, z) = (H z).val) ∧
              (∀ p ∈ U, ∀ z ∈ W, ∀ y ∈ X,
                (κ p y = 2 ∧ Ψ y = z) ↔ ψ (p, z) = y) ∧
              let ξ := fun q : D × Z => e (1, ψ q)
              let ν := fun q : D × Z => (Real.sqrt (G q.1 (ξ q)))⁻¹ • ξ q
              let χ := fun q : D × (ℝ × Z) => q.2.1 • ν (q.1, q.2.2)
              let π := fun ζ : StrongDual ℝ V => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
              let Λ := fun q : D × StrongDual ℝ V =>
                (Real.sqrt (G q.1 q.2), Ψ (π q.2))
              ∃ (U₁ : Set D) (W₁ : Set Z) (δ₁ : ℝ),
                IsOpen U₁ ∧ p₀ ∈ U₁ ∧ U₁ ⊆ U ∧
                IsOpen W₁ ∧ z₀ ∈ W₁ ∧ W₁ ⊆ W ∧
                0 < δ₁ ∧ δ₁ < δ ∧ IsCompact (Metric.closedBall z₀ δ₁) ∧
                Metric.closedBall z₀ δ₁ ⊂ Metric.closedBall z₀ δ ∧
                Metric.closedBall z₀ δ₁ ⊂ W₁ ∧
                ∀ (p : D) (w : ℝ × Z), p ∈ U₁ → 0 < w.1 → w.2 ∈ W₁ →
                  ContDiffAt ℝ ∞ χ (p, w) ∧ ContDiffAt ℝ ∞ Λ (p, χ (p, w)) ∧
                  ((fun q : D × (ℝ × Z) => Λ (q.1, χ q)) =ᶠ[𝓝 (p, w)] Prod.snd) ∧
                  Λ (p, χ (p, w)) = w
```

The displayed type ends before its proof. The implementation closes the namespace after the anonymous proof.

## Witnesses and proof dependencies

1. Apply `exists_native_ordinary_family_at_elected_mixedStress_angle` once to `hr, j, B, p₀, hO, hpO, hB, honto, hsquare, e, hcorank, hn`, with the manifold type fixed to `M`. Retain its `d,U₀`, openness, center, accumulation and model dimension. Introduce the caller's `θ ∈ U₀` of physical corank two. The corresponding branch supplies `H,Ψ,z₀`, the source membership, the center equality and `AnalyticAt ℝ Ψ θ` before the metric is introduced. Use `ordinary_pivot_model_nontrivial hr` for the concrete model `Z`, including when `d = 0`.
2. Introduce `g,x,P` and their original hypotheses. Apply the material-dependent branch of that same chart once, retaining its `U,W,X,ψ,δ`. Keep the closed ball in `W`, the reference-fiber equality, and the full physical corank/readout equivalence on `U,W,X`. Those conclusions in the example use exactly these original witnesses. Set `σ₀(z) = (H z).val`.
3. Apply `exists_native_radial_readout_on_reference_guard` once with `j, C = B p₀, e, g, x, hx, σ₀, Ψ, p₀, z₀, ψ`. Use the same `U` for its two material sets `U` and `V₀`. For `p ∈ U`, the input for the latter is the pair consisting of that membership and the AH38 conclusion `p ∈ P ∩ x ⁻¹' (trivializationAt V Fₜ (x p₀)).baseSet`. Supply the AH38 open neighborhoods and their centers. Rewrite `θ ∈ X` and the new `AnalyticAt ℝ Ψ θ` using `(H z₀).val = θ`. The AH38 reference equality at `z₀ ∈ W` gives `ψ (p₀,z₀) = σ₀ z₀`. Its pointwise readout on `U ×ˢ W` gives the required left inverse there. Supply its original positive `δ` and smoothness of `ψ`.
4. Retain the resulting `U₁,W₁,ρ` and set `δ₁ = min δ ρ`. Use AH34's strict inclusions, compactness and all four radial conclusions directly on the chosen new guard. Its definitions of `G,ξ,ν,χ,π,Λ` use the same metric, marking map, chart, coordinate family and readout as the example. No second ordinary angle, chart or metric is selected.

The module imports only the two public production modules named in the sketch. The canonical `Checks` module can import this verification module and keep its single production-name axiom query. The anonymous example checks consumption of the bound data and introduces no additional public name.

## Revision to explicit universal binders

Lean 4.35.0 left an unbound local expression in the original anonymous declaration's goal before the first proof tactic ran. Elaborating the input binders together as a universal proposition yields a closed goal. The eight proof arguments whose names do not occur in the proposition now have underscore-prefixed binder names. The proof still introduces these arguments and uses them in the AH38 application. The input order, binder types, six independent universes, 17 typeclass instances and the whole result are preserved. Undoing the two outer binder delimiters and these eight local name changes reproduces the original header byte for byte. The original declaration and its diagnostics remain above and in `Logs/consumer-binder-diagnostics/`.

The replacement header is 3,748 bytes and its SHA-256 is `6899515efed753cd077d6e4a8205292339e471190a690b2c62e9701df94eadae`.

```lean
example : ∀
    {D E V S Y M : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]
    {r : ℕ} (_hr : 4 ≤ r)
    (j : S ≃ₗ[ℝ] SymmetricSquare V) (B : D → S →L[ℝ] Y) (p₀ : D)
    {O : Set D} (_hO : IsOpen O) (_hpO : p₀ ∈ O)
    (_hB : ContDiffOn ℝ ∞ B O) (_honto : Function.Surjective (B p₀))
    (_hsquare : finrank ℝ S = finrank ℝ Y + finrank ℝ V)
    (e : (ℝ × E) ≃L[ℝ] StrongDual ℝ V)
    (_hcorank : finrank ℝ (mixedStressPencil j (B p₀) (e (1,0))).ker = r)
    (_hn : Function.Surjective
      ((rankQNormalBlock (mixedStressRieszPencil j (B p₀) (e (1,0)))).comp
        (mixedStressRieszPencil j (B p₀)))),
    let κ := fun p : D => fun θ : E =>
      finrank ℝ (mixedStressPencil j (B p) (e (1,θ))).ker
    ∃ (d : ℕ) (U₀ : Set E), IsOpen U₀ ∧ (0 : E) ∈ U₀ ∧
      (0 : E) ∈ closure (U₀ ∩ {θ : E | κ p₀ θ = 2}) ∧
      let Z := RectPivotData (r - 2) 2 2 × (Fin d → ℝ)
      finrank ℝ Z + 5 = finrank ℝ V ∧
      ∀ θ ∈ U₀, κ p₀ θ = 2 →
        ∃ (H : OpenPartialHomeomorph Z {y : E // κ p₀ y = 2})
          (Ψ : E → Z) (z₀ : Z),
          z₀ ∈ H.source ∧ (H z₀).val = θ ∧
          ∀ (g : ContMDiffRiemannianMetric 𝓘(ℝ, V) ∞ V
              (TangentSpace 𝓘(ℝ, V) : M → Type _))
            (x : D → M) (P : Set D), IsOpen P → p₀ ∈ P →
            ContMDiffOn 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ x P →
            let Fₜ := (TangentSpace 𝓘(ℝ, V) : M → Type _)
            let i := x p₀
            let A := fun p : D => ContinuousLinearMap.inCoordinates V Fₜ
              (StrongDual ℝ V) (fun y => StrongDual ℝ (Fₜ y))
              i (x p) i (x p) (g.inner (x p))
            let G := fun p : D => LinearMap.BilinMap.toQuadraticMap
              (CriticalEmbedding.Phase1.dualMetricInCoordinates (A p)).toLinearMap₁₂
            ∃ (U : Set D) (W : Set Z) (X : Set E) (ψ : D × Z → E) (δ : ℝ),
              0 < δ ∧ Metric.closedBall z₀ δ ⊆ W ∧
              (∀ z ∈ W, ψ (p₀, z) = (H z).val) ∧
              (∀ p ∈ U, ∀ z ∈ W, ∀ y ∈ X,
                (κ p y = 2 ∧ Ψ y = z) ↔ ψ (p, z) = y) ∧
              let ξ := fun q : D × Z => e (1, ψ q)
              let ν := fun q : D × Z => (Real.sqrt (G q.1 (ξ q)))⁻¹ • ξ q
              let χ := fun q : D × (ℝ × Z) => q.2.1 • ν (q.1, q.2.2)
              let π := fun ζ : StrongDual ℝ V => ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
              let Λ := fun q : D × StrongDual ℝ V =>
                (Real.sqrt (G q.1 q.2), Ψ (π q.2))
              ∃ (U₁ : Set D) (W₁ : Set Z) (δ₁ : ℝ),
                IsOpen U₁ ∧ p₀ ∈ U₁ ∧ U₁ ⊆ U ∧
                IsOpen W₁ ∧ z₀ ∈ W₁ ∧ W₁ ⊆ W ∧
                0 < δ₁ ∧ δ₁ < δ ∧ IsCompact (Metric.closedBall z₀ δ₁) ∧
                Metric.closedBall z₀ δ₁ ⊂ Metric.closedBall z₀ δ ∧
                Metric.closedBall z₀ δ₁ ⊂ W₁ ∧
                ∀ (p : D) (w : ℝ × Z), p ∈ U₁ → 0 < w.1 → w.2 ∈ W₁ →
                  ContDiffAt ℝ ∞ χ (p, w) ∧ ContDiffAt ℝ ∞ Λ (p, χ (p, w)) ∧
                  ((fun q : D × (ℝ × Z) => Λ (q.1, χ q)) =ᶠ[𝓝 (p, w)] Prod.snd) ∧
                  Λ (p, χ (p, w)) = w
```
