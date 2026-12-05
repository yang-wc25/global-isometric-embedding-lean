# AH25 candidate · the prescribed tangent cometric on the reference-family guard

This pre-implementation proposal contains one source, `NativeSublevel/Reference.lean`,
and one public theorem in `CriticalEmbedding.NewBatch01`. It directly consumes
the existing reference-family estimate and the native tangent-cometric producer.

## Proposed public statement

```lean
open GlobalEmbedding.Paper CriticalEmbedding.Phase1 Bundle Manifold
open Set Filter Topology Module MeasureTheory Measure
open scoped ContDiff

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

theorem exists_reference_family_tangent_cometric_sublevel_guard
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
                ∀ p ∈ T, ∀ Q : QuadraticForm ℝ (StrongDual ℝ V),
                  homogeneousCoefficientNorm (Q.comp e.toLinearMap) = 1 →
                    ∀ t : ℝ, 0 < t → t < ε →
                      μ {z ∈ K | |Q (ν (p, z))| ≤ t} ≤
                        ENNReal.ofReal (C₀ * t ^ ((N : ℝ)⁻¹))
```

## Order of construction

1. Use the true material point `i = x p₀` as the center of the tangent
   chart. From `hx.continuousOn.isOpen_inter_preimage hP` and the
   trivialization's `open_baseSet` obtain an open `P'`. The center
   belongs to its own chart by `mem_baseSet_trivializationAt`. Membership
   in `P'` supplies `MapsTo x P' chart.baseSet` by projection, and
   `hx.mono inter_subset_left` supplies the required smoothness there.
2. Apply AH23 `tangentChart_cometric_posDef_and_contDiffOn_coefficients`
   **once**, with the original `g`, center `i`, actual `x`, set `P'` and
   fixed test map `(e.symm.trans (homogeneousCoordinateEquiv E)).symm.toLinearMap`.
   This supplies exactly the displayed native reading and positivity on
   `P'` as well as the coefficient regularity required by AH19.
3. Apply AH19 `exists_reference_family_gram_unit_sublevel_guard` **once** to
   this literal `G` and `P'`. Keep its witnesses `U,W,X,ψ,δ,V₀`. The
   new statement displays the original equation, readout and local
   uniqueness, equality with the prescribed reference chart, angular
   analyticity and every nonzero original quadratic germ on that same
   reference slice. The true unit reading and physical kernel equality
   hold on `V₀ × W`. The material inclusion `V₀ ⊆ U ∩ P'` keeps the
   normalized readings inside the generated tangent chart.
4. The single positive radius `δ` gives `K = closedBall z₀ δ ⊆ W`
   before choosing a compact material subset or a measure. For every
   compact `T ⊆ V₀` and every additive Haar `μ` on the angular model
   `Z`, choose `C₀, ε, N` once. The estimate is uniform for every
   material parameter in that compact subset, every original quadratic of
   the specified coefficient norm one, and each `0 < t < ε`. The
   constants may depend on `T` and `μ`.

## Boundary cases and the physical interpretation

The parameter space may have dimension zero and any chosen compact material
subset may be empty. The actual initial mark forces the original reference
neighborhoods and the generated material chart to contain a point.
The guard is a positive-radius closed ball in finite-dimensional `Z`.
AH19 requires `Nontrivial Z` for its unit angular directions; the
zero-dimensional angular model lies outside this particular theorem.
The equation codomain `F` may have dimension zero. Its dimension and
that of the chart model `E` still satisfy the stated equality.
The projective equivalence `e` identifies a nontrivial homogeneous
coordinate space with `StrongDual ℝ V`. Consequently a zero-dimensional
`V` cannot provide that input. The native-cometric producer itself
allows zero-dimensional models and degenerate linear tests.

All regularity, positivity and the native reading of `G` follow from the
prescribed tangent metric and the material map on the specified open
neighborhood. On `V₀` the normalized covector is explicitly
`ν = (sqrt (G ξ))⁻¹ • ξ` for the *same* original pencil and chart.
The measure is the supplied angular-model Haar measure. Relating this
coordinate normalization and that measure to the paper's elected physical
radius, frame, material family and geometric surface density belongs to
their geometric producers. The equation, its angular surjectivity and the
reference nonzero quadratic germs remain genuine upstream inputs.

No production source or compilation is part of this planning artifact.
