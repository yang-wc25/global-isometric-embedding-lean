# Follow-up graph: scaled radial area and the same two-label event

Frozen before implementation on 2026-12-05. Baseline main is
`bab014fc980a6f2af239e6cc263ece892078a5d0`; all 310 Issue 1 comments through
`7443845886` were read. The latest 89 foreign blobs were synchronized exactly,
with no intersection with the 58 project modules in the pending 129-query
import closure. Public coordination, root, Lake, pins and own sources did not
change. This graph is auxiliary to original Q02.04, not a new owner of the
actual determinant, physical frame, sampling law or mixed_bad_measure.

| Node | New file | Existing inputs | Existing direct owner |
|---|---|---|---|
| C8 | ScaledRadialSublevel.lean | C3 actual polynomial sublevel theorem, Real rpow identities | proof |
| C9 | ExceptionalSections.lean | Boxes.prod_measure_le_of_section_le, toMeasurable, prod_prod | definitions_reuse |
| C10a/b | IndependentStrata.lean | C9, Mathlib measure-preserving product associativity/swap, prod_mono, map_mono, scalar-product identities | root |
| audit | ChecksSampling.lean, SAMPLING_AUDIT.md | same event, real coordinate order, zero/degenerate boundaries and density quantifiers | independent_audit |

All new paths are under `CriticalEmbedding/NewBatch07/Sublevel/`. Existing
119 published declarations and the queued ten-declaration candidate remain
frozen. This next packet is excluded from their gates and publication.

## C8: cancel the actual common radial scale

```lean
theorem volume_bivariate_sublevel_le_scaled
    {n i j : ℕ} {Rx Ry a h C₀ η : ℝ} {S : Set (ℝ × ℝ)}
    (p : Polynomial (Polynomial ℝ))
    (hdeg : p.natDegree ≤ n) (hinner : (p.coeff j).natDegree ≤ n)
    (hn : 0 < n) (hRx : 0 < Rx) (hRy : 0 < Ry)
    (ha : 0 < a) (hh : 0 < h) (hC : 0 ≤ C₀)
    (hcoeff : a * h ^ (η / 2) / 2 ≤ |(p.coeff j).coeff i|)
    (hrect : S ⊆ Icc (-Rx) Rx ×ˢ Icc (-Ry) Ry)
    (hv : ∀ z ∈ S, |bivariatePolynomialEval p z| ≤ C₀ * a * h ^ η) :
    (volume.prod volume) S ≤ ENNReal.ofReal
      ((2 * bivariateCoefficientLengthConstant n Rx Ry * C₀) ^
        (((2 * n : ℕ) : ℝ)⁻¹) * h ^ (η / (4 * (n : ℝ))))
```

Use measure monotonicity into the actual measurable polynomial sublevel set,
then C3. S need not be measurable. The real exponent η is arbitrary; h need
not be at most one. Let H=h^(η/2)>0. Combine the two rpow factors before
canceling a and H, using h^η=H*H. C₀ may be zero and is never divided out.
The resulting constant is independent of a; for the paper a=varrho^n.
No selected-exponent-sum or homogeneity premise is needed here because the
actual coefficient floor is explicit. Its geometric producer remains Q02.

## C9: one exceptional angular set and actual good sections

```lean
theorem prod_measure_le_of_section_le_off_exception
    {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    (μ : Measure Y) (ν : Measure X) [SFinite ν]
    {A N : Set Y} {R : Set X} {E : Set (Y × X)} {a b : ℝ≥0∞}
    (hE : MeasurableSet E) (hsupp : E ⊆ A ×ˢ R)
    (hN : μ N ≤ a)
    (hsec : ∀ y ∈ A \ N, ν (Prod.mk y ⁻¹' E) ≤ b) :
    (μ.prod ν) E ≤ a * ν R + μ A * b
```

Replace N by its actual toMeasurable envelope. Bound the bad part by that
envelope times R; use the already proved Boxes theorem only on the measurable
good part of E. A, N and R need not be measurable, and the statement allows
extended-real constants. Finite broad boxes supply finite real constants at
the application. Do not repeat Tonelli or the existing uniform-section proof.

## C10: preserve the two complete labels and the same event

For types A,B,C,D with measurable spaces, measures μ:Measure A, ν:Measure B,
μ':Measure C, ν':Measure D and `[SFinite ν] [SFinite μ'] [SFinite ν']`,
the first public theorem is

```lean
theorem measurePreserving_regroup_two_strata
    (μ : Measure A) (ν : Measure B) (μ' : Measure C) (ν' : Measure D)
    [SFinite ν] [SFinite μ'] [SFinite ν'] :
    MeasurePreserving
      (fun z : (A × B) × (C × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((μ.prod ν).prod (μ'.prod ν')) ((μ.prod μ').prod (ν.prod ν'))
```

Use existing product associativity, swap, product and composition, following
exactly ((angle1,radius1),(angle2,radius2)) to
((angle1,angle2),(radius1,radius2)). No new product measure is defined.

The second theorem `two_strata_event_le_of_exception_sections` takes the
same measures/instances, `(law₁ : Measure (A × B)) (law₂ : Measure (C × D))`,
`(D₁ D₂ : ℝ≥0)`, and actual joint-density dominations

```lean
hdom₁ : law₁ ≤ (D₁ : ℝ≥0∞) • (μ.prod ν)
hdom₂ : law₂ ≤ (D₂ : ℝ≥0∞) • (μ'.prod ν')
```

Then take `{U N : Set (A × C)} {R : Set (B × D)}`,
`{E : Set ((A × C) × (B × D))} {a b : ℝ≥0∞}` and exactly

```lean
hE : MeasurableSet E
hsupp : E ⊆ U ×ˢ R
hN : (μ.prod μ') N ≤ a
hsec : ∀ y ∈ U \ N, (ν.prod ν') (Prod.mk y ⁻¹' E) ≤ b
```

It concludes

```lean
  (Measure.map
    (fun z : (A × B) × (C × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
    (law₁.prod law₂)) E ≤
  (D₁ : ℝ≥0∞) * (D₂ : ℝ≥0∞) *
    (a * (ν.prod ν') R + (μ.prod μ') U * b)
```

The input product law₁.prod law₂ is independence of the two complete labels;
neither λᵢ is required to factor into angular and radial marginals. Obtain
the reference domination using existing prod_mono and scalar identities,
push through the actual regrouping, and apply C9 to the same E. Dᵢ=0 and
empty sets remain valid. This theorem does not infer conditional independence
after fixing other labels; the original full product sampling law must
provide that reduction. No actual prescribed sampling density is replaced.

## Audit boundaries

Check C₀=0, η=0 and positive h outside (0,1] for C8's algebra. For C9 retain
the zero-exception and empty-support cases without new measurability inputs.
For C10 test a coordinate-sensitive finite event and joint label densities
that need not be internally independent. The event in the output must be
the pushforward of the original two-label law, with a genuine measurable
regrouping. The numerical exponent min(s/2,1/(4n),1) and its h-dependent
density loss are a separate subsequent algebraic combination, not assumed
proved by these statements.

## Lexical implementation correction

The first C10 strict run rejected identifiers beginning with the reserved
Lean token `λ`. The two measure binders are spelled `law₁` and `law₂` in
Lean code. This is only alpha-renaming: types, order, hypotheses, actual
measures, regrouping and conclusions are unchanged. The initial C10 source
and complete failure output remain archived. C11 was renamed before its
first compiler invocation and is not recorded as a compiler failure.
