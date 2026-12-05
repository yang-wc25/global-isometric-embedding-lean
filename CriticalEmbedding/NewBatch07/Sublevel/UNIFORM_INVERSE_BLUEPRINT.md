# Uniform inverse families: graph and signatures fixed before implementation

Scope: new batch 07 only, `CriticalEmbedding/NewBatch07/Sublevel/`.
Fresh source baseline: main `2a5ffede6cbd84f8ec5c9e2e9f3b40401895845a`.
The lead reread all 247 available Issue 1 comments through 7443029171.
No existing claim assigns these generic compact-family inverse estimates.
B01 retains actual ordinary charts and actual normalized quadratic families;
original Q02 retains physical sampling, determinant/Hessian and stratum data.
The public root, dependency pins and shared DAG are unchanged.

## DAG and ownership

| Node | Owned source | Inputs | Output | Implementer |
|---|---|---|---|---|
| CH4 | UniformInverseLipschitz.lean | actual compact product, continuous forward family, joint C¹ inverse germs; Mathlib local C¹ and compact Lipschitz API | one L before every parameter | existing definitions_reuse |
| CH5a | UniformInverseMeasure.lean | CH4, CH2 Haar factor, actual guarded left-inverse identities | one finite positive measure factor before every parameter | existing proof |
| CH5b | UniformInverseMeasure.lean | CH5a, compact bound of the actual continuous density, CH2 density transfer | one finite positive weighted measure factor before every parameter | existing proof |
| CH5 audit | UNIFORM_INVERSE_AUDIT.md | complete types, examples, actual compiler and axiom receipts | independent quantifier and same-map audit | existing independent_audit |

No additional agents, descendants or compilation streams. Root owns aggregate
checks, final Lake/axiom gates, synchronization and main-only publication.
These future files are excluded from the currently frozen 111-declaration packet.

## Exact function-level signature

Namespace `CriticalEmbedding.NewBatch07.Sublevel`.

```lean
theorem exists_uniform_inverse_lipschitz_on_compact_images
    {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set P} {K : Set E} (hQ : IsCompact Q) (hK : IsCompact K)
    (f : P × E → F) (hf : ContinuousOn f (Q ×ˢ K))
    (G : P × F → E)
    (hG : ∀ p ∈ Q, ∀ x ∈ K, ContDiffAt ℝ 1 G (p, f (p,x))) :
    ∃ L : ℝ≥0, ∀ p ∈ Q,
      LipschitzOnWith L (fun y => G (p,y)) ((fun x => f (p,x)) '' K)
```

Construct the actual compact image
`T = (fun z : P × E => (z.1, f z)) '' (Q ×ˢ K)`.
Each C¹ germ gives a local Lipschitz neighborhood on T.
Mathlib's `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`
chooses a single L on T. Compose with `y ↦ (p,y)`, whose Lipschitz
constant is 1. No finite dimension, parameter measure, convexity or
connectedness enters this function-level statement.

## Exact raw-measure signature

```lean
theorem exists_uniform_inverse_family_measure_bound
    {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) (ν : Measure F)
    [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {Q : Set P} {K : Set E} (hQ : IsCompact Q) (hK : IsCompact K)
    (f : P × E → F) (hf : ContinuousOn f (Q ×ˢ K))
    (G : P × F → E)
    (hG : ∀ p ∈ Q, ∀ x ∈ K, ContDiffAt ℝ 1 G (p, f (p,x)))
    (hleft : ∀ p ∈ Q, ∀ x ∈ K, G (p, f (p,x)) = x) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ p ∈ Q,
      (μ.restrict K).map (fun x => f (p,x)) ≤ (C : ℝ≥0∞) • ν
```

Reuse CH2's κ fixed for the two Haar measures and CH4's single L.
Choose `C = 1 + κ * L ^ finrank ℝ E`. Measurability of each f_p
is proved only for μ.restrict K from the given continuity on Q × K.
No global measurability, Jacobian, desired measure bound or
parameter-dependent comparison constant is an input.

## Exact weighted-measure signature

`exists_uniform_inverse_family_weighted_measure_bound` has the same
arguments as the raw theorem, followed by
`(ρ : P × E → ℝ≥0) (hρ : ContinuousOn ρ (Q ×ˢ K))`, and concludes

```lean
    ∃ C : ℝ≥0, 0 < C ∧ ∀ p ∈ Q,
      ((μ.restrict K).withDensity (fun x => (ρ (p,x) : ℝ≥0∞))).map
        (fun x => f (p,x)) ≤ (C : ℝ≥0∞) • ν
```

The ambient density function may be arbitrary outside the guarded product.
Compactness produces one finite D bounding ρ, and the actual CH2 transfer
gives one factor `1 + D*C`. Density zero, empty Q/K and dimension zero
are included. No probability normalization is asserted.

## Reuse and mathematical boundary

Reuse the pinned Mathlib C¹→local Lipschitz and compact Lipschitz
theorems, then the actual CH1/CH2 producers already strictly checked here.
The new statement requires joint C¹ inverse germs in parameter and target.
It is a sufficient condition, not a claim that merely fiberwise C¹ and
joint continuity provide uniform inverse derivatives. The weaker explicit
CH2 interface remains available when a geometric producer has a different
source of uniform Lipschitz bounds.

The selected constants depend on the fixed Q,K,f,G,μ,ν (and ρ).
Nothing here produces a uniform constant while those data change.
Same-dimensional intrinsic coordinates are essential to the Haar comparison;
a lower-dimensional host is not assigned ambient higher-dimensional Haar
sampling. Actual paper charts, sampling laws and parameter compactification
remain the geometric owners' obligations. This auxiliary graph cannot
by itself close Theorem 1.
