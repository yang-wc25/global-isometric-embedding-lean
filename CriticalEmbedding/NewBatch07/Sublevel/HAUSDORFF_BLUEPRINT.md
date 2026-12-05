# Intrinsic Hausdorff measure for an actual immersed chart

Fresh claim review: all 263 Issue 1 comments through 7443228935.
Source baseline: main 4c15bdc83fef604e1c24cfa37496c17e6ca54516,
fully synchronized with no existing owned-path or public-interface changes.
Only new batch 07's Sublevel directory is owned here.

B01 owns all actual ordinary charts, inverse readings and physical host
producers. Its published ambient Schur coordinate map is same-dimensional,
so the preceding CH3 can already be applied to that map. Its ordinary host
has positive codimension, so the relevant area is model-dimensional
Hausdorff measure on the ambient space, not ambient top-dimensional Haar.
No physical sampling density or actual ordinary chart is produced here.

## Frozen graph and paths

| Node | Source | Reuse edge | Owner |
|---|---|---|---|
| HD1a/b | HausdorffEmbedding.lean | Mathlib Hausdorff image inequality, top-dimensional domain Haar uniqueness | existing definitions_reuse |
| HD2 | HausdorffPushforward.lean | HD1a/b, actual image/preimage identities, restricted map API | existing proof |
| HD3a/b | CompactImmersedMeasure.lean | HD2, local C¹ to Lipschitz on a compact set, existing actual density transfer | root |
| HD audit | HAUSDORFF_AUDIT.md | exact same-map identities, dimension and density edge cases | existing independent_audit |

No new agent, descendant or compiler stream is allowed. These files are
excluded from the frozen 111-declaration release and from the separate
three-declaration uniform-inverse packet until actually checked.

## HD1 exact set-level interfaces

Namespace `CriticalEmbedding.NewBatch07.Sublevel`. Let E be a
finite-dimensional real normed space with Borel structure and additive
Haar measure μ. Let F be any extended metric space with Borel structure.
Put `d = Module.finrank ℝ E` and
`HF = (Measure.hausdorffMeasure (d : ℝ) : Measure F)`.

`exists_hausdorff_image_factor_of_haar μ` proves

```lean
∃ κ : ℝ≥0, 0 < κ ∧ ∀ (L : ℝ≥0) (f : E → F) (S : Set E),
  LipschitzOnWith L f S →
  HF (f '' S) ≤ (κ : ℝ≥0∞) * (L : ℝ≥0∞) ^ d * μ S
```

`exists_haar_factor_of_hausdorff_image_left_inverse μ` proves

```lean
∃ κ : ℝ≥0, 0 < κ ∧ ∀ (L : ℝ≥0) (f : E → F)
    (g : F → E) (S : Set E),
  LeftInvOn g f S → LipschitzOnWith L g (f '' S) →
  μ S ≤ (κ : ℝ≥0∞) * (L : ℝ≥0∞) ^ d * HF (f '' S)
```

The positive factors are the two actual domain Haar normalizations:
`HE = κ_forward • μ` and `μ = κ_reverse • HE`.
Use the existing `LipschitzOnWith.hausdorffMeasure_image_le`;
the reverse direction uses the genuine equality `g '' (f '' S) = S`.
S need not be measurable. F needs no Haar measure, finite-dimensional
structure, vector-space structure or local finiteness of HF.

## HD2 exact measure interface

`exists_haar_hausdorff_pushforward_factors μ` fixes the two finite
positive factors before all maps, guards and Lipschitz constants:

```lean
∃ a b : ℝ≥0, 0 < a ∧ 0 < b ∧
  ∀ (Lf Lg : ℝ≥0) (f : E → F) (g : F → E) (K : Set E),
    MeasurableSet K → LeftInvOn g f K →
    LipschitzOnWith Lf f K → LipschitzOnWith Lg g (f '' K) →
    (μ.restrict K).map f ≤
      ((a : ℝ≥0∞) * (Lg : ℝ≥0∞) ^ d) • HF.restrict (f '' K) ∧
    HF.restrict (f '' K) ≤
      ((b : ℝ≥0∞) * (Lf : ℝ≥0∞) ^ d) • (μ.restrict K).map f
```

Measurability of f is derived on μ.restrict K from its Lipschitz
continuity there. Neither global measurability nor measurability of
`f '' K` is an extra input: a measurable test A permits
`Measure.restrict_apply hA` even for this restriction set.

For each measurable A the exact tested sets are
`B = (f ⁻¹' A) ∩ K` and `A ∩ (f '' K)`.
Use `Set.image_preimage_inter` to identify `f '' B`, and the
guarded left inverse for the reverse image. The order of the constants is
essential: the inverse Lipschitz constant controls pushed-forward μ from
above; the forward constant controls intrinsic Hausdorff measure from above.

## HD3 compact C¹ and actual density

Here F is a real normed space with Borel structure, but may be infinite
dimensional. E retains its finite-dimensional real structure and Haar μ.

`exists_compact_immersed_hausdorff_measure_bounds` takes
`(f : E → F) (g : F → E) {K : Set E} (hK : IsCompact K)`,
`(hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x)`,
`(hg : ∀ y ∈ f '' K, ContDiffAt ℝ 1 g y)`,
and `(hleft : LeftInvOn g f K)`, and concludes

```lean
∃ C D : ℝ≥0, 0 < C ∧ 0 < D ∧
  (μ.restrict K).map f ≤ (C : ℝ≥0∞) • HF.restrict (f '' K) ∧
  HF.restrict (f '' K) ≤ (D : ℝ≥0∞) • (μ.restrict K).map f
```

Both compact Lipschitz constants are genuinely produced from the actual
germs. Forward continuity makes the same actual image compact. Choose
`C = 1 + a*Lg^d` and `D = 1 + b*Lf^d`; neither Lipschitz
constant itself needs to be positive.

`exists_compact_immersed_weighted_hausdorff_bound` adds
`(ρ : E → ℝ≥0) (hρ : ContinuousOn ρ K)` and gives

```lean
∃ C : ℝ≥0, 0 < C ∧
  ((μ.restrict K).withDensity (fun x => (ρ x : ℝ≥0∞))).map f ≤
    (C : ℝ≥0∞) • HF.restrict (f '' K)
```

This is the existing actual density-transfer theorem applied to the same
pushforward and the same image restriction. A compact upper density bound
suffices for this one direction. No reverse weighted comparison is claimed
without an actual positive uniform density floor.

## Audit obligations

Empty K, dimension zero, Lf=0, Lg=0 and zero density must remain valid.
Only a left inverse on K is required; a right inverse on an ambient open
set would be inappropriate in positive codimension. The guarded left inverse
excludes self-intersections within that guard. Hausdorff measure is restricted
to the actual image f''K. The ambient Hausdorff measure need not be sigma-finite
or locally finite. A continuous positive density on compact K can support a
later two-sided comparison, but mere almost-everywhere positivity cannot.

The known Mathlib global-isometry Hausdorff identity is reused if needed,
not re-proved. Original Stress/NullChartProjection higher-codimension
ambient-null results and B01's actual immersion/ordinary refinements retain
their ownership. No new physical sampling law, material-uniform inverse,
determinant coefficient identity or global isometric embedding is asserted.
