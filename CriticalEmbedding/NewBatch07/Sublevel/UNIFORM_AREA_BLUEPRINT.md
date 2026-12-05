# Follow-up graph: uniform intrinsic image measure for the same family

Frozen before code on 2026-12-05. All 328 Issue 1 comments through
`7444122538` were reviewed, including the intervening B09 IL claim
`7443856107`. Main `c84f8c4112ddd864677eb3af7bdbe5b2c76f29e3` was
synchronized by 188 exact foreign blobs. Its changes do not intersect the
current 66-module project import closure; no existing Lean source, root,
Lake pin or owned path changed. B01 AH15 is a fixed Gram-normalized chart
consumer and AH16 is joint Gram-family regularity/angle persistence. Both
explicitly leave uniform material-family Hausdorff constants open.

| Node | New production file | Direct reuse | Existing direct owner |
|---|---|---|---|
| HD5 | UniformImmersedMeasure.lean | CH4 common inverse Lipschitz constant, Mathlib compact local-Lipschitz theorem, HD2 fixed Haar/Hausdorff normalizations | definitions_reuse |
| HD6 | UniformWeightedImmersedMeasure.lean | HD5, compact continuous density bound, existing map_withDensity_le_of_map_le_smul | proof |
| audit | ChecksUniformArea.lean, UNIFORM_AREA_AUDIT.md | actual compact image, common constants and degeneracies | independent_audit |

Only `CriticalEmbedding/NewBatch07/Sublevel/` is touched. These two modules
are excluded from the current 129-, 133- and 134-declaration gates. No new
agents or compilers are created. Actual B01/material Schur/Gram families,
common guards and inverse germs remain their original producers' obligations.

## Exact common arguments

Both public declarations use the following typeclasses and arguments in
this order:

```lean
    {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {Q : Set P} {K : Set E} (hQ : IsCompact Q) (hK : IsCompact K)
    (σ : P × E → F)
    (hσ : ∀ p ∈ Q, ∀ x ∈ K, ContDiffAt ℝ 1 σ (p, x))
    (G : P × F → E)
    (hG : ∀ p ∈ Q, ∀ x ∈ K, ContDiffAt ℝ 1 G (p, σ (p, x)))
    (hleft : ∀ p ∈ Q, ∀ x ∈ K, G (p, σ (p, x)) = x)
```

P needs no finite dimension or measurable structure. F needs no finite
dimension, completeness or Haar measure. The dimension parameter below is
always `Module.finrank ℝ E`, and the Hausdorff measure is restricted to the
actual image of the same K under the same slice σ.

## HD5: both comparison constants before all parameters

The public name is
`exists_uniform_compact_immersed_hausdorff_measure_bounds`.
After the common arguments it concludes exactly

```lean
    ∃ C D : ℝ≥0, 0 < C ∧ 0 < D ∧ ∀ p ∈ Q,
      (μ.restrict K).map (fun x => σ (p, x)) ≤ (C : ℝ≥0∞) •
        (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F).restrict
          ((fun x => σ (p, x)) '' K) ∧
      (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F).restrict
          ((fun x => σ (p, x)) '' K) ≤
        (D : ℝ≥0∞) • (μ.restrict K).map (fun x => σ (p, x))
```

Joint forward C1 gives continuity on Q×K and a common forward Lipschitz
constant: use ContDiffAt.exists_lipschitzOnWith locally, then
LocallyLipschitzOn.exists_lipschitzOnWith_of_compact on the actual compact
product. Do not use the convex-set theorem, since Q and K need not be convex,
and do not add another public generic Lipschitz lemma. In each parameter
slice, apply the product-distance inequality directly so inherited metric
instance records agree.

Use the published CH4 `exists_uniform_inverse_lipschitz_on_compact_images`
for one inverse constant Lg on the actual compact image graph. HD2
`exists_haar_hausdorff_pushforward_factors` supplies fixed a,b from the same
μ. Choose C=1+a*Lg^d and D=1+b*Lf^d once, before introducing p. Apply HD2 to
each actual σ slice and G slice with its original guarded left inverse.
No desired measure bound is an extra assumption.

## HD6: one bound for the actual varying source density

The public name is
`exists_uniform_compact_immersed_weighted_hausdorff_bound`.
It has all common arguments, followed by

```lean
    (ρ : P × E → ℝ≥0) (hρ : ContinuousOn ρ (Q ×ˢ K))
```

and concludes

```lean
    ∃ C : ℝ≥0, 0 < C ∧ ∀ p ∈ Q,
      ((μ.restrict K).withDensity (fun x => (ρ (p, x) : ℝ≥0∞))).map
        (fun x => σ (p, x)) ≤ (C : ℝ≥0∞) •
          (Measure.hausdorffMeasure (Module.finrank ℝ E : ℝ) : Measure F).restrict
            ((fun x => σ (p, x)) '' K)
```

Consume HD5 once. Compactness and hρ produce one finite bound M for ρ over
Q×K. Each actual slice is measurable on μ.restrict K by its local forward
continuity; no globally measurable chart is assumed. Apply the existing
bounded-density pushforward transfer, choosing 1+M*C as the shared positive
constant. The density is merely nonnegative; do not claim a reverse weighted
comparison without a common strictly positive lower bound.

## Independent audit

Cover empty Q/K, a zero-dimensional source and an ambient space of strictly
larger dimension. Keep the same actual slice/image in each comparison and
ensure the constants occur before every parameter. The earlier family
σ_p(x)=p*x for p in (0,1] shows why compactness or a genuine common inverse
germ cannot be discarded. Fiberwise smoothness and joint continuity alone
do not replace the joint C1 inverse premise. No material uniformity is claimed
for a B01 family until its real joint σ,G and common K fulfill these inputs.
