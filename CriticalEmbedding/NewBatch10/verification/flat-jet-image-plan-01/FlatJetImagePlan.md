# T29: the image of a flat-jet set has zero volume

## Scope and mathematical contract

This is a phase-one plan for one public theorem in `CriticalEmbedding/NewBatch10/FlatJetImage.lean`, together with two anonymous consumers in `FlatJetImageChecks.lean`. The new name is `CriticalEmbedding.NewBatch10.volume_image_eq_zero_of_iteratedFDeriv_eq_zero`. No new definition of jets, Taylor polynomials, Hausdorff dimension, Hölder continuity, or measure is introduced. The proof must use the existing actual `iteratedFDeriv`, `GlobalEmbedding.Offline.frechetTaylor`, and `MeasureTheory.volume`.

The complete producer prefix is recorded in `producer-declaration.txt`: 593 UTF-8 bytes with one final LF, Git `5cc06d5c6b5049c9bfd5a240ab013dc23caebcb7`, SHA-256 `821ddc1ca5ec1169e09bd97bc4d7c9ebb268c113a0988563576caa756a74a7d7`. It uses the two ordinary imports in the reuse proposal and opens `CriticalEmbedding.NewBatch10`. The namespace is closed after the eventual proof. Its seven-line mathematical declaration is 427 bytes without a final LF and is unchanged across all three role reviews:

```lean
theorem volume_image_eq_zero_of_iteratedFDeriv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m k : ℕ} {s : Set E} {f : E → (Fin m → ℝ)}
    (hf : ∀ x ∈ s, ContDiffAt ℝ (k + 1) f x)
    (hflat : ∀ x ∈ s, ∀ j : ℕ, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j f x = 0)
    (hdim : Module.finrank ℝ E < (k + 1) * m) :
    MeasureTheory.volume (f '' s) = 0
```

The actual target is the finite function space with its sup norm and canonical product Lebesgue measure. The source has no measure. The set and its image need not be measurable. The regularity premise is ambient finite-order regularity at every retained point; it is not regularity only within an arbitrary set. An application on an open smooth chart must produce this ambient premise. The strict inequality is essential to this contract. The cases `k=0`, empty sets, and zero-dimensional sources remain included. For `m=0` its dimension premise is impossible, consistent with the measure of a singleton zero-dimensional target.

## Reuse and fixed inputs

`lakefile.lean` already imports globalEmbedding at `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`, compatible with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). No dependency configuration or pin changes are needed.

The two direct imports are `GlobalEmbedding.Offline.TaylorAlongLine` and `Mathlib.Topology.MetricSpace.HausdorffDimension`. The first supplies the actual segment Taylor remainder, including its `k!` denominator. The second supplies the relative-neighborhood Hölder image bound and imports the finite-coordinate Hausdorff-to-volume identity. Existing finite-order continuity, convex-ball, finite-sum and extended-real arithmetic APIs pay the intervening steps. The reuse reviewer checked the fixed Mathlib and globalEmbedding sources, all 106 accepted B10 names and the identified project snapshots. The coordinator must complete the current remote claim and source-increment check before registering this leaf.

The producer and consumers use ordinary legacy file headers. The pinned Taylor module is legacy; Lean 4.35 rejects a modern `module` file importing it, including through `public import`. This was found by reading the actual compiler source before registration, not by a native T29 run. The proof and independent reports preserve the earlier proposed module context and its correction. No upstream module is copied or modified to bypass this rule.

## Dependency graph

| Node | Dependencies | Exact obligation |
| --- | --- | --- |
| F0 | Fixed source inventory and current claims | Freeze the complete producer and both consumer headers; retain the existing Taylor and measure definitions and pins. |
| F1 | F0; finite-order `ContDiffAt.eventually`; continuity of the highest iterated derivative | At each center in `s`, choose one positive-radius ambient ball and one positive bound for the order `k+1` derivative, valid at every point of the ball. These choices precede both Taylor endpoints. |
| F2 | F1; convexity of the ball | For any two selected points `y,z` in that same ball, every point `y+t • (z-y)` for `t∈[0,1]` has the required regularity and the same derivative bound. The segment need not stay in `s`. |
| F3 | F0; actual finite Taylor sum; `hflat` at the moving left endpoint | The order-zero summand is `f y`; every other summand has precisely `1≤j≤k` and vanishes. The actual polynomial equals `f y`, including `k=0`. |
| F4 | F2, F3; existing Taylor remainder | On `s` intersected with the ball, prove the two-point bound with coefficient `B/k!` and exponent `k+1`, then convert it to `HolderOnWith` on a relative neighborhood. Use the same ball and coefficient for all pairs. |
| F5 | F4; existing local Hölder dimension theorem; finite-dimensional source dimension | Bound the image dimension by `finrank(E)/(k+1)`. Use the given strict natural-number inequality to obtain a strict comparison with target dimension `m`, with the actual NNReal and ENNReal coercions justified. |
| F6 | F5; top-dimensional Hausdorff measure of `Fin m → ℝ` | Deduce zero volume for the actual image set. No prior measurability is required. |
| F7 | F6; actual order-one Fréchet derivative identity | Instantiate the theorem on the two entire zero-jet loci described below, proving their real derivative and dimension premises. |
| F8 | F0–F7; fresh native environment and source guards | Execute strict producer and consumer compilation, independent full type and axioms queries, independent same-body anonymous audits, and explicit Lake checks. Only actual successful results can advance acceptance. |

Every mathematical intermediate in F1–F6 remains proof-local. The public surface is one theorem. No lemma assumes the desired Hölder bound, flat-image nullity, general Sard, or a stronger parameter first-jet submersion as an additional input.

## Actual consumers

The complete legacy consumer specification is `checks-declarations.txt`: 364 bytes, Git `35958a50b9ac04b3e9ac555ca46360e60433a332`, SHA-256 `3358122c0b89d3d81bb881bb4d5f837b4564ffe325be93008a4ed438ee22a603`. It imports the producer once and contains these unchanged headers:

```lean
example (f : (Fin 3 → ℝ) → (Fin 2 → ℝ)) (hf : ContDiff ℝ 2 f) :
    MeasureTheory.volume (f '' {x | fderiv ℝ f x = 0}) = 0

example (f : (Fin 2 → ℝ) → (Fin 1 → ℝ)) (hf : ContDiff ℝ 3 f) :
    MeasureTheory.volume
      (f '' {x | fderiv ℝ f x = 0 ∧ iteratedFDeriv ℝ 2 f x = 0}) = 0
```

The first uses `k=1` and `3<4`, converting the actual zero continuous-linear derivative to the zero order-one multilinear derivative. The second uses `k=2` and `2<3`, with the second actual derivative supplied by set membership. Both use the same original function and its entire displayed subset. Their bodies must call the new public theorem and may not replace the result by a constant-function demonstration or an assumed flatness contract.

The consumer file has no new public names. For actual independent type/axiom examination, mechanically replace only its two `example` tokens by distinct private theorem names, preserving every other type and proof byte. Check that reversing those two replacements recovers the exact canonical file, then append private full-type and axiom queries. The canonical anonymous examples themselves have no persistent name for a later `#print axioms` query.

## Native gate and publication order

This phase contains no Lean proof body and no native T29 result. After claim registration, only the complete plan, declarations and three role reviews are published under this window's verification path. Root and the original independent auditor must each retrieve every published file in full at the fixed commit before authorizing the two local proof candidates.

All current T28 source, query, runner, private input and lock state remain frozen. Its sole queued session is 8794 (`combined-t28-02`). The anonymous S1 work already has its own published phase-one contract. T29 does not add a concurrent native request or modify either predecessor. Its native checks occur sequentially after the earlier actual results are handled, in one guarded lock interval, using the original lock files and at most one Lean worker. Failed gates retain their exact sources, outputs and exit states.

Required evidence for T29 is strict author and independent producer/consumer compilation with fresh output paths; an independent import with the full ascribed public type and actual `#print axioms`; same-body private consumer type/axiom checks; explicit `lake --no-cache build CriticalEmbedding.NewBatch10.FlatJetImageChecks`; the ordinary root `lake --no-cache build`; and a fresh Lake-environment type/axiom query. Run Lean with `-j 1 -DwarningAsError=true` and `LEAN_NUM_THREADS=1`. Check source/configuration/pin identities before and after, ordinary import visibility, and outputs using only standard Lean axioms. The explicit module target is necessary because the default root exposes only the target proposition.

## Link to the remaining theorem proof

This leaf pays the zero-differential branch when a source of dimension `m+1` maps to dimension `m≥2`, and the twice-flat part of the scalar plane-to-line base case. The other scalar branch, where the Hessian is nonzero, still needs a genuine regular-level curve and the existing equal-dimensional critical-image-null theorem. Positive-rank critical points still need the existing smooth adapted coordinates, a rank comparison, lower-target-dimensional induction, and Fubini applied to compact critical-value images. The three attached general Sard reviews explain those remaining branches; they are not being claimed or accepted by this one leaf.

The original Reference L15/L16 relative family, its shared parameter coordinates, endpoint collars, and actual geometric first-jet generation remain with their owners. Changing internal ambient block dimensions is a separate reviewed proposal. No part of T29 declares either construction completed or changes Theorem 1's signature. Current accepted B10 names remain 106, T28/S1/T29 add no accepted names, and Theorem 1 remains OPEN.
