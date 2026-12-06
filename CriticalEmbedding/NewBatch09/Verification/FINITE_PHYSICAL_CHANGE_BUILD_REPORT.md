# Build report for finite simultaneous changes of the original physical residual

On baseline `840273db0a38a5a8555462d01ed97ef893b70495`, Lean 4.35.0 verified one public theorem equating the actual residual change for a finite simultaneous update with the sum of the individual changes at the same base, minus all mixed metric terms. Lake built `CriticalEmbedding.NewBatch09.Normal.FinitePhysicalChangeChecks` and `CriticalEmbedding` in 2,668 jobs. Two fresh source checks then passed with `-j 1 -DwarningAsError=true`. [Successful receipt](../Logs/finite-physical-change-third/receipts.json) · [Independent check output](../Logs/finite-physical-change-third/strict-FinitePhysicalChangeChecks.log)

## Verified public interface

In namespace `CriticalEmbedding.NewBatch09`, `D = E n`, `Y = E (criticalDim n)` and `IM = 𝓘(ℝ,D)`. The context supplies a natural number `n`, a topological space `M`, a charted space over `D` and `IsManifold IM ∞ M`. The given `MetricM` is `ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)`. The complete declaration registered before either source file existed appears below. All three frozen source copies have the same public head. [Plan](../FINITE_PHYSICAL_CHANGE_PLAN.md) · [Preimplementation record](../Logs/finite-physical-change-phase1.json) · [Issue registration](../Logs/finite-physical-change-registration.json)

```lean
theorem originalResidual_range_update_eq_sum_sub_cross
    (g : MetricM) (m : ℕ) (F : M → Y) (N : ℕ → M → Y)
    (hF : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (hN : ∀ i < m, ContMDiff IM 𝓘(ℝ,Y) ∞ (N i)) (μ : ℝ) :
    originalResidual g (F + μ • (∑ i ∈ Finset.range m, N i)) - originalResidual g F =
      (∑ i ∈ Finset.range m,
        (originalResidual g (F + μ • N i) - originalResidual g F)) -
      μ ^ 2 • (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i,
        metricCrossTerm (I := IM) (N j) (N i))
```

Each side is a section of bilinear forms on the actual tangent fibers. For each point `x` and pair `v,w`, the term with `j < i` includes both inner products pairing `dNⱼ(v)` with `dNᵢ(w)` and `dNᵢ(v)` with `dNⱼ(w)`. The subtraction sign comes from the prescribed residual `g − inducedMetric`. Multiplying both increments by the same amplitude contributes `μ²`. The formula holds for overlapping increments, arbitrary real amplitudes, and every prefix, including the empty one. Turning the mixed terms into a contraction estimate for Q04 requires quantitative control of the actual increments and their interactions. [Accepted proof](../Normal/FinitePhysicalChange.lean)

## Three checked examples and four axiom queries

1. Two arbitrary smooth increments on the same manifold give the full two-map formula at the original base `F`. The check specializes the public theorem to `m = 2`.
2. On the real Euclidean line take the identity `P`, base `3 • P` and amplitude `2`. On the unit tangent vector the single changes for `P` and `−P` are `−16` and `8`. Two copies of `P` have joint change `−40` and mixed correction `−8`. The opposite pair has joint change `0` and mixed correction `8`. This checks both signs with actual induced metrics.
3. At amplitude zero and for an empty prefix, the actual residual change vanishes as a section. The proof evaluates both tangent slots at each point. [Checked consumers](../Normal/FinitePhysicalChangeChecks.lean)

The final Lake output and the independent strict consumer both print the public theorem type. They report the same four separate axiom queries for `GlobalEmbedding.Offline.inducedMetric_actual_update`, `GlobalEmbedding.Offline.metricCrossTerm_sub_left`, `GlobalEmbedding.Offline.inducedMetric_const_rescale` and `CriticalEmbedding.NewBatch09.originalResidual_range_update_eq_sum_sub_cross`. Each reports exactly `propext`, `Classical.choice` and `Quot.sound`. [Lake output](../Logs/finite-physical-change-third/lake.log) · [Strict output](../Logs/finite-physical-change-third/strict-FinitePhysicalChangeChecks.log)

## Five recorded compiler processes

| Attempt | Command | Exit | Seconds | Captured output SHA-256 |
|---|---|---:|---:|---|
| First | Lake, both targets | 1 | 15.09 | [`15c5e19243f32bd65c5009ffc99ac0338f803106dfcf6ec640b067516219c36d`](../Logs/finite-physical-change-first/lake.log) |
| Second | Lake, both targets | 1 | 26.63 | [`67c36788873f53dc1f8262e394e4337bd6c10eba69d0f9a3bf491da2e097be00`](../Logs/finite-physical-change-second/lake.log) |
| Third | Lake, both targets | 0 | 20.18 | [`af6e59282b274dc0cf4fe08419c5109881fca4db036e171efd639168b1848ce8`](../Logs/finite-physical-change-third/lake.log) |
| Third | Fresh strict producer | 0 | 9.88 | [`e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`](../Logs/finite-physical-change-third/strict-FinitePhysicalChange.log) |
| Third | Fresh strict consumer | 0 | 7.94 | [`865e905bd4afa9e412ad40990a5c712ce6eb2bd391144a96f89f460f6d8108fd`](../Logs/finite-physical-change-third/strict-FinitePhysicalChangeChecks.log) |

The first Lake process reached four failing proof sites in the producer. At line 34, cancellation requested unavailable left and right additive-cancellation instances on the tangent bilinear form. At line 46, simplification left a subtraction of the same form. At line 82, a nested subtraction rewrite produced a metavariable as its rewrite pattern. At line 101, the empty prefix left equality of two section differences. The next producer proof evaluated the existing identities on arbitrary tangent vectors and used real arithmetic. The first failure stopped the build before it could check the consumer. The third anonymous consumer received a preventive pointwise zero-section proof before the second attempt. [First diagnostics](../Logs/finite-physical-change-first/lake.log) · [First consumer snapshot](../Logs/finite-physical-change-first/sources/FinitePhysicalChangeChecks.lean.txt) · [Second consumer snapshot](../Logs/finite-physical-change-second/sources/FinitePhysicalChangeChecks.lean.txt)

The second Lake process built the producer in 13 seconds and warned that two private helpers automatically included an unused `IsManifold` instance. The consumer failed at line 51 of the second example. The rewrite for the induced metric of the identity could not match the model-space vector with the tangent-space argument at the origin at the tactic's transparency level. The final producer added `omit [IsManifold IM ∞ M] in` at the two private declarations. The final consumer evaluated `mfderiv_id` on the actual tangent vector and applied `tangentSpaceCastModel` inside the inner product. The first two attempts each ended after Lake, before any fresh strict process. The third producer's strict output has zero bytes and its receipt records exit zero. [Second diagnostics](../Logs/finite-physical-change-second/lake.log) · [Final producer](../Normal/FinitePhysicalChange.lean) · [Final consumer](../Normal/FinitePhysicalChangeChecks.lean)

## Frozen evidence

The runner used the shared lock for every attempt and verified five repository Lean inputs and three build controls before and after each of the five recorded commands. The two candidate inputs are the producer and consumer shown for each attempt below. The remaining three Lean inputs and three controls appear in the final table. Six source copies and three copies of the runner were preserved before compilation. All three runners have SHA-256 `465abb47cec96fd71107e8b920e2fe4000f3b004c5e130516e2600051e15c57d`.

| Attempt | Receipt SHA-256 | Precommand snapshot index SHA-256 | Runner |
|---|---|---|---|
| First | [`7dcc48da3d9d4ae6ff270cd3e351df2bb08a15a0bc6f73fd889120a4e440f316`](../Logs/finite-physical-change-first/receipts.json) | [`29d75228975f61695b191594666662dc804282bd1b3eb0d3667b96cfbd48c81e`](../Logs/finite-physical-change-first/source-snapshots.json) | [First runner](../Logs/finite-physical-change-first/runner.py) |
| Second | [`b7fa4be9e1f84ec01cc966035acd66dc0ea46e44f8e8e2abd313d495c33d5607`](../Logs/finite-physical-change-second/receipts.json) | [`0dd3aa2aaa360b6228b096abb2828f6d01fe2eaa583304a180ad220c7ca1b423`](../Logs/finite-physical-change-second/source-snapshots.json) | [Second runner](../Logs/finite-physical-change-second/runner.py) |
| Third | [`e6873146457cc9c2c4873869c719f97ce2026b7d7c751018f886316c1f428753`](../Logs/finite-physical-change-third/receipts.json) | [`4f28bb4f65db9bfd9673c15a61224039d03718579ceb212e205e3fd6d92ce5ea`](../Logs/finite-physical-change-third/source-snapshots.json) | [Third runner](../Logs/finite-physical-change-third/runner.py) |

| Attempt | Producer snapshot SHA-256 | Consumer snapshot SHA-256 |
|---|---|---|
| First | [`c0b5c5c8cfae8bc38a7a8d21f1397f65e9620a7d8a6d4471e7f97d1cad65bcd4`](../Logs/finite-physical-change-first/sources/FinitePhysicalChange.lean.txt) | [`796fab9fdd49862c68777e9ed8a9ae86079396e0bc38fbf4e8bd78ea2b41dd52`](../Logs/finite-physical-change-first/sources/FinitePhysicalChangeChecks.lean.txt) |
| Second | [`a9b1b248528cf997bb735c0c6d0447df258fe9facaed7120c1cb74fc4bc86505`](../Logs/finite-physical-change-second/sources/FinitePhysicalChange.lean.txt) | [`1ac5fbc45310fcbc54190378ad7ab3e283861617dda0097851bdc4bae0f0ef2e`](../Logs/finite-physical-change-second/sources/FinitePhysicalChangeChecks.lean.txt) |
| Third | [`07c4527d6685a0aca0d8d0ad8cbeef2f33f9bf9889e5a3f981898a1519074be8`](../Logs/finite-physical-change-third/sources/FinitePhysicalChange.lean.txt) | [`4d9f3c26d69e27641c8e553c10fc55aea7f969982e937138a039257fc1802ede`](../Logs/finite-physical-change-third/sources/FinitePhysicalChangeChecks.lean.txt) |

| Shared input | SHA-256 in all three attempts |
|---|---|
| [CriticalEmbedding.lean](../../../CriticalEmbedding.lean) | `578ac60bb4d36cb83636ba667e388bce3e38106798ca3fa97bc81a97e69e2b56` |
| [CriticalEmbedding/Foundations/Target.lean](../../../CriticalEmbedding/Foundations/Target.lean) | `1790d60c10ae72d97276c01fcc7a0d9768ab989485b2b6862de667efa40119a8` |
| [CriticalEmbedding/Installation/Bridges.lean](../../../CriticalEmbedding/Installation/Bridges.lean) | `b92546b2511b6326b05ca92389babab81159132e9f7dadb0bbcc1005b96c9d2b` |
| [lakefile.lean](../../../lakefile.lean) | `8d04ed1b2bbbbc8a9fd913fcab4e58d22273e3c2a83db4978ab2bfa18f1bfc82` |
| [lake-manifest.json](../../../lake-manifest.json) | `dae25aa9caafdc207206dcee3451f7f924cf83963b017cfe314d1c1f61e17329` |
| [lean-toolchain](../../../lean-toolchain) | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
