# A common angular modulus for a compact family of continuous real errors

**Source review only.** The headers and proof fragments below were checked against the pinned Mathlib source. They have not been compiled. The existing continuous-map modulus and supremum norm supply both witnesses directly in a consumer.

## Uniform diagonal estimate

```lean
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Compact

example {K Θ : Type*} [TopologicalSpace K] [CompactSpace K]
    [PseudoMetricSpace Θ] [CompactSpace Θ]
    (e : K × Θ × Θ → ℝ) (he : Continuous e)
    (hdiag : ∀ (k : K) (θ : Θ), e (k, θ, θ) = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ (k : K) (θ τ : Θ),
      dist τ θ < δ → |e (k, θ, τ)| < ε
```

The input is right-associated, so `e (k, θ, τ)` means `e (k, (θ, τ))`. Move the **last** angle to the first slot before currying. The curried function varies the sample angle and evaluates at a fixed pair of slow parameter and query angle.

```lean
let b : C(Θ × (K × Θ), ℝ) :=
  ⟨fun z => e (z.2.1, z.2.2, z.1),
    he.comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).prodMk continuous_fst))⟩
let F : C(Θ, C(K × Θ, ℝ)) := b.curry
```

The defining equality is `F τ (k, θ) = e (k, θ, τ)`. In particular, `F θ (k, θ) = e (k, θ, θ)`. Compactness of `K × Θ` supplies the supremum metric on the inner continuous-map space. The outer source `Θ` has the compact pseudometric structure required by `ContinuousMap.modulus`. The inner supremum ranges over every `(k, θ)`, so its radius works for all of them.

```lean
intro ε hε
refine ⟨F.modulus ε hε, F.modulus_pos, ?_⟩
intro k θ τ hτθ
have h := (ContinuousMap.dist_apply_le_dist (f := F τ) (g := F θ) (k, θ)).trans_lt
  (F.dist_lt_of_dist_lt_modulus ε hε hτθ)
change dist (e (k, θ, τ)) (e (k, θ, θ)) < ε at h
simpa only [hdiag, Real.dist_0_eq_abs] using h
```

`F.modulus_pos` supplies the positive radius even when `K` or `Θ` is empty. The estimate uses `dist τ θ` in the sampling theorem's original order. The hypothesis on `K` is compactness of its given topology. No metric or separation class on `K`, completeness assumption, or point selected from either space enters the calculation.

## A common nonnegative upper bound

For this part the domain can be any compact topological space. In the application take `X := K × Θ`. If the raw input is `c₀ : X → ℝ` with proof `hc₀ : Continuous c₀`, set `c := (⟨c₀, hc₀⟩ : C(X, ℝ))`.

```lean
example {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (c : C(X, ℝ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, c x ≤ M :=
  ⟨‖c‖, norm_nonneg c, c.apply_le_norm⟩
```

The same witness bounds absolute values. The pointwise inequality is `c.norm_coe_le_norm x : ‖c x‖ ≤ ‖c‖`, with `Real.norm_eq_abs` for a real value. When `X` is empty, the norm is still defined and the universal pointwise assertion is vacuous.

## Pinned source evidence

The repository's `lake-manifest.json` records Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679` at lines 18–21. The manifest's 3,531 bytes have SHA-256 `dae25aa9caafdc207206dcee3451f7f924cf83963b017cfe314d1c1f61e17329`. The table gives SHA-256 digests of the full checked source files.

| File and declarations | Bytes | SHA-256 |
|---|---:|---|
| `Mathlib/Topology/CompactOpen.lean`, lines 430 and 435. `ContinuousMap.curry` and the definitional pointwise identity `curry_apply`. [Pinned source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/CompactOpen.lean#L430) | 27,493 | `9b88002a010a8a867a1acacac5a493cf40b5523abf6e6d55fb0913c9a64e1736` |
| `Mathlib/Topology/ContinuousMap/Compact.lean`, lines 80, 115, 197, 223, 424, 432, 435 and 438. Supremum pseudometric, `dist_apply_le_dist`, `norm_coe_le_norm`, `apply_le_norm`, `uniform_continuity`, `modulus`, `modulus_pos` and `dist_lt_of_dist_lt_modulus`. [Pinned source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/ContinuousMap/Compact.lean#L424) | 19,791 | `56c5186080621e088ba10ab1624fe4ffdc6413ec2d3ac38a1a015421d0bda00d` |
| `Mathlib/Topology/MetricSpace/Pseudo/Defs.lean`, line 1123. `Real.dist_0_eq_abs`. [Pinned source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L1123) | 59,565 | `439b654ee8a5ccb0a8639254517edad5a3ab56176d4a7d45220ac1364dcb3126` |
| `Mathlib/Topology/Compactness/Compact.lean`, line 1096. The product of compact spaces carries a `CompactSpace` instance. [Pinned source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/Compactness/Compact.lean#L1096) | 65,709 | `7ef84d960ea9d82555538957ff85cdfefd5e1814f626e95d5477810450c2cfd6` |
| `Mathlib/Analysis/Normed/Group/Real.lean`, line 58. `Real.norm_eq_abs` gives the absolute-value reading of the upper bound. [Pinned source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Normed/Group/Real.lean#L58) | 4,373 | `235dd178401b9964e081ab97d238fd440807adc0f82e8d2cf46015278a13bd51` |

## Material application

The physical construction must supply its actual field and the two continuous real readings in the given metrics. For a chosen operator field, `c (k, θ)` must bound its physical operator norm at that point. The variation reading `e (k, θ, τ)` must bound the norm of the difference of the two actual sample values in their common fiber and vanish on the diagonal. If these readings are the norms themselves, the comparisons are equalities. Smoothness of sampled sections is a separate input to the smooth reconstruction consumer. [Sampling assumptions](TorusSamplingWeights.lean) · [Smooth section consumer](ChecksTorusSmoothness.lean)

For an approximation tolerance `ε > 0`, apply the displayed modulus at `ε / 2` and use its strict bound as the weak input bound in the sampler. The bound `M = ‖c‖` works for every selected sample. Producing the physical field, proving continuity of the same-metric readings and establishing the physical endpoint remain with the original Stress construction.
