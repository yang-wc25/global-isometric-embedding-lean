# AH34 handoff to B07’s uniform area comparison

AH34 pays the three geometric inputs of HD5 on the smaller positive-radius guard of one selected AH29 family. B07 owns the two public measure producers. At the revision inspected, their individual source checks had succeeded and their production modules were still awaiting publication. This handoff records a future application. The AH34 Lean source and its public check entry have no HD5 or HD6 import.

## Producer evidence at the inspected revision

An all-pages read of repository Issue 1 returned 467 comments through `7447007607`. B07 registered both names at `7444352324`; its fifth-package publication notice was `7444394110`. At public main `983d15ea009d299b36681396c7c952d5fdad224f`, direct repository content reads returned 404 for `CriticalEmbedding/NewBatch07/Sublevel/UniformImmersedMeasure.lean` and `UniformWeightedImmersedMeasure.lean`. The public scope record `UNIFORM_AREA_BLUEPRINT.md` was readable at Git blob `22b03fb4de042f67fac83e63d5420cbdddd31a99`.

| B07 source and proposed public name in `CriticalEmbedding.NewBatch07.Sublevel` | Actual local source SHA256 | Actual source gate | Native receipt SHA256 |
|---|---|---|---|
| `UniformImmersedMeasure.lean`, `exists_uniform_compact_immersed_hausdorff_measure_bounds` | `28f8b0f2cf3596136cd5807e3c11c58cb0062777f3e0e266d86d8f5c7759130f` | exit 0, 2.265914 s | `e530841e7f48cc297cd9ec30ac6f230eb4c8116c17a8c7009755ca7c27249f51` |
| `UniformWeightedImmersedMeasure.lean`, `exists_uniform_compact_immersed_weighted_hausdorff_bound` | `c092f513d02cdfcbc457e386c144564e7bcf42bbaa80c8c9ab8b9b3f3092d81a` | exit 0, 2.129029 s | `aeefb347e7dd70de39b0ed55a8c41aa09d06aa06ec0690f8836ad3480965e178` |

The B07 author receipts are `intake/UniformImmersedMeasure-strict.json` and `intake/UniformWeightedImmersedMeasure-strict.json` in its own workspace. Both record Lean 4.35.0 with `-j1 -DwarningAsError=true`, unchanged input bytes and empty output. The two raw logs have SHA256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`. The source hashes were recomputed from both candidate files.

B07’s `Sublevel/Verification/sixth-release-boundary.json`, SHA256 `41ebe0e437e511ae82788982564999dfa37c2b6b60656cfddb3c7e63433f02b2`, explicitly leaves the two modules, `ChecksUniformArea`, `AllChecksUniformArea` and `Verification.DependencyReport136` for separate gates. A local checks source exists. The records examined showed neither completed later checks and dependency-report gates nor a published import or post-publication readback for HD5/HD6. The two recorded source runs reported no type, API or quantifier error. Before downstream compilation, consume B07’s published module and its verified published dependencies.

## One chosen native family

1. Keep the completed AH29 invocation, including its own `ψ,Ψ,g,x,e,p₀,z₀,δ,V₀,U,W,X`. The native cometric `G p` uses this very `g` at `x p` in the chart centered at `x p₀`. Apply AH34 to those witnesses and projections. It returns `U₁ ⊆ V₀`, the smaller open angular and readout sets `W₁,X₁`, and `K₁ = Metric.closedBall z₀ (min δ ρ)`. Its strict inclusions give `K₁ ⊆ K` for the original angular estimate and `K₁ ⊆ W₁` for the radial geometry. AH34 supplies `IsCompact K₁`.
2. Choose a compact material set `T : Set D` with `T ⊆ U₁` and a compact radius set `I : Set ℝ` with `I ⊆ Ioi 0`. Put `J = I ×ˢ K₁`; `hI.prod hK₁` proves compactness. An earlier compact material set known only to lie in `V₀` needs an additional proof that it lies in `U₁` before using this geometry. Empty compact sets satisfy the hypotheses.
3. Use AH29’s model assumptions `[FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]`. Keep the product Borel structure on `ℝ × Z` and the Borel structure on the ambient covectors `StrongDual ℝ V`. Select a single `η : Measure (ℝ × Z)` with `[Measure.IsAddHaarMeasure η]`. This is the radial product-model measure. AH29’s angular measure `μ : Measure Z` is used if one also transports the earlier angular bound. AH34’s standalone measure monotonicity holds for an arbitrary measurable structure; HD5 uses the Borel instances just specified.

Use the following actual functions without changing the material, the chart or the normalization:

```lean
ξ q := e (1, ψ q)
ν q := (Real.sqrt (G q.1 (ξ q)))⁻¹ • ξ q
χ q := q.2.1 • ν (q.1, q.2.2)
π ζ := ((e.symm ζ).1)⁻¹ • (e.symm ζ).2
Λ q := (Real.sqrt (G q.1 q.2), Ψ (π q.2))
```

## Exact three inputs and constants

In HD5 specialize `P := D`, `E := ℝ × Z`, `F := StrongDual ℝ V`, `Q := T`, `K := J`, `μ := η`, `σ := χ`, and `G := Λ`. The last argument name in HD5 denotes the ambient readout and is distinct from the native quadratic form `G p` in the displayed definitions.

For every `p ∈ T` and `w ∈ J`, the three guard proofs are `p ∈ U₁` by `T ⊆ U₁`, `0 < w.1` by `I ⊆ Ioi 0`, and `w.2 ∈ W₁` by `K₁ ⊆ W₁`. Let `h` be AH34’s joint geometric conclusion specialized to this `p,w` with those proofs.

| HD5 hypothesis | AH34 payment |
|---|---|
| `ContDiffAt ℝ 1 χ (p,w)` | `h.1.of_le (by simp)` |
| `ContDiffAt ℝ 1 Λ (p,χ (p,w))` | `h.2.1.of_le (by simp)` |
| `Λ (p,χ (p,w)) = w` | `h.2.2.2`. The preceding field also retains the full joint local left-inverse identity. |

For the resulting comparison, write `χp = fun w => χ (p,w)`, `Pp = (η.restrict J).map χp`, and `Mp = (Measure.hausdorffMeasure (Module.finrank ℝ (ℝ × Z) : ℝ)).restrict (χp '' J)`. The degree is the **full radial source dimension** `1 + Module.finrank ℝ Z`. HD5 yields two common numbers `a b : ℝ≥0`, both positive. Once `T,I,K₁,η` and the family are fixed, the same numbers work for **all** `p ∈ T`:

```lean
Pp ≤ (a : ℝ≥0∞) • Mp ∧ Mp ≤ (b : ℝ≥0∞) • Pp
```

These are inequalities of measures on the same ambient covector space. They follow from HD5’s geometric premises. The earlier angular sublevel bound remains available with its original constants on the smaller ball via AH34’s direct `measure_mono` comparison, independently of the two area factors.

## Weighted specialization

HD6 has the same geometric and Haar inputs. It additionally takes a supplied `d : D × (ℝ × Z) → ℝ≥0` and `ContinuousOn d (T ×ˢ J)`. Joint continuity on that compact product supplies a common upper bound for the density; continuity on individual material slices alone does not give this input. After `T,I,K₁,η,d`, it gives one positive `c : ℝ≥0` that precedes every `p ∈ T` and satisfies

```lean
((η.restrict J).withDensity (fun w => (d (p,w) : ℝ≥0∞))).map χp ≤ (c : ℝ≥0∞) • Mp
```

The density can vanish. HD6 supplies this one-way estimate for the stated weighted model measure. Establishing an actual material sampling law, its density and normalization, a lower density bound, or dependence between sampled labels belongs to the original physical sampling producer.
