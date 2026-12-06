# T17: positive pairing of a chord with its endpoint derivative

The first compiler round verified `CriticalEmbedding.NewBatch10.exists_local_chord_tangent_coercivity` and its anonymous normal-chord consumer. The theorem gives one positive constant and one neighborhood before either endpoint is chosen. Its right side uses the actual derivative at the second endpoint. This adds one mathematical theorem if published. T16 was published at `9ded5c45e50c7af100d8e6199d923ed46fa49285`, with all 33 selected files read back and independently checked. The current published inventory is 96 names; T17 would increase it to 97, comprising 80 theorems, including four historical named checks, and 17 definitions. The T16 joint validation retains its 96-name scope. [Registration](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7447871540) · [T16 publication readback](verification/normal-inclusion-export-publication-readback.json)

## Exact contract

The complete registered header is:

```lean
theorem exists_local_chord_tangent_coercivity {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → F} {a : E}
    (hf : ContDiffAt ℝ 1 f a) (hinj : Function.Injective (fderiv ℝ f a)) :
    ∃ c : ℝ, 0 < c ∧ ∃ U ∈ 𝓝 a, ∀ x ∈ U, ∀ y ∈ U,
      c * ‖x - y‖ ^ 2 ≤ inner ℝ (f x - f y) ((fderiv ℝ f y) (x - y))
```

There are five caller instances. Finite dimensionality is required only for the source. Neither target completeness nor target finite dimensionality is assumed. The source needs no inner product or nontriviality instance. The proof includes a zero-dimensional source and coincident endpoints without dividing by their distance. [Producer](LocalImmersionCoercivity.lean) · [Actual full type](verification/local-immersion-coercivity-2026-12-05/round-1/LocalImmersionCoercivityChecks-strict.log)

Write `A = fderiv ℝ f a`. The pinned finite-dimensional injectivity theorem gives a positive lower bound `m` for `A`. With `δ = m / 4`, strict differentiability controls every chord relative to `A` in one neighborhood, and continuity of the derivative controls the actual `fderiv ℝ f y` in another. On their intersection, let `h = x - y`, `q = f x - f y` and `t = fderiv ℝ f y h`. Then `‖t - q‖ ≤ 2 * δ * ‖h‖` and `3 * δ * ‖h‖ ≤ ‖t‖`. The real Cauchy–Schwarz inequality gives the required signed bound with `c = 3 * δ ^ 2`. This uses the existing lower-bound, strict-derivative and inner-product APIs directly. [Frozen plan and dependency graph](LocalImmersionCoercivityPlan.md) · [Independent proof audit](LocalImmersionCoercivityAudit.md)

The external observer has no named declaration. Its single anonymous example obtains one neighborhood such that a chord in the orthogonal complement of the range of the actual endpoint derivative forces equality of the two endpoints. The vector `fderiv ℝ f y (x - y)` belongs to that range, so its inner product with the normal chord is zero. The positive lower bound then forces the coordinate distance to vanish. This consumer does not assume closedness of the derivative range or completeness of the target. [Checked normal-chord consumer](LocalImmersionCoercivityChecks.lean)

## Actual verification

Registration occurred before either Lean file existed, against main `72434fcd59c7bdb2bf80658d04a458e937236d13`. The pre-registration plan was 10,790 bytes, Git blob `18ad1ff9208d19c10e8a88e815778b97e8a4a5be`. The registered plan appends the Issue receipt and preserves that prefix verbatim. The producer header and the complete anonymous consumer header match it exactly. [Pre-registration evidence](verification/local-immersion-coercivity-phase1-before-registration.json) · [Registration readback](verification/local-immersion-coercivity-registration.json)

The sole actual compiler round queued at 23:54:14.745046 UTC, acquired the shared lock at 23:57:42.326845 UTC and finalized at 23:58:17.024611 UTC on 5 December 2026. Root subsequently collected session 20314 with exit zero. No failed or interrupted T17 compiler attempt preceded it. Both strict commands used `lake env lean -j 1 -DwarningAsError=true`, with `LEAN_NUM_THREADS=1` under the shared compiler lock.

| Gate | Start UTC | Finish UTC | Seconds | Exit | Recorded output |
| --- | --- | --- | ---: | ---: | --- |
| Lake build of six prerequisite entries | 23:57:42.337491 | 23:57:47.076747 | 4.739256 | 0 | 2496 jobs; zero warnings |
| Strict producer | 23:57:47.078456 | 23:57:55.443730 | 8.365274 | 0 | One native axiom query; zero warnings |
| Strict observer | 23:57:55.445277 | 23:58:03.281998 | 7.836721 | 0 | One complete type, one native axiom query, one anonymous consumer; zero warnings |
| Lake build of the observer and `CriticalEmbedding` | 23:58:03.288732 | 23:58:17.020917 | 13.732185 | 0 | 2623 jobs; eight module-system import warnings |

The final eight warnings comprise **one new observer import warning** and seven replayed dependency warnings. The new observer imports `Mathlib.Analysis.InnerProductSpace.Orthogonal` as an ordinary non-module-system consumer. Lake suggests adopting the module system. The other warnings are five from the existing `GlobalEmbedding.Paper.InducedMetric` and two from `CriticalEmbedding.Foundations.Target`. The producer already uses `module` and five `public import` declarations; the observer successfully imports its public theorem. Changing the observer import to `public` would not address Lake's module-header check. Both direct strict commands produced zero warnings. [Final Lake log](verification/local-immersion-coercivity-2026-12-05/round-1/lake-build.log)

The producer and observer each printed exactly `[propext, Classical.choice, Quot.sound]` for the new theorem. The observer printed all five instance binders and the full conclusion, with no elided caller premise. Seven source/control files, three verifier/plan files and eight pinned Mathlib source entries retained their recorded hashes throughout all four gates. The two candidate snapshots and verifier snapshot match their executed inputs. The existing cache was used; the job counts are not a claim of a clean rebuild or a full-project proof of Theorem 1. [Actual receipt](verification/local-immersion-coercivity-2026-12-05/round-1/receipt.json) · [Independent machine audit](verification/local-immersion-coercivity-audit.json)

| Artifact | Git blob |
| --- | --- |
| Producer | `65f72476ddbd37e08817ea56ee6c7a6e7000b873` |
| Observer | `acec152c5ba4108f40d085863691974a83a88efb` |
| Registered plan | `16c5a736cf8f8b9941f6271ee65e34d3b3e8231b` |
| Runner | `26a40e39067852a04a9de2bc5fb79293653c4940` |
| Round receipt | `8e7b9eae294582fb816bcca7940842e0dedf0817` |

## Reuse and remaining boundary

The pinned upstream `GlobalEmbedding.Offline.UniformDiagonalSeparation` contains useful projected-displacement and diagonal-separation results. Its estimates control a fixed left projection and injectivity of the same perturbed map at both endpoints. They do not directly provide this signed pairing with the derivative at a moving endpoint or exclude a chord normal to the reference immersion. Although its header calls it an offline candidate, its declarations occur in the upstream main theorem's source dependency graph and are used by `Upgrade.IncidenceOriginalDiagonal`. That label alone does not establish either acceptance or rejection. The present T17 commands do not constitute a new verification of that upstream module. [Precise reuse handoff](LocalNormalChordReuse.md)

Original Reference retains the manifold chart transfer, the open neighborhood of the entire diagonal, the normal-section push-off, off-diagonal intersections and parity argument. T17 supplies the normed-space analytic leaf and its checked anonymous consequence. Its chart and normal-bundle uses in the handoff document remain a proposed composition until their owner elaborates and validates them. The prescribed-metric Theorem 1, with its absolute threshold and unrestricted closed manifolds, remains open. Publication is a checkpoint followed by continued work.
