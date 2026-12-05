# Guarded square roots on a broad coordinate patch

`CriticalEmbedding/NewBatch08/GuardedSqrtChart.lean` consumes W5a/W5b for the
fixed manuscript at lines 3049–3075. The parent coordinates publication under
the W5 claim in Issue 1, comment 7441287282. The four signatures below are in
`CriticalEmbedding.NewBatch08`. The module imports `GuardedSqrt`.

- `guardedSqrt_contMDiff_of_chart` takes an open subset O of a real manifold
  with corners, tsupport ζ ⊆ O, and Q smooth to order k on O. Outside O the
  total representative of Q can take arbitrary values. The global guard ζ
  and signed correction e are smooth to order k, ζ is nonnegative, Q is
  positive on O away from tsupport e, and the actual intensity ζ²Q+e is
  positive on tsupport e. The canonical square root is globally smooth to
  order k. Apply the local-Q result on the whole manifold using O as a
  neighborhood of each point in tsupport ζ.
- `guardedSqrt_tsupport_subset_guard` uses ζ ≥ 0 and the plateau premise
  e(x) ≠ 0 → ζ(x) = 1. Rewrite the actual root as ζ·sqrt(Q+e) by W5a and use
  Mathlib's support-of-product inclusion.
- `guardedSqrt_hasCompactSupport` deduces compact support from compact
  support of ζ under those same two hypotheses.
- `guardedSqrt_tsupport_eq_guard` gives equality of the two closed supports
  under the additional source positivity premises. At ζ(x) ≠ 0, either the
  full intensity is positive on tsupport e or e(x) = 0 and ζ(x)²Q(x) > 0.
  Taking the closure of this ordinary-support inclusion gives the reverse
  inclusion.

No construction or regular extension of Q away from O is needed.

## Open-subtype input and choice of representative

Mathlib provides `Function.extend`, `Function.Injective.extend_apply` and
`contMDiffAt_subtype_iff` for an open subtype. Its `ContMDiff.extend_zero`
requires the local field itself to have compact support. Here the guard
localizes the baseline; no support condition on the baseline is needed.

- `guardedSqrt_contMDiff_of_openBaseline` accepts a genuinely local
  `QO : U → ℝ` for `U : TopologicalSpace.Opens M`, smooth on its subtype.
  It applies the standard zero-default `Function.extend` to obtain a total
  representative, without asserting this representative is globally smooth.
  The nonzero correction lies on the unit plateau. Its closed support
  therefore lies in tsupport ζ and hence in U. The actual positive floor
  hypotheses use QO only on U, including the positive intensity on the
  closed correction support. The conclusion is global smoothness of the
  canonical root of the corresponding guarded intensity.
- `guardedIntensity_and_sqrt_congr_of_chart` states simultaneous global
  equality of the intensities and their canonical roots for any two total
  representatives equal on U, assuming only tsupport ζ ⊆ U. The signed
  correction is the same in both formulas and need not vanish outside U.
