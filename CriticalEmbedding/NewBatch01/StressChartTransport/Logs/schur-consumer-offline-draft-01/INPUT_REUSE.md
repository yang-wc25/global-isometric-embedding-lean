# Reuse of actual smooth stress-chart transitions

This is a read-only input handoff for AH39. It introduces no node, claim, source implementation or compiled result. The A3 candidate continues to require its frozen `hJ` input.

## Existing producer on a fixed overlap

Fix two actual atlas trivializations e_i,e_j of the canonical stress bundle and a smooth material-point map x on O. Retain both MapsTo hypotheses x(O) subset e_i.baseSet and x(O) subset e_j.baseSet. The charts are fixed; the preferred indexAt is not claimed to vary smoothly.

The existing `stressBundleCore_isContMDiff` provides the smooth core structure. Mathlib's `VectorBundleCore.instContMDiffVectorBundle` supplies the induced smooth vector bundle. With both trivializations in its atlas, `ContMDiffOn.coordChangeL` gives operator-valued smoothness of the actual transition

```text
T(p) = phi_j(x(p)) composed with inverse(phi_i(x(p))).
```

The direction is fixed by `Bundle.Trivialization.comp_continuousLinearEquivAt_eq_coord_change`. For normed-space parameter and operator models, `contMDiffOn_iff_contDiffOn` (and its `ContMDiffOn.contDiffOn` alias) converts this to ordinary Frechet smoothness. No new general smooth-transition theorem is needed.

## Identify the caller's actual j before using it

If the caller has proved j(p)=T(p) composed with a fixed model isomorphism s on O, the literal relative operator in AH39 is

```text
J(p) = inverse(s) * inverse(T(p0)) * T(p) * s.
```

Here * denotes composition in the displayed order. The center factor inverse(T(p0)) must remain: transitions between two different fixed charts need not be the identity at the center. Smoothness follows by composing the already smooth T with these fixed continuous linear maps. If matching induced tangent/stress coordinates make the caller's actual j constant, the corresponding J is the identity; that identification must be established for those coordinates.

The original positive and inverse pure-tensor formulas are `stressBundleCore_localTriv_product` and `stressBundleCore_trivializationAt_symmL_product`. They identify both tensor slots with the real tangent chart. The algebraic carrier identification `stressFiberEquiv` alone does not prove topological smoothness of a varying chosen chart.

These canonical geometric declarations use a finite-dimensional real inner-product tangent model. AH39 intentionally accepts a more general normed V and arbitrary j. Smoothness of x alone imposes no regularity on an independently chosen j, so its generic hJ premise remains in the contract. The actual geometric identification belongs to its existing owner.

## Quantitative boundaries

B08 already defines `relativeStressChart` and proves its contraction factorization. Its `projectedCovectorCoefficient_cutoff_jetBudget_of_forcing_support` consumes the relative-chart JetBudget. The qualitative smoothness just described does not produce those quantitative derivative prices or radius margins. B08's work and the original physical-coordinate construction remain unchanged.

## Immutable sources actually read

Project sources are fixed at `81f112550c8141bf488ce4e7302f4ea574e45aff`; Mathlib is fixed at `56a005855ea17e0b0958f73ec801ae140b0a1679`.

| Source | Git blob |
|---|---|
| [StressBundleCore](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/81f112550c8141bf488ce4e7302f4ea574e45aff/CriticalEmbedding/Foundations/Phase1/StressBundleCore.lean) | 99d1246f33a880fc60ba132815137b67f0d37ba5 |
| [StressGeometry](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/81f112550c8141bf488ce4e7302f4ea574e45aff/CriticalEmbedding/Foundations/Phase1/StressGeometry.lean) | d2c47cc804b6688f8d80b9d0b84da35eb8d77dab |
| [B08 relative chart and jets](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/81f112550c8141bf488ce4e7302f4ea574e45aff/CriticalEmbedding/NewBatch08/ForcingSupportedCutoffJets.lean) | c8308ce69ace8b98a74199aa23004d637846b956 |
| [Smooth vector bundle API](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/VectorBundle/Basic.lean) | d92d5ddd8741ccf5cf789d38c5c70db93b435092 |
| [Actual coordinate-change identity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Topology/VectorBundle/Basic.lean) | 1d7abae47792f25c6c5902929043d0e78a8d9b14 |
| [Normed-space smoothness equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Geometry/Manifold/ContMDiff/NormedSpace.lean) | 990e7586d1fc62124a890181af2fc85fe24fe300 |

All six full source bodies were read and hashed by the lead. The reuse role separately checked the actual transition APIs and ownership. This is source reuse evidence only: zero new Lean commands and zero new public declarations.
