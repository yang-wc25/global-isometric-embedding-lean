# Verified source inventory and unresolved imports

| Asset | Evidence | Phase 1 decision |
|---|---|---|
| Mathlib | [Mathlib `56a00585`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) | Candidate common pin; used by both previous Yang Lean projects. Map manifold, `mfderiv`, smooth metric, tensor, Euclidean, compactness and topology imports to actual declarations. |
| Existing parallelizable Lean export | [`global-embedding-lean` `3f5c2a6b`](https://github.com/yang-wc25/global-embedding-lean/tree/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b) | Same Lean 4.35.0 and exact Mathlib revision. Read `MainTheorem.lean`, `docs/PROOF_GUIDE.md`, and package module boundaries. Reuse low-level modules via adapters where tested. The prior endpoint assumes parallelizability and uses `s_n+1`; it is not the new theorem. |
| Development/archive | [`global-embedding` `e81c8183`](https://github.com/yang-wc25/global-embedding/tree/e81c8183cb1d6c7ccd6ef7643fa292ec31afe991) | Inspect for unique parallelization and geometry helpers, not a second default import when overlapping with the export; distinguish accepted nodes from candidates. Do not mirror the private archive. |
| Local critical-dimension Lean formalization | The manuscript cites [Yang–Wang local theorem](https://hexagonmath.org/2610.00378v4), not a Lean declaration. | **Not located yet.** No owner repository found by the GitHub name search. Look for user-provided/private/local checkout or exact module before claiming reuse. The paper is not a substitute for checked Lean source. |
| Sphere eversion | [upstream `33ab3d62`](https://github.com/leanprover-community/sphere-eversion/tree/33ab3d626854a0f0f04ed5772e3102d652e96475), v4.35.0, Mathlib v4.35.0 tag | Prior export already has a namespaced adapted SphereEversion subtree; audit declaration overlap before adding a direct upstream dependency. Compare manifest's actual mathlib SHA and prefer a single implementation. Relevant candidates: local charts, immersions, manifold calculus, homotopy. No claim that all needed K-theory or analytic estimates are in Mathlib. |

The `lakefile.lean` pins Mathlib and the verified public parallelizable project on one stated toolchain. No build receipt yet. The workspace did not provide Lean/Lake on PATH. Confirm complete fetch/manifest and test the exact resulting import graph before phase 2. Draft target is a proposition, not a placeholder theorem and not proof of the mathematical input.

## Direct adapters identified

- `F03`: use `GlobalEmbedding.Paper.inducedMetric` and `inducedMetric_apply` from `GlobalEmbedding.Paper.InducedMetric`; this is a pointwise bilinear form, not metric-space isometry. The declaration does not assume parallelizability. The target imports the reusable declaration, not the old endpoint.
- `F02`: use Mathlib `ContMDiffRiemannianMetric`, `IsManifold`, and `BoundarylessManifold` at the pinned revision; compactness and the Hausdorff condition are explicit.
- `F04` / `I03` / `Q01`: inspect `SmoothCoframeNormalization`, `ManifoldFiniteOperatorSmoothness`, `ChartCoframeEquiv`, `ActualPhaseJets`, and `RescaledNorms` in the older export before implementing replacements. Compare assumptions (a global frame or extra normal coordinate cannot leak into the new endpoint).
- `L05`: inspect the older `FiniteParameterAvoidance` and `SmallImmersionUpgrade` only for general lemmas, not as replacements for this paper's quantitative height and same-sequence arguments.
