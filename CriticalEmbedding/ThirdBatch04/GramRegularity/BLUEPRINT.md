# Third batch #4: nondegenerate affine Gram regularity

Status: phase-one extension of existing node **C02.3**, not a new root graph and not a proof of Theorem 1.

## Ownership and source

This newly started window has exactly three direct gpt-6.2-astra / ultra workers: reuse/interface, proof, independent review. No descendants, schedules, additional conversations, or automatic wakes are used. Its exclusive path is `CriticalEmbedding/ThirdBatch04/GramRegularity/`. Original Coefficients and all previous/new-batch owners retain their paths and parent nodes. This leaf only extends the already published `Coefficients/Checks/GramDifferential.lean`; it does not take over C02.3 or the C02.4 numerical specialization producer.

Initial main read: `22fcd03a065211a384c9747eb23875d787b5e384`; subsequent main read: `d168aac74c00c613596481203a011b8d9bff09c8`. The complete initial Issue #1 retrieval contained 601 comments. The complete initial recursive tree contained 12115 entries and was not truncated. No AGENTS.md or claims/ exists in that tree. COORDINATION.md, DEPENDENCY_GRAPH.md, COORDINATOR_REVIEW.md, DISPATCH.md, REUSE.md, lakefile.lean, lean-toolchain and lake-manifest.json were read. Newer main and ledger are rechecked at publication.

Fixed paper: `yang-wc25/global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`, `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 1038–1047 (read with surrounding 1010–1088).

## Precise missing implication

For a fixed symmetric D and an actual affine level Y D Yᵀ = G with det(G) ≠ 0, the manuscript requires the genuine differential of Y ↦ Y D Yᵀ to map onto symmetric matrices and therefore to have rank s_a = a(a+1)/2. The published `gramDifferential` establishes only the algebraic lift from a supplied C R = I. It neither constructs R from the affine level nor identifies the expression with a Fréchet derivative.

The new bridge constructs R = Yᵀ G⁻¹, sets C = YD, reuses that exact algebraic lift, identifies the actual derivative, and computes its range as Mathlib's existing `selfAdjointMatricesSubmodule 1` (ordinary transpose, not Hermitian adjoint).

## Incremental DAG and module boundary

| Leaf | File | Depends on | Output |
|---|---|---|---|
| C02.3.G1 | Algebra.lean | Matrix nonsingular inverse | Actual right inverse from the same affine equation |
| C02.3.G2 | Algebra.lean | G1; original gramDifferential | Explicit variation for every symmetric H |
| C02.3.G3 | Algebra.lean | Matrix rank product bounds | If the affine equation holds, a ≤ rank D |
| C02.3.G4 | Dimension.lean | Mathlib symmetric-matrix submodule; Sym2 coordinates/cardinality | Exact finrank a(a+1)/2, including a=0 |
| C02.3.G5 | Differential.lean | Matrix calculus | Actual Fréchet derivative evaluated on every Z |
| C02.3.G6 | Differential.lean | G2, G5 | Actual derivative range equals the symmetric submodule |
| C02.3.G7 | Differential.lean | G4, G6 | Actual affine-level differential rank s_a |
| C02.3.G8 | All.lean, Checks.lean, verification/ | G1–G7 | Explicit imports, full signatures, actual axiom and build receipts |

The exact proposed declaration headers are in `declarations.txt`; these are text, not asserted theorems. No proof bodies or unproved constants were created at registration. Auxiliary private proof declarations may be introduced without changing the public claims; any substantive output change is recorded before implementation.

## Reuse

- The original `CriticalEmbedding.Coefficients.Phase1Check.gramDifferential`, file blob `025e1ff76c5a666726436c4b98977c106b27a0f1`, is imported rather than reproved.
- Mathlib is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`; use matrix inverse/rank/calculus and the existing bilinear self-adjoint matrix submodule.
- Existing globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b` is already a direct Lake dependency. Its induced metric and parameter avoidance declarations remain the geometry-side consumers; the old parallelizable endpoint is not imported as the new theorem.
- Local JanetCartan `bfbed1e1b5b191c0932f05b597406dc6e9374db1` and SphereEversion `33ab3d626854a0f0f04ed5772e3102d652e96475` were checked for toolchain compatibility and applicable declarations. They provide no missing affine Gram derivative here. No dependency version/configuration changes or external source vendoring are proposed.

## Mathematical limits and review

D may be singular and G need not be positive. The same supplied G is kept throughout; no metric coefficients become free parameters. Algebra is over a characteristic-zero field. Calculus in this package is over ℝ, so it does not claim complex codimension.

The derivative is not surjective onto all a² matrices when a≥2. Its exact range is the symmetric submodule. a=0 and v=0 are retained. In v=0,a>0, the level hypothesis is impossible. The lift is an actual variation of the same Y. Any later parameter-family application must independently prove the actual Y-derivative is onto; the current package does not assume that joint numerical freedom survives fiber specialization.

The original C02.4 intrinsic-template seed, bad-fiber codimensions, rank/plane elimination, common numerical election, C04/C05 changing-image repair, actual geometry and all installation/correction/convergence producers remain open and owned by their existing teams. The earlier moving-image 90% example is a counterexample to a generic persistence implication, not to Theorem 1.

## Validation plan

Lean 4.35.0 / commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc was actually installed from the official release and its version executed. The archive SHA256 was 7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d. No new proof compile is claimed by this phase-one plan.

After the leaf interfaces are checked, compile under the existing shared build lock with -j1: the explicit GramRegularity.All and Checks targets, individual strict sources, a fresh independent verification prefix, then the repository's default lake build. Record command, start/end, exit code, exact input hashes, full signatures and #print axioms. Only standard Lean axioms are permitted; zero sorry/admit/custom axiom. A successful default root build still checks only the existing target proposition unless its imports actually change; no such public integration is proposed.

Publish only this owned path from the then-current main with expected_sha and force=false; fetch the resulting commit and every changed file in full, verify content and Git blob SHA, and repeat the relevant source/build checks. A successful local package or publication is not the project endpoint.
