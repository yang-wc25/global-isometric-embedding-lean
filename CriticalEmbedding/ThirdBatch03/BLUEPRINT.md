# Third batch 03: all-pivot rank loss and sparse-kernel bridges

Status: phase 1 interfaces reviewed; no proof or native build result is asserted by this packet.
Claim: https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460523115
Scope: only `CriticalEmbedding/ThirdBatch03/`. Public root DAG, Lake configuration, entry point and all previous owners remain unchanged.

## Source and meaning

Pinned manuscript: `global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
`papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`,
blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 363–365.
This is an incremental refinement of G03.2.rawHosts and G02.2.unique, not a new global dependency graph.

The first leaf combines the existing Coefficients theorem for one chosen Schur pivot with the existing existence of a minor of actual rank. Every rank and every pivot are considered for the same matrix family and parameter space. The second leaf relates ranks of actual column submatrices to the dimension of the kernel supported on those columns and then to uniqueness up to nonzero scalar of short kernel vectors.

## Local dependency graph

| Node | Existing inputs | Output |
|---|---|---|
| TB03.R1 | existsInvertibleRectangularPivot; finite permutation extension | An ordered invertible pivot for each actual rank, including rank zero |
| TB03.R2 | rectangularRankBadProjectionNull; rank invariance under reindexing | Outer measure zero for each reindexed rank stratum |
| TB03.R3 | R1, R2; measure_iUnion_null | rectangularLossTwo_projection_null for the union of all actual bad parameters |
| TB03.R4 | Nat arithmetic; R3 | The TeX363 cost under 4*d < n+4 and j ≤ 2*d when material dimension is n |
| TB03.K1 | actual supportedFirstKernel; matrix kernel rank-nullity | supportedFirstKernel_finrank_le_one_of_columnRank |
| TB03.K2 | K1; proportional_of_supported_kernel_union | uniqueShortNull_of_columnRanks |

R1/R2 may be private implementation lemmas; public declarations are exactly listed in INTERFACES.md.
No new geometric hypothesis is supplied by a structure or a typeclass.

## Review decisions and boundaries

The mark domain U is open. Joint smoothness holds on the same product domain. The parameter derivative is required only on the actual deficient points. The dimensional cost is strict and stated for each possible stratum rank; equality of dimensions is insufficient. Empty pivots are retained, and j=0 or j=1 gives an empty bad set. The arithmetic form 4*d<n+4 avoids an invalid relaxation from truncated natural subtraction.

The kernel bridge uses the union of the two actual supports. It does not require the full ambient kernel to have dimension at most one. Zero vectors, empty support and d=0 are handled explicitly. The final proportionality scalar is nonzero.

Original #3 keeps the actual common scalar election, cofactor/host work, full old-flag classification, private 4/2/7 cleanup, DetectorSelection, multiplicity-to-colored-cores and Hessian work. Original #4 keeps the independent-name readout, submersion, Schur normal form and all specified-pivot producers. B03 CompactParametrix and all other scopes remain untouched.

## Reuse

Direct dependencies are the existing target repository modules listed in INTERFACES.md. Mathlib is pinned at 56a005855ea17e0b0958f73ec801ae140b0a1679 with Lean 4.35.0; globalEmbedding remains pinned at 3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b. No additional package or Lake edit is needed.

The existing REUSE.md inventory was checked against the local theorem and the parallelizable endpoint: JanetCartan's theorem has a chosen point and a shrinking neighborhood (n≥5), and the old globalEmbedding endpoint assumes parallelizability and uses s_n+1. Neither proves this endpoint. SphereEversion's actual v4.35 manifest uses the same Mathlib pin, and its adapted subtree is already in the export; no second implementation is added.

## Native acceptance and remaining global obligations

After proof construction run each owned module, the explicit aggregate Lake target and a fresh Checks import with complete signatures and #print axioms. Require no sorry/admit/custom axiom and only standard Lean axiom closures. Save actual command, exit code, input commit and raw output. A root lake build covers only the existing target proposition and must not be described as Theorem 1 proved.

The main theorem still needs the actual common geometric producers and the original Installation–Correction–Convergence chain. These matrix bridges do not supply an isometric embedding or a proof of the endpoint. Local completion or publication is a continuation checkpoint.
