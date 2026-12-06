# TB03.C1: one parameter for all short supports on one chart

## Scope and exact interface

This refines the already owned TB03.R4 and TB03.K2 bridges. The single new public theorem is `CriticalEmbedding.ThirdBatch03.ae_uniqueShortNull_on_chart`, in `CriticalEmbedding/ThirdBatch03/CommonShortNull.lean`. Its complete header is frozen in `common-short-null-declaration.txt`; imports are exactly the existing `ThirdBatch03.RectangularLossTwo` and `ThirdBatch03.SparseKernelBridge` modules. No new dependency package or root entry-point change is required.

For one supplied smooth matrix family `P(q,x)`, the parameter is the same finite real array at every material point. For each actual column subset S of size between two and 2d, the only submersion premise is the actual parameter derivative of that subtable at its actual rank-loss-two points. Together with `dim X=n` and `4*d<n+4`, the conclusion holds for almost every q, simultaneously for every x in the open chart. It is projective uniqueness of short nulls; it supplies no short null existence and no bound on the full matrix kernel.

## Fine dependency graph

| Node | Input | Output |
|---|---|---|
| TB03.C1.1 | Actual S-subtable and `Finset.equivFin` | Fin-indexed readout of the same columns, identical rank by `Matrix.rank_submatrix` |
| TB03.C1.2 | Joint smoothness and actual bad-point subtable derivative | Smooth reordered subtable; its derivative is onto by surjective continuous linear postcomposition |
| TB03.C1.3 | TB03.C1.1–2, TB03.R4 | Null projection of every bad material point for this S |
| TB03.C1.4 | Finite type of admissible S; `measure_eq_zero_iff_ae_notMem`, `ae_all_iff` | One conull parameter set good for every S and every x |
| TB03.C1.5 | TB03.C1.4 and TB03.K2 | The unique-short-null predicate for the original `P(q,x)` |
| TB03.C1.6 | Existing `existsCommonInPositive` | Anonymous check in any positive-volume region; no duplicate general selection theorem |

No measurable choice of a bad point or a pivot is assumed. Empty chart, d=0, empty or singleton column carrier, and rank-zero pivot remain covered. The number of all columns need not be bounded by n or 2d. A one-chart conclusion is not by itself a global-manifold cover.

## Reuse, coordination and status

Mathematical source: manuscript `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 363–365. Pins remain Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.

A complete earlier tree and the original 601 comments established the neighbouring ownership. The refreshed parent `49a027ffa94a282ffe89fb7d72fb12d05785ea1e` adds only 65 documentation files since this window's phase-one commit, and the refreshed Issue has 635 comments. The new ThirdBatch04 Gram incidence consumer has a different equation and conclusion. No new conflicting short-support claim was located. The original Incidence and Coefficients owners retain actual shared elementary-field construction, numerical/raw election, derived-row lifts, all-other-tests selection and global geometric producers.

Issue 1 claim: [7460985613](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7460985613). The 1,558 existing Lean source files at the inspected head were recovered and Git-blob verified; the earlier 61 missing sources are now included in the duplicate search.

Proof, reuse and independent audit reviewed the exact finite-subset interface. During the temporary API rate limit an isolated `Candidate` implementation and anonymous checks were compiled locally; that experiment is not a canonical new module in this commit. These interface files contain no proof body and make no new published native theorem claim. Canonical promotion follows their publication and immutable readback. Production checks will consume the complete frozen header, test d=0, and use the same q in an arbitrary positive-volume parameter set, then print the full signature and transitive axioms in a fresh Lean process.

Only the existing three direct agents participate. No descendant, schedule, branch, force push, new public ledger, or change to another owner's path is introduced. Theorem 1 remains OPEN.
