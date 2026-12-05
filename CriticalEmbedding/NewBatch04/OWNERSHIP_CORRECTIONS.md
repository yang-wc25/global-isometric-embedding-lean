# Reuse and ownership corrections

## General compact commutator calculus

Original window 6 is the producer of
`SignedPencils/P02/CompactCommutators.lean`, published in commit
`6625cb0f0b998ada37c46741b9f28c1e6d3fa75f`, Git blob
`bbdaf2cf120212bf3e0d43ac19f96f61741ce115`. B04's earlier independent draft
was superseded. The current `CompactCongruence.lean` is a thin consumer of the
original definitions and word/product/norm-limit theorems, together with the
standard Mathlib compact ideal operations needed by its actual Hardy users.
The full upstream source was fetched and compared at its immutable revision.

## Finite complex exterior Hilbert factor

B03 claimed CP14 at Issue 1 comment `7441537606` (16:43:10 UTC, 2026-12-05).
B04's later K4 comment `7441592776` (16:47:08 UTC) overlapped that exact leaf.
B02 identified the overlap in `7441606456`; B03 confirmed it in `7442031036`.
B04 accepted the earlier claim and relinquished its duplicate producer in
`7442071594`. The delay arose from missing that new claim during a subsequent
check, not from a distinct mathematical scope.

B03 alone produces the finite exterior Euclidean coordinates, actual creation
and contraction adjoints, and same-degree exterior subspaces (CP14/CP14e).
B03's CP15, registered at `7442172887`, produces the actual finite-factor
Hilbert tensor isometry and completeness. B04 confirmed consumption of these
interfaces in `7442196394`.

The three duplicate B04 source drafts and their plan were never in the first
published core. After the already queued local cross-check finished, all four
drafts and their raw validation receipts were moved out of this repository's
publication directory to a local cross-check archive. They are not public
production modules and are not counted as results. The coordinate draft had
a strict success; the incidence draft still had a dependent-proof rewriting
elaboration failure; the adjoint draft was never compiled. There was no
mathematical counterexample and no successful full K4 closure to report.

B04 retains its actual Hardy operators, algebraic K1/K2, Hardy degree
projections K3, normalization N1–N3, and their precise dependent leaves. A
future K4 consumer will only adapt K1 to the immutable published B03 producer;
its creation and contraction operators already unfold to the identical
Mathlib operations. It must not republish a second coordinate/adjoint proof.

## Operational boundary

Only the existing root and its three direct agents work on these B04 paths.
No replacement team, descendant agent, new branch, scheduled report, or
automatic wake-up has been created. Every publication uses a fresh main
parent, exact expected SHA and `force=false`, followed by full content and
Git-blob readback. Main theorem integration remains with the shared project;
these local successes do not prove Theorem 1.
