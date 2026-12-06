# Physical Schwartz realization: source handoff

This archive supplies a fixed-source route from the existing occupation-coefficient solver to the paper's physical two-row problem. It contains no new Lean declaration, no new claim, and no native execution. Correction #8 retains Q01.04–.05 and the sampling, cubature and correction nodes. The exact Theorem 1 remains open.

## Mathematical content

- Read `physical-schwartz-uniformity-audit-01.md` with `physical-source-independent-01.json`. The coefficient `Summable` and `tsum` solver is already present. The missing bridge concerns the same vacuum and two actual rows, Gaussian \(L^2\) completeness, physical reconstruction and uniform finite-grade bounds. Inverse Gaussian multiplication does not preserve ordinary unweighted Schwartz space. The elementary growing-input example requires \(m>0\).
- `physical-inverse-mathematical-audit-01.md` and `physical-pair-independent-01.json` track the normalization of squared coefficient weights, the finite derivative loss, the Gram lower bound, and the distinction between an all-degree Diophantine condition and a finite cutoff. The rational finite-cutoff obstruction violates the full hypothesis (A); it is not a counterexample to the paper.
- `gaussian-hermite-api-handoff-01.md` and `gaussian-hermite-independent-01.json` identify a two-measure Fourier/test-function density argument, the Hilbert-basis constructor preserving the specified modes, and a direct smooth-series construction of the physical Schwartz field. The independent note records simpler direct Schwartz Plancherel APIs and reuse of the pinned upstream `SchwartzShiftedLaplacian.symbol_operator`. A degree-shell construction can avoid multi-index counting after an estimate for whole shells is proved. The reconstructed function must be identified with the same \(L^2\) class. Actual ladder-word bounds, both grade comparisons and uniform constants remain original-owner obligations.
- `same-sample-cubature-audit-01.md` and `same-sample-independent-01.json` retain a single choice of nodes and positive weights before applying deterministic estimates to every eligible intensity. Bad events read predetermined labels and buffers. The displayed \(J_E\) is a conservative sufficient derivative reserve, not a claimed equality in the paper.
- `t29-strict-bound-source-note-01.md` records the existing frozen T29 boundary: local two-point big-O suffices for the strict dimension inequality. It asserts neither little-o nor an equality-endpoint theorem. Source charts must supply ordinary ambient derivatives.

All reports are source or mathematical reviews. They do not establish the composite Lean proof, positivity or geometry witnesses for the actual sampled family. In particular, source-level reuse must not be counted as native acceptance.

## Provenance and execution boundary

The paper is fixed at `60a95780c6dbbfca98a43b67b6837965cf17ff1d`; Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`; globalEmbedding at `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. The reports carry the exact source links and distinguish original-owner obligations from reusable library declarations.

The two `previous-*-actual-post.json` files are the original 5388-byte root and 1297-byte independent cloud readbacks of publication `9ab87131f7ad3b77839dafb80ca9cd1a32619eb2`. Their complete original strings, including their different final-newline conventions, are preserved. These are document-publication checks, not host execution results.

The original S1 attempt `combined-s1-01`, session 86928, lost transport. Its final Lean and wrapper exits remain unknown. The last readable receipt was waiting for existing locks with no native command recorded. No successor, new lock request, alternate execution environment, or frozen-source mutation has been made. Recovery must first inspect that original attempt, actual process and lock state, the 93 frozen paths and package pins. T29 remains unexecuted and unaccepted.

Accepted public names remain **107 = 90 theorems (including four historical named checks) + 17 definitions**. T28 is accepted; S1 and T29 are unaccepted. This package changes only a new directory below this window's verification path. Its manifest lists complete byte lengths and both hashes; it excludes itself, while the publication readback must also verify the manifest. The previous 987 owned blobs, root and peer scopes must be preserved during publication.
