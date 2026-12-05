# Reuse and boundary record

The existing Lake configuration pins Lean4.35.0, Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679 and global-embedding-lean
3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b. No package or shared configuration is changed.
Toolchain/cache reuse does not share batch source or local .olean outputs.

## Actual dependencies

- Mathlib Matrix.charpoly_mul_comm', charpoly_fin_two, spectrum, adjoint,
  Hermitian, PosDef and CFC.sqrt establish the actual Gram operator.
- Mathlib HasDerivAt, ContDiffAt, real sqrt calculus and derivative continuity
  establish the actual ratio and its common regular interval.
- Mathlib bilinear restriction, signature/radical theory and rank-nullity
  give whole-plane compatibility and inertia, including nonzero radicals.
- Original HermitianCrossing.exists_positive_crossing_frame is the exact
  upstream producer. It is now public at 6625cb0f0b998ada37c46741b9f28c1e6d3fa75f.
  No proof is copied into this batch.
- Original Foundations.Phase1.ComplexPhaseHessian already has the chart
  Hessian imaginary-part rule and positive-chart equivalence. Our transport
  is only the resulting actual weighted Gram and spectrum.

Mathlib sources are Apache-2.0. No unreviewed external proof code is copied.

## Full-project inventory

The existing local endpoint ivwumupy/JanetCartan@bfbed1e1b5b191c0932f05b597406dc6e9374db1
is local (n≥5), with the license and build limitations already recorded in root REUSE.md.
The existing parallelizable endpoint, old global-embedding export and adapted
SphereEversion remain governed by that inventory and their precise hypotheses.
None substitutes for the new unrestricted theorem. These finite-dimensional
helpers need no new dependency pin or compatibility wrapper for those packages.

## Excluded duplication

Original Stress.SphereEvaluation supplies sphere readings, MaximalRankExtraction
supplies L1–L4 and HermitianCrossing supplies the same frame election; these
new-batch plans were withdrawn. NewBatch01 owns low-rank-cone detection,
NewBatch04 owns Hardy operators and B03 owns CompactParametrix.
Positive Lagrangian completion/phase graph and physical signed opening remain
original window 6's work.

All bridges retain the same actual matrices or curve. Their explicit input
hypotheses are not represented as geometric producers or as Theorem 1.
