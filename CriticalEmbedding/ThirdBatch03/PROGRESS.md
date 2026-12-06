# ThirdBatch03: verified matrix bridges

The original five-theorem acceptance is recorded below. The sixth theorem and its actual field/factor consumers are documented in [C1_PROGRESS.md](C1_PROGRESS.md). The next fixed-reading derivative interface is in [AffineReadingSubmersionPlan.md](AffineReadingSubmersionPlan.md); that later producer has no proof body in this checkpoint.

## Result

Five public theorems have passed native Lean 4.35.0 compilation and independent signature/axiom checks under the unchanged pinned dependencies.

1. `rectangularLossTwo_projection_null` takes the union of every actual rank and every invertible pivot for one matrix family. The projection of the column-rank-loss-two locus to the same parameter space is null whenever each rank stratum costs more than the material dimension.
2. `short_support_rank_codimension` proves the exact absolute numerical implication `4*d < n+4`, `j ≤ 2*d`, `r+2 ≤ j` ⇒ `n < (n-r)*(j-r)`. No unnecessary `j≤n` is assumed.
3. `rectangularLossTwo_projection_null_of_short_support` combines those results when the material dimension is n.
4. `supportedFirstKernel_finrank_le_one_of_columnRank` restricts the actual supported kernel injectively into the kernel of the actual column submatrix. Rank-nullity bounds its dimension by one.
5. `uniqueShortNull_of_columnRanks` applies that bound to the union of the two actual supports and reuses the existing nonzero proportionality theorem.

The five declaration heads are byte-for-byte the heads frozen in `INTERFACES.md`. The matrix family, parameter, material mark, column set and original matrix are unchanged by the proof.

## Verification evidence

- Original specified-pivot, actual-minor and ShortNullReduction dependencies: actual Lake build, exit 0.
- Rectangular source: actual explicit Lake target (2923 jobs), direct strict Lean, and final literal-source rebuild; all final exits 0.
- Kernel bridge: actual explicit Lake target (2814 jobs), direct strict Lean and fresh actual axiom queries; all final exits 0.
- Independent Checks: five exact-type consumers and six additional boundary examples, direct strict Lean exit 0, explicit Checks build exit 0 (3128 jobs).
- Independent fresh process: five actual `#print sig` queries with `pp.all`, and five actual `#print axioms` queries, exit 0.
- Default root `lake build`: exit 0 (2608 jobs). It still imports only the existing Target proposition, so this is **not a proof of Theorem 1**.
- Arithmetic theorem axioms: `propext, Quot.sound`. The other four public theorems use `propext, Classical.choice, Quot.sound`. No additional axiom or placeholder is in their closures.

The original failed kernel-development and boundary-check attempts are preserved separately. They are not counted as accepted proofs. Lake's compatibility notices concerning legacy imports remain visible; the final direct strict source checks are successful.

## Fixed inputs

- Phase-one commit: `32d12f687fa5d20aa58f3775a057953751a44e15`.
- Manuscript: `60a95780c6dbbfca98a43b67b6837965cf17ff1d`, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 363–365.
- Lean 4.35.0, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.

The input manifest lists the three owned source entries separately from their 23 target-project and five globalEmbedding upstream inputs (31 source files total), with 42 direct Mathlib roots and one direct toolchain module. All upstream source bytes are unchanged between the phase-one base and the inspected publication parent `49a027ffa94a282ffe89fb7d72fb12d05785ea1e`; the 65 intervening files are documentation additions. It does not claim that unrelated repository modules were compiled.

## Remaining work and ownership

The primitive matrix hypotheses must still be produced for the manuscript's actual common elementary fields. Original #3 and #4 retain the actual common scalar/numerical election, derived-input lifts and geometric producers. This package does not infer joint independence of derived sums, common-character registers or arbitrary large arrays.

The next interface, frozen separately in `CommonShortNullPlan.md` and `common-short-null-declaration.txt`, combines these bridges for one matrix family over an entire material chart. A scratch prototype passed native checking during the temporary GitHub rate limit; no new canonical proof is included in this packet. Its promotion requires publication and immutable readback of this exact interface. Fresh inspection at main `49a027ffa94a282ffe89fb7d72fb12d05785ea1e` and Issue 1 (635 comments) found no overlapping new claim. Original common geometric elections retain their owners.

The original global theorem, absolute dimension threshold, actual installed map and complete Installation–Correction–Convergence assembly remain open. Completion or publication of these leaves is a continuation checkpoint.
