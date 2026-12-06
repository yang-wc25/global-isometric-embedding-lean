# TB03.C2: actual parameter derivative of a fixed linear reading

## Ownership and exact type

Issue 1 claim [7461181974](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7461181974) registers only `CriticalEmbedding/ThirdBatch03/AffineReadingSubmersion.lean` and its local checks. The sole public theorem is `CriticalEmbedding.ThirdBatch03.surjective_fderiv_affineReadout_of_rowRank`. Its complete header and exact two imports are in `affine-reading-declaration.txt`. This checkpoint contains no C2 proof body. Canonical implementation begins after publication and immutable readback of these two files.

The parameters are the original `FiniteJetParameters A N`, identified once with the ordinary finite real array by `coords`. In the Lean signature, p is the dimension of this raw perturbation array. It is not the manuscript's slow-map register width `floor(n/20)`. The same A, base fields, coordinates, material chart, material point and q occur in both the derivative and its proof.

The fixed real coefficient matrix C has rows S and primitive-slot columns N. Its full row rank is an explicit input. The theorem returns surjectivity for the actual q-derivative of the weighted chart firsts. It does not elect C or any fields.

## Fine dependency graph

| Node | Existing producer | Remaining connection |
|---|---|---|
| TB03.C2.1 | `surjective_fderiv_independentAffineFirsts`, with the identity embedding of N | Onto the primitive first array at `e.symm y`; use `e.right_inv hy` to restore the actual y |
| TB03.C2.2 | The same `coords` continuous linear equivalence | Chain the actual parameter derivative into the fixed Euclidean raw array |
| TB03.C2.3 | `Matrix.mulVec_surjective_iff_rank_eq_card` | Obtain onto for exactly the fixed C in the signature |
| TB03.C2.4 | `ContinuousLinearMap.piMap`, `Function.Surjective.piMap` | Apply `C.mulVecLin.toContinuousLinearMap` to each material row of the same primitive array |
| TB03.C2.5 | Actual differentiability from `contDiffOn_affineGlobalChartJets`; chain rule | Identify the displayed q-derivative and compose the two surjections |
| Downstream check | TB03.C2 applied to each actual C_S, then TB03.C1 | Only the required short restrictions need full row rank; the whole larger matrix can remain row dependent |

C1 is a downstream consumer, not an input to C2. No new matrix rank criterion, product-surjectivity theorem, incidence theorem, or general selection principle is introduced.

## Mathematical interpretation and limits

For the primitive spatial array B, the displayed weighted array is `B * C.transpose`. This ordering matters: each output coordinate is `sum k, C j k * B i k`. For a larger named reading system, use the actual row submatrix C_S separately for each tested S. A single perturbation parameter then supplies all material rows of a requested short readout simultaneously.

The eventual scalar interpretation is the genuine function `g_i = sum k, C i k * affineGlobalField A f₀ (coords q) k`. Its material derivative identity must be proved by the finite-sum/constant-coefficient rules or the existing integer-character identities; the present head directly names the marked-jet readout. The source `PhysicalCharacterReadings.mfderiv_integerSlowReading` calculates that material differential, not surjectivity in the raw parameters.

Short support stays indexed by the new reading names. No sparsity-preservation claim is made for `C.transpose.mulVec u`. A triple formed from u, v and u+v has dependent rows and fails a full-row-rank test when all three are included. Constant C is essential here. Moving material weights, cutoff-zero and positive strata, affine material shifts, and actual numerical production of full-row-rank C_S remain separate obligations of the original owners.

S may be empty. If N is empty, hC forces S empty. When the material basis has zero elements, the target array is a singleton; the rank assumption remains a permitted sufficient condition and is not claimed necessary. No Nonempty, compactness, orientation, connectivity, or completeness premise is added.

## Review and coordination

The original proof, reuse and audit agents independently reviewed the complete header. Reuse checked the exact pinned Mathlib rank-to-surjectivity direction and its `piMap` APIs. Audit checked the same q, actual C, S/N/model zero cases, and the distinction between parameter dimension and slow-map width. The source search found the original independent-slot theorem and the existing material-character span/dual-image APIs; none of them already supplies this weighted actual parameter-derivative conclusion.

The inspected main was `4de6e08e7730b58b10643f4c2e6af3dbc7e8c3ca`, with 12,471 tree entries and 654 Issue comments. The new ThirdBatch01 symmetric-form restriction kernel and ThirdBatch06 frozen weighted witness have different maps and keep their ownership. Original #3/#4 keep actual common scalar construction, numerical/raw election, dependent layouts, cutoff submersions and fixed-plane rank-at-least-three incidence. The new leaf neither changes their paths nor closes those obligations.

Pins remain Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. All future native work uses the existing `critical-lean-build.lock`. Exactly the same three direct agents continue; no descendants, schedules, branch or force push. Theorem 1 remains OPEN.
