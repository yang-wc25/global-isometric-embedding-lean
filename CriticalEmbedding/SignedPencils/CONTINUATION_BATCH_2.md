# Original #6 · second independent proof batch

The mathematical source remains the fixed manuscript commit
`60a95780c6dbbfca98a43b67b6837965cf17ff1d`, TeX blob
`c823daa54a9eac94ac2c2fc5926082c84ab415ab`. This batch continues the original
`CriticalEmbedding/SignedPencils/` claim. It does not freeze or edit the public
DAG, Lake configuration, entry point, or another group's sources.

The frozen manifest `continuation-batch-2.json` records **23 production Lean
files, one aggregate audit, and 105 public declarations (76 theorems)**.
Each production source had a matching-SHA successful local compilation when
the batch was frozen. The aggregate verifier checks the exact public name
set, including declarations with an empty axiom list. Its actual state is
recorded in `logs/continuation-2026-12-05/batch2-prepublication/`: all 26 commands
actually exited zero, the aggregate name set is exactly 105/105, all source
hashes remained unchanged, and the axiom union is exactly `propext`,
`Classical.choice`, `Quot.sound`. This is a completed local batch check, not
a proof of the root target proposition.

## Mathematical content and remaining producers

| Fixed TeX | Actual proved content in the batch | Boundary retained |
| --- | --- | --- |
| 1791–1807 | Every ordered singular value of the actual real operator is 1-Lipschitz in operator norm, including repeated and zero values and indices outside the source dimension. The adjoint has the same ordered values when source and target dimensions agree. | No continuous choice of eigenvectors is assumed. |
| 1791–1807 | Negating the required rank drop on the actual chosen test plane produces a genuine finite closed cover of its unit-sphere antipodal quotient by singular-value gaps. The quotient is compact Hausdorff and identified with real projectivization. | The ambient pencil parameter space has no finite-dimensionality or topology assumption. Only the prescribed dimension of the selected plane is used. This cover is not the high-corank contradiction by itself. |
| 1791–1807 | A polynomial spectral projector is continuous on a separated cluster, is idempotent, and has the stated image rank. Continuous nearby idempotents give actual invertible ambient coordinate changes intertwining their images. These give local charts for the coordinate small-eigenvalue bundle on the projective gap. | On the source side this coordinate bundle still has to be tensored with the real tautological line. The real twisted map, continuous complementary inverse, complexification, and exterior-power identity are separate subsequent files. The index-zero full-rank gap is handled separately from a nonempty interior spectral cut. |
| 1791–1807 | Real projective space has actual continuous local unit representatives, obtained from the even expression involving the inner product with the marked unit vector. | A local representative does not globally trivialize the tautological line. |
| 1733–1736, 1767–1784 | Tensoring the actual Fredholm operator with a finite-dimensional Hilbert factor preserves Fredholmness. Canonical kernel and cokernel tensor equivalences intertwine the given actions, so the actual index trace multiplies by the finite factor's trace. | No Fredholmness of the amplified operator is inserted as an extra hypothesis. The concrete Hardy/Koszul operators still have to be supplied. |
| 1759–1766, 1776–1783 | Trace on an actual finite direct sum is the sum of the component traces. For an actual Fredholm operator whose kernel is the fixed nonzero constant line and whose adjoint kernel is zero, the index character is one. | The hypotheses identifying the true Koszul harmonic spaces are not proved by the generic index-one lemma. B04's actual polynomial/degree operators and B03's actual exterior Hilbert/trace producers are retained. |
| 1956 | The actual marked Hermitian Gram being positive definite and the pairwise symplectic equations imply that the actual span of the marked phase rows is positive and isotropic. Its conjugate double is nondegenerate for the symplectic form. A half-dimensional positive isotropic subspace has a unique symmetric graph with strictly positive imaginary part. | Producing the half-dimensional extension and a common smooth graph is a subsequent, independently verified construction; it is not assumed to have been completed by the graph-coordinate theorem. |
| 1956 | For a true left inverse of the position columns, the explicit symmetric correction solves the same interpolation equations. Strict imaginary positivity is an open condition, including the empty-index case. | The inverse must come from the actual position columns; an unrelated invertible matrix is not a replacement. |
| 1952–1954 | The actual compatibility quadratic has a locally unique root which is smooth on **one common neighborhood** of the mark. The producer uses the actual two real contraction tables and their nonzero Hermitian crossing derivative. | A `ContDiffAt ∞` conclusion only at the mark was insufficient for this claim. `SmoothImplicitPatch` and `CompatibilityNeighborhood` supply the common-neighborhood upgrade. The true Schur opening, sign and physical speed floors remain connected obligations. |

## Exact geometric dependencies still open

The first remaining passage in source order is TeX 1651–1657: equality in the
actual topological bundle group must produce a common auxiliary bundle;
finite local charts and a partition of unity must then produce a true finite
trivial complement. Work in this directory constructs continuous fiberwise
maps `J,L` with `L J = id` and uses the actual continuous idempotent `J L`.
Those developing files are excluded from this frozen batch until their own
Lean checks have passed. The intended stable equivalence is a genuine
bundle equivalence, not a field of an arbitrary-ring assumption package.

The later spectral step still needs the true tautological tensor on the
source and the same-pencil complementary map. The local annihilator must
then be combined on the closed cover by extending actual stabilized bundle
maps, forming the graded tensor complex, and proving its fiberwise exactness
and bundle splitting. The numerical determinant obstruction is already a
proof, but does not supply these geometric equalities.

For P04, all witnesses must still be attached to the same final signed high
node. The prescribed left pair and fixed right pair must be realized by the
same small Schur block, and its true ordinary opening must supply the same
contraction tables to the simple-root and positive-graph producers. B01's
analytic ordinary-host result and B07's derivative/sublevel results are
available consumers after that geometric attachment; neither substitutes for
the high node or the opening.

## Reuse and source checks

Mathlib remains pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`
(Apache 2.0); the existing `globalEmbedding` dependency remains
`3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`. No dependency declaration changed.
The source closure used for this batch was synchronized to actual main
`bc6d492ec9c5960e8c165b3aa7f051f61dc71361` for the actual aggregate check.
Before preparing publication it was synchronized again to
`d75ef15b3be1ffb308fd2a1b7c8320c2634090d1`, preserving all newer groups;
75 changed blobs were inspected and all 21 changed source/document/config
files were recovered with exact Git blob verification. No public root,
Lake configuration, pinned dependency or existing input source changed.
A final precommit sync to `1042c1f19e1c587b5d97c02a60f9ed671a4fe02f`
preserves B04's 88 new blobs, including the recovered 18 source/document
files; no SignedPencils or shared configuration blob changed.
The exact source/blob recovery records are under the continuation provenance
directory. Historical logs omitted from a local snapshot are not compiler
inputs and are not claimed to have been cloned.

The same repository already contains the actual projection, tensor and phase
coordinate producers, which must be reused:

- `CriticalEmbedding.Phase1.fderiv_kernel_starProjection_apply_of_mem` and
  `adjoint_pairing_fderiv_of_kernel_section` in `ProjectionDerivative`;
- `existsUnique_kernel_section_row_coefficient`,
  `stress_reading_change_of_coordinates`, and
  `phase_hessian_change_of_coordinates` in `ProjectionGeometry`;
- `complexPhaseHessian_chart`, `complexPhaseHessian_im_chart`, and
  `complexPhaseHessian_positive_iff_chart` in `ComplexPhaseHessian`;
- `complexStressPhysicalCoefficient_derivative` in `ComplexPhysicalReading`.

These are actual source declarations, not proposed replacements. New local
normal-lift adapters do not create a second proof obligation for an upstream
identity already available. Explicit realization of the elected matrix
Hessian as the same coordinate phase is a distinct subsequent consumer.

B03's published commit `719f2457637a27fa6349e88506932c879bfba1e3` supplies
`projectedKernelEquiv` and `projectedCokernelEquiv`. Its exact sources were
read back and checked against the Git blob hashes before adapting the
actual sign-sector kernel/cokernel trace. The independent dependency build
is recorded in `cp12-published-dependency-build.log`: the actual
`lake build CriticalEmbedding.CompactParametrix.ProjectedCokernel` completed
1279 jobs, exited zero in 5.990 seconds, and produced both required objects.
The sign-sector adapters are outside this batch.

The target repository tree has no `LICENSE` or `COPYING` file at the checked
main SHA. These are intra-repository imports; no external license grant is
asserted. The earlier reuse audit remains the source of the separate local
critical-dimension, global-embedding and SphereEversion provenance.

## Publication verification

First-batch commit `6625cb0f0b998ada37c46741b9f28c1e6d3fa75f` has now been
fully read back: 124/124 changed files are exactly equal. Its isolated
postpublication check completed all 26 commands with exit zero and matched
all 86 theorem identities; its axiom union is exactly
`propext`, `Classical.choice`, `Quot.sound`. Raw logs and the receipt are
included with this continuation.

The current public root remains a target proposition. No main theorem was
proved by either independent batch, and neither batch weakens the required
absolute threshold, arbitrary closed manifold, independently prescribed
metric, or exact target dimension. No counterexample to Theorem 1 or
independently verified fatal flaw has been established.
