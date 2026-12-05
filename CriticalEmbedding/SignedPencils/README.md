# Window 6: signed pencils

This directory contains the Phase 1 review and continuing independent Lean proofs for the fixed manuscript's signed-pencil section. It does not contain a proof of the global embedding theorem. The project coordinator must approve the common interfaces, dependency graph and toolchain before shared Phase 2 integration. The working graph remains unfrozen; independent proofs in this owned path continue.

The 2026-12-05 continuation is recorded in [CONTINUATION.md](CONTINUATION.md),
[CONTINUATION_AUDIT.md](CONTINUATION_AUDIT.md) and [REUSE_CONTINUATION.md](REUSE_CONTINUATION.md).
Its first fixed batch contains 24 checked Lean files and 86 public theorem
declarations, with exact source hashes and complete build/axiom logs. The main
new results are the actual gap-determinant bounds and precise logarithmic
contradiction, compact-parametrix/Fredholm and sign-sector bridges, and the
real three-form extraction and compatibility-root construction. Geometric
K theory, genuine pencil realization and the global theorem remain open.

## Source and ownership

- Target repository: `yang-wc25/global-isometric-embedding-lean`.
- Initial actual main: `349ac48fa159f454cdab696d10c332cbfcc2e09e`; subsequently synchronized manifest checkpoint: `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed` and source checkpoint `7c99b985a69323ae05c52f1eee903bcb1fd18e6b`.
- Fixed paper: [`60a95780c6dbbfca98a43b67b6837965cf17ff1d`](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex), TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`, lines 1564–1967.
- Claim: [Issue 1, window 6](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7415623799). Only `CriticalEmbedding/SignedPencils/` is owned by this window. Root coordination files, Lake configuration, common definitions and other windows' sources are not edited.
- Three direct `gpt-6.2-astra` agents at `ultra` were started, covering reuse/interfaces, proof analysis, and independent review. They were prohibited from starting descendants or scheduled tasks.

The initial remote main was obtained as an API snapshot, with every file checked against its Git blob hash. Native cloning of the private target failed for lack of local Git authentication; that failure is not described as a successful clone. Public dependencies and the exact Lean runtime are independently available.

## Review documents

| File | Purpose |
|---|---|
| [Interfaces.md](Interfaces.md) | Actual bilinear pencil, its two kernels, weak readings, quantifiers and output requirements for Installation and Correction. |
| [PROOF_BLUEPRINT.md](PROOF_BLUEPRINT.md) | Source-level arguments, fine proof obligations, numerical bounds and proposed Lean signatures. |
| [dependencies.json](dependencies.json) | Machine-readable local dependency proposal; root DAG changes require coordinator approval. |
| [REUSE_AUDIT.md](REUSE_AUDIT.md) | Exact declarations, source revisions, assumptions, licenses, upstream CI and local build distinctions. |
| [AUDIT.md](AUDIT.md) | Independent mathematical review, first missing formal interface and cross-review corrections. |
| [CHECKED_LEAVES.md](CHECKED_LEAVES.md) | Exact isolated pointwise and weak-reading sources, with successful receipts; not imported by the public entry. |
| `Checks/` | Standalone Lean verification sources, copied exactly from the successful probes and excluded from the public entry imports. |
| [BUILD_STATUS.md](BUILD_STATUS.md) | Commands, outcomes, public-entry status and limits of the checked probes. |
| [PUBLICATION_RECEIPT.md](PUBLICATION_RECEIPT.md) | Exact published commit, owned-path diff, all-file readback and actual postpublication build. |
| [PUBLICATION_AUDIT.md](PUBLICATION_AUDIT.md) | Independent tree, source, and axiom-log review of the first publication. |
| `logs/` | Actual command outputs, including unsuccessful and interrupted attempts. |

## Dependency changes requiring approval

The general real high-corank theorem (1622–1911) starts from an arbitrary real linear pencil. It has no P01 election premise. Apply it only after separately constructing the definite slice and its transversality. This separates a substantial reusable theorem from the geometric election.

The ambient quadratic test (1959–1965) uses the ordinary nodes opened in 1952–1957. Consequently it must follow the physical derivative and Gaussian construction. Local IDs `P05.01` and `P05.02` propose this split of the original coarse P03; they do not add a new reservation or change the root graph. The order is:

1. Fixed-mark incidence estimates and one simultaneous parameter election.
2. The independent real-pencil obstruction, joined with the first election to select signed exact-corank-96 sheets and groups.
3. Physical derivative, simultaneous cubic election, actual ordinary opening and positive Gaussian.
4. Ambient quadratic nonvanishing, finite derivative witnesses and sublevel bounds.
5. Installation's comparison with one physically realized map, then Correction's use of those same windows.

At 1567–1579 the single actual coefficient family must still be connected to every marked exceptional locus. Current Stress declarations now prove the fixed-energy kernel-graph derivative, finite supported spanning sections and fixed/joint marked angular jets; see the precise continuation reuse record. The full bundle K-theory/Toeplitz–Koszul argument, projected incidence dimension bounds and physical Gaussian output are also outstanding. The review found no demonstrated counterexample to this section. Checked local implications do not supply their still-missing geometric producers or a proof of Theorem 1.

## Quantifier and acceptance boundaries

The nominated stress is a unit element of the actual `ker C` at the mark; the marking count `2*n+p` uses its sphere dimension `n-1`. Every sign has its own definite slice, and all groups for that sign are selected within one and the same real smooth signed sheet in that slice. The coefficient parameter is selected once for all marks. A measure-zero exclusion alone does not assert that the entire good-parameter set is open.

The high-corank theorem must work on every specified finite-dimensional test plane, including when the surrounding parameter space is not finite dimensional. The complex stresses are bilinear, not Hermitian. Real inertia, complex rank and scalar extension have separate obligations. The ordinary phase uses the complete divided shape operator, including the held derivative terms, and changes coordinates by the full Hessian rule.

All eventual dimension bounds must depend only on universal numerical constants. The estimates `n ≥ 12000` for one cubic-election budget and `n ≥ 2^32` for the pencil test-plane budget are separate sufficient numerical bounds; neither is asserted to be the threshold for Theorem 1. A build of a target proposition, interface definitions, imported bridges or these arithmetic checks does not prove Theorem 1.

The `2^32` computation is checked at the integer dyadic level; its real-logarithm/ceiling bridge remains a mathematical derivation in this window. The subsequently verified Endpoint pure numerical module does prove the actual real-ceiling bound on the `2^40` tail. It does not require E01 or the real-pencil existence theorem. `Checks/PencilSignature.lean` now gives an elaborated general real-pencil claim and an independently proved finite-dimensionality bridge; the claim itself remains unproved.
