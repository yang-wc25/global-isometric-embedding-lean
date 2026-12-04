# Publication readback and rebuild receipt

## Published source

The coefficient source package was successfully published as
`cd3d8708ff71209c1eb1585d19737c0830de69c7`, with parent and expected branch head
`29aa23ca8817ef803ae45b3dfb2bfd2b4015fd66`, using `force=false`.
The branch was read again immediately afterward and pointed to that commit.
Exactly **50 files**, all under `CriticalEmbedding/Coefficients/`, differ from
the parent. Every one was fetched from this immutable commit; its complete
content and Git blob matched the prepared source. The readback content was
written back to the local snapshot before the following checks.

The initial attempts based on `be6b16f8`, `7f50b0a1` and `54a5bea6` returned
generic GitHub GraphQL errors. Subsequent reads showed that main had advanced.
No success was inferred from those error responses. Each retry synchronized and
verified the new main and actually ran `lake build` before constructing another
single-parent commit. The successful final attempt fetched its parent afresh.
The extra synchronization-build logs are retained in `Logs/Postpublication/`.

## Actual checks after publication

All ten commands exited **0**, using the existing pinned Lake configuration,
`LEAN_NUM_THREADS=1` and `lean -j 1`. The final file check completed at
2026-12-04 15:53:17 UTC.

| Check | Result | Raw log under `Logs/Postpublication/` |
|---|---|---|
| Default `lake build` | 2608 Lake jobs, exit 0 | `postpublish-lake-build.log` |
| Explicit `lake build CriticalEmbedding.Coefficients.Checks.All` | 2782 Lake jobs, exit 0 | `postpublish-all-build.log` |
| Independent `CriticalEmbedding.lean` compilation | Exit 0 | `postpublish-public-entry.log` |
| Independent `Checks/All.lean` compilation | Eight local proof axiom reports, exit 0 | `postpublish-all.log` |
| Independent `Checks/CompactKernelGap.lean` compilation | One local proof axiom report, exit 0 | `postpublish-compactkernelgap.log` |
| Independent `Checks/FiveMoments.lean` compilation | One local proof axiom report, exit 0 | `postpublish-fivemoments.log` |
| Independent `Checks/GramDifferential.lean` compilation | One local proof axiom report, exit 0 | `postpublish-gramdifferential.log` |
| Independent `Checks/PrincipalPivot.lean` compilation | Three local proof axiom reports, exit 0 | `postpublish-principalpivot.log` |
| Independent `Checks/Reuse.lean` compilation | Eight signature checks, seven upstream axiom reports, exit 0 | `postpublish-reuse.log` |
| Independent `Checks/SparseSupport.lean` compilation | Two local proof axiom reports, exit 0 | `postpublish-sparsesupport.log` |

The independent All output was parsed by full declaration name. All eight local
proofs depend exactly on `propext`, `Classical.choice` and `Quot.sound`. Every
published source file remained byte-for-byte unchanged through these commands.
The machine receipt includes all 50 remote blob identities, each actual command,
time, exit status, log SHA-256 and the eight individual axiom lists:
[Logs/Postpublication/receipt.json](Logs/Postpublication/receipt.json).

The follow-up commit containing this receipt changes documentation and raw logs
only. It does not promote the checks to shared interfaces and does not change any
Lean proof, Lake configuration or root import.

## Cross-window alignment after the first publication

The newly published Incidence README gives the same ordering proposed here:
raw formal inventory, coefficient/jet exclusions, attained full held rank, then
statements about the actual same `W`. The common election must contain all raw
inertia, complex-rank, reserve/stall and masked-score tests. The precise formal
inventory and geometric producers are still open.

Stress's published `Phase1.restrictedRow` restricts an ambient linear row to
`(held z).ker`; its compression and signed-kernel definitions preserve the same
complete mark and slow coefficients. This agrees with the boundary specified
in `Interfaces.md`. Applying `compactKernelGap` still requires the real ambient
bundle realization, continuity on compact chart pieces, the Gram identity and
pointwise detection. Those inputs are not supplied by compiling these formulas.

`COORDINATOR_REVIEW.md` was read at the synchronized main. It explicitly retains
phase one and does not freeze the public DAG. The coefficient handoff, first
unclosed inferences, exact proof declarations and requested interface decisions
were posted in [Issue #1, comment 7416589844](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7416589844).

The global theorem remains unproved. There is no final main-theorem axiom receipt.
The current root build checks `Foundations.Target`, and phase-two shared proof
integration still requires the coordinator's interface/DAG/Lake freeze.
