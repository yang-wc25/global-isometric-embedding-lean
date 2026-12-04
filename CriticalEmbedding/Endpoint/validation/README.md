# Executed checks

All successful proof checks use Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The original Lake manifest is
unchanged. `source-provenance.json` identifies the compiled project sources and
the fixed dependency revisions.

| Receipt | Actual scope and result |
|---|---|
| `dimension-initial.log` | Historical first three core arithmetic declarations; exit 0. Superseded for the current source by `dimension-final.log`. |
| `dimension-final.log` | Current nine public arithmetic declarations; source compiled to `.olean`, then a separate import printed every axiom closure. Both commands exited 0; each closure is `[propext, Quot.sound]`. |
| `interface-compile-initial.log` | Historical independent implementation of the three geometric deductions, before replacement by thin Foundations adapters. Every command exited 0; the helpers' closures contain only `propext`, `Classical.choice`, and `Quot.sound`. |
| `logarithmic-checks.log` | Exact logarithm/ceiling comparison, dimension fit, one-hundredth bound, square-root loss and combined Schur budget; exit 0 and five standard-axiom lists. |
| `documented-signatures.log` | All three executable snippets from `INTERFACES.md` compiled independently; exit 0. This also independently compiled the geometric helper module. The final snippet is explicitly a conditional consumer, not the target theorem. |
| `final-source-compile.log` | Direct compilation of Target, Foundations interfaces, all Endpoint modules and the public entry. Every command exited 0. Its adapter hash is the penultimate `b8b1…` version, before an unused section assumption was removed. The current adapter is verified by the following Lake receipt. |
| `lake-build-snapshot.log` | Actual default `lake build`; 2608 jobs, exit 0. This covers the public Target import and dependencies, not an unconditional embedding theorem. |
| `lake-build-endpoint.log` | Current four Endpoint Lean source hashes, including adapter `b18fc14f80b22a5c6dcf313902841f8f429b8166`. Explicit `lake build CriticalEmbedding.Endpoint.AxiomChecks`: 3327 jobs, exit 0. Independent `lake env lean -j1 CriticalEmbedding/Endpoint/AxiomChecks.lean`: 17 standard-axiom lists, exit 0. Independent public-entry compile: exit 0. |
| `published-readback.json` | The 22 files published at `29aa23ca8817ef803ae45b3dfb2bfd2b4015fd66` were fetched individually from that commit. Every complete content and Git blob matched. The publication diff changes only Endpoint paths; the successful ref update used `expected_sha=62a455e528d6780822d5c4f66cdec69dae439cee` and `force=false`. Earlier API errors and subsequent re-synchronizations are recorded separately. |
| `postpublication-build.log` | After materializing the verified remote files, default Lake build and explicit Endpoint audit build both exited 0. Each of the four Endpoint Lean sources was independently compiled, then the public entry was compiled; every command exited 0. The audit printed all 17 standard-axiom closures again. The log identifies exact source blobs, the published commit, toolchain versions, commands, exits and timestamps. |
| `cache-fetch.log` | Failed cache preparation: shared storage exhausted. The wrapper exited 1 before it could write its child's exit status. This is preserved as a failed attempt, not a build receipt. The later successful checks use the already completed exact shared dependency artifacts read-only. |

`#print axioms` was applied to proved helper theorems. There is no declared
unconditional proof of `PrescribedMetricTarget`, so no corresponding final
axiom receipt exists. The helpers do not satisfy the release gate for Theorem 1.
The successful default Lake build does not compile a proof of the unfinished
global theorem. Endpoint helpers are covered by the separate explicit module
build and independent compiler invocation.

The initial direct compiler commands used a `LEAN_PATH` listed verbatim in the
interface log. After shared resource contention was observed, subsequent
commands use `LEAN_NUM_THREADS=1` and `-j1`. These are compilation invocations
executed during this turn; no scheduled task or later continuation was created.

For normal Lake resolution, this workspace's untracked `.lake/packages/` points
to the completed shared dependency checkouts. Each checkout revision was
checked against the unchanged manifest before use. No source or versioned
configuration in another window was edited. The initial direct compiler logs
and the later normal Lake commands are separate receipts.
