# A1 continuation and reuse checkpoint

This packet extends the accepted candidate checkpoint at 7b005bd31fb811a56b41317bd4b61b3259284c88. It adds source-level consumer handoffs and the complete second and third busy receipts. It does not add a Lean declaration or claim, change the frozen A1 header, or record a native acceptance.

## Actual validation boundary

| Event | Observed result |
| --- | --- |
| First A1 opportunity, 00:32:34 UTC | Existing published receipt: wrapper 75, no native command or session. |
| Second A1 opportunity, 00:59:24 UTC | Wrapper 75, commands empty, no session. Complete executor return and independent readback are retained here. |
| Third A1 opportunity, 01:23:41 UTC | Wrapper 75, commands empty, no session. Complete executor return and independent readback are retained here. |
| Full verifier for an acquired lease | Source reviewed, not executed: none of these attempts acquired the lock. |
| A1 producer, importing type and axioms query | Uncompiled; no actual type or axiom output. |
| Exact Theorem 1 and all dependencies | Open. |

The two new opportunities each used exactly one nonblocking attempt on the existing shared lock, device 65040/inode 934756. They created no queue, timer, retry loop or pending session. Their results do not identify the current lock holder. The earlier analytic-family session 77845 remains UNKNOWN_AFTER_TRANSPORT_LOSS. The accepted R6.F recovery and its actual [1,0,0] history are unchanged.

The second and third light checks matched the 28 local source files, three core configurations, and ten private package targets and pinned revisions. The phrase “helper entry points remain uncalled” in the third light-check record concerns the preparation and activation __main__ routines: the check did invoke their read-only validation helpers. Its original bytes are preserved, and the independent third review makes that distinction explicit.

## Reviewed first-command verifier

The archived verifier has 12,123 bytes, Git blob dcf9dba4f179c4cce9a07f011adcc844f0b29f08 and SHA-256 5251805bde1940f2eb6b685926e04b22251e3e363995083dd4b5ad270caaa610. Root read the complete final source. The verifier author parsed its Python syntax; no runtime verification result is being claimed.

Before the first native command of an actually acquired lease, it checks the original preparation and activation identities, the 54,392 preparation records, all 18,788 artifact links and their source bytes, 35,603 copies and the one internal documentation link, ten private and shared checkouts, both Mathlib donors, nine toolchain/backend records, 4,355 closure source nodes, 2,684 complete seven-artifact groups, and seven still-missing groups. It requires the same first-command idle receipt at start and finish. The root controller observes the held lease; the label alone is not evidence of ownership. It does not acquire a lock, start Lake, activate links or write receipts.

If a future lease is obtained, run this read-only verifier before submitting any native command. After a passing result, build the following missing modules one target at a time, waiting for each actual exit before starting the next:

1. Mathlib.RingTheory.Artinian.Ring
2. Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
3. Mathlib.RingTheory.Nullstellensatz
4. Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
5. Mathlib.RingTheory.Spectrum.Prime.Noetherian
6. Mathlib.Topology.JacobsonSpace
7. Mathlib.RingTheory.Spectrum.Prime.Jacobson

The fixed import graph has no dependencies among the first four missing nodes. Prime.Noetherian needs the first two; Prime.Jacobson also needs Prime.Noetherian and Topology.JacobsonSpace. Separate targets avoid starting all seven newly built modules together. They do not assert that Lake can never elect to rebuild a seeded dependency. The fixed Lake CLI supports the explicit module selector, for example `lake build +Mathlib.RingTheory.Artinian.Ring`; no unsupported Lake job option or thread environment variable is assumed.

Then run the actual A1 producer target and the unchanged importing query with `lake env lean -j1`. Repairs, if needed, must follow real diagnostics and retain the frozen public statement. Only after the producer and query actually pass may All.lean integration and its actual build be considered. The 1,276-byte Chevalley consumer remains a separate uncompiled candidate whose additional import is outside this runtime's frozen validation closure.

## Reuse boundaries

The closure note composes existing Mathlib equalities and Jacobson density. It distinguishes an actual spectral image from its closure and keeps closure inside the elected numerical fiber. The four-direction note checks the common kernel, common per-pair witness, affine row variation and cancellation of the 4r² term. The real-open note selects one actual parameter or pair using existing polynomial APIs. These notes retain the original SignedPencils and Coefficients owners, including their actual incidence, dimension, real descent, chart and single-family obligations.

The A1 static API table is a source review, not an elaboration trace. No declared axiom list is substituted for an actual importing query. No new public wrapper or alternate DAG was created.

The packet was prepared after a fresh read of main 8d0e54974bf88b88245f914adad7e5ad4d0a10e6, root and CriticalEmbedding trees, the complete two parent documents, controls and Issue #1 through its 964-comment snapshot. That main retained the same ThirdBatch01 tree ac1b5e3aba8fce038b24c65f3598f6e3357e13bf. Publication must use the actual latest main with expected_sha and force=false and recheck every other owner's paths.
