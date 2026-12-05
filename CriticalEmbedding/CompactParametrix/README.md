# New batch 3: one-sided compact errors and projected subquotients

This independently owned auxiliary directory supplies reusable steps for the pinned manuscript's Toeplitz and equivariant Fredholm arguments. Original window 6 retains `SignedPencils/P02`, its full compact-parametrix theorem, perturbation and sign-index results. This packet does not prove the global embedding theorem.

## Baseline, claims and scope

- Target source baseline: `a862fc21c96dc7041e485a5c4f620df6d0a19391`.
- Mathematical source: `global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d`, `papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex`, blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`; the compact-error argument starts at lines 1710–1734.
- Initial claim: [Issue 1 comment 7440966364](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7440966364).
- Contraction after concurrent-owner review, and new projected-subquotient bridge: [Issue 1 comment 7441241780](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7441241780).
- Only this new directory is writable by this team. Original owners, new-batch owners, shared definitions, Lake configuration and global graph are unchanged.
- Exactly three direct gpt-6.2-astra agents with ultra reasoning: definitions/reuse, proofs, and independent audit. No descendants, timers or automatic wakeups.

## Public analytic endpoints

For bounded maps T:E→F and S:F→E, the left error is id_E−ST and the right error is id_F−TS. The spaces can differ and can be infinite dimensional.

| File | Proved conclusion | Actual assumptions |
| --- | --- | --- |
| `Kernel.lean` | The actual kernel of T has finite dimension | Compact left error; complete nontrivially normed scalar field |
| `ClosedRange.lean` | T is bounded below on its actual kernel's orthogonal complement | Compact left error; real or complex inner product spaces |
| `ClosedRange.lean` | The actual range of T is closed | Previous assumptions and completeness of E |
| `Kernel.lean` | The actual quotient F/range T has finite dimension | Compact right error and closed range; complete nontrivially normed scalar field |
| `Adjoint.lean` | The actual kernel of T.adjoint has finite dimension | Compact right error alone; real or complex Hilbert spaces |

`CoreChecks.lean` consumes these results with the same T and S, including both quotient conclusions after interchanging their roles. All five transitive axiom queries return only `propext`, `Classical.choice`, and `Quot.sound`. Exact strict Lean commands, source hashes, exit status and output are recorded under `Logs/`. Root `lake build` is an auxiliary integration check: the unchanged root entry point still declares the target proposition rather than proving Theorem 1.

## Algebraic bridge

### Verification status for the first source publication

The first source publication is commit `719f2457637a27fa6349e88506932c879bfba1e3`. All 50 changed files were fully read back at that immutable commit and matched both text and Git blob. The seven downloaded Lean sources were materialized before the actual combined Lake invocation, which passed 2628 jobs in 14.963 seconds. Its final packaged consumers printed all 18 declaration closures, using only `propext`, `Classical.choice`, and `Quot.sound` (two declarations need no choice). Independent review rehashed the actual sources and raw log and checked exact declaration coverage. All production sources also have matching strict direct-Lean exit-0 receipts; the separate final analytic consumer rerun passed. The redundant separate algebraic consumer rerun was canceled before it began compiling (exit 130); its final-package Lake consumer had already passed all 13 declarations. The cancellation receipt is archived and is not counted as a success. The original `AUDIT.md` retains the honest pending status at initial publication, and `POST_PUBLICATION_AUDIT.md` records the subsequent completion. This auxiliary result does not meet the global theorem's release gate.

CP12 identifies actual kernels and cokernels after restricting T to the ranges of intertwining idempotents. It is built over an arbitrary field from Mathlib's actual submodule quotients and first isomorphism theorem. The precise signatures and ownership were frozen in `INTERFACES.md` and `DAG.json` before implementation. Its status is recorded separately from the five analytic results.

Original window 6 published `SignedPencils/P02/FredholmTraceSector.lean` in `3c062c7457e72334ad54216eae6aaa8e7902a554`. It directly imports this packet's `ProjectedCokernel` and uses both `projectedKernelEquiv` and `projectedCokernelEquiv` to identify the actual fixed-sector trace character. Its specialized trace, compact-invariance and composition results remain the original owner's production and validation responsibility. No second trace or sign-index definition is added or counted here.

## Reuse and publication discipline

The existing lakefile directly supplies Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and the previous parallelizable global embedding export. The earlier local JanetCartan formalization, parallelization work and adapted SphereEversion assets are inventoried in the root reuse record and the pinned SignedPencils reuse audit; their hypotheses are not substituted for the present global theorem. No dependency pin or import subtree is changed here.

After detecting concurrent original-window-6 implementations, this team withheld its independently checked full Atkinson, perturbation, invariant/eigenspace, and averaged-parametrix sources from publication. Their overlapping complex specializations count once, through the original owner. `PUBLICATION_SCOPE.md` distinguishes public files from local cross-checks. Publication uses the latest main as parent, `expected_sha` and `force=false`, with full file readback and rechecking of the readback contents.

Remaining upstream obligations include integrating the actual Hardy/Toeplitz compact errors, the Koszul and representation-index calculation, the K-theory obstruction, and the geometric/global convergence chain. CP13 is now independently verified and added by the separate character packet described below. CP14–CP16 remain registered continuation work whose unverified drafts are excluded from source publication. No auxiliary theorem, conditional interface or default build is represented as completion of Theorem 1.

## Actual exterior-power character (CP13)

The additional sources `ExteriorScalar.lean`, `ExteriorTrace.lean`, and
`ExteriorChecks.lean` provide four theorems about Mathlib’s actual exterior powers.
Over a commutative ring the induced scalar action in degree q is a^q times the
identity. Over any field and finite-dimensional vector space, the induced negative
identity has trace (-1)^q times the binomial coefficient, and its alternating trace
is 2 raised to the dimension. The degree-zero, above-dimension, zero-dimensional,
and characteristic-two cases are separately checked.

All three sources passed strict direct Lean, and the explicit character-check
Lake target plus the unchanged root passed 2665 jobs on 2026-12-05. Both consumer
runs queried the exact four theorem names and returned only the standard three
axioms. `CHARACTER_AUDIT.md` and `CHARACTER_VERIFICATION.json` contain the exact
commands, raw log and source hashes, boundary cases, and scope. This adds four
theorems to the previous 18 declarations; it does not close the analytic index
pairing or Theorem 1.

The character publication is commit `541e91e33af26eacbdcdc49251db6d27b56ef945`.
All 21 files matched complete remote readback. A separate postpublication Lake
command rebuilt all three downloaded CP13 modules after clearing only their
local reproducible build artifacts. It passed 2665 jobs in 9.494 seconds, with
all four standard-axiom closures and unchanged source hashes. Exact evidence and
independent review are in `CHARACTER_POST_PUBLICATION_VERIFICATION.json` and
`CHARACTER_POST_PUBLICATION_AUDIT.md`. The containing short verification batch
also checked separate unfinished continuation files; their recorded failures
are not counted as CP13 failures or promoted to successes.

CP14’s unique ownership, including B04’s agreement to consume this model rather
than publish its later duplicate, is recorded in `CP14_DEDUP.md`. CP15’s actual
finite Hilbert tensor equivalence and CP16’s transport of B04’s published compact
block theorem are frozen in `TENSOR_PLAN.md`; their source drafts remain pending
actual verification and are not part of the character source allowlist.
