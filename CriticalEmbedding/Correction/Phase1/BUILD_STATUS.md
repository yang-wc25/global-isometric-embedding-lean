# Correction validation status

This file records Phase 1 checks. It is not a certificate for Q01–Q04 or Theorem 1. The current owned public proof count is four: two algebraic leaves and two exact metric-transfer identities; InterfaceChecks separately queries nine existing theorems.

## Fixed sources

- Initial checked target baseline: `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed`, plus the owned Correction Phase1 files. The subsequently published Foundations Phase1 package was synchronized at `88a480c880f0e77c33557b1231b2a0d4f98f9d0a`; all 20 added files were checked against their Git blob identities before materialization. The publication receipt records the final parent and source commit.
- Manuscript: `60a95780c6dbbfca98a43b67b6837965cf17ff1d`; TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`.
- Lean: `4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, x86_64 Linux release; Lake `5.0.0-src+eb6cafb`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- GlobalEmbedding: `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.
- Unchanged target manifest blob: `a6c3c72629c4c9cf5736e04bae9707f7ec47f9b0`.

Private main was materialized through authenticated GitHub reads at exact SHAs. An unauthenticated local git read failed; no successful private clone is claimed. Every baseline text file and the fixed TeX were checked against their Git blob identities. See [baseline-source-blobs.json](validation/baseline-source-blobs.json). Public package Git revisions were separately checked against the unchanged manifest. The same shared build artifacts were reused without changing package source or the shared Lake files.

## Observed commands

| Command | Outcome and scope | Log |
|---|---|---|
| `lake build` on the baseline before adding this package | Exit 0; 2608 jobs. Checks the existing target proposition interface only. | [baseline-lake-build.log](validation/baseline-lake-build.log) |
| `LEAN_NUM_THREADS=1 lake build CriticalEmbedding.Correction.Phase1.AlgebraChecks` | Exit 0; 1082 jobs. Two isolated generic algebraic proofs; both axiom lists are exactly `propext, Classical.choice, Quot.sound`. | [algebra-checks.log](validation/algebra-checks.log) |
| Initial wide import build and duplicate projection probe | Explicitly interrupted, exit 130, after the coordinator reported shared resource contention. Not Lean failures or successes. | [interrupted-builds.txt](validation/interrupted-builds.txt), [partial output](validation/interface-build-interrupted.log) |
| First serial InterfaceChecks build | Exit 1. Four declarations lacked explicit `(M := M)` on the dependent tensor-section carrier, leaving `ChartedSpace` inference stuck. This source error was fixed before the next run. | [interface-build-serial-first.log](validation/interface-build-serial-first.log) |
| Corrected serial `lake build CriticalEmbedding.Correction.Phase1.InterfaceChecks` | Exit 0; 3193 jobs. Existing theorem declarations were checked and all nine selected transitive axiom lists were exactly `propext, Classical.choice, Quot.sound`. | [interface-build-serial.log](validation/interface-build-serial.log) |
| Independent `LEAN_NUM_THREADS=1 lake env lean -j 1 CriticalEmbedding/Correction/Phase1/InterfaceChecks.lean` | Exit 0; independently re-elaborated the source and repeated the nine theorem checks and axiom reports. | [root-interface-check.log](validation/root-interface-check.log) |
| Independent `LEAN_NUM_THREADS=1 lake env lean -j 1 CriticalEmbedding/Correction/Phase1/AlgebraChecks.lean` | Exit 0; independently rechecked both proof terms, each with only the three standard axioms. | [root-algebra-check.log](validation/root-algebra-check.log) |
| `LEAN_NUM_THREADS=1 lake build` after the owned checks were added | Exit 0; 2608 jobs. The unchanged default entry still imports only the target definition; the separate explicit checks above cover the owned Lean modules. | [prepublication-lake-build.log](validation/prepublication-lake-build.log) |
| `LEAN_NUM_THREADS=1 lake build` after synchronizing main `7c99b985a69323ae05c52f1eee903bcb1fd18e6b` | Exit 0; 2608 jobs. The newly published Foundations and Convergence source files were synchronized exactly; the default import closure remains unchanged. | [synchronized-main-build.log](validation/synchronized-main-build.log) |

## Additional actual-transfer interface proof

`TransferChecks.lean` adds two actual proofs: `normalized_actual_metric_transfer` and `actual_metric_transfer_comparisonResidual`. The final agent run of `LEAN_NUM_THREADS=1 lake env lean -j 1 CriticalEmbedding/Correction/Phase1/TransferChecks.lean` exited 0 without warnings, at SHA-256 `5d741efd513b2cc985ae99f8833d68aa21bc7cd237f13a2aba6a4b36fbeaea00`. Both theorem-level axiom lists are exactly the standard three. The independent run enables `-DwarningAsError=true`; its completed result is in [transfer-independent.log](validation/transfer-independent.log).

[transfer-checks.log](validation/transfer-checks.log) preserves all attempts in order: the first source elaboration failed because algebraic rewrites did not match the bilinear-form operation instances; pointwise extensional evaluation fixed it. The compiler's axiom reports after that failed elaboration contained its error placeholder and are not accepted proofs. The second run passed with a linter warning, then the final source passed without warnings. Only the final source and the independent successful check certify these two identities. No placeholder, admission or custom axiom appears in the source.

The explicit Lake target build is retained in [transfer-lake-build.log](validation/transfer-lake-build.log). These statements close the native whole-tensor algebraic transfer under the explicit input map relation and incoming actual defect definition. They do not prove physical coordinate transport, smoothing bounds, Q04 existence or Theorem 1.

The isolated checks do not contain a proof of the Gaussian-space right inverse, simultaneous site choice, global mean, full finite return or the global theorem. `#print axioms` on the proposition definition would not certify any of these statements and was not used as such. Publication readback and recompilation are recorded in [PUBLICATION_RECEIPT.md](PUBLICATION_RECEIPT.md), including all four successful commands after publication. No test result for the two algebraic lemmas is being promoted to a proof of Q01 or Q04.

The first serial error, interrupted attempts and successful corrected runs are retained as distinct records. Some pinned export modules emit module-system warnings; these are visible in the full logs and did not prevent the successful runs. No global configuration, upstream source or public theorem statement was changed to make the checks pass.
