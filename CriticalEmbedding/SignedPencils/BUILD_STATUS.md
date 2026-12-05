# Window 6 build and axiom receipts

These are Phase 1 checks. The target repository's public entry currently defines `CriticalEmbedding.PrescribedMetricTarget : Prop`; no proof of that proposition is present in the reviewed main. No `#print axioms` result for a proved global theorem exists. Source inspection, upstream CI, successful arithmetic and pointwise interface checks do not close this gate.

The first package has now been published and all 32 files read back. The subsequent original root build and all five standalone check sources again exited 0, with 16 axiom outputs for 15 distinct declarations, all standard. See [PUBLICATION_RECEIPT.md](PUBLICATION_RECEIPT.md) and its complete raw logs. These results refer to the exact published source, not merely a local draft.

## Exact environment

- Lean: 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, release binary. The executable was run, not merely inferred from `lean-toolchain`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Parallelizable export: `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.
- Initial target source: `349ac48fa159f454cdab696d10c332cbfcc2e09e`; manifest checkpoint: `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed`; synchronized later source checkpoint: `7c99b985a69323ae05c52f1eee903bcb1fd18e6b`.
- Shared dependencies were read at these exact revisions. Missing cache objects were not replaced by unchecked declarations. The original public source files and root Lake configuration were unchanged by this window.

## Completed checks

| Command or check | Actual outcome | Scope |
|---|---|---|
| `lean --version` using the shared release binary | Exit 0, Lean 4.35.0 | Runtime availability. |
| `lean proof_work/Numeric.lean` | Exit 0 | Five independent arithmetic statements; complete source appears in `PROOF_BLUEPRINT.md`. |
| `lean -j1 checks/PointwiseProbe.lean` with the complete read-only cache overlay | Exit 0, no diagnostics | Five definitions of actual kernel inclusion, pencil, left/right kernels and Schur restriction; two evaluation equalities and radial vanishing. |
| `lean -j1 checks/WeakReadingProbe.lean` | Exit 0; only standard axioms | Actual weak-reading existence and uniqueness at TeX 1923. Exact source is in `CHECKED_LEAVES.md`. |
| Original root `lake build` at the manifest checkpoint | Exit 0, 2608 jobs, with fixed dependency caches reused | Builds the current root and target definition; does not prove the target. Actual output is `logs/main-lake-build.log`. |
| Four previously missing reuse roots, then `lake env lean -j1 checks/ReuseProbe.lean` | All commands exit 0; 15 declaration checks and five axiom prints succeed | Actual kernel graph derivative, rank-one variation, dual factorization and two null-set bridges. See `logs/reuse-checked.log` and `REUSE_AUDIT.md`. |
| Clean-source root build followed sequentially by the three `Checks/` files | All four commands exit 0; default root again completes 2608 jobs | Rechecks the standalone sources in the original Lake environment after restoring the documentation symlink. See `logs/phase1-clean-recheck.log`. |
| Weak-reading linear map, evaluation, earlier-reading membership and quotient-kernel membership | First compilation and independent compilation both exit 0 | Five audited declarations including the reused existence theorem; all have only standard axioms. See `logs/weak-reading-linear.log` and `logs/weak-reading-linear-independent.log`. |
| Local dependency graph check | 81 nodes, 19 summaries, 62 leaves, 101 leaf edges; acyclic and no missing local references | A proof plan, not proofs of the nodes. Reproduce with `python CriticalEmbedding/SignedPencils/validate.py`. |

The arithmetic axiom printout lists no axioms for the constants 3916 and 4369, and only `propext` and `Quot.sound` for the three remaining statements. The `n ≥ 12000` statement concerns one election cost. The dyadic statement concerns one test-plane budget; the real-log comparison connecting that budget to the paper's `d` is separately explained in the blueprint. Neither numerical value is declared to be Theorem 1's threshold.

The successful weak-reading theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The required additive group of the held module is constructed using `Module.addCommMonoidToAddCommGroup`, without adding a hypothesis. A style linter suggested `let` in place of `letI`; no proof error occurred. Its prior failed attempts remain in the logs.

The successful pointwise check uses the actual `C.ker`. It does not assert the existence of any coefficient family, any high-corank covector, or an embedding. `Interfaces.md` contains the same definitions; its larger geometric contracts remain draft interfaces.

## Unsuccessful or interrupted attempts

| Attempt | Actual result | Interpretation |
|---|---|---|
| Native `git ls-remote` of the private target | Exit 128, no local Git authentication | Source was subsequently synchronized through exact-commit GitHub reads and Git blob checks. |
| Original root `lake build` while materializing fixed public dependencies | Interrupted, exit 130, before a Lean source result | Avoided a duplicate full cache acquisition while shared disk space was low. The unmodified root configuration was used. |
| First all-import reuse probe | Exit 1, missing `Mathlib.LinearAlgebra.BilinearForm.TensorProduct.olean` | Missing compiled dependency, not a proof rejection. |
| Isolated build of 25 missing reuse imports | Interrupted, exit 130 before its first object completed | No success claimed. Existing exact-pin objects were linked read-only; new objects were directed to this window's scratch output. |
| Earlier pointwise attempt in the reuse agent | Exit 1 for missing Batteries, then exit 130 without elaboration output in the completed path environment | Superseded by the explicitly successful single-thread pointwise check above. |
| Pointwise retry using the shared original `lake env` under `timeout 60` | Exit 124, no diagnostics | This bounded attempt did not finish. It does not reverse the separate successful direct Lean check. |
| Early weak-reading draft | Parsing and instance-synthesis errors, exit 1 | The failed diagnostics include Lean's error-recovery `sorryAx`; they are not accepted proofs. Corrected versions must be recompiled before any success claim. |

The logs retain the exact commands and diagnostics. Failed elaborations are never included in the count of checked declarations. The later whole-project build succeeded as recorded above; the default entry imports the target definition, so there is still no proved final theorem to audit. This records Lake's 2608 completed jobs with cache reuse, not 2608 fresh compilations.

## Source cleanliness and standalone checks

The successful root build initially warned that Batteries had a local change. Inspection found one type change only: `docs/README.md`, tracked as a symbolic link to `../README.md`, had been expanded to a regular file while copying the fixed dependency. It contains documentation and was not a modified Lean source. The link was restored to its exact tracked target. All ten fixed dependencies then had empty tracked-file status. The manifest and their HEAD revisions were checked separately. No public interface, Lake file or shared dependency source was patched to make the proofs pass.

The successful sources are also copied verbatim into `Checks/Pointwise.lean`, `Checks/WeakReading.lean`, and `Checks/Numeric.lean`. These are isolated Phase 1 verification files and are not imported by `CriticalEmbedding.lean`. Their source hashes are respectively `7729fc3634aaaea27f18ebe5bd699da4103f1553de4d49687d8efd43f336b754`, `05bb647e7ec3aae3f7f6711891a6f88bfd31e129ff2869ab0c9d802d14c9fba5`, and `701a650c4347707c3822b293feb2b288f3b7549a0b454c71da2050418eece1cc`. They can be checked one at a time with the original target environment, for example `lake env lean -j1 CriticalEmbedding/SignedPencils/Checks/WeakReading.lean`.

The manuscript's real-logarithm and ceiling comparison has not been included in the checked natural-number dyadic lemma. The first such bridge is `log₂(3*n) < k+3` and `log₂(97) < 7` for the selected dyadic interval. The blueprint gives the mathematical comparison; the receipts certify only the statements printed in the standalone source. The initial weak-reading leaf does not by itself certify linear dependence or double annihilation; the later standalone extension below proves these two interfaces. Simultaneous group independence and its varying-direction dimension estimate remain unproved.

`Checks/Reuse.lean` is the exact source of the successful 15-declaration probe, SHA-256 `3fa210b590e2d17d6273f4ca7eba8560e983dd098c842e95ed4444af086e4082`. Its five axiom audits all report exactly `propext`, `Classical.choice`, and `Quot.sound`. The earlier missing-object attempt is preserved separately and is superseded only for these successfully rebuilt imports. These imported declarations do not provide the project's global theorem.

`Checks/WeakReadingLinear.lean`, SHA-256 `7fe4e02f457d255945ed5a19f38090ad438ebd839da7df33fedad48cbf0f3218`, includes the actual right-kernel construction and proves the linear reading and two membership equivalences. The extra `FiniteDimensional` instance is only on `S₀`, the earlier finite span; it is not an ambient-space or new global hypothesis. It gives an elementwise quotient-kernel identity inside the actual right kernel. The five standalone check files deliberately repeat small scratch declarations and are checked separately; they are not a new common import hierarchy or a frozen public API.

## Subsequent Phase 1 inputs

`Checks/PencilSignature.lean` is the exact successful source `0ae26c655e029b67648e4da080320301976b2ed737b75c5d800aa7c4df198aaf`. It elaborates the general real-pencil claim with the full logarithmic ceiling formula. The claim is explicitly a `Prop` definition and remains unproved. The separately proved finite-dimensionality bridge is audited and has only standard axioms. The first failed API argument attempt and the corrected exit-0 output are both retained in `logs/pencil-signature-initial.log` and `logs/pencil-signature-success.log`.

`Checks/EndpointNumericReuse.lean`, SHA-256 `4634ebc64e2e0379eaf3dba38a3f6abf0e1a6ae0200cf11ad6874c4b2ac15152`, independently imports and checks the newly available pure numerical module from Endpoint. Its module build and importing probe both exited 0. Nine declarations were checked, and seven theorem axiom outputs were standard. The module imports only its independent integer module and Mathlib, not E01's existence conclusion or P02. The real-logarithm and ceiling bound `pencilTestDimension n + 2 ≤ n / 9` is thereby actually available for `2^40 ≤ n`; the sharper `2^32` real-ceiling bridge in this window is still only a mathematical derivation. See `logs/endpoint-numeric-reuse.log` and the final section of `REUSE_AUDIT.md`.

These two additions bring the standalone source count to seven. They remain individual Phase 1 checks. The high-corank existence claim, the final theorem and its global axiom closure have not been proved.


## 2026-12-05 first continuation batch

On main source snapshot `a862fc21c96dc7041e485a5c4f620df6d0a19391`, `verify_continuation.py --stage batch1-prepublication` actually returned zero for all 26 commands: the unchanged root `lake build` (2608 jobs), the 24-module Lake target build, and direct Lean checks of all 24 recorded sources. The aggregate prints all 86 public theorems; only `propext`, `Classical.choice`, `Quot.sound` occur. Exact results and raw outputs are in `logs/continuation-2026-12-05/batch1-prepublication/`. Earlier failed and interrupted attempts are preserved separately. This is not a proof of the global target proposition. Upload/readback and postpublication verification are recorded separately when performed.
