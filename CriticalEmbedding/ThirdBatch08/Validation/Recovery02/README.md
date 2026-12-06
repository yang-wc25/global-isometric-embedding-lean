# Recovery 02: restored evidence and actual D03 failure

This checkpoint records the return of the same workspace and preserves exact evidence that was unavailable while it was offline. It also saves the already reviewed E.J implementation candidate and a Gaussian-measure reuse handoff. **There is no new successful Lean/Lake result and no new axiom report. The exact Theorem 1 remains open.**

## Runtime facts

The actual read-only `pwd` at 23:09:31 UTC returned exit 0. Looking up the old session 28257 returned “Unknown process id”. The original D02 receipt still has 7194 bytes, SHA-256 `406f91e4d2cb72287372e17dad85ba99c1bbed05122dd68426baff010167c298`, waiting status, no steps and null exits. Its final process outcome remains unknown. Per-command PID namespaces and a point-in-time free-lock observation cannot establish that an inaccessible old waiter exited.

The one nonblocking probe at 23:12:04 acquired and immediately released the original lock, device 65040/inode 934756. The root then recorded an explicit at-least-once recovery decision for the already authorized D node: a new attempt label uses that same original lock. If the inaccessible D02 later executes, its actual outputs must be counted separately. No old receipt or lock was replaced.

The actual `d-native-03` request at 23:15:37 executed the unchanged 18725-byte D runner. It returned wrapper exit **76**, `FileNotFoundError`, empty steps and null Lean exit. The error arose while resolving a donor path, before lock acquisition, the version command or any Lean compilation. Its exact 360-byte receipt is embedded in `RECONNECT_RECORDS.json`. Root read back its four frozen sources and two frozen controls at 23:22:16; all six are byte-identical to the corresponding D02 copies.

Both root and the original independent reviewer checked all 15580 selected paths: 4125 are accessible and 11455 are unavailable, in whole five-facet module groups (825 available, 2291 unavailable, zero mixed groups). The first missing target points into a currently absent `/dev/shm` payload; this is not a claim about the historical cause of its loss. D01's two successful Hermite ancestors, all ten regular output facets and their exact dependency relation remain intact.

## Exact records and recovery limits

`RECONNECT_RECORDS.json` contains seven complete original records. Its 37165-byte independent identity record also contains the three recovered original root tickets of 807, 1969 and 7972 bytes. The older OfflineRecovery01 checkpoint truthfully reported those tickets as identity-only at its own observation time; it is not rewritten.

The complete frozen controls, pins, sources, receipts and old index remain unchanged. A candidate with the same module name or package revision is not an exact cache substitute: several candidates were actually found to have different payload hashes. An exact remap must match each original module/facet SHA-256. If original bytes cannot be recovered, the missing pinned sources need a separately recorded reconstruction and, when payloads differ, a new explicitly admitted dependency context. Neither an incomplete intake nor a different cache may be treated as old successful validation.

The recovery driver/remap is not part of this checkpoint and has not been run. D04 and the BCD/J1/E/E.J successor gates have not started. The original three direct agents continue in their existing roles; there is no new team, descendant, branch, timer or automatic wakeup.

## Mathematical checkpoint

The E.J candidate under `../EJ/Candidate01/` preserves both published heads exactly and has an independent source review. The scalar numerator identity is useful even at a zero denominator or zero determinant; the physical consumer obtains its common-neighbourhood identities from the existing E theorem and keeps the actual raw derivative hypotheses.

The separate `../../GAUSSIAN_MEASURE_REUSE.md` handoff identifies the pinned Gaussian integral, characteristic-function uniqueness, covariance and linear change-of-variables APIs. It distinguishes equality of Borel measures from a bundled Schwartz witness, and keeps the physical phase, Jacobian, uniform estimates and unitary reconstruction with their existing owners. It makes no new claim or proof-completion assertion.
