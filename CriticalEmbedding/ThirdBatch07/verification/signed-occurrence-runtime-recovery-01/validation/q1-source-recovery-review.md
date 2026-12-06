# Q1 source and query review after executor recovery

Scope: bytewise source, public-head and query checks for `CriticalEmbedding.ThirdBatch07.TerminalQuadraticGram.terminal_quadratic_remainder_jets`. The read-only checks below were performed against the captured prior attempt, the current producer and independent consumer, the frozen blueprint and the separately prepared query.

| Input | Bytes | Git blob | SHA-256 |
| --- | ---: | --- | --- |
| Captured Q1 attempt 02 producer | 10451 | 2327eae364c11842a840e2b8f9671545a998c971 | 392b546853733e347f1ee37d2197809eebb4a312d3be5bb5745a59968d3658bc |
| Current TerminalQuadraticGram.lean | 10440 | 33eaf074a13defb53ba6b0dc749a034cc70ad748 | 42dd49bb0220d854bbf4a812b8c051665a144c5a6df625d89470c2a2e97e4070 |
| Frozen public theorem head with final LF | 1930 | 461e3b3eaee6ac28684b7b265a1d204bbc8e8d24 | 890266ab2724ceaad89605b995e0b4a1326955fb9689e2f484f321c7cbfdeee3 |
| Current TerminalQuadraticIndependentChecks.lean | 3137 | b9d9c770b00fa7e8d77e9e0baa4ef6635797857f | 0c84a1ed7695b32c16d5aa4c27b1ab39b51af8c2cfd6efcfbf4fba26afbfd75c |
| Prepared Q1-only query | 377 | 5dde678b6f4b4abdef831697d2447df7abfa675e | fc4d4f68174fdc9de4044e8aeeba8bae172735e32b38e686177ac8852d817ab7 |

**Proof repair.** The saved `build-logs/q1-attempt02/producer.lean.txt` contains exactly one line with the 11 bytes `20 20 3c 3b 3e 20 72 69 6e 67 0a`. Removing that line, number 101, reproduces the entire current producer file byte-for-byte. Line 100 keeps `field_simp [hμ.ne', hC.ne']`. The original Lake target returned 0. The original source-strict invocation returned 1 with separate unused-tactic diagnostics at columns 2 and 6 on line 101, for `<;>` and `ring`. A new execution is still required for the repaired producer.

**Public type and independent use.** Extracting the declaration from the word `theorem` through the last closing parenthesis before ` := by`, then adding one LF, yields exactly the 1930 bytes above. Those bytes occur verbatim as the head in `QUADRATIC_BLUEPRINT.md`. The prior producer has the same declaration text. The independent consumer's anonymous example binder list and conclusion match this production head byte-for-byte after replacing the declaration name and keyword with `example`. Its proof supplies the complete arguments to the qualified Q1 theorem. Its `#check @` and `#print axioms` specify exactly the same qualified public name as the separate Q1 query.

**Query provenance.** In commit 45dbfae573a194353791b0b3eb0d51562c5ab8de, `CriticalEmbedding/ThirdBatch07/verification/master-carrier-and-price-reuse-01/validation/PendingPublicQueries.lean.source.txt` has 3676 bytes, Git 139dafb80733158b4533a19be7d5a451d26d208d and SHA-256 84fe5a4b18e870a7f073c0d59bd0bd2e213fce79168ca9eafd119ab64f316413. The new 377-byte text is the concatenation of lines 1 and 10-16, preserving original whitespace and LF. It imports just the Q1 module, executes the prepared explicit-name type query under `pp.all true` and `pp.maxSteps 1000000`, then requests the public kernel axiom answer under the original display settings. This describes the query text; it has not produced an answer.

**Observed gate state.** At the review read, the original four receipts recorded `WAITING_FOR_LOCK` with empty command lists. The separate `build-logs/recovery-q1-attempt01/receipt.json` recorded `LOCK_UNAVAILABLE_NO_NATIVE` at 2026-12-06T23:32:20.346244+00:00 with zero commands. Its recorded runner was 9866 bytes, Git dfffc679dd070733a7ccf439b5b15bf80485eb6c. The coordinator observed exit 75 from that retry. No Lean result follows from the lock response.

The open Q1 gates are the actual module build, strict compilation of the repaired source, strict independent compilation of the complete anonymous application, and recovery of the full unelided public type and genuine named kernel axiom answer. Inspect the actual output for every binder and the complete target, and record the exact axiom set returned by the kernel. An anonymous example's own axioms, if required, are a separate same-body check. This review launched no Lean, Lake, runner or lock acquisition.
