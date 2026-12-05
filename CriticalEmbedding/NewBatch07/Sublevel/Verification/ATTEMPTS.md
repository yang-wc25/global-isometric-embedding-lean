# Failed, interrupted and completed checks

The authoritative successful run is `run-2026-12-05/summary.json`: all 36
commands exit zero and all 17 source hashes are unchanged. Raw output is saved
separately for every command. Lake's inherited module-system migration
suggestions are preserved in its logs. The strict standalone checks do not
silence unused-variable, deprecated-name or other Lean warnings.

`attempt-per-module-queue/` is a partial run containing successful version,
Interpolation and Packing commands followed by an interruption with exit 130.
The lead stopped only its own waiting verification process to acquire the
shared build lock once for the finite verification batch. It is not a passed
run. The final batch uses an external `flock` and disables the verifier's
internal lock with `--lock ''`; the two layers never acquire the same lock.

Earlier local exploration had actual Lean errors in coercion rewrites,
deprecated theorem spellings, type inference, and example simplification.
For example, `CoordinateMeasure` first failed an `ENNReal.ofReal_mul` rewrite;
the corrected version then exposed an unused measurable-space section
instance in a pure linear identity. Both issues were fixed without disabling
linters. Early unsuccessful `Audit` elaborations could print `sorryAx` for
Lean's error-recovery terms; those invocations failed and are not accepted
proofs. The final checked source contains no such term, and the final kernel
closures have no `sorryAx`.

During the earlier host-memory and I/O contention, the lead terminated only
its own redundant compilations (exit 130), and time-limited attempts were
recorded as 124 rather than mathematical failures or successes. A read-only
process trace was denied; it was abandoned without escalation. The completed
verifier now provides a reproducible, self-contained check of all accepted
source instead of depending on those exploratory attempts.

No failure, interrupted command, draft source, source-text scan, default-target
proposition build, or unexecuted command is used as evidence that a theorem is
proved.
