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

## Second packet

The three `attempt-second-*` directories preserve the first failing strict
checks and the successful independent predecessors from each finite batch.
They are not counted as completed verification gates.

- `attempt-second-initial`: LocalizedFamily, AdaptedBoxes, ParametricBoxes and
  ParametricCover passed. AnalyticSublevel failed at filter/set neighborhood
  elaboration and an unnecessary `simpa`. Explicit eventual predicates and
  `filter_upwards` repaired the filter reasoning.
- `attempt-second-retry1`: AnalyticSublevel passed. ContinuousParameterSublevel
  failed at the final same-signal transfer. Naming the actual pair `(p,x)` in
  the host and its value equality fixed inference. WeightedSublevel and
  AffineDensity passed independently in the same finite serial batch.
- `attempt-second-retry2`: ContinuousParameterSublevel passed.
  PositiveMultiplierSublevel first requested an uncached deprecated umbrella
  module; it now imports the actual cached measure-basic module.
  UniformAnalyticSublevel exposed unused section instances in its private
  smoothness helper; those instances were moved to the statements that use
  them. No warning or linter was disabled.

`strict-second-initial-success` preserves the successful strict command and
complete raw output for each of the twelve second-packet modules and both
aggregate checks. All fourteen commands exited zero with unchanged source.
ChecksSecond produced exactly 26 standard-axiom closures; AllChecks produced
exactly 88. These are actual standalone results, separate from the final
explicit Lake gate and subsequent publication/readback.

Runtime timestamps in machine receipts are retained exactly as emitted.
The client-facing UTC clock can differ from the execution host's clock;
timestamps from distinct clocks are not silently aligned or used to infer
compiler start times from queue start times.

## Coefficient and chart-measure packets

`attempt-third-initial` preserves successful CoefficientInterpolation and
actual failed LargeFibers/CoefficientSublevel checks. LargeFibers supplied an
extra argument to a nonnegativity fact; CoefficientSublevel attempted to use
an unavailable Subsingleton instance for `Fin (0+1)`. The fixes use `zero_le`
directly and prove the degree-zero node identity by `Fin.ext` and `i.isLt`.

`attempt-third-retry1` preserves the successful repaired predecessors and the
first failed bivariate check. That check exposed the required noncomputable
marker, an inappropriate function-level continuity simplification, redundant
tactics, and a product-volume rewrite. The final proof uses the actual finite
sum expression for continuity and explicit product/interval volume identities.
`attempt-third-retry2` preserves the remaining deprecated-name error; replacing
`continuous_finset_sum` by the pinned `continuous_finsetSum` closes it without
disabling warnings. The final bivariate source hash is
`fe97c18512305964da24709d1063b822b941400043ff84d52a3abec225f46435`.

`attempt-fourth-initial` records successful HaarLipschitz and InverseChartMeasure
checks and the failed CompactInverseChart check. Its only remaining error was
a redundant rewrite after unfolding the finite positive constant. Removing
that rewrite gives the strictly checked source
`a14789091301a296a4c4f6b3124ab60d9ef2454abad3aae8a701fb83054664aa`.

`strict-next-success` retains actual native strict receipts and complete output
for the seven mathematical modules and five query modules. ChecksThird,
ChecksFourth, ChecksNext, AllChecksThird and AllChecksNext query respectively
16, 7, 23, 104 and 111 exact manifest names, all with the three standard axioms.
`run-next-2026-12-05/summary.json` is the separate successful 18-command explicit
Lake/strict gate. The actual 111-root dependency inspection also exited zero;
its original JSON stdout, parsed report and source hash are archived under
`dependency-report-111`. No preceding failed check contributes to these counts.
