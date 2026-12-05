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

## Uniform inverse and intrinsic Hausdorff packets

`attempt-fifth-initial` preserves the actual first CH4 failure. A final
`LipschitzOnWith.comp` expression selected different inherited extended-metric
structure records. The corrected source applies the same compact-graph
Lipschitz inequality directly to two points in a fixed parameter slice and
simplifies their product distances. The statement and chosen constant are
unchanged. The dependent measure source and query were skipped in the failed
batch; they were not reported as attempted successes.

The corrected UniformInverseLipschitz, UniformInverseMeasure and ChecksFifth
then passed strict compilation, and the three exact queries had only standard
axioms. Their original successful receipts are retained in
`strict-fifth-initial-success` as well as the combined successful archive.

`attempt-sixth-initial` contains successful HausdorffEmbedding and
HausdorffPushforward checks and the real CompactImmersedMeasure failure.
Three comparisons of finite positive constants needed explicit coercion of
NNReal addition, multiplication and powers to ENNReal. Adding the existing
coercion identities fixed the type inference; no regularity assumption,
measure inequality, constant or theorem conclusion was changed.

The corrected compact source and all aggregate queries passed. The separate
`run-following-2026-12-05/summary.json` records the completed fourteen-command
explicit Lake/strict gate for all five modules and the eight new declarations.
The 119-query source and its dependency inspector also passed, with no
nonstandard axiom or missing local proof body.

`postpublication-99ded0a` is an actual isolated verification of the previous
release, not a relabelled prepublication run. Its 1175 files were materialized
from frozen, fully read-back owned bytes and immutable-tree-matched baseline
sources before the build directory existed. All five commands exited zero,
all files remained unchanged, and its 111-query raw output equals the
prepublication output byte for byte. These source/build facts do not claim
that the unfinished global theorem has been assembled.

## Actual ordinary host and bivariate specialization attempts

`attempt-bridge-initial` retains the actual prerequisite Lake build (exit 0,
49.011 seconds) and the first native checks. TopCoefficient,
BivariateSpecialization and OrdinaryHostMeasure each exited zero with unchanged
source. ChecksBridge exited one: its private cubic calculation used an unused
simp argument and left two asymmetric coefficient goals unresolved. Eight
standard axiom lines in that failed file did not constitute a passing check.
The repaired consumer extracts each actual coefficient with the existing
coefficient-of-constant-times-power lemmas before normalization; its production
predecessors and all mathematical statements remain unchanged. The repair and
next two radial modules await the separately recorded actual queue.

## Radial degree first attempt

`attempt-radial-initial` retains the actual successful repaired ChecksBridge
command and the failed BivariateSpecializationDegree command. The coefficient
map rewrite exposed `Polynomial.mapRingHom` rather than reducing it to
`Polynomial.map`; the remaining goal was an identity of those two presentations.
The unchanged failed source is preserved as a text snapshot with its original
SHA-256. UniformRadialSublevel and its downstream checks were skipped; no
printout from an error-recovery environment is counted as proof.

The preceding isolated fourth-release verifier completed all five commands,
with 1301 unchanged files and exactly the same 119-query raw output as the
published prepublication run. That success is independent of the failed new
radial source.

The C6 repair explicitly reused the already verified C5 coefficient identity
rather than relying on reduction of the mapRingHom coercion. The next run
passed C6 and C7. `attempt-radial-retry1` retains their successes and the
independent ChecksRadial failure: normalizing Fin indices too early left
three concrete coordinate computations unresolved. The repair preserves
successor indices through the existing finSuccEquiv and Fin.cons identities.
The same asymmetric and changing-tail examples then passed.

`strict-bridge-radial-success` and `run-bridge-radial-2026-12-05` contain the
actual completed standalone and fourteen-command final checks. All ten new
and 129 cumulative queries are standard-only. The separate 129-root actual
dependency inspection also passed. Later sampling and power-consumer errors
belong to different, excluded scopes and do not change these receipts.
