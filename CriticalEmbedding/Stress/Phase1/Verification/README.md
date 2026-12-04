# Verification receipts and their limits

The final isolated checks use Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and the unchanged pinned package
configuration at main `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed`.
The companion JSON files give exact argument lists, source hashes, environment
search paths, exit status and compiler output. The shared dependency directories
were read at the manifest's exact Git revisions.

## Successful checks of the current source files

| Source or command | Result | Scope |
| --- | --- | --- |
| `DimensionChecks.lean` | Exit 0, five axiom queries | Exact integer inequalities, with the local sufficient bounds 40 and 60. |
| `LinearAlgebraChecks.lean` | Exit 0, six axiom queries | Tangent correction, skew generator, unique mark lift and algebraic normal quotient. |
| `TopologyChecks.lean` | Exit 0, four axiom queries | Compact projection and openness, plus an existing Mathlib positive-floor theorem specialized to the whole compact base. |
| `FiberInterface.lean` | Exit 0, three axiom queries | Three evaluation/kernel identities for the candidate algebraic interface. No geometric existence statement. |
| `DeclarationsProbe.lean` | Exit 0, fourteen declaration queries | Exact imported names and elaborated signatures; no new theorem. |
| `lake build` | Exit 0, 2608 jobs | The current default target, which imports only `Foundations.Target`. This is elaboration of the target proposition. |
| `lake build` with all five explicit Stress module targets | Exit 0, 2594 jobs | Actual Lake compilation of the five isolated files under the unmodified project configuration. |
| Direct Lean compile of existing `Foundations/Target.lean` | Exit 0 | Only the quantified statement, not an inhabitant. |

All eighteen local axiom queries are contained in `propext`, `Classical.choice`,
and `Quot.sound`; four arithmetic queries use only `propext` and `Quot.sound`.
There is no declaration claiming S01 or the global prescribed-metric theorem.
No test of these files can establish that missing statement.

The canonical current-file receipts have the same stem and capitalization as
their Lean source: `DimensionChecks.json`, `LinearAlgebraChecks.json`,
`TopologyChecks.json`, `FiberInterface.json`, and `DeclarationsProbe.json`.
Their `.log` files are the exact compiler output. The two Lake runs are in
`lake-build-with-runtime.*` and `stress-lake-build.*`.

After synchronizing newer main snapshots, both the default build and all five
explicit Stress targets were rerun successfully. `prepublish-main-sync.json`
records the exact final base SHA, earlier runs, commands, source hashes and exit
codes; `prepublish-default.log` and `prepublish-stress.log` are the full outputs
of the latest synchronization. The shared project entry
point and dependency pins were unchanged by the Foundations and Convergence
phase-one commits. These repeated builds do not add a global theorem.

The independent reviewer separately compiled the arithmetic file and checked the
mathematical statements of the other files, then matched the final serial
receipts against their source hashes. The additional source review is not
represented as a second independent execution of every Lean check.

## Published-source readback and rebuild

The first Stress publication is commit
`03a4ae9d9160d9e47416e9fc4813452f474171df`, parent
`3afe2d784193f840f0797db830a23dc56455ca81`. The branch update used that parent as
`expected_sha` and `force=false`. All 42 published files were fetched back from
the exact commit; each full byte string and Git blob SHA matched the checked
source. Only Stress paths were added, and no existing path was changed or deleted.

`postpublication-03a4.json` preserves the per-file readback identities and all
eight subsequent command results; `postpublication-03a4.log` preserves their
compiler output. The default `lake build`, direct public-entry elaboration,
five separate source compilations with `-j 1 -DwarningAsError=true`, and the
explicit five-target Lake build all exited 0. The direct source compilations
again printed eighteen local axiom queries, all within the standard three
axioms, and fourteen imported declaration types. The public entry remains a
proposition definition; no axiom query for a proved global theorem is possible
until that proof exists.

The independent reviewer also compared the parent and publication Git trees
and directly read the five published Lean files and README. This additional
publication audit was read-only; the eight rebuilds were executed by the lead.

## Earlier attempts

The lowercase initial receipts preserve the startup environment without
Lean/Lake on PATH (exit 127), an earlier arithmetic source version, and a
deliberately interrupted topology attempt (exit 130). The line-algebra initial
receipt distinguishes an erroneous draft, an execution timeout and an
interruption. `Reuse.md` identifies the exact bytes and scope of the early
declaration probes. These earlier attempts do not supersede the successful
current-file receipts above.

`upstream-ci.json` is historical evidence for the separate public
`global-embedding-lean` project at its pinned SHA. It is not a current Stress
build. Its old parallelizable endpoint has a different target dimension and
cannot prove the theorem sought here.

`verify.py` reproduces the isolated serial checks with existing package builds;
it does not download packages or alter Lake configuration. The JSON DAG check
in `blueprint-structure.json` proves only absence of missing node keys or cycles
in the proposed local graph.
