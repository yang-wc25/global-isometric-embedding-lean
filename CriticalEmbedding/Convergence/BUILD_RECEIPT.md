# Window 9 validation receipt

Base inspected: `9e552c4e2f5ce7e4877f6bc88ef2c4cb6c6aa7ed`.
All original blobs in this snapshot and the fixed TeX blob were checked against
their Git object SHA before local use.

- Lean: `4.35.0`, revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Lake: `5.0.0-src+eb6cafb`.
- Mathlib: `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- Existing export: `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`.
- The existing locked manifest was used unchanged. The local caches were writable
  directories; only the imports for this interface and the selected reuse were fetched.

## Completed observations

`lake exe cache get` downloaded and decompressed 2,617 objects for the selected
Mathlib imports, exit status 0. An earlier uncached build was deliberately
interrupted to prepare this cache; it is not a successful-build record.

`lake build` on the above base completed successfully, 2,608 jobs, exit status 0.
The original entry point at that revision imports the **proposition definition**
`PrescribedMetricTarget`; this build does not prove it.

`lean CriticalEmbedding/Convergence/Checks/BlockControl.lean` and an independent
`lean -DwarningAsError=true` invocation both exited 0 on the final namespace
version. Both declared theorems use only `propext`, `Classical.choice`,
`Quot.sound`. The finite-control result still needs the actual analytic step and
uniform forced-exit estimates when applied to physical states.

The selected upstream `SmoothSeries`, `MetricLimit`, `ChartSeriesLimit`,
`RepairMetricIdentity` and `LeastFiniteBlockSchedule` modules compiled. The
upstream axiom output for `smooth_repair_series_metric_limit`,
`inducedMetric_actual_update` and `leastLegalExit_spec` lists only those same
three standard axioms. The first local combined consumer attempted to use the
new `module` header with the pinned legacy export; Lean rejected that mixture.
The consumer now uses the export's legacy import mode. Its final independent
elaboration returned 0, with warnings treated as errors. Its namespace-qualified
metric query is `Bundle.ContMDiffRiemannianMetric.pos`.

## Completed isolated checks

All four files below were elaborated against the same fixed Lean and package
artifacts. For the Mathlib consumers the exact `LEAN_PATH` is written in the raw
log. The final compiler commands used `lean -j1 -DwarningAsError=true`.

| File | Proved or checked content | Actual result |
|---|---|---|
| `Checks/BlockControl.lean` | `finiteFirstExit`, `rationalMargins` | exit 0; independent recompile exit 0 |
| `Checks/ScaleMargins.lean` | `blockScaleMargins`, including the actual natural ceiling/floor grades | exit 0; independent recompile exit 0 |
| `Checks/BlockBudget.lean` | `finite_prefix_quota`, `summable_of_block_quotas`, `signed_correction_norm`, `corrected_moments` | exit 0; independent recompile exit 0 |
| `Checks/Reuse.lean` | Exact upstream limit/Gram/exit signatures and their axiom closures; the metric positivity and compact embedding declarations | exit 0 |

Each of the seven newly proved declarations, and each upstream theorem queried
in `Reuse.lean`, reported only `[propext, Classical.choice, Quot.sound]`.
The direct scalar proof took 3.236 seconds; the corrected final reuse consumer
took 3.540 seconds. These times refer to those runs, not the entire build.

The leaf statements have explicit inputs. In particular, finite exit needs a
legal extension and a uniform forced-exit estimate; the scalar block budget
needs actual finite blocks and a partition; the moment calculation needs the
dual moment equations on a suitable fixed-support space. None of these inputs
has been asserted as a new axiom or a typeclass implementing the geometric
construction.

Under the shared host's heavy load, two `lake env lean` attempts reached an
explicit 120-second wall limit without a Lean diagnostic (exit 124). Duplicate
checks were stopped (exit 130). The later direct Lean invocations read the same
already built pinned package artifacts and completed as above. The timeouts
are not proof successes or evidence of a mathematical counterexample. The
raw successful logs are in `Checks/` and `Logs/`; the default build record is
`Logs/baseline-lake-build.log`.

## Main synchronization before publication

The first compare-and-swap publication attempt did not move `main`: the branch
had advanced to `88a480c880f0e77c33557b1231b2a0d4f98f9d0a` with the
Foundations phase-one packet. Every newly fetched blob was checked against its
Git object SHA, then the local snapshot was synchronized to that main. Root
interfaces, Lake pins and the unfrozen common DAG were unchanged.

The synchronized snapshot was rebuilt with `LEAN_NUM_THREADS=1 lake build`:
exit status 0, 2,608 jobs, elapsed 6.184 seconds. The raw record is
`Logs/rebased-lake-build.log`. The default target still only checks the original
proposition definition. The isolated convergence checks above retain their
separate actual elaboration and axiom records.

## Scope of the release gate

No proved declaration of the requested global Theorem 1 exists in this packet.
There is therefore no successful `#print axioms` audit of that theorem to report.
Audits of independent leaves and existing conditional library theorems are not
substitutes. The common interfaces remain subject to coordinator review and
freezing before shared proof integration.
