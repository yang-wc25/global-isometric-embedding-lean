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

## Actual publication round trip and rebuild

Commit `7c99b985a69323ae05c52f1eee903bcb1fd18e6b` was published by a
non-force compare-and-swap from `88a480c880f0e77c33557b1231b2a0d4f98f9d0a`.
All 22 files were fetched back individually at the published SHA. Each full
content and Git blob matched; the parent-to-commit tree comparison found only
those Convergence paths changed. `Logs/publication-readback.json` records the
individual blob and SHA256 checks.

After publication, the same byte-verified local sources were actually checked
again, serially with one Lean thread:

| Command | Exit status | Elapsed seconds |
|---|---:|---:|
| `lake build` | 0 | 5.435 |
| `lean -j1 -DwarningAsError=true .../BlockControl.lean` | 0 | 0.517 |
| `lean -j1 -DwarningAsError=true .../ScaleMargins.lean` | 0 | 5.492 |
| `lean -j1 -DwarningAsError=true .../BlockBudget.lean` | 0 | 2.609 |
| `lean -j1 -DwarningAsError=true .../Reuse.lean` | 0 | 8.263 |

The five raw records have the `Logs/postpublication-` prefix. The default
build again reports 2,608 jobs. All seven newly proved leaves and the eight
upstream axiom queries still report only the three standard axioms. The public
entry is still the unproved target proposition. `HANDOFF.md` records the newly
available Foundations consumer, the actual-step exponent boundary, and the
concrete decisions requested in Issue 1 comment 7416311691.

## Additional finite-moment reuse check

The pinned `GlobalEmbedding.Offline.MomentKernelExistence` was subsequently
compiled through its five missing modules, using existing shared artifacts
read-only and placing new outputs only in this window's private build root.
The exact source blobs and dependency revisions were checked first. All five
module commands and the final legacy `Checks/MomentKernelReuse.lean` query
returned 0. Its axiom closure is `[propext, Classical.choice, Quot.sound]`.

`Checks/moment-kernel-reuse.log` retains the full commands and the earlier
local module-search shadowing failure, followed by its correction and successful
runs. The final output tree links dependency products by individual files;
its five written outputs and their parent directories are local. At that point the
uniform small-L1 bound remained unproved; the later quantitative kernel update
below closes the scalar bound with a newly constructed K. This is a ninth checked upstream axiom query, not an eighth new theorem.

## Synchronized base for this receipt supplement

Before the follow-up publication, main was reread at
`ad2fb41de8064a1d616b522da573d1b0b495a679`. The 117 added source and log
files outside this window were individually fetched and verified against their
Git blob SHAs, then synchronized locally without edits. Public entry, target,
Lake pins and root DAG were unchanged. A fresh one-thread `lake build` returned
0 in 5.538 seconds and again reported 2,608 jobs; see
`Logs/receipt-base-lake-build.log`. Source-only cross-window checks and their
remaining obligations are recorded in HANDOFF. No shared proof integration
has taken place.

Main advanced again before the receipt mutation, to
`597f92354a6b87351ebf1dbcca299c3e05ab342f`. The additional 128 files were
fetched and blob-verified, including the new coordinator review. Its text
explicitly preserves Phase 1 and does not freeze the public DAG. The fresh
`lake build` on that synchronized snapshot returned 0 in 6.726 seconds;
see `Logs/receipt-final-base-lake-build.log`. The attempted stale-base
publication made no mutation.

## Quantitative kernel proof and independent rebuild

`Checks/NearUnitMoments.lean` proves the positive-node moment equations with
arbitrarily near-unit total variation of the same Lagrange weights.
`Checks/WeightedKernel.lean` proves six actual finite-kernel identities and
estimates. `Checks/UniformMomentKernel.lean` constructs one compact smooth
unit-mass kernel with moments through M+2 zero and absolute integral at most
1+2⁻ᴹ, for every natural d,M. All eight new public declarations were compiled
and independently rebuilt. This brings the proved isolated public total to 15.

The independent times were 2.463, 2.613 and 3.099 seconds; every command returned
0. The final module used this independent run's two newly built predecessors.
All eight axiom closures contain only the standard three axioms. The root's
first final-module run returned 1 solely for the deprecated name `if_neg` under
warnings-as-errors; its log is retained. The corrected `ite_eq_right` spelling
compiled in 3.291 seconds, exit 0. No proof premise was added for this repair.
See `Checks/near-unit-moments.log`, `Checks/weighted-kernel-*.log`,
`Checks/uniform-moment-kernel.log`, and `Checks/uniform-kernel-independent.log`.

Publication e7f7a1e51b8e610cd378ba5a087f6c7deb6ecb23 was also fully reread:
all 35 owned files matched their blobs and full contents; only 17 Convergence
paths differed from its synchronized parent ba930ea014c1ff1c379a4d0873c9b1183c11cf5c.
The subsequent default build, independent public entry, and five existing
check files all returned 0. Their raw records are now stored with the prefix
`Logs/receipt-postpublication-`; the 35-file readback is
`Logs/receipt-publication-readback.json`.

## Scope of the release gate

No proved declaration of the requested global Theorem 1 exists in this packet.
There is therefore no successful `#print axioms` audit of that theorem to report.
Audits of independent leaves and existing conditional library theorems are not
substitutes. The common interfaces remain subject to coordinator review and
freezing before shared proof integration.
