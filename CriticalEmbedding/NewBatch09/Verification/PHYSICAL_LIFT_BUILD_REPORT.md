# Build report for lifting a material increment to the physical manifold

At main `495cbbc731b7f50b1f2a934a537663915607a289`, Lake built `CriticalEmbedding.NewBatch09.Normal.PhysicalChartExtensionChecks` and `CriticalEmbedding` in 3,230 jobs. All five fresh Lean 4.35.0 source processes passed with `-j 1 -DwarningAsError=true`. The four public results construct the actual physical increment from its chart representative and transfer a material metric-change budget to the same physical update. [Successful receipt](../Logs/physical-lift-second/receipts.json) · [Independent audit](../PHYSICAL_LIFT_AUDIT.md)

## Verified statements and domains

For a partial chart `a : OpenPartialHomeomorph M D` and a material increment `N : D → Y`, the physical field is exactly `Nphys := a.source.indicator (N ∘ a)`. It evaluates `N` in true chart coordinates on the source and takes value zero off the source. [Plan](../PHYSICAL_LIFT_PLAN.md)

| Public declaration | Result |
|---|---|
| [`chartSourceIndicator_support_and_germs`](../Normal/PhysicalChartSupport.lean) | The ordinary support of `Nphys` equals `a.symm '' (a.target ∩ Function.support N)`. On the whole target, `Nphys ∘ a.symm` agrees with `N` in value and as a neighborhood germ. This requires just a topological partial chart and a target with a zero. |
| [`chartSourceIndicator_contMDiff_of_support_buffer`](../Normal/PhysicalChartExtension.lean) | For a smooth chart and `N` smooth on its target, suppose `tsupport N ⊆ Q` and `closure (a.symm '' Q) ⊆ a.source`. The lift is globally smooth and its topological support lies inside that physical closure and chart source. Target germs hold at every target point. |
| [`chartSourceBuffer_of_compact`](../Normal/CompactChartBuffer.lean) | A compact `Q` inside the chart target has compact inverse-chart image. When the physical space is Hausdorff, its image is closed and its closure lies in the source. The ambient physical space may be noncompact. |
| [`chartSourceIndicator_originalMetricChange_weightedJetBound`](../Normal/LiftedPhysicalMetricBudget.lean) | Uses that same globally smooth physical lift at the updated endpoint `Fphys + μ • Nphys`. With the original prescribed metric `g`, the same forcing `W`, width `δ` and observations `Q`, the given grade-`J` full-tensor change budget passes from the material model to the physical chart with the same price. |

The closure in the support-buffer condition is taken in **the physical space `M`**. Its containment in `a.source` suffices for this construction. The generic result permits noncompact observation sets. A smaller supported field, including the zero field, can already extend smoothly even if a larger chosen `Q` fails that sufficient condition. The final metric consumer also takes the incoming physical endpoint and its chart germs, the original metric readout on the cutoff plateau, and the numerical budget for the actual material change. Full iteration budgets and a global prescribed-metric embedding remain further work. [Geometric boundary analysis](../PHYSICAL_LIFT_AUDIT.md) · [Physical metric consumer](../Normal/LiftedPhysicalMetricBudget.lean)

## Two attempts and one proof repair

Both attempts used the same source base and runner, SHA-256 `ed2ab75175644106b81139279632d71ee9faf40902bb8aef76b317facfa83ccd`. Each attempt archived all five sources before the first command. Each of the seven actual processes checked the 30 project inputs and three build controls before and after execution. Every process record reports `source_unchanged = true`. [First runner](../Logs/physical-lift-first/runner.py) · [Second runner](../Logs/physical-lift-second/runner.py)

The first Lake process exited 1 after 20.74 seconds. The sole Lean error occurred in the anonymous half-line example at `PhysicalChartExtensionChecks.lean:36:55`. The reflexivity proof `le_rfl` did not elaborate at the expected membership `(0 : ℝ) ∈ Set.Ici 0`. Replacing just this term with `Set.self_mem_Ici` discharged the same obligation. The four producer sources and all public theorem types stayed byte-identical. No fresh strict process ran in the first attempt. [Failed Lake output](../Logs/physical-lift-first/lake.log) · [Original consumer source](../Logs/physical-lift-first/sources/PhysicalChartExtensionChecks.lean.txt) · [Repaired source](../Logs/physical-lift-second/sources/PhysicalChartExtensionChecks.lean.txt)

The second Lake process exited zero after 12.58 seconds. Each Lake run emitted **six module-format notices for this package**, two in each of `CompactChartBuffer`, `PhysicalChartSupport` and `PhysicalChartExtension`, concerning imports from mathlib’s module system. All five separate strict invocations in round two exited zero and emitted no warnings. The consumer printed the declaration types and kernel dependency reports. [Successful Lake output](../Logs/physical-lift-second/lake.log) · [Audit of the notices and strict output](../Logs/physical-lift-audit.json)

All start times are UTC on 2026-12-05. The receipts include exact executable paths, command arguments, targets and source paths. [Passing command receipt](../Logs/physical-lift-second/receipts.json)

| Attempt | Command | Start UTC | Seconds | Exit | Raw log SHA-256 |
|---|---|---|---:|---:|---|
| first | [lake](../Logs/physical-lift-first/lake.log) | 22:37:24.091 | 20.74 | 1 | `1ffaabf6e33c932513d73438d63249cf1163115e230147cbceeb58f44cf4aa11` |
| second | [lake](../Logs/physical-lift-second/lake.log) | 22:44:11.823 | 12.58 | 0 | `349c780b15512475b65d0307cf59e8b19dec2eda9070e1cef979e49f332d0411` |
| second | [strict-PhysicalChartSupport](../Logs/physical-lift-second/strict-PhysicalChartSupport.log) | 22:44:34.446 | 4.64 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| second | [strict-PhysicalChartExtension](../Logs/physical-lift-second/strict-PhysicalChartExtension.log) | 22:44:39.086 | 3.21 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| second | [strict-CompactChartBuffer](../Logs/physical-lift-second/strict-CompactChartBuffer.log) | 22:44:42.295 | 1.53 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| second | [strict-LiftedPhysicalMetricBudget](../Logs/physical-lift-second/strict-LiftedPhysicalMetricBudget.log) | 22:44:43.831 | 6.51 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| second | [strict-PhysicalChartExtensionChecks](../Logs/physical-lift-second/strict-PhysicalChartExtensionChecks.log) | 22:44:50.344 | 2.50 | 0 | `e983df27d1af8104a57ee062f85a00a6186ca065d0415bc93a4081d8ba05d473` |

| Attempt | Receipt SHA-256 | Precommand source snapshot index SHA-256 |
|---|---|---|
| first | [`36c85df7ff1ed9f747aafc727be620189a2f3a6b7ef8126573ef8b3e97995f0a`](../Logs/physical-lift-first/receipts.json) | [`651cf52f5a0d5a56ddf17ba2e5333486265e1bcc10b683dd1ce9a7707f6dc549`](../Logs/physical-lift-first/source-snapshots.json) |
| second | [`710f62abb159b9008902e5463892cea01d2e9e3e2c34df451859666a4100ca25`](../Logs/physical-lift-second/receipts.json) | [`9906b89fad12187c3f9c80c99345b01993774c9057f411420ce5b51e176d89d7`](../Logs/physical-lift-second/source-snapshots.json) |

| Successful source | SHA-256 |
|---|---|
| [PhysicalChartSupport.lean](../Normal/PhysicalChartSupport.lean) | `e7256eb7c1fa1896c9f1c78f65ac0dc854ce8f231bdc2f418cdce0a37299114d` |
| [PhysicalChartExtension.lean](../Normal/PhysicalChartExtension.lean) | `b974d357b3594751912fa53706ea277057d8e338ece8eb464c31a17831a36199` |
| [CompactChartBuffer.lean](../Normal/CompactChartBuffer.lean) | `19ddfd89345e16de187cdce893413979e1fffeb94e04e282ed2b43e2c2bce50b` |
| [LiftedPhysicalMetricBudget.lean](../Normal/LiftedPhysicalMetricBudget.lean) | `e0da3c06ffd1350ecc277e74a5f08321f50f53444365f7a9de95781d10179475` |
| [PhysicalChartExtensionChecks.lean](../Normal/PhysicalChartExtensionChecks.lean) | `f391a337747a8868c6afe2bb25ebe42639fecf24127a1e0ae24a6d2fe4057b66` |

| Build control | SHA-256 for both attempts |
|---|---|
| [lakefile.lean](../../../lakefile.lean) | `8d04ed1b2bbbbc8a9fd913fcab4e58d22273e3c2a83db4978ab2bfa18f1bfc82` |
| [lake-manifest.json](../../../lake-manifest.json) | `dae25aa9caafdc207206dcee3451f7f924cf83963b017cfe314d1c1f61e17329` |
| [lean-toolchain](../../../lean-toolchain) | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |

## Independent checks and kernel dependencies

One anonymous consumer takes the partial identity on the positive real half-line and the constant material field one. The ordinary support of its lift is the open half-line, the closed support contains zero, the physical boundary value is zero, and chart readout at that point disagrees with the material value. A second consumer proves the compact-buffer result at `Q = ∅` for an arbitrary partial chart. [Regression proofs](../Normal/PhysicalChartExtensionChecks.lean)

The checks printed all four full producer types. Each of the eight distinct `#print axioms` results in both the Lake and strict output contains the same three standard axioms, `propext`, `Classical.choice` and `Quot.sound`. [Strict type and axiom output](../Logs/physical-lift-second/strict-PhysicalChartExtensionChecks.log) · [Source scan](../Logs/physical-lift-source-scan.json) · [Independent verifier](validate_physical_lift.py)

| Role | Kernel declaration |
|---|---|
| Smoothness from topological support | `contMDiff_of_tsupport` |
| Smoothness of the actual chart | `contMDiffAt_of_mem_maximalAtlas` |
| Compact image | `IsCompact.image_of_continuousOn` |
| Same original-metric change bound | `CriticalEmbedding.NewBatch09.chartHistoryChange_weightedJetBound_of_cutoffMetric` |
| New support and true germs | `CriticalEmbedding.NewBatch09.chartSourceIndicator_support_and_germs` |
| New smooth physical lift | `CriticalEmbedding.NewBatch09.chartSourceIndicator_contMDiff_of_support_buffer` |
| New compact sufficient condition | `CriticalEmbedding.NewBatch09.chartSourceBuffer_of_compact` |
| New physical update budget | `CriticalEmbedding.NewBatch09.chartSourceIndicator_originalMetricChange_weightedJetBound` |
