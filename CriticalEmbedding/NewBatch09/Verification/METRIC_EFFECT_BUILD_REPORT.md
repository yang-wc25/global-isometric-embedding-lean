# Build report for the original metric update

At main `51681b9c78719bddd0a582f88438f776152a0541`, Lake built `CriticalEmbedding.NewBatch09.Normal.OriginalMetricUpdateChecks` and `CriticalEmbedding` successfully in 3,926 jobs. All four independent Lean 4.35.0 source invocations passed with `-j 1 -DwarningAsError=true`. The four source files retained their recorded hashes throughout the successful run. [Command receipt](../Logs/metric-effect-fourth/receipts.json) · [Independent audit](../METRIC_EFFECT_AUDIT.md)

## What the three declarations prove

The material domain is `E n`, the target is `E (criticalDim n)`, and the same independently supplied smooth Riemannian metric `g` appears at both ends. Write `Dg(G)` for the original `chartHistoryTensor g μ G (OpenPartialHomeomorph.refl (E n))`. Its definition divides the chart tensor of `Installation.originalResidual g G` by `μ²`. The map being updated is `F`, with `F − Fbar = μ • Werr` and `μ ≠ 0`. For the actual normal columns `U` to `Fbar` and supported forcing tensor `W`, the result uses `N := inImageNormalDisplacement μ Fbar U W`. On the open set containing the topological support of `W`, the hypotheses require smooth columns, forcing and rows, injectivity of the actual entry map, and membership of the forcing in its image. [Metric transfer and hypotheses](../Normal/OriginalMetricUpdate.lean) · [Plan](../METRIC_EFFECT_PLAN.md)

1. `inImage_originalResidual_update_eq` proves the equality of full bilinear tensor fields `Dg(F + μ • N) − Dg(F) − W + normalMixedTensor Werr N = −orderedGram (dN) (dN)`. It applies the original normalized metric transfer to the same displacement and uses its global normal-strain identity. [Identity](../Normal/OriginalMetricUpdate.lean)
2. `inImage_originalResidual_update_jetBudget` takes a position budget `P` for this same `N` through grade `J+1`. It gives a global grade-`J` jet budget of `2^J * (P / δ)^2` for the full left-hand side. [Compensated budget](../Normal/OriginalMetricUpdateBudget.lean)
3. `inImage_frame_originalResidual_update_jetBudget` takes the actual columns `frame (strength (single i 1))`. Its positive floor `a` on full-form synthesis, actual image condition and grade-`J+1` tables for the rows, forcing, frame and strength produce that same budget with `P = 2^(J+1) * (2^(J+1) * KE * KA) * halfCoefficientJetBudget (J+1) a (√n * ∑ i, R i) (√n * T)`. [Frame consumer](../Normal/FrameMetricUpdateBudget.lean)

The compensation includes both orders of the history cross term. Estimating `Dg(F + μ • N) − Dg(F) − W` alone requires derivative control of the actual `Werr` on the support relevant to `N`. The cost above pays the self-Gram term. A manifold chart assembly and construction of the global iterative solution remain upstream. [Audit of the domain and history input](../METRIC_EFFECT_AUDIT.md)

## Successful commands and frozen sources

All start times are UTC on 2026-12-05. The three strict producer processes emitted empty logs. The strict regression consumer printed all three full types and the six kernel dependency reports. [Successful command receipt](../Logs/metric-effect-fourth/receipts.json)

| Command | Start UTC | Seconds | Exit | Raw log SHA-256 |
|---|---|---:|---:|---|
| [lake](../Logs/metric-effect-fourth/lake.log) | 21:24:35.283 | 11.13 | 0 | `2ea90adb1c6cb04c0bf1c117a1888d8a7c32ad485eb3b8c477b339746023eba4` |
| [strict-OriginalMetricUpdate](../Logs/metric-effect-fourth/strict-OriginalMetricUpdate.log) | 21:24:55.437 | 14.45 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| [strict-OriginalMetricUpdateBudget](../Logs/metric-effect-fourth/strict-OriginalMetricUpdateBudget.log) | 21:25:09.890 | 7.39 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| [strict-FrameMetricUpdateBudget](../Logs/metric-effect-fourth/strict-FrameMetricUpdateBudget.log) | 21:25:17.276 | 6.87 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| [strict-OriginalMetricUpdateChecks](../Logs/metric-effect-fourth/strict-OriginalMetricUpdateChecks.log) | 21:25:24.150 | 4.64 | 0 | `91a61d1c06fcda4bcded3de063f67d8961dbdba2911866184339521daed79714` |

| Lean source | SHA-256 |
|---|---|
| [OriginalMetricUpdate.lean](../Normal/OriginalMetricUpdate.lean) | `3047cb298f71758941045ab863b5d627f62cb6ddbc45800edcc02ff320abf03e` |
| [OriginalMetricUpdateBudget.lean](../Normal/OriginalMetricUpdateBudget.lean) | `a96667ce869acc4c4378ce4d96e6a7330233d82ae71f60a2706ae3712a67f31e` |
| [FrameMetricUpdateBudget.lean](../Normal/FrameMetricUpdateBudget.lean) | `552fe178cd2c31e9c1124b27fcb9df1df6b7afd89de0c13d3e865123fd095021` |
| [OriginalMetricUpdateChecks.lean](../Normal/OriginalMetricUpdateChecks.lean) | `32cc479d7ed9e8eda87a4b4eea8e94bd7eef926770591528b0b3a32a08ed262c` |

## Four attempts and their evidence

1. At main `f79769193c5c463d05a70005abec69f3177dd229`, Lake exited 1 after 55.85 seconds. In `OriginalMetricUpdate.lean` it reported two unresolved names, `ContMDiffRiemannianMetric` at 32:9 and `chart_mem_maximalAtlas` at 56:50. The fix opened `Bundle` and qualified `IsManifold.chart_mem_maximalAtlas`. The dependent frame consumer received the same missing `Bundle` scope on source inspection before its first build. No fresh strict command ran. [Raw Lake log](../Logs/metric-effect-first/lake.log) · [First source snapshot](../Logs/metric-effect-first/source-snapshots.json)
2. On the same base, Lake built the identity and then exited 1 after 34.56 seconds at `OriginalMetricUpdateBudget.lean:61:2`. Its term for the negative of the self-Gram budget elaborated with different norm-instance expressions for the curried bilinear target. The budget proof now fixes the Form instance and identifies the pointwise negative explicitly. The public type and coefficient stayed the same. No fresh strict command ran. [Raw Lake log](../Logs/metric-effect-second/lake.log) · [Archived budget before repair](../Logs/metric-effect-second/sources/OriginalMetricUpdateBudget.lean.txt) · [After repair](../Logs/metric-effect-third/sources/OriginalMetricUpdateBudget.lean.txt)
3. At main `51681b9c78719bddd0a582f88438f776152a0541`, Lake passed in 43.44 seconds and all three fresh producer checks passed in 9.04, 6.46 and 6.89 seconds. The strict regression consumer exited 1 in 5.33 seconds. At 26:13, 26:60 and 27:6 the linter reported redundant simp arguments `ContinuousLinearMap.toSpanSingleton_apply_one`, `EuclideanSpace.inner_single_left` and `PiLp.single_apply`. Removing those three arguments retained the numerical regression. [Third receipt](../Logs/metric-effect-third/receipts.json) · [Strict consumer diagnostics](../Logs/metric-effect-third/strict-OriginalMetricUpdateChecks.log)
4. At the same base, Lake and all four fresh strict processes passed. Only the regression source changed from round three. The archived runner was byte-identical across all four attempts, SHA-256 `4796a83fb3b9a3ded289ec65dcb265ab4fdfe35fa0ee01f473a24aedb6bcb150`. [Successful runner](../Logs/metric-effect-fourth/runner.py) · [Successful snapshots](../Logs/metric-effect-fourth/source-snapshots.json)

| Attempt | Receipt SHA-256 | Source snapshot index SHA-256 |
|---|---|---|
| first | [`2b3d48f27b9a4cd01f02eff5280aea2abdda1497c20ac029a08ed5a3b0aaf6d8`](../Logs/metric-effect-first/receipts.json) | [`67ee272c1e960a51cd3f49e964fb8306f69636abaa8f0de98829d2c78e1c6249`](../Logs/metric-effect-first/source-snapshots.json) |
| second | [`ea47ebdd153105a05a995288e9acaef32f8d7a2b847287f102ed5bca46e9818b`](../Logs/metric-effect-second/receipts.json) | [`452b2e807eb5b945b46345a13a08e75030500117a5ba77716dc1c7ec1fec208e`](../Logs/metric-effect-second/source-snapshots.json) |
| third | [`648c4cc1bdee80c828df9e98d856c7b81f0eb7b8173fa46ac59555ff3d0c2f6a`](../Logs/metric-effect-third/receipts.json) | [`a636d76f21aed7f94827cd3b3fca1e3343680549c7a91dc0c133ca585ec43d05`](../Logs/metric-effect-third/source-snapshots.json) |
| fourth | [`432a8e50a1325619fae1ad241e9712606581d4247b8687d63bb9ee398a72ff0a`](../Logs/metric-effect-fourth/receipts.json) | [`bc58561424c921244718aa82751fa44d0d6028d83d93f095b21ccc4d99475497`](../Logs/metric-effect-fourth/source-snapshots.json) |

## Independent regression and kernel queries

An anonymous consumer evaluates the two actual derivatives and the normal derivative along one unit direction in the critical three-dimensional ambient space. With `μ = 2` and arbitrary metric value `g₀`, the compensated difference is `−1`. Dropping the history compensation gives `−3`, while adding an extra outer factor of `μ²` to the proposed negative self-Gram gives `−4`. The strict consumer checks all three results. [Regression source](../Normal/OriginalMetricUpdateChecks.lean) · [Geometric realization](../METRIC_EFFECT_AUDIT.md)

The independent verifier matched all three new `#check` declarations and all six `#print axioms` results in the Lake and strict output. Each of the following declarations depends only on `propext`, `Classical.choice` and `Quot.sound`. [Full types and axiom output](../Logs/metric-effect-fourth/strict-OriginalMetricUpdateChecks.log) · [Source scan](../Logs/metric-effect-source-scan.json) · [Audit receipt](../Logs/metric-effect-audit.json) · [Validator](validate_metric_effect.py)

| Role | Kernel declaration |
|---|---|
| Original transfer | `CriticalEmbedding.Correction.Phase1.normalized_actual_metric_transfer` |
| Divided original residual | `CriticalEmbedding.Convergence.chartHistoryTensor` |
| Velocity self-Gram | `CriticalEmbedding.NewBatch09.velocity_selfGram_jetBudget` |
| New identity | `CriticalEmbedding.NewBatch09.inImage_originalResidual_update_eq` |
| New position-to-metric budget | `CriticalEmbedding.NewBatch09.inImage_originalResidual_update_jetBudget` |
| New frame-to-metric budget | `CriticalEmbedding.NewBatch09.inImage_frame_originalResidual_update_jetBudget` |
