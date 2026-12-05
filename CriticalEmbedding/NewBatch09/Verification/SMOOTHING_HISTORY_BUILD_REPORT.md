# Build report for the history budget from actual chart smoothing

At main `c07e47bcaa459d743976f448033e281dfbf5d911`, Lake built `CriticalEmbedding.NewBatch09.Normal.SmoothingHistoryChecks` and `CriticalEmbedding` in 3,994 jobs. Four subsequent Lean 4.35.0 source checks passed with `-j 1 -DwarningAsError=true`. The four public theorems construct a numerical history budget from the same manifold smoothing at every admitted derivative order and apply it to the full metric change on the Euclidean material domain. [Successful receipt](../Logs/smoothing-history-second/receipts.json) · [Independent audit](../SMOOTHING_HISTORY_AUDIT.md)

## Four declarations and their hypotheses

| Producer | What its result supplies |
|---|---|
| [`chartSmoothing_history_weightedJetBound`](../Normal/SmoothingHistoryBudget.lean) | On any `Q ⊆ a.target`, the grade-`J` weighted jet table of the full velocity of `(Wold − S) ∘ a.symm`. The actual smoothing `S` uses the original order-`m` kernel at width `b = u*h^ε`, partition, charts and cutoffs. |
| [`chartHistoryError_eventuallyEq`](../Normal/ChartHistoryGerms.lean) | Germ equality between the actual material `Werr` and that observed discrepancy at each point of `Q`. The two input endpoint germs use the same reference and the same nonzero `μ`, with `F − Fbar = μ • Werr`. |
| [`chartHistoryVelocity_weightedJetBound_of_germs`](../Normal/ChartHistoryGerms.lean) | Transport of the same numerical velocity table through those germs at every order by locality of derivatives. |
| [`inImage_frame_smoothed_originalResidual_change_jetBudget`](../Normal/SmoothedMetricChangeBudget.lean) | A full grade-`J` budget for `Dg(F + μ • N) − Dg(F) − W` on the entire Euclidean material domain. The result uses the same prescribed metric `g`, supported forcing `W`, canonical normal displacement `N` and two endpoint maps. |

With `J ≤ m` and `δ/u ≤ h^ε`, the resulting history price is **`H = uniformMomentCost m L CP CT 0 BW * u^2 * h^(ε * ((m+2 : ℕ) : ℝ))`**. Here `L` bounds the number of active charts, and `CP` and `CT` bound their partition and transition derivatives through `J+1`. The source budget `BW` bounds `u^m` times the actual order-`m+3` position derivative on each required double-radius ball. Each such ball lies in its chart target and its cutoff equals one there. These observations are needed only at points of the chosen `Q`. The final application takes `Q = tsupport W`. Local finiteness of the smooth partition suffices, and the theorem accepts noncompact domains and arbitrary observation sets inside the target. [Source estimate and constants](../Normal/SmoothingHistoryBudget.lean) · [Original moment theorem](../../Convergence/Smoothing/DisplacementMoments.lean)

Writing `P` for the position price produced by the actual grade-`J+1` frame, strength, row and forcing tables with their full-form floor and image hypotheses, the final price is **`2^J * ((P / δ)^2 + 2 * H * (P / δ))`**. The metric `g` in this result is the given smooth Riemannian metric on the Euclidean material domain. The original manifold supplies the accumulated position and its smoothing; two physical chart germs identify those fields with the material representatives. Constructing uniform source and chart budgets along the iteration, those endpoint germs, the geometric frame data and the global prescribed-metric embedding remain upstream. [Full frame consumer](../Normal/SmoothedMetricChangeBudget.lean) · [Mathematical scope](../SMOOTHING_HISTORY_PLAN.md)

## Build attempts and reproducibility

Both attempts used the same base and the same runner, SHA-256 `4a1b68a09bfb97248cf536d08d7d4d9bad8db05ff90f66e9e180969132123e77`. Before and after each recorded process the runner checked its complete project input inventory of 105 Lean files and the three control files listed below. All six records have `source_unchanged = true`. This inventory hashes project sources in the actual import closure, the public target and the build controls. [First receipt](../Logs/smoothing-history-first/receipts.json) · [Second receipt](../Logs/smoothing-history-second/receipts.json) · [Archived runner](../Logs/smoothing-history-second/runner.py)

The first Lake run exited 1 after 50.71 seconds. It built the moment and germ files, each in 2.7 seconds, and stopped at `SmoothedMetricChangeBudget.lean:58:5` because the parser treated `π` as a notation token in the final consumer’s scope. No fresh strict process ran. The second attempt renamed exactly the two identifiers `π` and `hπ` to `part` and `hpart` in that file. **Callers using named arguments to the final consumer must use `part := …` and `hpart := …`.** The argument order, types and mathematical result are the same. The generic moment producer retains its original binder names. The other three Lean files, the other 104 project inputs and the three control digests matched across attempts. [First source snapshot](../Logs/smoothing-history-first/sources/SmoothedMetricChangeBudget.lean.txt) · [Passing source snapshot](../Logs/smoothing-history-second/sources/SmoothedMetricChangeBudget.lean.txt)

All start times are UTC on 2026-12-05. The four strict source processes include the three producer files and the independent consumer. [First runner](../Logs/smoothing-history-first/runner.py) · [Successful commands](../Logs/smoothing-history-second/receipts.json)

| Attempt | Command | Start UTC | Seconds | Exit | Raw log SHA-256 |
|---|---|---|---:|---:|---|
| first | [lake](../Logs/smoothing-history-first/lake.log) | 21:48:01.754 | 50.71 | 1 | `b9488388d8788f471cceb6bcda7d6bcc9c1da6ac9338ffc2463e471d0dd13561` |
| second | [lake](../Logs/smoothing-history-second/lake.log) | 21:50:37.390 | 32.98 | 0 | `ecd488b0acc98b66c4cf000cba403fcf41edf7b2cde0eb85b38a67ce8bc27875` |
| second | [strict-SmoothingHistoryBudget](../Logs/smoothing-history-second/strict-SmoothingHistoryBudget.log) | 21:51:20.258 | 6.59 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| second | [strict-ChartHistoryGerms](../Logs/smoothing-history-second/strict-ChartHistoryGerms.log) | 21:51:26.853 | 3.30 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| second | [strict-SmoothedMetricChangeBudget](../Logs/smoothing-history-second/strict-SmoothedMetricChangeBudget.log) | 21:51:30.158 | 9.42 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| second | [strict-SmoothingHistoryChecks](../Logs/smoothing-history-second/strict-SmoothingHistoryChecks.log) | 21:51:39.602 | 6.12 | 0 | `d4a4fbf02c4f5a93181939dbff8733883a0637d6b3a8502a2eeffa8f308a062c` |

| Successful source | SHA-256 |
|---|---|
| [SmoothingHistoryBudget.lean](../Normal/SmoothingHistoryBudget.lean) | `717cb3cfc533ca1699be72e4046c00d3ed847ad9fbf1f92bf05ac7400fc9e073` |
| [ChartHistoryGerms.lean](../Normal/ChartHistoryGerms.lean) | `0d4867bdb9a5f4c4f0c45d400bfb83082e810e7c0631a70e1b763a706da8bfbe` |
| [SmoothedMetricChangeBudget.lean](../Normal/SmoothedMetricChangeBudget.lean) | `907ebe9d3cd0cb6e72479b9dbf62f5ab00c2bb4c2cb99c365c05620371960ff9` |
| [SmoothingHistoryChecks.lean](../Normal/SmoothingHistoryChecks.lean) | `82d117147a2204519c466244e6b3d7ffcb53d76f1b05154d9c234590aef0f73c` |

| Control | SHA-256 for both attempts |
|---|---|
| [lakefile.lean](../../../lakefile.lean) | `8d04ed1b2bbbbc8a9fd913fcab4e58d22273e3c2a83db4978ab2bfa18f1bfc82` |
| [lake-manifest.json](../../../lake-manifest.json) | `dae25aa9caafdc207206dcee3451f7f924cf83963b017cfe314d1c1f61e17329` |
| [lean-toolchain](../../../lean-toolchain) | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |

| Attempt | Receipt SHA-256 | Source snapshot index SHA-256 |
|---|---|---|
| first | [`4afbbf086a51a24370b9c27715d4fee281577aee1ecc574b568b74cb4e3a6775`](../Logs/smoothing-history-first/receipts.json) | [`b1c0ba91ba19ece58a6463ee9baadf1432d72f5ebf0a8737f9427142642fb2cb`](../Logs/smoothing-history-first/source-snapshots.json) |
| second | [`321979bb73e4a705a2f5b6d492e5b816c993b3c48cc704b77b7ef6c57a59031c`](../Logs/smoothing-history-second/receipts.json) | [`f009f1616854be0d8e8eeaec5b9dc3d40cc07c43a11ea922e23d80f8b8ff69bc`](../Logs/smoothing-history-second/source-snapshots.json) |

## Independent checks

The first anonymous regression gives two maps with identical values on a singleton and different full derivatives there. It also checks that multiplying the nonconstant map by zero loses its information, which explains the use of a nonzero scale and neighborhood germs. The second regression takes `m=J=j=1`, `h=1/2` and `ε=1`. The differentiated moment factor equals `1/4` at width ratio one and equals `1/8 = h^(m+2)` at width ratio `1/2`. [Consumer proofs](../Normal/SmoothingHistoryChecks.lean)

The strict consumer and Lake output include all four complete new declaration types and eight axiom queries. Each query lists only `propext`, `Classical.choice` and `Quot.sound`. [Strict type and axiom output](../Logs/smoothing-history-second/strict-SmoothingHistoryChecks.log) · [Lake output](../Logs/smoothing-history-second/lake.log)

| Role | Kernel declaration |
|---|---|
| Actual displacement moment | `CriticalEmbedding.Convergence.Smoothing.chartSmoothing_weighted_mom2` |
| Common cost | `CriticalEmbedding.Convergence.Smoothing.displacement_moment_cost_le_uniform` |
| Width ratio | `CriticalEmbedding.Convergence.widthRatio_moment_le` |
| Installed endpoint difference | `CriticalEmbedding.Correction.Phase1.smoothed_iterate_displacement_difference` |
| New smoothing budget | `CriticalEmbedding.NewBatch09.chartSmoothing_history_weightedJetBound` |
| New physical germ | `CriticalEmbedding.NewBatch09.chartHistoryError_eventuallyEq` |
| New velocity table transfer | `CriticalEmbedding.NewBatch09.chartHistoryVelocity_weightedJetBound_of_germs` |
| New metric budget | `CriticalEmbedding.NewBatch09.inImage_frame_smoothed_originalResidual_change_jetBudget` |
