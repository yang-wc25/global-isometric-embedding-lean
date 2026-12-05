# Build report for the supported history term in the original metric change

At main `f7259096ee141996594fd06b59638a3c67a1639f`, Lake built `CriticalEmbedding.NewBatch09.Normal.HistoryCrossChecks` and `CriticalEmbedding` in 3,928 jobs. Four subsequent Lean 4.35.0 source checks passed with `-j 1 -DwarningAsError=true`. Three public declarations price the full uncompensated residual change when the actual history velocity has a numerical jet bound on the forcing support. [Successful receipt](../Logs/history-cross-second/receipts.json) · [Independent audit](../HISTORY_CROSS_AUDIT.md)

## Scope and constants

1. `normalMixedTensor_jetBudget_of_support` accepts an arbitrary set `S` containing the topological support of the actual displacement `N`. The actual velocities `DWerr` and `DN` have global grade-`J` regularity and numerical jet budgets `H` and `K` on `S`, at the same positive width `δ`. The two ordered tensor products have combined global price `2^J * (2 * H * K)`. Outside `S` every iterated derivative of the mixed tensor vanishes, including at order zero. The statement accepts open, closed or arbitrary observation sets and permits the empty set. [Supported mixed tensor](../Normal/SupportedHistoryCross.lean)
2. `inImage_originalResidual_change_jetBudget` uses the actual normal displacement `N := inImageNormalDisplacement μ Fbar U W`. The input position budget `P` through grade `J+1` and history-velocity budget `H` through grade `J` are required only on `tsupport W`. The support and local smoothness results for `N` supply its global position budget and the velocity price `K = P / δ`. With the prescribed metric `g`, the actual endpoint `F + μ • N` and `F − Fbar = μ • Werr`, the identity-chart tensor `Dg(F + μ • N) − Dg(F) − W` receives the global price **`2^J * ((P / δ)^2 + 2 * H * (P / δ))`**. Here `Dg` denotes `Convergence.chartHistoryTensor g μ` in the identity chart, which already divides the original residual by `μ²`. Both ordered components of the mixed term and the negative self-Gram are included. [Actual residual and hypotheses](../Normal/OriginalMetricChangeBudget.lean) · [Compensated identity](../Normal/OriginalMetricUpdate.lean)
3. `inImage_frame_originalResidual_change_jetBudget` builds that position price from the actual strengthened frame columns. Writing `a` for the full-form lower bound, its price is `P = 2^(J+1) * (2^(J+1) * KE * KA) * halfCoefficientJetBudget (J+1) a (√n * ∑ i, R i) (√n * T)`. It takes grade-`J+1` tables for frame, strength, rows and forcing, and retains the normality and image hypotheses. The same supported history-velocity bound `H` enters the final residual price. [Frame estimate](../Normal/FrameMetricChangeBudget.lean)

All three declarations concern actual fields on one Euclidean material domain. Producing the input `H` from the smoothing of the actual accumulated displacement requires the corresponding chart, width, moment and derivative data. Iteration-scale estimates and global manifold assembly remain upstream. [Plan](../HISTORY_CROSS_PLAN.md) · [Geometry and independent scope analysis](../HISTORY_CROSS_AUDIT.md)

## Recorded build and repair

The first Lake run, at main `51681b9c78719bddd0a582f88438f776152a0541`, built `SupportedHistoryCross` in 8.7 seconds and then exited 1 after 18.90 seconds. Only `OriginalMetricChangeBudget.lean` produced errors. Indentation of the multiline compensated-budget application under `with_unfolding_all exact` led to a type mismatch at 78:23, an unsolved goal at 57:59 and an unexpected identifier at 79:6. No fresh strict source process ran in that attempt. The repair bound the fully applied theorem to `hcompRaw` first and used `with_unfolding_all exact hcompRaw` to finish the local identity. Only that proof body changed. Its SHA-256 before repair was `4caeb7e11236ef8f56ba0f6c84089722ba48fa01cf86afcaf085e8107950c316`. [First raw output](../Logs/history-cross-first/lake.log) · [Before repair](../Logs/history-cross-first/sources/OriginalMetricChangeBudget.lean.txt) · [After repair](../Logs/history-cross-second/sources/OriginalMetricChangeBudget.lean.txt)

The second run verified the four recorded source hashes throughout. The first and second attempts used the same archived runner, SHA-256 `4cdfa437301d1fd98315e574c8fe48c897ee79f1baec3eaa57bd443cde9fffbe`. Each line below is one recorded process. Start times are UTC on 2026-12-05. [First runner](../Logs/history-cross-first/runner.py) · [Second runner](../Logs/history-cross-second/runner.py)

| Attempt | Command | Start UTC | Seconds | Exit | Raw SHA-256 |
|---|---|---|---:|---:|---|
| first | [lake](../Logs/history-cross-first/lake.log) | 21:27:06.013 | 18.90 | 1 | `87cd540ab3dda4499f35eb54cc8d2ed46cfdf965a03cc512076789457781e66f` |
| second | [lake](../Logs/history-cross-second/lake.log) | 21:38:49.004 | 63.50 | 0 | `d934c0d80f06f4b58b5b85edc576502c5f9eaf1e29f97c3c14c7a7cf9f9df332` |
| second | [strict-SupportedHistoryCross](../Logs/history-cross-second/strict-SupportedHistoryCross.log) | 21:40:02.492 | 21.73 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| second | [strict-OriginalMetricChangeBudget](../Logs/history-cross-second/strict-OriginalMetricChangeBudget.log) | 21:40:24.222 | 27.09 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| second | [strict-FrameMetricChangeBudget](../Logs/history-cross-second/strict-FrameMetricChangeBudget.log) | 21:40:51.318 | 22.37 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| second | [strict-HistoryCrossChecks](../Logs/history-cross-second/strict-HistoryCrossChecks.log) | 21:41:13.691 | 20.39 | 0 | `b274dc4b42f9a04d28be35d687bd12e1fb56d2b1300d335fc0c9ea10c5fa4de9` |

| Source checked in the successful run | SHA-256 |
|---|---|
| [SupportedHistoryCross.lean](../Normal/SupportedHistoryCross.lean) | `143986dbadf8b2af3827639a97a47569baa4a597487c048c0131346d111acc03` |
| [OriginalMetricChangeBudget.lean](../Normal/OriginalMetricChangeBudget.lean) | `c432aaf163b4f1e572275992f2c9099d1e3a796e0c82d73dbddd635185f364e5` |
| [FrameMetricChangeBudget.lean](../Normal/FrameMetricChangeBudget.lean) | `e467fcd0289c9cd0001a40ef47c5c13b46cd0b8a8a35ee0a496c15ede0d183de` |
| [HistoryCrossChecks.lean](../Normal/HistoryCrossChecks.lean) | `1e83ae306de6987e8e410c684ff7f25e404cb0e4f8636e82e2ac7e2133c8e89c` |

| Attempt | Receipt SHA-256 | Source snapshot index SHA-256 |
|---|---|---|
| first | [`ebc6acd571f2a6aa6e82df9afb196c3102ff817eb5072df2392d8b7b0ab393e2`](../Logs/history-cross-first/receipts.json) | [`8df9d3c978ab735fea9933e071ddc4b4e0b76c431df70e8284b831c459be652c`](../Logs/history-cross-first/source-snapshots.json) |
| second | [`74d3c796e9e7d84914fa362bfc9eea68a97dc61e3136d1451b0b189ab196d28f`](../Logs/history-cross-second/receipts.json) | [`553f19b91b9e8534d47072bcdec1b587160332e9e4ca3117a43971cb55adbb17`](../Logs/history-cross-second/source-snapshots.json) |

## Independent numerical checks and kernel dependencies

Two anonymous consumer proofs cover the support and cross coefficient. For empty displacement support, global regularity of the velocities suffices for the zero global mixed budget, with vacuous numerical hypotheses on the empty set. For two collinear actual velocities with relative amplitude `L`, the two ordered observations add to exactly `2 * L`. The independent audit also describes a parabolic material chart in which that observed coefficient is attained, and a family with bounded history velocity and unbounded first derivative. [Consumer proofs](../Normal/HistoryCrossChecks.lean) · [Geometric examples](../HISTORY_CROSS_AUDIT.md)

The successful consumer printed all three producer types. The following six axiom queries matched in the strict and Lake output, each with dependencies `propext`, `Classical.choice` and `Quot.sound`. [Strict type and axiom output](../Logs/history-cross-second/strict-HistoryCrossChecks.log) · [Independent scan](../Logs/history-cross-source-scan.json) · [Audit receipt](../Logs/history-cross-audit.json) · [Validator](validate_history_cross.py)

| Role | Kernel declaration |
|---|---|
| Bilinear field budget | `CriticalEmbedding.Installation.NativeAccelerationJets.JetBudget.bilinear` |
| Differential support | `tsupport_fderiv_subset` |
| Iterated derivative support | `support_iteratedFDeriv_subset` |
| New supported cross price | `CriticalEmbedding.NewBatch09.normalMixedTensor_jetBudget_of_support` |
| New actual metric change estimate | `CriticalEmbedding.NewBatch09.inImage_originalResidual_change_jetBudget` |
| New frame-to-metric estimate | `CriticalEmbedding.NewBatch09.inImage_frame_originalResidual_change_jetBudget` |
