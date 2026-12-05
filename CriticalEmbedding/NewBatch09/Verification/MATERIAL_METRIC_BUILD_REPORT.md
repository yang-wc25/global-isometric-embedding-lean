# Build report for the prescribed metric in the material chart

At main `228db5b7bac1a11cc653fa677eb3756f5f41fd6e`, Lake built `CriticalEmbedding.NewBatch09.Normal.MaterialMetricChecks` and `CriticalEmbedding` in 3,232 jobs. All five fresh Lean 4.35.0 source processes passed with `-j 1 -DwarningAsError=true`. Four public theorems construct the genuine material metric and transfer individual endpoint residuals and the two-endpoint change back to the original prescribed metric. [Successful receipt](../Logs/material-metric-fifth/receipts.json) · [Independent audit](../MATERIAL_METRIC_AUDIT.md)

## Verified mathematical statements

Fix a true observing chart `a` and smooth cutoff `ψ` with range in `[0,1]` and closed support inside `a.target`. For each supplied smooth Riemannian metric `g` on the original manifold, let `A(z) = maximalTensorCoordinates a g.inner z`. The full material form at every point is `B(z) = ψ(z) • A(z) + (1 − ψ(z)) • nativeRealInner D`. The observation geometry precedes the input metric. [Original scope](../MATERIAL_METRIC_PLAN.md) · [Exact standard-form representation](../MATERIAL_METRIC_TYPE_REPAIR.md)

| Public declaration | What the successful proof establishes |
|---|---|
| [`cutoffChartMetricForm_smooth_positive`](../Normal/CutoffMetricForm.lean) | Global smoothness of `B`, symmetry in both slots and strict positivity on every nonzero vector. Where the cutoff is nonzero the original coordinate derivative is injective. Off the chart target the cutoff vanishes on a neighborhood. |
| [`exists_materialMetric_cutoffChart`](../Normal/MaterialChartMetric.lean) | A genuine smooth Riemannian metric `gMat` on the Euclidean tangent bundle, whose full identity-chart reading equals `B(z)` at every point. The proof obtains a positive quadratic floor separately on each singleton to bound the unit sublevel, and reconstructs the tensor in the actual tangent bundle. This also covers dimension zero. |
| [`chartHistoryTensor_eq_of_cutoffMetric_germ`](../Normal/PhysicalMetricHistory.lean) | For one smooth physical endpoint and its actual material germ, the two full divided residuals agree on a neighborhood inside the chart target where the cutoff has unit germ. This preserves the metric contribution before taking a difference of endpoints. The identity accepts zero scale with Lean’s totalized inverse. |
| [`chartHistoryChange_weightedJetBound_of_cutoffMetric`](../Normal/PhysicalMetricChangeBudget.lean) | The grade-`J` full-tensor bound at width `δ` for the material change relative to `W` transfers with the same price to the original `g` at `Fphys` and `Fphys + μ • Nphys`. Both material representatives have true physical germs at all observed points. |

The construction supplies pointwise positivity and smoothness throughout the material model. A uniform positive floor on a noncompact model needs independent estimates. The single-endpoint theorem requires a unit-cutoff germ, since the metric at one point alone does not determine its derivatives. The two-endpoint consumer still takes a genuine global physical increment and its representative germs. Source-side extension of that increment and a full prescribed-metric embedding are further steps. [Audit and examples](../MATERIAL_METRIC_AUDIT.md)

## Runs, errors and corrections

The first run used main `7feced08c68e50c63f8d924df8c46480442fe0b4`. The four later runs used `228db5b7bac1a11cc653fa677eb3756f5f41fd6e`. Each run archived five exact source files and its runner before the first command. The unchanged runner has SHA-256 `f3938320c5aebdf38466dc987925d8bc1bc54da921807a426e1f317632254fa6`. It checked its complete closure of 30 project Lean sources and the three build controls before and after each command. All ten process records have `source_unchanged = true`. [First runner](../Logs/material-metric-first/runner.py) · [Successful runner](../Logs/material-metric-fifth/runner.py) · [Independent closure and diff checks](../Logs/material-metric-audit.json)

1. Lake exited 1 at `CutoffMetricForm.lean:30:33` and `PhysicalMetricHistory.lean:38:6`. Lean inferred the usual `innerSL ℝ` term with a sesquilinear first slot and could not form the heterogeneous addition with the real bilinear coordinate tensor. The registered repair replaced the term in each of the four public types with the already defined `nativeRealInner D : Form`. This changes the Lean expression. Each pair of vectors has precisely the same real inner product, including off the diagonal, so the intended bilinear form and its operator norm are preserved. The first module added its direct import. Review also qualified the metric namespace in a consumer that the failed attempt had not reached and added the independent two-slot equality proof and supplier axiom query. [First diagnostics](../Logs/material-metric-first/lake.log) · [Exact revised interfaces](../MATERIAL_METRIC_TYPE_REPAIR.md)
2. Lake built `PhysicalMetricHistory` in 7.5 seconds. At `CutoffMetricForm.lean:44,45,54` elaboration failed to synthesize the scalar action or additive instances for the nested continuous-linear-map type and reached its instance search limit. Another goal at `PhysicalMetricChangeBudget.lean:56:48` retained unevaluated function compositions when combining the endpoint germs. The first producer bound the existing dual and form norm and scalar-space instances locally and raised elaboration limits. The change-budget proof expanded `Function.comp_apply` in that step. [Second diagnostics](../Logs/material-metric-second/lake.log) · [Second source index](../Logs/material-metric-second/source-snapshots.json)
3. Lake built the full form in 8.0 seconds and the change-budget producer in 5.8 seconds. `MaterialChartMetric.lean:13:39` opened an unavailable `Installation` namespace in a grouped command. The subsequent unresolved coordinate and frame names, type mismatch and unsolved goals belonged to that constructor. The correction removed the single unused namespace from the grouped command. [Third diagnostics](../Logs/material-metric-third/lake.log) · [Before repair](../Logs/material-metric-third/sources/MaterialChartMetric.lean.txt) · [After repair](../Logs/material-metric-fourth/sources/MaterialChartMetric.lean.txt)
4. Lake built `MaterialChartMetric` in 6.8 seconds, then reported two simplification type mismatches at `MaterialMetricChecks.lean:31:43` in the zero and one cases of the first anonymous consumer. The repair evaluated the full metric equality on both vectors, then simplified the real scalar coefficients. All four producer sources were byte-identical in rounds four and five. [Fourth diagnostics](../Logs/material-metric-fourth/lake.log) · [Consumer before repair](../Logs/material-metric-fourth/sources/MaterialMetricChecks.lean.txt) · [Passing consumer](../Normal/MaterialMetricChecks.lean)
5. Lake and all five strict checks exited zero. The four preceding attempts each stopped after the failed Lake command. The following table lists every process from all five attempts and the hash of its actual combined output. Start times are UTC on 2026-12-05. The command arrays with complete tool paths, options, module selectors, outputs and source paths are preserved in the corresponding receipts. [Successful receipt](../Logs/material-metric-fifth/receipts.json)

| Attempt | Command | Start UTC | Seconds | Exit | Raw log SHA-256 |
|---|---|---|---:|---:|---|
| first | [lake](../Logs/material-metric-first/lake.log) | 22:20:09.347 | 20.76 | 1 | `2ec935c0ad81e21f69d6da6b607eb84edfddefdde1124f34282051d347c1d84f` |
| second | [lake](../Logs/material-metric-second/lake.log) | 22:24:52.780 | 28.11 | 1 | `b017ab91c8a4d22a8ec7e25103e8ed10c5f884a66b44b5783cd63f39e6dee4fa` |
| third | [lake](../Logs/material-metric-third/lake.log) | 22:27:47.827 | 21.37 | 1 | `562d56a9dc5ff56a4f8ceb04aed5c284544f1170351fbe8d3191dc651186a34c` |
| fourth | [lake](../Logs/material-metric-fourth/lake.log) | 22:29:23.894 | 12.72 | 1 | `0653797998da092001b072b741a22f9a82597d54c1bee8f6784505ba3e78698c` |
| fifth | [lake](../Logs/material-metric-fifth/lake.log) | 22:31:55.278 | 16.25 | 0 | `e473cfe4da81478a2fad752c9eb2c4e4bd54675765ce06d82d92efe7b1e468e9` |
| fifth | [strict-CutoffMetricForm](../Logs/material-metric-fifth/strict-CutoffMetricForm.log) | 22:32:21.644 | 9.34 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| fifth | [strict-MaterialChartMetric](../Logs/material-metric-fifth/strict-MaterialChartMetric.log) | 22:32:30.997 | 6.11 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| fifth | [strict-PhysicalMetricHistory](../Logs/material-metric-fifth/strict-PhysicalMetricHistory.log) | 22:32:37.106 | 7.57 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| fifth | [strict-PhysicalMetricChangeBudget](../Logs/material-metric-fifth/strict-PhysicalMetricChangeBudget.log) | 22:32:44.694 | 5.81 | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| fifth | [strict-MaterialMetricChecks](../Logs/material-metric-fifth/strict-MaterialMetricChecks.log) | 22:32:50.504 | 3.52 | 0 | `d49c542598f834191ac37282b477fe4e15abe419d8a7a6f2271b29ce6bede152` |

| Attempt | Receipt SHA-256 | Precommand source snapshot index SHA-256 |
|---|---|---|
| first | [`cd0ff102c99f18bcc169cacca384b6917c13fd97a1e14b0c4ee084e414b4bc87`](../Logs/material-metric-first/receipts.json) | [`434d1f28df0f44eb8736966099381fd61f7216c6d3a112b16fab66ed23de7675`](../Logs/material-metric-first/source-snapshots.json) |
| second | [`fc29f33afedbd2055791de2bafb5ce09646a27722955ac3e5c79eb9f8aaa8950`](../Logs/material-metric-second/receipts.json) | [`36697ee614e82d9b13d3c1e93140ee01075d99f43fb0b7695a32e1f601a3a0de`](../Logs/material-metric-second/source-snapshots.json) |
| third | [`906bb38f276f98906415c3a3048eecebd57eae1f45ca60c79b114c32b0fcd067`](../Logs/material-metric-third/receipts.json) | [`c284b1625b44985452adb6913992df4d2c4ab205a5b89b096c80b418ff246482`](../Logs/material-metric-third/source-snapshots.json) |
| fourth | [`263457543880af345bbb609edff795e13c5da6546dfda076a9b8a12001bed727`](../Logs/material-metric-fourth/receipts.json) | [`892030176bca41e55c4d53def99f44d937f51c00e871e850ccc2e9f80b2f69f9`](../Logs/material-metric-fourth/source-snapshots.json) |
| fifth | [`e196fd5492047c74cab0fff4726b351b203b068a2b672317df2258d525555486`](../Logs/material-metric-fifth/receipts.json) | [`029b63b86ec58a4c435d0c37fa43d5f24f0c899a61dc9297f4c9143c2d5393fd`](../Logs/material-metric-fifth/source-snapshots.json) |

| Successful source | Final SHA-256 |
|---|---|
| [CutoffMetricForm.lean](../Normal/CutoffMetricForm.lean) | `7c7aa97118b6d473c8acdadd38aa9a927c79cfc07f09e8b88ccf38652b9b340a` |
| [MaterialChartMetric.lean](../Normal/MaterialChartMetric.lean) | `9371037c25b29af6dd723b4e1c07798f861ac3ec854900caab595b315e3d5df4` |
| [PhysicalMetricHistory.lean](../Normal/PhysicalMetricHistory.lean) | `4be9d4e03e0d686db5f727589aeab303459f95a30ccd7207eebf27dc3d013812` |
| [PhysicalMetricChangeBudget.lean](../Normal/PhysicalMetricChangeBudget.lean) | `74c3ad735baebe8596a3f0bae239fce5a074de7ddc11ca51c0953ba3d4dee2fa` |
| [MaterialMetricChecks.lean](../Normal/MaterialMetricChecks.lean) | `edde398bc624df97a7b6b5e9d682fcc253a12f320eeb6e92961363507ef575b0` |

| Build control | SHA-256 across all five attempts |
|---|---|
| [lakefile.lean](../../../lakefile.lean) | `8d04ed1b2bbbbc8a9fd913fcab4e58d22273e3c2a83db4978ab2bfa18f1bfc82` |
| [lake-manifest.json](../../../lake-manifest.json) | `dae25aa9caafdc207206dcee3451f7f924cf83963b017cfe314d1c1f61e17329` |
| [lean-toolchain](../../../lean-toolchain) | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |

## Kernel queries and independent consumers

The successful strict output printed four complete new public types. Four anonymous regressions checked the same material metric at zero and unit cutoff values, a smooth cutoff equal to one at the origin but different in every surrounding neighborhood, the two distinct sine values in the chart-boundary example, and exact agreement of the original and revised standard bilinear expressions on arbitrary vectors. The independent audit gives the corresponding examples and their geometric scope. [Independent consumers](../Normal/MaterialMetricChecks.lean) · [Strict output](../Logs/material-metric-fifth/strict-MaterialMetricChecks.log) · [Audit](../MATERIAL_METRIC_AUDIT.md)

All nine distinct `#print axioms` queries in both the Lake and strict consumer output list exactly `propext`, `Classical.choice` and `Quot.sound`. [Independent native verification](../Logs/material-metric-audit.json) · [Source scan](../Logs/material-metric-source-scan.json) · [Validator](validate_material_metric.py)

| Role | Kernel declaration |
|---|---|
| Genuine chart smoothness | `CriticalEmbedding.Convergence.Smoothing.maximalTensorCoordinates_contDiffOn` |
| Pointwise quadratic floor from a singleton | `CriticalEmbedding.Phase1.compactMetric_quadratic_bounds` |
| Actual tangent readout | `CriticalEmbedding.Convergence.Smoothing.maximalTensorCoordinates_reconstruct_self` |
| Full original coordinate residual | `CriticalEmbedding.Convergence.Smoothing.chartTensorField_originalResidual_eqOn` |
| Standard real pairing on two slots | `CriticalEmbedding.Convergence.Smoothing.nativeRealInner_apply` |
| New full form | `CriticalEmbedding.NewBatch09.cutoffChartMetricForm_smooth_positive` |
| New genuine material metric | `CriticalEmbedding.NewBatch09.exists_materialMetric_cutoffChart` |
| New single physical endpoint germ | `CriticalEmbedding.NewBatch09.chartHistoryTensor_eq_of_cutoffMetric_germ` |
| New physical change bound | `CriticalEmbedding.NewBatch09.chartHistoryChange_weightedJetBound_of_cutoffMetric` |
