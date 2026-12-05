# Build report: common cutoff, physical history and canonical comparison germs

The first finite batch passed at main `d2dffa225963a374421b59d943dedcbf3e1c08ac`: Lake built the explicit cutoff consumer and the public target in **3,948 jobs / 24.91 seconds**, then all five fresh strict processes passed. The root and independent auditor separately ran the receipt validator, which returned exit zero. This verifies four new theorems, not the main prescribed-metric embedding theorem. [Receipt](../Logs/cutoff-history-first/receipts.json) · [Independent audit](../CUTOFF_HISTORY_AUDIT.md) · [Validator](validate_cutoff_history.py)

## Exact construction and scope

| Declaration | Constructed output |
|---|---|
| `exists_chartObservation_cutoff` | For fixed closed Q inside the actual chart target, one smooth cutoff with range [0,1], closed support in that target and an open unit plateau containing Q. No compactness or nonemptiness of Q is added. |
| `cutoffCoordinateInput_history_endpoints` | Three literal globally smooth Euclidean representatives of the same physical reference/current/comparison data, their global difference identity and both actual endpoint germs on the common plateau. The amplitude may be zero. |
| `cutoffChartSmoothing_history_data` | The exact canonical smoothing is genuinely smooth. The same cutoff constructs the three fields and the original grade-J history-velocity bound on Q, with J≤m and the original width, active-chart and source hypotheses. |
| `inImageNormalCoefficient_displacement_eq_of_comparison_germs` | With the same forcing and columns, equal comparison germs only at nonzero forcing imply equality of the entire canonical coefficient and normal-displacement functions. No rank, floor or nonzero amplitude is added for this identity. |

The selector comes from Mathlib's existing smooth zero/one neighborhood theorem. Zero on a neighborhood of every target-complement point gives closed-support containment, and the one-neighborhood gives the true plateau. The selector is made for fixed a,Q before later compatible field and width data. Choosing Q from a forcing makes that forcing part of the earlier geometry choice. [Frozen complete signatures](../CUTOFF_HISTORY_PLAN.md) · [Preimplementation record](../Logs/cutoff-history-phase1.json) · [Issue registration record](../Logs/cutoff-history-registration.json)

The history producer uses the original `cutoffCoordinateInput` and literal
`chartSmoothing volume (scaledMomentKernel b (smoothingKernel n m)) part e θ Wold`.
Its numerical price is
`uniformMomentCost m L P D 0 B * u^2 * h^(ε * ((m+2 : ℕ) : ℝ))`.
The integration cutoffs θ and outer observation cutoff ψ serve distinct roles. On Q inside the open ψ=1 plateau, the history's own neighborhood germ supplies every derivative equality; no division by μ or extra ψ-derivative price is used. The bound still needs actual active-chart overlap, partition and transition jets, the specified double-radius balls and the genuine order-m+3 source table. [Actual producer](../Normal/CutoffSmoothingHistory.lean)

At nonzero forcing, the comparison germ fixes its first two derivatives, hence the actual projected second form, rows and entry map in the unchanged half-coefficient formula. At zero forcing, the published exact coefficient-zero theorem applies to both comparisons. Global equality of the coefficient and displacement functions then holds even across the boundary of the forcing support. A change in the forcing or in the columns is outside this conclusion. [Comparison invariance](../Normal/ComparisonGermInvariance.lean)

Cutoffs can destroy immersion and geometric lower bounds on the transition region. A consumer must work on its original open window intersected with the actual plateau, still containing the closed forcing support. Nor does a closed noncompact coordinate support automatically give a smooth zero extension across the boundary of the physical chart. Global geometric construction, same-state Q04 estimates, global manifold assembly and the final embedding remain open.

## Actual commands

All timestamps below are UTC on 2026-12-05. The strict invocations use Lean 4.35.0 with `-j 1 -DwarningAsError=true`; the original commands and all exit codes are in the receipt. There were no failed CF attempts or repairs.

| Command | Started UTC | Seconds | Exit | Raw SHA-256 |
|---|---|---:|---:|---|
| lake | 2026-12-05T22:11:02.623+00:00 | 24.91 | 0 | [d888058d146ee6a7c73df614c7ac9d72ac5ffb0dd12825911a5b34c31468d6be](../Logs/cutoff-history-first/lake.log) |
| strict-ClosedObservationCutoff | 2026-12-05T22:11:36.504+00:00 | 2.94 | 0 | [e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855](../Logs/cutoff-history-first/strict-ClosedObservationCutoff.log) |
| strict-CutoffHistoryEndpoints | 2026-12-05T22:11:39.465+00:00 | 3.43 | 0 | [e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855](../Logs/cutoff-history-first/strict-CutoffHistoryEndpoints.log) |
| strict-CutoffSmoothingHistory | 2026-12-05T22:11:42.900+00:00 | 4.03 | 0 | [e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855](../Logs/cutoff-history-first/strict-CutoffSmoothingHistory.log) |
| strict-ComparisonGermInvariance | 2026-12-05T22:11:46.929+00:00 | 5.67 | 0 | [e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855](../Logs/cutoff-history-first/strict-ComparisonGermInvariance.log) |
| strict-CutoffHistoryChecks | 2026-12-05T22:11:52.602+00:00 | 3.54 | 0 | [58011610ccd43520094f301d565e04329ccf715b8980b72500a8c4f64bbae2bf](../Logs/cutoff-history-first/strict-CutoffHistoryChecks.log) |

The five source files and runner were archived **before** the first command. The driver checked all 65 recursively imported project sources, including the public target, and the three Lake/toolchain controls before and after each of the six processes. Every recorded stability check is true. The independent validator recomputed the same recursive import set, verified all raw hashes and compared each complete production header token-for-token with its registered head. [Pre-command snapshot index](../Logs/cutoff-history-first/source-snapshots.json) · [Exact runner](../Logs/cutoff-history-first/runner.py) · [Input and output audit](../Logs/cutoff-history-audit.json)

| Frozen successful source | SHA-256 |
|---|---|
| [ClosedObservationCutoff.lean](../Normal/ClosedObservationCutoff.lean) | `69e4895899b08be125766b208b47d2751950a939e0205951c47db1491adb158f` |
| [CutoffHistoryEndpoints.lean](../Normal/CutoffHistoryEndpoints.lean) | `8120585df8416e2a90eb1ef1fc4385f3c44e68b660979376ad884a7771dfc611` |
| [CutoffSmoothingHistory.lean](../Normal/CutoffSmoothingHistory.lean) | `d1f79200d392686241e22d8ccdaa651f95546914e6be3e155f6b4c0582a2ad24` |
| [ComparisonGermInvariance.lean](../Normal/ComparisonGermInvariance.lean) | `dcbfc6bcd8f69258a0f16859008a8ed5d477b9377e1b8fb1cf72df0704cedd54` |
| [CutoffHistoryChecks.lean](../Normal/CutoffHistoryChecks.lean) | `723d421701c51fa75b63f2861a9798c07222ed5a95f9743a839088552c40704d` |

| Evidence | SHA-256 |
|---|---|
| Receipt | `bf672d32c46917d652126c8e57e558f2f02d402954100024de280fd67978a79d` |
| Pre-command snapshot index | `5acba79ef71728e859d7a56c87392b34e45a64a3d445152549f614e8cef1c36d` |
| Runner | `f0e623c5c4079c73546eec05910bf0ec4d9cc999c994c562bf1998f46651579a` |

## Kernel and independent consumers

The strict consumer executes four complete `@check` commands and eight `#print axioms` queries: four new theorems plus Mathlib's smooth separation, original coordinate-cutoff smoothness, original chart-smoothing smoothness and the published zero-forcing coefficient. Each actual report in both the strict consumer and Lake output contains exactly `propext`, `Classical.choice` and `Quot.sound`. The source scanner found no `sorry`, `admit` or custom axiom in the five modules. Lean's default pretty-printer abbreviates deeply nested terms in the long smoothing type; the complete source head and registered head were independently compared without relying on that abbreviated rendering. [Native output](../Logs/cutoff-history-first/strict-CutoffHistoryChecks.log) · [Source and query inventory](../Logs/cutoff-history-source-scan.json)

The first anonymous consumer proves that a Gaussian takes values in [0,1] and equals one at the origin but has no open unit plateau there. This distinguishes pointwise normalization from the hypothesis that pays every derivative of the localized history. The second specializes the real coefficient/displacement equality to zero forcing with arbitrary unrelated comparison maps. Both were accepted by the fresh strict consumer. [Independent examples](../Normal/CutoffHistoryChecks.lean)
