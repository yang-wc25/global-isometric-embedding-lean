# Range of the derivative of an operator evaluation

Round 2 verified `CriticalEmbedding.NewBatch10.range_fderiv_clm_apply_eq_comap`. Let \(X,W,V,Z\) be real normed spaces, \(A_y:W\to V\) and \(L_y:V\to Z\) bounded linear maps. Assume both families are differentiable at \(x\), the composite \(L_y A_y\) vanishes in a neighborhood of \(x\), and \(\ker L_x\subseteq\operatorname{ran}A_x\). For \(G(y,u)=A_yu\) and \(S(y)=L_y(A_xw)\), the theorem gives the algebraic range equality

\[
\operatorname{ran}DG_{(x,w)}
  =L_x^{-1}\!\left(\operatorname{ran}DS_x\right).
\]

The vector \(A_x w\) is fixed while differentiating \(S\). The ten-line native type has eight instance binders and imposes no finite-dimensionality, completeness, or surjectivity assumption. The anonymous consumer adds surjectivity of \(L_x\) and deduces that \(DG_{(x,w)}\) is onto exactly when \(DS_x\) is onto. [Verified producer](OperatorEvaluationRange.lean) · [Observer](OperatorEvaluationRangeChecks.lean) · [Printed type and axiom set](verification/operator-evaluation-range-2026-12-06/round-2/OperatorEvaluationRangeChecks-strict.log)

The proof applies the published `GlobalEmbedding.Upgrade.fderiv_normal_tangent_constraint` at \(w\), obtaining \(L_x DG(h,k)=-DS(h)\). Replacing \(h\) by \(-h\) supplies the two inclusions for the mapped range. Vertical increments give \(DG(0,k)=A_xk\), so the kernel hypothesis puts \(\ker L_x\) inside \(\operatorname{ran}DG\). Pulling the mapped range back along \(L_x\) now recovers the full range of \(DG\). [Registered hypotheses and boundaries](OperatorEvaluationRangePlan.md)

## Two compiler attempts

| Attempt | Actual gate | Exit | Seconds | Output |
| --- | --- | ---: | ---: | --- |
| 1 | Lake prerequisites | 0 | 52.922764 | 2838 jobs, nine previously missing modules built |
| 1 | Strict producer | 1 | 6.341676 | One type mismatch at line 29, column 15 |
| 2 | Lake prerequisites | 0 | 6.316641 | 2838 jobs, 40 replayed warnings |
| 2 | Strict producer | 0 | 25.983020 | One native axiom report, zero warnings |
| 2 | Strict observer | 0 | 19.914953 | Full type, axiom report and anonymous example, zero warnings |
| 2 | Lake observer and public root | 0 | 41.670461 | 2893 jobs, 51 warnings |

In round 1 Lean could not infer the intermediate derivative of \(A\circ\mathrm{fst}\) when chaining `HasFDerivAt.comp` with `clm_apply`. Error recovery printed `sorryAx` for the failed declaration. The run stopped before checking the observer. The sole repair replaced two proof lines in `hG` with five lines supplying the intermediate `HasFDerivAt` statement, the projection and the base point. In round 2 both strict commands used `-j 1 -DwarningAsError=true`. Each independently printed exactly `propext`, `Classical.choice` and `Quot.sound` for the one registered name. The shared lock was acquired at 00:27:32.198320 UTC and round 2 finalized at 00:29:06.177787 UTC on 6 December 2026. [Round 1 diagnostic](verification/operator-evaluation-range-2026-12-06/round-1/OperatorEvaluationRange-strict.log) · [Round 2 receipt](verification/operator-evaluation-range-2026-12-06/round-2/receipt.json)

The initial dependency inventory contained 19 of the 28 upstream build artifacts. The first Lake log records a `Built` event for each of the nine missing modules. It emitted 40 upstream warnings, 27 while building dependencies and 13 on replay. They comprised 24 module-import warnings, 11 unused section-variable warnings, one deprecation and four unused simp arguments. Round 2 replayed all 40. Its final Lake gate replayed these 40 plus five from `GlobalEmbedding.Paper.InducedMetric` and two from `CriticalEmbedding.Foundations.Target`. The four new producer warnings identify its ordinary imports of the Mathlib modules `FDeriv.CompCLM`, `FDeriv.Prod`, `Submodule.Range` and `Span.Basic`. The producer also imports the published legacy module `Round2.GaugeProduct`. These were cache-backed builds. [First dependency build](verification/operator-evaluation-range-2026-12-06/round-1/published-dependencies.log) · [Final build output](verification/operator-evaluation-range-2026-12-06/round-2/lake-build.log)

The independent audit recomputed the Git and SHA-256 hashes for both rounds' seven source and control inputs, three verification inputs, and 50 pinned dependency files. The latter comprise the 28-source upstream project closure and 22 Mathlib entries documented at registration. The 13267-byte pre-registration plan prefix contains both final headers verbatim. Each round preserves its two source snapshots and its runner snapshot. Only the producer changed between rounds, from Git blob `d4ce07436535b5931c023749f4dae28742453620` to `76a1495af799a79d8f241896d48eaa35924681be`. The machine record includes the six actual commands, each round's raw-file hashes, proof diff, warning classifications and native output. [Independent audit data](verification/operator-evaluation-range-audit.json)

At this checkpoint 97 B10 names are published. Publication of this single theorem would give 98 public names, comprising 81 theorems including four named checks, and 17 definitions. The last joint validation covers 96 names. Original Reference retains the geometric inputs, incidence charts, regular-value arguments and application to the normal bundle. The prescribed-metric Theorem 1 remains open.

