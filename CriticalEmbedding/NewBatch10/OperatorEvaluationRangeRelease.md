# T18 verification of the operator evaluation derivative

Round 2 verified one public theorem, `CriticalEmbedding.NewBatch10.range_fderiv_clm_apply_eq_comap`, and one anonymous application. The published T17 inventory contains 97 names. Publication of T18 would bring it to 98, comprising 81 theorems (including four historical named checks) and 17 definitions. The T16 joint observer retains its historical 96-name scope. The root target imports the definitions of the prescribed-metric propositions. The critical-dimension Theorem 1 remains open. [T17 publication readback](verification/local-immersion-coercivity-publication-readback.json) · [T16 joint manifest](normal-inclusion-export-manifest.json) · [Root](../../CriticalEmbedding.lean) · [Target definitions](../Foundations/Target.lean)

## The verified equality

Let \(A_y:W\to V\) and \(L_y:V\to Z\) be continuous linear maps depending on \(y\in X\). The eight instance binders give each of \(X,W,V,Z\) its real normed-vector-space structure. The theorem assumes differentiability of both operator families at \(x\), \(L_yA_y=0\) in a neighborhood of \(x\), and \(\ker L_x\subseteq\operatorname{range}A_x\). With \(G(y,u)=A_yu\) and \(S(y)=L_y(A_xw)\), it proves the exact algebraic submodule equality

\[
\operatorname{range} DG_{(x,w)}
= L_x^{-1}\bigl(\operatorname{range} DS_x\bigr).
\]

The derivative of \(G\) varies both slots. In \(S\), the vector \(A_xw\) stays fixed. The producer allows \(L_x\) to have a proper image and allows infinite-dimensional, incomplete spaces. The observer adds just surjectivity of \(L_x\) and proves that \(DG_{(x,w)}\) is surjective if and only if \(DS_x\) is surjective. The producer and observer each printed exactly `propext`, `Classical.choice` and `Quot.sound` for the registered theorem. The observer also printed its complete ten-line type. [Producer](OperatorEvaluationRange.lean) · [Observer](OperatorEvaluationRangeChecks.lean) · [Strict producer output][r2source] · [Full type and native axioms][r2checks]

Applying the pinned `GlobalEmbedding.Upgrade.fderiv_normal_tangent_constraint` at \(w\) yields \(L_x DG(h,k)=-DS(h)\). Using the direction \(-h\) in the two inclusions identifies the image of \(\operatorname{range}DG\) under \(L_x\) with \(\operatorname{range}DS\). The vertical direction gives \(DG(0,k)=A_x k\), so the assumed kernel containment permits the exact pullback by `Submodule.comap_map_eq_self`. [Registered proof graph](OperatorEvaluationRangePlan.md) · [Pinned operator constraint][gauge]

## Recorded commands

All times are UTC on 6 December 2026. The strict commands used `lake env lean -j 1 -DwarningAsError=true` under the shared lock. Both rounds used existing build artifacts. [Round 1 receipt][r1receipt] · [Round 2 receipt][r2receipt]

| Round | Command | Started | Finished | Seconds | Exit | Output |
| --- | --- | --- | --- | ---: | ---: | --- |
| 1 | [Lake prerequisites][r1deps] | 00:22:19.509751 | 00:23:12.432515 | 52.922764 | 0 | 2,838 jobs, nine previously missing upstream modules built |
| 1 | [Strict producer][r1source] | 00:23:12.444477 | 00:23:18.786153 | 6.341676 | 1 | One type-inference error at line 29, column 15 |
| 2 | [Lake prerequisites][r2deps] | 00:27:32.219139 | 00:27:38.535780 | 6.316641 | 0 | 2,838 jobs, 40 replayed warnings |
| 2 | [Strict producer][r2source] | 00:27:38.539947 | 00:28:04.522967 | 25.983020 | 0 | One native axiom report, zero warnings |
| 2 | [Strict observer][r2checks] | 00:28:04.550657 | 00:28:24.465610 | 19.914953 | 0 | Full type, one native axiom report, one anonymous example, zero warnings |
| 2 | [Lake observer and root][r2lake] | 00:28:24.479441 | 00:29:06.149902 | 41.670461 | 0 | 2,893 jobs, 51 warnings |

Round 1 stopped at the producer. Lean could not infer the intermediate derivative for \(A\circ\mathrm{fst}\) before applying `HasFDerivAt.clm_apply`. Its error-recovery axiom report contained `sorryAx` and carries no verification credit. The observer and final Lake command first ran in round 2. The patch confined to `hG` replaced two lines with five, giving the intermediate `HasFDerivAt` type, the first projection and the point \((x,w)\) explicitly. Both the complete registered theorem header and the anonymous consumer header match the plan. [First source snapshot][r1snapshot] · [Verified source snapshot][r2snapshot] · [Independent audit](OperatorEvaluationRangeAudit.md)

The first prerequisite build emitted 27 warnings while building modules and replayed 13, for 40 total. Round 2 replayed all 40. The final Lake build emitted four new module-system notices for the producer's ordinary imports of four Mathlib modules. Its other 47 warnings were replayed, including five from `GlobalEmbedding.Paper.InducedMetric` and two from `CriticalEmbedding.Foundations.Target`. The producer directly imports the pinned legacy `Round2.GaugeProduct`. Lean 4.35 rejects a new-style `module` importing a legacy module, so the producer and observer use ordinary imports. [First prerequisite log][r1deps] · [Final Lake log][r2lake] · [Lean 4.35 import check][modulecheck] · [Pinned source][gauge]

Each receipt records its seven project/configuration hashes, three verification/plan hashes and 50 pinned external entries as unchanged across that round. Between rounds, the producer advanced from Git blob `d4ce07436535b5931c023749f4dae28742453620` to `76a1495af799a79d8f241896d48eaa35924681be`. Both observer snapshots have Git blob `3bd858b2b958eeb99d97ff2f070f643ac480c26a`. Round 2 acquired the lock at 00:27:32.198320 and recorded its verified result at 00:29:06.177787. Registration preceded creation of the two sources at main `d52b9da6b0cb18e1cc7b33037e49c04adf385997`. [Registration readback](verification/operator-evaluation-range-registration.json) · [Source inventory](verification/operator-evaluation-range-remote-source-inventory.json) · [Round 1 receipt][r1receipt] · [Round 2 receipt][r2receipt]

## Geometric handoff

Reference L10–L12 can apply the identity in a local chart of the kernels of matrix evaluation at a nonzero secant. L15 can compare the derivative of a projected constant vector with the vertical derivative of the corresponding section in the original normal atlas. The chart identifications, differentiability of that actual section, choice of a common regular parameter, componentwise degree and relative Sard arguments remain with Reference. The companion reviews give their hypotheses and manuscript references. [Evaluation range handoff](OperatorEvaluationRangeReuse.md) · [Normal Euler count on each component](NormalEulerComponentReview.md) · [Original obligations](../Reference/LEAF_OBLIGATIONS.md#L38-L61)

[r1receipt]: verification/operator-evaluation-range-2026-12-06/round-1/receipt.json
[r1deps]: verification/operator-evaluation-range-2026-12-06/round-1/published-dependencies.log
[r1source]: verification/operator-evaluation-range-2026-12-06/round-1/OperatorEvaluationRange-strict.log
[r1snapshot]: verification/operator-evaluation-range-2026-12-06/round-1/OperatorEvaluationRange.lean.txt
[r2receipt]: verification/operator-evaluation-range-2026-12-06/round-2/receipt.json
[r2deps]: verification/operator-evaluation-range-2026-12-06/round-2/published-dependencies.log
[r2source]: verification/operator-evaluation-range-2026-12-06/round-2/OperatorEvaluationRange-strict.log
[r2checks]: verification/operator-evaluation-range-2026-12-06/round-2/OperatorEvaluationRangeChecks-strict.log
[r2lake]: verification/operator-evaluation-range-2026-12-06/round-2/lake-build.log
[r2snapshot]: verification/operator-evaluation-range-2026-12-06/round-2/OperatorEvaluationRange.lean.txt
[gauge]: https://github.com/yang-wc25/global-embedding-lean/blob/3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b/src/Upgrade/Round2/GaugeProduct.lean#L28-L44
[modulecheck]: https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Environment.lean#L2116-L2121
