# 混合逆在原迫使支撑上的零延拓复用

固定论文 `60a95780c6dbbfca98a43b67b6837965cf17ff1d` 的 2929–2966 行。Mathlib 固定为 `56a005855ea17e0b0958f73ec801ae140b0a1679`，globalEmbedding 固定为 `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`。以下是读取这两个版本及项目既有源码所得的复用说明。本窗没有新增此项 Lean 声明。

## 用两个原有开集完成零延拓

令 K 为迫使张量 T 的闭支撑，U 为实测符号在预检图上可逆的开集，且 K⊆U。在 U 定义论文中的 c₀、e₀，在 U 外取零。因为 c₀ 是 T 的逐点线性函数，T=0 即 c₀=0。e₀ 由同一 c₀ 和 T 经逐点线性算子得到，故 T=0 也蕴含 e₀=0。于是两个延拓在整个开集 Kᶜ 上等于零（包括落在 U∩Kᶜ 的点），且 U∪Kᶜ=univ。只需原系数在 U 内的光滑性及 K⊆U。这个覆叠证明不引入新截断函数、过渡宽度或截断导数。

| 固定版声明 | 使用处与输入 |
|---|---|
| `contDiff_of_contDiffOn_union_of_isOpen`，`Mathlib.Analysis.Calculus.ContDiff.Basic` 607 行附近；流形版 `contMDiff_of_contMDiffOn_union_of_isOpen`，`Mathlib.Geometry.Manifold.ContMDiff.Basic` 328 行 | 直接取 U 与 Kᶜ。延拓在 U 与局部公式相等，另一开集与常零函数相等。Euclidean 源还可用 `contDiff_iff_contDiffAt` 和 `ContDiffAt.congr_of_eventuallyEq`。 |
| `notMem_tsupport_iff_eventuallyEq`、`image_eq_zero_of_notMem_tsupport`，`Mathlib.Topology.Algebra.Support` 111、185 行的加法版本；`contMDiff_of_tsupport`，`Mathlib.Geometry.Manifold.ContMDiff.Basic` 252 行的加法版本 | 对固定靶向量空间，K 外每点具有 T 恒零的真实邻域。也可先由逐点零保持得到 `support c₀⊆K`，再用 `closure_minimal`、`isClosed_tsupport` 获得闭支撑包含，从而只需在 K 中检验光滑性。 |
| `ContMDiff.extend_zero`，`Mathlib.Geometry.Manifold.ContMDiff.Basic` 372 行的加法版本 | 若已经把局部公式写为 f:U→F、U 为 `Opens M`，该定理由 `HasCompactSupport f`、`ContMDiff I I' n f`、Hausdorff 源直接给 `ContMDiff I I' n (Subtype.val.extend f 0)`。`HasCompactSupport.tsupport_extend_zero_subset` 与 `Subtype.val_injective.extend_apply` 同时恢复支撑与局部原值。相对 U 的紧性须从实际 K 得到：连续映射 K→U 抬升原 K 的包含，其像是 K 在 U 中的副本，闭支撑为此紧集的闭子集。 |
| `GlobalEmbedding.Continuation.open_compact_cutoff_zero_extension`，`src/Main/GeneralLegalWaveLocalDomains.lean` 52–61 行；项目 `CriticalEmbedding.Reference.contMDiff_primitiveCorrection_of_tsupport`，`Reference/PrimitiveMetricIdentity.lean` 359–378 行 | 前者在固定依赖中实际调用 `ContMDiff.extend_zero` 并保持严格位于 U 内的支撑与原值，但公开接口的值域为标量。后者是已有特殊振荡公式的支撑内判光滑、支撑外用零芽的实例。混合张量公式可直接用上列 Mathlib 公开定理。 |

`ContMDiff.piecewise` 的两个分支要求全域光滑，不能把仅在 U 光滑的逆系数当作这一前提。若用 Mathlib 的总矩阵逆，`Matrix.nonsing_inv_apply_not_isUnit` 给奇异方阵在该表示下的值为零；系数的全域连续性或光滑性仍然不能从这一点值约定推出。上述两开集论证也适用于以任意值总延拓系数后再作用在 T 上的表示。

## 原一阶算子和所有迭代的支撑

在固定材料坐标中，`Mathlib.Analysis.Calculus.FDeriv.Const` 的 `tsupport_fderiv_subset`、`tsupport_fderiv_apply_subset`，以及 `Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries` 的 `tsupport_iteratedFDeriv_subset` 已给出所有相应导数的闭支撑包含。这里必须使用闭支撑，T 在某一点等于零时其一阶导数仍可不为零。

固定依赖的 `GlobalEmbedding.Paper.IncrementsActualReconstructionSupport` 有更强的可用结果：

- `incrementsActualFirstOrder A B u x = B x (u x) + A x (fderiv ℝ u x)`。其中 u:D→E，A:D→(D→L[ℝ]E)→L[ℝ]E，B:D→E→L[ℝ]E。`increments_actual_first_order_tsupport`（31 行）对任意该型 A、B、u 给出输出的闭支撑包含于 u 的闭支撑，无需全域系数光滑。`increments_actual_first_order_contDiffOn`（43 行）在同一开集 O 内由 A、B、u 光滑推出实际表达式在 O 内光滑。
- `increments_actual_mode_step_tsupport`、`increments_actual_mode_iterate_tsupport`、`increments_actual_mode_sum_tsupport`（78、85、97 行）对该源码定义的同一复尺度步骤、有限次迭代与有限和给出支撑包含。`increments_actual_mode_iterate_contDiffOn` 和 `increments_actual_mode_sum_contDiffOn`（123、136 行）保留原开集上的光滑性。
- 代入原论文前必须在同一图、同一源靶类型上证明实际的残差传递 `T ↦ −2w sym∇(C(x)T)` 的逐点公式与该一阶表达一致。展开时保留 C 的导数、联络项、对称化及尺度/符号；旧声明使用同靶 E 的一阶端算子，单独的张量→协向量 C 或两种不同靶之间的回复不满足其类型。必要时在固定图的张量分量空间验证端算子等式，再使用其迭代结论。复标签的缩放也须匹配旧定义中的 `−α • L`。
- 直接在变动纤维上操作时，支撑取 `closure {x | T x ≠ 0}`，局部比较对象是该纤维中的零截面。`IsCovariantDerivativeOn.congr_of_eventuallyEq`（`Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic` 188 行）以同一联络、两截面在 x 的可微性、联络有效域为 x 邻域及两截面在 x 的零芽相等，得到两协变导数在 x 相等。再用 `IsCovariantDerivativeOn.zero`（205 行）或 `CovariantDerivative.zero`（385 行），可推出 ∇c 在 Kᶜ 消失。对称化及纤维线性作用保持该零值。普通 `tsupport` 的定义要求固定靶；总空间截面图含基点坐标，不应作为固定靶的零函数套用。

论文 2947–2959 的 Δ⁻¹、d/Δ、d/b 以及每步多耗一个源导数的界，是对 U 中真实逆矩阵、余子式、投影与逐次修正公式的定量估计。上述零延拓与支撑定理没有给这些估计，也没有给出 T 经投影后确在法像或跨图构造满足内禀唯一性的证明。可直接交回原混合逆 owner 的已有接口是光滑零延拓、支撑局域性，以及在其所需真实算子等式成立后的固定型一阶迭代。
