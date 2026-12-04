# #2/10：参考映射构造续接

本批沿用已发布的第一阶段台账与 `CONTINUATION.md`，只增加实际证明及验证证据。
公共 DAG 尚未冻结；这些文件均未接入公共入口，Lake 与公共 DAG 不变。

## 已有真实成功构建的新增构造

| 文件 | 固定 TeX 定位 | 具体结论 | 尚未由该结论提供的内容 |
| --- | --- | --- | --- |
| `HeightExistence.lean` | 72–89 | 从任意紧 Hausdorff 光滑 n 流形构造同一个到 R^(2n+1) 的光滑嵌入，微分处处单射。实际线性矩阵参数同时避开全流形的非零切向与不同点弦。 | 不声称得到 2n−1 维水平浸入。 |
| `ReferenceSeed.lean` | 215–239、317–336 | 给定水平浸入和实际高度后，构造同一个 F=(t u,δ b)，实际 g'=g−δ²Γ(b)≥g/2，g−Γ(F)≥g/4，且保留原给定 g 的分量内距离及分量间高度裕量。 | 仍需水平浸入输入；没有宣称 Γ(F)=g。 |
| `CriticalSeed.lean` | 48–50、235–239、317–336 | 实际构造高度，重标同一个图到精确的 R^(n(n+1)/2)，给出同一高度读出与严格短余量。坐标预算只需统一 n≥7。 | `horizontalStart` 仍是显式未解除的几何输入；7 不是论文主定理阈值的证明。 |
| `FiniteChartReserves.lean` | 46、217–219、317–336；后续有限阶安装依赖 | 在实际逆坐标图的紧缓冲上导出有限喷流界。固定 u,b,δ 与缓冲后量化 ∀r∃B_r；给定有限 r,ε 时，一次选 δ 同时保留正度量和高度喷流容差。 | 不把 ∀r∃δ 改写为存在一 δ 满足任意阶的同一个小容差。此文件本身接收缓冲；实际缓冲构造另接。 |
| `NormalGraphBounds.lean` | 317–326 | 实际图法向投影的平方范数是一个达到的最小值；证明 ‖v‖²≤(1+‖T‖²)‖Jv‖²、q 列单射、正根极分解，以及法向空间内的真实正交补识别。 | 点态列的全局光滑性另在 `NormalGraphFrame` 推进。 |
| `PrimitiveMetricIdentity.lean` | 257–275 | 对实际 Z=(a/λ)(cos(λφ)e₁+sin(λφ)e₂)，证明真实微分与完整双切向 H1 恒等式；从振幅紧支撑和局部光滑法向对导出统一频率、全局光滑零延拓、位置/微分/张量误差界。 | 支撑上的法向对尚由输入提供；其存在及固定支撑输运另证明。 |
| `NearbyPlanePolar.lean` | 323–326，亦服务 189–214、257–275 | 从两实际正交投影的算子差小于 1，证明受限投影的强制性、单射和双射；等秩由双向单射导出，零秩也包含。 | 正根极分解的基无关唯一性与固定支撑同伦输运分别续接。 |

## 精确高扇出声明

* `heightExists_of_compact` 没有 `Nonempty M`、连通、可定向或平行化假设。
* `exists_strictly_short_reference_with_height` 的度量、嵌入和两个高度下界属于同一个 F 和同一个 δ。
* `exists_strictly_short_critical_embedding_of_horizontalStart` 在精确临界维目标中输出同一个严格短起点，并明确消费尚未证明的水平起点。
* `fixed_referenceGraph_has_all_finite_chart_bounds` 的高阶界量词位于固定参考映射之后。
* `eventually_primitiveCorrection_of_compact_support` 自行从真实紧支撑推导全部所需统一界；频率同时控制原流形上所有点和原 g 单位球内所有两切向。

## 当前第一个未闭合节点及接续

水平构造尚缺固定 TeX 95–174 的实际光滑束单射
`TM → M × R^(2n−1)` 的存在。正在完成的 2n 维横截浸入仅是 81–93
的前置步骤。后续需要真正的相对取向指数、偶性、次数零消点、稳定法向两截面与两次平凡线消去；没有把这些结论变成 axiom、类型类或新的目标前提。
从实际光滑束单射到全切向 immersion 的 open ample 消费定理另行落实。

H1 已落实实际修正，但 277–293 的完整有限槽迭代、同一 C¹ 极限与
295–315 的 H2 构造仍开放。正定紧锥上的实际有限正平方公式、原给定
metric 的真实图坐标、全局线性图相位延拓、支撑上的法向对正在独立文件继续。
固定支撑的法向输运路线是沿凸坐标球收缩，在 [0,1]×K 上统一选有限时网，
逐次用相邻法投影保持独立，最后在 K 的开邻域作极归一；它必须保留原 P、相位和支撑。

## 审查与实际验证

原三个直属代理继续原分工，无孙代理、分支或定时任务。
独立审查已经核对 `ReferenceSeed`、`CriticalSeed`、`FiniteChartReserves`
冻结 blob：同一 F/δ、原 g、全部有限阶的量词顺序、空源及不连通情形均保留。
异分量分离使用独立正下界，不把无限内禀距离的实值化当作距离。

各原始成功和失败构建均保留在 `logs/construction/`；冻结源码、具体
命令、运行时间、退出状态和声明公理集合记录在 `construction-validation.json`。
`Checks/ConstructionAxioms.lean` 是前五个模块的 37 项公共声明检查；其他
新增模块的全部公共声明使用各自实际公理日志，并在批次检查文件合并。
最终状态必须以 manifest 和原始日志为准。默认 `lake build` 仍只检查公共
目标入口，不能代替这些独立模块的构建，更不能据此宣称 Theorem 1 已证明。

复跑使用仓库固定 Lean/Lake 依赖，例如：

```sh
lake build CriticalEmbedding.Reference.Checks.ConstructionAxioms
lake build CriticalEmbedding.Reference.PrimitiveMetricIdentity
lake build CriticalEmbedding.Reference.NearbyPlanePolar
lake build
```

固定依赖保持 mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`、
globalEmbedding `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`；
新增实际导入及许可证证据沿用原 `REUSE_AUDIT.md` 的相应来源核查。
Mathlib/SphereEversion 的 Apache-2.0 与旧项目未找到项目级许可证的区别仍保留。
