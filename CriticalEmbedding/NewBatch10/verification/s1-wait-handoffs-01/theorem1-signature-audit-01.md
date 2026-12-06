# Theorem 1 的 Lean 签名与尚缺的见证

**审查结论。** `CriticalEmbedding.PrescribedMetricTarget` 表述了原文的全局存在性命题。阈值先于维数、流形和给定度量；结论要求同一张全局映射光滑、拓扑嵌入、处处具有单射微分，且在每个点精确拉回给定度量。此次沿实际定义未发现使非空情形退化为恒真的条件，也未发现原文排除的平行化、可定向或连通假设。当前根模块导入这个命题的定义；一般情形的存在证明仍然开放。

## 逐项对应

| 原论文 | Lean 中的实际要求 |
|---|---|
| 一个绝对阈值，适用于全部足够大的维数 | `Target.lean` 第 38–40 行是 `∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → PrescribedMetricAt.{u} n`。展开第 24–30 行后，选定 (n₀) 才量化 (n,M,g)。维数采用自然数；原文以整数表述阈值，只关心非负的流形维数，必要时将阈值增大到零即可。 |
| 闭光滑 (n)-流形 | 第 25–27 行量化任意载体、拓扑和给定的光滑流形结构。`T2Space` 给通常的 Hausdorff 条件，`CompactSpace` 给紧性。`E n` 是 `EuclideanSpace ℝ (Fin n)`，有限维数恰为 (n)。`ChartedSpace (E n) M` 指局部欧氏图，`IsManifold … ∞ M` 指光滑过渡；这些条件没有给出全局坐标或全局标架。 |
| 无边，容许空、不连通、不可定向 | `BoundarylessManifold I M` 的字段要求每一点是内点。此处 (I) 是全欧氏自模型，模型本身无边，所以该流形条件可由实例自动提供。没有 `Nonempty`、`ConnectedSpace`、定向或切丛平行化的输入。通常的第二可数性也没有遗漏：紧空间是 σ 紧空间，第二可数模型配合 `ChartedSpace.secondCountable_of_sigmaCompact` 即给出整个 (M) 的第二可数性。 |
| 任意给定光滑正定度量 | 第 28–29 行量化实际切丛上的 `Bundle.ContMDiffRiemannianMetric`，阶数为 ∞。字段 `inner x` 为连续实双线性型，`symm` 对称，`pos` 在每个非零向量上严格为正，`contMDiff` 给双线性型丛截面的光滑性。它量化每一个这样的 (g)。 |
| 精确临界欧氏维数 | 第 18–21、30 行给 `M → EuclideanSpace ℝ (Fin (n * (n + 1) / 2))`。乘积 (n(n+1)) 恒为偶数；自然数除法给论文的精确维数。没有辅助高度或参数坐标另加在目标上。 |
| 真正的光滑嵌入 | 第 30–34 行以同一个存在见证 (F) 要求 `ContMDiff … ∞ F`、`IsEmbedding F` 及每个实际 `mfderiv … F x` 单射。`IsEmbedding` 同时要求全局单射与定义域拓扑等于由 (F) 诱导的拓扑，即到其像的同胚；其单射也约束来自不同连通分支的点。 |
| 原始 (g) 的精确拉回 | 第 35–36 行是点依赖的双线性型族之间的等号。应用于任意 (x,v,w)，左侧是内积 `⟪dFₓ(v), dFₓ(w)⟫`，右侧是 `g.inner x v w`。欧氏目标切空间通过 `tangentSpaceCastModel` 识别回目标向量空间。`toLinearMap₁₂` 只遗忘连续性数据，计算在同一对向量上保持原值。 |

## 两处应保留的精度

`PrescribedMetricTarget.{u}` 对载体在 `Type u` 的任意流形量化。宇宙层级是声明的元参数；类型内部没有再比较不同层级的存在见证。对于每个固定层级，阈值均不能依赖之后才引入的 (n,M,g)。最终证明若从数值维数不等式选出同一个显式自然数，便可直接记录层级无关的阈值，也可让审阅者检查其与流形和度量无关。

度量结构还有一个实际字段 `isVonNBounded`：对每个固定 (x)，集合 `{v | g.inner x v v < 1}` 在该切空间的原拓扑中有界。这是纤维拓扑的相容条件。对正维有限维实空间，连续正定二次型在原范数的紧单位球面上有正的最小值；其自身的单位球因而有界。零维的单位球是单点，也有界。这一条件没有要求对所有 (M,g,x) 预给统一椭圆性常数。`mfderiv` 虽全域有定义，结论同时要求 (F) 光滑，故引入的始终是光滑映射的真实微分。

## 已有终点引理和证明缺口

`Endpoint.exists_witness_of_isEmpty` 已为任意给定度量给出空流形的完整见证，所有维数都适用。对于一般 (M)，`Endpoint.sameMap_conclusion` 接收一张已给的 (F)、其光滑性、全局单射及精确的 Gram 等式。紧源上的光滑单射给拓扑嵌入；正定性与同一个 Gram 等式给处处单射微分。已有的 `Phase1` 引理把这些结论组合为目标所需的四个条件。调用它仍需交付那个统一阈值，以及对每组给定数据构造的同一张 (F) 和上述三份证明。将 (F) 分别换成各图的局部映射、仅给各分支内部单射，或只证明误差估计，均不能完成该调用。

`CriticalEmbedding.lean` 全文仅导入 `CriticalEmbedding.Foundations.Target`；其中 `PrescribedMetricTarget : Prop` 是一个定义，其声明类型并不是 `CriticalEmbedding.PrescribedMetricTarget` 的证明。此处只审签名、定义和直接的终点消费者；没有执行 Lean 或 Lake，也没有据这次源审更新公开名验收数。

## 固定源码定位

- 论文 `critical-dimension-prescribed-metric.tex` 第 16–27 行；第 48、51–52 行补充维数与空源。全文 Git blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`。
- 项目 `CriticalEmbedding/Foundations/Target.lean` 第 18–40 行，Git blob `ed0881b479ad7be23df395174b1b3fe962363e71`。根 `CriticalEmbedding.lean` 的 Git blob 为 `d7b2493ce2fe760d1fb1ff320162a4323aa50853`。
- 上游 globalEmbedding 固定提交 `3f5c2a6bc0c9e1e7ebfb8160b1695c19ff6d4a7b`，`src/Foundations/GlobalEmbedding/Paper/InducedMetric.lean` 第 40–60 行，Git blob `e400be1d6a55ae45ca2fcb341842f470d1cb16c5`。
- Mathlib 固定提交 `56a005855ea17e0b0958f73ec801ae140b0a1679`。`Analysis/InnerProductSpace/PiL2.lean` 第 114、225 行；`Geometry/Manifold/IsManifold/Basic.lean` 第 605、1033、1054 行；`Geometry/Manifold/IsManifold/InteriorBoundary.lean` 第 163–185 行；`Geometry/Manifold/ChartedSpace.lean` 第 236–240 行。
- 同一 Mathlib 固定版，`Geometry/Manifold/VectorBundle/Riemannian.lean` 第 245–252 行；`Topology/Defs/Induced.lean` 第 128–149 行；`Topology/Algebra/Module/Spaces/ContinuousLinearMap.lean` 第 311–312 行。
- 项目 `CriticalEmbedding/Foundations/Phase1/Interfaces.lean` 第 138–189 行，Git blob `521440384e63d2e3a293a0243aa90bd47596174c`；`CriticalEmbedding/Endpoint/InterfaceChecks.lean` 第 26–60 行，Git blob `b18fc14f80b22a5c6dcf313902841f8f429b8166`。
