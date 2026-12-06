# 条件 A 是否需要跨反向标架传递

**建议不新增互倒算术叶。** 在现有论文、原 Correction 调用和认领中，没有找到先在一个有序标架取得 `DiophantineRatio ε κ`、随后又必须为另一个反向标架建立该性质的调用。每个局部标签可以直接使用其实际有序行定义的谱比。这不要求对流形作全局定向。

| 实际调用 | 谱比怎样使用 |
| --- | --- |
| 论文 2541–2557、2681–2709 | 先用标签的两行定义同一算子 Z，以其正负谱根取 κ 并用条件 A 除掉 curl 乘子。2702 行为了求剩余 primitive 才重组常数行；此时小除子步骤已经完成。负谐波在 2709 行由共轭正谐波解取得。 |
| 原 Q02.01、Q02.03、Q02.05 | 中心的固定二次无理数用于有限阶除子。2742–2750 特别说明无限条件只加在实际抽中点；2846–2851 按每个标签的真实谱比排坏，2910–2926 对两宽度共同取一次好样本。即使两个标签在同一空间位置，也各用自己的读数。 |
| B06 及原 Correction | `FixedMaterialDivisorReserve.lean:75,98–108` 和 `PhysicalRootDivisors.lean:44,84–95` 用同一 Z 表述所选时间处的正负根。`OccupationDivisionChecks.lean:69–77` 接收 `r = lambdaPlus / |lambdaMinus|` 与这个 r 的 (A)，随即调用 `shiftedCurlFloor_of_diophantine`。本窗 BC.J1 也在同一 Q 下按假设直接识别同一 f 与两谱根。 |

若实际几何对接得到反向实换帧，E 的公式仍有用途。先在同一邻域识别两张真实物理表的换帧及行列式符号。若采样中最终用的读数是 f=1/κ，则在 0<L≤κ≤U、有全闭片导数且 |κ′|≥c 时，在整个闭片上，f 的值落在 [1/U,1/L]，|f′|≥c/U²。可以直接为 f 使用 B 的同一真实律测度估计，再按实际谱根及 ε≤f 的保护条件用 C/J1。这里只需真实坐标、受保护区间和导数的接线；没有任何一步以旧标架“已抽中好点”为输入。`HasDerivAt.inv` 已提供倒数的导数，物理曲线上的同一换帧仍须由原 owner 证明。[固定 Mathlib 导数接口](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/Deriv/Inv.lean#L112)

核对范围为固定项目树的 1,663 条 Lean 路径、1,573 份逐字复核的独立源码；从 `c98f6225` 到 `d01c3f7a` 的十个提交改动 71 份文件，未改 Lean 源。直接谓词与展开的不等式落在 8 份源中，另核对本窗 B/C/J1/E 冻结源码。固定 Mathlib 的 `Irrational.inv` 及 Dirichlet/连分数逼近接口没有给这个显式 ε 的条件 A 互倒结论。Issue 1 全部 814 个不同评论至 7463924886 的正文已检索。涉及有向谱比的 7463329187、7463453742、7463522813、7463899635 只要求同一实际表的标架、中心值和导数识别。原问题的实际取样律、正开口物理曲线和全片导数仍需几何证明。[原 Q02 蓝图](https://github.com/yang-wc25/global-isometric-embedding-lean/blob/d01c3f7a7a25701f3a7c4bf3c88d04cb76c82484/CriticalEmbedding/Correction/Phase1/PROOF_BLUEPRINT.md#L69) · [论文固定版本](https://github.com/yang-wc25/global-isometric-embedding/blob/60a95780c6dbbfca98a43b67b6837965cf17ff1d/papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex#L2681)
