# 交原 C01.2–3 负责方的稀疏主元行参数接口

对象为 `yang-wc25/global-isometric-embedding-lean` 的固定提交 `1c7467f0ef4fadc22045f17074487b1e94a4cc0b`。H9 的先图已发表，规范源码候选尚待原生及独立验收。本交接只记录原源码和数学接口，不增加 Lean 证明、公开声明、认领或验收数。

| 原模块 | 已有出口 | 对下一步的界限 |
|---|---|---|
| `Coefficients/Checks/PrincipalPivot.lean`，Git `58e64a038d945a184bc5738519049d691f0e1377` | `existsPrincipalPivot`、`eqOfPivotRows`、`sparseFinrankBound` | 已给真实对称矩阵的主元、相同行的唯一性和线性子空间维数。 |
| `Coefficients/Checks/SparseSupport.lean`，Git `9b717ea6cc8100655b077ea2235d510666d0bdb1` | `existsPivotCoveringColumns`、`nonzeroColumnCardBound` | 原非零列都落在选中行的闭星并，基数至多为 `rank D * (Δ+1)`。 |
| `Coefficients/SPARSE_PIVOT_PLAN.md`，Git `45774909160330c74b4eb97c747da28a443f5c4d` | §3 已指定有限稀疏主元行图的有理参数化路线 | 该覆盖与非线性秩层维数义务属于原 C01.2–3。`Coefficients/BLUEPRINT.md`，Git `9234bb0d343a92b778f063043f481b41477170cb`，明确几何费用为 `min (r*(Δ+1)) edgesWithDiag`。 |
| `NewBatch01/Continuation/RankStratumChart.lean`，Git `557f99a8a59ce60cbc20886462ee7bc061f3bd97` | `rankStratumPivotChart`、`rank_pivotGraph`、`analyticAt_pivotGraph` | 矩形 Frobenius 范数下的精确秩图用三个整块 A、B、C。它没有将原对称稀疏见证装进指定闭星行坐标并按该费用计维。 |
| `ThirdBatch01/MovingRegisterRestriction.lean`，Git `573a8312ae4ce00840679d101b34030ea4ed12a8` | `registerRestrictionAtPivot` | 其首项给 `D = C * (A⁻¹ * R)`，对真实对称 D 用 `C = R.transpose` 即恢复原矩阵。后继 R6 的解析图固定已有 register 并分解待限制的形式。 |
| `Incidence/OldGraphSparsity.lean`、`Incidence/SparseNull.lean` | `finrank_sparsePartners_le_degree_add_one` 与低秩 `symProduct` 接口 | 针对固定因子或半定/低秩分支，不能替代一般 r 稀疏行参数族。 |

## 实际见证与公共支撑

令 `D : Matrix (Fin v) (Fin v) ℝ` 为对称秩 r 见证，其行 k 的支撑包含于 `star k`。原 `existsPivotCoveringColumns` 在此同一 D 选取 `i : Fin r ↪ Fin v`、非奇异 `D[i,i]`，使 `nonzeroColumns D ⊆ S`，其中 `S = ⋃ k, star (i k)`。对称性还给行支撑。有限并的基数满足 `|S| ≤ Σ k, |star(i k)| ≤ r*(Δ+1)`。这里 S 依赖选取的有限离散主元 i 和固定的 star，进入某张图后即可固定。

以 `J = Σ k, ↥(star (i k))` 记录选中行。`x : J → ℝ` 补零给 `R(x) : Matrix (Fin r) (Fin v) ℝ`。设 `B(x)=R(x)[:,i]`。两者都是 x 的线性读出。对于实际 D，取 `x(k,j)=D (i k) j` 就有 `R(x)=D[i,:]`、`B(x)=D[i,i]`，其中 B 对称且可逆。`registerRestrictionAtPivot` 与 D 的对称性给实际恒等式 `D=R(x)ᵀ B(x)⁻¹ R(x)`。r=0 时指数集为空，零见证和空主元仍适用。此时 H9 在 c=0 要求 `finrank ℝ X < 0`，对任何有限维 X 均不成立。

## 两种实参数空间

1. 在全空间 `J → ℝ` 上取 `A=(B+Bᵀ)/2`，以 `det A ≠ 0` 作开域，令 `D̂=RᵀA⁻¹R`。A 的对称性和乘积秩不等式给 `D̂` 对称且 `rank D̂ ≤ r`，真实主元行数据处仍还原 D。任选参数未必读回 R，也未必给秩 r。取 `r=v=2`、`i=id` 和 `R=[[0,1],[0,0]]`，则 `A=[[0,1/2],[1/2,0]]` 可逆，而 `D̂=0`。
2. 取行坐标空间的线性子空间 `Xᵢ={x | B(x)ᵀ=B(x)}`，即线性映射 `x ↦ B(x)ᵀ-B(x)` 的核。令 `Uᵢ={x : Xᵢ | det B(x) ≠ 0}`。这是在有限维线性坐标空间 Xᵢ 中的开集。只用同一 R 读出的 B，令 `D̂=RᵀB⁻¹R`。在整个 Uᵢ 上 `D̂[i,:]=BᵀB⁻¹R=R`，故 `D̂[i,i]=B`。因而 `r ≤ rank D̂`，再由乘积秩上界得 `rank D̂=r`，对称性也在整个开集上成立。费用直接来自 `finrank ℝ Xᵢ ≤ finrank ℝ (J → ℝ) = Σ k, |star(i k)| ≤ r*(Δ+1)`。逆矩阵只在实际 `det B≠0` 处要求光滑，原 Elementwise `contDiffOn_rectangularNormal` 插入 `(B,I,I,0)` 可读出负逆，H7 源码所用方法可供核对。因子 R 与 B 都随 mark 取值。这里没有额外自由对称矩阵 A 的维数。

## 与 H9 候选的精确交接

两个参数化都可能在原图允许边之外产生非零项。例如取三个顶点的星图，中心为唯一主元，r=1 且 `R=(1,1,1)`。其主块 B=1，补全的 `D̂=RᵀR` 在两个原非相邻叶之间也等于 1。

补零的 R 使 `D̂` 的行和列全部位于 `S`。固定一个 `Fin |S| ≃ S`，令 `E : Matrix (Fin v) (Fin |S|) ℝ` 为对应的坐标包含矩阵，则 `EᵀE=I`。取 `D̂ₛ=EᵀD̂E` 和 `Pₛ=PE`。支撑给 `D̂=E D̂ₛ Eᵀ`，因此两次使用矩阵乘积秩上界分别得到 `rank D̂ₛ ≤ rank D̂` 和 `rank D̂ ≤ rank D̂ₛ`。在第二种空间，若有 `i k ∉ S`，则 B 的第 k 列因 R 的补零而全零，与 `det B ≠ 0` 矛盾，故全部主元列属于 S。这个结论只依赖选中的主块，并不要求事先假设各星包含其中心。

同一 E 给真实恒等式 `P D̂ Pᵀ=Pₛ D̂ₛ Pₛᵀ`。将 H9 用在 S 上时，所需的读出是全部 `a×|S|` 短表变化。对每个相应秩 r 的 Gram 零点以及每个所需 W，必须存在同一个原参数方向 δ，使 `dD̂ₛ(δ,0)=0` 且 `dPₛ(δ,0)=W`。若 D̂ₛ 只依赖 mark，第一式由构造给出。第二式仍需作用在该开域上的全部 H9 坏点，包括补全后没有原图稀疏性的点。一个只对原图稀疏坏点成立的导数结论不足以在扩大后的参数域调用 H9。

调用方须在 H9 的 X 中计入 Xᵢ 以及同一域所有其余位置、平面和见证 mark，逐一满足其费用。离散选取的 i 与 S 可在末尾取有限并。原 C01.3 中与 `edgesWithDiag` 取最小的费用、射影齐次节省、复平面/实参数识别、同一实际数值模板上共同 raw firsts 的提供以及投影后固定数值的同时选举，均保留原所有权和独立证明义务。交接对象为原 C01.2–3 负责方。未提出新的 H10 认领、秩层图定义或完成性结论。

## C02.4 的数值专化接口

原 #4 `CriticalEmbedding/Coefficients/Continuation/ThirdBlueprint.md`（Git `f94605566146ddd97e84f915ed835380efef9ad0`）把真实模板 `T`、共同数值开集 `W`、`HasNumericalSeed n T W` 以及 W 内所有允许布局的实际 raw 纤维余维列为待交付结果。其上游 C02.3 支付联合数值与 raw 空间消去见证后的余维，C02.4 再用 `T.fiber`、`T.realLocus` 专化，复测试先消去实际复平面并处理实定义的例外代数集。`Coefficients/dependencies.json`（Git `739f96ce96a7678fe37e931b88f0dfaca5ebc1f1`）将 C02.4 记为 planned，两个工具记为 unverified-interface。至提交 `d534c16cfcc589b123362bd010b7ea0b6c885bc6`，原 Continuation 树仍为 `8e01c38eb65e5db70d6cda5f57e2aa35e346c89f`。本次核对未发现实现该完整出口的后续 Lean 声明。

这条边直接沿用已有审查。原审查已分别说明预定实平面与数值先后次序，以及模板内在 seed、满测参数与整数化之间的区别。[Issue 1，7444555276](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7444555276) · [Issue 1，7452196161](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7452196161)

H9 的实光滑投影零测结论若应用在联合 `(η,j)`，经实际产品测度识别与 Fubini 只给几乎处处 η 的 raw 切片零测。它没有给出开集 W、模板图上的 seed、指定正余维或复例外集的实下降。已有 `commonNumericalElection` 与 `commonNumericalElectionDirected` 明确输入 `IsOpen W` 和 `HasNumericalSeed n T W`，在此条件下才能接 `TwoBatchIntegerElection` 的 CRT、有理逼近与整行缩放；固定同一数值后才可排除可数个 raw 坏集。相关源码为 `CommonNumericalElection.lean`（Git `96336fab3d17cac216b4a51202dea94411fd9870`）和 `TwoBatchIntegerElection.lean`（Git `491191b34b246c7c1245f380a6369b26dc47acf4`）。实际 C02.4 的生产义务维持原 #4 所有权。
